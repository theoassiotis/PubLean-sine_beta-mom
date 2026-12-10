"""Check the Sine beta source snapshot and verification interfaces.

Adapted from the Apache-2.0 Ehrhart-polynomial source checker.
"""

from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization so all source checks execute.')
ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED_NAMES = {'PaperComparator.theorem2_11', 'PaperComparator.corollary2_12', 'PaperComparator.corollary1_9', 'PaperComparator.zeta_exists', 'PaperComparator.phase_count_law_unique', 'PaperComparator.theorem1_7_real', 'PaperComparator.theorem1_8', 'PaperComparator.phase_exists', 'PaperComparator.theorem1_7_integer'}


def load(path):
    return json.loads((ROOT/path).read_text(encoding='utf-8'))


def validate():
    self_test()
    for path in ROOT.rglob('*'):
        parts = path.relative_to(ROOT).parts
        if parts[0] in {'.git', '.lake'}:
            continue
        assert '.git' not in parts, 'Unexpected nested repository history'
        assert not path.is_symlink(), path
    source = load('verification/source.json')
    lean_contracts = load('verification/lean-sources.json')
    digest = hashlib.sha256(json.dumps(lean_contracts, sort_keys=True,
        separators=(',', ':')).encode()).hexdigest()
    assert source['mathematical_source_sha256'] == digest
    assert source['lean'] == (ROOT/'lean-toolchain').read_text().strip()
    assert source['paper']['arxiv'] == '2602.08739v1' 
    expected = {}
    for line in (ROOT/'verification/files.sha256').read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ', 1)
        assert re.fullmatch('[0-9a-f]{64}', digest), name
        path = ROOT/name
        assert path.resolve().is_relative_to(ROOT), name
        assert path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
              if p.is_file() and not any(part in {'.lake','.git','__pycache__'} for part in p.relative_to(ROOT).parts)}
    assert actual == set(expected)|{'verification/files.sha256'}, sorted(actual ^ (set(expected)|{'verification/files.sha256'}))
    assert not (ROOT/'.github').exists(), 'Unexpected automation directory'
    for rel, info in load('verification/lean-sources.json').items():
        text = (ROOT/rel).read_text(encoding='utf-8')
        assert token_hash(text) == info['executable_token_sha256'], rel
    holes = []
    for path in ROOT.rglob('*.lean'):
        if any(part in {'.lake','.git'} for part in path.relative_to(ROOT).parts):
            continue
        for kind, text in spans(path.read_text(encoding='utf-8')):
            if kind == 'identifier' and text in {'sorry','admit','axiom'}:
                holes.append((path.relative_to(ROOT).as_posix(), text))
    assert len(holes) == 9 and all(path == 'comparators/Challenge.lean' and word == 'sorry' for path,word in holes), holes
    for manifest in ['lake-manifest.json','vendor/cbetae-moments/lake-manifest.json']:
        lock = load(manifest)
        for package in lock['packages']:
            if package['type'] == 'git':
                assert re.fullmatch('[0-9a-f]{40}', package['rev']), package
                assert package['url'].startswith('https://github.com/'), package
                assert package['url'].split('/')[3] in {'leanprover','leanprover-community'}, package
            else:
                assert manifest == 'lake-manifest.json', package
                assert package['type'] == 'path' and package['name'].strip('«»') == 'cbetae-moments', package
                assert package['dir'] == 'vendor/cbetae-moments', package
                assert (ROOT/package['dir']).is_dir(), package
    root_config = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf-8'))
    companion = next(p for p in root_config['require'] if p['name'] == 'cbetae-moments')
    assert companion.get('path') == 'vendor/cbetae-moments' and 'git' not in companion
    root_pins = {p['name']:p['rev'] for p in load('lake-manifest.json')['packages'] if p['type']=='git'}
    companion_pins = {p['name']:p['rev'] for p in load('vendor/cbetae-moments/lake-manifest.json')['packages']}
    assert root_pins == companion_pins, 'Inconsistent external dependency pins'
    ledger = load('verification/statements.json')
    assert {s['declaration'] for s in ledger['statements']} == EXPECTED_NAMES
    for name in ['comparator.json']:
        config = load('comparators/'+name)
        assert set(config['theorem_names']) == EXPECTED_NAMES
        assert set(config['permitted_axioms']) == ALLOWED_AXIOMS
        assert not config.get('definition_names', [])
        assert config['challenge_module'] == 'Challenge'
        assert config['solution_module'] == 'Solution'
        for command in config.get('external_kernels', {}).values():
            assert all(not Path(part).is_absolute() and not re.match(r'^[A-Za-z]:',part) for part in command)
    challenge = (ROOT/'comparators/Challenge.lean').read_text(encoding='utf-8')
    for statement in ledger['statements']:
        name = statement['declaration'].split('.')[-1]
        start = re.search(r'(?m)^theorem '+re.escape(name)+r'\b', challenge).start()
        finish = challenge.index(':= by', start)
        assert token_hash(challenge[start:finish].rstrip()) == statement['signature_token_sha256'], name
    print(f'Source snapshot: {len(expected)} files checked.')
    print(f'Lean source contracts: {len(load("verification/lean-sources.json"))}.')
    print('Local companion dependency and exact public pins checked.')
    print('Nine challenge statements and isolated placeholders checked.')


def axiom_log(path):
    text = Path(path).read_text(encoding='utf-8')
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    needed = EXPECTED_NAMES
    found = set()
    for name, raw in reports:
        axioms = {word.strip() for word in raw.split(',') if word.strip()}
        assert axioms <= ALLOWED_AXIOMS, (name, axioms)
        found.add(name)
    assert needed <= found, ('Missing axiom reports', sorted(needed-found))
    print('All nine required transitive axiom reports use only permitted axioms.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    options = parser.parse_args()
    validate()
    if options.axiom_log:
        axiom_log(options.axiom_log)
