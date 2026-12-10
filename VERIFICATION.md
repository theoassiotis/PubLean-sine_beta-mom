# Verification

```sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

The Python checker validates source inventory, file and executable-token hashes,
public dependency pins, the local companion arrangement, comparator targets
and the isolation of nine intentional challenge placeholders. It uses Python
3.11 or later and performs no compilation.

The shell commands require Linux, the pinned Lean release, Git, Python 3.11,
Bubblewrap and working user namespaces. They run the actual Comparator in
its supported sandbox, build the default library, consume all nine full types
in `verification/Check.lean` and check their axiom reports. The independent
option selects all bundled checkers through `--paranoid`. The permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`.

The challenge placeholders occur only in `comparators/Challenge.lean`, outside
the default target. The solutions import the proved library. Their comparison
trusts `ComparatorDefinitions` and its imports `SineBetaMom.Constants`,
`SineBetaMom.Processes` and `SineBetaMom.Ensembles` for object definitions.

Logs and exit statuses from these shell commands are written under
`.lake/release-verification`. Completed results and evidence qualifications
are recorded in [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md).
