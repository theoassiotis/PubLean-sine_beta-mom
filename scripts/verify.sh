#!/usr/bin/env bash
# Adapted for this distribution from the Apache-2.0 Ehrhart verification script.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
exec bash scripts/verify-comparator.sh "$@"
