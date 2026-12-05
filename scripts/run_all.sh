#!/bin/sh
# Regenerate every data file and generated document, in order.
#
# Usage: scripts/run_all.sh                 (every stage that needs no PDF)
#        scripts/run_all.sh --pdfs <dir>    (first the PDF stage, then the others)
#
# The PDF stage (extract_statements.py index) checks the SHA-256 of the four PDFs against
# data/source_manifest.json and writes data/source_manifest.json, data/mechanical_index.json,
# data/dependencies.json and data/references.json. The PDFs are not redistributed (see
# scripts/README.md), so the continuous integration treats those four files as inputs and runs
# the other stages only.
#
# Fails (nonzero exit status) if Graphviz dot is missing, if the library is not built or not up
# to date (lake build --no-build), if a step fails, or if a record is invalid. The Lean
# inventory is always regenerated; there is no switch to reuse an old one. After a failed
# record check the remaining steps still run, so that the generated documents show the
# errors, and the script then exits with status 1.
#
# The assumptions ledger: gen_ledger.py names selects the declarations from the records and
# the inventory, AssumptionsLedger.lean prints their elaborated types, and gen_ledger.py
# renders docs/ASSUMPTIONS_LEDGER.md from them and from the hand-written
# data/ledger/entries.json. It fails when an entry is missing or does not match the exported
# signature (a hypothesis without a class, a class for a hypothesis that no longer exists), or
# when the digests an entry records differ from the export (scripts/gen_ledger.py acknowledge
# records them for named declarations; this script never does).
set -u
cd "$(dirname "$0")/.." || exit 2

if [ $# -eq 2 ] && [ "$1" = --pdfs ]; then
  python3 scripts/extract_statements.py index "$2" || exit 1
elif [ $# -ne 0 ]; then
  echo "usage: scripts/run_all.sh [--pdfs <dir-with-the-four-PDFs>]"
  exit 2
fi
command -v dot > /dev/null || { echo "run_all: Graphviz dot is required"; exit 1; }
lake build --no-build IUT Solution > /dev/null 2>&1 ||
  { echo "run_all: the library is not built or not up to date; run lake build first"; exit 1; }
LEAN_DECLARATIONS_OUT=data/lean_declarations.json lake env lean scripts/LeanDeclarations.lean ||
  { echo "run_all: the Lean inventory failed"; exit 1; }
python3 scripts/gen_ledger.py names ||
  { echo "run_all: the ledger selection failed"; exit 1; }
LEDGER_NAMES=data/ledger/names.txt LEDGER_TYPES_OUT=data/ledger/types.jsonl \
  lake env lean scripts/AssumptionsLedger.lean ||
  { echo "run_all: the ledger export failed"; exit 1; }

failed=0
for step in "extract_statements.py merge" build_graph.py dashboard.py gen_docs.py gen_ledger.py; do
  # shellcheck disable=SC2086
  python3 scripts/$step || { echo "run_all: scripts/$step failed"; failed=1; }
done
if [ "$failed" -ne 0 ]; then
  echo "run_all FAILED"
  exit 1
fi
echo "run_all OK"
