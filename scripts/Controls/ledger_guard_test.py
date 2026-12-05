#!/usr/bin/env python3
# Untrusted helper script for the IUT Lean library.
# Regression test of the change guard of the assumptions ledger (scripts/gen_ledger.py): an
# entry of data/ledger/entries.json must stop passing the check when what it was read against
# changes. The test reads the committed export data/ledger/types.jsonl, the entries, the
# curated records and data/lean_declarations.json, records in memory the digests of the
# current export in every entry (what `gen_ledger.py acknowledge` writes), and then changes
# copies of the export in memory:
#   1. the type of a classified hypothesis changes under the same name (hC of
#      IUT.PaperIV.Theorem1_10.final_inequality becomes False): the check must name the
#      declaration and hC;
#   2. the body of a named proposition changes (IUT.PaperIII.Corollary312.Conclusion as the
#      export of IUT.PaperIII.Corollary312.conclusion_of_constantForm unfolds it): the check
#      must name the declaration and the proposition;
#   3. a proposition binder hExtra is added to final_inequality: the check must still report
#      that it has no class.
# The unchanged copy must give no error about a digest. Nothing is written: no Lean file and
# no file of the tree is changed.
# Run from the repository root: python3 -I scripts/Controls/ledger_guard_test.py
# Requires: Python 3 standard library. Exit status: 0 when every case behaves as stated, 1
# otherwise. License: GPL 3, same as the repository.

import copy
import sys
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import gen_ledger as g  # noqa: E402

FINAL = 'IUT.PaperIV.Theorem1_10.final_inequality'
CONST = 'IUT.PaperIII.Corollary312.conclusion_of_constantForm'
PROP = 'IUT.PaperIII.Corollary312.Conclusion'


def setup():
    recs = g.load_records(ROOT)
    inventory = g.load_json(ROOT / 'data' / 'lean_declarations.json')
    decls = {d['name']: d for d in inventory['declarations']}
    main, sup = g.select(recs, inventory)
    types = g.load_types(ROOT / 'data' / 'ledger' / 'types.jsonl')
    entries = g.load_json(ROOT / 'data' / 'ledger' / 'entries.json')
    now = g.stamp(ROOT)
    for n, e in entries.items():
        if n in types and not types[n].get('missing'):
            e['digest'] = dict(now, **g.digests(types[n]))
    return main, sup, types, entries, decls, now


def errors(state, types):
    main, sup, _, entries, decls, now = state
    return g.entry_errors(main, sup, types, entries, decls, now)


def binder(t, name):
    return next(b for b in t['binders'] if b['name'] == name)


def main():
    state = setup()
    types = state[2]
    base = errors(state, types)
    failures = []

    def expect(case, got, *words):
        new = [e for e in got if e not in base and all(w in e for w in words)]
        print(f'{case}: ' + ('ok: ' + new[0] if new
                              else 'FAILED, no error with ' + ', '.join(words)))
        if not new:
            failures.append(case)

    stale = [e for e in base if 'digest' in e or 'since the entry was read' in e]
    print('unchanged export: ' + ('ok, no digest error' if not stale else 'FAILED: ' + stale[0]))
    if stale:
        failures.append('unchanged export')

    t1 = copy.deepcopy(types)
    b = binder(t1[FINAL], 'hC')
    b['type'], b['head'] = 'False', 'False'
    t1[FINAL]['type_explicit'] = t1[FINAL]['type_explicit'].replace('hC :', 'hC : False ∧', 1)
    expect('changed hypothesis type', errors(state, t1), FINAL, 'hypothesis hC', 'changed')

    t2 = copy.deepcopy(types)
    p = next(p for p in t2[CONST]['propositions'] if p['name'] == PROP)
    p['value'] = 'False'
    expect('changed proposition body', errors(state, t2), CONST, PROP, 'changed')

    t3 = copy.deepcopy(types)
    t3[FINAL]['binders'].append(dict(name='hExtra', bracket='explicit', type='True',
                                     is_prop=True, is_class=False, head='True'))
    expect('added binder', errors(state, t3), FINAL, 'hExtra has no class')

    if failures:
        sys.exit('ledger_guard_test: failed: ' + ', '.join(failures))
    print('ledger_guard_test: all cases behave as stated')


if __name__ == '__main__':
    main()
