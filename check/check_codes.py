#!/usr/bin/env python3
"""Check every code in new-codes/: n, d, w from new-codes.tsv; each word a 0/1 string of length n and weight w;
all words distinct; every two words at distance >= d; size = the new lower bound in the table.
Two words of weight w are at distance 2(w - shared ones), so distance >= d means no t = w - d/2 + 1 positions
are ones in two words: each t-set of ones may occur in only one word.
usage: python3 check/check_codes.py   (from the repository root)"""
import sys
from itertools import combinations
bad = 0
rows = [l.rstrip('\n').split('\t') for l in open('new-codes.tsv')][1:]
for r in rows:
    n, d, w, size, path = int(r[0]), int(r[1]), int(r[2]), int(r[4]), r[6]
    words = [l.strip() for l in open(path) if l.strip()]
    ok = d % 2 == 0 and len(words) == size and len(set(words)) == len(words)
    ok = ok and all(len(x) == n and set(x) <= {'0', '1'} and x.count('1') == w for x in words)
    if ok:
        t, seen = w - d // 2 + 1, set()
        for x in words:
            ones = [i for i, c in enumerate(x) if c == '1']
            for s in combinations(ones, t):
                if s in seen:
                    ok = False
                    break
                seen.add(s)
            if not ok:
                break
    print(f'{n}-{d}-{w}\t{len(words)}\t{"OK" if ok else "FAIL"}', flush=True)
    bad += not ok
print('all codes pass' if not bad else f'{bad} codes FAIL')
sys.exit(1 if bad else 0)
