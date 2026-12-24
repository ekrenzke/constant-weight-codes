### A(62,12,7) ≥ 83

Start with my [length 61 packing](../61-12-7/how.md) of size 82. Append zero to each word. The next step cannot simply be adding another word: the graph of unused pairs on the original 61 points has clique number five. Instead replace four blocks with five. Number points from zero. Add the block {24,25,34,35,51,52,53}. Four of its pairs were already used; in each of those four old blocks, replace one endpoint by the new point 61 as in `make`. These changed blocks meet pairwise only in point 61; replacing an old point with 61 can't increase intersections with the unchanged blocks. Thus no pair is repeated.

I tried group actions directly at length 62, then switched to local trades. `trade.cpp` indexes possible new blocks by their conflicts (old blocks sharing at least two points). Enumerate sets T of d old blocks to delete. Focus on T covered by candidate conflict masks of sizes 2 through d contained in T, then look for a clique of d+1 compatible candidates with no conflicts outside T, allowing single conflicts too. I used d up to five. Found a trade at four. A further search of this kind up to six deletions did not give 84.

```
g++ -O3 -std=c++17 trade.cpp -o trade
../61-12-7/make | ./trade 62 5
```

The search prints the zero-based indices to delete in the length-61 code and decimal masks of the new blocks (bit i = point i). `make` uses the resulting trade without searching. See the sibling directory `../61-12-7/` for my base-code generation and search.
