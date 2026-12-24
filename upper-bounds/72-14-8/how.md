# A(72,14,8) ≤ 89

At 90 words every point occurs ten times and misses exactly one other
point, its mate. In the graph of disjoint words, counts of common
neighbors and mate incidences force a clique of seven. Choose one
minimizing the number of mates left uncovered for a member. Its other
six vertices leave eleven neighbors of that member. If these eleven
contain no six-clique, the tight case has 29 edges. The five cliques
found in Finish72 cover every vertex twice except one. Their attachment
bounds allow at most eleven edges back to the original six, but there
are twelve. This resolves the exceptional case without a graph search.

The two groups of six leave five neighbors. Counting their attachments
forces an eight-clique, and the analogous argument gives nine. This
parallel class forces closure under taking mates. Pairing words with
their mates yields the 45 edges of a complete graph on ten vertices,
with 36 covers indexed by point pairs. A signed sum over edge subsets
contradicts the intersection counts: toggling a cover meeting a subset
evenly cancels its sign, while subsets meeting every cover oddly have
positive sign and the total sum is negative.

All helper files are in `asks/1/bounds/lean`. From that directory in a
Lean 4.36.0 Mathlib environment, run:

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in CWBounds Wedge72 Dense72 Cover72 Base72 Apply72 Seven72 Gap72 \
  Charge72 Cross72 Eight72 Tail72 Join72 Parallel72 Four72 Sparse72 Few72 \
  Eleven72 Local72 Sign72 Gram72 Groups72 Pair72 Mate72 Reduce72 Assemble72 \
  Exterior72 Attach72 CommonCenter72 SixFour72 Finish72; do
  lean -j1 -o "$out/$m.olean" "$m.lean"
done
lean -j1 ../../limits/72-14-8/Solution.lean
```

`#print axioms solution` reports only `propext`, `Classical.choice`, and `Quot.sound`.
