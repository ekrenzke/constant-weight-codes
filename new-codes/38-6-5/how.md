### Ten translation orbits, six partial spreads, then break symmetry

A triple in F₂⁵ determines a line `{x,y,x+y}` of PG(4,2), its three
nonzero differences. The 32 translates of that triple are exactly all
triples of that type: no nonzero translation fixes an odd set. The 155
lines are therefore the right resources to keep disjoint.

* Choose ten 5-point seeds whose 100 triples all have different lines.
  Develop by translation to get **320** words. Insist that each of the
  first five seeds has a pair of difference 1 (points are integers,
  addition is XOR). Each such pair accounts for three lines through 1,
  so among the remaining 55 lines none contains 1.
* With one new position as a label, any remaining line L supplies eight
  words: the label joined to a coset of the plane L ∪ {0}. These use
  exactly the old triples of type L. For a given label the lines chosen
  must be disjoint as sets of directions (a partial spread), to avoid
  repeating a label with an old pair. Different labels just need distinct
  lines. Find four spreads of size 9 and two of size 8, all line-disjoint,
  for **416** words.
* Each of the 20 triples of labels can be paired with two old points
  whose difference is unused by all three spreads. Difference 1 always
  works as a direction, but has only 16 pairs. Try triples with more
  choices first, prefer larger differences, and reject any collision on
  three positions with an earlier choice. Here this fills all **20**.

The starting idea was to explain translation-invariant completions of a
320-word core from an affine order-160 action. That search gave 729. More
flexible cores were needed, so I sampled translation orbits directly.
`seeds.py` keeps one representative per ten lines. The randomized greedy
score favors directions used less often, with an increasing penalty for
high multiplicity. Try all options for seed ten. A direction used in h
seeds has 15−3h lines left and can occur in at most six colored lines, so
skip instances where the sum of max(0,3−h) exceeds 3 (we may leave three
lines uncolored). Exhaustively enumerate 8- and 9-spreads and try four
9-spreads first. `make` reruns the successful search with a fixed RNG.

Without forcing any direction I also got 53 colored lines, but not 54,
and too few extra words by that route. With direction 1 forced out,
even 53 was elusive. The extra 20 words make up for this.
