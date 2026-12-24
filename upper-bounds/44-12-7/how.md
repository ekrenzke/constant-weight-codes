# A(44,12,7) ≤ 38

This meets 38, the known lower bound. The live Andw.html table checked
on this run lists 38–44 (weight 7, distance 12); our previous upper
bound here was 40. No other table entry is assumed by this proof.

## Counting (S44Geo)

Suppose we have 39 seven-sets with no repeated pair. Degrees are at
most seven; some point x has degree seven by the total 273. Its blocks
partition 42 other points into seven groups of six; y is the sole
point not joined to x. Each block missing x and y must be a transversal
of those groups. We therefore have at least 25 strings on seven
positions with six possible symbols per position, agreeing pairwise
in at most one position.

We prove below that in any 25 such strings each position has frequencies
5,4,4,4,4,4. There cannot be 26 strings: deleting one containing any
given symbol at a position would still leave frequency at least four,
forcing 30 strings. Thus there are exactly 25, and y has degree seven.
Each point other than x,y occurs at least four times in the strings,
plus once each with x,y. All degrees are therefore six or seven.
This makes 273 − 44·6 = 9 points of degree seven. Impossible: they come
in pairs x,y.

## The string calculation (S44End)

It suffices to rule out a frequency ≥6 and two frequencies 5 at the
same position. The first reduces to 19 permutations on six letters;
see bounds/lean/NoBig44.md for that proof.

In the second case, delete that position. Each class of five supplies
five rows with no agreement. In each remaining position label the
symbols 1,…,5 by the rows of the first class, 0 for the missing symbol.
Do the same for the second class. The change of labeling gives a
permutation per position. No ordered pair of nonzero labels can occur
twice. This is the `Latin` predicate, weaker than requiring an ordinary
Latin square. Normalize and enumerate these arrays, leaving 793 cases
(see experiments/1f0cdf9/latin.md for the pruning argument).

The other 15 strings must avoid repeated nonzero labels in either
labeling. They still agree pairwise at most once. Moreover the four
remaining classes have total size 15, each at most five, so at least
two have size ≥4. Thus we can require two disjoint groups of four
whose members have no agreement within a group (Reduce44).

For each array, Enum44 checks a list of candidate strings via bitsets
on all 6^6 possible rows, verifying coverage by the supplied 36 masks
(one per position/label combination, each containing up to 400 vertices).
Adj44 constructs two neighborhoods of each vertex: agreement zero or
agreement at most one. TestSound44 proves completeness of selecting
two groups of four under both constraints, then seven further vertices
under the latter alone. Within each group enumerate in increasing index
order; put the group with smaller minimum first. No such choice exists
in any of the 793 checks (`decide +kernel`).

## Rechecking

With Mathlib and CWBounds on LEAN_PATH, use `bash recheck.sh` here.
It writes .olean files in bounds/lean. Equivalently, there compile
the following modules to .olean in order (`lean -j1 -s131072 NAME.lean
-o NAME.olean`, current directory on LEAN_PATH):

```
Interface44 S44Geo
Search33 NoBigFrom44 Clique44 Split44M Canon44 Finish44 Adj44_1 Adj44_2 Adj44_3 Adj44_4 NoBig44
Reduce44 Normalize44 Reps44 Prune44 Go44 Digits44 Sound44 Latin44_0 Latin44_1 Classify44
Cells44 Enum44 Adj44 AdjSound44 Test44 AB44 Fast44 Fast244 TestSound44 Check44
Cases44_0 Cases44_32 ... Cases44_768   (step 32; independent)
Verified44 S44End
```

Then check proof.lean here against that directory. Allow ample memory
and time; use one Lean job per batch. The certificates are included.
Optional regeneration of Cases44_* and Verified44: run `python3 generate.py`
in experiments/7be4875 (reads xs there); counts.cpp is a stand-alone
exploratory search taking the same xs on stdin, not needed for verification.
