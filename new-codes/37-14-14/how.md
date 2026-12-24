The live table has 396 at both 36 and 37 (weight and distance 14).
I first tried to *find* a code of size 396 at 36. The numbers in the
table suggested coordinate transitivity: 396 is a multiple of 36,
and deleting a column and keeping the rows with zero there would
leave exactly 242, also the size listed at length 35. After trying
groups acting on three 11- or 12-point sets without success I tried
PSL(2,8) on unordered pairs of the nine points of its projective line.
This worked! I enumerated candidate short orbits via subsets fixed by
prime-order elements, checked each orbit for internal compatibility
and found a clique of compatible orbits of sizes 252,72,36,36. This
search used no external code words.

Then I adapted d0a31f6's point replacement trick. Enumerate 14-subsets
of the old points up to the group, keeping those meeting each word in
at most eight points and at most 25 words in eight. Choose two of these
candidates (including translates) meeting in at most seven points. For
each existing word X meeting either candidate in eight, choose a point
of X also in each candidate it meets in eight, to replace by the new
point. This fixes all candidate/old intersections. Two changed words
X and Y gain one common point; if they previously met in seven, at
least one must replace a point in their intersection. These binary
constraints are solved by backtracking with arc propagation and
smallest-domain first. The first successful pair changed 37 words.
`make` reruns that search for the chosen pair and expands the orbits.

To reproduce the exploration (GNU C++17, Python 3.10+):

```
g++ -O3 -march=native grpt.cpp -o findbase
python3 base.py group | ./findbase 12000  # seeds used by base.py
g++ -O3 -march=native census.cpp -o census
python3 base.py | ./census > candidates
python3 expand.py > input
g++ -O3 -march=native lift.cpp -o lift
./lift < input  # stderr lists successes, use the first pair in make
```

The last step also looks for triples, with a budget of 500 recursion
nodes per CSP. The search is heuristic, not an upper bound.
