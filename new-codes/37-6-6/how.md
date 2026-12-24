### Five-point extension of a binary affine core

On 32 coordinates indexed by F2^5 take translations together with an
order-5 linear map (multiplication by 8 on the low four bits in GF(16)
mod x^4+x+1). Cycle five new coordinates by this map; translations
leave them fixed. `fc37in` lists the generators in zero-based image
notation. `make` closes the orbit representatives (decimal bit masks,
LSB first) under the resulting order-160 group.

I tried this action among a batch of short orbit searches including
larger normalizers, after low returns with cyclic/affine groups on 37
and lifting the strong PSL2(11) construction from 36. A direct search
is difficult because of many small orbits. Instead, phase one `fc32`
collects compatible sets of eight or more full orbits on just 32
coordinates (branch on a pair, prune some equivalent roots using field
multipliers and Frobenius). Alone they only got to 1504 vs 1643.
Phase two `exact` searches for **eight more** full orbits, this time
meeting the extra coordinates once apiece; i.e. we deliberately try
extending cores well below the record. Then attach affine planes (and
all translates) to pairs of extras. The plane orbits have size 40 and
split into two classes according to the cyclic distance of the pair.
Search for cliques of size 8 or 9 in each class compatible with the
first 16 full orbits and join compatible cliques. An initial greedy
plane packing got 3200; this gives 3240 = 16*160 + 17*40. At each
stage edges mean no shared four-set between different words in the
union, including within orbits when generating vertices.

Search commands (g++ C++17 with -O3 -march=native):

```
./fc32 0 500 8 1270 X <f32x >cores
cat fc37in cores | ./exact 1280 500 >log
tail -1 log | cut -d: -f2 >orbits
```

Finally add a single word containing all five extras and the zero
vector. It intersects every orbit word in at most 3 positions, so
we get 3241. The lift to 38 and an earlier version of
the lift to 39 used the 3240 before this step. The current 39 code
instead uses a separate order-224 group starting from 32 points.
