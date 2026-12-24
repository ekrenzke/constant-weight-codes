Assume 93 words on 31 points; each word has 9 points, intersections o of distinct words are at most 3. Work with ordered pairs. For a point i let rᵢ count words through it; let pᵢⱼ count words containing both points (so pᵢᵢ=rᵢ). Then ∑rᵢ=837, ∑ⱼ pᵢⱼ=9rᵢ. For i≠j we have pᵢⱼ≤8: if nine words share these two points their remaining incidences s on 29 points have ∑s=63 and ∑s²≤63+9·8=135, contradicting ∑(s−2)(s−3)≥0. Thus 8rᵢ≤8·30.

For each word X put t=∑ᵢ∈X (rᵢ−27)=∑Y o(X,Y)−243. Let d and x count words meeting X in 0 and 1 point respectively.

* d≤8. Otherwise for nine disjoint-from-X words, the incidences s outside X satisfy ∑s=81, ∑s²≤81+3·9·8, contradicting ∑(s−3)(s−4)≥0.
* If d=8 then x≤4. Write s for the incidences of those eight words on the 22 outside points. Suppose b counts incidences there of five words meeting X once each. Then ∑s=72, ∑s²≤240, ∑b=40, ∑b²≤100, ∑sb≤120. Thus z=2s+b satisfies ∑z=184 and ∑z²≤1540, contradicting ∑(z−8)(z−9)≥0. This weighted Plotkin cut is essential for controlling the extreme shell profiles.
* For Q(o)=o²−4o, checking o=0,1,2,3,9 gives ∑Y Q(o(X,Y))≤−231+3d and ∑Y Q=t−273+6d+2x. Thus ∑Y Q≤−210+0.03t²: immediate if d≤7; for d=8 take 40% of the bound −207 and 60% of t−217, then use (t−10)²≥0.

The last step is a small LP dual certificate (found by optimizing over the numbers of point pairs of every possible type (rᵢ,rⱼ,pᵢⱼ), with the known row sums). Set δ=r−27, ε=u−27. Define

 F(r,u,p) = 100(300δ²+3rδ²+90pδε) + a(r)(30p−8r) + b(r)(30ε+δ) − 300000(p−7)(p−8).

Use the two integer tables a,b in solution.lean. For 0≤r,u≤30 and 0≤p≤8 check F(r,u,p)+F(u,r,p)≤59999 by direct enumeration (kernel checked). Summing F on ordered distinct pairs i,j at (rᵢ,rⱼ,pᵢⱼ) therefore gives strictly less than 30000·930. The terms in a,b sum to zero. Using ∑pᵢⱼ²=∑o², ∑rᵢ²=∑o and ∑pᵢⱼδᵢδⱼ=∑t² (all pairs, diagonals included), expansion gives the sum of F as

 300000(−∑Q − 42·837 + 507·31 + 0.03∑t²) ≥ 300000·93,

a contradiction.
