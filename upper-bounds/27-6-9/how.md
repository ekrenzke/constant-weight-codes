# A(27,6,9) ≤ 23535

Lean proof using `LiftTri.step` from [24-6-6](../24-6-6/how.md),
where 2daa138 proves the first bound by a leave-graph argument at 23-6-5
followed by Johnson. Each further step bounds the size of each point
link by the preceding bound, sums, then divides by the weight.

- Johnson1 from 24-6-6 to 25-6-7: `floor(25·676/7) = 2414`.
- Johnson1 from 25-6-7 to 26-6-8: `floor(26·2414/8) = 7845`.
- Johnson1 from 26-6-8 to 27-6-9: `floor(27·7845/9) = 23535`.
