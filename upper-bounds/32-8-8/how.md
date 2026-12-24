# A(32,8,8) ≤ 3364

Lean proof, starting with the ternary relations argument for 29-8-5 (see `../29-8-5/how.md`). The following Johnson steps use `CWJohnson` from 76d5eda in this project:

- 30-8-6, Johnson1 from 29-8-5: `floor(30·38/6)=190`.
- 31-8-7, Johnson1 from 30-8-6: `floor(31·190/7)=841`.
- 32-8-8, Johnson1 from 31-8-7: `floor(32·841/8)=3364`.

Use `./check` here to compile the modules from `../../bounds/lean/` and check `solution.lean`.
