# Changes relative to the first edition

[Reference text](https://doi.org/10.5281/zenodo.25572690). The source PDF has SHA-256 `2a5e8d8c41a49cdabae03244be7546eed8904a85f1ab3c3a805e64e7214f8965`.

## Divisor sums in §5

The proof of (5.1) uses the first moment of the gcd itself. For any set of positive moduli bounded by $X$ and any nonzero integer $j$, the sum of $(a,j)$ is at most $X\tau(|j|)$. Restricting the moduli costs nothing. Taking square roots inside the sum gives the bound used in the paper.

## External estimates

The twelve finite checks supplied with the paper have been ported from Lean 4.35.0. The proof of the prime Weil bound comes from the Weil Bounds Toolkit, originally on Lean 4.34.0. Its squarefree estimate assumes a unit coefficient. In (6.2) one needs to account for repeated prime factors and nonunit coefficients. The distinction matters in using this library.

The P1 files supply an elementary proof of the subpolynomial divisor bound. All ported files retain their original attribution. See [NOTICE](../NOTICE).
