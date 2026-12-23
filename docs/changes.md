# Changes relative to the first edition

[Reference text](https://doi.org/10.5281/zenodo.25572690). The source PDF has SHA-256 `2a5e8d8c41a49cdabae03244be7546eed8904a85f1ab3c3a805e64e7214f8965`.

## Divisor sums in §5

The proof of (5.1) uses the first moment of the gcd itself. For any set of positive moduli bounded by $X$ and any nonzero integer $j$, the sum of $(a,j)$ is at most $X\tau(|j|)$. Restricting the moduli costs nothing. Taking square roots inside the sum gives the bound used in the paper.

## External estimates

The twelve finite checks supplied with the paper have been ported from Lean 4.35.0. The proof of the prime Weil bound comes from the Weil Bounds Toolkit, originally on Lean 4.34.0. Its squarefree estimate assumes a unit coefficient. In (6.2) one needs to account for repeated prime factors and nonunit coefficients. The distinction matters in using this library.

The P1 files supply an elementary proof of the subpolynomial divisor bound. All ported files retain their original attribution. See [NOTICE](../NOTICE).

## Lemma 5.1

The selection quantifier covers *every* way to break ties among largest classes. The finite estimate permits arbitrary subsets of positive moduli, repeated indices and zero leading coefficients if a class is defined by a vanishing determinant. For nonzero leading coefficients these are the rational root classes of the paper. The final statement permits any fixed polynomial degree and bounds the size of the selected list separately.

## Shared primes in §7

For an integer $i>0$ the count of positive $j\le X$ with every prime factor dividing $i$ is at most $X^{1/k}\tau(i^k)$, for every positive integer $k$. Indeed write $j=b^k d$ by removing prime kth powers while possible. Then $d\mid i^k$. This finite bound replaces the Euler product in the proof of (7.2), even allowing proper subsets of the prime support.
