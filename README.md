# Kloosterman fractions with a free numerator and convolutions in arbitrary residue classes

**[Brice Pouly](https://orcid.org/0009-0008-8491-2467)** · [Article, v1](https://doi.org/10.5281/zenodo.25572690) · **Lean 4.37.1** · **Mathlib 4.37.1**

The main problem is to choose a residue class separately for each modulus in a convolution of two variables. At equal lengths the proposed level is $35/69 = 1/2+1/138$. The numerator in the auxiliary Kloosterman fractions can also vary with the modulus.

**Work in progress.** [The proof map](docs/proof-map.md) distinguishes checked results from open steps. [The change log](docs/changes.md) records proof choices, improvements and corrections. One Palomar submission is planned when the entire proof has been checked.

## Building the proofs

```sh
lake exe cache get
lake build
```

The root module is [FreeNumerator.lean](FreeNumerator.lean). See [NOTICE](NOTICE) for authorship, upstream proofs and licensing, including the CC BY 4.0 preliminary checks.
