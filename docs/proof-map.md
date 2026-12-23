# Proof map

The [specification](../NumeratorsChallenge.lean) gives all definitions and theorem statements without importing this development. The [solution](../NumeratorsSolution.lean) uses the [library definitions](../FreeNumerator/Statements.lean) and proofs. The [axiom audit](../scripts/Audit.lean) covers every row. The twelve [preliminary checks](../FreeNumerator/Seed.lean) in the original supplement are separate from these targets.

The eleven numbered results have more than eleven rows because Theorems 1.2 and 12.1 each have two parts. Further rows give the local term and examples, supporting estimates and extensions. The order follows the [comparison manifest](../comparator.json).

| Paper | Statement | Proof and implementation |
| --- | --- | --- |
| 1.1 | [balanced](../NumeratorsChallenge.lean#L729) | [proof](../NumeratorsSolution.lean#L37) · [Balanced.thm_1_1](../FreeNumerator/Balanced.lean#L41) |
| §1 | [modulus_three](../NumeratorsChallenge.lean#L735) | [proof](../NumeratorsSolution.lean#L44) · [ModThree.at_three](../FreeNumerator/ModThree.lean#L77) |
| (1.2) | [unique_fraction](../NumeratorsChallenge.lean#L741) | [proof](../NumeratorsSolution.lean#L51) · [Nearby.close_unique](../FreeNumerator/Nearby.lean#L51) |
| (1.2) | [no_fraction](../NumeratorsChallenge.lean#L745) | [proof](../NumeratorsSolution.lean#L56) · [Correction.local_empty](../FreeNumerator/Correction.lean#L38) |
| (1.2) | [local_index](../NumeratorsChallenge.lean#L749) | [proof](../NumeratorsSolution.lean#L61) · [Correction.local_single](../FreeNumerator/Correction.lean#L20) |
| (1.3) | [local_term](../NumeratorsChallenge.lean#L754) | [proof](../NumeratorsSolution.lean#L67) · [Correction.local_explicit](../FreeNumerator/Correction.lean#L50) |
| §1 | [zero_twist](../NumeratorsChallenge.lean#L761) | [proof](../NumeratorsSolution.lean#L75) · [Correction.local_zero](../FreeNumerator/Correction.lean#L62) |
| §1 | [prime_moduli](../NumeratorsChallenge.lean#L765) | [proof](../NumeratorsSolution.lean#L80) · [LocalPrime.local_prime](../FreeNumerator/LocalPrime.lean#L24) |
| 1.2(i) | [triangle](../NumeratorsChallenge.lean#L769) | [proof](../NumeratorsSolution.lean#L85) · [Supremum.thm_1_2_i](../FreeNumerator/Supremum.lean#L78) |
| 1.2(ii) | [cumulative_bound](../NumeratorsChallenge.lean#L776) | [proof](../NumeratorsSolution.lean#L93) · [Totals.thm_1_2_ii](../FreeNumerator/Totals.lean#L88) |
| §1, §10 | [long_interval](../NumeratorsChallenge.lean#L784) | [proof](../NumeratorsSolution.lean#L102) · [Untwisted.untwisted](../FreeNumerator/Untwisted.lean#L19) |
| 2.1 | [free_numerator](../NumeratorsChallenge.lean#L794) | [proof](../NumeratorsSolution.lean#L113) · [Free.thm_2_1](../FreeNumerator/Free.lean#L49) |
| §2 | [denominator_loss](../NumeratorsChallenge.lean#L800) | [proof](../NumeratorsSolution.lean#L120) · [DenominatorSharp.denominator_lower](../FreeNumerator/DenominatorSharp.lean#L65) |
| 2.2 | [frequency_blocks](../NumeratorsChallenge.lean#L805) | [proof](../NumeratorsSolution.lean#L126) · [Blocks.prop_2_2](../FreeNumerator/Blocks.lean#L49) |
| 5.1 | [remove_roots](../NumeratorsChallenge.lean#L814) | [proof](../NumeratorsSolution.lean#L136) · [RootRemoval.lemma_5_1](../FreeNumerator/RootRemoval.lean#L18) |
| 5.2 | [count_lists](../NumeratorsChallenge.lean#L825) | [proof](../NumeratorsSolution.lean#L148) · [Coincidences.lemma_5_2](../FreeNumerator/Coincidences.lean#L88) |
| (6.2) | [complete_sum](../NumeratorsChallenge.lean#L836) | [proof](../NumeratorsSolution.lean#L160) · [Estermann.estermann](../FreeNumerator/Estermann.lean#L44) |
| 6.1 | [fourth_moment](../NumeratorsChallenge.lean#L841) | [proof](../NumeratorsSolution.lean#L166) · [Parseval.lemma_6_1_integral](../FreeNumerator/Parseval.lean#L65) |
| 11.1 | [transfer](../NumeratorsChallenge.lean#L851) | [proof](../NumeratorsSolution.lean#L177) · [Conductors.prop_11_1](../FreeNumerator/Conductors.lean#L47) |
| §11 | [balanced_cost](../NumeratorsChallenge.lean#L860) | [proof](../NumeratorsSolution.lean#L187) · [TailExample.balanced_term](../FreeNumerator/TailExample.lean#L18) |
| §11 | [remaining_frequencies](../NumeratorsChallenge.lean#L864) | [proof](../NumeratorsSolution.lean#L192) · [TailExample.balanced_tail](../FreeNumerator/TailExample.lean#L37) |
| §12 | [fourier_inversion](../NumeratorsChallenge.lean#L873) | [proof](../NumeratorsSolution.lean#L202) · [FourierGrid.fourier_l1](../FreeNumerator/FourierGrid.lean#L80) |
| 12.1 | [fourier_weights](../NumeratorsChallenge.lean#L877) | [proof](../NumeratorsSolution.lean#L207) · [WeightCut.thm_12_1_cut](../FreeNumerator/WeightCut.lean#L101) |
| 12.1 | [restoration](../NumeratorsChallenge.lean#L885) | [proof](../NumeratorsSolution.lean#L216) · [Weights.thm_12_1_sw](../FreeNumerator/Weights.lean#L30) |
| §12 | [conductor_loss](../NumeratorsChallenge.lean#L893) | [proof](../NumeratorsSolution.lean#L225) · [Sharpness.sharpness](../FreeNumerator/Sharpness.lean#L27) |
| 12.2 | [converse](../NumeratorsChallenge.lean#L902) | [proof](../NumeratorsSolution.lean#L235) · [Converse.cor_12_2](../FreeNumerator/Converse.lean#L101) |
| §13 | [prime_identity](../NumeratorsChallenge.lean#L913) | [proof](../NumeratorsSolution.lean#L247) · [PrimeIdentity.identity](../FreeNumerator/PrimeIdentity.lean#L81) |
| §13 | [free_factor_rate](../NumeratorsChallenge.lean#L918) | [proof](../NumeratorsSolution.lean#L253) · [Primes.quantitative](../FreeNumerator/Primes.lean#L35) |
| 13.1 | [long_free_factors](../NumeratorsChallenge.lean#L922) | [proof](../NumeratorsSolution.lean#L258) · [Primes.cor_13_1](../FreeNumerator/Primes.lean#L53) |

## Guide to the proofs

1. [Common factors](../FreeNumerator/Common.lean), [spacing](../FreeNumerator/Sites.lean) and [sampling](../FreeNumerator/Sampling.lean) separate the two moduli in the amplified sum. The [sparse vector argument](../FreeNumerator/Energy.lean) counts coincidences at an exceptional root. [Completion](../FreeNumerator/CompletedRow.lean) treats the remaining rows.
2. [Off-diagonal estimates](../FreeNumerator/OffSum.lean) and [amplification](../FreeNumerator/Amplify.lean) prove the block bound. The [additive sieve](../FreeNumerator/UnitSieve.lean) complements it for units. The [lift](../FreeNumerator/Descent.lean) covers every reduced denominator.
3. [Local expansion](../FreeNumerator/Expansion.lean), [signed blocks](../FreeNumerator/ToBlock.lean) and [short rectangles](../FreeNumerator/Shorter.lean) give the phase estimates. [Disjoint intervals](../FreeNumerator/Separate.lean) and [prefix bisection](../FreeNumerator/Bisection.lean) give the moving boundary.
4. [Induced characters](../FreeNumerator/Induced.lean) and [additive leakage](../FreeNumerator/Leak.lean) relate the two cutoffs. The [exact mesh](../FreeNumerator/ExactMesh.lean) works for general weights. [Restoration](../FreeNumerator/Restoration.lean) and [rational tests](../FreeNumerator/Probe.lean) handle small conductors in both directions.
5. The [dyadic identity](../FreeNumerator/PrimeBoxes.lean), [coefficient estimates](../FreeNumerator/BoxBounds.lean) and [direct estimate](../FreeNumerator/DirectEstimate.lean) yield the last application.

See [changes from the article](changes.md) for proof details and the exact scope of the improvements.
