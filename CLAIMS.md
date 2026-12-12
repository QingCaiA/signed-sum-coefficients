# Claim-by-claim verification

**All 15 research items below passed Lean 4 kernel replay.** The baseline [ddcc2c7](https://github.com/QingCaiA/signed-sum-coefficients/commit/ddcc2c7c69cb1bc18e180010d330644c2ff11435) contains the original [note](proof.pdf), the English and Chinese summaries and numerical tests. The mathematical claims made in the opening paragraph and both summaries are covered by the same statements as the body. There is no separately claimed counterexample.

[Commands and assumptions](FORMAL.md) · [Checked statements and their axioms](verification/axioms.txt) · [Full kernel replay](verification/run.txt) · [Source hashes](verification/source.sha256)

## Reading the statements

All names below are in the `Signed` namespace. In the note let the number of variables be $d$. The Lean polynomial `Q k` has $k+1$ variables with the first sign fixed positive. The definition `original n` uses the last sign fixed positive on $d=n+3$ variables. The theorem `original_eq` proves the two polynomials identical for every $n\ge 0$. No restriction to a numerical test range is made. Natural-number exponents can be zero.

The expression `idx a` converts a function on a finite index type to a finitely supported vector with the same entries. Both `twice a` and `2 • idx a` represent the actual exponents $2a_i$. The target `answer a` is a coefficient in the original product. The formulas use rational arithmetic. Integrality of the answer follows by mapping the integer polynomial into the rational polynomial ring.

## Verification ledger

Each row is **checked**. Links point to proof sources. The log includes the types inferred by Lean, so the hypotheses and conclusions can also be read independently of this table.

| ID | Claim and scope | Proof entry points |
| --- | --- | --- |
| S1 | pp. 1–2. The sign choices number $2^{d-1}$. Changing the distinguished coordinate reverses $2^{d-2}$ signs. The product is symmetric and even for $d\ge3$. | [original_eq](Signed/Original.lean), [count_factors, count_reversed](Signed/Details.lean), [form_perm, Q_perm](Signed/Product.lean), [form_flip, Q_coeff_odd](Signed/Even.lean) |
| S2 | pp. 1–2. Homogeneous degree, vanishing outside that degree, and specialization to $k\ge3$ retained coordinates giving the power $2^{d-k}$. | [Q_homogeneous](Signed/Product.lean), [answer_wrong_degree](Signed/Consequences.lean), [specialize_zero, drop_many](Signed/Specialize.lean), [compress_power](Signed/Compress.lean) |
| S3 | pp. 1–2. Difference of squares, the three- and four-variable factorizations, and the intermediate pairing and quadratic-form identities. | [Q_two, Q_three, Q_four](Signed/Product.lean), [Q_four_pairing, H_difference](Signed/Details.lean) |
| T1a | pp. 1–2. Step-two factorial conversion, every support of size at most three, and every positive power of the three-variable product. | [stepTwo_rise, Ct_factorial, coeff_Q_two_entries, coeff_Q_three_step](Signed/MainFour.lean), [coeff_support_le_three](Signed/Sparse.lean), [step_ne](Signed/Parameters.lean) |
| T1b | pp. 1–3. The proposed terminating series for every four-entry support. The power theorem allows every positive integer $m$, including four-tuples with zeros. The minimum, all lower parameters and denominators are checked. | [coeff_support_four_min](Signed/Sparse.lean), [coeff_Q_four_min](Signed/MainFour.lean), [hyp_den_ne, hyp_terminates](Signed/Hyper.lean), [lower_nonintegral, series_bound, Ct_ne](Signed/Parameters.lean) |
| B | p. 2. The homogeneous basis, its explicit coefficients in all degrees and the specialization with a zero coordinate. | [coeff_B, coeff_H_pow](Signed/Basis.lean), [basis_identity, B_homogeneous, coeff_B_all](Signed/BasisIdentity.lean) |
| L | p. 3. Rodrigues formula, monicity, Legendre expansion and ladder identity, orthogonality, expansion weights, and the match to the hypergeometric summands. | [rodrigues, B_legendre, legendre_expansion](Signed/Legendre.lean), [integralQ_parts, legendre_orthogonal, parts_ladder](Signed/Orthogonality.lean), [ladder_legendre, u_ratio](Signed/Ladder.lean), [expansion](Signed/Expansion.lean), [Ct_step, hyper_term, hyper_sum](Signed/Hyper.lean) |
| T2 | p. 4. Five-entry convolution for every positive $m$, nonnegative range constraints, kernel symmetry, every permutation, ten-pair averaging and arbitrary support positions. | [Q_five_split, K_coeff, K_swap, coeff_Q_five, Dm_eq_fourValue, fiveValue_perm, coeff_Q_five_average, coeff_Q_support_five](Signed/Five.lean) |
| T3 | p. 4. Vector partitions for all $d\ge3$, all choices of the deleted coordinate and all orders of the others. The empty family, pivot independence and averaging are included. | [mem_families](Signed/Family.lean), [moment](Signed/Moments.lean), [formal_log_coeff](Signed/Logarithm.lean), [Z_coeff](Signed/Multiplicity.lean), [G_coeff, general_coeff](Signed/General.lean), [original_coeff, log_odd, log_stable](Signed/Original.lean), [pivot_independent, pivot_average, answer_pure](Signed/Consequences.lean) |
| E | p. 6. Euler recurrence, constant term one, multinomial weights, integrality and exact division for nonzero total weight. | [g_zero, g_integral, recurrence, recurrence_divides, answer_integral](Signed/Consequences.lean), [W_multinomial](Signed/Moments.lean) |
| V1 | p. 5. Bound for each grouped term with multiplicity factorials, and uniqueness and exact valuation of the one-block term. | [L_valuation, coordinate_estimate, U_bound, family_one_unique, family_term_bound](Signed/Valuation.lean) |
| V2 | p. 5. Nonvanishing and exact valuation for every valid half-exponent vector, including a pure power. | [answer_valuation](Signed/Consequences.lean), [original_support, original_valuation](Signed/Original.lean) |
| V3 | p. 5. Odd denominators after normalization and correct residues when the number of blocks is truncated at $p$ for every $p\ge1$. | [family_term_odd_den, families_precision](Signed/Valuation.lean), [answer_precision](Signed/Consequences.lean) |
| X4 | p. 1. The prefactor $8/3$, the summands $1,-16$, and the two contributions $24-64=-40$. | [interior_parts, interior_pairing](Signed/Details.lean), [first_interior](Signed/Sparse.lean) |
| X5 | pp. 5–6. The four block weights, four group totals, coefficient $-752$, truncation to $4368$ and the residue modulo four. | [example_groups, example_components, example_Q, example_truncation, example_precision](Signed/Example.lean) |

## Correspondence details

- The finite bound on multiplicities is derived from the component sums in `mem_families`. The index type `Blocks α` contains every nonzero vector bounded by $\alpha$ exactly once. Each multiplicity has an explicit factorial denominator.
- For five variables the chosen pair occupies the **first** two coordinates in Lean. `validSplits` filters both triple degrees before natural subtraction. `pairOrder_first` and `tenPairs_card` certify the actual ten unordered choices.
- Every formal logarithm coefficient is computed by a finite Taylor sum. `log_stable` proves independence of larger cutoffs. The product formula follows by equating Euler derivatives on a finite coefficient box and proving uniqueness there, with no convergence assumption.
- Orthogonality uses rational polynomials and the difference of a polynomial antiderivative at $1$ and $-1$. The formalization proves the antiderivative property and integration by parts. The expansion also has a direct algebraic proof. There is no claim here about a separate implementation of integration for general real functions.
- `BinaryPrecision` is defined on reduced rational numbers. It asserts odd denominators for both normalized quantities and their difference, and divisibility of the difference numerator by $2^p$. The verified theorem also handles $p=0$.

## Literature note on page 6

The [binary group determinant](Signed/Determinant.lean) specializes the matrix at the identity and coordinate directions. `binaryGroup_diagonalization` and `binaryGroup_det` prove the character calculation. The [labelled coefficient calculation](Signed/Labelled.lean) proves `binary_vectors_zero` and `labelled_valuation`. These recover the precise specialization used in the literature note. The cited theorems about arbitrary group determinants remain external references. No general group determinant theorem is assumed by the signed-sum proofs.

The Python run counts are empirical reports. The research claims above concern the mathematics, not the implementation of Python or the history of the problem. No priority or peer-review claim follows from the kernel checks.
