# Formal verification ledger

Baseline [ddcc2c7](https://github.com/QingCaiA/signed-sum-coefficients/commit/ddcc2c7c69cb1bc18e180010d330644c2ff11435) contains the informal six-page note, its two summaries and numerical tests. This ledger distinguishes proof obligations from kernel-checked results. The publication history is retained. Until marked as verified with a declaration and audit, the claims below are pending.

| ID | Mathematical claim and scope | Source | Kernel status |
| --- | --- | --- | --- |
| S1 | Sign product, change of distinguished positive coordinate, permutation invariance and evenness, all n ≥ 3 | pp. 1–2, both summaries | Pending |
| S2 | Homogeneous degree, coefficient at a wrong degree is zero, setting unused variables to zero gives the indicated power of the smaller product | pp. 1–2, calculator notes | Pending |
| S3 | Difference of squares, cubic and quartic specializations in squared variables, and pairing of factors | pp. 1–2, Chinese introduction | Pending |
| T1a | Step-two factorial conversion, one to three positive entries, including all powers of the three-variable product | pp. 1–2 | Pending |
| T1b | Four-entry terminating series with the stated parameters and range, all powers m ≥ 1 including entries equal to zero | pp. 1–3, both summaries | Pending |
| B | Formula for each coefficient of the homogeneous basis and its expansion in H and P | p. 2 | Pending |
| L | Legendre change of basis and expansion coefficients, including the ratio that identifies the hypergeometric summands | p. 3 | Pending |
| T2 | Five-entry convolution for every m ≥ 1, range constraints, arbitrary pair, kernel symmetry and averaging | p. 4, both summaries | Pending |
| T3 | Vector-partition formula, every n ≥ 3 and every pivot, including empty family and independence of pivot | p. 4 | Pending |
| E | Euler recurrence with the stated multinomial weights, initial value and exact division | p. 6 | Pending |
| V1 | Individual summand bound at q ≥ 1 and equality at q = 1, including multiplicity factorials | p. 5 | Pending |
| V2 | Nonvanishing and exact valuation of the full coefficient, including the pure power | p. 5 | Pending |
| V3 | Truncation after q ≤ p, normalized residues modulo every positive power of two and odd reduced denominators | p. 5 | Pending |
| X4 | Interior coefficient −40, prefactor 8/3 and series 1 − 16 | p. 1, both summaries | Pending |
| X5 | Five-entry example −752, the four layer totals and first two normalized bits | pp. 5–6, Chinese example | Pending |

The opening paragraph repeats T1–T3. The broader four-variable power statement occurs in both the PDF and README. No separate counterexample is claimed. The counts of Python checks are empirical run reports. They do not certify any row. The references section discusses prior work and does not claim a new theorem about general group determinants.
