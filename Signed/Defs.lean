import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

noncomputable section
namespace Signed
open MvPolynomial
abbrev R := MvPolynomial (Fin 4) ℚ
noncomputable def H : R := 2 * (∑ i : Fin 4, (X i : R) ^ 2) - (∑ i : Fin 4, (X i : R)) ^ 2
noncomputable def P : R := ∏ i, X i
noncomputable def b (t : ℕ) : ℚ := 1/2 - t
noncomputable def rise (a : ℚ) (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (a + (k:ℚ))
noncomputable def Ct (t : ℕ) (μ : Fin 4 → ℕ) : ℚ :=
  (↑(2*t).factorial * rise (b t) (2*t)) / ∏ i, (↑(μ i).factorial * rise (b t) (μ i))
noncomputable def c (t j : ℕ) : ℚ := 16^j * ↑t.factorial / (↑(t-2*j).factorial * ↑j.factorial * rise (b t) j)
noncomputable def B (t : ℕ) : R := ∑ j ∈ Finset.range (t/2+1), MvPolynomial.C (c t j) * P^j * H^(t-2*j)
end Signed
