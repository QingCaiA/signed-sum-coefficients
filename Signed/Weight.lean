import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators

/-! Common definitions for the multiplicity formula and its binary estimates. -/
namespace Signed

variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def weight (β : κ → ℕ) : ℕ := ∑ j, β j

noncomputable def W (β : κ → ℕ) : ℚ :=
  ((2 * weight β).factorial : ℚ) / ∏ j, ((2 * β j).factorial : ℚ)

noncomputable def L (N : ℕ) (β : κ → ℕ) : ℚ := -(N : ℚ) / (weight β : ℚ) * W β

noncomputable def U (N : ℕ) (B : ι → κ → ℕ) (m : ι → ℕ) : ℚ :=
  ∏ i, (L N (B i) ^ m i / ((m i).factorial : ℚ))

end Signed
