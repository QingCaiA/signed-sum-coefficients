import Signed.Family
import Signed.Euler
import Mathlib.Tactic.Positivity

/-! Exponentiation in a finite coefficient box. -/
noncomputable section
open Finset MvPolynomial
namespace Signed
variable {σ : Type} [Fintype σ]
noncomputable def twice (a : σ → ℕ) := 2 • idx a
@[simp] theorem twice_apply (a : σ → ℕ) (i : σ) : twice a i = 2 * a i := by
  simp [twice, two_smul, two_mul]
@[simp] theorem twice_degree (a : σ → ℕ) : (twice a).degree = 2 * weight a := by
  rw [deg_wt]
  simp [weight, twice_apply, mul_sum]

noncomputable def block (N : ℕ) (β : σ → ℕ) : MP σ := monomial (twice β) (L N β)

theorem block_hom (N : ℕ) (β : σ → ℕ) :
    (block N β).IsHomogeneous (2 * weight β) :=
  isHomogeneous_monomial _ (twice_degree _)

noncomputable def Z (N : ℕ) (α : σ → ℕ) : MP σ :=
  ∏ i : Blocks α, series (block N i.val) (weight α)

noncomputable def logarithmic (N : ℕ) (α : σ → ℕ) : MP σ :=
  ∑ i : Blocks α, C ((2 * weight i.val : ℕ) : ℚ) * block N i.val

theorem Z_rel (N : ℕ) (α : σ → ℕ) : Rel (twice α) (Z N α) (logarithmic N α) := by
  apply rel_prod
  intro i
  apply series_rel (block_hom N i.val)
  rw [twice_degree, mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide : 0 < 2)
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ i.property.1)

theorem Z_constant (N : ℕ) (α : σ → ℕ) : coeff 0 (Z N α) = 1 := by
  rw [← constantCoeff_eq, Z, map_prod]
  apply prod_eq_one
  intro i _
  rw [constantCoeff_eq]
  exact series_constant (block_hom N i.val) (Nat.mul_pos (by decide) i.property.1) _

theorem logarithmic_zero (N : ℕ) (α : σ → ℕ) : coeff 0 (logarithmic N α) = 0 := by
  rw [logarithmic, coeff_sum]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul, (block_hom N i.val).coeff_eq_zero (by
    have h := i.property.1
    simp [ne_of_gt h]), mul_zero]

omit [Fintype σ] in
theorem prod_monomials {ι : Type} (s : Finset ι) (d : ι → σ →₀ ℕ) (w : ι → ℚ) :
    (∏ i ∈ s, monomial (d i) (w i) : MP σ) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, sum_empty]; rfl
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, monomial_mul, sum_insert hi, prod_insert hi]

theorem block_expansion (N : ℕ) (α : σ → ℕ) (m : Blocks α → ℕ) :
    (∏ i, C (1 / ((m i).factorial:ℚ)) * block N i.val ^ m i)
      = monomial (∑ i, m i • twice i.val) (U N Subtype.val m) := by
  simp only [block, monomial_pow, C_mul_monomial, one_div, inv_mul_eq_div, U]
  exact prod_monomials univ _ _

theorem block_condition (α : σ → ℕ) (m : Blocks α → ℕ) :
    (∑ i, m i • twice i.val) = twice α ↔ ∀ j, ∑ i, m i * i.val j = α j := by
  simp only [Finsupp.ext_iff, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
    twice_apply, mul_left_comm (m _) 2, ← mul_sum]
  simp

theorem Z_coeff (N : ℕ) (α : σ → ℕ) :
    coeff (twice α) (Z N α) = ∑ m ∈ families α, U N Subtype.val m := by
  classical
  unfold Z series
  rw [prod_univ_sum, coeff_sum, families, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  simp only [block_expansion, coeff_monomial, block_condition]
end Signed
