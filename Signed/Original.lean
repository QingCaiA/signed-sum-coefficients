import Signed.Consequences
import Signed.Even
import Signed.Logarithm
import Mathlib.Data.Fin.Rev

noncomputable section
open MvPolynomial Finset
namespace Signed

/-- The literal orientation of the question, with the last sign fixed to +1. -/
noncomputable def original (n : ℕ) : Poly (n+3) :=
  ∏ ε : Fin (n+2) → Bool, (X (Fin.last (n+2)) +
    ∑ i : Fin (n+2), if ε i then X i.castSucc else -X i.castSucc)

theorem original_eq (n : ℕ) : original n = Q (n+2) := by
  let xs := (X : Fin (n+3) → Poly (n+3))
  change signs (xs (Fin.last _)) (fun i : Fin (n+2) => xs i.castSucc) = form xs
  rw [← form_perm xs Fin.revPerm, ← signs_perm _ _ Fin.revPerm]
  simp [form, Fin.revPerm, Function.comp_apply, Fin.rev_succ]
  rfl

theorem original_coeff {n : ℕ} (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1))
    (e : Equiv.Perm (Fin (n+3))) :
    coeff (twice a) (original n) =
      ∑ m ∈ families (rest a e), U (2^(n+1)) Subtype.val m := by
  rw [original_eq]
  exact pivot_formula a h e

/-- A coefficient is nonzero exactly on the even multidegrees of the correct weight. -/
theorem original_support {n : ℕ} (d : Fin (n+3) →₀ ℕ) :
    coeff d (original n) ≠ 0 ↔ d.degree = 2^(n+2) ∧ ∀ i, Even (d i) := by
  rw [original_eq]
  constructor
  · intro h
    constructor
    · exact of_not_not fun hn => h ((Q_homogeneous _).coeff_eq_zero hn)
    · intro i
      by_contra hn
      exact h (Q_coeff_odd d i (Nat.not_even_iff_odd.mp hn))
  · rintro ⟨hd, he⟩
    let a := fun i => d i / 2
    have heq : twice a = d := by
      ext i
      rw [twice_apply]
      exact Nat.two_mul_div_two_of_even (he i)
    rw [← heq, twice_degree, pow_succ 2 (n+1)] at hd
    rw [← heq]
    exact (answer_valuation a (by omega)).1

theorem original_valuation {n : ℕ} (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1)) :
    padicValRat 2 (coeff (twice a) (original n)) = (∑ i, bitsum (a i)) - 1 := by
  rw [original_eq]
  exact (answer_valuation a h).2

/-- Truncating log at any degree at least the requested degree gives the same answer. -/
theorem log_stable {n : ℕ} (d : Fin n →₀ ℕ) {M : ℕ} (h : d.degree ≤ M) :
    coeff d (logTaylor (G n) M) = coeff d (logTaylor (G n) d.degree) := by
  rw [logTaylor, logTaylor, coeff_neg, coeff_neg, coeff_sum, coeff_sum]
  symm
  congr 1
  apply sum_subset (range_mono h)
  intro k _ hk
  rw [coeff_C_mul, pow_succ]
  rw [mem_range, not_lt] at hk
  have h0 : coeff 0 (1-G n) = 0 := by simp [G_constant]
  rw [low_coeff_zero h0 h0 k d hk, mul_zero]

theorem log_odd {n : ℕ} (d : Fin (n+1) →₀ ℕ) (i : Fin (n+1)) (ho : Odd (d i)) :
    coeff d (logTaylor (G (n+1)) d.degree) = 0 := by
  have hd : d ≤ twice (d : Fin (n+1) → ℕ) := by
    intro j
    rw [twice_apply]
    omega
  have he := log_deriv_coeff (G_constant _) (logarithmic_zero _ _) (G_rel _) d hd
  rw [coeff_E, log_stable d (deg_le hd), logarithmic, coeff_sum] at he
  have hn : d.degree ≠ 0 := by
    rw [Ne, Finsupp.degree_eq_zero_iff]
    rintro rfl
    simp at ho
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (d.degree : ℚ) ≠ 0)
  rw [he, mul_zero]
  refine sum_eq_zero fun b _ => ?_
  have hne : twice b.val ≠ d := by
    intro hb
    have heq := DFunLike.congr_fun hb i
    rw [← heq, twice_apply] at ho
    exact (Nat.not_even_iff_odd.mpr ho) (even_two_mul _)
  rw [coeff_C_mul, block, coeff_monomial, if_neg hne, mul_zero]
end Signed
