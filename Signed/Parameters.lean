import Signed.MainFour

/-! Nonintegral parameters, nonvanishing denominators and the precise endpoints. -/
noncomputable section
namespace Signed
open Finset

theorem lower_nonintegral (m : ℕ) (μ : Fin 4 → ℕ) (z : ℤ) :
    let a : ℚ := -2 * (m:ℚ) - 1/2
    a/2 ≠ z ∧ 1+a+m ≠ z ∧ ∀ i, 1+a+μ i ≠ z := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro h
    have e : -4*(m:ℤ)-1 = 4*z := by
      exact_mod_cast (show -4*(m:ℚ)-1 = 4*z by linarith)
    omega
  · intro h
    have e : 1-2*(m:ℤ) = 2*z := by
      exact_mod_cast (show 1-2*(m:ℚ) = 2*z by linarith)
    omega
  · intro i h
    have e : 1-4*(m:ℤ)+2*μ i = 2*z := by
      exact_mod_cast (show 1-4*(m:ℚ)+2*μ i = 2*z by linarith)
    omega

theorem half_rise_ne (t k : ℕ) : rise (b t) k ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _ h
  unfold b at h
  have h' : 1 + 2*i = 2*t := by
    exact_mod_cast (show 1 + 2*(i:ℚ) = 2*t by linarith)
  omega

theorem step_ne (t k : ℕ) : stepTwo (2*t) k ≠ 0 := by
  rw [stepTwo_rise]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (half_rise_ne t k)

theorem Ct_ne (t : ℕ) (μ : Fin 4 → ℕ) : Ct t μ ≠ 0 := by
  have h (x : ℕ) : (x.factorial:ℚ) * rise (b t) x ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr x.factorial_ne_zero) (half_rise_ne t x)
  exact div_ne_zero (h _) (prod_ne_zero_iff.mpr fun i _ => h (μ i))

theorem series_bound (m : ℕ) (μ : Fin 4 → ℕ) (h : ∑ i, μ i = 4*m)
    (L : ℕ) (hle : ∀ i, L ≤ μ i) : L ≤ m := by
  have ht := sum_le_sum (s := univ) (f := fun _ => L) (g := μ) (fun i _ => hle i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
  omega

end Signed
