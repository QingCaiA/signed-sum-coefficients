import Signed.General
import Mathlib.Algebra.GeomSum

/-! Every coefficient of the formal logarithm uses just a finite sum. -/
noncomputable section
open MvPolynomial Finset
namespace Signed
variable {σ : Type} [Fintype σ]

theorem E_sub (p q : MP σ) : E (p-q) = E p - E q := by
  simp [E, mul_sub, sum_sub_distrib]

theorem E_pow_succ (p : MP σ) (i : ℕ) :
    E (p^(i+1)) = C ((i:ℚ)+1) * p^i * E p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ p (i+1), E_mul, ih, pow_succ, Nat.cast_succ]
    simp only [map_add, map_one]
    ring

/-- The Taylor polynomial of log p at constant term one. -/
noncomputable def logTaylor (p : MP σ) (M : ℕ) : MP σ :=
  - ∑ i ∈ range M, C (1/((i:ℚ)+1)) * (1-p)^(i+1)

theorem E_logTaylor (p : MP σ) (M : ℕ) :
    E (logTaylor p M) = (∑ i ∈ range M, (1-p)^i) * E p := by
  have hz : E (1:MP σ) = 0 := by simp [E, pderiv_one]
  rw [logTaylor, ← zero_sub, E_sub, show E (0:MP σ) = 0 by simp [E], E_sum,
    sum_mul, zero_sub, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : (i:ℚ)+1 ≠ 0 := by positivity
  rw [E_mul, E_hom (isHomogeneous_C _ _), E_pow_succ, E_sub, hz,
    ← mul_assoc (C _) _ (0 - E p), ← mul_assoc (C _) (C _) _, ← map_mul]
  rw [one_div, ← map_mul, inv_mul_cancel₀ h]
  simp

omit [Fintype σ] in
theorem low_coeff_zero {p q : MP σ} (hp : coeff 0 p = 0) (hq : coeff 0 q = 0)
    (k : ℕ) (d : σ →₀ ℕ) (hd : d.degree ≤ k) : coeff d (p^k*q) = 0 := by
  classical
  induction k generalizing d with
  | zero =>
    rw [pow_zero, one_mul, (Finsupp.degree_eq_zero_iff d).mp (by omega), hq]
  | succ k ih =>
    rw [pow_succ', mul_assoc, coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    by_cases hz : x.1 = 0
    · rw [hz, hp, zero_mul]
    have h := mem_antidiagonal.mp hx
    have hne : x.1.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).mp hz
    rw [← h, Finsupp.degree_add] at hd
    rw [ih x.2 (by omega), mul_zero]

theorem log_deriv_coeff {p w : MP σ} {a : σ →₀ ℕ} (hp : coeff 0 p = 1)
    (hw : coeff 0 w = 0) (hr : Rel a p w) :
    Below a (E (logTaylor p a.degree)) w := by
  let t := ∑ i ∈ range a.degree, (1-p)^i
  have hg : p*t = 1-(1-p)^a.degree := by
    have h := geom_sum_mul (1-p) a.degree
    change t * (1-p-1) = _ at h
    rw [show 1-p-1 = -p by ring, mul_neg, mul_comm] at h
    exact by rw [← neg_sub, ← h, neg_neg]
  intro d hd
  have h0 : coeff 0 (1-p) = 0 := by simp [hp]
  rw [E_logTaylor, mul_comm, Below.mul hr t d hd,
    show p*w*t = p*t*w by ring, hg, sub_mul, one_mul, coeff_sub,
    low_coeff_zero h0 hw _ _ (deg_le hd), sub_zero]

/-- The coefficient in log G of the monomial of exponent 2β in the x variables. -/
theorem formal_log_coeff {n : ℕ} (β : Fin (n+1) → ℕ) (hb : 0 < weight β) :
    coeff (twice β) (logTaylor (G (n+1)) (2*weight β)) = L (2^n) β := by
  have h := log_deriv_coeff (G_constant _) (logarithmic_zero _ _) (G_rel β) _ le_rfl
  have ht := log_block (n:=n) β ⟨β, hb, le_rfl⟩
  change coeff (twice β) _ = _ at ht
  rw [coeff_E, twice_degree, ht] at h
  have hne : (weight β:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast at h
  rw [pow_succ] at h
  unfold L
  push_cast
  field_simp
  linarith
end Signed
