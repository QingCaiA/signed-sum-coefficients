import Signed.Weight
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Work coefficientwise below a chosen multidegree. No analytic convergence is needed. -/
noncomputable section
open Finset MvPolynomial
namespace Signed
variable {σ : Type} [Fintype σ]
abbrev idx (x : σ → ℕ) := Finsupp.equivFunOnFinite.symm x
abbrev MP (σ : Type) := MvPolynomial σ ℚ
@[simp] theorem idx_apply (x : σ → ℕ) (i : σ) : idx x i = x i := rfl
theorem deg_wt (d : σ →₀ ℕ) : d.degree = weight d := by
  exact Finsupp.sum_fintype d (fun _ a => a) (fun _ => rfl)
theorem deg_le {d c : σ →₀ ℕ} (h : d ≤ c) : d.degree ≤ c.degree := by
  rw [deg_wt, deg_wt]
  exact sum_le_sum (fun i _ => h i)
noncomputable def E (p : MP σ) : MP σ := ∑ i, X i * pderiv i p
theorem E_add (p q : MP σ) : E (p+q) = E p + E q := by
  simp [E, mul_add, sum_add_distrib]
theorem E_mul (p q : MP σ) : E (p*q) = E p * q + p * E q := by
  unfold E
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pderiv_mul]
  ring
theorem E_hom {p : MP σ} {n : ℕ} (h : p.IsHomogeneous n) : E p = C (n : ℚ) * p := by
  rw [E, h.sum_X_mul_pderiv, nsmul_eq_mul, map_natCast]
theorem coeff_E (p : MP σ) (d : σ →₀ ℕ) : coeff d (E p) = (d.degree : ℚ) * coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [E_add, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial m a =>
    rw [E_hom (isHomogeneous_monomial a (rfl : m.degree = m.degree)),
      coeff_C_mul, coeff_monomial]
    split
    · subst m; rfl
    · simp

noncomputable def Below (c : σ →₀ ℕ) (p q : MP σ) : Prop := ∀ d ≤ c, coeff d p = coeff d q
noncomputable def Rel (c : σ →₀ ℕ) (p w : MP σ) : Prop := Below c (E p) (p*w)
variable {c : σ →₀ ℕ} {p q w v : MP σ}

omit [Fintype σ] in
theorem Below.mul (h : Below c p q) (a : MP σ) : Below c (p*a) (q*a) := by
  classical
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x.1 ≤ d := by rw [← mem_antidiagonal.mp hx]; exact le_self_add
  rw [h _ (hx'.trans hd)]

theorem Rel.change (h : Rel c p w) (hw : Below c w v) : Rel c p v := by
  intro d hd
  rw [h _ hd, mul_comm p w, mul_comm p v, hw.mul p _ hd]

theorem Rel.mul (hp : Rel c p w) (hq : Rel c q v) : Rel c (p*q) (w+v) := by
  intro d hd
  rw [E_mul, mul_comm p (E q), coeff_add, Below.mul hp q _ hd, Below.mul hq p _ hd,
    ← coeff_add]
  congr 1
  ring

theorem rel_prod {ι : Type} (s : Finset ι) (f g : ι → MP σ)
    (h : ∀ i, Rel c (f i) (g i)) : Rel c (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp [E, pderiv_one]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a).mul ih

theorem Rel.unique (hp : Rel c p w) (hq : Rel c q w) (hw : coeff 0 w = 0)
    (h0 : coeff 0 p = coeff 0 q) : Below c p q := by
  classical
  intro d
  induction hn : d.degree using Nat.strong_induction_on generalizing d with
  | h n ih =>
    intro hd
    by_cases hz : d = 0
    · subst d; exact h0
    have hnz : (d.degree : ℚ) ≠ 0 := by exact_mod_cast mt (Finsupp.degree_eq_zero_iff _).mp hz
    apply mul_left_cancel₀ hnz
    rw [← coeff_E, ← coeff_E, hp d hd, hq d hd, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    have hs := mem_antidiagonal.mp hx
    by_cases h : x.2 = 0
    · simp [h, hw]
    have hpos : 0 < x.2.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp h)
    have hlt : x.1.degree < n := by rw [← hn, ← hs, Finsupp.degree_add]; omega
    have hle : x.1 ≤ d := by rw [← hs]; exact le_self_add
    rw [ih _ hlt x.1 rfl (hle.trans hd)]

omit [Fintype σ] in
theorem coeff_pow_too_big {p : MP σ} {n j : ℕ} {d : σ →₀ ℕ}
    (hp : p.IsHomogeneous n) (h : d.degree < n*j) : coeff d (p^j) = 0 :=
  (hp.pow j).coeff_eq_zero h.ne

theorem E_sum {ι : Type} (s : Finset ι) (f : ι → MP σ) :
    E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
  simp only [E, map_sum, mul_sum]
  rw [sum_comm]

noncomputable def series (p : MP σ) (M : ℕ) : MP σ :=
  ∑ i ∈ range (M+1), C (1/(i.factorial : ℚ)) * p^i

theorem series_rel {n M : ℕ} (hp : p.IsHomogeneous n) (hM : c.degree < n*(M+1)) :
    Rel c (series p M) (C (n:ℚ) * p) := by
  intro d hd
  have ending : coeff d (p^(M+1)) = 0 :=
    coeff_pow_too_big hp ((deg_le hd).trans_lt hM)
  unfold series
  rw [E_sum, sum_range_succ', sum_mul, sum_range_succ]
  have tail : coeff d (C (1 / (M.factorial:ℚ)) * p ^ M * (C (n:ℚ) * p)) = 0 := by
    rw [mul_mul_mul_comm, ← pow_succ, ← map_mul, coeff_C_mul, ending, mul_zero]
  rw [coeff_add, coeff_add, tail, add_zero]
  have ez : E (C (1 / ((0 : ℕ).factorial:ℚ)) * p ^ 0) = 0 := by simp [E, pderiv_one]
  rw [ez, coeff_zero, add_zero]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [E_hom ((hp.pow (i+1)).C_mul _), mul_mul_mul_comm, ← pow_succ, ← map_mul,
    ← mul_assoc, ← map_mul]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  have hi : (i:ℚ)+1 ≠ 0 := by positivity
  have hf : (i.factorial:ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  field_simp
  ring

omit [Fintype σ] in
theorem series_constant {n : ℕ} (hp : p.IsHomogeneous n) (hn : 0 < n) (M : ℕ) :
    coeff 0 (series p M) = 1 := by
  unfold series
  rw [coeff_sum, sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [coeff_C_mul, coeff_pow_too_big hp (by simpa using Nat.mul_pos hn (Nat.pos_of_ne_zero hi)), mul_zero]

noncomputable def geom (p : MP σ) (M : ℕ) : MP σ := -∑ i ∈ range M, (-p)^(i+1)
omit [Fintype σ] in
theorem geom_mul (p : MP σ) (M : ℕ) :
    (1+p)*geom p M = p + (-p)^(M+1) := by
  induction M with
  | zero => simp [geom]
  | succ M h =>
    rw [show geom p (M+1) = geom p M - (-p)^(M+1) by simp [geom, sum_range_succ, sub_eq_add_neg, add_comm],
      mul_sub, h, pow_succ _ (M+1)]
    ring

theorem geom_rel (hp : p.IsHomogeneous 1) :
    Rel c (1+p) (geom p c.degree) := by
  intro d hd
  rw [geom_mul, E_add, E_hom hp, E_hom (isHomogeneous_one σ ℚ), coeff_add, coeff_add,
    coeff_pow_too_big hp.neg (by simpa using Nat.lt_succ_of_le (deg_le hd))]
  simp
end Signed
