import Signed.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The four-variable basis

The operator $D_i$ takes a coefficient one step down along axis $i$,
with a scalar factor depending only on that exponent. After multiplying
each coefficient by its factorial weight, the equations $D_i B_t = D_0 B_t$
make this weighted coefficient constant on each degree.

The proof of the equations uses the derivative of $P$ to encode the product
of the other three variables. In the difference of two derivatives of $H$,
the cubic identity replaces the remaining pair of variables. The two
contributions then telescope over $j$.
-/

noncomputable section
namespace Signed
open MvPolynomial

private abbrev M := Fin 4 →₀ ℕ

private lemma hbn (t k : ℕ) : b t + (k : ℚ) ≠ 0 := by
  unfold b
  intro h
  have h' : 2*t = 2*k+1 := by
    exact_mod_cast (show 2*(t:ℚ) = 2*(k:ℚ)+1 by linarith)
  omega

private lemma hrn (t j : ℕ) : rise (b t) j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun k _ => hbn t k)

private lemma hfs (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

private lemma rsuc (a : ℚ) (n : ℕ) : rise a (n+1) = rise a n * (a+n) := by
  simp [rise, Finset.prod_range_succ]

private lemma cstep (t j : ℕ) (hh : 2*j+2 ≤ t) :
    c t (j+1) * ((j:ℚ)+1) * (b t+j) =
    c t j * (16 * ↑(t-2*j) * ((↑(t-2*j):ℚ)-1)) := by
  let d := t - 2*(j+1)
  have hd : t-2*j = d+2 := by unfold d; omega
  unfold c
  rw [hd, rsuc, Nat.factorial_succ j, Nat.factorial_succ (d+1), Nat.factorial_succ d, pow_succ]
  change (16:ℚ)^j * 16 * ↑t.factorial / (↑d.factorial * _ * _) * _ * _ = _
  push_cast
  have h1 := hbn t j
  have h2 := hrn t j
  have h3 := hfs j
  have h4 := hfs d
  have h5 : (j:ℚ)+1 ≠ 0 := by positivity
  have h6 : (d:ℚ)+1 ≠ 0 := by positivity
  have h7 : (d:ℚ)+1+1 ≠ 0 := by positivity
  field_simp
  ring

private lemma cx_zero {μ : M} {i : Fin 4} (h : μ i = 0) (f : R) :
    coeff μ (X i * f) = 0 := by
  simp [coeff_X_mul', Finsupp.mem_support_iff, h]

private lemma Haxis (t : ℕ) :
    coeff (Finsupp.single 0 (2*t)) (H ^ t) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hr (f : R) : H*f =
        X 0 * (X 0 * f) +
        X 1 * ((X 1-2*X 0)*f) +
        X 2 * ((X 2-2*X 0-2*X 1)*f) +
        X 3 * ((X 3-2*X 0-2*X 1-2*X 2)*f) := by
      simp [H, Fin.sum_univ_succ]
      ring
    rw [pow_succ', hr, coeff_add, coeff_add, coeff_add,
      cx_zero (i:=1) (by simp), cx_zero (i:=2) (by simp), cx_zero (i:=3) (by simp),
      show 2*(t+1)=1+(1+2*t) by omega,
      Finsupp.single_add, Finsupp.single_add, coeff_X_mul, coeff_X_mul, ih]
    simp

private lemma Bdrop (t : ℕ) (μ : M) (h : μ 3 = 0) :
    coeff μ (B t) = coeff μ (H^t) := by
  unfold B
  rw [coeff_sum, Finset.sum_eq_single 0]
  · have h0 : c t 0 = 1 := by simp [c,rise,div_self (hfs t)]
    simp [h0]
  · intro j _ hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have eq : C (c t (j+1)) * P^(j+1) * H^(t-2*(j+1)) =
        X 3 * (C (c t (j+1)) * P^j * (X 0 * X 1 * X 2) * H^(t-2*(j+1))) := by
      rw [pow_succ]
      simp [P, Fin.prod_univ_succ]
      ring
    rw [eq, cx_zero h]
  · simp

private noncomputable def wt (t : ℕ) (μ : M) : ℚ :=
  ∏ i, ((μ i).factorial : ℚ)*rise (b t) (μ i)

private lemma wt_suc (t : ℕ) (ν : M) (i : Fin 4) :
    wt t (Finsupp.single i 1 + ν) =
      wt t ν * ((ν i : ℚ)+1) * (b t + ν i) := by
  unfold wt
  fin_cases i <;>
    simp [Fin.prod_univ_succ, Finsupp.single_apply, Nat.one_add, Nat.factorial_succ, rsuc] <;>
    ring

private lemma wt_axis (t : ℕ) :
    wt t (Finsupp.single 0 (2*t)) = (↑(2*t).factorial : ℚ)*rise (b t) (2*t) := by
  simp [wt, Fin.prod_univ_succ, Finsupp.single_apply, rise]

private lemma wt_ne (t : ℕ) (μ : M) : wt t μ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => mul_ne_zero (hfs _) (hrn _ _))

private lemma sUnit (ν : M) (i : Fin 4) :
    ∑ k, (Finsupp.single i 1 + ν : M) k = 1 + ∑ k, ν k := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

/-- Transfer one unit at a time toward the first coordinate. -/
private lemma transfer (f : M → ℚ)
    (h : ∀ (ν : M) (i : Fin 4), f (Finsupp.single i 1 + ν) = f (Finsupp.single 0 1 + ν))
    (μ : M) : f μ = f (Finsupp.single 0 (∑ k, μ k)) := by
  suffices ∀ (r : ℕ) (m : M), (∑ k, m k) = m 0 + r →
      f m = f (Finsupp.single 0 (∑ k, m k)) by
    exact this (μ 1 + μ 2 + μ 3) μ (by simp [Fin.sum_univ_succ, add_assoc])
  intro r
  induction r with
  | zero =>
    intro m hsum
    congr 1
    rw [hsum, add_zero]
    simp [Fin.sum_univ_succ] at hsum
    ext i
    fin_cases i <;> simp [Finsupp.single_apply] <;> omega
  | succ r ih =>
    intro m hsum
    obtain ⟨i, hi, hpos⟩ : ∃ i : Fin 4, i ≠ 0 ∧ m i ≠ 0 := by
      by_contra! hn
      simp [Fin.sum_univ_succ, hn 1 (by decide), hn 2 (by decide), hn 3 (by decide)] at hsum
    let ν := m - Finsupp.single i 1
    have hm : m = Finsupp.single i 1 + ν :=
      (add_comm _ _ |>.trans (Finsupp.sub_add_single_one_cancel hpos)).symm
    rw [hm, sUnit] at hsum
    simp [Finsupp.single_apply, hi, Ne.symm hi] at hsum
    rw [hm, h ν, ih (Finsupp.single 0 1 + ν), sUnit, sUnit]
    rw [sUnit]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega

private lemma calc_coeff (t : ℕ) (μ : Fin 4 → ℕ) (hμ : ∑ i, μ i = 2*t)
    (h : ∀ (ν : M) (i : Fin 4),
      wt t (Finsupp.single i 1 + ν) * coeff (Finsupp.single i 1 + ν) (B t) =
      wt t (Finsupp.single 0 1 + ν) * coeff (Finsupp.single 0 1 + ν) (B t)) :
    coeff (Finsupp.equivFunOnFinite.symm μ) (B t) = Ct t μ := by
  let m : M := Finsupp.equivFunOnFinite.symm μ
  have hs : (∑ i, m i) = 2*t := hμ
  have h1 := transfer (fun ν => wt t ν * coeff ν (B t)) h m
  rw [hs, Bdrop _ (Finsupp.single 0 (2*t)) (by simp), Haxis, mul_one, wt_axis] at h1
  exact (eq_div_iff (wt_ne t m)).mpr ((mul_comm _ _).trans h1)

private noncomputable def D (i : Fin 4) (z : ℚ) (f : R) : R :=
  X i * pderiv i (pderiv i f) + C z * pderiv i f

private lemma xeuler (i : Fin 4) (f : R) (m : M) :
    coeff m (X i * pderiv i f) = m i * coeff m f := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split
    · subst u
      rfl
    · simp
  | add p q hp hq => rw [map_add, mul_add, coeff_add, hp, hq, coeff_add, mul_add]

private lemma deriv_coeff (i : Fin 4) (f : R) (ν : M) :
    coeff ν (pderiv i f) = (ν i + 1 : ℚ) * coeff (Finsupp.single i 1 + ν) f := by
  have eq := xeuler i f (Finsupp.single i 1 + ν)
  rw [coeff_X_mul, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, add_comm] at eq
  exact eq

private lemma D_coeff (i : Fin 4) (z : ℚ) (f : R) (ν : M) :
    coeff ν (D i z f) = (ν i + 1 : ℚ) * (z + ν i) * coeff (Finsupp.single i 1 + ν) f := by
  rw [D, coeff_add, xeuler, coeff_C_mul, deriv_coeff]
  ring

private lemma dnat (i : Fin 4) (n : ℕ) : pderiv i (n : R) = 0 := by
  rw [← map_natCast (C : ℚ →+* R), pderiv_C]

private lemma d2 (i : Fin 4) : pderiv i (2 : R) = 0 := by
  simpa using dnat i 2

private lemma d4 (i : Fin 4) : pderiv i (4 : R) = 0 := by
  simpa using dnat i 4

private lemma dH (i : Fin 4) :
    pderiv i H = 4 * X i - 2 * ∑ k : Fin 4, (X k : R) := by
  simp [H, pderiv_mul, pderiv_pow, d2, map_sum, Pi.single_apply, mul_ite]
  ring

private lemma ddH (i : Fin 4) : pderiv i (pderiv i H) = 2 := by
  rw [dH]
  simp [d2,d4,pderiv_mul,map_sum,Pi.single_apply]
  ring

private lemma dP (i : Fin 4) : X i * pderiv i P = P := by
  fin_cases i <;>
    simp +decide [P, Fin.prod_univ_succ, pderiv_mul, Pi.single_apply] <;> ring!

/-- This cubic expression is independent of the chosen coordinate. -/
private lemma cubic (i : Fin 4) :
    X i * (pderiv i H)^2 - 4 * X i * H + 16 * pderiv i P =
    X 0 * (pderiv 0 H)^2 - 4 * X 0 * H + 16 * pderiv 0 P := by
  rw [dH i, dH 0]
  fin_cases i <;>
    simp +decide [H, P, Fin.sum_univ_succ, Fin.prod_univ_succ, pderiv_mul, Pi.single_apply] <;> ring!

private lemma dhdiff (i : Fin 4) :
    pderiv i H - pderiv 0 H = 4 * (X i - X 0) := by
  rw [dH i, dH 0]
  ring

private lemma deuler (i : Fin 4) (j : ℕ) :
    X i * pderiv i (P^j) = (j:R) * P^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [pderiv_pow, Nat.succ_sub_one, pow_succ]
    linear_combination ((j + 1 : ℕ):R)*P^j * (dP i)

private lemma ddeuler (i : Fin 4) (j : ℕ) :
    X i * pderiv i (pderiv i (P^j)) = ((j:R)-1) * pderiv i (P^j) := by
  have h := congrArg (pderiv i) (deuler i j)
  rw [pderiv_mul, pderiv_mul, pderiv_X_self, dnat] at h
  linear_combination h

/-- Product rule with the shifted parameter, including the case of exponent zero. -/
private lemma Dmul (i : Fin 4) (j : ℕ) (z : ℚ) (f : R) :
    D i z (P^j * f) = P^j * D i (z + 2*j) f +
      ((j:R) - 1 + C z) * pderiv i (P^j) * f := by
  simp only [D, pderiv_mul, map_add, map_mul, map_ofNat, map_natCast]
  linear_combination f * (ddeuler i j) + (2 * pderiv i f) * (deuler i j)

private lemma Dhaux (i : Fin 4) (z : ℚ) (d : ℕ) :
    D i z (H^(d+2)) = ((d:R)+2)*((d:R)+1)*H^d*X i*(pderiv i H)^2 +
      ((d:R)+2)*H^(d+1)*(2*X i + C z * pderiv i H) := by
  rw [D, pderiv_pow, pderiv_mul, pderiv_mul, dnat, ddH, pderiv_pow]
  simp only [Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma Dh (i : Fin 4) (d : ℕ) :
    D i (b d) (H^d) - D 0 (b d) (H^d) =
    C (16*(d : ℚ)*(d-1 : ℚ)) * H^(d-2) * (pderiv 0 P - pderiv i P) := by
  rcases d with _|_ |d
  · simp [D]
  · rw [show (0:ℕ)+1 = 1 by rfl]
    simp only [D, pow_one, ddH, Nat.cast_one, sub_self, mul_zero, map_zero,
      zero_mul]
    have hb : 2*C (b 1) = (-1 : R) := by
      simpa using congrArg (C : ℚ →+* R) (show 2*b 1 = -1 by norm_num [b])
    linear_combination C (b 1) * (dhdiff i) + 2*(X i-X 0) * hb
  · have hb : 2*C (b (d+2)) = (-2*(d:R)-3 : R) := by
      have hr : 2*b (d+2) = -2*(d:ℚ)-3 := by unfold b; push_cast; ring
      simpa using congrArg (C : ℚ →+* R) hr
    rw [show d+1+1=d+2 by rfl, Dhaux, Dhaux, Nat.add_sub_cancel, pow_succ]
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_ofNat]
    linear_combination
      ((d:R)+2)*(d+1)*H^d * (cubic i) +
      ((d:R)+2)*H^d*H*C (b (d+2)) * (dhdiff i) +
      2*((d:R)+2)*H^d*H*(X i-X 0) * hb


private noncomputable def tailD (t : ℕ) (i : Fin 4) (j : ℕ) : R :=
  C (c t j * (16*↑(t-2*j)*((↑(t-2*j):ℚ)-1))) *
    P^j * H^(t-2*j-2) * (pderiv 0 P - pderiv i P)

private noncomputable def headD (t : ℕ) (i : Fin 4) (j : ℕ) : R :=
  C (c t j * j * ((j:ℚ)-1+b t)) *
    P^(j-1) * H^(t-2*j) * (pderiv 0 P - pderiv i P)

private lemma Dscale (i : Fin 4) (z q : ℚ) (p : R) :
    D i z (C q * p) = C q * D i z p := by
  simp only [D, pderiv_C_mul]
  ring

private lemma Dterm (i : Fin 4) (t j : ℕ) (hj : 2*j ≤ t) :
    D i (b t) (C (c t j)*P^j*H^(t-2*j)) -
      D 0 (b t) (C (c t j)*P^j*H^(t-2*j)) =
      tailD t i j - headD t i j := by
  have hb : b t + 2*j = b (t-2*j) := by
    unfold b
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [mul_assoc, Dscale, Dscale, Dmul, Dmul, hb]
  unfold tailD headD
  rw [pderiv_pow (i:=i) (f:=P), pderiv_pow (i:=0) (f:=P)]
  simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one]
  have hh := Dh i (t-2*j)
  simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one] at hh
  linear_combination C (c t j) * P^j * hh

private lemma headD_succ (t j : ℕ) (i : Fin 4) (hh : j < t/2) :
    headD t i (j+1) = tailD t i j := by
  unfold headD tailD
  rw [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      add_comm (j:ℚ) (b t), cstep _ _ (by omega),
      show t-2*(j+1) = t-2*j-2 by omega]

private lemma tailD_last (t : ℕ) (i : Fin 4) : tailD t i (t/2) = 0 := by
  have h : t - 2*(t/2) = 0 ∨ t - 2*(t/2) = 1 := by omega
  rcases h with h|h <;> simp [tailD,h]

private lemma Dsum (i : Fin 4) (z : ℚ) (f : ℕ → R) (n : ℕ) :
    D i z (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, D i z (f j) := by
  simp only [D, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

/-- The two boundary terms vanish and consecutive terms cancel. -/
private lemma DB (i : Fin 4) (t : ℕ) : D i (b t) (B t) = D 0 (b t) (B t) := by
  unfold B
  rw [Dsum, Dsum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j ∈ Finset.range (t/2+1), (tailD t i j - headD t i j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Dterm i t j (by rw [Finset.mem_range] at hj; omega)
    _ = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ' (headD t i),
        tailD_last, show headD t i 0 = 0 by simp [headD], add_zero, add_zero, sub_eq_zero]
      exact Finset.sum_congr rfl fun j hj => (headD_succ t j i (Finset.mem_range.mp hj)).symm

/-- The explicit polynomial B_t has the factorial coefficients C_t in degree 2t. -/
theorem coeff_B (t : ℕ) (μ : Fin 4 → ℕ) (hμ : ∑ i, μ i = 2*t) :
    coeff (Finsupp.equivFunOnFinite.symm μ) (B t) = Ct t μ := by
  apply calc_coeff t μ hμ
  intro ν i
  have eq := congrArg (coeff ν) (DB i t)
  rw [D_coeff, D_coeff] at eq
  rw [wt_suc, wt_suc]
  linear_combination wt t ν * eq

/-- With zero exponent at the last coordinate, only the H^t summand contributes. -/
theorem coeff_H_pow (t : ℕ) (μ : Fin 4 → ℕ) (hμ : ∑ i, μ i = 2*t) (hz : μ 3 = 0) :
    coeff (Finsupp.equivFunOnFinite.symm μ) (H^t) = Ct t μ := by
  rw [← Bdrop t _ hz, coeff_B t μ hμ]

end Signed
