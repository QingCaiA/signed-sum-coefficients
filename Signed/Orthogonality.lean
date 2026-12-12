import Signed.Legendre
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial integration over the rational numbers

For a rational polynomial, the integral over [-1,1] is the difference of the
values of its polynomial antiderivative at the endpoints. Everything here
is proved using formal derivatives and rational arithmetic.
-/

noncomputable section
namespace Signed
open Polynomial

/-- Antiderivative obtained by integrating every monomial with zero constant. -/
noncomputable def anti (p : ℚ[X]) : ℚ[X] :=
  p.sum fun i a => monomial (i+1) (a / (i+1:ℚ))

theorem derivative_anti (p : ℚ[X]) : derivative (anti p) = p := by
  unfold anti
  conv_rhs => rw [← sum_monomial_eq p]
  rw [sum_def, sum_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]

/-- Exact polynomial integral on the interval with endpoints -1 and 1. -/
noncomputable def integralQ (p : ℚ[X]) : ℚ := eval 1 (anti p) - eval (-1) (anti p)

private lemma constant_of_derivative {p : ℚ[X]} (h : derivative p = 0) :
    p = C (p.coeff 0) := by
  ext i
  cases i with
  | zero => simp
  | succ i =>
    have hi := coeff_derivative p i
    rw [h, coeff_zero] at hi
    have hp : p.coeff (i+1) = 0 :=
      (mul_eq_zero.mp hi.symm).resolve_right (by positivity)
    simp [hp]

/-- Computing the integral with any antiderivative yields the same result. -/
theorem integralQ_of_derivative {p q : ℚ[X]} (h : derivative q = p) :
    integralQ p = eval 1 q - eval (-1) q := by
  have hc := constant_of_derivative (p:=anti p - q) (by
    rw [derivative_sub, derivative_anti, h, sub_self])
  have he (x : ℚ) : eval x (anti p) - eval x q = (anti p - q).coeff 0 := by
    rw [← eval_sub, hc, eval_C, coeff_C_zero]
  unfold integralQ
  linarith [he 1, he (-1)]

theorem integralQ_derivative (p : ℚ[X]) :
    integralQ (derivative p) = eval 1 p - eval (-1) p :=
  integralQ_of_derivative rfl

@[simp] theorem integralQ_zero : integralQ 0 = 0 := by
  rw [integralQ_of_derivative (q:=0) derivative_zero]
  simp

theorem integralQ_add (p q : ℚ[X]) :
    integralQ (p+q) = integralQ p + integralQ q := by
  rw [integralQ_of_derivative (q:=anti p+anti q)
    (by rw [derivative_add, derivative_anti, derivative_anti])]
  simp only [integralQ, eval_add]
  ring

theorem integralQ_sub (p q : ℚ[X]) :
    integralQ (p-q) = integralQ p - integralQ q := by
  rw [integralQ_of_derivative (q:=anti p-anti q)
    (by rw [derivative_sub, derivative_anti, derivative_anti])]
  simp only [integralQ, eval_sub]
  ring

theorem integralQ_C_mul (a : ℚ) (p : ℚ[X]) :
    integralQ (C a * p) = a * integralQ p := by
  rw [integralQ_of_derivative (q:=C a * anti p)
    (by rw [derivative_C_mul, derivative_anti])]
  simp only [integralQ, eval_mul, eval_C]
  ring

/-- The integration by parts identity, with the boundary terms included. -/
theorem integralQ_parts (p q : ℚ[X]) :
    integralQ (derivative p * q) =
      eval 1 p * eval 1 q - eval (-1) p * eval (-1) q - integralQ (p * derivative q) := by
  rw [eq_sub_iff_add_eq, ← integralQ_add, ← derivative_mul, integralQ_derivative,
    eval_mul, eval_mul]

/-- Each derivative of order less than d of the Rodrigues input vanishes at the endpoints. -/
theorem rodrigues_boundary (d k : ℕ) (h : k < d) (x : ℚ) (hx : x^2 = 1) :
    eval x (derivative^[k] ((X^2-1 : ℚ[X])^d)) = 0 := by
  obtain ⟨q,hq⟩ := pow_sub_dvd_iterate_derivative_pow (X^2-1 : ℚ[X]) d k
  rw [hq, eval_mul, eval_pow, eval_sub, eval_pow, eval_X, eval_one, hx, sub_self,
    zero_pow (by omega : d-k ≠ 0), zero_mul]

/-- Repeated integration by parts moves k derivatives from the Rodrigues input to q. -/
theorem rodrigues_parts (d k : ℕ) (h : k ≤ d) (q : ℚ[X]) :
    integralQ (derivative^[k] ((X^2-1)^d) * q) =
      (-1:ℚ)^k * integralQ ((X^2-1)^d * derivative^[k] q) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', integralQ_parts, rodrigues_boundary d k h 1 (by norm_num),
      rodrigues_boundary d k h (-1) (by norm_num), ih (by omega), Function.iterate_succ_apply,
      pow_succ]
    ring

theorem orthogonal_rodrigues (d : ℕ) (q : ℚ[X]) (h : q.natDegree < d) :
    integralQ (derivative^[d] ((X^2-1)^d) * q) = 0 := by
  rw [rodrigues_parts d d le_rfl, iterate_derivative_eq_zero h, mul_zero,
    integralQ_zero, mul_zero]

private lemma endpoint_derivative (p : ℚ[X]) :
    integralQ (derivative ((X^2-1)*p)) = 0 := by
  rw [integralQ_derivative]
  norm_num

/-- The identity behind the adjoint of the Legendre ladder operator. -/
theorem parts_ladder (s : ℕ) (p q : ℚ[X]) :
    integralQ (q * ((X^2-1)*derivative p - C (s:ℚ)*X*p)) =
    -integralQ (p * ((X^2-1)*derivative q + C ((s:ℚ)+2)*X*q)) := by
  rw [eq_neg_iff_add_eq_zero, ← integralQ_add]
  have he : q * ((X^2-1)*derivative p - C (s:ℚ)*X*p) +
      p * ((X^2-1)*derivative q + C ((s:ℚ)+2)*X*q) =
      derivative ((X^2-1)*(p*q)) := by
    rw [derivative_mul, derivative_mul, derivative_sub, derivative_one,
      derivative_X_sq, map_add]
    ring
  rw [he, endpoint_derivative]

theorem adjoint_degree (s : ℕ) (q : ℚ[X]) :
    ((X^2-1)*derivative q + C ((s:ℚ)+2)*X*q).natDegree ≤ q.natDegree+1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · by_cases h : q.natDegree = 0
    · simp [derivative_of_natDegree_zero h]
    have hd := natDegree_derivative_le q
    have h2 : (X^2-1:ℚ[X]).natDegree ≤ 2 := by
      apply (natDegree_sub_le _ _).trans
      simp
    apply natDegree_mul_le.trans
    omega
  · apply natDegree_mul_le.trans
    have h1 := natDegree_mul_le (p:=C ((s:ℚ)+2)) (q:=X)
    rw [natDegree_C, natDegree_X] at h1
    omega

private lemma rodrigues_input_step (d : ℕ) :
    (2*((d:ℚ)+1)+1) * integralQ ((X^2-1)^(d+1)) =
      -(2*((d:ℚ)+1)) * integralQ ((X^2-1)^d) := by
  have h := endpoint_derivative ((X^2-1)^d * X)
  have he : derivative (((X^2-1)^(d+1))*X : ℚ[X]) =
      C (2*((d:ℚ)+1)+1) * (X^2-1)^(d+1) + C (2*((d:ℚ)+1)) * (X^2-1)^d := by
    rw [derivative_mul, derivative_pow_succ, derivative_sub, derivative_X_sq, derivative_one,
      derivative_X, pow_succ]
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring
  rw [← mul_assoc, ← pow_succ', he, integralQ_add, integralQ_C_mul, integralQ_C_mul] at h
  linear_combination h

theorem rodrigues_input_pos (d : ℕ) :
    0 < (-1:ℚ)^d * integralQ ((X^2-1)^d) := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, integralQ_of_derivative derivative_X]
    norm_num
  | succ d ih =>
    have h := rodrigues_input_step d
    have hp : (0:ℚ) < 2*((d:ℚ)+1)+1 := by positivity
    apply pos_of_mul_pos_left _ hp.le
    rw [pow_succ]
    have hh := mul_pos (show (0:ℚ) < 2*((d:ℚ)+1) by positivity) ih
    convert hh using 1
    linear_combination -((-1:ℚ)^d) * h

theorem top_derivative (p : ℚ[X]) (d : ℕ) (hdeg : p.natDegree = d) (hm : p.Monic) :
    derivative^[d] p = C (d.factorial:ℚ) := by
  have h : (derivative^[d] p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [hdeg] using natDegree_iterate_derivative p d)
  rw [eq_C_of_natDegree_eq_zero h, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_eq_factorial_mul_choose]
  rw [← hdeg, coeff_natDegree]
  simp [hm.leadingCoeff]

/-- Orthogonality to every polynomial of degree strictly below d. -/
theorem legendre_orthogonal (d : ℕ) (q : ℚ[X]) (h : q.natDegree < d) :
    integralQ (legendre d * q) = 0 := by
  rw [rodrigues, mul_assoc, integralQ_C_mul, orthogonal_rodrigues d q h, mul_zero]

theorem legendre_orthogonal_pair {i j : ℕ} (h : i ≠ j) :
    integralQ (legendre i * legendre j) = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [mul_comm, legendre_orthogonal _ _ (by rw [legendre_degree]; exact h)]
  · exact legendre_orthogonal _ _ (by rw [legendre_degree]; exact h)

/-- No diagonal term of the orthogonality relations vanishes. -/
theorem legendre_norm_pos (d : ℕ) : 0 < integralQ (legendre d * legendre d) := by
  conv_rhs => arg 1; lhs; rw [rodrigues]
  rw [mul_assoc, integralQ_C_mul, rodrigues_parts d d le_rfl,
    top_derivative _ _ (legendre_degree d) (legendre_monic d), mul_comm _ (C _),
    integralQ_C_mul]
  have h1 : 0 < (d.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos d
  have h2 : 0 < ((2*d).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (2*d)
  have h3 := mul_pos (div_pos h1 h2) (mul_pos h1 (rodrigues_input_pos d))
  convert h3 using 1
  ring

/-- The ladder operator has no component of degree below d-1. -/
theorem ladder_orthogonal (d s : ℕ) (q : ℚ[X]) (h : q.natDegree + 1 < d) :
    integralQ (q * ladderOp s (legendre d)) = 0 := by
  rw [ladderOp, parts_ladder,
    legendre_orthogonal d _ ((adjoint_degree s q).trans_lt h), neg_zero]

end Signed
