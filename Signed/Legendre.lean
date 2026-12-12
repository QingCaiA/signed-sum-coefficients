import Signed.Expansion
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators

/-! The univariate Legendre polynomials and their Rodrigues representation. -/

noncomputable section
namespace Signed
open Polynomial Finset

noncomputable def legendre (d : ℕ) : ℚ[X] :=
  ∑ j ∈ range (d/2+1), C (c d j / 64^j) * X^(d-2*j)

noncomputable def ladderOp (s : ℕ) (p : ℚ[X]) : ℚ[X] :=
  (X^2-1)*derivative p - C (s:ℚ)*X*p

private lemma leadCoeff_legendre (d : ℕ) : (legendre d).coeff d = 1 := by
  rw [legendre, finset_sum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [coeff_C_mul_X_pow, c_first]
  · intro j hj hj'
    rw [mem_range] at hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

private lemma legendre_bound (d : ℕ) : (legendre d).natDegree ≤ d := by
  unfold legendre
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem legendre_monic (d : ℕ) : (legendre d).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one d (legendre_bound d) (leadCoeff_legendre d)

theorem legendre_degree (d : ℕ) : (legendre d).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero (legendre_bound d)
    (by rw [leadCoeff_legendre]; exact one_ne_zero)

/-- Two successive descending products, compared by removing the same two
factors at either end of the product of length d+2. -/
private lemma desc_step (d j : ℕ) (h : 2*(j+1) ≤ d) :
    2*((d:ℚ)-j)*(2*d-1-2*j)* ↑((2*(d-(j+1))).descFactorial d) =
    (d-2*j : ℚ)*(d-2*j-1)* ↑((2*(d-j)).descFactorial d) := by
  have ha := Nat.descFactorial_mul_descFactorial (n := 2*(d-j)) (m := d+2)
    (k := 2) (by omega)
  have hb := Nat.descFactorial_mul_descFactorial (n := 2*(d-j)) (m := d+2)
    (k := d) (by omega)
  have hh := ha.trans hb.symm
  rw [show 2*(d-j)-2 = 2*(d-(j+1)) by omega, Nat.add_sub_cancel,
    show d+2-d = 2 by omega, show 2*(d-j)-d = d-2*j by omega] at hh
  have hc (k : ℕ) : k.descFactorial 2 = (k-1)*k := by
    rw [show 2 = 1+1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
  rw [hc, hc] at hh
  have he := congrArg (Nat.cast : ℕ → ℚ) hh
  push_cast [Nat.cast_sub (show j ≤ d by omega), Nat.cast_sub (show 2*j ≤ d by omega),
    Nat.cast_sub (show 1 ≤ 2*(d-j) by omega), Nat.cast_sub (show 1 ≤ d-2*j by omega)] at he
  linear_combination he

private noncomputable def raw (d j : ℕ) : ℚ :=
  (-1)^j * (d.choose j : ℚ) * ↑((2*(d-j)).descFactorial d)

private lemma raw_step (d j : ℕ) (h : 2*(j+1) ≤ d) :
    2*((j:ℚ)+1)*(2*d-1-2*j)*raw d (j+1) =
      -((d:ℚ)-2*j)*(d-2*j-1)*raw d j := by
  have hc := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq d j)
  push_cast [Nat.cast_sub (show j ≤ d by omega)] at hc
  unfold raw
  rw [pow_succ]
  linear_combination
    -2*(-1:ℚ)^j*(2*d-1-2*j)*↑((2*(d-(j+1))).descFactorial d)*hc -
    (-1:ℚ)^j*↑(d.choose j)*desc_step d j h

private lemma raw_eq (d j : ℕ) (h : 2*j ≤ d) :
    c d j / 64^j = ((d.factorial:ℚ) / (↑(2*d).factorial:ℚ)) * raw d j := by
  induction j with
  | zero =>
    have hh := Nat.factorial_mul_descFactorial (n := 2*d) (k := d) (by omega)
    rw [show 2*d-d=d by omega] at hh
    simp only [raw, c_first, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      tsub_zero, div_one]
    rw [div_mul_eq_mul_div, ← Nat.cast_mul, hh, div_self (by exact_mod_cast Nat.factorial_ne_zero _)]
  | succ j ih =>
    have hi := ih (by omega)
    have hq : 2*((j:ℚ)+1) ≤ d := by exact_mod_cast h
    have hj : 0 ≤ (j:ℚ) := by positivity
    have hn : (2*d-1-2*j:ℚ) ≠ 0 := by linarith
    have hm : ((j:ℚ)+1) ≠ 0 := by positivity
    let a : ℚ := (d.factorial:ℚ) / (↑(2*d).factorial:ℚ)
    change c d (j+1) / 64^(j+1) = a * raw d (j+1)
    change c d j / 64^j = a * raw d j at hi
    rw [pow_succ, div_eq_iff (by positivity)]
    rw [div_eq_iff (by positivity)] at hi
    apply mul_left_cancel₀ (mul_ne_zero hm hn)
    linear_combination c_step h - 32*(64:ℚ)^j*a*raw_step d j h -
      32*(d-2*j:ℚ)*(d-2*j-1)*hi

private lemma binom_poly (d : ℕ) :
    ((X:ℚ[X])^2-1)^d = ∑ j ∈ range (d+1),
      C ((-1:ℚ)^j * (d.choose j : ℚ)) * X^(2*(d-j)) := by
  rw [show ((X:ℚ[X])^2-1) = (-1)+X^2 by ring, add_pow]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_pow, map_neg, map_one, map_natCast, pow_mul]
  ring

/-- Rodrigues' formula with leading coefficient one. -/
theorem rodrigues (d : ℕ) :
    legendre d = C ((d.factorial:ℚ) / (↑(2*d).factorial:ℚ)) *
      derivative^[d] ((X^2-1)^d) := by
  rw [binom_poly, iterate_derivative_sum, mul_sum]
  unfold legendre
  calc
    _ = ∑ j ∈ range (d/2+1),
        C ((d.factorial:ℚ) / (↑(2*d).factorial:ℚ)) *
        derivative^[d] (C ((-1:ℚ)^j * (d.choose j : ℚ)) * X^(2*(d-j))) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [raw_eq d j (by omega), iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_C_mul, show 2*(d-j)-d = d-2*j by omega]
      unfold raw
      simp only [map_mul]
      ring
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro j hj hj'
      rw [mem_range] at hj hj'
      rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
        Nat.descFactorial_of_lt (show 2*(d-j)<d by omega)]
      simp

/-- A polynomial form of the relation B_d = w^d p_d(H/w). -/
theorem basisAt_legendre {A : Type} [CommRing A] (ι : ℚ →+* A) (z w y : A)
    (h : w^2 = 64*y) (d : ℕ) :
    basisAt ι (w*z) y d = w^d * (legendre d).eval₂ ι z := by
  rw [legendre, eval₂_finset_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, mul_pow]
  have hw : w^d = (64:A)^j * y^j * w^(d-2*j) := by
    rw [← mul_pow, ← h, ← pow_mul, ← pow_add, Nat.add_sub_of_le (by omega : 2*j ≤ d)]
  have hc : ι (c d j / 64^j) * 64^j = ι (c d j) := by
    have hh := congrArg ι (div_mul_cancel₀ (c d j) (by positivity : (64:ℚ)^j ≠ 0))
    simpa only [map_mul, map_pow, map_ofNat] using hh
  rw [hw, ← hc]
  ring

theorem B_legendre (d : ℕ) :
    B d = ∑ j ∈ range (d/2+1),
        MvPolynomial.C (c d j / 64^j) * (64*P)^j * H^(d-2*j) := by
  apply sum_congr rfl
  intro j _
  have hc := congrArg (MvPolynomial.C : ℚ →+* R)
    (div_mul_cancel₀ (c d j) (by positivity : (64:ℚ)^j ≠ 0))
  simp only [map_mul, map_pow, map_ofNat] at hc
  rw [mul_pow, ← hc]
  ring

/-- Univariate expansion with exactly the same u as in the homogeneous proof. -/
theorem legendre_expansion (m : ℕ) :
    ((X:ℚ[X])^2-1)^m = ∑ r ∈ range (m+1), C (u m r) * legendre (2*(m-r)) := by
  have h64 : (64:ℚ[X]) * C (1/64:ℚ) = 1 := by
    have hh := congrArg (C : ℚ →+* ℚ[X]) (show 64 * (1/64:ℚ) = 1 by norm_num)
    simpa only [map_mul, map_ofNat, map_one] using hh
  have he := expansion_at (C : ℚ →+* ℚ[X]) X (C (1/64:ℚ)) m
  rw [h64] at he
  rw [he]
  apply sum_congr rfl
  intro r _
  have hb := basisAt_legendre (C : ℚ →+* ℚ[X]) X 1 (C (1/64:ℚ))
    (by rw [one_pow, h64]) (2*(m-r))
  rw [one_mul, one_pow, one_mul] at hb
  rw [hb]
  have hz : (legendre (2*(m-r))).eval₂ C X = legendre (2*(m-r)) := by simp
  rw [hz, map_mul, map_pow, map_ofNat, mul_right_comm _ (C (u m r)),
    ← mul_pow, h64, one_pow, one_mul]

end Signed
