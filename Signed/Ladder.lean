import Signed.Legendre

/-! A coefficient proof of the first-order Legendre operator identity. -/

noncomputable section
namespace Signed
open Polynomial Finset

/-- The coefficient outside the degree bound is zero, including the
extra constant term that the degree-(d+1) polynomial has when d is odd. -/
private noncomputable def cut (d j : ℕ) : ℚ := if 2*j ≤ d then c d j else 0

private noncomputable def downCoef (s d : ℕ) : ℚ :=
  (d:ℚ)^2*(d+s+1)/((2*d-1)*(2*d+1))

private lemma ladder_coeff (s d j : ℕ) (hj : 2*(j+1) ≤ d+1) :
    ((d:ℚ)-2*j-2-s)*cut d (j+1) - 64*((d:ℚ)-2*j)*c d j =
      ((d:ℚ)-s)*c (d+1) (j+1) - downCoef s d * 64 * c (d-1) j := by
  have h₁ : (j+1 : ℚ) * (2*d-1-2*j) * cut d (j+1) =
      -32 * (d-2*j : ℚ) * (d-2*j-1) * c d j := by
    unfold cut
    split_ifs with h
    · exact c_step h
    · have ht : (d:ℚ) = 2*j+1 := by exact_mod_cast (show d = 2*j+1 by omega)
      rw [ht]
      ring
  have h₂ := c_diagonal hj
  have h₃ := c_contiguous (d := d-1) (j := j) (by omega)
  rw [show d-1+1 = d by omega, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h₃
  have hd : 2 * ((j:ℚ) + 1) ≤ (d:ℚ)+1 := by exact_mod_cast hj
  have hj' : 0 ≤ (j:ℚ) := by positivity
  have hn : (2*d-1 : ℚ) ≠ 0 := by linarith
  have hp : (2*d+1 : ℚ) ≠ 0 := by positivity
  have he : ((j:ℚ)+1)*(2*d-1-2*j) ≠ 0 := mul_ne_zero (by positivity) (by linarith)
  unfold downCoef
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_sub_iff_add_eq, add_comm,
    ← eq_sub_iff_add_eq, div_eq_iff (mul_ne_zero hn hp)]
  apply mul_left_cancel₀ he
  linear_combination ((d:ℚ)-2*j-2-s)*(2*d+1)*(2*d-1)*h₁ -
    ((d:ℚ)-s)*(2*d-1-2*j)*(2*d-1)*h₂ + 64*(d:ℚ)*(d+s+1)*(j+1)*h₃

private noncomputable def hiP (s d j : ℕ) : ℚ[X] :=
  C ((((d:ℚ)-2*j-s)*cut d j) / 64^j) * X^(d+1-2*j)

private noncomputable def loP (d j : ℕ) : ℚ[X] :=
  C ((((d:ℚ)-2*j)*c d j) / 64^j) * X^(d-1-2*j)

private lemma ladder_action (s d j : ℕ) (hj : 2*j ≤ d) :
    ladderOp s (C (c d j / 64^j) * X^(d-2*j)) = hiP s d j - loP d j := by
  unfold ladderOp hiP loP cut
  rw [if_pos hj, derivative_C_mul, derivative_X_pow]
  rcases eq_or_lt_of_le hj with ht | ht
  · have hq : (d:ℚ) = 2*j := by exact_mod_cast ht.symm
    rw [show d-2*j = 0 by omega, show d+1-2*j=1 by omega, hq]
    simp only [Nat.cast_zero, pow_zero, pow_one, div_eq_mul_inv, map_mul, map_zero,
      map_sub, map_ofNat]
    ring
  · rw [Nat.cast_sub hj]
    push_cast
    have h1 : (X:ℚ[X])^(d-2*j) = X * X^(d-2*j-1) := by
      rw [← pow_succ', show d-2*j-1+1 = d-2*j by omega]
    have h2 : (X:ℚ[X])^(d+1-2*j) = X^2 * X^(d-2*j-1) := by
      rw [← pow_add, show 2+(d-2*j-1) = d+1-2*j by omega]
    rw [h1, h2, show d-1-2*j = d-2*j-1 by omega]
    simp only [div_eq_mul_inv, map_mul, map_sub, map_ofNat]
    ring

private lemma action_sums (s d : ℕ) (hd : 0 < d) :
    ladderOp s (legendre d) =
    C ((d:ℚ)-s) * X^(d+1) + ∑ j ∈ range ((d-1)/2+1), (hiP s d (j+1) - loP d j) := by
  have hlo : ∑ j ∈ range ((d-1)/2+1), loP d j = ∑ j ∈ range (d/2+1), loP d j := by
    apply sum_subset (range_mono (by omega))
    intro i hi hij
    rw [mem_range] at hi hij
    have he : (d:ℚ) = 2*i := by exact_mod_cast (show d = 2*i by omega)
    simp [loP, he]
  have hhi : ∑ j ∈ range (d/2+1), hiP s d j = ∑ j ∈ range ((d+1)/2+1), hiP s d j := by
    apply sum_subset (range_mono (by omega))
    intro i _ hij
    rw [mem_range] at hij
    simp [hiP, cut, show ¬ 2*i ≤ d by omega]
  calc
    _ = ∑ j ∈ range (d/2+1), (hiP s d j - loP d j) := by
      unfold ladderOp legendre
      rw [derivative_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      exact ladder_action s d j (by omega)
    _ = _ := by
      rw [sum_sub_distrib, hhi, ← hlo,
        show (d+1)/2 = (d-1)/2+1 by omega, sum_range_succ' (hiP s d),
        sum_sub_distrib, show hiP s d 0 = C ((d:ℚ)-s) * X^(d+1) by
          simp [hiP, cut, c_first]]
      ring

private lemma pair_sum (s d j : ℕ) (hj : 2*(j+1) ≤ d+1) :
    hiP s d (j+1) - loP d j =
      C ((d:ℚ)-s) * (C (c (d+1) (j+1) / 64^(j+1)) * X^(d+1-2*(j+1))) -
      C (downCoef s d) * (C (c (d-1) j / 64^j) * X^(d-1-2*j)) := by
  have h : (((d:ℚ)-2*↑(j+1:ℕ)-s)*cut d (j+1)) / 64^(j+1) -
          (((d:ℚ)-2*j)*c d j) / 64^j =
      ((d:ℚ)-s) * (c (d+1) (j+1) / 64^(j+1)) - downCoef s d * (c (d-1) j / 64^j) := by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have ha : (64:ℚ)^j ≠ 0 := by positivity
    apply mul_right_cancel₀ (mul_ne_zero ha (by norm_num : (64:ℚ) ≠ 0))
    rw [sub_mul _ _ ((64:ℚ)^j*64), sub_mul _ _ ((64:ℚ)^j*64), mul_assoc ((d:ℚ)-s), mul_assoc (downCoef s d),
        div_mul_cancel₀ _ (mul_ne_zero ha (by norm_num)), div_mul_cancel₀ _ (mul_ne_zero ha (by norm_num))]
    rw [← mul_assoc _ ((64:ℚ)^j), div_mul_cancel₀ _ ha, ← mul_assoc _ ((64:ℚ)^j),
        div_mul_cancel₀ _ ha]
    linear_combination ladder_coeff s d j hj
  unfold hiP loP
  rw [show d+1-2*(j+1)=d-1-2*j by omega, ← sub_mul,
      ← mul_assoc, ← mul_assoc, ← sub_mul, ← map_mul, ← map_mul,
      ← map_sub, ← map_sub, h]

/-- The two-term action of (X²-1)∂ - sX on monic Legendre polynomials. -/
theorem ladder_legendre (s d : ℕ) (hd : 0 < d) :
    ladderOp s (legendre d) = C ((d:ℚ)-s)*legendre (d+1) -
      C ((d:ℚ)^2*(d+s+1)/((2*d-1)*(2*d+1))) * legendre (d-1) := by
  rw [action_sums s d hd]
  change _ = C ((d:ℚ)-s)*legendre (d+1) - C (downCoef s d)*legendre (d-1)
  unfold legendre
  rw [show (d+1)/2 = (d-1)/2+1 by omega,
      sum_range_succ' (fun j => C (c (d+1) j / 64^j) * X^(d+1-2*j)), c_first, pow_zero,
      div_one, map_one, one_mul, Nat.mul_zero, Nat.sub_zero, mul_add, add_comm _ (C _ * X^(d+1)),
      add_sub_assoc, mul_sum, mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  exact pair_sum s d j (by omega)

theorem ladder_zero (s : ℕ) : ladderOp s (legendre 0) = -C (s:ℚ) * legendre 1 := by
  simp [ladderOp, legendre, c_first]

theorem ladder_annihilates (m : ℕ) : ladderOp (2*m) ((X^2-1)^m) = 0 := by
  cases m with
  | zero => simp [ladderOp]
  | succ m =>
    rw [ladderOp, derivative_pow, Nat.succ_sub_one, pow_succ (X^2-1)]
    simp only [derivative_sub, derivative_one, sub_zero, derivative_X_pow,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, map_mul, map_add,
      map_ofNat, map_one, Nat.reduceSub, pow_one]
    ring

theorem u_ne_zero {m r : ℕ} (hr : r ≤ m) : u m r ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [u_succ]
    dsimp only
    have hp : (2:ℚ) ≤ ↑(2*(m-r):ℕ) := by
      exact_mod_cast (show 2 ≤ 2*(m-r) by omega)
    have hd : 0 < (↑(2*(m-r):ℕ):ℚ) := by linarith
    have he : 0 < (2*(↑(2*(m-r):ℕ):ℚ)-1) := by linarith
    exact mul_ne_zero (ih (by omega)) (div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd.ne')) (by positivity)) (by positivity))

theorem u_ratio {m r : ℕ} (h : r < m) :
    let t : ℚ := ↑(2*(m-(r+1)):ℕ)
    u m (r+1) / u m r =
      -(t+2)^2 * (t+2*m+3) / (2*(r+1)*(2*t+3)*(2*t+5)) := by
  dsimp only
  rw [u_succ, mul_div_cancel_left₀ _ (u_ne_zero h.le)]
  rw [show 2*(m-r)=2*(m-(r+1))+2 by omega]
  push_cast
  congr 1 <;> ring

/-- The coefficient denoted by A_d in the degree comparison. -/
theorem legendre_second (d : ℕ) (hd : 1 ≤ d) :
    (legendre d).coeff (d-2) = -((d:ℚ)*(d-1)) / (2*(2*d-1)) := by
  by_cases he : d = 1
  · subst d; simp [legendre, coeff_C_mul_X_pow]
  have ht : 2 ≤ d := by omega
  rw [legendre, finset_sum_coeff, sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, Nat.mul_one, if_pos rfl, pow_one]
    have h := c_step (d := d) (j := 0) (by omega)
    rw [c_first] at h
    have hq : 2 ≤ (d:ℚ) := by exact_mod_cast ht
    rw [div_eq_div_iff (by norm_num) (by linarith)]
    push_cast at h
    linear_combination 2*h
  · intro j hj hj'
    rw [mem_range] at hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

/-- Every exponent that occurs has the same parity as the degree. -/
theorem legendre_parity (d k : ℕ) (hk : k % 2 ≠ d % 2) :
    (legendre d).coeff k = 0 := by
  rw [legendre, finset_sum_coeff]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

end Signed
