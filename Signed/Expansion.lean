import Signed.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Sum

/-!
An algebraic Legendre expansion. The adjacent rows of the triangular array
of coefficients of B satisfy a first-order contiguous relation. Combining it
with the recurrence in a row gives the coefficient form of the Legendre
ladder identity. The resulting sum telescopes without integrals.
-/

noncomputable section
namespace Signed
open MvPolynomial Finset

theorem c_first (d : ℕ) : c d 0 = 1 := by
  have hf : (↑d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  simp [c, rise, div_self hf]

theorem c_step {d j : ℕ} (hj : 2 * (j+1) ≤ d) :
    (j + 1 : ℚ) * (2*d-1-2*j) * c d (j+1) =
    -32 * (d-2*j : ℚ) * (d-2*j-1) * c d j := by
  have hd : 2 * ((j:ℚ) + 1) ≤ d := by exact_mod_cast hj
  have hr : rise (b d) j ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' : (i:ℚ) < j := by exact_mod_cast mem_range.mp hi
    unfold b
    linarith
  have hb : b d + (j:ℚ) ≠ 0 := by unfold b; linarith
  have hf : (↑(d-2*(j+1)).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hg : (↑j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have he : rise (b d) (j+1) = rise (b d) j * (b d + j) := prod_range_succ _ _
  unfold c
  have hL : (↑(d-2*(j+1)).factorial : ℚ) * ↑(j+1).factorial * rise (b d) (j+1) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (mul_ne_zero hf (by exact_mod_cast Nat.factorial_ne_zero _)) (mul_ne_zero hr hb)
  have hR : (↑(d-2*j).factorial : ℚ) * ↑j.factorial * rise (b d) j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) hg) hr
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hL hR]
  rw [he, show d-2*j = (d-2*(j+1))+1+1 by omega, Nat.factorial_succ j,
      Nat.factorial_succ (d-2*(j+1)+1), Nat.factorial_succ (d-2*(j+1)), pow_succ]
  push_cast [Nat.cast_sub hj]
  unfold b
  ring

theorem c_contiguous {d j : ℕ} (hj : 2*j ≤ d) :
    (d+1 : ℚ) * (2*d+1-2*j) * c d j =
      (d+1-2*j : ℚ) * (2*d+1) * c (d+1) j := by
  induction j with
  | zero => simp only [c_first, Nat.cast_zero]; ring
  | succ j ih =>
    have h₁ := c_step hj
    have h₂ := c_step (d := d+1) (j := j) (by omega)
    have h₃ := ih (by omega)
    have hd : 2 * ((j:ℚ) + 1) ≤ d := by exact_mod_cast hj
    push_cast at h₂ ⊢
    have hne : ((j:ℚ)+1)*(2*d+1-2*j) ≠ 0 :=
      mul_ne_zero (by positivity) (by linarith)
    apply mul_left_cancel₀ hne
    linear_combination ((d:ℚ)+1)*(2*d+1-2*j)*h₁ -
      (d-1-2*j : ℚ)*(2*d+1)*h₂ - 32*(d-2*j : ℚ)*(d-2*j-1)*h₃

theorem c_diagonal {d j : ℕ} (hj : 2*(j+1) ≤ d+1) :
    (j+1 : ℚ)*(2*d+1)*c (d+1) (j+1) =
    -32*(d+1 : ℚ)*(d-2*j)*c d j := by
  have h₂ := c_step (d := d+1) (j := j) (by omega)
  have h₃ := c_contiguous (d := d) (j := j) (by omega)
  have hd : 2 * ((j:ℚ) + 1) ≤ (d:ℚ)+1 := by exact_mod_cast hj
  have hjp : 0 ≤ (j:ℚ) := by positivity
  push_cast at h₂
  have hne : (2*d+1-2*j : ℚ) ≠ 0 := by linarith
  apply mul_left_cancel₀ hne
  linear_combination (2*d+1 : ℚ)*h₂ + 32*(d-2*j : ℚ)*h₃


/-- The coefficient form of the Legendre ladder identity. -/
private lemma ladder {d j : ℕ} (hj : 2*(j+1) ≤ d) (r : ℕ) :
    (j+r+1 : ℚ) * c d (j+1) + 32*(d-2*j : ℚ)*c d j =
    r * c (d+1) (j+1) +
      (32*(d:ℚ)^2*(2*d+2*r+1) / ((2*d-1)*(2*d+1))) * c (d-1) j := by
  have h₁ := c_step hj
  have h₂ := c_diagonal (d := d) (j := j) (by omega)
  have h₃ := c_contiguous (d := d-1) (j := j) (by omega)
  rw [show d-1+1 = d by omega, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h₃
  have hd : 2 * ((j:ℚ) + 1) ≤ d := by exact_mod_cast hj
  have hj' : 0 ≤ (j:ℚ) := by positivity
  have hn : (2*d-1 : ℚ) ≠ 0 := by linarith
  have hp : (2*d+1 : ℚ) ≠ 0 := by positivity
  have he : ((j:ℚ)+1)*(2*d-1-2*j) ≠ 0 := mul_ne_zero (by positivity) (by linarith)
  rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff (mul_ne_zero hn hp)]
  apply mul_left_cancel₀ he
  linear_combination (j+r+1 : ℚ)*(2*d+1)*(2*d-1)*h₁ -
    (r:ℚ)*(2*d-1-2*j)*(2*d-1)*h₂ - 32*(d:ℚ)*(2*d+2*r+1)*(j+1)*h₃


/-- Expansion coefficient of the monic Legendre polynomial of degree 2(m-r). -/
noncomputable def u (m : ℕ) : ℕ → ℚ :=
  Nat.rec (motive := fun _ => ℚ) 1 (fun r prev =>
    let d : ℚ := ↑(2*(m-r) : ℕ)
    prev * (-d^2 * (d + 2*m + 1) / (2*(r+1)*(2*d-1)*(2*d+1))))

@[simp] theorem u_zero (m : ℕ) : u m 0 = 1 := rfl

theorem u_succ (m r : ℕ) :
    u m (r+1) =
      let d : ℚ := ↑(2*(m-r) : ℕ)
      u m r * (-d^2 * (d + 2*m + 1) / (2*(r+1)*(2*d-1)*(2*d+1))) := rfl

private noncomputable def scale (m r : ℕ) : ℚ := 64^r * u m r

private lemma scale_next {m r : ℕ} (h : r < m) :
    ((r:ℚ)+1)*scale m (r+1) =
      let d : ℚ := ↑(2*(m-r) : ℕ); -scale m r * (32*d^2*(2*d+2*r+1) / ((2*d-1)*(2*d+1))) := by
  have hr : 0 < (m:ℚ) - r := by exact sub_pos.mpr (by exact_mod_cast h)
  unfold scale
  rw [u_succ, pow_succ]
  dsimp only
  push_cast [Nat.cast_sub h.le]
  have hn : (2 * (2 * ((m:ℚ)-r)) - 1) ≠ 0 := by
    have ht : (r:ℚ)+1 ≤ m := by exact_mod_cast h
    linarith
  have hp : (2 * (2 * ((m:ℚ)-r)) + 1) ≠ 0 := by linarith
  field_simp
  ring

private noncomputable def entry (m j r : ℕ) : ℚ := scale m r * c (2*(m-r)) (j-r)

private noncomputable def boundary (m j r : ℕ) : ℚ :=
  (r:ℚ) * scale m r * c (2*(m-r)+1) (j+1-r)

private lemma telescope {m j r : ℕ} (hj : j < m) (hr : r ≤ j) :
    ((j:ℚ)+1)*entry m (j+1) r + (64 : ℚ)*(m-j : ℚ)*entry m j r =
    boundary m j r - boundary m j (r+1) := by
  have h := ladder (d := 2*(m-r)) (j := j-r) (by omega) r
  have h' := scale_next (show r < m by omega)
  dsimp only at h'
  have h1 : ((j-r:ℕ):ℚ)+r+1 = (j:ℚ)+1 := by
    rw [Nat.cast_sub hr]; ring
  have h2 : (32:ℚ)*((↑(2*(m-r) : ℕ):ℚ)-2*↑(j-r:ℕ)) = 64*(m-j : ℚ) := by
    push_cast [Nat.cast_sub hr, Nat.cast_sub (by omega : r ≤ m)]; ring
  rw [h1, h2] at h
  unfold entry boundary
  rw [show j+1-r = j-r+1 by omega, show 2*(m-(r+1))+1 = 2*(m-r)-1 by omega,
      show j+1-(r+1) = j-r by omega, Nat.cast_add, Nat.cast_one, h']
  linear_combination scale m r * h


private lemma weighted_sum {m j : ℕ} (h : j ≤ m) :
    ∑ r ∈ range (j+1), entry m j r = (-64 : ℚ)^j * ↑(m.choose j) := by
  induction j with
  | zero =>
    simp [entry, scale, c_first]
  | succ j ih =>
    have hj : j < m := h
    have hh : ((j:ℚ)+1) * (∑ r ∈ range (j+1), entry m (j+1) r) +
        (64 : ℚ)*(m-j : ℚ)*(∑ r ∈ range (j+1), entry m j r) =
        boundary m j 0 - boundary m j (j+1) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_range_sub' (boundary m j)]
      exact sum_congr rfl fun r hr => telescope hj (Nat.le_of_lt_succ (mem_range.mp hr))
    have hzero : boundary m j 0 = 0 := by simp [boundary]
    have hend : boundary m j (j+1) = ((j:ℚ)+1) * entry m (j+1) (j+1) := by
      simp only [entry, boundary, tsub_self, c_first, Nat.cast_add, Nat.cast_one]
      ring
    rw [ih hj.le, hzero, hend] at hh
    have hb : (m.choose (j+1) : ℚ) * (j+1 : ℚ) = (m.choose j : ℚ) * (m-j : ℚ) := by
      have hc := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq m j)
      push_cast [Nat.cast_sub hj.le] at hc
      exact hc
    rw [sum_range_succ, pow_succ]
    apply mul_left_cancel₀ (by positivity : ((j:ℚ)+1) ≠ 0)
    linear_combination hh + 64*(-64:ℚ)^j * hb

private lemma triangle {A : Type} [AddCommMonoid A] (m : ℕ) (f : ℕ → ℕ → A) :
    ∑ r ∈ range (m+1), ∑ i ∈ range (m-r+1), f (r+i) r =
    ∑ j ∈ range (m+1), ∑ r ∈ range (j+1), f j r := by
  calc
    _ = ∑ r ∈ range (m+1), ∑ j ∈ range (m+1), if r ≤ j then f j r else 0 := by
      apply sum_congr rfl
      intro r hr
      have hr' := mem_range.mp hr
      rw [← sum_filter, show (range (m+1)).filter (fun j => r ≤ j) = Ico r (m+1) by
        ext i; simp only [mem_filter, mem_range, mem_Ico]; exact and_comm]
      rw [sum_Ico_eq_sum_range, show m+1-r = m-r+1 by omega]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [← sum_filter, show (range (m+1)).filter (fun r => r ≤ j) = range (j+1) by
        ext i; simp only [mem_filter, mem_range]; omega]

/-- Homogeneous Legendre basis over an arbitrary rational algebra. -/
noncomputable def basisAt {A : Type} [CommRing A] (ι : ℚ →+* A) (x y : A) (d : ℕ) : A :=
  ∑ j ∈ range (d/2+1), ι (c d j) * y^j * x^(d-2*j)

theorem expansion_at {A : Type} [CommRing A] (ι : ℚ →+* A) (x y : A) (m : ℕ) :
    (x^2-64*y)^m =
    ∑ r ∈ range (m+1), ι (64^r*u m r) * y^r * basisAt ι x y (2*(m-r)) := by
  let f : ℕ → ℕ → A := fun j r =>
    ι (entry m j r) * y^j * x^(2*(m-j))
  symm
  calc
    _ = ∑ r ∈ range (m+1), ∑ i ∈ range (m-r+1), f (r+i) r := by
      apply sum_congr rfl
      intro r hr
      unfold basisAt
      rw [mul_sum, show 2*(m-r)/2 = m-r by omega]
      apply sum_congr rfl
      intro i hi
      dsimp only [f, entry, scale]
      rw [show r+i-r = i by omega, show 2*(m-r)-2*i = 2*(m-(r+i)) by omega,
          pow_add]
      simp only [map_mul]
      ring
    _ = ∑ j ∈ range (m+1), ∑ r ∈ range (j+1), f j r := triangle m f
    _ = _ := by
      rw [show x^2-64*y = (-64)*y + x^2 by ring, add_pow]
      apply sum_congr rfl
      intro j hj
      dsimp only [f]
      rw [← sum_mul, ← sum_mul, ← map_sum, weighted_sum (Nat.le_of_lt_succ (mem_range.mp hj)),
        map_mul, map_pow, map_natCast, map_neg, map_ofNat, mul_pow, pow_mul]
      ring

/-- The homogeneous version of the Legendre expansion of (z²-1)^m. -/
theorem expansion (m : ℕ) :
    (H^2-64*P)^m =
    ∑ r ∈ range (m+1), MvPolynomial.C (64^r*u m r) * P^r * B (2*(m-r)) :=
  expansion_at MvPolynomial.C H P m

end Signed
