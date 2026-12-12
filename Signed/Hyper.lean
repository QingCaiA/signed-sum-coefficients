import Signed.Expansion

/-!
The Legendre coefficients combined with the four-variable coefficients Ct
give exactly the summands of the terminating hypergeometric series.
-/

noncomputable section
namespace Signed
open Finset

private lemma riseTail (a : ℚ) (n : ℕ) :
    rise a (n+1) = rise a n * (a+n) := prod_range_succ _ _

private lemma riseHead (a : ℚ) (n : ℕ) :
    rise a (n+1) = a * rise (a+1) n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [riseTail a (n+1), ih, riseTail (a+1)]
    push_cast
    ring

private lemma half_ne_nat (j t : ℕ) : (1/2 : ℚ) - t + j ≠ 0 := by
  rcases le_or_gt t j with h | h
  · have : (t:ℚ) ≤ j := by exact_mod_cast h
    linarith
  · have : (j:ℚ) + 1 ≤ t := by exact_mod_cast h
    linarith

private noncomputable def row (t j : ℕ) : ℚ := (j.factorial:ℚ) * rise (b t) j
private noncomputable def common (t : ℕ) : ℚ := (b t - 2)*(b t - 1)

private lemma row_ne (t j : ℕ) : row t j ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) ?_
  exact prod_ne_zero_iff.mpr fun i _ => half_ne_nat i t

private lemma shift_b (t : ℕ) : b (t+2) = b t - 2 := by
  unfold b; push_cast; ring

private lemma row_step (t j : ℕ) :
    row (t+2) (j+1) = row t j * common t * ((j+1 : ℚ) / (b t + j - 1)) := by
  have hn : b t + j - 1 ≠ 0 := by
    have hh := half_ne_nat j (t+1)
    push_cast at hh
    unfold b; intro eq; apply hh; linarith
  have hs : rise (b (t+2)) (j+1) * (b t + j - 1) = common t * rise (b t) j := by
    rw [shift_b, show b t + j - 1 = b t - 2 + ↑(j+1 : ℕ) by push_cast; ring,
      ← riseTail, riseHead (b t - 2), riseHead (b t - 2 + 1)]
    rw [show b t - 2 + 1 = b t - 1 by ring, sub_add_cancel]
    unfold common; ring
  unfold row
  rw [← mul_div_assoc, eq_div_iff hn, mul_assoc, hs, Nat.factorial_succ]
  push_cast
  ring

private lemma row_top (t : ℕ) :
    row (t+2) (2*(t+2)) * ((2*t+1 : ℚ)*(2*t+3)/(64*(t+1)*(t+2))) =
    row t (2*t) * (common t)^4 := by
  have hs : rise (b (t+2)) (2*t+4) = rise (b t) (2*t) * common t ^ 2 := by
    rw [shift_b, riseHead (b t - 2) (2*t+3), riseHead (b t - 2+1) (2*t+2)]
    rw [show b t - 2 + 1 = b t - 1 by ring, sub_add_cancel]
    rw [riseTail (b t) (2*t+1), riseTail (b t) (2*t)]
    unfold common b
    push_cast
    ring
  unfold row
  rw [show 2*(t+2) = 2*t+4 by omega, hs]
  rw [Nat.factorial_succ (2*t+3), Nat.factorial_succ (2*t+2),
      Nat.factorial_succ (2*t+1), Nat.factorial_succ (2*t)]
  rw [← mul_div_assoc, div_eq_iff (by positivity)]
  push_cast
  unfold common b
  ring

theorem Ct_step (t : ℕ) (μ : Fin 4 → ℕ) :
    Ct t μ = Ct (t+2) (fun i => μ i + 1) *
    ((2*t+1 : ℚ)*(2*t+3)/(64*(t+1)*(t+2))) *
      ∏ i, ((μ i:ℚ)+1) / (b t + μ i - 1) := by
  change row t (2*t) / (∏ i, row t (μ i)) =
    row (t+2) (2*(t+2)) / (∏ i, row (t+2) (μ i + 1)) * _ * _
  have h₁ : (∏ i, row t (μ i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => row_ne _ _
  have h₂ : (∏ i, row (t+2) (μ i + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => row_ne _ _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff h₁ h₂, row_top]
  simp only [row_step, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring


/-- The r-th term of the 7F6 at unity, without its Ct prefactor. -/
noncomputable def hypTerm (m : ℕ) (μ : Fin 4 → ℕ) (r : ℕ) : ℚ :=
  let a : ℚ := -2*(m:ℚ)-1/2
  (rise a r * rise (1+a/2) r * rise (-(m:ℚ)) r) /
    ((r.factorial:ℚ) * rise (a/2) r * rise (1+a+m) r) *
    ∏ i, rise (-(μ i:ℚ)) r / rise (1+a+μ i) r

private noncomputable def hypRatio (m r : ℕ) : ℚ :=
  let a : ℚ := -2*(m:ℚ)-1/2
  ((a+r)*(1+a/2+r)*(-(m:ℚ)+r)) / (((r:ℚ)+1)*(a/2+r)*(1+a+m+r))

private lemma hyp_next (m : ℕ) (μ : Fin 4 → ℕ) (r : ℕ) :
    hypTerm m μ (r+1) =
    hypTerm m μ r * hypRatio m r *
      ∏ i, (-(μ i:ℚ) + r) / (1 + (-2*(m:ℚ)-1/2) + μ i + r) := by
  have hx (a : ℚ) : (∏ i, rise (-(μ i:ℚ)) (r+1) / rise (1+a+μ i) (r+1)) =
     (∏ i, rise (-(μ i:ℚ)) r / rise (1+a+μ i) r) *
      ∏ i, (-(μ i:ℚ) + r) / (1+a+μ i+r) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [riseTail, riseTail (1+a+μ i), div_mul_div_comm]
  have hp (a : ℚ) :
      (rise a (r+1) * rise (1+a/2) (r+1) * rise (-(m:ℚ)) (r+1)) /
        (((r+1).factorial:ℚ) * rise (a/2) (r+1) * rise (1+a+m) (r+1)) =
      (rise a r * rise (1+a/2) r * rise (-(m:ℚ)) r) /
        ((r.factorial:ℚ) * rise (a/2) r * rise (1+a+m) r) *
      (((a+r)*(1+a/2+r)*(-(m:ℚ)+r)) / (((r:ℚ)+1)*(a/2+r)*(1+a+m+r))) := by
    simp only [riseTail, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_div_comm]
    congr 1 <;> ring
  unfold hypTerm hypRatio
  dsimp only
  rw [hp, hx]
  ring


private lemma pref_ratio {m r : ℕ} (h : r < m) :
    let t : ℚ := ↑(2*(m-(r+1)) : ℕ)
    64^(r+1)*u m (r+1) * ((2*t+1)*(2*t+3)/(64*(t+1)*(t+2))) =
      64^r*u m r * hypRatio m r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [show m = r+1+k by omega, u_succ, pow_succ]
  unfold hypRatio
  dsimp only
  rw [show r+1+k-r = k+1 by omega, show r+1+k-(r+1) = k by omega]
  push_cast
  have h₀ : 0 ≤ (k:ℚ) := by positivity
  have h₁ : (-2*((r:ℚ)+1+k)-1/2)/2 + r ≠ 0 := by linarith
  have h₂ : 1+(-2*((r:ℚ)+1+k)-1/2)+(r+1+k)+r ≠ 0 := by linarith
  have h₃ : 2*(2*((k:ℚ)+1))-1 ≠ 0 := by linarith
  symm
  rw [← mul_div_assoc, div_eq_iff (mul_ne_zero (mul_ne_zero (by positivity) h₁) h₂)]
  field_simp
  ring

private lemma coords_ratio {m r : ℕ} (μ : Fin 4 → ℕ) (hr : r < m) (h : ∀ i, r+1 ≤ μ i) :
    (∏ i, ((↑(μ i - (r+1)) : ℚ)+1) / (b (2*(m-(r+1))) + ↑(μ i - (r+1)) - 1)) =
      ∏ i, (-(μ i:ℚ) + r) / (1 + (-2*(m:ℚ)-1/2) + μ i + r) := by
  have hi (i : Fin 4) :
      ((↑(μ i - (r+1)) : ℚ)+1) / (b (2*(m-(r+1))) + ↑(μ i - (r+1)) - 1) =
      (-1) * ((-(μ i:ℚ) + r) / (1 + (-2*(m:ℚ)-1/2) + μ i + r)) := by
    unfold b
    push_cast [Nat.cast_sub hr, Nat.cast_sub (h i)]
    rw [← mul_div_assoc]
    congr 1 <;> ring
  simp only [hi, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  norm_num


/-- Each coefficient in the expansion is exactly the corresponding
hypergeometric term multiplied by the common prefactor. -/
theorem hyper_term {m r : ℕ} (μ : Fin 4 → ℕ) (hr : r ≤ m) (hμ : ∀ i, r ≤ μ i) :
    64^r*u m r * Ct (2*(m-r)) (fun i => μ i-r) = Ct (2*m) μ * hypTerm m μ r := by
  induction r with
  | zero => simp [hypTerm, rise]
  | succ r ih =>
    have ih' := ih (by omega) (fun i => (Nat.le_succ r).trans (hμ i))
    let t := 2*(m-(r+1))
    let ν : Fin 4 → ℕ := fun i => μ i-(r+1)
    let A : ℚ := (2*t+1 : ℚ)*(2*t+3)/(64*(t+1)*(t+2))
    let D : ℚ := ∏ i, (-(μ i:ℚ) + r) / (1 + (-2*(m:ℚ)-1/2) + μ i + r)
    have hc : Ct t ν = Ct (2*(m-r)) (fun i => μ i-r) * A * D := by
      rw [Ct_step, show t+2 = 2*(m-r) by unfold t; omega,
        show (fun i => ν i + 1) = (fun i => μ i-r) by
          funext i; have := hμ i; unfold ν; omega]
      exact congrArg (fun z => Ct (2*(m-r)) (fun i => μ i-r) * A * z) (coords_ratio μ hr hμ)
    have hu : 64^(r+1)*u m (r+1) * A = 64^r*u m r * hypRatio m r := pref_ratio hr
    change 64^(r+1)*u m (r+1) * Ct t ν = _
    rw [hc, hyp_next]
    calc
      _ = 64^(r+1)*u m (r+1) * A * Ct (2*(m-r)) (fun i => μ i-r) * D := by ring
      _ = 64^r*u m r * Ct (2*(m-r)) (fun i => μ i-r) * hypRatio m r * D := by rw [hu]; ring
      _ = _ := by rw [ih']; unfold D; ring

/-- Replace the triangular coefficient sum by the terminating 7F6. -/
theorem hyper_sum (m : ℕ) (μ : Fin 4 → ℕ) :
    (∑ r ∈ range (m+1), if ∀ i, r ≤ μ i then
      64^r*u m r * Ct (2*(m-r)) (fun i => μ i-r) else 0) =
    Ct (2*m) μ * ∑ r ∈ range (m+1), if ∀ i, r ≤ μ i then hypTerm m μ r else 0 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  split_ifs with h
  · exact hyper_term μ (Nat.le_of_lt_succ (mem_range.mp hr)) h
  · rw [mul_zero]


/-- None of the lower parameters has a vanishing rising factorial. -/
theorem hyp_den_ne (m : ℕ) (μ : Fin 4 → ℕ) (r : ℕ) :
    let a : ℚ := -2*(m:ℚ)-1/2
    ((r.factorial:ℚ) * rise (a/2) r * rise (1+a+m) r) ≠ 0 ∧
      ∀ i, rise (1+a+μ i) r ≠ 0 := by
  dsimp only
  constructor
  · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) ?_) ?_
    · apply prod_ne_zero_iff.mpr
      intro j _
      rcases le_or_gt j m with h | h
      · have : (j:ℚ) ≤ m := by exact_mod_cast h
        linarith
      · have : (m:ℚ)+1 ≤ j := by exact_mod_cast h
        linarith
    · apply prod_ne_zero_iff.mpr
      intro j _ hz
      apply half_ne_nat j m; linarith
  · intro i
    apply prod_ne_zero_iff.mpr
    intro j _ hz
    have he := half_ne_nat (μ i+j) (2*m)
    push_cast at he
    apply he; linarith

private theorem rise_neg_zero {x r : ℕ} (h : x < r) : rise (-(x:ℚ)) r = 0 := by
  rw [rise, prod_eq_zero (mem_range.mpr h : x ∈ range r)]
  exact neg_add_cancel _

/-- All terms after the first exhausted upper parameter vanish. -/
theorem hyp_terminates (m : ℕ) (μ : Fin 4 → ℕ) (r : ℕ) (h : m < r ∨ ∃ i, μ i < r) :
    hypTerm m μ r = 0 := by
  unfold hypTerm
  dsimp only
  rcases h with hm | ⟨i,hi⟩
  · rw [rise_neg_zero hm, mul_zero, zero_div, zero_mul]
  · rw [prod_eq_zero (mem_univ i), mul_zero]
    rw [rise_neg_zero hi, zero_div]

/-- Removing the explicit nonnegativity test on the hypergeometric side. -/
theorem hyper_sum_plain (m : ℕ) (μ : Fin 4 → ℕ) :
    (∑ r ∈ range (m+1), if ∀ i, r ≤ μ i then
      64^r*u m r * Ct (2*(m-r)) (fun i => μ i-r) else 0) =
    Ct (2*m) μ * ∑ r ∈ range (m+1), hypTerm m μ r := by
  rw [hyper_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  split_ifs with h
  · rfl
  · push_neg at h
    exact (hyp_terminates m μ r (Or.inr h)).symm


end Signed
