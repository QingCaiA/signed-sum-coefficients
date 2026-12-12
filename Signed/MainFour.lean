import Signed.Product
import Signed.Double
import Signed.Hyper
import Signed.Basis
import Mathlib.Algebra.GeomSum

/-!
# Coefficients on up to four coordinates

Here Q n denotes the product in n+1 variables. The three- and four-variable
theorems below apply to all natural powers, including the zeroth.
-/

noncomputable section
namespace Signed
open MvPolynomial Finset

private lemma P_monomial (r : ℕ) :
    P^r = monomial (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => r)) (1:ℚ) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), P, ← Finset.prod_pow]
  simp

private theorem coeff_PB (m : ℕ) (μ : Fin 4 → ℕ) (h : ∑ i, μ i = 4*m)
    (r : ℕ) (hr : r ≤ m) (a : ℚ) :
    coeff (Finsupp.equivFunOnFinite.symm μ) (C a * P^r * B (2*(m-r))) =
      if ∀ i, r ≤ μ i then a * Ct (2*(m-r)) (fun i => μ i-r) else 0 := by
  rw [P_monomial, C_mul_monomial, mul_one, coeff_monomial_mul']
  simp only [Finsupp.le_def, Finsupp.equivFunOnFinite_symm_apply_toFun]
  split_ifs with hm
  · have hv : ∑ i, (μ i-r) = 2*(2*(m-r)) := by
      have hsum := congrArg (fun f : Fin 4 → ℕ => ∑ i, f i)
        (show (fun i => μ i-r+r) = μ by funext i; exact Nat.sub_add_cancel (hm i))
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    have he : Finsupp.equivFunOnFinite.symm μ -
        Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => r) =
        Finsupp.equivFunOnFinite.symm (fun i => μ i-r) := by
      ext i
      simp [Finsupp.tsub_apply]
    rw [he, coeff_B _ _ hv]
  · rfl

/-- The terminating series in the four-variable question. -/
theorem coeff_Q_four (m : ℕ) (μ : Fin 4 → ℕ) (h : ∑ i, μ i = 4*m) :
    coeff (2 • Finsupp.equivFunOnFinite.symm μ) (Q 3 ^ m) =
      Ct (2*m) μ * ∑ r ∈ range (m+1), hypTerm m μ r := by
  rw [Q_four, ← map_pow, coeff_expand_two, expansion, coeff_sum, ← hyper_sum_plain]
  apply sum_congr rfl
  intro r hr
  exact coeff_PB m μ h r (Nat.le_of_lt_succ (mem_range.mp hr)) _

/-- Append a zero exponent for the fourth variable. -/
noncomputable def pad3 (μ : Fin 3 → ℕ) : Fin 4 → ℕ := Fin.snoc (α := fun _ => ℕ) μ 0

@[simp] theorem pad3_castSucc (μ : Fin 3 → ℕ) (i : Fin 3) : pad3 μ i.castSucc = μ i := by
  simp [pad3]

@[simp] theorem pad3_last (μ : Fin 3 → ℕ) : pad3 μ (Fin.last 3) = 0 := by
  unfold pad3
  rw [Fin.snoc_last]

private theorem pad3_emb (μ : Fin 3 → ℕ) :
    Finsupp.embDomain Fin.castSuccEmb (Finsupp.equivFunOnFinite.symm μ) =
      Finsupp.equivFunOnFinite.symm (pad3 μ) := by
  ext i
  cases i using Fin.lastCases with
  | last =>
    rw [Finsupp.embDomain_notin_range, Finsupp.equivFunOnFinite_symm_apply_toFun, pad3_last]
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  | cast j =>
    rw [Finsupp.embDomain_eq_mapDomain]
    change Finsupp.mapDomain _ _ (Fin.castSuccEmb j) = _
    rw [Finsupp.mapDomain_apply Fin.castSuccEmb.injective]
    simp

private lemma H3_dvd : (X 3 : R) ∣ H - rename Fin.castSuccEmb Hthree := by
  refine ⟨X 3 - 2*(∑ i : Fin 3, (X i.castSucc : R)), ?_⟩
  unfold H Hthree
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i : Fin 4 => (X i : R))]
  simp only [map_sub, map_mul, map_ofNat, map_pow, map_sum, rename_X]
  change 2*((∑ i : Fin 3, (X i.castSucc : R)^2) + X 3 ^ 2) -
      ((∑ i : Fin 3, (X i.castSucc : R)) + X 3)^2 -
      (2*(∑ i : Fin 3, (X i.castSucc : R)^2) - (∑ i : Fin 3, (X i.castSucc : R))^2) = _
  ring

/-- The formula without the hypergeometric factor for three variables. -/
theorem coeff_Q_three (s : ℕ) (μ : Fin 3 → ℕ) (h : ∑ i, μ i = 2*s) :
    coeff (2 • Finsupp.equivFunOnFinite.symm μ) (Q 2 ^ s) = Ct s (pad3 μ) := by
  have hz : pad3 μ 3 = 0 := pad3_last μ
  have hs : ∑ i, pad3 μ i = 2*s := by
    rw [Fin.sum_univ_castSucc]
    simp only [pad3_last, pad3_castSucc, h, add_zero]
  rw [Q_three, ← map_pow, coeff_expand_two, ← coeff_rename_embDomain Fin.castSuccEmb,
    pad3_emb, map_pow, ← coeff_H_pow s _ hs hz]
  obtain ⟨p, hp⟩ := dvd_trans H3_dvd (sub_dvd_pow_sub_pow H _ s)
  apply Eq.symm
  rw [← sub_eq_zero, ← coeff_sub, hp, coeff_X_mul']
  simp [Finsupp.mem_support_iff, hz]


/-- The product with step two starting at N-1. -/
noncomputable def stepTwo (N k : ℕ) : ℚ := ∏ i ∈ range k, ((N:ℚ)-1-2*i)

/-- The proposed incremented factorial expression, with any number of entries. -/
noncomputable def factorialForm {n : ℕ} (N : ℕ) (μ : Fin n → ℕ) : ℚ :=
  (stepTwo N N / ∏ i, stepTwo N (μ i)) *
    ((N.factorial:ℚ) / ∏ i, ((μ i).factorial:ℚ))

theorem stepTwo_rise (t k : ℕ) : stepTwo (2*t) k = (-2)^k * rise (b t) k := by
  unfold stepTwo rise
  have hp : (∏ _i ∈ range k, (-2:ℚ)) = (-2:ℚ)^k := by simp
  rw [← hp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold b
  push_cast
  ring

theorem Ct_factorial (t : ℕ) (μ : Fin 4 → ℕ) (h : ∑ i, μ i = 2*t) :
    Ct t μ = factorialForm (2*t) μ := by
  unfold factorialForm Ct
  simp only [stepTwo_rise, prod_mul_distrib]
  rw [prod_pow_eq_pow_sum, h, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num)),
    div_mul_div_comm, mul_comm (rise (b t) (2*t)), mul_comm (∏ i, rise (b t) (μ i))]

theorem factorialForm_pad3 (N : ℕ) (μ : Fin 3 → ℕ) :
    factorialForm N (pad3 μ) = factorialForm N μ := by
  unfold factorialForm
  rw [Fin.prod_univ_castSucc (fun i => stepTwo N (pad3 μ i)),
      Fin.prod_univ_castSucc (fun i => ((pad3 μ i).factorial:ℚ))]
  simp only [pad3_last, pad3_castSucc]
  simp [stepTwo]

theorem coeff_Q_three_step (s : ℕ) (μ : Fin 3 → ℕ) (h : ∑ i, μ i = 2*s) :
    coeff (2 • Finsupp.equivFunOnFinite.symm μ) (Q 2 ^ s) = factorialForm (2*s) μ := by
  rw [coeff_Q_three s μ h, Ct_factorial, factorialForm_pad3]
  rw [Fin.sum_univ_castSucc]
  simp only [pad3_last, pad3_castSucc, h, add_zero]

theorem coeff_Q_four_step (m : ℕ) (μ : Fin 4 → ℕ) (h : ∑ i, μ i = 4*m) :
    coeff (2 • Finsupp.equivFunOnFinite.symm μ) (Q 3 ^ m) =
      factorialForm (4*m) μ * ∑ r ∈ range (m+1), hypTerm m μ r := by
  rw [coeff_Q_four m μ h, Ct_factorial _ _ (by omega), show 2*(2*m) = 4*m by omega]


/-- The exact upper limit L of the proposed terminating series. -/
theorem coeff_Q_four_min (m : ℕ) (μ : Fin 4 → ℕ) (h : ∑ i, μ i = 4*m)
    (L : ℕ) (hle : ∀ i, L ≤ μ i) (heq : ∃ i, μ i = L) :
    coeff (2 • Finsupp.equivFunOnFinite.symm μ) (Q 3 ^ m) =
      factorialForm (4*m) μ * ∑ r ∈ range (L+1), hypTerm m μ r := by
  rw [coeff_Q_four_step m μ h]
  have hs := sum_le_sum (s := univ) (f := fun _ => L) (g := μ) (fun i _ => hle i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro r _ hr
  obtain ⟨i, hi⟩ := heq
  rw [mem_range] at hr
  exact hyp_terminates m μ r (Or.inr ⟨i, by omega⟩)

/-- The length-two case obtained by setting the last exponent to zero. -/
theorem coeff_Q_two_entries (s : ℕ) (μ : Fin 2 → ℕ) (h : ∑ i, μ i = 2*s) :
    coeff (2 • Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) μ 0))
      (Q 2 ^ s) = factorialForm (2*s) μ := by
  let ν : Fin 3 → ℕ := Fin.snoc (α := fun _ => ℕ) μ 0
  have hc (i : Fin 2) : ν i.castSucc = μ i := by unfold ν; rw [Fin.snoc_castSucc]
  have hz : ν (Fin.last 2) = 0 := by unfold ν; rw [Fin.snoc_last]
  have hs : ∑ i, ν i = 2*s := by
    rw [Fin.sum_univ_castSucc]
    simp only [hc, hz, h, add_zero]
  rw [coeff_Q_three_step s ν hs]
  unfold factorialForm
  rw [Fin.prod_univ_castSucc (fun i => stepTwo (2*s) (ν i)),
      Fin.prod_univ_castSucc (fun i => ((ν i).factorial:ℚ))]
  simp only [hc, hz]
  simp [stepTwo]

end Signed
