import Signed.MainFour
import Signed.Compress

/-! The formulas with arbitrary numbers and placements of zero exponents.
The index of Q is one less than the number of variables, as in Product. -/

noncomputable section
namespace Signed
open MvPolynomial Finset

private lemma factorial_compress {r k : ℕ} {μ : Fin (r+k+2) → ℕ} {ν : Fin (r+2) → ℕ}
    {e : Equiv.Perm (Fin (r+k+2))} (he : idx (fun i => μ (e i)) = pad (idx ν) k)
    (N : ℕ) : factorialForm N ν = factorialForm N μ := by
  unfold factorialForm
  rw [prod_compress he (stepTwo N) (by simp [stepTwo]),
    prod_compress he (fun n => (n.factorial:ℚ)) (by simp)]

/-- Formula for any vector with one, two or three positive entries. -/
theorem coeff_support_le_three {n : ℕ} (hn : 1 ≤ n) (μ : Fin (n+2) → ℕ)
    (h : ∑ i, μ i = 2^n) (hs : (idx μ).support.card ≤ 3) :
    coeff (2 • idx μ) (Q (n+1)) = factorialForm (2^n) μ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨ν, e, he, ht, _, hc⟩ := compress_power (r := 1) (k := k) (by decide) 1 μ hs
  rw [pow_one, mul_one] at hc
  have hν : ∑ i, ν i = 2*2^k := by rw [ht, h, pow_add, pow_one]
  rw [hc, coeff_Q_three_step _ _ hν, factorial_compress he, pow_add, pow_one]

/-- In the 7F6 only the four nonzero exponents supply upper and lower parameters. -/
noncomputable def sparseHyp {n : ℕ} (m : ℕ) (μ : Fin n → ℕ) (r : ℕ) : ℚ :=
  let a : ℚ := -2*(m:ℚ)-1/2
  (rise a r * rise (1+a/2) r * rise (-(m:ℚ)) r) /
    ((r.factorial:ℚ) * rise (a/2) r * rise (1+a+m) r) *
    ∏ i, if μ i = 0 then 1 else rise (-(μ i:ℚ)) r / rise (1+a+μ i) r

private lemma hyp_compress {k : ℕ} {μ : Fin (2+k+2) → ℕ} {ν : Fin 4 → ℕ}
    {e : Equiv.Perm (Fin (2+k+2))} (he : idx (fun i => μ (e i)) = pad (idx ν) k)
    (hs : (idx ν).support.card = 4) (m r : ℕ) :
    hypTerm m ν r = sparseHyp m μ r := by
  have hu : (idx ν).support = univ :=
    (card_eq_iff_eq_univ _).mp (by simpa using hs)
  have hn (i : Fin 4) : ν i ≠ 0 := by
    have hi : i ∈ (idx ν).support := hu.symm ▸ (mem_univ i)
    exact Finsupp.mem_support_iff.mp hi
  unfold sparseHyp hypTerm
  dsimp only
  rw [← prod_compress (r := 2) (k := k) he
    (fun x => if x = 0 then 1 else rise (-(x:ℚ)) r / rise (1+(-2*(m:ℚ)-1/2)+x) r) (by simp)]
  simp [hn]

/-- The full coefficient statement for four positive exponents in arbitrary positions. -/
theorem coeff_support_four {n : ℕ} (μ : Fin (n+2) → ℕ)
    (h : ∑ i, μ i = 2^n) (hs : (idx μ).support.card = 4) :
    coeff (2 • idx μ) (Q (n+1)) =
      factorialForm (2^n) μ * ∑ r ∈ range (2^(n-2)+1), sparseHyp (2^(n-2)) μ r := by
  have hn : 2 ≤ n := by
    have hc := card_le_univ (idx μ).support
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨ν,e,he,ht,hν,hc⟩ := compress_power (r := 2) (k := k) (by decide) 1 μ hs.le
  rw [pow_one, mul_one] at hc
  have hd : 2^(2+k) = 4*2^k := by rw [pow_add]; norm_num
  have hv : ∑ i, ν i = 4*2^k := ht.trans (h.trans hd)
  rw [hc, coeff_Q_four_step _ _ hv, factorial_compress he, show 2+k-2=k by omega, hd]
  congr 1
  exact sum_congr rfl fun r _ => hyp_compress he (hν.trans hs) _ r

/-- The first interior coefficient in the note. -/
theorem first_interior :
    coeff (2 • idx (fun _ : Fin 4 => 1)) (Q 3) = -40 := by
  rw [← pow_one (Q 3), coeff_Q_four _ (fun _ : Fin 4 => 1) (by simp)]
  norm_num [Ct, b, rise, hypTerm, Finset.sum_range_succ, Finset.prod_range_succ,
    Nat.factorial, Fin.prod_univ_succ]

/-- Truncate at any positive exponent smaller than or equal to the
others. The lower and upper hypotheses characterize precisely this minimum. -/
theorem coeff_support_four_min {n : ℕ} (μ : Fin (n+2) → ℕ)
    (h : ∑ i, μ i = 2^n) (hs : (idx μ).support.card = 4)
    (L : ℕ) (hle : ∀ i, μ i ≠ 0 → L ≤ μ i) (heq : ∃ i, μ i ≠ 0 ∧ μ i = L) :
    coeff (2 • idx μ) (Q (n+1)) =
      factorialForm (2^n) μ * ∑ r ∈ range (L+1), sparseHyp (2^(n-2)) μ r := by
  have hn : 2 ≤ n := by
    have hc := card_le_univ (idx μ).support
    rw [Fintype.card_fin] at hc
    omega
  let s := (idx μ).support
  have hst : s.card = 4 := hs
  have hsum : ∑ i ∈ s, μ i = 2^n := by
    rw [← h]
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    simpa [s, Finsupp.mem_support_iff] using hi
  have hL : 4 * L ≤ 2^n := by
    have ht := sum_le_sum (s := s) (f := fun _ => L) (g := μ)
      (fun i hi => hle i (Finsupp.mem_support_iff.mp hi))
    simpa only [sum_const, hst, smul_eq_mul, hsum] using ht
  have hl : L ≤ 2^(n-2) := by
    have hd : 2^n = 4*2^(n-2) := by
      calc
        _ = 2^(2+(n-2)) := by rw [Nat.add_sub_of_le hn]
        _ = _ := by rw [pow_add]; norm_num
    omega
  rw [coeff_support_four μ h hs]
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro r _ hr
  obtain ⟨i,hi,hi'⟩ := heq
  rw [mem_range] at hr
  have hz : rise (-(μ i:ℚ)) r = 0 := by
    rw [rise, prod_eq_zero (mem_range.mpr (by omega : μ i < r))]
    exact neg_add_cancel _
  unfold sparseHyp
  dsimp only
  rw [prod_eq_zero (mem_univ i), mul_zero]
  rw [if_neg hi, hz, zero_div]

end Signed
