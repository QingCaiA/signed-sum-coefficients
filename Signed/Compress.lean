import Signed.Specialize

/-! Delete arbitrary zero exponents by constructing a permutation that moves
them to the front. This also records the invariance of sums and products
of functions of the retained exponents. -/

noncomputable section
namespace Signed
open Finset MvPolynomial

theorem compress {r k : ℕ} (μ : Fin (r+k+2) → ℕ) (hs : (idx μ).support.card ≤ r+2) :
    ∃ (ν : Fin (r+2) → ℕ) (e : Equiv.Perm (Fin (r+k+2))),
      idx (fun i => μ (e i)) = pad (idx ν) k := by
  induction k with
  | zero => exact ⟨μ, Equiv.refl _, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ : ∃ j, μ j = 0 := by
      by_contra! ha
      have hu : (idx μ).support = univ := by
        ext i
        simp [Finsupp.mem_support_iff, ha]
      rw [hu, card_univ, Fintype.card_fin] at hs
      omega
    let f : Fin (r+k+2) → Fin (r+k.succ+2) := fun i => Equiv.swap 0 j i.succ
    let τ := μ ∘ f
    have hi : Function.Injective f :=
      (Equiv.swap 0 j).injective.comp (Fin.succ_injective _)
    have hle : (idx τ).support.card ≤ (idx μ).support.card := by
      apply card_le_card_of_injOn f _ hi.injOn
      intro i hh
      simpa only [Finsupp.mem_support_iff, idx_apply] using hh
    obtain ⟨ν, e, he⟩ := ih τ (hle.trans hs)
    refine ⟨ν, Equiv.Perm.decomposeFin.symm (j,e), ?_⟩
    rw [pad_succ, ← he]
    ext i
    cases i using Fin.cases with
    | zero => simp [hj, Equiv.Perm.decomposeFin_symm_apply_zero]; rfl
    | succ i =>
      simp [τ, f, Equiv.Perm.decomposeFin_symm_apply_succ]
      rfl

private lemma sum_pad {r : ℕ} (d : Fin (r+2) →₀ ℕ) (k : ℕ) (g : ℕ → ℕ) (h : g 0 = 0) :
    ∑ i, g (pad d k i) = ∑ i, g (d i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pad_succ, Fin.sum_univ_succ]
    change g 0 + (∑ i, g (pad d k i)) = _
    simp [h]
    exact ih

private lemma prod_pad {r : ℕ} (d : Fin (r+2) →₀ ℕ) (k : ℕ) (g : ℕ → ℚ) (h : g 0 = 1) :
    ∏ i, g (pad d k i) = ∏ i, g (d i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pad_succ, Fin.prod_univ_succ]
    change g 0 * (∏ i, g (pad d k i)) = _
    simp [h]
    exact ih

private lemma double_pad {r : ℕ} (d : Fin (r+2) →₀ ℕ) (k : ℕ) :
    pad (2 • d) k = 2 • pad d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pad_succ, pad_succ, ih]
    ext i
    cases i using Fin.cases <;> simp [two_smul]

private lemma size_support {n : ℕ} (μ : Fin n → ℕ) :
    (idx μ).support.card = ∑ i, if μ i ≠ 0 then 1 else 0 := by
  rw [show (idx μ).support = univ.filter (fun i => μ i ≠ 0) by
    ext i; simp [Finsupp.mem_support_iff], card_filter]

theorem sum_compress {r k : ℕ} {μ : Fin (r+k+2) → ℕ} {ν : Fin (r+2) → ℕ}
    {e : Equiv.Perm (Fin (r+k+2))} (he : idx (fun i => μ (e i)) = pad (idx ν) k)
    (g : ℕ → ℕ) (h : g 0 = 0) :
    (∑ i, g (ν i)) = ∑ i, g (μ i) := by
  change (∑ i, g (idx ν i)) = _
  rw [← sum_pad (idx ν) k g h, ← he]
  exact Equiv.sum_comp e (fun i => g (μ i))

theorem prod_compress {r k : ℕ} {μ : Fin (r+k+2) → ℕ} {ν : Fin (r+2) → ℕ}
    {e : Equiv.Perm (Fin (r+k+2))} (he : idx (fun i => μ (e i)) = pad (idx ν) k)
    (g : ℕ → ℚ) (h : g 0 = 1) :
    (∏ i, g (ν i)) = ∏ i, g (μ i) := by
  change (∏ i, g (idx ν i)) = _
  rw [← prod_pad (idx ν) k g h, ← he]
  exact Equiv.prod_comp e (fun i => g (μ i))

private lemma coeff_perm_aux {n : ℕ} (hn : 0 < n) (m : ℕ)
    (e : Equiv.Perm (Fin (n+2))) (d : Fin (n+2) →₀ ℕ) :
    coeff (idx (fun i => d (e i))) (Q (n+1)^m) = coeff d (Q (n+1)^m) := by
  cases n with
  | zero => omega
  | succ n => exact coeff_perm m e d

theorem compress_power {r k : ℕ} (hr : 0 < r) (m : ℕ)
    (μ : Fin (r+k+2) → ℕ) (hs : (idx μ).support.card ≤ r+2) :
    ∃ (ν : Fin (r+2) → ℕ) (e : Equiv.Perm (Fin (r+k+2))),
      idx (fun i => μ (e i)) = pad (idx ν) k ∧
      (∑ i, ν i) = ∑ i, μ i ∧
      (idx ν).support.card = (idx μ).support.card ∧
      coeff (2 • idx μ) (Q (r+k+1)^m) = coeff (2 • idx ν) (Q (r+1)^(2^k*m)) := by
  obtain ⟨ν, e, he⟩ := compress μ hs
  refine ⟨ν, e, he, sum_compress he id rfl, ?_, ?_⟩
  · rw [size_support, size_support]
    exact sum_compress he (fun n => if n ≠ 0 then 1 else 0) (by simp)
  · rw [← coeff_perm_aux (show 0 < r+k by omega) m e, ← drop_many k m, double_pad, ← he]
    congr 1
    ext i
    simp [two_smul]

end Signed
