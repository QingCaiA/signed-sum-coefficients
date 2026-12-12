import Signed.General
import Signed.Valuation

/-! The coefficient in all variables, all choices of pivot, and the normalized residues. -/
noncomputable section
open MvPolynomial Finset
namespace Signed
variable {n : ℕ}

/-- Coefficient after the pivot has been specialized to one. -/
noncomputable def g (α : Fin n → ℕ) : ℚ := coeff (twice α) (G n)

theorem g_zero : g (0 : Fin n → ℕ) = 1 := by
  have h : twice (0 : Fin n → ℕ) = 0 := by ext; simp
  rw [g, h, G_constant]

theorem g_integral (α : Fin n → ℕ) : ∃ k : ℤ, g α = k := by
  let p : MvPolynomial (Fin n) ℤ := signs 1 X
  have h : MvPolynomial.map (Int.castRingHom ℚ) p = G n := by
    simp [p, G, signs, map_prod, map_sum, apply_ite]
  exact ⟨coeff (twice α) p, by rw [g, ← h, coeff_map]; rfl⟩

theorem recurrence (α : Fin (n+1) → ℕ) :
    (weight α : ℚ) * g α =
      -(↑(2^n : ℕ) : ℚ) * ∑ i : Blocks α, W i.val * g (α - i.val) := by
  have h := G_rel α (twice α) le_rfl
  rw [coeff_E, twice_degree, logarithmic, mul_sum, coeff_sum] at h
  apply mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0)
  rw [← mul_assoc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, g, h,
    ← mul_assoc, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hle : twice i.val ≤ twice α := by
    intro j
    simp only [twice_apply]
    exact Nat.mul_le_mul_left _ (i.property.2 j)
  have hsub : twice α - twice i.val = twice (α-i.val) := by
    ext j
    simp [Finsupp.tsub_apply, Nat.mul_sub]
  rw [block, mul_comm (G _), ← mul_assoc, mul_assoc, coeff_C_mul, coeff_monomial_mul',
    if_pos hle, hsub, ← g, L]
  have hne : (weight i.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.property.1.ne'
  push_cast
  field_simp
  ring

/-- The polynomial has n+3 variables. Its first coordinate is the default pivot. -/
noncomputable def answer (a : Fin (n+3) → ℕ) : ℚ := coeff (twice a) (Q (n+2))

noncomputable def rest (a : Fin (n+3) → ℕ) (e : Equiv.Perm (Fin (n+3))) : Fin (n+2) → ℕ :=
  fun i => a (e i.succ)

theorem rest_weight (a : Fin (n+3) → ℕ) (e : Equiv.Perm (Fin (n+3))) :
    a (e 0) + weight (rest a e) = weight a := by
  have h := Equiv.sum_comp e a
  rw [Fin.sum_univ_succ] at h
  exact h

theorem pivot_formula (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1))
    (e : Equiv.Perm (Fin (n+3))) :
    answer a = ∑ m ∈ families (rest a e), U (2^(n+1)) Subtype.val m := by
  have he : idx (fun i => (twice a) (e i)) =
      (twice (rest a e)).cons (2*a (e 0)) := by
    ext i
    cases i using Fin.cases <;> simp [rest]
  have hc := coeff_perm 1 e (twice a)
  rw [pow_one, he] at hc
  exact hc.symm.trans (general_coeff _ _ ((rest_weight a e).trans h))

theorem pivot_independent (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1))
    (e f : Equiv.Perm (Fin (n+3))) :
    (∑ m ∈ families (rest a e), U (2^(n+1)) Subtype.val m) =
      ∑ m ∈ families (rest a f), U (2^(n+1)) Subtype.val m := by
  rw [← pivot_formula a h e, ← pivot_formula a h f]

theorem pivot_average (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1)) :
    (∑ j, ∑ m ∈ families (rest a (Equiv.swap 0 j)), U (2^(n+1)) Subtype.val m) /
      ((n:ℚ)+3) = answer a := by
  simp_rw [← pivot_formula a h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem answer_valuation (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1)) :
    answer a ≠ 0 ∧ padicValRat 2 (answer a) = digitWeight a - 1 := by
  let e := Equiv.refl (Fin (n+3))
  have hs := (rest_weight a e).trans h
  have hv := families_valuation (show weight (rest a e) ≤ 2^(n+1) by omega)
  rw [← pivot_formula a h e] at hv
  rw [V, show 2^(n+1) - weight (rest a e) = a (e 0) by omega] at hv
  rw [digitWeight, Fin.sum_univ_succ, add_comm (bitsum _)]
  exact hv

theorem answer_precision (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1))
    (e : Equiv.Perm (Fin (n+3))) (p : ℕ) :
    BinaryPrecision (digitWeight a - 1) p (answer a)
      (∑ m ∈ (families (rest a e)).filter (fun m => weight m ≤ p),
        U (2^(n+1)) Subtype.val m) := by
  have hs := (rest_weight a e).trans h
  have ht : weight (rest a e) ≤ 2^(n+1) := by omega
  have hv := (families_valuation ht).2
  rw [← pivot_formula a h e, (answer_valuation a h).2] at hv
  rw [hv, pivot_formula a h e]
  exact families_precision ht p

theorem answer_integral (a : Fin (n+3) → ℕ) : ∃ k : ℤ, answer a = k := by
  let p : MvPolynomial (Fin (n+3)) ℤ := signs (X 0) (fun i : Fin (n+2) => X i.succ)
  have h : MvPolynomial.map (Int.castRingHom ℚ) p = Q (n+2) := by
    simp [p, Q, signs, map_prod, map_sum, apply_ite]
  exact ⟨coeff (twice a) p, by rw [answer, ← h, coeff_map]; rfl⟩

theorem answer_wrong_degree (a : Fin (n+3) → ℕ) (h : weight a ≠ 2^(n+1)) :
    answer a = 0 := by
  apply (Q_homogeneous _).coeff_eq_zero
  rw [twice_degree, pow_succ 2 (n+1), mul_comm 2]
  omega

theorem answer_pure (j : ℕ) (h : j = 2^(n+1)) :
    coeff ((twice (0 : Fin (n+2) → ℕ)).cons (2*j)) (Q (n+2)) = 1 := by
  rw [general_coeff _ _ (by simpa [weight] using h), ← G_coeff]
  exact g_zero

theorem recurrence_divides (α : Fin (n+1) → ℕ) :
    ∃ k : ℤ, -(↑(2^n : ℕ) : ℚ) * (∑ i : Blocks α, W i.val * g (α - i.val)) =
      (weight α : ℚ) * k := by
  obtain ⟨k,hk⟩ := g_integral α
  exact ⟨k, by rw [← hk, recurrence]⟩
end Signed
