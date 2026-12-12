import Signed.Consequences
import Signed.Sparse

/-! Additional identities in the note, including the orientation count and the interior example. -/
open MvPolynomial Finset
noncomputable section
namespace Signed

theorem count_factors (n : ℕ) : Fintype.card (Fin n → Bool) = 2^n := by
  simp [Fintype.card_fun]

/-- Flipping the representative of every antipodal pair whose j-th sign is
negative reverses precisely half of the linear forms. -/
theorem count_reversed {n : ℕ} (j : Fin (n+1)) :
    (univ.filter (fun ε : Fin (n+1) → Bool => ε j = false)).card = 2^n := by
  let e := Equiv.swap (0 : Fin (n+1)) j
  let f : Fin (n+1) → Bool → ℕ := fun i z => if i = j ∧ z = true then 0 else 1
  have hp (ε : Fin (n+1) → Bool) :
      ∏ i, f i (ε i) = if ε j = false then 1 else 0 := by
    rw [prod_eq_single j]
    · cases h : ε j <;> simp [f]
    · intro i _ hi
      simp [f, hi]
    · simp
  rw [card_filter, ← show ∑ ε, ∏ i, f i (ε i) = ∑ ε, if ε j = false then 1 else 0 from
    sum_congr rfl fun i _ => hp i, ← Fintype.prod_sum f]
  rw [← Equiv.prod_comp e (fun i => ∑ z, f i z), Fin.prod_univ_succ]
  have h (i : Fin n) : e i.succ ≠ j := by
    intro h
    exact Fin.succ_ne_zero i (e.injective (h.trans (by simp [e])))
  have h' : e 0 = j := by simp [e]
  simp [Fintype.sum_bool, f, h, h']

theorem H_difference :
    H = ((X 0 : R)+X 1-X 2-X 3)^2 - 4*X 0*X 1 - 4*X 2*X 3 := by
  simp [H, Fin.sum_univ_succ]
  ring

theorem Q_four_pairing :
    Q 3 = ∏ s : Bool, ∏ t : Bool,
      (((X 0 : R) + (if s then X 1 else -X 1))^2 -
        (X 2 + (if t then X 3 else -X 3))^2) := by
  rw [Q_four]
  simp [Fintype.prod_bool, H_difference, P, Fin.prod_univ_succ, map_ofNat]
  ring

theorem interior_parts :
    Ct 2 (fun _ => 1) = 8/3 ∧ hypTerm 1 (fun _ => 1) 0 = 1 ∧
    hypTerm 1 (fun _ => 1) 1 = -16 := by
  norm_num [Ct,b,rise,hypTerm,prod_range_succ,Nat.factorial,Fin.prod_univ_succ]

theorem interior_pairing :
    coeff (idx (fun _ : Fin 4 => 1)) (H^2) = 24 ∧
    coeff (idx (fun _ : Fin 4 => 1)) (64*P) = 64 := by
  have hp : P = monomial (idx (fun _ : Fin 4 => 1)) 1 := by
    simp [P, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hc : coeff (idx (fun _ : Fin 4 => 1)) (64*P) = 64 := by
    rw [hp, ← show C (64:ℚ) = (64:R) by simp [map_ofNat], coeff_C_mul, coeff_monomial]
    simp
  have ht := first_interior
  rw [Q_four, coeff_expand_two, coeff_sub, hc] at ht
  exact ⟨by linarith, hc⟩
end Signed
