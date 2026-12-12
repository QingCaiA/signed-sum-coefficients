import Signed.Defs
import Signed.Weight
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
open MvPolynomial Finset
namespace Signed

variable {A : Type} [CommRing A] {n : ℕ}

noncomputable def signs (z : A) (x : Fin n → A) : A :=
  ∏ ε : Fin n → Bool, (z + ∑ i, if ε i then x i else -x i)

theorem signs_zero (z : A) (x : Fin 0 → A) : signs z x = z := by
  simp [signs]

theorem signs_succ (z : A) (x : Fin (n+1) → A) :
    signs z x = signs (z+x 0) (fun i : Fin n => x i.succ) *
      signs (z-x 0) (fun i : Fin n => x i.succ) := by
  unfold signs
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool]
  simp [Fin.sum_univ_succ, add_assoc, sub_eq_add_neg]

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def Q (n : ℕ) : Poly (n+1) := signs (X 0) (fun i : Fin n => X i.succ)

theorem Q_homogeneous (n : ℕ) : (Q n).IsHomogeneous (2^n) := by
  let f := fun ε : Fin n → Bool => (X 0 : Poly (n+1)) +
    ∑ i : Fin n, if ε i then X i.succ else - X i.succ
  have hf : ∀ ε, MvPolynomial.IsHomogeneous (f ε) 1 := by
    intro ε
    apply (isHomogeneous_X ℚ _).add
    refine IsHomogeneous.sum _ _ _ ?_
    intro i _
    split
    · exact isHomogeneous_X ℚ _
    · exact (isHomogeneous_X ℚ _).neg
  have hp := IsHomogeneous.prod univ f (fun _ => 1) (fun i _ => hf i)
  simpa [Fintype.card_fun] using hp


theorem signs_neg (z : A) (x : Fin (n+1) → A) : signs (-z) x = signs z x := by
  induction n generalizing z with
  | zero =>
    rw [signs_succ, signs_succ]
    simp only [signs_zero]
    ring
  | succ n ih =>
    rw [signs_succ (-z) x, signs_succ z x, show -z + x 0 = -(z - x 0) by ring,
      show -z - x 0 = -(z+x 0) by ring, ih, ih, mul_comm]

theorem signs_perm (z : A) (x : Fin n → A) (e : Equiv.Perm (Fin n)) :
    signs z (x ∘ e) = signs z x := by
  unfold signs
  refine Fintype.prod_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ ?_
  intro ε
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  simp [Equiv.arrowCongr]

noncomputable def form (x : Fin (n+1) → A) : A := signs (x 0) (fun i : Fin n => x i.succ)

theorem form_swap (x : Fin (n+3) → A) (p : Fin (n+3)) :
    form (x ∘ Equiv.swap 0 p) = form x := by
  cases p using Fin.cases with
  | zero => simp
  | succ p =>
    let e := Equiv.swap (0 : Fin (n+2)) p
    unfold form
    rw [← signs_perm _ _ e, ← signs_perm (x 0) _ e]
    rw [signs_succ, signs_succ (x 0)]
    have h : ∀ i : Fin (n+1), Equiv.swap 0 p.succ (e i.succ).succ = (e i.succ).succ := by
      intro i
      have ne : e i.succ ≠ p := by
        intro he
        have he' : e i.succ = e 0 := he.trans (by simp [e])
        exact Fin.succ_ne_zero _ (e.injective he')
      exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa)
    simp only [Function.comp_apply, Equiv.swap_apply_left, show e 0 = p by simp [e],
      Equiv.swap_apply_right, h]
    rw [add_comm (x p.succ) (x 0), ← neg_sub (x 0) (x p.succ), signs_neg]

theorem form_perm (x : Fin (n+3) → A) (e : Equiv.Perm (Fin (n+3))) :
    form (x ∘ e) = form x := by
  obtain ⟨⟨p, f⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective e
  rw [← form_swap x p]
  unfold form
  simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_left]
  exact signs_perm _ (fun i => x (Equiv.swap 0 p i.succ)) f

theorem Q_perm (e : Equiv.Perm (Fin (n+3))) : rename e (Q (n+2)) = Q (n+2) := by
  simpa [Q, signs, form, map_prod, map_sum, apply_ite, Function.comp] using
    (show rename e (Q (n+2)) = form ((X : Fin (n+3) → Poly (n+3)) ∘ e) by
      simp [Q, signs, form, map_prod, map_sum, apply_ite, Function.comp]).trans
      (form_perm X e)

theorem Q_two : Q 1 = X 0 ^ 2 - X 1 ^ 2 := by
  simp only [Q, signs_succ, signs_zero]
  simp
  ring

noncomputable def Hthree : Poly 3 := 2 * (∑ i, (X i : Poly 3)^2) - (∑ i, (X i : Poly 3))^2

theorem Q_three : Q 2 = expand 2 Hthree := by
  simp [map_ofNat, Q, Hthree, signs_succ, signs_zero, Fin.sum_univ_succ, map_sum]
  ring

set_option maxHeartbeats 1000000 in
theorem Q_four : Q 3 = expand 2 (H^2 - 64*P) := by
  simp [map_ofNat, Q, H, P, signs_succ, signs_zero, Fin.sum_univ_succ, Fin.prod_univ_succ, map_sum, map_prod]
  ring
end Signed
