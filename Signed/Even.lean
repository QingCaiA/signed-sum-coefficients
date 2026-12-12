import Signed.Product

/-! Invariance under a sign change in any coordinate, and its coefficient consequence. -/
noncomputable section
open Finset MvPolynomial
namespace Signed

variable {A : Type} [CommRing A] {n : ℕ}

noncomputable def flipVar (x : Fin n → A) (j i : Fin n) : A := if i = j then -x i else x i

theorem form_flip (x : Fin (n+3) → A) (j : Fin (n+3)) :
    form (flipVar x j) = form x := by
  rw [← form_swap (flipVar x j) j, ← form_swap x j]
  have h : ∀ i : Fin (n+2), Equiv.swap 0 j i.succ ≠ j := by
    intro i e
    have he : Equiv.swap 0 j i.succ = Equiv.swap 0 j 0 := e.trans (by simp)
    exact Fin.succ_ne_zero i ((Equiv.swap 0 j).injective he)
  simp only [form, Function.comp_apply, flipVar, Equiv.swap_apply_left, if_true,
    if_neg (h _), signs_neg]

theorem Q_flip (j : Fin (n+3)) :
    aeval (flipVar (X : Fin (n+3) → Poly (n+3)) j) (Q (n+2)) = Q (n+2) := by
  let xs : Fin (n+3) → Poly (n+3) := X
  simpa only [form, signs, Q, map_prod, map_add, map_sum, apply_ite, aeval_X, map_neg, xs]
    using (show aeval (flipVar xs j) (Q (n+2)) = form (flipVar xs j) by
      simp [form, Q, signs, map_prod, map_sum, apply_ite, xs]).trans (form_flip xs j)

private theorem monomial_flip (j : Fin n) (d : Fin n →₀ ℕ) (r : ℚ) :
    aeval (flipVar (X : Fin n → Poly n) j) (monomial d r) =
      monomial d (r * (-1) ^ d j) := by
  have h : ∀ i : Fin n, flipVar (X : Fin n → Poly n) j i =
      C (if i = j then (-1 : ℚ) else 1) * X i := by
    intro i
    by_cases hi : i = j <;> simp [flipVar, hi]
  have hp : (∏ i, (if i = j then (-1:ℚ) else 1) ^ d i) = (-1:ℚ) ^ d j := by
    rw [prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change C r * _ = _
  simp only [h, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, hp, map_mul, mul_assoc]

theorem coeff_flip (j : Fin n) (d : Fin n →₀ ℕ) (p : Poly n) :
    coeff d (aeval (flipVar (X : Fin n → Poly n) j) p) = coeff d p * (-1) ^ d j := by
  induction p using MvPolynomial.induction_on' with
  | monomial x r =>
    rw [monomial_flip, coeff_monomial, coeff_monomial]
    split
    · subst x; rfl
    · simp
  | add p q ih ih' => rw [map_add, coeff_add, ih, ih', coeff_add, add_mul]

theorem Q_coeff_odd (d : Fin (n+3) →₀ ℕ) (j : Fin (n+3)) (hj : Odd (d j)) :
    coeff d (Q (n+2)) = 0 := by
  have h := coeff_flip j d (Q (n+2))
  rw [Q_flip, hj.neg_one_pow, mul_neg_one] at h
  linarith

end Signed
