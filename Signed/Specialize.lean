import Signed.Product
import Signed.Euler

/-! Homogeneity permits setting the distinguished coordinate to one.
Setting it to zero instead deletes it and squares the smaller product. -/
noncomputable section
namespace Signed
open Finset MvPolynomial
variable {n : ℕ}

theorem degree_cons (i : ℕ) (d : Fin n →₀ ℕ) :
    (d.cons i).degree = i + d.degree := by
  simp [deg_wt, weight, Fin.sum_univ_succ]

theorem specialize_one (p : Poly (n+1)) (d : Fin n →₀ ℕ) (i : ℕ)
    (hp : p.IsHomogeneous (i+d.degree)) :
    coeff d ((finSuccEquiv ℚ n p).eval 1) = coeff (d.cons i) p := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, coeff_sum]
  simp only [one_pow, mul_one]
  rw [sum_eq_single i]
  · exact finSuccEquiv_coeff_coeff d p i
  · intro j _ hj
    rw [finSuccEquiv_coeff_coeff]
    exact hp.coeff_eq_zero (by simpa [degree_cons] using hj)
  · intro hi
    rw [not_iff_not.mpr Polynomial.mem_support_iff] at hi
    rw [not_ne_iff.mp hi, coeff_zero]

theorem specialize_Q (z : Poly n) :
    (finSuccEquiv ℚ n (Q n)).eval z = signs z X := by
  simp [Q, signs, map_prod, map_sum, apply_ite, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    Polynomial.eval_prod, Polynomial.eval_finset_sum]

theorem specialize_zero (n : ℕ) :
    (finSuccEquiv ℚ (n+2) (Q (n+2))).eval 0 = Q (n+1) ^ 2 := by
  rw [specialize_Q, signs_succ]
  simp only [zero_add, zero_sub, signs_neg, sq, Q]

theorem drop_zero (m : ℕ) (d : Fin (n+2) →₀ ℕ) :
    coeff (d.cons 0) (Q (n+2)^m) = coeff d (Q (n+1)^(2*m)) := by
  rw [← finSuccEquiv_coeff_coeff, Polynomial.coeff_zero_eq_eval_zero, map_pow,
    Polynomial.eval_pow, specialize_zero, pow_mul]

theorem coeff_perm (m : ℕ) (e : Equiv.Perm (Fin (n+3))) (d : Fin (n+3) →₀ ℕ) :
    coeff (idx (fun i => d (e i))) (Q (n+2)^m) = coeff d (Q (n+2)^m) := by
  have he : idx (fun i => d (e i)) = Finsupp.mapDomain e.symm d := by
    ext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    simp [Finsupp.mapDomain_apply e.symm.injective]
  rw [he, ← coeff_rename_mapDomain e.symm e.symm.injective (Q (n+2)^m) d,
    map_pow, Q_perm]

/-- Add k unused variables at the front of an exponent vector. -/
noncomputable def pad {r : ℕ} (d : Fin (r+2) →₀ ℕ) : (k : ℕ) → Fin (r+k+2) →₀ ℕ :=
  Nat.rec (motive := fun k => Fin (r+k+2) →₀ ℕ) d (fun _ t => t.cons 0)

theorem pad_succ {r : ℕ} (d : Fin (r+2) →₀ ℕ) (k : ℕ) :
    pad d (k+1) = (pad d k).cons 0 := rfl

theorem drop_many (k m : ℕ) (d : Fin (n+2) →₀ ℕ) :
    coeff (pad d k) (Q (n+k+1)^m) = coeff d (Q (n+1)^(2^k*m)) := by
  induction k generalizing m with
  | zero => simp [pad]
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    exact (drop_zero m (pad d k)).trans (ih (2*m))
end Signed
