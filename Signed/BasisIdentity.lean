import Signed.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The homogeneous degree and the full monomial expansion of the basis polynomials. -/

noncomputable section
namespace Signed
open MvPolynomial Finset

theorem H_homogeneous : H.IsHomogeneous 2 := by
  have h₁ : IsHomogeneous (∑ i : Fin 4, (X i : R)) 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℚ i
  have h₂ : IsHomogeneous (∑ i : Fin 4, (X i : R)^2) 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).pow 2
  have hc : IsHomogeneous (2:R) 0 := by
    simpa using isHomogeneous_C (Fin 4) (2:ℚ)
  exact (hc.mul h₂).sub (h₁.pow 2)

theorem P_homogeneous : P.IsHomogeneous 4 := by
  have h := IsHomogeneous.prod univ (X : Fin 4 → R) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℚ i)
  simpa [P] using h

theorem B_homogeneous (t : ℕ) : (B t).IsHomogeneous (2*t) := by
  unfold B
  apply IsHomogeneous.sum
  intro j hj
  rw [mem_range] at hj
  have h := ((isHomogeneous_C (Fin 4) (c t j)).mul (P_homogeneous.pow j)).mul
    (H_homogeneous.pow (t-2*j))
  rw [show 0 + 4*j + 2*(t-2*j) = 2*t by omega] at h
  exact h

/-- The set of all four-tuples of nonnegative integers of degree 2t. -/
noncomputable def basisIndices (t : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := Fin 4) (2*t)).toFinset.filter
    (fun μ => μ.degree = 2*t)

theorem mem_basisIndices (t : ℕ) (μ : Fin 4 →₀ ℕ) :
    μ ∈ basisIndices t ↔ μ.degree = 2*t := by
  simp [basisIndices]
  omega

theorem coeff_B_all (t : ℕ) (μ : Fin 4 →₀ ℕ) :
    coeff μ (B t) = if μ.degree = 2*t then Ct t μ else 0 := by
  split
  · rename_i h
    have hs : (∑ i, μ i) = 2*t :=
      (Finsupp.sum_fintype μ (fun _ n => n) (fun _ => rfl)).symm.trans h
    have he : Finsupp.equivFunOnFinite.symm (fun i => μ i) = μ := by ext i; rfl
    exact he ▸ coeff_B t μ hs
  · exact (B_homogeneous t).coeff_eq_zero (by assumption)

/-- Equality of polynomials, including coefficients outside the homogeneous degree. -/
theorem basis_identity (t : ℕ) :
    (∑ μ ∈ basisIndices t, monomial μ (Ct t μ)) =
      ∑ j ∈ range (t/2+1), C (c t j) * P^j * H^(t-2*j) := by
  change _ = B t
  apply MvPolynomial.ext
  intro μ
  rw [coeff_B_all, coeff_sum]
  simp only [coeff_monomial, sum_ite_eq', mem_basisIndices]

end Signed
