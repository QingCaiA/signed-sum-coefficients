import Signed.Product

/-! Coefficients under substitution of the square of each variable. -/

noncomputable section
namespace Signed
open MvPolynomial

theorem expand_two_monomial {n : ℕ} (d : Fin n →₀ ℕ) (a : ℚ) :
    expand 2 (monomial d a) = monomial (2 • d) a := by
  rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, expand_C, map_prod]
  simp [← pow_mul, two_smul, two_mul]

theorem double_exp_inj {n : ℕ} {d e : Fin n →₀ ℕ} : 2 • d = 2 • e ↔ d = e := by
  constructor
  · intro h
    ext i
    have hi := DFunLike.congr_fun h i
    simp only [two_smul, Finsupp.add_apply] at hi
    omega
  · exact fun h => congrArg _ h

theorem coeff_expand_two {n : ℕ} (p : Poly n) (d : Fin n →₀ ℕ) :
    coeff (2 • d) (expand 2 p) = coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    simp only [expand_two_monomial, coeff_monomial, double_exp_inj]
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add]

end Signed
