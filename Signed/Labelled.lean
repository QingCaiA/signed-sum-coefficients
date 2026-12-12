import Signed.Consequences
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Labelled coefficients and the binary zero-sum condition

These statements check the numerical consequences used in the comparison
with the group determinant. They do not require a group determinant theorem.
-/
namespace Signed

/-- Restoring the factorials of the multiplicities gives the valuation of
the factorial of the number of linear factors. -/
theorem labelled_valuation {n : ℕ} (a : Fin (n+3) → ℕ) (h : weight a = 2^(n+1)) :
    padicValRat 2 (answer a * ∏ i, ((2 * a i).factorial : ℚ)) =
      (padicValNat 2 (2^(n+2)).factorial : ℤ) := by
  have hn : ((2 * weight a).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd : (∏ i, ((2 * a i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ =>
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hv := W_valuation a
  have ht : 2 * weight a = 2^(n+2) := by rw [h, pow_succ 2 (n+1), mul_comm]
  rw [W, padicValRat.div hn hd, padicValRat.of_nat, ht, h, bitsum_pow] at hv
  obtain ⟨ha, he⟩ := answer_valuation a h
  rw [padicValRat.mul ha hd, he]
  omega

/-- Any family of elements of an abelian group of exponent dividing two
gives a zero-sum sequence when each multiplicity is even. -/
theorem even_multiplicities_zero {ι A : Type} [Fintype ι] [AddCommMonoid A]
    (hA : ∀ x : A, x + x = 0) (v : ι → A) (a : ι → ℕ) :
    (∑ i, (2 * a i) • v i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_smul, two_smul, hA]

/-- Concretely, take vectors over the integers modulo two, with arbitrary
index and coordinate sets. The zero vector and basis vectors are allowed. -/
theorem binary_vectors_zero {ι κ : Type} [Fintype ι] (v : ι → κ → Fin 2) (a : ι → ℕ) :
    (∑ i, (2 * a i) • v i) = 0 := by
  apply even_multiplicities_zero _ v a
  intro x
  funext j
  exact (show ∀ t : Fin 2, t + t = 0 by decide) (x j)

end Signed
