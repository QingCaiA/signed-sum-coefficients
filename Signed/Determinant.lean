import Signed.Product
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A specialization of the elementary abelian binary group determinant

Bit vectors model the group by coordinatewise XOR. Each element is its own
inverse, so the group matrix has entry at row x and column y indexed by x XOR y.
We retain a variable at the zero element and one variable at each basis vector.
Explicit character orthogonality yields a diagonalization over the polynomial ring.
-/

noncomputable section
namespace Signed
open MvPolynomial Finset

variable {n : ℕ}

/-- Addition in the binary group, also its subtraction. -/
noncomputable def xorVec (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => Bool.xor (x i) (y i)

/-- Unit vector in direction i. -/
noncomputable def unitBit (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then true else false

/-- The specialization at the identity and the n coordinate directions. -/
noncomputable def groupEntry (g : Fin n → Bool) : Poly (n+1) :=
  (if g = (fun _ => false) then X 0 else 0) +
    ∑ i : Fin n, if g = unitBit i then X i.succ else 0

noncomputable def binaryGroupMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) (Poly (n+1)) :=
  Matrix.of fun x y => groupEntry (xorVec x y)

/-- The bit true in the character index selects the positive sign. -/
private noncomputable def bitChar (n : ℕ) (x e : Bool) : Poly (n+1) :=
  if x && !e then -1 else 1

noncomputable def walshMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) (Poly (n+1)) :=
  Matrix.of fun x e => ∏ i, bitChar n (x i) (e i)

noncomputable def signedEigenvalue (e : Fin n → Bool) : Poly (n+1) :=
  X 0 + ∑ i, if e i then X i.succ else -X i.succ

private lemma xorVec_eq (x y z : Fin n → Bool) :
    xorVec x y = z ↔ xorVec x z = y := by
  have h (a : Fin n → Bool) : xorVec x (xorVec x a) = a := by
    funext i
    simp [xorVec]
  constructor
  · intro he
    rw [← he, h]
  · intro he
    rw [← he, h]

theorem walsh_add (x y e : Fin n → Bool) :
    walshMatrix n (xorVec x y) e = walshMatrix n x e * walshMatrix n y e := by
  simp only [walshMatrix, Matrix.of_apply, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold xorVec bitChar
  cases x i <;> cases y i <;> cases e i <;> simp

theorem walsh_unitBit (i : Fin n) (e : Fin n → Bool) :
    walshMatrix n (unitBit i) e = if e i then 1 else -1 := by
  simp only [walshMatrix, Matrix.of_apply]
  rw [prod_eq_single i]
  · cases he : e i <;> simp [unitBit, bitChar, he]
  · intro j _ hj
    simp [unitBit, hj, bitChar]
  · simp

private lemma walsh_bit_sum (n : ℕ) (e f : Bool) :
    (∑ x : Bool, bitChar n x e * bitChar n x f) = if e = f then 2 else 0 := by
  cases e <;> cases f <;> norm_num [Fintype.sum_bool, bitChar]

/-- Orthogonality of the columns of the binary character matrix. -/
theorem walsh_orthogonal (n : ℕ) :
    (walshMatrix n).transpose * walshMatrix n =
      Matrix.diagonal (fun _ => (2 : Poly (n+1))^n) := by
  ext e f : 1
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  let g := fun (i : Fin n) (x : Bool) => bitChar n x (e i) * bitChar n x (f i)
  calc
    _ = ∏ i, ∑ x : Bool, g i x := by
      rw [Fintype.prod_sum g]
      apply sum_congr rfl
      intro y _
      simp only [Matrix.transpose_apply, walshMatrix, Matrix.of_apply, g, prod_mul_distrib]
    _ = _ := by
      simp only [g, walsh_bit_sum]
      by_cases h : e = f
      · subst f
        simp
      · rw [if_neg h]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp h
        exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem walsh_det_inverse (n : ℕ) :
    ((C (1/2:ℚ) : Poly (n+1))^(n*2^n) * (walshMatrix n).det) *
      (walshMatrix n).det = 1 := by
  have h := congrArg Matrix.det (walsh_orthogonal n)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
  have h2 : (C (1/2:ℚ) : Poly (n+1)) * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (C : ℚ →+* Poly (n+1)) (show (1/2:ℚ)*2 = 1 by norm_num)
  rw [mul_assoc, h, prod_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul, ← mul_pow, h2, one_pow]

private lemma groupAction (x e : Fin n → Bool) (z : Fin n → Bool) (a : Poly (n+1)) :
    (∑ y, (if xorVec x y = z then a else 0) * walshMatrix n y e) =
    a * walshMatrix n (xorVec x z) e := by
  simp only [ite_mul, zero_mul, xorVec_eq x _ z, sum_ite_eq, mem_univ, if_true]

/-- Each character column is a right eigenvector for its signed sum. -/
theorem binaryGroup_diagonalization (n : ℕ) :
    binaryGroupMatrix n * walshMatrix n =
    walshMatrix n * Matrix.diagonal signedEigenvalue := by
  ext x e : 1
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [binaryGroupMatrix, Matrix.of_apply, groupEntry, add_mul, Finset.sum_mul,
    sum_add_distrib]
  rw [groupAction, Finset.sum_comm]
  have h0 : xorVec x (fun _ => false) = x := by funext i; simp [xorVec]
  rw [h0, signedEigenvalue, mul_add, mul_comm (X 0 : Poly (n+1)), Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [groupAction, walsh_add, walsh_unitBit]
  cases he : e i <;> simp [mul_comm]

/-- The specialized group determinant is the full product of signed sums. -/
theorem binaryGroup_det (n : ℕ) : (binaryGroupMatrix n).det = Q n := by
  have h := congrArg Matrix.det (binaryGroup_diagonalization n)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h
  have he := congrArg (fun x =>
    ((C (1/2:ℚ) : Poly (n+1))^(n*2^n) * (walshMatrix n).det) * x) h
  dsimp only at he
  rw [← mul_assoc _ (walshMatrix n).det, walsh_det_inverse, one_mul,
    ← mul_assoc _ (walshMatrix n).det, walsh_det_inverse, one_mul] at he
  exact he

end Signed
