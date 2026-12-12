import Signed.Linear
import Signed.Euler
import Mathlib.Data.Nat.Choose.Multinomial

/-! The finite sum over sign choices annihilates every mixed odd moment. -/
noncomputable section
open Finset MvPolynomial
namespace Signed

variable {n : ℕ}

private theorem multinomial_monomial (c : Fin n → ℚ) (x : Fin n → ℕ) :
    (Nat.multinomial univ x : Poly n) * ∏ i, (C (c i) * X i)^x i =
      monomial (idx x) ((Nat.multinomial univ x : ℚ) * ∏ i, c i ^ x i) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, prod_mul_distrib, map_mul, map_natCast, map_prod, map_pow, idx_apply,
    mul_assoc]

/-- Multinomial theorem specialized to the coefficient of a power of a linear form. -/
theorem linear_power_coeff (c : Fin n → ℚ) (d : Fin n →₀ ℕ) (k : ℕ) (hk : d.degree = k) :
    coeff d ((∑ i, C (c i) * X i) ^ k) =
      (Nat.multinomial univ d : ℚ) * ∏ i, c i ^ d i := by
  rw [sum_pow_eq_sum_piAntidiag, coeff_sum]
  simp_rw [multinomial_monomial c, coeff_monomial]
  have hm : (d : Fin n → ℕ) ∈ univ.piAntidiag k := by
    rw [mem_piAntidiag]
    exact ⟨(deg_wt d).symm.trans hk, fun i _ => mem_univ _⟩
  rw [sum_eq_single (d : Fin n → ℕ)]
  · have he : idx (d : Fin n → ℕ) = d := Finsupp.ext fun _ => rfl
    rw [if_pos he]
  · intro x _ h
    exact if_neg (fun hx => h (funext fun i => DFunLike.congr_fun hx i))
  · exact fun h => (h hm).elim

private noncomputable def inverseSign (b : Bool) : ℚ := if b then -1 else 1

private theorem neg_lin (ε : Fin n → Bool) :
    -lin ε = ∑ i, C (inverseSign (ε i)) * X i := by
  rw [lin, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases hb : ε i <;> simp [inverseSign]

private theorem sign_sum (k : ℕ) :
    (∑ b : Bool, inverseSign b ^ k) = if Even k then 2 else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : Even k
  · simp [inverseSign, h, h.neg_one_pow]
    norm_num
  · simp [inverseSign, h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

private theorem total_sign (d : Fin n →₀ ℕ) :
    (∑ ε : Fin n → Bool, ∏ i, inverseSign (ε i) ^ d i) =
    if ∀ i, Even (d i) then (2:ℚ)^n else 0 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => inverseSign b ^ d i)]
  simp_rw [sign_sum]
  rw [prod_ite_zero]
  simp

theorem W_multinomial (v : Fin n → ℕ) :
    W v = (Nat.multinomial univ (fun i => 2 * v i) : ℚ) := by
  unfold W
  have hn : (∏ i, ((2 * v i).factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hn, mul_comm (Nat.multinomial univ (fun i => 2*v i) : ℚ)]
  have he := congrArg (Nat.cast : ℕ → ℚ)
    (Nat.multinomial_spec univ (fun i => 2*v i))
  rw [Nat.cast_mul, Nat.cast_prod, ← mul_sum] at he
  exact he.symm

theorem moment (d : Fin n →₀ ℕ) (k : ℕ) (hk : d.degree = k) :
    (∑ ε : Fin n → Bool, MvPolynomial.coeff d ((-lin ε)^k)) =
      if ∀ i, Even (d i) then (2:ℚ)^n * W (fun i => d i / 2) else 0 := by
  simp_rw [neg_lin, linear_power_coeff _ d k hk]
  rw [← mul_sum, total_sign]
  split
  · rename_i he
    rw [W_multinomial, show (fun i => 2 * (d i / 2)) = (d : Fin n → ℕ) from
      funext fun i => Nat.two_mul_div_two_of_even (he i)]
    exact mul_comm _ _
  · exact mul_zero _

end Signed
