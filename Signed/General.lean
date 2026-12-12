import Signed.Specialize
import Signed.Multiplicity
import Signed.Moments

/-! From the original signed product to its explicit multiplicity formula. -/
noncomputable section
namespace Signed
open Finset MvPolynomial
variable {n : ℕ}

theorem lin_hom (ε : Fin n → Bool) : (lin ε).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ ?_
  intro i _
  split
  · exact isHomogeneous_X ℚ _
  · exact (isHomogeneous_X ℚ _).neg

theorem geom_coeff {d : Fin n →₀ ℕ} {M : ℕ} (ε : Fin n → Bool)
    (h0 : d ≠ 0) (hle : d.degree ≤ M) :
    coeff d (geom (lin ε) M) = -coeff d ((-lin ε)^d.degree) := by
  have h : 0 < d.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp h0)
  have hm : d.degree-1 ∈ range M := mem_range.mpr (by omega)
  rw [geom, coeff_neg, coeff_sum, sum_eq_single_of_mem _ hm]
  · rw [Nat.sub_add_cancel h]
  · intro j _ hj
    apply ((lin_hom ε).neg.pow (j+1)).coeff_eq_zero
    omega

theorem twice_injective {σ : Type} [Fintype σ] :
    Function.Injective (@twice σ _) := by
  intro a b h
  funext i
  simpa using DFunLike.congr_fun h i

theorem log_block (α : Fin (n+1) → ℕ) (i : Blocks α) :
    coeff (twice i.val) (logarithmic (2^n) α) = -(2:ℚ)^(n+1) * W i.val := by
  rw [logarithmic, coeff_sum, sum_eq_single_of_mem i (mem_univ _)]
  · rw [coeff_C_mul, block, coeff_monomial, if_pos rfl, L]
    have hw : (weight i.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.property.1.ne'
    push_cast
    rw [pow_succ]
    field_simp
    ring
  · intro j _ hj
    rw [coeff_C_mul, block, coeff_monomial, if_neg (fun he => hj (Subtype.ext
      (twice_injective he))), mul_zero]

theorem log_moments (α : Fin (n+1) → ℕ) :
    Below (twice α) (∑ ε : Fin (n+1) → Bool, geom (lin ε) (twice α).degree)
      (logarithmic (2^n) α) := by
  intro d hd
  rw [coeff_sum]
  by_cases hz : d = 0
  · subst d
    rw [logarithmic_zero]
    refine sum_eq_zero fun ε _ => ?_
    rw [geom, coeff_neg, coeff_sum]
    refine neg_eq_zero.mpr (sum_eq_zero fun i _ => ?_)
    exact ((lin_hom ε).neg.pow (i+1)).coeff_eq_zero (by simp)
  simp_rw [geom_coeff _ hz (deg_le hd)]
  rw [sum_neg_distrib, moment d d.degree rfl]
  split
  · rename_i he
    let v := fun i => d i / 2
    have hv : twice v = d := by
      ext j
      rw [twice_apply]
      exact Nat.two_mul_div_two_of_even (he j)
    have hv0 : 0 < weight v := by
      have hpos : (twice v).degree ≠ 0 := by rwa [hv, Ne, Finsupp.degree_eq_zero_iff]
      rw [twice_degree] at hpos
      omega
    have hle : v ≤ α := by
      intro j
      have := hd j
      rw [twice_apply] at this
      change d j / 2 ≤ α j
      omega
    have ht := log_block α ⟨v, hv0, hle⟩
    change coeff (twice v) _ = -(2:ℚ)^(n+1) * W v at ht
    rw [hv] at ht
    exact (neg_mul _ _).symm.trans ht.symm
  · rename_i he
    rw [neg_zero, logarithmic, coeff_sum]
    symm
    refine sum_eq_zero fun i _ => ?_
    have hne : twice i.val ≠ d := by
      rintro rfl
      exact he fun j => by rw [twice_apply]; exact even_two_mul _
    rw [coeff_C_mul, block, coeff_monomial, if_neg hne, mul_zero]

noncomputable def G (n : ℕ) : Poly n := signs 1 X

theorem G_constant (n : ℕ) : coeff 0 (G n) = 1 := by
  rw [← constantCoeff_eq]
  simp [G, signs, map_prod, map_sum, apply_ite]

theorem G_rel (α : Fin (n+1) → ℕ) : Rel (twice α) (G (n+1)) (logarithmic (2^n) α) :=
  Rel.change (rel_prod univ (fun ε => 1+lin ε) _ (fun ε => geom_rel (lin_hom ε)))
    (log_moments α)

theorem G_coeff (α : Fin (n+1) → ℕ) :
    coeff (twice α) (G (n+1)) = ∑ m ∈ families α, U (2^n) Subtype.val m := by
  rw [← Z_coeff]
  apply Rel.unique (G_rel α) (Z_rel _ _) (logarithmic_zero _ _) _ _ le_rfl
  rw [G_constant, Z_constant]

theorem general_coeff (α : Fin (n+1) → ℕ) (j : ℕ) (hs : j + weight α = 2^n) :
    coeff ((twice α).cons (2*j)) (Q (n+1)) =
      ∑ m ∈ families α, U (2^n) Subtype.val m := by
  have hd : 2*j+(twice α).degree = 2^(n+1) := by
    rw [twice_degree, ← mul_add, hs, pow_succ, mul_comm]
  rw [← specialize_one _ _ _ (hd.symm ▸ Q_homogeneous (n+1)), specialize_Q]
  exact G_coeff α
end Signed
