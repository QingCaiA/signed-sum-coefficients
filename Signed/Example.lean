import Signed.Consequences
import Signed.Multiplicity
import Signed.Valuation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Grouped contributions for the squarefree example

The example is calculated from the multiplicity sum itself. We first prove an
identity for each group, using a multinomial expansion. For squarefree indices,
a recursion depending only on the size of the subset replaces enumeration.
-/
noncomputable section
open Finset MvPolynomial
namespace Signed

variable {σ : Type} [Fintype σ]

/-- Sum of terms having exactly q factors, counted with repetitions. -/
noncomputable def grouped (N : ℕ) (α : σ → ℕ) (q : ℕ) : ℚ :=
  ∑ m ∈ (families α).filter (fun m => weight m = q), U N Subtype.val m

/-- The truncated logarithm in the y variables. -/
noncomputable def logBox (N : ℕ) (α : σ → ℕ) : MP σ :=
  ∑ i : Blocks α, monomial (idx i.val) (L N i.val)

private theorem logBox_coeff (N : ℕ) {α β : σ → ℕ} (hb : β ≤ α) :
    coeff (idx β) (logBox N α) = L N β := by
  classical
  have hidx : ∀ x y : σ → ℕ, idx x = idx y ↔ x = y :=
    fun _ _ => Finsupp.equivFunOnFinite.symm.injective.eq_iff
  rw [logBox, coeff_sum]
  simp_rw [coeff_monomial, hidx]
  by_cases hz : weight β = 0
  · have hne : ∀ i : Blocks α, i.val ≠ β := by
      intro i e
      have hp := i.property.1
      rw [e, hz] at hp
      omega
    simp [hne, L, hz]
  · let i : Blocks α := ⟨β, Nat.pos_of_ne_zero hz, hb⟩
    rw [sum_eq_single i]
    · simp [i]
    · intro j _ hj
      exact if_neg (fun h => hj (Subtype.ext h))
    · simp

private theorem group_contribution (N q : ℕ) (α : σ → ℕ) (m : Blocks α → ℕ)
    (hm : weight m = q) :
    coeff (idx α) ((Nat.multinomial univ m : MP σ) *
      ∏ i, (monomial (idx i.val) (L N i.val)) ^ m i) =
      if m ∈ families α then (q.factorial:ℚ) * U N Subtype.val m else 0 := by
  classical
  have hp : (∏ i, (monomial (idx i.val) (L N i.val)) ^ m i : MP σ) =
      monomial (∑ i, m i • idx i.val) (∏ i, L N i.val ^ m i) := by
    simp only [monomial_pow]
    exact prod_monomials univ _ _
  have hc : (∑ i, m i • idx i.val) = idx α ↔ m ∈ families α := by
    simp only [mem_families, Finsupp.ext_iff, Finsupp.finset_sum_apply,
      Finsupp.smul_apply, smul_eq_mul, idx_apply]
  rw [hp, ← map_natCast (C : ℚ →+* MP σ), coeff_C_mul, coeff_monomial]
  simp only [hc]
  split
  · have hne : (∏ i, ((m i).factorial:ℚ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hspec := congrArg (Nat.cast : ℕ → ℚ) (Nat.multinomial_spec univ m)
    rw [Nat.cast_mul, Nat.cast_prod, show ∑ i, m i = q from hm] at hspec
    rw [U, prod_div_distrib, ← hspec]
    field_simp
    ring
  · simp

theorem grouped_eq_coeff (N q : ℕ) (α : σ → ℕ) :
    grouped N α q = coeff (idx α) (logBox N α ^ q) / (q.factorial:ℚ) := by
  classical
  have hne : (q.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hne, mul_comm, grouped, mul_sum, logBox, sum_pow_eq_sum_piAntidiag,
    coeff_sum]
  symm
  rw [← sum_filter_of_ne (s := (univ : Finset (Blocks α)).piAntidiag q) (p := fun m => m ∈ families α) (by
    intro m hm h
    have hard := (mem_piAntidiag.mp hm).1
    rw [group_contribution N q α m hard] at h
    exact of_not_not (fun h' => h (if_neg h')))]
  have hs : ((univ : Finset (Blocks α)).piAntidiag q).filter (fun m => m ∈ families α)
      = (families α).filter (fun m => weight m = q) := by
    ext m
    simp [mem_piAntidiag, weight, and_comm]
  rw [hs]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm', hq⟩ := mem_filter.mp hm
  rw [group_contribution N q α m hq, if_pos hm']


/-- Logarithmic weight of a block with k distinct elements. -/
noncomputable def blockValue (N k : ℕ) : ℚ :=
  -(N:ℚ) / (k:ℚ) * (((2*k).factorial:ℚ) / 2^k)

/-- Ordered blocks. The q-th group is obtained by dividing by q!. -/
noncomputable def ordered (N : ℕ) : ℕ → ℕ → ℚ :=
  Nat.rec (motive := fun _ => ℕ → ℚ) (fun r => if r = 0 then 1 else 0)
    (fun _ prev r => ∑ k ∈ range (r+1), (r.choose k:ℚ) * (blockValue N k * prev (r-k)))

private theorem ordered_zero (N r : ℕ) : ordered N 0 r = if r = 0 then 1 else 0 := rfl

private theorem ordered_succ (N q r : ℕ) : ordered N (q+1) r =
    ∑ k ∈ range (r+1), (r.choose k:ℚ) * (blockValue N k * ordered N q (r-k)) := rfl

variable [DecidableEq σ]

private noncomputable def mark (s : Finset σ) (i : σ) : ℕ := if i ∈ s then 1 else 0

private theorem weight_mark (s : Finset σ) : weight (mark s) = s.card := by
  unfold weight mark
  rw [Fintype.sum_ite_mem]
  simp

private theorem L_mark (N : ℕ) (s : Finset σ) : L N (mark s) = blockValue N s.card := by
  have hf : ∀ i, ((2 * mark s i).factorial:ℚ) = if i ∈ s then (2:ℚ) else 1 := by
    intro i
    by_cases hi : i ∈ s <;> norm_num [mark, hi, Nat.factorial]
  unfold L W blockValue
  simp only [weight_mark, hf]
  rw [Fintype.prod_ite_mem, prod_const]

private theorem coeff_squarefree_mul (s : Finset σ) (p q : MP σ) :
    coeff (idx (mark s)) (p*q) =
      ∑ t ∈ s.powerset, coeff (idx (mark t)) p * coeff (idx (mark (s \ t))) q := by
  rw [coeff_mul]
  symm
  refine sum_bij (fun t _ => (idx (mark t), idx (mark (s \ t)))) ?_ ?_ ?_ (by intros; rfl)
  · intro t ht
    apply mem_antidiagonal.mpr
    ext i
    by_cases hi : i ∈ t
    · have hs := mem_powerset.mp ht hi
      simp [mark, hi, hs]
    · simp [mark, hi]
  · intro t _ u _ he
    have h : idx (mark t) = idx (mark u) := congrArg Prod.fst he
    ext i
    have hi := DFunLike.congr_fun h i
    by_cases h1 : i ∈ t <;> by_cases h2 : i ∈ u <;> simp [mark, h1, h2] at hi ⊢
  · rintro ⟨x,y⟩ h
    have hxy := mem_antidiagonal.mp h
    have he : ∀ i, x i + y i = if i ∈ s then 1 else 0 := fun i => by
      simpa [mark] using DFunLike.congr_fun hxy i
    refine ⟨s.filter (fun i => x i = 1), mem_powerset.mpr (filter_subset _ _), ?_⟩
    apply Prod.ext
    · ext i
      have hi := he i
      by_cases hs : i ∈ s <;> by_cases hx : x i = 1 <;> simp [mark, hs, hx] at hi ⊢ <;> omega
    · ext i
      have hi := he i
      by_cases hs : i ∈ s <;> by_cases hx : x i = 1 <;> simp [mark, hs, hx] at hi ⊢ <;> omega

private theorem logBox_ordered (N q : ℕ) (s : Finset σ) :
    coeff (idx (mark s)) (logBox N (fun _ : σ => 1) ^ q) = ordered N q s.card := by
  induction q generalizing s with
  | zero =>
    have he : (0 : σ →₀ ℕ) = idx (mark s) ↔ s = ∅ := by
      constructor
      · intro h
        apply eq_empty_iff_forall_not_mem.mpr
        intro i hi
        have h0 := DFunLike.congr_fun h i
        simp [mark, hi] at h0
      · rintro rfl
        ext i
        simp [mark]
    simp only [pow_zero, coeff_one, he, ordered_zero, card_eq_zero]
  | succ q ih =>
    rw [pow_succ', coeff_squarefree_mul, ordered_succ]
    calc
      _ = ∑ t ∈ s.powerset, blockValue N t.card * ordered N q (s.card-t.card) := by
        apply sum_congr rfl
        intro t ht
        have ht' : mark t ≤ fun _ : σ => 1 := by
          intro i
          unfold mark
          split <;> simp
        rw [logBox_coeff N ht', L_mark, ih, card_sdiff (mem_powerset.mp ht)]
      _ = _ := by
        rw [sum_powerset]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_powersetCard k s (fun j => blockValue N j * ordered N q (s.card-j)),
          nsmul_eq_mul]

theorem grouped_squarefree (N q : ℕ) :
    grouped N (fun _ : σ => 1) q = ordered N q (Fintype.card σ) / (q.factorial:ℚ) := by
  rw [grouped_eq_coeff]
  have he := logBox_ordered N q (univ : Finset σ)
  have hm : mark (univ : Finset σ) = (fun _ : σ => 1) := by funext i; simp [mark]
  rw [hm, card_univ] at he
  rw [he]

noncomputable def exampleIndex : Fin 4 → ℕ := fun _ => 1

theorem block_values_8 :
    blockValue 8 1 = -8 ∧ blockValue 8 2 = -24 ∧
    blockValue 8 3 = -240 ∧ blockValue 8 4 = -5040 := by
  norm_num [blockValue, Nat.factorial]

private theorem ord_base (r : ℕ) : ordered 8 0 r = if r = 0 then 1 else 0 := by rw [ordered_zero]

private theorem ord_0 (q : ℕ) : ordered 8 (q+1) 0 =
    0 := by
  rw [ordered_succ]
  norm_num [sum_range_succ, blockValue, Nat.choose, Nat.factorial]

private theorem ord_1 (q : ℕ) : ordered 8 (q+1) 1 =
    (-8) * ordered 8 q 0 := by
  rw [ordered_succ]
  norm_num [sum_range_succ, blockValue, Nat.choose, Nat.factorial]

private theorem ord_2 (q : ℕ) : ordered 8 (q+1) 2 =
    (-16) * ordered 8 q 1 +
    (-24) * ordered 8 q 0 := by
  rw [ordered_succ]
  norm_num [sum_range_succ, blockValue, Nat.choose, Nat.factorial]
  ring

private theorem ord_3 (q : ℕ) : ordered 8 (q+1) 3 =
    (-24) * ordered 8 q 2 +
    (-72) * ordered 8 q 1 +
    (-240) * ordered 8 q 0 := by
  rw [ordered_succ]
  norm_num [sum_range_succ, blockValue, Nat.choose, Nat.factorial]
  ring

private theorem ord_4 (q : ℕ) : ordered 8 (q+1) 4 =
    (-32) * ordered 8 q 3 +
    (-144) * ordered 8 q 2 +
    (-960) * ordered 8 q 1 +
    (-5040) * ordered 8 q 0 := by
  rw [ordered_succ]
  norm_num [sum_range_succ, blockValue, Nat.choose, Nat.factorial]
  ring

theorem example_groups :
    grouped 8 exampleIndex 1 = -5040 ∧
    grouped 8 exampleIndex 2 = 9408 ∧
    grouped 8 exampleIndex 3 = -9216 ∧
    grouped 8 exampleIndex 4 = 4096 := by
  unfold exampleIndex
  simp only [grouped_squarefree, Fintype.card_fin]
  norm_num [ord_4, ord_3, ord_2, ord_1, ord_0, ord_base, Nat.factorial]


/-- The products tabulated by block size, checked against the actual groups. -/
theorem example_components :
    grouped 8 exampleIndex 1 = blockValue 8 4 ∧
    grouped 8 exampleIndex 2 =
      4 * blockValue 8 1 * blockValue 8 3 + 3 * blockValue 8 2 ^ 2 ∧
    grouped 8 exampleIndex 3 = 6 * blockValue 8 1 ^ 2 * blockValue 8 2 ∧
    grouped 8 exampleIndex 4 = blockValue 8 1 ^ 4 := by
  obtain ⟨h1,h2,h3,h4⟩ := example_groups
  obtain ⟨b1,b2,b3,b4⟩ := block_values_8
  norm_num [h1,h2,h3,h4,b1,b2,b3,b4]

omit [DecidableEq σ] in
theorem grouped_cutoff (N : ℕ) (α : σ → ℕ) (p : ℕ) :
    (∑ m ∈ (families α).filter (fun m => weight m ≤ p), U N Subtype.val m) =
      ∑ q ∈ range (p+1), grouped N α q := by
  have hh : ∀ m ∈ (families α).filter (fun m => weight m ≤ p), weight m ∈ range (p+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to hh (U N Subtype.val)]
  apply sum_congr rfl
  intro q hq
  unfold grouped
  apply sum_congr _ (fun _ _ => rfl)
  ext m
  have := mem_range.mp hq
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ (by omega)⟩, h.2⟩⟩

omit [DecidableEq σ] in
theorem grouped_total (N : ℕ) (α : σ → ℕ) :
    (∑ m ∈ families α, U N Subtype.val m) = ∑ q ∈ range (weight α + 1), grouped N α q := by
  rw [← grouped_cutoff, filter_true_of_mem]
  intro m hm
  rw [weight_eq_sum_mul (B := Subtype.val) (mem_families.mp hm)]
  exact sum_le_sum (fun i _ => Nat.le_mul_of_pos_right _ i.property.1)

theorem example_weight : weight exampleIndex = 4 := by
  simp [weight, exampleIndex]

theorem example_V : V 8 exampleIndex = 4 := by
  have h1 := bitsum_pow 0
  have h4 := bitsum_pow 2
  norm_num at h1 h4
  rw [V, example_weight]
  norm_num [digitWeight, exampleIndex, h1, h4]

theorem example_group_zero : grouped 8 exampleIndex 0 = 0 := by
  unfold exampleIndex
  rw [grouped_squarefree, Fintype.card_fin, ordered_zero]
  norm_num

theorem example_sum :
    (∑ m ∈ families exampleIndex, U 8 Subtype.val m) = -752 := by
  obtain ⟨h1,h2,h3,h4⟩ := example_groups
  rw [grouped_total, example_weight]
  norm_num [sum_range_succ, example_group_zero, h1,h2,h3,h4]

theorem example_truncation :
    (∑ m ∈ (families exampleIndex).filter (fun m => weight m ≤ 2), U 8 Subtype.val m) = 4368 := by
  obtain ⟨h1,h2,_⟩ := example_groups
  rw [grouped_cutoff]
  norm_num [sum_range_succ, example_group_zero, h1,h2]

theorem example_precision :
    BinaryPrecision 4 2 (-752) 4368 ∧
    (-752:ℚ) / 2^4 = -47 ∧ (4368:ℚ) / 2^4 = 273 ∧
    (-47:ℤ) % 4 = 1 ∧ (273:ℤ) % 4 = 1 := by
  have ht := families_precision (show weight exampleIndex ≤ 2^3 by rw [example_weight]; decide) 2
  rw [show 2^3 = (8:ℕ) by rfl, example_V, example_sum, example_truncation] at ht
  exact ⟨ht, by norm_num⟩

/-- Pivot first, matching the convention in the formal signed product. -/
theorem example_Q_pivot :
    coeff ((twice exampleIndex).cons 8) (Q 4) = -752 := by
  have e := general_coeff (n := 3) exampleIndex 4 (by rw [example_weight]; decide)
  exact e.trans example_sum

/-- The order of coordinates printed in the research note, with the pivot last. -/
theorem example_Q :
    coeff (twice ![1,1,1,1,4]) (Q 4) = -752 := by
  let v : Fin 5 → ℕ := ![1,1,1,1,4]
  let e : Equiv.Perm (Fin 5) := Equiv.swap 0 4
  have hw : weight v = 2^(2+1) := by norm_num [weight, v, Fin.sum_univ_succ]
  have hr : rest (n := 2) v e = exampleIndex := by
    funext i
    fin_cases i <;> simp +decide [rest, v, e, exampleIndex, Equiv.swap_apply_def]
  have hp := pivot_formula (n := 2) v hw e
  rw [hr] at hp
  exact hp.trans example_sum

end Signed
