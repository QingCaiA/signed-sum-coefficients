import Signed.Family
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary precision of the multiplicity expansion

The digit sum takes values in ℤ so all differences of valuations are ordinary
integer differences. We allow arbitrary finite coordinate types throughout.
-/
namespace Signed

open Finset

noncomputable def bitsum (k : ℕ) : ℤ := ((Nat.digits 2 k).sum : ℤ)

@[simp] theorem bitsum_zero : bitsum 0 = 0 := by simp [bitsum]

theorem bitsum_nonneg (k : ℕ) : 0 ≤ bitsum k := by unfold bitsum; positivity

theorem bitsum_fact (k : ℕ) :
    (padicValNat 2 k.factorial : ℤ) = k - bitsum k := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) k
  have hl := Nat.digit_sum_le 2 k
  simp only [show 2 - 1 = (1:ℕ) by rfl, one_mul] at h
  unfold bitsum
  omega

theorem bitsum_bit {b : ℕ} (t : ℕ) (hb : b < 2) :
    bitsum (b + 2 * t) = b + bitsum t := by
  by_cases hz : b = 0 ∧ t = 0
  · simp [hz.1, hz.2]
  unfold bitsum
  rw [Nat.digits_add 2 (by decide) b t hb (by omega), List.sum_cons, Nat.cast_add]

@[simp] theorem bitsum_even (k : ℕ) : bitsum (2 * k) = bitsum k := by
  simpa using bitsum_bit (b := 0) k (by decide)

theorem bitsum_pos {k : ℕ} (hk : 0 < k) : 1 ≤ bitsum k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hbit := bitsum_bit (b := k % 2) (k / 2) (by omega)
    rw [Nat.mod_add_div] at hbit
    by_cases h : k / 2 = 0
    · have := bitsum_nonneg (k / 2)
      omega
    · have := ih (k / 2) (by omega) (by omega)
      omega

theorem bitsum_add (x y : ℕ) : bitsum (x + y) ≤ bitsum x + bitsum y := by
  have h := bitsum_fact (x + y)
  have hx := bitsum_fact x
  have hy := bitsum_fact y
  have hc : (x + y).choose y ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [← Nat.add_choose_mul_factorial_mul_factorial,
    padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero x)) (Nat.factorial_ne_zero y),
    padicValNat.mul hc (Nat.factorial_ne_zero x)] at h
  omega

theorem bitsum_mul (x y : ℕ) : bitsum (x * y) ≤ bitsum x * bitsum y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases x0 : x = 0
    · simp [x0]
    have ih' := ih (x / 2) (by omega)
    have he := bitsum_bit (b := x % 2) (x / 2) (by omega)
    rw [Nat.mod_add_div] at he
    rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with hx | hx
    · rw [hx, Nat.cast_zero, zero_add] at he
      rw [he, show x * y = 2 * (x / 2 * y) by rw [← mul_assoc, show 2 * (x / 2) = x by omega],
        bitsum_even]
      exact ih'
    · rw [hx, Nat.cast_one] at he
      have hs := bitsum_add y (2 * (x / 2 * y))
      rw [bitsum_even, ← mul_assoc, ← one_add_mul, show 1 + 2 * (x / 2) = x by omega] at hs
      rw [he, add_mul, one_mul]
      exact hs.trans (add_le_add_left ih' _)

theorem bitsum_high {x a : ℕ} (hx : x < 2^a) :
    bitsum (2^a + x) = 1 + bitsum x := by
  induction a generalizing x with
  | zero =>
    rw [show x = 0 by simpa using hx]
    simpa using bitsum_bit (b := 1) 0 (by decide)
  | succ a ih =>
    rw [pow_succ] at hx ⊢
    have h1 := bitsum_bit (b := x % 2) (2^a + x / 2) (by omega)
    have h2 := bitsum_bit (b := x % 2) (x / 2) (by omega)
    rw [show x % 2 + 2 * (2^a + x / 2) = 2^a * 2 + x by omega, ih (by omega)] at h1
    rw [Nat.mod_add_div] at h2
    omega

@[simp] theorem bitsum_pow (a : ℕ) : bitsum (2^a) = 1 := by
  simpa using bitsum_high (a := a) (x := 0) (by positivity)

theorem bitsum_complement {x a : ℕ} (hx : x < 2^a) :
    bitsum (2^a - 1 - x) + bitsum x = a := by
  induction a generalizing x with
  | zero => simp [show x = 0 by simpa using hx]
  | succ a ih =>
    rw [pow_succ] at hx ⊢
    by_cases h : x < 2^a
    · rw [show 2^a * 2 - 1 - x = 2^a + (2^a - 1 - x) by omega,
        bitsum_high (by omega)]
      have := ih h
      omega
    · have h1 := ih (x := x - 2^a) (by omega)
      have h2 := bitsum_high (x := x - 2^a) (a := a) (by omega)
      rw [show 2^a + (x - 2^a) = x by omega] at h2
      rw [show 2^a - 1 - (x - 2^a) = 2^a * 2 - 1 - x by omega] at h1
      omega

theorem bitsum_complement_pos {k a : ℕ} (hk : 0 < k) (hka : k ≤ 2^a) :
    bitsum (2^a - k) = (a:ℤ) - bitsum k + 1 - padicValNat 2 k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hc := bitsum_complement (x := t) (a := a) (by omega)
  rw [show 2^a - 1 - t = 2^a - t.succ by omega] at hc
  have hf := bitsum_fact (t+1)
  rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero t) (Nat.factorial_ne_zero t)] at hf
  have := bitsum_fact t
  simp only [Nat.succ_eq_add_one] at hc hf ⊢
  omega

/-- An overflow at the top bit costs one carry and one discarded bit. -/
theorem bitsum_overflow {u v a : ℕ} (hu : u < 2^a) (hv : v < 2^a)
    (hs : 2^a ≤ u+v) : bitsum (u+v-2^a) + 2 ≤ bitsum u + bitsum v := by
  induction a generalizing u v with
  | zero => simp only [pow_zero] at *; omega
  | succ a ih =>
    rw [pow_succ] at hu hv hs ⊢
    have high : ∀ w, 2^a ≤ w → w < 2^a * 2 → bitsum w = 1 + bitsum (w - 2^a) := by
      intro w hw hw'
      have h := bitsum_high (x := w - 2^a) (a := a) (by omega)
      rwa [show 2^a + (w - 2^a) = w by omega] at h
    by_cases hu' : u < 2^a
    · rw [high v (by omega) hv, show u + v - 2^a * 2 = u + (v-2^a) - 2^a by omega]
      have := ih hu' (show v-2^a < 2^a by omega) (by omega)
      omega
    rw [high u (by omega) hu]
    by_cases hv' : v < 2^a
    · rw [show u + v - 2^a * 2 = u - 2^a + v - 2^a by omega]
      have := ih (show u-2^a < 2^a by omega) hv' (by omega)
      omega
    rw [high v (by omega) hv, show u + v - 2^a * 2 = u - 2^a + (v-2^a) by omega]
    have := bitsum_add (u-2^a) (v-2^a)
    omega

/-- Remove the two bits lost per overflow. The resulting quantity is
subadditive for partial sums of weights with total at most 2^a. -/
private noncomputable def credit (a k : ℕ) : ℤ :=
  if k = 0 then 0 else bitsum (2^a - k) - 2

private theorem credit_add {a x y : ℕ} (h : x + y ≤ 2^a) :
    credit a (x+y) ≤ credit a x + credit a y := by
  by_cases h1 : x = 0
  · simp [credit, h1]
  by_cases h2 : y = 0
  · simp [credit, h2]
  have h3 := bitsum_overflow (u := 2^a - x) (v := 2^a - y) (a := a)
    (by omega) (by omega) (by omega)
  rw [show 2^a - x + (2^a - y) - 2^a = 2^a - (x+y) by omega] at h3
  simp only [credit, h1, h2, show x + y ≠ 0 by omega, if_false]
  omega

private theorem credit_mul {a k m : ℕ} (h : m * k ≤ 2^a) :
    credit a (m*k) ≤ m * credit a k := by
  induction m with
  | zero => simp [credit]
  | succ m ih =>
    rw [Nat.succ_mul] at h ⊢
    have := credit_add h
    have := ih (by omega)
    rw [Nat.cast_succ, add_mul, one_mul]
    omega

variable {ι κ : Type}

private theorem credit_sum {a : ℕ} (s : Finset ι) (f : ι → ℕ)
    (h : ∑ i ∈ s, f i ≤ 2^a) : credit a (∑ i ∈ s, f i) ≤ ∑ i ∈ s, credit a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [credit]
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    rw [sum_insert hi, sum_insert hi]
    exact (credit_add h).trans (add_le_add_left (ih (by omega)) _)

theorem bitsum_sum (s : Finset ι) (f : ι → ℕ) :
    bitsum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, bitsum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (bitsum_add _ _).trans (add_le_add_left ih _)

private theorem vprod (s : Finset ι) (f : ι → ℚ) (h : ∀ i, f i ≠ 0) :
    padicValRat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi,
      padicValRat.mul (h i) (prod_ne_zero_iff.mpr fun j _ => h j), ih]

variable [Fintype κ] [Fintype ι]

/-- Total digit sum of a vector. -/
noncomputable def digitWeight (β : κ → ℕ) : ℤ := ∑ j, bitsum (β j)

/-- The valuation predicted by the undeleted coordinates and the missing one. -/
noncomputable def V (N : ℕ) (α : κ → ℕ) : ℤ := digitWeight α + bitsum (N - weight α) - 1

theorem digitWeight_pos {β : κ → ℕ} (hb : 0 < weight β) : 1 ≤ digitWeight β :=
  (bitsum_pos hb).trans (bitsum_sum univ β)

theorem V_nonneg {a : ℕ} {α : κ → ℕ} (h : weight α ≤ 2^a) : 0 ≤ V (2^a) α := by
  have h1 := bitsum_add (weight α) (2^a-weight α)
  rw [Nat.add_sub_of_le h, bitsum_pow] at h1
  have h2 : bitsum (weight α) ≤ digitWeight α := bitsum_sum univ α
  unfold V
  omega

private theorem fact_ne (k : ℕ) : (k.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem W_ne_zero (β : κ → ℕ) : W β ≠ 0 :=
  div_ne_zero (fact_ne _) (prod_ne_zero_iff.mpr fun _ _ => fact_ne _)

theorem L_ne_zero {N : ℕ} {β : κ → ℕ} (hN : 0 < N) (hb : 0 < weight β) : L N β ≠ 0 :=
  mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN.ne'))
    (Nat.cast_ne_zero.mpr hb.ne')) (W_ne_zero β)

theorem W_valuation (β : κ → ℕ) :
    padicValRat 2 (W β) = digitWeight β - bitsum (weight β) := by
  unfold W
  rw [padicValRat.div (fact_ne _) (prod_ne_zero_iff.mpr fun _ _ => fact_ne _),
    vprod _ _ (fun _ => fact_ne _)]
  simp only [padicValRat.of_nat, bitsum_fact, bitsum_even, Nat.cast_mul,
    sum_sub_distrib, ← mul_sum, ← Nat.cast_sum]
  unfold digitWeight weight
  ring

theorem L_valuation {a : ℕ} {β : κ → ℕ} (hb : 0 < weight β) (h : weight β ≤ 2^a) :
    padicValRat 2 (L (2^a) β) = V (2^a) β := by
  have hn : 0 < 2^a := by positivity
  unfold L V
  rw [padicValRat.mul
    (div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) (Nat.cast_ne_zero.mpr hb.ne'))
    (W_ne_zero β), padicValRat.div (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))
    (Nat.cast_ne_zero.mpr hb.ne'), padicValRat.neg, padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.prime_pow, W_valuation, bitsum_complement_pos hb h]
  ring

variable {a : ℕ} {α : κ → ℕ} {B : ι → κ → ℕ} {m : ι → ℕ}

theorem U_ne_zero (a : ℕ) (hB : ∀ i, 0 < weight (B i)) (m : ι → ℕ) :
    U (2^a) B m ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun i _ =>
    div_ne_zero (pow_ne_zero _ (L_ne_zero (by positivity) (hB i))) (fact_ne _)

theorem weight_eq_sum_mul (hf : ∀ j, ∑ i, m i * B i j = α j) :
    weight α = ∑ i, m i * weight (B i) := by
  unfold weight
  simp only [← hf, mul_sum]
  exact sum_comm

theorem weight_m_pos (hα : 0 < weight α) (hf : ∀ j, ∑ i, m i * B i j = α j) :
    0 < weight m := by
  rw [weight_eq_sum_mul hf] at hα
  obtain ⟨i, hi, hm⟩ := exists_ne_zero_of_sum_ne_zero hα.ne'
  have hmi : m i ≠ 0 := fun h => hm (by rw [h, zero_mul])
  exact (Nat.pos_of_ne_zero hmi).trans_le (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hi)


/-- Coordinate carries pay at least all the multiplicity factorials. -/
theorem coordinate_estimate (hB : ∀ i, 0 < weight (B i))
    (hf : ∀ j, ∑ i, m i * B i j = α j) :
    digitWeight α ≤ ∑ i, ((m i:ℤ) * digitWeight (B i) - padicValNat 2 (m i).factorial) := by
  calc
    digitWeight α ≤ ∑ j, ∑ i, bitsum (m i * B i j) := by
      apply sum_le_sum
      intro j _
      rw [← hf j]
      exact bitsum_sum univ _
    _ = ∑ i, ∑ j, bitsum (m i * B i j) := sum_comm
    _ ≤ ∑ i, ((m i:ℤ) * digitWeight (B i) - padicValNat 2 (m i).factorial) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j, bitsum (m i) * bitsum (B i j) :=
          sum_le_sum fun j _ => bitsum_mul _ _
        _ = bitsum (m i) * digitWeight (B i) := by rw [← mul_sum]; rfl
        _ ≤ _ := by
          have hm := bitsum_fact (m i)
          have hn : 0 ≤ (m i:ℤ) - bitsum (m i) := by omega
          have hz := mul_nonneg hn (sub_nonneg.mpr (digitWeight_pos (hB i)))
          linarith

private theorem complement_estimate (h : weight α ≤ 2^a)
    (hf : ∀ j, ∑ i, m i * B i j = α j) :
    credit a (weight α) ≤ ∑ i, (m i:ℤ) * credit a (weight (B i)) := by
  rw [weight_eq_sum_mul hf] at h ⊢
  refine (credit_sum _ _ h).trans (sum_le_sum fun i _ => credit_mul ?_)
  exact (single_le_sum (f := fun k => m k * weight (B k))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

private theorem U_valuation_expansion (hB : ∀ i, 0 < weight (B i))
    (h : weight α ≤ 2^a) (hf : ∀ j, ∑ i, m i * B i j = α j) :
    padicValRat 2 (U (2^a) B m) =
      (∑ i, ((m i:ℤ) * digitWeight (B i) - padicValNat 2 (m i).factorial)) +
      (∑ i, (m i:ℤ) * credit a (weight (B i))) + weight m := by
  have hL : ∀ i, L (2^a) (B i) ≠ 0 :=
    fun i => L_ne_zero (by positivity) (hB i)
  unfold U
  rw [show weight m = ∑ i, m i from rfl, vprod _ _ (fun i => div_ne_zero (pow_ne_zero _ (hL i)) (fact_ne _)),
    Nat.cast_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [padicValRat.div (pow_ne_zero _ (hL i)) (fact_ne _), padicValRat.pow (hL i),
    padicValRat.of_nat]
  by_cases hm : m i = 0
  · simp [hm]
  have hk : weight (B i) ≤ 2^a := by
    rw [weight_eq_sum_mul hf] at h
    refine (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)).trans ?_
    exact (single_le_sum (f := fun k => m k * weight (B k))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h
  rw [L_valuation (hB i) hk]
  simp only [V, credit, if_neg (hB i).ne']
  ring

/-- For a nonempty family, every term lies at least q−1 bits above V. -/
theorem U_bound (hB : ∀ i, 0 < weight (B i)) (hα : 0 < weight α)
    (h : weight α ≤ 2^a) (hf : ∀ j, ∑ i, m i * B i j = α j) :
    V (2^a) α + weight m - 1 ≤ padicValRat 2 (U (2^a) B m) := by
  have h1 := coordinate_estimate hB hf
  have h2 := complement_estimate h hf
  rw [show credit a (weight α) = bitsum (2^a-weight α) - 2 from if_neg hα.ne'] at h2
  rw [U_valuation_expansion hB h hf]
  unfold V
  omega

/-- A nonnegative integral vector of mass one is supported at a single index. -/
theorem weight_one_exists (hq : weight m = 1) :
    ∃ i, m i = 1 ∧ ∀ j, j ≠ i → m j = 0 := by
  classical
  unfold weight at hq
  obtain ⟨i, hi, hmi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, m j ≠ 0 by omega)
  have he := add_sum_erase univ m hi
  have h0 : ∑ j ∈ univ.erase i, m j = 0 := by omega
  refine ⟨i, by omega, fun j hj => ?_⟩
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h0
    j (mem_erase.mpr ⟨hj, mem_univ j⟩)

theorem U_single (hf : ∀ j, ∑ i, m i * B i j = α j)
    (hq : weight m = 1) (N : ℕ) : U N B m = L N α := by
  obtain ⟨i, hi, hr⟩ := weight_one_exists hq
  have he : α = B i := by
    funext j
    rw [← hf j, sum_eq_single i (fun k _ hk => by simp [hr k hk])
      (fun h => (h (mem_univ i)).elim), hi, one_mul]
  unfold U
  rw [prod_eq_single i (fun k _ hk => by simp [hr k hk]) (fun h => (h (mem_univ i)).elim)]
  simp [hi, he]

theorem U_single_valuation (hα : 0 < weight α) (h : weight α ≤ 2^a)
    (hf : ∀ j, ∑ i, m i * B i j = α j) (hq : weight m = 1) :
    padicValRat 2 (U (2^a) B m) = V (2^a) α := by
  rw [U_single hf hq, L_valuation hα h]

/-- Lower valuation bounds include zero, for which Mathlib's bare
`padicValRat` convention would otherwise give a misleading value of 0. -/
noncomputable def BinaryBound (r : ℤ) (x : ℚ) : Prop := x = 0 ∨ r ≤ padicValRat 2 x

private theorem bound_add {r : ℤ} {x y : ℚ} (hx : BinaryBound r x) (hy : BinaryBound r y) :
    BinaryBound r (x+y) := by
  rcases hx with h|h
  · rwa [h, zero_add]
  rcases hy with k|k
  · rw [k, add_zero]
    exact Or.inr h
  by_cases hz : x+y = 0
  · exact Or.inl hz
  exact Or.inr ((le_min h k).trans (padicValRat.min_le_padicValRat_add hz))

private theorem bound_sum {δ : Type} {r : ℤ} (s : Finset δ) (f : δ → ℚ)
    (h : ∀ i ∈ s, BinaryBound r (f i)) : BinaryBound r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl sum_empty
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact bound_add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem dominant_add {x y : ℚ} (hx : x ≠ 0)
    (h : BinaryBound (padicValRat 2 x + 1) y) :
    x+y ≠ 0 ∧ padicValRat 2 (x+y) = padicValRat 2 x := by
  by_cases hy : y = 0
  · simp [hy, hx]
  have hlt : padicValRat 2 x < padicValRat 2 y := by
    have := h.resolve_left hy
    omega
  have hn : x+y ≠ 0 := by
    intro hz
    have e : x = -y := eq_neg_of_add_eq_zero_left hz
    rw [e, padicValRat.neg] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hn, padicValRat.add_eq_of_lt hn hx hy hlt⟩

theorem sum_valuation (S : Finset (ι → ℕ)) (hB : ∀ i, 0 < weight (B i))
    (hα : 0 < weight α) (h : weight α ≤ 2^a)
    (hf : ∀ m ∈ S, ∀ j, ∑ i, m i * B i j = α j)
    (h1 : ∃! m, m ∈ S ∧ weight m = 1) :
    (∑ m ∈ S, U (2^a) B m) ≠ 0 ∧
      padicValRat 2 (∑ m ∈ S, U (2^a) B m) = V (2^a) α := by
  classical
  obtain ⟨m, ⟨hm, hq⟩, hu⟩ := h1
  have he := U_single_valuation hα h (hf m hm) hq
  rw [← add_sum_erase S (U (2^a) B) hm, ← he]
  apply dominant_add (U_ne_zero a hB m)
  rw [he]
  apply bound_sum
  intro n hn
  obtain ⟨hne, hn'⟩ := mem_erase.mp hn
  have hb := U_bound hB hα h (hf n hn')
  have hp := weight_m_pos hα (hf n hn')
  have h2 : weight n ≠ 1 := fun heq => hne (hu n ⟨hn', heq⟩)
  exact Or.inr (by omega)

private theorem normalized_bound {x : ℚ} {r : ℤ} {p : ℕ} (hr : 0 ≤ r)
    (h : BinaryBound (r+p) x) : BinaryBound p (x / 2^r.toNat) := by
  rcases h with h|h
  · exact Or.inl (by simp [h])
  by_cases hx : x = 0
  · exact Or.inl (by simp [hx])
  have he : padicValRat 2 (2:ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by decide)
  right
  rw [padicValRat.div hx (by positivity), padicValRat.pow (by norm_num), he,
    mul_one, Int.toNat_of_nonneg hr]
  omega

theorem BinaryBound.odd_den {x : ℚ} {r : ℤ} (h : BinaryBound r x) (hr : 0 ≤ r) :
    Odd x.den := by
  rcases h with h|h
  · simp [h]
  rw [Nat.not_even_iff_odd.symm, even_iff_two_dvd]
  intro hd
  have hp := (dvd_iff_padicValNat_ne_zero x.den_nz).mp hd
  rw [padicValRat_def, padicValInt] at h
  have hn : 1 ≤ padicValNat 2 x.num.natAbs := by omega
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (dvd_of_one_le_padicValNat hn) hd x.reduced

theorem BinaryBound.dvd_num {x : ℚ} {p : ℕ} (h : BinaryBound p x) :
    (2:ℤ)^p ∣ x.num := by
  change ((↑(2:ℕ)):ℤ)^p ∣ x.num
  rw [padicValInt_dvd_iff]
  rcases h with h|h
  · simp [h]
  rw [padicValRat_def] at h
  exact Or.inr (by omega)

/-- Precision is stated directly on reduced rational numbers. The normalized
values have odd denominators and the normalized error is divisible by 2^p. -/
noncomputable def BinaryPrecision (V : ℤ) (p : ℕ) (x y : ℚ) : Prop :=
  let u := x / 2^V.toNat
  let v := y / 2^V.toNat
  Odd u.den ∧ Odd v.den ∧ Odd (u-v).den ∧ (2:ℤ)^p ∣ (u-v).num

theorem sum_precision (S : Finset (ι → ℕ)) (hB : ∀ i, 0 < weight (B i))
    (hα : 0 < weight α) (h : weight α ≤ 2^a)
    (hf : ∀ m ∈ S, ∀ j, ∑ i, m i * B i j = α j) (p : ℕ) :
    BinaryPrecision (V (2^a) α) p (∑ m ∈ S, U (2^a) B m)
      (∑ m ∈ S.filter (fun m => weight m ≤ p), U (2^a) B m) := by
  have hv := V_nonneg h
  have h0 : ∀ T : Finset (ι → ℕ), T ⊆ S →
      Odd ((∑ m ∈ T, U (2^a) B m) / 2^(V (2^a) α).toNat).den := by
    intro T ht
    apply BinaryBound.odd_den (r := (↑(0:ℕ):ℤ)) _ (by simp)
    apply normalized_bound hv
    apply bound_sum
    intro m hm
    have hp := weight_m_pos hα (hf m (ht hm))
    have hb := U_bound hB hα h (hf m (ht hm))
    exact Or.inr (by omega)
  have he : BinaryBound p ((∑ m ∈ S, U (2^a) B m) / 2^(V (2^a) α).toNat -
      (∑ m ∈ S.filter (fun m => weight m ≤ p), U (2^a) B m) / 2^(V (2^a) α).toNat) := by
    rw [← sub_div]
    have hd := sum_filter_add_sum_filter_not S (fun m => weight m ≤ p) (U (2^a) B)
    rw [← hd, add_sub_cancel_left]
    apply normalized_bound hv
    apply bound_sum
    intro m hm
    obtain ⟨hm', hmp⟩ := mem_filter.mp hm
    have hb := U_bound hB hα h (hf m hm')
    exact Or.inr (by omega)
  exact ⟨h0 S (by exact Subset.rfl), h0 _ (filter_subset _ _),
    he.odd_den (by positivity), he.dvd_num⟩


/-! Specialization to the actual families in the signed-sum formula. -/

theorem family_one_unique (hα : 0 < weight α) :
    ∃! m, m ∈ families α ∧ weight m = 1 := by
  classical
  let b : Blocks α := ⟨α, hα, le_rfl⟩
  let m : Blocks α → ℕ := fun i => if i = b then 1 else 0
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · apply mem_families.mpr
    intro j
    simp [m, b]
  · simp [weight, m]
  · rintro u ⟨hu, hq⟩
    have hf := mem_families.mp hu
    obtain ⟨i, hi, hr⟩ := weight_one_exists hq
    have he : i = b := by
      apply Subtype.ext
      change i.val = α
      funext j
      rw [← hf j, sum_eq_single i (fun k _ hk => by simp [hr k hk])
        (fun h => (h (mem_univ i)).elim), hi, one_mul]
    subst i
    funext k
    by_cases hkb : k = b
    · simp [m, hkb, hi]
    · simp [m, hkb, hr k hkb]

theorem families_empty_weight (hz : weight α = 0) : families α = {0} := by
  classical
  have hα : ∀ j, α j = 0 := fun j =>
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j (mem_univ j)
  ext m
  rw [mem_families, mem_singleton]
  constructor
  · intro hf
    have he := weight_eq_sum_mul (B := fun i : Blocks α => i.val) hf
    rw [hz] at he
    have h0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he.symm
    funext i
    exact (mul_eq_zero.mp (h0 i (mem_univ i))).resolve_right i.property.1.ne'
  · rintro rfl j
    simp [hα j]

theorem V_empty_weight (hz : weight α = 0) : V (2^a) α = 0 := by
  have hα : ∀ j, α j = 0 := fun j =>
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j (mem_univ j)
  unfold V
  rw [hz]
  simp [digitWeight, hα]

@[simp] theorem U_zero (N : ℕ) (B : ι → κ → ℕ) : U N B 0 = 1 := by
  simp [U]

theorem families_valuation (h : weight α ≤ 2^a) :
    (∑ m ∈ families α, U (2^a) Subtype.val m) ≠ 0 ∧
      padicValRat 2 (∑ m ∈ families α, U (2^a) Subtype.val m) = V (2^a) α := by
  by_cases hα : weight α = 0
  · rw [families_empty_weight hα, V_empty_weight hα]
    simp
  have hp := Nat.pos_of_ne_zero hα
  exact sum_valuation (families α) (fun i => i.property.1) hp h
    (fun _ hm => mem_families.mp hm) (family_one_unique hp)

theorem families_precision (h : weight α ≤ 2^a) (p : ℕ) :
    BinaryPrecision (V (2^a) α) p (∑ m ∈ families α, U (2^a) Subtype.val m)
      (∑ m ∈ (families α).filter (fun m => weight m ≤ p), U (2^a) Subtype.val m) := by
  by_cases hα : weight α = 0
  · rw [families_empty_weight hα, V_empty_weight hα]
    rw [filter_true_of_mem (by intro m hm; rw [mem_singleton] at hm; simp [hm, weight])]
    simp [BinaryPrecision]
  have hp := Nat.pos_of_ne_zero hα
  exact sum_precision (families α) (fun i => i.property.1) hp h
    (fun _ hm => mem_families.mp hm) p

theorem family_term_bound (hα : 0 < weight α) (h : weight α ≤ 2^a)
    {m : Blocks α → ℕ} (hm : m ∈ families α) :
    U (2^a) Subtype.val m ≠ 0 ∧
    V (2^a) α + weight m - 1 ≤ padicValRat 2 (U (2^a) Subtype.val m) ∧
    (weight m = 1 → padicValRat 2 (U (2^a) Subtype.val m) = V (2^a) α) := by
  have hf := mem_families.mp hm
  exact ⟨U_ne_zero a (fun i => i.property.1) m, U_bound (fun i => i.property.1) hα h hf,
    U_single_valuation hα h hf⟩

theorem family_term_odd_den (h : weight α ≤ 2^a)
    {m : Blocks α → ℕ} (hm : m ∈ families α) :
    Odd (U (2^a) Subtype.val m / 2^(V (2^a) α).toNat).den := by
  by_cases hα : weight α = 0
  · rw [families_empty_weight hα, mem_singleton] at hm
    rw [hm, V_empty_weight hα]
    simp
  have hp := Nat.pos_of_ne_zero hα
  have hb := (family_term_bound hp h hm).2.1
  have hq := weight_m_pos (B := Subtype.val) hp (mem_families.mp hm)
  apply BinaryBound.odd_den (r := (↑(0:ℕ):ℤ)) _ (by simp)
  apply normalized_bound (V_nonneg h)
  exact Or.inr (by omega)

end Signed
