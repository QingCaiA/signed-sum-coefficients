import Signed.Double
import Signed.Specialize
import Signed.MainFour
import Signed.Compress

/-!
# The five-variable convolution

The two distinguished coordinates are the first and second, in that order.
The final three coordinates index the finite convolution.
-/

noncomputable section
namespace Signed
open MvPolynomial
open Finset hiding cons
open Finsupp (cons tail)

abbrev Triple := Fin 3 →₀ ℕ

/-- Four-variable coefficient, with the first exponent supplied separately. -/
noncomputable def Dm (m r : ℕ) (μ : Triple) : ℚ := coeff (2 • cons r μ) ((Q 3)^m)

/-- The binomial coefficient is zero when the lower index exceeds the upper one. -/
noncomputable def K (v r t : ℕ) : ℚ :=
  ∑ j ∈ range (2*v+1), (-1:ℚ)^j * ↑((2*t).choose j) * ↑((2*r).choose (2*v-j))

private noncomputable def box (m : ℕ) : Finset Triple :=
  (Finsupp.finite_of_degree_le (σ:=Fin 3) (4*m)).toFinset

private lemma box_mem (μ : Triple) (m : ℕ) : μ ∈ box m ↔ μ.degree ≤ 4*m := by
  simp [box]

private noncomputable def quart (m : ℕ) : Poly 4 := (H^2 - 64*P)^m

private lemma Q3_expand (m : ℕ) : (Q 3)^m = expand 2 (quart m) := by
  rw [Q_four, quart, map_pow]

private lemma quart_coeff (m r : ℕ) (μ : Triple) :
    coeff (cons r μ) (quart m) = Dm m r μ := by
  rw [Dm, Q3_expand, coeff_expand_two]

private lemma quart_degree (m : ℕ) (d : Fin 4 →₀ ℕ) (h : coeff d (quart m) ≠ 0) :
    d.degree = 4*m := by
  by_contra hn
  apply h
  rw [← coeff_expand_two, ← Q3_expand]
  apply ((Q_homogeneous 3).pow m).coeff_eq_zero
  rw [two_smul, Finsupp.degree_add]
  omega

private lemma quart_sum (m : ℕ) :
    quart m = ∑ μ ∈ box m, monomial (cons (4*m-μ.degree) μ) (Dm m (4*m-μ.degree) μ) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_sum, sum_eq_single (tail d)]
  · rw [coeff_monomial, ← quart_coeff]
    split
    · rename_i he
      rw [he]
    · rename_i hne
      by_contra hh
      have hd := quart_degree m d hh
      have hc := degree_cons (d 0) (tail d)
      rw [Finsupp.cons_tail, hd] at hc
      exact hne (by rw [show 4*m-(tail d).degree=d 0 by omega, Finsupp.cons_tail])
  · intro μ _ hn
    rw [coeff_monomial, if_neg]
    intro he
    exact hn (by rw [← he, Finsupp.tail_cons])
  · intro hn
    rw [coeff_monomial, ← quart_coeff]
    split
    · by_contra hh
      have hd := quart_degree _ _ hh
      rw [degree_cons] at hd
      exact hn ((box_mem _ _).mpr (by omega))
    · rfl

private lemma four_sum (m : ℕ) :
    (Q 3)^m = ∑ μ ∈ box m, monomial (2 • cons (4*m-μ.degree) μ) (Dm m (4*m-μ.degree) μ) := by
  rw [Q3_expand, quart_sum, map_sum]
  simp only [expand_two_monomial]

/-- Substitute the sum or difference of the first two variables for the first variable. -/
noncomputable def sub4 (e : ℚ) : Poly 4 →ₐ[ℚ] Poly 5 :=
  bind₁ (Fin.cons (X 0 + C e * X 1) (fun i : Fin 3 => X i.succ.succ) :
    Fin 4 → Poly 5)

/-- Split the signs according to the second coordinate. -/
theorem Q_five_split (m : ℕ) :
    (Q 4)^m = sub4 1 ((Q 3)^m) * sub4 (-1) ((Q 3)^m) := by
  rw [map_pow, map_pow, ← mul_pow]
  congr 1
  unfold Q
  rw [signs_succ]
  simp [signs, sub4, map_prod, map_sum, apply_ite, sub_eq_add_neg]

private lemma twice_cons {n : ℕ} (r : ℕ) (μ : Fin n →₀ ℕ) :
    2 • cons r μ = cons (2*r) (2 • μ) := by
  ext i
  cases i using Fin.cases <;> simp [two_smul, two_mul]

private lemma add_cons {n : ℕ} (r s : ℕ) (μ ν : Fin n →₀ ℕ) :
    cons r μ + cons s ν = cons (r+s) (μ+ν) := by
  ext i
  cases i using Fin.cases <;> simp

private lemma eq_cons {n : ℕ} (r s : ℕ) (μ ν : Fin n →₀ ℕ) :
    cons r μ = cons s ν ↔ r = s ∧ μ = ν := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h 0, by simpa using congrArg tail h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private noncomputable def binmon (e a : ℚ) (r : ℕ) (μ : Triple) (j : ℕ) : Poly 5 :=
  monomial (cons (2*r-j) (cons j (2 • μ))) (a * e^j * ↑((2*r).choose j))

private lemma sub4_mono (e a : ℚ) (r : ℕ) (μ : Triple) :
    sub4 e (monomial (2 • cons r μ) a) =
      ∑ j ∈ range (2*r+1), binmon e a r μ j := by
  rw [twice_cons, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ, sub4, map_mul, map_mul, bind₁_C_right, map_pow,
    bind₁_X_right, Fin.cons_zero, Finsupp.cons_zero, add_comm (X 0 : Poly 5), add_pow]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [binmon, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_prod, map_pow, map_mul, map_natCast, bind₁_X_right,
    Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ, mul_pow, Fin.prod_univ_succ]
  ring!

private lemma pair_mono (u v r t i j : ℕ) (α μ ν : Triple) (a b : ℚ)
    (hi : i ≤ 2*r) (hj : j ≤ 2*t) (hs : μ+ν=α → r+t=u+v) :
    coeff (2 • cons u (cons v α)) (binmon 1 a r μ i * binmon (-1) b t ν j) =
    if μ+ν=α ∧ i+j=2*v then
      a*b*((-1:ℚ)^j * ↑((2*t).choose j) * ↑((2*r).choose i)) else 0 := by
  have hiff : (2*r-i + (2*t-j) = 2*u ∧ i+j=2*v ∧ μ+ν=α) ↔ μ+ν=α ∧ i+j=2*v := by
    constructor
    · exact fun h => ⟨h.2.2,h.2.1⟩
    · rintro ⟨hm, hv⟩
      have := hs hm
      exact ⟨by omega, hv, hm⟩
  simp only [binmon, monomial_mul, add_cons, ← smul_add, twice_cons,
    coeff_monomial, eq_cons, double_exp_inj, hiff]
  split <;> ring

private lemma choose_sum (n j k : ℕ) (a d : ℚ) :
    (∑ i ∈ range (n+1), if i+j=k then a*(d*↑(n.choose i)) else 0) =
    if j ≤ k then a*(d*↑(n.choose (k-j))) else 0 := by
  by_cases h : j ≤ k
  · rw [if_pos h, sum_eq_single (k-j)]
    · rw [if_pos (by omega)]
    · intro i _ hn
      exact if_neg (by omega)
    · intro hn
      rw [mem_range] at hn
      simp [Nat.choose_eq_zero_of_lt (show n < k-j by omega)]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i _
    exact if_neg (by omega)

private lemma kernel_sum (v r t : ℕ) (a b : ℚ) :
    (∑ j ∈ range (2*t+1), ∑ i ∈ range (2*r+1),
      if i+j=2*v then a*b*((-1:ℚ)^j * ↑((2*t).choose j) * ↑((2*r).choose i)) else 0) =
      a*b*K v r t := by
  simp_rw [choose_sum]
  rw [← sum_filter, K, Finset.mul_sum]
  apply sum_subset
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    exact mem_range.mpr (by omega)
  · intro j hj hn
    simp only [mem_filter, mem_range] at hj hn
    simp [Nat.choose_eq_zero_of_lt (show 2*t < j by omega)]

private lemma pair_coeff (u v r t : ℕ) (α μ ν : Triple) (a b : ℚ)
    (hs : μ+ν=α → r+t=u+v) :
    coeff (2 • cons u (cons v α))
      (sub4 1 (monomial (2 • cons r μ) a) * sub4 (-1) (monomial (2 • cons t ν) b)) =
    if μ+ν=α then a*b*K v r t else 0 := by
  rw [sub4_mono, sub4_mono, Finset.mul_sum, coeff_sum]
  simp_rw [Finset.sum_mul, coeff_sum]
  by_cases he : μ+ν=α
  · rw [if_pos he, ← kernel_sum]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [pair_mono _ _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) hs]
    simp only [he, true_and]
  · rw [if_neg he]
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro i hi
    rw [pair_mono _ _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) hs]
    simp [he]

/-- Splits of the last three exponents for which both remaining exponents are nonnegative. -/
noncomputable def validSplits (m : ℕ) (α : Triple) : Finset (Triple × Triple) :=
  (Finset.antidiagonal α).filter fun p => p.1.degree ≤ 4*m ∧ p.2.degree ≤ 4*m

private lemma validSplits_eq (m : ℕ) (α : Triple) :
    validSplits m α = ((box m) ×ˢ (box m)).filter (fun p => p.1+p.2=α) := by
  ext p
  simp [validSplits, box_mem, and_comm]

/-- Coefficient of a power of the five-variable signed product, as a convolution
of two four-variable coefficients with the alternating binomial kernel. -/
theorem coeff_Q_five (m u v : ℕ) (α : Triple) (hs : u+v+α.degree = 8*m) :
    coeff (2 • cons u (cons v α)) ((Q 4)^m) =
      ∑ p ∈ validSplits m α, Dm m (4*m-p.1.degree) p.1 *
        Dm m (4*m-p.2.degree) p.2 * K v (4*m-p.1.degree) (4*m-p.2.degree) := by
  rw [Q_five_split, four_sum, map_sum, map_sum, Finset.sum_mul, coeff_sum,
    validSplits_eq, Finset.sum_filter, Finset.sum_product]
  apply sum_congr rfl
  intro μ hμ
  rw [Finset.mul_sum, coeff_sum]
  apply sum_congr rfl
  intro ν hν
  apply pair_coeff
  intro he
  rw [box_mem] at hμ hν
  rw [← he, Finsupp.degree_add] at hs
  omega

/-- The four-variable value evaluated without polynomial coefficient extraction. -/
noncomputable def fourValue (m : ℕ) (μ : Triple) : ℚ :=
  let d := cons (4*m-μ.degree) μ
  Ct (2*m) d * ∑ j ∈ range (m+1), hypTerm m d j

theorem Dm_eq_fourValue (m : ℕ) (μ : Triple) (hμ : μ.degree ≤ 4*m) :
    Dm m (4*m-μ.degree) μ = fourValue m μ := by
  let d := cons (4*m-μ.degree) μ
  have hd : (∑ i, d i) = 4*m := by
    change weight d = _
    rw [← deg_wt, degree_cons, Nat.sub_add_cancel hμ]
  exact coeff_Q_four m d hd

/-- A finite binomial and hypergeometric expression, with the first pair singled out. -/
noncomputable def fiveValue (m : ℕ) (w : Fin 5 → ℕ) : ℚ :=
  ∑ p ∈ validSplits m (tail (tail (idx w))),
    fourValue m p.1 * fourValue m p.2 * K (w 1) (4*m-p.1.degree) (4*m-p.2.degree)

theorem coeff_Q_five_value (m : ℕ) (w : Fin 5 → ℕ) (hw : ∑ i, w i = 8*m) :
    coeff (2 • idx w) ((Q 4)^m) = fiveValue m w := by
  let α := tail (tail (idx w))
  have e : cons (w 0) (cons (w 1) α) = idx w := by
    change cons ((idx w) 0) (cons ((tail (idx w)) 0) (tail (tail (idx w)))) = _
    rw [Finsupp.cons_tail, Finsupp.cons_tail]
  have hs : w 0 + w 1 + α.degree = 8*m := by
    have hh := congrArg Finsupp.degree e
    rw [degree_cons, degree_cons, deg_wt (idx w)] at hh
    change w 0 + (w 1 + α.degree) = ∑ i, w i at hh
    rw [add_assoc, hh, hw]
  rw [← e, coeff_Q_five _ _ _ _ hs]
  unfold fiveValue
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,h,h'⟩ := mem_filter.mp hp
  rw [Dm_eq_fourValue _ _ h, Dm_eq_fourValue _ _ h']

/-- Every reordering gives the same five-variable coefficient. -/
theorem fiveValue_perm (m : ℕ) (w : Fin 5 → ℕ) (hw : ∑ i, w i = 8*m)
    (e : Equiv.Perm (Fin 5)) : fiveValue m (w ∘ e) = coeff (2 • idx w) ((Q 4)^m) := by
  have hs : ∑ i, (w ∘ e) i = 8*m := (Equiv.sum_comp e w).trans hw
  rw [← coeff_Q_five_value m (w ∘ e) hs, ← coeff_perm (n:=2) m e (2 • idx w)]
  congr 1
  ext i
  simp [two_smul]

/-- Exactly one ordered representative for each unordered pair. -/
noncomputable def tenPairs : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2

theorem tenPairs_card : tenPairs.card = 10 := by decide

noncomputable def pairOrder (p : Fin 5 × Fin 5) : Equiv.Perm (Fin 5) :=
  (Equiv.swap 1 p.2).trans (Equiv.swap 0 p.1)

theorem pairOrder_first (p : Fin 5 × Fin 5) (hp : p ∈ tenPairs) :
    pairOrder p 0 = p.1 ∧ pairOrder p 1 = p.2 := by
  have h := (mem_filter.mp hp).2
  have hb : p.2 ≠ 0 := by omega
  simp only [pairOrder, Equiv.trans_apply, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5) ≠ 1) (Ne.symm hb),
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb (Ne.symm h.ne)]
  exact ⟨rfl,rfl⟩

noncomputable def fiveAverage (m : ℕ) (w : Fin 5 → ℕ) : ℚ :=
  (∑ p ∈ tenPairs, fiveValue m (w ∘ pairOrder p)) / 10

/-- The average over all ten pairs is the requested coefficient. -/
theorem coeff_Q_five_average (m : ℕ) (w : Fin 5 → ℕ) (hw : ∑ i, w i = 8*m) :
    coeff (2 • idx w) ((Q 4)^m) = fiveAverage m w := by
  unfold fiveAverage
  simp_rw [fiveValue_perm m w hw]
  rw [sum_const, tenPairs_card, nsmul_eq_mul]
  push_cast
  ring

theorem fiveAverage_perm (m : ℕ) (w : Fin 5 → ℕ) (hw : ∑ i, w i = 8*m)
    (e : Equiv.Perm (Fin 5)) : fiveAverage m (w ∘ e) = fiveAverage m w := by
  have hs : ∑ i, (w ∘ e) i = 8*m := (Equiv.sum_comp e w).trans hw
  rw [← coeff_Q_five_average _ _ hs, coeff_Q_five_value _ _ hs,
    fiveValue_perm _ _ hw, coeff_Q_five_average _ _ hw]

/-- Adding k variables with zero exponent multiplies the power by 2^k. -/
theorem coeff_Q_five_pad (k m : ℕ) (w : Fin 5 → ℕ) (hw : ∑ i, w i = 8*(2^k*m)) :
    coeff (pad (r:=3) (2 • idx w) k) ((Q (3+k+1))^m) = fiveAverage (2^k*m) w := by
  rw [drop_many, coeff_Q_five_average _ _ hw]

noncomputable def pmKernel (r t : ℕ) : Poly 5 :=
  (X 0 + X 1)^(2*r) * (X 0 - X 1)^(2*t)

private lemma sub4_power (e : ℚ) (r : ℕ) :
    sub4 e (monomial (2 • cons r (0 : Triple)) 1) = (X 0 + C e * X 1)^(2*r) := by
  have hz : 2 • cons r (0 : Triple) = Finsupp.single 0 (2*r) := by
    rw [twice_cons, smul_zero]
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [Finsupp.single_apply, Ne.symm (Fin.succ_ne_zero i)]
  rw [hz, ← X_pow_eq_monomial, map_pow, sub4, bind₁_X_right, Fin.cons_zero]

/-- The kernel itself is the requested coefficient of the two binomial powers. -/
theorem K_coeff (u v r t : ℕ) (hs : r+t=u+v) :
    coeff (2 • cons u (cons v (0 : Triple))) (pmKernel r t) = K v r t := by
  have h := pair_coeff u v r t 0 0 0 1 1 (fun _ => hs)
  rw [sub4_power, sub4_power] at h
  simpa [pmKernel, sub_eq_add_neg] using h

private lemma pmKernel_perm (r t : ℕ) :
    rename (Equiv.swap (0 : Fin 5) 1) (pmKernel r t) = pmKernel r t := by
  simp only [pmKernel, map_mul, map_pow, map_add, map_sub, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [add_comm, ← neg_sub (X 0 : Poly 5) (X 1),
    pow_mul (-(X 0 - X 1) : Poly 5) 2 t, neg_sq, ← pow_mul]

/-- Exchanging the two coordinates leaves the binomial kernel invariant. -/
theorem K_swap (u v r t : ℕ) (hs : r+t=u+v) : K u r t = K v r t := by
  let e := Equiv.swap (0 : Fin 5) 1
  let d := 2 • cons u (cons v (0 : Triple))
  have he : Finsupp.mapDomain e d = 2 • cons v (cons u (0 : Triple)) := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Finsupp.mapDomain_apply e.injective]
    fin_cases j <;> simp +decide [e, d, two_smul, Equiv.swap_apply_def,
      Finsupp.cons, Fin.cons] <;> rfl
  have h := coeff_rename_mapDomain e e.injective (pmKernel r t) d
  rw [he, pmKernel_perm, K_coeff _ _ _ _ (by omega)] at h
  exact h.trans (K_coeff _ _ _ _ hs)

/-- The signed product with at most five positive exponents, in any positions.
The permutation records precisely how the five retained exponents were chosen. -/
theorem coeff_Q_support_five (k : ℕ) (μ : Fin (3+k+2) → ℕ)
    (hs : (idx μ).support.card ≤ 5) (hw : ∑ i, μ i = 2^(3+k)) :
    ∃ (ν : Fin 5 → ℕ) (e : Equiv.Perm (Fin (3+k+2))),
      idx (fun i => μ (e i)) = pad (r:=3) (idx ν) k ∧
      (∑ i, ν i) = 8*2^k ∧ (idx ν).support.card = (idx μ).support.card ∧
      coeff (2 • idx μ) (Q (3+k+1)) = fiveAverage (2^k) ν := by
  obtain ⟨ν,e,he,ht,hsize,hc⟩ := compress_power (r:=3) (k:=k) (by decide) 1 μ hs
  have hn : ∑ i, ν i = 8*2^k := by rw [ht, hw, pow_add]; rfl
  refine ⟨ν,e,he,hn,hsize,?_⟩
  rw [pow_one, mul_one] at hc
  exact hc.trans (coeff_Q_five_average _ _ hn)

end Signed
