import Signed.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite set of admissible multiplicity families. -/
namespace Signed
open Finset

variable {κ : Type} [Fintype κ]

abbrev Blocks (α : κ → ℕ) := {β : κ → ℕ // 0 < weight β ∧ β ≤ α}

noncomputable instance blocksFintype (α : κ → ℕ) : Fintype (Blocks α) := by
  classical
  let s := (Fintype.piFinset fun j => Finset.range (α j + 1)).filter
    (fun β => 0 < weight β)
  refine Fintype.subtype s ?_
  intro β
  simp only [s, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  exact and_comm

noncomputable def families (α : κ → ℕ) : Finset (Blocks α → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Blocks α => Finset.range (weight α + 1)).filter
    (fun m => ∀ j, ∑ i, m i * i.val j = α j)

theorem mem_families {α : κ → ℕ} {m : Blocks α → ℕ} :
    m ∈ families α ↔ ∀ j, ∑ i, m i * i.val j = α j := by
  classical
  simp only [families, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  have ht : weight α = ∑ k, m k * weight k.val := by
    unfold weight
    simp only [← h, mul_sum]
    exact sum_comm
  rw [ht]
  have hm : m i ≤ m i * weight i.val := Nat.le_mul_of_pos_right _ i.property.1
  exact hm.trans (single_le_sum (f := fun k => m k * weight k.val)
    (fun _ _ => Nat.zero_le _) (mem_univ i))

end Signed
