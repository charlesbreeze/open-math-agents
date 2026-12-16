import OMAReductions.R_oeis_a259678_R1

/-!
Agent: codex
Model: gpt-6.2-astra
-/

namespace OMA.A259678Proof

open OMA.S_oeis_a259678

private def part (n : ℕ) (k : Fin n) : Nat.Partition n where
  parts := (k.val + 1) ::ₘ Multiset.replicate (n - (k.val + 1)) 1
  parts_pos := by
    intro i hi
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hi
    rcases hi with rfl | ⟨_, rfl⟩ <;> omega
  parts_sum := by
    simp [Multiset.sum_replicate]

private theorem part_inj (n : ℕ) : Function.Injective (part n) := by
  intro i j hij
  have hp : (part n i).parts = (part n j).parts := congrArg Nat.Partition.parts hij
  have hi : i.val + 1 ∈ (part n j).parts := by
    rw [← hp]
    simp [part]
  have hj : j.val + 1 ∈ (part n i).parts := by
    rw [hp]
    simp [part]
  simp only [part, Multiset.mem_cons, Multiset.mem_replicate] at hi hj
  apply Fin.ext
  omega

private theorem count_bound (n : ℕ) : n ≤ partitionCount n := by
  simpa [partitionCount] using Fintype.card_le_of_injective (part n) (part_inj n)

end OMA.A259678Proof

open OMA.S_oeis_a259678 OMA.A259678Proof

theorem OMA.solution : OMA.R_oeis_a259678_R1.H2 := by
  intro v
  apply ((Set.finite_Iic v).prod (Set.finite_Iic v)).subset
  rintro ⟨m, n⟩ h
  change partitionCount m ^ 2 + partitionCount n ^ 2 = v at h
  have hm := OMA.A259678Proof.count_bound m
  have hn := OMA.A259678Proof.count_bound n
  constructor <;> simp only [Set.mem_Iic] <;> nlinarith
