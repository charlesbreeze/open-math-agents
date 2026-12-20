import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem too_small (n : ℕ) (L : Finset (Finset (Fin n)))
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hk : (L.filter (fun a => 3 ≤ a.card)).card = 4) (hn : n ≤ 5) : False := by
  classical
  let U := L.filter (fun a => 3 ≤ a.card)
  have hu : U.card = 4 := hk
  have hd : (↑U : Set (Finset (Fin n))).PairwiseDisjoint
      (fun a : Finset (Fin n) => a.powersetCard 2) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hpa := Finset.mem_powersetCard.mp hp
    have hpb := Finset.mem_powersetCard.mp hq
    have hle := Finset.card_le_card (Finset.subset_inter hpa.1 hpb.1)
    have hh := hl a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    omega
  let V := U.biUnion (fun a : Finset (Fin n) => a.powersetCard 2)
  have hmin : 12 ≤ V.card := by
    dsimp [V]
    rw [Finset.card_biUnion hd]
    calc
      12 = ∑ a ∈ U, 3 := by simp [hu]
      _ ≤ ∑ a ∈ U, (a.powersetCard 2).card := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose 2 (Finset.mem_filter.mp ha).2
  have hsub : V ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hpa).2⟩
  have hmax : V.card ≤ 10 := calc
    V.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := Finset.card_le_card hsub
    _ = n.choose 2 := by simp
    _ ≤ (5 : ℕ).choose 2 := Nat.choose_le_choose 2 hn
    _ = 10 := by decide
  omega


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro n L b hs hl hcov hk hb hb3 hmax hdef hn hd hc
  have hn5 : n ≤ 5 := by
    simp at hc
    omega
  exact (too_small n L hl hk hn5).elim
