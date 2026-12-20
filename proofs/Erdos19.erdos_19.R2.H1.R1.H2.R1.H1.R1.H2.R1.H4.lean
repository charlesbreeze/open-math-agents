import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem outside_two (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hl : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hk : (L.filter (fun a => 3 ≤ a.card)).card = 4)
    (hb : b ∈ L) (hb3 : 3 ≤ b.card) (hn : n - b.card ≤ 2) : False := by
  classical
  let U := (L.filter (fun a => 3 ≤ a.card)).erase b
  let V : Finset (Fin n) := Finset.univ \ b
  have hv : V.card ≤ 2 := by
    dsimp [V]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b)]
    simpa using hn
  have hu : U.card = 3 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb,hb3⟩), hk]
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
  have ha' := Finset.mem_erase.mp ha
  have hc' := Finset.mem_erase.mp hc
  have ha'' := Finset.mem_filter.mp ha'.2
  have hc'' := Finset.mem_filter.mp hc'.2
  have eqV (x : Finset (Fin n)) (hx : x ∈ L) (hx3 : 3 ≤ x.card)
      (hxb : x ≠ b) : x \ b = V := by
    have h1 := hl x hx b hb hxb
    have h2 := Finset.card_sdiff_add_card_inter x b
    have h3 : 2 ≤ (x \ b).card := by omega
    have hs : x \ b ⊆ V := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).2⟩
    exact Finset.eq_of_subset_of_card_le hs (by omega)
  have heq : a \ b = c \ b := (eqV a ha''.1 ha''.2 ha'.1).trans (eqV c hc''.1 hc''.2 hc'.1).symm
  have hs : a \ b ⊆ a ∩ c := by
    intro y hy
    have hyc : y ∈ c \ b := heq ▸ hy
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hyc).1⟩
  have h1 := hl a ha''.1 c hc''.1 hac
  have h2 := Finset.card_le_card hs
  have h3 := hl a ha''.1 b hb ha'.1
  have h4 := Finset.card_sdiff_add_card_inter a b
  omega

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro n L b hs hl hcov hk hb hb3 hmax hdef hn hd hc
  have hsmall : n - b.card ≤ 2 := by simp at hc; omega
  exact (outside_two n L b hl hk hb hb3 hsmall).elim
