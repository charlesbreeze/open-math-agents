import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem outside_color {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hl : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hn : n - b.card ≤ 3) :
    ∃ cU : ↑((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
  classical
  let U : Finset (Fin n) := Finset.univ \ b
  let S := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  have hU : U.card ≤ 3 := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b)]
    simpa using hn
  have hchoose (A : S) : ∃ p : Finset (Fin n), p ⊆ A.val ∩ U ∧ p.card = 2 :=
    Finset.exists_subset_card_eq (Finset.mem_filter.mp A.property).2
  choose p hp hp2 using hchoose
  have hpU (A : S) : p A ∈ U.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨(hp A).trans Finset.inter_subset_right, hp2 A⟩
  let f (A : S) : ↥(U.powersetCard 2) := ⟨p A, hpU A⟩
  have hf : Function.Injective f := by
    intro A B h
    by_contra hab
    have hv : A.val ≠ B.val := fun h' => hab (Subtype.ext h')
    have hL (X : S) : X.val ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp X.property).1).2
    have h1 := hl _ (hL A) _ (hL B) hv
    have heq : p A = p B := congrArg Subtype.val h
    have hsub : p A ⊆ A.val ∩ B.val := by
      intro x hx
      have hxB : x ∈ p B := heq ▸ hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hp A hx)).1,
        (Finset.mem_inter.mp (hp B hxB)).1⟩
    have h2 := Finset.card_le_card hsub
    rw [hp2 A] at h2
    omega
  have hS : S.card ≤ 3 := calc
    S.card = Fintype.card S := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ↥(U.powersetCard 2) := Fintype.card_le_of_injective f hf
    _ = U.card.choose 2 := (Fintype.card_coe _).trans (Finset.card_powersetCard _ _)
    _ ≤ 3 := (Nat.choose_le_choose 2 hU).trans (by decide)
  let c (A : S) : Fin 3 := Fin.castLE hS (S.equivFin A)
  refine ⟨c, ?_⟩
  intro A B hab _ heq
  exact hab (S.equivFin.injective (Fin.castLE_injective hS heq))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro n L b hs hl hcov hk hb hb3 hmax hdef hn hd hc
  have hsmall : n - b.card ≤ 3 := by simp at hc; omega
  have hroom : 3 + 1 ≤ b.card := by simp at hc; omega
  refine E19NearBlock.color_of_small_outside (k := 3) L b hb hs hl hcov
    ∅ (by simp) (by simp) (by simp) ?_ hroom
  rw [Finset.sdiff_empty]
  exact outside_color L b hl hsmall
