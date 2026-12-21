import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R2_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open Finset

theorem OMA.solution : OMA.R_Erdos241_erdos_241_variants_generalization_R2_H1_R1.H1 := by
  classical
  intro r N M h
  unfold Erdos241.f
  apply Finset.sup_mono
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
  exact ⟨hs.1.trans (Finset.Icc_subset_Icc_right h), hs.2⟩
