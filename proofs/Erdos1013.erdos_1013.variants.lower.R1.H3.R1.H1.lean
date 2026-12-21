import OMAReductions.R_Erdos1013_erdos_1013_variants_lower_R1_H3_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_variants_lower_R1_H3_R1.H1 := by
  intro k hk hex
  obtain ⟨n, G, hG, hc⟩ := hex
  have hm : ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = k :=
    Nat.sInf_mem (show {n : ℕ | ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ G.chromaticNumber = k}.Nonempty from ⟨n, G, hG, hc⟩)
  obtain ⟨G', _, hc'⟩ := hm
  have hh : (k : ℕ∞) ≤ (Erdos1013.h3 k : ℕ∞) := by
    simpa [hc'] using (G'.chromaticNumber_le_card)
  exact_mod_cast hh
