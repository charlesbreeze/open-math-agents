import OMAReductions.R_Buchi_buchi_problem_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R1_H1_R1.H2 := by
  intro h
  exact ⟨2, le_rfl, h⟩
