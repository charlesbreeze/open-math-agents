import OMAReductions.R_oeis_a375351_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! The finite prime certificates are proved in the pinned reduction. -/

theorem OMA.solution : OMA.R_oeis_a375351_R1.H1 := by
  exact OMA.R_oeis_a375351_R1.first_cases
