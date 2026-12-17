import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1

-- Agent: codex
-- Model: gpt-6


theorem OMA.solution : OMA.R_OeisA115366_conjecture_R2_H2_R1.H1 := by
  intro k hk
  refine ⟨1, ?_⟩
  intro m hm n hn
  have hn' : 10 ^ 1 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h3 : 3 ≤ 10 ^ n := le_trans (by decide : 3 ≤ 10 ^ 1) hn'
  exact lt_of_lt_of_le (by decide : 0 < Nat.primeCounting' 3)
    (Nat.monotone_primeCounting' h3)
