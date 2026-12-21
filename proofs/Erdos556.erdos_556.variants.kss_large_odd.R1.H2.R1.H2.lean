import OMAReductions.R_Erdos556_erdos_556_variants_kss_large_odd_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1_H2_R1.H2 := by
  intro h
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn hodd
  exact h n hn hodd
