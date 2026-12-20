import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H2_R3_H4_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! The automorphism checks for the first type are finite. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H2_R3_H4_R1.H3 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H2_R3_H4_R1.H3
  repeat' apply And.intro
  all_goals decide +kernel

