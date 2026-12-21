import OMAReductions.R_Erdos120_erdos_120_R3_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open MeasureTheory Set

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3_H1_R1.H1 := by
  intro U hU _
  exact measurableSet_Icc.diff (MeasurableSet.iUnion fun n => (hU n).measurableSet)
