import OMAReductions.R_mo_382335_R1_H1_R1

open OMA.S_mo_382335

-- Step mo-382335.R1.H1.R1.H3: K4 identity
-- Credit: @charlesbreeze

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_382335_R1_H1_R1.H3 := by
  intro x0 x1 x2 x3
  have hE : completeEdges 4 =
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide
  have hR : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hE]
  simp (maxSteps := 5000000) [spinorIG, spinorIGHom, omegaProd, omegaForm, fullTensorHom,
    vertexTensorHom, neighbors, perms, insertEverywhere, allEdgeAssignments,
    spinorHom, vec4, hR]
  ring
