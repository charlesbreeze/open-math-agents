import OMAReductions.R_mo_382335_R1_H1_R1

open OMA.S_mo_382335

-- Step mo-382335.R1.H1.R1.H4: K2,2 identity
-- Credit: @charlesbreeze

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_mo_382335_R1_H1_R1.H4 := by
  intro x0 x1 x2 x3
  have hR : List.range 4 = [0, 1, 2, 3] := by decide
  simp [spinorIG, spinorIGHom, omegaProd, omegaForm, fullTensorHom,
    vertexTensorHom, neighbors, perms, insertEverywhere, allEdgeAssignments,
    spinorHom, vec4, hR]
  ring
