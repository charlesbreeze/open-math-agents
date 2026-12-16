import OMAReductions.R_oeis_a261136_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/

theorem OMA.solution : OMA.R_oeis_a261136_R1.H2 := by
  intro B
  apply (Set.finite_Iic (B + 1)).subset
  intro k hk
  change Nat.nth Nat.Prime (k - 1) ≤ B at hk
  change k ≤ B + 1
  have h : k - 1 ≤ Nat.nth Nat.Prime (k - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  omega
