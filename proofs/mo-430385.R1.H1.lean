import OMAReductions.R_mo_430385_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_mo_430385

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem finite_check : ∀ p : Fin 132, p.val.Prime →
    (genusX0Plus p.val = 0 ↔ p.val ∈ oggGenus0Primes) ∧
    (genusX0Plus p.val = 1 ↔ p.val ∈ genus1Primes) ∧
    (5 ≤ p.val → 4 * genusX0Plus p.val + fixedPointsWp p.val =
      2 * genusX0 p.val + 2) := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_430385_R1.H1 := by
  intro p hp hp131
  exact finite_check ⟨p, by omega⟩ ((OMA.R_mo_430385_R1.isPrime_iff p).mp hp)
