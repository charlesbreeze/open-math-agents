import OMAReductions.R_Erdos366_erdos_366_R3_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3_H1_R1.H1 := by
  intro A B X Y hA hB hX hY h p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  rcases hp'.dvd_mul.mp hd with ha | hx
  · exact dvd_mul_of_dvd_left
      ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans
        (pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow ha) 3)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow hx) 2) _
