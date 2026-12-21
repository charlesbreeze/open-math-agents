import OMAReductions.R_Erdos366_erdos_366_R3_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3_H1_R1.H2 := by
  intro A B X Y hA hB hX hY h p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have hby : p ∣ B ∨ p ∣ Y := by
    rcases hp'.dvd_mul.mp hd with hb | hy
    · exact Or.inl (hp'.dvd_of_dvd_pow hb)
    · exact Or.inr (hp'.dvd_of_dvd_pow hy)
  have hd1 : p ∣ B ^ 2 * Y := by
    rcases hby with hb | hy
    · exact dvd_mul_of_dvd_left (dvd_pow hb (by decide : (2 : ℕ) ≠ 0)) _
    · exact dvd_mul_of_dvd_right hy _
  have hd2 : p ∣ B * Y := by
    rcases hby with hb | hy
    · exact dvd_mul_of_dvd_left hb _
    · exact dvd_mul_of_dvd_right hy _
  have hp1 : p ∈ (B ^ 2 * Y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp', hd1, ne_of_gt (mul_pos (pow_pos hB _) hY)⟩
  have heq : B ^ 2 * Y * (B * Y) = B ^ 3 * Y ^ 2 := by ring
  rw [← heq, show p ^ 3 = p ^ 2 * p by ring]
  exact mul_dvd_mul (h p hp1) hd2
