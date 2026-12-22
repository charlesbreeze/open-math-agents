import OMAReductions.R_oeis_a381464_R2_H1_R1_H3_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.R_oeis_a381464_R2_H1_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H3_R1.H1 := by
  intro q r t hq hr hsq heq
  rcases hsq with ⟨k, rfl⟩
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    norm_num at hq
  have hz : 0 < k * r := Nat.mul_pos hk (by omega)
  rw [← mul_pow] at heq
  by_cases h : k * r ≤ t
  · have hp := Nat.pow_le_pow_left h 2
    rcases heq with heq | heq <;> nlinarith
  · have hp := Nat.pow_le_pow_left (show t + 1 ≤ k * r by omega) 2
    rcases heq with heq | heq <;> nlinarith
