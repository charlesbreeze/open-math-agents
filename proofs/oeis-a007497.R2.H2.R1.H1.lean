import OMAReductions.R_oeis_a007497_R2_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a007497_R2_H2_R1.H1 := by
  intro m x y hm hcop h
  rw [hm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  rcases h with hx | ⟨hx, hy⟩
  · exact dvd_mul_of_dvd_left hx _
  · exact Nat.mul_dvd_mul hx hy
