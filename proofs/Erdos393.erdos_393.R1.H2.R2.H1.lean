import OMAReductions.R_Erdos393_erdos_393_R1_H2_R2

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter
open scoped Nat

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H2_R2.H1 := by
  intro b
  have h : ∀ᶠ n : ℕ in atTop, b ^ n < n ! := by
    simpa using Nat.eventually_mul_pow_lt_factorial_sub 1 b 0
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra! hn'
  exact (hN n hn').not_ge hn
