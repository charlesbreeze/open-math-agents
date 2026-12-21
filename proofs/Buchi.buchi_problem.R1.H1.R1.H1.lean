import OMAReductions.R_Buchi_buchi_problem_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R1_H1_R1.H1 := by
  intro x a hx ha h
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  simp only [Nat.cast_zero, add_zero] at h0
  simp only [Nat.cast_one] at h1
  obtain ⟨y, hy⟩ := h0
  obtain ⟨z, hz⟩ := h1
  have hy' : x ^ 2 + a = |y| ^ 2 := by nlinarith only [hy, sq_abs y]
  have hz' : (x + 1) ^ 2 + a = |z| ^ 2 := by nlinarith only [hz, sq_abs z]
  have hxy : x < |y| := by
    by_contra! hle
    have hh := mul_self_le_mul_self (abs_nonneg y) hle
    nlinarith only [hy', ha, hh]
  have hyz : |y| < |z| := by
    by_contra! hle
    have hh := mul_self_le_mul_self (abs_nonneg z) hle
    nlinarith only [hy', hz', hh, hx]
  have hzy : |y| + 1 ≤ |z| := by omega
  have hh := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ |y| + 1) hzy
  nlinarith only [hy', hz', hh, hxy]
