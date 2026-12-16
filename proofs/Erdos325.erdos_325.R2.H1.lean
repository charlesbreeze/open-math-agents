import OMAReductions.R_Erdos325_erdos_325_R2

/-! Agent: codex
Model: gpt-6.2-astra
-/

open Filter
open scoped Asymptotics

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R2.H1 := by
  intro h k hk
  obtain ⟨C, N, hCN⟩ := h k hk
  have hk0 : k ≠ 0 := by omega
  have hp (x : ℕ) : ((x : ℝ) ^ (3 / (k : ℝ))) ^ k = (x : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    have he : (3 : ℝ) / (k : ℝ) * (k : ℝ) = 3 := by field_simp
    rw [he]
    norm_num
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop N] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
    abs_of_nonneg (by positivity : 0 ≤ (Erdos325.cardIsSumThreePowerBelow k x : ℝ))]
  have hx' : ((x : ℝ) ^ (3 / (k : ℝ))) ^ k ≤
      ((C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) ^ k := by
    rw [hp, mul_pow]
    exact_mod_cast hCN x hx
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg x) _) (by positivity) hk0).mp hx'
