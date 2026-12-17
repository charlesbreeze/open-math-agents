import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6

open Complex

private theorem reflectZero {s : ℂ} (hz : riemannZeta s = 0)
    (ht : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1)
    (hl : s.re < 1 / 2) : riemannZeta (1 - s) = 0 := by
  have hpos : 0 < (1 - s).re := by simp; linarith
  have hneg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    simp at hpos
    linarith
  have hne : 1 - s ≠ (1 : ℂ) := by
    intro he
    have hs : s = 0 := by linear_combination -he
    rw [hs, riemannZeta_zero] at hz
    norm_num at hz
  have hc : Complex.cos (Real.pi * (1 - s) / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have he : (1 : ℂ) - s = 2 * (k : ℂ) + 1 := by
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      apply (mul_left_cancel₀ hp)
      linear_combination 2 * hk
    cases k with
    | ofNat n =>
      cases n with
      | zero =>
        have hs : s = 0 := by simpa using (show s = -(2 : ℂ) * (0 : ℂ) by linear_combination -he)
        rw [hs, riemannZeta_zero] at hz
        norm_num at hz
      | succ n =>
        apply ht
        refine ⟨n, ?_⟩
        change (1 : ℂ) - s = 2 * ((n + 1 : ℕ) : ℂ) + 1 at he
        push_cast at he
        linear_combination -he
    | negSucc n =>
      have hr := congrArg Complex.re he
      simp at hr
      simp at hpos
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
  have heq := riemannZeta_one_sub hneg hne
  rw [show 1 - (1 - s) = s by ring, hz] at heq
  have hfac : (2 : ℂ) * (2 * Real.pi) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
      Complex.cos (Real.pi * (1 - s) / 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (show (2 * Real.pi) ≠ 0 by positivity)))))
      (Complex.Gamma_ne_zero hneg)) hc
  exact (mul_eq_zero.mp heq.symm).resolve_left hfac

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hnot
  have hex : ∃ s : ℂ, riemannZeta s = 0 ∧
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 ∧ s.re ≠ 1 / 2 := by
    by_contra hn
    apply hnot
    intro s hz ht h1
    by_contra h
    exact hn ⟨s, hz, ht, h1, h⟩
  obtain ⟨s, hz, ht, h1, hne⟩ := hex
  by_cases hr : (1 / 2 : ℝ) < s.re
  · have hs1 : s.re < 1 := lt_of_not_ge (fun hh => (riemannZeta_ne_zero_of_one_le_re hh) hz)
    exact ⟨s, hz, hr, hs1⟩
  · have hl : s.re < 1 / 2 := lt_of_le_of_ne (le_of_not_gt hr) hne
    have hz' := reflectZero hz ht h1 hl
    have hp : 0 < s.re := by
      by_contra hn
      have hn' : 1 ≤ (1 - s).re := by simp; linarith
      exact (riemannZeta_ne_zero_of_one_le_re hn') hz'
    refine ⟨1 - s, hz', ?_, ?_⟩ <;> simp <;> linarith
