import OMAReductions.R_oeis_a330076_R1
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a330076

private def pairs (k : ℕ) := (k.divisors ×ˢ k.divisors).filter (fun p => p.1 < p.2)
private def lowerSum (k : ℕ) : ℕ := ∑ p ∈ pairs k, 1000 / (p.2 - p.1)

private lemma lower_le (k : ℕ) : (lowerSum k : ℚ) / 1000 ≤ H k := by
  unfold lowerSum H
  change ((∑ p ∈ pairs k, 1000 / (p.2 - p.1) : ℕ) : ℚ) / 1000 ≤
    ∑ p ∈ pairs k, 1 / ((p.2 : ℚ) - (p.1 : ℚ))
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have hab : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 1000) (sub_pos.mpr (by exact_mod_cast hab))).mpr
  simp only [one_mul]
  rw [← Nat.cast_sub (Nat.le_of_lt hab)]
  exact_mod_cast Nat.div_mul_le_self 1000 (p.2 - p.1)

private def samples : Finset ℕ := {12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma cert : ∀ k : ↥samples, 1000 * k.val.divisors.card < lowerSum k.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a330076_R1.H2 := by
  intro k hk
  change k ∈ samples at hk
  have hpos : 0 < k := by
    simp only [samples, Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  have hc : 1000 * k.divisors.card < lowerSum k := cert ⟨k, hk⟩
  have hc' : (1000 : ℚ) * (k.divisors.card : ℚ) < (lowerSum k : ℚ) := by
    exact_mod_cast hc
  have hl := lower_le k
  change 0 < k ∧ H k > (k.divisors.card : ℚ)
  refine ⟨hpos, ?_⟩
  exact lt_of_lt_of_le ((lt_div_iff₀ (by norm_num : (0 : ℚ) < 1000)).2
    (by simpa only [mul_comm] using hc')) hl

