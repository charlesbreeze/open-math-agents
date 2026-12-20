import OMAReductions.R_oeis_a367949_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a367949

private theorem nxt_pos (l : List ℕ) : 0 < nxt l := by
  let e := l.sum + l.headI + 1
  have he : e ≠ 0 := by dsimp [e]; omega
  have hb : e < 14 ^ e := Nat.lt_pow_self (by decide)
  change l.sum + l.headI + 1 < 14 ^ e at hb
  have hl : l.sum < 14 ^ e - l.headI := by omega
  have hf : (14 : ℕ).primeFactors = {2, 7} := by decide +kernel
  have hs : sopf (14 ^ e) = 9 := by
    norm_num [sopf, Nat.primeFactors_pow _ he, hf]
  have hmem : {k : ℕ | 0 < k ∧ k ∉ l ∧ IsSquare (sopf (l.headI + k))}.Nonempty := by
    refine ⟨14 ^ e - l.headI, by omega, ?_, ?_⟩
    · intro h
      have := List.single_le_sum (fun x _ => Nat.zero_le x) _ h
      omega
    · have hh : l.headI ≤ 14 ^ e := by omega
      rw [Nat.add_sub_of_le hh, hs]
      exact ⟨3, by decide⟩
  exact (Nat.sInf_mem hmem).1

theorem OMA.solution : OMA.R_oeis_a367949_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ (build (n - 1)).headI
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      exact Nat.succ_le_iff.mpr (nxt_pos (build n))

