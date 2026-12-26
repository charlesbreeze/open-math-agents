import OMAReductions.R_oeis_a321084_R2

-- Agent: codex
-- Model: gpt-6-luna
-- Credit: @kkvirani
-- Source: https://oeis.org/A321084

open OMA.S_oeis_a321084

theorem OMA.solution : OMA.R_oeis_a321084_R2.H1 := by
  classical
  intro n hn
  have hp (i : ℕ) : 0 < Nat.nth Nat.Prime i - 1 := by
    have h := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have h2 : 2 ≤ Nat.nth Nat.Prime i := h.two_le
    exact Nat.sub_pos_of_lt (by omega : 1 < Nat.nth Nat.Prime i)
  have hd : 2 ∣ S n := by
    unfold S
    apply Finset.dvd_sum
    intro i hi
    exact dvd_pow_self 2 (Nat.ne_of_gt (hp i))
  refine ⟨Nat.mod_eq_zero_of_dvd hd, ?_⟩
  have h := Finset.single_le_sum (s := Finset.range n)
    (f := fun i : ℕ => 2 ^ (Nat.nth Nat.Prime i - 1))
    (fun i hi => Nat.zero_le _) (Finset.mem_range.mpr hn)
  simpa [S] using h
