import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.R_oeis_a380494_R1_H2_R1_H1_R1

open OMA.S_oeis_a380494 OMA.T81Permutation

private def x (i : ℕ) : ℕ := a (i + 1)

private theorem initial_values : ∀ n, n ≤ 6 → x n = n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      cases n with
      | zero =>
          simpa [x] using x0
      | succ k =>
          have hk : k ≤ 5 := by omega
          have hprev : x k = k + 1 := ih k (by omega) (by omega)
          have hd : (Nat.digits 10 (a (k + 1))).sum + 1 = k + 2 := by
            change (Nat.digits 10 (x k)).sum + 1 = k + 2
            rw [hprev]
            interval_cases k <;> norm_num [Nat.digits]
          have hmem :
              (fun j m : ℕ =>
                0 < m ∧
                (∀ i ≤ j, a (i + 1) ≠ m) ∧
                ((Nat.digits 10 (a (j + 1))).sum + 1) ∣ m) k (k + 2) := by
            refine ⟨by omega, ?_, ?_⟩
            · intro i hi hEq
              have h_i : x i = i + 1 := ih i (by omega) (by omega)
              change a (i + 1) = i + 1 at h_i
              omega
            · rw [hd]
              exact dvd_rfl
          have hle : x (k + 1) ≤ k + 2 := greedyLe hmem
          have hstep := step k
          have hdiv : k + 2 ∣ x (k + 1) := by
            simpa [hd] using hstep.2.2
          have hpos : 0 < x (k + 1) := xpos (k + 1)
          have hge : k + 2 ≤ x (k + 1) := Nat.le_of_dvd hpos hdiv
          omega

theorem OMA.solution : H1 := by
  intro p hp7 hp
  have hinit := initial_values (p - 1) (by omega)
  have hidx : p - 1 + 1 = p := by omega
  simpa [x, hidx] using hinit

end OMA.R_oeis_a380494_R1_H2_R1_H1_R1
