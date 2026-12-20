import OMAReductions.R_oeis_a252984_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a252984

private theorem next_spec (l : List ℕ) (hl : 3 ≤ l.prod) :
    1 ≤ next l ∧ next l ∉ l := by
  have hs : 0 < l.sum := by
    cases l with
    | nil => simp at hl
    | cons a l =>
      simp only [List.prod_cons] at hl
      simp only [List.sum_cons]
      by_cases ha : a = 0
      · simp [ha] at hl
      · omega
  have hp : 1 ≤ l.prod := by omega
  have hm : l.sum < l.sum * (l.prod - 1) := by
    have h := Nat.mul_le_mul_left l.sum (show 2 ≤ l.prod - 1 by omega)
    omega
  have hn : l.sum * (l.prod - 1) ∉ l := by
    intro h
    have := List.single_le_sum (fun x _ => Nat.zero_le x) _ h
    omega
  have hd : l.sum + l.sum * (l.prod - 1) = l.sum * l.prod := by
    calc
      _ = l.sum * (1 + (l.prod - 1)) := by ring
      _ = _ := by rw [show 1 + (l.prod - 1) = l.prod by omega]
  have he : {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ (l.sum + m) ∣ l.prod * m}.Nonempty := by
    refine ⟨l.sum * (l.prod - 1), by omega, hn, ?_⟩
    rw [hd]
    exact ⟨l.prod - 1, by ring⟩
  have h := Nat.sInf_mem he
  exact ⟨h.1, h.2.1⟩

private theorem tab_length (k : ℕ) : (tab k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tab, ih, Nat.add_assoc]

private theorem tab_prod (k : ℕ) : 3 ≤ (tab k).prod := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := (next_spec (tab k) ih).1
    have hm := Nat.mul_le_mul_left (tab k).prod h
    simp only [tab, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    omega

private theorem a_succ (k : ℕ) : a (k + 1) = next (tab k) := by
  simp [a, tab, tab_length]

private theorem tab_prefix {i k : ℕ} (h : i ≤ k) : tab i <+: tab k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k h ih => exact ih.trans (by simp [tab])

private theorem a_mem (i : ℕ) : a i ∈ tab i := by
  have h : i < (tab i).length := by rw [tab_length]; omega
  change (tab i).getD i 0 ∈ tab i
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem OMA.solution : OMA.R_oeis_a252984_R1.H1 := by
  intro i j hij
  have hlt : ∀ u v : ℕ, u < v → a u ≠ a v := by
    intro u v huv
    cases v with
    | zero => omega
    | succ v =>
      have hm : a u ∈ tab v := (tab_prefix (show u ≤ v by omega)).subset (a_mem u)
      have hn := (next_spec (tab v) (tab_prod v)).2
      rw [a_succ]
      exact fun he => hn (he ▸ hm)
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact hlt i j h hij
  · exact hlt j i h hij.symm

