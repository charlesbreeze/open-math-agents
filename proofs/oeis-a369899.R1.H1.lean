import OMAReductions.R_oeis_a369899_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a369899

private theorem next_pos (l : List ℕ) (hs : 0 < l.sum)
    (hl : ∀ x ∈ l, x < l.sum) : 0 < next l := by
  have hm : {m : ℕ | 0 < m ∧ m ∉ l ∧ List.IsInfix (dstr m) (dstr l.sum)}.Nonempty :=
    ⟨l.sum, hs, (fun h => (hl _ h).ne rfl), ⟨[], [], by simp⟩⟩
  exact (Nat.sInf_mem hm).1

private theorem bounds (k : ℕ) : 0 < (terms k).sum ∧ ∀ x ∈ terms k, x < (terms k).sum := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have hp := next_pos _ ih.1 ih.2
    simp only [terms, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · omega
    constructor
    · omega
    · intro x hx
      have := ih.2 x hx
      omega

private theorem terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    simp only [terms, List.mem_cons, forall_eq_or_imp]
    exact ⟨next_pos _ (bounds k).1 (bounds k).2, ih⟩

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih] <;> omega

theorem OMA.solution : OMA.R_oeis_a369899_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ (terms n).reverse.getD (n - 1) 0
  have hi : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  rw [List.getD_eq_getElem _ _ hi]
  exact terms_pos _ _ (List.mem_reverse.mp (List.getElem_mem hi))

