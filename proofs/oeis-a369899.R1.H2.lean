import OMAReductions.R_oeis_a369899_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A369899Proof
open OMA.S_oeis_a369899

private theorem next_spec {l : List ℕ} (hs : 0 < l.sum)
    (hl : ∀ x ∈ l, x < l.sum) : 0 < next l ∧ next l ∉ l := by
  classical
  have hn : {m : ℕ | 0 < m ∧ m ∉ l ∧ List.IsInfix (dstr m) (dstr l.sum)}.Nonempty :=
    ⟨l.sum, hs, (fun h => (lt_irrefl _ (hl _ h))), List.infix_rfl⟩
  have h := Nat.sInf_mem hn
  exact ⟨h.1, h.2.1⟩

private theorem invariant (n : ℕ) :
    0 < (terms n).sum ∧ (∀ x ∈ terms n, x < (terms n).sum) ∧
      (∀ x ∈ terms n, 0 < x) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    obtain ⟨hs, hl, hp⟩ := ih
    obtain ⟨hn, _⟩ := next_spec hs hl
    simp only [terms, List.sum_cons]
    refine ⟨by omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hl _ hx
        omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hn
      · exact hp _ hx

private theorem head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by
  cases n <;> simp [terms]

private theorem mem_mono {i j : ℕ} (h : i ≤ j) {x : ℕ} :
    x ∈ terms i → x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j h ih =>
    intro hx
    exact List.mem_cons_of_mem _ (ih hx)

private theorem head_ne {i j : ℕ} (h : i < j) :
    (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hm := mem_mono (show i ≤ j by omega) (head_mem i)
    rw [he] at hm
    have hn : next (terms j) ∉ terms j := (next_spec (invariant j).1 (invariant j).2.1).2
    exact hn hm

private theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih, Nat.add_assoc]

private theorem a_shift (n : ℕ) : a (n + 2) = (terms n).headD 0 := by
  unfold a
  have hl : n + 2 - 1 < (terms (n + 2)).length := by rw [terms_length]; omega
  rw [List.getD_reverse _ hl, terms_length]
  have hi : n + 2 + 2 - 1 - (n + 2 - 1) = 2 := by omega
  rw [hi]
  change (terms n).getD 0 0 = (terms n).headD 0
  cases n <;> rfl

private theorem a_one : a 1 = 1 := by
  simp [a, terms]

private theorem head_ne_one (k : ℕ) : (terms k).headD 0 ≠ 1 := by
  cases k with
  | zero => decide
  | succ k =>
    have hm : 1 ∈ terms k := mem_mono (Nat.zero_le k) (by simp [terms])
    have hn := (next_spec (invariant k).1 (invariant k).2.1).2
    change next (terms k) ≠ 1
    intro he
    exact hn (he.symm ▸ hm)

end A369899Proof

open OMA.S_oeis_a369899

theorem OMA.solution : OMA.R_oeis_a369899_R1.H2 := by
  intro x hx y hy he
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have one_ne (z : ℕ) (hz : 2 ≤ z) : a z ≠ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
    rw [A369899Proof.a_shift]
    exact A369899Proof.head_ne_one k
  have one : a 1 = 1 := A369899Proof.a_one
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · by_cases h1 : x = 1
    · subst x
      rw [one] at he
      exact one_ne y (by omega) he.symm
    · obtain ⟨i, rfl⟩ : ∃ i, x = i + 2 := ⟨x - 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, y = j + 2 := ⟨y - 2, by omega⟩
      rw [A369899Proof.a_shift, A369899Proof.a_shift] at he
      exact A369899Proof.head_ne (show i < j by omega) he
  · by_cases h1 : y = 1
    · subst y
      rw [one] at he
      exact one_ne x (by omega) he
    · obtain ⟨i, rfl⟩ : ∃ i, y = i + 2 := ⟨y - 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, x = j + 2 := ⟨x - 2, by omega⟩
      rw [A369899Proof.a_shift, A369899Proof.a_shift] at he
      exact A369899Proof.head_ne (show i < j by omega) he.symm
