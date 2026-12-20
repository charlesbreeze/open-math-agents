
import OMAReductions.R_oeis_a365059_R1
import Mathlib.Data.List.GetD

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a365059

private theorem sopf_ge (m : ℕ) (hm : 2 ≤ m) : 2 ≤ sopf m := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hp' : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  have hle : p ≤ sopf m := by
    unfold sopf
    exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hp'
  exact le_trans hp.two_le hle

private theorem next_spec (l : List ℕ) (h : 2 ≤ l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ sopf (l.headD 0) ∣ next l := by
  have hs : 0 < sopf (l.headD 0) := lt_of_lt_of_le (by decide : 0 < 2) (sopf_ge _ h)
  have hl : l.sum < sopf (l.headD 0) * (l.sum + 1) := by
    have := Nat.le_mul_of_pos_left (l.sum + 1) hs
    omega
  have hm : sopf (l.headD 0) * (l.sum + 1) ∉ l := by
    intro hh
    have := List.le_sum_of_mem hh
    omega
  have hn : {m : ℕ | 0 < m ∧ m ∉ l ∧ sopf (l.headD 0) ∣ m}.Nonempty :=
    ⟨_, by omega, hm, dvd_mul_right _ _⟩
  exact Nat.sInf_mem hn

private theorem terms_inv (k : ℕ) :
    (∀ x ∈ terms k, 2 ≤ x) ∧ 2 ≤ (terms k).headD 0 ∧ (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨ha, hd, hu⟩ := ih
    obtain ⟨hp, hn, hdvd⟩ := next_spec (terms k) hd
    have hs : 2 ≤ sopf ((terms k).headD 0) := sopf_ge _ hd
    have hx : 2 ≤ next (terms k) := le_trans hs (Nat.le_of_dvd hp hdvd)
    simp only [terms, List.mem_cons, List.headD_cons, List.nodup_cons]
    exact ⟨fun x h => h.elim (fun e => e ▸ hx) (ha x), hx, hn, hu⟩

private theorem terms_len (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

private theorem stable (n k : ℕ) (hn : 1 ≤ n) (h : n ≤ k) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : n = k+1
    · subst n; rfl
    · have hnk : n ≤ k := by omega
      rw [terms, List.reverse_cons, List.getD_append]
      · exact ih hnk
      · simp only [List.length_reverse, terms_len]; omega

theorem OMA.solution : OMA.R_oeis_a365059_R1.H1 := by
  intro n hn
  change 2 ≤ a n
  have hi : n-1 < (terms n).reverse.length := by
    rw [List.length_reverse, terms_len]; omega
  unfold a
  rw [List.getD_eq_getElem _ _ hi]
  exact (terms_inv n).1 _ (List.mem_reverse.mp (List.getElem_mem hi))
