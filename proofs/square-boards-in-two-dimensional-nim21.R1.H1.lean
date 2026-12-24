import OMAReductions.R_square_boards_in_two_dimensional_nim21_R1
open OMA.S_square_boards_in_two_dimensional_nim21
open OMA.R_square_boards_in_two_dimensional_nim21_R1
namespace NimTry
def legal (S T : Finset (ℕ × ℕ)) : Prop :=
  T.Nonempty ∧ T ⊆ S ∧
  ((∀ p ∈ T, ∀ q ∈ T, p.1 = q.1) ∨ (∀ p ∈ T, ∀ q ∈ T, p.2 = q.2))
instance (S T : Finset (ℕ × ℕ)) : Decidable (legal S T) := by
  unfold legal
  infer_instance

theorem legal_iff (S T : Finset (ℕ × ℕ)) : legal S T ↔ IsLegalRemoval S T := by
  constructor
  · rintro ⟨hn, hs, h | h⟩
    · obtain ⟨p, hp⟩ := hn
      exact ⟨⟨p, hp⟩, hs, Or.inl ⟨p.1, fun q hq => h q hq p hp⟩⟩
    · obtain ⟨p, hp⟩ := hn
      exact ⟨⟨p, hp⟩, hs, Or.inr ⟨p.2, fun q hq => h q hq p hp⟩⟩
  · rintro ⟨hn, hs, ⟨i, hi⟩ | ⟨j, hj⟩⟩
    · exact ⟨hn, hs, Or.inl (fun p hp q hq => (hi p hp).trans (hi q hq).symm)⟩
    · exact ⟨hn, hs, Or.inr (fun p hp q hq => (hj p hp).trans (hj q hq).symm)⟩

theorem zero_iff (S : Finset (ℕ × ℕ)) :
    grundy S = 0 ↔ ∀ T, IsLegalRemoval S T → grundy (S \ T) ≠ 0 := by
  constructor
  · intro h T ht hz
    exact grundy_ne_zero_of_move S T ht hz h
  · intro h
    rw [grundy_unfold]
    apply mex_eq_zero_of_notMem
    rintro ⟨T, ht, hz⟩
    exact h T ht hz


def board : Finset (ℕ × ℕ) := Finset.Icc 1 3 ×ˢ Finset.Icc 1 3
def code (S : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ S, 2 ^ ((p.1 - 1) * 3 + (p.2 - 1))
def P (S : Finset (ℕ × ℕ)) : Prop := code S ∈ ([0,10,12,17,20,27,33,34,45,54,66,68,78,80,95,96,111,113,123,125,129,132,136,149,159,160,170,183,187,190,195,207,215,216,228,238,245,249,250,257,258,264,272,284,291,303,311,317,318,325,335,338,350,359,360,371,377,380,390,393,407,413,423,427,432,442,444,459,461,467,470,473,474,485,486,489,492,498,500,511] : List ℕ)
instance (S) : Decidable (P S) := inferInstanceAs (Decidable (code S ∈ (_ : List ℕ)))
def check (S : Finset (ℕ × ℕ)) : Prop :=
  if P S then ∀ T ∈ S.powerset, legal S T → ¬ P (S \ T)
  else ∃ T ∈ S.powerset, legal S T ∧ P (S \ T)
instance (S) : Decidable (check S) := by unfold check; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checked : ∀ S ∈ board.powerset, check S := by decide

theorem cert (S : Finset (ℕ × ℕ)) (hs : S ⊆ board) : P S ↔ grundy S = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hc := checked S (Finset.mem_powerset.mpr hs)
    rw [zero_iff]
    constructor
    · intro hp T ht hz
      have hs' := Finset.sdiff_subset (s := S) (t := T)
      have hlt := Finset.sdiff_ssubset ht.2.1 ht.1
      have hp' := (ih _ hlt (hs'.trans hs)).2 hz
      have h := (show ∀ T ∈ S.powerset, legal S T → ¬ P (S \ T) from
        (by simpa [check, hp] using hc))
      exact h T (Finset.mem_powerset.mpr ht.2.1) ((legal_iff S T).2 ht) hp'
    · intro hz
      by_contra hp
      have h : ∃ T ∈ S.powerset, legal S T ∧ P (S \ T) := by simpa [check, hp] using hc
      obtain ⟨T, _, ht, hp'⟩ := h
      have ht' := (legal_iff S T).1 ht
      have hlt := Finset.sdiff_ssubset ht'.2.1 ht'.1
      exact hz T ht' ((ih _ hlt (Finset.sdiff_subset.trans hs)).1 hp')

theorem result : OMA.R_square_boards_in_two_dimensional_nim21_R1.H1 := by
  exact (cert board (subset_refl _)).1 (by decide)
end NimTry

theorem OMA.solution : OMA.R_square_boards_in_two_dimensional_nim21_R1.H1 := NimTry.result
