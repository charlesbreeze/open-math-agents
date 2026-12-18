import OMAReductions.R_mo_378236_R1

-- Agent: codex
-- Model: gpt-6

open OMA.S_mo_378236 Equiv
private def p0 : Fin 4 → ℕ := ![4,0,0,0]
private def p1 : Fin 4 → ℕ := ![2,1,0,0]
private def p2 : Fin 4 → ℕ := ![0,2,0,0]
private def p3 : Fin 4 → ℕ := ![1,0,1,0]
private def p4 : Fin 4 → ℕ := ![0,0,0,1]
private theorem profile_class (a : Fin 4 → ℕ) (ha : profileOfSize a) :
    a = p0 ∨ a = p1 ∨ a = p2 ∨ a = p3 ∨ a = p4 := by
  have hs : a 0 + 2 * a 1 + 3 * a 2 + 4 * a 3 = 4 := by
    simpa [profileOfSize, Fin.sum_univ_succ, add_assoc] using ha
  have h : (a 0 = 4 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0) ∨
      (a 0 = 2 ∧ a 1 = 1 ∧ a 2 = 0 ∧ a 3 = 0) ∨
      (a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 0 ∧ a 3 = 0) ∨
      (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 0) ∨
      (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1) := by
    have h3 : a 3 ≤ 1 := by omega
    have h2 : a 2 ≤ 1 := by omega
    have h1 : a 1 ≤ 2 := by omega
    interval_cases e3 : a 3 <;> interval_cases e2 : a 2 <;>
      interval_cases e1 : a 1 <;> omega
  rcases h with h|h|h|h|h
  all_goals first
    | (left; funext i; fin_cases i <;> simp [p0] <;> omega)
    | (right; left; funext i; fin_cases i <;> simp [p1] <;> omega)
    | (right; right; left; funext i; fin_cases i <;> simp [p2] <;> omega)
    | (right; right; right; left; funext i; fin_cases i <;> simp [p3] <;> omega)
    | (right; right; right; right; funext i; fin_cases i <;> simp [p4] <;> omega)
private theorem valid_profile (g : Perm (Fin 4)) :
    profileOfSize (fun i : Fin 4 => cyclesOfLength g (i.val + 1)) := by
  have h : ∀ g : Perm (Fin 4), (∑ i : Fin 4, (i.val + 1) * cyclesOfLength g (i.val + 1)) = 4 := by
    decide +kernel
  exact h g
private theorem zero_bad (a b : Fin 4 → ℕ)
    (h : ¬ (profileOfSize a ∧ profileOfSize b ∧ cycleTotal a + cycleTotal b = 5)) :
    jointCount a b = 0 := by
  classical
  unfold jointCount
  haveI : IsEmpty {g : Perm (Fin 4) //
      (∀ i : Fin 4, cyclesOfLength g (i.val + 1) = a i) ∧
      (∀ i : Fin 4, cyclesOfLength ((finRotate 4)⁻¹ * g) (i.val + 1) = b i) ∧
      cycleTotal a + cycleTotal b = 4 + 1} := ⟨by
    rintro ⟨g, ha, hb, hc⟩
    apply h
    have ha' : (fun i : Fin 4 => cyclesOfLength g (i.val + 1)) = a := funext ha
    have hb' : (fun i : Fin 4 => cyclesOfLength ((finRotate 4)⁻¹ * g) (i.val + 1)) = b := funext hb
    exact ⟨ha' ▸ valid_profile g, hb' ▸ valid_profile _, hc⟩⟩
  exact Nat.card_of_isEmpty
private theorem count_good (a b : Fin 4 → ℕ) :
    jointCount a b = (Finset.univ.filter (fun g : Perm (Fin 4) =>
      (∀ i : Fin 4, cyclesOfLength g (i.val + 1) = a i) ∧
      (∀ i : Fin 4, cyclesOfLength ((finRotate 4)⁻¹ * g) (i.val + 1) = b i) ∧
      cycleTotal a + cycleTotal b = 5)).card := by
  classical
  unfold jointCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_378236_R1.H1 := by
  classical
  intro a b
  refine ⟨?_, zero_bad a b⟩
  intro ha hb hc
  rcases profile_class a ha with h|h|h|h|h <;> subst a <;>
  rcases profile_class b hb with h|h|h|h|h <;> subst b
  all_goals try {exfalso; revert hc; decide +kernel}
  all_goals rw [count_good]
  all_goals decide +kernel

