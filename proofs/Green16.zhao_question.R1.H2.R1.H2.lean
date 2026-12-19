import OMAReductions.R_Green16_zhao_question_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open Finset

set_option maxHeartbeats 4000000 in
private theorem finite_turan (A : Finset ℕ) (E : Finset (ℕ × ℕ))
    (he : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2) :
    ∃ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, a < b → (a,b) ∈ E) ∧
      A.card ^ 2 ≤ B.card * (A.card ^ 2 - 2 * E.card) := by
  classical
  by_cases ha : A.Nonempty
  swap
  · have ha' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    subst A
    exact ⟨∅, by simp, by simp, by simp⟩
  let G : SimpleGraph ↥A := {
    Adj := fun x y => (x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E
    symm := ⟨by intro x y h; exact h.symm⟩
    loopless := ⟨by
      intro x h
      rcases h with h | h <;> have := (he _ h).2.2 <;> exact (lt_irrefl _ this)⟩
  }
  have hadj (x y : ↥A) : G.Adj x y ↔ (x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E := Iff.rfl
  let f : ↥E → Sym2 ↥A := fun p => s(⟨p.val.1, (he _ p.property).1⟩,
    ⟨p.val.2, (he _ p.property).2.1⟩)
  have hf (p : ↥E) : f p ∈ G.edgeFinset := by
    apply SimpleGraph.mem_edgeFinset.mpr
    exact Or.inl p.property
  have fi : Function.Injective f := by
    intro p q h
    have hh := Sym2.eq_iff.mp h
    rcases hh with h | h
    · apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2)
    · have h1 : p.val.1 = q.val.2 := congrArg Subtype.val h.1
      have h2 : p.val.2 = q.val.1 := congrArg Subtype.val h.2
      have hp := (he _ p.property).2.2
      have hq := (he _ q.property).2.2
      omega
  have hEG : E.card ≤ G.edgeFinset.card := by
    have hinj : Function.Injective (fun p : ↥E => (⟨f p, hf p⟩ : ↥G.edgeFinset)) :=
      fun _ _ h => fi (congrArg Subtype.val h)
    calc
      E.card = Fintype.card ↥E := (Fintype.card_coe _).symm
      _ ≤ Fintype.card ↥G.edgeFinset := Fintype.card_le_of_injective _ hinj
      _ = G.edgeFinset.card := Fintype.card_coe _
  let k := G.cliqueNum
  obtain ⟨B, hB⟩ := G.exists_isNClique_cliqueNum
  have hk : 0 < k := by
    obtain ⟨a,ha⟩ := ha
    have hc : G.IsClique ({⟨a,ha⟩} : Finset ↥A) := by simp
    have := hc.card_le_cliqueNum
    have : 1 ≤ k := by simpa [k] using this
    omega
  have hfree : G.CliqueFree (k + 1) := by
    intro s hs
    have hh := hs.isClique.card_le_cliqueNum
    have := hs.card_eq
    dsimp [k] at *
    omega
  have hle : G.edgeFinset.card ≤ (SimpleGraph.turanGraph (Fintype.card ↥A) k).edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_turanGraph]
    exact hfree.card_edgeFinset_le
  have ht : 2*k*G.edgeFinset.card ≤ (k-1)*A.card^2 := by
    calc
      _ ≤ 2*k*(SimpleGraph.turanGraph (Fintype.card ↥A) k).edgeFinset.card :=
        Nat.mul_le_mul_left _ hle
      _ ≤ _ := by simpa using (SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := Fintype.card ↥A) (r := k))
  let C := B.image (fun x : ↥A => x.val)
  have hC : C.card = k := by
    dsimp [C, k]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hB.card_eq
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := by intro h; subst y; exact (lt_irrefl _ hab)
    rcases (hadj x y).mp (hB.isClique hx hy hxy) with h | h
    · exact h
    · have := (he _ h).2.2
      omega
  · rw [hC]
    have ht' : 2*k*E.card ≤ (k-1)*A.card^2 :=
      (Nat.mul_le_mul_left _ hEG).trans ht
    have hk' : k - 1 + 1 = k := by omega
    have hle' : 2 * E.card ≤ A.card ^ 2 := by
      by_contra hn
      have : 0 < 2 * E.card - A.card^2 := by omega
      nlinarith
    have hsub : A.card^2 - 2*E.card + 2*E.card = A.card^2 := Nat.sub_add_cancel hle'
    nlinarith

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Green16_zhao_question_R1_H2_R1.H2 := by
  exact finite_turan
