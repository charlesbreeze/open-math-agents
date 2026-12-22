import OMAReductions.R_oeis_a103469_R1_H2_R2

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a103469_R1_H2_R2.H1 := by
  intro n hn
  let f : Fin (n / 2) ⊕ Fin (((n-1)/3+1)/2) →
      {v : Fin n // v ∈ Finset.univ.filter
        (fun v : Fin n => OMA.S_oeis_a103469.step (v.val+1) ≤ n)} :=
    fun x => match x with
    | .inl i => ⟨⟨2*i.val+1, by have := i.isLt; omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have he : Even (2*i.val+1+1) := ⟨i.val+1, by omega⟩
        simp only [OMA.S_oeis_a103469.step, he, ↓reduceIte]
        have := i.isLt
        omega⟩
    | .inr i => ⟨⟨2*i.val, by have := i.isLt; omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have he : ¬ Even (2*i.val+1) := by
          rintro ⟨k, hk⟩
          omega
        simp only [OMA.S_oeis_a103469.step, he, ↓reduceIte]
        have := i.isLt
        omega⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hv := congrArg (fun v => v.val.val) h
    cases x with
    | inl i =>
      cases y with
      | inl j => simp only [f] at hv; congr 1; apply Fin.ext; omega
      | inr j => simp only [f] at hv; omega
    | inr i =>
      cases y with
      | inl j => simp only [f] at hv; omega
      | inr j => simp only [f] at hv; congr 1; apply Fin.ext; omega
  have hsurj : Function.Surjective f := by
    intro v
    have hv := (Finset.mem_filter.mp v.property).2
    by_cases he : Even (v.val.val + 1)
    · have he' : v.val.val % 2 = 1 := by obtain ⟨k, hk⟩ := he; omega
      have hi : v.val.val / 2 < n / 2 := by have := v.val.isLt; omega
      refine ⟨.inl ⟨v.val.val / 2, hi⟩, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      change 2 * (v.val.val / 2) + 1 = v.val.val
      omega
    · have he' : v.val.val % 2 = 0 := by
        by_contra h
        apply he
        exact ⟨v.val.val / 2 + 1, by omega⟩
      have hs : 3 * (v.val.val + 1) + 1 ≤ n := by
        simpa only [OMA.S_oeis_a103469.step, he, ↓reduceIte] using hv
      have hi : v.val.val / 2 < ((n-1)/3+1)/2 := by omega
      refine ⟨.inr ⟨v.val.val / 2, hi⟩, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      change 2 * (v.val.val / 2) = v.val.val
      omega
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hc
  exact hc.symm

