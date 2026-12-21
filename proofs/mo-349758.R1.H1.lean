import OMAReductions.R_mo_349758_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem greedy {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.Colorable (G.maxDegree + 1) := by
  classical
  let k := G.maxDegree + 1
  have aux (s : Finset V) : ∃ f : V → Fin k,
      ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, by dsimp [k]; omega⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      let t := s.filter (G.Adj a)
      let used := t.image f
      have ht : t ⊆ G.neighborFinset a := by
        intro v hv
        exact (G.mem_neighborFinset a v).mpr (Finset.mem_filter.mp hv).2
      have hcard : used.card < (Finset.univ : Finset (Fin k)).card := by
        have h₁ : used.card ≤ G.maxDegree :=
          (Finset.card_image_le.trans (Finset.card_le_card ht)).trans
            (by simpa using G.degree_le_maxDegree a)
        simpa [k] using Nat.lt_succ_of_le h₁
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hd {v : V} (hv : v ∈ s) (hav : G.Adj a v) : f v ≠ c := by
        intro he
        exact hc (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hav⟩, he⟩)
      refine ⟨Function.update f a c, ?_⟩
      intro u hu v hv huv
      by_cases hua : u = a
      · subst u
        have hva : v ≠ a := fun h => G.irrefl (h ▸ huv)
        have hvs : v ∈ s := (Finset.mem_insert.mp hv).resolve_left hva
        simpa [Function.update_self, Function.update_of_ne, hva] using (hd hvs huv).symm
      · by_cases hva : v = a
        · subst v
          have hus : u ∈ s := (Finset.mem_insert.mp hu).resolve_left hua
          simpa [Function.update_self, Function.update_of_ne, hua] using hd hus huv.symm
        · have hus : u ∈ s := (Finset.mem_insert.mp hu).resolve_left hua
          have hvs : v ∈ s := (Finset.mem_insert.mp hv).resolve_left hva
          simpa [Function.update_of_ne, hua, hva] using hf u hus v hvs huv
  obtain ⟨f, hf⟩ := aux Finset.univ
  exact ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u (by simp) v (by simp) huv)⟩

theorem OMA.solution : OMA.R_mo_349758_R1.H1 := by
  exact fun V _ _ G _ => greedy G

