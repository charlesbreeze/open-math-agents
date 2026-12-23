import OMAReductions.R_arxiv_2302_12224_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_2302_12224_R1.H2 := by
  intro Ω _ ν _ A f h
  classical
  rw [ae_iff]
  let E (N : ℕ) : Set Ω := {ω | ∀ j, ∃ i ≤ N, f ω i = f ω j}
  apply measure_mono_null (t := ⋃ N, E N)
  · intro ω hω
    have hf : (Set.range (f ω)).Finite := by simpa using hω
    let g := Function.invFun (f ω)
    obtain ⟨N, hN⟩ := (hf.image g).bddAbove
    apply Set.mem_iUnion.mpr
    refine ⟨N, fun j => ⟨g (f ω j), hN ?_, ?_⟩⟩
    · exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · exact Function.invFun_eq ⟨j, rfl⟩
  · apply measure_iUnion_null
    intro N
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    have ht : Tendsto (fun j => ∑ i : Fin (N+1), ν.real {ω | f ω i.val = f ω j})
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun (i : Fin (N+1)) _ => h i.val)
    have hle (j : ℕ) : ν.real (E N) ≤ ∑ i : Fin (N+1), ν.real {ω | f ω i.val = f ω j} := by
      calc
        ν.real (E N) ≤ ν.real (⋃ i : Fin (N+1), {ω | f ω i.val = f ω j}) := by
          apply measureReal_mono (h₂ := by finiteness)
          intro ω hω
          obtain ⟨i, hi, he⟩ := hω j
          exact Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, he⟩
        _ ≤ _ := measureReal_iUnion_fintype_le _
    exact le_antisymm (ge_of_tendsto ht (Filter.Eventually.of_forall hle)) measureReal_nonneg
