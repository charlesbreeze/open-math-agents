import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! Remove one element of the larger product. -/
theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1.H2 := by
  classical
  intro s t a hst ht
  obtain ⟨x, hx, hxs⟩ := Finset.exists_of_ssubset hst
  have hs : s ⊆ t.erase x := Finset.subset_erase.mpr ⟨hst.subset, hxs⟩
  have hle : (∏ p ∈ s, p) ≤ ∏ p ∈ t.erase x, p :=
    Finset.prod_le_prod_of_subset_of_one_le hs (by intros; omega)
      (by intro i hi _; exact (ht i (Finset.mem_of_mem_erase hi)).1)
  calc
    a * (∏ p ∈ s, p) ≤ x * (∏ p ∈ t.erase x, p) :=
      Nat.mul_le_mul (ht x hx).2 hle
    _ = ∏ p ∈ t, p := by
      rw [← Finset.prod_erase_mul t (fun p : ℕ => p) hx]
      ac_rfl

