import OMAStatements.S_mo_297463
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : type_of% @OMA.S_mo_297463.main := by
  intro G Ghat _ _ _ _ _ _ f hf
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    ext x
    change x ∈ (f : G → Ghat) ⁻¹' closure ((f : G → Ghat) '' (H : Set G)) ↔ x ∈ H
    rw [← hf.closure_eq_preimage_closure_image, hH.closure_eq]
    rfl
  · intro K hK
    exact Subgroup.topologicalClosure_minimal _ (Subgroup.map_le_iff_le_comap.mpr le_rfl) hK
  · intro H K hK
    exact ⟨fun h => Subgroup.map_le_iff_le_comap.mp ((Subgroup.le_topologicalClosure _).trans h),
      fun h => Subgroup.topologicalClosure_minimal _ (Subgroup.map_le_iff_le_comap.mpr h) hK⟩
