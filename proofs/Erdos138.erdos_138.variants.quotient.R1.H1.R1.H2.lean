import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1_H1_R1
import Mathlib.Combinatorics.HalesJewett

-- Agent: codex
-- Model: gpt-6.2-astra

/-! A finite Hales–Jewett dimension gives a uniform bound on the interval
needed for a monochromatic progression. -/

namespace Erdos138Aux
open Finset
noncomputable section

private lemma guarantee (k : ℕ) (hk : 1 ≤ k) :
    (Erdos138.monoAP_guarantee_set 2 k).Nonempty := by
  classical
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  letI : Fintype ι := inst
  let N := 1 + Fintype.card ι * k
  refine ⟨N, ?_⟩
  intro c
  have hbnd (v : ι → Fin k) : 1 + (∑ i, (v i).val) ≤ N := by
    have h : (∑ i, (v i).val) ≤ ∑ _i : ι, k :=
      Finset.sum_le_sum fun i _ => (v i).isLt.le
    simpa [N] using Nat.add_le_add_left h 1
  let C (v : ι → Fin k) : Fin 2 :=
    c ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨by omega, hbnd v⟩⟩
  obtain ⟨l, col, hl⟩ := hι C
  let s : Finset ι := {i | l.idxFun i = none}
  let d := s.card
  have hd : 0 < d := Finset.card_pos.mpr
    ⟨l.proper.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.proper.choose_spec⟩⟩
  let z : Fin k := ⟨0, hk⟩
  let b := ∑ i ∈ sᶜ, (l z i).val
  have hsum (t : Fin k) : (∑ i, (l t i).val) = t.val * d + b := by
    rw [← Finset.sum_add_sum_compl s]
    congr 1
    · calc
        (∑ i ∈ s, (l t i).val) = ∑ _i ∈ s, t.val := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [l.apply_none t i (Finset.mem_filter.mp hi).2]
        _ = _ := by simp [d, Nat.mul_comm]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : l.idxFun i ≠ none := by
        simpa [s] using hi
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.mp hi'
      simp [← ha]
  let f (t : Fin k) : ↥(Finset.Icc 1 N) :=
    ⟨1 + ∑ i, (l t i).val, Finset.mem_Icc.mpr ⟨by omega, hbnd (l t)⟩⟩
  let g (t : Fin k) : ℕ := 1 + (t.val * d + b)
  have hf (t : Fin k) : (f t).val = g t := by
    change 1 + (∑ i, (l t i).val) = 1 + (t.val * d + b)
    rw [hsum]
  have hg : Function.Injective g := by
    intro t u h
    have h' : t.val * d = u.val * d := by
      dsimp [g] at h
      omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd h')
  refine ⟨col, Set.range f, ?_, ?_⟩
  · change (Subtype.val '' Set.range f : Set ℕ).IsAPOfLength (k : ℕ∞)
    have him : (Subtype.val '' Set.range f : Set ℕ) = Set.range g := by
      ext x
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, (hf t).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨f t, ⟨t, rfl⟩, hf t⟩
    rw [him]
    refine ⟨1 + b, d, ?_, ?_⟩
    · rw [ENat.card_congr (Equiv.ofInjective g hg).symm, ENat.card_eq_coe_fintype_card]
      simp
    · ext x
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t.val, ?_, ?_⟩
        · exact_mod_cast t.isLt
        · simp [g, nsmul_eq_mul]; omega
      · rintro ⟨t, ht, rfl⟩
        have ht' : t < k := by exact_mod_cast ht
        refine ⟨⟨t, ht'⟩, ?_⟩
        simp [g, nsmul_eq_mul]
        omega
  · rintro _ ⟨t, rfl⟩
    exact hl t

theorem result : OMA.R_Erdos138_erdos_138_variants_quotient_R1_H1_R1.H2 := by
  intro k hk _
  have hne := guarantee k hk
  refine ⟨hne, ?_⟩
  change 1 ≤ sInf (Erdos138.monoAP_guarantee_set 2 k)
  by_contra! h
  have hzero : sInf (Erdos138.monoAP_guarantee_set 2 k) = 0 := by omega
  have hmem := Nat.sInf_mem hne
  rw [hzero] at hmem
  let c : ↥(Finset.Icc 1 0) → Fin 2 := fun x => False.elim (by
    have := Finset.mem_Icc.mp x.property
    omega)
  obtain ⟨_, ap, hap, _⟩ := hmem c
  have hem : ((·.1) '' ap : Set ℕ) = ∅ := by
    ext x
    constructor
    · rintro ⟨y, _, _⟩
      have := Finset.mem_Icc.mp y.property
      omega
    · simp
  have hh := hap.card
  change (Subtype.val '' ap : Set ℕ).encard = (k : ℕ∞) at hh
  rw [hem] at hh
  simp only [Set.encard_empty] at hh
  have hk0 : k = 0 := by exact_mod_cast hh.symm
  omega

end
end Erdos138Aux

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_quotient_R1_H1_R1.H2 := Erdos138Aux.result
