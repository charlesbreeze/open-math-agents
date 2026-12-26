-- Credit: @bigdegenenergy
-- Source: https://math.stackexchange.com/questions/3775949 (Lazare, rev. 4, CC BY-SA)

import OMAReductions.R_mse_3775949_R1
import Mathlib
open Finset
open OMA.S_mse_3775949
private theorem cross {n} {T : System3 n} {U V : Finset (Fin n)}
    (hj : Joined T U) (hv : V ⊂ U) (hne : V.Nonempty) :
    ∃ a b c, T a b c ∧ a ∈ V ∧ b ∉ V ∧ b ∈ U ∧ c ∈ U := by
  by_contra! h
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hbv⟩ := exists_of_ssubset hv
  have := hj (· ∈ V) (by
    intro x y z ht hx hy hz hxv
    by_contra hyv
    exact h x y z ht hxv hyv hy hz) a b (hv.1 ha) hb ha
  exact hbv this

private theorem grow_join {n} {T : System3 n} {V : Finset (Fin n)}
    (ht : Triangles T) (hj : Joined T V) {a b c : Fin n}
    (habc : T a b c) (ha : a ∈ V) : Joined T (V ∪ {a,b,c}) := by
  obtain ⟨hab, hbc, hca, hrot, hrev⟩ := ht _ _ _ habc
  intro P hP x y hx hy hpx
  have ha' : a ∈ V ∪ {a,b,c} := by simp
  have hb' : b ∈ V ∪ {a,b,c} := by simp
  have hc' : c ∈ V ∪ {a,b,c} := by simp
  have hab' : P a → P b := hP a b c habc ha' hb' hc'
  have hbc' : P b → P c := hP b c a hrot hb' hc' ha'
  have hca' : P c → P a := hP c a b (ht _ _ _ hrot).2.2.2.1 hc' ha' hb'
  have haV : ∀ z ∈ V, P z → P a := fun z hz hp =>
    hj P (by
      intro i j k hijk hi hj hk hpi
      exact hP i j k hijk (mem_union_left _ hi) (mem_union_left _ hj)
        (mem_union_left _ hk) hpi) z a hz ha hp
  have ha_of : ∀ z ∈ V ∪ {a,b,c}, P z → P a := by
    intro z hz hp
    rcases mem_union.mp hz with hz | hz
    · exact haV z hz hp
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hp
    · exact hca' (hbc' hp)
    · exact hca' hp
  have hpa := ha_of x hx hpx
  rcases mem_union.mp hy with hy | hy
  · exact hj P (by
      intro i j k hijk hi hj hk hpi
      exact hP i j k hijk (mem_union_left _ hi) (mem_union_left _ hj)
        (mem_union_left _ hk) hpi) a y ha hy hpa
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact hpa
  · exact hab' hpa
  · exact hbc' (hab' hpa)

private theorem growth {n} {T : System3 n} {U : Finset (Fin n)}
    (ht : Triangles T) (hj : Joined T U) (hu : 3 < U.card) :
    ∃ V : Finset (Fin n), V ⊂ U ∧ Joined T V ∧ 3 ≤ V.card ∧
      ∃ a b c, T a b c ∧ U = V ∪ {a,b,c} ∧ (a ∈ V ∨ b ∈ V ∨ c ∈ V) := by
  classical
  have une : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := une
  have hs : ({x} : Finset (Fin n)) ⊂ U := by
    apply ssubset_of_subset_of_ne
    · simpa using hx
    · intro he
      have := congrArg Finset.card he
      simp at this
      omega
  obtain ⟨a,b,c,habc,ha,hb,hbu,hcu⟩ := cross hj hs (by simp)
  have hau : a ∈ U := hs.1 ha
  have hab := (ht _ _ _ habc).1
  have hbc := (ht _ _ _ habc).2.1
  have hca := (ht _ _ _ habc).2.2.1
  let W : Finset (Fin n) := {a,b,c}
  have hW : W ⊆ U := by simpa [W, insert_subset_iff] using ⟨hau,hbu,hcu⟩
  have hWc : W.card = 3 := by simp [W, hab, hbc, Ne.symm hca]
  have hWj : Joined T W := by
    have hjx : Joined T ({a} : Finset (Fin n)) := by
      intro P _ i j hi hj hp
      simp only [mem_singleton] at hi hj
      simpa [hi, hj] using hp
    have he : ({a} : Finset (Fin n)) ∪ {a,b,c} = W := by ext z; simp [W]; tauto
    rw [← he]
    exact grow_join ht hjx habc (by simp)
  let S := U.powerset.filter (fun V => V ⊂ U ∧ Joined T V ∧ 3 ≤ V.card)
  have hWs : W ∈ S := by
    simp only [S, mem_filter, mem_powerset]
    exact ⟨hW, ssubset_of_subset_of_ne hW (by intro e; rw [e] at hWc; omega), hWj, by omega⟩
  obtain ⟨V, hVs, hmax⟩ := exists_max_image S Finset.card ⟨W, hWs⟩
  have hv := (mem_filter.mp hVs).2
  obtain ⟨a',b',c',ht',ha',hb',hb'u,hc'u⟩ := cross hj hv.1 (card_pos.mp (by omega : 0 < V.card))
  let Z := V ∪ {a',b',c'}
  have hZu : Z ⊆ U := union_subset hv.1.1 (by
    simpa [insert_subset_iff] using ⟨hv.1.1 ha', hb'u, hc'u⟩)
  have hZj : Joined T Z := grow_join ht hv.2.1 ht' ha'
  have hVz : V ⊂ Z := ssubset_of_subset_of_ne (subset_union_left) (by
    intro he
    have : b' ∈ V := he ▸ (by simp [Z] : b' ∈ Z)
    exact hb' this)
  have he : Z = U := by
    by_contra hn
    have hz : Z ∈ S := mem_filter.mpr
      ⟨mem_powerset.mpr hZu, ssubset_of_subset_of_ne hZu hn, hZj,
        le_trans hv.2.2 (card_le_card hVz.1)⟩
    have := hmax Z hz
    have := card_lt_card hVz
    omega
  exact ⟨V, hv.1, hv.2.1, hv.2.2, a',b',c',ht', he.symm, Or.inl ha'⟩

theorem OMA.solution : OMA.R_mse_3775949_R1.H1 := growth
