import OMAReductions.R_mo_514260_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.R_mo_514260_R1

theorem OMA.solution : OMA.R_mo_514260_R1.H1 := by
  classical
  intro V W _ _ _ _ G H _ _ f hn hyp v
  have ec (w : V) : G.edgeFinset.card - G.degree w =
      H.edgeFinset.card - H.degree (f w) := by
    obtain ⟨e⟩ := hyp w
    have he := e.card_edgeFinset_eq
    change (G.induce {w}ᶜ).edgeFinset.card = (H.induce {f w}ᶜ).edgeFinset.card at he
    simpa only [SimpleGraph.card_edgeFinset_induce_compl_singleton,
      SimpleGraph.card_edgeFinset_deleteIncidenceSet] using he
  have ep (w : V) : G.edgeFinset.card + H.degree (f w) =
      H.edgeFinset.card + G.degree w := by
    have := ec w
    have := G.degree_le_card_edgeFinset w
    have := H.degree_le_card_edgeFinset (f w)
    omega
  have hs : (∑ w : V, (G.edgeFinset.card + H.degree (f w))) =
      ∑ w : V, (H.edgeFinset.card + G.degree w) :=
    Finset.sum_congr rfl (fun w _ => ep w)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  rw [Equiv.sum_comp f (fun w => H.degree w), G.sum_degrees_eq_twice_card_edges,
    H.sum_degrees_eq_twice_card_edges] at hs
  have heq : G.edgeFinset.card = H.edgeFinset.card := by
    have hmul : (Fintype.card V - 2) * G.edgeFinset.card =
        (Fintype.card V - 2) * H.edgeFinset.card := by
      have hg : (Fintype.card V - 2) * G.edgeFinset.card + 2 * G.edgeFinset.card =
          Fintype.card V * G.edgeFinset.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ Fintype.card V)]
      have hh : (Fintype.card V - 2) * H.edgeFinset.card + 2 * H.edgeFinset.card =
          Fintype.card V * H.edgeFinset.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ Fintype.card V)]
      nlinarith only [hs, hg, hh]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 2) hmul
  have := ep v
  omega

