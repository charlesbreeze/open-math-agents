import OMAReductions.R_arxiv_2101_03537_R2

/-! Proof draft for the H1 leaf of PR #266242.
The parent reduction PR is still open, so the real module import is not on main yet.
The proof body was checked against a shim containing the exact H1 signature from that PR. -/

theorem OMA.solution : OMA.R_arxiv_2101_03537_R2.H1 := by
  intro m n K G S T hK hrow
  classical
  let r : Fin m → Fin n → Prop := fun i j => G i j = true
  let bad : Finset (Fin n) := T.filter fun j => S.card < K * (S.filter fun i => G i j = true).card
  let V : Finset (Fin n) := T \ bad
  have hbad_sub : bad ⊆ T := Finset.filter_subset _ _
  have hV_sub : V ⊆ T := Finset.sdiff_subset
  by_cases hS : S.Nonempty
  · let Sdup : Finset (Fin m × Fin K) := S ×ˢ Finset.univ
    let rdup : (Fin m × Fin K) → Fin n → Prop := fun x j => r (Prod.fst x) j
    have hSdup : Sdup.Nonempty := by
      obtain ⟨i, hi⟩ := hS
      exact ⟨(i, ⟨0, by omega⟩), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩⟩
    have hdup_degree (j : Fin n) :
        (Sdup.bipartiteBelow rdup j).card = K * (S.filter fun i => G i j = true).card := by
      have hfilter :
          ((S ×ˢ (Finset.univ : Finset (Fin K))).filter
            (fun x : Fin m × Fin K => G (Prod.fst x) j = true)) =
          (S.filter fun i => G i j = true) ×ˢ (Finset.univ : Finset (Fin K)) := by
        exact Finset.filter_product_left (fun i => G i j = true)
      change ((S ×ˢ (Finset.univ : Finset (Fin K))).filter
        (fun x : Fin m × Fin K => G (Prod.fst x) j = true)).card = _
      rw [hfilter]
      simp [Finset.card_product, Fintype.card_fin, Nat.mul_comm]
    have hbad_col_strict (j : Fin n) (hj : j ∈ bad) :
        (S.card : ℚ) < (Sdup.bipartiteBelow rdup j).card := by
      rw [hdup_degree]
      exact_mod_cast (Finset.mem_filter.mp hj).2
    have hbad_col (j : Fin n) (hj : j ∈ bad) :
        (S.card : ℚ) ≤ (Sdup.bipartiteBelow rdup j).card :=
      le_of_lt (hbad_col_strict j hj)
    have hrow_bound (x : Fin m × Fin K) (hx : x ∈ Sdup) :
        (bad.bipartiteAbove rdup x).card < (T.card : ℚ) / (2 * K) := by
      have hi : x.1 ∈ S := (Finset.mem_product.mp hx).1
      have hdeg_sub : bad.bipartiteAbove rdup x ⊆ T.bipartiteAbove r x.1 := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hj, hrel⟩
        exact Finset.mem_filter.mpr ⟨hbad_sub hj, by simpa [rdup] using hrel⟩
      have hdeg := Finset.card_le_card hdeg_sub
      have hdegq :
          ((bad.bipartiteAbove rdup x).card : ℚ) ≤ (T.bipartiteAbove r x.1).card := by
        exact_mod_cast hdeg
      apply (lt_div_iff₀ (by positivity : (0 : ℚ) < 2 * K)).2
      have hrowq :
          (2 * (K : ℚ)) * (T.bipartiteAbove r x.1).card < (T.card : ℚ) := by
        exact_mod_cast hrow x.1 hi
      calc
        ((bad.bipartiteAbove rdup x).card : ℚ) * (2 * (K : ℚ)) ≤
            (T.bipartiteAbove r x.1).card * (2 * (K : ℚ)) :=
          mul_le_mul_of_nonneg_right hdegq (by positivity)
        _ < (T.card : ℚ) := by simpa [mul_comm] using hrowq
    have hdouble_raw := Finset.card_nsmul_lt_card_nsmul_of_le_of_lt'
      (r := rdup) (s := Sdup) (t := bad) (n := (S.card : ℚ))
      (m := (T.card : ℚ) / (2 * K)) hSdup hbad_col hrow_bound
    have hdouble :
        (bad.card : ℚ) * (S.card : ℚ) <
          ((S.card : ℚ) * K) * ((T.card : ℚ) / (2 * K)) := by
      simpa [Sdup, Finset.card_product, Fintype.card_fin, nsmul_eq_mul] using hdouble_raw
    have hSpos : 0 < S.card := Finset.card_pos.mpr hS
    have hSposQ : 0 < (S.card : ℚ) := by exact_mod_cast hSpos
    have hKpos : 0 < K := by omega
    have hKneQ : (K : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hKpos)
    have hcancel : (bad.card : ℚ) < (T.card : ℚ) / 2 := by
      have hmul : (bad.card : ℚ) * (S.card : ℚ) <
          ((T.card : ℚ) / 2) * (S.card : ℚ) := by
        calc
          _ < ((S.card : ℚ) * K) * ((T.card : ℚ) / (2 * K)) := hdouble
          _ = ((T.card : ℚ) / 2) * (S.card : ℚ) := by
            field_simp [hKneQ]
      nlinarith [hmul, hSposQ]
    have htwoQ : (bad.card : ℚ) * 2 < (T.card : ℚ) :=
      (lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)).1 hcancel
    have htwo : bad.card * 2 ≤ T.card := by exact_mod_cast (le_of_lt htwoQ)
    have hbad_half : bad.card ≤ T.card / 2 :=
      (Nat.le_div_iff_mul_le Nat.two_pos).2 htwo
    have hV_card : V.card = T.card - bad.card := by
      simp [V, Finset.card_sdiff_of_subset hbad_sub]
    refine ⟨V, hV_sub, ?_, ?_, ?_⟩
    · rw [hV_card]
      omega
    · intro i hi
      have hdeg_sub : (V.filter fun j => G i j = true) ⊆ (T.filter fun j => G i j = true) := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjV, hG⟩
        exact Finset.mem_filter.mpr ⟨hV_sub hjV, hG⟩
      have hdeg := Finset.card_le_card hdeg_sub
      have hsmall : (2 * K) * (V.filter fun j => G i j = true).card < T.card :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hdeg) (hrow i hi)
      have htwice : 2 * (K * (V.filter fun j => G i j = true).card) < 2 * V.card := by
        calc
          _ = (2 * K) * (V.filter fun j => G i j = true).card := by ring
          _ < T.card := hsmall
          _ ≤ 2 * V.card := by omega
      omega
    · intro j hj
      have hj' := Finset.mem_sdiff.mp hj
      have hnot : ¬ S.card < K * (S.filter fun i => G i j = true).card := by
        intro h
        exact hj'.2 (Finset.mem_filter.mpr ⟨hj'.1, h⟩)
      omega
  · have hSempty : S = ∅ := by
      by_contra hne
      exact hS (Finset.nonempty_iff_ne_empty.mpr hne)
    subst S
    have hbad : bad = ∅ := by
      ext j
      simp [bad]
    have hV : V = T := by simp [V, hbad]
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · simp [hV]
    · rw [hV]
      omega
    · intro i hi
      simp at hi
    · intro j hj
      simp [hV] at hj ⊢
