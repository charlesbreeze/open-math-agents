import OMAReductions.R_oeis_a279616_R2

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem norm_rep {m : ℕ} (hm : 0 < m) (r : ℤ)
    (hr : (m : ℤ) ∣ r^2 + 2) : ∃ a b : ℤ, a^2 + 2*b^2 = m := by
  let K := Nat.sqrt m
  have hK : K^2 ≤ m := Nat.sqrt_le' m
  by_cases he : K^2 = m
  · exact ⟨K, 0, by simpa using congrArg (fun n : ℕ => (n : ℤ)) he⟩
  have hlt : K^2 < m := lt_of_le_of_ne hK he
  have hcard : m < (K+1)^2 := Nat.lt_succ_sqrt' m
  haveI : NeZero m := ⟨by omega⟩
  let f : Fin (K+1) × Fin (K+1) → ZMod m :=
    fun x => (x.1.val : ZMod m) - (r : ZMod m) * (x.2.val : ZMod m)
  have hc : Fintype.card (ZMod m) < Fintype.card (Fin (K+1) × Fin (K+1)) := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using hcard
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let a : ℤ := (x.1.val : ℤ) - y.1.val
  let b : ℤ := (x.2.val : ℤ) - y.2.val
  have h1 : (m : ℤ) ∣ a - r*b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1
    dsimp [a,b]
    push_cast
    dsimp [f] at hf
    linear_combination hf
  have h2 : (m : ℤ) ∣ a^2 + 2*b^2 := by
    rw [show a^2 + 2*b^2 = (a-r*b)*(a+r*b)+(r^2+2)*b^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left hr _)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    apply hxy
    apply Prod.ext
    · apply Fin.ext
      dsimp [a] at hh
      omega
    · apply Fin.ext
      dsimp [b] at hh
      omega
  have hp : 0 < a^2 + 2*b^2 := by
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have bound (v : ℤ) (hv : -(K : ℤ) ≤ v ∧ v ≤ K) : v^2 ≤ (K : ℤ)^2 := by
    have := mul_nonneg (sub_nonneg.mpr hv.2) (by omega : 0 ≤ (K : ℤ)+v)
    nlinarith only [this]
  have ha : a^2 ≤ (K : ℤ)^2 := by
    apply bound
    dsimp [a]
    have hx := x.1.isLt
    have hy := y.1.isLt
    omega
  have hb : b^2 ≤ (K : ℤ)^2 := by
    apply bound
    dsimp [b]
    have hx := x.2.isLt
    have hy := y.2.isLt
    omega
  have hkz : (K : ℤ)^2 < m := by exact_mod_cast hlt
  have hsmall : a^2 + 2*b^2 < 3*(m : ℤ) := by linarith
  obtain ⟨k, hk⟩ := h2
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hk1 : 1 ≤ k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmz) (by omega : k ≤ 0)
    linarith
  have hk2 : k ≤ 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (by omega : (3 : ℤ) ≤ k) (le_of_lt hmz)
    linarith
  interval_cases k
  · exact ⟨a, b, by simpa using hk⟩
  · have ha2 : (2 : ℤ) ∣ a^2 := ⟨(m : ℤ)-b^2, by nlinarith only [hk]⟩
    have ha' : (2 : ℤ) ∣ a := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow ha2
    obtain ⟨c, hc⟩ := ha'
    exact ⟨b, c, by rw [hc] at hk; nlinarith only [hk]⟩

theorem OMA.solution : OMA.R_oeis_a279616_R2.H1 := by
  intro m r hm hr
  exact norm_rep hm r hr

