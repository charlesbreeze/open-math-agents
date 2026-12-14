import OMAReductions.R_oeis_a391205_R1_H1_R3_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra
namespace A391205Scratch

def sevenAt (c r i : ℕ) : Prop := ∃ k < 14,
  (r^(k+1) / 10^i % 10 = 7 ∨ (k+1)*c^k*r / 10^i % 10 = 7)

def hitAt (c r i : ℕ) : Bool :=
  (List.range 14).any fun k => decide (
    ((r % 10^(i+1))^(k+1) / 10^i % 10 = 7) ∨
    ((k+1)*c^k*(r % 10^(i+1)) / 10^i % 10 = 7))

lemma digit_eq_mod (x i : ℕ) (hi : i < 8) :
    x / 10^i % 10 = (x % 10^(i+1)) / 10^i % 10 := by
  interval_cases i <;> norm_num [Nat.pow_succ] <;> omega

lemma sevenAt_congr (c r s i : ℕ) (hi : i < 8)
    (h : r % 10^(i+1) = s % 10^(i+1)) :
    sevenAt c r i ↔ sevenAt c s i := by
  have hforward (r s : ℕ) (h : r % 10^(i+1) = s % 10^(i+1)) :
      sevenAt c r i → sevenAt c s i := by
    intro hs
    rcases hs with ⟨k, hk, hp | hl⟩
    · refine ⟨k, hk, Or.inl ?_⟩
      have hmod : Nat.ModEq (10^(i+1)) r s := h
      have hpow := Nat.ModEq.pow (k+1) hmod
      change r^(k+1) % 10^(i+1) = s^(k+1) % 10^(i+1) at hpow
      have hd₁ := digit_eq_mod (r^(k+1)) i hi
      have hd₂ := digit_eq_mod (s^(k+1)) i hi
      calc
        s^(k+1) / 10^i % 10 = (s^(k+1) % 10^(i+1)) / 10^i % 10 := hd₂
        _ = (r^(k+1) % 10^(i+1)) / 10^i % 10 := by rw [hpow.symm]
        _ = r^(k+1) / 10^i % 10 := hd₁.symm
        _ = 7 := hp
    · refine ⟨k, hk, Or.inr ?_⟩
      have hmod : Nat.ModEq (10^(i+1)) r s := h
      have hlin := Nat.ModEq.mul_left (k+1) (Nat.ModEq.mul_left (c^k) hmod)
      have hlin' : ((k+1)*(c^k*r)) % 10^(i+1) = ((k+1)*(c^k*s)) % 10^(i+1) := hlin
      have hd₁ := digit_eq_mod ((k+1)*(c^k*r)) i hi
      have hd₂ := digit_eq_mod ((k+1)*(c^k*s)) i hi
      calc
        (k+1)*c^k*s / 10^i % 10 = ((k+1)*(c^k*s)) / 10^i % 10 := by rw [Nat.mul_assoc]
        _ = (((k+1)*(c^k*s)) % 10^(i+1)) / 10^i % 10 := hd₂
        _ = (((k+1)*(c^k*r)) % 10^(i+1)) / 10^i % 10 := by rw [hlin']
        _ = ((k+1)*(c^k*r)) / 10^i % 10 := hd₁.symm
        _ = 7 := by simpa [Nat.mul_assoc] using hl
  constructor
  · exact hforward r s h
  · exact hforward s r h.symm

lemma hitAt_iff_residue (c r i : ℕ) :
    hitAt c r i = true ↔ sevenAt c (r % 10^(i+1)) i := by
  unfold hitAt sevenAt
  simp [List.any_eq_true, List.mem_range]

def startOdd : List ℕ := (List.range 10).filter fun s => s % 2 == 1
def startNonzero : List ℕ := (List.range 10).filter fun s => s % 10 != 0

def children (d : ℕ) (states : List ℕ) : List ℕ :=
  states.flatMap fun s => (List.range 10).map fun t => s + t * 10^d

def nextBad (c d : ℕ) (states : List ℕ) : List ℕ :=
  (children d states).filter fun r => !(hitAt c r d)

def bad1_1 := startOdd.filter fun s => !(hitAt 1 s 0)
def bad1_2 := nextBad 1 1 bad1_1
def bad1_3 := nextBad 1 2 bad1_2
def bad1_4 := nextBad 1 3 bad1_3
def bad1_5 := nextBad 1 4 bad1_4
def bad1_6 := nextBad 1 5 bad1_5

def bad2_1 := startNonzero.filter fun s => !(hitAt 2 s 0)
def bad2_2 := nextBad 2 1 bad2_1
def bad2_3 := nextBad 2 2 bad2_2
def bad2_4 := nextBad 2 3 bad2_3
def bad2_5 := nextBad 2 4 bad2_4
def bad2_6 := nextBad 2 5 bad2_5
def bad2_7 := nextBad 2 6 bad2_6
def bad2_8 := nextBad 2 7 bad2_7

lemma startOdd_mem (r : ℕ) (hodd : r % 2 = 1) : r % 10 ∈ startOdd := by
  have hr : r % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hp : r % 10 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd r (by norm_num : 2 ∣ 10)]
    exact hodd
  simp [startOdd, hr, hp]

lemma startNonzero_mem (r : ℕ) (hnz : r % 10 ≠ 0) : r % 10 ∈ startNonzero := by
  have hr : r % 10 < 10 := Nat.mod_lt _ (by norm_num)
  simp [startNonzero, hr, hnz]

lemma firstDigit (c r : ℕ) (starts : List ℕ) (hs : r % 10 ∈ starts) :
    sevenAt c r 0 ∨ r % 10 ∈ starts.filter fun s => !(hitAt c s 0) := by
  by_cases hh : hitAt c (r % 10) 0 = true
  · left
    have hres := (hitAt_iff_residue c (r % 10) 0).mp hh
    have hseven : sevenAt c (r % 10) 0 := by simpa [Nat.mod_mod] using hres
    have hmod : r % 10 = (r % 10) % 10 := by simp
    exact (sevenAt_congr c r (r % 10) 0 (by norm_num) hmod).mpr hseven
  · right
    apply List.mem_filter.mpr
    refine ⟨hs, ?_⟩
    simp [hh]

lemma nextBad_step (c d : ℕ) (states : List ℕ) {s t : ℕ}
    (hs : s ∈ states) (ht : t < 10) :
    hitAt c (s + t * 10^d) d = true ∨ s + t * 10^d ∈ nextBad c d states := by
  by_cases hh : hitAt c (s + t * 10^d) d = true
  · exact Or.inl hh
  · right
    apply List.mem_filter.mpr
    constructor
    · unfold children
      apply List.mem_flatMap.mpr
      refine ⟨s, hs, ?_⟩
      apply List.mem_map.mpr
      exact ⟨t, List.mem_range.mpr ht, rfl⟩
    · simp [hh]

lemma prefix_extend (r i : ℕ) (hi : i < 8) :
    r % 10^(i+1) = r % 10^i + (r / 10^i % 10) * 10^i := by
  interval_cases i <;> norm_num [Nat.pow_succ] <;> omega

lemma advance (c r i : ℕ) (states : List ℕ) (hi : i < 8)
    (hs : r % 10^i ∈ states) :
    sevenAt c r i ∨ r % 10^(i+1) ∈ nextBad c i states := by
  let s := r % 10^i
  let t := r / 10^i % 10
  have ht : t < 10 := Nat.mod_lt _ (by norm_num)
  have hstep := nextBad_step c i states (by simpa [s] using hs) (by simpa [t] using ht)
  have hp := prefix_extend r i hi
  have hchild : s + t * 10^i = r % 10^(i+1) := by simpa [s, t] using hp.symm
  have hchildlt : s + t * 10^i < 10^(i+1) := by
    rw [hchild]
    exact Nat.mod_lt _ (by positivity)
  rcases hstep with hh | hnext
  · left
    have htmp : sevenAt c (s + t * 10^i) i := by
      have htmp' := (hitAt_iff_residue c (s + t * 10^i) i).mp hh
      simpa [Nat.mod_eq_of_lt hchildlt] using htmp'
    have hmod : r % 10^(i+1) = (s + t * 10^i) % 10^(i+1) := by
      calc
        r % 10^(i+1) = s + t * 10^i := hchild.symm
        _ = (s + t * 10^i) % 10^(i+1) := (Nat.mod_eq_of_lt hchildlt).symm
    exact (sevenAt_congr c r (s + t * 10^i) i hi hmod).mpr htmp
  · right
    rw [← hp] at hnext
    exact hnext

lemma into_target (c r i : ℕ) (hi : i < 8) (h : sevenAt c r i) :
    ∃ k j : ℕ, k < 14 ∧ j < 8 ∧
      (r^(k+1) / 10^j % 10 = 7 ∨ (k+1)*c^k*r / 10^j % 10 = 7) := by
  rcases h with ⟨k, hk, hp | hl⟩
  · exact ⟨k, i, hk, hi, Or.inl hp⟩
  · exact ⟨k, i, hk, hi, Or.inr (by simpa [Nat.mul_assoc] using hl)⟩

lemma bad1_6_empty : bad1_6 = [] := by decide
lemma bad2_8_empty : bad2_8 = [] := by decide

theorem c1 (r : ℕ) (hodd : r % 2 = 1) :
    ∃ k i : ℕ, k < 14 ∧ i < 8 ∧
      (r^(k+1) / 10^i % 10 = 7 ∨ (k+1)*1^k*r / 10^i % 10 = 7) := by
  have hs := startOdd_mem r hodd
  rcases firstDigit 1 r startOdd hs with h | h
  · exact into_target 1 r 0 (by norm_num) h
  · have h1 : r % 10 ∈ bad1_1 := by simpa [bad1_1] using h
    rcases advance 1 r 1 bad1_1 (by norm_num) h1 with h | h
    · exact into_target 1 r 1 (by norm_num) h
    · have h2 : r % 10^2 ∈ bad1_2 := by simpa [bad1_2] using h
      rcases advance 1 r 2 bad1_2 (by norm_num) h2 with h | h
      · exact into_target 1 r 2 (by norm_num) h
      · have h3 : r % 10^3 ∈ bad1_3 := by simpa [bad1_3] using h
        rcases advance 1 r 3 bad1_3 (by norm_num) h3 with h | h
        · exact into_target 1 r 3 (by norm_num) h
        · have h4 : r % 10^4 ∈ bad1_4 := by simpa [bad1_4] using h
          rcases advance 1 r 4 bad1_4 (by norm_num) h4 with h | h
          · exact into_target 1 r 4 (by norm_num) h
          · have h5 : r % 10^5 ∈ bad1_5 := by simpa [bad1_5] using h
            rcases advance 1 r 5 bad1_5 (by norm_num) h5 with h | h
            · exact into_target 1 r 5 (by norm_num) h
            · have hend : r % 10^6 ∈ bad1_6 := by simpa [bad1_6] using h
              rw [bad1_6_empty] at hend
              simp at hend

theorem c2 (r : ℕ) (hnz : r % 10 ≠ 0) :
    ∃ k i : ℕ, k < 14 ∧ i < 8 ∧
      (r^(k+1) / 10^i % 10 = 7 ∨ (k+1)*2^k*r / 10^i % 10 = 7) := by
  have hs := startNonzero_mem r hnz
  rcases firstDigit 2 r startNonzero hs with h | h
  · exact into_target 2 r 0 (by norm_num) h
  · have h1 : r % 10 ∈ bad2_1 := by simpa [bad2_1] using h
    rcases advance 2 r 1 bad2_1 (by norm_num) h1 with h | h
    · exact into_target 2 r 1 (by norm_num) h
    · have h2 : r % 10^2 ∈ bad2_2 := by simpa [bad2_2] using h
      rcases advance 2 r 2 bad2_2 (by norm_num) h2 with h | h
      · exact into_target 2 r 2 (by norm_num) h
      · have h3 : r % 10^3 ∈ bad2_3 := by simpa [bad2_3] using h
        rcases advance 2 r 3 bad2_3 (by norm_num) h3 with h | h
        · exact into_target 2 r 3 (by norm_num) h
        · have h4 : r % 10^4 ∈ bad2_4 := by simpa [bad2_4] using h
          rcases advance 2 r 4 bad2_4 (by norm_num) h4 with h | h
          · exact into_target 2 r 4 (by norm_num) h
          · have h5 : r % 10^5 ∈ bad2_5 := by simpa [bad2_5] using h
            rcases advance 2 r 5 bad2_5 (by norm_num) h5 with h | h
            · exact into_target 2 r 5 (by norm_num) h
            · have h6 : r % 10^6 ∈ bad2_6 := by simpa [bad2_6] using h
              rcases advance 2 r 6 bad2_6 (by norm_num) h6 with h | h
              · exact into_target 2 r 6 (by norm_num) h
              · have h7 : r % 10^7 ∈ bad2_7 := by simpa [bad2_7] using h
                rcases advance 2 r 7 bad2_7 (by norm_num) h7 with h | h
                · exact into_target 2 r 7 (by norm_num) h
                · have hend : r % 10^8 ∈ bad2_8 := by simpa [bad2_8] using h
                  rw [bad2_8_empty] at hend
                  simp at hend

theorem main : ∀ c r : ℕ,
    (c = 1 ∧ r % 2 = 1 ∨ c = 2 ∧ r % 10 ≠ 0) → r < 10^8 →
      ∃ k i : ℕ, k < 14 ∧ i < 8 ∧
        (r^(k+1) / 10^i % 10 = 7 ∨ (k+1)*c^k*r / 10^i % 10 = 7) := by
  intro c r hc hr
  rcases hc with ⟨rfl, ho⟩ | ⟨rfl, hnz⟩
  · simpa using c1 r ho
  · exact c2 r hnz

end A391205Scratch



theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R3_H2_R1.H1 := by
  exact A391205Scratch.main
