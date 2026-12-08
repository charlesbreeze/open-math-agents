import OMAReductions.R_oeis_a380494_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.R_oeis_a380494_R1_H2_R1_H1_R1

open OMA.S_oeis_a380494

/-- The initial prime occurrences, whose values equal their indices. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 7 → p.Prime → a p = p

/-- The remaining prime occurrences and their order after the initial block. -/
def H2 : Prop :=
  ∃ t : ℕ → ℕ,
    (∀ p, 7 < p → p ≤ 113 → p.Prime → a (t p + 1) = p) ∧
    (∀ q, 7 < q → q ≤ 113 → q.Prime → 6 < t q) ∧
    (∀ p q, 7 < p → p ≤ 113 → p.Prime → q.Prime → p < q →
      q ≤ 113 → t p < t q)

theorem main : H1 → H2 → OMA.R_oeis_a380494_R1_H2_R1.H1 := by
  rintro hsmall ⟨t, hvalue, hlower, horder⟩
  let u : ℕ → ℕ := fun p => if p ≤ 7 then p - 1 else t p
  refine ⟨u, ?_, ?_⟩
  · intro p hp113 hp
    by_cases hp7 : p ≤ 7
    · simpa [u, hp7, Nat.sub_add_cancel hp.two_le] using hsmall p hp7 hp
    · have hpLarge : 7 < p := by omega
      simpa [u, hp7] using hvalue p hpLarge hp113 hp
  · intro p q hp hq hpq hq113
    by_cases hp7 : p ≤ 7
    · by_cases hq7 : q ≤ 7
      · simp only [u, if_pos hp7, if_pos hq7]
        omega
      · have hqLarge : 7 < q := by omega
        have hidx := hlower q hqLarge hq113 hq
        simp only [u, if_pos hp7, if_neg hq7]
        omega
    · have hpLarge : 7 < p := by omega
      have hq7 : ¬ q ≤ 7 := by omega
      have hidx := horder p q hpLarge (by omega) hp hq hpq hq113
      simp only [u, if_neg hp7, if_neg hq7]
      exact hidx

end OMA.R_oeis_a380494_R1_H2_R1_H1_R1
