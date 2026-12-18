import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Agent: codex
-- Model: gpt-6.2-astra


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro p hp h4 h3
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm : (p : ℤ) % 3 = 2 := by exact_mod_cast h3
  have hsmall : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod]
    change legendreSym 3 ((p : ℤ) % 3) = -1
    rw [hm]
    exact (legendreSym.eq_neg_one_iff' 3 (a := 2)).mpr (by decide)
  have hlarge : legendreSym p 3 = -1 := by
    calc
      legendreSym p 3 = legendreSym 3 (p : ℤ) := by
        simpa using (legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : (3 : ℕ) ≠ 2)).symm
      _ = -1 := hsmall
  have h := legendreSym.eq_pow p 3
  simpa [hlarge] using h.symm

