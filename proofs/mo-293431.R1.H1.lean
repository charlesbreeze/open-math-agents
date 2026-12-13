import OMAReductions.R_mo_293431_R1

open Polynomial

private abbrev CoeffRing := PowerSeries ℚ

private noncomputable def quad : Polynomial CoeffRing :=
  Polynomial.X ^ 2 - Polynomial.C (PowerSeries.X : CoeffRing)

private lemma x_not_square (r : CoeffRing) : r ^ 2 ≠ PowerSeries.X := by
  intro hr
  have h0 : PowerSeries.constantCoeff r ^ 2 = 0 := by
    simpa using congrArg (PowerSeries.constantCoeff : CoeffRing →+* ℚ) hr
  have hc : PowerSeries.constantCoeff r = 0 := by
    have hmul : PowerSeries.constantCoeff r * PowerSeries.constantCoeff r = 0 := by
      simpa [pow_two] using h0
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact h
  have h1 := congrArg (PowerSeries.coeff 1) hr
  have hcontr : (PowerSeries.coeff 0 r) * (PowerSeries.coeff 1 r) +
      (PowerSeries.coeff 1 r) * (PowerSeries.coeff 0 r) = 1 := by
    simpa [pow_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] using h1
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc] at hcontr

private theorem quad_irreducible : Irreducible quad := by
  have hmonic : quad.Monic := by
    simpa [quad] using
      (Polynomial.monic_X_pow_sub_C (PowerSeries.X : CoeffRing) (by decide : 2 ≠ 0))
  have hdeg : quad.natDegree = 2 := by
    simp [quad]
  by_contra hnot
  obtain ⟨a, b, h0, h1⟩ :=
    (hmonic.not_irreducible_iff_exists_add_mul_eq_coeff hdeg).mp hnot
  have hcoeff0 : quad.coeff 0 = -(PowerSeries.X : CoeffRing) := by
    simp [quad]
  have hcoeff1 : quad.coeff 1 = 0 := by
    simp [quad]
  have hab : a + b = 0 := by
    calc
      a + b = quad.coeff 1 := h1.symm
      _ = 0 := hcoeff1
  have hb : b = -a := add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hab)
  have hmul : -(PowerSeries.X : CoeffRing) = a * b := hcoeff0.symm.trans h0
  have hneg : -(PowerSeries.X : CoeffRing) = -(a * a) := by
    calc
      -(PowerSeries.X : CoeffRing) = a * b := hmul
      _ = -(a * a) := by rw [hb]; ring
  have hsquare : a ^ 2 = PowerSeries.X := by
    have h := neg_injective hneg
    simpa [pow_two] using h.symm
  exact x_not_square a hsquare

theorem OMA.solution : OMA.R_mo_293431_R1.H1 := by
  change Irreducible
    (Polynomial.X ^ 2 - Polynomial.C (MvPowerSeries.X () : OMA.S_mo_293431.PS Unit))
  simpa [OMA.S_mo_293431.PS, CoeffRing, quad, PowerSeries.X] using quad_irreducible

