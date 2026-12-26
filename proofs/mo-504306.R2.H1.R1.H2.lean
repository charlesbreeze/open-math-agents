-- Credit: @bigdegenenergy
-- Source: https://people.math.harvard.edu/~hpasten/preprints/PowJNT.pdf

import OMAReductions.R_mo_504306_R2_H1_R1
private theorem shift (A B c : ℤ) (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ P : Cubic ℤ, P.a = 1 ∧ P.discr ≠ 0 ∧
      (let x := P.b / 3
       let a := P.c - 3 * x ^ 2
       let b := P.d - x ^ 3 - a * x
       max a.natAbs b.natAbs = max A.natAbs B.natAbs) ∧
      ∀ z y : ℤ, y ^ 2 = (c + z) ^ 3 + A * (c + z) + B →
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P.toPoly.eval z → (p : ℤ) ^ 2 ∣ P.toPoly.eval z := by
  let P : Cubic ℤ := ⟨1, 3*c, 3*c^2+A, c^3+A*c+B⟩
  have hd : P.discr = -(4*A^3+27*B^2) := by
    dsimp [P, Cubic.discr]
    ring
  have hx : P.b / 3 = c := by dsimp [P]; omega
  have ha : P.c - 3 * (P.b / 3)^2 = A := by rw [hx]; dsimp [P]; ring
  have hb : P.d - (P.b / 3)^3 - (P.c - 3*(P.b/3)^2)*(P.b/3) = B := by
    rw [ha, hx]; dsimp [P]; ring
  refine ⟨P, rfl, ?_, ?_, ?_⟩
  · rw [hd]; exact neg_ne_zero.mpr h
  · dsimp only
    rw [hb, ha]
  · intro z y hy p hp hdvd
    have he : P.toPoly.eval z = y^2 := by
      rw [hy]
      simp [Cubic.toPoly, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
      ring
    rw [he] at hdvd ⊢
    have hpz : Prime (p : ℤ) := (Nat.prime_iff_prime_int).mp hp
    have hpy : (p : ℤ) ∣ y := hpz.dvd_of_dvd_pow hdvd
    exact pow_dvd_pow_of_dvd hpy 2

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1.H2 := shift
