import OMAReductions.R_mo_194216_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem jacobi_prime (h p : ℕ) (hh : 0 < h) (hp : p.Prime)
    (hd : p ∣ h) : jacobiSym (p : ℤ) (4*h-1) = 1 := by
  have hq : (4*h-1) % 4 = 3 := by omega
  have hqo : Odd (4*h-1) := Nat.odd_iff.mpr (by omega)
  rcases hd with ⟨k, hk⟩
  by_cases hp2 : p = 2
  · subst p
    have h8 : (4*h-1) % 8 = 7 := by omega
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two hqo,
      ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show (4*h-1)%2 ≠ 0 by omega, h8]
  · have hpo : Odd p := hp.odd_of_ne_two hp2
    have he : jacobiSym ((4*h-1 : ℕ) : ℤ) p = jacobiSym (-1) p := by
      apply jacobiSym.mod_left'
      change ((4*h-1 : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)]
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-4*(k : ℤ), ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ 4*h)]
      push_cast
      rw [hk]
      push_cast
      ring
    rw [jacobiSym.at_neg_one hpo] at he
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have := Nat.odd_iff.mp hpo
      omega
    rcases hp4 with hp4 | hp4
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hp4 hqo, he,
        ZMod.χ₄_nat_one_mod_four hp4]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hp4 hq, he,
        ZMod.χ₄_nat_three_mod_four hp4]
      norm_num

private theorem jacobi_divisor (h : ℕ) (hh : 0 < h) (d : ℕ) (hd : d ∣ h^2) :
    jacobiSym (d : ℤ) (4*h-1) = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h0 : d = 0
    · subst d
      have : h^2 = 0 := zero_dvd_iff.mp hd
      have : h ≠ 0 := by omega
      exact False.elim ((pow_ne_zero _ this) ‹h^2 = 0›)
    by_cases h1 : d = 1
    · subst d
      simp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨k, hk⟩ := hpd
    have hkpos : 0 < k := by
      by_contra! hn
      simp [show k = 0 by omega] at hk
      exact h0 hk
    have hkl : k < d := by rw [hk]; nlinarith [hp.two_le]
    have hkd : k ∣ d := ⟨p, by rw [hk]; ring⟩
    have hph : p ∣ h := hp.dvd_of_dvd_pow ((show p ∣ d from ⟨k, hk⟩).trans hd)
    rw [hk, Nat.cast_mul, jacobiSym.mul_left, jacobi_prime h p hh hp hph,
      ih k hkl (hkd.trans hd), mul_one]

theorem OMA.solution : OMA.R_mo_194216_R1_H1_R1.H2 := by
  intro h d hh hd
  exact jacobi_divisor h hh d hd

