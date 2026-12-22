import OMAReductions.R_oeis_a300752_R1_H2_R2

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a300752_R1_H2_R2.H1 := by
  intro p c s d hp hodd hc hsd
  have hc' : p ∣ c ^ 2 + 1 := dvd_trans (dvd_mul_left p 2) hc
  have hsd' : p ∣ s ^ 2 + d ^ 2 := dvd_trans (dvd_mul_left p 2) hsd
  have hprod : p ∣ (d - c * s) * (d + c * s) := by
    have hh : p ∣ (s ^ 2 + d ^ 2) - (c ^ 2 + 1) * s ^ 2 :=
      dvd_sub hsd' (dvd_mul_of_dvd_left hc' _)
    convert hh using 1 <;> ring
  have heven : ∀ x : ℤ, 2 ∣ x ^ 2 ↔ 2 ∣ x := by
    intro x
    constructor
    · intro h
      have hh : (2 : ℤ) ∣ x * x := by simpa only [pow_two] using h
      exact (Int.prime_two.dvd_mul.mp hh).elim id id
    · intro h
      exact dvd_pow h (by decide : 2 ≠ 0)
  have hc2 : ¬ 2 ∣ c := by
    intro h
    have h' : 2 ∣ c ^ 2 := dvd_pow h (by decide : 2 ≠ 0)
    have h'' : 2 ∣ c ^ 2 + 1 := dvd_trans (dvd_mul_right 2 p) hc
    have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub h'' h'
    norm_num at this
  have hcodd : c % 2 = 1 := by omega
  have hpar : 2 ∣ s ^ 2 + d ^ 2 := dvd_trans (dvd_mul_right 2 p) hsd
  have hsmod : s % 2 = d % 2 := by
    have hs : s % 2 = 0 ∨ s % 2 = 1 := by omega
    have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hs with hs | hs <;> rcases hd with hd | hd
    · omega
    · have hs' : 2 ∣ s := by omega
      have : 2 ∣ d ^ 2 := (dvd_add_right ((heven s).mpr hs')).mp hpar
      have := (heven d).mp this
      omega
    · have hd' : 2 ∣ d := by omega
      have : 2 ∣ s ^ 2 := (dvd_add_left ((heven d).mpr hd')).mp hpar
      have := (heven s).mp this
      omega
    · omega
  have hminus : 2 ∣ d - c * s := by
    rw [Int.dvd_iff_emod_eq_zero]
    rw [Int.sub_emod, Int.mul_emod, hcodd]
    omega
  have hplus : 2 ∣ d + c * s := by
    rw [Int.dvd_iff_emod_eq_zero]
    rw [Int.add_emod, Int.mul_emod, hcodd]
    omega
  have cop : IsCoprime (2 : ℤ) p := Int.prime_two.coprime_iff_not_dvd.mpr hodd
  rcases hp.dvd_mul.mp hprod with h | h
  · exact Or.inl (cop.mul_dvd hminus h)
  · exact Or.inr (cop.mul_dvd hplus h)

