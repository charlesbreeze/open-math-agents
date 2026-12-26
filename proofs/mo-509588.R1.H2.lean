-- Credit: @bigdegenenergy

import OMAReductions.R_mo_509588_R1
open Nat
private theorem factors (k m : ℕ) (hm : 0 < m)
    (h₁ : primorial (Nat.nth Nat.Prime k) ∣ m)
    (h₂ : m ∣ (primorial (Nat.nth Nat.Prime k)) ^ m) :
    m.primeFactors = (Finset.range (k+1)).image (Nat.nth Nat.Prime) := by
  have hp : 0 < primorial (Nat.nth Nat.Prime k) := primorial_pos _
  have he : m.primeFactors = (primorial (Nat.nth Nat.Prime k)).primeFactors := by
    apply le_antisymm
    · exact (Nat.primeFactors_mono h₂ (pow_ne_zero _ hp.ne')).trans_eq
        (Nat.primeFactors_pow _ hm.ne')
    · exact Nat.primeFactors_mono h₁ hm.ne'
  rw [he]
  ext r
  simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hr, hd, _⟩
    have hle := (hr.dvd_primorial_iff).mp hd
    have hc : Nat.count Nat.Prime r ≤ k := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
      rwa [Nat.nth_count hr]
    exact ⟨Nat.count Nat.Prime r, by omega, Nat.nth_count hr⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.prime_nth_prime _, (Nat.prime_nth_prime _).dvd_primorial_iff.mpr
      ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)), hp.ne'⟩

theorem OMA.solution : OMA.R_mo_509588_R1.H2 := factors
