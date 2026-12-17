import OMAReductions.R_mo_83435_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6


open scoped BigOperators

namespace Mo83435Proof

private theorem log_prime_prod (s : Finset ℕ) (a : ℕ → ℕ) :
    Real.log (↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ a i) : ℝ) =
      ∑ i ∈ s, (a i : ℝ) * Real.log (Nat.nth Nat.Prime i : ℝ) := by
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_nth_prime i).ne_zero))]
  simp only [Real.log_pow]

private theorem prime_prod_factorization (s : Finset ℕ) (a : ℕ → ℕ)
    (j : ℕ) (hj : j ∈ s) :
    (∏ i ∈ s, Nat.nth Nat.Prime i ^ a i).factorization (Nat.nth Nat.Prime j) = a j := by
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (Nat.prime_nth_prime i).ne_zero)]
  simp only [(Nat.prime_nth_prime _).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp
  · intro i _ hij
    exact if_neg (fun h => hij (Nat.nth_injective Nat.infinite_setOfPred_prime h))

private theorem prime_logs_li :
    LinearIndependent ℚ (fun k : ℕ => Real.log (Nat.nth Nat.Prime k : ℝ)) := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s c hc j hj
  let a : ℕ → ℕ := fun i => (c i).toNat
  let b : ℕ → ℕ := fun i => (-c i).toNat
  have hsplit (i : ℕ) : (c i : ℝ) = (a i : ℝ) - (b i : ℝ) := by
    exact_mod_cast ((c i).toNat_sub_toNat_neg).symm
  have hsum : (∑ i ∈ s, ((a i : ℝ) - (b i : ℝ)) * Real.log (Nat.nth Nat.Prime i : ℝ)) = 0 := by
    simpa only [zsmul_eq_mul, hsplit] using hc
  have hlog : Real.log (↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ a i) : ℝ) =
      Real.log (↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ b i) : ℝ) := by
    rw [log_prime_prod, log_prime_prod]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [sub_mul] using hsum
  have hpos (d : ℕ → ℕ) : (0 : ℝ) < ↑(∏ i ∈ s, Nat.nth Nat.Prime i ^ d i) := by
    simp only [Nat.cast_prod, Nat.cast_pow]
    exact Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (Nat.prime_nth_prime i).pos) _)
  have hprod : (∏ i ∈ s, Nat.nth Nat.Prime i ^ a i) = ∏ i ∈ s, Nat.nth Nat.Prime i ^ b i := by
    exact_mod_cast (Real.log_injOn_pos (hpos a) (hpos b) hlog)
  have hexp : a j = b j := by
    rw [← prime_prod_factorization s a j hj, ← prime_prod_factorization s b j hj, hprod]
  rw [← (c j).toNat_sub_toNat_neg]
  change (a j : ℤ) - (b j : ℤ) = 0
  rw [hexp, sub_self]

end Mo83435Proof

theorem OMA.solution : OMA.R_mo_83435_R1.H1 := by
  simpa only [OMA.R_mo_83435_R1.H1, pow_one] using Mo83435Proof.prime_logs_li
