import OMAReductions.R_oeis_a282175_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a282175

private theorem sfprod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have hap := hs a (by simp)
    have hsp : ∀ p ∈ s, p.Prime := fun p hp => hs p (by simp [hp])
    refine ⟨Nat.Coprime.prod_right (fun p hp => ?_), hap.squarefree, ih hsp⟩
    exact (Nat.coprime_primes hap (hsp p hp)).mpr (fun h => ha (h ▸ hp))

private theorem witness (n : ℕ) (s t : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hsc : s.card = n) (htc : t.card = n)
    (he : (∏ p ∈ s, p) + 2^n = ∏ p ∈ t, p) : ∃ M, Good n M := by
  refine ⟨∏ p ∈ s, p, sfprod s hs, ?_, ?_, ?_⟩
  · rw [Nat.primeFactors_prod hs, hsc]
  · rw [he]; exact sfprod t ht
  · rw [he, Nat.primeFactors_prod ht, htc]

theorem OMA.solution : OMA.R_oeis_a282175_R1.H1 := by
  intro n hn hn'
  interval_cases n
  · exact witness 1 {3} {5} (by simp <;> norm_num) (by simp <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact witness 2 {2,3} {2,5} (by simp <;> norm_num) (by simp <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact witness 3 {2,5,7} {2,3,13} (by simp <;> norm_num) (by simp <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact witness 4 {2,5,7,29} {2,3,11,31} (by simp <;> norm_num) (by simp <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact witness 5 {2,3,13,19,29} {2,5,11,17,23} (by simp <;> norm_num) (by simp <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact witness 6 {2,5,7,11,23,101} {2,3,13,17,19,71} (by simp <;> norm_num) (by simp <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact witness 7 {2,3,7,17,37,41,59} {2,5,11,13,23,29,67} (by simp <;> norm_num) (by simp <;> norm_num)
      (by decide) (by decide) (by decide)
