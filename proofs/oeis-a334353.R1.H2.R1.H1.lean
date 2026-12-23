import OMAReductions.R_oeis_a334353_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

/-! Combine the blockwise power relations using disjointness and cancel the denominators. -/
namespace A334353Proof
open Finset

theorem combine : OMA.R_oeis_a334353_R1_H2_R1.H1 := by
  classical
  intro k hk F hdis hblocks J f a t heq
  choose S hS u v hv he using fun i => hblocks i f
  have hpair : (J : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    exact Disjoint.mono (hS i) (hS j) (hdis i j hij)
  have hprod :
      (∏ i ∈ J, ∏ p ∈ F i, (p+1)^(f p)) * (∏ i ∈ J, u i)^k =
      (∏ p ∈ J.biUnion S, (p+1)) * (∏ i ∈ J, v i)^k := by
    calc
      _ = ∏ i ∈ J, ((∏ p ∈ F i, (p+1)^(f p)) * (u i)^k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ = ∏ i ∈ J, ((∏ p ∈ S i, (p+1)) * (v i)^k) :=
        Finset.prod_congr rfl fun i hi => he i
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_biUnion hpair]
  have hpow : (a * (∏ p ∈ J.biUnion S, (p+1))) * (∏ i ∈ J, v i)^k =
      (t * (∏ i ∈ J, u i))^k := by
    rw [mul_pow, ← heq]
    calc
      _ = a * ((∏ p ∈ J.biUnion S, (p+1)) * (∏ i ∈ J, v i)^k) := by ring
      _ = _ := by rw [← hprod]; ring
  have hdvd : (∏ i ∈ J, v i) ∣ t * (∏ i ∈ J, u i) := by
    apply (Nat.pow_dvd_pow_iff hk.ne').mp
    exact ⟨a * (∏ p ∈ J.biUnion S, (p+1)), by rw [← hpow]; ring⟩
  obtain ⟨b, hb⟩ := hdvd
  have hvpos : 0 < ∏ i ∈ J, v i := Finset.prod_pos fun i hi => hv i
  refine ⟨J.biUnion S, ?_, b, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, hi, hS i hpi⟩
  · rw [hb, mul_pow] at hpow
    exact (Nat.mul_right_cancel (pow_pos hvpos _) (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hpow))

end A334353Proof

theorem OMA.solution : OMA.R_oeis_a334353_R1_H2_R1.H1 := A334353Proof.combine
