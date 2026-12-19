import OMAReductions.R_oeis_a339185_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from reductions/oeis-a339185.R1.H1.R1.lean

-- Reduction oeis-a339185.R1.H1.R1 of step oeis-a339185.R1.H1
-- Credit: @AaronChapman
-- Split the finite H1 range at n = 8: small consecutive-prime windows (≤ 4289) vs larger ones
-- (up to ~1.05e6 for n = 13). Each band is an independent existential witness chase.

namespace OMA.R_oeis_a339185_R1_H1_R1

open OMA.S_oeis_a339185

/-- Small band: `2 < n ≤ 8` (witness primes ≤ 4289). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 8 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

/-- Large band: `8 < n ≤ 14` (witness primes up to ~1.05e6). -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 14 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

theorem main : H1 → H2 → OMA.R_oeis_a339185_R1.H1 := by
  intro h1 h2 n hn hn14
  by_cases h : n ≤ 8
  · exact h1 n hn h
  · exact h2 n (by omega) hn14

end OMA.R_oeis_a339185_R1_H1_R1

-- retrigger check-proof


-- Adapted from proofs/oeis-a339185.R1.H1.R1.H1.lean
namespace Child0
-- Step oeis-a339185.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a339185.R1.H1.R1
-- Credit: @lennyRug
-- Explicit witnesses for n = 3..8. The index of each prime is certified through a Boolean
-- trial-division test pb (valid below 66^2) and a kernel evaluation of Nat.count; the number of
-- prime factors of each sum comes from an explicit factorisation and Nat.primeFactorsList_unique.

open OMA.S_oeis_a339185

namespace OMA.A339185Small

def pb (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ ∀ m ∈ List.range 66, m < 2 ∨ p < m * m ∨ p % m ≠ 0)

lemma pb_iff (p : ℕ) (hp : p < 4356) : pb p = true ↔ p.Prime := by
  unfold pb
  rw [decide_eq_true_iff, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm66 : m < 66 := by
      by_contra hge
      have h66 : 66 ≤ m := not_lt.mp hge
      have hbig : 66 * 66 ≤ m * m := Nat.mul_le_mul h66 h66
      omega
    rcases h m (List.mem_range.mpr hm66) with h1 | h1 | h1
    · omega
    · exact absurd hmm (not_le.mpr h1)
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m _ => ?_⟩
    by_cases h1 : m < 2
    · exact Or.inl h1
    · by_cases h3 : p < m * m
      · exact Or.inr (Or.inl h3)
      · refine Or.inr (Or.inr fun hmod => ?_)
        exact h m (by omega) (Nat.le_sqrt.mpr (not_lt.mp h3)) (Nat.dvd_of_mod_eq_zero hmod)

lemma count_eq (N : ℕ) (hN : N ≤ 4356) :
    Nat.count Nat.Prime N = Nat.count (fun p => pb p = true) N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have hk : k < 4356 := by omega
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    by_cases h : k.Prime
    · rw [if_pos h, if_pos ((pb_iff k hk).mpr h)]
    · rw [if_neg h, if_neg (fun hb => h ((pb_iff k hk).mp hb))]

lemma nthp (p k : ℕ) (hp : p < 4356) (hb : pb p = true)
    (hc : Nat.count (fun q => pb q = true) p = k) : Nat.nth Nat.Prime k = p := by
  rw [← hc, ← count_eq p hp.le]
  exact Nat.nth_count ((pb_iff p hp).mp hb)

set_option maxRecDepth 1000000 in
lemma n2 : Nat.nth Nat.Prime 2 = 5 :=
  nthp 5 2 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n3 : Nat.nth Nat.Prime 3 = 7 :=
  nthp 7 3 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n4 : Nat.nth Nat.Prime 4 = 11 :=
  nthp 11 4 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n5 : Nat.nth Nat.Prime 5 = 13 :=
  nthp 13 5 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n12 : Nat.nth Nat.Prime 12 = 41 :=
  nthp 41 12 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n13 : Nat.nth Nat.Prime 13 = 43 :=
  nthp 43 13 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n14 : Nat.nth Nat.Prime 14 = 47 :=
  nthp 47 14 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n15 : Nat.nth Nat.Prime 15 = 53 :=
  nthp 53 15 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n16 : Nat.nth Nat.Prime 16 = 59 :=
  nthp 59 16 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n28 : Nat.nth Nat.Prime 28 = 109 :=
  nthp 109 28 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n29 : Nat.nth Nat.Prime 29 = 113 :=
  nthp 113 29 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n30 : Nat.nth Nat.Prime 30 = 127 :=
  nthp 127 30 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n31 : Nat.nth Nat.Prime 31 = 131 :=
  nthp 131 31 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n32 : Nat.nth Nat.Prime 32 = 137 :=
  nthp 137 32 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n33 : Nat.nth Nat.Prime 33 = 139 :=
  nthp 139 33 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n34 : Nat.nth Nat.Prime 34 = 149 :=
  nthp 149 34 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n103 : Nat.nth Nat.Prime 103 = 569 :=
  nthp 569 103 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n104 : Nat.nth Nat.Prime 104 = 571 :=
  nthp 571 104 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n105 : Nat.nth Nat.Prime 105 = 577 :=
  nthp 577 105 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n106 : Nat.nth Nat.Prime 106 = 587 :=
  nthp 587 106 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n107 : Nat.nth Nat.Prime 107 = 593 :=
  nthp 593 107 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n108 : Nat.nth Nat.Prime 108 = 599 :=
  nthp 599 108 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n109 : Nat.nth Nat.Prime 109 = 601 :=
  nthp 601 109 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n110 : Nat.nth Nat.Prime 110 = 607 :=
  nthp 607 110 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n582 : Nat.nth Nat.Prime 582 = 4253 :=
  nthp 4253 582 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n583 : Nat.nth Nat.Prime 583 = 4259 :=
  nthp 4259 583 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n584 : Nat.nth Nat.Prime 584 = 4261 :=
  nthp 4261 584 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n585 : Nat.nth Nat.Prime 585 = 4271 :=
  nthp 4271 585 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n586 : Nat.nth Nat.Prime 586 = 4273 :=
  nthp 4273 586 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n587 : Nat.nth Nat.Prime 587 = 4283 :=
  nthp 4283 587 (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma n588 : Nat.nth Nat.Prime 588 = 4289 :=
  nthp 4289 588 (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w3 : (consecSum 32 3).primeFactorsList.length = 3 := by
  have hs : consecSum 32 3 = 425 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n32, n33, n34]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 425) (l := [5, 5, 17]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w4 : (consecSum 2 4).primeFactorsList.length = 4 := by
  have hs : consecSum 2 4 = 36 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n2, n3, n4, n5]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 36) (l := [2, 2, 3, 3]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w5 : (consecSum 12 5).primeFactorsList.length = 5 := by
  have hs : consecSum 12 5 = 243 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n12, n13, n14, n15, n16]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 243) (l := [3, 3, 3, 3, 3]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w6 : (consecSum 28 6).primeFactorsList.length = 6 := by
  have hs : consecSum 28 6 = 756 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n28, n29, n30, n31, n32, n33]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 756) (l := [2, 2, 3, 3, 3, 7]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w7 : (consecSum 582 7).primeFactorsList.length = 7 := by
  have hs : consecSum 582 7 = 29889 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n582, n583, n584, n585, n586, n587, n588]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 29889) (l := [3, 3, 3, 3, 3, 3, 41]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

lemma w8 : (consecSum 103 8).primeFactorsList.length = 8 := by
  have hs : consecSum 103 8 = 4704 := by
    unfold consecSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.reduceAdd,
      zero_add, n103, n104, n105, n106, n107, n108, n109, n110]
  rw [hs]
  have hperm := Nat.primeFactorsList_unique (n := 4704) (l := [2, 2, 2, 2, 2, 3, 7, 7]) (by norm_num)
    (by decide)
  rw [← hperm.length_eq]
  rfl

end OMA.A339185Small

open OMA.A339185Small in
theorem result : OMA.R_oeis_a339185_R1_H1_R1.H1 := by
  intro n hn hn8
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨32, w3⟩
  · exact ⟨2, w4⟩
  · exact ⟨12, w5⟩
  · exact ⟨28, w6⟩
  · exact ⟨582, w7⟩
  · exact ⟨103, w8⟩

end Child0

-- Adapted from proofs/oeis-a339185.R1.H1.R1.H2.lean
namespace Child1

/-!
Explicit consecutive-prime windows for OEIS A339185.
Starting primes: https://oeis.org/A339185 (Bergot and Israel).
The symbolic prime-count argument and windows 9..14 follow @ilpoli's
LTS notes #2055720, #2055722, #2055723 on this target (2026-12-09).
Credit: @AaronChapman — single-step `oeis-a339185.R1.H1.R1.H2` (n = 9..14 only).
The primality, complete prime intervals, and sum factorizations are checked
by the Lean kernel; no numerical prime rank is assumed.
-/

open scoped BigOperators
open OMA.S_oeis_a339185

namespace A339185Windows

private def primesIn (a b : ℕ) : Finset ℕ :=
  @Finset.filter ℕ Nat.Prime Nat.decidablePrime' (Finset.Ico a b)

/-- Certify a whole prime interval using one proper divisor for each omitted integer. -/
private theorem interval_certificate (a b : ℕ) (ps : Finset ℕ) (ds : Array ℕ)
    (hp : ∀ p ∈ ps, p.Prime)
    (hr : ∀ p ∈ ps, a ≤ p ∧ p < b)
    (hc : ∀ j : Fin (b - a),
      a + j.val ∈ ps ∨
        (1 < ds[j.val]! ∧ ds[j.val]! < a + j.val ∧
          (a + j.val) % ds[j.val]! = 0)) :
    primesIn a b = ps := by
  ext x
  simp only [primesIn, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ha, hb⟩, hx⟩
    have h := hc ⟨x - a, by omega⟩
    simp only [Nat.add_sub_of_le ha] at h
    rcases h with h | ⟨hd1, hdx, hd⟩
    · exact h
    · have hdiv := (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero hd)
      omega
  · intro hx
    exact ⟨hr x hx, hp x hx⟩

private theorem count_add_card {a b : ℕ} (hab : a ≤ b) :
    Nat.count Nat.Prime a + (primesIn a b).card = Nat.count Nat.Prime b := by
  have hdis : Disjoint ((Finset.range a).filter Nat.Prime) (primesIn a b) := by
    rw [Finset.disjoint_left]
    simp only [primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    intro x h1 h2
    omega
  have hunion : (Finset.range a).filter Nat.Prime ∪ primesIn a b =
      (Finset.range b).filter Nat.Prime := by
    ext x
    simp only [primesIn, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    by_cases hx : x.Prime <;> simp only [hx, and_true, and_false, or_false] <;> omega
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, ← hunion,
    Finset.card_union_of_disjoint hdis]

private theorem sum_consecutive {a b n : ℕ} (ha : a.Prime) (hab : a ≤ b)
    (hn : (primesIn a b).card = n) :
    consecSum (Nat.count Nat.Prime a) n = ∑ x ∈ primesIn a b, x := by
  let i := Nat.count Nat.Prime a
  let q (j : ℕ) := Nat.nth Nat.Prime (i + j)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount : i + n = Nat.count Nat.Prime b := by
    rw [← hn]
    exact count_add_card hab
  have himage : (Finset.range n).image q = primesIn a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, primesIn, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hlo : a ≤ q j := by
        rw [← Nat.nth_count ha]
        exact hmono.monotone (by dsimp [i]; omega)
      have hhi : q j < b := Nat.nth_lt_of_lt_count (by omega)
      exact ⟨⟨hlo, hhi⟩, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      have hcountLo : i ≤ Nat.count Nat.Prime x := Nat.count_monotone _ hlo
      have hcountHi : Nat.count Nat.Prime x < Nat.count Nat.Prime b := by
        calc
          Nat.count Nat.Prime x < Nat.count Nat.Prime (x + 1) := by
            rw [Nat.count_succ, if_pos hp]
            omega
          _ ≤ Nat.count Nat.Prime b := Nat.count_monotone _ (by omega)
      refine ⟨Nat.count Nat.Prime x - i, by omega, ?_⟩
      simpa only [q, Nat.add_sub_of_le hcountLo] using Nat.nth_count hp
  rw [← himage, Finset.sum_image]
  · rfl
  · intro j _ k _ hjk
    exact Nat.add_left_cancel (hmono.injective hjk)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window9 : ∃ i : ℕ, (consecSum i 9).primeFactorsList.length = 9 := by
  have hi : primesIn 23057 23132 = ({23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131} : Finset ℕ) := by
    apply interval_certificate 23057 23132 _ #[0, 61, 0, 1153, 7687, 887, 0, 31, 659, 607, 233, 79, 59, 769, 0, 103, 7691, 139, 71, 641, 491, 1049, 157, 577, 0, 3847, 563, 199, 19, 97, 0, 37, 2099, 2309, 179, 251, 3299, 1283, 149, 2887, 7699, 11549, 0, 11, 1777, 11551, 151, 19, 4621, 3851, 3301, 109, 7703, 2311, 191, 107, 797, 127, 67, 5779, 0, 3853, 379, 17, 367, 1051, 1217, 47, 37, 373, 593, 59, 229, 257, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 23057 23132).card = 9 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 23057 23132, x) = 207765 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 23057, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 23057) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 207765)
    (l := [3, 3, 3, 3, 3, 3, 3, 5, 19]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window10 : ∃ i : ℕ, (consecSum i 10).primeFactorsList.length = 10 := by
  have hi : primesIn 821 878 = ({821, 823, 827, 829, 839, 853, 857, 859, 863, 877} : Finset ℕ) := by
    apply interval_certificate 821 878 _ #[0, 137, 0, 103, 11, 59, 0, 23, 0, 83, 277, 13, 17, 139, 167, 19, 31, 419, 0, 7, 29, 421, 281, 211, 13, 47, 11, 53, 283, 17, 37, 71, 0, 61, 19, 107, 0, 13, 0, 43, 41, 431, 0, 3, 173, 433, 17, 31, 79, 29, 67, 109, 97, 23, 7, 73, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 821 878).card = 10 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 821 878, x) = 8448 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 821, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 821) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 8448)
    (l := [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window11 : ∃ i : ℕ, (consecSum i 11).primeFactorsList.length = 11 := by
  have hi : primesIn 405863 405990 = ({405863, 405869, 405871, 405893, 405901, 405917, 405947, 405949, 405959, 405967, 405989} : Finset ℕ) := by
    apply interval_certificate 405863 405990 _ #[0, 1879, 81173, 202933, 251, 101467, 0, 163, 0, 25367, 3469, 547, 191, 227, 9439, 971, 701, 139, 2521, 22549, 13093, 3499, 27059, 233, 1163, 151, 36899, 1097, 5011, 127, 0, 1109, 11597, 449, 7121, 202949, 31223, 41, 0, 367, 135301, 1103, 81181, 67651, 5717, 101477, 379, 40591, 36901, 1301, 13997, 6547, 27061, 109, 0, 7517, 4019, 59, 503, 18451, 563, 33827, 1249, 11939, 53, 50741, 4561, 1933, 2963, 101483, 12301, 202967, 4273, 2819, 57991, 1201, 2879, 20297, 9901, 2333, 23879, 659, 97, 202973, 0, 33829, 0, 353, 1487, 6343, 83, 1187, 61, 101489, 135319, 271, 0, 199, 1297, 202981, 1049, 211, 1657, 6151, 0, 25373, 1033, 40597, 13999, 179, 929, 202987, 5413, 1637, 167, 953, 983, 383, 571, 4951, 2243, 4229, 81197, 617, 135329, 9227, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 405863 405990).card = 11 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 405863 405990, x) = 4465125 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 405863, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 405863) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 4465125)
    (l := [3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window12 : ∃ i : ℕ, (consecSum i 12).primeFactorsList.length = 12 := by
  have hi : primesIn 9013 9134 = ({9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133} : Finset ℕ) := by
    apply interval_certificate 9013 9134 _ #[0, 4507, 601, 23, 127, 167, 311, 41, 97, 347, 1289, 47, 19, 4513, 59, 61, 0, 43, 821, 1129, 3011, 4517, 139, 251, 1291, 4519, 131, 113, 0, 137, 0, 19, 67, 4523, 109, 29, 0, 181, 431, 73, 823, 503, 1811, 283, 3019, 647, 0, 151, 41, 197, 53, 103, 37, 1511, 0, 2267, 3023, 907, 193, 7, 211, 349, 11, 2269, 313, 89, 1297, 227, 1009, 239, 293, 757, 79, 59, 233, 71, 149, 101, 0, 2273, 433, 4547, 107, 379, 827, 4549, 337, 13, 479, 41, 0, 569, 607, 157, 1301, 23, 0, 911, 3037, 67, 701, 31, 1823, 53, 1013, 97, 829, 19, 1303, 4561, 3041, 2281, 73, 13, 0, 163, 179, 83, 397, 761, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 9013 9134).card = 12 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 9013 9134, x) = 108864 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 9013, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 9013) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 108864)
    (l := [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window13 : ∃ i : ℕ, (consecSum i 13).primeFactorsList.length = 13 := by
  have hi : primesIn 1049173 1049388 = ({1049173, 1049177, 1049183, 1049201, 1049219, 1049227, 1049239, 1049263, 1049281, 1049297, 1049333, 1049339, 1049387} : Finset ℕ) := by
    apply interval_certificate 1049173 1049388 _ #[0, 74941, 4663, 419, 0, 13451, 8009, 251, 1063, 524591, 0, 3643, 209837, 524593, 349729, 101, 61717, 853, 29, 131149, 12953, 2311, 967, 87433, 17783, 524599, 233, 61, 0, 757, 12641, 20177, 619, 30859, 1559, 43717, 4051, 439, 116579, 262303, 95383, 7603, 941, 1171, 26903, 27611, 0, 67, 11789, 2663, 2939, 11923, 41969, 5641, 0, 5581, 1597, 1153, 163, 21859, 3581, 4813, 6359, 569, 23, 821, 0, 1543, 6599, 4903, 1877, 12491, 1213, 1289, 38861, 32789, 373, 1399, 149893, 262313, 953, 1867, 209851, 59, 181, 503, 349753, 2281, 167, 174877, 0, 65579, 3331, 524633, 2137, 7949, 80713, 331, 881, 457, 1297, 127, 47, 947, 349759, 229, 13627, 1093, 0, 40357, 137, 262321, 209857, 83, 15661, 4231, 3463, 9539, 61723, 29147, 149899, 521, 5381, 65581, 0, 977, 6949, 1499, 3533, 7187, 4973, 43721, 209861, 22811, 1723, 1187, 14779, 131, 7549, 271, 449, 311, 3557, 87443, 1637, 4643, 3761, 709, 887, 61, 95393, 262331, 823, 1709, 5273, 347, 1061, 104933, 1361, 13807, 0, 1223, 4283, 4523, 116593, 524669, 0, 17489, 5437, 4409, 3209, 4099, 19079, 601, 1523, 262337, 467, 677, 55229, 1901, 1663, 191, 2591, 3407, 359, 174893, 3631, 1009, 349787, 524681, 149909, 283, 7237, 524683, 31799, 131171, 269, 263, 1607, 6101, 8969, 8893, 73, 643, 149911, 47699, 349793, 739, 33851, 19433, 17203, 2677, 69959, 40361, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 1049173 1049388).card = 13 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 1049173 1049388, x) = 13640319 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 1049173, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 1049173) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 13640319)
    (l := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 11]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window14 : ∃ i : ℕ, (consecSum i 14).primeFactorsList.length = 14 := by
  have hi : primesIn 73009 73142 = ({73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141} : Finset ℕ) := by
    apply interval_certificate 73009 73142 _ #[0, 149, 24337, 18253, 0, 283, 859, 9127, 61, 3319, 0, 1217, 137, 1259, 241, 163, 127, 4057, 709, 18257, 2213, 109, 10433, 179, 367, 53, 541, 31, 0, 47, 0, 83, 251, 619, 0, 2029, 2087, 36523, 1873, 397, 4297, 487, 229, 2609, 8117, 36527, 769, 761, 1699, 36529, 71, 281, 0, 41, 0, 9133, 4871, 307, 2357, 6089, 821, 7307, 353, 4567, 73, 641, 79, 18269, 24359, 599, 0, 29, 683, 36541, 1433, 151, 311, 937, 197, 571, 2707, 7309, 0, 6091, 3847, 227, 443, 9137, 1091, 131, 5623, 43, 59, 36551, 1783, 1523, 14621, 3323, 8123, 373, 2521, 2437, 647, 37, 24371, 263, 2089, 677, 23, 36559, 24373, 457, 0, 1741, 881, 181, 13, 36563, 0, 277, 337, 103, 1283, 389, 0, 239, 14627, 653, 24379, 97, 109, 53, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 73009 73142).card = 14 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 73009 73142, x) = 1022976 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 73009, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 73009) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 1022976)
    (l := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in

theorem nine_through_fourteen : ∀ n : ℕ, 8 < n → n ≤ 14 →
    ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n := by
  intro n hn h14
  interval_cases n
  · exact window9
  · exact window10
  · exact window11
  · exact window12
  · exact window13
  · exact window14

end A339185Windows

theorem result : OMA.R_oeis_a339185_R1_H1_R1.H2 := by
  intro n hn h14
  exact A339185Windows.nine_through_fourteen n hn (by omega)


end Child1

theorem OMA.solution : OMA.R_oeis_a339185_R1.H1 :=
  OMA.R_oeis_a339185_R1_H1_R1.main Child0.result Child1.result
