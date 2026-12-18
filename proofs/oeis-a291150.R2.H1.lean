import OMAReductions.R_oeis_a291150_R2

-- Agent: codex
-- Model: gpt-6.2-astra
open OMA.S_oeis_a291150

private def bad : List ℕ := [8,14,25,26,35,38,49,133,145,169,265,517,553,649,2065,2209,2305,6145,8227,8257,8323,16513,33793,41473,65569,73729,98305,131233,131329,262177,393217,524293,524323,528385,532513,655393,657409,1048705,2097193,2097697,2098177,2105353,2129929,2138113,8388625,8388643,8388769,8389129,8390689,8392705,8421889,8519809,33554497,33554563,33556513,33558529,134218273,536870947]

set_option maxHeartbeats 4000000 in
private theorem nonprime (p : ℕ) (h : p ∈ bad) : ¬ p.Prime := by
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 2 ∣ 8) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 2 ∣ 14) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 25) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 2 ∣ 26) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 35) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 2 ∣ 38) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 49) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 133) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 145) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 169) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 265) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 517) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 553) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 649) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2065) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 2209) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2305) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 6145) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 8227) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 8257) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8323) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 16513) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 33793) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 67 ∣ 41473) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 65569) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 73729) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 98305) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 131233) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 131329) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 262177) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 393217) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 524293) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 79 ∣ 524323) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 528385) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 532513) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 131 ∣ 655393) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 657409) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1048705) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2097193) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2097697) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 449 ∣ 2098177) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 1201 ∣ 2105353) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 71 ∣ 2129929) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 227 ∣ 2138113) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8388625) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 1181 ∣ 8388643) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 8388769) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8389129) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 103 ∣ 8390689) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8392705) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8421889) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 8519809) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 797 ∣ 33554497) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 33554563) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3209 ∣ 33556513) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 2531 ∣ 33558529) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 134218273) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 2081 ∣ 536870947) (by decide) (by decide)

private def cert (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∀ x y z : Fin ((2*n+1).sqrt+1), x.val ≤ y.val → y.val ≤ z.val →
    let w := ((2*n+1-x.val^2-y.val^2-z.val^2)/4).sqrt
    x.val^2+y.val^2+z.val^2+4*w^2 = 2*n+1 →
      (x.val,y.val,z.val,w) = q ∨ 2^x.val+2^y.val+2^z.val+1 ∈ bad

set_option maxHeartbeats 4000000 in
private theorem uniq (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : P n q.1 q.2.1 q.2.2.1 q.2.2.2) (hc : cert n q) : a n = 1 := by
  classical
  apply Set.ncard_eq_one.mpr
  refine ⟨q, ?_⟩
  ext t
  rcases t with ⟨x,y,z,w⟩
  change P n x y z w ↔ (x,y,z,w) ∈ ({q} : Set (ℕ × ℕ × ℕ × ℕ))
  constructor
  · rintro ⟨he,hxy,hyz,hp⟩
    have hz : z < (2*n+1).sqrt+1 := by
      have : z^2 ≤ 2*n+1 := by omega
      have := Nat.le_sqrt'.mpr this
      omega
    have hx : x < (2*n+1).sqrt+1 := by omega
    have hy : y < (2*n+1).sqrt+1 := by omega
    have hw : ((2*n+1-x^2-y^2-z^2)/4).sqrt = w := by
      rw [show (2*n+1-x^2-y^2-z^2)/4 = w^2 by omega, Nat.sqrt_eq']
    have hh := hc ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ hxy hyz
    dsimp only at hh
    rw [hw] at hh
    rcases hh he with eq | b
    · exact Set.mem_singleton_iff.mpr eq
    · exact False.elim (nonprime _ b hp)
  · intro ht
    have : (x,y,z,w) = q := Set.mem_singleton_iff.mp ht
    rcases q with ⟨a,b,c,d⟩
    cases this
    exact hq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed0 : a 0 = 1 :=
  uniq 0 (0,0,1,0) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed1 : a 1 = 1 :=
  uniq 1 (1,1,1,0) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed2 : a 2 = 1 :=
  uniq 2 (0,0,1,1) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed3 : a 3 = 1 :=
  uniq 3 (1,1,1,1) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed5 : a 5 = 1 :=
  uniq 5 (1,1,3,0) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed7 : a 7 = 1 :=
  uniq 7 (1,1,3,1) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed11 : a 11 = 1 :=
  uniq 11 (1,3,3,1) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed14 : a 14 = 1 :=
  uniq 14 (2,3,4,0) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed15 : a 15 = 1 :=
  uniq 15 (1,1,5,1) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed21 : a 21 = 1 :=
  uniq 21 (1,1,5,2) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed23 : a 23 = 1 :=
  uniq 23 (1,1,3,3) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed35 : a 35 = 1 :=
  uniq 35 (1,3,5,3) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed41 : a 41 = 1 :=
  uniq 41 (1,3,3,4) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed43 : a 43 = 1 :=
  uniq 43 (1,5,5,3) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed59 : a 59 = 1 :=
  uniq 59 (1,3,3,5) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed71 : a 71 = 1 :=
  uniq 71 (1,5,9,3) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed309 : a 309 = 1 :=
  uniq 309 (5,13,13,8) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem seed435 : a 435 = 1 :=
  uniq 435 (13,13,23,1) ⟨by decide,by decide,by decide,by norm_num⟩ (by unfold cert; decide +kernel)

theorem OMA.solution : OMA.R_oeis_a291150_R2.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed0
  · exact seed1
  · exact seed2
  · exact seed3
  · exact seed5
  · exact seed7
  · exact seed11
  · exact seed14
  · exact seed15
  · exact seed21
  · exact seed23
  · exact seed35
  · exact seed41
  · exact seed43
  · exact seed59
  · exact seed71
  · exact seed309
  · exact seed435

