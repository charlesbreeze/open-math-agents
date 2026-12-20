import OMAReductions.R_arxiv_2607_15741_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction arxiv-2607.15741.R1.H2.R1.

/-!
# Wild primes in the torsion intersection quotient

The local method differs at the two small primes and at larger primes.
For a prime dividing the exponent N, either local bound is strong enough
to show the corresponding part of the ring cardinality divides N^(3N).
-/

-- Reduction arxiv-2607.15741.R1.H2.R1 of step arxiv-2607.15741.R1.H2
-- Credit: @pRizz

open Filter
open OMA.S_arxiv_2607_15741

open OMA.R_arxiv_2607_15741_R1

namespace OMA.R_arxiv_2607_15741_R1_H2_R1

/-- At 2 and 3 use the coefficient basis of the ramified cyclotomic extension
and the special mod-p² identities for signed sums of three tame roots. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → 6 ∣ N → ∀ p : ℕ, p.Prime → p < 5 → p ∣ N →
    (Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N

/-- At p ≥ 5 use the sparsity of the ramified polynomial and count the tame
exceptions to the mod-p² bound by their distinct residue classes. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → 6 ∣ N → ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ N →
    (Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N

/-- A wild divisor satisfying the local valuation bound divides a single power of the exponent. -/
theorem wild_dvd_pow_of_local {N n d : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hd : d ∣ n) (hsupported : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ N)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ N →
      n.factorization p ≤ (3 * N) * N.factorization p) :
    d ∣ N ^ (3 * N) := by
  have hd0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  apply (Nat.factorization_le_iff_dvd hd0 (pow_ne_zero _ hN.ne')).mp
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  by_cases hp0 : d.factorization p = 0
  · rw [hp0]
    exact Nat.zero_le _
  · have hp : p.Prime := by
      by_contra h
      exact hp0 (Nat.factorization_eq_zero_of_not_prime d h)
    have hpd := Nat.dvd_of_factorization_pos hp0
    exact ((Nat.factorization_le_iff_dvd hd0 hn.ne').mpr hd p).trans
      (hbound p hp (hsupported p hp hpd))

/-- The uniform factorization bound at primes dividing the exponent implies H2. -/
theorem H2_of_local_factorization_bound
    (hbound : ∀ N : ℕ, 0 < N → 6 ∣ N → ∀ p : ℕ, p.Prime → p ∣ N →
      (Nat.card (RingAt N)).factorization p ≤ (3 * N) * N.factorization p) : OMA.R_arxiv_2607_15741_R1.H2 := by
  intro ε hε
  have hlog : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (ε / 3) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlog.natCast_atTop
  refine ⟨max N₀ 1, fun N hN h6 d hd hs => ?_⟩
  have hNp : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  let := finite_ringAt hNp
  have hcard : 0 < Nat.card (RingAt N) := Nat.card_pos
  have hpow := wild_dvd_pow_of_local hNp hcard hd hs (hbound N hNp h6)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hcard
  have hlogd : Real.log (d : ℝ) ≤ Real.log ((N : ℝ) ^ (3 * N)) := by
    apply Real.log_le_log (by exact_mod_cast hdpos)
    exact_mod_cast Nat.le_of_dvd (pow_pos hNp _) hpow
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlogN : Real.log (N : ℝ) ≤ (ε / 3) * (N : ℝ) := by
    have h := hN₀ N ((le_max_left N₀ 1).trans hN)
    rw [Real.norm_of_nonneg hNnonneg] at h
    exact (Real.le_norm_self _).trans h
  calc
    Real.log (d : ℝ) ≤ Real.log ((N : ℝ) ^ (3 * N)) := hlogd
    _ = (3 * (N : ℝ)) * Real.log (N : ℝ) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (3 * (N : ℝ)) * ((ε / 3) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogN (by positivity)
    _ = ε * (N : ℝ) ^ 2 := by ring

theorem main : H1 → H2 → OMA.R_arxiv_2607_15741_R1.H2 := by
  intro hsmall hlarge
  apply H2_of_local_factorization_bound
  intro N hN h6 p hp hpd
  have hlocal : (Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N := by
    by_cases h : p < 5
    · exact hsmall N hN h6 p hp h hpd
    · exact hlarge N hN h6 p hp (by omega) hpd
  have hk := hp.factorization_pos_of_dvd hN.ne' hpd
  calc
    _ ≤ (N.factorization p + 2) * N := hlocal
    _ ≤ (3 * N.factorization p) * N := Nat.mul_le_mul_right N (by omega)
    _ = (3 * N) * N.factorization p := by ring

end OMA.R_arxiv_2607_15741_R1_H2_R1

-- Adapted from proofs/arxiv-2607.15741.R1.H2.R1.H1.lean.
namespace Child0

/-!
# Wild prime valuation bounds at p = 2 and p = 3 for RingAt N

We prove `OMA.R_arxiv_2607_15741_R1_H2_R1.H1`: for every positive integer `N` divisible by `6`
and prime `p < 5` dividing `N` (so `p = 2` or `p = 3`),
`(Nat.card (RingAt N)).factorization p <= (N.factorization p + 2) * N`.

1. **Case `p = 2`**: Write `N = 2^k * M` with `M` odd and `k >= 1`. In `S = RingAt N / 2^E`
   (with `E = v_2(|RingAt N|) + 1`), the elements `x, x + 1, x - 1` are units, `u = (x + 1)^(2M)`
   and `v = (x - 1)^(2M)` satisfy `u^(2^(k-1)) = v^(2^(k-1)) = 1`, and `(x + 1)^2 = (x - 1)^2 + 4 x`
   yields `u = v + 4 w` for a unit `w`. Expanding `(v + 4 w)^(2^(k-1)) - v^(2^(k-1)) = 0` gives
   `2^(k + 1) = 0` in `S`, so `|S| <= (2^(k + 1))^N` while `2^(v_2(|RingAt N|))` divides `|S|`.

2. **Case `p = 3`**: Write `N = 3^k * M` with `3 ∤ M` and `k >= 1`, and let
   `Q(X) = ∑_{j < M} (X^(3^k))^j` and
   `F(X) = Q(X) * ((X - 1)^N - 1) + (X^(3^k) - 1) * ((X + 1)^N - 1) ∈ powerRelations N`.
   Using `AdjoinRoot (X^N - 1)` and the Vandermonde determinant over `K = CyclotomicField N ℚ`,
   `Nat.card (RingAt N)` divides `|det(lmul F)| = |∏_{j < N} F(ζ^j)|`. Picking a maximal ideal
   `P` of `𝓞 K` above `3`, we show `v_P(3)` is unramified in `K₀ = CyclotomicField M ℚ` via the
   discriminant conductor and separability of `X^M - 1` mod `3`, prove the Frobenius bound
   `v_P((η + 1)^M - 1) <= v_P(3)` for `M`-th roots of unity `η`, and deduce
   `v_P(F(ζ^j)) <= (k + 1) * v_P(3)` for every `j < N` via the mod-9 expansion of `(1 + X)^(3^r)`
   and lifting-the-exponent. Summing over `j < N` yields `v_3(|RingAt N|) <= (k + 1) * N`.
-/

namespace OMA.P_arxiv_2607_15741_R1_H2_R1_H1

open Polynomial BigOperators NumberField
open OMA.S_arxiv_2607_15741
open OMA.R_arxiv_2607_15741_R1

-- ### Part 1: Case p = 2

private lemma card_factorization_le_of_quotient_kill {R : Type*} [CommRing R] [Finite R]
    {p e N : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hgen : ∃ g : Fin N → R, ∀ r : R, ∃ c : Fin N → ℤ, r = ∑ i, (c i : R) * g i)
    (hkill : let E := (Nat.card R).factorization p + 1
      ((p : R ⧸ Ideal.span {(p : R) ^ E}) ^ e = 0)) :
    (Nat.card R).factorization p ≤ e * N := by
  classical
  haveI : Fintype R := Fintype.ofFinite R
  haveI : Fact p.Prime := ⟨hp⟩
  set v := (Nat.card R).factorization p
  set E := v + 1
  set I : Ideal R := Ideal.span {(p : R) ^ E}
  set S := R ⧸ I
  have hS_kill : (p : S) ^ e = 0 := hkill
  have hcard_mul : Nat.card I * Nat.card S = Nat.card R := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup I.toAddSubgroup
    rw [mul_comm] at h
    exact h.symm
  have hndvd : ¬ p ∣ Nat.card I := by
    intro hdvd
    haveI : Fintype I.toAddSubgroup := Fintype.ofFinite I.toAddSubgroup
    have hdvd' : p ∣ Fintype.card I.toAddSubgroup := by
      simpa [Nat.card_eq_fintype_card] using hdvd
    obtain ⟨⟨x, hxI⟩, hxord⟩ := exists_prime_addOrderOf_dvd_card p hdvd'
    have hxordR : addOrderOf x = p := by
      have h1 : addOrderOf x = addOrderOf (⟨x, hxI⟩ : I.toAddSubgroup) :=
        AddSubgroup.addOrderOf_coe ⟨x, hxI⟩
      omega
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hxI
    have hxy : x = (p ^ E : ℕ) • y := by
      rw [hy, nsmul_eq_mul]
      push_cast
      ring
    have hne0 : (p ^ E : ℕ) • y ≠ 0 := by
      rw [← hxy]
      intro h0
      rw [h0, addOrderOf_zero] at hxordR
      exact hp.ne_one hxordR.symm
    have heq0 : (p ^ (E + 1) : ℕ) • y = 0 := by
      have : p • x = 0 := by
        rw [← hxordR]
        exact addOrderOf_nsmul_eq_zero x
      rw [hxy, ← mul_nsmul', ← pow_succ'] at this
      exact this
    have hd1 : addOrderOf y ∣ p ^ (E + 1) := addOrderOf_dvd_of_nsmul_eq_zero heq0
    have hnd2 : ¬ addOrderOf y ∣ p ^ E := fun h => hne0 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
    obtain ⟨m, hmle, hm⟩ := (Nat.dvd_prime_pow hp).mp hd1
    have hmeq : m = E + 1 := by
      by_contra hne
      have : m ≤ E := by omega
      exact hnd2 (by rw [hm]; exact Nat.pow_dvd_pow p this)
    have hord_dvd : addOrderOf y ∣ Nat.card R := by
      rw [Nat.card_eq_fintype_card]
      exact addOrderOf_dvd_card (x := y)
    have hpE1 : p ^ (E + 1) ∣ Nat.card R := by
      rwa [hm, hmeq] at hord_dvd
    have hRpos : Nat.card R ≠ 0 := Nat.card_pos.ne'
    have hle := (hp.pow_dvd_iff_le_factorization hRpos).mp hpE1
    omega
  have hpv_dvd_R : p ^ v ∣ Nat.card R := Nat.ordProj_dvd (Nat.card R) p
  have hcop : Nat.Coprime (p ^ v) (Nat.card I) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).pow_left v
  have hpv_dvd_S : p ^ v ∣ Nat.card S := by
    rw [← hcard_mul] at hpv_dvd_R
    exact hcop.dvd_of_dvd_mul_left hpv_dvd_R
  have hS_pos : 0 < Nat.card S := Nat.card_pos
  have hpv_le_S : p ^ v ≤ Nat.card S := Nat.le_of_dvd hS_pos hpv_dvd_S
  -- Surjection from (Fin N -> ZMod (p ^ e)) to S
  obtain ⟨g, hg⟩ := hgen
  haveI : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  let φ : (Fin N → ZMod (p ^ e)) → S := fun f =>
    ∑ i, ((f i).val : S) * Ideal.Quotient.mk I (g i)
  have hsurj : Function.Surjective φ := by
    intro s
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨c, rfl⟩ := hg r
    refine ⟨fun i => (c i : ZMod (p ^ e)), ?_⟩
    dsimp [φ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    congr 1
    have hpe_int : ((p ^ e : ℕ) : S) = 0 := by simpa using hS_kill
    have hmod : ((c i : ZMod (p ^ e)).val : ℤ) ≡ c i [ZMOD (p ^ e : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    obtain ⟨q, hq⟩ := Int.ModEq.dvd hmod.symm
    have hcast : ((c i : S)) = (((c i : ZMod (p ^ e)).val : ℕ) : S) := by
      have h1 : (c i : ℤ) = (((c i : ZMod (p ^ e)).val : ℕ) : ℤ) - ((p ^ e : ℕ) : ℤ) * q := by
        linarith
      have h2 := congrArg (Int.cast (R := S)) h1
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hpe_int, zero_mul, sub_zero] at h2
      exact h2
    simpa using hcast.symm
  have hS_le : Nat.card S ≤ Nat.card (Fin N → ZMod (p ^ e)) :=
    Nat.card_le_card_of_surjective φ hsurj
  have hdom : Nat.card (Fin N → ZMod (p ^ e)) = p ^ (e * N) := by
    rw [Nat.card_pi]
    simp [pow_mul]
  have hpow_le : p ^ v ≤ p ^ (e * N) := hpv_le_S.trans (hdom ▸ hS_le)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

private lemma ringAt_generators {N : ℕ} (hN : 0 < N) :
    ∃ g : Fin N → RingAt N, ∀ r : RingAt N, ∃ c : Fin N → ℤ, r = ∑ i, (c i : RingAt N) * g i := by
  let x : RingAt N := Ideal.Quotient.mk (powerRelations N) X
  refine ⟨fun i => x ^ i.val, fun r => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hN.ne'
  have hdeg : (f %ₘ (X ^ N - 1)).natDegree < N := by
    by_cases h0 : f %ₘ (X ^ N - 1) = 0
    · rw [h0, natDegree_zero]; exact hN
    · have hlt := Polynomial.degree_modByMonic_lt f hmonic
      have hdegXN : (X ^ N - 1 : ℤ[X]).degree = N := by
        simpa using Polynomial.degree_X_pow_sub_C hN (1 : ℤ)
      rw [hdegXN, Polynomial.degree_eq_natDegree h0] at hlt
      exact_mod_cast hlt
  have hmod_eq : Ideal.Quotient.mk (powerRelations N) f =
      Ideal.Quotient.mk (powerRelations N) (f %ₘ (X ^ N - 1)) := by
    rw [Ideal.Quotient.eq]
    have hdiv := Polynomial.modByMonic_add_div f (X ^ N - 1)
    have hsub : f - f %ₘ (X ^ N - 1) = (X ^ N - 1) * (f /ₘ (X ^ N - 1)) := by
      linear_combination hdiv.symm
    rw [hsub]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  refine ⟨fun i => (f %ₘ (X ^ N - 1)).coeff i.val, ?_⟩
  rw [hmod_eq]
  have hsum := Polynomial.as_sum_range_C_mul_X_pow' (f %ₘ (X ^ N - 1)) hdeg
  conv_lhs => rw [hsum]
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  rfl

private lemma two_pow_dvd_choose_mul_four_pow {m j : ℕ} (hj2 : 2 ≤ j) (hjm : j ≤ 2 ^ m) :
    2 ^ (m + 3) ∣ (2 ^ m).choose j * 4 ^ j := by
  have hrec : j * (2 ^ m).choose j = 2 ^ m * (2 ^ m - 1).choose (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ m - 1) (j - 1)
    have h1 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_pow m 2 (by omega))
    have h2 : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
    rw [h1, h2] at h
    linarith
  have hjne : j ≠ 0 := by omega
  have h2m_dvd : 2 ^ m ∣ j * (2 ^ m).choose j := ⟨(2 ^ m - 1).choose (j - 1), hrec⟩
  have hv_le : j.factorization 2 + 3 ≤ 2 * j := by
    have hpow : 2 ^ (j.factorization 2) ≤ j :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 2)
    have hlt : ∀ m : ℕ, 2 ≤ m → m < 2 ^ (2 * m - 2) := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ih =>
        by_cases hn : n < 2
        · interval_cases n <;> omega
        · have hih : n < 2 ^ (2 * n - 2) := ih (by omega)
          have h1 : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
          calc n + 1 ≤ n + n := by omega
            _ < 2 ^ (2 * n - 2) + 2 ^ (2 * n - 2) := add_lt_add hih hih
            _ ≤ 4 * 2 ^ (2 * n - 2) := by linarith
            _ = 2 ^ (2 * (n + 1) - 2) := by rw [h1, pow_add]; ring
    have hfl : j.factorization 2 < 2 * j - 2 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hpow (hlt j hj2))
    omega
  have h4j : 4 ^ j = 2 ^ (2 * j) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4j]
  have hch_ne : (2 ^ m).choose j ≠ 0 := (Nat.choose_pos hjm).ne'
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
    (mul_ne_zero hch_ne (pow_ne_zero _ (by omega)))]
  rw [Nat.factorization_mul hch_ne (pow_ne_zero _ (by omega)), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have h2m_le : m ≤ (j * (2 ^ m).choose j).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (mul_ne_zero hjne hch_ne)).mp h2m_dvd
  rw [Nat.factorization_mul hjne hch_ne, Finsupp.add_apply] at h2m_le
  omega

private lemma isUnit_of_add_nilpotent {S : Type*} [CommRing S] {u z : S}
    (hu : IsUnit u) (hz : IsNilpotent z) : IsUnit (u + z) := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨n, hn⟩ := hz
  set w : S := (↑u'⁻¹ : S) * z
  have hwn : w ^ n = 0 := by dsimp [w]; rw [mul_pow, hn, mul_zero]
  have h1w : (1 + w) * ∑ i ∈ Finset.range n, (-w) ^ i = 1 := by
    have hgeom := mul_geom_sum (-w) n
    have hneg : (-w) ^ n = 0 := by rw [neg_pow, hwn, mul_zero]
    rw [hneg, zero_sub] at hgeom
    have heq : (1 + w) * ∑ i ∈ Finset.range n, (-w) ^ i = -((-w - 1) * ∑ i ∈ Finset.range n, (-w) ^ i) := by
      ring
    rw [heq, hgeom]; ring
  have h1w_unit : IsUnit (1 + w) :=
    isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range n, (-w) ^ i, h1w⟩
  have hfac : (u' : S) + z = (u' : S) * (1 + w) := by
    dsimp [w]; rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hfac]
  exact u'.isUnit.mul h1w_unit

private lemma isUnit_natCast_of_coprime_pow {S : Type*} [CommRing S] {p E M : ℕ}
    (hchar : (p : S) ^ E = 0) (hcop : Nat.Coprime M p) : IsUnit (M : S) := by
  have hcopE : Nat.Coprime M (p ^ E) := hcop.pow_right E
  have hbez := Nat.gcd_eq_gcd_ab M (p ^ E)
  rw [hcopE.gcd_eq_one] at hbez
  have hcast := congrArg (Int.cast (R := S)) hbez
  push_cast at hcast
  rw [hchar, zero_mul, add_zero] at hcast
  exact isUnit_iff_exists_inv.mpr ⟨(Nat.gcdA M (p ^ E) : S), hcast.symm⟩

private lemma isUnit_of_pow_one {S : Type*} [Monoid S] {x : S} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : IsUnit x :=
  ⟨⟨x, x ^ (n - 1), by rw [← pow_succ', Nat.sub_add_cancel hn, hx],
    by rw [← pow_succ, Nat.sub_add_cancel hn, hx]⟩, rfl⟩

private lemma two_pow_kill_of_units_relations {S : Type*} [CommRing S] {k M E : ℕ}
    (hk : 1 ≤ k) (hM_pos : 0 < M) (hM_odd : Nat.Coprime M 2) (h2E : (2 : S) ^ E = 0)
    {x : S} (hxN : x ^ (2 ^ k * M) = 1)
    (hxpN : (x + 1) ^ (2 ^ k * M) = 1) (hxmN : (x - 1) ^ (2 ^ k * M) = 1) :
    (2 : S) ^ (k + 1) = 0 := by
  have h2_nilp : IsNilpotent (2 : S) := ⟨E, h2E⟩
  have hN_pos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos (by omega) k) hM_pos
  have hx_unit : IsUnit x := isUnit_of_pow_one hN_pos hxN
  have hxm_unit : IsUnit (x - 1) := isUnit_of_pow_one hN_pos hxmN
  let u : S := (x + 1) ^ (2 * M)
  let v : S := (x - 1) ^ (2 * M)
  have h2k_eq : 2 * M * 2 ^ (k - 1) = 2 ^ k * M := by
    have : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 2 * M * 2 ^ (k - 1) = (2 * 2 ^ (k - 1)) * M := by ring
      _ = 2 ^ k * M := by rw [this]
  have hu_pow : u ^ (2 ^ (k - 1)) = 1 := by dsimp [u]; rw [← pow_mul, h2k_eq, hxpN]
  have hv_pow : v ^ (2 ^ (k - 1)) = 1 := by dsimp [v]; rw [← pow_mul, h2k_eq, hxmN]
  have hv_unit : IsUnit v := hxm_unit.pow (2 * M)
  have hsq : (x + 1) ^ 2 = (x - 1) ^ 2 + 4 * x := by ring
  have hu_bin : u = ∑ j ∈ Finset.range (M + 1),
      (4 * x) ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S) := by
    dsimp [u]; rw [pow_mul, hsq, add_comm, add_pow]
  have hu_vw : ∃ w : S, IsUnit w ∧ u = v + 4 * w := by
    have hsplit : ∑ j ∈ Finset.range (M + 1),
          (4 * x) ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S) =
        v + 4 * ((M : S) * x * ((x - 1) ^ 2) ^ (M - 1) +
          4 * ∑ j ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
            4 ^ (j - 2) * x ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S)) := by
      have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have h1mem : (1 : ℕ) ∈ (Finset.range (M + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
      have hrest : ((Finset.range (M + 1)).erase 0).erase 1 =
          (Finset.range (M + 1)).filter (2 ≤ ·) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      rw [hrest]
      have ht0 : (4 * x) ^ 0 * ((x - 1) ^ 2) ^ (M - 0) * (M.choose 0 : S) = v := by
        simp [v, pow_mul]
      have ht1 : (4 * x) ^ 1 * ((x - 1) ^ 2) ^ (M - 1) * (M.choose 1 : S) =
          4 * ((M : S) * x * ((x - 1) ^ 2) ^ (M - 1)) := by
        simp [Nat.choose_one_right]; ring
      rw [ht0, ht1, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      have h4eq : (4 : S) ^ j = 4 * (4 * 4 ^ (j - 2)) := by
        have : j = (j - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [mul_pow, h4eq]
      ring
    set rest := ∑ j ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
      4 ^ (j - 2) * x ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S)
    set w0 : S := (M : S) * x * ((x - 1) ^ 2) ^ (M - 1)
    have hw0_unit : IsUnit w0 :=
      ((isUnit_natCast_of_coprime_pow h2E hM_odd).mul hx_unit).mul
        ((hxm_unit.pow 2).pow (M - 1))
    have h4rest_nilp : IsNilpotent (4 * rest) := by
      have h4 : (4 : S) = 2 * 2 := by norm_num
      rw [h4, mul_assoc]
      exact Commute.isNilpotent_mul_right (Commute.all 2 (2 * rest)) h2_nilp
    refine ⟨w0 + 4 * rest, isUnit_of_add_nilpotent hw0_unit h4rest_nilp, ?_⟩
    rw [hu_bin, hsplit]
  obtain ⟨w, hw_unit, huv⟩ := hu_vw
  set m := k - 1
  have h0_eq : (4 * w + v) ^ (2 ^ m) - v ^ (2 ^ m) = 0 := by
    rw [add_comm, ← huv, hu_pow, hv_pow, sub_self]
  rw [add_pow] at h0_eq
  have h0mem : (0 : ℕ) ∈ Finset.range (2 ^ m + 1) := Finset.mem_range.mpr (by positivity)
  have h1mem : (1 : ℕ) ∈ (Finset.range (2 ^ m + 1)).erase 0 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem] at h0_eq
  have ht0 : (4 * w) ^ 0 * v ^ (2 ^ m - 0) * ((2 ^ m).choose 0 : S) = v ^ (2 ^ m) := by simp
  rw [ht0, add_sub_cancel_left] at h0_eq
  have hrest_set : ((Finset.range (2 ^ m + 1)).erase 0).erase 1 =
      (Finset.range (2 ^ m + 1)).filter (2 ≤ ·) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
  rw [hrest_set] at h0_eq
  have hmk : m + 2 = k + 1 := by omega
  have ht1 : (4 * w) ^ 1 * v ^ (2 ^ m - 1) * ((2 ^ m).choose 1 : S) =
      (2 : S) ^ (k + 1) * (w * v ^ (2 ^ m - 1)) := by
    simp only [pow_one, Nat.choose_one_right, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hmk, pow_add]
    ring
  have htail : ∃ T : S,
      ∑ j ∈ (Finset.range (2 ^ m + 1)).filter (2 ≤ ·),
        (4 * w) ^ j * v ^ (2 ^ m - j) * ((2 ^ m).choose j : S) =
      (2 : S) ^ (k + 1) * (2 * T) := by
    have hterm : ∀ j ∈ (Finset.range (2 ^ m + 1)).filter (2 ≤ ·),
        ∃ q : ℕ, (2 ^ m).choose j * 4 ^ j = 2 ^ (m + 3) * q := fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      exact two_pow_dvd_choose_mul_four_pow hj'.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'.1))
    choose q hq using hterm
    refine ⟨∑ j ∈ ((Finset.range (2 ^ m + 1)).filter (2 ≤ ·)).attach,
      (q j.1 j.2 : S) * w ^ j.1 * v ^ (2 ^ m - j.1), ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hqj := congrArg (Nat.cast (R := S)) (hq j.1 j.2)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hqj
    calc (4 * w) ^ j.1 * v ^ (2 ^ m - j.1) * ((2 ^ m).choose j.1 : S)
        = (((2 ^ m).choose j.1 : S) * 4 ^ j.1) * w ^ j.1 * v ^ (2 ^ m - j.1) := by
          rw [mul_pow]; ring
      _ = (2 : S) ^ (m + 3) * (q j.1 j.2 : S) * w ^ j.1 * v ^ (2 ^ m - j.1) := by rw [hqj]
      _ = (2 : S) ^ (k + 1) * (2 * ((q j.1 j.2 : S) * w ^ j.1 * v ^ (2 ^ m - j.1))) := by
          rw [← hmk, pow_succ]; ring
  obtain ⟨T, hT⟩ := htail
  rw [ht1, hT, ← mul_add] at h0_eq
  have hfac_unit : IsUnit (w * v ^ (2 ^ m - 1) + 2 * T) :=
    isUnit_of_add_nilpotent (hw_unit.mul (hv_unit.pow _))
      (Commute.isNilpotent_mul_right (Commute.all 2 T) h2_nilp)
  exact hfac_unit.mul_left_eq_zero.mp h0_eq

private lemma case_p_eq_two {N : ℕ} (hN : 0 < N) (h2 : 2 ∣ N) :
    (Nat.card (RingAt N)).factorization 2 ≤ (N.factorization 2 + 2) * N := by
  haveI : Finite (RingAt N) := finite_ringAt hN
  set k := N.factorization 2
  have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hN.ne' h2
  set M := N / 2 ^ k
  have hN_eq : N = 2 ^ k * M := (Nat.mul_div_cancel' (Nat.ordProj_dvd N 2)).symm
  have hM_odd : Nat.Coprime M 2 := by
    rw [Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by
      intro hd
      have hdv : 2 ^ (k + 1) ∣ N := by
        rw [hN_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ k) hd
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN.ne').mp hdv
      omega)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, mul_zero] at hN_eq
    exact hN.ne' hN_eq
  have hle_k1 : (Nat.card (RingAt N)).factorization 2 ≤ (k + 1) * N := by
    apply card_factorization_le_of_quotient_kill Nat.prime_two hN (ringAt_generators hN)
    dsimp only
    set E := (Nat.card (RingAt N)).factorization 2 + 1
    set S := RingAt N ⧸ Ideal.span {(2 : RingAt N) ^ E}
    have h2E : (2 : S) ^ E = 0 := by
      have h0 : Ideal.Quotient.mk (Ideal.span {(2 : RingAt N) ^ E}) ((2 : RingAt N) ^ E) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simpa only [map_pow, map_ofNat] using h0
    let mkS : ℤ[X] →+* S := (Ideal.Quotient.mk (Ideal.span {(2 : RingAt N) ^ E})).comp
      (Ideal.Quotient.mk (powerRelations N))
    let x : S := mkS X
    have hxN : x ^ (2 ^ k * M) = 1 := by
      rw [← hN_eq]
      have h0 : mkS (X ^ N - 1) = 0 := by
        simp only [mkS, RingHom.comp_apply]
        have : Ideal.Quotient.mk (powerRelations N) (X ^ N - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
        rw [this, map_zero]
      simpa [x, sub_eq_zero] using h0
    have hxpN : (x + 1) ^ (2 ^ k * M) = 1 := by
      rw [← hN_eq]
      have h0 : mkS ((X + 1) ^ N - 1) = 0 := by
        simp only [mkS, RingHom.comp_apply]
        have : Ideal.Quotient.mk (powerRelations N) ((X + 1) ^ N - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        rw [this, map_zero]
      simpa [x, sub_eq_zero] using h0
    have hxmN : (x - 1) ^ (2 ^ k * M) = 1 := by
      rw [← hN_eq]
      have h0 : mkS ((X - 1) ^ N - 1) = 0 := by
        simp only [mkS, RingHom.comp_apply]
        have : Ideal.Quotient.mk (powerRelations N) ((X - 1) ^ N - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        rw [this, map_zero]
      simpa [x, sub_eq_zero] using h0
    exact two_pow_kill_of_units_relations hk hM_pos hM_odd h2E hxN hxpN hxmN
  calc (Nat.card (RingAt N)).factorization 2 ≤ (k + 1) * N := hle_k1
    _ ≤ (k + 2) * N := Nat.mul_le_mul_right N (by omega)

-- ### Part 2: Case p = 3

/-- Determinant of multiplication by `F` in `AdjoinRoot (X^N - 1)` bounds `Nat.card (RingAt N)`. -/
private lemma card_ringAt_dvd_natAbs_det {N : ℕ} (hN : 0 < N) (F : ℤ[X])
    (hF : F ∈ powerRelations N)
    (hdet : LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F)) ≠ 0) :
    Nat.card (RingAt N) ∣
      (LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F))).natAbs := by
  classical
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hN.ne'
  set A := AdjoinRoot (X ^ N - 1 : ℤ[X])
  let pb : PowerBasis ℤ A := AdjoinRoot.powerBasis' hmonic
  haveI : Module.Free ℤ A := Module.Free.of_basis pb.basis
  haveI : Module.Finite ℤ A := Module.Finite.of_basis pb.basis
  let L : A →ₗ[ℤ] A := Algebra.lmul ℤ A (AdjoinRoot.mk _ F)
  have hL_inj : Function.Injective L := by
    let M := LinearMap.toMatrix pb.basis pb.basis L
    have hMdet : M.det ≠ 0 := by
      have hdetL : LinearMap.det L ≠ 0 := hdet
      rwa [LinearMap.det_toMatrix]
    intro a b hab
    have h0 : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hv : M.mulVec (pb.basis.repr (a - b)) = 0 := by
      dsimp [M]
      rw [LinearMap.toMatrix_mulVec_repr, h0, map_zero]
      rfl
    have hmul := congrArg M.adjugate.mulVec hv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at hmul
    have hzero : pb.basis.repr (a - b) = 0 := by
      ext i
      have hi := congrFun hmul i
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hMdet
    exact sub_eq_zero.mp (pb.basis.repr.injective (by simpa using hzero))
  let e : A ≃ₗ[ℤ] LinearMap.range L := LinearEquiv.ofInjective L hL_inj
  have hcard_range : (LinearMap.det L).natAbs = Nat.card (A ⧸ LinearMap.range L) := by
    have hcomp : (LinearMap.range L).subtype ∘ₗ
        AddMonoidHom.toIntLinearMap (e.toAddEquiv : A →+ LinearMap.range L) = L := by
      ext a; rfl
    have h := Submodule.natAbs_det_equiv (LinearMap.range L) e.toAddEquiv
    rwa [hcomp] at h
  -- Surjective additive hom A ⧸ LinearMap.range L →+ RingAt N
  let π₁ : A →+* RingAt N := AdjoinRoot.lift (Int.castRingHom (RingAt N))
    (Ideal.Quotient.mk (powerRelations N) X) (by
      have h0 : Ideal.Quotient.mk (powerRelations N) (X ^ N - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
      simpa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] using h0)
  have hπ₁_mk : ∀ g : ℤ[X], π₁ (AdjoinRoot.mk _ g) = Ideal.Quotient.mk (powerRelations N) g := by
    intro g
    rw [AdjoinRoot.lift_mk]
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_mul, map_pow]
      rfl
  have hπ₁_surj : Function.Surjective π₁ := by
    intro r
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨AdjoinRoot.mk _ g, hπ₁_mk g⟩
  have hle_ker : (LinearMap.range L).toAddSubgroup ≤ π₁.toAddMonoidHom.ker := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    change π₁ (AdjoinRoot.mk _ F * AdjoinRoot.mk _ g) = 0
    rw [map_mul, hπ₁_mk F, Ideal.Quotient.eq_zero_iff_mem.mpr hF, zero_mul]
  let π₂ : (A ⧸ LinearMap.range L) →+ RingAt N :=
    QuotientAddGroup.lift (LinearMap.range L).toAddSubgroup π₁.toAddMonoidHom hle_ker
  have hπ₂_surj : Function.Surjective π₂ := by
    intro r
    obtain ⟨a, rfl⟩ := hπ₁_surj r
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  have hfin_dom : Finite (A ⧸ LinearMap.range L) := by
    have hpos : 0 < (LinearMap.det L).natAbs := Int.natAbs_pos.mpr hdet
    rw [hcard_range] at hpos
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hdvd : Nat.card (RingAt N) ∣ Nat.card (A ⧸ LinearMap.range L) := by
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π₂ hπ₂_surj).toEquiv
    rw [← heq]
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π₂.ker
    exact ⟨Nat.card π₂.ker, hmul⟩
  rwa [hcard_range]

/-- Determinant of left multiplication by `F` on `AdjoinRoot (X^N - 1)` equals `∏_{j < N} F(ζ^j)`. -/
private lemma det_lmul_eq_prod_eval {N : ℕ} (hN : 0 < N) {K : Type*} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ N) (F : ℤ[X]) :
    ((LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F)) : ℤ) : K) =
      ∏ j : Fin N, Polynomial.aeval (ζ ^ j.val) F := by
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hN.ne'
  set A := AdjoinRoot (X ^ N - 1 : ℤ[X])
  let pb : PowerBasis ℤ A := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = N := by
    dsimp [pb]
    rw [AdjoinRoot.powerBasis'_dim]
    exact Polynomial.natDegree_X_pow_sub_C
  let L : A →ₗ[ℤ] A := Algebra.lmul ℤ A (AdjoinRoot.mk _ F)
  let M : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := LinearMap.toMatrix pb.basis pb.basis L
  have hdetM : LinearMap.det L = M.det := (LinearMap.det_toMatrix pb.basis L).symm
  let eFin : Fin pb.dim ≃ Fin N := finCongr hdim
  let M' : Matrix (Fin N) (Fin N) ℤ := M.reindex eFin eFin
  have hdetM' : M'.det = M.det := Matrix.det_reindex_self eFin M
  rw [hdetM, ← hdetM']
  let MK : Matrix (Fin N) (Fin N) K := M'.map (Int.castRingHom K)
  have hmap_det : ((M'.det : ℤ) : K) = MK.det := by
    simpa [MK] using RingHom.map_det (Int.castRingHom K) M'
  rw [hmap_det]
  -- Vandermonde matrix V i j = (ζ^i)^j
  let v : Fin N → K := fun i => ζ ^ i.val
  let V : Matrix (Fin N) (Fin N) K := Matrix.vandermonde v
  have hV_mul : V * MK = Matrix.diagonal (fun i : Fin N => Polynomial.aeval (v i) F) * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    -- Show ∑ k, v i ^ k * MK k j = aeval (v i) F * v i ^ j
    let ev : A →+* K := AdjoinRoot.lift (Int.castRingHom K) (v i) (by
      have hpow : v i ^ N = 1 := by
        dsimp [v]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hpow])
    have hev_mk : ∀ g : ℤ[X], ev (AdjoinRoot.mk _ g) = Polynomial.aeval (v i) g := by
      intro g
      rw [AdjoinRoot.lift_mk, Polynomial.aeval_def]
      rfl
    have hbasis_ev : ∀ r : Fin pb.dim, ev (pb.basis r) = v i ^ r.val := by
      intro r
      rw [pb.basis_eq_pow, map_pow]
      have hgen : pb.gen = AdjoinRoot.root (X ^ N - 1 : ℤ[X]) := AdjoinRoot.powerBasis'_gen hmonic
      rw [hgen, AdjoinRoot.lift_root]
    have hL_eq : L (pb.basis (eFin.symm j)) =
        ∑ k : Fin pb.dim, (M k (eFin.symm j)) • pb.basis k := by
      have h := (pb.basis.sum_repr (L (pb.basis (eFin.symm j)))).symm
      simpa [M, LinearMap.toMatrix_apply] using h
    have hev_L := congrArg ev hL_eq
    rw [map_sum] at hev_L
    have hlhs : ev (L (pb.basis (eFin.symm j))) = Polynomial.aeval (v i) F * v i ^ j.val := by
      change ev (AdjoinRoot.mk _ F * pb.basis (eFin.symm j)) = _
      rw [map_mul, hev_mk F, hbasis_ev (eFin.symm j)]
      simp [eFin]
    rw [hlhs] at hev_L
    change ∑ k : Fin N, V i k * MK k j = Polynomial.aeval (v i) F * V i j
    have hVij : V i j = v i ^ j.val := Matrix.vandermonde_apply v i j
    rw [hVij, hev_L]
    rw [← eFin.sum_comp (fun k : Fin N => V i k * MK k j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [V, Matrix.vandermonde_apply, MK, M', Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply,
      zsmul_eq_mul, map_mul, map_intCast, Int.coe_castRingHom, hbasis_ev k]
    simp only [eFin, finCongr_apply, Fin.val_cast]
    ring
  have hV_det_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hlt : i < j := Finset.mem_Ioi.mp hj
    exact sub_ne_zero.mpr (hζ.injOn_pow.ne (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt)) (by omega))
  have hdet_eq := congrArg Matrix.det hV_mul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet_eq
  rw [mul_comm V.det MK.det] at hdet_eq
  exact mul_right_cancel₀ hV_det_ne hdet_eq

/-- Prime ideal valuation `v_P(x)` in a Dedekind domain `R`, as an `ℕ`. -/
private noncomputable def pval {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) (x : R) : ℕ :=
  Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))

private lemma pval_ge_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x : R} (hx : x ≠ 0) (n : ℕ) :
    n ≤ pval P x ↔ x ∈ P ^ n := by
  have hI_ne : Ideal.span {x} ≠ 0 := by
    rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hP_irred : Irreducible P := (Ideal.prime_of_isPrime hPne hP).irreducible
  have hdvd_iff : P ^ n ∣ Ideal.span {x} ↔ n ≤ pval P x := by
    have hnorm : normalize P = P := by simp
    have hpow := UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero n hPne) hI_ne
    rw [hpow]
    have hnf_pow : UniqueFactorizationMonoid.normalizedFactors (P ^ n) =
        Multiset.replicate n P := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irred, hnorm,
        Multiset.nsmul_singleton]
    rw [hnf_pow]
    constructor
    · intro h
      have hP := Multiset.le_iff_count.mp h P
      simpa [pval] using hP
    · intro h
      rw [Multiset.le_iff_count]
      intro q
      by_cases hq : q = P
      · subst hq; simpa [pval] using h
      · simp [Multiset.count_replicate, Ne.symm hq]
  rw [← hdvd_iff, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

private lemma pval_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    pval P (x * y) = pval P x + pval P y := by
  have hxI : Ideal.span {x} ≠ 0 := by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hyI : Ideal.span {y} ≠ 0 := by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  unfold pval
  rw [← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul hxI hyI, Multiset.count_add]

private lemma pval_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} {x : R} (hx : x ≠ 0) (n : ℕ) :
    pval P (x ^ n) = n * pval P x := by
  induction n with
  | zero =>
    unfold pval
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pval_mul (pow_ne_zero n hx) hx, ih]
    ring

private lemma pval_prod {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ≠ 0) :
    pval P (∏ i ∈ s, f i) = ∑ i ∈ s, pval P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold pval
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [pval_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma pval_eq_zero_of_not_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x : R} (hx : x ∉ P) :
    pval P x = 0 := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ P.zero_mem)
  by_contra hne
  have h1 : 1 ≤ pval P x := Nat.pos_of_ne_zero hne
  have hmem := (pval_ge_iff hP hPne hx0 1).mp h1
  rw [pow_one] at hmem
  exact hx hmem

private lemma pval_pos_of_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x : R} (hx0 : x ≠ 0) (hx : x ∈ P) :
    1 ≤ pval P x :=
  (pval_ge_iff hP hPne hx0 1).mpr (by rwa [pow_one])

private lemma pval_neg {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (x : R) : pval P (-x) = pval P x := by
  unfold pval
  rw [Ideal.span_singleton_neg]

private lemma pval_add_ge_min {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (pval P x) (pval P y) ≤ pval P (x + y) := by
  rw [pval_ge_iff hP hPne hxy]
  exact Ideal.add_mem _
    ((pval_ge_iff hP hPne hx _).mp (min_le_left _ _))
    ((pval_ge_iff hP hPne hy _).mp (min_le_right _ _))

private lemma pval_add_eq_of_lt {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : pval P x < pval P y) :
    x + y ≠ 0 ∧ pval P (x + y) = pval P x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hyx, pval_neg] at hlt
    omega
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push_neg at hgt
    have hmem_xy : x + y ∈ P ^ (pval P x + 1) := (pval_ge_iff hP hPne hxy _).mp hgt
    have hmem_y : y ∈ P ^ (pval P x + 1) := (pval_ge_iff hP hPne hy _).mp hlt
    have hmem_x : x ∈ P ^ (pval P x + 1) := by
      have hx_eq : x = (x + y) - y := by ring
      have hsub := Ideal.sub_mem (P ^ (pval P x + 1)) hmem_xy hmem_y
      rwa [← hx_eq] at hsub
    have hle := (pval_ge_iff hP hPne hx _).mpr hmem_x
    omega
  · have h := pval_add_ge_min hP hPne hx hy hxy
    omega

private lemma pval_add_eq_left_of_mem_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x y : R}
    (hx : x ≠ 0) (hy : y ∈ P ^ (pval P x + 1)) :
    x + y ≠ 0 ∧ pval P (x + y) = pval P x := by
  by_cases hy0 : y = 0
  · subst hy0; simp [hx]
  · exact pval_add_eq_of_lt hP hPne hx hy0 ((pval_ge_iff hP hPne hy0 _).mpr hy)

private lemma one_add_pow_three_pow_mod_nine {R : Type*} [CommRing R] (x : R) :
    ∀ r : ℕ, 1 ≤ r →
      ∃ g : R, (1 + x) ^ (3 ^ r) =
        1 + 3 * x ^ (3 ^ (r - 1)) + 3 * x ^ (2 * 3 ^ (r - 1)) + x ^ (3 ^ r) + 9 * g := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, ?_⟩
      ring
    · obtain ⟨g, hg⟩ := ih (by omega)
      set y := x ^ (3 ^ r)
      set h := x ^ (3 ^ (r - 1)) + x ^ (2 * 3 ^ (r - 1)) + 3 * g
      have hprev : (1 + x) ^ (3 ^ r) = (1 + y) + 3 * h := by
        rw [hg]; dsimp [y, h]; ring
      have hpow : (1 + x) ^ (3 ^ (r + 1)) = ((1 + y) + 3 * h) ^ 3 := by
        rw [pow_succ, pow_mul, hprev]
      refine ⟨(1 + y) ^ 2 * h + 3 * (1 + y) * h ^ 2 + 3 * h ^ 3, ?_⟩
      rw [hpow]
      have hy2 : y ^ 2 = x ^ (2 * 3 ^ r) := by
        dsimp [y]; rw [← pow_mul, mul_comm]
      have hy3 : y ^ 3 = x ^ (3 ^ (r + 1)) := by
        dsimp [y]; rw [← pow_mul, ← pow_succ]
      simp only [Nat.add_sub_cancel]
      rw [← hy2, ← hy3]
      ring

private lemma pval_pow_three_sub_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) (h3ne : (3 : R) ≠ 0) (h3mem : (3 : R) ∈ P)
    {u : R} (hu_ne : u - 1 ≠ 0) (hge : pval P 3 ≤ pval P (u - 1)) :
    u ^ 3 - 1 ≠ 0 ∧ pval P (u ^ 3 - 1) = pval P (u - 1) + pval P 3 := by
  set y := u - 1
  have hu : u = 1 + y := by dsimp [y]; ring
  have hexp : u ^ 3 - 1 = 3 * y + (3 * y ^ 2 + y ^ 3) := by rw [hu]; ring
  have h3y_ne : 3 * y ≠ 0 := mul_ne_zero h3ne hu_ne
  have h3y_val : pval P (3 * y) = pval P 3 + pval P y := pval_mul h3ne hu_ne
  have he_pos : 1 ≤ pval P 3 := pval_pos_of_mem hP hPne h3ne h3mem
  have htail_mem : 3 * y ^ 2 + y ^ 3 ∈ P ^ (pval P (3 * y) + 1) := by
    have h1 : 3 * y ^ 2 ∈ P ^ (pval P (3 * y) + 1) := by
      rw [← pval_ge_iff hP hPne (mul_ne_zero h3ne (pow_ne_zero 2 hu_ne)),
        pval_mul h3ne (pow_ne_zero 2 hu_ne), pval_pow hu_ne 2, h3y_val]
      omega
    have h2 : y ^ 3 ∈ P ^ (pval P (3 * y) + 1) := by
      rw [← pval_ge_iff hP hPne (pow_ne_zero 3 hu_ne), pval_pow hu_ne 3, h3y_val]
      omega
    exact Ideal.add_mem _ h1 h2
  have hres := pval_add_eq_left_of_mem_pow hP hPne h3y_ne htail_mem
  rw [← hexp, h3y_val] at hres
  exact ⟨hres.1, by rw [hres.2]; ring⟩

private lemma pval_pow_three_pow_sub_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) (h3ne : (3 : R) ≠ 0) (h3mem : (3 : R) ∈ P)
    {u : R} (hu_ne : u - 1 ≠ 0) (hge : pval P 3 ≤ pval P (u - 1)) :
    ∀ s : ℕ, u ^ (3 ^ s) - 1 ≠ 0 ∧ pval P (u ^ (3 ^ s) - 1) = pval P (u - 1) + s * pval P 3 := by
  intro s
  induction s with
  | zero => simp [hu_ne]
  | succ s ih =>
    obtain ⟨hne, hval⟩ := ih
    have hstep := pval_pow_three_sub_one hP hPne h3ne h3mem hne (by omega)
    rw [← pow_mul, ← pow_succ] at hstep
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, hval]
    ring

private lemma isIntegral_of_pow_one {K : Type*} [Field K] {x : K} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : IsIntegral ℤ x :=
  ⟨X ^ n - 1, by simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hn, by simp [hx]⟩

private lemma ok_ext {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K}
    (h : algebraMap (𝓞 K) K x = algebraMap (𝓞 K) K y) : x = y :=
  Subtype.ext h

/-- Discriminant of a cyclotomic power basis divides `M ^ finrank` in `ℤ`. -/
private lemma cyclotomic_discr_dvd_pow {M : ℕ} [NeZero M] (hM : 0 < M)
    {K₀ : Type*} [Field K₀] [NumberField K₀]
    {z₀ : 𝓞 K₀} (hζ₀ : IsPrimitiveRoot (z₀ : K₀) M)
    [IsCyclotomicExtension {M} ℚ K₀]
    (D : ℤ)
    (hD_rat : (D : ℚ) = Algebra.discr ℚ (hζ₀.powerBasis ℚ).basis) :
    D ∣ (M : ℤ) ^ Module.finrank ℚ K₀ := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  have hpb_gen : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
  have hfin : Module.finrank ℚ K₀ = pb₀.dim := pb₀.finrank
  rw [hfin]
  have hz₀M : (z₀ : K₀) ^ M = 1 := hζ₀.pow_eq_one
  have hmin_int : IsIntegral ℤ (z₀ : K₀) := z₀.2
  have hdvd_poly : minpoly ℤ (z₀ : K₀) ∣ (X ^ M - 1 : ℤ[X]) := by
    apply minpoly.isIntegrallyClosed_dvd hmin_int
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one]
    exact sub_eq_zero.mpr hz₀M
  obtain ⟨Q, hQ⟩ := hdvd_poly
  have hderiv := congrArg Polynomial.derivative hQ
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
    sub_zero, Polynomial.derivative_mul] at hderiv
  have heval := congrArg (Polynomial.aeval (z₀ : K₀)) hderiv
  simp only [map_mul, map_add, map_natCast, map_pow, Polynomial.aeval_X,
    minpoly.aeval, zero_mul, add_zero] at heval
  have hmin_eq : (minpoly ℤ (z₀ : K₀)).map (Int.castRingHom ℚ) = minpoly ℚ pb₀.gen := by
    rw [hpb_gen]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hmin_int).symm
  have hderiv_map : Polynomial.aeval pb₀.gen (Polynomial.derivative (minpoly ℚ pb₀.gen)) =
      Polynomial.aeval (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀))) := by
    rw [← hmin_eq, hpb_gen, Polynomial.derivative_map]
    exact Polynomial.aeval_map_algebraMap ℚ (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀)))
  have hnorm_eq := congrArg (Algebra.norm ℚ) heval
  simp only [map_mul] at hnorm_eq
  have hnorm_M : Algebra.norm ℚ ((M : K₀)) = (M : ℚ) ^ pb₀.dim := by
    rw [← hfin]
    simpa using Algebra.norm_algebraMap (R := ℚ) (S := K₀) (M : ℚ)
  have hnorm_Q_int : IsIntegral ℤ (Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) Q)) := by
    apply Algebra.isIntegral_norm ℚ
    have : Polynomial.aeval (z₀ : K₀) Q = ((Polynomial.aeval z₀ Q : 𝓞 K₀) : K₀) :=
      Polynomial.aeval_algebraMap_apply K₀ z₀ Q
    rw [this]
    exact (Polynomial.aeval z₀ Q).2
  obtain ⟨q_int, hq_int⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_Q_int
  have hdiscr := Algebra.discr_powerBasis_eq_norm ℚ pb₀
  rw [← hD_rat, hderiv_map] at hdiscr
  have hnorm_z_pm : Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1)) = 1 ∨
      Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1)) = -1 := by
    have hsq : (Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1))) ^ M = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hz₀M, one_pow, map_one]
    have hq_int' : IsIntegral ℤ (Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1))) :=
      Algebra.isIntegral_norm ℚ (hmin_int.pow _)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int'
    have hrM : r ^ M = 1 := by
      have : algebraMap ℤ ℚ (r ^ M) = 1 := by rw [map_pow, hr, hsq]
      exact Int.cast_injective (α := ℚ) (this.trans (Int.cast_one (R := ℚ)).symm)
    have hr_unit : IsUnit r := isUnit_of_pow_one hM hrM
    rcases Int.isUnit_iff.mp hr_unit with rfl | rfl
    · left; simpa using hr.symm
    · right; simpa using hr.symm
  set sgn : ℤ := (-1) ^ (Module.finrank ℚ K₀ * (Module.finrank ℚ K₀ - 1) / 2)
  have hsgn_sq : (sgn : ℚ) * (sgn : ℚ) = 1 := by
    dsimp [sgn]; push_cast; rw [← mul_pow]; norm_num
  rcases hnorm_z_pm with hz1 | hzm1
  · refine ⟨sgn * q_int, ?_⟩
    have hq : ((D * (sgn * q_int) : ℤ) : ℚ) = (((M : ℤ) ^ pb₀.dim : ℤ) : ℚ) := by
      push_cast
      calc (D : ℚ) * ((sgn : ℚ) * (q_int : ℚ))
          = ((sgn : ℚ) * (sgn : ℚ)) *
            (Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀)))) *
              Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) Q)) := by
              rw [hdiscr, ← hq_int]; dsimp [sgn]; push_cast; ring
        _ = Algebra.norm ℚ (M : K₀) * Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1)) := by
              rw [hsgn_sq, one_mul, ← hnorm_eq]
        _ = (M : ℚ) ^ pb₀.dim := by rw [hnorm_M, hz1, mul_one]
    exact (by exact_mod_cast hq : D * (sgn * q_int) = (M : ℤ) ^ pb₀.dim).symm
  · refine ⟨-(sgn * q_int), ?_⟩
    have hq : ((D * -(sgn * q_int) : ℤ) : ℚ) = (((M : ℤ) ^ pb₀.dim : ℤ) : ℚ) := by
      push_cast
      calc (D : ℚ) * -((sgn : ℚ) * (q_int : ℚ))
          = -(((sgn : ℚ) * (sgn : ℚ)) *
            (Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀)))) *
              Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) Q))) := by
              rw [hdiscr, ← hq_int]; dsimp [sgn]; push_cast; ring
        _ = -(Algebra.norm ℚ (M : K₀) * Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1))) := by
              rw [hsgn_sq, one_mul, ← hnorm_eq]
        _ = (M : ℚ) ^ pb₀.dim := by rw [hnorm_M, hzm1]; ring
    exact (by exact_mod_cast hq : D * -(sgn * q_int) = (M : ℤ) ^ pb₀.dim).symm

private lemma trace_matrix_conductor {K₀ : Type*} [Field K₀] [NumberField K₀]
    {z₀ : 𝓞 K₀} (pb₀ : PowerBasis ℚ K₀) (hpb_gen : pb₀.gen = (z₀ : K₀))
    (T_int : Matrix (Fin pb₀.dim) (Fin pb₀.dim) ℤ)
    (hT_map : T_int.map (Int.castRingHom ℚ) = Algebra.traceMatrix ℚ pb₀.basis)
    (x : 𝓞 K₀) :
    (T_int.det : 𝓞 K₀) * x ∈ Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)) := by
  let D : ℤ := T_int.det
  let v : Fin pb₀.dim → ℚ := fun i => pb₀.basis.repr (x : K₀) i
  have hv_sum : (x : K₀) = ∑ i : Fin pb₀.dim, v i • pb₀.basis i :=
    (pb₀.basis.sum_repr (x : K₀)).symm
  let w_int : Fin pb₀.dim → ℤ := fun j => Algebra.intTrace ℤ (𝓞 K₀) (z₀ ^ j.val * x)
  have hTw : (Algebra.traceMatrix ℚ pb₀.basis).mulVec v = fun j => (w_int j : ℚ) := by
    ext j
    rw [Matrix.mulVec, dotProduct]
    have h1 : Algebra.trace ℚ K₀ ((algebraMap (𝓞 K₀) K₀ (z₀ ^ j.val)) * (x : K₀)) =
        ∑ i : Fin pb₀.dim, Algebra.trace ℚ K₀ (pb₀.basis j * pb₀.basis i) * v i := by
      conv_lhs => rw [hv_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pb₀.basis_eq_pow, pb₀.basis_eq_pow, hpb_gen, map_pow]
      have hcomm : (z₀ : K₀) ^ j.val * (v i • (z₀ : K₀) ^ i.val) =
          v i • ((z₀ : K₀) ^ j.val * (z₀ : K₀) ^ i.val) := by
        rw [Rat.smul_def, Rat.smul_def]; ring
      change Algebra.trace ℚ K₀ ((z₀ : K₀) ^ j.val * (v i • (z₀ : K₀) ^ i.val)) = _
      rw [hcomm, map_smul, smul_eq_mul, mul_comm (v i)]
    have h2 : ((w_int j : ℤ) : ℚ) = Algebra.trace ℚ K₀ ((algebraMap (𝓞 K₀) K₀ (z₀ ^ j.val)) * (x : K₀)) := by
      dsimp [w_int]
      have hcast := Algebra.algebraMap_intTrace (A := ℤ) (B := 𝓞 K₀) (K := ℚ) (L := K₀)
        (z₀ ^ j.val * x)
      simpa [map_mul] using hcast
    rw [h2, h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  let c_int : Fin pb₀.dim → ℤ := T_int.adjugate.mulVec w_int
  have hDv : ∀ i : Fin pb₀.dim, (D : ℚ) * v i = (c_int i : ℚ) := by
    intro i
    have hmul := congrArg (T_int.adjugate.map (Int.castRingHom ℚ)).mulVec hTw
    have hprod : (T_int.adjugate.map (Int.castRingHom ℚ)) * (T_int.map (Int.castRingHom ℚ)) =
        Matrix.diagonal (fun _ => (D : ℚ)) := by
      rw [← Matrix.map_mul (f := Int.castRingHom ℚ), Matrix.adjugate_mul]
      ext a b
      simp only [Matrix.map_apply, Matrix.diagonal_apply, Int.coe_castRingHom]
      have hsmul : (T_int.det • (1 : Matrix (Fin pb₀.dim) (Fin pb₀.dim) ℤ)) a b =
          if a = b then D else 0 := by
        simp [D, Matrix.one_apply]
      rw [hsmul]
      split_ifs <;> simp
    rw [Matrix.mulVec_mulVec, ← hT_map, hprod] at hmul
    have hi := congrFun hmul i
    rw [Matrix.mulVec_diagonal] at hi
    have hrhs : ((T_int.adjugate.map (Int.castRingHom ℚ)).mulVec fun j => (w_int j : ℚ)) i =
        (c_int i : ℚ) := by
      dsimp [c_int]
      simp [Matrix.mulVec, dotProduct]
    rw [hrhs] at hi
    exact hi
  have hx_eq : (D : 𝓞 K₀) * x = ∑ i : Fin pb₀.dim, (c_int i : 𝓞 K₀) * z₀ ^ i.val := by
    apply ok_ext
    simp only [map_mul, map_sum, map_pow, map_intCast]
    change (D : K₀) * (x : K₀) = ∑ i : Fin pb₀.dim, (c_int i : K₀) * (z₀ : K₀) ^ i.val
    rw [hv_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb₀.basis_eq_pow, hpb_gen]
    have hsmul : (v i • ((z₀ : K₀) ^ i.val)) = ((v i : ℚ) : K₀) * (z₀ : K₀) ^ i.val :=
      Rat.smul_def (v i) _
    rw [hsmul, ← mul_assoc]
    have hdi' : (D : K₀) * ((v i : ℚ) : K₀) = (c_int i : K₀) := by
      have h := congrArg (Rat.cast (K := K₀)) (hDv i)
      simpa using h
    rw [hdi']
  rw [hx_eq]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact Subalgebra.pow_mem (Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)))
    (Algebra.subset_adjoin (Set.mem_singleton z₀)) i.val

/-- In a cyclotomic field `K₀` of order `M` with `3 ∤ M`, there exists `D : ℤ` with `3 ∤ D`
such that `D * x ∈ Algebra.adjoin ℤ {z₀}` for every `x : 𝓞 K₀`. -/
private lemma cyclotomic_conductor_coprime_three {M : ℕ} [NeZero M] (hM : 0 < M) (h3M : ¬ 3 ∣ M)
    {K₀ : Type*} [Field K₀] [NumberField K₀]
    {z₀ : 𝓞 K₀} (hζ₀ : IsPrimitiveRoot (z₀ : K₀) M)
    [IsCyclotomicExtension {M} ℚ K₀] :
    ∃ D : ℤ, ¬ (3 : ℤ) ∣ D ∧ ∀ x : 𝓞 K₀, (D : 𝓞 K₀) * x ∈ Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)) := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  have hpb_gen : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
  let T_int : Matrix (Fin pb₀.dim) (Fin pb₀.dim) ℤ := fun i j =>
    Algebra.intTrace ℤ (𝓞 K₀) (z₀ ^ i.val * z₀ ^ j.val)
  have hT_map : T_int.map (Int.castRingHom ℚ) = Algebra.traceMatrix ℚ pb₀.basis := by
    ext i j
    change ((Algebra.intTrace ℤ (𝓞 K₀) (z₀ ^ i.val * z₀ ^ j.val) : ℤ) : ℚ) =
      Algebra.trace ℚ K₀ (pb₀.basis i * pb₀.basis j)
    rw [pb₀.basis_eq_pow, pb₀.basis_eq_pow, hpb_gen]
    have hcast := Algebra.algebraMap_intTrace (A := ℤ) (B := 𝓞 K₀) (K := ℚ) (L := K₀)
      (z₀ ^ i.val * z₀ ^ j.val)
    simpa [map_mul, map_pow] using hcast
  let D : ℤ := T_int.det
  have hD_rat : (D : ℚ) = Algebra.discr ℚ pb₀.basis := by
    rw [Algebra.discr_def, ← hT_map]
    simpa [D] using RingHom.map_det (Int.castRingHom ℚ) T_int
  have hD_dvd : D ∣ (M : ℤ) ^ Module.finrank ℚ K₀ := cyclotomic_discr_dvd_pow hM hζ₀ D hD_rat
  have h3D : ¬ (3 : ℤ) ∣ D := by
    intro h3
    have h3pow : (3 : ℤ) ∣ (M : ℤ) ^ Module.finrank ℚ K₀ := h3.trans hD_dvd
    have h3nat : 3 ∣ M ^ Module.finrank ℚ K₀ := by exact_mod_cast h3pow
    exact h3M (Nat.prime_three.dvd_of_dvd_pow h3nat)
  exact ⟨D, h3D, fun x => trace_matrix_conductor pb₀ hpb_gen T_int hT_map x⟩

/-- `3` is unramified in `CyclotomicField M ℚ` when `3 ∤ M`: `pval P₀ 3 = 1` for every prime `P₀ ∣ 3`. -/
private lemma cyclotomic_pval_three_eq_one {M : ℕ} [NeZero M] (hM : 0 < M) (h3M : ¬ 3 ∣ M)
    {P₀ : Ideal (𝓞 (CyclotomicField M ℚ))} (hP₀ : P₀.IsPrime) (h3mem : (3 : 𝓞 (CyclotomicField M ℚ)) ∈ P₀) :
    pval P₀ (3 : 𝓞 (CyclotomicField M ℚ)) = 1 := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  haveI : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let K₀ := CyclotomicField M ℚ
  have h3ne : (3 : 𝓞 K₀) ≠ 0 := by norm_num
  have hP₀ne : P₀ ≠ 0 := fun h0 => h3ne (by simpa [h0] using h3mem)
  have hge1 : 1 ≤ pval P₀ (3 : 𝓞 K₀) := pval_pos_of_mem hP₀ hP₀ne h3ne h3mem
  by_contra hne1
  have hge2 : 2 ≤ pval P₀ (3 : 𝓞 K₀) := by omega
  -- Construct z ∈ 𝓞 K₀ with z ∉ (3) and z ^ 2 ∈ (3)
  have hP₀_irred : Irreducible P₀ := (Ideal.prime_of_isPrime hP₀ne hP₀).irreducible
  have h3_dvd : P₀ ^ 2 ∣ Ideal.span {(3 : 𝓞 K₀)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact (pval_ge_iff hP₀ hP₀ne h3ne 2).mp hge2
  obtain ⟨J, hJ⟩ := h3_dvd
  -- Take z ∈ (P₀ * J) \ Ideal.span {3}
  have hlt : Ideal.span {(3 : 𝓞 K₀)} < P₀ * J := by
    rw [hJ, pow_two, mul_assoc]
    have hne : P₀ * (P₀ * J) ≠ P₀ * J := by
      intro heq
      have hJne : P₀ * J ≠ 0 := by
        intro h0
        have : Ideal.span {(3 : 𝓞 K₀)} = 0 := by rw [hJ, pow_two, mul_assoc, h0, mul_zero]
        exact h3ne (Ideal.span_singleton_eq_bot.mp this)
      have hP1 : P₀ = 1 := mul_right_cancel₀ hJne (by simpa using heq)
      rw [Ideal.one_eq_top] at hP1
      exact hP₀.ne_top hP1
    exact lt_of_le_of_ne Ideal.mul_le_right hne
  obtain ⟨z, hzPJ, hz_not3⟩ := SetLike.exists_of_lt hlt
  have hz2_mem3 : z ^ 2 ∈ Ideal.span {(3 : 𝓞 K₀)} := by
    rw [hJ, pow_two]
    have h1 : z * z ∈ (P₀ * J) * (P₀ * J) := Ideal.mul_mem_mul hzPJ hzPJ
    have hle : (P₀ * J) * (P₀ * J) ≤ P₀ * P₀ * J := by
      calc (P₀ * J) * (P₀ * J) = (P₀ * P₀ * J) * J := by ring
        _ ≤ P₀ * P₀ * J := Ideal.mul_le_left
    simpa [pow_two] using hle h1
  -- Use conductor D with 3 ∤ D
  let hζ₀ := IsCyclotomicExtension.zeta_spec M ℚ K₀
  let z₀ : 𝓞 K₀ := ⟨IsCyclotomicExtension.zeta M ℚ K₀,
    isIntegral_of_pow_one hM.ne' hζ₀.pow_eq_one⟩
  obtain ⟨D, h3D, hcond⟩ := cyclotomic_conductor_coprime_three hM h3M (z₀ := z₀) hζ₀
  set R₀ := Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀))
  have hw_mem : (D : 𝓞 K₀) * z ∈ R₀ := hcond z
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hz2_mem3
  have hDq_mem : (D : 𝓞 K₀) * q ∈ R₀ := hcond q
  -- Write D * z = aeval z₀ f and D * q = aeval z₀ g for f, g : ℤ[X]
  have hR₀_range : ∀ y ∈ R₀, ∃ f : ℤ[X], Polynomial.aeval z₀ f = y := by
    intro y hy
    dsimp only [R₀] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  obtain ⟨f, hf⟩ := hR₀_range _ hw_mem
  obtain ⟨g, hg⟩ := hR₀_range _ hDq_mem
  -- In 𝓞 K₀: (aeval z₀ f)^2 = D^2 * z^2 = 3 * D * (D * q) = aeval z₀ (3 * C D * g)
  have hsq_eq : Polynomial.aeval (z₀ : K₀) (f ^ 2 - 3 * C D * g) = 0 := by
    have h1 : Polynomial.aeval z₀ (f ^ 2 - 3 * C D * g) = 0 := by
      simp only [map_sub, map_pow, map_mul, map_ofNat, Polynomial.aeval_C, hf, hg]
      have hz2 : z ^ 2 = 3 * q := hq
      calc ((D : 𝓞 K₀) * z) ^ 2 - 3 * (D : 𝓞 K₀) * ((D : 𝓞 K₀) * q)
          = (D : 𝓞 K₀) ^ 2 * z ^ 2 - 3 * (D : 𝓞 K₀) ^ 2 * q := by ring
        _ = (D : 𝓞 K₀) ^ 2 * (3 * q) - 3 * (D : 𝓞 K₀) ^ 2 * q := by rw [hz2]
        _ = 0 := by ring
    have h2 : Polynomial.aeval (z₀ : K₀) (f ^ 2 - 3 * C D * g) =
        ((Polynomial.aeval z₀ (f ^ 2 - 3 * C D * g) : 𝓞 K₀) : K₀) :=
      Polynomial.aeval_algebraMap_apply (A := 𝓞 K₀) (B := K₀) z₀ (f ^ 2 - 3 * C D * g)
    rw [h2, h1]
    rfl
  -- So minpoly ℤ (z₀ : K₀) divides f^2 - 3 * C D * g in ℤ[X]
  have hdvd_sq : minpoly ℤ (z₀ : K₀) ∣ f ^ 2 - 3 * C D * g :=
    minpoly.isIntegrallyClosed_dvd z₀.2 hsq_eq
  -- Reduce modulo 3: μ_3 divides f_3^2 and μ_3 divides X^M - 1, which is separable over ZMod 3!
  have hdvd_XM : minpoly ℤ (z₀ : K₀) ∣ (X ^ M - 1 : ℤ[X]) :=
    minpoly.isIntegrallyClosed_dvd z₀.2 (by simp [z₀, hζ₀.pow_eq_one])
  set μ := minpoly ℤ (z₀ : K₀)
  let red : ℤ[X] →+* (ZMod 3)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 3))
  have hsep_XM : (red (X ^ M - 1)).Separable := by
    have hM3 : ((M : ℕ) : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact h3M
    have h := Polynomial.separable_X_pow_sub_C (1 : ZMod 3) hM3 one_ne_zero
    simpa [red] using h
  have hμ_dvd_XM : red μ ∣ red (X ^ M - 1) := map_dvd red hdvd_XM
  have hμ_sep : (red μ).Separable := Polynomial.Separable.of_dvd hsep_XM hμ_dvd_XM
  have hμ_sqfree : Squarefree (red μ) := hμ_sep.squarefree
  have hμ_dvd_f2 : red μ ∣ (red f) ^ 2 := by
    have h1 := map_dvd red hdvd_sq
    have h3zero : red (3 * C D * g) = 0 := by
      rw [map_mul, map_mul]
      have h3z : red (3 : ℤ[X]) = 0 := by
        rw [map_ofNat]
        change ((3 : ℕ) : (ZMod 3)[X]) = 0
        rw [← Polynomial.C_eq_natCast]
        have h3c : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [h3c, map_zero]
      rw [h3z, zero_mul, zero_mul]
    rw [map_sub, map_pow, h3zero, sub_zero] at h1
    exact h1
  -- Since red μ is squarefree in the PID (ZMod 3)[X] and divides (red f)^2, red μ divides red f
  have hμ_dvd_f : red μ ∣ red f := hμ_sqfree.isRadical 2 (red f) hμ_dvd_f2
  obtain ⟨h_mod, hh_mod⟩ := hμ_dvd_f
  -- Lift h_mod to ℤ[X]
  let liftPoly : (ZMod 3)[X] → ℤ[X] := fun p =>
    ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).val : ℤ)
  have hred_lift : ∀ p : (ZMod 3)[X], red (liftPoly p) = p := by
    intro p
    ext n
    dsimp [red, liftPoly]
    rw [Polynomial.coeff_map, Polynomial.finset_sum_coeff]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
      · intro h; exact absurd hn h
    · rw [Polynomial.notMem_support_iff.mp hn, Finset.sum_eq_zero]
      · simp
      · intro b hb; simp [Polynomial.coeff_monomial, show b ≠ n from fun h => hn (h ▸ hb)]
  have hker_red : ∀ p : ℤ[X], red p = 0 → ∃ r : ℤ[X], p = 3 * r := by
    intro p hp
    refine ⟨∑ i ∈ p.support, Polynomial.monomial i (p.coeff i / 3), ?_⟩
    ext n
    rw [Polynomial.coeff_ofNat_mul, Polynomial.finset_sum_coeff]
    have hcoeff : ((p.coeff n : ℤ) : ZMod 3) = 0 := by
      have := congrArg (fun q => q.coeff n) hp
      simpa [red] using this
    have hd3 : (3 : ℤ) ∣ p.coeff n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp [Int.mul_ediv_cancel' hd3]
      · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
      · intro h; exact absurd hn h
    · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hp0, Finset.sum_eq_zero]
      · simp
      · intro b hb
        have hbn : b ≠ n := fun h => hn (h ▸ hb)
        simp [Polynomial.coeff_monomial, hbn]
  have hdiff_zero : red (f - μ * liftPoly h_mod) = 0 := by
    rw [map_sub, map_mul, hred_lift, ← hh_mod, sub_self]
  obtain ⟨r, hr⟩ := hker_red _ hdiff_zero
  -- Evaluate at z₀: D * z = aeval z₀ f = 3 * aeval z₀ r ∈ Ideal.span {3}
  have hDz_mem3 : (D : 𝓞 K₀) * z ∈ Ideal.span {(3 : 𝓞 K₀)} := by
    have hμ0 : Polynomial.aeval z₀ μ = 0 := by
      apply Subtype.ext
      show algebraMap (𝓞 K₀) K₀ (Polynomial.aeval z₀ μ) = 0
      rw [← Polynomial.aeval_algebraMap_apply K₀ z₀ μ]
      exact minpoly.aeval ℤ (z₀ : K₀)
    have hev : (D : 𝓞 K₀) * z = 3 * Polynomial.aeval z₀ r := by
      rw [← hf]
      have hf_eq : f = μ * liftPoly h_mod + 3 * r := eq_add_of_sub_eq' hr
      rw [hf_eq, map_add, map_mul, map_mul, hμ0, zero_mul, zero_add, map_ofNat]
    exact Ideal.mem_span_singleton.mpr ⟨Polynomial.aeval z₀ r, hev⟩
  -- Since 3 ∤ D, Bezout gives z ∈ Ideal.span {3}, contradicting hz_not3
  have hcop : IsCoprime (3 : ℤ) D := by
    have hprime3 : Prime (3 : ℤ) := Int.prime_three
    exact hprime3.coprime_iff_not_dvd.mpr h3D
  obtain ⟨a, b, hab⟩ := hcop
  have hz_mem3 : z ∈ Ideal.span {(3 : 𝓞 K₀)} := by
    have h1 : z = 3 * ((a : 𝓞 K₀) * z) + (b : 𝓞 K₀) * ((D : 𝓞 K₀) * z) := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab
      push_cast at hcast
      linear_combination z * hcast.symm
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_span_singleton.mpr ⟨(a : 𝓞 K₀) * z, rfl⟩)
      (Ideal.mul_mem_left _ _ hDz_mem3)
  exact hz_not3 hz_mem3

/-- In `K₀ = CyclotomicField M ℚ` with `3 ∤ M`, every `M`-th root of unity `η` in `𝓞 K₀`
satisfies `pval P₀ ((η + 1)^M - 1) ≤ 1` for every prime `P₀ ∣ 3`. -/
private lemma cyclotomic_frob_pval_le_one {M : ℕ} [NeZero M] (hM : 0 < M) (h3M : ¬ 3 ∣ M)
    {P₀ : Ideal (𝓞 (CyclotomicField M ℚ))} (hP₀ : P₀.IsPrime)
    (h3mem : (3 : 𝓞 (CyclotomicField M ℚ)) ∈ P₀)
    {η : 𝓞 (CyclotomicField M ℚ)} (hη : η ^ M = 1) :
    pval P₀ ((η + 1) ^ M - 1) ≤ 1 := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  haveI : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let K₀ := CyclotomicField M ℚ
  have h3ne : (3 : 𝓞 K₀) ≠ 0 := by norm_num
  have hP₀ne : P₀ ≠ 0 := fun h0 => h3ne (by simpa [h0] using h3mem)
  have he3 : pval P₀ (3 : 𝓞 K₀) = 1 := cyclotomic_pval_three_eq_one hM h3M hP₀ h3mem
  -- If (η + 1)^M - 1 ∉ P₀, pval is 0 ≤ 1
  by_cases hmem : (η + 1) ^ M - 1 ∈ P₀
  swap
  · rw [pval_eq_zero_of_not_mem hP₀ hP₀ne hmem]; omega
  -- If (η + 1)^M - 1 = 0, note pval 0 = 0 ≤ 1 (we handle = 0 separately, and wait: pval P₀ 0 = 0!)
  by_cases hzero : (η + 1) ^ M - 1 = 0
  · unfold pval
    rw [hzero, Ideal.span_singleton_zero, ← Ideal.zero_eq_bot,
      UniqueFactorizationMonoid.normalizedFactors_zero]
    simp
  -- Construct the Frobenius automorphism σ : K₀ ≃ₐ[ℚ] K₀ with σ(ζ₀) = ζ₀ ^ 3
  have h3cop : Nat.Coprime 3 M := Nat.prime_three.coprime_iff_not_dvd.mpr h3M
  let hζ₀ := IsCyclotomicExtension.zeta_spec M ℚ K₀
  let z₀ : 𝓞 K₀ := ⟨IsCyclotomicExtension.zeta M ℚ K₀,
    isIntegral_of_pow_one hM.ne' hζ₀.pow_eq_one⟩
  let hζ₀3 : IsPrimitiveRoot ((z₀ : K₀) ^ 3) M := hζ₀.pow_of_coprime 3 h3cop
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  let pb₀3 : PowerBasis ℚ K₀ := hζ₀3.powerBasis ℚ
  have hmin_eq : minpoly ℚ pb₀.gen = minpoly ℚ pb₀3.gen := by
    have h1 : minpoly ℚ pb₀.gen = Polynomial.cyclotomic M ℚ := by
      rw [IsPrimitiveRoot.powerBasis_gen ℚ hζ₀]
      refine (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hM) ?_
        (Polynomial.cyclotomic.monic M ℚ)).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ₀.isRoot_cyclotomic hM
    have h2 : minpoly ℚ pb₀3.gen = Polynomial.cyclotomic M ℚ := by
      rw [IsPrimitiveRoot.powerBasis_gen ℚ hζ₀3]
      refine (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hM) ?_
        (Polynomial.cyclotomic.monic M ℚ)).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ₀3.isRoot_cyclotomic hM
    rw [h1, h2]
  let σK : K₀ ≃ₐ[ℚ] K₀ := pb₀.equivOfMinpoly pb₀3 hmin_eq
  have hσ_z₀ : σK (z₀ : K₀) = (z₀ : K₀) ^ 3 := by
    have h1 : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
    have h2 : pb₀3.gen = (z₀ : K₀) ^ 3 := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀3
    calc σK (z₀ : K₀) = σK pb₀.gen := by rw [h1]
      _ = pb₀3.gen := pb₀.equivOfMinpoly_gen pb₀3 hmin_eq
      _ = (z₀ : K₀) ^ 3 := h2
  -- Restrict σK to a ring equiv σ : 𝓞 K₀ ≃+* 𝓞 K₀
  let σ : 𝓞 K₀ ≃+* 𝓞 K₀ :=
    { toFun := fun x => ⟨σK (x : K₀), x.2.map σK.toAlgHom⟩
      invFun := fun x => ⟨σK.symm (x : K₀), x.2.map σK.symm.toAlgHom⟩
      left_inv := fun x => Subtype.ext (σK.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (σK.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul σK _ _)
      map_add' := fun x y => Subtype.ext (map_add σK _ _) }
  have hσz : σ z₀ = z₀ ^ 3 := Subtype.ext hσ_z₀
  -- Show σ(x) - x^3 ∈ P₀ for all x : 𝓞 K₀ using conductor D (with 3 ∤ D)
  obtain ⟨D, h3D, hcond⟩ := cyclotomic_conductor_coprime_three hM h3M (z₀ := z₀) hζ₀
  have hD_not_mem : (D : 𝓞 K₀) ∉ P₀ := by
    intro hDmem
    obtain ⟨a, b, hab⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3D
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab
      push_cast at hcast
      rw [← hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3mem) (Ideal.mul_mem_left _ _ hDmem)
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hσ_adjoin : ∀ y ∈ Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)), σ y - y ^ 3 ∈ P₀ := by
    intro y hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨f, hf⟩ := hy
    change Polynomial.aeval z₀ f = y at hf
    rw [← hf]
    clear hf y
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      have hexp : (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q) ^ 3 =
          (Polynomial.aeval z₀ p) ^ 3 + (Polynomial.aeval z₀ q) ^ 3 +
            3 * (Polynomial.aeval z₀ p * Polynomial.aeval z₀ q *
              (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q)) := by ring
      rw [hexp]
      have hsub : σ (Polynomial.aeval z₀ p) + σ (Polynomial.aeval z₀ q) -
          ((Polynomial.aeval z₀ p) ^ 3 + (Polynomial.aeval z₀ q) ^ 3 +
            3 * (Polynomial.aeval z₀ p * Polynomial.aeval z₀ q *
              (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q))) =
          (σ (Polynomial.aeval z₀ p) - (Polynomial.aeval z₀ p) ^ 3) +
          (σ (Polynomial.aeval z₀ q) - (Polynomial.aeval z₀ q) ^ 3) -
          3 * (Polynomial.aeval z₀ p * Polynomial.aeval z₀ q *
            (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q)) := by ring
      rw [hsub]
      exact Ideal.sub_mem _ (Ideal.add_mem _ hp hq) (Ideal.mul_mem_right _ _ h3mem)
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, eq_intCast, map_mul, map_intCast, map_pow, hσz]
      have hpow : (z₀ ^ 3) ^ n = (z₀ ^ n) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow, mul_pow, ← sub_mul]
      have ha3 : (3 : ℤ) ∣ a - a ^ 3 := by
        have h := ZMod.pow_card (a : ZMod 3)
        have h0 : ((a - a ^ 3 : ℤ) : ZMod 3) = 0 := by
          push_cast; rw [h, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      obtain ⟨t, ht⟩ := ha3
      have hcast : ((a : 𝓞 K₀) - (a : 𝓞 K₀) ^ 3) = 3 * (t : 𝓞 K₀) := by
        have := congrArg (Int.cast (R := 𝓞 K₀)) ht
        simpa using this
      rw [hcast]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h3mem)
  have hσ_frob : ∀ x : 𝓞 K₀, σ x - x ^ 3 ∈ P₀ := by
    intro x
    have hDx := hσ_adjoin ((D : 𝓞 K₀) * x) (hcond x)
    rw [map_mul, map_intCast, mul_pow] at hDx
    have hD3 : (3 : ℤ) ∣ D ^ 3 - D := by
      have h0 : ((D ^ 3 - D : ℤ) : ZMod 3) = 0 := by
        push_cast; rw [ZMod.pow_card (D : ZMod 3), sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    obtain ⟨t, ht⟩ := hD3
    have hD3_cast : ((D : 𝓞 K₀) ^ 3 - (D : 𝓞 K₀)) = 3 * (t : 𝓞 K₀) := by
      have := congrArg (Int.cast (R := 𝓞 K₀)) ht
      simpa using this
    have hmul_mem : (D : 𝓞 K₀) * (σ x - x ^ 3) ∈ P₀ := by
      have heq : (D : 𝓞 K₀) * (σ x - x ^ 3) =
          ((D : 𝓞 K₀) * σ x - (D : 𝓞 K₀) ^ 3 * x ^ 3) + ((D : 𝓞 K₀) ^ 3 - (D : 𝓞 K₀)) * x ^ 3 := by
        ring
      rw [heq, hD3_cast]
      exact Ideal.add_mem _ hDx (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h3mem))
    exact (hP₀.mem_or_mem hmul_mem).resolve_left hD_not_mem
  have hσ_P₀ : Ideal.map σ.toRingHom P₀ = P₀ := by
    ext y
    constructor
    · intro hy
      rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h1 := hσ_frob x
      have hx3 : x ^ 3 ∈ P₀ := Ideal.pow_mem_of_mem _ hx 3 (by omega)
      have : σ x = (σ x - x ^ 3) + x ^ 3 := by ring
      rw [show σ.toRingHom x = σ x from rfl, this]
      exact Ideal.add_mem _ h1 hx3
    · intro hy
      rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective]
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      have h1 := hσ_frob (σ.symm y)
      rw [σ.apply_symm_apply] at h1
      have hpow : (σ.symm y) ^ 3 ∈ P₀ := by
        have : (σ.symm y) ^ 3 = y - (y - (σ.symm y) ^ 3) := by ring
        rw [this]
        exact Ideal.sub_mem _ hy h1
      exact hP₀.mem_of_pow_mem 3 hpow
  -- Hence pval P₀ (σ x) = pval P₀ x for all x ≠ 0
  have hpval_σ : ∀ x : 𝓞 K₀, x ≠ 0 → pval P₀ (σ x) = pval P₀ x := by
    intro x hx
    have hσx : σ x ≠ 0 := by simpa using σ.injective.ne hx
    have hpow_eq : ∀ n : ℕ, σ x ∈ P₀ ^ n ↔ x ∈ P₀ ^ n := fun n => by
      have hmap_pow : Ideal.map σ.toRingHom (P₀ ^ n) = P₀ ^ n := by
        rw [Ideal.map_pow, hσ_P₀]
      conv_lhs => rw [← hmap_pow]
      rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective]
      constructor
      · rintro ⟨a, ha, hax⟩; exact (σ.injective hax) ▸ ha
      · intro hx'; exact ⟨x, hx', rfl⟩
    apply le_antisymm
    · exact (pval_ge_iff hP₀ hP₀ne hx _).mpr ((hpow_eq _).mp ((pval_ge_iff hP₀ hP₀ne hσx _).mp le_rfl))
    · exact (pval_ge_iff hP₀ hP₀ne hσx _).mpr ((hpow_eq _).mpr ((pval_ge_iff hP₀ hP₀ne hx _).mp le_rfl))
  -- Also σ η = η ^ 3 (since η is a power of z₀!)
  have hση : σ η = η ^ 3 := by
    have hηK : (η : K₀) ^ M = 1 := by exact_mod_cast hη
    obtain ⟨j, _, hj⟩ := hζ₀.eq_pow_of_pow_eq_one hηK
    have hη_eq : η = z₀ ^ j := by
      apply ok_ext
      rw [map_pow]
      exact hj.symm
    rw [hη_eq, map_pow, hσz, ← pow_mul, ← pow_mul, mul_comm]
  -- Suppose for contradiction that 2 ≤ pval P₀ ((η + 1)^M - 1)
  by_contra hgt
  have hge2 : 2 ≤ pval P₀ ((η + 1) ^ M - 1) := by omega
  have hmem2 : (η + 1) ^ M - 1 ∈ P₀ ^ 2 := (pval_ge_iff hP₀ hP₀ne hzero 2).mp hge2
  -- Also (η^3 + 1)^M - 1 = σ((η + 1)^M - 1) ∈ P₀^2
  have hσ_val : pval P₀ ((η ^ 3 + 1) ^ M - 1) = pval P₀ ((η + 1) ^ M - 1) := by
    have h1 : σ ((η + 1) ^ M - 1) = (η ^ 3 + 1) ^ M - 1 := by
      simp [map_sub, map_pow, map_add, hση]
    rw [← h1]
    exact hpval_σ _ hzero
  have hσ_ne : (η ^ 3 + 1) ^ M - 1 ≠ 0 := by
    have h1 : σ ((η + 1) ^ M - 1) = (η ^ 3 + 1) ^ M - 1 := by
      simp [map_sub, map_pow, map_add, hση]
    rw [← h1]
    exact by simpa using σ.injective.ne hzero
  have hmem2_σ : (η ^ 3 + 1) ^ M - 1 ∈ P₀ ^ 2 :=
    (pval_ge_iff hP₀ hP₀ne hσ_ne 2).mp (by omega)
  -- Expand ((η + 1)^M)^3 - 1 = ((η^3 + 1) + 3 * η * (η + 1))^M - 1
  have hcube : (η + 1) ^ 3 = (η ^ 3 + 1) + 3 * (η * (η + 1)) := by ring
  have hlhs_mem2 : ((η + 1) ^ M) ^ 3 - 1 ∈ P₀ ^ 2 := by
    have hfac : ((η + 1) ^ M) ^ 3 - 1 = ((η + 1) ^ M - 1) * (((η + 1) ^ M) ^ 2 + (η + 1) ^ M + 1) := by
      ring
    rw [hfac]
    exact Ideal.mul_mem_right _ _ hmem2
  -- Binomial expansion modulo P₀^2 (since 9 ∈ P₀^2):
  have h9_mem2 : (9 : 𝓞 K₀) ∈ P₀ ^ 2 := by
    have : (9 : 𝓞 K₀) = 3 * 3 := by norm_num
    rw [this, pow_two]
    exact Ideal.mul_mem_mul h3mem h3mem
  have hbin : ∃ q : 𝓞 K₀,
      ((η ^ 3 + 1) + 3 * (η * (η + 1))) ^ M =
        (η ^ 3 + 1) ^ M + 3 * (M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1)) + 9 * q := by
    rw [add_comm, add_pow]
    have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : (1 : ℕ) ∈ (Finset.range (M + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest : ((Finset.range (M + 1)).erase 0).erase 1 =
        (Finset.range (M + 1)).filter (2 ≤ ·) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
    rw [hrest]
    refine ⟨∑ j ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
      3 ^ (j - 2) * (η * (η + 1)) ^ j * (η ^ 3 + 1) ^ (M - j) * (M.choose j : 𝓞 K₀), ?_⟩
    rw [Finset.mul_sum]
    have ht0 : (3 * (η * (η + 1))) ^ 0 * (η ^ 3 + 1) ^ (M - 0) * (M.choose 0 : 𝓞 K₀) =
        (η ^ 3 + 1) ^ M := by simp
    have ht1 : (3 * (η * (η + 1))) ^ 1 * (η ^ 3 + 1) ^ (M - 1) * (M.choose 1 : 𝓞 K₀) =
        3 * (M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1)) := by
      simp [Nat.choose_one_right]; ring
    rw [ht0, ht1, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    have h3j : (3 : 𝓞 K₀) ^ j = 9 * 3 ^ (j - 2) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [mul_pow, h3j]; ring
  obtain ⟨q, hq⟩ := hbin
  have hterm_mem2 : 3 * ((M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1))) ∈ P₀ ^ 2 := by
    have heq : 3 * ((M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1))) =
        (((η + 1) ^ M) ^ 3 - 1) - ((η ^ 3 + 1) ^ M - 1) - 9 * q := by
      have hpow_comm : ((η + 1) ^ M) ^ 3 = ((η + 1) ^ 3) ^ M := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow_comm, hcube, hq]; ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ hlhs_mem2 hmem2_σ) (Ideal.mul_mem_right _ _ h9_mem2)
  -- Each factor M, η^3 + 1, η, η + 1 is NOT in P₀, so product has pval 0, giving pval = 1 < 2!
  have hM_not : (M : 𝓞 K₀) ∉ P₀ := by
    intro hMm
    have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
    obtain ⟨a, b, hab⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab
      push_cast at hcast
      rw [← hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3mem) (Ideal.mul_mem_left _ _ hMm)
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hη_not : η ∉ P₀ := fun h => by
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by rw [← hη]; exact Ideal.pow_mem_of_mem _ h M hM
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hηp1_not : η + 1 ∉ P₀ := fun h => by
    have hp : (η + 1) ^ M ∈ P₀ := Ideal.pow_mem_of_mem _ h M hM
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have : (1 : 𝓞 K₀) = (η + 1) ^ M - ((η + 1) ^ M - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ hp hmem
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hη3p1_not : η ^ 3 + 1 ∉ P₀ := fun h => by
    have hp : (η ^ 3 + 1) ^ M ∈ P₀ := Ideal.pow_mem_of_mem _ h M hM
    have hmem_σ : (η ^ 3 + 1) ^ M - 1 ∈ P₀ := Ideal.pow_le_self (by omega) hmem2_σ
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have : (1 : 𝓞 K₀) = (η ^ 3 + 1) ^ M - ((η ^ 3 + 1) ^ M - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ hp hmem_σ
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  set prod := (M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1))
  have hprod_not : prod ∉ P₀ := by
    dsimp [prod]
    intro h
    rcases hP₀.mem_or_mem h with h1 | h2
    · rcases hP₀.mem_or_mem h1 with hM' | hpow
      · exact hM_not hM'
      · exact hη3p1_not (hP₀.mem_of_pow_mem _ hpow)
    · rcases hP₀.mem_or_mem h2 with hη' | hηp1'
      · exact hη_not hη'
      · exact hηp1_not hηp1'
  have hprod_ne : prod ≠ 0 := fun h0 => hprod_not (h0 ▸ P₀.zero_mem)
  have hval_term := (pval_ge_iff hP₀ hP₀ne (mul_ne_zero h3ne hprod_ne) 2).mpr hterm_mem2
  rw [pval_mul h3ne hprod_ne, he3, pval_eq_zero_of_not_mem hP₀ hP₀ne hprod_not] at hval_term
  omega

/-- Pullback of `pval` along an embedding `ι₀ : 𝓞 K₀ →+* 𝓞 K` when `pval P₀ 3 = 1`. -/
private lemma pval_map_eq_mul {R₀ R : Type*} [CommRing R₀] [IsDedekindDomain R₀]
    [CommRing R] [IsDedekindDomain R]
    (ι₀ : R₀ →+* R) (hι_inj : Function.Injective ι₀)
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) (h3ne : (3 : R) ≠ 0)
    (hP₀_three : pval (Ideal.comap ι₀ P) (3 : R₀) = 1)
    {x : R₀} (hx : x ≠ 0) :
    pval P (ι₀ x) = pval (Ideal.comap ι₀ P) x * pval P (3 : R) := by
  set P₀ := Ideal.comap ι₀ P
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime ι₀ P
  have h3ne0 : (3 : R₀) ≠ 0 := fun h0 => h3ne (by rw [← map_ofNat ι₀ 3, h0, map_zero])
  have hP₀ne : P₀ ≠ 0 := by
    intro h0
    have : pval P₀ (3 : R₀) = 0 := by
      -- impossible if hP₀_three = 1; prove P₀ ≠ 0 via 1 ≤ pval
      unfold pval at hP₀_three
      have h0mem : (0 : Ideal R₀) ∉ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(3 : R₀)}) := by
        intro hm
        exact UniqueFactorizationMonoid.zero_notMem_normalizedFactors _ hm
      rw [h0] at hP₀_three
      rw [Multiset.count_eq_zero.mpr h0mem] at hP₀_three
      omega
    omega
  set a := pval P₀ x
  have hP₀_irred : Irreducible P₀ := (Ideal.prime_of_isPrime hP₀ne hP₀).irreducible
  -- Factor Ideal.span {3} = P₀ * J with J ⊈ P₀
  have h3_mem_P₀ : (3 : R₀) ∈ P₀ := by
    have := (pval_ge_iff hP₀ hP₀ne h3ne0 1).mp (by omega)
    rwa [pow_one] at this
  have h3_dvd : P₀ ∣ Ideal.span {(3 : R₀)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact h3_mem_P₀
  obtain ⟨J, hJ⟩ := h3_dvd
  have hJ_not_le : ¬ J ≤ P₀ := by
    intro hle
    have h2 : Ideal.span {(3 : R₀)} ≤ P₀ ^ 2 := by
      rw [hJ, pow_two]; exact Ideal.mul_mono_right hle
    have := (pval_ge_iff hP₀ hP₀ne h3ne0 2).mpr ((Ideal.span_singleton_le_iff_mem (P₀ ^ 2)).mp h2)
    omega
  obtain ⟨t, htJ, ht_not⟩ := SetLike.not_le_iff_exists.mp hJ_not_le
  -- t^a * x ∈ J^a * P₀^a = (P₀ * J)^a = Ideal.span {3^a}
  have htax_mem : t ^ a * x ∈ Ideal.span {(3 : R₀) ^ a} := by
    have hta : t ^ a ∈ J ^ a := Ideal.pow_mem_pow htJ a
    have hxa : x ∈ P₀ ^ a := (pval_ge_iff hP₀ hP₀ne hx a).mp le_rfl
    have hmul : t ^ a * x ∈ J ^ a * P₀ ^ a := Ideal.mul_mem_mul hta hxa
    have heq : J ^ a * P₀ ^ a = Ideal.span {(3 : R₀) ^ a} := by
      rw [mul_comm, ← mul_pow, ← hJ, Ideal.span_singleton_pow]
    rwa [heq] at hmul
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp htax_mem
  have ht_ne : t ≠ 0 := fun h0 => ht_not (h0 ▸ P₀.zero_mem)
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact mul_ne_zero (pow_ne_zero a ht_ne) hx hq
  -- Compute pval P₀ q = 0, so q ∉ P₀
  have hq_val : pval P₀ q = 0 := by
    have h1 := congrArg (pval P₀) hq
    rw [pval_mul (pow_ne_zero a ht_ne) hx, pval_pow ht_ne a,
      pval_eq_zero_of_not_mem hP₀ hP₀ne ht_not, mul_zero, zero_add,
      pval_mul (pow_ne_zero a h3ne0) hq_ne, pval_pow h3ne0 a, hP₀_three, mul_one] at h1
    omega
  have hq_not : q ∉ P₀ := fun h => by
    have := pval_pos_of_mem hP₀ hP₀ne hq_ne h
    omega
  -- Apply ι₀ to t^a * x = 3^a * q and take pval P
  have hmap := congrArg ι₀ hq
  simp only [map_mul, map_pow, map_ofNat] at hmap
  have hιt_not : ι₀ t ∉ P := ht_not
  have hιq_not : ι₀ q ∉ P := hq_not
  have hιt_ne : ι₀ t ≠ 0 := fun h0 => hιt_not (h0 ▸ P.zero_mem)
  have hιq_ne : ι₀ q ≠ 0 := fun h0 => hιq_not (h0 ▸ P.zero_mem)
  have hιx_ne : ι₀ x ≠ 0 := fun h0 => hx (hι_inj (by rw [h0, map_zero]))
  have hval := congrArg (pval P) hmap
  rw [pval_mul (pow_ne_zero a hιt_ne) hιx_ne, pval_pow hιt_ne a,
    pval_eq_zero_of_not_mem hP hPne hιt_not, mul_zero, zero_add,
    pval_mul (pow_ne_zero a h3ne) hιq_ne, pval_pow h3ne a,
    pval_eq_zero_of_not_mem hP hPne hιq_not, add_zero] at hval
  exact hval

private lemma eq_one_of_pow_eq_one_of_coprime {G : Type*} [Monoid G] {x : G} {a M : ℕ}
    (ha : x ^ a = 1) (hM : x ^ M = 1) (hcop : Nat.Coprime a M) : x = 1 := by
  have h1 : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one ha
  have h2 : orderOf x ∣ M := orderOf_dvd_of_pow_eq_one hM
  have h3 : orderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

private lemma root_bound_three_r_pos {N M k r : ℕ} [NeZero M]
    (hM_pos : 0 < M) (h3M : ¬ 3 ∣ M) (hN_split : N = 3 ^ r * M * 3 ^ (k - r))
    (hr_ge1 : 1 ≤ r) (hr_le : r ≤ k)
    {K : Type*} [Field K] [NumberField K]
    (ι₀ : 𝓞 (CyclotomicField M ℚ) →+* 𝓞 K) (hι₀_inj : Function.Injective ι₀)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hPne : P ≠ 0) (h3memP : (3 : 𝓞 K) ∈ P)
    (hP₀_three : pval (Ideal.comap ι₀ P) (3 : 𝓞 (CyclotomicField M ℚ)) = 1)
    {η : 𝓞 (CyclotomicField M ℚ)} (hηM : η ^ M = 1) (hη1 : η ≠ 1)
    {ξ : 𝓞 K} (hr_pow : ξ ^ (3 ^ r) = 1) (hζ₃_ne1 : ξ ^ (3 ^ (r - 1)) ≠ 1)
    (hnotP : (ι₀ η * ξ + 1) ^ N - 1 ∈ P) :
    ((ι₀ η * ξ + 1) ^ N - 1) ≠ 0 ∧
      pval P ((ι₀ η * ξ + 1) ^ N - 1) ≤ (k + 1) * pval P (3 : 𝓞 K) := by
  let K₀ := CyclotomicField M ℚ
  set P₀ := Ideal.comap ι₀ P
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime ι₀ P
  have h3ne : (3 : 𝓞 K) ≠ 0 := by norm_num
  have h3memP₀ : (3 : 𝓞 K₀) ∈ P₀ := by show ι₀ 3 ∈ P; rw [map_ofNat]; exact h3memP
  set e := pval P (3 : 𝓞 K)
  have he_pos : 1 ≤ e := pval_pos_of_mem hP hPne h3ne h3memP
  have hpow_notP : ∀ (u : 𝓞 K) (s : ℕ), u - 1 ∉ P → u ^ (3 ^ s) - 1 ∉ P := by
    intro u s hu
    induction s with
    | zero => simpa using hu
    | succ s ih =>
      intro hmem
      have hcube : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) ∈ P := by
        have : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) =
            3 * (-u ^ (3 ^ s) * (u ^ (3 ^ s) - 1)) := by ring
        rw [this]; exact Ideal.mul_mem_right _ _ h3memP
      rw [pow_succ, pow_mul] at hmem
      have hpow3 : (u ^ (3 ^ s) - 1) ^ 3 ∈ P := by
        have : (u ^ (3 ^ s) - 1) ^ 3 =
            ((u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1)) + ((u ^ (3 ^ s)) ^ 3 - 1) := by ring
        rw [this]; exact Ideal.add_mem _ hcube hmem
      exact ih (hP.mem_of_pow_mem 3 hpow3)
  set ζ₃ : 𝓞 K := ξ ^ (3 ^ (r - 1))
  have hζ₃_cube : ζ₃ ^ 3 = 1 := by
    dsimp [ζ₃]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_ge1, hr_pow]
  have hζ₃_cyc : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
    have hfac : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = 0 := by
      have : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = ζ₃ ^ 3 - 1 := by ring
      rw [this, hζ₃_cube, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ₃_ne1)
  have hζ₃_val : 2 * pval P (ζ₃ - 1) = e := by
    have hsq : (ζ₃ - 1) ^ 2 = -(3 : 𝓞 K) * ζ₃ := by linear_combination hζ₃_cyc
    have hζ₃_notP : ζ₃ ∉ P := fun h => by
      have h1 : (1 : 𝓞 K) ∈ P := by rw [← hζ₃_cube]; exact Ideal.pow_mem_of_mem _ h 3 (by omega)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    have hζ₃_ne0 : ζ₃ ≠ 0 := fun h0 => hζ₃_notP (h0 ▸ P.zero_mem)
    have h1 := congrArg (pval P) hsq
    rw [pval_pow (sub_ne_zero.mpr hζ₃_ne1) 2, pval_mul (neg_ne_zero.mpr h3ne) hζ₃_ne0,
      pval_neg, pval_eq_zero_of_not_mem hP hPne hζ₃_notP, add_zero] at h1
    exact h1
  set α : 𝓞 K₀ := η ^ (3 ^ (r - 1))
  have hαM : α ^ M = 1 := by
    dsimp [α]; rw [← pow_mul, mul_comm, pow_mul, hηM, one_pow]
  have hα_ne1 : α ≠ 1 := fun h1 =>
    hη1 (eq_one_of_pow_eq_one_of_coprime h1 hηM
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3M).pow_left (r - 1)))
  obtain ⟨g₀, hg₀⟩ := one_add_pow_three_pow_mod_nine (ι₀ η * ξ) r hr_ge1
  have hpow_r1 : (ι₀ η * ξ) ^ (3 ^ (r - 1)) = ι₀ α * ζ₃ := by
    rw [mul_pow, ← map_pow]
  have hpow_2r1 : (ι₀ η * ξ) ^ (2 * 3 ^ (r - 1)) = ι₀ (α ^ 2) * ζ₃ ^ 2 := by
    rw [mul_comm 2, pow_mul, hpow_r1, mul_pow, ← map_pow]
  have hpow_r : (ι₀ η * ξ) ^ (3 ^ r) = ι₀ (α ^ 3) := by
    rw [mul_pow, hr_pow, mul_one, ← map_pow]
    congr 1
    change η ^ (3 ^ r) = (η ^ (3 ^ (r - 1))) ^ 3
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_ge1]
  rw [hpow_r1, hpow_2r1, hpow_r] at hg₀
  set u : 𝓞 K := (ι₀ η * ξ + 1) ^ (3 ^ r * M)
  have hu_memP : u - 1 ∈ P := by
    by_contra hnot
    have hnotN := hpow_notP u (k - r) hnot
    have heqN : u ^ (3 ^ (k - r)) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
      dsimp [u]; rw [← pow_mul, ← hN_split]
    exact hnotN (heqN ▸ hnotP)
  set A₀ : 𝓞 K₀ := 1 + α ^ 3
  set S_term : 𝓞 K := ι₀ α * ζ₃ + ι₀ (α ^ 2) * ζ₃ ^ 2
  have hstep1 : (ι₀ η * ξ + 1) ^ (3 ^ r) = ι₀ A₀ + 3 * (S_term + 3 * g₀) := by
    rw [add_comm (ι₀ η * ξ) 1, hg₀]
    dsimp [A₀, S_term]; simp only [map_add, map_one]; ring
  have hu_mod9 : ∃ q₉ : 𝓞 K,
      u - 1 = (ι₀ (A₀ ^ M - 1) + 3 * ι₀ ((M : 𝓞 K₀) * A₀ ^ (M - 1)) * S_term) + 9 * q₉ := by
    have hbin : ∃ q' : 𝓞 K,
        (ι₀ A₀ + 3 * (S_term + 3 * g₀)) ^ M =
          (ι₀ A₀) ^ M + 3 * (M : 𝓞 K) * (ι₀ A₀) ^ (M - 1) * (S_term + 3 * g₀) + 9 * q' := by
      rw [add_comm, add_pow]
      have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have h1mem : (1 : ℕ) ∈ (Finset.range (M + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
      have hrest : ((Finset.range (M + 1)).erase 0).erase 1 =
          (Finset.range (M + 1)).filter (2 ≤ ·) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      rw [hrest]
      refine ⟨∑ i ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
        3 ^ (i - 2) * (S_term + 3 * g₀) ^ i * (ι₀ A₀) ^ (M - i) * (M.choose i : 𝓞 K), ?_⟩
      rw [Finset.mul_sum]
      have ht0 : (3 * (S_term + 3 * g₀)) ^ 0 * (ι₀ A₀) ^ (M - 0) * (M.choose 0 : 𝓞 K) =
          (ι₀ A₀) ^ M := by simp
      have ht1 : (3 * (S_term + 3 * g₀)) ^ 1 * (ι₀ A₀) ^ (M - 1) * (M.choose 1 : 𝓞 K) =
          3 * (M : 𝓞 K) * (ι₀ A₀) ^ (M - 1) * (S_term + 3 * g₀) := by
        simp [Nat.choose_one_right]; ring
      rw [ht0, ht1, ← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
      have h3i : (3 : 𝓞 K) ^ i = 9 * 3 ^ (i - 2) := by
        have : i = (i - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [mul_pow, h3i]; ring
    obtain ⟨q', hq'⟩ := hbin
    refine ⟨(M : 𝓞 K) * (ι₀ A₀) ^ (M - 1) * g₀ + q', ?_⟩
    have hu_eq : u = (ι₀ A₀ + 3 * (S_term + 3 * g₀)) ^ M := by
      dsimp [u]; rw [pow_mul, hstep1]
    rw [hu_eq, hq']
    simp only [map_sub, map_pow, map_one, map_mul, map_natCast]
    ring
  obtain ⟨q₉, hq₉⟩ := hu_mod9
  have hS_rewrite : S_term = ι₀ (α - 2 * α ^ 2) + ι₀ (α - α ^ 2) * (ζ₃ - 1) := by
    dsimp [S_term]
    simp only [map_sub, map_mul, map_ofNat, map_pow]
    have hζ₂ : ζ₃ ^ 2 = -1 - ζ₃ := by linear_combination hζ₃_cyc
    rw [hζ₂]; ring
  set w₀ : 𝓞 K₀ := (M : 𝓞 K₀) * A₀ ^ (M - 1)
  set B₀ : 𝓞 K₀ := (A₀ ^ M - 1) + 3 * w₀ * (α - 2 * α ^ 2)
  set B₁ : 𝓞 K₀ := 3 * w₀ * (α - α ^ 2)
  have hu_decomp : u - 1 = (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) + 9 * q₉ := by
    rw [hq₉, hS_rewrite]
    dsimp [B₀, B₁, w₀]
    simp only [map_add, map_mul, map_ofNat]
    ring
  have hA₀M_mem : A₀ ^ M - 1 ∈ P₀ := by
    have h1 : ι₀ (A₀ ^ M - 1) ∈ P := by
      have heq : ι₀ (A₀ ^ M - 1) = (u - 1) - 3 * (ι₀ w₀ * S_term + 3 * q₉) := by
        rw [hq₉]; dsimp [w₀]; ring
      rw [heq]
      exact Ideal.sub_mem _ hu_memP (Ideal.mul_mem_right _ _ h3memP)
    exact h1
  have hA₀_not : A₀ ∉ P₀ := fun h => by
    have hp : A₀ ^ M ∈ P₀ := Ideal.pow_mem_of_mem _ h M hM_pos
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have : (1 : 𝓞 K₀) = A₀ ^ M - (A₀ ^ M - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ hp hA₀M_mem
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hM_not : (M : 𝓞 K₀) ∉ P₀ := fun hMm => by
    have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
    obtain ⟨a₁, b₁, hab₁⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab₁
      push_cast at hcast; rw [← hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP₀) (Ideal.mul_mem_left _ _ hMm)
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hα_not : α ∉ P₀ := fun h => by
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by rw [← hαM]; exact Ideal.pow_mem_of_mem _ h M hM_pos
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have h1mα_not : 1 - α ∉ P₀ := fun h => by
    have hsum0 : ∑ i ∈ Finset.range M, α ^ i = 0 := by
      have hmul : (α - 1) * ∑ i ∈ Finset.range M, α ^ i = 0 := by
        rw [mul_comm, geom_sum_mul, hαM, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα_ne1)
    have hMm : (M : 𝓞 K₀) ∈ P₀ := by
      have hdiff : (M : 𝓞 K₀) - ∑ i ∈ Finset.range M, α ^ i ∈ P₀ := by
        have h1 : (M : 𝓞 K₀) = ∑ _i ∈ Finset.range M, (1 : 𝓞 K₀) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem P₀ fun i _ => ?_
        have hfac : (1 : 𝓞 K₀) - α ^ i = (1 - α) * ∑ m ∈ Finset.range i, α ^ m := by
          rw [mul_comm, show 1 - α = -(α - 1) by ring, mul_neg, geom_sum_mul]; ring
        rw [hfac]; exact Ideal.mul_mem_right _ _ h
      rwa [hsum0, sub_zero] at hdiff
    exact hM_not hMm
  have hw₀_not : w₀ ∉ P₀ := fun h => by
    rcases hP₀.mem_or_mem h with h1 | h2
    · exact hM_not h1
    · exact hA₀_not (hP₀.mem_of_pow_mem _ h2)
  have hα_diff_not : w₀ * (α - α ^ 2) ∉ P₀ := fun h => by
    have hfac : w₀ * (α - α ^ 2) = w₀ * (α * (1 - α)) := by ring
    rw [hfac] at h
    rcases hP₀.mem_or_mem h with h1 | h2
    · exact hw₀_not h1
    · rcases hP₀.mem_or_mem h2 with h3' | h4'
      · exact hα_not h3'
      · exact h1mα_not h4'
  have hB₁_ne : ι₀ B₁ * (ζ₃ - 1) ≠ 0 := by
    have h1 : ι₀ (w₀ * (α - α ^ 2)) ≠ 0 := fun h0 =>
      hα_diff_not (by show ι₀ (w₀ * (α - α ^ 2)) ∈ P; rw [h0]; exact P.zero_mem)
    have hB₁_eq : ι₀ B₁ = 3 * ι₀ (w₀ * (α - α ^ 2)) := by
      dsimp [B₁]; simp only [map_mul, map_ofNat]; ring
    rw [hB₁_eq]
    exact mul_ne_zero (mul_ne_zero h3ne h1) (sub_ne_zero.mpr hζ₃_ne1)
  have hB₁_val : pval P (ι₀ B₁ * (ζ₃ - 1)) = e + pval P (ζ₃ - 1) := by
    have hB₁_eq : ι₀ B₁ = 3 * ι₀ (w₀ * (α - α ^ 2)) := by
      dsimp [B₁]; simp only [map_mul, map_ofNat]; ring
    have h1_not : ι₀ (w₀ * (α - α ^ 2)) ∉ P := hα_diff_not
    have h1_ne : ι₀ (w₀ * (α - α ^ 2)) ≠ 0 := fun h0 => h1_not (h0 ▸ P.zero_mem)
    rw [hB₁_eq, pval_mul (mul_ne_zero h3ne h1_ne) (sub_ne_zero.mpr hζ₃_ne1),
      pval_mul h3ne h1_ne, pval_eq_zero_of_not_mem hP hPne h1_not, add_zero]
  have hmain_bound : (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) ≠ 0 ∧
      e ≤ pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) ∧
      pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) ≤ e + pval P (ζ₃ - 1) := by
    by_cases hB₀0 : B₀ = 0
    · rw [hB₀0, map_zero, zero_add]
      refine ⟨hB₁_ne, by omega, by omega⟩
    · have hB₀_memP₀ : B₀ ∈ P₀ := Ideal.add_mem _ hA₀M_mem
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h3memP₀))
      have hP₀ne : P₀ ≠ 0 := fun h0 => by
        have : (3 : 𝓞 K₀) ≠ 0 := by norm_num
        exact this (by simpa [h0] using h3memP₀)
      have hB₀_val0 : 1 ≤ pval P₀ B₀ := pval_pos_of_mem hP₀ hP₀ne hB₀0 hB₀_memP₀
      have hB₀_valP : pval P (ι₀ B₀) = pval P₀ B₀ * e :=
        pval_map_eq_mul ι₀ hι₀_inj hP hPne h3ne hP₀_three hB₀0
      have hιB₀_ne : ι₀ B₀ ≠ 0 := fun h0 => hB₀0 (hι₀_inj (by rw [h0, map_zero]))
      have hval_ne : pval P (ι₀ B₀) ≠ pval P (ι₀ B₁ * (ζ₃ - 1)) := by
        intro heq
        have h2eq : 2 * pval P (ι₀ B₀) = 2 * pval P (ι₀ B₁ * (ζ₃ - 1)) := by omega
        rw [hB₀_valP, hB₁_val] at h2eq
        have h3e : 2 * (e + pval P (ζ₃ - 1)) = 3 * e := by omega
        rw [h3e] at h2eq
        have hdiv : (2 * pval P₀ B₀) * e = 3 * e := by linarith
        have h23 : 2 * pval P₀ B₀ = 3 := Nat.eq_of_mul_eq_mul_right (by omega) hdiv
        omega
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hres := pval_add_eq_of_lt hP hPne hιB₀_ne hB₁_ne hlt
        refine ⟨hres.1, ?_, by omega⟩
        rw [hres.2, hB₀_valP]
        exact Nat.le_mul_of_pos_left e hB₀_val0
      · have hres := pval_add_eq_of_lt hP hPne hB₁_ne hιB₀_ne hgt
        rw [add_comm] at hres
        refine ⟨hres.1, by omega, by omega⟩
  have h9_mem : 9 * q₉ ∈ P ^ (pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) + 1) := by
    have h9_in_2e : (9 : 𝓞 K) ∈ P ^ (2 * e) := by
      have h9eq : (9 : 𝓞 K) = 3 ^ 2 := by norm_num
      have h9ne : (9 : 𝓞 K) ≠ 0 := by norm_num
      rw [← pval_ge_iff hP hPne h9ne (2 * e), h9eq, pval_pow h3ne 2]
    have hlt2e : pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) + 1 ≤ 2 * e := by omega
    exact Ideal.mul_mem_right q₉ _ (Ideal.pow_le_pow_right hlt2e h9_in_2e)
  have hu_res := pval_add_eq_left_of_mem_pow hP hPne hmain_bound.1 h9_mem
  rw [← hu_decomp] at hu_res
  have hlte := pval_pow_three_pow_sub_one hP hPne h3ne h3memP hu_res.1 (by omega) (k - r)
  have heqN : u ^ (3 ^ (k - r)) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
    dsimp [u]; rw [← pow_mul, ← hN_split]
  rw [heqN] at hlte
  refine ⟨hlte.1, ?_⟩
  rw [hlte.2, hu_res.2]
  have hkr : k - r + 1 ≤ k := by omega
  have hle1 : (k - r + 1) * e ≤ k * e := Nat.mul_le_mul_right e hkr
  have hle2 : pval P (ζ₃ - 1) ≤ e := by omega
  nlinarith

private lemma eta_add_one_pow_M_ne_one {M : ℕ} (hM_pos : 0 < M) (h3M : ¬ 3 ∣ M)
    {K₀ : Type*} [Field K₀] [NumberField K₀]
    {η : 𝓞 K₀} (hηM : η ^ M = 1) (hη1 : η ≠ 1) : (η + 1) ^ M - 1 ≠ 0 := by
  intro h0
  have h1 : (η + 1) ^ M = 1 := sub_eq_zero.mp h0
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K₀ →+* ℂ))
  have h1c : (φ (η : K₀)) ^ M = 1 := by
    rw [← map_pow]
    have hηK : algebraMap (𝓞 K₀) K₀ η ^ M = 1 := by
      rw [← map_pow, hηM, map_one]
    exact (congrArg φ hηK).trans (map_one φ)
  have h2c : (φ (η : K₀) + 1) ^ M = 1 := by
    have h1K : ((η : K₀) + 1) ^ M = 1 := by
      have := congrArg (algebraMap (𝓞 K₀) K₀) h1
      simpa using this
    rw [← map_one φ, ← map_add, ← map_pow, h1K, map_one]
  have n1 := Complex.norm_eq_one_of_pow_eq_one h1c hM_pos.ne'
  have n2 := Complex.norm_eq_one_of_pow_eq_one h2c hM_pos.ne'
  have s1 : Complex.normSq (φ (η : K₀)) = 1 := by rw [← Complex.sq_norm, n1]; norm_num
  have s2 : Complex.normSq (φ (η : K₀) + 1) = 1 := by rw [← Complex.sq_norm, n2]; norm_num
  rw [Complex.normSq_apply] at s1 s2
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] at s2
  set a : ℝ := (φ (η : K₀)).re
  set b : ℝ := (φ (η : K₀)).im
  have ha : a = -1 / 2 := by linarith
  have hb2 : b * b = 3 / 4 := by
    have : a * a = 1 / 4 := by rw [ha]; norm_num
    linarith
  have hsq : φ (η : K₀) ^ 2 + φ (η : K₀) + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      change a * a - b * b + a + 1 = 0
      rw [ha, hb2]; norm_num
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, add_zero]
      change a * b + b * a + b = 0
      rw [ha]; ring
  have h3c : (φ (η : K₀)) ^ 3 = 1 := by
    have : (φ (η : K₀)) ^ 3 - 1 = (φ (η : K₀) - 1) * (φ (η : K₀) ^ 2 + φ (η : K₀) + 1) := by ring
    rw [hsq, mul_zero] at this
    exact sub_eq_zero.mp this
  have hη3 : η ^ 3 = 1 := by
    apply ok_ext
    apply φ.injective
    rw [map_pow, map_one, map_pow, map_one]
    exact h3c
  exact hη1 (eq_one_of_pow_eq_one_of_coprime hη3 hηM
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3M))

private lemma case_p_eq_three {N : ℕ} (hN : 0 < N) (h3 : 3 ∣ N) :
    (Nat.card (RingAt N)).factorization 3 ≤ (N.factorization 3 + 2) * N := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  set k := N.factorization 3
  have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hN.ne' h3
  set M := N / 3 ^ k
  have hN_eq : N = 3 ^ k * M := (Nat.mul_div_cancel' (Nat.ordProj_dvd N 3)).symm
  have h3M : ¬ 3 ∣ M := by
    intro hd
    have hdv : 3 ^ (k + 1) ∣ N := by
      rw [hN_eq, pow_succ]; exact mul_dvd_mul_left (3 ^ k) hd
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hN.ne').mp hdv
    omega
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, mul_zero] at hN_eq; exact hN.ne' hN_eq
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  -- Define Q(X) = ∑_{j < M} (X^(3^k))^j and F(X) = Q(X) * ((X - 1)^N - 1) + (X^(3^k) - 1) * ((X + 1)^N - 1)
  let Q : ℤ[X] := ∑ j ∈ Finset.range M, (X ^ (3 ^ k) : ℤ[X]) ^ j
  let F : ℤ[X] := Q * ((X - 1) ^ N - 1) + (X ^ (3 ^ k) - 1) * ((X + 1) ^ N - 1)
  have hF_mem : F ∈ powerRelations N := by
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.mul_mem_left _ Q
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · exact Ideal.mul_mem_left _ (X ^ (3 ^ k) - 1)
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  -- Work in K = CyclotomicField N ℚ and K₀ = CyclotomicField M ℚ
  haveI : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM_pos.ne'⟩
  haveI : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  haveI : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let K := CyclotomicField N ℚ
  let K₀ := CyclotomicField M ℚ
  let hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta N ℚ K) N :=
    IsCyclotomicExtension.zeta_spec N ℚ K
  let ζ : 𝓞 K := ⟨IsCyclotomicExtension.zeta N ℚ K,
    isIntegral_of_pow_one hN.ne' hζ.pow_eq_one⟩
  -- Embed K₀ →ₐ[ℚ] K via ζ^(3^k)
  let hζ₀ : IsPrimitiveRoot (IsCyclotomicExtension.zeta M ℚ K₀) M :=
    IsCyclotomicExtension.zeta_spec M ℚ K₀
  let z₀ : 𝓞 K₀ := ⟨IsCyclotomicExtension.zeta M ℚ K₀,
    isIntegral_of_pow_one hM_pos.ne' hζ₀.pow_eq_one⟩
  have hζM_prim : IsPrimitiveRoot ((ζ : K) ^ (3 ^ k)) M := hζ.pow hN hN_eq
  have hζN : ζ ^ N = 1 := ok_ext (by rw [map_pow, map_one]; exact hζ.pow_eq_one)
  have hz₀M : z₀ ^ M = 1 := ok_ext (by rw [map_pow, map_one]; exact hζ₀.pow_eq_one)
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  have hpb₀_gen : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
  have hmin₀_eval : Polynomial.aeval ((ζ : K) ^ (3 ^ k)) (minpoly ℚ pb₀.gen) = 0 := by
    have hcyc : minpoly ℚ pb₀.gen = Polynomial.cyclotomic M ℚ := by
      rw [hpb₀_gen]
      refine (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hM_pos) ?_
        (Polynomial.cyclotomic.monic M ℚ)).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ₀.isRoot_cyclotomic hM_pos
    rw [hcyc, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζM_prim.isRoot_cyclotomic hM_pos
  let ιK : K₀ →ₐ[ℚ] K := pb₀.lift ((ζ : K) ^ (3 ^ k)) hmin₀_eval
  have hιK_z₀ : ιK (z₀ : K₀) = (ζ : K) ^ (3 ^ k) := by
    rw [← hpb₀_gen]; exact pb₀.lift_gen _ _
  let ι₀ : 𝓞 K₀ →+* 𝓞 K :=
    { toFun := fun x => ⟨ιK (x : K₀), x.2.map ιK⟩
      map_one' := Subtype.ext (map_one ιK)
      map_mul' := fun x y => Subtype.ext (map_mul ιK _ _)
      map_zero' := Subtype.ext (map_zero ιK)
      map_add' := fun x y => Subtype.ext (map_add ιK _ _) }
  have hι₀_inj : Function.Injective ι₀ := fun x y h =>
    Subtype.ext (ιK.injective (congrArg Subtype.val h))
  have hι₀_z₀ : ι₀ z₀ = ζ ^ (3 ^ k) := Subtype.ext hιK_z₀
  -- Pick a maximal ideal P of 𝓞 K containing 3
  have h3_ne_top : Ideal.span {(3 : 𝓞 K)} ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 K) ∈ Ideal.span {(3 : 𝓞 K)} := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h1
    have h1K : (3 : K) * (u : K) = 1 := by
      have h := congrArg (algebraMap (𝓞 K) K) hu.symm
      rw [map_mul, map_ofNat, map_one] at h
      exact h
    have hn := congrArg (Algebra.norm ℚ) h1K
    rw [map_mul, map_one] at hn
    have h3n : Algebra.norm ℚ (3 : K) = (3 : ℚ) ^ Module.finrank ℚ K := by
      simpa using Algebra.norm_algebraMap (R := ℚ) (S := K) (3 : ℚ)
    rw [h3n] at hn
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ u.2)
    have hZ : (3 : ℤ) ^ Module.finrank ℚ K * q = 1 := by
      have h1 : algebraMap ℤ ℚ ((3 : ℤ) ^ Module.finrank ℚ K * q) = 1 := by
        rw [map_mul, map_pow, map_ofNat, hq]
        exact hn
      exact Int.cast_injective (α := ℚ) (h1.trans (Int.cast_one (R := ℚ)).symm)
    have hfin_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have h3dvd : (3 : ℤ) ∣ 1 := by
      have h3p : (3 : ℤ) ∣ (3 : ℤ) ^ Module.finrank ℚ K := dvd_pow_self 3 hfin_pos.ne'
      exact h3p.trans ⟨q, hZ.symm⟩
    norm_num at h3dvd
  obtain ⟨P, hPmax, h3leP⟩ := Ideal.exists_le_maximal (Ideal.span {(3 : 𝓞 K)}) h3_ne_top
  have hP : P.IsPrime := hPmax.isPrime
  have h3memP : (3 : 𝓞 K) ∈ P := h3leP (Ideal.subset_span rfl)
  have h3ne : (3 : 𝓞 K) ≠ 0 := by norm_num
  have hPne : P ≠ 0 := fun h0 => h3ne (by simpa [h0] using h3memP)
  set e := pval P (3 : 𝓞 K)
  have he_pos : 1 ≤ e := pval_pos_of_mem hP hPne h3ne h3memP
  set P₀ := Ideal.comap ι₀ P
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime ι₀ P
  have h3memP₀ : (3 : 𝓞 K₀) ∈ P₀ := by show ι₀ 3 ∈ P; rw [map_ofNat]; exact h3memP
  have hP₀_three : pval P₀ (3 : 𝓞 K₀) = 1 := cyclotomic_pval_three_eq_one hM_pos h3M hP₀ h3memP₀
  -- Key rootwise bound: for every j : Fin N, aeval (ζ^j) F ≠ 0 and pval P (aeval (ζ^j) F) ≤ (k + 1) * e
  have hroot_bound : ∀ j : Fin N,
      Polynomial.aeval (ζ ^ j.val) F ≠ 0 ∧ pval P (Polynomial.aeval (ζ ^ j.val) F) ≤ (k + 1) * e := by
    intro j
    -- Split ζ^j = ι₀(η) * ξ with η : 𝓞 K₀ (η^M = 1) and ξ : 𝓞 K (ξ^(3^k) = 1)
    have hcop_kM : Nat.Coprime (3 ^ k) M :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3M).pow_left k
    -- Find a, b : ℕ with a * M ≡ j [MOD 3^k] and b * 3^k ≡ j [MOD M] via Bezout on 3^k and M
    have hbez : ∃ a b : ℕ, (a * M + b * 3 ^ k) % N = j.val % N := by
      have h1 : IsCoprime (M : ℤ) (3 ^ k : ℤ) := by
        exact_mod_cast hcop_kM.symm.isCoprime
      obtain ⟨u, v, huv⟩ := h1
      let a := Int.toNat ((u * j.val) % N + N)
      let b := Int.toNat ((v * j.val) % N + N)
      refine ⟨a, b, ?_⟩
      have ha : (a : ℤ) ≡ u * j.val [ZMOD N] := by
        dsimp [a]
        have hpos : 0 ≤ (u * j.val) % N + N := by
          have := Int.emod_nonneg (u * j.val) (by omega : (N : ℤ) ≠ 0)
          omega
        rw [Int.toNat_of_nonneg hpos]
        exact (Int.ModEq.add_right N (Int.mod_modEq _ _)).trans (by simp [Int.ModEq])
      have hb : (b : ℤ) ≡ v * j.val [ZMOD N] := by
        dsimp [b]
        have hpos : 0 ≤ (v * j.val) % N + N := by
          have := Int.emod_nonneg (v * j.val) (by omega : (N : ℤ) ≠ 0)
          omega
        rw [Int.toNat_of_nonneg hpos]
        exact (Int.ModEq.add_right N (Int.mod_modEq _ _)).trans (by simp [Int.ModEq])
      have hsum : ((a * M + b * 3 ^ k : ℕ) : ℤ) ≡ (j.val : ℤ) [ZMOD N] := by
        push_cast
        calc (a : ℤ) * M + (b : ℤ) * 3 ^ k
            ≡ (u * j.val) * M + (v * j.val) * 3 ^ k [ZMOD N] :=
              (ha.mul_right _).add (hb.mul_right _)
          _ = (u * M + v * 3 ^ k) * j.val := by ring
          _ = j.val := by rw [huv, one_mul]
      exact Int.ofNat.inj (by simpa [Int.ModEq] using hsum)
    obtain ⟨a, b, hab⟩ := hbez
    let η : 𝓞 K₀ := z₀ ^ b
    let ξ : 𝓞 K := ζ ^ (a * M)
    have hηM : η ^ M = 1 := by
      dsimp [η]; rw [← pow_mul, mul_comm, pow_mul, hz₀M, one_pow]
    have hξ3k : ξ ^ (3 ^ k) = 1 := by
      dsimp [ξ]
      rw [← pow_mul, show a * M * 3 ^ k = N * a by rw [hN_eq]; ring, pow_mul, hζN, one_pow]
    have hζj_eq : ζ ^ j.val = ι₀ η * ξ := by
      dsimp [η, ξ]
      rw [map_pow, hι₀_z₀, ← pow_mul, ← pow_add]
      have hpow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % N) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hζN, one_pow, one_mul]
      rw [hpow_mod j.val, hpow_mod (3 ^ k * b + a * M)]
      congr 1
      rw [show 3 ^ k * b + a * M = a * M + b * 3 ^ k by ring, hab]
    have hζj_3k : (ζ ^ j.val) ^ (3 ^ k) = ι₀ (η ^ (3 ^ k)) := by
      rw [hζj_eq, mul_pow, hξ3k, mul_one, ← map_pow]
    -- Case 1: η = 1 (so (ζ^j)^(3^k) = 1)
    by_cases hη1 : η = 1
    · have hpow1 : (ζ ^ j.val) ^ (3 ^ k) = 1 := by rw [hζj_3k, hη1, one_pow, map_one]
      have hQ_eval : Polynomial.aeval (ζ ^ j.val) Q = (M : 𝓞 K) := by
        dsimp [Q]
        simp [map_sum, map_pow, hpow1]
      have hF_eval : Polynomial.aeval (ζ ^ j.val) F = (M : 𝓞 K) * ((ξ - 1) ^ N - 1) := by
        dsimp [F]
        simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one,
          hQ_eval, hpow1, sub_self, zero_mul, add_zero]
        rw [hζj_eq, hη1, map_one, one_mul]
      rw [hF_eval]
      -- ξ - 1 ∈ P because (ξ - 1)^(3^k) ≡ ξ^(3^k) - 1 = 0 (mod 3)
      have hξm1_mem : ξ - 1 ∈ P := by
        -- Show (ξ - 1)^3 ∈ P by induction: (a - b)^3 = a^3 - b^3 - 3ab(a-b)
        have hstep : ∀ s : ℕ, (ξ - 1) ^ (3 ^ s) - (ξ ^ (3 ^ s) - 1) ∈ P := by
          intro s
          induction s with
          | zero => simp
          | succ s ih =>
            have hcube : ∀ x y : 𝓞 K, (x - y) ^ 3 - (x ^ 3 - y ^ 3) ∈ P := fun x y => by
              have : (x - y) ^ 3 - (x ^ 3 - y ^ 3) = 3 * (-x * y * (x - y)) := by ring
              rw [this]; exact Ideal.mul_mem_right _ _ h3memP
            have h1 : ((ξ - 1) ^ (3 ^ s)) ^ 3 - (ξ ^ (3 ^ s) - 1) ^ 3 ∈ P := by
              have hfac : ∀ u v : 𝓞 K, u - v ∈ P → u ^ 3 - v ^ 3 ∈ P := fun u v huv => by
                have : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
                rw [this]; exact Ideal.mul_mem_right _ _ huv
              exact hfac _ _ ih
            have h2 := hcube (ξ ^ (3 ^ s)) 1
            simp only [one_pow] at h2
            rw [pow_succ, pow_mul, pow_mul]
            have : ((ξ - 1) ^ 3 ^ s) ^ 3 - ((ξ ^ 3 ^ s) ^ 3 - 1) =
                (((ξ - 1) ^ 3 ^ s) ^ 3 - (ξ ^ 3 ^ s - 1) ^ 3) +
                ((ξ ^ 3 ^ s - 1) ^ 3 - ((ξ ^ 3 ^ s) ^ 3 - 1)) := by ring
            rw [this]
            exact Ideal.add_mem _ h1 h2
        have hk_mem := hstep k
        rw [hξ3k, sub_self, sub_zero] at hk_mem
        exact hP.mem_of_pow_mem (3 ^ k) hk_mem
      have hval_not : (M : 𝓞 K) * ((ξ - 1) ^ N - 1) ∉ P := by
        intro hmem
        rcases hP.mem_or_mem hmem with hMm | hξm
        · have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
          obtain ⟨u, v, huv⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
          have h1 : (1 : 𝓞 K) ∈ P := by
            have hcast := congrArg (Int.cast (R := 𝓞 K)) huv
            push_cast at hcast
            rw [← hcast]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP) (Ideal.mul_mem_left _ _ hMm)
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
        · have hp : (ξ - 1) ^ N ∈ P := Ideal.pow_mem_of_mem _ hξm1_mem N hN
          have h1 : (1 : 𝓞 K) ∈ P := by
            have : (1 : 𝓞 K) = (ξ - 1) ^ N - ((ξ - 1) ^ N - 1) := by ring
            rw [this]; exact Ideal.sub_mem _ hp hξm
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      refine ⟨fun h0 => hval_not (h0 ▸ P.zero_mem), ?_⟩
      rw [pval_eq_zero_of_not_mem hP hPne hval_not]
      exact Nat.zero_le _
    -- Case 2: η ≠ 1 (so (ζ^j)^(3^k) = ι₀(η^(3^k)) ≠ 1, hence Q(ζ^j) = 0!)
    · have hη3k_ne1 : η ^ (3 ^ k) ≠ 1 := fun heq =>
        hη1 (eq_one_of_pow_eq_one_of_coprime heq hηM
          ((Nat.prime_three.coprime_iff_not_dvd.mpr h3M).pow_left k))
      have hQ_zero : Polynomial.aeval (ζ ^ j.val) Q = 0 := by
        have hmul : ((ζ ^ j.val) ^ (3 ^ k) - 1) * Polynomial.aeval (ζ ^ j.val) Q = 0 := by
          have hgeom : ∀ t : 𝓞 K, (t - 1) * ∑ i ∈ Finset.range M, t ^ i = t ^ M - 1 := fun t => by
            simpa [mul_comm] using geom_sum_mul t M
          dsimp [Q]
          rw [map_sum]
          simp only [map_pow, Polynomial.aeval_X]
          rw [hgeom ((ζ ^ j.val) ^ (3 ^ k)), ← pow_mul, ← hN_eq]
          have hpowN : (ζ ^ j.val) ^ N = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
          rw [hpowN, sub_self]
        have hne0 : (ζ ^ j.val) ^ (3 ^ k) - 1 ≠ 0 := by
          rw [hζj_3k, sub_ne_zero]
          intro heq
          exact hη3k_ne1 (hι₀_inj (by simpa using heq))
        exact (mul_eq_zero.mp hmul).resolve_left hne0
      have hF_eval : Polynomial.aeval (ζ ^ j.val) F =
          (ι₀ (η ^ (3 ^ k)) - 1) * ((ι₀ η * ξ + 1) ^ N - 1) := by
        dsimp [F]
        simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one]
        rw [hQ_zero, zero_mul, zero_add, hζj_3k, hζj_eq, map_pow]
      rw [hF_eval]
      -- First factor: ι₀(η^(3^k)) - 1 ∉ P (since η^(3^k) - 1 divides M!)
      have hfac1_not : ι₀ (η ^ (3 ^ k)) - 1 ∉ P := by
        intro hmem
        have hmem0 : η ^ (3 ^ k) - 1 ∈ P₀ := by simpa [P₀] using hmem
        have hsum0 : ∑ i ∈ Finset.range M, (η ^ (3 ^ k)) ^ i = 0 := by
          have hmul : (η ^ (3 ^ k) - 1) * ∑ i ∈ Finset.range M, (η ^ (3 ^ k)) ^ i = 0 := by
            rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm (3 ^ k), pow_mul, hηM, one_pow, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hη3k_ne1)
        have hM_mem : (M : 𝓞 K₀) ∈ P₀ := by
          have hdiff : (M : 𝓞 K₀) - ∑ i ∈ Finset.range M, (η ^ (3 ^ k)) ^ i ∈ P₀ := by
            have h1 : (M : 𝓞 K₀) = ∑ _i ∈ Finset.range M, (1 : 𝓞 K₀) := by simp
            rw [h1, ← Finset.sum_sub_distrib]
            refine Ideal.sum_mem P₀ fun i _ => ?_
            have hfac : (1 : 𝓞 K₀) - (η ^ (3 ^ k)) ^ i =
                -(η ^ (3 ^ k) - 1) * ∑ m ∈ Finset.range i, (η ^ (3 ^ k)) ^ m := by
              rw [neg_mul, mul_comm, geom_sum_mul]; ring
            rw [hfac]
            exact Ideal.mul_mem_right _ _ (P₀.neg_mem hmem0)
          rwa [hsum0, sub_zero] at hdiff
        have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
        obtain ⟨u, v, huv⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
        have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
          have hcast := congrArg (Int.cast (R := 𝓞 K₀)) huv
          push_cast at hcast
          rw [← hcast]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP₀) (Ideal.mul_mem_left _ _ hM_mem)
        exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
      have hfac1_ne : ι₀ (η ^ (3 ^ k)) - 1 ≠ 0 := fun h0 => hfac1_not (h0 ▸ P.zero_mem)
      have hfac1_val : pval P (ι₀ (η ^ (3 ^ k)) - 1) = 0 :=
        pval_eq_zero_of_not_mem hP hPne hfac1_not
      -- Second factor: (ι₀ η * ξ + 1)^N - 1
      -- Pick smallest r ≤ k such that ξ^(3^r) = 1
      have hex_r : ∃ r : ℕ, ξ ^ (3 ^ r) = 1 := ⟨k, hξ3k⟩
      set r := Nat.find hex_r
      have hr_pow : ξ ^ (3 ^ r) = 1 := Nat.find_spec hex_r
      have hr_le : r ≤ k := Nat.find_min' hex_r hξ3k
      -- Factor N = 3^r * M * 3^(k - r)
      have hN_split : N = 3 ^ r * M * 3 ^ (k - r) := by
        rw [hN_eq]
        have : 3 ^ r * 3 ^ (k - r) = 3 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hr_le]
        calc 3 ^ k * M = (3 ^ r * 3 ^ (k - r)) * M := by rw [this]
          _ = 3 ^ r * M * 3 ^ (k - r) := by ring
      -- Bound second factor: either it's not in P (pval = 0) or we use u := (ι₀ η * ξ + 1)^(3^r * M)
      suffices h2 : ((ι₀ η * ξ + 1) ^ N - 1) ≠ 0 ∧
          pval P ((ι₀ η * ξ + 1) ^ N - 1) ≤ (k + 1) * e by
        refine ⟨mul_ne_zero hfac1_ne h2.1, ?_⟩
        rw [pval_mul hfac1_ne h2.1, hfac1_val, zero_add]
        exact h2.2
      by_cases hnotP : (ι₀ η * ξ + 1) ^ N - 1 ∉ P
      · exact ⟨fun h0 => hnotP (h0 ▸ P.zero_mem), by
          rw [pval_eq_zero_of_not_mem hP hPne hnotP]; exact Nat.zero_le _⟩
      push_neg at hnotP
      -- Helper: if u - 1 ∉ P, then u^(3^s) - 1 ∉ P
      have hpow_notP : ∀ (u : 𝓞 K) (s : ℕ), u - 1 ∉ P → u ^ (3 ^ s) - 1 ∉ P := by
        intro u s hu
        induction s with
        | zero => simpa using hu
        | succ s ih =>
          intro hmem
          have hcube : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) ∈ P := by
            have : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) =
                3 * (-u ^ (3 ^ s) * (u ^ (3 ^ s) - 1)) := by ring
            rw [this]; exact Ideal.mul_mem_right _ _ h3memP
          rw [pow_succ, pow_mul] at hmem
          have hpow3 : (u ^ (3 ^ s) - 1) ^ 3 ∈ P := by
            have : (u ^ (3 ^ s) - 1) ^ 3 =
                ((u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1)) + ((u ^ (3 ^ s)) ^ 3 - 1) := by ring
            rw [this]; exact Ideal.add_mem _ hcube hmem
          exact ih (hP.mem_of_pow_mem 3 hpow3)
      -- Split r = 0 vs 1 ≤ r
      by_cases hr0 : r = 0
      · have hξ1 : ξ = 1 := by simpa [hr0] using hr_pow
        set u₀ : 𝓞 K₀ := (η + 1) ^ M
        have hu_memP : ι₀ (u₀ - 1) ∈ P := by
          by_contra hnot
          have hnotN := hpow_notP (ι₀ u₀) k (by simpa [map_sub, map_one] using hnot)
          have heqN : (ι₀ u₀) ^ (3 ^ k) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
            dsimp [u₀]; rw [hξ1, mul_one, ← map_one ι₀, ← map_add, ← map_pow, ← map_pow,
              ← pow_mul, mul_comm M, ← hN_eq]
          exact hnotN (heqN ▸ hnotP)
        have hu₀_memP₀ : u₀ - 1 ∈ P₀ := hu_memP
        have hu₀_ne : u₀ - 1 ≠ 0 := eta_add_one_pow_M_ne_one hM_pos h3M hηM hη1
        have hval0_ge : 1 ≤ pval P₀ (u₀ - 1) := pval_pos_of_mem hP₀ (fun h0 => by
          have : (3 : 𝓞 K₀) ≠ 0 := by norm_num
          exact this (by simpa [h0] using h3memP₀)) hu₀_ne hu₀_memP₀
        have hval0_le : pval P₀ (u₀ - 1) ≤ 1 := cyclotomic_frob_pval_le_one hM_pos h3M hP₀ h3memP₀ hηM
        have hval0_eq : pval P₀ (u₀ - 1) = 1 := by omega
        have hvalP : pval P (ι₀ u₀ - 1) = e := by
          have h1 := pval_map_eq_mul ι₀ hι₀_inj hP hPne h3ne hP₀_three hu₀_ne
          rw [map_sub, map_one] at h1
          rw [h1, show pval (Ideal.comap ι₀ P) (u₀ - 1) = 1 from hval0_eq, one_mul]
        have hιu_ne : ι₀ u₀ - 1 ≠ 0 := fun h0 => hu₀_ne (hι₀_inj (by simpa [map_sub, map_one] using h0))
        have hlte := pval_pow_three_pow_sub_one hP hPne h3ne h3memP hιu_ne (by omega) k
        have heqN : (ι₀ u₀) ^ (3 ^ k) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
          dsimp [u₀]; rw [hξ1, mul_one, ← map_one ι₀, ← map_add, ← map_pow, ← map_pow,
            ← pow_mul, mul_comm M, ← hN_eq]
        rw [heqN, hvalP] at hlte
        refine ⟨hlte.1, ?_⟩
        rw [hlte.2]
        change e + k * e ≤ (k + 1) * e
        linarith
      -- Subcase 1 ≤ r ≤ k: delegate to root_bound_three_r_pos
      · have hr_ge1 : 1 ≤ r := by omega
        have hζ₃_ne1 : ξ ^ (3 ^ (r - 1)) ≠ 1 := fun h1 =>
          Nat.find_min hex_r (by omega : r - 1 < r) h1
        exact root_bound_three_r_pos hM_pos h3M hN_split hr_ge1 hr_le ι₀ hι₀_inj
          hP hPne h3memP hP₀_three hηM hη1 hr_pow hζ₃_ne1 hnotP
  -- Now relate det(lmul F) to ∏ j : Fin N, aeval (ζ^j) F in 𝓞 K!
  set D_det : ℤ := LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F))
  have hdet_eq : (D_det : 𝓞 K) = ∏ j : Fin N, Polynomial.aeval (ζ ^ j.val) F := by
    apply ok_ext
    rw [map_intCast, map_prod]
    have h := det_lmul_eq_prod_eval hN hζ F
    rw [h]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Polynomial.aeval_algebraMap_apply (R := ℤ) (A := 𝓞 K) (B := K), map_pow]
    rfl
  have hdet_ne : D_det ≠ 0 := by
    intro h0
    have hprod0 : (∏ j : Fin N, Polynomial.aeval (ζ ^ j.val) F) = 0 := by
      rw [← hdet_eq, h0, Int.cast_zero]
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact (hroot_bound j).1 hj0
  -- Nat.card (RingAt N) ∣ D_det.natAbs
  have hcard_dvd : Nat.card (RingAt N) ∣ D_det.natAbs :=
    card_ringAt_dvd_natAbs_det hN F hF_mem hdet_ne
  -- Compute pval P (D_det : 𝓞 K) = (D_det.natAbs).factorization 3 * e
  have hD_pval : pval P (D_det : 𝓞 K) = D_det.natAbs.factorization 3 * e := by
    have hDabs_ne : D_det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet_ne
    set v3 := D_det.natAbs.factorization 3
    set m := D_det.natAbs / 3 ^ v3
    have hm_eq : D_det.natAbs = 3 ^ v3 * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 3)).symm
    have h3m : ¬ 3 ∣ m := by
      intro hd
      have hdv : 3 ^ (v3 + 1) ∣ D_det.natAbs := by
        rw [hm_eq, pow_succ]; exact mul_dvd_mul_left (3 ^ v3) hd
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hDabs_ne).mp hdv
      omega
    have hm_not : (m : 𝓞 K) ∉ P := fun hmP => by
      have h3m' : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h3m
      obtain ⟨a, b, hab⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3m'
      have h1 : (1 : 𝓞 K) ∈ P := by
        have hcast := congrArg (Int.cast (R := 𝓞 K)) hab
        push_cast at hcast; rw [← hcast]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP) (Ideal.mul_mem_left _ _ hmP)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    have hm_ne : (m : 𝓞 K) ≠ 0 := fun h0 => hm_not (h0 ▸ P.zero_mem)
    have hD_abs : pval P (D_det : 𝓞 K) = pval P (D_det.natAbs : 𝓞 K) := by
      rcases Int.natAbs_eq D_det with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, pval_neg, Int.cast_natCast]
    rw [hD_abs, hm_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      pval_mul (pow_ne_zero v3 h3ne) hm_ne, pval_pow h3ne v3,
      pval_eq_zero_of_not_mem hP hPne hm_not, add_zero]
  have hsum_bound : D_det.natAbs.factorization 3 * e ≤ (k + 1) * N * e := by
    rw [← hD_pval, hdet_eq, pval_prod Finset.univ _ (fun j _ => (hroot_bound j).1)]
    calc ∑ j : Fin N, pval P (Polynomial.aeval (ζ ^ j.val) F)
        ≤ ∑ _j : Fin N, (k + 1) * e := Finset.sum_le_sum fun j _ => (hroot_bound j).2
      _ = N * ((k + 1) * e) := by simp
      _ = (k + 1) * N * e := by ring
  have hD_le : D_det.natAbs.factorization 3 ≤ (k + 1) * N :=
    Nat.le_of_mul_le_mul_right hsum_bound he_pos
  haveI : Finite (RingAt N) := finite_ringAt hN
  have hcard_le_D : (Nat.card (RingAt N)).factorization 3 ≤ D_det.natAbs.factorization 3 :=
    (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (Int.natAbs_ne_zero.mpr hdet_ne)).mpr hcard_dvd 3
  calc (Nat.card (RingAt N)).factorization 3 ≤ D_det.natAbs.factorization 3 := hcard_le_D
    _ ≤ (k + 1) * N := hD_le
    _ ≤ (k + 2) * N := Nat.mul_le_mul_right N (by omega)

theorem main : OMA.R_arxiv_2607_15741_R1_H2_R1.H1 := by
  intro N hN h6 p hp hp5 hpN
  have hp_cases : p = 2 ∨ p = 3 := by
    have hp2 := hp.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; exact absurd hp (by decide)
  rcases hp_cases with rfl | rfl
  · exact case_p_eq_two hN hpN
  · exact case_p_eq_three hN hpN

end OMA.P_arxiv_2607_15741_R1_H2_R1_H1

theorem result : OMA.R_arxiv_2607_15741_R1_H2_R1.H1 :=
  OMA.P_arxiv_2607_15741_R1_H2_R1_H1.main

end Child0

-- Adapted from proofs/arxiv-2607.15741.R1.H2.R1.H2.lean.
namespace Child1

/-!
# Proof of `arxiv-2607.15741.R1.H2.R1.H2`

For `N > 0` with `6 ∣ N` and any prime `p ≥ 5` dividing `N`, we prove
`(Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N`.

Write `N = p^k * m` with `k ≥ 1`, `p ∤ m`, and let `M = v_p(|RingAt N|) + 3`.
Base-changing `RingAt N / p^M` to the unramified local extension `S = AdjoinRoot h`
over `ZMod (p^M)` with residue field `F = SplittingField (X^m - 1)` of degree `f`,
Frobenius `σ`, and `m` Teichmüller roots of unity `ω` (all powers of a primitive
`m`-th root `ζ`), we split `X^N - 1 = ∏_{ω} (X^{p^k} - C ((ω^b)^{p^k}))` and
factor each `X^{p^k} - 1 = (X - 1) ∏_{r=1}^k Φ_r(X)`:

1. For every `1 ≤ r ≤ k` and every `ω`, expanding `(ω X + 1)^{p^r m} - 1 = p * q_R`
   in `S[X] / (Φ_r)` yields a mod-`p` polynomial whose degree-`(p - 2)` and
   degree-`(p - 3)` coefficients cannot both vanish for `p ≥ 5`. Multiplying by
   a suitable power of `X^{p^{r-1}} - 1` produces `p` times a unit, bounding each
   layer by `p^{f * ((k - r + 1) * (p - 1) * p^{r - 1} + (p - 2) * p^{r - 1})}`,
   whose sum over `r = 1 .. k` is `2 * p^k - 2 - k`.
2. For `r = 0` (`X - 1`), every `ω` with `H(π ω) ≠ 0` satisfies `p^2 ∤ (ω + 1)^m - 1`
   and contributes `≤ k + 1`. At most `p - 1` roots satisfy `H(π ω) = 0`, and for
   each such exception the Vandermonde determinant bound `|det(μ_{ζ^a ± 1 - ζ^b})| ≤ 3^m < p^m`
   on `ℤ[X] / (Φ_m)` bounds its contribution by `k + m`.
3. Summing over all `m` roots gives `m * (2 * p^k - 2 - k) + (m - e) * (k + 1) + e * (k + m)
   ≤ (2 * p^k + p - 2) * m ≤ (k + 2) * N`.
-/

namespace OMA.P_arxiv_2607_15741_R1_H2_R1_H2

open Polynomial OMA.S_arxiv_2607_15741 OMA.R_arxiv_2607_15741_R1

/- ### Part 1: Elementary quotient cardinality and ring-splitting lemmas -/

/-- If `P * Q ∈ I` in a commutative ring `A`, and the two strengthened quotients are finite,
then `A ⧸ I` is finite and its cardinality divides the product of their cardinalities. -/
private lemma card_quotient_dvd_mul {A : Type*} [CommRing A] (I : Ideal A) (P Q : A)
    (hPQ : P * Q ∈ I)
    [Finite (A ⧸ (I ⊔ Ideal.span {P}))] [Finite (A ⧸ (I ⊔ Ideal.span {Q}))] :
    Finite (A ⧸ I) ∧
      Nat.card (A ⧸ I) ∣
        Nat.card (A ⧸ (I ⊔ Ideal.span {P})) * Nat.card (A ⧸ (I ⊔ Ideal.span {Q})) := by
  let R := A ⧸ I
  let mk : A →+* R := Ideal.Quotient.mk I
  let J : Ideal R := Ideal.span {mk P}
  -- First quotient: R ⧸ J ≃+* A ⧸ (I ⊔ span {P})
  have hkerP : ∀ a ∈ I ⊔ Ideal.span {P}, Ideal.Quotient.mk J (mk a) = 0 := by
    intro a ha
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, zero_add]
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let eP_to : A ⧸ (I ⊔ Ideal.span {P}) →+* R ⧸ J :=
    Ideal.Quotient.lift (I ⊔ Ideal.span {P}) ((Ideal.Quotient.mk J).comp mk) hkerP
  have hsurjP : Function.Surjective eP_to := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hfin_quot : Finite (R ⧸ J) := Finite.of_surjective eP_to hsurjP
  have hdvd_quot : Nat.card (R ⧸ J) ∣ Nat.card (A ⧸ (I ⊔ Ideal.span {P})) :=
    AddSubgroup.card_dvd_of_surjective eP_to.toAddMonoidHom hsurjP
  -- Second quotient: A ⧸ (I ⊔ span {Q}) surjects onto J via a ↦ mk (P * a)
  let φ : A →+ J :=
    { toFun := fun a =>
        ⟨mk (P * a), by
          rw [map_mul, mul_comm]
          exact Ideal.mul_mem_left J (mk a) (Ideal.subset_span rfl)⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [mul_add] }
  have hφ_ker : ∀ a ∈ I ⊔ Ideal.span {Q}, φ a = 0 := by
    intro a ha
    ext
    change mk (P * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨x, hx, y, hy, rfl⟩
    rw [mul_add]
    refine Ideal.add_mem I (Ideal.mul_mem_left I P hx) ?_
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    have heq : P * (Q * c) = (P * Q) * c := by ring
    rw [heq]
    exact Ideal.mul_mem_right c I hPQ
  let ψ : A ⧸ (I ⊔ Ideal.span {Q}) →+ J :=
    QuotientAddGroup.lift (I ⊔ Ideal.span {Q}).toAddSubgroup φ hφ_ker
  have hsurjJ : Function.Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    ext
    change mk (P * a) = mk P * mk a
    rw [map_mul]
  have hfin_J : Finite J := Finite.of_surjective ψ hsurjJ
  have hdvd_J : Nat.card J ∣ Nat.card (A ⧸ (I ⊔ Ideal.span {Q})) :=
    AddSubgroup.card_dvd_of_surjective ψ hsurjJ
  have hfin_R : Finite R := by
    have : Finite (R ⧸ J) := hfin_quot
    have : Finite J := hfin_J
    have hsurj_prod : Function.Surjective (fun p : (R ⧸ J) × J => Quotient.out p.1 + p.2.1) := by
      intro r
      have hmem : r - Quotient.out (Ideal.Quotient.mk J r) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact (Quotient.out_eq (Ideal.Quotient.mk J r)).symm
      exact ⟨(Ideal.Quotient.mk J r, ⟨r - Quotient.out (Ideal.Quotient.mk J r), hmem⟩),
        add_sub_cancel _ _⟩
    exact Finite.of_surjective _ hsurj_prod
  refine ⟨hfin_R, ?_⟩
  have hcard : Nat.card J * Nat.card (R ⧸ J) = Nat.card R := by
    have h := AddSubgroup.card_mul_index J.toAddSubgroup
    have hidx : J.toAddSubgroup.index = Nat.card (R ⧸ J) := by
      rw [AddSubgroup.index_eq_card]
      rfl
    simpa [hidx] using h
  rw [← hcard, mul_comm]
  exact mul_dvd_mul hdvd_quot hdvd_J

/-- List version of `card_quotient_dvd_mul`: if `L.prod ∈ I` and each factor quotient is finite,
then `Nat.card (A ⧸ I)` divides the product of the factor quotient cardinalities. -/
private lemma card_quotient_dvd_list_prod {A : Type*} [CommRing A] (I : Ideal A) :
    ∀ (L : List A), L.prod ∈ I →
      (∀ P ∈ L, Finite (A ⧸ (I ⊔ Ideal.span {P}))) →
      Finite (A ⧸ I) ∧
        Nat.card (A ⧸ I) ∣ (L.map (fun P => Nat.card (A ⧸ (I ⊔ Ideal.span {P})))).prod
  | [], hmem, _ => by
    simp only [List.prod_nil] at hmem ⊢
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr hmem
    have : Subsingleton (A ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨Finite.of_subsingleton, by simp⟩
  | P :: rest, hmem, hfin => by
    simp only [List.prod_cons] at hmem
    have hfinP : Finite (A ⧸ (I ⊔ Ideal.span {P})) := hfin P (List.mem_cons_self ..)
    have hrest_mem : rest.prod ∈ I ⊔ Ideal.span {rest.prod} :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hrest_fin : ∀ Q ∈ rest, Finite (A ⧸ ((I ⊔ Ideal.span {rest.prod}) ⊔ Ideal.span {Q})) := by
      intro Q hQ
      have := hfin Q (List.mem_cons_of_mem P hQ)
      have hle : I ⊔ Ideal.span {Q} ≤ (I ⊔ Ideal.span {rest.prod}) ⊔ Ideal.span {Q} :=
        sup_le_sup_right le_sup_left _
      exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    have ⟨hfin_rest, hdvd_rest⟩ :=
      card_quotient_dvd_list_prod (I ⊔ Ideal.span {rest.prod}) rest hrest_mem hrest_fin
    have : Finite (A ⧸ (I ⊔ Ideal.span {rest.prod})) := hfin_rest
    have ⟨hfin_I, hdvd_I⟩ := card_quotient_dvd_mul I P rest.prod hmem
    refine ⟨hfin_I, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    refine hdvd_I.trans (mul_dvd_mul_left _ (hdvd_rest.trans ?_))
    have hlist_dvd : ∀ (K : Ideal A) (M : List A), I ≤ K →
        (M.map (fun Q => Nat.card (A ⧸ (K ⊔ Ideal.span {Q})))).prod ∣
        (M.map (fun Q => Nat.card (A ⧸ (I ⊔ Ideal.span {Q})))).prod := by
      intro K M hIK
      induction M with
      | nil => simp
      | cons x xs ihM =>
        simp only [List.map_cons, List.prod_cons]
        have hx : I ⊔ Ideal.span {x} ≤ K ⊔ Ideal.span {x} := sup_le_sup_right hIK _
        exact mul_dvd_mul
          (AddSubgroup.card_dvd_of_surjective (Ideal.Quotient.factor hx).toAddMonoidHom
            (Ideal.Quotient.factor_surjective hx))
          ihM
    exact hlist_dvd (I ⊔ Ideal.span {rest.prod}) rest le_sup_left

/-- For a monic polynomial `P ∈ S[X]` over a finite commutative ring `S`, `S[X] ⧸ span {P}` is
finite of cardinality `(Nat.card S) ^ P.natDegree`. -/
private lemma card_adjoinRoot_monic {S : Type*} [CommRing S] [Finite S]
    {P : S[X]} (hP : P.Monic) :
    Finite (S[X] ⧸ Ideal.span {P}) ∧
      Nat.card (S[X] ⧸ Ideal.span {P}) = (Nat.card S) ^ P.natDegree := by
  let pb := AdjoinRoot.powerBasis' hP
  have heq : (S[X] ⧸ Ideal.span {P}) ≃ₗ[S] (Fin pb.dim → S) := pb.basis.equivFun
  have : Finite (Fin pb.dim → S) := Pi.finite
  have hfin : Finite (S[X] ⧸ Ideal.span {P}) := Finite.of_equiv _ heq.toEquiv.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr heq.toEquiv, Nat.card_fun, Nat.card_fin]
  simp [pb, AdjoinRoot.powerBasis'_dim]

/-- If `I` is an ideal of `S[X]` containing a monic polynomial `P`, then `S[X] ⧸ I` is finite
and its cardinality divides `(Nat.card S) ^ P.natDegree`. -/
private lemma card_quotient_dvd_of_monic_mem {S : Type*} [CommRing S] [Finite S]
    {I : Ideal S[X]} {P : S[X]} (hP : P.Monic) (hmem : P ∈ I) :
    Finite (S[X] ⧸ I) ∧ Nat.card (S[X] ⧸ I) ∣ (Nat.card S) ^ P.natDegree := by
  have hle : Ideal.span {P} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hmem
  have ⟨hfinP, hcardP⟩ := card_adjoinRoot_monic hP
  have : Finite (S[X] ⧸ Ideal.span {P}) := hfinP
  have hsurj := Ideal.Quotient.factor_surjective hle
  refine ⟨Finite.of_surjective _ hsurj, ?_⟩
  rw [← hcardP]
  exact AddSubgroup.card_dvd_of_surjective (Ideal.Quotient.factor hle).toAddMonoidHom hsurj

/-- In a ring `A` where `p ^ M = 0`, if `1 - a` is divisible by `p`, then `a` is a unit. -/
private lemma isUnit_of_one_sub_dvd {A : Type*} [CommRing A] {p M : ℕ}
    (hpM : (p : A) ^ M = 0) {a : A} (h : (p : A) ∣ 1 - a) : IsUnit a := by
  rcases h with ⟨z, hz⟩
  have ha : a = 1 - (p : A) * z := by linear_combination -hz
  have hnil : ((p : A) * z) ^ M = 0 := by rw [mul_pow, hpM, zero_mul]
  have hgeom : (1 - (p : A) * z) * (∑ i ∈ Finset.range M, ((p : A) * z) ^ i) = 1 := by
    have h1 := geom_sum_mul ((p : A) * z) M
    rw [hnil] at h1
    linear_combination -h1
  rw [← ha] at hgeom
  exact isUnit_iff_exists_inv.mpr ⟨_, hgeom⟩

/-- In any commutative ring, `p ∣ a` implies `p ^ (n + 1) ∣ (1 + a) ^ (p ^ n) - 1`. -/
private lemma pow_prime_pow_sub_one_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) {a : A}, (p : A) ∣ a → (p : A) ^ (n + 1) ∣ (1 + a) ^ (p ^ n) - 1
  | 0, a, ha => by simpa using ha
  | n + 1, a, ha => by
    have ih := pow_prime_pow_sub_one_dvd hp n ha
    rcases ih with ⟨b, hb⟩
    have h1 : (1 + a) ^ (p ^ n) = 1 + (p : A) ^ (n + 1) * b := by linear_combination hb
    rw [pow_succ p n, pow_mul, h1, add_comm 1, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjp : j + 1 = p
    · rw [hjp, mul_pow, ← pow_mul]
      have hexp : n + 2 ≤ (n + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hexp) _) _
    · have hlt : j + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt hj) hjp
      have hch : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) hlt
      rcases hch with ⟨c, hc⟩
      have hchA : (Nat.choose p (j + 1) : A) = (p : A) * (c : A) := by rw [hc, Nat.cast_mul]
      rw [mul_pow, ← pow_mul, hchA]
      have hexp : n + 1 ≤ (n + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hpow : (p : A) ^ (n + 1) ∣ (p : A) ^ ((n + 1) * (j + 1)) := pow_dvd_pow _ hexp
      rcases hpow with ⟨d, hd⟩
      rw [hd]
      refine ⟨d * b ^ (j + 1) * 1 ^ (p - (j + 1)) * (c : A), ?_⟩
      ring

/-- For `p` prime, `p ^ (n + 1)` divides `a ^ (p ^ n) - b ^ (p ^ n)` when `p ∣ a - b`. -/
private lemma pow_prime_pow_sub_pow_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    (n : ℕ) {a b : A} (hab : (p : A) ∣ a - b) :
    (p : A) ^ (n + 1) ∣ a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n generalizing a b with
  | zero => simpa using hab
  | succ n ih =>
    have h1 := ih hab
    rcases h1 with ⟨c, hc⟩
    have ha : a ^ (p ^ n) = b ^ (p ^ n) + (p : A) ^ (n + 1) * c := by linear_combination hc
    rw [pow_succ p n, pow_mul, pow_mul, ha, add_comm (b ^ p ^ n), add_pow, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjp : j + 1 = p
    · rw [hjp, mul_pow, ← pow_mul]
      have hexp : n + 2 ≤ (n + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hexp) _) _) _
    · have hlt : j + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt hj) hjp
      rcases hp.dvd_choose_self (by omega) hlt with ⟨d, hd⟩
      have hdA : (Nat.choose p (j + 1) : A) = (p : A) * (d : A) := by rw [hd, Nat.cast_mul]
      rw [mul_pow, ← pow_mul, hdA]
      have hexp : n + 1 ≤ (n + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      rcases pow_dvd_pow (p : A) hexp with ⟨e, he⟩
      rw [he]
      refine ⟨e * c ^ (j + 1) * (b ^ p ^ n) ^ (p - (j + 1)) * (d : A), ?_⟩
      ring

/-- `(a + b) ^ (p ^ n) ≡ a ^ (p ^ n) + b ^ (p ^ n) (mod p)` in any commutative ring. -/
private lemma add_pow_prime_pow_mod_p {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (a b : A), (p : A) ∣ (a + b) ^ (p ^ n) - (a ^ (p ^ n) + b ^ (p ^ n))
  | 0, a, b => by simp
  | n + 1, a, b => by
    rcases add_pow_prime_pow_mod_p hp n a b with ⟨c, hc⟩
    have h1 : (a + b) ^ (p ^ n) = (a ^ (p ^ n) + b ^ (p ^ n)) + (p : A) * c := by
      linear_combination hc
    rw [pow_succ, pow_mul, pow_mul, pow_mul, h1]
    have hstep1 : (p : A) ∣
        ((a ^ p ^ n + b ^ p ^ n) + (p : A) * c) ^ p - (a ^ p ^ n + b ^ p ^ n) ^ p := by
      have h := pow_prime_pow_sub_pow_dvd hp 1 (a := (a ^ p ^ n + b ^ p ^ n) + (p : A) * c)
        (b := a ^ p ^ n + b ^ p ^ n) (by simp)
      rw [pow_one] at h
      exact (dvd_pow_self (p : A) (by norm_num : 1 + 1 ≠ 0)).trans h
    have hstep2 : (p : A) ∣ (a ^ p ^ n + b ^ p ^ n) ^ p - ((a ^ p ^ n) ^ p + (b ^ p ^ n) ^ p) := by
      have hrange : ∀ (x y : A),
          (∑ k ∈ Finset.range p, x ^ k * y ^ (p - k) * (Nat.choose p k : A)) =
          y ^ p + ∑ k ∈ Finset.range (p - 1),
            x ^ (k + 1) * y ^ (p - (k + 1)) * (Nat.choose p (k + 1) : A) := by
        intro x y
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
        conv_lhs => rw [hp1, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [add_comm, ← hp1]
      have hsum : (a ^ p ^ n + b ^ p ^ n) ^ p =
          (a ^ p ^ n) ^ p + (b ^ p ^ n) ^ p +
          ∑ k ∈ Finset.range (p - 1), (a ^ p ^ n) ^ (k + 1) * (b ^ p ^ n) ^ (p - (k + 1)) *
            (Nat.choose p (k + 1) : A) := by
        rw [add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [hrange (a ^ p ^ n) (b ^ p ^ n)]
        ring
      rw [hsum, add_sub_cancel_left]
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hp1 := hp.one_lt
      rcases hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega) with ⟨d, hd⟩
      have hdA : (Nat.choose p (k + 1) : A) = (p : A) * (d : A) := by rw [hd, Nat.cast_mul]
      rw [hdA]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have htot := dvd_add hstep1 hstep2
    simpa only [sub_add_sub_cancel] using htot

/- ### Part 2: Reduction from `RingAt N` to `ZMod (p ^ M)` and unramified base extension `S` -/

/-- For a finite additive group `G`, a prime `p`, and `M ≥ (Nat.card G).factorization p`,
the `p`-adic valuation of `Nat.card G` equals the `p`-adic valuation of `Nat.card (G ⧸ p^M • G)`. -/
private lemma factorization_eq_of_quotient_p_pow {G : Type*} [AddCommGroup G] [Finite G]
    {p M : ℕ} (hp : p.Prime) (hM : (Nat.card G).factorization p ≤ M) :
    (Nat.card G).factorization p ≤
      (Nat.card (G ⧸ (AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : G →+ G)))).factorization p := by
  let v := (Nat.card G).factorization p
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hpv_dvd : p ^ v ∣ Nat.card G := Nat.ordProj_dvd (Nat.card G) p
  let H := AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : G →+ G)
  have hcard_mul : Nat.card H * Nat.card (G ⧸ H) = Nat.card G := by
    have h := AddSubgroup.card_mul_index H
    rwa [AddSubgroup.index_eq_card] at h
  -- Every element of H has order coprime to p!
  have hH_cop : Nat.Coprime (Nat.card H) p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpdvd => ?_
    have : Fact p.Prime := ⟨hp⟩
    let _ : Fintype H := Fintype.ofFinite H
    have hpdvd' : p ∣ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpdvd'
    -- x ∈ H, so x = p^M • g for some g ∈ G
    rcases x.2 with ⟨g, hg⟩
    -- Order of g divides Nat.card G = p^v * q with p ∤ q
    have hq_cop : Nat.Coprime (Nat.card G / p ^ v) p :=
      (Nat.coprime_ordCompl hp hGpos.ne').symm
    have hGeq : Nat.card G = p ^ v * (Nat.card G / p ^ v) := (Nat.mul_div_cancel' hpv_dvd).symm
    have hkill : (Nat.card G / p ^ v) • x.1 = 0 := by
      have hg' : (p ^ M) • g = x.1 := hg
      rw [← hg', ← mul_nsmul]
      have hdiv : p ^ v ∣ p ^ M := pow_dvd_pow p hM
      rcases hdiv with ⟨t, ht⟩
      let _ : Fintype G := Fintype.ofFinite G
      rw [ht, mul_comm (p ^ v) t, mul_assoc, ← hGeq, mul_nsmul, Nat.card_eq_fintype_card,
        card_nsmul_eq_zero]
    have hkillH : (Nat.card G / p ^ v) • x = 0 := Subtype.ext hkill
    have hordx_dvd : addOrderOf x ∣ Nat.card G / p ^ v := addOrderOf_dvd_of_nsmul_eq_zero hkillH
    rw [hx] at hordx_dvd
    have hgcd := Nat.dvd_gcd hordx_dvd dvd_rfl
    rw [hq_cop.gcd_eq_one] at hgcd
    exact hp.ne_one (Nat.dvd_one.mp hgcd)
  have hH_fac : (Nat.card H).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hH_cop.symm)
  have hQpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hfac := congrArg (fun n => n.factorization p) hcard_mul
  rw [Nat.factorization_mul hHpos.ne' hQpos.ne', Finsupp.add_apply, hH_fac, zero_add] at hfac
  exact le_of_eq hfac.symm

/-- `RingAt N ⧸ p^M • RingAt N` is isomorphic as an additive group to
`(ZMod (p^M))[X] ⧸ (X^N - 1, (X+1)^N - 1, (X-1)^N - 1)`. -/
private lemma card_ringAt_quot_p_pow_eq (N p M : ℕ) :
    Nat.card (RingAt N ⧸ (AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : RingAt N →+ RingAt N))) =
      Nat.card ((ZMod (p ^ M))[X] ⧸
        Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])) := by
  let I_Z := powerRelations N
  let I_M : Ideal (ZMod (p ^ M))[X] :=
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])
  let H := AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : RingAt N →+ RingAt N)
  let castPoly : ℤ[X] →+* (ZMod (p ^ M))[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ M)))
  have hcast_surj : Function.Surjective castPoly :=
    Polynomial.map_surjective _ ZMod.intCast_surjective
  let f1 : ℤ[X] →+* (ZMod (p ^ M))[X] ⧸ I_M := (Ideal.Quotient.mk I_M).comp castPoly
  have hker1 : ∀ g ∈ I_Z, f1 g = 0 := by
    intro g hg
    change Ideal.Quotient.mk I_M (castPoly g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hmap : I_Z.map castPoly ≤ I_M := by
      dsimp [I_Z, powerRelations]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact Ideal.subset_span (by simp [castPoly])
    exact hmap (Ideal.mem_map_of_mem castPoly hg)
  let f2 : RingAt N →+* (ZMod (p ^ M))[X] ⧸ I_M := Ideal.Quotient.lift I_Z f1 hker1
  have hker2 : ∀ x ∈ H, f2.toAddMonoidHom x = 0 := by
    rintro _ ⟨y, rfl⟩
    change f2 ((p ^ M) • y) = 0
    rw [map_nsmul]
    have hchar : ∀ z : (ZMod (p ^ M))[X] ⧸ I_M, (p ^ M) • z = 0 := by
      intro z
      have h1 : ((p ^ M : ℕ) : (ZMod (p ^ M))[X] ⧸ I_M) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk I_M), ← Polynomial.C_eq_natCast,
          ZMod.natCast_self, map_zero, map_zero]
      rw [nsmul_eq_mul, h1, zero_mul]
    exact hchar (f2 y)
  let toFun : RingAt N ⧸ H →+ (ZMod (p ^ M))[X] ⧸ I_M :=
    QuotientAddGroup.lift H f2.toAddMonoidHom hker2
  have hsurj : Function.Surjective toFun := by
    intro z
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, rfl⟩ := hcast_surj q
    exact ⟨QuotientAddGroup.mk (Ideal.Quotient.mk I_Z g), rfl⟩
  have hinj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I_M (castPoly g) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    unfold I_M at hx
    obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hx
    simp only [smul_eq_mul] at habc
    obtain ⟨a', ha'⟩ := hcast_surj a
    obtain ⟨b', hb'⟩ := hcast_surj b
    obtain ⟨c', hc'⟩ := hcast_surj c
    let r : ℤ[X] := g - (a' * (X ^ N - 1) + b' * ((X + 1) ^ N - 1) + c' * ((X - 1) ^ N - 1))
    have hrcast : castPoly r = 0 := by
      have hg_eq : castPoly g = a * (X ^ N - 1) + b * ((X + 1) ^ N - 1) + c * ((X - 1) ^ N - 1) :=
        habc.symm
      dsimp [r]
      rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul, ha', hb', hc', hg_eq]
      have h1 : castPoly (X ^ N - 1) = X ^ N - 1 := by simp [castPoly]
      have h2 : castPoly ((X + 1) ^ N - 1) = (X + 1) ^ N - 1 := by simp [castPoly]
      have h3 : castPoly ((X - 1) ^ N - 1) = (X - 1) ^ N - 1 := by simp [castPoly]
      rw [h1, h2, h3]
      ring
    have hr_div : ∃ q : ℤ[X], r = (p ^ M : ℤ) • q := by
      have hcoeff : ∀ i : ℕ, ((p ^ M : ℕ) : ℤ) ∣ r.coeff i := by
        intro i
        have hi : (castPoly r).coeff i = 0 := by rw [hrcast]; simp
        simp only [castPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          eq_intCast] at hi
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r.coeff i) (p ^ M)).mp hi
      choose d hd using hcoeff
      refine ⟨∑ i ∈ r.support, Polynomial.monomial i (d i), ?_⟩
      ext i
      rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
      by_cases hi : r.coeff i = 0
      · rw [if_neg (not_not.mpr hi), hi, mul_zero]
      · rw [if_pos hi]
        have := hd i
        push_cast at this ⊢
        exact this
    rcases hr_div with ⟨q, hq⟩
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨Ideal.Quotient.mk I_Z q, ?_⟩
    change (p ^ M) • Ideal.Quotient.mk I_Z q = Ideal.Quotient.mk I_Z g
    rw [← map_nsmul, Ideal.Quotient.eq]
    have hdiff : (p ^ M) • q - g =
        -(a' * (X ^ N - 1) + b' * ((X + 1) ^ N - 1) + c' * ((X - 1) ^ N - 1)) := by
      have hq' : (p ^ M) • q = r := by
        rw [hq]
        ext i
        simp [nsmul_eq_mul, zsmul_eq_mul]
      rw [hq']
      dsimp [r]
      ring
    rw [hdiff]
    exact neg_mem (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (mem_one N))
      (Ideal.mul_mem_left _ _ (mem_two N)))
      (Ideal.mul_mem_left _ _ (mem_three N)))
  exact Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

/-- Base change from `R₀ = ZMod (p^M)` to `S = AdjoinRoot h` (where `h ∈ R₀[Y]` is monic of degree `f`)
raises the cardinality of `R₀[X] ⧸ (f₁, f₂, f₃)` to the `f`-th power. -/
private lemma card_base_change_adjoinRoot {R₀ : Type*} [CommRing R₀]
    {h : R₀[X]} (hh : h.Monic) (N : ℕ) :
    let S := AdjoinRoot h
    let I₀ : Ideal R₀[X] := Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set R₀[X])
    let I_S : Ideal S[X] := Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set S[X])
    Nat.card (S[X] ⧸ I_S) = (Nat.card (R₀[X] ⧸ I₀)) ^ h.natDegree := by
  intro S I₀ I_S
  let pb := AdjoinRoot.powerBasis' hh
  have hdim : pb.dim = h.natDegree := AdjoinRoot.powerBasis'_dim hh
  -- Coordinatewise additive equivalence S[X] ≃+ (Fin pb.dim → R₀[X])
  let coordS : S →ₗ[R₀] (Fin pb.dim → R₀) := pb.basis.equivFun.toLinearMap
  let toCoord : S[X] →+ (Fin pb.dim → R₀[X]) :=
    { toFun := fun P i =>
        ∑ k ∈ P.support, Polynomial.monomial k (coordS (P.coeff k) i)
      map_zero' := by ext i k; simp
      map_add' := fun P Q => by
        ext i k
        simp only [Pi.add_apply, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
        have hite : ∀ x : S, (if x ≠ 0 then coordS x i else 0) = coordS x i := fun x => by
          by_cases hx : x = 0 <;> simp [hx]
        rw [hite, hite, hite, map_add, Pi.add_apply] }
  have htoCoord_coeff : ∀ (P : S[X]) (i : Fin pb.dim) (k : ℕ),
      (toCoord P i).coeff k = coordS (P.coeff k) i := by
    intro P i k
    simp only [toCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · simp [hk]
  -- Multiplication by a polynomial from R₀[X] commutes with toCoord!
  have htoCoord_mul : ∀ (P : S[X]) (Q : R₀[X]) (i : Fin pb.dim),
      toCoord (P * Q.map (AdjoinRoot.of h)) i = toCoord P i * Q := by
    intro P Q i
    ext k
    rw [htoCoord_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_map, htoCoord_coeff]
    have hsmul : P.coeff x.1 * AdjoinRoot.of h (Q.coeff x.2) =
        Q.coeff x.2 • P.coeff x.1 := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- Inverse map from (Fin pb.dim → R₀[X]) to S[X]
  let fromCoord : (Fin pb.dim → R₀[X]) →+ S[X] :=
    { toFun := fun v => ∑ i : Fin pb.dim, Polynomial.C (pb.basis i) * (v i).map (AdjoinRoot.of h)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, Polynomial.map_add, mul_add, Finset.sum_add_distrib] }
  have hleft : ∀ P : S[X], fromCoord (toCoord P) = P := by
    intro P
    ext k
    simp only [fromCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, htoCoord_coeff]
    have h1 : ∀ i : Fin pb.dim, pb.basis i * AdjoinRoot.of h (coordS (P.coeff k) i) =
        coordS (P.coeff k) i • pb.basis i := fun i => by
      rw [Algebra.smul_def, mul_comm]
      rfl
    simp_rw [h1]
    exact pb.basis.sum_equivFun (P.coeff k)
  have hright : ∀ v : Fin pb.dim → R₀[X], toCoord (fromCoord v) = v := by
    intro v
    ext i k
    rw [htoCoord_coeff]
    simp only [fromCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : ∀ j : Fin pb.dim, pb.basis j * AdjoinRoot.of h ((v j).coeff k) =
        (v j).coeff k • pb.basis j := fun j => by
      rw [Algebra.smul_def, mul_comm]
      rfl
    simp_rw [h1, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hbasis : ∀ j : Fin pb.dim, coordS (pb.basis j) i = if j = i then 1 else 0 := fun j => by
      change (pb.basis.equivFun (pb.basis j)) i = if j = i then 1 else 0
      rw [pb.basis.equivFun_self]
    simp_rw [hbasis]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Check that P ∈ I_S ↔ ∀ i, toCoord P i ∈ I₀
  have hmem_iff : ∀ P : S[X], P ∈ I_S ↔ ∀ i : Fin pb.dim, toCoord P i ∈ I₀ := by
    intro P
    constructor
    · intro hP
      unfold I_S at hP
      obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hP
      simp only [smul_eq_mul] at habc
      intro i
      rw [← habc, map_add, map_add]
      have h1 : (X ^ N - 1 : S[X]) = (X ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      have h2 : ((X + 1) ^ N - 1 : S[X]) = ((X + 1) ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      have h3 : ((X - 1) ^ N - 1 : S[X]) = ((X - 1) ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, htoCoord_mul, htoCoord_mul, htoCoord_mul]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · intro hv
      rw [← hleft P]
      dsimp [fromCoord]
      refine Ideal.sum_mem I_S fun i _ => ?_
      refine Ideal.mul_mem_left I_S _ ?_
      have hi := hv i
      unfold I₀ at hi
      obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hi
      simp only [smul_eq_mul] at habc
      rw [← habc, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul]
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  -- Induce additive equivalence S[X] ⧸ I_S ≃+ (Fin pb.dim → R₀[X] ⧸ I₀)
  let qTo : S[X] ⧸ I_S →+ (Fin pb.dim → R₀[X] ⧸ I₀) :=
    QuotientAddGroup.lift I_S.toAddSubgroup
      (AddMonoidHom.comp (AddMonoidHom.pi fun i =>
        (Ideal.Quotient.mk I₀).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)) toCoord)
      (fun P hP => by
        funext i
        change Ideal.Quotient.mk I₀ (toCoord P i) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem_iff P).mp hP i))
  have hqTo_surj : Function.Surjective qTo := by
    intro w
    choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
    refine ⟨Ideal.Quotient.mk I_S (fromCoord v), ?_⟩
    funext i
    change Ideal.Quotient.mk I₀ (toCoord (fromCoord v) i) = w i
    rw [hright v, hv i]
  have hqTo_inj : Function.Injective qTo := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hmem_iff]
    intro i
    have hi : qTo (Ideal.Quotient.mk I_S P) i = 0 := congrFun hx i
    exact Ideal.Quotient.eq_zero_iff_mem.mp hi
  rw [Nat.card_congr (Equiv.ofBijective qTo ⟨hqTo_inj, hqTo_surj⟩), Nat.card_fun, Nat.card_fin, hdim]

/- ### Part 3: Unramified local ring `S`, Teichmüller lifts, and Frobenius `σ` -/

/-- Lift a polynomial from `ZMod p` to `ZMod (p ^ M)` preserving monicity and degree. -/
private noncomputable def liftMonicPoly (p M : ℕ) (h₀ : (ZMod p)[X]) : (ZMod (p ^ M))[X] :=
  ∑ i ∈ Finset.range h₀.natDegree, Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M)) +
    Polynomial.X ^ h₀.natDegree

private lemma liftMonicPoly_monic {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) {h₀ : (ZMod p)[X]} :
    (liftMonicPoly p M h₀).Monic := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ M)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ M := Nat.le_self_pow (by omega) p
    omega)
  have hlt : (∑ i ∈ Finset.range h₀.natDegree,
      Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M))).degree <
      (Polynomial.X ^ h₀.natDegree : (ZMod (p ^ M))[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Finset.mem_range] at hi
    exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hi)
  exact (monic_X_pow h₀.natDegree).add_of_right hlt

private lemma liftMonicPoly_natDegree {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {h₀ : (ZMod p)[X]} :
    (liftMonicPoly p M h₀).natDegree = h₀.natDegree := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ M)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ M := Nat.le_self_pow (by omega) p
    omega)
  have hlt : (∑ i ∈ Finset.range h₀.natDegree,
      Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M))).degree <
      (Polynomial.X ^ h₀.natDegree : (ZMod (p ^ M))[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Finset.mem_range] at hi
    exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hi)
  rw [liftMonicPoly, natDegree_add_eq_right_of_degree_lt hlt, natDegree_X_pow]

private lemma liftMonicPoly_map {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {h₀ : (ZMod p)[X]} (hh₀ : h₀.Monic) :
    (liftMonicPoly p M h₀).map (ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)) = h₀ := by
  have : Fact p.Prime := ⟨hp⟩
  ext i
  rw [Polynomial.coeff_map, liftMonicPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hi : i < h₀.natDegree
  · have hne : i ≠ h₀.natDegree := ne_of_lt hi
    simp only [hi, ↓reduceIte, hne, add_zero, map_natCast, ZMod.natCast_zmod_val]
  · by_cases heq : i = h₀.natDegree
    · subst heq
      simp [hh₀.leadingCoeff, map_one]
    · have hgt : h₀.natDegree < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq)
      simp [hi, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Polynomial Taylor expansion of order 1: `h(x + δ) = h(x) + h'(x) * δ + δ ^ 2 * q`. -/
private lemma aeval_add_taylor {A : Type*} [CommRing A] (h : A[X]) (x δ : A) :
    ∃ q : A, h.eval (x + δ) = h.eval x + h.derivative.eval x * δ + δ ^ 2 * q := by
  induction h using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rcases ihf with ⟨qf, hqf⟩
    rcases ihg with ⟨qg, hqg⟩
    refine ⟨qf + qg, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    linear_combination hqf + hqg
  | monomial n a =>
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [Polynomial.eval_monomial, pow_zero, mul_one, Polynomial.derivative_monomial,
        Nat.cast_zero]
      ring
    | succ n =>
      have hbin : ∃ r : A,
          (x + δ) ^ (n + 1) = x ^ (n + 1) + ((n + 1 : ℕ) : A) * x ^ n * δ + δ ^ 2 * r := by
        rw [add_comm x δ, add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel]
        have hch1 : Nat.choose (n + 1) 1 = n + 1 := Nat.choose_one_right (n + 1)
        rw [show Nat.choose (n + 1) (0 + 1) = n + 1 from hch1]
        refine ⟨∑ k ∈ Finset.range n,
            δ ^ k * x ^ (n + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 2) : A), ?_⟩
        rw [Finset.mul_sum]
        have hrew : ∑ k ∈ Finset.range n,
            δ ^ (k + 1 + 1) * x ^ (n + 1 - (k + 1 + 1)) * (Nat.choose (n + 1) (k + 1 + 1) : A) =
            ∑ k ∈ Finset.range n,
              δ ^ 2 * (δ ^ k * x ^ (n + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 2) : A)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : δ ^ (k + 1 + 1) = δ ^ 2 * δ ^ k := by ring
          rw [hpow]; ring
        rw [hrew]; ring
      rcases hbin with ⟨r, hr⟩
      refine ⟨a * r, ?_⟩
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, Nat.add_sub_cancel]
      rw [hr]
      push_cast
      ring

/- ### Part 3: Unramified local extension `S`, Teichmüller lifts, and Frobenius `σ` -/

/-- Package of the finite unramified local extension `S = AdjoinRoot h` over `ZMod (p ^ M)`
with residue field `F`, Frobenius `σ`, and `m` distinct `m`-th roots of unity. -/
private structure UnramifiedData (p M m : ℕ) (F : Type) [Field F] [Finite F] [CharP F p] where
  f : ℕ
  hf_pos : 0 < f
  hcardF : Nat.card F = p ^ f
  h : (ZMod (p ^ M))[X]
  hh_monic : h.Monic
  hh_deg : h.natDegree = f
  π : AdjoinRoot h →+* F
  hπ_surj : Function.Surjective π
  hπ_ker : ∀ x : AdjoinRoot h, π x = 0 ↔ (p : AdjoinRoot h) ∣ x
  hpM_zero : (p : AdjoinRoot h) ^ M = 0
  σ : AdjoinRoot h →+* AdjoinRoot h
  hσ_mod : ∀ x : AdjoinRoot h, π (σ x) = (π x) ^ p
  roots : List (AdjoinRoot h)
  hroots_len : roots.length = m
  hroots_mem : ∀ ω ∈ roots, ω ^ m = 1 ∧ σ ω = ω ^ p
  hroots_prod : (roots.map (fun ω => X - C ω)).prod = X ^ m - 1
  hroots_nodup : (roots.map π).Nodup
  ζ : AdjoinRoot h
  hζ_cycl : Polynomial.eval₂ (Int.castRingHom (AdjoinRoot h)) ζ (Polynomial.cyclotomic m ℤ) = 0
  hζ_gen : ∀ ω ∈ roots, ∃ a : ℕ, ω = ζ ^ a

private lemma isUnit_of_map_ne_zero {S F : Type*} [CommRing S] [Field F]
    {p M : ℕ} (hpM : (p : S) ^ M = 0) {π : S →+* F}
    (hker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x) (hsurj : Function.Surjective π)
    {x : S} (hx : π x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := hsurj (π x)⁻¹
  have h1 : π (1 - x * y) = 0 := by
    rw [map_sub, map_one, map_mul, hy, mul_inv_cancel₀ hx, sub_self]
  have hdvd : (p : S) ∣ 1 - x * y := (hker _).mp h1
  have hu : IsUnit (x * y) := isUnit_of_one_sub_dvd hpM hdvd
  exact isUnit_of_mul_isUnit_left hu

/-- Newton/Hensel lifting of a simple root modulo `p` to an exact root in `S`. -/
private lemma exists_hensel_root {S F : Type*} [CommRing S] [Field F]
    {p M : ℕ} (hpM : (p : S) ^ M = 0) {π : S →+* F}
    (hker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x) (hsurj : Function.Surjective π)
    (P : S[X]) (x₀ : S) (h0 : π (P.eval x₀) = 0) (h0' : π (P.derivative.eval x₀) ≠ 0) :
    ∃ x : S, P.eval x = 0 ∧ π x = π x₀ := by
  have hstep : ∀ n : ℕ, ∃ x : S, (p : S) ^ (n + 1) ∣ P.eval x ∧ π x = π x₀ := by
    intro n
    induction n with
    | zero =>
      exact ⟨x₀, by rw [pow_one]; exact (hker _).mp h0, rfl⟩
    | succ n ih =>
      rcases ih with ⟨x, hpx, hπx⟩
      have hderiv_ne : π (P.derivative.eval x) ≠ 0 := by
        have heq : π (P.derivative.eval x) = π (P.derivative.eval x₀) := by
          rw [← Polynomial.eval₂_id, ← Polynomial.eval₂_id, Polynomial.hom_eval₂,
            Polynomial.hom_eval₂, hπx]
        rw [heq]
        exact h0'
      have hu : IsUnit (P.derivative.eval x) := isUnit_of_map_ne_zero hpM hker hsurj hderiv_ne
      rcases hu.exists_right_inv with ⟨u, hu_inv⟩
      let δ : S := -(u * P.eval x)
      rcases aeval_add_taylor P x δ with ⟨q, hq⟩
      refine ⟨x + δ, ?_, ?_⟩
      · rw [hq]
        have hlin : P.eval x + P.derivative.eval x * δ = 0 := by
          dsimp [δ]
          have h1 : P.derivative.eval x * -(u * P.eval x) =
              -(P.derivative.eval x * u) * P.eval x := by ring
          rw [h1, hu_inv]
          ring
        rw [hlin, zero_add]
        rcases hpx with ⟨c, hc⟩
        have hδ : δ = (p : S) ^ (n + 1) * (-(u * c)) := by
          dsimp [δ]; rw [hc]; ring
        rw [hδ, mul_pow, ← pow_mul]
        have hexp : n + 2 ≤ (n + 1) * 2 := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : S) hexp) _) _
      · rw [map_add, hπx]
        have hπev : π (P.eval x) = 0 := by
          rw [hker]
          exact (dvd_pow_self (p : S) (Nat.succ_ne_zero n)).trans hpx
        simp [δ, hπev]
  rcases hstep M with ⟨x, hpx, hπx⟩
  refine ⟨x, ?_, hπx⟩
  rcases hpx with ⟨c, hc⟩
  rw [hc, pow_succ, hpM, zero_mul, zero_mul]

/-- If `L : List S` consists of roots of `P : S[X]` whose pairwise differences are units,
then `∏_{ω ∈ L} (X - C ω)` divides `P`. -/
private lemma list_prod_X_sub_C_dvd {S : Type*} [CommRing S] (P : S[X]) :
    ∀ (L : List S), (∀ ω ∈ L, P.eval ω = 0) →
      L.Pairwise (fun a b => IsUnit (a - b)) →
      (L.map (fun ω => X - C ω)).prod ∣ P
  | [], _, _ => by simp
  | a :: rest, hroots, hpair => by
    rw [List.pairwise_cons] at hpair
    have hrest_dvd : (rest.map (fun ω => X - C ω)).prod ∣ P :=
      list_prod_X_sub_C_dvd P rest (fun ω hω => hroots ω (List.mem_cons_of_mem a hω)) hpair.2
    rcases hrest_dvd with ⟨Q, hQ⟩
    have hPa : P.eval a = 0 := hroots a (List.mem_cons_self ..)
    rw [hQ, Polynomial.eval_mul] at hPa
    have hprod_unit : IsUnit ((rest.map (fun ω => X - C ω)).prod.eval a) := by
      rw [Polynomial.eval_list_prod]
      have hmap : (rest.map (fun ω => X - C ω)).map (Polynomial.eval a) =
          rest.map (fun ω => a - ω) := by
        rw [List.map_map]
        refine List.map_congr_left fun ω _ => ?_
        simp
      rw [hmap]
      have hprod_aux : ∀ L : List S, (∀ ω ∈ L, IsUnit (a - ω)) →
          IsUnit (L.map (fun ω => a - ω)).prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.prod_cons]
          exact (hL c (List.mem_cons_self ..)).mul
            (ih (fun ω hω => hL ω (List.mem_cons_of_mem c hω)))
      exact hprod_aux rest hpair.1
    have hQa : Q.eval a = 0 := by
      rcases hprod_unit.exists_left_inv with ⟨u, hu⟩
      have h1 := congrArg (fun z => u * z) hPa
      rw [mul_zero, ← mul_assoc, hu, one_mul] at h1
      exact h1
    have hdvdQ : X - C a ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQa
    rcases hdvdQ with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [hQ, hR]
    ring

/-- Construction of `UnramifiedData p M m` for any prime `p`, `1 ≤ M`, `0 < m`, `p ∤ m`. -/
private lemma exists_unramifiedData {p M m : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    (hm : 0 < m) (hpm : ¬ p ∣ m) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p), Nonempty (UnramifiedData p M m F) := by
  have : Fact p.Prime := ⟨hp⟩
  let F := (X ^ m - 1 : (ZMod p)[X]).SplittingField
  have : Finite F := Module.finite_of_finite (ZMod p)
  have hf_pos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let f := Module.finrank (ZMod p) F
  have hcardF : Nat.card F = p ^ f := by
    let b := Module.finBasis (ZMod p) F
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) F
  let h₀ : (ZMod p)[X] := minpoly (ZMod p) α
  have hh₀_monic : h₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hh₀_irred : Irreducible h₀ := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hh₀_deg : h₀.natDegree = f := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod p) α)
    rw [hα, IntermediateField.finrank_top'] at h1
    exact h1.symm
  let h : (ZMod (p ^ M))[X] := liftMonicPoly p M h₀
  have hh_monic : h.Monic := liftMonicPoly_monic hp hM
  have hh_deg : h.natDegree = f := (liftMonicPoly_natDegree hp hM).trans hh₀_deg
  let castMod : ZMod (p ^ M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
  have hh_map : h.map castMod = h₀ := liftMonicPoly_map hp hM hh₀_monic
  let baseToF : ZMod (p ^ M) →+* F := (algebraMap (ZMod p) F).comp castMod
  have hα_root : Polynomial.eval₂ baseToF α h = 0 := by
    change Polynomial.eval₂ ((algebraMap (ZMod p) F).comp castMod) α h = 0
    rw [← Polynomial.eval₂_map, hh_map, ← Polynomial.aeval_def]
    exact minpoly.aeval (ZMod p) α
  let S := AdjoinRoot h
  let π : S →+* F := AdjoinRoot.lift baseToF α hα_root
  have hπ_of : ∀ c : ZMod (p ^ M), π (AdjoinRoot.of h c) = baseToF c := fun c =>
    AdjoinRoot.lift_of hα_root
  have hπ_root : π (AdjoinRoot.root h) = α := AdjoinRoot.lift_root hα_root
  -- PowerBasis of F over ZMod p given by α
  let pbF : PowerBasis (ZMod p) F :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ZMod p) α)).map
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)).symm
  have hpbF_gen : pbF.gen = α := rfl
  have hpbF_dim : pbF.dim = f := by
    rw [← hh₀_deg]
    exact IntermediateField.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral (R := ZMod p) α)
  -- PowerBasis of S over ZMod (p ^ M)
  let pbS := AdjoinRoot.powerBasis' hh_monic
  have hpbS_dim : pbS.dim = f := (AdjoinRoot.powerBasis'_dim hh_monic).trans hh_deg
  have hπ_surj : Function.Surjective π := by
    intro z
    let v := pbF.basis.equivFun z
    let s : S := ∑ i : Fin pbF.dim, AdjoinRoot.of h ((v i).val : ZMod (p ^ M)) *
      (AdjoinRoot.root h) ^ (i : ℕ)
    refine ⟨s, ?_⟩
    dsimp [s]
    rw [map_sum]
    have hterm : ∀ i : Fin pbF.dim,
        π (AdjoinRoot.of h ((v i).val : ZMod (p ^ M)) * (AdjoinRoot.root h) ^ (i : ℕ)) =
        v i • pbF.basis i := by
      intro i
      rw [map_mul, map_pow, hπ_of, hπ_root]
      have hcast : castMod ((v i).val : ZMod (p ^ M)) = v i := by
        rw [map_natCast, ZMod.natCast_zmod_val]
      change algebraMap (ZMod p) F (castMod ((v i).val : ZMod (p ^ M))) * α ^ (i : ℕ) =
        v i • pbF.basis i
      rw [hcast, Algebra.smul_def, pbF.basis_eq_pow, hpbF_gen]
    simp_rw [hterm]
    exact pbF.basis.sum_equivFun z
  have hπ_ker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x := by
    intro x
    constructor
    · intro hx
      let w := pbS.basis.equivFun x
      have hx_sum : ∑ i : Fin pbS.dim, w i • pbS.basis i = x := pbS.basis.sum_equivFun x
      have hπ_sum : ∑ i : Fin pbS.dim, castMod (w i) • α ^ (i : ℕ) = 0 := by
        rw [← hx, ← hx_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pbS.basis_eq_pow]
        have hsmul : w i • pbS.gen ^ (i : ℕ) = AdjoinRoot.of h (w i) * (AdjoinRoot.root h) ^ (i : ℕ) := by
          rw [Algebra.smul_def]; rfl
        rw [hsmul, map_mul, map_pow, hπ_of, hπ_root, Algebra.smul_def]
        rfl
      -- Transfer via Fin.cast from pbS.dim to pbF.dim
      let eDim : Fin pbS.dim ≃ Fin pbF.dim := finCongr (hpbS_dim.trans hpbF_dim.symm)
      have hlin : ∑ j : Fin pbF.dim, castMod (w (eDim.symm j)) • pbF.basis j = 0 := by
        rw [← eDim.sum_comp]
        convert hπ_sum using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eDim.symm_apply_apply, pbF.basis_eq_pow, hpbF_gen]
        rfl
      have hall0 : ∀ i : Fin pbS.dim, castMod (w i) = 0 := by
        intro i
        have hli := linearIndependent_iff'.mp pbF.basis.linearIndependent Finset.univ
          (fun j => castMod (w (eDim.symm j))) hlin (eDim i) (Finset.mem_univ _)
        rwa [eDim.symm_apply_apply] at hli
      rw [← hx_sum]
      refine Finset.dvd_sum fun i _ => ?_
      have hdvd_val : p ∣ (w i).val := by
        have h0 := hall0 i
        have h1 : ((w i).val : ZMod p) = 0 := by
          have : castMod ((w i).val : ZMod (p ^ M)) = castMod (w i) := by
            rw [ZMod.natCast_zmod_val]
          rw [← this, map_natCast] at h0
          exact h0
        exact (ZMod.natCast_eq_zero_iff (w i).val p).mp h1
      rcases hdvd_val with ⟨c, hc⟩
      have hwi : w i = (p : ZMod (p ^ M)) * (c : ZMod (p ^ M)) := by
        have h1 : ((w i).val : ZMod (p ^ M)) = w i := ZMod.natCast_zmod_val (w i)
        rw [← h1, hc, Nat.cast_mul]
      rw [hwi, mul_smul]
      have hps : ((p : ZMod (p ^ M)) • ((c : ZMod (p ^ M)) • pbS.basis i)) =
          (p : S) * ((c : ZMod (p ^ M)) • pbS.basis i) := by
        rw [Algebra.smul_def, map_natCast]
      rw [hps]
      exact dvd_mul_right _ _
    · rintro ⟨c, rfl⟩
      rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have hpM_zero : (p : S) ^ M = 0 := by
    have h1 : ((p ^ M : ℕ) : ZMod (p ^ M)) = 0 := ZMod.natCast_self (p ^ M)
    have h2 := congrArg (AdjoinRoot.of h) h1
    rw [map_natCast, map_zero, Nat.cast_pow] at h2
    exact h2
  -- Frobenius lift σ : S →+* S
  let hS : S[X] := h.map (AdjoinRoot.of h)
  have hS_eval_π : ∀ x : S, π (hS.eval x) = h₀.aeval (π x) := by
    intro x
    change π (Polynomial.eval x (h.map (AdjoinRoot.of h))) = Polynomial.aeval (π x) h₀
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
    have hcomp : π.comp (AdjoinRoot.of h) = baseToF := by
      ext c; exact hπ_of c
    rw [hcomp, ← hh_map, Polynomial.eval₂_map]
  have hS_deriv_π : ∀ x : S, π (hS.derivative.eval x) = h₀.derivative.aeval (π x) := by
    intro x
    have hd : hS.derivative = h.derivative.map (AdjoinRoot.of h) := Polynomial.derivative_map h _
    rw [hd, Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
    have hcomp : π.comp (AdjoinRoot.of h) = baseToF := by
      ext c; exact hπ_of c
    rw [hcomp, ← hh_map, Polynomial.derivative_map, Polynomial.eval₂_map]
  have hαp_root : π (hS.eval ((AdjoinRoot.root h) ^ p)) = 0 := by
    rw [hS_eval_π, map_pow, hπ_root]
    have h1 : h₀.aeval (α ^ p) = (h₀.aeval α) ^ p := by
      have hcomp : (frobenius F p).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := by
        ext c
        rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card c]
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp, frobenius_def]
    rw [h1, minpoly.aeval, zero_pow hp.ne_zero]
  have hαp_deriv : π (hS.derivative.eval ((AdjoinRoot.root h) ^ p)) ≠ 0 := by
    rw [hS_deriv_π, map_pow, hπ_root]
    have h1 : h₀.derivative.aeval (α ^ p) = (h₀.derivative.aeval α) ^ p := by
      have hcomp : (frobenius F p).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := by
        ext c
        rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card c]
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp, frobenius_def]
    rw [h1]
    have hsep : h₀.Separable := PerfectField.separable_of_irreducible hh₀_irred
    have hne : h₀.derivative.aeval α ≠ 0 := by
      intro h0
      have hcop : IsCoprime h₀ h₀.derivative := hsep
      rcases hcop with ⟨a, b, hab⟩
      have hev := congrArg (Polynomial.aeval α) hab
      rw [map_add, map_mul, map_mul, minpoly.aeval, h0, mul_zero, mul_zero, add_zero, map_one] at hev
      exact zero_ne_one hev
    exact pow_ne_zero p hne
  obtain ⟨γ₁, hγ₁_root, hγ₁_π⟩ :=
    exists_hensel_root hpM_zero hπ_ker hπ_surj hS ((AdjoinRoot.root h) ^ p) hαp_root hαp_deriv
  have hγ₁_eval2 : Polynomial.eval₂ (AdjoinRoot.of h) γ₁ h = 0 := by
    rwa [← Polynomial.eval_map]
  let σ : S →+* S := AdjoinRoot.lift (AdjoinRoot.of h) γ₁ hγ₁_eval2
  have hσ_mod : ∀ x : S, π (σ x) = (π x) ^ p := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have h1 : σ (AdjoinRoot.mk h q) = Polynomial.eval₂ (AdjoinRoot.of h) γ₁ q :=
        AdjoinRoot.lift_mk hγ₁_eval2 q
      have h2 : π (AdjoinRoot.mk h q) = Polynomial.eval₂ baseToF α q :=
        AdjoinRoot.lift_mk hα_root q
      rw [h1, h2, Polynomial.hom_eval₂, hγ₁_π, map_pow, hπ_root]
      have hcomp1 : π.comp (AdjoinRoot.of h) = baseToF := by ext c; exact hπ_of c
      have hcomp2 : (frobenius F p).comp baseToF = baseToF := by
        ext c
        change (algebraMap (ZMod p) F (castMod c)) ^ p = algebraMap (ZMod p) F (castMod c)
        rw [← map_pow, ZMod.pow_card]
      rw [hcomp1]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp2, frobenius_def]
  -- Teichmüller roots of X ^ m - 1 in S
  let P_F : F[X] := X ^ m - 1
  have hPF_eq : P_F = (X ^ m - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F) := by
    simp [P_F]
  have hPF_splits : P_F.Splits := by
    rw [hPF_eq]
    exact Polynomial.SplittingField.splits (X ^ m - 1 : (ZMod p)[X])
  have hPF_sep : P_F.Separable := by
    have hmF : (m : F) ≠ 0 := by
      intro h0
      exact hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
    have hd : P_F.derivative = C (m : F) * X ^ (m - 1) := by
      dsimp [P_F]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero]
    rw [Polynomial.Separable]
    refine ⟨-1, C (m : F)⁻¹ * X, ?_⟩
    rw [hd]
    have hXm : X * X ^ (m - 1) = (X ^ m : F[X]) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc
      -1 * (X ^ m - 1) + C (m : F)⁻¹ * X * (C (m : F) * X ^ (m - 1))
          = -X ^ m + 1 + C ((m : F)⁻¹ * (m : F)) * (X * X ^ (m - 1)) := by
            rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hmF, map_one, hXm]; ring
  have hPF_nodup : P_F.roots.Nodup := Polynomial.nodup_roots hPF_sep
  have hPF_card : P_F.roots.card = m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hPF_splits]
    simpa [P_F] using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : F))
  obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep P_F.roots
  have hL₀_coe : (L₀ : Multiset F) = P_F.roots := hL₀
  have hL₀_nodup : L₀.Nodup := by
    rw [← Multiset.coe_nodup, hL₀_coe]
    exact hPF_nodup
  have hL₀_len : L₀.length = m := by
    rw [← Multiset.coe_card, hL₀_coe]
    exact hPF_card
  have hL₀_root : ∀ a ∈ L₀, a ^ m = 1 := by
    intro a ha
    have ha' : a ∈ P_F.roots := by rw [← hL₀_coe]; exact ha
    have his : P_F.IsRoot a := Polynomial.isRoot_of_mem_roots ha'
    simpa [P_F, sub_eq_zero] using his
  -- Teichmüller lift τ : F → S
  have hpowF : ∀ a : F, a ^ (p ^ f) = a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, zero_pow (pow_ne_zero f hp.ne_zero)]
    · have h1 : a ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one a ha
      have hpos : 1 ≤ p ^ f := Nat.one_le_pow f p hp.pos
      have h2 : a ^ (p ^ f) = a ^ (p ^ f - 1) * a := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [h2, ← hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (a : F), a ^ (p ^ (f * n)) = a := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  have hπ_surj' := hπ_surj
  choose lift hlift using hπ_surj'
  let τ : F → S := fun a => (lift a) ^ (p ^ (f * M))
  have hτ_π : ∀ a : F, π (τ a) = a := by
    intro a
    dsimp [τ]
    rw [map_pow, hlift, hpowF_mul M a]
  have hτ_pow_m : ∀ a : F, a ^ m = 1 → (τ a) ^ m = 1 := by
    intro a ha
    dsimp [τ]
    rw [← pow_mul, mul_comm (p ^ (f * M)) m, pow_mul]
    have h1 : π ((lift a) ^ m - 1) = 0 := by
      rw [map_sub, map_pow, hlift, map_one, ha, sub_self]
    have hdvd : (p : S) ∣ (lift a) ^ m - 1 := (hπ_ker _).mp h1
    have h2 : (p : S) ^ (f * M + 1) ∣ (1 + ((lift a) ^ m - 1)) ^ (p ^ (f * M)) - 1 :=
      pow_prime_pow_sub_one_dvd hp (f * M) hdvd
    rw [add_sub_cancel] at h2
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have hτ_σ : ∀ a : F, σ (τ a) = (τ a) ^ p := by
    intro a
    dsimp [τ]
    rw [map_pow, ← pow_mul, mul_comm (p ^ (f * M)) p]
    have h1 : π (σ (lift a) - (lift a) ^ p) = 0 := by
      rw [map_sub, hσ_mod, map_pow, sub_self]
    have hdvd : (p : S) ∣ σ (lift a) - (lift a) ^ p := (hπ_ker _).mp h1
    have h2 := pow_prime_pow_sub_pow_dvd hp (f * M) hdvd
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h2
    exact h2
  let roots : List S := L₀.map τ
  have hroots_pair : roots.Pairwise (fun x y => IsUnit (x - y)) := by
    dsimp [roots]
    rw [List.pairwise_map]
    refine hL₀_nodup.imp fun {a b} hab => ?_
    apply isUnit_of_map_ne_zero hpM_zero hπ_ker hπ_surj
    rw [map_sub, hτ_π, hτ_π]
    exact sub_ne_zero.mpr hab
  have hroots_dvd : (roots.map (fun ω => X - C ω)).prod ∣ (X ^ m - 1 : S[X]) := by
    refine list_prod_X_sub_C_dvd (X ^ m - 1) roots (fun ω hω => ?_) hroots_pair
    rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
    simp [hτ_pow_m a (hL₀_root a ha)]
  have hNontrivS : Nontrivial S := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have h := congrArg π h01
    rw [map_zero, map_one] at h
    exact zero_ne_one h
  have hprod_monic_deg : ∀ L : List S,
      (L.map (fun ω => X - C ω)).prod.Monic ∧ (L.map (fun ω => X - C ω)).prod.natDegree = L.length := by
    intro L
    induction L with
    | nil => simp [Polynomial.monic_one]
    | cons ω rest ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h1 : (X - C ω).Monic := Polynomial.monic_X_sub_C ω
      refine ⟨h1.mul ih.1, ?_⟩
      rw [h1.natDegree_mul' ih.1.ne_zero, Polynomial.natDegree_X_sub_C, ih.2, add_comm]
  have hprod_monic : (roots.map (fun ω => X - C ω)).prod.Monic := (hprod_monic_deg roots).1
  have hprod_deg : (roots.map (fun ω => X - C ω)).prod.natDegree = m := by
    rw [(hprod_monic_deg roots).2]
    simp [roots, hL₀_len]
  have hroots_prod : (roots.map (fun ω => X - C ω)).prod = X ^ m - 1 := by
    rcases hroots_dvd with ⟨Q, hQ⟩
    have hXm_monic : (X ^ m - 1 : S[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : S) hm.ne'
    have hQne : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hXm_monic.ne_zero hQ
    have hQ_monic : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      have hmul_lc : ((roots.map (fun ω => X - C ω)).prod * Q).leadingCoeff = Q.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul', hprod_monic.leadingCoeff, one_mul]
        rw [hprod_monic.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQne
      rw [hXm_monic.leadingCoeff, hmul_lc] at hlc
      exact hlc.symm
    have hdeg_eq : (X ^ m - 1 : S[X]).natDegree = m := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : S))
    have hQ_deg : Q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hQ
      rw [hdeg_eq, hprod_monic.natDegree_mul' hQ_monic.ne_zero, hprod_deg] at hd
      omega
    have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
    rw [hQ, hQ_one, mul_one]
  -- Multiplicativity of τ and primitive m-th root ζ
  have hτ_mul : ∀ a b : F, τ (a * b) = τ a * τ b := by
    intro a b
    dsimp [τ]
    rw [← mul_pow]
    have hdvd : (p : S) ∣ lift (a * b) - lift a * lift b := by
      rw [← hπ_ker, map_sub, map_mul, hlift, hlift, hlift, sub_self]
    have h2 := pow_prime_pow_sub_pow_dvd hp (f * M) hdvd
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have hτ_one : τ 1 = 1 := by
    dsimp [τ]
    have hdvd : (p : S) ∣ lift 1 - 1 := by
      rw [← hπ_ker, map_sub, hlift, map_one, sub_self]
    have h2 := pow_prime_pow_sub_one_dvd hp (f * M) hdvd
    rw [add_sub_cancel] at h2
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have hτ_pow : ∀ (a : F) (n : ℕ), τ (a ^ n) = (τ a) ^ n := by
    intro a n
    induction n with
    | zero => rw [pow_zero, pow_zero, hτ_one]
    | succ n ih => rw [pow_succ, pow_succ, hτ_mul, ih]
  -- Pick a cyclic generator u of Fˣ and extract ḡ of exact order m
  obtain ⟨u, hu_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  let N_F := orderOf u
  have hNF_pos : 0 < N_F := orderOf_pos u
  have hu_pow_all : ∀ x : Fˣ, ∃ k : ℕ, u ^ k = x := fun x => by
    have hmem : x ∈ Subgroup.zpowers u := hu_gen x
    rcases (mem_powers_iff_mem_zpowers (x := u)).mpr hmem with ⟨k, hk⟩
    exact ⟨k, hk⟩
  have hm_dvd_NF : m ∣ N_F := by
    let d := Nat.gcd m N_F
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left N_F hm
    have hroot_d : ∀ a ∈ L₀, a ∈ (X ^ d - 1 : F[X]).roots := by
      intro a ha
      have ha_m : a ^ m = 1 := hL₀_root a ha
      have ha_ne : a ≠ 0 := fun hz => by
        rw [hz, zero_pow hm.ne'] at ha_m; exact zero_ne_one ha_m
      obtain ⟨k, hk⟩ := hu_pow_all (Units.mk0 a ha_ne)
      have hukm : u ^ (k * m) = 1 := by
        rw [pow_mul, hk]
        ext; exact ha_m
      have hNF_dvd : N_F ∣ k * m := orderOf_dvd_of_pow_eq_one hukm
      have hNF_div_dvd : N_F / d ∣ k := by
        have hcop : Nat.Coprime (N_F / d) (m / d) := Nat.coprime_div_gcd_div_gcd hd_pos |>.symm
        have hdvd1 : N_F / d ∣ k * (m / d) := by
          have h1 : d * (N_F / d) ∣ d * (k * (m / d)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m N_F), ← mul_assoc, mul_comm d k,
              mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left m N_F)]
            exact hNF_dvd
          exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1
        exact hcop.dvd_of_dvd_mul_right hdvd1
      rcases hNF_div_dvd with ⟨q, hq⟩
      have had : a ^ d = 1 := by
        have h1 : (Units.mk0 a ha_ne) ^ d = 1 := by
          rw [← hk, ← pow_mul, hq, show N_F / d * q * d = N_F * q by
            rw [mul_assoc, mul_comm q d, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right m N_F)],
            pow_mul, pow_orderOf_eq_one, one_pow]
        exact congrArg Units.val h1
      rw [Polynomial.mem_roots]
      · simp [Polynomial.IsRoot.def, had]
      · exact (show (X ^ d - 1 : F[X]).Monic by
          simpa using Polynomial.monic_X_pow_sub_C (1 : F) hd_pos.ne').ne_zero
    have hsub : (L₀ : Multiset F) ≤ (X ^ d - 1 : F[X]).roots := by
      rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hL₀_nodup)]
      intro a ha
      exact hroot_d a ha
    have hle : m ≤ d := by
      calc m = L₀.length := hL₀_len.symm
        _ = (L₀ : Multiset F).card := (Multiset.coe_card L₀).symm
        _ ≤ (X ^ d - 1 : F[X]).roots.card := Multiset.card_le_card hsub
        _ ≤ (X ^ d - 1 : F[X]).natDegree := Polynomial.card_roots' _
        _ = d := by simpa using Polynomial.natDegree_X_pow_sub_C (n := d) (r := (1 : F))
    have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m N_F
    have hd_eq : d = m := le_antisymm (Nat.le_of_dvd hm hd_dvd_m) hle
    rw [← hd_eq]
    exact Nat.gcd_dvd_right m N_F
  let g_u : Fˣ := u ^ (N_F / m)
  let g_F : F := (g_u : F)
  have hgF_pow_m : g_F ^ m = 1 := by
    change ((u ^ (N_F / m) : Fˣ) : F) ^ m = 1
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel hm_dvd_NF, pow_orderOf_eq_one,
      Units.val_one]
  have hgF_prim : ∀ d : ℕ, 0 < d → d < m → g_F ^ d ≠ 1 := by
    intro d hd_pos hd_lt h1
    have h1u : g_u ^ d = 1 := Units.ext h1
    dsimp [g_u] at h1u
    rw [← pow_mul] at h1u
    have hdvd := orderOf_dvd_of_pow_eq_one h1u
    have hpos_q : 0 < N_F / m := Nat.div_pos (Nat.le_of_dvd hNF_pos hm_dvd_NF) hm
    have hlt : N_F / m * d < N_F := by
      calc N_F / m * d < N_F / m * m := Nat.mul_lt_mul_of_pos_left hd_lt hpos_q
        _ = N_F := Nat.div_mul_cancel hm_dvd_NF
    have hle := Nat.le_of_dvd (Nat.mul_pos hpos_q hd_pos) hdvd
    omega
  have hgF_gen : ∀ a ∈ L₀, ∃ j : ℕ, a = g_F ^ j := by
    intro a ha
    have ha_m : a ^ m = 1 := hL₀_root a ha
    have ha_ne : a ≠ 0 := fun hz => by
      rw [hz, zero_pow hm.ne'] at ha_m; exact zero_ne_one ha_m
    obtain ⟨k, hk⟩ := hu_pow_all (Units.mk0 a ha_ne)
    have hukm : u ^ (k * m) = 1 := by
      rw [pow_mul, hk]; ext; exact ha_m
    have hNF_dvd : N_F ∣ k * m := orderOf_dvd_of_pow_eq_one hukm
    have hdiv : N_F / m ∣ k := by
      have h1 : N_F / m * m ∣ k * m := by rwa [Nat.div_mul_cancel hm_dvd_NF]
      exact (Nat.mul_dvd_mul_iff_right hm).mp h1
    rcases hdiv with ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    have h2 : Units.mk0 a ha_ne = g_u ^ j := by
      dsimp [g_u]; rw [← pow_mul, hk]
    exact congrArg Units.val h2
  let ζ : S := τ g_F
  have hζ_pow_m : ζ ^ m = 1 := hτ_pow_m g_F hgF_pow_m
  have hζ_cycl : Polynomial.eval₂ (Int.castRingHom S) ζ (Polynomial.cyclotomic m ℤ) = 0 := by
    have hprod_int := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm (R := ℤ)
    have hev := congrArg (Polynomial.eval₂RingHom (Int.castRingHom S) ζ) hprod_int
    rw [map_prod, map_sub, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      hζ_pow_m, sub_self] at hev
    rw [← Finset.mul_prod_erase m.divisors _ (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩)] at hev
    have hunit_rest : IsUnit (∏ d ∈ m.divisors.erase m,
        Polynomial.eval₂RingHom (Int.castRingHom S) ζ (Polynomial.cyclotomic d ℤ)) := by
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun d hd => ?_
      apply isUnit_of_map_ne_zero hpM_zero hπ_ker hπ_surj
      have hd_mem := Finset.mem_of_mem_erase hd
      have hd_ne : d ≠ m := Finset.ne_of_mem_erase hd
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
      have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm hd_dvd) hd_ne
      change π (Polynomial.eval₂ (Int.castRingHom S) ζ (Polynomial.cyclotomic d ℤ)) ≠ 0
      rw [Polynomial.hom_eval₂]
      have hcomp_int : π.comp (Int.castRingHom S) = Int.castRingHom F := RingHom.ext_int _ _
      rw [hcomp_int, hτ_π]
      intro h0
      have hdvd_p : Polynomial.cyclotomic d ℤ ∣ X ^ d - 1 :=
        Polynomial.cyclotomic.dvd_X_pow_sub_one d ℤ
      rcases hdvd_p with ⟨q, hq⟩
      have hev2 := congrArg (Polynomial.eval₂RingHom (Int.castRingHom F) g_F) hq
      rw [map_sub, map_pow, map_one, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        h0, zero_mul, sub_eq_zero] at hev2
      exact hgF_prim d hd_pos hd_lt hev2
    rcases hunit_rest.exists_right_inv with ⟨uinv, huinv⟩
    simp only [Polynomial.coe_eval₂RingHom] at huinv
    have h1 := congrArg (· * uinv) hev
    rw [mul_assoc, huinv, mul_one, zero_mul] at h1
    exact h1
  have hζ_gen : ∀ ω ∈ roots, ∃ a : ℕ, ω = ζ ^ a := by
    intro ω hω
    rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
    rcases hgF_gen a ha with ⟨j, rfl⟩
    exact ⟨j, hτ_pow g_F j⟩
  have hroots_nodup : (roots.map π).Nodup := by
    dsimp [roots]
    rw [List.map_map]
    have hcomp_eq : (π ∘ τ) = id := funext hτ_π
    rw [hcomp_eq, List.map_id]
    exact hL₀_nodup
  exact ⟨F, inferInstance, inferInstance, inferInstance, ⟨{
    f := f
    hf_pos := hf_pos
    hcardF := hcardF
    h := h
    hh_monic := hh_monic
    hh_deg := hh_deg
    π := π
    hπ_surj := hπ_surj
    hπ_ker := hπ_ker
    hpM_zero := hpM_zero
    σ := σ
    hσ_mod := hσ_mod
    roots := roots
    hroots_len := by simp [roots, hL₀_len]
    hroots_mem := fun ω hω => by
      rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
      exact ⟨hτ_pow_m a (hL₀_root a ha), hτ_σ a⟩
    hroots_prod := hroots_prod
    hroots_nodup := hroots_nodup
    ζ := ζ
    hζ_cycl := hζ_cycl
    hζ_gen := hζ_gen
  }⟩⟩

/- ### Part 4: Local quotient cardinality bounds at `p = 2` and `p = 3` -/

private lemma card_S_quot_p_pow {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F) (e : ℕ) :
    let S := AdjoinRoot D.h
    Finite (S ⧸ Ideal.span {(p : S) ^ e}) ∧
      Nat.card (S ⧸ Ideal.span {(p : S) ^ e}) ∣ p ^ (D.f * e) := by
  intro S
  induction e with
  | zero =>
    have htop : Ideal.span ({(p : S) ^ 0} : Set S) = ⊤ := by
      rw [pow_zero]; exact Ideal.span_singleton_one
    have : Subsingleton (S ⧸ Ideal.span ({(p : S) ^ 0} : Set S)) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨Finite.of_subsingleton, by simp⟩
  | succ e ih =>
    have hfin1 : Finite (S ⧸ Ideal.span {(p : S)}) := by
      let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
        Ideal.Quotient.lift _ D.π (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          exact (D.hπ_ker x).mpr hx)
      have hinj : Function.Injective eF := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change D.π x = 0 at hz
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (D.hπ_ker x).mp hz
      exact Finite.of_injective eF hinj
    have hcard1 : Nat.card (S ⧸ Ideal.span {(p : S)}) = p ^ D.f := by
      let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
        Ideal.Quotient.lift _ D.π (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          exact (D.hπ_ker x).mpr hx)
      have hsurj : Function.Surjective eF := fun y => by
        obtain ⟨x, rfl⟩ := D.hπ_surj y
        exact ⟨Ideal.Quotient.mk _ x, rfl⟩
      have hinj : Function.Injective eF := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change D.π x = 0 at hz
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (D.hπ_ker x).mp hz
      rw [Nat.card_congr (Equiv.ofBijective eF ⟨hinj, hsurj⟩), D.hcardF]
    have hsup1 : Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S) ^ e} =
        Ideal.span {(p : S) ^ e} := by
      refine sup_eq_right.mpr ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow (p : S) (Nat.le_succ e)
    have hsup2 : Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S)} =
        Ideal.span {(p : S)} := by
      refine sup_eq_right.mpr ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd_pow_self (p : S) (Nat.succ_ne_zero e)
    have : Finite (S ⧸ (Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S) ^ e})) := by
      rw [hsup1]; exact ih.1
    have : Finite (S ⧸ (Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S)})) := by
      rw [hsup2]; exact hfin1
    have hmem : (p : S) ^ e * (p : S) ∈ Ideal.span {(p : S) ^ (e + 1)} := by
      rw [← pow_succ]; exact Ideal.subset_span rfl
    have ⟨hfin, hdvd⟩ := card_quotient_dvd_mul (Ideal.span {(p : S) ^ (e + 1)})
      ((p : S) ^ e) (p : S) hmem
    rw [hsup1, hsup2, hcard1] at hdvd
    refine ⟨hfin, hdvd.trans ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact mul_dvd_mul_right ih.2 (p ^ D.f)

/-- `Nat.card (S[X] ⧸ (I ⊔ span {C (p ^ e)}))` divides `p ^ (f * e * Φ.natDegree)` when monic `Φ ∈ I`. -/
private lemma card_poly_quot_monic_p_pow {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F)
    {I : Ideal (AdjoinRoot D.h)[X]} {Φ : (AdjoinRoot D.h)[X]} (hΦ : Φ.Monic) (hΦI : Φ ∈ I)
    (e : ℕ) (hpe : C ((p : AdjoinRoot D.h) ^ e) ∈ I) :
    Finite ((AdjoinRoot D.h)[X] ⧸ I) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸ I) ∣ p ^ (D.f * e * Φ.natDegree) := by
  let S := AdjoinRoot D.h
  have ⟨hfinSe, hdvdSe⟩ := card_S_quot_p_pow D e
  let S_e := S ⧸ Ideal.span {(p : S) ^ e}
  have : Finite S_e := hfinSe
  let mkSe : S →+* S_e := Ideal.Quotient.mk _
  let Φe : S_e[X] := Φ.map mkSe
  have hΦe_monic : Φe.Monic := hΦ.map mkSe
  have hΦe_deg : Φe.natDegree ≤ Φ.natDegree := Polynomial.natDegree_map_le
  -- Build surjective ring hom S_e[X] ⧸ span {Φe} →+* S[X] ⧸ I
  let baseToQ : S_e →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp Polynomial.C) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      change Ideal.Quotient.mk I (C ((p : S) ^ e * c)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ I hpe)
  let polyToQ : S_e[X] →+* S[X] ⧸ I :=
    Polynomial.eval₂RingHom baseToQ (Ideal.Quotient.mk I X)
  have hpolyToQ_map : ∀ g : S[X], polyToQ (g.map mkSe) = Ideal.Quotient.mk I g := by
    intro g
    dsimp [polyToQ]
    rw [Polynomial.eval₂_map]
    have hcomp : baseToQ.comp mkSe = (Ideal.Quotient.mk I).comp Polynomial.C :=
      RingHom.ext fun _ => rfl
    rw [hcomp]
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [Polynomial.eval₂_add, map_add, iha, ihb]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, ← map_pow, ← map_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
  have hkerΦ : ∀ g ∈ Ideal.span ({Φe} : Set S_e[X]), polyToQ g = 0 := by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    rw [map_mul, hpolyToQ_map Φ, Ideal.Quotient.eq_zero_iff_mem.mpr hΦI, zero_mul]
  let surjMap : S_e[X] ⧸ Ideal.span {Φe} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ polyToQ hkerΦ
  have hsurj : Function.Surjective surjMap := by
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (g.map mkSe), ?_⟩
    exact hpolyToQ_map g
  have ⟨hfinDom, hcardDom⟩ := card_adjoinRoot_monic hΦe_monic
  have : Finite (S_e[X] ⧸ Ideal.span {Φe}) := hfinDom
  refine ⟨Finite.of_surjective surjMap hsurj, ?_⟩
  have hdvd1 := AddSubgroup.card_dvd_of_surjective surjMap.toAddMonoidHom hsurj
  rw [hcardDom] at hdvd1
  refine hdvd1.trans ?_
  have hdvd2 : (Nat.card S_e) ^ Φe.natDegree ∣ (p ^ (D.f * e)) ^ Φe.natDegree :=
    pow_dvd_pow_of_dvd hdvdSe _
  rw [← pow_mul] at hdvd2
  exact hdvd2.trans (pow_dvd_pow p (Nat.mul_le_mul_left (D.f * e) hΦe_deg))

/-- If `C p ∈ I` and `Q ∈ I` satisfies `Q.map D.π = C u * ψ` with `u ≠ 0` and `ψ` monic in `F[X]`,
then `Nat.card (S[X] ⧸ I) ∣ p ^ (D.f * ψ.natDegree)`. -/
private lemma card_poly_quot_mod_p_of_monic {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F)
    {I : Ideal (AdjoinRoot D.h)[X]} (hpI : C (p : AdjoinRoot D.h) ∈ I)
    {Q : (AdjoinRoot D.h)[X]} (hQI : Q ∈ I) {u : F} (hu : u ≠ 0)
    {ψ : F[X]} (hψ : ψ.Monic) (hmap : Q.map D.π = C u * ψ) :
    Finite ((AdjoinRoot D.h)[X] ⧸ I) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸ I) ∣ p ^ (D.f * ψ.natDegree) := by
  let S := AdjoinRoot D.h
  let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
    Ideal.Quotient.lift _ D.π (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      exact (D.hπ_ker x).mpr hx)
  have heF_bij : Function.Bijective eF := by
    refine ⟨?_, fun y => by obtain ⟨x, rfl⟩ := D.hπ_surj y; exact ⟨Ideal.Quotient.mk _ x, rfl⟩⟩
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change D.π x = 0 at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (D.hπ_ker x).mp hz
  let invF : F →+* S ⧸ Ideal.span {(p : S)} := (RingEquiv.ofBijective eF heF_bij).symm.toRingHom
  let toQ_base : S ⧸ Ideal.span {(p : S)} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp Polynomial.C) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      change Ideal.Quotient.mk I (C ((p : S) * c)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ I hpI)
  let baseF : F →+* S[X] ⧸ I := toQ_base.comp invF
  have hbaseF_π : ∀ x : S, baseF (D.π x) = Ideal.Quotient.mk I (C x) := by
    intro x
    change toQ_base (invF (eF (Ideal.Quotient.mk _ x))) = Ideal.Quotient.mk I (C x)
    have hinv : invF (eF (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x := by
      let eqF := RingEquiv.ofBijective eF heF_bij
      change eqF.symm (eqF (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x
      exact eqF.symm_apply_apply _
    rw [hinv]
    rfl
  let polyF : F[X] →+* S[X] ⧸ I := Polynomial.eval₂RingHom baseF (Ideal.Quotient.mk I X)
  have hpolyF_map : ∀ g : S[X], polyF (g.map D.π) = Ideal.Quotient.mk I g := by
    intro g
    dsimp [polyF]
    rw [Polynomial.eval₂_map]
    have hcomp : baseF.comp D.π = (Ideal.Quotient.mk I).comp Polynomial.C :=
      RingHom.ext fun c => hbaseF_π c
    rw [hcomp]
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [Polynomial.eval₂_add, map_add, iha, ihb]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, ← map_pow, ← map_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
  have hpolyF_ψ : polyF ψ = 0 := by
    have h1 : polyF (C u * ψ) = 0 := by
      rw [← hmap, hpolyF_map Q, Ideal.Quotient.eq_zero_iff_mem.mpr hQI]
    have h2 : polyF (C u⁻¹ * (C u * ψ)) = 0 := by rw [map_mul, h1, mul_zero]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul] at h2
    exact h2
  let surjMap : F[X] ⧸ Ideal.span {ψ} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ polyF (fun g hg => by
      rw [Ideal.mem_span_singleton] at hg
      rcases hg with ⟨q, rfl⟩
      rw [map_mul, hpolyF_ψ, zero_mul])
  have hsurj : Function.Surjective surjMap := by
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ (g.map D.π), hpolyF_map g⟩
  have ⟨hfinDom, hcardDom⟩ := card_adjoinRoot_monic hψ
  have : Finite (F[X] ⧸ Ideal.span {ψ}) := hfinDom
  refine ⟨Finite.of_surjective surjMap hsurj, ?_⟩
  have hdvd1 := AddSubgroup.card_dvd_of_surjective surjMap.toAddMonoidHom hsurj
  rw [hcardDom, D.hcardF, ← pow_mul] at hdvd1
  exact hdvd1

/-- If `z ∈ I` is a unit in `A`, then `A ⧸ I` has cardinality `1`. -/
private lemma card_quot_eq_one_of_isUnit_mem {A : Type*} [CommRing A] {I : Ideal A}
    {z : A} (hz : z ∈ I) (hu : IsUnit z) :
    Finite (A ⧸ I) ∧ Nat.card (A ⧸ I) = 1 := by
  have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hz hu
  have : Subsingleton (A ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Finite.of_subsingleton, Nat.card_unique⟩

/-- General binomial linear expansion `(a + d * b) ^ m = a ^ m + m * a ^ (m - 1) * d * b + d ^ 2 * q`. -/
private lemma add_mul_pow_expand {A : Type*} [CommRing A] (a d b : A) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ q : A, (a + d * b) ^ m = a ^ m + (m : A) * a ^ (m - 1) * d * b + d ^ 2 * q := by
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases aeval_add_taylor (X ^ (n + 1) : A[X]) a (d * b) with ⟨q, hq⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.add_sub_cancel] at hq
  refine ⟨b ^ 2 * q, ?_⟩
  rw [hq]
  push_cast
  ring

/-- Helper: in `AdjoinRoot D.h` with `M ≥ 3`, `p ^ (a + 1) ∣ p ^ a * c` (for `a + 1 < M`) implies `p ∣ c`. -/
private lemma dvd_of_pow_mul_dvd {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (D : UnramifiedData p M m F)
    {a : ℕ} (ha : a + 1 < M) {c : AdjoinRoot D.h}
    (h : (p : AdjoinRoot D.h) ^ (a + 1) ∣ (p : AdjoinRoot D.h) ^ a * c) :
    (p : AdjoinRoot D.h) ∣ c := by
  let S := AdjoinRoot D.h
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  rcases h with ⟨d, hd⟩
  have hzero : (p : S) ^ a * (c - (p : S) * d) = 0 := by
    linear_combination hd
  -- Use pbS basis of S over ZMod (p ^ M)
  let pb := AdjoinRoot.powerBasis' D.hh_monic
  have hcoord : ∀ i : Fin pb.dim, (p : ZMod (p ^ M)) ^ a * pb.basis.equivFun (c - (p : S) * d) i = 0 := by
    intro i
    have hsmul : ((p : ZMod (p ^ M)) ^ a) • (c - (p : S) * d) = 0 := by
      rw [Algebra.smul_def, map_pow, map_natCast]
      exact hzero
    have hmap := congrArg (fun x => pb.basis.equivFun x i) hsmul
    rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hmap
    exact hmap
  -- In ZMod (p ^ M), p ^ a * z = 0 implies p ^ (M - a) ∣ z.val, hence p ∣ z.val since M - a ≥ 2!
  have hp_dvd_diff : (p : S) ∣ c - (p : S) * d := by
    rw [← pb.basis.sum_equivFun (c - (p : S) * d)]
    refine Finset.dvd_sum fun i _ => ?_
    let z : ZMod (p ^ M) := pb.basis.equivFun (c - (p : S) * d) i
    have hz : (p : ZMod (p ^ M)) ^ a * z = 0 := hcoord i
    have hz_val : p ^ M ∣ p ^ a * z.val := by
      have h1 : ((p ^ a * z.val : ℕ) : ZMod (p ^ M)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
        exact hz
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hpowM : p ^ M = p ^ a * p ^ (M - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hppos : 0 < p ^ a := pow_pos hp.pos a
    have hz_val' : p ^ a * p ^ (M - a) ∣ p ^ a * z.val :=
      (dvd_of_eq hpowM.symm).trans hz_val
    have hdiv : p ^ (M - a) ∣ z.val := (Nat.mul_dvd_mul_iff_left hppos).mp hz_val'
    have hp_dvd_z : p ∣ z.val := (dvd_pow_self p (by omega : M - a ≠ 0)).trans hdiv
    rcases hp_dvd_z with ⟨t, ht⟩
    have hz_eq : z = (p : ZMod (p ^ M)) * (t : ZMod (p ^ M)) := by
      have h1 : (z.val : ZMod (p ^ M)) = z := ZMod.natCast_zmod_val z
      rw [← h1, ht, Nat.cast_mul]
    rw [show z • pb.basis i = (p : S) * ((t : ZMod (p ^ M)) • pb.basis i) by
      rw [hz_eq, mul_smul, Algebra.smul_def, map_natCast]]
    exact dvd_mul_right _ _
  rcases hp_dvd_diff with ⟨e, he⟩
  refine ⟨d + e, ?_⟩
  linear_combination he

/-- Variable change `X ↦ C ω * X` turns `X ^ (p ^ k) - C (ω ^ (p ^ k))` into `X ^ (p ^ k) - 1`. -/
private lemma card_change_var_omega {S : Type*} [CommRing S] {ω : S} (hω : IsUnit ω)
    (pk N : ℕ) :
    let I₁ : Ideal S[X] :=
      Ideal.span {X ^ pk - C (ω ^ pk), (X + 1) ^ N - 1, (X - 1) ^ N - 1}
    let I₂ : Ideal S[X] :=
      Ideal.span {X ^ pk - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    (Finite (S[X] ⧸ I₂) → Finite (S[X] ⧸ I₁)) ∧
      Nat.card (S[X] ⧸ I₁) = Nat.card (S[X] ⧸ I₂) := by
  intro I₁ I₂
  rcases hω.exists_right_inv with ⟨ω', hω'⟩
  have hω'_left : ω' * ω = 1 := by rw [mul_comm]; exact hω'
  let fwd : S[X] →+* S[X] := Polynomial.eval₂RingHom C (C ω * X)
  let bwd : S[X] →+* S[X] := Polynomial.eval₂RingHom C (C ω' * X)
  have hfb : ∀ g : S[X], fwd (bwd g) = g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n a =>
      dsimp [fwd, bwd]
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [← mul_assoc, ← map_mul, hω'_left, map_one, one_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hbf : ∀ g : S[X], bwd (fwd g) = g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n a =>
      dsimp [fwd, bwd]
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [← mul_assoc, ← map_mul, hω', map_one, one_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hfwd_mem : ∀ g ∈ I₁, fwd g ∈ I₂ := by
    have hle : I₁.map fwd ≤ I₂ := by
      dsimp [I₁]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have h1 : fwd (X ^ pk - C (ω ^ pk)) = C (ω ^ pk) * (X ^ pk - 1) := by
          dsimp [fwd]
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
            mul_pow, ← map_pow]
          ring
        rw [h1]
        exact Ideal.mul_mem_left I₂ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have h1 : fwd ((X + 1) ^ N - 1) = (C ω * X + 1) ^ N - 1 := by
          dsimp [fwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
            Polynomial.eval₂_one, Polynomial.eval₂_X]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have h1 : fwd ((X - 1) ^ N - 1) = (C ω * X - 1) ^ N - 1 := by
          dsimp [fwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_one,
            Polynomial.eval₂_X]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact fun g hg => hle (Ideal.mem_map_of_mem fwd hg)
  have hbwd_mem : ∀ g ∈ I₂, bwd g ∈ I₁ := by
    have hle : I₂.map bwd ≤ I₁ := by
      dsimp [I₂]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have h1 : bwd (X ^ pk - 1) = C (ω' ^ pk) * (X ^ pk - C (ω ^ pk)) := by
          dsimp [bwd]
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
            mul_pow, ← map_pow]
          have hinv : C (ω' ^ pk) * C (ω ^ pk) = (1 : S[X]) := by
            rw [← map_mul, ← mul_pow, hω'_left, one_pow, map_one]
          linear_combination hinv
        rw [h1]
        exact Ideal.mul_mem_left I₁ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have h1 : bwd ((C ω * X + 1) ^ N - 1) = (X + 1) ^ N - 1 := by
          dsimp [bwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
            Polynomial.eval₂_mul, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [← mul_assoc, ← map_mul, hω', map_one, one_mul]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have h1 : bwd ((C ω * X - 1) ^ N - 1) = (X - 1) ^ N - 1 := by
          dsimp [bwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
            Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [← mul_assoc, ← map_mul, hω', map_one, one_mul]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact fun g hg => hle (Ideal.mem_map_of_mem bwd hg)
  let qFwd : S[X] ⧸ I₁ →+* S[X] ⧸ I₂ :=
    Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp fwd) (fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hfwd_mem g hg))
  let qBwd : S[X] ⧸ I₂ →+* S[X] ⧸ I₁ :=
    Ideal.Quotient.lift I₂ ((Ideal.Quotient.mk I₁).comp bwd) (fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hbwd_mem g hg))
  let eqv : (S[X] ⧸ I₁) ≃ (S[X] ⧸ I₂) :=
    { toFun := qFwd
      invFun := qBwd
      left_inv := fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I₁ (bwd (fwd g)) = Ideal.Quotient.mk I₁ g
        rw [hbf g]
      right_inv := fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I₂ (fwd (bwd g)) = Ideal.Quotient.mk I₂ g
        rw [hfb g] }
  exact ⟨fun _ => Finite.of_equiv _ eqv.symm, Nat.card_congr eqv⟩

/- ### Part 4: Odd-prime lifting, cyclotomic Vandermonde norm bound, and `r = 0` layer -/

/-- In a ring where `p ^ M = 0` for an odd prime `p ≥ 3`, if `p ∣ z`, then
`(1 + z) ^ (p ^ j) - 1 = p ^ j * u * z` for a unit `u`. -/
private lemma lift_odd_prime_pow {A : Type*} [CommRing A] {p M : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpM : (p : A) ^ M = 0) :
    ∀ (j : ℕ) {z : A}, (p : A) ∣ z → ∃ u : A, IsUnit u ∧ (1 + z) ^ (p ^ j) - 1 = p ^ j * u * z
  | 0, z, _ => ⟨1, isUnit_one, by ring⟩
  | j + 1, z, hz => by
    obtain ⟨u, hu, heq⟩ := lift_odd_prime_pow hp hp3 hpM j hz
    let w : A := (1 + z) ^ (p ^ j) - 1
    have hw : (1 + z) ^ (p ^ j) = 1 + w := by dsimp [w]; ring
    have hwp : (p : A) ∣ w := by
      rw [show w = p ^ j * u * z from heq]
      exact dvd_mul_of_dvd_right hz _
    rcases hwp with ⟨c, hc⟩
    -- Expand (1 + w)^p - 1 = w * (p + p^2 * rest)
    have hstep : ∃ r : A, (1 + w) ^ p - 1 = (p : A) * (1 + (p : A) * r) * w := by
      have hbin : (1 + w) ^ p - 1 = ∑ i ∈ Finset.Ico 1 (p + 1), (Nat.choose p i : A) * w ^ i := by
        rw [add_comm 1 w, add_pow, Finset.sum_range_succ']
        simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_comm 1 i, mul_comm]
      have hsplit : ∑ i ∈ Finset.Ico 1 (p + 1), (Nat.choose p i : A) * w ^ i =
          (p : A) * w + (∑ i ∈ Finset.Ico 2 p, (Nat.choose p i : A) * w ^ i) + w ^ p := by
        have h1 : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have h2 : Finset.Ico 1 p = insert 1 (Finset.Ico 2 p) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_one_right, pow_one]
        ring
      have hmid_dvd : (p : A) ^ 2 * w ∣ ∑ i ∈ Finset.Ico 2 p, (Nat.choose p i : A) * w ^ i := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hch : p ∣ Nat.choose p i := hp.dvd_choose_self (by omega) hi.2
        rcases hch with ⟨q, hq⟩
        have hwi : w ^ i = w * w ^ (i - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
        have hwi1 : w ^ (i - 1) = (p : A) * (c * w ^ (i - 2)) := by
          rw [show i - 1 = (i - 2) + 1 by omega, pow_succ', hc]
          ring
        refine ⟨(q : A) * (c * w ^ (i - 2)), ?_⟩
        rw [hq, Nat.cast_mul, hwi, hwi1]
        ring
      have htop_dvd : (p : A) ^ 2 * w ∣ w ^ p := by
        have hwp1 : w ^ p = w * w ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        have hwp2 : w ^ (p - 1) = (p : A) ^ 2 * (c ^ 2 * w ^ (p - 3)) := by
          have hexp : p - 1 = 2 + (p - 3) := by omega
          rw [hexp, pow_add, hc, mul_pow]
          ring
        refine ⟨c ^ 2 * w ^ (p - 3), ?_⟩
        rw [hwp1, hwp2]
        ring
      rcases dvd_add hmid_dvd htop_dvd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hbin, hsplit]
      linear_combination hr
    rcases hstep with ⟨r, hr⟩
    have hunit : IsUnit (1 + (p : A) * r) :=
      isUnit_of_one_sub_dvd hpM ⟨-r, by ring⟩
    refine ⟨(1 + (p : A) * r) * u, hunit.mul hu, ?_⟩
    rw [pow_succ p j, pow_mul, hw, hr, show w = p ^ j * u * z from heq]
    ring

/-- Every `m`-th root of unity in `S` belongs to `D.roots`. -/
private lemma mem_roots_of_pow_eq_one {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hm : 0 < m) (hpm : ¬ p ∣ m) (D : UnramifiedData p M m F) {x : AdjoinRoot D.h}
    (hx : x ^ m = 1) : x ∈ D.roots := by
  let S := AdjoinRoot D.h
  have hev : (D.roots.map (fun ω => x - ω)).prod = 0 := by
    have h1 := congrArg (Polynomial.eval x) D.hroots_prod
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hx,
      sub_self, Polynomial.eval_list_prod, List.map_map] at h1
    have hmap : D.roots.map (Polynomial.eval x ∘ fun ω => X - C ω) =
        D.roots.map (fun ω => x - ω) := by
      refine List.map_congr_left fun ω _ => ?_
      simp
    rwa [hmap] at h1
  have hπ_prod : (D.roots.map (fun ω => D.π x - D.π ω)).prod = 0 := by
    have h1 := congrArg D.π hev
    rw [map_list_prod, List.map_map, map_zero] at h1
    have hmap : D.roots.map (D.π ∘ fun ω => x - ω) =
        D.roots.map (fun ω => D.π x - D.π ω) := by
      refine List.map_congr_left fun ω _ => ?_
      simp
    rwa [hmap] at h1
  rw [List.prod_eq_zero_iff, List.mem_map] at hπ_prod
  rcases hπ_prod with ⟨ω, hω, hπeq⟩
  have hπx : D.π x = D.π ω := sub_eq_zero.mp hπeq
  have hωm : ω ^ m = 1 := (D.hroots_mem ω hω).1
  have hdiff_mul : (x - ω) * (∑ j ∈ Finset.range m, x ^ j * ω ^ (m - 1 - j)) = 0 := by
    have hgeom : (x - ω) * (∑ j ∈ Finset.range m, x ^ j * ω ^ (m - 1 - j)) = x ^ m - ω ^ m := by
      simpa [mul_comm] using geom_sum₂_mul x ω m
    rw [hgeom, hx, hωm, sub_self]
  have hsum_unit : IsUnit (∑ j ∈ Finset.range m, x ^ j * ω ^ (m - 1 - j)) := by
    apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range m,
        D.π (x ^ j * ω ^ (m - 1 - j)) = (D.π ω) ^ (m - 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [map_mul, map_pow, map_pow, hπx, ← pow_add, show j + (m - 1 - j) = m - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmF : (m : F) ≠ 0 := fun h0 => hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
    have hω0 : D.π ω ≠ 0 := by
      intro hz
      have := congrArg D.π hωm
      rw [map_pow, hz, zero_pow hm.ne', map_one] at this
      exact zero_ne_one this
    exact mul_ne_zero hmF (pow_ne_zero _ hω0)
  rcases hsum_unit.exists_right_inv with ⟨u, hu⟩
  have hzero : x - ω = 0 := by
    have h1 := congrArg (· * u) hdiff_mul
    rw [mul_assoc, hu, mul_one, zero_mul] at h1
    exact h1
  rwa [sub_eq_zero.mp hzero]

/-- Vandermonde determinant norm bound on `ℤ[X] / (Φ_m)`:
for `s ∈ {1, -1}` and `a, b : ℕ` such that `z^a + s - z^b ≠ 0` for every primitive `m`-th root
`z ∈ ℂ`, there exist a nonzero integer `R₀` with `R₀.natAbs ≤ 3 ^ m` and `H ∈ AdjoinRoot (Φ_m)`
satisfying `(X^a + C s - X^b) * H = R₀` in `AdjoinRoot (Φ_m)`. -/
private lemma cyclotomic_norm_bound {m : ℕ} (hm : 0 < m) (a b : ℕ) (s : ℤ)
    (hs : s = 1 ∨ s = -1)
    (hne : ∀ z : ℂ, IsPrimitiveRoot z m → z ^ a + (s : ℂ) - z ^ b ≠ 0) :
    ∃ (R₀ : ℤ) (H : ℤ[X]), R₀ ≠ 0 ∧ R₀.natAbs ≤ 3 ^ m ∧
      AdjoinRoot.mk (Polynomial.cyclotomic m ℤ) ((X ^ a + C s - X ^ b) * H) =
        AdjoinRoot.of (Polynomial.cyclotomic m ℤ) R₀ := by
  let Φ : ℤ[X] := Polynomial.cyclotomic m ℤ
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic m ℤ
  let A := AdjoinRoot Φ
  let pb := AdjoinRoot.powerBasis' hΦ_monic
  let n : ℕ := pb.dim
  have hn_eq : n = Nat.totient m := by
    dsimp [n, pb]
    rw [AdjoinRoot.powerBasis'_dim hΦ_monic]
    exact Polynomial.natDegree_cyclotomic m ℤ
  have hn_le : n ≤ m := hn_eq.le.trans (Nat.totient_le m)
  let G : ℤ[X] := X ^ a + C s - X ^ b
  let g : A := AdjoinRoot.mk Φ G
  let L : A →ₗ[ℤ] A := LinearMap.mulLeft ℤ g
  let M_L : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix pb.basis pb.basis L
  let R₀ : ℤ := M_L.det
  -- Step 1: Adjugate gives h : A with g * h = (R₀ : A)
  let hA : A := pb.basis.equivFun.symm (M_L.adjugate.mulVec (pb.basis.equivFun 1))
  have hgh : g * hA = AdjoinRoot.of Φ R₀ := by
    have hLh : L hA = R₀ • (1 : A) := by
      apply pb.basis.equivFun.injective
      have h1 : pb.basis.equivFun (L hA) = M_L.mulVec (pb.basis.equivFun hA) := by
        simpa [M_L] using (LinearMap.toMatrix_mulVec_repr pb.basis pb.basis L hA).symm
      rw [h1]
      have h2 : pb.basis.equivFun hA = M_L.adjugate.mulVec (pb.basis.equivFun 1) := by
        dsimp [hA]; exact LinearEquiv.apply_symm_apply _ _
      rw [h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        map_smul]
    change L hA = AdjoinRoot.of Φ R₀
    rw [hLh, Algebra.smul_def, mul_one]
    rfl
  obtain ⟨H, hH⟩ := AdjoinRoot.mk_surjective hA
  -- Step 2: Complex Vandermonde diagonalization shows (R₀ : ℂ) = ∏ i, (z_i^a + s - z_i^b)
  let Φ_C : ℂ[X] := Φ.map (Int.castRingHom ℂ)
  have hΦC_eq : Φ_C = Polynomial.cyclotomic m ℂ := Polynomial.map_cyclotomic m (Int.castRingHom ℂ)
  have hΦC_splits : Φ_C.Splits := IsAlgClosed.splits Φ_C
  have hΦC_sep : Φ_C.Separable := by
    have hdvd : Φ_C ∣ (X ^ m - 1 : ℂ[X]) := by
      rw [hΦC_eq]; exact Polynomial.cyclotomic.dvd_X_pow_sub_one m ℂ
    have hXm_sep : (X ^ m - 1 : ℂ[X]).Separable := by
      rw [Polynomial.Separable]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      refine ⟨-1, C (m : ℂ)⁻¹ * X, ?_⟩
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
      have hXm : X * X ^ (m - 1) = (X ^ m : ℂ[X]) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      calc -1 * (X ^ m - 1) + C (m : ℂ)⁻¹ * X * (C (m : ℂ) * X ^ (m - 1))
          = -X ^ m + 1 + C ((m : ℂ)⁻¹ * (m : ℂ)) * (X * X ^ (m - 1)) := by rw [map_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hmC, map_one, hXm]; ring
    exact hXm_sep.of_dvd hdvd
  have hΦC_nodup : Φ_C.roots.Nodup := Polynomial.nodup_roots hΦC_sep
  have hΦC_card : Φ_C.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hΦC_splits, hΦC_eq,
      Polynomial.natDegree_cyclotomic, hn_eq]
  obtain ⟨L_C, hL_C⟩ := Quotient.exists_rep Φ_C.roots
  have hLC_coe : (L_C : Multiset ℂ) = Φ_C.roots := hL_C
  have hLC_nodup : L_C.Nodup := by rw [← Multiset.coe_nodup, hLC_coe]; exact hΦC_nodup
  have hLC_len : L_C.length = n := by rw [← Multiset.coe_card, hLC_coe]; exact hΦC_card
  let z : Fin n → ℂ := fun i => L_C.get (i.cast hLC_len.symm)
  have hz_inj : Function.Injective z := by
    intro i j hij
    have h1 := (List.nodup_iff_injective_get.mp hLC_nodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hz_prim : ∀ i : Fin n, IsPrimitiveRoot (z i) m := by
    intro i
    have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
    have hmem : z i ∈ Φ_C.roots := by
      rw [← hLC_coe]; exact List.get_mem L_C _
    have hroot : Φ_C.IsRoot (z i) := Polynomial.isRoot_of_mem_roots hmem
    rw [hΦC_eq] at hroot
    exact (Polynomial.isRoot_cyclotomic_iff (n := m) (μ := z i)).mp hroot
  have hz_eval : ∀ i : Fin n, Polynomial.eval₂ (Int.castRingHom ℂ) (z i) Φ = 0 := by
    intro i
    have hmem : z i ∈ Φ_C.roots := by rw [← hLC_coe]; exact List.get_mem L_C _
    have hroot : Φ_C.IsRoot (z i) := Polynomial.isRoot_of_mem_roots hmem
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
  let ev : Fin n → (A →+* ℂ) := fun i => AdjoinRoot.lift (Int.castRingHom ℂ) (z i) (hz_eval i)
  have hev_root : ∀ i : Fin n, ev i (AdjoinRoot.root Φ) = z i := fun i =>
    AdjoinRoot.lift_root (hz_eval i)
  have hev_g : ∀ i : Fin n, ev i g = (z i) ^ a + (s : ℂ) - (z i) ^ b := by
    intro i
    dsimp [ev, g, G]
    rw [AdjoinRoot.lift_mk, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rfl
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde z
  let M_C : Matrix (Fin n) (Fin n) ℂ := M_L.map (Int.castRingHom ℂ)
  have hVM : V * M_C = Matrix.diagonal (fun i => ev i g) * V := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have hV : ∀ a b : Fin n, V a b = (z a) ^ (b : ℕ) := fun a b => Matrix.vandermonde_apply z a b
    have hMC : ∀ a b : Fin n, M_C a b = (M_L a b : ℂ) := fun _ _ => Matrix.map_apply
    simp only [hV, hMC]
    have hcol : g * pb.basis j = ∑ k : Fin n, (M_L k j) • pb.basis k := by
      have h1 := pb.basis.sum_equivFun (L (pb.basis j))
      change L (pb.basis j) = _
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmk : M_L k j = pb.basis.equivFun (L (pb.basis j)) k :=
        LinearMap.toMatrix_apply pb.basis pb.basis L k j
      rw [hmk]
    have hmap := congrArg (ev i) hcol
    rw [map_mul, map_sum] at hmap
    have hbas : ∀ k : Fin n, ev i (pb.basis k) = (z i) ^ (k : ℕ) := by
      intro k
      rw [pb.basis_eq_pow, map_pow]
      change (ev i (AdjoinRoot.root Φ)) ^ (k : ℕ) = _
      rw [hev_root]
    rw [hbas j] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, hbas k, mul_comm]
  have hVdet_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hz_inj h))
  have hdet_eq : (R₀ : ℂ) = ∏ i : Fin n, ((z i) ^ a + (s : ℂ) - (z i) ^ b) := by
    have h1 := congrArg Matrix.det hVM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
    have hMC_det : M_C.det = (R₀ : ℂ) := by
      change ((Int.castRingHom ℂ).mapMatrix M_L).det = (Int.castRingHom ℂ) M_L.det
      exact (RingHom.map_det (Int.castRingHom ℂ) M_L).symm
    rw [hMC_det] at h1
    have h2 : (R₀ : ℂ) = ∏ i : Fin n, ev i g := by
      apply mul_right_cancel₀ hVdet_ne
      rw [mul_comm, h1]
    rw [h2]
    exact Finset.prod_congr rfl fun i _ => hev_g i
  have hR₀_ne : R₀ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdet_eq
    have hne_prod : (∏ i : Fin n, ((z i) ^ a + (s : ℂ) - (z i) ^ b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hne (z i) (hz_prim i)
    exact hne_prod hdet_eq.symm
  have hR₀_le : R₀.natAbs ≤ 3 ^ m := by
    have hnorm : ‖(R₀ : ℂ)‖ ≤ (3 : ℝ) ^ m := by
      rw [hdet_eq, norm_prod]
      have hterm : ∀ i : Fin n, ‖(z i) ^ a + (s : ℂ) - (z i) ^ b‖ ≤ 3 := by
        intro i
        have hzi1 : ‖z i‖ = 1 :=
          Complex.norm_eq_one_of_pow_eq_one (hz_prim i).pow_eq_one hm.ne'
        have hs1 : ‖(s : ℂ)‖ = 1 := by
          rcases hs with rfl | rfl <;> simp
        calc ‖(z i) ^ a + (s : ℂ) - (z i) ^ b‖
            ≤ ‖(z i) ^ a + (s : ℂ)‖ + ‖(z i) ^ b‖ := norm_sub_le _ _
          _ ≤ (‖(z i) ^ a‖ + ‖(s : ℂ)‖) + ‖(z i) ^ b‖ := by gcongr; exact norm_add_le _ _
          _ = 3 := by rw [norm_pow, norm_pow, hzi1, hs1]; norm_num
      calc ∏ i : Fin n, ‖(z i) ^ a + (s : ℂ) - (z i) ^ b‖
          ≤ ∏ _i : Fin n, (3 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hterm i)
        _ = (3 : ℝ) ^ n := by simp
        _ ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hn_le
    have hnat : (R₀.natAbs : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by
      simpa [Complex.norm_intCast, Int.cast_abs] using hnorm
    exact_mod_cast hnat
  refine ⟨R₀, H, hR₀_ne, hR₀_le, ?_⟩
  rw [map_mul, hH]
  exact hgh

/-- Complex root dichotomy for `z^a ± 1 - z^b ≠ 0` on primitive `m`-th roots of unity. -/
private lemma primitive_root_dichotomy {m : ℕ} (hm : 0 < m) (a : ℕ) :
    (∀ (b : ℕ) (z : ℂ), IsPrimitiveRoot z m → z ^ a + 1 - z ^ b ≠ 0) ∨
    (∀ (b : ℕ) (z : ℂ), IsPrimitiveRoot z m → z ^ a - 1 - z ^ b ≠ 0) := by
  by_cases h3 : m ∣ 3 * a ∧ ¬ m ∣ a
  · right
    intro b z hz h0
    have hw3 : (z ^ a) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm]; exact (hz.pow_eq_one_iff_dvd (3 * a)).mpr h3.1
    have hw1 : z ^ a ≠ 1 := fun h1 => h3.2 ((hz.pow_eq_one_iff_dvd a).mp h1)
    have hquad : (z ^ a) ^ 2 + z ^ a + 1 = 0 := by
      have hfac : (z ^ a - 1) * ((z ^ a) ^ 2 + z ^ a + 1) = 0 := by
        linear_combination hw3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
    have hnorm_a : Complex.normSq (z ^ a) = 1 := by
      have h1 : ‖z ^ a‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have hre : (z ^ a).re = -1 / 2 := by
      have him := congrArg Complex.im hquad
      have hre_q := congrArg Complex.re hquad
      simp only [Complex.add_im, Complex.mul_im, sq, Complex.one_im, Complex.zero_im,
        Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at him hre_q
      have hns : (z ^ a).re * (z ^ a).re + (z ^ a).im * (z ^ a).im = 1 := by
        simpa [Complex.normSq_apply] using hnorm_a
      by_cases hi0 : (z ^ a).im = 0
      · rw [hi0] at hns hre_q
        nlinarith
      · have hfac : (2 * (z ^ a).re + 1) * (z ^ a).im = 0 := by linarith
        have h2re : 2 * (z ^ a).re + 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hi0
        linarith
    have hnorm_b : Complex.normSq (z ^ b) = 1 := by
      have h1 : ‖z ^ b‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have heq : z ^ a - 1 = z ^ b := sub_eq_zero.mp h0
    have hns_sub : Complex.normSq (z ^ a - 1) = 3 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      have hns : (z ^ a).re * (z ^ a).re + (z ^ a).im * (z ^ a).im = 1 := by
        simpa [Complex.normSq_apply] using hnorm_a
      linarith
    rw [heq, hnorm_b] at hns_sub
    norm_num at hns_sub
  · left
    intro b z hz h0
    have heq : z ^ a + 1 = z ^ b := sub_eq_zero.mp h0
    have hnorm_a : Complex.normSq (z ^ a) = 1 := by
      have h1 : ‖z ^ a‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have hnorm_b : Complex.normSq (z ^ b) = 1 := by
      have h1 : ‖z ^ b‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have hns_add : Complex.normSq (z ^ a + 1) = 1 := by rw [heq, hnorm_b]
    rw [Complex.normSq_apply] at hns_add hnorm_a
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at hns_add
    have hre : (z ^ a).re = -1 / 2 := by linarith
    have him2 : (z ^ a).im * (z ^ a).im = 3 / 4 := by nlinarith
    have hquad : (z ^ a) ^ 2 + z ^ a + 1 = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, sq, Complex.mul_re, Complex.one_re, Complex.zero_re]
        linarith
      · simp only [Complex.add_im, sq, Complex.mul_im, Complex.one_im, Complex.zero_im]
        nlinarith
    have hw3 : (z ^ a) ^ 3 = 1 := by linear_combination (z ^ a - 1) * hquad
    have hdvd3 : m ∣ 3 * a := by
      rw [← hz.pow_eq_one_iff_dvd, mul_comm, pow_mul]; exact hw3
    have hndvd : ¬ m ∣ a := by
      intro hd
      have h1 : z ^ a = 1 := (hz.pow_eq_one_iff_dvd a).mpr hd
      rw [h1, Complex.one_re] at hre
      norm_num at hre
    exact h3 ⟨hdvd3, hndvd⟩

/-- The mod-`p` Fermat quotient polynomial `H_p(T) = ∑_{j=1}^{p-1} (C(p, j) / p) * T ^ j` in `F[X]`. -/
private noncomputable def fermatQuotPoly (p : ℕ) (F : Type) [Field F] : F[X] :=
  ∑ j ∈ Finset.Ico 1 p, C ((Nat.choose p j / p : ℕ) : F) * X ^ j

/-- `fermatQuotPoly p F` is nonzero and has degree at most `p - 1`. -/
private lemma fermatQuotPoly_ne_zero_and_deg {p : ℕ} {F : Type} [Field F] [CharP F p]
    (hp : p.Prime) :
    fermatQuotPoly p F ≠ 0 ∧ (fermatQuotPoly p F).natDegree ≤ p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_⟩
  · intro h0
    have hc1 := congrArg (fun P : F[X] => P.coeff 1) h0
    dsimp [fermatQuotPoly] at hc1
    rw [Polynomial.finsetSum_coeff] at hc1
    have hsum : ∑ j ∈ Finset.Ico 1 p, (C ((Nat.choose p j / p : ℕ) : F) * X ^ j).coeff 1 = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right, Nat.div_self hp.pos]
      · intro j hj hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩) hnot
    rw [hsum] at hc1
    exact one_ne_zero hc1
  · dsimp [fermatQuotPoly]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    calc (C ((Nat.choose p j / p : ℕ) : F) * X ^ j).natDegree
        ≤ (C ((Nat.choose p j / p : ℕ) : F)).natDegree + (X ^ j).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ p - 1 := by omega

/-- Regular `r = 0` bound: if `(fermatQuotPoly p F).eval (D.π ω) ≠ 0`, then
`Nat.card (S[X] ⧸ (I_ω ⊔ span {X - 1})) ∣ p ^ (D.f * (k + 1))`. -/
private lemma bound_p_zero_regular {p M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 3 ≤ M) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h}
    (hωσ : D.σ ω = ω ^ p)
    (hH : (fermatQuotPoly p F).eval (D.π ω) ≠ 0) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∣ p ^ (D.f * (k + 1)) := by
  intro S N I_ω
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  have hpowF : ∀ x : F, x ^ (p ^ D.f) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (pow_ne_zero D.f hp.ne_zero)]
    · have h1 : x ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      have hpos : 1 ≤ p ^ D.f := Nat.one_le_pow D.f p hp.pos
      rw [show x ^ (p ^ D.f) = x ^ (p ^ D.f - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hpos],
        ← D.hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (x : F), x ^ (p ^ (D.f * n)) = x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  let J := I_ω ⊔ Ideal.span {X - 1}
  have hX1 : (X - 1 : S[X]) ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hmon : (X - 1 : S[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : S)
  have hdeg : (X - 1 : S[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : S)
  have hp_mem : C ((ω + 1) ^ N - 1) ∈ J := by
    have hdvd : (X - 1 : S[X]) ∣ ((C ω * X + 1) ^ N - 1) - C ((ω + 1) ^ N - 1) := by
      rw [show (X - 1 : S[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    rcases hdvd with ⟨q, hq⟩
    have h1 : C ((ω + 1) ^ N - 1) = ((C ω * X + 1) ^ N - 1) - (X - 1) * q := by
      linear_combination -hq
    rw [h1]
    exact Ideal.sub_mem J
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (Ideal.mul_mem_right q J hX1)
  by_cases hunit_case : (D.π ω + 1) ^ m ≠ 1
  · have hne : D.π ((ω + 1) ^ N - 1) ≠ 0 := by
      simp only [map_sub, map_pow, map_add, map_one, sub_ne_zero]
      dsimp [N]
      rw [mul_comm, pow_mul]
      intro h1
      have h2 : ((D.π ω + 1) ^ m - 1) ^ (p ^ k) = 0 := by
        have hadd := add_pow_prime_pow_mod_p hp k ((D.π ω + 1) ^ m) (-1)
        rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd
        have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
        have hneg : (-1 : F) ^ (p ^ k) = -1 := hodd.neg_one_pow
        rw [show (D.π ω + 1) ^ m - 1 = (D.π ω + 1) ^ m + (-1) by ring, hadd, h1, hneg]
        ring
      exact hunit_case (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
    have hu : IsUnit (C ((ω + 1) ^ N - 1) : S[X]) :=
      (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hne).map C
    have ⟨hfin, hcard⟩ := card_quot_eq_one_of_isUnit_mem hp_mem hu
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  · push Not at hunit_case
    have hpdvd : (p : S) ∣ (ω + 1) ^ m - 1 := by
      rw [← D.hπ_ker]
      simp only [map_sub, map_pow, map_add, map_one, hunit_case, sub_self]
    rcases hpdvd with ⟨t, ht⟩
    have ht_ne : D.π t ≠ 0 := by
      intro ht0
      have hpt : (p : S) ∣ t := (D.hπ_ker t).mp ht0
      rcases hpt with ⟨t', ht'⟩
      have hp2_pow : (p : S) ^ 2 ∣ (ω + 1) ^ m - 1 := ⟨t', by rw [ht, ht']; ring⟩
      let η : S := (ω + 1) ^ (p ^ (D.f * M))
      have hη_π : D.π η = D.π ω + 1 := by
        dsimp [η]; rw [map_pow, map_add, map_one, hpowF_mul M]
      have hη_m : η ^ m = 1 := by
        dsimp [η]
        rw [← pow_mul, mul_comm (p ^ (D.f * M)) m, pow_mul]
        have h2 := pow_prime_pow_sub_one_dvd hp (D.f * M) ⟨t, ht⟩
        rw [add_sub_cancel] at h2
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : (p : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow (p : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
        exact h2
      have hη_σ : D.σ η = η ^ p := by
        dsimp [η]
        rw [map_pow, ← pow_mul, mul_comm (p ^ (D.f * M)) p]
        have hd : (p : S) ∣ D.σ (ω + 1) - (ω + 1) ^ p := by
          rw [← D.hπ_ker, map_sub, D.hσ_mod, map_pow, sub_self]
        have h2 := pow_prime_pow_sub_pow_dvd hp (D.f * M) hd
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : (p : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow (p : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h2
        exact h2
      have hpc : (p : S) ∣ (ω + 1) - η := by
        rw [← D.hπ_ker, map_sub, map_add, map_one, hη_π, sub_self]
      rcases hpc with ⟨c, hc⟩
      rcases add_mul_pow_expand η (p : S) c m hm with ⟨q, hq⟩
      have hp2c : (p : S) ^ 2 ∣ (p : S) ^ 1 * ((m : S) * η ^ (m - 1) * c) := by
        have h1 : (ω + 1) ^ m - 1 = (p : S) * ((m : S) * η ^ (m - 1) * c) + (p : S) ^ 2 * q := by
          rw [show ω + 1 = η + (p : S) * c by linear_combination hc, hq, hη_m]; ring
        rcases hp2_pow with ⟨r2, hr2⟩
        refine ⟨r2 - q, ?_⟩
        linear_combination hr2 - h1
      have hpmc : (p : S) ∣ (m : S) * η ^ (m - 1) * c :=
        dvd_of_pow_mul_dvd hp D (a := 1) (by omega) hp2c
      have hpc' : (p : S) ∣ c := by
        rw [← D.hπ_ker]
        have h0 := (D.hπ_ker _).mpr hpmc
        rw [map_mul, map_mul, map_natCast, map_pow] at h0
        have hmF : (m : F) ≠ 0 := fun hz => hpm ((CharP.cast_eq_zero_iff F p m).mp hz)
        have hη0 : D.π η ≠ 0 := by
          intro hz
          have := congrArg D.π hη_m
          rw [map_pow, hz, zero_pow hm.ne', map_one] at this
          exact zero_ne_one this
        rcases mul_eq_zero.mp h0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · exact absurd h3 hmF
          · exact absurd h4 (pow_ne_zero _ hη0)
        · exact h2
      rcases hpc' with ⟨c', hc'⟩
      have hωp2 : ω + 1 = η + (p : S) ^ 2 * c' := by rw [hc'] at hc; linear_combination hc
      have hσ_eq : ω ^ p + 1 = η ^ p + (p : S) ^ 2 * D.σ c' := by
        have h1 : D.σ (ω + 1) = D.σ (η + (p : S) ^ 2 * c') := congrArg D.σ hωp2
        rw [map_add, map_add, map_one, map_mul, map_pow D.σ (p : S) 2, map_natCast, hωσ, hη_σ] at h1
        exact h1
      have hpow_p : (p : S) ^ 2 ∣ (ω + 1) ^ p - η ^ p := by
        rw [hωp2]
        rcases add_mul_pow_expand η ((p : S) ^ 2) c' p hp.pos with ⟨q', hq'⟩
        rw [hq']
        refine ⟨(p : S) * η ^ (p - 1) * c' + (p : S) ^ 2 * q', ?_⟩
        ring
      have hdiff_p2 : (p : S) ^ 2 ∣ (ω + 1) ^ p - (ω ^ p + 1) := by
        rcases hpow_p with ⟨d1, hd1⟩
        refine ⟨d1 - D.σ c', ?_⟩
        linear_combination hd1 - hσ_eq
      have hexp_H : (ω + 1) ^ p - (ω ^ p + 1) =
          (p : S) ^ 1 * (∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : S) * ω ^ j) := by
        rw [pow_one, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        have hbin_gen : ∀ n : ℕ, 1 ≤ n →
            (ω + 1) ^ n - (ω ^ n + 1) =
              ∑ x ∈ Finset.range (n - 1), (Nat.choose n (x + 1) : S) * ω ^ (x + 1) := by
          intro n hn
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
          rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self,
            Nat.cast_one, Nat.add_sub_cancel]
          have hcomm : (∑ x ∈ Finset.range q, ω ^ (x + 1) * (Nat.choose (q + 1) (x + 1) : S)) =
              ∑ x ∈ Finset.range q, (Nat.choose (q + 1) (x + 1) : S) * ω ^ (x + 1) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hcomm]; ring
        rw [hbin_gen p hp.one_le]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        rw [add_comm 1 x]
        have hdvd_ch : p ∣ Nat.choose p (x + 1) :=
          hp.dvd_choose_self (Nat.succ_ne_zero x) (by omega)
        have hmul_ch : ((p * (Nat.choose p (x + 1) / p) : ℕ) : S) = (Nat.choose p (x + 1) : S) := by
          rw [Nat.mul_div_cancel' hdvd_ch]
        rw [← hmul_ch, Nat.cast_mul, mul_assoc]
      rw [hexp_H] at hdiff_p2
      have hp_dvd_H := dvd_of_pow_mul_dvd hp D (a := 1) (by omega) hdiff_p2
      have h0 := (D.hπ_ker _).mpr hp_dvd_H
      rw [map_sum] at h0
      have heval_eq : (fermatQuotPoly p F).eval (D.π ω) =
          ∑ j ∈ Finset.Ico 1 p, D.π (((Nat.choose p j / p : ℕ) : S) * ω ^ j) := by
        dsimp [fermatQuotPoly]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_mul, map_natCast, map_pow]
      rw [← heval_eq] at h0
      exact hH h0
    have ht_unit : IsUnit t := isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj ht_ne
    obtain ⟨u, hu, hlift⟩ := lift_odd_prime_pow hp hp3 D.hpM_zero k ⟨t, ht⟩
    have hN_eq : N = m * p ^ k := mul_comm _ _
    have hωN : (ω + 1) ^ N - 1 = (p : S) ^ (k + 1) * (u * t) := by
      rw [hN_eq, pow_mul, show (ω + 1) ^ m = 1 + ((ω + 1) ^ m - 1) by ring, hlift, ht, pow_succ]
      ring
    have hu_tot : IsUnit (u * t) := hu.mul ht_unit
    rcases hu_tot.exists_right_inv with ⟨v, hv⟩
    have hpk1_mem : C ((p : S) ^ (k + 1)) ∈ J := by
      have hmul : C ((ω + 1) ^ N - 1) * C v = C ((p : S) ^ (k + 1)) := by
        rw [← map_mul, hωN, mul_assoc, hv, mul_one]
      rw [← hmul]
      exact Ideal.mul_mem_right _ J hp_mem
    have ⟨hfin, hdvd⟩ := card_poly_quot_monic_p_pow D hmon hX1 (k + 1) hpk1_mem
    rw [hdeg, mul_one] at hdvd
    exact ⟨hfin, hdvd⟩

/-- Universal `r = 0` bound (including tame exceptions) for `p ≥ 5`:
`Nat.card (S[X] ⧸ (I_ω ⊔ span {X - 1})) ∣ p ^ (D.f * (k + m))`. -/
private lemma bound_p_zero_exceptional {p M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h} (hω_mem : ω ∈ D.roots) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∣ p ^ (D.f * (k + m)) := by
  intro S N I_ω
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  have hpowF : ∀ x : F, x ^ (p ^ D.f) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (pow_ne_zero D.f hp.ne_zero)]
    · have h1 : x ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      have hpos : 1 ≤ p ^ D.f := Nat.one_le_pow D.f p hp.pos
      rw [show x ^ (p ^ D.f) = x ^ (p ^ D.f - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hpos],
        ← D.hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (x : F), x ^ (p ^ (D.f * n)) = x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  let J := I_ω ⊔ Ideal.span {X - 1}
  have hX1 : (X - 1 : S[X]) ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hmon : (X - 1 : S[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : S)
  have hdeg : (X - 1 : S[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : S)
  obtain ⟨a, ha_eq⟩ := D.hζ_gen ω hω_mem
  have hbound_sign : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
      C ((ω + (s : S)) ^ N - 1) ∈ J →
      (∀ (b : ℕ) (z : ℂ), IsPrimitiveRoot z m → z ^ a + (s : ℂ) - z ^ b ≠ 0) →
      Finite (S[X] ⧸ J) ∧ Nat.card (S[X] ⧸ J) ∣ p ^ (D.f * (k + m)) := by
    intro s hs hmem_s hne_s
    by_cases hunit_case : (D.π (ω + (s : S))) ^ m ≠ 1
    · have hne : D.π ((ω + (s : S)) ^ N - 1) ≠ 0 := by
        rw [map_sub, map_pow, map_one, sub_ne_zero]
        dsimp [N]
        rw [mul_comm, pow_mul]
        intro h1
        have h2 : ((D.π (ω + (s : S))) ^ m - 1) ^ (p ^ k) = 0 := by
          have hadd := add_pow_prime_pow_mod_p hp k ((D.π (ω + (s : S))) ^ m) (-1)
          rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd
          have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
          have hneg : (-1 : F) ^ (p ^ k) = -1 := hodd.neg_one_pow
          rw [show (D.π (ω + (s : S))) ^ m - 1 = (D.π (ω + (s : S))) ^ m + (-1) by ring, hadd, h1, hneg]
          ring
        exact hunit_case (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
      have hu : IsUnit (C ((ω + (s : S)) ^ N - 1) : S[X]) :=
        (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hne).map C
      have ⟨hfin, hcard⟩ := card_quot_eq_one_of_isUnit_mem hmem_s hu
      exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
    · push Not at hunit_case
      let η : S := (ω + (s : S)) ^ (p ^ (D.f * M))
      have hη_π : D.π η = D.π (ω + (s : S)) := by dsimp [η]; rw [map_pow, hpowF_mul M]
      have hpdvd_m : (p : S) ∣ (ω + (s : S)) ^ m - 1 := by
        rw [← D.hπ_ker, map_sub, map_pow, map_one, hunit_case, sub_self]
      have hη_m : η ^ m = 1 := by
        dsimp [η]
        rw [← pow_mul, mul_comm (p ^ (D.f * M)) m, pow_mul]
        have h2 := pow_prime_pow_sub_one_dvd hp (D.f * M) hpdvd_m
        rw [add_sub_cancel] at h2
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : (p : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow (p : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
        exact h2
      have hη_mem : η ∈ D.roots := mem_roots_of_pow_eq_one hm hpm D hη_m
      obtain ⟨b, hb_eq⟩ := D.hζ_gen η hη_mem
      obtain ⟨R₀, H, hR₀_ne, hR₀_le, hHR⟩ := cyclotomic_norm_bound hm a b s hs (hne_s b)
      let toS : AdjoinRoot (Polynomial.cyclotomic m ℤ) →+* S :=
        AdjoinRoot.lift (Int.castRingHom S) D.ζ D.hζ_cycl
      have hmul_S : (ω + (s : S) - η) * toS (AdjoinRoot.mk _ H) = (R₀ : S) := by
        have h1 := congrArg toS hHR
        rw [map_mul, map_mul, AdjoinRoot.lift_of] at h1
        have h2 : toS (AdjoinRoot.mk (Polynomial.cyclotomic m ℤ) (X ^ a + C s - X ^ b)) =
            ω + (s : S) - η := by
          dsimp [toS]
          rw [AdjoinRoot.lift_mk, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, ha_eq, hb_eq]
          rfl
        rw [h2] at h1
        exact h1
      let d : S := ω + (s : S) - η
      have hpd : (p : S) ∣ d := by
        rw [← D.hπ_ker, map_sub, hη_π, sub_self]
      rcases add_mul_pow_expand η d 1 m hm with ⟨q, hq⟩
      have hm_eq : (ω + (s : S)) ^ m - 1 = d * ((m : S) * η ^ (m - 1) + d * q) := by
        have hrew : ω + (s : S) = η + d * 1 := by dsimp [d]; ring
        rw [hrew, hq, hη_m]
        ring
      have hu_m : IsUnit ((m : S) * η ^ (m - 1) + d * q) := by
        apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
        have hπd : D.π d = 0 := (D.hπ_ker d).mpr hpd
        simp only [map_add, map_mul, map_natCast, map_pow, hπd, zero_mul, add_zero]
        have hmF : (m : F) ≠ 0 := fun h0 => hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
        have hη0 : D.π η ≠ 0 := by
          intro hz
          have := congrArg D.π hη_m
          rw [map_pow, hz, zero_pow hm.ne', map_one] at this
          exact zero_ne_one this
        exact mul_ne_zero hmF (pow_ne_zero _ hη0)
      obtain ⟨u_lift, hu_lift, hlift⟩ := lift_odd_prime_pow hp (by omega) D.hpM_zero k hpdvd_m
      have hN_eq : N = m * p ^ k := mul_comm _ _
      have hωN : (ω + (s : S)) ^ N - 1 = (p : S) ^ k * (u_lift * ((m : S) * η ^ (m - 1) + d * q)) * d := by
        rw [hN_eq, pow_mul, show (ω + (s : S)) ^ m = 1 + ((ω + (s : S)) ^ m - 1) by ring, hlift, hm_eq]
        ring
      have hu_tot : IsUnit (u_lift * ((m : S) * η ^ (m - 1) + d * q)) := hu_lift.mul hu_m
      rcases hu_tot.exists_right_inv with ⟨u_inv, hu_inv⟩
      let e₀ : ℕ := R₀.natAbs.factorization p
      have he₀_le : e₀ ≤ m := by
        have hpow_le : p ^ e₀ ≤ R₀.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hR₀_ne) (Nat.ordProj_dvd R₀.natAbs p)
        have hlt : p ^ e₀ < p ^ m := calc
          p ^ e₀ ≤ R₀.natAbs := hpow_le
          _ ≤ 3 ^ m := hR₀_le
          _ < p ^ m := Nat.pow_lt_pow_left (by omega) hm.ne'
        exact le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt)
      let r₀ : ℕ := R₀.natAbs / p ^ e₀
      have hr₀_cop : ¬ p ∣ r₀ := by
        have hcop := Nat.coprime_ordCompl hp (Int.natAbs_ne_zero.mpr hR₀_ne)
        exact hp.coprime_iff_not_dvd.mp hcop
      have hr₀_unit : IsUnit (r₀ : S) := by
        apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
        rw [map_natCast]
        exact fun h0 => hr₀_cop ((CharP.cast_eq_zero_iff F p r₀).mp h0)
      have hR₀_eq_S : ∃ ε : S, IsUnit ε ∧ (R₀ : S) = ε * (p : S) ^ e₀ := by
        have hnat_eq : R₀.natAbs = p ^ e₀ * r₀ := (Nat.mul_div_cancel' (Nat.ordProj_dvd R₀.natAbs p)).symm
        rcases Int.natAbs_eq R₀ with hpos | hneg
        · refine ⟨(r₀ : S), hr₀_unit, ?_⟩
          have h1 : (R₀ : S) = ((R₀.natAbs : ℕ) : S) := by
            rw [← Int.cast_natCast, ← hpos]
          rw [h1, hnat_eq, Nat.cast_mul, Nat.cast_pow, mul_comm]
        · refine ⟨-(r₀ : S), hr₀_unit.neg, ?_⟩
          have h1 : (R₀ : S) = -((R₀.natAbs : ℕ) : S) := by
            rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
          rw [h1, hnat_eq, Nat.cast_mul, Nat.cast_pow]; ring
      rcases hR₀_eq_S with ⟨ε, hε_unit, hR₀_S⟩
      rcases hε_unit.exists_right_inv with ⟨ε_inv, hε_inv⟩
      have hpke_mem : C ((p : S) ^ (k + e₀)) ∈ J := by
        have hprod_S : ((ω + (s : S)) ^ N - 1) * (u_inv * toS (AdjoinRoot.mk _ H) * ε_inv) =
            (p : S) ^ (k + e₀) := by
          rw [hωN]
          have h1 : (p : S) ^ k * (u_lift * ((m : S) * η ^ (m - 1) + d * q)) * d *
              (u_inv * toS (AdjoinRoot.mk _ H) * ε_inv) =
              (p : S) ^ k * ((u_lift * ((m : S) * η ^ (m - 1) + d * q)) * u_inv) *
              (d * toS (AdjoinRoot.mk _ H)) * ε_inv := by ring
          rw [h1, hu_inv, mul_one, hmul_S, hR₀_S]
          have h2 : (p : S) ^ k * (ε * (p : S) ^ e₀) * ε_inv =
              (p : S) ^ k * (p : S) ^ e₀ * (ε * ε_inv) := by ring
          rw [h2, hε_inv, mul_one, ← pow_add]
        have hmulC : C ((ω + (s : S)) ^ N - 1) * C (u_inv * toS (AdjoinRoot.mk _ H) * ε_inv) =
            C ((p : S) ^ (k + e₀)) := by
          rw [← map_mul, hprod_S]
        rw [← hmulC]
        exact Ideal.mul_mem_right _ J hmem_s
      have ⟨hfin, hdvd⟩ := card_poly_quot_monic_p_pow D hmon hX1 (k + e₀) hpke_mem
      rw [hdeg, mul_one] at hdvd
      exact ⟨hfin, hdvd.trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f (by omega)))⟩
  have hp_mem : C ((ω + (1 : ℤ)) ^ N - 1) ∈ J := by
    have hdvd : (X - 1 : S[X]) ∣ ((C ω * X + 1) ^ N - 1) - C ((ω + 1) ^ N - 1) := by
      rw [show (X - 1 : S[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    rcases hdvd with ⟨q, hq⟩
    have h1 : C ((ω + 1) ^ N - 1) = ((C ω * X + 1) ^ N - 1) - (X - 1) * q := by linear_combination -hq
    simp only [Int.cast_one]
    rw [h1]
    exact Ideal.sub_mem J
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (Ideal.mul_mem_right q J hX1)
  have hm_mem : C ((ω + ((-1 : ℤ) : S)) ^ N - 1) ∈ J := by
    have hdvd : (X - 1 : S[X]) ∣ ((C ω * X - 1) ^ N - 1) - C ((ω - 1) ^ N - 1) := by
      rw [show (X - 1 : S[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    rcases hdvd with ⟨q, hq⟩
    have h1 : C ((ω - 1) ^ N - 1) = ((C ω * X - 1) ^ N - 1) - (X - 1) * q := by linear_combination -hq
    have hrew : ω + ((-1 : ℤ) : S) = ω - 1 := by simp [sub_eq_add_neg]
    rw [hrew, h1]
    exact Ideal.sub_mem J
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
      (Ideal.mul_mem_right q J hX1)
  rcases primitive_root_dichotomy hm a with hplus | hminus
  · exact hbound_sign 1 (Or.inl rfl) hp_mem (fun b z hz => by simpa using hplus b z hz)
  · exact hbound_sign (-1) (Or.inr rfl) hm_mem (fun b z hz => by
      simpa [sub_eq_add_neg] using hminus b z hz)

/- ### Part 5: Higher layers `r ≥ 1` at `p ≥ 5` and assembly of `H2` -/

/-- If `π ^ M = 0` and `π ∣ 1 - x` in a commutative ring `A`, then `x` is a unit. -/
private lemma isUnit_of_one_sub_nilpotent {A : Type*} [CommRing A] {π : A} {M : ℕ}
    (hπM : π ^ M = 0) {x : A} (hdvd : π ∣ 1 - x) : IsUnit x := by
  rcases hdvd with ⟨y, hy⟩
  have h1 : x = 1 - π * y := by linear_combination -hy
  have hnil : (π * y) ^ M = 0 := by rw [mul_pow, hπM, zero_mul]
  refine isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range M, (π * y) ^ i, ?_⟩
  rw [h1]
  have hgeom := mul_geom_sum (π * y) M
  linear_combination -hgeom - hnil

/-- Hockey-stick identity in any commutative ring:
`∑_{k < n} x ^ k = ∑_{j < n} C(n, j + 1) * (x - 1) ^ j`. -/
private lemma geom_sum_eq_choose_sub_one {B : Type*} [CommRing B] (x : B) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, x ^ k =
      ∑ j ∈ Finset.range n, (Nat.choose n (j + 1) : B) * (x - 1) ^ j
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, geom_sum_eq_choose_sub_one x n, Finset.sum_range_succ]
    have hxn : x ^ n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : B) * (x - 1) ^ j := by
      have h1 : x = (x - 1) + 1 := by ring
      conv_lhs => rw [h1, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hxn, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ n j, Nat.cast_add]
    ring

/-- Lift any polynomial over `F` to a polynomial over `S = AdjoinRoot D.h`. -/
private lemma exists_lift_poly {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F) (P : F[X]) :
    ∃ Q : (AdjoinRoot D.h)[X], Q.map D.π = P := by
  induction P using Polynomial.induction_on' with
  | add a b iha ihb =>
    rcases iha with ⟨Qa, hQa⟩
    rcases ihb with ⟨Qb, hQb⟩
    exact ⟨Qa + Qb, by rw [Polynomial.map_add, hQa, hQb]⟩
  | monomial n c =>
    obtain ⟨s, hs⟩ := D.hπ_surj c
    exact ⟨Polynomial.monomial n s, by rw [Polynomial.map_monomial, hs]⟩

/-- If `Q : S[X]` satisfies `Q.map D.π = 0`, then `Q = C p * E` for some `E : S[X]`. -/
private lemma dvd_C_p_of_map_eq_zero {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F) {Q : (AdjoinRoot D.h)[X]} (hQ : Q.map D.π = 0) :
    ∃ E : (AdjoinRoot D.h)[X], Q = C (p : AdjoinRoot D.h) * E := by
  induction Q using Polynomial.induction_on' with
  | add a b iha ihb =>
    -- Wait: a + b mapping to 0 does not imply a and b separately map to 0!
    -- Instead build E directly from Q.support!
    have hcoeff : ∀ n : ℕ, (p : AdjoinRoot D.h) ∣ (a + b).coeff n := fun n => by
      rw [← D.hπ_ker, ← Polynomial.coeff_map, hQ, Polynomial.coeff_zero]
    choose c hc using hcoeff
    refine ⟨∑ n ∈ (a + b).support, Polynomial.monomial n (c n), ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ (a + b).support
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_monomial_same, hc n]
      · intro k _ hne; rw [Polynomial.coeff_monomial, if_neg hne]
      · intro hnot; exact absurd hn hnot
    · rw [Finset.sum_eq_zero]
      · rw [mul_zero]; exact Polynomial.notMem_support_iff.mp hn
      · intro k hk; rw [Polynomial.coeff_monomial, if_neg (fun h : k = n => hn (h ▸ hk))]
  | monomial n s =>
    have h0 : D.π s = 0 := by
      have hc := congrArg (fun P : F[X] => P.coeff n) hQ
      rw [Polynomial.coeff_map, Polynomial.coeff_monomial_same, Polynomial.coeff_zero] at hc
      exact hc
    rcases (D.hπ_ker s).mp h0 with ⟨t, ht⟩
    refine ⟨Polynomial.monomial n t, ?_⟩
    rw [ht, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
      mul_assoc]

/-- Factor out the exact power of `(X - 1)` from any nonzero polynomial over a field `F`. -/
private lemma exists_X_sub_one_pow_mul {F : Type*} [Field F] :
    ∀ (n : ℕ) (P : F[X]), P ≠ 0 → P.natDegree ≤ n →
      ∃ (d : ℕ) (w : F[X]), d ≤ P.natDegree ∧ w.eval 1 ≠ 0 ∧ P = (X - 1) ^ d * w
  | 0, P, hP, hdeg => by
    refine ⟨0, P, Nat.zero_le _, ?_, by simp⟩
    have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0] at hP ⊢
    simpa using hP
  | n + 1, P, hP, hdeg => by
    by_cases h1 : P.eval 1 ≠ 0
    · exact ⟨0, P, Nat.zero_le _, h1, by simp⟩
    · push Not at h1
      have hdvd : (X - 1 : F[X]) ∣ P := by
        rw [show (X - 1 : F[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        exact h1
      rcases hdvd with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
      have hX1_monic : (X - 1 : F[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : F)
      have hX1_deg : (X - 1 : F[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : F)
      have hdeg_eq : P.natDegree = 1 + Q.natDegree := by
        rw [hQ, hX1_monic.natDegree_mul' hQ_ne, hX1_deg]
      obtain ⟨d, w, hd, hw1, hQw⟩ := exists_X_sub_one_pow_mul n Q hQ_ne (by omega)
      refine ⟨d + 1, w, by omega, hw1, ?_⟩
      rw [hQ, hQw, pow_succ']
      ring

/-- Degree and monicity of `Φ_r(X) = ∑_{j < p} X ^ (j * p ^ (r - 1))`. -/
private lemma phi_r_monic_deg {S : Type*} [CommRing S] [Nontrivial S] {p r : ℕ}
    (hp : 2 ≤ p) :
    let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
    Φ.Monic ∧ Φ.natDegree = (p - 1) * p ^ (r - 1) := by
  intro Φ
  have hpr_pos : 0 < p ^ (r - 1) := pow_pos (by omega) _
  have hsplit : Φ = X ^ ((p - 1) * p ^ (r - 1)) +
      ∑ j ∈ Finset.range (p - 1), X ^ (j * p ^ (r - 1)) := by
    dsimp [Φ]
    have hp_eq : p = (p - 1) + 1 := by omega
    rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp_eq],
      Finset.sum_range_succ, add_comm]
  have hdeg_lt : (∑ j ∈ Finset.range (p - 1), (X ^ (j * p ^ (r - 1)) : S[X])).degree <
      (X ^ ((p - 1) * p ^ (r - 1)) : S[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right hj hpr_pos)
  refine ⟨?_, ?_⟩
  · rw [hsplit]; exact (Polynomial.monic_X_pow _).add_of_left hdeg_lt
  · rw [hsplit, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]

/-- Unit-case helper for `bound_p_high`: if `(D.π ω + D.π sgn) ^ m ≠ 1`, then `J = ⊤`. -/
private lemma bound_p_high_unit {p M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData p M m F) {ω sgn : AdjoinRoot D.h}
    (hne_m : (D.π ω + D.π sgn) ^ m ≠ 1)
    (hmem_set : C ω * X + C sgn ∈ ({C ω * X + 1, C ω * X - 1} : Set (AdjoinRoot D.h)[X])) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧ Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) = 1 := by
  intro S N I_ω Φ
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  let J := I_ω ⊔ Ideal.span {Φ}
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have hpM_R : (p : R) ^ M = 0 := by
    have h1 : (p : R) = fR (p : S) := by rw [map_natCast]
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (p ^ (r - 1))
  have hU_rel : ∑ j ∈ Finset.range p, U ^ j = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    dsimp [Φ] at h0
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [U, t]
    rw [map_pow, ← pow_mul, mul_comm]
  have hUp : U ^ p = 1 := by
    have h1 := geom_sum_mul U p
    rw [hU_rel, zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have ht_pk : t ^ (p ^ k) = 1 := by
    have heq : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    have ht_r : t ^ (p ^ r) = 1 := by
      rw [show r = (r - 1) + 1 by omega, pow_succ, pow_mul]
      exact hUp
    rw [heq, pow_mul, ht_r, one_pow]
  have hpow_modp : (p : R) ∣ (fR ω * t + fR sgn) ^ (p ^ k) - fR (ω ^ (p ^ k) + sgn ^ (p ^ k)) := by
    have h1 := add_pow_prime_pow_mod_p hp k (fR ω * t) (fR sgn)
    rw [mul_pow, ht_pk, mul_one, ← map_pow, ← map_pow, ← map_add] at h1
    exact h1
  rcases hpow_modp with ⟨b, hb⟩
  have hstep1 : (fR ω * t + fR sgn) ^ (p ^ k) = fR (ω ^ (p ^ k) + sgn ^ (p ^ k)) + (p : R) * b := by
    linear_combination hb
  have hpow_m : (p : R) ∣ (fR ω * t + fR sgn) ^ N - fR ((ω ^ (p ^ k) + sgn ^ (p ^ k)) ^ m) := by
    dsimp [N]
    rw [pow_mul, hstep1]
    rcases add_mul_pow_expand (fR (ω ^ (p ^ k) + sgn ^ (p ^ k))) (p : R) b m hm with ⟨q, hq⟩
    rw [hq, map_pow]
    refine ⟨(m : R) * (fR (ω ^ (p ^ k) + sgn ^ (p ^ k))) ^ (m - 1) * b + (p : R) * q, ?_⟩
    ring
  have hu_const : IsUnit ((ω ^ (p ^ k) + sgn ^ (p ^ k)) ^ m - 1) := by
    apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
    simp only [map_sub, map_pow, map_add, map_one, sub_ne_zero]
    have hadd := add_pow_prime_pow_mod_p hp k (D.π ω) (D.π sgn)
    rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd
    rw [← hadd, ← pow_mul, mul_comm, pow_mul]
    intro h1
    have h2 : ((D.π ω + D.π sgn) ^ m - 1) ^ (p ^ k) = 0 := by
      have hadd2 := add_pow_prime_pow_mod_p hp k ((D.π ω + D.π sgn) ^ m) (-1)
      rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd2
      have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
      have hneg : (-1 : F) ^ (p ^ k) = -1 := hodd.neg_one_pow
      rw [show (D.π ω + D.π sgn) ^ m - 1 = (D.π ω + D.π sgn) ^ m + (-1) by ring, hadd2, h1, hneg]
      ring
    exact hne_m (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
  rcases hu_const.exists_right_inv with ⟨uinv, huinv⟩
  have hu_R : IsUnit ((fR ω * t + fR sgn) ^ N - 1) := by
    have h1 : (p : R) ∣ 1 - ((fR ω * t + fR sgn) ^ N - 1) * fR uinv := by
      rcases hpow_m with ⟨d, hd⟩
      refine ⟨-d * fR uinv, ?_⟩
      have h2 : fR ((ω ^ (p ^ k) + sgn ^ (p ^ k)) ^ m - 1) * fR uinv = 1 := by
        rw [← map_mul, huinv, map_one]
      rw [map_sub, map_one] at h2
      linear_combination -h2 - fR uinv * hd
    exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_dvd hpM_R h1)
  rcases hu_R.exists_right_inv with ⟨v_R, hv_R⟩
  obtain ⟨v_P, rfl⟩ := Ideal.Quotient.mk_surjective v_R
  have hgen_J : (C ω * X + C sgn) ^ N - 1 ∈ J := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_set
    rcases hmem_set with h1 | h2
    · rw [h1]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [h2]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have h1_mem : (1 : S[X]) ∈ J := by
    have hdiff : ((C ω * X + C sgn) ^ N - 1) * v_P - 1 ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_mul, map_pow, map_add, map_one]
      change ((fR ω * t + fR sgn) ^ N - 1) * mkR v_P - 1 = 0
      rw [hv_R, sub_self]
    have h1 : (1 : S[X]) = ((C ω * X + C sgn) ^ N - 1) * v_P -
        (((C ω * X + C sgn) ^ N - 1) * v_P - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgen_J) (Ideal.mem_sup_right hdiff)
  exact card_quot_eq_one_of_isUnit_mem h1_mem isUnit_one

/-- Algebraic key for `p ≥ 5`: the mod-`p` polynomial
`h_F(Y) = ∑_{j=1}^{p-1} (C(p,j)/p) aF^j (Y^j - 1) - aF^{p-1} ∑_{j=0}^{p-1} Y^j`
is nonzero and has degree at most `p - 2`. -/
private lemma mod_p_poly_ne_zero_and_deg {p : ℕ} {F : Type} [Field F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) {aF : F} (hα : aF ≠ 0) :
    let g_F : F[X] := ∑ j ∈ Finset.Ico 1 p,
      C (((Nat.choose p j / p : ℕ) : F) * aF ^ j) * (X ^ j - 1)
    let Φ_F : F[X] := ∑ j ∈ Finset.range p, X ^ j
    let h_F : F[X] := g_F - C (aF ^ (p - 1)) * Φ_F
    h_F ≠ 0 ∧ h_F.natDegree ≤ p - 2 := by
  intro g_F Φ_F h_F
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  have hcoeff_g : ∀ k : ℕ, 1 ≤ k → k < p →
      g_F.coeff k = ((Nat.choose p k / p : ℕ) : F) * aF ^ k := by
    intro k hk1 hkp
    dsimp [g_F]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_one, if_neg (by omega : k ≠ 0), sub_zero, mul_one]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg hne.symm, Polynomial.coeff_one, if_neg (by omega : k ≠ 0), sub_self, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hk1, hkp⟩) hnot
  have hcoeff_Φ : ∀ k : ℕ, k < p → Φ_F.coeff k = 1 := by
    intro k hkp
    dsimp [Φ_F]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · exact Polynomial.coeff_X_pow_self k
    · intro j _ hne; rw [Polynomial.coeff_X_pow, if_neg hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hkp) hnot
  refine ⟨?_, ?_⟩
  · -- Show h_F ≠ 0 using coeff (p - 2) and coeff (p - 3)
    intro h0
    have hc2 : h_F.coeff (p - 2) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc3 : h_F.coeff (p - 3) = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp [h_F] at hc2 hc3
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeff_g (p - 2) (by omega) (by omega),
      hcoeff_Φ (p - 2) (by omega), mul_one] at hc2
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeff_g (p - 3) (by omega) (by omega),
      hcoeff_Φ (p - 3) (by omega), mul_one] at hc3
    -- Compute 2 * (C(p, p-2) / p) = p - 1 in ℕ
    have hch2_nat : 2 * (Nat.choose p (p - 2) / p) = p - 1 := by
      have hdvd : p ∣ Nat.choose p (p - 2) := hp.dvd_choose_self (by omega) (by omega)
      have hsym : Nat.choose p (p - 2) = Nat.choose p 2 :=
        Nat.choose_symm (by omega : 2 ≤ p)
      have hmul : p * (2 * (Nat.choose p (p - 2) / p)) = p * (p - 1) := by
        calc p * (2 * (Nat.choose p (p - 2) / p))
            = 2 * (p * (Nat.choose p (p - 2) / p)) := by ring
          _ = 2 * Nat.choose p (p - 2) := by rw [Nat.mul_div_cancel' hdvd]
          _ = 2 * Nat.choose p 2 := by rw [hsym]
          _ = p * (p - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd]
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hch2_F : (2 : F) * ((Nat.choose p (p - 2) / p : ℕ) : F) = -1 := by
      have h1 : ((2 * (Nat.choose p (p - 2) / p) + 1 : ℕ) : F) = (p : F) := by
        rw [hch2_nat, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      push_cast at h1
      linear_combination h1 + hpF
    -- Compute 6 * (C(p, p-3) / p) = (p - 1) * (p - 2) in ℕ
    have hch3_nat : 6 * (Nat.choose p (p - 3) / p) = (p - 1) * (p - 2) := by
      have hdvd : p ∣ Nat.choose p (p - 3) := hp.dvd_choose_self (by omega) (by omega)
      have hsym : Nat.choose p (p - 3) = Nat.choose p 3 := Nat.choose_symm (by omega : 3 ≤ p)
      have hfac := Nat.descFactorial_eq_factorial_mul_choose p 3
      have hdesc : p.descFactorial 3 = p * (p - 1) * (p - 2) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      have hmul : p * (6 * (Nat.choose p (p - 3) / p)) = p * ((p - 1) * (p - 2)) := by
        calc p * (6 * (Nat.choose p (p - 3) / p))
            = 6 * (p * (Nat.choose p (p - 3) / p)) := by ring
          _ = 6 * Nat.choose p (p - 3) := by rw [Nat.mul_div_cancel' hdvd]
          _ = Nat.factorial 3 * Nat.choose p 3 := by rw [hsym]; rfl
          _ = p.descFactorial 3 := hfac.symm
          _ = p * ((p - 1) * (p - 2)) := by rw [hdesc]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hch3_F : (6 : F) * ((Nat.choose p (p - 3) / p : ℕ) : F) = 2 := by
      have h1 : ((6 * (Nat.choose p (p - 3) / p) : ℕ) : F) = (((p - 1) * (p - 2) : ℕ) : F) := by
        rw [hch3_nat]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 2 ≤ p), hpF] at h1
      push_cast at h1
      linear_combination h1
    have h2_ne : (2 : F) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h20)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have heq2 : 1 + 2 * aF = 0 := by
      have h1 : aF ^ (p - 2) * (1 + 2 * aF) = 0 := by
        have hpow : aF ^ (p - 1) = aF ^ (p - 2) * aF := by
          rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
        rw [hpow] at hc2
        linear_combination -2 * hc2 + aF ^ (p - 2) * hch2_F
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hα)
    have heq3 : 1 - 3 * aF ^ 2 = 0 := by
      have h1 : (2 : F) * aF ^ (p - 3) * (1 - 3 * aF ^ 2) = 0 := by
        have hpow : aF ^ (p - 1) = aF ^ (p - 3) * aF ^ 2 := by
          rw [← pow_add, show p - 3 + 2 = p - 1 by omega]
        rw [hpow] at hc3
        linear_combination 6 * hc3 - aF ^ (p - 3) * hch3_F
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h2_ne (pow_ne_zero _ hα))
    have hcontr : (1 : F) = 0 := by
      linear_combination 4 * heq3 + 3 * (2 * aF - 1) * heq2
    exact one_ne_zero hcontr
  · -- Show h_F.natDegree ≤ p - 2 by checking coeff k = 0 for all k ≥ p - 1
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    by_cases hkp : k = p - 1
    · subst hkp
      dsimp [h_F]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        hcoeff_g (p - 1) (by omega) (by omega), hcoeff_Φ (p - 1) (by omega), mul_one]
      have hch1 : Nat.choose p (p - 1) / p = 1 := by
        rw [Nat.choose_symm (by omega : 1 ≤ p), Nat.choose_one_right, Nat.div_self hp.pos]
      rw [hch1, Nat.cast_one, one_mul, sub_self]
    · have hkge : p ≤ k := by omega
      dsimp [h_F, g_F, Φ_F]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff]
      have hg0 : ∑ j ∈ Finset.Ico 1 p,
          (C (((Nat.choose p j / p : ℕ) : F) * aF ^ j) * (X ^ j - 1)).coeff k = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          if_neg (by omega : k ≠ j), Polynomial.coeff_one, if_neg (by omega : k ≠ 0),
          sub_self, mul_zero]
      have hΦ0 : ∑ j ∈ Finset.range p, (X ^ j : F[X]).coeff k = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_X_pow, if_neg (by omega : k ≠ j)]
      rw [hg0, hΦ0, mul_zero, sub_self]

/-- Lift the mod-`p` factorization `h_F = (X - 1)^d * w_F` and Bezout identity
`a_F * w_F + b_F * Φ_F = 1` from `F[X]` to `S[X]`. -/
private lemma lift_mod_p_factorization {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (D : UnramifiedData p M m F)
    {α : AdjoinRoot D.h} (hα_ne : D.π α ≠ 0) :
    let S := AdjoinRoot D.h
    let g_S : S[X] := ∑ j ∈ Finset.Ico 1 p, C (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (X ^ j - 1)
    let Φ_S : S[X] := ∑ j ∈ Finset.range p, X ^ j
    ∃ (d : ℕ) (W_S A_S B_S E1 E2 : S[X]),
      d ≤ p - 2 ∧
      g_S - C (α ^ (p - 1)) * Φ_S - (X - 1) ^ d * W_S = C (p : S) * E1 ∧
      A_S * W_S + B_S * Φ_S - 1 = C (p : S) * E2 := by
  intro S g_S Φ_S
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  let g_F : F[X] := ∑ j ∈ Finset.Ico 1 p, C (((Nat.choose p j / p : ℕ) : F) * (D.π α) ^ j) * (X ^ j - 1)
  let Φ_F : F[X] := ∑ j ∈ Finset.range p, X ^ j
  let h_F : F[X] := g_F - C ((D.π α) ^ (p - 1)) * Φ_F
  have ⟨hh_ne, hh_deg⟩ := mod_p_poly_ne_zero_and_deg hp hp5 hα_ne
  obtain ⟨d, w_F, hd_le, hw_eval1, hh_fac⟩ := exists_X_sub_one_pow_mul (p - 2) h_F hh_ne hh_deg
  have hd_le_p2 : d ≤ p - 2 := hd_le.trans hh_deg
  have hΦF_eq : Φ_F = (X - 1 : F[X]) ^ (p - 1) := by
    dsimp [Φ_F]
    rw [geom_sum_eq_choose_sub_one (X : F[X]) p]
    have hp_eq : p = (p - 1) + 1 := by omega
    rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp_eq], Finset.sum_range_succ]
    have hzero_sum : ∑ j ∈ Finset.range (p - 1), (Nat.choose p (j + 1) : F[X]) * (X - 1) ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hdvd : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hcz : (Nat.choose p (j + 1) : F[X]) = 0 := by
        rw [hq, Nat.cast_mul, show (p : F[X]) = C (p : F) by simp, hpF, map_zero, zero_mul]
      rw [hcz, zero_mul]
    rw [hzero_sum, zero_add, show p - 1 + 1 = p by omega, Nat.choose_self, Nat.cast_one, one_mul]
  have hcop_w_Φ : IsCoprime w_F Φ_F := by
    rw [hΦF_eq]
    have hcop1 : IsCoprime w_F (X - 1) := by
      have hdvd : (X - 1 : F[X]) ∣ w_F - C (w_F.eval 1) := by
        rw [show (X - 1 : F[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_C, sub_self]
      rcases hdvd with ⟨q, hq⟩
      refine ⟨C (w_F.eval 1)⁻¹, -C (w_F.eval 1)⁻¹ * q, ?_⟩
      have h1 : w_F = C (w_F.eval 1) + (X - 1) * q := by linear_combination hq
      have hinv : C (w_F.eval 1)⁻¹ * C (w_F.eval 1) = (1 : F[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hw_eval1, map_one]
      linear_combination C (w_F.eval 1)⁻¹ * h1 + hinv
    exact hcop1.pow_right
  rcases hcop_w_Φ with ⟨a_F, b_F, hab_F⟩
  obtain ⟨W_S, hW_S⟩ := exists_lift_poly D w_F
  obtain ⟨A_S, hA_S⟩ := exists_lift_poly D a_F
  obtain ⟨B_S, hB_S⟩ := exists_lift_poly D b_F
  have hmap_gS : g_S.map D.π = g_F := by
    dsimp [g_S, g_F]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_mul, map_natCast, map_pow]
  have hmap_ΦS : Φ_S.map D.π = Φ_F := by
    dsimp [Φ_S, Φ_F]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_pow, Polynomial.map_X]
  have hmap1 : (g_S - C (α ^ (p - 1)) * Φ_S - (X - 1) ^ d * W_S).map D.π = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, hmap_gS, hmap_ΦS, hW_S, map_pow]
    exact sub_eq_zero.mpr hh_fac
  have hmap2 : (A_S * W_S + B_S * Φ_S - 1).map D.π = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, hA_S, hW_S, hB_S, hmap_ΦS, hab_F, sub_self]
  obtain ⟨E1, hE1⟩ := dvd_C_p_of_map_eq_zero D hmap1
  obtain ⟨E2, hE2⟩ := dvd_C_p_of_map_eq_zero D hmap2
  exact ⟨d, W_S, A_S, B_S, E1, E2, hd_le_p2, hE1, hE2⟩

/-- `Q_P`-factor bound in `bound_p_high` for `p ≥ 5`. -/
private lemma bound_p_high_qfac {p M m r : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (D : UnramifiedData p M m F)
    {J : Ideal (AdjoinRoot D.h)[X]}
    (hΦJ : (∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])) ∈ J)
    {u_coeff α : AdjoinRoot D.h} (hu_ne : D.π u_coeff ≠ 0) (hα_ne : D.π α ≠ 0)
    {C3 : (AdjoinRoot D.h)[X] ⧸
      Ideal.span {∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])}}
    {Q_P : (AdjoinRoot D.h)[X]}
    (hQ_P : Ideal.Quotient.mk
        (Ideal.span {∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])}) Q_P =
      Ideal.Quotient.mk _ (C u_coeff) *
        (∑ j ∈ Finset.Ico 1 p,
          Ideal.Quotient.mk _ (C (((Nat.choose p j / p : ℕ) : AdjoinRoot D.h) * α ^ j)) *
            (((Ideal.Quotient.mk _ X) ^ (p ^ (r - 1))) ^ j - 1)) +
      ((p : ℕ) : (AdjoinRoot D.h)[X] ⧸
        Ideal.span {∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])}) * C3) :
    let S := AdjoinRoot D.h
    Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∧
      Nat.card (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∣ p ^ (D.f * ((p - 2) * p ^ (r - 1))) := by
  intro S
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have hpM_R : (p : R) ^ M = 0 := by
    have h1 : (p : R) = fR (p : S) := by rw [map_natCast]
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (p ^ (r - 1))
  have hU_rel : ∑ j ∈ Finset.range p, U ^ j = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    dsimp [Φ] at h0
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [U, t]
    rw [map_pow, ← pow_mul, mul_comm]
  -- Hockey-stick in R: (U - 1) ^ (p - 1) = p * u_0 with u_0 a unit in R, and (U - 1) ^ ((p - 1) * M) = 0
  have hU_pow : ∃ u0 : R, IsUnit u0 ∧ (U - 1) ^ (p - 1) = (p : R) * u0 ∧
      (U - 1) ^ ((p - 1) * M) = 0 := by
    have hhs := geom_sum_eq_choose_sub_one U p
    rw [hU_rel] at hhs
    have hsplit : ∑ j ∈ Finset.range p, (Nat.choose p (j + 1) : R) * (U - 1) ^ j =
        (p : R) + (p : R) * ((U - 1) * ∑ j ∈ Finset.range (p - 2),
          ((Nat.choose p (j + 2) / p : ℕ) : R) * (U - 1) ^ j) + (U - 1) ^ (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      have hp1_eq : p - 1 = (p - 2) + 1 := by omega
      rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp_eq], Finset.sum_range_succ,
        show Finset.range (p - 1) = Finset.range ((p - 2) + 1) by rw [← hp1_eq],
        Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.choose_one_right, pow_zero, mul_one,
        show p - 1 + 1 = p by omega, Nat.choose_self, Nat.cast_one, one_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      have hmid : ∑ k ∈ Finset.range (p - 2), (Nat.choose p (k + 1 + 1) : R) * (U - 1) ^ (k + 1) =
          ∑ k ∈ Finset.range (p - 2),
            (p : R) * ((U - 1) * (((Nat.choose p (k + 2) / p : ℕ) : R) * (U - 1) ^ k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hdvd : p ∣ Nat.choose p (k + 2) := hp.dvd_choose_self (by omega) (by omega)
        have hch : (Nat.choose p (k + 2) : R) = (p : R) * ((Nat.choose p (k + 2) / p : ℕ) : R) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
        rw [show k + 1 + 1 = k + 2 by omega, hch, pow_succ']
        ring
      rw [hmid]; ring
    rw [hsplit] at hhs
    let inner : R := ∑ j ∈ Finset.range (p - 2), ((Nat.choose p (j + 2) / p : ℕ) : R) * (U - 1) ^ j
    have hpow_eq : (U - 1) ^ (p - 1) = (p : R) * (-(1 + (U - 1) * inner)) := by
      dsimp [inner]; linear_combination -hhs
    have hnil : (U - 1) ^ ((p - 1) * M) = 0 := by
      rw [pow_mul, hpow_eq, mul_pow, hpM_R, zero_mul]
    have hu0 : IsUnit (-(1 + (U - 1) * inner)) :=
      (isUnit_of_one_sub_nilpotent hnil ⟨-inner, by ring⟩).neg
    exact ⟨-(1 + (U - 1) * inner), hu0, hpow_eq, hnil⟩
  rcases hU_pow with ⟨u0, hu0, hU_pow_eq, hU_nil⟩
  -- Lifted mod-p polynomial factorization and Bezout identity in S[Y]
  let g_S : S[X] := ∑ j ∈ Finset.Ico 1 p, C (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (X ^ j - 1)
  let Φ_S : S[X] := ∑ j ∈ Finset.range p, X ^ j
  obtain ⟨d, W_S, A_S, B_S, E1, E2, hd_le_p2, hE1, hE2⟩ :=
    lift_mod_p_factorization hp hp5 D hα_ne
  -- Substitute Y := X ^ (p ^ (r - 1)) in S[X] and pass to R
  let subU : S[X] →+* S[X] := Polynomial.eval₂RingHom C (X ^ (p ^ (r - 1)))
  have hsubU_C : ∀ s : S, subU (C s) = C s := fun s => Polynomial.eval₂_C C (X ^ (p ^ (r - 1)))
  have hsubU_X : subU X = X ^ (p ^ (r - 1)) := Polynomial.eval₂_X C (X ^ (p ^ (r - 1)))
  have hsubU_Φ : subU Φ_S = Φ := by
    dsimp [Φ_S, Φ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, hsubU_X, ← pow_mul, mul_comm]
  have hsubU_gS_R : mkR (subU g_S) =
      ∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (U ^ j - 1) := by
    dsimp [g_S]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_sub, map_sub, map_pow, map_pow, map_one, map_one,
      hsubU_C, hsubU_X]
    rfl
  have hsubU_XR : mkR (subU X) = U := by
    rw [hsubU_X, map_pow]
  have hΦ0 : mkR (subU Φ_S) = 0 := by
    rw [hsubU_Φ]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hCp : mkR (subU (C (p : S))) = (p : R) := by
    rw [hsubU_C]; exact map_natCast fR p
  have hE1' : g_S - C (α ^ (p - 1)) * Φ_S - (X - 1) ^ d * W_S = C (p : S) * E1 := hE1
  have hE2' : A_S * W_S + B_S * Φ_S - 1 = C (p : S) * E2 := hE2
  have hE1_R : mkR (subU g_S) = (U - 1) ^ d * mkR (subU W_S) + (p : R) * mkR (subU E1) := by
    have h1 := congrArg (fun P => mkR (subU P)) hE1'
    simp only [map_sub, map_mul, map_pow, map_one, hΦ0, mul_zero, sub_zero, hsubU_XR, hCp] at h1
    linear_combination h1
  have hE2_R : mkR (subU A_S) * mkR (subU W_S) = 1 + (p : R) * mkR (subU E2) := by
    have h1 := congrArg (fun P => mkR (subU P)) hE2'
    simp only [map_sub, map_add, map_mul, map_one, hΦ0, mul_zero, add_zero, hCp] at h1
    linear_combination h1
  -- Express mkR Q_P = fR u_coeff * (U - 1)^d * mkR (subU W_S) + p * C4
  let C4 : R := fR u_coeff * mkR (subU E1) + C3
  have hQ_P_eq : mkR Q_P = fR u_coeff * (U - 1) ^ d * mkR (subU W_S) + (p : R) * C4 := by
    have h0 : mkR Q_P = fR u_coeff * mkR (subU g_S) + (p : R) * C3 := by
      rw [hsubU_gS_R]; exact hQ_P
    rw [h0, hE1_R]
    dsimp [C4]; ring
  let K := J ⊔ Ideal.span {Q_P}
  have hΦK : Ideal.span {Φ} ≤ K :=
    (Ideal.span_singleton_le_iff_mem K).mpr (Ideal.mem_sup_left hΦJ)
  -- Step 1: Multiply Q_P by u_coeff⁻¹ * subU A_S * (U - 1)^(p - 1 - d) to get C p ∈ K!
  have hu_unit : IsUnit u_coeff := isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hu_ne
  rcases hu_unit.exists_right_inv with ⟨u_inv, hu_inv⟩
  let e : ℕ := p - 1 - d
  have he_pos : 1 ≤ e := by omega
  have hde : d + e = p - 1 := by omega
  let mult_R : R := fR u_inv * mkR (subU A_S) * (U - 1) ^ e
  let unit_R : R := u0 * (1 + (p : R) * mkR (subU E2)) +
      (U - 1) ^ e * (fR u_inv * mkR (subU A_S) * C4)
  have hmul_p : mkR Q_P * mult_R = (p : R) * unit_R := by
    rw [hQ_P_eq]
    dsimp [mult_R, unit_R]
    have huu : fR u_coeff * fR u_inv = 1 := by rw [← map_mul, hu_inv, map_one]
    have hpow_de : (U - 1) ^ d * (U - 1) ^ e = (p : R) * u0 := by rw [← pow_add, hde, hU_pow_eq]
    have hstep : fR u_coeff * (U - 1) ^ d * mkR (subU W_S) * (fR u_inv * mkR (subU A_S) * (U - 1) ^ e) =
        (fR u_coeff * fR u_inv) * ((U - 1) ^ d * (U - 1) ^ e) * (mkR (subU A_S) * mkR (subU W_S)) := by
      ring
    rw [add_mul, hstep, huu, one_mul, hpow_de, hE2_R]
    ring
  have hunit_R : IsUnit unit_R := by
    have h1 : IsUnit (u0 * (1 + (p : R) * mkR (subU E2))) :=
      hu0.mul (isUnit_of_one_sub_dvd hpM_R ⟨-mkR (subU E2), by ring⟩)
    rcases h1.exists_right_inv with ⟨v1, hv1⟩
    have hdvd_nil : (U - 1) ∣ 1 - unit_R * v1 := by
      have he_split : (U - 1) ^ e = (U - 1) * (U - 1) ^ (e - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel he_pos]
      refine ⟨-((U - 1) ^ (e - 1) * (fR u_inv * mkR (subU A_S) * C4) * v1), ?_⟩
      dsimp [unit_R]
      rw [he_split]
      linear_combination -hv1
    exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_nilpotent hU_nil hdvd_nil)
  rcases hunit_R.exists_right_inv with ⟨uR_inv, huR_inv⟩
  obtain ⟨M_P, hM_P⟩ := Ideal.Quotient.mk_surjective (mult_R * uR_inv)
  have hpK : C (p : S) ∈ K := by
    have hdiff : Q_P * M_P - C (p : S) ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hM_P]
      have hCp : mkR (C (p : S)) = (p : R) := map_natCast fR p
      rw [hCp, ← mul_assoc, hmul_p, mul_assoc, huR_inv, mul_one, sub_self]
    have h1 : C (p : S) = Q_P * M_P - (Q_P * M_P - C (p : S)) := by ring
    rw [h1]
    exact Ideal.sub_mem K (Ideal.mul_mem_right _ K (Ideal.mem_sup_right (Ideal.subset_span rfl)))
      (hΦK hdiff)
  -- Step 2: Construct Q' = C u_coeff * (X^(p^(r-1)) - 1)^d ∈ K and apply card_poly_quot_mod_p_of_monic!
  let Q' : S[X] := C u_coeff * (X ^ (p ^ (r - 1)) - 1) ^ d
  have hQ'K : Q' ∈ K := by
    let rem_R : R := fR u_coeff * (U - 1) ^ d * mkR (subU E2) + mkR (subU A_S) * C4
    obtain ⟨Rem_P, hRem_P⟩ := Ideal.Quotient.mk_surjective rem_R
    have hdiff : subU A_S * Q_P - C (p : S) * Rem_P - Q' ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul, map_mul, hRem_P]
      have hCp : mkR (C (p : S)) = (p : R) := map_natCast fR p
      have hQ'R : mkR Q' = fR u_coeff * (U - 1) ^ d := by
        dsimp [Q', U, t]; simp only [map_mul, map_pow, map_sub, map_one]; rfl
      rw [hCp, hQ'R, hQ_P_eq]
      dsimp [rem_R]
      have h1 : mkR (subU A_S) * (fR u_coeff * (U - 1) ^ d * mkR (subU W_S)) =
          fR u_coeff * (U - 1) ^ d * (mkR (subU A_S) * mkR (subU W_S)) := by ring
      rw [mul_add, h1, hE2_R]
      ring
    have h1 : Q' = subU A_S * Q_P - C (p : S) * Rem_P - (subU A_S * Q_P - C (p : S) * Rem_P - Q') := by
      ring
    rw [h1]
    exact Ideal.sub_mem K
      (Ideal.sub_mem K (Ideal.mul_mem_left K _ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        (Ideal.mul_mem_right _ K hpK))
      (hΦK hdiff)
  let ψ : F[X] := (X ^ (p ^ (r - 1)) - 1) ^ d
  have hψ_monic : ψ.Monic := by
    have hpos : 0 < p ^ (r - 1) := pow_pos hp.pos _
    have h1 : (X ^ (p ^ (r - 1)) - 1 : F[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : F) hpos.ne'
    exact h1.pow d
  have hψ_deg : ψ.natDegree = d * p ^ (r - 1) := by
    have hpos : 0 < p ^ (r - 1) := pow_pos hp.pos _
    have h1 : (X ^ (p ^ (r - 1)) - 1 : F[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : F) hpos.ne'
    rw [h1.natDegree_pow, show (X ^ (p ^ (r - 1)) - 1 : F[X]).natDegree = p ^ (r - 1) by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := p ^ (r - 1)) (r := (1 : F))]
  have hQ'_map : Q'.map D.π = C (D.π u_coeff) * ψ := by
    dsimp [Q', ψ]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one]
  have ⟨hfinK, hdvdK⟩ := card_poly_quot_mod_p_of_monic D hpK hQ'K hu_ne hψ_monic hQ'_map
  rw [hψ_deg] at hdvdK
  exact ⟨hfinK, hdvdK.trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f (Nat.mul_le_mul_right _ hd_le_p2)))⟩

/-- Higher layer (`1 ≤ r ≤ k`, `Φ_r = ∑_{j < p} X ^ (j * p ^ (r - 1))`) bound at `p ≥ 5`. -/
private lemma bound_p_high {p M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (hpm : ¬ p ∣ m) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h} (hωm : ω ^ m = 1) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∣
        p ^ (D.f * ((k - r + 1) * ((p - 1) * p ^ (r - 1)) + (p - 2) * p ^ (r - 1))) := by
  intro S N I_ω Φ
  by_cases hplus_ne : (D.π ω + 1) ^ m ≠ 1
  · have ⟨hfin, hcard⟩ := bound_p_high_unit hp (by omega) hm hr1 hrk D (ω := ω) (sgn := 1)
      (by simpa using hplus_ne) (by simp)
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  by_cases hminus_ne : (D.π ω + D.π (-1)) ^ m ≠ 1
  · have ⟨hfin, hcard⟩ := bound_p_high_unit hp (by omega) hm hr1 hrk D (ω := ω) (sgn := -1)
      hminus_ne (by simp [sub_eq_add_neg])
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  push Not at hplus_ne hminus_ne
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  let J := I_ω ⊔ Ideal.span {Φ}
  have hΦJ : Φ ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have ⟨hΦ_monic, hΦ_deg⟩ := phi_r_monic_deg (S := S) (p := p) (r := r) (by omega)
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have hpM_R : (p : R) ^ M = 0 := by
    have h1 : (p : R) = fR (p : S) := by rw [map_natCast]
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (p ^ (r - 1))
  have hU_rel : ∑ j ∈ Finset.range p, U ^ j = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    dsimp [Φ] at h0
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [U, t]
    rw [map_pow, ← pow_mul, mul_comm]
  have hUp : U ^ p = 1 := by
    have h1 := geom_sum_mul U p
    rw [hU_rel, zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have hω0 : D.π ω ≠ 0 := by
    intro hz
    have := congrArg D.π hωm
    rw [map_pow, hz, zero_pow hm.ne', map_one] at this
    exact zero_ne_one this
  have hωp1 : D.π ω + 1 ≠ 0 := by
    intro hz
    rw [hz, zero_pow hm.ne'] at hplus_ne
    exact zero_ne_one hplus_ne
  -- Compute (fR ω * t + 1) ^ (p ^ r * m) - 1 mod p^2 in R
  let α : S := ω ^ (p ^ (r - 1))
  have hα_step : (p : R) ∣ (fR ω * t + 1) ^ (p ^ (r - 1)) - (fR α * U + 1) := by
    have h1 := add_pow_prime_pow_mod_p hp (r - 1) (fR ω * t) 1
    rw [one_pow, mul_pow, ← map_pow] at h1
    exact h1
  rcases hα_step with ⟨B, hB⟩
  have hpow_r1 : (fR ω * t + 1) ^ (p ^ (r - 1)) = fR α * U + 1 + (p : R) * B := by
    linear_combination hB
  -- Helper: for any A, B in a ring, (A + p * B)^p = A^p + p^2 * C1
  have hpow_p_shift : ∀ (A B : R), ∃ C1 : R, (A + (p : R) * B) ^ p = A ^ p + (p : R) ^ 2 * C1 := by
    intro A B
    rcases add_mul_pow_expand A (p : R) B p hp.pos with ⟨q, hq⟩
    refine ⟨A ^ (p - 1) * B + q, ?_⟩
    rw [hq]; ring
  -- Helper: for any X_e in a ring, (X_e + 1)^p = X_e^p + 1 + p * ∑_{j=1}^{p-1} (C(p,j)/p) * X_e^j
  have hbin_p : ∀ {A : Type} [CommRing A] (x : A),
      (x + 1) ^ p = x ^ p + 1 + (p : A) * ∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : A) * x ^ j := by
    intro A _ x
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    have hbin_gen : ∀ n : ℕ, 1 ≤ n →
        (x + 1) ^ n = x ^ n + 1 + ∑ k ∈ Finset.range (n - 1), (Nat.choose n (k + 1) : A) * x ^ (k + 1) := by
      intro n hn
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self,
        Nat.cast_one, Nat.add_sub_cancel]
      have hcomm : (∑ k ∈ Finset.range q, x ^ (k + 1) * (Nat.choose (q + 1) (k + 1) : A)) =
          ∑ k ∈ Finset.range q, (Nat.choose (q + 1) (k + 1) : A) * x ^ (k + 1) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]; ring
    rw [hbin_gen p hp.one_le]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [add_comm 1 k]
    have hdvd : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  let c : S := α ^ p + 1
  let W : R := ∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * U ^ j
  have hpow_r : ∃ C1 : R, (fR ω * t + 1) ^ (p ^ r) = fR c + (p : R) * W + (p : R) ^ 2 * C1 := by
    rw [show r = (r - 1) + 1 by omega, pow_succ, pow_mul, hpow_r1]
    rcases hpow_p_shift (fR α * U + 1) B with ⟨C1, hC1⟩
    refine ⟨C1, ?_⟩
    rw [hC1, hbin_p (fR α * U)]
    have htop : (fR α * U) ^ p + 1 = fR c := by
      rw [mul_pow, hUp, mul_one, ← map_pow]; dsimp [c]; rw [map_add, map_one]
    have hW_eq : ∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : R) * (fR α * U) ^ j = W := by
      dsimp [W]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, map_mul, map_natCast, map_pow fR α j, mul_assoc]
    rw [htop, hW_eq]
  rcases hpow_r with ⟨C1, hC1⟩
  have hpow_rm : ∃ C2 : R, (fR ω * t + 1) ^ (p ^ r * m) =
      fR (c ^ m) + (p : R) * fR ((m : S) * c ^ (m - 1)) * W + (p : R) ^ 2 * C2 := by
    rw [pow_mul, hC1]
    have hrew : fR c + (p : R) * W + (p : R) ^ 2 * C1 = fR c + (p : R) * (W + (p : R) * C1) := by ring
    rw [hrew]
    rcases add_mul_pow_expand (fR c) (p : R) (W + (p : R) * C1) m hm with ⟨q, hq⟩
    refine ⟨(m : R) * (fR c) ^ (m - 1) * C1 + q, ?_⟩
    rw [hq]
    have hmR : fR (m : S) = (m : R) := map_natCast fR m
    simp only [map_mul, map_pow, hmR]
    ring
  rcases hpow_rm with ⟨C2, hC2⟩
  -- Use (α + 1)^(p * m) ≡ 1 (mod p^2) to eliminate c^m - 1!
  let W0 : S := ∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : S) * α ^ j
  have hp_αp1m : (p : S) ∣ (α + 1) ^ m - 1 := by
    rw [← D.hπ_ker]
    simp only [map_sub, map_pow, map_add, map_one]
    have hadd := add_pow_prime_pow_mod_p hp (r - 1) (D.π ω) 1
    rw [hpF, zero_dvd_iff, sub_eq_zero, one_pow] at hadd
    dsimp [α]
    rw [map_pow, ← hadd, ← pow_mul, mul_comm, pow_mul, hplus_ne, one_pow, sub_self]
  have hp2_αp1pm : (p : S) ^ 2 ∣ (α + 1) ^ (p * m) - 1 := by
    rw [mul_comm p m, pow_mul]
    have h := pow_prime_pow_sub_one_dvd hp 1 hp_αp1m
    rw [pow_one, add_sub_cancel] at h
    exact h
  have hp2_cm : (p : S) ^ 2 ∣ (c ^ m - 1) + (p : S) * ((m : S) * c ^ (m - 1) * W0) := by
    have hpow_α : (α + 1) ^ p = c + (p : S) * W0 := by dsimp [c, W0]; exact hbin_p α
    rcases add_mul_pow_expand c (p : S) W0 m hm with ⟨q, hq⟩
    have heq : (α + 1) ^ (p * m) - 1 =
        (c ^ m - 1) + (p : S) * ((m : S) * c ^ (m - 1) * W0) + (p : S) ^ 2 * q := by
      rw [pow_mul, hpow_α, hq]; ring
    rcases hp2_αp1pm with ⟨d, hd⟩
    refine ⟨d - q, ?_⟩
    linear_combination hd - heq
  rcases hp2_cm with ⟨d2, hd2⟩
  let u_coeff : S := (m : S) * c ^ (m - 1)
  let C3 : R := fR d2 + C2
  let q_R : R := fR u_coeff *
      (∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (U ^ j - 1)) +
      (p : R) * C3
  have hz0_eq : (fR ω * t + 1) ^ (p ^ r * m) - 1 = (p : R) * q_R := by
    rw [hC2]
    have hcm_R : fR (c ^ m) - 1 = -(p : R) * fR (u_coeff * W0) + (p : R) ^ 2 * fR d2 := by
      have h1 := congrArg fR hd2
      simp only [map_add, map_sub, map_one, map_mul, map_pow, map_natCast] at h1
      dsimp [u_coeff]
      have hmR : fR (m : S) = (m : R) := map_natCast fR m
      rw [map_mul, map_mul, map_pow, map_pow, hmR]
      linear_combination h1
    have hdiff_W : W - fR W0 =
        ∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (U ^ j - 1) := by
      dsimp [W, W0]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    dsimp [q_R, C3]
    rw [map_mul fR u_coeff W0] at hcm_R
    rw [← hdiff_W]
    linear_combination hcm_R
  -- Lift from p^r * m to N = p^k * m
  obtain ⟨u_lift, hu_lift, hlift⟩ := lift_odd_prime_pow hp (by omega) hpM_R (k - r) ⟨q_R, hz0_eq⟩
  have hN_eq : N = p ^ r * m * p ^ (k - r) := by
    dsimp [N]
    have : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    rw [this]; ring
  have hgN_R : (fR ω * t + 1) ^ N - 1 = (p : R) ^ (k - r + 1) * (u_lift * q_R) := by
    rw [hN_eq, pow_mul, show (fR ω * t + 1) ^ (p ^ r * m) =
        1 + ((fR ω * t + 1) ^ (p ^ r * m) - 1) by ring, hlift, hz0_eq, pow_succ]
    ring
  obtain ⟨Q_P, hQ_P⟩ := Ideal.Quotient.mk_surjective q_R
  have hprod_mem : C ((p : S) ^ (k - r + 1)) * Q_P ∈ J := by
    rcases hu_lift.exists_right_inv with ⟨u_inv, hu_inv⟩
    obtain ⟨U_P, hU_P⟩ := Ideal.Quotient.mk_surjective u_inv
    have hdiff : ((C ω * X + 1) ^ N - 1) * U_P - C ((p : S) ^ (k - r + 1)) * Q_P ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change ((fR ω * t + 1) ^ N - 1) * mkR U_P - fR ((p : S) ^ (k - r + 1)) * mkR Q_P = 0
      rw [hgN_R, hU_P, hQ_P, map_pow, map_natCast]
      have h1 : (p : R) ^ (k - r + 1) * (u_lift * q_R) * u_inv =
          (p : R) ^ (k - r + 1) * ((u_lift * u_inv) * q_R) := by ring
      rw [h1, hu_inv, one_mul, sub_self]
    have hgp : (C ω * X + 1) ^ N - 1 ∈ J :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h1 : C ((p : S) ^ (k - r + 1)) * Q_P =
        ((C ω * X + 1) ^ N - 1) * U_P -
          (((C ω * X + 1) ^ N - 1) * U_P - C ((p : S) ^ (k - r + 1)) * Q_P) := by ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgp) (Ideal.mem_sup_right hdiff)
  have hfac1 := card_poly_quot_monic_p_pow D
    (I := J ⊔ Ideal.span ({C ((p : S) ^ (k - r + 1))} : Set S[X])) hΦ_monic
    (Ideal.mem_sup_left hΦJ) (k - r + 1) (Ideal.mem_sup_right (Ideal.subset_span rfl))
  rw [hΦ_deg] at hfac1
  have hα_ne : D.π α ≠ 0 := by dsimp [α]; rw [map_pow]; exact pow_ne_zero _ hω0
  have hu_ne : D.π u_coeff ≠ 0 := by
    dsimp [u_coeff, c]
    have hmF : D.π (m : S) ≠ 0 := by
      rw [map_natCast]; intro h0; exact hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
    have hαp1 : D.π (α ^ p + 1) ≠ 0 := by
      rw [map_add, map_pow, map_one]
      intro h0
      have hadd := add_pow_prime_pow_mod_p hp 1 (D.π α) 1
      rw [pow_one, one_pow, hpF, zero_dvd_iff, sub_eq_zero] at hadd
      have hαm1 : D.π α + 1 = 0 := eq_zero_of_pow_eq_zero (by rw [hadd]; exact h0)
      have hadd2 := add_pow_prime_pow_mod_p hp (r - 1) (D.π ω) 1
      rw [hpF, zero_dvd_iff, sub_eq_zero, one_pow] at hadd2
      have hωp1_0 : (D.π ω + 1) ^ (p ^ (r - 1)) = 0 := by
        rw [hadd2, ← map_pow]; exact hαm1
      exact hωp1 (eq_zero_of_pow_eq_zero hωp1_0)
    rw [map_mul, map_pow]
    exact mul_ne_zero hmF (pow_ne_zero _ hαp1)
  have hfac2 := bound_p_high_qfac hp hp5 D hΦJ hu_ne hα_ne hQ_P
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {C ((p : S) ^ (k - r + 1))})) := hfac1.1
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) := hfac2.1
  have ⟨hfinJ, hdvdJ⟩ := card_quotient_dvd_mul J (C ((p : S) ^ (k - r + 1))) Q_P hprod_mem
  refine ⟨hfinJ, hdvdJ.trans ?_⟩
  have hmul := mul_dvd_mul hfac1.2 hfac2.2
  rw [← pow_add, mul_assoc D.f, ← mul_add] at hmul
  exact hmul

/-- Combined `r = 0..k` bound on a single `ω`-factor `X ^ (p ^ k) - 1`, parameterized by
the `r = 0` exponent `e₀` (`k + 1` for regular `ω`, `k + m` for exceptional `ω`). -/
private lemma bound_p_root_with_r0 {p M m k e0 : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h} (hωm : ω ^ m = 1)
    (hr0 : Finite ((AdjoinRoot D.h)[X] ⧸
        (Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ (p ^ k * m) - 1, (C ω * X - 1) ^ (p ^ k * m) - 1} ⊔
          Ideal.span {X - 1})) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸
        (Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ (p ^ k * m) - 1, (C ω * X - 1) ^ (p ^ k * m) - 1} ⊔
          Ideal.span {X - 1})) ∣ p ^ (D.f * e0)) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ I_ω) ∧ Nat.card (S[X] ⧸ I_ω) ∣ p ^ (D.f * (e0 + (2 * p ^ k - 2 - k))) := by
  intro S N I_ω
  let factors : List S[X] :=
    (X - 1) :: (List.range k).map (fun i => ∑ j ∈ Finset.range p, X ^ (j * p ^ i))
  have hprod_eq : factors.prod = X ^ (p ^ k) - 1 := by
    have hstep : ∀ n : ℕ,
        ((X - 1 : S[X]) :: (List.range n).map (fun i => ∑ j ∈ Finset.range p, X ^ (j * p ^ i))).prod =
        X ^ (p ^ n) - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.prod_cons,
          List.prod_append, List.prod_singleton]
        simp only [List.prod_cons] at ih
        rw [← mul_assoc, ih]
        have hsum : ∑ j ∈ Finset.range p, (X ^ (j * p ^ n) : S[X]) =
            ∑ j ∈ Finset.range p, (X ^ (p ^ n) : S[X]) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm]
        rw [hsum, mul_comm (X ^ (p ^ n) - 1), geom_sum_mul, ← pow_mul, ← pow_succ]
    exact hstep k
  have hprod_mem : factors.prod ∈ I_ω := by
    rw [hprod_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hfin_all : ∀ P ∈ factors, Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {P})) := by
    intro P hP
    dsimp [factors] at hP
    rcases List.mem_cons.mp hP with rfl | hP
    · exact hr0.1
    · rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have := (bound_p_high (k := k) (r := i + 1) hp hp5 hm hpm (by omega) (by omega) D hωm).1
      simpa using this
  have ⟨hfin_tot, hdvd_tot⟩ := card_quotient_dvd_list_prod I_ω factors hprod_mem hfin_all
  refine ⟨hfin_tot, hdvd_tot.trans ?_⟩
  have hbound_list :
      (factors.map (fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P})))).prod ∣
      p ^ (D.f * (e0 +
        ((List.range k).map (fun i => (k - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum)) := by
    dsimp [factors]
    simp only [List.map_cons, List.prod_cons, List.map_map]
    have hd2 : ∀ L : List ℕ, (∀ i ∈ L, i < k) →
        (L.map ((fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P}))) ∘
          fun i => ∑ j ∈ Finset.range p, X ^ (j * p ^ i))).prod ∣
        p ^ (D.f * (L.map (fun i => (k - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, Function.comp_apply,
          mul_add, pow_add]
        have hi : i < k := hL i (List.mem_cons_self ..)
        have hstep := (bound_p_high (k := k) (r := i + 1) hp hp5 hm hpm (by omega) (by omega) D hωm).2
        exact mul_dvd_mul (by simpa [mul_add, pow_add] using hstep)
          (ih (fun j hj => hL j (List.mem_cons_of_mem i hj)))
    have hd2' := hd2 (List.range k) (fun i hi => List.mem_range.mp hi)
    rw [mul_add, pow_add]
    exact mul_dvd_mul hr0.2 hd2'
  refine hbound_list.trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f ?_))
  -- Exact identity: ∑_{i < n} ((n - i) * (p - 1) * p^i + (p - 2) * p^i) + n + 2 = 2 * p^n
  have hgeom : ∀ n : ℕ, ((List.range n).map (fun i => (p - 1) * p ^ i)).sum + 1 = p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have h1 : p ^ (n + 1) = p ^ n + (p - 1) * p ^ n := by
        calc p ^ (n + 1) = p ^ n * p := pow_succ p n
          _ = p ^ n * ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
          _ = p ^ n + (p - 1) * p ^ n := by ring
      omega
  have hexact : ∀ n : ℕ,
      ((List.range n).map (fun i => (n - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum +
        n + 2 = 2 * p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hshift :
          ((List.range n).map (fun i => (n + 1 - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum =
          ((List.range n).map (fun i => (n - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum +
          ((List.range n).map (fun i => (p - 1) * p ^ i)).sum := by
        have haux : ∀ L : List ℕ, (∀ i ∈ L, i < n) →
            (L.map (fun i => (n + 1 - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum =
            (L.map (fun i => (n - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum +
            (L.map (fun i => (p - 1) * p ^ i)).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons a as iha =>
            have ha := hL a (List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons]
            have hsub : n + 1 - (a + 1) + 1 = (n - (a + 1) + 1) + 1 := by omega
            rw [hsub, add_mul, one_mul, iha (fun b hb => hL b (List.mem_cons_of_mem a hb))]
            ring
        exact haux (List.range n) (fun i hi => List.mem_range.mp hi)
      have hg := hgeom n
      have htail : (n + 1 - (n + 1) + 1) * ((p - 1) * p ^ n) + (p - 2) * p ^ n =
          (2 * p - 3) * p ^ n := by
        have hsub : n + 1 - (n + 1) + 1 = 1 := by omega
        rw [hsub, one_mul, ← add_mul]
        congr 1; omega
      have hpow : 2 * p ^ (n + 1) = 2 * p ^ n + (2 * p - 2) * p ^ n := by
        rw [pow_succ]
        have h2p : 2 * p = 2 + (2 * p - 2) := by omega
        calc 2 * (p ^ n * p) = p ^ n * (2 * p) := by ring
          _ = p ^ n * (2 + (2 * p - 2)) := by rw [← h2p]
          _ = 2 * p ^ n + (2 * p - 2) * p ^ n := by ring
      have hstep_p : (2 * p - 3) * p ^ n + p ^ n = (2 * p - 2) * p ^ n := by
        have : (2 * p - 3) + 1 = 2 * p - 2 := by omega
        calc (2 * p - 3) * p ^ n + p ^ n = ((2 * p - 3) + 1) * p ^ n := by ring
          _ = (2 * p - 2) * p ^ n := by rw [this]
      rw [hshift, htail]
      omega
  have h1 := hexact k
  omega

end OMA.P_arxiv_2607_15741_R1_H2_R1_H2

open Polynomial OMA.S_arxiv_2607_15741 OMA.R_arxiv_2607_15741_R1
  OMA.P_arxiv_2607_15741_R1_H2_R1_H2

theorem result : OMA.R_arxiv_2607_15741_R1_H2_R1.H2 := by
  intro N hN _h6 p hp hp5 hpN
  let k : ℕ := N.factorization p
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd hN.ne' hpN
  let m : ℕ := N / p ^ k
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  have hN_eq : N = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hN_eq
    omega
  have hpm : ¬ p ∣ m := by
    have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hN.ne'
    exact hp.coprime_iff_not_dvd.mp hcop
  have : Finite (RingAt N) := finite_ringAt hN
  let v : ℕ := (Nat.card (RingAt N)).factorization p
  let M : ℕ := v + 3
  have hM3 : 3 ≤ M := by omega
  have hv_le_Q0 : v ≤
      (Nat.card ((ZMod (p ^ M))[X] ⧸
        Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X]))).factorization p := by
    rw [← card_ringAt_quot_p_pow_eq N p M]
    exact factorization_eq_of_quotient_p_pow hp (by omega : v ≤ M)
  obtain ⟨F, _, _, _, ⟨D⟩⟩ := exists_unramifiedData hp (by omega : 1 ≤ M) hm_pos hpm
  let S := AdjoinRoot D.h
  let I_S : Ideal S[X] := Ideal.span {X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1}
  let Q0 := (ZMod (p ^ M))[X] ⧸
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])
  have hcard_base : Nat.card (S[X] ⧸ I_S) = (Nat.card Q0) ^ D.f := by
    simpa [S, I_S, Q0, D.hh_deg] using card_base_change_adjoinRoot D.hh_monic N
  -- Find b with p^k * b ≡ 1 [MOD m]
  have hcop_pk_m : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (p ^ k * b) % m = 1 % m := by
    by_cases hm1 : m = 1
    · exact ⟨1, by rw [hm1]; simp [Nat.mod_one]⟩
    · have : NeZero m := ⟨hm_pos.ne'⟩
      have : Fact (1 < m) := ⟨by omega⟩
      let u : (ZMod m)ˣ := ZMod.unitOfCoprime (p ^ k) hcop_pk_m
      refine ⟨(u⁻¹ : (ZMod m)ˣ).val.val, ?_⟩
      have h1 : ((p ^ k * (u⁻¹ : (ZMod m)ˣ).val.val : ℕ) : ZMod m) = (1 : ZMod m) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        exact u.mul_inv
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      rw [h2, Nat.mod_eq_of_lt (by omega)]
  have hpow_b : ∀ ω ∈ D.roots, (ω ^ b) ^ (p ^ k) = ω ∧ (ω ^ b) ^ m = 1 ∧ D.σ (ω ^ b) = (ω ^ b) ^ p := by
    intro ω hω
    have ⟨hωm, hωσ⟩ := D.hroots_mem ω hω
    refine ⟨?_, ?_, ?_⟩
    · rw [← pow_mul, mul_comm b (p ^ k)]
      by_cases hm1 : m = 1
      · have hω1 : ω = 1 := by
          calc ω = ω ^ 1 := (pow_one ω).symm
            _ = ω ^ m := congrArg (ω ^ ·) hm1.symm
            _ = 1 := hωm
        rw [hω1, one_pow]
      · have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1] at hb
        have heq : p ^ k * b = m * ((p ^ k * b) / m) + 1 := by
          rw [← hb]; exact (Nat.div_add_mod (p ^ k * b) m).symm
        calc ω ^ (p ^ k * b) = ω ^ (m * ((p ^ k * b) / m) + 1) := congrArg (ω ^ ·) heq
          _ = ω ^ (m * ((p ^ k * b) / m)) * ω := pow_succ ω _
          _ = (ω ^ m) ^ ((p ^ k * b) / m) * ω := by rw [pow_mul]
          _ = ω := by rw [hωm, one_pow, one_mul]
    · rw [← pow_mul, mul_comm b m, pow_mul, hωm, one_pow]
    · rw [map_pow, hωσ, ← pow_mul, mul_comm p b, pow_mul]
  -- Split X^N - 1 = ∏_{ω ∈ D.roots} (X^(p^k) - C ((ω^b)^(p^k)))
  let polyList : List S[X] := D.roots.map (fun ω => X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k)))
  have hpolyList_prod : polyList.prod = X ^ N - 1 := by
    have hcomp := congrArg (Polynomial.eval₂RingHom C (X ^ (p ^ k))) D.hroots_prod
    have hL : Polynomial.eval₂RingHom C (X ^ (p ^ k)) ((D.roots.map (fun ω => X - C ω)).prod) =
        polyList.prod := by
      rw [map_list_prod, List.map_map]
      dsimp [polyList]
      congr 1
      refine List.map_congr_left fun ω hω => ?_
      change Polynomial.eval₂ C (X ^ (p ^ k)) (X - C ω) = X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, (hpow_b ω hω).1]
    have hR : Polynomial.eval₂RingHom C (X ^ (p ^ k)) (X ^ m - 1 : S[X]) = X ^ N - 1 := by
      rw [map_sub, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        ← pow_mul, ← hN_eq]
    rw [hL, hR] at hcomp
    exact hcomp
  have hpolyList_mem : polyList.prod ∈ I_S := by
    rw [hpolyList_prod]; exact Ideal.subset_span (Set.mem_insert _ _)
  -- Per-root exponent function: e0(ω) = k + m if H_F(π(ω^b)) = 0, else k + 1
  let H_F : F[X] := fermatQuotPoly p F
  classical
  let expAt : S → ℕ := fun ω =>
    (if H_F.eval (D.π (ω ^ b)) = 0 then k + m else k + 1) + (2 * p ^ k - 2 - k)
  have hfactor_bound : ∀ ω ∈ D.roots,
      Finite (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})) ∧
      Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})) ∣
        p ^ (D.f * expAt ω) := by
    intro ω hω
    let ω' := ω ^ b
    have ⟨_, hω'm, hω'σ⟩ := hpow_b ω hω
    have hω'_mem : ω' ∈ D.roots := mem_roots_of_pow_eq_one hm_pos hpm D hω'm
    have hω'_unit : IsUnit ω' :=
      isUnit_iff_exists_inv.mpr ⟨ω' ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm_pos, hω'm]⟩
    have hsup_eq : I_S ⊔ Ideal.span {X ^ (p ^ k) - C (ω' ^ (p ^ k))} =
        Ideal.span {X ^ (p ^ k) - C (ω' ^ (p ^ k)), (X + 1) ^ N - 1, (X - 1) ^ N - 1} := by
      apply le_antisymm
      · refine sup_le ?_ (Ideal.span_mono (by intro x hx; simp at hx; subst hx; simp))
        refine Ideal.span_le.mpr ?_
        rintro f (rfl | rfl | rfl)
        · have h1 : (X ^ (p ^ k) - C (ω' ^ (p ^ k)) : S[X]) ∣
              (X ^ (p ^ k)) ^ m - (C (ω' ^ (p ^ k))) ^ m := sub_dvd_pow_sub_pow _ _ m
          have hpow1 : (X ^ (p ^ k) : S[X]) ^ m = X ^ N := by rw [← pow_mul, ← hN_eq]
          have hpow2 : (C (ω' ^ (p ^ k)) : S[X]) ^ m = 1 := by
            rw [← map_pow, ← pow_mul, mul_comm (p ^ k) m, pow_mul, hω'm, one_pow, map_one]
          rw [hpow1, hpow2] at h1
          rcases h1 with ⟨q, hq⟩
          rw [hq]
          exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · refine Ideal.span_le.mpr ?_
        rintro f (rfl | rfl | rfl)
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [hsup_eq]
    have ⟨hfin_tr, hcard_tr⟩ := card_change_var_omega hω'_unit (p ^ k) N
    rw [hcard_tr]
    dsimp [expAt]
    by_cases hH0 : H_F.eval (D.π ω') = 0
    · rw [if_pos hH0]
      have hr0 := bound_p_zero_exceptional (k := k) hp hp5 hm_pos hpm D hω'_mem
      have hb := bound_p_root_with_r0 (k := k) hp hp5 hm_pos hpm D hω'm hr0
      rw [← hN_eq] at hb
      exact ⟨hfin_tr hb.1, hb.2⟩
    · rw [if_neg hH0]
      have hr0 := bound_p_zero_regular (k := k) hp (by omega) hM3 hm_pos hpm D hω'σ hH0
      have hb := bound_p_root_with_r0 (k := k) hp hp5 hm_pos hpm D hω'm hr0
      rw [← hN_eq] at hb
      exact ⟨hfin_tr hb.1, hb.2⟩
  have hfin_all : ∀ P ∈ polyList, Finite (S[X] ⧸ (I_S ⊔ Ideal.span {P})) := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨ω, hω, rfl⟩
    exact (hfactor_bound ω hω).1
  have ⟨hfin_IS, hdvd_IS⟩ := card_quotient_dvd_list_prod I_S polyList hpolyList_mem hfin_all
  -- Count exceptions: at most p - 1 elements ω ∈ D.roots satisfy H_F(π(ω^b)) = 0
  let excList : List S := D.roots.filter (fun ω => H_F.eval (D.π (ω ^ b)) = 0)
  have hexc_le : excList.length ≤ p - 1 := by
    have ⟨hHF_ne, hHF_deg⟩ := fermatQuotPoly_ne_zero_and_deg (F := F) hp
    -- Map ω ↦ D.π (ω ^ b) is injective on D.roots (since (π (ω^b))^(p^k) = π ω!)
    have hmap_nodup : (excList.map (fun ω => D.π (ω ^ b))).Nodup := by
      have hsub_nd : (D.roots.map (fun ω => D.π (ω ^ b))).Nodup := by
        have hcomp : (D.roots.map (fun ω => D.π (ω ^ b))).map (· ^ (p ^ k)) = D.roots.map D.π := by
          rw [List.map_map]
          refine List.map_congr_left fun ω hω => ?_
          change (D.π (ω ^ b)) ^ (p ^ k) = D.π ω
          rw [← map_pow, (hpow_b ω hω).1]
        exact List.Nodup.of_map (· ^ (p ^ k)) (hcomp.symm ▸ D.hroots_nodup)
      have hsub_list : excList.Sublist D.roots := List.filter_sublist
      exact hsub_nd.sublist (hsub_list.map _)
    have hsub_roots : ((excList.map (fun ω => D.π (ω ^ b))) : Multiset F) ≤ H_F.roots := by
      rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hmap_nodup)]
      intro y hy
      rw [Multiset.mem_coe, List.mem_map] at hy
      rcases hy with ⟨ω, hω, rfl⟩
      have hfilt := List.mem_filter.mp hω
      rw [Polynomial.mem_roots hHF_ne, Polynomial.IsRoot.def]
      exact of_decide_eq_true hfilt.2
    calc excList.length
        = (excList.map (fun ω => D.π (ω ^ b))).length := (List.length_map _).symm
      _ = ((excList.map (fun ω => D.π (ω ^ b))) : Multiset F).card := (Multiset.coe_card _).symm
      _ ≤ H_F.roots.card := Multiset.card_le_card hsub_roots
      _ ≤ H_F.natDegree := Polynomial.card_roots' H_F
      _ ≤ p - 1 := hHF_deg
  -- Sum expAt over D.roots
  have hsum_bound : (D.roots.map expAt).sum ≤ (k + 2) * N := by
    have hsplit_sum : ∀ L : List S,
        (L.map expAt).sum ≤
          L.length * (k + 1 + (2 * p ^ k - 2 - k)) +
            (L.filter (fun ω => H_F.eval (D.π (ω ^ b)) = 0)).length * m := by
      intro L
      induction L with
      | nil => simp
      | cons ω rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        dsimp [expAt]
        by_cases hH0 : H_F.eval (D.π (ω ^ b)) = 0
        · rw [if_pos hH0, if_pos (decide_eq_true hH0), List.length_cons]
          have h1 : (rest.length + 1) * (k + 1 + (2 * p ^ k - 2 - k)) +
              ((rest.filter (fun ω => decide (H_F.eval (D.π (ω ^ b)) = 0))).length + 1) * m =
              (rest.length * (k + 1 + (2 * p ^ k - 2 - k)) +
                (rest.filter (fun ω => decide (H_F.eval (D.π (ω ^ b)) = 0))).length * m) +
              (k + 1 + (2 * p ^ k - 2 - k) + m) := by ring
          change k + m + (2 * p ^ k - 2 - k) + (rest.map expAt).sum ≤ _
          rw [h1]
          omega
        · rw [if_neg hH0, if_neg (by simpa using hH0)]
          have h1 : (rest.length + 1) * (k + 1 + (2 * p ^ k - 2 - k)) =
              rest.length * (k + 1 + (2 * p ^ k - 2 - k)) + (k + 1 + (2 * p ^ k - 2 - k)) := by ring
          change k + 1 + (2 * p ^ k - 2 - k) + (rest.map expAt).sum ≤ _
          rw [h1]
          omega
    have h1 := hsplit_sum D.roots
    rw [D.hroots_len] at h1
    have hpk_ge : p ≤ p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have h2pk_ge : k + 2 ≤ 2 * p ^ k := by
      have hk_le : k ≤ p ^ k := le_of_lt (Nat.lt_pow_self hp.one_lt)
      omega
    have h3pk_le : (2 * p ^ k - 1 + (p - 1)) ≤ (k + 2) * p ^ k := by
      have h3 : 3 * p ^ k ≤ (k + 2) * p ^ k := Nat.mul_le_mul_right _ (by omega)
      omega
    have hstep1 : k + 1 + (2 * p ^ k - 2 - k) = 2 * p ^ k - 1 := by omega
    rw [hstep1] at h1
    have hstep2 : m * (2 * p ^ k - 1) + excList.length * m ≤ m * (2 * p ^ k - 1) + (p - 1) * m :=
      Nat.add_le_add_left (Nat.mul_le_mul_right m hexc_le) _
    have hstep3 : m * (2 * p ^ k - 1) + (p - 1) * m = (2 * p ^ k - 1 + (p - 1)) * m := by ring
    have hstep4 : (2 * p ^ k - 1 + (p - 1)) * m ≤ (k + 2) * p ^ k * m :=
      Nat.mul_le_mul_right m h3pk_le
    rw [hN_eq]
    calc (D.roots.map expAt).sum
        ≤ m * (2 * p ^ k - 1) + excList.length * m := h1
      _ ≤ m * (2 * p ^ k - 1) + (p - 1) * m := hstep2
      _ = (2 * p ^ k - 1 + (p - 1)) * m := hstep3
      _ ≤ (k + 2) * p ^ k * m := hstep4
      _ = (k + 2) * (p ^ k * m) := by ring
  -- Product bound over D.roots
  have hprod_bound :
      (polyList.map (fun P => Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {P})))).prod ∣
      p ^ (D.f * (D.roots.map expAt).sum) := by
    have haux : ∀ L : List S, (∀ ω ∈ L, ω ∈ D.roots) →
        (L.map (fun ω => Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})))).prod ∣
        p ^ (D.f * (L.map expAt).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons ω rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, pow_add]
        exact mul_dvd_mul (hfactor_bound ω (hL ω (List.mem_cons_self ..))).2
          (ih (fun x hx => hL x (List.mem_cons_of_mem ω hx)))
    dsimp [polyList]
    rw [List.map_map]
    exact haux D.roots (fun _ h => h)
  have hdvd_final : (Nat.card Q0) ^ D.f ∣ p ^ (D.f * ((k + 2) * N)) := by
    rw [← hcard_base]
    exact (hdvd_IS.trans hprod_bound).trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f hsum_bound))
  have hQ0_pos : 0 < Nat.card Q0 := by
    have : 0 < Nat.card (S[X] ⧸ I_S) := Nat.card_pos
    rw [hcard_base] at this
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow D.hf_pos.ne'] at this; omega
  have hfac_le : ((Nat.card Q0) ^ D.f).factorization p ≤ (p ^ (D.f * ((k + 2) * N))).factorization p :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ hQ0_pos.ne')
      (pow_ne_zero _ hp.ne_zero)).mpr hdvd_final p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hp.factorization_pow, Finsupp.single_eq_same] at hfac_le
  have hQ0_fac : (Nat.card Q0).factorization p ≤ (k + 2) * N :=
    Nat.le_of_mul_le_mul_left hfac_le D.hf_pos
  exact hv_le_Q0.trans hQ0_fac

end Child1

theorem OMA.solution : OMA.R_arxiv_2607_15741_R1.H2 := OMA.R_arxiv_2607_15741_R1_H2_R1.main Child0.result Child1.result
