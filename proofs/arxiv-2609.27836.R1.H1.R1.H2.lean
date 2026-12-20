import OMAReductions.R_arxiv_2609_27836_R1_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from arxiv-2609.27836.R1.H1.R1.H2.R1 (5a7f9f762740be1d84c96d13ddabb8ae2b2dea07).

-- Reduction arxiv-2609.27836.R1.H1.R1.H2.R1 of step arxiv-2609.27836.R1.H1.R1.H2
-- Credit: @zepedroc
-- Rayleigh comparison adapted from proofs/arxiv-2609.27836.R1.H2.lean (@claudevsmith-coder).

/-!
Reduction of arxiv-2609.27836.R1.H1.R1.H2.
The birth–death construction specializes the rare-state method of Xiang and Zhang,
arXiv:2609.27836v3, §9, to a path graph. In state i the unnormalized mass is t^(2i).
A path reaching the deepest state d first has an initial-index-plus-upward-step
count of at least d. At order t^(2d), complete excursions are single mountains.
-/

open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836

namespace OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1

private def up {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.lastCases 0 (fun k => if j = k.succ then a * t ^ 2 else 0) i

private def down {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.cases 0 (fun k => if j = k.castSucc then a else 0) i

private def chain {d : ℕ} (a t : ℝ) : StateKernel (d + 1) :=
  fun i j => up a t i j + down a i j +
    if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0

private noncomputable def law (d : ℕ) (t : ℝ) (i : Fin (d + 1)) : ℝ :=
  (t ^ 2) ^ i.val / (∑ j : Fin (d + 1), (t ^ 2) ^ j.val)

private lemma law_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (i : Fin (d + 1)) :
    0 < law d t i := by
  unfold law
  exact div_pos (by positivity) (Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty)

private lemma sum_law (d : ℕ) {t : ℝ} (ht : 0 < t) : (∑ i, law d t i) = 1 := by
  unfold law
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun _ _ => pow_pos (sq_pos_of_pos ht) _) Finset.univ_nonempty).ne'

private lemma law_succ {d : ℕ} (t : ℝ) (i : Fin d) :
    law d t i.succ = t ^ 2 * law d t i.castSucc := by
  simp only [law, Fin.val_succ, Fin.val_castSucc, pow_succ (t ^ 2) i.val]
  rw [mul_comm ((t ^ 2) ^ i.val), mul_div_assoc]

private lemma arrows_balance {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    law d t i * up a t i j = law d t j * down a j i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [show up a t (Fin.last d) j = 0 by simp [up], mul_zero]
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [down]
    · have h : Fin.last d ≠ l.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [down, h]
  · have hup : up a t k.castSucc j = if j = k.succ then a * t ^ 2 else 0 := by
      simp [up]
    rw [hup]
    by_cases hj : j = k.succ
    · subst j
      simp [down, law_succ]
      ring
    · revert hj
      refine Fin.cases ?_ (fun l => ?_) j
      · intro hj0
        simp [down, hj0]
      · intro hj
        have h : k ≠ l := fun e => hj (congrArg Fin.succ e.symm)
        simp [down, h, h.symm]

private lemma sum_up_le {d : ℕ} (a t : ℝ) (ha : 0 ≤ a) (i : Fin (d + 1)) :
    (∑ j, up a t i j) ≤ a * t ^ 2 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [up, mul_nonneg ha (sq_nonneg t)]
  · simp [up, Finset.sum_ite_eq']

private lemma sum_down_le {d : ℕ} (a : ℝ) (ha : 0 ≤ a) (i : Fin (d + 1)) :
    (∑ j, down a i j) ≤ a := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [down] using ha
  · simp [down, Finset.sum_ite_eq']

private lemma chain_parts {d : ℕ} {a t : ℝ} (ha : 0 ≤ a) (hrow : a + a * t ^ 2 ≤ 1)
    (i j : Fin (d + 1)) :
    0 ≤ up a t i j ∧ 0 ≤ down a i j ∧
      0 ≤ (if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Fin.lastCases (by simp [up]) (fun k => ?_) i
    simp only [up, Fin.lastCases_castSucc]
    split_ifs <;> positivity
  · refine Fin.cases (by simp [down]) (fun k => ?_) i
    simp only [down, Fin.cases_succ]
    split_ifs <;> positivity
  · split_ifs
    · linarith [sum_up_le a t ha i, sum_down_le a ha i]
    · exact le_rfl

private lemma chain_nonneg {d : ℕ} {a t : ℝ} (ha : 0 ≤ a) (hrow : a + a * t ^ 2 ≤ 1)
    (i j : Fin (d + 1)) : 0 ≤ chain a t i j := by
  obtain ⟨hu, hd, hdiag⟩ := chain_parts ha hrow i j
  exact add_nonneg (add_nonneg hu hd) hdiag

private lemma arc_pow {m : ℕ} {P : StateKernel m} (hn : ∀ i j, 0 ≤ P i j)
    {i j k : Fin m} {p q : ℕ} (hp : 0 < (P ^ p) i j) (hq : 0 < (P ^ q) j k) :
    0 < (P ^ (p + q)) i k := by
  have hn' : ∀ (l : ℕ) (x y : Fin m), 0 ≤ (P ^ l) x y := by
    intro l
    induction l with
    | zero =>
      intro x y
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ l ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih _ _) (hn _ _)
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hp hq)
    (Finset.single_le_sum
      (f := fun z => (P ^ p) i z * (P ^ q) z k)
      (fun z _ => mul_nonneg (hn' p i z) (hn' q z k)) (Finset.mem_univ j))

private lemma chain_reversible {d : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hrow : a + a * t ^ 2 ≤ 1) : ReversibleKernel (chain (d := d) a t) (law d t) := by
  have hnn := chain_nonneg (d := d) ha.le hrow
  refine ⟨law_pos d ht, sum_law d ht, hnn, ?_, ?_, ?_⟩
  · intro i
    simp only [chain, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp only [chain, if_neg h, if_neg (Ne.symm h), add_zero, mul_add]
      rw [arrows_balance a t i j, ← arrows_balance a t j i]
      exact add_comm _ _
  · have hu (i : Fin d) : 0 < chain a t i.castSucc i.succ := by
      obtain ⟨_, hd, hdiag⟩ := chain_parts ha.le hrow i.castSucc i.succ
      have h : up a t i.castSucc i.succ = a * t ^ 2 := by simp [up]
      change 0 < up a t i.castSucc i.succ + down a i.castSucc i.succ + _
      rw [h]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) hd) hdiag
    have hd (i : Fin d) : 0 < chain a t i.succ i.castSucc := by
      obtain ⟨hu, _, hdiag⟩ := chain_parts ha.le hrow i.succ i.castSucc
      have h : down a i.succ i.castSucc = a := by simp [down]
      change 0 < up a t i.succ i.castSucc + down a i.succ i.castSucc + _
      rw [h]
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hu ha) hdiag
    have hreach (i : Fin (d + 1)) : (∃ k : ℕ, 0 < ((chain a t : StateKernel (d + 1)) ^ k) 0 i) ∧
        (∃ k : ℕ, 0 < ((chain a t : StateKernel (d + 1)) ^ k) i 0) := by
      induction i using Fin.induction with
      | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      | succ i ih =>
        obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ih
        exact ⟨⟨p + 1, arc_pow hnn hp (by simpa using hu i)⟩,
          ⟨1 + q, arc_pow hnn (by simpa using hd i) hq⟩⟩
    intro i j
    obtain ⟨p, hp⟩ := (hreach i).2
    obtain ⟨q, hq⟩ := (hreach j).1
    exact ⟨p + q, arc_pow hnn hp hq⟩

private lemma variance_le_anchored {m : ℕ} {π f : Fin m → ℝ} (hπ : ∑ i, π i = 1)
    (c : ℝ) : variance π f ≤ ∑ i, π i * (f i - c) ^ 2 := by
  let μ := ∑ i, π i * f i
  have hc : (∑ i, π i * (f i - μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ, one_mul, μ, sub_self]
  have hid (i : Fin m) : π i * (f i - c) ^ 2 = π i * (f i - μ) ^ 2 +
      π i * (f i - μ) * (2 * (μ - c)) + π i * (μ - c) ^ 2 := by ring
  change (∑ i, π i * (f i - μ) ^ 2) ≤ _
  simp only [hid, Finset.sum_add_distrib, ← Finset.sum_mul, hc, hπ,
    zero_mul, add_zero, one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma positive_variance {m : ℕ} (hm : 2 ≤ m) {π : Fin m → ℝ}
    (hπ : ∀ i, 0 < π i) : ∃ f : Fin m → ℝ, 0 < variance π f := by
  let f : Fin m → ℝ := fun i => i.val
  let μ := ∑ i, π i * f i
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hi : f i = 0 := by change (↑(0 : ℕ) : ℝ) = 0; norm_num
  have hj : f j = 1 := by change (↑(1 : ℕ) : ℝ) = 1; norm_num
  have term (k : Fin m) : π k * (f k - μ) ^ 2 ≤ variance π f := by
    change π k * (f k - μ) ^ 2 ≤ ∑ l, π l * (f l - μ) ^ 2
    exact Finset.single_le_sum (f := fun l => π l * (f l - μ) ^ 2)
      (fun l _ => mul_nonneg (hπ l).le (sq_nonneg _)) (Finset.mem_univ k)
  refine ⟨f, ?_⟩
  by_cases h : μ = 0
  · refine lt_of_lt_of_le ?_ (term j)
    rw [hj, h]
    simpa using hπ j
  · exact lt_of_lt_of_le (mul_pos (hπ i) (sq_pos_of_ne_zero (by simpa [hi] using h))) (term i)

private lemma edge_energy {d : ℕ} {a t : ℝ} (f : Fin (d + 1) → ℝ) :
    (∑ i, ∑ j, law d t i * chain a t i j * (f i - f j) ^ 2) =
      2 * a * ∑ i : Fin d, law d t i.succ * (f i.succ - f i.castSucc) ^ 2 := by
  have hdiag (i j : Fin (d + 1)) :
      law d t i * (if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0) *
        (f i - f j) ^ 2 = 0 := by
    split_ifs with h
    · simp [h]
    · ring
  have hterm (i j : Fin (d + 1)) :
      law d t i * chain a t i j * (f i - f j) ^ 2 =
        law d t i * up a t i j * (f i - f j) ^ 2 +
          law d t i * down a i j * (f i - f j) ^ 2 := by
    simp only [chain, mul_add, add_mul, hdiag, add_zero]
  have hswap : (∑ i, ∑ j, law d t i * up a t i j * (f i - f j) ^ 2) =
      ∑ i, ∑ j, law d t i * down a i j * (f i - f j) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [arrows_balance]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hterm, Finset.sum_add_distrib, hswap]
  rw [Fin.sum_univ_succ]
  simp only [down, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, zero_add,
    mul_ite, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h (i : Fin d) : law d t i.succ * a * (f i.succ - f i.castSucc) ^ 2 =
      a * (law d t i.succ * (f i.succ - f i.castSucc) ^ 2) := by ring
  simp only [h, ← Finset.mul_sum]
  ring

private lemma gap_estimate {r : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t < 1)
    (hrev : ReversibleKernel (chain (d := r + 1) a t) (law (r + 1) t)) :
    a * (1 - t) ^ 2 ≤ baseGap (chain (d := r + 1) a t) (law (r + 1) t) := by
  let π := law (r + 1) t
  unfold baseGap
  apply le_csInf
  · obtain ⟨f, hf⟩ := positive_variance (m := r + 2) (by omega) hrev.1
    exact ⟨_, f, hf, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  let g : Fin (r + 2) → ℝ := fun i => f i - f 0
  let X := ∑ i : Fin (r + 2), π i * g i ^ 2
  let Y := ∑ i : Fin (r + 1), π i.succ * g i.castSucc ^ 2
  have hX : variance π f ≤ X := variance_le_anchored hrev.2.1 (f 0)
  have h0 : g 0 = 0 := sub_self _
  have hxTail : X = ∑ i : Fin (r + 1), π i.succ * g i.succ ^ 2 := by
    dsimp only [X]
    rw [Fin.sum_univ_succ]
    simp [h0]
  have hY : Y ≤ t ^ 2 * X := by
    simp only [Y, π, law_succ, mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    change (∑ i : Fin (r + 1), π i.castSucc * g i.castSucc ^ 2) ≤ X
    have hsplit : X = _ :=
      Fin.sum_univ_castSucc (fun i : Fin (r + 2) => π i * g i ^ 2)
    rw [hsplit]
    exact le_add_of_nonneg_right (mul_nonneg (hrev.1 _).le (sq_nonneg _))
  have hYoung (i : Fin (r + 1)) :
      (1 - t) * (g i.succ ^ 2 - g i.castSucc ^ 2 / t) ≤
        (f i.succ - f i.castSucc) ^ 2 := by
    have hdiff : f i.succ - f i.castSucc = g i.succ - g i.castSucc := by dsimp [g]; ring
    rw [hdiff]
    apply (mul_le_mul_iff_right₀ ht).mp
    have hidentity :
        (g i.succ - g i.castSucc) ^ 2 * t -
            (1 - t) * (g i.succ ^ 2 - g i.castSucc ^ 2 / t) * t =
          (t * g i.succ - g i.castSucc) ^ 2 := by
      field_simp [ht.ne']
      ring
    linarith only [hidentity, sq_nonneg (t * g i.succ - g i.castSucc)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (r + 1)))) =>
    mul_le_mul_of_nonneg_left (hYoung i) (hrev.1 i.succ).le)
  have hfactor :
      (∑ i : Fin (r + 1), π i.succ * ((1 - t) * (g i.succ ^ 2 - g i.castSucc ^ 2 / t))) =
        (1 - t) * (X - Y / t) := by
    simp only [mul_left_comm _ (1 - t), ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, ← hxTail]
    rfl
  rw [hfactor] at hs
  have hY' : Y / t ≤ t * X := by
    apply (div_le_iff₀ ht).2
    simpa [pow_two, mul_assoc, mul_comm X t] using hY
  have hform : (1 - t) ^ 2 * X ≤
      ∑ i : Fin (r + 1), π i.succ * (f i.succ - f i.castSucc) ^ 2 := by
    refine le_trans ?_ hs
    calc
      (1 - t) ^ 2 * X = (1 - t) * (X - t * X) := by ring
      _ ≤ (1 - t) * (X - Y / t) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hY' X) (sub_nonneg.mpr ht1.le)
  rw [edge_energy]
  apply (le_div_iff₀ (mul_pos (by norm_num) hf)).2
  calc
    _ = (2 * a) * ((1 - t) ^ 2 * variance π f) := by ring
    _ ≤ (2 * a) * ((1 - t) ^ 2 * X) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hform (by positivity)

-- The Rayleigh comparison follows upper_bound_param in proofs/arxiv-2609.27836.R1.H2.lean
-- (committed by Devin AI and credited there to claudevsmith-coder's original proof).
private lemma projected_le_rayleigh {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {f : Counts m → ℝ} (hf : 0 < windowVariance n P π f) :
    projectedGap n P π ≤ windowEnergy n P π f / windowVariance n P π f := by
  classical
  unfold projectedGap
  rw [if_pos ⟨f, hf⟩]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  apply div_nonneg _ hg.le
  unfold windowEnergy
  refine div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg ?_ (sq_nonneg _)) (by norm_num)
  exact mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private lemma upperBound_bounds (r : ℕ) : 0 < upperBound r ∧ upperBound r ≤ 1 / 4 := by
  induction r with
  | zero => norm_num [upperBound]
  | succ r ih =>
    rw [upperBound]
    exact ⟨mul_pos ih.1 (by linarith [ih.2]), by nlinarith [ih.2, sq_nonneg (upperBound r)]⟩

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private def wFactor (a y : ℝ) : ℝ := 1 - 2 * y + a * (2 * y - y ^ 2) + a ^ 2 * y ^ 2

private noncomputable def cost : ℕ → ℝ → ℝ
  | 0, a => 1 / 4 + 3 * a / 4
  | r + 1, a =>
    let y := upperBound r
    y ^ 2 / shallow a y ^ 2 + wFactor a y / shallow a y ^ 2 * cost r a

private lemma cost_zero (r : ℕ) : cost r 0 = upperBound r := by
  induction r with
  | zero => norm_num [cost, upperBound]
  | succ r ih =>
    rw [cost, ih, upperBound]
    simp [shallow, wFactor]
    ring

private lemma cost_continuousAt_zero (r : ℕ) : ContinuousAt (cost r) 0 := by
  induction r with
  | zero =>
    change ContinuousAt (fun a : ℝ => 1 / 4 + 3 * a / 4) 0
    fun_prop
  | succ r ih =>
    simp only [cost]
    have hsh : ContinuousAt (fun a => shallow a (upperBound r) ^ 2) 0 := by
      unfold shallow
      fun_prop
    have hw : ContinuousAt (fun a => wFactor a (upperBound r)) 0 := by
      unfold wFactor
      fun_prop
    have hne : shallow 0 (upperBound r) ^ 2 ≠ 0 := by norm_num [shallow]
    exact (continuousAt_const.div hsh hne).add ((hw.div hsh hne).mul ih)

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private def shallowEdge (s x : ℝ) (L : ℕ) : ℝ :=
  (x - 1) ^ 2 * x ^ 2 * geomLinear (s * x ^ 2) L +
    ((L : ℝ) + 1) * x ^ 2 * (s * x ^ 2) ^ L

private def deepEdge (s x : ℝ) (L : ℕ) : ℝ :=
  x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 * geom (s * x ^ 2) L + x ^ 2 * (s * x ^ 2) ^ L)

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

private noncomputable def excursionEnergy (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a * deepEdge (1 - a) (deepest a) L
  | r + 1 =>
    let x := shallow a (upperBound r)
    a * shallowEdge (1 - a) x L * excursionMass a L r +
      a * oneBlock (1 - a) x L * excursionEnergy a L r

private lemma block_limits (s x : ℝ) (hq0 : 0 ≤ s * x ^ 2) (hq1 : s * x ^ 2 < 1) :
    let D := 1 - s * x ^ 2
    Tendsto (oneBlock s x) atTop (𝓝 (x ^ 2 / D)) ∧
    Tendsto (twoBlocks s x) atTop (𝓝 (x ^ 4 / D ^ 2)) ∧
    Tendsto (shallowEdge s x) atTop (𝓝 ((x - 1) ^ 2 * x ^ 2 / D ^ 2)) ∧
    Tendsto (deepEdge s x) atTop (𝓝 (x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 / D))) := by
  let q := s * x ^ 2
  have hn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hg := hasSum_geometric_of_lt_one hq0 hq1
  have hl : HasSum (fun k : ℕ => ((k : ℝ) + 1) * q ^ k) (1 / (1 - q) ^ 2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hn
  have hgs : Tendsto (geom q) atTop (𝓝 (1 - q)⁻¹) := hg.tendsto_sum_nat
  have hls : Tendsto (geomLinear q) atTop (𝓝 (1 / (1 - q) ^ 2)) := hl.tendsto_sum_nat
  have hgt := hg.summable.tendsto_atTop_zero
  have hlt := hl.summable.tendsto_atTop_zero
  dsimp only
  constructor
  · change Tendsto (fun L => x ^ 2 * geom q (L + 1)) atTop (𝓝 (x ^ 2 / (1 - q)))
    simpa only [Function.comp_apply, div_eq_mul_inv] using
      tendsto_const_nhds.mul (hgs.comp (tendsto_add_atTop_nat 1))
  constructor
  · change Tendsto (fun L => x ^ 4 * geomLinear q L) atTop (𝓝 (x ^ 4 / (1 - q) ^ 2))
    simpa only [div_eq_mul_inv, one_mul] using
      tendsto_const_nhds.mul hls
  constructor
  · have hb : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * x ^ 2 * q ^ n) atTop (𝓝 0) := by
      simpa only [mul_assoc, mul_left_comm ((_: ℝ) + 1), mul_zero] using
        (tendsto_const_nhds (x := x ^ 2)).mul hlt
    change Tendsto (fun L => (x - 1) ^ 2 * x ^ 2 * geomLinear q L +
      ((L : ℝ) + 1) * x ^ 2 * q ^ L) atTop (𝓝 ((x - 1) ^ 2 * x ^ 2 / (1 - q) ^ 2))
    simpa only [div_eq_mul_inv, one_mul, add_zero] using
      ((tendsto_const_nhds (x := (x - 1) ^ 2 * x ^ 2)).mul hls).add hb
  change Tendsto (fun L => x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 * geom q L + x ^ 2 * q ^ L))
    atTop (𝓝 (x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 / (1 - q))))
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using
    (tendsto_const_nhds (x := x ^ 2)).add ((tendsto_const_nhds (x := s)).mul
      (((tendsto_const_nhds (x := (x - 1) ^ 2 * x ^ 2)).mul hgs).add
        ((tendsto_const_nhds (x := x ^ 2)).mul hgt)))

private lemma shallow_subcritical {a y : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    0 < shallow a y ∧ 0 ≤ (1 - a) * shallow a y ^ 2 ∧
      (1 - a) * shallow a y ^ 2 < 1 := by
  have hx : 0 < shallow a y := by unfold shallow; positivity
  have hW : 0 < wFactor a y := by
    have hh : 0 ≤ 2 * y - y ^ 2 := by
      nlinarith only [mul_nonneg hy (show 0 ≤ 2 - y by linarith)]
    unfold wFactor
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ha.le hh)) (by positivity)
  have heq : 1 - (1 - a) * shallow a y ^ 2 = a * wFactor a y := by
    unfold shallow wFactor
    ring
  exact ⟨hx, by positivity, sub_pos.mp (heq ▸ mul_pos ha hW)⟩

private lemma deep_subcritical {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < deepest a ∧ 0 ≤ (1 - a) * deepest a ^ 2 ∧ (1 - a) * deepest a ^ 2 < 1 := by
  have hx : 0 < deepest a := by unfold deepest; positivity
  have heq : 1 - (1 - a) * deepest a ^ 2 =
      5 * a ^ 3 / 8 + 15 * a ^ 4 / 64 + 9 * a ^ 5 / 64 := by unfold deepest; ring
  refine ⟨hx, by positivity, sub_pos.mp ?_⟩
  rw [heq]
  positivity

private noncomputable def massLimit (a : ℝ) : ℕ → ℝ
  | 0 => a ^ 2 * (deepest a ^ 2 / (1 - (1 - a) * deepest a ^ 2))
  | r + 1 =>
    let x := shallow a (upperBound r)
    a ^ 2 * (x ^ 4 / (1 - (1 - a) * x ^ 2) ^ 2) * massLimit a r

private lemma product_limits (r : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < massLimit a r ∧
    Tendsto (fun L => excursionMass a L r) atTop (𝓝 (massLimit a r)) ∧
    Tendsto (fun L => excursionEnergy a L r) atTop (𝓝 (a * massLimit a r * cost r a)) := by
  induction r with
  | zero =>
    obtain ⟨hx, hq0, hq1⟩ := deep_subcritical ha ha1
    let x := deepest a
    let D := 1 - (1 - a) * x ^ 2
    have hD : 0 < D := sub_pos.mpr hq1
    obtain ⟨hS, _, _, hE⟩ := block_limits (1 - a) x hq0 hq1
    refine ⟨by unfold massLimit; positivity, tendsto_const_nhds.mul hS, ?_⟩
    have hEq : a * (x ^ 2 + (1 - a) * ((x - 1) ^ 2 * x ^ 2 / D)) =
        a * massLimit a 0 * cost 0 a := by
      change _ = a * (a ^ 2 * (x ^ 2 / D)) * (1 / 4 + 3 * a / 4)
      field_simp [hD.ne']
      dsimp [D, x, deepest]
      ring
    rw [← hEq]
    exact tendsto_const_nhds.mul hE
  | succ r ih =>
    let y := upperBound r
    let x := shallow a y
    let D := 1 - (1 - a) * x ^ 2
    obtain ⟨hx, hq0, hq1⟩ := shallow_subcritical ha ha1 (upperBound_bounds r).1.le
      (upperBound_bounds r).2
    have hD : 0 < D := sub_pos.mpr hq1
    obtain ⟨hS, hB, hJ, _⟩ := block_limits (1 - a) x hq0 hq1
    have hM : 0 < massLimit a r := ih.1
    refine ⟨by unfold massLimit; positivity, (tendsto_const_nhds.mul hB).mul ih.2.1, ?_⟩
    have hW : D = a * wFactor a y := by dsimp [D, x, shallow, wFactor]; ring
    have hX : x - 1 = a * y := by dsimp [x, shallow]; ring
    have hEq : a * ((x - 1) ^ 2 * x ^ 2 / D ^ 2) * massLimit a r +
        a * (x ^ 2 / D) * (a * massLimit a r * cost r a) =
        a * massLimit a (r + 1) * cost (r + 1) a := by
      change _ = a * (a ^ 2 * (x ^ 4 / D ^ 2) * massLimit a r) *
        (y ^ 2 / x ^ 2 + wFactor a y / x ^ 2 * cost r a)
      have hw : wFactor a y = D / a :=
        (eq_div_iff ha.ne').2 (by rw [hW]; ring)
      rw [hX, hw]
      field_simp [hD.ne', hx.ne', ha.ne']
    rw [← hEq]
    exact ((tendsto_const_nhds.mul hJ).mul ih.2.1).add
      ((tendsto_const_nhds.mul hS).mul ih.2.2)

private lemma product_witness (r : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < excursionMass a L r ∧
      excursionEnergy a L r / (a * excursionMass a L r) < cost r a + δ := by
  obtain ⟨hlim, hM, hE⟩ := product_limits r ha ha1
  have hquot := hE.div (tendsto_const_nhds.mul hM) (mul_pos ha hlim).ne'
  rw [mul_div_cancel_left₀ _ (mul_pos ha hlim).ne'] at hquot
  exact ((hM.eventually_const_lt hlim).and
    (hquot.eventually_lt_const (lt_add_of_pos_right _ hδ))).exists

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def scale (r : ℕ) (t : ℝ) : ℝ := (t ^ 2) ^ (r + 1)

private lemma pick_small {a b : ℝ} (ha1 : a < 1) (hb : b < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ a + a * t ^ 2 ≤ 1 ∧ b ≤ a * (1 - t) ^ 2 := by
  have hc : ContinuousAt (fun t : ℝ => a + a * t ^ 2) 0 := by fun_prop
  have hg : ContinuousAt (fun t : ℝ => a * (1 - t) ^ 2) 0 := by fun_prop
  have hb' : (fun t : ℝ => a * (1 - t) ^ 2) 0 > b := by simpa using hb
  have ha' : (fun t : ℝ => a + a * t ^ 2) 0 < 1 := by simpa using ha1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    (hc.eventually_lt continuousAt_const ha').filter_mono nhdsWithin_le_nhds,
    (continuousAt_const.eventually_lt hg hb').filter_mono nhdsWithin_le_nhds] with t ht hc' hg'
  exact ⟨ht.1, ht.2, hc'.le, hg'.le⟩

/-- Single-excursion contribution to the variance.
At the leading degree, the initial height plus the number of rises equals the deepest height.
A complete excursion has an uphill and a downhill block at each shallow state and one block
at the deepest state. Each complete excursion of bounded length has n minus O(1) placements.
At fixed n the squared mean vanishes after division by the leading power. -/
def H1 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L : ℕ), 0 < a → a < 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      excursionMass a L r - δ <
        windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) / ((n : ℝ) * scale r t)

/-- Single-excursion upper bound for the energy.
For long windows, a path entirely in the rare states exceeds the cutoff. Reversal pairs the
two endpoint orientations at the leading degree. With the root at the first endpoint, the
last endpoint adds a deepest visit or adds a visit on the downhill part. At a shallow level
with k previous visits, there are k splits into an uphill block and an optional downhill block. -/
def H2 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L : ℕ), 0 < a → a < 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      windowEnergy n (chain a t) (law (r + 1) t) (countTest r a L) / scale r t <
        excursionEnergy a L r + δ

theorem main : H1 → H2 → OMA.R_arxiv_2609_27836_R1_H1_R1.H2 := by
  intro hmass henergy m hm ε hε
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + r - 2 = r by omega, Nat.add_comm 2 r]
  let C := upperBound r + ε
  have hC : 0 < C := add_pos (upperBound_bounds r).1 hε
  have hcost0 : cost r 0 < C := by rw [cost_zero]; exact lt_add_of_pos_right _ hε
  have hcost := ((cost_continuousAt_zero r).eventually_lt continuousAt_const hcost0).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨a, ha, ha1, hac⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ cost r a < C := by
    have h : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 ∧ cost r a < C := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hcost] with a ha hc
      exact ⟨ha.1, ha.2, hc⟩
    exact h.exists
  let η := (C - cost r a) / 2
  obtain ⟨L, hM, hE⟩ := product_witness r ha ha1 (δ := η) (by dsimp [η]; linarith)
  let M := excursionMass a L r
  let E := excursionEnergy a L r
  have hEC : E < C * a * M := by
    have h : E / (a * M) < C := by
      refine lt_trans hE ?_
      dsimp [η]
      linarith
    have := (div_lt_iff₀ (mul_pos ha hM)).mp h
    linarith only [this, show C * (a * M) = C * a * M by ring]
  let b := (max 0 (E / (C * M)) + a) / 2
  have hdiv : E / (C * M) < a := (div_lt_iff₀ (mul_pos hC hM)).2 (by
    linarith only [hEC, show a * (C * M) = C * a * M by ring])
  have hb0 : 0 < b := by dsimp [b]; linarith [le_max_left 0 (E / (C * M))]
  have hba : b < a := by dsimp [b]; linarith [max_lt ha hdiv]
  have hEb : E < C * b * M := by
    have h : E / (C * M) < b := by
      dsimp [b]
      linarith [le_max_right 0 (E / (C * M)), max_lt ha hdiv]
    have := (div_lt_iff₀ (mul_pos hC hM)).mp h
    linarith only [this, show b * (C * M) = C * b * M by ring]
  let δ := min (M / 2) ((C * b * M - E) / (2 * (1 + C * b)))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hEb) (by positivity))
  have hMδ : 0 < M - δ := by linarith [min_le_left (M / 2) ((C * b * M - E) / (2 * (1 + C * b)))]
  have hmargin : E + δ < C * b * (M - δ) := by
    have hle := min_le_right (M / 2) ((C * b * M - E) / (2 * (1 + C * b)))
    change δ ≤ _ at hle
    rw [le_div_iff₀ (by positivity)] at hle
    linarith only [hle, sub_pos.mpr hEb,
      show C * b * (M - δ) = C * b * M - C * b * δ by ring,
      show δ * (2 * (1 + C * b)) = 2 * δ + 2 * (C * b * δ) by ring]
  have hn : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      M - δ < windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) /
        ((n : ℝ) * scale r t) ∧
      windowEnergy n (chain a t) (law (r + 1) t) (countTest r a L) / scale r t < E + δ := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hmass r a L ha ha1 δ hδ,
      henergy r a L ha ha1 δ hδ] with n hn hv he
    exact ⟨hn, hv.and he⟩
  obtain ⟨n, hn2, ht⟩ := hn.exists
  obtain ⟨t, ⟨hv, he⟩, ht0, ht1, hrow, hbg⟩ := (ht.and (pick_small ha1 hba)).exists
  let P := chain (d := r + 1) a t
  let π := law (r + 1) t
  let f := countTest r a L
  have hrev : ReversibleKernel P π := chain_reversible ha ht0 hrow
  have hbGap : b ≤ baseGap P π := hbg.trans (gap_estimate ha ht0 ht1 hrev)
  have hgpos : 0 < baseGap P π := hb0.trans_le hbGap
  have hs : 0 < scale r t := by unfold scale; positivity
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  change M - δ < windowVariance n P π f / ((n : ℝ) * scale r t) at hv
  change windowEnergy n P π f / scale r t < E + δ at he
  have hvarpos : 0 < windowVariance n P π f :=
    (mul_pos hMδ (mul_pos hnpos hs)).trans ((lt_div_iff₀ (mul_pos hnpos hs)).mp hv)
  have hquot : (n : ℝ) * (windowEnergy n P π f / windowVariance n P π f)
      < C * baseGap P π := by
    rw [← mul_div_assoc, div_lt_iff₀ hvarpos]
    have hev : windowEnergy n P π f < (E + δ) * scale r t := (div_lt_iff₀ hs).mp he
    have hvv : (M - δ) * ((n : ℝ) * scale r t) < windowVariance n P π f :=
      (lt_div_iff₀ (mul_pos hnpos hs)).mp hv
    calc
      _ < (n : ℝ) * ((E + δ) * scale r t) := mul_lt_mul_of_pos_left hev hnpos
      _ < (n : ℝ) * (C * b * (M - δ) * scale r t) := by gcongr
      _ = C * b * ((M - δ) * ((n : ℝ) * scale r t)) := by ring
      _ ≤ C * b * windowVariance n P π f := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨(n : ℝ) * projectedGap n P π / baseGap P π, ⟨n, P, π, hn2, hrev, rfl⟩, ?_⟩
  apply (div_lt_iff₀ hgpos).2
  exact (mul_le_mul_of_nonneg_left (projected_le_rayleigh hrev hvarpos) hnpos.le).trans_lt hquot

end OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1


-- Adapted from arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1 (f0eeb953c477e865a1d9beba28eaebc5d47f6553).

-- Reduction arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1 of step arxiv-2609.27836.R1.H1.R1.H2.R1.H2
-- Credit: @zepedroc

open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836

namespace OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1

-- Restated kernel, count test and excursion formulas from the parent reduction.
private def up {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.lastCases 0 (fun k => if j = k.succ then a * t ^ 2 else 0) i

private def down {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.cases 0 (fun k => if j = k.castSucc then a else 0) i

private def chain {d : ℕ} (a t : ℝ) : StateKernel (d + 1) :=
  fun i j => up a t i j + down a i j +
    if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0

private def normalizer (d : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), (t ^ 2) ^ j.val

private noncomputable def law (d : ℕ) (t : ℝ) (i : Fin (d + 1)) : ℝ :=
  (t ^ 2) ^ i.val / normalizer d t

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private def shallowEdge (s x : ℝ) (L : ℕ) : ℝ :=
  (x - 1) ^ 2 * x ^ 2 * geomLinear (s * x ^ 2) L +
    ((L : ℝ) + 1) * x ^ 2 * (s * x ^ 2) ^ L

private def deepEdge (s x : ℝ) (L : ℕ) : ℝ :=
  x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 * geom (s * x ^ 2) L + x ^ 2 * (s * x ^ 2) ^ L)

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

private noncomputable def excursionEnergy (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a * deepEdge (1 - a) (deepest a) L
  | r + 1 =>
    let x := shallow a (upperBound r)
    a * shallowEdge (1 - a) x L * excursionMass a L r +
      a * oneBlock (1 - a) x L * excursionEnergy a L r

private def rise {d : ℕ} (i j : Fin (d + 1)) : ℕ := if i < j then 1 else 0

private def degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ k : Fin n, rise (w k.castSucc) (w k.succ)

private def admissible {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Prop :=
  ∀ k : Fin n, (w k.succ).val ≤ (w k.castSucc).val + 1 ∧
    (w k.castSucc).val ≤ (w k.succ).val + 1

private def residual {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if j.val = i.val + 1 ∨ i.val = j.val + 1 then a
  else if i = j then 1 - (if i.val < d then a * t ^ 2 else 0) -
    (if 0 < i.val then a else 0) else 0

private lemma up_eq {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    up a t i j = if j.val = i.val + 1 then a * t ^ 2 else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have h : j.val ≠ d + 1 := Nat.ne_of_lt j.isLt
    simp [up, h]
  · simp [up, Fin.ext_iff]

private lemma down_eq {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    down a i j = if i.val = j.val + 1 then a else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [down]
  · simp [down, Fin.ext_iff, eq_comm]

private lemma sum_up {d : ℕ} (a t : ℝ) (i : Fin (d + 1)) :
    (∑ j, up a t i j) = if i.val < d then a * t ^ 2 else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [up]
  · simp [up, k.isLt, Finset.sum_ite_eq']

private lemma sum_down {d : ℕ} (a : ℝ) (i : Fin (d + 1)) :
    (∑ j, down a i j) = if 0 < i.val then a else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [down, Finset.sum_ite_eq']

private lemma chain_factor {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    chain a t i j = (t ^ 2) ^ rise i j * residual a t i j := by
  rw [chain, up_eq, down_eq, sum_up, sum_down]
  by_cases hu : j.val = i.val + 1
  · have hd : i.val ≠ j.val + 1 := by omega
    have hlt : i < j := by change i.val < j.val; omega
    simp only [if_pos hu, if_neg hd, if_neg hlt.ne, add_zero, residual, rise,
      if_pos (Or.inl hu), if_pos hlt, pow_one, mul_comm]
  by_cases hd : i.val = j.val + 1
  · have hlt : j < i := by change j.val < i.val; omega
    simp only [if_neg hu, if_pos hd, if_neg hlt.ne.symm, zero_add, add_zero, residual,
      rise, if_pos (Or.inr hd), if_neg hlt.not_gt, pow_zero, one_mul]
  by_cases he : i = j
  · subst j
    simp [residual, rise]
  · simp [residual, rise, hu, hd, he]

-- The initial state and each rise contribute powers of t².
private lemma path_factor {d n : ℕ} (a t : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    pathWeight (chain a t) (law d t) w =
      (t ^ 2) ^ degree w * ((∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) /
        normalizer d t) := by
  simp only [pathWeight, law, chain_factor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    degree, pow_add]
  ring

private lemma residual_continuous {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    Continuous (fun t => residual a t i j) := by
  unfold residual
  split_ifs <;> fun_prop

private lemma normalizer_zero (d : ℕ) : normalizer d 0 = 1 := by
  unfold normalizer
  rw [Fin.sum_univ_succ]
  simp

private lemma normalizer_continuous (d : ℕ) : Continuous (normalizer d) := by
  unfold normalizer
  fun_prop

private def extendPath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : ℕ) : Fin (d + 1) :=
  w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

private lemma extendPath_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    extendPath w k.val = w k := by
  unfold extendPath
  apply congrArg w
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

private def risingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w k) (extendPath w (k + 1))

private def fallingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w (k + 1)) (extendPath w k)

private lemma rising_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (risingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma falling_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (fallingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma walk_balance {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val + fallingTo w j.val = (w 0).val + risingTo w j.val := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (extendPath w m).val + fallingTo w m = (w 0).val + risingTo w m := by
    induction m with
    | zero => simp [extendPath, fallingTo, risingTo]
    | succ m ih =>
      let k : Fin n := ⟨m, by omega⟩
      have h₀ : extendPath w m = w k.castSucc := extendPath_eq w k.castSucc
      have h₁ : extendPath w (m + 1) = w k.succ := extendPath_eq w k.succ
      simp only [fallingTo, risingTo, Finset.sum_range_succ]
      change (extendPath w (m + 1)).val +
          (fallingTo w m + rise (extendPath w (m + 1)) (extendPath w m)) =
        (w 0).val + (risingTo w m + rise (extendPath w m) (extendPath w (m + 1)))
      have hstep : (extendPath w (m + 1)).val +
          rise (extendPath w (m + 1)) (extendPath w m) =
          (extendPath w m).val + rise (extendPath w m) (extendPath w (m + 1)) := by
        rw [h₀, h₁]
        obtain ⟨hu, hd⟩ := hw k
        unfold rise
        change (w k.succ).val + (if (w k.succ).val < (w k.castSucc).val then 1 else 0) =
          (w k.castSucc).val + (if (w k.castSucc).val < (w k.succ).val then 1 else 0)
        split_ifs <;> omega
      have hind := ih (by omega)
      omega
  simpa only [extendPath_eq] using aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma edge_sum_range {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (g : Fin (d + 1) → Fin (d + 1) → ℕ) :
    (∑ k : Fin n, g (w k.castSucc) (w k.succ)) =
      ∑ k ∈ Finset.range n, g (extendPath w k) (extendPath w (k + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (extendPath w k) (extendPath w (k + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ g
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma degree_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    degree w = (w 0).val + risingTo w n := by
  rw [degree, edge_sum_range]
  rfl

private lemma reach_le_degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val ≤ degree w := by
  have h := walk_balance w hw j
  have hm := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq]
  omega

-- Reaching the top exhausts the rise budget. Every fall follows the peak.
private lemma leading_mountain {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)}
    (hj : w j = Fin.last d) :
    MonotoneOn w (Set.Iic j) ∧ AntitoneOn w (Set.Ici j) := by
  have htop : (w j).val = d := congrArg Fin.val hj
  have heq := walk_balance w hw j
  have hbound := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq] at hdeg
  have hf : fallingTo w j.val = 0 := by omega
  have hr : risingTo w j.val = risingTo w n := by omega
  constructor
  · intro i hi k hk hik
    have hfi := falling_mono w (show i.val ≤ j.val from hi)
    have hfk := falling_mono w (show k.val ≤ j.val from hk)
    have hu := rising_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w i).val ≤ (w k).val
    omega
  · intro i hi k hk hik
    have hRi := rising_mono w (show j.val ≤ i.val from hi)
    have hRk := rising_mono w (show j.val ≤ k.val from hk)
    have hRi' := rising_mono w (Nat.le_of_lt_succ i.isLt)
    have hRk' := rising_mono w (Nat.le_of_lt_succ k.isLt)
    have hfall := falling_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w k).val ≤ (w i).val
    omega

private def leftCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.castSucc)

private def rightCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.succ)

private noncomputable def testDiff (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (leftCounts w) - countTest r a L (rightCounts w)

private lemma top_of_nonzeroTest {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : k (Fin.last (r + 1)) ≠ 0 := by
  intro hk
  exact h (if_pos (Or.inl hk))

private lemma occupation_visit {m n : ℕ} {v : Fin n → Fin m} {i : Fin m}
    (h : occupation v i ≠ 0) : ∃ k, v k = i := by
  rw [occupation, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma top_of_nonzeroDiff {r L n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (h : testDiff r a L w ≠ 0) : ∃ j, w j = Fin.last (r + 1) := by
  by_cases hp : countTest r a L (leftCounts w) = 0
  · have hs : countTest r a L (rightCounts w) ≠ 0 := by
      intro hs
      exact h (by simp [testDiff, hp, hs])
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hs)
    exact ⟨j.succ, hj⟩
  · obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hp)
    exact ⟨j.castSucc, hj⟩

private lemma residual_prod_eq_zero {d n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : ¬ admissible w) (t : ℝ) :
    (∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) = 0 := by
  classical
  unfold admissible at hw
  simp only [not_forall, not_and_or, not_le] at hw
  obtain ⟨k, hk⟩ := hw
  have hup : (w k.succ).val ≠ (w k.castSucc).val + 1 := by omega
  have hdown : (w k.castSucc).val ≠ (w k.succ).val + 1 := by omega
  have heq : w k.castSucc ≠ w k.succ := by
    intro e
    have ev := congrArg Fin.val e
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [residual, hup, hdown, heq])

private noncomputable def coefficient (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if degree w = r + 1 then
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) * testDiff r a L w ^ 2
  else 0

private lemma term_limit (r : ℕ) (a : ℝ) (L n : ℕ) (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
    Tendsto (fun t : ℝ => pathWeight (chain a t) (law (r + 1) t) w *
      testDiff r a L w ^ 2 / (t ^ 2) ^ (r + 1)) (𝓝[>] 0) (𝓝 (coefficient r a L w)) := by
  by_cases hw : admissible w
  swap
  · simp [coefficient, path_factor, residual_prod_eq_zero w hw]
  by_cases hdiff : testDiff r a L w = 0
  · simp [coefficient, hdiff]
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w hdiff
  have hdeg := reach_le_degree w hw j
  rw [hj, Fin.val_last] at hdeg
  let F : ℝ → ℝ := fun t => (t ^ 2) ^ (degree w - (r + 1)) *
    ((∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) / normalizer (r + 1) t) *
    testDiff r a L w ^ 2
  have hcont : ContinuousAt F 0 := by
    dsimp only [F]
    have hprod : Continuous (fun t : ℝ => ∏ k : Fin n,
        residual a t (w k.castSucc) (w k.succ)) :=
      continuous_finsetProd _ fun k _ => residual_continuous a (w k.castSucc) (w k.succ)
    exact ((by fun_prop : ContinuousAt (fun t : ℝ => (t ^ 2) ^ (degree w - (r + 1))) 0).mul
      (hprod.continuousAt.div (normalizer_continuous _).continuousAt
        (by rw [normalizer_zero]; exact one_ne_zero))).mul continuousAt_const
  have hval : F 0 = coefficient r a L w := by
    by_cases h : degree w = r + 1
    · simp [F, coefficient, h, normalizer_zero]
    · have hpos : degree w - (r + 1) ≠ 0 := by omega
      simp [F, coefficient, h, hpos]
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  simp only [F, path_factor]
  conv_rhs =>
    rw [show degree w = (degree w - (r + 1)) + (r + 1) by omega, pow_add]
  field_simp [ht0]

private noncomputable def leadingEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  (∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, coefficient r a L w) / 2

private lemma energy_limit (r : ℕ) (a : ℝ) (L n : ℕ) :
    Tendsto (fun t : ℝ => windowEnergy n (chain a t) (law (r + 1) t) (countTest r a L) /
      (t ^ 2) ^ (r + 1)) (𝓝[>] 0) (𝓝 (leadingEnergy r a L n)) := by
  have hs := tendsto_finsetSum Finset.univ fun w _ => term_limit r a L n w
  change Tendsto _ _ (𝓝 ((∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, coefficient r a L w) / 2))
  convert hs.div_const 2 using 1
  ext t
  unfold windowEnergy
  simp only [testDiff, leftCounts, rightCounts, ← Finset.sum_div]
  rw [div_div, div_div, mul_comm 2]

private def reversePath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : OMA.S_arxiv_2609_27836.Path (d + 1) n :=
  fun i => w i.rev

private def reverseEquiv (d n : ℕ) : OMA.S_arxiv_2609_27836.Path (d + 1) n ≃ OMA.S_arxiv_2609_27836.Path (d + 1) n where
  toFun := reversePath
  invFun := reversePath
  left_inv w := by funext i; simp [reversePath]
  right_inv w := by funext i; simp [reversePath]

private lemma admissible_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    admissible (reversePath w) ↔ admissible w := by
  constructor
  · intro h k
    simpa [reversePath, Fin.rev_castSucc, Fin.rev_succ, and_comm] using h k.rev
  · intro h k
    simpa [reversePath, Fin.rev_castSucc, Fin.rev_succ, and_comm] using h k.rev

private lemma degree_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w) :
    degree (reversePath w) = degree w := by
  have hb := walk_balance w hw (Fin.last n)
  simp only [Fin.val_last] at hb
  unfold degree reversePath
  simp only [Fin.rev_zero, Fin.rev_castSucc, Fin.rev_succ]
  have hs : (∑ k : Fin n, rise (w k.rev.succ) (w k.rev.castSucc)) =
      ∑ k : Fin n, rise (w k.succ) (w k.castSucc) :=
    Equiv.sum_comp Fin.revPerm (fun k : Fin n => rise (w k.succ) (w k.castSucc))
  rw [hs, edge_sum_range w (fun x y => rise y x), edge_sum_range w rise]
  exact hb

private lemma residual_symm {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    residual a t i j = residual a t j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [residual, h, Ne.symm h, or_comm]

private lemma residual_prod_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (a t : ℝ) :
    (∏ k : Fin n, residual a t (reversePath w k.castSucc) (reversePath w k.succ)) =
      ∏ k : Fin n, residual a t (w k.castSucc) (w k.succ) := by
  simp only [reversePath, Fin.rev_castSucc, Fin.rev_succ,
    residual_symm a t (w (Fin.succ (Fin.rev _))) (w (Fin.castSucc (Fin.rev _)))]
  exact Equiv.prod_comp Fin.revPerm (fun k : Fin n => residual a t (w k.castSucc) (w k.succ))

private lemma occupation_eq_sum {m n : ℕ} (v : Fin n → Fin m) (i : Fin m) :
    occupation v i = ∑ k : Fin n, if v k = i then 1 else 0 := by
  rw [occupation, ← Finset.sum_filter, Finset.card_eq_sum_ones]

private lemma leftCounts_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    leftCounts (reversePath w) = rightCounts w := by
  funext i
  simp only [leftCounts, rightCounts, occupation_eq_sum, reversePath, Fin.rev_castSucc]
  exact Equiv.sum_comp Fin.revPerm (fun k : Fin n => if w k.succ = i then 1 else 0)

private lemma rightCounts_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    rightCounts (reversePath w) = leftCounts w := by
  funext i
  simp only [leftCounts, rightCounts, occupation_eq_sum, reversePath, Fin.rev_succ]
  exact Equiv.sum_comp Fin.revPerm (fun k : Fin n => if w k.castSucc = i then 1 else 0)

private lemma coefficient_reverse (r : ℕ) (a : ℝ) (L n : ℕ) (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
    coefficient r a L (reversePath w) = coefficient r a L w := by
  by_cases hw : admissible w
  · rw [coefficient, coefficient, degree_reverse w hw, residual_prod_reverse]
    simp only [testDiff, leftCounts_reverse, rightCounts_reverse]
    split_ifs <;> ring
  · have hrev : ¬ admissible (reversePath w) := fun h => hw ((admissible_reverse w).mp h)
    simp [coefficient, residual_prod_eq_zero w hw, residual_prod_eq_zero (reversePath w) hrev]

private lemma occupation_sum {m n : ℕ} (v : Fin n → Fin m) : ∑ i, occupation v i = n := by
  unfold occupation
  simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ v

private lemma countTest_allRare {r L n : ℕ} {a : ℝ} (v : Fin n → Fin (r + 2))
    (hv : ∀ k, v k ≠ 0) (hn : (r + 1) * (L + 1) < n) :
    countTest r a L (occupation v) = 0 := by
  have hzero : occupation v 0 = 0 := by
    simp [occupation_eq_sum, hv]
  have hs := occupation_sum v
  rw [Fin.sum_univ_succ, hzero, zero_add] at hs
  have hb : ∃ i : Fin (r + 1), L + 1 < occupation v i.succ := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hle : (∑ i : Fin (r + 1), occupation v i.succ) ≤
        ∑ _i : Fin (r + 1), (L + 1) :=
      Finset.sum_le_sum fun i _ => h i
    rw [hs] at hle
    exact (not_le_of_gt hn) (by simpa using hle)
  exact if_pos (Or.inr hb)

private lemma counts_eq_of_endpoints_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (h : w 0 = w (Fin.last n)) : leftCounts w = rightCounts w := by
  funext i
  have hc := Fin.sum_univ_castSucc (fun j : Fin (n + 1) => if w j = i then (1 : ℕ) else 0)
  rw [Fin.sum_univ_succ] at hc
  simp only [leftCounts, rightCounts, occupation_eq_sum]
  rw [h] at hc
  omega

private lemma coefficient_eq_zero_of_equal_endpoints {r L n : ℕ} {a : ℝ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) (h : w 0 = w (Fin.last n)) :
    coefficient r a L w = 0 := by
  simp [coefficient, testDiff, counts_eq_of_endpoints_eq w h]

private lemma coefficient_eq_zero_of_rare_endpoints {r L n : ℕ} {a : ℝ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) (hn : (r + 1) * (L + 1) < n)
    (hleft : w 0 ≠ 0) (hright : w (Fin.last n) ≠ 0) : coefficient r a L w = 0 := by
  by_cases hw : admissible w
  swap
  · simp [coefficient, residual_prod_eq_zero w hw]
  by_cases hd : degree w = r + 1
  swap
  · simp [coefficient, hd]
  by_cases he : testDiff r a L w = 0
  · simp [coefficient, he]
  exfalso
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w he
  obtain ⟨hu, hf⟩ := leading_mountain w hw hd hj
  have hp (k : Fin (n + 1)) : w k ≠ 0 := by
    intro hk
    rcases le_total k j with hkj | hjk
    · have h := hu (Set.mem_Iic.mpr (Fin.zero_le j)) (Set.mem_Iic.mpr hkj) (Fin.zero_le k)
      rw [hk] at h
      exact hleft (le_antisymm h (Fin.zero_le _))
    · have hlast : k ≤ Fin.last n := Fin.le_last k
      have h := hf (Set.mem_Ici.mpr hjk) (Set.mem_Ici.mpr (hjk.trans hlast)) hlast
      rw [hk] at h
      exact hright (le_antisymm h (Fin.zero_le _))
  apply he
  unfold testDiff leftCounts rightCounts
  rw [countTest_allRare _ (fun k => hp k.castSucc) hn,
    countTest_allRare _ (fun k => hp k.succ) hn, sub_self]

private noncomputable def rootedTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if w 0 = 0 ∧ w (Fin.last n) ≠ 0 then coefficient r a L w else 0

private noncomputable def rootedEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L w

-- Reversal exchanges the two possible placements of the zero endpoint.
private lemma leadingEnergy_eq_rooted (r : ℕ) (a : ℝ) (L n : ℕ)
    (hn : (r + 1) * (L + 1) < n) :
    leadingEnergy r a L n = rootedEnergy r a L n := by
  have h (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
      coefficient r a L w = rootedTerm r a L w + rootedTerm r a L (reversePath w) := by
    unfold rootedTerm
    simp only [reversePath, Fin.rev_zero, Fin.rev_last]
    rw [coefficient_reverse]
    by_cases h₀ : w 0 = 0 <;> by_cases h₁ : w (Fin.last n) = 0
    · simp [h₀, h₁, coefficient_eq_zero_of_equal_endpoints w (h₀.trans h₁.symm)]
    · simp [h₀, h₁]
    · simp [h₀, h₁]
    · simp [h₀, h₁, coefficient_eq_zero_of_rare_endpoints w hn h₀ h₁]
  unfold leadingEnergy rootedEnergy
  simp_rw [h, Finset.sum_add_distrib]
  have hreindex :
      (∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L (reversePath w)) =
        ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L w :=
    (reverseEquiv (r + 1) n).sum_comp (rootedTerm r a L)
  rw [hreindex]
  ring

private def terminalOnes {n : ℕ} (i : Fin n) : OMA.S_arxiv_2609_27836.Path 2 n :=
  fun j => if i.val < j.val then 1 else 0

private lemma terminalOnes_injective (n : ℕ) :
    Function.Injective (terminalOnes (n := n)) := by
  intro i j h
  have hi := congrFun h i.succ
  have hj := congrFun h j.succ
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have hnot : ¬ j.val < i.val + 1 := by exact Nat.not_lt_of_ge hij
    simp [terminalOnes, hnot] at hi
  · have hnot : ¬ i.val < j.val + 1 := by exact Nat.not_lt_of_ge hji
    simp [terminalOnes, hnot] at hj

private lemma twoStates (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> decide

private lemma terminalOnes_exists {n : ℕ} (w : OMA.S_arxiv_2609_27836.Path 2 n)
    (h₀ : w 0 = 0) (h₁ : w (Fin.last n) = 1) (hm : Monotone w) :
    ∃ i : Fin n, terminalOnes i = w := by
  have hlast : extendPath w n = 1 := (extendPath_eq w (Fin.last n)).trans h₁
  have hex : ∃ k : ℕ, extendPath w k = 1 := ⟨n, hlast⟩
  let k := Nat.find hex
  have hk : extendPath w k = 1 := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex hlast
  have hkpos : 0 < k := by
    by_contra hn
    have he : extendPath w 0 = w 0 := extendPath_eq w 0
    rw [show k = 0 by omega, he, h₀] at hk
    exact (by decide : (0 : Fin 2) ≠ 1) hk
  let i : Fin n := ⟨k - 1, by omega⟩
  refine ⟨i, ?_⟩
  funext j
  have hi : i.val = k - 1 := rfl
  by_cases hj : i.val < j.val
  · have hl : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) ≤ j := by
      change k ≤ j.val
      omega
    have h := hm hl
    have he := extendPath_eq w (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1))
    rw [← he, hk] at h
    have hval : w j = 1 := le_antisymm (Fin.le_last (w j)) h
    simp [terminalOnes, hj, hval]
  · have hval : w j = 0 := by
      obtain hval | hval := twoStates (w j)
      · exact hval
      · have hb := Nat.find_min' hex ((extendPath_eq w j).trans hval)
        change k ≤ j.val at hb
        omega
    simp [terminalOnes, hj, hval]

private lemma rooted_two_support {a : ℝ} {L n : ℕ} (w : OMA.S_arxiv_2609_27836.Path 2 n)
    (h : rootedTerm 0 a L w ≠ 0) : ∃ i : Fin n, terminalOnes i = w := by
  have hend : w 0 = 0 ∧ w (Fin.last n) ≠ 0 := by
    by_contra hn
    exact h (if_neg hn)
  have hc : coefficient 0 a L w ≠ 0 := by simpa [rootedTerm, hend] using h
  have hd : degree w = 1 := by
    by_contra hn
    exact hc (if_neg hn)
  have h₁ : w (Fin.last n) = 1 := (twoStates _).resolve_left hend.2
  have hw : admissible w := by
    intro k
    have hleft := (w k.castSucc).isLt
    have hright := (w k.succ).isLt
    omega
  have hm := (leading_mountain w hw hd (j := Fin.last n) h₁).1
  exact terminalOnes_exists w hend.1 h₁
    (fun i j hle => hm (Fin.le_last i) (Fin.le_last j) hle)

private lemma terminalOnes_sum (a : ℝ) (L n : ℕ) :
    rootedEnergy 0 a L n = ∑ i : Fin n, rootedTerm 0 a L (terminalOnes i) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).image terminalOnes
  unfold rootedEnergy
  calc
    _ = ∑ w ∈ S, rootedTerm 0 a L w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro w _ hw
      by_contra hn
      obtain ⟨i, hi⟩ := rooted_two_support w hn
      exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    _ = _ := Finset.sum_image (terminalOnes_injective n).injOn

private noncomputable def clippedPower (x : ℝ) (L k : ℕ) : ℝ :=
  if k = 0 ∨ L + 1 < k then 0 else x ^ k

private lemma countTest_two (a : ℝ) (L : ℕ) (k : Counts 2) :
    countTest 0 a L k = clippedPower (deepest a) L (k 1) := by
  have he : (∃ i : Fin 1, L + 1 < k i.succ) ↔ L + 1 < k 1 := by
    constructor
    · rintro ⟨i, hi⟩
      have h : i = 0 := Subsingleton.elim _ _
      simpa only [h, show (0 : Fin 1).succ = (1 : Fin 2) by decide] using hi
    · exact fun h => ⟨0, by rwa [show (0 : Fin 1).succ = (1 : Fin 2) by decide]⟩
  simp [countTest, clippedPower, he, show Fin.last 1 = (1 : Fin 2) from rfl]

private lemma terminalOnes_counts {n : ℕ} (i : Fin n) :
    leftCounts (terminalOnes i) 1 = i.rev.val ∧
      rightCounts (terminalOnes i) 1 = i.rev.val + 1 := by
  have hl : (Finset.univ.filter fun k : Fin n => terminalOnes i k.castSucc = 1) =
      Finset.Ioi i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    change (if i.val < k.val then (1 : Fin 2) else 0) = 1 ↔ i.val < k.val
    split_ifs <;> simp_all
  have hr : (Finset.univ.filter fun k : Fin n => terminalOnes i k.succ = 1) =
      Finset.Ici i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    change (if i.val < k.val + 1 then (1 : Fin 2) else 0) = 1 ↔ i.val ≤ k.val
    split_ifs with h
    · simp [Nat.lt_succ_iff.mp h]
    · have hnot : ¬ i.val ≤ k.val := fun hle => h (Nat.lt_succ_iff.mpr hle)
      simp [hnot]
  simp only [leftCounts, rightCounts, occupation, hl, hr,
    Fin.card_Ioi, Fin.card_Ici, Fin.val_rev]
  omega

private lemma terminalOnes_edge {n : ℕ} (a : ℝ) (i k : Fin n) :
    rise (terminalOnes i k.castSucc) (terminalOnes i k.succ) = (if k = i then 1 else 0) ∧
    residual a 0 (terminalOnes i k.castSucc) (terminalOnes i k.succ) =
      (if k = i then a else 1) * (if i < k then 1 - a else 1) := by
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hval : k.val < i.val := hki
    have h₀ : ¬ i.val < k.val := by omega
    have h₁ : ¬ i.val < k.val + 1 := by omega
    simp [terminalOnes, h₀, h₁, rise, residual, hki.ne, hki.not_gt]
  · simp [terminalOnes, rise, residual]
  · have hval : i.val < k.val := hik
    have h₁ : i.val < k.val + 1 := by omega
    simp [terminalOnes, hval, h₁, rise, residual, hik.ne.symm, hik]

private noncomputable def twoStateTerm (a : ℝ) (L k : ℕ) : ℝ :=
  a * (1 - a) ^ k * (clippedPower (deepest a) L k - clippedPower (deepest a) L (k + 1)) ^ 2

private lemma terminalOnes_term {n : ℕ} (a : ℝ) (L : ℕ) (i : Fin n) :
    rootedTerm 0 a L (terminalOnes i) = twoStateTerm a L i.rev.val := by
  have hleft : terminalOnes i 0 = 0 := by simp [terminalOnes]
  have hright : terminalOnes i (Fin.last n) = 1 := by simp [terminalOnes, i.isLt]
  have hd : degree (terminalOnes i) = 1 := by
    simp [degree, hleft, fun k : Fin n => (terminalOnes_edge a i k).1]
  have hr (k : Fin n) := (terminalOnes_edge a i k).2
  have hp : (∏ k : Fin n, residual a 0 (terminalOnes i k.castSucc) (terminalOnes i k.succ)) =
      a * (1 - a) ^ i.rev.val := by
    simp_rw [hr, Finset.prod_mul_distrib]
    have hf : (Finset.univ.filter fun k : Fin n => i < k) = Finset.Ioi i := by
      ext k
      simp
    have hstay : (∏ k : Fin n, if i < k then 1 - a else 1) = (1 - a) ^ i.rev.val := by
      rw [← Finset.prod_filter, hf, Finset.prod_const, Fin.card_Ioi, Fin.val_rev, Nat.sub_sub]
      rw [Nat.add_comm 1]
    simp [hstay]
  obtain ⟨hc₀, hc₁⟩ := terminalOnes_counts i
  simp [rootedTerm, hleft, hright, coefficient, hd, hp, testDiff,
    countTest_two, hc₀, hc₁, twoStateTerm]

private lemma twoStateTerm_sum (a : ℝ) (L n : ℕ) (hn : L + 1 < n) :
    (∑ k ∈ Finset.range n, twoStateTerm a L k) = a * deepEdge (1 - a) (deepest a) L := by
  let s := 1 - a
  let x := deepest a
  have h₀ : twoStateTerm a L 0 = a * x ^ 2 := by
    simp [twoStateTerm, clippedPower, x]
  have hlast : twoStateTerm a L (L + 1) = a * s * x ^ 2 * (s * x ^ 2) ^ L := by
    simp only [twoStateTerm, clippedPower, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      lt_self_iff_false, or_self, if_false, Nat.lt_succ_self, or_true, if_true, sub_zero]
    change a * s ^ (L + 1) * (x ^ (L + 1)) ^ 2 = _
    rw [pow_succ s, pow_succ x, mul_pow]
    ring
  have hm (k : ℕ) (hk : k ∈ Finset.range L) :
      twoStateTerm a L (k + 1) = (a * s * ((x - 1) ^ 2 * x ^ 2)) * (s * x ^ 2) ^ k := by
    have h₁ : ¬ L + 1 < k + 1 := by have := Finset.mem_range.mp hk; omega
    have h₂ : ¬ L + 1 < k + 1 + 1 := by have := Finset.mem_range.mp hk; omega
    simp only [twoStateTerm, clippedPower, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      false_or, h₁, h₂, if_false]
    change a * s ^ (k + 1) * (x ^ (k + 1) - x ^ (k + 1 + 1)) ^ 2 = _
    rw [pow_succ s, pow_succ x (k + 1), pow_succ x k, mul_pow]
    ring
  calc
    _ = ∑ k ∈ Finset.range (L + 2), twoStateTerm a L k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro k _ hk
      have h₁ : L + 1 < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      have h₂ : L + 1 < k + 1 := by omega
      simp [twoStateTerm, clippedPower, h₁, h₂]
    _ = _ := by
      rw [Finset.sum_range_succ _ (L + 1), Finset.sum_range_succ', h₀, hlast,
        Finset.sum_congr rfl hm, ← Finset.mul_sum]
      unfold deepEdge geom
      change _ = a * (x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 *
        (∑ k ∈ Finset.range L, (s * x ^ 2) ^ k) + x ^ 2 * (s * x ^ 2) ^ L))
      ring

-- The cutoff leaves the entrance, the changes inside the block, and the final cutoff term.
private lemma rootedEnergy_base (a : ℝ) (L n : ℕ) (hn : L + 1 < n) :
    rootedEnergy 0 a L n = a * deepEdge (1 - a) (deepest a) L := by
  rw [terminalOnes_sum]
  simp_rw [terminalOnes_term]
  have h : (∑ i : Fin n, twoStateTerm a L i.rev.val) = ∑ i : Fin n, twoStateTerm a L i.val :=
    Equiv.sum_comp Fin.revPerm (fun k : Fin n => twoStateTerm a L k.val)
  rw [h, Fin.sum_univ_eq_sum_range]
  exact twoStateTerm_sum a L n hn

private noncomputable def lowEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then rootedTerm (r + 1) a L w else 0

private noncomputable def highEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w

private lemma rootedEnergy_split (r : ℕ) (a : ℝ) (L n : ℕ) :
    rootedEnergy (r + 1) a L n = lowEndEnergy r a L n + highEndEnergy r a L n := by
  unfold rootedEnergy lowEndEnergy highEndEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

/-- Count paths ending in state one. The blocks above state one form a complete excursion,
and the visits to state one split between the rise and the fall. -/
def H1 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L n : ℕ), 0 < a → a < 1 → (r + 2) * (L + 1) < n →
    lowEndEnergy r a L n =
      a * shallowEdge (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

/-- Count paths ending above state one. The single block in state one multiplies the
energy of the shorter excursion after shifting heights by one and padding with zeros. -/
def H2 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L n : ℕ), 0 < a → a < 1 → (r + 2) * (L + 1) < n →
    highEndEnergy r a L n =
      a * oneBlock (1 - a) (shallow a (upperBound r)) L * rootedEnergy r a L n

theorem main : H1 → H2 → OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H2 := by
  intro hlow hhigh
  have hcount (r : ℕ) (a : ℝ) (L n : ℕ) (ha : 0 < a) (ha₁ : a < 1)
      (hn : (r + 1) * (L + 1) < n) : rootedEnergy r a L n = excursionEnergy a L r := by
    induction r with
    | zero => exact rootedEnergy_base a L n (by simpa using hn)
    | succ r ih =>
      have hsmall : (r + 1) * (L + 1) < n :=
        (Nat.mul_le_mul_right _ (by omega)).trans_lt hn
      rw [rootedEnergy_split, hlow r a L n ha ha₁ hn, hhigh r a L n ha ha₁ hn, ih hsmall]
      rfl
  unfold OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H2
  intro r a L ha ha₁ δ hδ
  filter_upwards [eventually_gt_atTop ((r + 1) * (L + 1))] with n hn
  have hlim := energy_limit r a L n
  rw [leadingEnergy_eq_rooted r a L n hn, hcount r a L n ha ha₁ hn] at hlim
  have he := hlim.eventually_lt_const (lt_add_of_pos_right _ hδ)
  convert he using 6 <;> try rfl
  clear * - a L r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [excursionEnergy, ← ih]
    change a * shallowEdge (1 - a) (shallow a (upperBound r)) L * _ +
      a * oneBlock (1 - a) (shallow a (upperBound r)) L * _ = _
    congr 2
    clear * - a L r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [excursionMass, ← ih]
      rfl

end OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1


-- Adapted from arxiv-2609.27836.R1.H1.R1.H2.R1.H1 (76ff636fa05ecfe714d36a0a0495b21af0909726).

-- Step arxiv-2609.27836.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2609.27836.R1.H1.R1.H2.R1
-- Credit: @zepedroc

/-!
# Complete-excursion lower bound for the window variance

Factor out the leading power of the rare-state parameter from each selected path.
Sum the limiting weights over the excursion shapes and their placements in the window.
-/

open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836

namespace OMA.KUpH1

-- These definitions reproduce the model in .oma/scratch/KUpRed.lean by @zepedroc.
private def up {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.lastCases 0 (fun k => if j = k.succ then a * t ^ 2 else 0) i

private def down {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.cases 0 (fun k => if j = k.castSucc then a else 0) i

private def chain {d : ℕ} (a t : ℝ) : StateKernel (d + 1) :=
  fun i j => up a t i j + down a i j +
    if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0

private noncomputable def law (d : ℕ) (t : ℝ) (i : Fin (d + 1)) : ℝ :=
  (t ^ 2) ^ i.val / (∑ j : Fin (d + 1), (t ^ 2) ^ j.val)

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def scale (r : ℕ) (t : ℝ) : ℝ := (t ^ 2) ^ (r + 1)

private def edge (d : ℕ) (a t : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 then a
  else if i = j + 1 then a
  else if i = j then 1 - (if i = d then 0 else a * t ^ 2) - (if i = 0 then 0 else a)
  else 0

private lemma up_formula {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    up a t i j = if j.val = i.val + 1 then a * t ^ 2 else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have h : j.val ≠ d + 1 := Nat.ne_of_lt j.isLt
    simp [up, h]
  · have h : (j = k.succ) ↔ j.val = k.val + 1 := Fin.ext_iff
    simp [up, h]

private lemma down_formula {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    down a i j = if i.val = j.val + 1 then a else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [down]
  · have h : (j = k.castSucc) ↔ k.val + 1 = j.val + 1 := by
      simp [Fin.ext_iff, eq_comm]
    simp only [down, Fin.cases_succ, Fin.val_succ, h]

private lemma chain_formula {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    chain a t i j = (t ^ 2) ^ (j.val - i.val) * edge d a t i.val j.val := by
  have hu : (∑ k, up a t i k) = if i.val = d then 0 else a * t ^ 2 := by
    refine Fin.lastCases (by simp [up]) (fun k => ?_) i
    have hk : k.val ≠ d := Nat.ne_of_lt k.isLt
    simp [up, hk, Finset.sum_ite_eq']
  have hd : (∑ k, down a i k) = if i.val = 0 then 0 else a := by
    refine Fin.cases (by simp [down]) (fun k => ?_) i
    simp [down, Finset.sum_ite_eq']
  rw [chain, hu, hd, up_formula, down_formula]
  simp only [Fin.ext_iff, edge]
  by_cases h : j.val = i.val + 1
  · rw [if_pos h, if_pos h, if_neg (by omega : i.val ≠ j.val + 1),
      if_neg (by omega : i.val ≠ j.val), show j.val - i.val = 1 by omega, pow_one]
    ring
  by_cases h' : i.val = j.val + 1
  · rw [if_neg h, if_pos h', if_neg (by omega : i.val ≠ j.val), if_neg h, if_pos h']
    simp [show j.val - i.val = 0 by omega]
  by_cases h'' : i.val = j.val
  · simp [h'']
  · simp [h, h', h'']

private def grade {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ i : Fin n, ((w i.succ).val - (w i.castSucc).val)

private lemma height_le_grade {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    (w k).val ≤ grade w := by
  induction n with
  | zero =>
    have : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst k
    simp [grade]
  | succ n ih =>
    let v : OMA.S_arxiv_2609_27836.Path (d + 1) n := fun i => w i.castSucc
    have hsplit : grade w = grade v + ((w (Fin.last (n + 1))).val -
        (w (Fin.last n).castSucc).val) := by
      unfold grade
      simp only [Fin.sum_univ_castSucc, Nat.add_assoc, Fin.succ_last, Fin.succ_castSucc, v]
      rfl
    rw [hsplit]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · have h := ih v (Fin.last n)
      change (w (Fin.last n).castSucc).val ≤ grade v at h
      omega
    · exact (ih v i).trans (Nat.le_add_right _ _)

private def Z (d : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), (t ^ 2) ^ j.val

private lemma Z_zero (d : ℕ) : Z d 0 = 1 := by
  rw [Z, Fin.sum_univ_succ]
  simp

private lemma Z_cont (d : ℕ) : Continuous (Z d) := by
  unfold Z
  fun_prop

private noncomputable def coeff {d n : ℕ} (a t : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℝ :=
  (∏ i : Fin n, edge d a t (w i.castSucc).val (w i.succ).val) / Z d t

private lemma path_factor {d n : ℕ} (a t : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    pathWeight (chain a t) (law d t) w = (t ^ 2) ^ grade w * coeff a t w := by
  simp only [pathWeight, chain_formula, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    law, grade, coeff, Z, pow_add]
  ring

private lemma edge_cont (d : ℕ) (a : ℝ) (i j : ℕ) :
    Continuous (fun t => edge d a t i j) := by
  unfold edge
  split_ifs <;> fun_prop

private lemma coeff_cont {d n : ℕ} (a : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    ContinuousAt (fun t => coeff a t w) 0 := by
  apply ContinuousAt.div
  · exact (continuous_finsetProd _ fun i _ => edge_cont d a _ _).continuousAt
  · exact (Z_cont d).continuousAt
  · simp [Z_zero]

private lemma coeff_nonneg {d n : ℕ} {a t : ℝ} (ha : 0 ≤ a)
    (ht : a + a * t ^ 2 ≤ 1) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : 0 ≤ coeff a t w := by
  apply div_nonneg
  · apply Finset.prod_nonneg
    intro i _
    unfold edge
    split_ifs <;> linarith [mul_nonneg ha (sq_nonneg t)]
  · exact Finset.sum_nonneg fun _ _ => by positivity

private noncomputable def test {r n : ℕ} (a : ℝ) (L : ℕ) (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (occupation (fun i : Fin n => w i.castSucc))

private noncomputable def mean {r n : ℕ} (a : ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, pathWeight (chain a t) (law (r + 1) t) w * test a L w

private lemma grade_of_test {r n : ℕ} {a : ℝ} {L : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 2) n}
    (h : test a L w ≠ 0) : r + 1 ≤ grade w := by
  have hcount : occupation (fun i : Fin n => w i.castSucc) (Fin.last (r + 1)) ≠ 0 := by
    intro he
    exact h (if_pos (Or.inl he))
  unfold occupation at hcount
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcount)
  have he := (Finset.mem_filter.mp hi).2
  simpa only [he, Fin.val_last] using height_le_grade w i.castSucc

private lemma mean_tendsto (r n : ℕ) (a : ℝ) (L : ℕ) :
    Tendsto (mean (r := r) (n := n) a L) (𝓝[>] 0) (𝓝 0) := by
  have hterm (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
      Tendsto (fun t : ℝ => pathWeight (chain a t) (law (r + 1) t) w * test a L w)
        (𝓝[>] 0) (𝓝 0) := by
    by_cases h : test a L w = 0
    · simp [h]
    · have hg : grade w ≠ 0 := by have := grade_of_test h; omega
      have hc : ContinuousAt (fun t : ℝ => (t ^ 2) ^ grade w * coeff a t w * test a L w) 0 :=
        (((continuous_id.pow 2).pow (grade w)).continuousAt.mul (coeff_cont a w)).mul
          continuousAt_const
      simpa only [path_factor, zero_pow (show 2 ≠ 0 by decide), zero_pow hg, zero_mul] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
  unfold mean
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun w _ => hterm w)

private lemma row_eventually {a : ℝ} (ha : a < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ a + a * t ^ 2 ≤ 1 := by
  have hc : ContinuousAt (fun t : ℝ => a + a * t ^ 2) 0 := by fun_prop
  have hl : (fun t : ℝ => a + a * t ^ 2) 0 < 1 := by simpa using ha
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    (hc.eventually_lt continuousAt_const hl).filter_mono nhdsWithin_le_nhds] with t hp ht
  exact ⟨hp, ht.le⟩

private lemma selected_lower {ι : Type} [Fintype ι] {r n L : ℕ} {a b : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hn : 0 < n)
    (w : ι ↪ OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (hg : ∀ i, grade (w i) = r + 1)
    (hb : b < (∑ i, coeff a 0 (w i) * test a L (w i) ^ 2) / (n : ℝ)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, b <
      windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) /
        ((n : ℝ) * scale r t) := by
  let term (i : ι) (t : ℝ) := coeff a t (w i) * (test a L (w i) - mean (r := r) (n := n) a L t) ^ 2
  have htend (i : ι) :
      Tendsto (term i) (𝓝[>] 0) (𝓝 (coeff a 0 (w i) * test a L (w i) ^ 2)) := by
    simpa only [term, sub_zero] using
      ((coeff_cont a (w i)).tendsto.mono_left nhdsWithin_le_nhds).mul
        ((tendsto_const_nhds.sub (mean_tendsto r n a L)).pow 2)
  have hlim : Tendsto (fun t => (∑ i, term i t) / (n : ℝ)) (𝓝[>] 0)
      (𝓝 ((∑ i, coeff a 0 (w i) * test a L (w i) ^ 2) / (n : ℝ))) :=
    (tendsto_finsetSum _ (fun i _ => htend i)).div_const _
  filter_upwards [hlim.eventually_const_lt hb, row_eventually ha1] with t ht htrow
  have hs : 0 < scale r t := pow_pos (sq_pos_of_pos htrow.1) _
  have hnn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ht.trans_le ?_
  let f (v : OMA.S_arxiv_2609_27836.Path (r + 2) n) :=
    pathWeight (chain a t) (law (r + 1) t) v * (test a L v - mean (r := r) (n := n) a L t) ^ 2
  have hf (v : OMA.S_arxiv_2609_27836.Path (r + 2) n) : 0 ≤ f v := by
    unfold f
    rw [path_factor]
    exact mul_nonneg (mul_nonneg (by positivity) (coeff_nonneg ha.le htrow.2 v)) (sq_nonneg _)
  have heq (i : ι) : f (w i) = scale r t * term i t := by
    simp only [f, term, path_factor, hg, scale, mul_assoc]
  have hsub : (∑ i, f (w i)) ≤ ∑ v, f v := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hf v)
  simp only [heq, ← Finset.mul_sum] at hsub
  change _ ≤ (∑ v, f v) / _
  apply (le_div_iff₀ (mul_pos hnn hs)).2
  calc
    _ = scale r t * ∑ i, term i t := by field_simp [hnn.ne']
    _ ≤ _ := hsub

-- The shallow parameter records the total number of holds and how they split
-- between the uphill and downhill blocks.
private abbrev Split (L : ℕ) := Σ k : Fin L, Fin (k.val + 1)

private def Shape (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 1)
  | r + 1 => Split L × Shape L r

private instance shapeFintype (L r : ℕ) : Fintype (Shape L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 1)); infer_instance
  | succ r ih => change Fintype (Split L × Shape L r); infer_instance

private def ascent {L : ℕ} (u : Split L) : ℕ := u.2.val + 1

private def descent {L : ℕ} (u : Split L) : ℕ := u.1.val - u.2.val + 1

private lemma split_length {L : ℕ} (u : Split L) :
    ascent u + descent u = u.1.val + 2 := by
  have := u.2.isLt
  unfold ascent descent
  omega

private def ridge {L : ℕ} : (r h : ℕ) → Shape L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, c =>
    List.replicate (ascent c.1) (h + 1) ++ ridge r (h + 1) c.2 ++
      List.replicate (descent c.1) (h + 1)

private def visits {L : ℕ} : (r : ℕ) → Shape L r → Fin (r + 1) → ℕ
  | 0, k, _ => k.val + 1
  | r + 1, c, i => Fin.cases (c.1.1.val + 2) (visits r c.2) i

private lemma visits_bounds {L r : ℕ} (c : Shape L r) (i : Fin (r + 1)) :
    0 < visits r c i ∧ visits r c i ≤ L + 1 := by
  induction r with
  | zero =>
    change 0 < (c : Fin (L + 1)).val + 1 ∧ (c : Fin (L + 1)).val + 1 ≤ L + 1
    have := (c : Fin (L + 1)).isLt
    constructor <;> omega
  | succ r ih =>
    change Split L × Shape L r at c
    refine Fin.cases ?_ (fun j => ih c.2 j) i
    change 0 < c.1.1.val + 2 ∧ c.1.1.val + 2 ≤ L + 1
    have := c.1.1.isLt
    omega

private lemma ridge_length_le {L r : ℕ} (h : ℕ) (c : Shape L r) :
    (ridge r h c).length ≤ (r + 1) * (L + 1) := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 1)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 1)).isLt
  | succ r ih =>
    change Split L × Shape L r at c
    have hc := (visits_bounds (r := r + 1) c 0).2
    change c.1.1.val + 2 ≤ L + 1 at hc
    simp only [ridge, List.length_append, List.length_replicate]
    rw [Nat.add_mul, one_mul]
    have := ih (h + 1) c.2
    have := split_length c.1
    omega

private lemma ridge_mem {L r h : ℕ} (c : Shape L r) {i : ℕ} (hi : i ∈ ridge r h c) :
    h < i ∧ i ≤ h + (r + 1) := by
  induction r generalizing h with
  | zero =>
    have hv := (List.mem_replicate.mp hi).2
    subst i
    omega
  | succ r ih =>
    change Split L × Shape L r at c
    simp only [ridge, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · have := (List.mem_replicate.mp hi).2
      omega
    · have := ih c.2 hi
      omega
    · have := (List.mem_replicate.mp hi).2
      omega

private lemma ridge_ne_nil {L r h : ℕ} (c : Shape L r) : ridge r h c ≠ [] := by
  cases r with
  | zero =>
    simp [ridge]
  | succ r =>
    simp [ridge, ascent]

private lemma ridge_count {L r h : ℕ} (c : Shape L r) (i : Fin (r + 1)) :
    (ridge r h c).count (h + 1 + i.val) = visits r c i := by
  induction r generalizing h with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    simp [hi, ridge, visits]
  | succ r ih =>
    change Split L × Shape L r at c
    refine Fin.cases ?_ (fun j => ?_) i
    · have hz : (ridge r (h + 1) c.2).count (h + 1) = 0 :=
        List.count_eq_zero.mpr (fun hm => (Nat.lt_irrefl _ (ridge_mem c.2 hm).1))
      simpa [ridge, visits, List.count_append, List.count_replicate, hz] using split_length c.1
    · have hne : h + 1 ≠ h + 1 + j.succ.val := by simp
      simp only [ridge, visits, Fin.cases_succ, List.count_append, List.count_replicate,
        beq_iff_eq, if_neg hne, zero_add, add_zero]
      convert ih c.2 j using 2
      simp only [Fin.val_succ]
      omega

private noncomputable def blockTerm (a x : ℝ) (visits holds : ℕ) : ℝ :=
  a ^ 2 * (1 - a) ^ holds * (x ^ visits) ^ 2

private noncomputable def mountainTerm {L : ℕ} (a : ℝ) : (r : ℕ) → Shape L r → ℝ
  | 0, k => blockTerm a (deepest a) (k.val + 1) k.val
  | r + 1, c =>
    blockTerm a (shallow a (upperBound r)) (c.1.1.val + 2) c.1.1.val * mountainTerm a r c.2

private lemma blockTerm_factor (a x : ℝ) (v k : ℕ) :
    blockTerm a x (k + v) k = a ^ 2 * (x ^ 2) ^ v * ((1 - a) * x ^ 2) ^ k := by
  simp only [blockTerm, pow_add, mul_pow, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm v 2]
  ring

private lemma mountain_sum (r L : ℕ) (a : ℝ) :
    (∑ c : Shape L r, mountainTerm a r c) = excursionMass a L r := by
  induction r with
  | zero =>
    change (∑ k : Fin (L + 1), blockTerm a (deepest a) (k.val + 1) k.val) = _
    simp only [blockTerm_factor, pow_one, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
      excursionMass, oneBlock, geom, mul_assoc]
  | succ r ih =>
    let x := shallow a (upperBound r)
    change (∑ c : Split L × Shape L r,
      blockTerm a x (c.1.1.val + 2) c.1.1.val * mountainTerm a r c.2) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih, ← Finset.sum_mul]
    congr 1
    rw [Fintype.sum_sigma]
    simp only [blockTerm_factor, ← pow_mul, show 2 * 2 = 4 by decide, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change _ = a ^ 2 * twoBlocks (1 - a) x L
    rw [twoBlocks]
    simp only [geomLinear, x, mul_assoc, mul_left_comm ((_: ℝ) + 1), ← Finset.mul_sum]
    exact congrArg (fun z : ℝ => a ^ 2 * (x ^ 4 * z))
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) * ((1 - a) * x ^ 2) ^ k) L)

private lemma placement_limit (B : ℕ) (M : ℝ) :
    Tendsto (fun n : ℕ => ((n - B : ℕ) : ℝ) * M / (n : ℝ)) atTop (𝓝 M) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (1 - (B : ℝ) * (n : ℝ)⁻¹) * M) atTop (𝓝 M) := by
    simpa only [mul_zero, sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (B : ℝ))).mul hi)).mul_const M
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 B)] with n hn
  have hle : B ≤ n := (le_max_right 1 B).trans hn
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := (le_max_left 1 B).trans hn; omega)
  rw [Nat.cast_sub hle]
  field_simp [hn0]

private lemma leading_replicate (b u v : ℕ) {l : List ℕ}
    (hne : l ≠ []) (hl : b ∉ l) :
    (List.replicate u b ++ l ++ List.replicate v b).takeWhile (· == b) = List.replicate u b := by
  have ht : l.takeWhile (· == b) = [] :=
    List.takeWhile_eq_nil_iff.mpr (fun _ he => hl (beq_iff_eq.mp he ▸ List.getElem_mem _))
  rw [List.append_assoc, List.takeWhile_append, List.takeWhile_replicate, if_pos (by simp)]
  have hz : 0 ≠ l.length := fun he => hne (List.length_eq_zero_iff.mp he.symm)
  simp only [List.takeWhile_append, ht, List.length_nil, if_neg hz, List.append_nil]

private lemma padding_inj {b u u' v v' : ℕ} {l l' : List ℕ}
    (hn : l ≠ []) (hn' : l' ≠ []) (hl : b ∉ l) (hl' : b ∉ l')
    (he : List.replicate u b ++ l ++ List.replicate v b =
        List.replicate u' b ++ l' ++ List.replicate v' b) :
    u = u' ∧ v = v' ∧ l = l' := by
  have hp := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) he
  simp only [leading_replicate b _ _ hn hl, leading_replicate b _ _ hn' hl',
    List.length_replicate] at hp
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_replicate, ← List.append_assoc] at hr
  have hnr : l.reverse ≠ [] := by simpa using hn
  have hnr' : l'.reverse ≠ [] := by simpa using hn'
  have hlr : b ∉ l.reverse := by simpa using hl
  have hlr' : b ∉ l'.reverse := by simpa using hl'
  have hq := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) hr
  simp only [leading_replicate b _ _ hnr hlr, leading_replicate b _ _ hnr' hlr',
    List.length_replicate] at hq
  subst u'
  subst v'
  exact ⟨rfl, rfl, List.append_cancel_left (List.append_cancel_right he)⟩

private lemma ridge_inj {L r h : ℕ} :
    Function.Injective (ridge (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have := congrArg List.length hc
    simp only [ridge, List.length_replicate] at this
    omega
  | succ r ih =>
    intro c c' hc
    change Split L × Shape L r at c c'
    obtain ⟨hu, hv, hl⟩ := padding_inj (ridge_ne_nil c.2) (ridge_ne_nil c'.2)
      (fun hm => Nat.lt_irrefl _ (ridge_mem c.2 hm).1)
      (fun hm => Nat.lt_irrefl _ (ridge_mem c'.2 hm).1) hc
    have hsplit : c.1 = c'.1 := by
      have hk : c.1.1 = c'.1.1 := by
        apply Fin.ext
        have h₁ := split_length c.1
        have h₂ := split_length c'.1
        omega
      obtain ⟨⟨k, j⟩, _⟩ := c
      obtain ⟨⟨k', j'⟩, _⟩ := c'
      dsimp at hk hu ⊢
      subst k'
      congr 1
      apply Fin.ext
      change j.val + 1 = j'.val + 1 at hu
      omega
    exact Prod.ext hsplit (ih hl)

private def padding {L r n : ℕ} (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) : ℕ :=
  n - (p.val + 1 + (ridge r 0 c).length)

private def windowWord {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) : List ℕ :=
  List.replicate (p.val + 1) 0 ++ ridge r 0 c ++ List.replicate (padding p c) 0

private lemma windowWord_length {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    (windowWord p c).length = n := by
  have hp := p.isLt
  have hl := ridge_length_le 0 c
  simp only [windowWord, List.length_append, List.length_replicate, padding]
  omega

private lemma word_bound {L r n : ℕ} (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r)
    {i : ℕ} (hi : i ∈ windowWord p c ++ [0]) : i < r + 2 := by
  simp only [windowWord, List.mem_append, List.mem_singleton] at hi
  rcases hi with ((hi | hi) | hi) | hi
  · have := (List.mem_replicate.mp hi).2
    omega
  · have := (ridge_mem c hi).2
    omega
  · have := (List.mem_replicate.mp hi).2
    omega
  · omega

private def mountainPath {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    OMA.S_arxiv_2609_27836.Path (r + 2) n := fun i =>
  have h : i.val < (windowWord p c ++ [0]).length := by simpa [windowWord_length] using i.isLt
  ⟨(windowWord p c ++ [0])[i.val], word_bound p c (List.getElem_mem h)⟩

private lemma mountainPath_word {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    List.ofFn (fun i => (mountainPath p c i).val) = windowWord p c ++ [0] := by
  apply List.ext_getElem
  · simp [windowWord_length]
  · intro i hi _
    rw [List.getElem_ofFn]
    rfl

private lemma mountainPath_window {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    List.ofFn (fun i : Fin n => (mountainPath p c i.castSucc).val) = windowWord p c := by
  apply List.ext_getElem (by simp [windowWord_length])
  intro i hi hj
  rw [List.getElem_ofFn]
  exact List.getElem_append_left hj

private def mountainEmbed (L r n : ℕ) :
    (Fin (n - (r + 1) * (L + 1)) × Shape L r) ↪ OMA.S_arxiv_2609_27836.Path (r + 2) n where
  toFun x := mountainPath x.1 x.2
  inj' := by
    intro x y he
    have hw := congrArg (fun v : OMA.S_arxiv_2609_27836.Path (r + 2) n =>
      List.ofFn (fun i : Fin n => (v i.castSucc).val)) he
    simp only [mountainPath_window, windowWord] at hw
    obtain ⟨hp, _, hr⟩ := padding_inj (ridge_ne_nil x.2) (ridge_ne_nil y.2)
      (fun hm => Nat.lt_irrefl _ (ridge_mem x.2 hm).1)
      (fun hm => Nat.lt_irrefl _ (ridge_mem y.2 hm).1) hw
    exact Prod.ext (Fin.ext (by omega)) (ridge_inj hr)

-- Evaluate consecutive edges with values in any commutative monoid.
private def edgeRun {M : Type} [Monoid M] (f : ℕ → ℕ → M) : ℕ → List ℕ → M
  | _, [] => 1
  | i, j :: l => f i j * edgeRun f j l

private lemma edgeRun_append_at {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (i j : ℕ) (l t : List ℕ) :
    edgeRun f i (l ++ j :: t) = edgeRun f i (l ++ [j]) * edgeRun f j t := by
  induction l generalizing i with
  | nil => simp [edgeRun]
  | cons k l ih => simp [edgeRun, ih, mul_assoc]

private lemma edgeRun_repeat {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (j : ℕ) (k : ℕ) (l : List ℕ) :
    edgeRun f j (List.replicate k j ++ l) = f j j ^ k * edgeRun f j l := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, edgeRun, ih, pow_succ', mul_assoc]

private lemma edgeRun_ofFn {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    {n : ℕ} (v : Fin (n + 1) → ℕ) :
    edgeRun f (v 0) (List.ofFn fun i : Fin n => v i.succ) =
      ∏ i : Fin n, f (v i.castSucc) (v i.succ) := by
  induction n with
  | zero => simp [edgeRun]
  | succ n ih =>
    rw [List.ofFn_succ, edgeRun, Fin.prod_univ_succ]
    rw [ih (fun i => v i.succ)]
    simp only [Fin.succ_castSucc]
    rfl

private def holds {L : ℕ} : (r : ℕ) → Shape L r → ℕ
  | 0, k => k.val
  | r + 1, c => c.1.1.val + holds r c.2

private lemma edgeRun_ridge {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Shape L r) :
    edgeRun f h (ridge r h c ++ [h]) = (U * D) ^ (r + 1) * S ^ holds r c := by
  induction r generalizing h with
  | zero =>
    simp [ridge, holds, List.replicate_succ, edgeRun, edgeRun_repeat, hu, hd, hs,
      mul_comm, mul_assoc]
  | succ r ih =>
    change Split L × Shape L r at c
    let j := h + 1
    let u := c.1.2.val
    let v := c.1.1.val - c.1.2.val
    have huv : u + v = c.1.1.val := Nat.add_sub_of_le (Nat.le_of_lt_succ c.1.2.isLt)
    change edgeRun f h ((List.replicate (u + 1) j ++ ridge r j c.2 ++
      List.replicate (v + 1) j) ++ [h]) = _
    simp only [List.replicate_succ, List.cons_append, List.append_assoc]
    rw [edgeRun, edgeRun_repeat, edgeRun_append_at, ih, edgeRun_repeat]
    simp only [j, hu, hd, hs, edgeRun, mul_one, holds, pow_succ (U * D), ← huv, pow_add]
    ac_rfl

private lemma mountainPath_cons {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    (mountainPath p c 0).val = 0 ∧
    List.ofFn (fun i : Fin n => (mountainPath p c i.succ).val) =
      List.replicate p.val 0 ++ (ridge r 0 c ++ 0 :: List.replicate (padding p c) 0) := by
  apply List.cons.inj
  rw [← List.ofFn_succ (f := fun i : Fin (n + 1) => (mountainPath p c i).val),
    mountainPath_word]
  have hp : List.replicate (padding p c) 0 ++ [0] = 0 :: List.replicate (padding p c) 0 := by
    change List.replicate (padding p c) 0 ++ List.replicate 1 0 = _
    rw [← List.replicate_add, List.replicate_succ]
  simp only [windowWord, List.replicate_succ (n := p.val), List.cons_append, List.append_assoc, hp]

private lemma mountainPath_edges {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    (hzero : f 0 0 = 1) {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    (∏ i : Fin n, f (mountainPath p c i.castSucc).val (mountainPath p c i.succ).val) =
      edgeRun f 0 (ridge r 0 c ++ [0]) := by
  obtain ⟨hhead, htail⟩ := mountainPath_cons p c
  rw [← edgeRun_ofFn f (fun i => (mountainPath p c i).val)]
  rw [hhead, htail, edgeRun_repeat, edgeRun_append_at]
  have hz : edgeRun f 0 (List.replicate (padding p c) 0) = 1 := by
    calc
      _ = edgeRun f 0 (List.replicate (padding p c) 0 ++ []) := by rw [List.append_nil]
      _ = _ := by rw [edgeRun_repeat, hzero, one_pow, one_mul, edgeRun]
  simp [hzero, hz]

private lemma grade_mountain {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    grade (mountainPath p c) = r + 1 := by
  let f (i j : ℕ) : Multiplicative ℕ := Multiplicative.ofAdd (j - i)
  have he := (mountainPath_edges f rfl p c).trans
    (edgeRun_ridge f (Multiplicative.ofAdd 1) 1 1
      (by intro i; exact congrArg Multiplicative.ofAdd (by omega : i + 1 - i = 1))
      (by intro i; exact congrArg Multiplicative.ofAdd (by omega : i - (i + 1) = 0))
      (by intro i; exact congrArg Multiplicative.ofAdd (Nat.sub_self (i + 1))) c)
  have hsum (s : Finset (Fin n)) :
      (∏ i ∈ s, f (mountainPath p c i.castSucc).val (mountainPath p c i.succ).val) =
        Multiplicative.ofAdd (∑ i ∈ s,
          ((mountainPath p c i.succ).val - (mountainPath p c i.castSucc).val)) := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]; rfl
  rw [hsum] at he
  rw [grade, (mountainPath_cons p c).1, zero_add]
  simpa using congrArg Multiplicative.toAdd he

private lemma coeff_mountain {L r n : ℕ} (a : ℝ)
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    coeff a 0 (mountainPath p c) = (a * a) ^ (r + 1) * (1 - a) ^ holds r c := by
  have h := (mountainPath_edges (edge (r + 1) a 0) (by simp [edge]) p c).trans
    (edgeRun_ridge (edge (r + 1) a 0) a a (1 - a)
      (by intro i; simp [edge])
      (by intro i; simp [edge, show i ≠ i + 1 + 1 by omega])
      (by intro i; simp [edge]) c)
  simpa only [coeff, Z_zero, div_one] using h

private lemma count_ofFn_nat {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    (List.ofFn f).count j = ∑ i, if f i = j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [beq_iff_eq, add_comm]

private lemma occupation_mountain {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) (i : Fin (r + 1)) :
    occupation (fun j : Fin n => mountainPath p c j.castSucc) i.succ = visits r c i := by
  rw [occupation, Finset.card_filter]
  simp only [Fin.ext_iff]
  rw [← count_ofFn_nat, mountainPath_window]
  have hi : 0 ≠ i.val + 1 := by omega
  simpa only [windowWord, List.count_append, List.count_replicate,
    beq_iff_eq, if_neg hi, zero_add, add_zero, Fin.val_succ, zero_add, Nat.add_comm 1 i.val]
    using ridge_count (h := 0) c i

private noncomputable def shapeTest {L : ℕ} (a : ℝ) : (r : ℕ) → Shape L r → ℝ
  | 0, k => deepest a ^ (k.val + 1)
  | r + 1, c => shallow a (upperBound r) ^ (c.1.1.val + 2) * shapeTest a r c.2

private lemma shapeTest_product {L r : ℕ} (a : ℝ) (c : Shape L r) :
    deepest a ^ visits r c (Fin.last r) *
      ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ visits r c i.castSucc =
      shapeTest a r c := by
  induction r with
  | zero => simp [visits, shapeTest]
  | succ r ih =>
    change Split L × Shape L r at c
    have hlast : visits (r + 1) c (Fin.last (r + 1)) = visits r c.2 (Fin.last r) := by
      rw [← Fin.succ_last]
      rfl
    have hzero : visits (r + 1) c (0 : Fin (r + 1)).castSucc = c.1.1.val + 2 := rfl
    have hsucc (i : Fin r) : visits (r + 1) c i.succ.castSucc = visits r c.2 i.castSucc := by
      rw [← Fin.succ_castSucc]
      rfl
    rw [hlast, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hzero, Fin.val_succ, hsucc, shapeTest]
    have hidx (i : Fin r) : r - (i.val + 1) = r - 1 - i.val := by omega
    simp_rw [hidx]
    rw [← ih]
    ring

private lemma test_mountain {L r n : ℕ} (a : ℝ)
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    test a L (mountainPath p c) = shapeTest a r c := by
  unfold test countTest
  simp only [← Fin.succ_last r, occupation_mountain]
  have hno : ¬ (visits r c (Fin.last r) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < visits r c i) := by
    rintro (hz | ⟨i, hi⟩)
    · exact (visits_bounds c (Fin.last r)).1.ne' hz
    · exact ((visits_bounds c i).2.not_gt hi)
  simp only [if_neg hno, ← Fin.succ_castSucc, occupation_mountain]
  exact shapeTest_product a c

private lemma mountainTerm_eq {L r : ℕ} (a : ℝ) (c : Shape L r) :
    (a * a) ^ (r + 1) * (1 - a) ^ holds r c * shapeTest a r c ^ 2 = mountainTerm a r c := by
  induction r with
  | zero => simp [mountainTerm, blockTerm, shapeTest, holds, pow_two]
  | succ r ih =>
    change Split L × Shape L r at c
    change _ = blockTerm a (shallow a (upperBound r)) (c.1.1.val + 2) c.1.1.val *
      mountainTerm a r c.2
    rw [← ih]
    simp only [shapeTest, holds, blockTerm, pow_add, pow_one, mul_pow]
    ring

private lemma window_lower (r : ℕ) (a : ℝ) (L : ℕ) (ha : 0 < a) (ha1 : a < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      excursionMass a L r - δ <
        windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) /
          ((n : ℝ) * scale r t) := by
  have he := (placement_limit ((r + 1) * (L + 1)) (excursionMass a L r)).eventually_const_lt
    (sub_lt_self _ hδ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), he] with n hn hmass
  apply selected_lower ha ha1 hn (mountainEmbed L r n)
  · intro i
    exact grade_mountain i.1 i.2
  · change excursionMass a L r - δ <
      (∑ i : Fin (n - (r + 1) * (L + 1)) × Shape L r,
        coeff a 0 (mountainPath i.1 i.2) * test a L (mountainPath i.1 i.2) ^ 2) / (n : ℝ)
    simpa only [Fintype.sum_prod_type, coeff_mountain, test_mountain, mountainTerm_eq,
      mountain_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using hmass

/-- Complete mountains placed strictly before the endpoint supply the required variance. -/
theorem target : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H1 := by
  intro r a L ha ha1 δ hδ
  filter_upwards [window_lower r a L ha ha1 δ hδ] with n hn
  filter_upwards [hn] with t ht
  convert ht using 2 <;> try rfl
  -- Both recursive mass definitions have the same base case and recurrence.
  clear ht hn
  induction r with
  | zero => rfl
  | succ r ih =>
    exact congrArg (fun m => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * m) ih

end OMA.KUpH1

theorem proof0 : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H1 := OMA.KUpH1.target


-- Adapted from arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1.H1 (7694bea06b237644257280b69c02651de594c613).

-- Proof of arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @zepedroc

open scoped BigOperators
open OMA.S_arxiv_2609_27836

namespace KUpNest1

-- These definitions agree definitionally with the ones in the reduction.
private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private def shallowEdge (s x : ℝ) (L : ℕ) : ℝ :=
  (x - 1) ^ 2 * x ^ 2 * geomLinear (s * x ^ 2) L +
    ((L : ℝ) + 1) * x ^ 2 * (s * x ^ 2) ^ L

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

private def rise {d : ℕ} (i j : Fin (d + 1)) : ℕ := if i < j then 1 else 0

private def degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ k : Fin n, rise (w k.castSucc) (w k.succ)

private def admissible {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Prop :=
  ∀ k : Fin n, (w k.succ).val ≤ (w k.castSucc).val + 1 ∧
    (w k.castSucc).val ≤ (w k.succ).val + 1

private def residual {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if j.val = i.val + 1 ∨ i.val = j.val + 1 then a
  else if i = j then 1 - (if i.val < d then a * t ^ 2 else 0) -
    (if 0 < i.val then a else 0) else 0

private def extendPath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : ℕ) : Fin (d + 1) :=
  w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

private lemma extendPath_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    extendPath w k.val = w k := by
  unfold extendPath
  apply congrArg w
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

private def risingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w k) (extendPath w (k + 1))

private def fallingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w (k + 1)) (extendPath w k)

private lemma rising_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (risingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma falling_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (fallingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma walk_balance {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val + fallingTo w j.val = (w 0).val + risingTo w j.val := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (extendPath w m).val + fallingTo w m = (w 0).val + risingTo w m := by
    induction m with
    | zero => simp [extendPath, fallingTo, risingTo]
    | succ m ih =>
      let k : Fin n := ⟨m, by omega⟩
      have h₀ : extendPath w m = w k.castSucc := extendPath_eq w k.castSucc
      have h₁ : extendPath w (m + 1) = w k.succ := extendPath_eq w k.succ
      simp only [fallingTo, risingTo, Finset.sum_range_succ]
      change (extendPath w (m + 1)).val +
          (fallingTo w m + rise (extendPath w (m + 1)) (extendPath w m)) =
        (w 0).val + (risingTo w m + rise (extendPath w m) (extendPath w (m + 1)))
      have hstep : (extendPath w (m + 1)).val +
          rise (extendPath w (m + 1)) (extendPath w m) =
          (extendPath w m).val + rise (extendPath w m) (extendPath w (m + 1)) := by
        rw [h₀, h₁]
        obtain ⟨hu, hd⟩ := hw k
        unfold rise
        change (w k.succ).val + (if (w k.succ).val < (w k.castSucc).val then 1 else 0) =
          (w k.castSucc).val + (if (w k.castSucc).val < (w k.succ).val then 1 else 0)
        split_ifs <;> omega
      have hind := ih (by omega)
      omega
  simpa only [extendPath_eq] using aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma edge_sum_range {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (g : Fin (d + 1) → Fin (d + 1) → ℕ) :
    (∑ k : Fin n, g (w k.castSucc) (w k.succ)) =
      ∑ k ∈ Finset.range n, g (extendPath w k) (extendPath w (k + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (extendPath w k) (extendPath w (k + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ g
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma degree_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    degree w = (w 0).val + risingTo w n := by
  rw [degree, edge_sum_range]
  rfl

-- Reaching the top exhausts the rise budget. Every fall follows the peak.
private lemma leading_mountain {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)}
    (hj : w j = Fin.last d) :
    MonotoneOn w (Set.Iic j) ∧ AntitoneOn w (Set.Ici j) := by
  have htop : (w j).val = d := congrArg Fin.val hj
  have heq := walk_balance w hw j
  have hbound := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq] at hdeg
  have hf : fallingTo w j.val = 0 := by omega
  have hr : risingTo w j.val = risingTo w n := by omega
  constructor
  · intro i hi k hk hik
    have hfi := falling_mono w (show i.val ≤ j.val from hi)
    have hfk := falling_mono w (show k.val ≤ j.val from hk)
    have hu := rising_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w i).val ≤ (w k).val
    omega
  · intro i hi k hk hik
    have hRi := rising_mono w (show j.val ≤ i.val from hi)
    have hRk := rising_mono w (show j.val ≤ k.val from hk)
    have hRi' := rising_mono w (Nat.le_of_lt_succ i.isLt)
    have hRk' := rising_mono w (Nat.le_of_lt_succ k.isLt)
    have hfall := falling_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w k).val ≤ (w i).val
    omega

private def leftCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.castSucc)

private def rightCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.succ)

private noncomputable def testDiff (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (leftCounts w) - countTest r a L (rightCounts w)

private lemma top_of_nonzeroTest {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : k (Fin.last (r + 1)) ≠ 0 := by
  intro hk
  exact h (if_pos (Or.inl hk))

private lemma occupation_visit {m n : ℕ} {v : Fin n → Fin m} {i : Fin m}
    (h : occupation v i ≠ 0) : ∃ k, v k = i := by
  rw [occupation, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma top_of_nonzeroDiff {r L n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (h : testDiff r a L w ≠ 0) : ∃ j, w j = Fin.last (r + 1) := by
  by_cases hp : countTest r a L (leftCounts w) = 0
  · have hs : countTest r a L (rightCounts w) ≠ 0 := by
      intro hs
      exact h (by simp [testDiff, hp, hs])
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hs)
    exact ⟨j.succ, hj⟩
  · obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hp)
    exact ⟨j.castSucc, hj⟩

private lemma residual_prod_eq_zero {d n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : ¬ admissible w) (t : ℝ) :
    (∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) = 0 := by
  classical
  unfold admissible at hw
  simp only [not_forall, not_and_or, not_le] at hw
  obtain ⟨k, hk⟩ := hw
  have hup : (w k.succ).val ≠ (w k.castSucc).val + 1 := by omega
  have hdown : (w k.castSucc).val ≠ (w k.succ).val + 1 := by omega
  have heq : w k.castSucc ≠ w k.succ := by
    intro e
    have ev := congrArg Fin.val e
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [residual, hup, hdown, heq])

private noncomputable def coefficient (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if degree w = r + 1 then
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) * testDiff r a L w ^ 2
  else 0

private lemma occupation_eq_sum {m n : ℕ} (v : Fin n → Fin m) (i : Fin m) :
    occupation v i = ∑ k : Fin n, if v k = i then 1 else 0 := by
  rw [occupation, ← Finset.sum_filter, Finset.card_eq_sum_ones]

private noncomputable def rootedTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if w 0 = 0 ∧ w (Fin.last n) ≠ 0 then coefficient r a L w else 0

private noncomputable def clippedPower (x : ℝ) (L k : ℕ) : ℝ :=
  if k = 0 ∨ L + 1 < k then 0 else x ^ k

private lemma countTest_two (a : ℝ) (L : ℕ) (k : Counts 2) :
    countTest 0 a L k = clippedPower (deepest a) L (k 1) := by
  have he : (∃ i : Fin 1, L + 1 < k i.succ) ↔ L + 1 < k 1 := by
    constructor
    · rintro ⟨i, hi⟩
      have h : i = 0 := Subsingleton.elim _ _
      simpa only [h, show (0 : Fin 1).succ = (1 : Fin 2) by decide] using hi
    · exact fun h => ⟨0, by rwa [show (0 : Fin 1).succ = (1 : Fin 2) by decide]⟩
  simp [countTest, clippedPower, he, show Fin.last 1 = (1 : Fin 2) from rfl]

private noncomputable def lowEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then rootedTerm (r + 1) a L w else 0

private abbrev WindowPath := OMA.S_arxiv_2609_27836.Path

-- A walk records the states after its initial state, with its endpoint in the index.
private inductive Walk (R : ℕ → ℕ → Prop) : ℕ → List ℕ → ℕ → Prop
  | nil (i : ℕ) : Walk R i [] i
  | cons {i j k : ℕ} {l : List ℕ} : R i j → Walk R j l k → Walk R i (j :: l) k

private def Asc (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i + 1

private def Desc (i j : ℕ) : Prop := j ≤ i ∧ i ≤ j + 1

private lemma asc_bounds {i e : ℕ} {l : List ℕ} (h : Walk Asc i l e) :
    i ≤ e ∧ ∀ x ∈ l, i ≤ x ∧ x ≤ e := by
  induction h with
  | nil => simp
  | @cons i j e l hs _ ih =>
    have hij := hs.1
    refine ⟨hij.trans ih.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hij, ih.1⟩
    · exact ⟨hij.trans (ih.2 _ hx).1, (ih.2 _ hx).2⟩

private lemma desc_bounds {i e : ℕ} {l : List ℕ} (h : Walk Desc i l e) :
    e ≤ i ∧ ∀ x ∈ l, e ≤ x ∧ x ≤ i := by
  induction h with
  | nil => simp
  | @cons i j e l hs _ ih =>
    have hji := hs.1
    refine ⟨ih.1.trans hji, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ih.1, hji⟩
    · exact ⟨(ih.2 _ hx).1, (ih.2 _ hx).2.trans hji⟩

private lemma asc_strip {i e : ℕ} {l : List ℕ} (h : Walk Asc i l e) (he : i < e) :
    ∃ (k : ℕ) (t : List ℕ), l = List.replicate k i ++ (i + 1) :: t ∧
      Walk Asc (i + 1) t e := by
  induction h with
  | nil => omega
  | @cons i j e l hs ht ih =>
    obtain ⟨hij, hji⟩ := hs
    by_cases hj : j = i
    · subst j
      obtain ⟨k, t, rfl, hw⟩ := ih he
      exact ⟨k + 1, t, rfl, hw⟩
    · have hje : j = i + 1 := by omega
      subst j
      exact ⟨0, l, rfl, ht⟩

private lemma desc_strip {i e : ℕ} {l : List ℕ} (h : Walk Desc i l e) (he : e < i) :
    ∃ (t : List ℕ) (k : ℕ), l = t ++ List.replicate (k + 1) e ∧
      Walk Desc i t (e + 1) := by
  induction h with
  | nil => omega
  | @cons i j e l hs ht ih =>
    obtain ⟨hji, hij⟩ := hs
    have hge := (desc_bounds ht).1
    by_cases hj : j = e
    · subst j
      have hi : i = e + 1 := by omega
      subst i
      have hl : l = List.replicate l.length e :=
        List.eq_replicate_length.mpr (fun x hx =>
          le_antisymm ((desc_bounds ht).2 x hx).2 ((desc_bounds ht).2 x hx).1)
      exact ⟨[], l.length, congrArg (List.cons e) hl, .nil _⟩
    · obtain ⟨t, k, rfl, hw⟩ := ih (by omega)
      exact ⟨j :: t, k, rfl, .cons ⟨hji, hij⟩ hw⟩

private lemma walk_ofFn {R : ℕ → ℕ → Prop} {n : ℕ} (v : Fin (n + 1) → ℕ)
    (h : ∀ i : Fin n, R (v i.castSucc) (v i.succ)) :
    Walk R (v 0) (List.ofFn fun i : Fin n => v i.succ) (v (Fin.last n)) := by
  induction n with
  | zero => simpa using Walk.nil (R := R) (v 0)
  | succ n ih =>
    rw [List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => v i.succ) fun i => by
      simpa only [Fin.succ_castSucc] using h i.succ)

-- The first index counts holds across the two blocks. The second allocates them to the ascent.
private abbrev Split (L : ℕ) := Σ k : Fin L, Fin (k.val + 1)

-- Closed excursions end in their lowest positive state and reserve one transition to return.
-- Open excursions may stop higher and allow one extra visit at their endpoint.
private abbrev Closed (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 1)
  | r + 1 => Split L × Closed L r

private abbrev Open (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 2)
  | r + 1 => (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r)

private instance closedFintype (L r : ℕ) : Fintype (Closed L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 1)); infer_instance
  | succ r ih => change Fintype (Split L × Closed L r); infer_instance

private instance openFintype (L r : ℕ) : Fintype (Open L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 2)); infer_instance
  | succ r ih =>
    change Fintype ((Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r))
    infer_instance

private def wrap {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) : List ℕ :=
  List.replicate (k.2.val + 1) b ++ l ++ List.replicate (k.1.val - k.2.val + 1) b

private def closedWord {L : ℕ} : (r h : ℕ) → Closed L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, c => wrap (h + 1) c.1 (closedWord r (h + 1) c.2)

private def openWord {L : ℕ} : (r h : ℕ) → Open L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, Sum.inl c => wrap (h + 1) c.1 (closedWord r (h + 1) c.2)
  | r + 1, h, Sum.inr c =>
    List.replicate (c.1.val + 1) (h + 1) ++ openWord r (h + 1) c.2

private lemma wrap_count {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) (i : ℕ) :
    (wrap b k l).count i = l.count i + if b = i then k.1.val + 2 else 0 := by
  have hk := k.2.isLt
  simp only [wrap, List.count_append, List.count_replicate, beq_iff_eq]
  split <;> omega

private lemma wrap_length {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) :
    (wrap b k l).length = l.length + k.1.val + 2 := by
  have hk := k.2.isLt
  simp only [wrap, List.length_append, List.length_replicate]
  omega

private lemma wrap_end {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) (i : ℕ) :
    (wrap b k l).getLastD i = b := by
  simp [wrap, List.getLast?_append, List.getLast?_replicate, List.append_assoc]

-- Removing both bottom blocks leaves an excursion that ends one state higher.
private lemma peel_closed {b top B : ℕ} {u v : List ℕ}
    (hu : Walk Asc b u top) (hv : Walk Desc top v b) (ht : b < top)
    (hc : (b :: (u ++ v)).count b ≤ B + 1) :
    ∃ (k : Split B) (p q : List ℕ),
      b :: (u ++ v) = wrap b k ((b + 1) :: (p ++ q)) ∧
      Walk Asc (b + 1) p top ∧ Walk Desc top q (b + 1) := by
  obtain ⟨i, p, rfl, hp⟩ := asc_strip hu ht
  obtain ⟨q, j, rfl, hq⟩ := desc_strip hv ht
  let l := (b + 1) :: (p ++ q)
  have he : b :: ((List.replicate i b ++ (b + 1) :: p) ++
      (q ++ List.replicate (j + 1) b)) =
      List.replicate (i + 1) b ++ l ++ List.replicate (j + 1) b := by
    simp [l, List.replicate_succ, List.append_assoc]
  have hcount : i + j + 2 ≤ B + 1 := by
    rw [he] at hc
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, if_true] at hc
    omega
  let k : Split B := ⟨⟨i + j, by omega⟩, ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i j)⟩⟩
  refine ⟨k, p, q, ?_, hp, hq⟩
  rw [he]
  have hj : k.1.val - k.2.val = j := by dsimp [k]; omega
  rw [wrap, hj]

private lemma equal_height {b : ℕ} {u v : List ℕ}
    (hu : Walk Asc b u b) (hv : Walk Desc b v b) :
    b :: (u ++ v) = List.replicate ((u ++ v).length + 1) b := by
  apply List.eq_replicate_length.mpr
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · rfl
  · rcases List.mem_append.mp hi with hi | hi
    · exact le_antisymm ((asc_bounds hu).2 i hi).2 ((asc_bounds hu).2 i hi).1
    · exact le_antisymm ((desc_bounds hv).2 i hi).2 ((desc_bounds hv).2 i hi).1

private lemma closed_of_walk {L r h : ℕ} {u v : List ℕ}
    (hu : Walk Asc (h + 1) u (h + r + 1)) (hv : Walk Desc (h + r + 1) v (h + 1))
    (hc : ∀ i, h < i → ((h + 1) :: (u ++ v)).count i ≤ L + 1) :
    ∃ c : Closed L r, closedWord r h c = (h + 1) :: (u ++ v) := by
  induction r generalizing h u v with
  | zero =>
    simp only [Nat.add_zero] at hu hv
    have he := equal_height hu hv
    have hk := hc (h + 1) (by omega)
    rw [he] at hk
    simp only [List.count_replicate_self] at hk
    exact ⟨⟨(u ++ v).length, by omega⟩, he.symm⟩
  | succ r ih =>
    obtain ⟨k, p, q, he, hp, hq⟩ := peel_closed hu hv (by omega) (hc (h + 1) (by omega))
    have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
    rw [ht] at hp hq
    obtain ⟨c, hc'⟩ := ih hp hq (by
      intro i hi
      have hb := hc i (by omega)
      rw [he, wrap_count] at hb
      omega)
    refine ⟨(k, c), ?_⟩
    change wrap (h + 1) k (closedWord r (h + 1) c) = _
    rw [hc', he]

private lemma open_of_walk {L r h e : ℕ} {u v : List ℕ}
    (hu : Walk Asc (h + 1) u (h + r + 1)) (hv : Walk Desc (h + r + 1) v e)
    (he : h < e)
    (hc : ∀ i, h < i → ((h + 1) :: (u ++ v)).count i ≤ L + 1 + (if i = e then 1 else 0)) :
    ∃ c : Open L r, openWord r h c = (h + 1) :: (u ++ v) := by
  induction r generalizing h e u v with
  | zero =>
    simp only [Nat.add_zero] at hu hv
    have h' : e = h + 1 := by have := (desc_bounds hv).1; omega
    subst e
    have hw := equal_height hu hv
    have hk := hc (h + 1) (by omega)
    rw [hw] at hk
    simp only [List.count_replicate_self, if_true] at hk
    exact ⟨⟨(u ++ v).length, by omega⟩, hw.symm⟩
  | succ r ih =>
    by_cases hie : e = h + 1
    · subst e
      have hc₁ := hc (h + 1) (by omega)
      simp only [if_true] at hc₁
      obtain ⟨k, p, q, hw, hp, hq⟩ := peel_closed hu hv (by omega) hc₁
      have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
      rw [ht] at hp hq
      obtain ⟨c, hword⟩ := closed_of_walk hp hq (L := L) (by
        intro i hi
        have hb := hc i (by omega)
        rw [hw, wrap_count, if_neg (by omega : h + 1 ≠ i),
          if_neg (by omega : i ≠ h + 1), add_zero, add_zero] at hb
        exact hb)
      refine ⟨Sum.inl (k, c), ?_⟩
      change wrap (h + 1) k (closedWord r (h + 1) c) = _
      rw [hword, hw]
    · obtain ⟨k, p, rfl, hp⟩ := asc_strip hu (by omega)
      have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
      rw [ht] at hp hv
      let l := (h + 1 + 1) :: (p ++ v)
      have hw : (h + 1) :: ((List.replicate k (h + 1) ++ (h + 1 + 1) :: p) ++ v) =
          List.replicate (k + 1) (h + 1) ++ l := by
        simp [l, List.replicate_succ, List.append_assoc]
      have hk : k < L + 1 := by
        have hb := hc (h + 1) (by omega)
        rw [hw, List.count_append, List.count_replicate_self, if_neg (Ne.symm hie)] at hb
        omega
      obtain ⟨c, hword⟩ := ih hp hv (by omega) (by
        intro i hi
        have hb := hc i (by omega)
        rw [hw, List.count_append] at hb
        change l.count i ≤ _
        omega)
      refine ⟨Sum.inr (⟨k, hk⟩, c), ?_⟩
      change List.replicate (k + 1) (h + 1) ++ openWord r (h + 1) c = _
      rw [hword, hw]

private lemma closed_mem {L r h : ℕ} (c : Closed L r) {i : ℕ}
    (hi : i ∈ closedWord r h c) : h < i ∧ i ≤ h + r + 1 := by
  induction r generalizing h with
  | zero =>
    have he := (List.mem_replicate.mp hi).2
    omega
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWord, wrap, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · have he := (List.mem_replicate.mp hi).2
      omega
    · have hh := ih c.2 hi
      omega
    · have he := (List.mem_replicate.mp hi).2
      omega

private lemma open_mem {L r h : ℕ} (c : Open L r) {i : ℕ}
    (hi : i ∈ openWord r h c) : h < i ∧ i ≤ h + r + 1 := by
  induction r generalizing h with
  | zero =>
    have he := (List.mem_replicate.mp hi).2
    omega
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWord, wrap, List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · have he := (List.mem_replicate.mp hi).2
        omega
      · have hh := closed_mem c.2 hi
        omega
      · have he := (List.mem_replicate.mp hi).2
        omega
    | inr c =>
      rw [openWord, List.mem_append] at hi
      rcases hi with hi | hi
      · have he := (List.mem_replicate.mp hi).2
        omega
      · have hh := ih c.2 hi
        omega

private lemma closed_length {L r h : ℕ} (c : Closed L r) :
    (closedWord r h c).length ≤ (r + 1) * (L + 1) := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 1)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 1)).isLt
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWord, wrap_length]
    rw [Nat.add_mul, one_mul]
    have := c.1.1.isLt
    have := ih (h := h + 1) c.2
    omega

private lemma open_length {L r h : ℕ} (c : Open L r) :
    (openWord r h c).length ≤ (r + 1) * (L + 1) + 1 := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 2)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 2)).isLt
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWord, wrap_length]
      rw [Nat.add_mul, one_mul]
      have := c.1.1.isLt
      have := closed_length (h := h + 1) c.2
      omega
    | inr c =>
      simp only [openWord, List.length_append, List.length_replicate]
      rw [Nat.add_mul, one_mul]
      have := c.1.isLt
      have := ih (h := h + 1) c.2
      omega

private lemma closed_ne_nil {L r h : ℕ} (c : Closed L r) : closedWord r h c ≠ [] := by
  cases r <;> simp [closedWord, wrap, List.replicate_succ]

private lemma open_ne_nil {L r h : ℕ} (c : Open L r) : openWord r h c ≠ [] := by
  cases r with
  | zero => simp [openWord, List.replicate_succ]
  | succ r =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c <;> simp [openWord, wrap, List.replicate_succ]

private lemma getLastD_mem {l : List ℕ} (h : l ≠ []) (i : ℕ) : l.getLastD i ∈ l := by
  simp [List.getLast?_eq_some_getLast h]

private lemma last_append {l t : List ℕ} (ht : t ≠ []) (i : ℕ) :
    (l ++ t).getLastD i = t.getLastD i := by
  simp [List.getLast?_append, List.getLast?_eq_some_getLast ht]

private lemma leading_replicate (b u v : ℕ) {l : List ℕ}
    (hne : l ≠ []) (hl : b ∉ l) :
    (List.replicate u b ++ l ++ List.replicate v b).takeWhile (· == b) = List.replicate u b := by
  have ht : l.takeWhile (· == b) = [] :=
    List.takeWhile_eq_nil_iff.mpr (fun _ he => hl (beq_iff_eq.mp he ▸ List.getElem_mem _))
  rw [List.append_assoc, List.takeWhile_append, List.takeWhile_replicate, if_pos (by simp)]
  have hz : 0 ≠ l.length := fun he => hne (List.length_eq_zero_iff.mp he.symm)
  simp only [List.takeWhile_append, ht, List.length_nil, if_neg hz, List.append_nil]

private lemma padding_inj {b u u' v v' : ℕ} {l l' : List ℕ}
    (hn : l ≠ []) (hn' : l' ≠ []) (hl : b ∉ l) (hl' : b ∉ l')
    (he : List.replicate u b ++ l ++ List.replicate v b =
        List.replicate u' b ++ l' ++ List.replicate v' b) :
    u = u' ∧ v = v' ∧ l = l' := by
  have hp := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) he
  simp only [leading_replicate b _ _ hn hl, leading_replicate b _ _ hn' hl',
    List.length_replicate] at hp
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_replicate, ← List.append_assoc] at hr
  have hnr : l.reverse ≠ [] := by simpa using hn
  have hnr' : l'.reverse ≠ [] := by simpa using hn'
  have hlr : b ∉ l.reverse := by simpa using hl
  have hlr' : b ∉ l'.reverse := by simpa using hl'
  have hq := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) hr
  simp only [leading_replicate b _ _ hnr hlr, leading_replicate b _ _ hnr' hlr',
    List.length_replicate] at hq
  subst u'
  subst v'
  exact ⟨rfl, rfl, List.append_cancel_left (List.append_cancel_right he)⟩

private lemma wrap_inj {L b : ℕ} {u v : Split L} {l t : List ℕ}
    (hl : l ≠ []) (ht : t ≠ []) (hbl : b ∉ l) (hbt : b ∉ t)
    (he : wrap b u l = wrap b v t) : u = v ∧ l = t := by
  obtain ⟨h₁, h₂, h₃⟩ := padding_inj hl ht hbl hbt he
  have hu := u.2.isLt
  have hv := v.2.isLt
  obtain ⟨u, j⟩ := u
  obtain ⟨v, k⟩ := v
  dsimp at h₁ h₂ hu hv
  have h : u = v := Fin.ext (by omega)
  subst v
  exact ⟨congrArg (Sigma.mk u) (Fin.ext (by omega) : j = k), h₃⟩

private lemma closed_inj {L r h : ℕ} : Function.Injective (closedWord (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have hlen := congrArg List.length hc
    simp only [closedWord, List.length_replicate] at hlen
    omega
  | succ r ih =>
    intro c c' hc
    change Split L × Closed L r at c c'
    obtain ⟨hk, hw⟩ := wrap_inj (closed_ne_nil c.2) (closed_ne_nil c'.2)
      (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (closed_mem c'.2 hi).1) hc
    exact Prod.ext hk (ih hw)

private lemma open_inj {L r h : ℕ} : Function.Injective (openWord (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have hlen := congrArg List.length hc
    simp only [openWord, List.length_replicate] at hlen
    omega
  | succ r ih =>
    intro c c' hc
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c c'
    have h₁ (x : Split (L + 1) × Closed L r) :
        (openWord (r + 1) h (Sum.inl x)).getLastD 0 = h + 1 := wrap_end _ _ _ _
    have h₂ (x : Fin (L + 1) × Open L r) :
        h + 1 < (openWord (r + 1) h (Sum.inr x)).getLastD 0 := by
      rw [openWord, last_append (open_ne_nil x.2)]
      exact (open_mem x.2 (getLastD_mem (open_ne_nil x.2) 0)).1
    cases c with
    | inl c =>
      cases c' with
      | inl c' =>
        obtain ⟨hk, hw⟩ := wrap_inj (closed_ne_nil c.2) (closed_ne_nil c'.2)
          (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (closed_mem c'.2 hi).1) hc
        exact congrArg Sum.inl (Prod.ext hk (closed_inj hw))
      | inr c' =>
        have ht := (h₁ c).symm.trans (congrArg (fun l : List ℕ => l.getLastD 0) hc)
        exact False.elim (Nat.lt_irrefl _ (ht.symm ▸ h₂ c'))
    | inr c =>
      cases c' with
      | inl c' =>
        have ht := (congrArg (fun l : List ℕ => l.getLastD 0) hc).trans (h₁ c')
        exact False.elim (Nat.lt_irrefl _ (ht ▸ h₂ c))
      | inr c' =>
        have hw : (List.replicate (c.1.val + 1) (h + 1) ++ openWord r (h + 1) c.2) ++ [] =
            (List.replicate (c'.1.val + 1) (h + 1) ++ openWord r (h + 1) c'.2) ++ [] := by
          simpa only [List.append_nil, openWord] using hc
        obtain ⟨hk, _, hl⟩ := padding_inj (v := 0) (v' := 0) (open_ne_nil c.2) (open_ne_nil c'.2)
          (fun hi => Nat.lt_irrefl _ (open_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (open_mem c'.2 hi).1) hw
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (ih hl))

private def pathWord {d n : ℕ} (w : WindowPath (d + 1) n) : List ℕ :=
  List.ofFn (fun i => (w i).val)

private def padded {L r : ℕ} (n : ℕ) (c : Open L r) : List ℕ :=
  List.replicate (n + 1 - (openWord r 0 c).length) 0 ++ openWord r 0 c

private lemma padded_length {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    (padded n c).length = n + 1 := by
  have := open_length (h := 0) c
  simp only [padded, List.length_append, List.length_replicate]
  omega

private def openPath {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    WindowPath (r + 2) n := fun i =>
  have hi : i.val < (padded n c).length := by simpa only [padded_length hn c] using i.isLt
  ⟨(padded n c)[i.val], by
    have hm := List.getElem_mem (l := padded n c) hi
    rcases List.mem_append.mp hm with hm | hm
    · have he := (List.mem_replicate.mp hm).2
      omega
    · have he := (open_mem c hm).2
      omega⟩

private lemma openPath_word {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    pathWord (openPath hn c) = padded n c := by
  apply List.ext_getElem
  · simp [pathWord, padded_length hn c]
  · intro i _ _
    simp only [pathWord, List.getElem_ofFn]
    rfl

private lemma pathWord_inj {d n : ℕ} : Function.Injective (pathWord (d := d) (n := n)) := by
  intro u v he
  funext i
  apply Fin.ext
  have h := List.getElem_of_eq he (i := i.val) (by simpa [pathWord] using i.isLt)
  simpa only [pathWord, List.getElem_ofFn] using h

private lemma openPath_inj {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) :
    Function.Injective (openPath hn) := by
  intro c c' h
  have he := congrArg pathWord h
  simp only [openPath_word, padded] at he
  have he' : (List.replicate (n + 1 - (openWord r 0 c).length) 0 ++ openWord r 0 c) ++ [] =
      (List.replicate (n + 1 - (openWord r 0 c').length) 0 ++ openWord r 0 c') ++ [] := by
    simpa only [List.append_nil] using he
  obtain ⟨_, _, hword⟩ := padding_inj (v := 0) (v' := 0) (open_ne_nil c) (open_ne_nil c')
    (fun hi => Nat.lt_irrefl _ (open_mem c hi).1) (fun hi => Nat.lt_irrefl _ (open_mem c' hi).1) he'
  exact open_inj hword

private lemma count_ofFn_nat {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    (List.ofFn f).count j = ∑ i, if f i = j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [beq_iff_eq, add_comm]

private lemma word_right {d n : ℕ} (w : WindowPath (d + 1) n)
    (h₀ : w 0 = 0) (i : Fin (d + 1)) (hi : 0 < i.val) :
    (pathWord w).count i.val = rightCounts w i := by
  rw [pathWord, List.ofFn_succ, List.count_cons, h₀, count_ofFn_nat, rightCounts,
    occupation_eq_sum]
  have hne : 0 ≠ i.val := by omega
  simp only [beq_iff_eq, Fin.val_zero, if_neg hne, add_zero, Fin.ext_iff]

private lemma word_left {d n : ℕ} (w : WindowPath (d + 1) n) (i : Fin (d + 1)) :
    (pathWord w).count i.val = leftCounts w i + if (w (Fin.last n)).val = i.val then 1 else 0 := by
  rw [pathWord, List.ofFn_succ', List.concat_eq_append, List.count_append, List.count_cons,
    count_ofFn_nat, leftCounts, occupation_eq_sum]
  simp only [List.count_nil, beq_iff_eq, zero_add, Fin.ext_iff]

private lemma path_last {d n : ℕ} (w : WindowPath (d + 1) n) :
    (pathWord w).getLastD 0 = (w (Fin.last n)).val := by
  rw [pathWord, List.ofFn_succ', List.concat_eq_append, List.getLastD_concat]

private lemma cutoff {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (hk : countTest r a L k ≠ 0) (i : Fin (r + 1)) : k i.succ ≤ L + 1 := by
  by_contra hb
  exact hk (if_pos (Or.inr ⟨i, by omega⟩))

private lemma support_count {r L n : ℕ} {a : ℝ} (w : WindowPath (r + 2) n)
    (h₀ : w 0 = 0) (hd : testDiff r a L w ≠ 0) (i : Fin (r + 1)) :
    (pathWord w).count i.succ.val ≤ L + 1 +
      (if i.succ.val = (w (Fin.last n)).val then 1 else 0) := by
  by_cases hl : countTest r a L (leftCounts w) = 0
  · have hr : countTest r a L (rightCounts w) ≠ 0 := by
      intro he
      exact hd (by simp [testDiff, hl, he])
    rw [word_right w h₀ _ (by simp)]
    have hb := cutoff hr i
    omega
  · rw [word_left]
    have hb := cutoff hl i
    by_cases h : (w (Fin.last n)).val = i.succ.val
    · simp [h, Nat.add_le_add_right hb]
    · simpa only [if_neg h, if_neg (Ne.symm h), add_zero] using hb

-- The peak splits the path into two walks. Strip the initial block of zeros.
private lemma mountain_word {r n : ℕ} (w : WindowPath (r + 2) n) (hw : admissible w)
    (hg : degree w = r + 1) (h₀ : w 0 = 0)
    (j : Fin (n + 1)) (hj : w j = Fin.last (r + 1)) :
    ∃ (z : ℕ) (u v : List ℕ),
      pathWord w = List.replicate (z + 1) 0 ++ (1 :: (u ++ v)) ∧
      Walk Asc 1 u (r + 1) ∧ Walk Desc (r + 1) v (w (Fin.last n)).val := by
  obtain ⟨hup, hdown⟩ := leading_mountain w hw hg hj
  let f (i : Fin (j.val + 1)) := (w ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩).val
  let g (i : Fin (n - j.val + 1)) :=
    (w ⟨j.val + i.val, by have := i.isLt; have := j.isLt; omega⟩).val
  let u := List.ofFn (fun i : Fin j.val => f i.succ)
  let v := List.ofFn (fun i : Fin (n - j.val) => g i.succ)
  have he₀ : f 0 = 0 := congrArg Fin.val h₀
  have hef : f (Fin.last j.val) = r + 1 := congrArg Fin.val hj
  have heg : g 0 = r + 1 := by simpa [g] using congrArg Fin.val hj
  have heₙ : g (Fin.last (n - j.val)) = (w (Fin.last n)).val := by
    dsimp [g]
    congr 2
    exact Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
  have hua : Walk Asc 0 u (r + 1) := by
    rw [← he₀, ← hef]
    apply walk_ofFn
    intro i
    let k : Fin n := ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩
    exact ⟨hup (show k.castSucc ≤ j by change i.val ≤ j.val; omega)
      (show k.succ ≤ j by change i.val + 1 ≤ j.val; omega)
      (show k.castSucc ≤ k.succ by change k.val ≤ k.val + 1; omega), (hw k).1⟩
  have hva : Walk Desc (r + 1) v (w (Fin.last n)).val := by
    rw [← heg, ← heₙ]
    apply walk_ofFn
    intro i
    let k : Fin n := ⟨j.val + i.val, by have := i.isLt; have := j.isLt; omega⟩
    exact ⟨hdown (show j ≤ k.castSucc by change j.val ≤ j.val + i.val; omega)
      (show j ≤ k.succ by change j.val ≤ j.val + i.val + 1; omega)
      (show k.castSucc ≤ k.succ by change k.val ≤ k.val + 1; omega), (hw k).2⟩
  have hword : pathWord w = 0 :: (u ++ v) := by
    rw [pathWord, List.ofFn_succ, h₀]
    congr 1
    apply List.ext_getElem
    · simp [u, v]
      have := j.isLt
      omega
    · intro i hi _
      rw [List.getElem_ofFn]
      by_cases h : i < u.length
      · rw [List.getElem_append_left h]
        simp only [u, f, List.getElem_ofFn]
        rfl
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        simp only [v, g, List.getElem_ofFn, u, List.length_ofFn]
        congr 2
        apply Fin.ext
        have hle : j.val ≤ i := by simpa [u] using Nat.le_of_not_gt h
        simp only [Fin.val_succ]
        omega
  obtain ⟨z, p, hh, hp⟩ := asc_strip hua (by omega)
  refine ⟨z, p, v, ?_, hp, hva⟩
  rw [hword, hh]
  simp [List.replicate_succ, List.append_assoc]

private lemma rooted_support {L r n : ℕ} {a : ℝ} (hn : (r + 1) * (L + 1) < n)
    (w : WindowPath (r + 2) n) (hr : rootedTerm r a L w ≠ 0) :
    ∃ c : Open L r, openPath hn c = w := by
  have hend : w 0 = 0 ∧ w (Fin.last n) ≠ 0 := by
    by_contra h
    exact hr (if_neg h)
  have hc : coefficient r a L w ≠ 0 := by simpa [rootedTerm, hend] using hr
  have hg : degree w = r + 1 := by
    by_contra h
    exact hc (if_neg h)
  have hw : admissible w := by
    by_contra h
    exact hc (by simp [coefficient, hg, residual_prod_eq_zero w h])
  have hd : testDiff r a L w ≠ 0 := by
    intro h
    exact hc (by simp [coefficient, h])
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w hd
  obtain ⟨z, u, v, hword, hu, hv⟩ := mountain_word w hw hg hend.1 j hj
  have he : 0 < (w (Fin.last n)).val := by
    by_contra h
    exact hend.2 (Fin.ext (by change (w (Fin.last n)).val = 0; omega))
  have hu' : Walk Asc (0 + 1) u (0 + r + 1) := by simpa only [zero_add] using hu
  have hv' : Walk Desc (0 + r + 1) v (w (Fin.last n)).val := by simpa only [zero_add] using hv
  obtain ⟨c, hshape⟩ := open_of_walk (L := L) hu' hv' he (by
    intro i hi
    by_cases hib : i < r + 2
    · let k : Fin (r + 1) := ⟨i - 1, by omega⟩
      have hk : k.succ.val = i := by dsimp [k]; omega
      have hb := support_count w hend.1 hd k
      rw [hk, hword, List.count_append] at hb
      exact (Nat.le_add_left _ _).trans hb
    · have hnot : i ∉ 1 :: (u ++ v) := by
        intro hm
        have hp : i ∈ pathWord w := hword ▸ List.mem_append_right _ hm
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp hp
        have := (w k).isLt
        omega
      simp [List.count_eq_zero.mpr hnot])
  refine ⟨c, pathWord_inj ?_⟩
  rw [openPath_word, padded, hshape, hword]
  have hlen := congrArg List.length hword
  simp only [pathWord, List.length_ofFn, List.length_append, List.length_replicate] at hlen
  rw [show n + 1 - (1 :: (u ++ v)).length = z + 1 by omega]

-- Every nonzero summand has a unique word. Its length determines the zero padding.
private lemma sum_openPath {L r n : ℕ} {a : ℝ} (hn : (r + 1) * (L + 1) < n)
    (p : WindowPath (r + 2) n → Prop) [DecidablePred p] :
    (∑ w, if p w then rootedTerm r a L w else 0) =
      ∑ c, if p (openPath hn c) then rootedTerm r a L (openPath hn c) else 0 := by
  classical
  let S := (Finset.univ : Finset (Open L r)).image (openPath hn)
  calc
    _ = ∑ w ∈ S, if p w then rootedTerm r a L w else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro w _ hw
      by_cases h : rootedTerm r a L w = 0
      · simp [h]
      · obtain ⟨c, hc⟩ := rooted_support hn w h
        exact (hw (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)).elim
    _ = _ := Finset.sum_image (openPath_inj hn).injOn

private def edgeRun {M : Type} [Monoid M] (f : ℕ → ℕ → M) : ℕ → List ℕ → M
  | _, [] => 1
  | i, j :: l => f i j * edgeRun f j l

private lemma edgeRun_append_at {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (i j : ℕ) (l t : List ℕ) :
    edgeRun f i (l ++ j :: t) = edgeRun f i (l ++ [j]) * edgeRun f j t := by
  induction l generalizing i with
  | nil => simp [edgeRun]
  | cons k l ih => simp [edgeRun, ih, mul_assoc]

private lemma edgeRun_repeat {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (j : ℕ) (k : ℕ) (l : List ℕ) :
    edgeRun f j (List.replicate k j ++ l) = f j j ^ k * edgeRun f j l := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, edgeRun, ih, pow_succ', mul_assoc]

private lemma edgeRun_ofFn {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    {n : ℕ} (v : Fin (n + 1) → ℕ) :
    edgeRun f (v 0) (List.ofFn fun i : Fin n => v i.succ) =
      ∏ i : Fin n, f (v i.castSucc) (v i.succ) := by
  induction n with
  | zero => simp [edgeRun]
  | succ n ih =>
    rw [List.ofFn_succ, edgeRun, Fin.prod_univ_succ]
    rw [ih (fun i => v i.succ)]
    simp only [Fin.succ_castSucc]
    rfl

private lemma run_wrap {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U S : M)
    {h L : ℕ} (hu : f h (h + 1) = U) (hs : f (h + 1) (h + 1) = S)
    (k : Split L) (l t : List ℕ) :
    edgeRun f h (wrap (h + 1) k l ++ t) =
      (U * S ^ k.1.val) * edgeRun f (h + 1) (l ++ [h + 1]) * edgeRun f (h + 1) t := by
  simp only [wrap, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [edgeRun, edgeRun_repeat, edgeRun_append_at, edgeRun_repeat, hu, hs]
  have hk : k.2.val + (k.1.val - k.2.val) = k.1.val := by have := k.2.isLt; omega
  have hh : S ^ k.2.val * S ^ (k.1.val - k.2.val) = S ^ k.1.val := by rw [← pow_add, hk]
  rw [← hh]
  ac_rfl

private def closedWeight {M : Type} [CommMonoid M] {L : ℕ} (U D S : M) :
    (r : ℕ) → Closed L r → M
  | 0, k => U * D * S ^ k.val
  | r + 1, c => U * D * S ^ c.1.1.val * closedWeight U D S r c.2

private def openWeight {M : Type} [CommMonoid M] {L : ℕ} (U D S : M) :
    (r : ℕ) → Open L r → M
  | 0, k => U * S ^ k.val
  | r + 1, Sum.inl c => U * S ^ c.1.1.val * closedWeight U D S r c.2
  | r + 1, Sum.inr c => U * S ^ c.1.val * openWeight U D S r c.2

private lemma run_closed {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Closed L r) :
    edgeRun f h (closedWord r h c ++ [h]) = closedWeight U D S r c := by
  induction r generalizing h with
  | zero =>
    simp [closedWord, closedWeight, List.replicate_succ, edgeRun, edgeRun_repeat,
      hu, hd, hs, mul_comm, mul_assoc]
  | succ r ih =>
    change Split L × Closed L r at c
    change edgeRun f h (wrap (h + 1) c.1 (closedWord r (h + 1) c.2) ++ [h]) = _
    rw [run_wrap f U S (hu h) (hs h), ih]
    simp only [closedWeight, edgeRun, hd, mul_one]
    ac_rfl

private lemma run_open {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Open L r) :
    edgeRun f h (openWord r h c) = openWeight U D S r c := by
  induction r generalizing h with
  | zero =>
    simp only [openWord, openWeight, List.replicate_succ, edgeRun, hu]
    rw [← List.append_nil (List.replicate _ _), edgeRun_repeat, hs, edgeRun, mul_one]
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      rw [openWord, ← List.append_nil (wrap _ _ _), run_wrap f U S (hu h) (hs h),
        run_closed f U D S hu hd hs]
      simp [edgeRun, openWeight]
    | inr c =>
      simp only [openWord, openWeight, List.replicate_succ, List.cons_append, edgeRun, hu]
      rw [edgeRun_repeat, hs, ih]
      rw [mul_assoc]

private def residualNat (a : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 ∨ i = j + 1 then a else if i = j then 1 - (if 0 < i then a else 0) else 0

private lemma residual_nat {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    residual a 0 i j = residualNat a i.val j.val := by
  simp only [residual, residualNat, Fin.ext_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, ite_self, sub_zero]

private lemma openPath_run {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r)
    {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M) (h₀ : f 0 0 = 1)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) :
    (∏ i : Fin n, f (openPath hn c i.castSucc).val (openPath hn c i.succ).val) =
      openWeight U D S r c := by
  have hp : 0 < n + 1 - (openWord r 0 c).length := by
    have := open_length (h := 0) c
    omega
  have he := openPath_word hn c
  rw [pathWord, List.ofFn_succ, padded, show n + 1 - (openWord r 0 c).length =
    (n - (openWord r 0 c).length) + 1 by omega, List.replicate_succ, List.cons_append] at he
  obtain ⟨hl, ht⟩ := List.cons.inj he
  rw [← edgeRun_ofFn f (fun i => (openPath hn c i).val), hl, ht, edgeRun_repeat, h₀,
    one_pow, one_mul, run_open f U D S hu hd hs]

private lemma openPath_start {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    openPath hn c 0 = 0 := by
  have he := openPath_word hn c
  have hp : n + 1 - (openWord r 0 c).length = (n - (openWord r 0 c).length) + 1 := by
    have := open_length (h := 0) c
    omega
  rw [pathWord, List.ofFn_succ, padded, hp, List.replicate_succ, List.cons_append] at he
  exact Fin.ext (List.cons.inj he).1

private lemma openPath_end {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    (openPath hn c (Fin.last n)).val = (openWord r 0 c).getLastD 0 := by
  rw [← path_last, openPath_word, padded, last_append (open_ne_nil c)]

private lemma closed_rises {L r : ℕ} (c : Closed L r) :
    closedWeight (Multiplicative.ofAdd (1 : ℕ)) 1 1 r c = Multiplicative.ofAdd (r + 1) := by
  induction r with
  | zero => simp [closedWeight]
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWeight, mul_one, one_pow, ih]
    change Multiplicative.ofAdd (1 + (r + 1)) = _
    rw [Nat.add_comm 1]

private lemma open_rises {L r : ℕ} (c : Open L r) :
    openWeight (Multiplicative.ofAdd (1 : ℕ)) 1 1 r c = Multiplicative.ofAdd (r + 1) := by
  induction r with
  | zero => simp [openWeight]
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c <;> simp only [openWeight, one_pow, mul_one, closed_rises, ih] <;>
      change Multiplicative.ofAdd (1 + (r + 1)) = _ <;> rw [Nat.add_comm 1]

private lemma openPath_degree {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    degree (openPath hn c) = r + 1 := by
  let f (i j : ℕ) : Multiplicative ℕ := Multiplicative.ofAdd (if i < j then 1 else 0)
  have he := (openPath_run hn c f (Multiplicative.ofAdd 1) 1 1 rfl
    (by intro i; simp [f]) (by intro i; simp [f])
    (by intro i; simp [f])).trans (open_rises c)
  have hs (s : Finset (Fin n)) :
      (∏ i ∈ s, f (openPath hn c i.castSucc).val (openPath hn c i.succ).val) =
        Multiplicative.ofAdd (∑ i ∈ s, rise (openPath hn c i.castSucc) (openPath hn c i.succ)) := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]; rfl
  rw [hs] at he
  rw [degree, openPath_start, Fin.val_zero, zero_add]
  exact congrArg Multiplicative.toAdd he

private lemma openPath_residual {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    (∏ i : Fin n, residual a 0 (openPath hn c i.castSucc) (openPath hn c i.succ)) =
      openWeight a a (1 - a) r c := by
  simp_rw [residual_nat]
  apply openPath_run
  · simp [residualNat]
  · intro i
    simp [residualNat]
  · intro i
    simp [residualNat, show i ≠ i + 1 + 1 by omega]
  · intro i
    simp [residualNat]

private noncomputable def profileTest (r : ℕ) (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) : ℝ :=
  countTest r a L (fun i => C (h + i.val))

private lemma countTest_congr {r L : ℕ} {a : ℝ} {k k' : Counts (r + 2)}
    (he : ∀ i : Fin (r + 1), k i.succ = k' i.succ) :
    countTest r a L k = countTest r a L k' := by
  have ht := he (Fin.last r)
  rw [Fin.succ_last] at ht
  have hp (i : Fin r) : k i.succ.castSucc = k' i.succ.castSucc := by
    simpa only [Fin.succ_castSucc] using he i.castSucc
  simp only [countTest, ht, he, hp]

private lemma profile_congr {r L h : ℕ} {a : ℝ} {C C' : ℕ → ℕ}
    (he : ∀ i, h < i → C i = C' i) : profileTest r a L h C = profileTest r a L h C' := by
  apply countTest_congr
  intro i
  exact he _ (by simp)

private noncomputable def shallowPower (x : ℝ) (L k : ℕ) : ℝ :=
  if L + 1 < k then 0 else x ^ k

private lemma profile_base (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) :
    profileTest 0 a L h C = clippedPower (deepest a) L (C (h + 1)) := by
  rw [profileTest, countTest_two]
  rfl

-- At a shallow state the cutoff and weight factor from the higher-state test.
private lemma profile_step (r : ℕ) (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) :
    profileTest (r + 1) a L h C =
      shallowPower (shallow a (upperBound r)) L (C (h + 1)) * profileTest r a L (h + 1) C := by
  have hidx (i : Fin r) : r - (i.val + 1) = r - 1 - i.val := by omega
  have hsum (i : ℕ) : h + (i + 1 + 1) = h + 1 + (i + 1) := by omega
  simp only [profileTest, countTest, Fin.exists_fin_succ (n := r + 1),
    Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, zero_add,
    Nat.add_sub_cancel, Nat.sub_zero, hsum, hidx, shallowPower]
  by_cases hb : L + 1 < C (h + 1)
  · simp [hb]
  by_cases hhi : C (h + 1 + (r + 1)) = 0 ∨
      ∃ i : Fin (r + 1), L + 1 < C (h + 1 + (i.val + 1))
  · simp only [hb, if_false, false_or, if_pos hhi, mul_zero] at *
  · simp only [hb, if_false, false_or, if_neg hhi]
    ring

private noncomputable def closedTest {L : ℕ} (a : ℝ) : (r : ℕ) → Closed L r → ℝ
  | 0, k => deepest a ^ (k.val + 1)
  | r + 1, c => shallow a (upperBound r) ^ (c.1.1.val + 2) * closedTest a r c.2

private lemma closed_profile {L r h : ℕ} (a : ℝ) (c : Closed L r) :
    profileTest r a L h (closedWord r h c).count = closedTest a r c := by
  induction r generalizing h with
  | zero =>
    have hk := (c : Fin (L + 1)).isLt
    have hcut : ¬ L + 1 < (c : Fin (L + 1)).val + 1 := by omega
    rw [profile_base]
    simp [closedWord, closedTest, clippedPower, hcut]
  | succ r ih =>
    change Split L × Closed L r at c
    let l := closedWord r (h + 1) c.2
    have hne : l.count (h + 1) = 0 := List.count_eq_zero.mpr
      (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1)
    have hk := c.1.1.isLt
    have hcut : ¬ L + 1 < c.1.1.val + 2 := by omega
    change profileTest (r + 1) a L h (wrap (h + 1) c.1 l).count = _
    rw [profile_step, wrap_count, if_pos rfl]
    have he : profileTest r a L (h + 1) (wrap (h + 1) c.1 l).count =
        profileTest r a L (h + 1) l.count := by
      apply profile_congr
      intro i hi
      rw [wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero]
    rw [he, ih]
    simp [closedTest, shallowPower, l, hne, hcut]

private def countBefore (l : List ℕ) (i : ℕ) : ℕ :=
  l.count i - if i = l.getLastD 0 then 1 else 0

private noncomputable def wordDiff (r : ℕ) (a : ℝ) (L h : ℕ) (l : List ℕ) : ℝ :=
  profileTest r a L h (countBefore l) - profileTest r a L h l.count

private lemma openPath_diff {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    testDiff r a L (openPath hn c) = wordDiff r a L 0 (openWord r 0 c) := by
  unfold testDiff wordDiff profileTest
  congr 1
  · apply countTest_congr
    intro i
    have hw := word_left (openPath hn c) i.succ
    simp only [openPath_word, padded, List.count_append, List.count_replicate, beq_iff_eq,
      if_neg (by simp : 0 ≠ i.succ.val), zero_add, openPath_end] at hw
    simp only [zero_add, countBefore]
    by_cases h : i.succ.val = (openWord r 0 c).getLastD 0
    · simp only [if_pos h] at ⊢
      simp only [if_pos h.symm] at hw
      omega
    · simp only [if_neg h, Nat.sub_zero] at ⊢
      simp only [if_neg (Ne.symm h), add_zero] at hw
      exact hw.symm
  · apply countTest_congr
    intro i
    have hw := word_right _ (openPath_start hn c) i.succ (by simp)
    simp only [openPath_word, padded, List.count_append, List.count_replicate, beq_iff_eq,
      if_neg (by simp : 0 ≠ i.succ.val), zero_add] at hw
    simpa only [zero_add] using hw.symm

private lemma wordDiff_base {L h : ℕ} (a : ℝ) (k : Open L 0) :
    wordDiff 0 a L h (openWord 0 h k) =
      clippedPower (deepest a) L k.val - clippedPower (deepest a) L (k.val + 1) := by
  simp [wordDiff, profile_base, openWord, countBefore, List.getLast?_replicate]

private lemma wordDiff_wrap {L r h : ℕ} (a : ℝ) (k : Split (L + 1)) (c : Closed L r) :
    wordDiff (r + 1) a L h (wrap (h + 1) k (closedWord r (h + 1) c)) =
      (shallowPower (shallow a (upperBound r)) L (k.1.val + 1) -
        shallowPower (shallow a (upperBound r)) L (k.1.val + 2)) * closedTest a r c := by
  let l := closedWord r (h + 1) c
  have hn : l.count (h + 1) = 0 :=
    List.count_eq_zero.mpr (fun hi => Nat.lt_irrefl _ (closed_mem c hi).1)
  have hc : (wrap (h + 1) k l).count (h + 1) = k.1.val + 2 := by
    rw [wrap_count, if_pos rfl, hn, zero_add]
  have hb : countBefore (wrap (h + 1) k l) (h + 1) = k.1.val + 1 := by
    rw [countBefore, wrap_end, hc, if_pos rfl]
    omega
  have hr : profileTest r a L (h + 1) (wrap (h + 1) k l).count =
      profileTest r a L (h + 1) l.count := by
    apply profile_congr
    intro i hi
    rw [wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero]
  have hl : profileTest r a L (h + 1) (countBefore (wrap (h + 1) k l)) =
      profileTest r a L (h + 1) l.count := by
    apply profile_congr
    intro i hi
    rw [countBefore, wrap_end, wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero,
      if_neg (by omega : i ≠ h + 1), Nat.sub_zero]
  change wordDiff (r + 1) a L h (wrap (h + 1) k l) = _
  rw [wordDiff, profile_step, profile_step, hb, hc, hl, hr, closed_profile]
  ring

private lemma wordDiff_prepend {L r h : ℕ} (a : ℝ) (k : Fin (L + 1)) (c : Open L r) :
    wordDiff (r + 1) a L h (List.replicate (k.val + 1) (h + 1) ++ openWord r (h + 1) c) =
      shallow a (upperBound r) ^ (k.val + 1) * wordDiff r a L (h + 1) (openWord r (h + 1) c) := by
  let l := openWord r (h + 1) c
  let t := List.replicate (k.val + 1) (h + 1) ++ l
  have hn : l.count (h + 1) = 0 :=
    List.count_eq_zero.mpr (fun hi => Nat.lt_irrefl _ (open_mem c hi).1)
  have he : t.getLastD 0 = l.getLastD 0 := last_append (open_ne_nil c) 0
  have hh : h + 1 < l.getLastD 0 := (open_mem c (getLastD_mem (open_ne_nil c) 0)).1
  have hc : t.count (h + 1) = k.val + 1 := by
    simp [t, hn, List.count_append]
  have hb : countBefore t (h + 1) = k.val + 1 := by
    rw [countBefore, he, hc, if_neg (by omega : h + 1 ≠ l.getLastD 0), Nat.sub_zero]
  have hr (i : ℕ) (hi : h + 1 < i) : t.count i = l.count i := by
    simp [t, List.count_append, List.count_replicate, show h + 1 ≠ i by omega]
  have hl (i : ℕ) (hi : h + 1 < i) : countBefore t i = countBefore l i := by
    simp only [countBefore, he, hr i hi]
  have hcut : ¬ L + 1 < k.val + 1 := by have := k.isLt; omega
  change wordDiff (r + 1) a L h t = _
  rw [wordDiff, profile_step, profile_step, hb, hc, profile_congr hl, profile_congr hr]
  simp only [shallowPower, if_neg hcut, wordDiff]
  ring

private noncomputable def closedTerm {L : ℕ} (a : ℝ) (r : ℕ) (c : Closed L r) : ℝ :=
  closedWeight a a (1 - a) r c * closedTest a r c ^ 2

private noncomputable def singleTerm (s x : ℝ) (k : ℕ) : ℝ := s ^ k * (x ^ (k + 1)) ^ 2

private noncomputable def doubleTerm (s x : ℝ) (k : ℕ) : ℝ := s ^ k * (x ^ (k + 2)) ^ 2

private noncomputable def endTerm (s x : ℝ) (L k : ℕ) : ℝ :=
  s ^ k * (shallowPower x L (k + 1) - shallowPower x L (k + 2)) ^ 2

-- The recursion follows the two possible placements of the endpoint.
private noncomputable def shapeEnergy {L : ℕ} (a : ℝ) : (r : ℕ) → Open L r → ℝ
  | 0, k => a * (1 - a) ^ k.val *
      (clippedPower (deepest a) L k.val - clippedPower (deepest a) L (k.val + 1)) ^ 2
  | r + 1, Sum.inl c =>
    a * endTerm (1 - a) (shallow a (upperBound r)) L c.1.1.val * closedTerm a r c.2
  | r + 1, Sum.inr c =>
    a * singleTerm (1 - a) (shallow a (upperBound r)) c.1.val * shapeEnergy a r c.2

private lemma shapeEnergy_eq {L r h : ℕ} (a : ℝ) (c : Open L r) :
    openWeight a a (1 - a) r c * wordDiff r a L h (openWord r h c) ^ 2 =
      shapeEnergy a r c := by
  induction r generalizing h with
  | zero => rw [wordDiff_base]; rfl
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWeight, openWord, wordDiff_wrap, shapeEnergy, endTerm, closedTerm, mul_pow]
      ring
    | inr c =>
      simp only [openWeight, openWord, wordDiff_prepend, shapeEnergy, singleTerm, mul_pow]
      rw [← ih (h := h + 1) c.2]
      ring

private lemma openPath_term {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    rootedTerm r a L (openPath hn c) = shapeEnergy a r c := by
  have he : openPath hn c (Fin.last n) ≠ 0 := by
    intro hz
    have hh := (open_mem (h := 0) c (getLastD_mem (open_ne_nil c) 0)).1
    rw [← openPath_end hn c, hz, Fin.val_zero] at hh
    exact (Nat.lt_irrefl 0 hh)
  rw [rootedTerm, if_pos ⟨openPath_start hn c, he⟩, coefficient, if_pos (openPath_degree hn c),
    openPath_residual, openPath_diff, shapeEnergy_eq]

private lemma split_sum (K : ℕ) (f : ℕ → ℝ) :
    (∑ k : Split K, f k.1.val) = ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * f k := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) * f k) K

private lemma power_term (s x : ℝ) (k v : ℕ) :
    s ^ k * (x ^ (k + v)) ^ 2 = x ^ (2 * v) * (s * x ^ 2) ^ k := by
  rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [Nat.mul_comm k 2, Nat.mul_comm v 2]
  ring

private lemma single_sum (s x : ℝ) (L : ℕ) :
    (∑ k : Fin (L + 1), singleTerm s x k.val) = oneBlock s x L := by
  simp only [singleTerm, power_term, Nat.mul_one, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
    oneBlock, geom]

private lemma double_sum (s x : ℝ) (L : ℕ) :
    (∑ k : Split L, doubleTerm s x k.1.val) = twoBlocks s x L := by
  rw [split_sum, twoBlocks, geomLinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [doubleTerm, power_term]
  change ((k : ℝ) + 1) * (x ^ 4 * (s * x ^ 2) ^ k) = _
  ring

private lemma end_sum (s x : ℝ) (L : ℕ) :
    (∑ k : Split (L + 1), endTerm s x L k.1.val) = shallowEdge s x L := by
  simp only [split_sum, Finset.sum_range_succ _ L]
  have hmid (k : ℕ) (hk : k ∈ Finset.range L) :
      ((k : ℝ) + 1) * endTerm s x L k =
        ((x - 1) ^ 2 * x ^ 2) * (((k : ℝ) + 1) * (s * x ^ 2) ^ k) := by
    have hk' := Finset.mem_range.mp hk
    have h₁ : ¬ L + 1 < k + 1 := by omega
    have h₂ : ¬ L + 1 < k + 2 := by omega
    rw [endTerm, shallowPower, shallowPower, if_neg h₁, if_neg h₂]
    rw [show x ^ (k + 1) - x ^ (k + 2) = x ^ (k + 1) * (1 - x) by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ x (k + 1)]; ring]
    rw [mul_pow, ← mul_assoc (s ^ k), power_term]
    simp only [Nat.mul_one]
    ring
  have hlast : endTerm s x L L = x ^ 2 * (s * x ^ 2) ^ L := by
    simp only [endTerm, shallowPower, lt_irrefl, if_false,
      show L + 1 < L + 2 by omega, if_true, sub_zero, power_term, Nat.mul_one]
  rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum, hlast, shallowEdge, geomLinear]
  ring

private lemma closedTerm_sum (a : ℝ) (L r : ℕ) :
    (∑ c : Closed L r, closedTerm a r c) = excursionMass a L r := by
  induction r with
  | zero =>
    change (∑ k : Fin (L + 1), closedTerm a 0 k) = _
    have ht (k : Fin (L + 1)) : closedTerm a 0 k =
        a ^ 2 * singleTerm (1 - a) (deepest a) k.val := by
      simp only [closedTerm, closedWeight, closedTest, singleTerm]
      ring
    simp_rw [ht, ← Finset.mul_sum, single_sum, excursionMass]
  | succ r ih =>
    change (∑ c : Split L × Closed L r, closedTerm a (r + 1) c) = _
    have ht (c : Split L × Closed L r) : closedTerm a (r + 1) c =
        (a ^ 2 * doubleTerm (1 - a) (shallow a (upperBound r)) c.1.1.val) *
          closedTerm a r c.2 := by
      simp only [closedTerm, closedWeight, closedTest, doubleTerm, mul_pow]
      ring
    simp_rw [ht, Fintype.sum_prod_type, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, ← Finset.mul_sum, double_sum, excursionMass]

private lemma low_end {L r n : ℕ} (hn : ((r + 1) + 1) * (L + 1) < n)
    (c : Split (L + 1) × Closed L r) :
    openPath hn (Sum.inl c) (Fin.last n) = 1 := by
  apply Fin.ext
  rw [openPath_end]
  exact wrap_end _ _ _ _

private lemma high_end {L r n : ℕ} (hn : ((r + 1) + 1) * (L + 1) < n)
    (c : Fin (L + 1) × Open L r) :
    openPath hn (Sum.inr c) (Fin.last n) ≠ 1 := by
  have hh : 1 < (openPath hn (Sum.inr c) (Fin.last n)).val := by
    rw [openPath_end, openWord, last_append (open_ne_nil c.2)]
    exact (open_mem c.2 (getLastD_mem (open_ne_nil c.2) 0)).1
  intro hz
  rw [hz] at hh
  exact Nat.lt_irrefl 1 hh

private lemma low_energy_count (r : ℕ) (a : ℝ) (L n : ℕ)
    (hn : (r + 2) * (L + 1) < n) :
    lowEndEnergy r a L n =
      a * shallowEdge (1 - a) (shallow a (upperBound r)) L * excursionMass a L r := by
  unfold lowEndEnergy
  rw [sum_openPath hn]
  change (∑ c : (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r), _) = _
  simp only [Fintype.sum_sum_type, low_end, high_end, if_true, if_false, Finset.sum_const_zero,
    add_zero, openPath_term, shapeEnergy]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, closedTerm_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, end_sum]

theorem h1 : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H1
  intro r a L n _ _ hn
  change lowEndEnergy r a L n = _
  -- Expose the linear geometric sums in the two remaining comparisons.
  convert (low_energy_count r a L n hn) using 3
  · let x := shallow a (upperBound r)
    let q := (1 - a) * x ^ 2
    unfold shallowEdge geomLinear
    change (x - 1) ^ 2 * x ^ 2 * (∑ k ∈ Finset.range L, _) + _ * x ^ 2 * q ^ L = _
    rfl
  · clear hn
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [excursionMass]
      change a ^ 2 * _ * _ = _
      rw [ih]
      unfold twoBlocks geomLinear
      let x := shallow a (upperBound r)
      let q := (1 - a) * x ^ 2
      change a ^ 2 * (x ^ 4 * (∑ k ∈ Finset.range L, _)) * excursionMass a L r = _
      rfl

end KUpNest1

theorem proof1 : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H1 := KUpNest1.h1


-- Adapted from arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1.H2 (5bbb685eef9698016c15643ebe952f9218c7fedc).

-- Proof of arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @zepedroc

open scoped BigOperators
open OMA.S_arxiv_2609_27836

namespace KUpNest2

-- These definitions agree definitionally with the ones in the reduction.
private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def rise {d : ℕ} (i j : Fin (d + 1)) : ℕ := if i < j then 1 else 0

private def degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ k : Fin n, rise (w k.castSucc) (w k.succ)

private def admissible {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Prop :=
  ∀ k : Fin n, (w k.succ).val ≤ (w k.castSucc).val + 1 ∧
    (w k.castSucc).val ≤ (w k.succ).val + 1

private def residual {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if j.val = i.val + 1 ∨ i.val = j.val + 1 then a
  else if i = j then 1 - (if i.val < d then a * t ^ 2 else 0) -
    (if 0 < i.val then a else 0) else 0

private def extendPath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : ℕ) : Fin (d + 1) :=
  w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

private lemma extendPath_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    extendPath w k.val = w k := by
  unfold extendPath
  apply congrArg w
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

private def risingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w k) (extendPath w (k + 1))

private def fallingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w (k + 1)) (extendPath w k)

private lemma rising_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (risingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma falling_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (fallingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma walk_balance {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val + fallingTo w j.val = (w 0).val + risingTo w j.val := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (extendPath w m).val + fallingTo w m = (w 0).val + risingTo w m := by
    induction m with
    | zero => simp [extendPath, fallingTo, risingTo]
    | succ m ih =>
      let k : Fin n := ⟨m, by omega⟩
      have h₀ : extendPath w m = w k.castSucc := extendPath_eq w k.castSucc
      have h₁ : extendPath w (m + 1) = w k.succ := extendPath_eq w k.succ
      simp only [fallingTo, risingTo, Finset.sum_range_succ]
      change (extendPath w (m + 1)).val +
          (fallingTo w m + rise (extendPath w (m + 1)) (extendPath w m)) =
        (w 0).val + (risingTo w m + rise (extendPath w m) (extendPath w (m + 1)))
      have hstep : (extendPath w (m + 1)).val +
          rise (extendPath w (m + 1)) (extendPath w m) =
          (extendPath w m).val + rise (extendPath w m) (extendPath w (m + 1)) := by
        rw [h₀, h₁]
        obtain ⟨hu, hd⟩ := hw k
        unfold rise
        change (w k.succ).val + (if (w k.succ).val < (w k.castSucc).val then 1 else 0) =
          (w k.castSucc).val + (if (w k.castSucc).val < (w k.succ).val then 1 else 0)
        split_ifs <;> omega
      have hind := ih (by omega)
      omega
  simpa only [extendPath_eq] using aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma edge_sum_range {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (g : Fin (d + 1) → Fin (d + 1) → ℕ) :
    (∑ k : Fin n, g (w k.castSucc) (w k.succ)) =
      ∑ k ∈ Finset.range n, g (extendPath w k) (extendPath w (k + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (extendPath w k) (extendPath w (k + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ g
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma degree_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    degree w = (w 0).val + risingTo w n := by
  rw [degree, edge_sum_range]
  rfl

-- Reaching the top exhausts the rise budget. Every fall follows the peak.
private lemma leading_mountain {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)}
    (hj : w j = Fin.last d) :
    MonotoneOn w (Set.Iic j) ∧ AntitoneOn w (Set.Ici j) := by
  have htop : (w j).val = d := congrArg Fin.val hj
  have heq := walk_balance w hw j
  have hbound := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq] at hdeg
  have hf : fallingTo w j.val = 0 := by omega
  have hr : risingTo w j.val = risingTo w n := by omega
  constructor
  · intro i hi k hk hik
    have hfi := falling_mono w (show i.val ≤ j.val from hi)
    have hfk := falling_mono w (show k.val ≤ j.val from hk)
    have hu := rising_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w i).val ≤ (w k).val
    omega
  · intro i hi k hk hik
    have hRi := rising_mono w (show j.val ≤ i.val from hi)
    have hRk := rising_mono w (show j.val ≤ k.val from hk)
    have hRi' := rising_mono w (Nat.le_of_lt_succ i.isLt)
    have hRk' := rising_mono w (Nat.le_of_lt_succ k.isLt)
    have hfall := falling_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w k).val ≤ (w i).val
    omega

private def leftCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.castSucc)

private def rightCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.succ)

private noncomputable def testDiff (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (leftCounts w) - countTest r a L (rightCounts w)

private lemma top_of_nonzeroTest {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : k (Fin.last (r + 1)) ≠ 0 := by
  intro hk
  exact h (if_pos (Or.inl hk))

private lemma occupation_visit {m n : ℕ} {v : Fin n → Fin m} {i : Fin m}
    (h : occupation v i ≠ 0) : ∃ k, v k = i := by
  rw [occupation, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma top_of_nonzeroDiff {r L n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (h : testDiff r a L w ≠ 0) : ∃ j, w j = Fin.last (r + 1) := by
  by_cases hp : countTest r a L (leftCounts w) = 0
  · have hs : countTest r a L (rightCounts w) ≠ 0 := by
      intro hs
      exact h (by simp [testDiff, hp, hs])
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hs)
    exact ⟨j.succ, hj⟩
  · obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hp)
    exact ⟨j.castSucc, hj⟩

private lemma residual_prod_eq_zero {d n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : ¬ admissible w) (t : ℝ) :
    (∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) = 0 := by
  classical
  unfold admissible at hw
  simp only [not_forall, not_and_or, not_le] at hw
  obtain ⟨k, hk⟩ := hw
  have hup : (w k.succ).val ≠ (w k.castSucc).val + 1 := by omega
  have hdown : (w k.castSucc).val ≠ (w k.succ).val + 1 := by omega
  have heq : w k.castSucc ≠ w k.succ := by
    intro e
    have ev := congrArg Fin.val e
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [residual, hup, hdown, heq])

private noncomputable def coefficient (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if degree w = r + 1 then
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) * testDiff r a L w ^ 2
  else 0

private lemma occupation_eq_sum {m n : ℕ} (v : Fin n → Fin m) (i : Fin m) :
    occupation v i = ∑ k : Fin n, if v k = i then 1 else 0 := by
  rw [occupation, ← Finset.sum_filter, Finset.card_eq_sum_ones]

private noncomputable def rootedTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if w 0 = 0 ∧ w (Fin.last n) ≠ 0 then coefficient r a L w else 0

private noncomputable def rootedEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L w

private noncomputable def clippedPower (x : ℝ) (L k : ℕ) : ℝ :=
  if k = 0 ∨ L + 1 < k then 0 else x ^ k

private lemma countTest_two (a : ℝ) (L : ℕ) (k : Counts 2) :
    countTest 0 a L k = clippedPower (deepest a) L (k 1) := by
  have he : (∃ i : Fin 1, L + 1 < k i.succ) ↔ L + 1 < k 1 := by
    constructor
    · rintro ⟨i, hi⟩
      have h : i = 0 := Subsingleton.elim _ _
      simpa only [h, show (0 : Fin 1).succ = (1 : Fin 2) by decide] using hi
    · exact fun h => ⟨0, by rwa [show (0 : Fin 1).succ = (1 : Fin 2) by decide]⟩
  simp [countTest, clippedPower, he, show Fin.last 1 = (1 : Fin 2) from rfl]

private noncomputable def highEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w

private abbrev WindowPath := OMA.S_arxiv_2609_27836.Path

-- A walk records the states after its initial state, with its endpoint in the index.
private inductive Walk (R : ℕ → ℕ → Prop) : ℕ → List ℕ → ℕ → Prop
  | nil (i : ℕ) : Walk R i [] i
  | cons {i j k : ℕ} {l : List ℕ} : R i j → Walk R j l k → Walk R i (j :: l) k

private def Asc (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i + 1

private def Desc (i j : ℕ) : Prop := j ≤ i ∧ i ≤ j + 1

private lemma asc_bounds {i e : ℕ} {l : List ℕ} (h : Walk Asc i l e) :
    i ≤ e ∧ ∀ x ∈ l, i ≤ x ∧ x ≤ e := by
  induction h with
  | nil => simp
  | @cons i j e l hs _ ih =>
    have hij := hs.1
    refine ⟨hij.trans ih.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hij, ih.1⟩
    · exact ⟨hij.trans (ih.2 _ hx).1, (ih.2 _ hx).2⟩

private lemma desc_bounds {i e : ℕ} {l : List ℕ} (h : Walk Desc i l e) :
    e ≤ i ∧ ∀ x ∈ l, e ≤ x ∧ x ≤ i := by
  induction h with
  | nil => simp
  | @cons i j e l hs _ ih =>
    have hji := hs.1
    refine ⟨ih.1.trans hji, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ih.1, hji⟩
    · exact ⟨(ih.2 _ hx).1, (ih.2 _ hx).2.trans hji⟩

private lemma asc_strip {i e : ℕ} {l : List ℕ} (h : Walk Asc i l e) (he : i < e) :
    ∃ (k : ℕ) (t : List ℕ), l = List.replicate k i ++ (i + 1) :: t ∧
      Walk Asc (i + 1) t e := by
  induction h with
  | nil => omega
  | @cons i j e l hs ht ih =>
    obtain ⟨hij, hji⟩ := hs
    by_cases hj : j = i
    · subst j
      obtain ⟨k, t, rfl, hw⟩ := ih he
      exact ⟨k + 1, t, rfl, hw⟩
    · have hje : j = i + 1 := by omega
      subst j
      exact ⟨0, l, rfl, ht⟩

private lemma desc_strip {i e : ℕ} {l : List ℕ} (h : Walk Desc i l e) (he : e < i) :
    ∃ (t : List ℕ) (k : ℕ), l = t ++ List.replicate (k + 1) e ∧
      Walk Desc i t (e + 1) := by
  induction h with
  | nil => omega
  | @cons i j e l hs ht ih =>
    obtain ⟨hji, hij⟩ := hs
    have hge := (desc_bounds ht).1
    by_cases hj : j = e
    · subst j
      have hi : i = e + 1 := by omega
      subst i
      have hl : l = List.replicate l.length e :=
        List.eq_replicate_length.mpr (fun x hx =>
          le_antisymm ((desc_bounds ht).2 x hx).2 ((desc_bounds ht).2 x hx).1)
      exact ⟨[], l.length, congrArg (List.cons e) hl, .nil _⟩
    · obtain ⟨t, k, rfl, hw⟩ := ih (by omega)
      exact ⟨j :: t, k, rfl, .cons ⟨hji, hij⟩ hw⟩

private lemma walk_ofFn {R : ℕ → ℕ → Prop} {n : ℕ} (v : Fin (n + 1) → ℕ)
    (h : ∀ i : Fin n, R (v i.castSucc) (v i.succ)) :
    Walk R (v 0) (List.ofFn fun i : Fin n => v i.succ) (v (Fin.last n)) := by
  induction n with
  | zero => simpa using Walk.nil (R := R) (v 0)
  | succ n ih =>
    rw [List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => v i.succ) fun i => by
      simpa only [Fin.succ_castSucc] using h i.succ)

-- The first index counts holds across the two blocks. The second allocates them to the ascent.
private abbrev Split (L : ℕ) := Σ k : Fin L, Fin (k.val + 1)

-- Closed excursions end in their lowest positive state and reserve one transition to return.
-- Open excursions may stop higher and allow one extra visit at their endpoint.
private abbrev Closed (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 1)
  | r + 1 => Split L × Closed L r

private abbrev Open (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 2)
  | r + 1 => (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r)

private instance closedFintype (L r : ℕ) : Fintype (Closed L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 1)); infer_instance
  | succ r ih => change Fintype (Split L × Closed L r); infer_instance

private instance openFintype (L r : ℕ) : Fintype (Open L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 2)); infer_instance
  | succ r ih =>
    change Fintype ((Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r))
    infer_instance

private def wrap {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) : List ℕ :=
  List.replicate (k.2.val + 1) b ++ l ++ List.replicate (k.1.val - k.2.val + 1) b

private def closedWord {L : ℕ} : (r h : ℕ) → Closed L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, c => wrap (h + 1) c.1 (closedWord r (h + 1) c.2)

private def openWord {L : ℕ} : (r h : ℕ) → Open L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, Sum.inl c => wrap (h + 1) c.1 (closedWord r (h + 1) c.2)
  | r + 1, h, Sum.inr c =>
    List.replicate (c.1.val + 1) (h + 1) ++ openWord r (h + 1) c.2

private lemma wrap_count {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) (i : ℕ) :
    (wrap b k l).count i = l.count i + if b = i then k.1.val + 2 else 0 := by
  have hk := k.2.isLt
  simp only [wrap, List.count_append, List.count_replicate, beq_iff_eq]
  split <;> omega

private lemma wrap_length {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) :
    (wrap b k l).length = l.length + k.1.val + 2 := by
  have hk := k.2.isLt
  simp only [wrap, List.length_append, List.length_replicate]
  omega

private lemma wrap_end {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) (i : ℕ) :
    (wrap b k l).getLastD i = b := by
  simp [wrap, List.getLast?_append, List.getLast?_replicate, List.append_assoc]

-- Removing both bottom blocks leaves an excursion that ends one state higher.
private lemma peel_closed {b top B : ℕ} {u v : List ℕ}
    (hu : Walk Asc b u top) (hv : Walk Desc top v b) (ht : b < top)
    (hc : (b :: (u ++ v)).count b ≤ B + 1) :
    ∃ (k : Split B) (p q : List ℕ),
      b :: (u ++ v) = wrap b k ((b + 1) :: (p ++ q)) ∧
      Walk Asc (b + 1) p top ∧ Walk Desc top q (b + 1) := by
  obtain ⟨i, p, rfl, hp⟩ := asc_strip hu ht
  obtain ⟨q, j, rfl, hq⟩ := desc_strip hv ht
  let l := (b + 1) :: (p ++ q)
  have he : b :: ((List.replicate i b ++ (b + 1) :: p) ++
      (q ++ List.replicate (j + 1) b)) =
      List.replicate (i + 1) b ++ l ++ List.replicate (j + 1) b := by
    simp [l, List.replicate_succ, List.append_assoc]
  have hcount : i + j + 2 ≤ B + 1 := by
    rw [he] at hc
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, if_true] at hc
    omega
  let k : Split B := ⟨⟨i + j, by omega⟩, ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i j)⟩⟩
  refine ⟨k, p, q, ?_, hp, hq⟩
  rw [he]
  have hj : k.1.val - k.2.val = j := by dsimp [k]; omega
  rw [wrap, hj]

private lemma equal_height {b : ℕ} {u v : List ℕ}
    (hu : Walk Asc b u b) (hv : Walk Desc b v b) :
    b :: (u ++ v) = List.replicate ((u ++ v).length + 1) b := by
  apply List.eq_replicate_length.mpr
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · rfl
  · rcases List.mem_append.mp hi with hi | hi
    · exact le_antisymm ((asc_bounds hu).2 i hi).2 ((asc_bounds hu).2 i hi).1
    · exact le_antisymm ((desc_bounds hv).2 i hi).2 ((desc_bounds hv).2 i hi).1

private lemma closed_of_walk {L r h : ℕ} {u v : List ℕ}
    (hu : Walk Asc (h + 1) u (h + r + 1)) (hv : Walk Desc (h + r + 1) v (h + 1))
    (hc : ∀ i, h < i → ((h + 1) :: (u ++ v)).count i ≤ L + 1) :
    ∃ c : Closed L r, closedWord r h c = (h + 1) :: (u ++ v) := by
  induction r generalizing h u v with
  | zero =>
    simp only [Nat.add_zero] at hu hv
    have he := equal_height hu hv
    have hk := hc (h + 1) (by omega)
    rw [he] at hk
    simp only [List.count_replicate_self] at hk
    exact ⟨⟨(u ++ v).length, by omega⟩, he.symm⟩
  | succ r ih =>
    obtain ⟨k, p, q, he, hp, hq⟩ := peel_closed hu hv (by omega) (hc (h + 1) (by omega))
    have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
    rw [ht] at hp hq
    obtain ⟨c, hc'⟩ := ih hp hq (by
      intro i hi
      have hb := hc i (by omega)
      rw [he, wrap_count] at hb
      omega)
    refine ⟨(k, c), ?_⟩
    change wrap (h + 1) k (closedWord r (h + 1) c) = _
    rw [hc', he]

private lemma open_of_walk {L r h e : ℕ} {u v : List ℕ}
    (hu : Walk Asc (h + 1) u (h + r + 1)) (hv : Walk Desc (h + r + 1) v e)
    (he : h < e)
    (hc : ∀ i, h < i → ((h + 1) :: (u ++ v)).count i ≤ L + 1 + (if i = e then 1 else 0)) :
    ∃ c : Open L r, openWord r h c = (h + 1) :: (u ++ v) := by
  induction r generalizing h e u v with
  | zero =>
    simp only [Nat.add_zero] at hu hv
    have h' : e = h + 1 := by have := (desc_bounds hv).1; omega
    subst e
    have hw := equal_height hu hv
    have hk := hc (h + 1) (by omega)
    rw [hw] at hk
    simp only [List.count_replicate_self, if_true] at hk
    exact ⟨⟨(u ++ v).length, by omega⟩, hw.symm⟩
  | succ r ih =>
    by_cases hie : e = h + 1
    · subst e
      have hc₁ := hc (h + 1) (by omega)
      simp only [if_true] at hc₁
      obtain ⟨k, p, q, hw, hp, hq⟩ := peel_closed hu hv (by omega) hc₁
      have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
      rw [ht] at hp hq
      obtain ⟨c, hword⟩ := closed_of_walk hp hq (L := L) (by
        intro i hi
        have hb := hc i (by omega)
        rw [hw, wrap_count, if_neg (by omega : h + 1 ≠ i),
          if_neg (by omega : i ≠ h + 1), add_zero, add_zero] at hb
        exact hb)
      refine ⟨Sum.inl (k, c), ?_⟩
      change wrap (h + 1) k (closedWord r (h + 1) c) = _
      rw [hword, hw]
    · obtain ⟨k, p, rfl, hp⟩ := asc_strip hu (by omega)
      have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
      rw [ht] at hp hv
      let l := (h + 1 + 1) :: (p ++ v)
      have hw : (h + 1) :: ((List.replicate k (h + 1) ++ (h + 1 + 1) :: p) ++ v) =
          List.replicate (k + 1) (h + 1) ++ l := by
        simp [l, List.replicate_succ, List.append_assoc]
      have hk : k < L + 1 := by
        have hb := hc (h + 1) (by omega)
        rw [hw, List.count_append, List.count_replicate_self, if_neg (Ne.symm hie)] at hb
        omega
      obtain ⟨c, hword⟩ := ih hp hv (by omega) (by
        intro i hi
        have hb := hc i (by omega)
        rw [hw, List.count_append] at hb
        change l.count i ≤ _
        omega)
      refine ⟨Sum.inr (⟨k, hk⟩, c), ?_⟩
      change List.replicate (k + 1) (h + 1) ++ openWord r (h + 1) c = _
      rw [hword, hw]

private lemma closed_mem {L r h : ℕ} (c : Closed L r) {i : ℕ}
    (hi : i ∈ closedWord r h c) : h < i ∧ i ≤ h + r + 1 := by
  induction r generalizing h with
  | zero =>
    have he := (List.mem_replicate.mp hi).2
    omega
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWord, wrap, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · have he := (List.mem_replicate.mp hi).2
      omega
    · have hh := ih c.2 hi
      omega
    · have he := (List.mem_replicate.mp hi).2
      omega

private lemma open_mem {L r h : ℕ} (c : Open L r) {i : ℕ}
    (hi : i ∈ openWord r h c) : h < i ∧ i ≤ h + r + 1 := by
  induction r generalizing h with
  | zero =>
    have he := (List.mem_replicate.mp hi).2
    omega
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWord, wrap, List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · have he := (List.mem_replicate.mp hi).2
        omega
      · have hh := closed_mem c.2 hi
        omega
      · have he := (List.mem_replicate.mp hi).2
        omega
    | inr c =>
      rw [openWord, List.mem_append] at hi
      rcases hi with hi | hi
      · have he := (List.mem_replicate.mp hi).2
        omega
      · have hh := ih c.2 hi
        omega

private lemma closed_length {L r h : ℕ} (c : Closed L r) :
    (closedWord r h c).length ≤ (r + 1) * (L + 1) := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 1)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 1)).isLt
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWord, wrap_length]
    rw [Nat.add_mul, one_mul]
    have := c.1.1.isLt
    have := ih (h := h + 1) c.2
    omega

private lemma open_length {L r h : ℕ} (c : Open L r) :
    (openWord r h c).length ≤ (r + 1) * (L + 1) + 1 := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 2)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 2)).isLt
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWord, wrap_length]
      rw [Nat.add_mul, one_mul]
      have := c.1.1.isLt
      have := closed_length (h := h + 1) c.2
      omega
    | inr c =>
      simp only [openWord, List.length_append, List.length_replicate]
      rw [Nat.add_mul, one_mul]
      have := c.1.isLt
      have := ih (h := h + 1) c.2
      omega

private lemma closed_ne_nil {L r h : ℕ} (c : Closed L r) : closedWord r h c ≠ [] := by
  cases r <;> simp [closedWord, wrap, List.replicate_succ]

private lemma open_ne_nil {L r h : ℕ} (c : Open L r) : openWord r h c ≠ [] := by
  cases r with
  | zero => simp [openWord, List.replicate_succ]
  | succ r =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c <;> simp [openWord, wrap, List.replicate_succ]

private lemma getLastD_mem {l : List ℕ} (h : l ≠ []) (i : ℕ) : l.getLastD i ∈ l := by
  simp [List.getLast?_eq_some_getLast h]

private lemma last_append {l t : List ℕ} (ht : t ≠ []) (i : ℕ) :
    (l ++ t).getLastD i = t.getLastD i := by
  simp [List.getLast?_append, List.getLast?_eq_some_getLast ht]

private lemma leading_replicate (b u v : ℕ) {l : List ℕ}
    (hne : l ≠ []) (hl : b ∉ l) :
    (List.replicate u b ++ l ++ List.replicate v b).takeWhile (· == b) = List.replicate u b := by
  have ht : l.takeWhile (· == b) = [] :=
    List.takeWhile_eq_nil_iff.mpr (fun _ he => hl (beq_iff_eq.mp he ▸ List.getElem_mem _))
  rw [List.append_assoc, List.takeWhile_append, List.takeWhile_replicate, if_pos (by simp)]
  have hz : 0 ≠ l.length := fun he => hne (List.length_eq_zero_iff.mp he.symm)
  simp only [List.takeWhile_append, ht, List.length_nil, if_neg hz, List.append_nil]

private lemma padding_inj {b u u' v v' : ℕ} {l l' : List ℕ}
    (hn : l ≠ []) (hn' : l' ≠ []) (hl : b ∉ l) (hl' : b ∉ l')
    (he : List.replicate u b ++ l ++ List.replicate v b =
        List.replicate u' b ++ l' ++ List.replicate v' b) :
    u = u' ∧ v = v' ∧ l = l' := by
  have hp := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) he
  simp only [leading_replicate b _ _ hn hl, leading_replicate b _ _ hn' hl',
    List.length_replicate] at hp
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_replicate, ← List.append_assoc] at hr
  have hnr : l.reverse ≠ [] := by simpa using hn
  have hnr' : l'.reverse ≠ [] := by simpa using hn'
  have hlr : b ∉ l.reverse := by simpa using hl
  have hlr' : b ∉ l'.reverse := by simpa using hl'
  have hq := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) hr
  simp only [leading_replicate b _ _ hnr hlr, leading_replicate b _ _ hnr' hlr',
    List.length_replicate] at hq
  subst u'
  subst v'
  exact ⟨rfl, rfl, List.append_cancel_left (List.append_cancel_right he)⟩

private lemma wrap_inj {L b : ℕ} {u v : Split L} {l t : List ℕ}
    (hl : l ≠ []) (ht : t ≠ []) (hbl : b ∉ l) (hbt : b ∉ t)
    (he : wrap b u l = wrap b v t) : u = v ∧ l = t := by
  obtain ⟨h₁, h₂, h₃⟩ := padding_inj hl ht hbl hbt he
  have hu := u.2.isLt
  have hv := v.2.isLt
  obtain ⟨u, j⟩ := u
  obtain ⟨v, k⟩ := v
  dsimp at h₁ h₂ hu hv
  have h : u = v := Fin.ext (by omega)
  subst v
  exact ⟨congrArg (Sigma.mk u) (Fin.ext (by omega) : j = k), h₃⟩

private lemma closed_inj {L r h : ℕ} : Function.Injective (closedWord (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have hlen := congrArg List.length hc
    simp only [closedWord, List.length_replicate] at hlen
    omega
  | succ r ih =>
    intro c c' hc
    change Split L × Closed L r at c c'
    obtain ⟨hk, hw⟩ := wrap_inj (closed_ne_nil c.2) (closed_ne_nil c'.2)
      (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (closed_mem c'.2 hi).1) hc
    exact Prod.ext hk (ih hw)

private lemma open_inj {L r h : ℕ} : Function.Injective (openWord (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have hlen := congrArg List.length hc
    simp only [openWord, List.length_replicate] at hlen
    omega
  | succ r ih =>
    intro c c' hc
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c c'
    have h₁ (x : Split (L + 1) × Closed L r) :
        (openWord (r + 1) h (Sum.inl x)).getLastD 0 = h + 1 := wrap_end _ _ _ _
    have h₂ (x : Fin (L + 1) × Open L r) :
        h + 1 < (openWord (r + 1) h (Sum.inr x)).getLastD 0 := by
      rw [openWord, last_append (open_ne_nil x.2)]
      exact (open_mem x.2 (getLastD_mem (open_ne_nil x.2) 0)).1
    cases c with
    | inl c =>
      cases c' with
      | inl c' =>
        obtain ⟨hk, hw⟩ := wrap_inj (closed_ne_nil c.2) (closed_ne_nil c'.2)
          (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (closed_mem c'.2 hi).1) hc
        exact congrArg Sum.inl (Prod.ext hk (closed_inj hw))
      | inr c' =>
        have ht := (h₁ c).symm.trans (congrArg (fun l : List ℕ => l.getLastD 0) hc)
        exact False.elim (Nat.lt_irrefl _ (ht.symm ▸ h₂ c'))
    | inr c =>
      cases c' with
      | inl c' =>
        have ht := (congrArg (fun l : List ℕ => l.getLastD 0) hc).trans (h₁ c')
        exact False.elim (Nat.lt_irrefl _ (ht ▸ h₂ c))
      | inr c' =>
        have hw : (List.replicate (c.1.val + 1) (h + 1) ++ openWord r (h + 1) c.2) ++ [] =
            (List.replicate (c'.1.val + 1) (h + 1) ++ openWord r (h + 1) c'.2) ++ [] := by
          simpa only [List.append_nil, openWord] using hc
        obtain ⟨hk, _, hl⟩ := padding_inj (v := 0) (v' := 0) (open_ne_nil c.2) (open_ne_nil c'.2)
          (fun hi => Nat.lt_irrefl _ (open_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (open_mem c'.2 hi).1) hw
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (ih hl))

private def pathWord {d n : ℕ} (w : WindowPath (d + 1) n) : List ℕ :=
  List.ofFn (fun i => (w i).val)

private def padded {L r : ℕ} (n : ℕ) (c : Open L r) : List ℕ :=
  List.replicate (n + 1 - (openWord r 0 c).length) 0 ++ openWord r 0 c

private lemma padded_length {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    (padded n c).length = n + 1 := by
  have := open_length (h := 0) c
  simp only [padded, List.length_append, List.length_replicate]
  omega

private def openPath {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    WindowPath (r + 2) n := fun i =>
  have hi : i.val < (padded n c).length := by simpa only [padded_length hn c] using i.isLt
  ⟨(padded n c)[i.val], by
    have hm := List.getElem_mem (l := padded n c) hi
    rcases List.mem_append.mp hm with hm | hm
    · have he := (List.mem_replicate.mp hm).2
      omega
    · have he := (open_mem c hm).2
      omega⟩

private lemma openPath_word {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    pathWord (openPath hn c) = padded n c := by
  apply List.ext_getElem
  · simp [pathWord, padded_length hn c]
  · intro i _ _
    simp only [pathWord, List.getElem_ofFn]
    rfl

private lemma pathWord_inj {d n : ℕ} : Function.Injective (pathWord (d := d) (n := n)) := by
  intro u v he
  funext i
  apply Fin.ext
  have h := List.getElem_of_eq he (i := i.val) (by simpa [pathWord] using i.isLt)
  simpa only [pathWord, List.getElem_ofFn] using h

private lemma openPath_inj {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) :
    Function.Injective (openPath hn) := by
  intro c c' h
  have he := congrArg pathWord h
  simp only [openPath_word, padded] at he
  have he' : (List.replicate (n + 1 - (openWord r 0 c).length) 0 ++ openWord r 0 c) ++ [] =
      (List.replicate (n + 1 - (openWord r 0 c').length) 0 ++ openWord r 0 c') ++ [] := by
    simpa only [List.append_nil] using he
  obtain ⟨_, _, hword⟩ := padding_inj (v := 0) (v' := 0) (open_ne_nil c) (open_ne_nil c')
    (fun hi => Nat.lt_irrefl _ (open_mem c hi).1) (fun hi => Nat.lt_irrefl _ (open_mem c' hi).1) he'
  exact open_inj hword

private lemma count_ofFn_nat {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    (List.ofFn f).count j = ∑ i, if f i = j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [beq_iff_eq, add_comm]

private lemma word_right {d n : ℕ} (w : WindowPath (d + 1) n)
    (h₀ : w 0 = 0) (i : Fin (d + 1)) (hi : 0 < i.val) :
    (pathWord w).count i.val = rightCounts w i := by
  rw [pathWord, List.ofFn_succ, List.count_cons, h₀, count_ofFn_nat, rightCounts,
    occupation_eq_sum]
  have hne : 0 ≠ i.val := by omega
  simp only [beq_iff_eq, Fin.val_zero, if_neg hne, add_zero, Fin.ext_iff]

private lemma word_left {d n : ℕ} (w : WindowPath (d + 1) n) (i : Fin (d + 1)) :
    (pathWord w).count i.val = leftCounts w i + if (w (Fin.last n)).val = i.val then 1 else 0 := by
  rw [pathWord, List.ofFn_succ', List.concat_eq_append, List.count_append, List.count_cons,
    count_ofFn_nat, leftCounts, occupation_eq_sum]
  simp only [List.count_nil, beq_iff_eq, zero_add, Fin.ext_iff]

private lemma path_last {d n : ℕ} (w : WindowPath (d + 1) n) :
    (pathWord w).getLastD 0 = (w (Fin.last n)).val := by
  rw [pathWord, List.ofFn_succ', List.concat_eq_append, List.getLastD_concat]

private lemma cutoff {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (hk : countTest r a L k ≠ 0) (i : Fin (r + 1)) : k i.succ ≤ L + 1 := by
  by_contra hb
  exact hk (if_pos (Or.inr ⟨i, by omega⟩))

private lemma support_count {r L n : ℕ} {a : ℝ} (w : WindowPath (r + 2) n)
    (h₀ : w 0 = 0) (hd : testDiff r a L w ≠ 0) (i : Fin (r + 1)) :
    (pathWord w).count i.succ.val ≤ L + 1 +
      (if i.succ.val = (w (Fin.last n)).val then 1 else 0) := by
  by_cases hl : countTest r a L (leftCounts w) = 0
  · have hr : countTest r a L (rightCounts w) ≠ 0 := by
      intro he
      exact hd (by simp [testDiff, hl, he])
    rw [word_right w h₀ _ (by simp)]
    have hb := cutoff hr i
    omega
  · rw [word_left]
    have hb := cutoff hl i
    by_cases h : (w (Fin.last n)).val = i.succ.val
    · simp [h, Nat.add_le_add_right hb]
    · simpa only [if_neg h, if_neg (Ne.symm h), add_zero] using hb

-- The peak splits the path into two walks. Strip the initial block of zeros.
private lemma mountain_word {r n : ℕ} (w : WindowPath (r + 2) n) (hw : admissible w)
    (hg : degree w = r + 1) (h₀ : w 0 = 0)
    (j : Fin (n + 1)) (hj : w j = Fin.last (r + 1)) :
    ∃ (z : ℕ) (u v : List ℕ),
      pathWord w = List.replicate (z + 1) 0 ++ (1 :: (u ++ v)) ∧
      Walk Asc 1 u (r + 1) ∧ Walk Desc (r + 1) v (w (Fin.last n)).val := by
  obtain ⟨hup, hdown⟩ := leading_mountain w hw hg hj
  let f (i : Fin (j.val + 1)) := (w ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩).val
  let g (i : Fin (n - j.val + 1)) :=
    (w ⟨j.val + i.val, by have := i.isLt; have := j.isLt; omega⟩).val
  let u := List.ofFn (fun i : Fin j.val => f i.succ)
  let v := List.ofFn (fun i : Fin (n - j.val) => g i.succ)
  have he₀ : f 0 = 0 := congrArg Fin.val h₀
  have hef : f (Fin.last j.val) = r + 1 := congrArg Fin.val hj
  have heg : g 0 = r + 1 := by simpa [g] using congrArg Fin.val hj
  have heₙ : g (Fin.last (n - j.val)) = (w (Fin.last n)).val := by
    dsimp [g]
    congr 2
    exact Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
  have hua : Walk Asc 0 u (r + 1) := by
    rw [← he₀, ← hef]
    apply walk_ofFn
    intro i
    let k : Fin n := ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩
    exact ⟨hup (show k.castSucc ≤ j by change i.val ≤ j.val; omega)
      (show k.succ ≤ j by change i.val + 1 ≤ j.val; omega)
      (show k.castSucc ≤ k.succ by change k.val ≤ k.val + 1; omega), (hw k).1⟩
  have hva : Walk Desc (r + 1) v (w (Fin.last n)).val := by
    rw [← heg, ← heₙ]
    apply walk_ofFn
    intro i
    let k : Fin n := ⟨j.val + i.val, by have := i.isLt; have := j.isLt; omega⟩
    exact ⟨hdown (show j ≤ k.castSucc by change j.val ≤ j.val + i.val; omega)
      (show j ≤ k.succ by change j.val ≤ j.val + i.val + 1; omega)
      (show k.castSucc ≤ k.succ by change k.val ≤ k.val + 1; omega), (hw k).2⟩
  have hword : pathWord w = 0 :: (u ++ v) := by
    rw [pathWord, List.ofFn_succ, h₀]
    congr 1
    apply List.ext_getElem
    · simp [u, v]
      have := j.isLt
      omega
    · intro i hi _
      rw [List.getElem_ofFn]
      by_cases h : i < u.length
      · rw [List.getElem_append_left h]
        simp only [u, f, List.getElem_ofFn]
        rfl
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        simp only [v, g, List.getElem_ofFn, u, List.length_ofFn]
        congr 2
        apply Fin.ext
        have hle : j.val ≤ i := by simpa [u] using Nat.le_of_not_gt h
        simp only [Fin.val_succ]
        omega
  obtain ⟨z, p, hh, hp⟩ := asc_strip hua (by omega)
  refine ⟨z, p, v, ?_, hp, hva⟩
  rw [hword, hh]
  simp [List.replicate_succ, List.append_assoc]

private lemma rooted_support {L r n : ℕ} {a : ℝ} (hn : (r + 1) * (L + 1) < n)
    (w : WindowPath (r + 2) n) (hr : rootedTerm r a L w ≠ 0) :
    ∃ c : Open L r, openPath hn c = w := by
  have hend : w 0 = 0 ∧ w (Fin.last n) ≠ 0 := by
    by_contra h
    exact hr (if_neg h)
  have hc : coefficient r a L w ≠ 0 := by simpa [rootedTerm, hend] using hr
  have hg : degree w = r + 1 := by
    by_contra h
    exact hc (if_neg h)
  have hw : admissible w := by
    by_contra h
    exact hc (by simp [coefficient, hg, residual_prod_eq_zero w h])
  have hd : testDiff r a L w ≠ 0 := by
    intro h
    exact hc (by simp [coefficient, h])
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w hd
  obtain ⟨z, u, v, hword, hu, hv⟩ := mountain_word w hw hg hend.1 j hj
  have he : 0 < (w (Fin.last n)).val := by
    by_contra h
    exact hend.2 (Fin.ext (by change (w (Fin.last n)).val = 0; omega))
  have hu' : Walk Asc (0 + 1) u (0 + r + 1) := by simpa only [zero_add] using hu
  have hv' : Walk Desc (0 + r + 1) v (w (Fin.last n)).val := by simpa only [zero_add] using hv
  obtain ⟨c, hshape⟩ := open_of_walk (L := L) hu' hv' he (by
    intro i hi
    by_cases hib : i < r + 2
    · let k : Fin (r + 1) := ⟨i - 1, by omega⟩
      have hk : k.succ.val = i := by dsimp [k]; omega
      have hb := support_count w hend.1 hd k
      rw [hk, hword, List.count_append] at hb
      exact (Nat.le_add_left _ _).trans hb
    · have hnot : i ∉ 1 :: (u ++ v) := by
        intro hm
        have hp : i ∈ pathWord w := hword ▸ List.mem_append_right _ hm
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp hp
        have := (w k).isLt
        omega
      simp [List.count_eq_zero.mpr hnot])
  refine ⟨c, pathWord_inj ?_⟩
  rw [openPath_word, padded, hshape, hword]
  have hlen := congrArg List.length hword
  simp only [pathWord, List.length_ofFn, List.length_append, List.length_replicate] at hlen
  rw [show n + 1 - (1 :: (u ++ v)).length = z + 1 by omega]

-- Every nonzero summand has a unique word. Its length determines the zero padding.
private lemma sum_openPath {L r n : ℕ} {a : ℝ} (hn : (r + 1) * (L + 1) < n)
    (p : WindowPath (r + 2) n → Prop) [DecidablePred p] :
    (∑ w, if p w then rootedTerm r a L w else 0) =
      ∑ c, if p (openPath hn c) then rootedTerm r a L (openPath hn c) else 0 := by
  classical
  let S := (Finset.univ : Finset (Open L r)).image (openPath hn)
  calc
    _ = ∑ w ∈ S, if p w then rootedTerm r a L w else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro w _ hw
      by_cases h : rootedTerm r a L w = 0
      · simp [h]
      · obtain ⟨c, hc⟩ := rooted_support hn w h
        exact (hw (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)).elim
    _ = _ := Finset.sum_image (openPath_inj hn).injOn

private def edgeRun {M : Type} [Monoid M] (f : ℕ → ℕ → M) : ℕ → List ℕ → M
  | _, [] => 1
  | i, j :: l => f i j * edgeRun f j l

private lemma edgeRun_append_at {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (i j : ℕ) (l t : List ℕ) :
    edgeRun f i (l ++ j :: t) = edgeRun f i (l ++ [j]) * edgeRun f j t := by
  induction l generalizing i with
  | nil => simp [edgeRun]
  | cons k l ih => simp [edgeRun, ih, mul_assoc]

private lemma edgeRun_repeat {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (j : ℕ) (k : ℕ) (l : List ℕ) :
    edgeRun f j (List.replicate k j ++ l) = f j j ^ k * edgeRun f j l := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, edgeRun, ih, pow_succ', mul_assoc]

private lemma edgeRun_ofFn {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    {n : ℕ} (v : Fin (n + 1) → ℕ) :
    edgeRun f (v 0) (List.ofFn fun i : Fin n => v i.succ) =
      ∏ i : Fin n, f (v i.castSucc) (v i.succ) := by
  induction n with
  | zero => simp [edgeRun]
  | succ n ih =>
    rw [List.ofFn_succ, edgeRun, Fin.prod_univ_succ]
    rw [ih (fun i => v i.succ)]
    simp only [Fin.succ_castSucc]
    rfl

private lemma run_wrap {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U S : M)
    {h L : ℕ} (hu : f h (h + 1) = U) (hs : f (h + 1) (h + 1) = S)
    (k : Split L) (l t : List ℕ) :
    edgeRun f h (wrap (h + 1) k l ++ t) =
      (U * S ^ k.1.val) * edgeRun f (h + 1) (l ++ [h + 1]) * edgeRun f (h + 1) t := by
  simp only [wrap, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [edgeRun, edgeRun_repeat, edgeRun_append_at, edgeRun_repeat, hu, hs]
  have hk : k.2.val + (k.1.val - k.2.val) = k.1.val := by have := k.2.isLt; omega
  have hh : S ^ k.2.val * S ^ (k.1.val - k.2.val) = S ^ k.1.val := by rw [← pow_add, hk]
  rw [← hh]
  ac_rfl

private def closedWeight {M : Type} [CommMonoid M] {L : ℕ} (U D S : M) :
    (r : ℕ) → Closed L r → M
  | 0, k => U * D * S ^ k.val
  | r + 1, c => U * D * S ^ c.1.1.val * closedWeight U D S r c.2

private def openWeight {M : Type} [CommMonoid M] {L : ℕ} (U D S : M) :
    (r : ℕ) → Open L r → M
  | 0, k => U * S ^ k.val
  | r + 1, Sum.inl c => U * S ^ c.1.1.val * closedWeight U D S r c.2
  | r + 1, Sum.inr c => U * S ^ c.1.val * openWeight U D S r c.2

private lemma run_closed {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Closed L r) :
    edgeRun f h (closedWord r h c ++ [h]) = closedWeight U D S r c := by
  induction r generalizing h with
  | zero =>
    simp [closedWord, closedWeight, List.replicate_succ, edgeRun, edgeRun_repeat,
      hu, hd, hs, mul_comm, mul_assoc]
  | succ r ih =>
    change Split L × Closed L r at c
    change edgeRun f h (wrap (h + 1) c.1 (closedWord r (h + 1) c.2) ++ [h]) = _
    rw [run_wrap f U S (hu h) (hs h), ih]
    simp only [closedWeight, edgeRun, hd, mul_one]
    ac_rfl

private lemma run_open {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Open L r) :
    edgeRun f h (openWord r h c) = openWeight U D S r c := by
  induction r generalizing h with
  | zero =>
    simp only [openWord, openWeight, List.replicate_succ, edgeRun, hu]
    rw [← List.append_nil (List.replicate _ _), edgeRun_repeat, hs, edgeRun, mul_one]
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      rw [openWord, ← List.append_nil (wrap _ _ _), run_wrap f U S (hu h) (hs h),
        run_closed f U D S hu hd hs]
      simp [edgeRun, openWeight]
    | inr c =>
      simp only [openWord, openWeight, List.replicate_succ, List.cons_append, edgeRun, hu]
      rw [edgeRun_repeat, hs, ih]
      rw [mul_assoc]

private def residualNat (a : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 ∨ i = j + 1 then a else if i = j then 1 - (if 0 < i then a else 0) else 0

private lemma residual_nat {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    residual a 0 i j = residualNat a i.val j.val := by
  simp only [residual, residualNat, Fin.ext_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, ite_self, sub_zero]

private lemma openPath_run {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r)
    {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M) (h₀ : f 0 0 = 1)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) :
    (∏ i : Fin n, f (openPath hn c i.castSucc).val (openPath hn c i.succ).val) =
      openWeight U D S r c := by
  have hp : 0 < n + 1 - (openWord r 0 c).length := by
    have := open_length (h := 0) c
    omega
  have he := openPath_word hn c
  rw [pathWord, List.ofFn_succ, padded, show n + 1 - (openWord r 0 c).length =
    (n - (openWord r 0 c).length) + 1 by omega, List.replicate_succ, List.cons_append] at he
  obtain ⟨hl, ht⟩ := List.cons.inj he
  rw [← edgeRun_ofFn f (fun i => (openPath hn c i).val), hl, ht, edgeRun_repeat, h₀,
    one_pow, one_mul, run_open f U D S hu hd hs]

private lemma openPath_start {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    openPath hn c 0 = 0 := by
  have he := openPath_word hn c
  have hp : n + 1 - (openWord r 0 c).length = (n - (openWord r 0 c).length) + 1 := by
    have := open_length (h := 0) c
    omega
  rw [pathWord, List.ofFn_succ, padded, hp, List.replicate_succ, List.cons_append] at he
  exact Fin.ext (List.cons.inj he).1

private lemma openPath_end {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    (openPath hn c (Fin.last n)).val = (openWord r 0 c).getLastD 0 := by
  rw [← path_last, openPath_word, padded, last_append (open_ne_nil c)]

private lemma closed_rises {L r : ℕ} (c : Closed L r) :
    closedWeight (Multiplicative.ofAdd (1 : ℕ)) 1 1 r c = Multiplicative.ofAdd (r + 1) := by
  induction r with
  | zero => simp [closedWeight]
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWeight, mul_one, one_pow, ih]
    change Multiplicative.ofAdd (1 + (r + 1)) = _
    rw [Nat.add_comm 1]

private lemma open_rises {L r : ℕ} (c : Open L r) :
    openWeight (Multiplicative.ofAdd (1 : ℕ)) 1 1 r c = Multiplicative.ofAdd (r + 1) := by
  induction r with
  | zero => simp [openWeight]
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c <;> simp only [openWeight, one_pow, mul_one, closed_rises, ih] <;>
      change Multiplicative.ofAdd (1 + (r + 1)) = _ <;> rw [Nat.add_comm 1]

private lemma openPath_degree {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    degree (openPath hn c) = r + 1 := by
  let f (i j : ℕ) : Multiplicative ℕ := Multiplicative.ofAdd (if i < j then 1 else 0)
  have he := (openPath_run hn c f (Multiplicative.ofAdd 1) 1 1 rfl
    (by intro i; simp [f]) (by intro i; simp [f])
    (by intro i; simp [f])).trans (open_rises c)
  have hs (s : Finset (Fin n)) :
      (∏ i ∈ s, f (openPath hn c i.castSucc).val (openPath hn c i.succ).val) =
        Multiplicative.ofAdd (∑ i ∈ s, rise (openPath hn c i.castSucc) (openPath hn c i.succ)) := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]; rfl
  rw [hs] at he
  rw [degree, openPath_start, Fin.val_zero, zero_add]
  exact congrArg Multiplicative.toAdd he

private lemma openPath_residual {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    (∏ i : Fin n, residual a 0 (openPath hn c i.castSucc) (openPath hn c i.succ)) =
      openWeight a a (1 - a) r c := by
  simp_rw [residual_nat]
  apply openPath_run
  · simp [residualNat]
  · intro i
    simp [residualNat]
  · intro i
    simp [residualNat, show i ≠ i + 1 + 1 by omega]
  · intro i
    simp [residualNat]

private noncomputable def profileTest (r : ℕ) (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) : ℝ :=
  countTest r a L (fun i => C (h + i.val))

private lemma countTest_congr {r L : ℕ} {a : ℝ} {k k' : Counts (r + 2)}
    (he : ∀ i : Fin (r + 1), k i.succ = k' i.succ) :
    countTest r a L k = countTest r a L k' := by
  have ht := he (Fin.last r)
  rw [Fin.succ_last] at ht
  have hp (i : Fin r) : k i.succ.castSucc = k' i.succ.castSucc := by
    simpa only [Fin.succ_castSucc] using he i.castSucc
  simp only [countTest, ht, he, hp]

private lemma profile_congr {r L h : ℕ} {a : ℝ} {C C' : ℕ → ℕ}
    (he : ∀ i, h < i → C i = C' i) : profileTest r a L h C = profileTest r a L h C' := by
  apply countTest_congr
  intro i
  exact he _ (by simp)

private noncomputable def shallowPower (x : ℝ) (L k : ℕ) : ℝ :=
  if L + 1 < k then 0 else x ^ k

private lemma profile_base (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) :
    profileTest 0 a L h C = clippedPower (deepest a) L (C (h + 1)) := by
  rw [profileTest, countTest_two]
  rfl

-- At a shallow state the cutoff and weight factor from the higher-state test.
private lemma profile_step (r : ℕ) (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) :
    profileTest (r + 1) a L h C =
      shallowPower (shallow a (upperBound r)) L (C (h + 1)) * profileTest r a L (h + 1) C := by
  have hidx (i : Fin r) : r - (i.val + 1) = r - 1 - i.val := by omega
  have hsum (i : ℕ) : h + (i + 1 + 1) = h + 1 + (i + 1) := by omega
  simp only [profileTest, countTest, Fin.exists_fin_succ (n := r + 1),
    Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, zero_add,
    Nat.add_sub_cancel, Nat.sub_zero, hsum, hidx, shallowPower]
  by_cases hb : L + 1 < C (h + 1)
  · simp [hb]
  by_cases hhi : C (h + 1 + (r + 1)) = 0 ∨
      ∃ i : Fin (r + 1), L + 1 < C (h + 1 + (i.val + 1))
  · simp only [hb, if_false, false_or, if_pos hhi, mul_zero] at *
  · simp only [hb, if_false, false_or, if_neg hhi]
    ring

private noncomputable def closedTest {L : ℕ} (a : ℝ) : (r : ℕ) → Closed L r → ℝ
  | 0, k => deepest a ^ (k.val + 1)
  | r + 1, c => shallow a (upperBound r) ^ (c.1.1.val + 2) * closedTest a r c.2

private lemma closed_profile {L r h : ℕ} (a : ℝ) (c : Closed L r) :
    profileTest r a L h (closedWord r h c).count = closedTest a r c := by
  induction r generalizing h with
  | zero =>
    have hk := (c : Fin (L + 1)).isLt
    have hcut : ¬ L + 1 < (c : Fin (L + 1)).val + 1 := by omega
    rw [profile_base]
    simp [closedWord, closedTest, clippedPower, hcut]
  | succ r ih =>
    change Split L × Closed L r at c
    let l := closedWord r (h + 1) c.2
    have hne : l.count (h + 1) = 0 := List.count_eq_zero.mpr
      (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1)
    have hk := c.1.1.isLt
    have hcut : ¬ L + 1 < c.1.1.val + 2 := by omega
    change profileTest (r + 1) a L h (wrap (h + 1) c.1 l).count = _
    rw [profile_step, wrap_count, if_pos rfl]
    have he : profileTest r a L (h + 1) (wrap (h + 1) c.1 l).count =
        profileTest r a L (h + 1) l.count := by
      apply profile_congr
      intro i hi
      rw [wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero]
    rw [he, ih]
    simp [closedTest, shallowPower, l, hne, hcut]

private def countBefore (l : List ℕ) (i : ℕ) : ℕ :=
  l.count i - if i = l.getLastD 0 then 1 else 0

private noncomputable def wordDiff (r : ℕ) (a : ℝ) (L h : ℕ) (l : List ℕ) : ℝ :=
  profileTest r a L h (countBefore l) - profileTest r a L h l.count

private lemma openPath_diff {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    testDiff r a L (openPath hn c) = wordDiff r a L 0 (openWord r 0 c) := by
  unfold testDiff wordDiff profileTest
  congr 1
  · apply countTest_congr
    intro i
    have hw := word_left (openPath hn c) i.succ
    simp only [openPath_word, padded, List.count_append, List.count_replicate, beq_iff_eq,
      if_neg (by simp : 0 ≠ i.succ.val), zero_add, openPath_end] at hw
    simp only [zero_add, countBefore]
    by_cases h : i.succ.val = (openWord r 0 c).getLastD 0
    · simp only [if_pos h] at ⊢
      simp only [if_pos h.symm] at hw
      omega
    · simp only [if_neg h, Nat.sub_zero] at ⊢
      simp only [if_neg (Ne.symm h), add_zero] at hw
      exact hw.symm
  · apply countTest_congr
    intro i
    have hw := word_right _ (openPath_start hn c) i.succ (by simp)
    simp only [openPath_word, padded, List.count_append, List.count_replicate, beq_iff_eq,
      if_neg (by simp : 0 ≠ i.succ.val), zero_add] at hw
    simpa only [zero_add] using hw.symm

private lemma wordDiff_base {L h : ℕ} (a : ℝ) (k : Open L 0) :
    wordDiff 0 a L h (openWord 0 h k) =
      clippedPower (deepest a) L k.val - clippedPower (deepest a) L (k.val + 1) := by
  simp [wordDiff, profile_base, openWord, countBefore, List.getLast?_replicate]

private lemma wordDiff_wrap {L r h : ℕ} (a : ℝ) (k : Split (L + 1)) (c : Closed L r) :
    wordDiff (r + 1) a L h (wrap (h + 1) k (closedWord r (h + 1) c)) =
      (shallowPower (shallow a (upperBound r)) L (k.1.val + 1) -
        shallowPower (shallow a (upperBound r)) L (k.1.val + 2)) * closedTest a r c := by
  let l := closedWord r (h + 1) c
  have hn : l.count (h + 1) = 0 :=
    List.count_eq_zero.mpr (fun hi => Nat.lt_irrefl _ (closed_mem c hi).1)
  have hc : (wrap (h + 1) k l).count (h + 1) = k.1.val + 2 := by
    rw [wrap_count, if_pos rfl, hn, zero_add]
  have hb : countBefore (wrap (h + 1) k l) (h + 1) = k.1.val + 1 := by
    rw [countBefore, wrap_end, hc, if_pos rfl]
    omega
  have hr : profileTest r a L (h + 1) (wrap (h + 1) k l).count =
      profileTest r a L (h + 1) l.count := by
    apply profile_congr
    intro i hi
    rw [wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero]
  have hl : profileTest r a L (h + 1) (countBefore (wrap (h + 1) k l)) =
      profileTest r a L (h + 1) l.count := by
    apply profile_congr
    intro i hi
    rw [countBefore, wrap_end, wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero,
      if_neg (by omega : i ≠ h + 1), Nat.sub_zero]
  change wordDiff (r + 1) a L h (wrap (h + 1) k l) = _
  rw [wordDiff, profile_step, profile_step, hb, hc, hl, hr, closed_profile]
  ring

private lemma wordDiff_prepend {L r h : ℕ} (a : ℝ) (k : Fin (L + 1)) (c : Open L r) :
    wordDiff (r + 1) a L h (List.replicate (k.val + 1) (h + 1) ++ openWord r (h + 1) c) =
      shallow a (upperBound r) ^ (k.val + 1) * wordDiff r a L (h + 1) (openWord r (h + 1) c) := by
  let l := openWord r (h + 1) c
  let t := List.replicate (k.val + 1) (h + 1) ++ l
  have hn : l.count (h + 1) = 0 :=
    List.count_eq_zero.mpr (fun hi => Nat.lt_irrefl _ (open_mem c hi).1)
  have he : t.getLastD 0 = l.getLastD 0 := last_append (open_ne_nil c) 0
  have hh : h + 1 < l.getLastD 0 := (open_mem c (getLastD_mem (open_ne_nil c) 0)).1
  have hc : t.count (h + 1) = k.val + 1 := by
    simp [t, hn, List.count_append]
  have hb : countBefore t (h + 1) = k.val + 1 := by
    rw [countBefore, he, hc, if_neg (by omega : h + 1 ≠ l.getLastD 0), Nat.sub_zero]
  have hr (i : ℕ) (hi : h + 1 < i) : t.count i = l.count i := by
    simp [t, List.count_append, List.count_replicate, show h + 1 ≠ i by omega]
  have hl (i : ℕ) (hi : h + 1 < i) : countBefore t i = countBefore l i := by
    simp only [countBefore, he, hr i hi]
  have hcut : ¬ L + 1 < k.val + 1 := by have := k.isLt; omega
  change wordDiff (r + 1) a L h t = _
  rw [wordDiff, profile_step, profile_step, hb, hc, profile_congr hl, profile_congr hr]
  simp only [shallowPower, if_neg hcut, wordDiff]
  ring

private noncomputable def closedTerm {L : ℕ} (a : ℝ) (r : ℕ) (c : Closed L r) : ℝ :=
  closedWeight a a (1 - a) r c * closedTest a r c ^ 2

private noncomputable def singleTerm (s x : ℝ) (k : ℕ) : ℝ := s ^ k * (x ^ (k + 1)) ^ 2

private noncomputable def endTerm (s x : ℝ) (L k : ℕ) : ℝ :=
  s ^ k * (shallowPower x L (k + 1) - shallowPower x L (k + 2)) ^ 2

-- The recursion follows the two possible placements of the endpoint.
private noncomputable def shapeEnergy {L : ℕ} (a : ℝ) : (r : ℕ) → Open L r → ℝ
  | 0, k => a * (1 - a) ^ k.val *
      (clippedPower (deepest a) L k.val - clippedPower (deepest a) L (k.val + 1)) ^ 2
  | r + 1, Sum.inl c =>
    a * endTerm (1 - a) (shallow a (upperBound r)) L c.1.1.val * closedTerm a r c.2
  | r + 1, Sum.inr c =>
    a * singleTerm (1 - a) (shallow a (upperBound r)) c.1.val * shapeEnergy a r c.2

private lemma shapeEnergy_eq {L r h : ℕ} (a : ℝ) (c : Open L r) :
    openWeight a a (1 - a) r c * wordDiff r a L h (openWord r h c) ^ 2 =
      shapeEnergy a r c := by
  induction r generalizing h with
  | zero => rw [wordDiff_base]; rfl
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWeight, openWord, wordDiff_wrap, shapeEnergy, endTerm, closedTerm, mul_pow]
      ring
    | inr c =>
      simp only [openWeight, openWord, wordDiff_prepend, shapeEnergy, singleTerm, mul_pow]
      rw [← ih (h := h + 1) c.2]
      ring

private lemma openPath_term {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    rootedTerm r a L (openPath hn c) = shapeEnergy a r c := by
  have he : openPath hn c (Fin.last n) ≠ 0 := by
    intro hz
    have hh := (open_mem (h := 0) c (getLastD_mem (open_ne_nil c) 0)).1
    rw [← openPath_end hn c, hz, Fin.val_zero] at hh
    exact (Nat.lt_irrefl 0 hh)
  rw [rootedTerm, if_pos ⟨openPath_start hn c, he⟩, coefficient, if_pos (openPath_degree hn c),
    openPath_residual, openPath_diff, shapeEnergy_eq]

private lemma power_term (s x : ℝ) (k v : ℕ) :
    s ^ k * (x ^ (k + v)) ^ 2 = x ^ (2 * v) * (s * x ^ 2) ^ k := by
  rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [Nat.mul_comm k 2, Nat.mul_comm v 2]
  ring

private lemma single_sum (s x : ℝ) (L : ℕ) :
    (∑ k : Fin (L + 1), singleTerm s x k.val) = oneBlock s x L := by
  simp only [singleTerm, power_term, Nat.mul_one, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
    oneBlock, geom]

private lemma rooted_shape_sum {L r n : ℕ} (a : ℝ) (hn : (r + 1) * (L + 1) < n) :
    rootedEnergy r a L n = ∑ c : Open L r, shapeEnergy a r c := by
  simpa only [rootedEnergy, if_true, openPath_term] using
    (sum_openPath (a := a) hn (fun _ => True))

private lemma low_end {L r n : ℕ} (hn : ((r + 1) + 1) * (L + 1) < n)
    (c : Split (L + 1) × Closed L r) :
    openPath hn (Sum.inl c) (Fin.last n) = 1 := by
  apply Fin.ext
  rw [openPath_end]
  exact wrap_end _ _ _ _

private lemma high_end {L r n : ℕ} (hn : ((r + 1) + 1) * (L + 1) < n)
    (c : Fin (L + 1) × Open L r) :
    openPath hn (Sum.inr c) (Fin.last n) ≠ 1 := by
  have hh : 1 < (openPath hn (Sum.inr c) (Fin.last n)).val := by
    rw [openPath_end, openWord, last_append (open_ne_nil c.2)]
    exact (open_mem c.2 (getLastD_mem (open_ne_nil c.2) 0)).1
  intro hz
  rw [hz] at hh
  exact Nat.lt_irrefl 1 hh

theorem h2 : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H2
  intro r a L n _ _ hn
  change highEndEnergy r a L n =
    a * oneBlock (1 - a) (shallow a (upperBound r)) L * rootedEnergy r a L n
  have hn' : (r + 1) * (L + 1) < n :=
    (Nat.mul_le_mul_right _ (by omega)).trans_lt hn
  unfold highEndEnergy
  have hsum := sum_openPath (a := a) hn (fun w => w (Fin.last n) ≠ 1)
  simp_rw [ite_not] at hsum
  rw [hsum]
  change (∑ c : (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r), _) = _
  simp only [Fintype.sum_sum_type, low_end, high_end, if_true, if_false, Finset.sum_const_zero,
    zero_add, openPath_term, shapeEnergy]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← rooted_shape_sum a hn']
  rw [← Finset.sum_mul, ← Finset.mul_sum, single_sum]

end KUpNest2

theorem proof2 : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H2 := KUpNest2.h2


theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1.H2 :=
  OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.main (proof0) (OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.main (proof1) (proof2))
