import OMAReductions.R_arxiv_2609_27836_R1_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction arxiv-2609.27836.R1.H1.R1.H1.R1.

-- Reduction arxiv-2609.27836.R1.H1.R1.H1.R1 of step arxiv-2609.27836.R1.H1.R1.H1
-- Credit: @zepedroc
-- Path-extension lemmas adapted from proofs/arxiv-2609.27836.R1.H2.lean (@claudevsmith-coder).

/-!
Reduction of the uniform lower bound in Xiang and Zhang, arXiv:2609.27836v3,
Theorem 8.1. All expectations below are finite path sums.
-/

open scoped BigOperators
open OMA.S_arxiv_2609_27836

namespace OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1

private def baseEnergy₂ {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2

private lemma stationary {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma baseEnergy₂_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) : 0 ≤ baseEnergy₂ P π f :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)

private lemma baseEnergy₂_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    baseEnergy₂ P π f ≤ 4 * variance π f := by
  let c := ∑ i, π i * f i
  let g : Fin m → ℝ := fun i => f i - c
  change baseEnergy₂ P π f ≤ 4 * ∑ i, π i * g i ^ 2
  calc
    baseEnergy₂ P π f ≤ ∑ i, ∑ j, π i * P i j * (2 * g i ^ 2 + 2 * g j ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hP.1 i).le (hP.2.2.1 i j))
      dsimp [g]
      nlinarith [sq_nonneg (f i + f j - 2 * c)]
    _ = 4 * ∑ i, π i * g i ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hrow (i : Fin m) :
          ∑ j, π i * P i j * (2 * g i ^ 2) = 2 * (π i * g i ^ 2) := by
        calc
          _ = ∑ j, P i j * (2 * (π i * g i ^ 2)) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
      simp_rw [hrow]
      rw [Finset.sum_comm (f := fun i j => π i * P i j * (2 * g j ^ 2))]
      simp_rw [← Finset.sum_mul, stationary hP]
      rw [← Finset.mul_sum]
      have hcol : ∑ j, π j * (2 * g j ^ 2) = 2 * ∑ j, π j * g j ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hcol]
      ring

private lemma variance_le_center {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∑ i, p i = 1) (c : ℝ) : variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  let μ := ∑ i, p i * f i
  have hzero : ∑ i, p i * (f i - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hshift :
      ∑ i, p i * (f i - c) ^ 2 = variance p f + (μ - c) ^ 2 := by
    calc
      _ = ∑ i, (p i * (f i - μ) ^ 2 +
          p i * (f i - μ) * (2 * (μ - c)) + p i * (μ - c) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, hp, zero_mul,
          add_zero, one_mul, variance, μ]
  rw [hshift]
  linarith [sq_nonneg (μ - c)]

private lemma pow_apply_nonneg {m : ℕ} {P : StateKernel m}
    (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (i j : Fin m) : 0 ≤ (P ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih i x) (hP x j)

private lemma edge_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {i j : Fin m} (hij : 0 < P i j)
    (f : Fin m → ℝ) : (f i - f j) ^ 2 ≤ (π i * P i j)⁻¹ * baseEnergy₂ P π f := by
  have hnonneg (x y : Fin m) : 0 ≤ π x * P x y * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (hP.1 x).le (hP.2.2.1 x y)) (sq_nonneg _)
  have hb : π i * P i j * (f i - f j) ^ 2 ≤ baseEnergy₂ P π f :=
    (Finset.single_le_sum (fun y _ => hnonneg i y) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnonneg x y)
        (Finset.mem_univ i))
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos (hP.1 i) hij), mul_comm]
  exact hb

private lemma pow_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) (i j : Fin m) (hij : 0 < (P ^ k) i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ, (f i - f j) ^ 2 ≤ C * baseEnergy₂ P π f := by
  induction k generalizing i j with
  | zero =>
    have heq : i = j := by
      by_contra hne
      simp [hne] at hij
    subst j
    exact ⟨1, one_pos, fun f => by simpa using baseEnergy₂_nonneg hP f⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hij
    have hpos : ∃ x, 0 < (P ^ k) i x * P x j := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos fun x _ => h x)) hij
    obtain ⟨x, hx⟩ := hpos
    have hik : 0 < (P ^ k) i x :=
      pos_of_mul_pos_left hx (hP.2.2.1 x j)
    have hxj : 0 < P x j := pos_of_mul_pos_right hx hik.le
    obtain ⟨C, hC, hbound⟩ := ih i x hik
    let c := (π x * P x j)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos (hP.1 x) hxj)
    refine ⟨2 * (C + c), by positivity, fun f => ?_⟩
    calc
      (f i - f j) ^ 2 ≤ 2 * ((f i - f x) ^ 2 + (f x - f j) ^ 2) := by
        nlinarith [sq_nonneg (f i - 2 * f x + f j)]
      _ ≤ 2 * (C * baseEnergy₂ P π f + c * baseEnergy₂ P π f) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hbound f) (edge_bound hP hxj f)) (by norm_num)
      _ = 2 * (C + c) * baseEnergy₂ P π f := by ring

private lemma baseGap_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < baseGap P π := by
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  let f₀ : Fin m → ℝ := fun i => if i = z then 1 else 0
  have ho : o ≠ z := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hex : 0 < variance π f₀ := by
    let μ := ∑ i, π i * f₀ i
    change 0 < ∑ i, π i * (f₀ i - μ) ^ 2
    have hterm (i : Fin m) (hi : f₀ i ≠ μ) :
        0 < ∑ j, π j * (f₀ j - μ) ^ 2 :=
      (mul_pos (hP.1 i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hP.1 j).le (sq_nonneg (f₀ j - μ)))
          (Finset.mem_univ i))
    by_cases hz : f₀ z = μ
    · apply hterm o
      rw [← hz]
      simp [f₀, ho]
    · exact hterm z hz
  have hpaths (i : Fin m) : ∃ C : ℝ, 0 < C ∧
      ∀ f : Fin m → ℝ, (f i - f z) ^ 2 ≤ C * baseEnergy₂ P π f := by
    obtain ⟨k, hk⟩ := hP.2.2.2.2.2 i z
    exact pow_bound hP k i z hk
  choose C hC hbound using hpaths
  let K := ∑ i, π i * C i
  have hK : 0 < K :=
    (mul_pos (hP.1 z) (hC z)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hP.1 i).le (hC i).le) (Finset.mem_univ z))
  have hvar (f : Fin m → ℝ) : variance π f ≤ K * baseEnergy₂ P π f := by
    refine (variance_le_center hP.2.1 (f z)).trans ?_
    rw [show K * baseEnergy₂ P π f = ∑ i, π i * C i * baseEnergy₂ P π f
      from Finset.sum_mul _ _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound i f) (hP.1 i).le
  have hlow : 1 / (2 * K) ≤ baseGap P π := by
    unfold baseGap
    refine le_csInf ?_ ?_
    · exact ⟨_, f₀, hex, rfl⟩
    · rintro a ⟨f, hf, rfl⟩
      change 1 / (2 * K) ≤ baseEnergy₂ P π f / (2 * variance π f)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hvar f]
  exact (by positivity : 0 < 1 / (2 * K)).trans_le hlow

private lemma baseGap_le_two {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    baseGap P π ≤ 2 := by
  classical
  let S : Set ℝ := {a | ∃ f : Fin m → ℝ, 0 < variance π f ∧
    a = baseEnergy₂ P π f / (2 * variance π f)}
  change sInf S ≤ 2
  have hne : S.Nonempty := by
    by_contra h
    have hzero : sInf S = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
    exact (baseGap_pos hm hP).ne' hzero
  obtain ⟨a, ha⟩ := hne
  have hlo : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro b ⟨f, hf, rfl⟩
    exact div_nonneg (baseEnergy₂_nonneg hP f) (by positivity)
  refine (csInf_le hlo ha).trans ?_
  obtain ⟨f, hf, rfl⟩ := ha
  rw [div_le_iff₀ (by positivity)]
  linarith [baseEnergy₂_le hP f]

private lemma pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : S_arxiv_2609_27836.Path m n) : 0 ≤ pathWeight P π w :=
  mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private lemma windowEnergy_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) : 0 ≤ windowEnergy n P π f :=
  div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _))
    (by norm_num)

private lemma windowVariance_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) : 0 ≤ windowVariance n P π f :=
  Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)

private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.snoc p.2 p.1) *
      F (Fin.init (Fin.snoc (α := fun _ : Fin (n + 2) => Fin m) p.2 p.1))) = _
  simp only [pathWeight_snoc, Fin.init_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ a : Fin m, (pathWeight P π w * F w) * P (w (Fin.last n)) a :=
      Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, hP.2.2.2.1, mul_one]

private lemma pathExpect_tail {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : S_arxiv_2609_27836.Path m (n + 1) => F (Fin.tail w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.cons p.1 p.2) *
      F (Fin.tail (Fin.cons (α := fun _ : Fin (n + 2) => Fin m) p.1 p.2))) = _
  simp only [pathWeight_cons, Fin.tail_cons]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = (∑ a : Fin m, π a * P a (w 0)) * ((∏ i : Fin n, P (w i.castSucc) (w i.succ)) * F w) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = _ := by rw [stationary hP]; simp only [pathWeight, mul_assoc]

private def segment {m L k : ℕ} (w : S_arxiv_2609_27836.Path m L) (t : ℕ) (h : t + k ≤ L) : S_arxiv_2609_27836.Path m k :=
  fun i => w ⟨t + i.val, by omega⟩

private lemma segment_zero {m L : ℕ} (w : S_arxiv_2609_27836.Path m L) (h : 0 + L ≤ L) :
    segment w 0 h = w := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact Nat.zero_add _

private lemma pathExpect_segment {m L k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (t : ℕ) (h : t + k ≤ L) (F : S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w : S_arxiv_2609_27836.Path m L => F (segment w t h)) = pathExpect P π F := by
  induction L generalizing k t with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp only [segment_zero]
  | succ L ih =>
    cases t with
    | zero =>
      by_cases hk : k = L + 1
      · subst k
        simp only [segment_zero]
      · let h' : 0 + k ≤ L := by omega
        calc
          _ = pathExpect P π (fun w : S_arxiv_2609_27836.Path m (L + 1) =>
              F (segment (Fin.init w) 0 h')) := rfl
          _ = _ := (pathExpect_init hP _).trans (ih 0 h' F)
    | succ t =>
      let h' : t + k ≤ L := by omega
      calc
        _ = pathExpect P π (fun w : S_arxiv_2609_27836.Path m (L + 1) =>
            F (segment (Fin.tail w) t h')) := by
          congr 1
          funext w
          congr 1
          funext i
          apply congrArg w
          apply Fin.ext
          dsimp [segment, Fin.tail]
          omega
        _ = _ := (pathExpect_tail hP _).trans (ih t h' F)

private lemma pathWeight_mass {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : ∑ w : S_arxiv_2609_27836.Path m n, pathWeight P π w = 1 := by
  have h := pathExpect_segment (L := n) (k := 0) hP 0 (by omega) (fun _ => 1)
  simp only [pathExpect, mul_one] at h
  rw [h]
  simp only [pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact ((Equiv.funUnique (Fin 1) (Fin m)).sum_comp π).trans hP.2.1

private def windowValue {m n L : ℕ} (f : Counts m → ℝ)
    (w : S_arxiv_2609_27836.Path m L) (t : ℕ) (ht : t + n ≤ L) : ℝ :=
  f (occupation (fun i : Fin n => w ⟨t + i.val, by omega⟩))

private noncomputable def adjacentBlockEnergy {m : ℕ} (n : ℕ) (P : StateKernel m)
    (π : Fin m → ℝ) (f : Counts m → ℝ) : ℝ :=
  (∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
    (windowValue f w 0 (by omega : 0 + n ≤ 2 * n) -
      windowValue f w n (by omega : n + n ≤ 2 * n)) ^ 2) / 2

private lemma adjacentBlockEnergy_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) :
    adjacentBlockEnergy n P π f ≤ (n : ℝ) ^ 2 * windowEnergy n P π f := by
  let F : S_arxiv_2609_27836.Path m n → ℝ := fun w =>
    (f (occupation (fun i : Fin n => w i.castSucc)) -
      f (occupation (fun i : Fin n => w i.succ))) ^ 2
  let W (w : S_arxiv_2609_27836.Path m (2 * n)) (t : ℕ) : ℝ :=
    if h : t ≤ n then windowValue f w t (by omega : t + n ≤ 2 * n) else 0
  have hshift (t : ℕ) (ht : t < n) :
      pathExpect P π (fun w => (W w (t + 1) - W w t) ^ 2) = pathExpect P π F := by
    let h : t + n ≤ 2 * n := by omega
    have h' := pathExpect_segment hP t h F
    rw [← h']
    apply congrArg (pathExpect P π)
    funext w
    simp only [W, dif_pos (show t + 1 ≤ n by omega), dif_pos ht.le]
    have h₀ : windowValue f w t (by omega : t + n ≤ 2 * n) =
        f (occupation (fun i : Fin n => (segment w t h) i.castSucc)) := rfl
    have h₁ : windowValue f w (t + 1) (by omega : t + 1 + n ≤ 2 * n) =
        f (occupation (fun i : Fin n => (segment w t h) i.succ)) := by
      unfold windowValue
      congr 2
      funext i
      apply congrArg w
      apply Fin.ext
      dsimp [segment]
      omega
    rw [h₀, h₁]
    dsimp [F]
    ring
  have hpoint (w : S_arxiv_2609_27836.Path m (2 * n)) :
      (windowValue f w 0 (by omega : 0 + n ≤ 2 * n) -
        windowValue f w n (by omega : n + n ≤ 2 * n)) ^ 2 ≤
      (n : ℝ) * ∑ t ∈ Finset.range n, (W w (t + 1) - W w t) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun t => W w (t + 1) - W w t) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [Finset.sum_range_sub, mul_comm] at h
    simp only [W, dif_pos (Nat.zero_le n), dif_pos (le_refl n)] at h
    nlinarith
  have hsum : ∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
      (windowValue f w 0 (by omega : 0 + n ≤ 2 * n) -
        windowValue f w n (by omega : n + n ≤ 2 * n)) ^ 2 ≤
      (n : ℝ) ^ 2 * pathExpect P π F := by
    calc
      _ ≤ ∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
          ((n : ℝ) * ∑ t ∈ Finset.range n, (W w (t + 1) - W w t) ^ 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpoint w) (pathWeight_nonneg hP w)
      _ = (n : ℝ) * ∑ w : S_arxiv_2609_27836.Path m (2 * n), ∑ t ∈ Finset.range n,
          pathWeight P π w * (W w (t + 1) - W w t) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.mul_sum]
        ring
      _ = (n : ℝ) * ∑ t ∈ Finset.range n, pathExpect P π (fun w => (W w (t + 1) - W w t) ^ 2) := by
        rw [Finset.sum_comm]
        rfl
      _ = _ := by
        rw [Finset.sum_congr rfl (fun t ht => hshift t (Finset.mem_range.mp ht))]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  change _ / 2 ≤ (n : ℝ) ^ 2 * (pathExpect P π F / 2)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

private lemma heavy_mass_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v), π v := by
  let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
  have hM : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hne : ∃ v, v ∈ A := by
    by_contra! h
    have hsmall (v : Fin m) : π v ≤ 1 / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      have hv := h v
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
      exact hv.le
    have hb : ∑ v, π v ≤ ∑ _ : Fin m, 1 / (2 * (m : ℝ)) :=
      Finset.sum_le_sum fun v _ => hsmall v
    rw [hP.2.1] at hb
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hhalf : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by
      field_simp [hM.ne']
    rw [hhalf] at hb
    norm_num at hb
  obtain ⟨v, hv⟩ := hne
  exact (hP.1 v).trans_le (Finset.single_le_sum (fun x _ => (hP.1 x).le) hv)

private lemma short_window_combine {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Counts m → ℝ) (hshort : (n : ℝ) * baseGap P π ≤ m)
    (hsep : min 1 ((n : ℝ) * baseGap P π) * windowVariance n P π f ≤
      4 * adjacentBlockEnergy n P π f) :
    baseGap P π * windowVariance n P π f ≤
      (1080 * (m : ℝ) * (n : ℝ)) * windowEnergy n P π f := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ : (0 : ℝ) < m := by linarith
  have hn₀ : (0 : ℝ) < n := by linarith
  have hsep' : (n : ℝ) * baseGap P π / (m : ℝ) ≤ min 1 ((n : ℝ) * baseGap P π) := by
    rw [le_min_iff]
    exact ⟨by rwa [div_le_iff₀ hm₀, one_mul],
      div_le_self (mul_nonneg hn₀.le (baseGap_pos hm hP).le) (by linarith)⟩
  have h := (mul_le_mul_of_nonneg_right hsep' (windowVariance_nonneg hP f)).trans
    (hsep.trans (mul_le_mul_of_nonneg_left (adjacentBlockEnergy_le hP f) (by norm_num)))
  have hcancel : (n : ℝ) * (baseGap P π * windowVariance n P π f) ≤
      (n : ℝ) * (4 * (m : ℝ) * (n : ℝ) * windowEnergy n P π f) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm₀] at h
    nlinarith only [h]
  refine (le_of_mul_le_mul_left hcancel hn₀).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hm₀.le) hn₀.le)
    (windowEnergy_nonneg hP f)

private lemma normalized_bound_of_poincare {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (hpoincare : ∀ f : Counts m → ℝ, 0 < windowVariance n P π f →
      baseGap P π * windowVariance n P π f ≤
        (1080 * (m : ℝ) * (n : ℝ)) * windowEnergy n P π f) :
    1 / (1080 * (m : ℝ)) ≤ (n : ℝ) * projectedGap n P π / baseGap P π := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ : (0 : ℝ) < m := by linarith
  have hn₀ : (0 : ℝ) < n := by linarith
  have hγ := baseGap_pos hm hP
  have hscale : 0 < 1080 * (m : ℝ) * (n : ℝ) := by positivity
  have hpg : baseGap P π / (1080 * (m : ℝ) * (n : ℝ)) ≤ projectedGap n P π := by
    unfold projectedGap
    split
    · rename_i h
      obtain ⟨f, hf⟩ := h
      refine le_csInf ?_ ?_
      · exact ⟨_, f, hf, rfl⟩
      · rintro a ⟨g, hg, rfl⟩
        rw [div_le_div_iff₀ hscale hg]
        simpa only [mul_comm (windowEnergy n P π g)] using hpoincare g hg
    · rw [div_le_iff₀ hscale, one_mul]
      have hmn := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hn')
      exact (baseGap_le_two hm hP).trans (by nlinarith)
  rw [le_div_iff₀ hγ, div_mul_eq_mul_div, one_mul]
  have hrew : baseGap P π / (1080 * (m : ℝ)) =
      (n : ℝ) * (baseGap P π / (1080 * (m : ℝ) * (n : ℝ))) := by
    field_simp [hm₀.ne', hn₀.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hpg hn₀.le

/-- Adjacent block separation, as in Lemma 3.1 with the smaller constant 1/4. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → ∀ f : Counts m → ℝ,
    min 1 ((n : ℝ) * baseGap P π) * windowVariance n P π f ≤
      4 * ((∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
        (f (occupation (fun i : Fin n => w ⟨i.val, by omega⟩)) -
          f (occupation (fun i : Fin n => w ⟨n + i.val, by omega⟩))) ^ 2) / 2)

/-- Centered anchor-free estimate, using the heavy-anchor hitting bound in Corollary 4.6. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),
    1 ≤ 2 * (m : ℝ) * π v →
    let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)
    let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w
    let c := ∑ w, p w * f (K w)
    let B := 3 * (m : ℝ) / baseGap P π
    (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then pathWeight P π w * (f (K w) - c) ^ 2 else 0) ≤
      (60 * B ^ 2 + 4 * (n : ℝ) * B) * windowEnergy n P π f

/-- First-anchor transport, with the hitting bound from Lemma 3.3 and the hit probability ≤ 1. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),
    1 ≤ 2 * (m : ℝ) * π v →
    let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)
    let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w
    let c := ∑ w, p w * f (K w)
    let B := 3 * (m : ℝ) / baseGap P π
    (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then 0 else pathWeight P π w * (f (K w) - c) ^ 2) ≤
      4 * ((n : ℝ) * B + B ^ 2) * windowEnergy n P π f +
        2 * variance p (fun w => f (K w))

/-- Proposition 7.5 with both sides multiplied by the total mass of the heavy anchors. -/
def H4 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → (m : ℝ) < (n : ℝ) * baseGap P π → ∀ f : Counts m → ℝ,
    let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
    let V (v : Fin m) := variance (fun w : S_arxiv_2609_27836.Path m n =>
      pathWeight P (fun x => if x = v then 1 else 0) w)
      (fun w => f (occupation (fun i : Fin n => w i.castSucc)))
    let B := 3 * (m : ℝ) / baseGap P π
    (∑ v ∈ A, π v * V v) ≤ (∑ v ∈ A, π v) *
      ((64 * (n : ℝ) * B + 48 * (n : ℝ)) * windowEnergy n P π f)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_27836_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ h₄ m hm a ha
  obtain ⟨n, P, π, hn, hP, rfl⟩ := ha
  apply normalized_bound_of_poincare hm hn hP
  intro f _
  by_cases hshort : (n : ℝ) * baseGap P π ≤ m
  · apply short_window_combine hm hn hP f hshort
    simpa only [adjacentBlockEnergy, windowValue, Nat.zero_add] using h₁ m n P π hm hn hP f
  have hlong := lt_of_not_ge hshort
  let γ := baseGap P π
  let B := 3 * (m : ℝ) / γ
  let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
  let α := ∑ v ∈ A, π v
  let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)
  let p (v : Fin m) (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w
  let V (v : Fin m) := variance (p v) (fun w => f (K w))
  let E := windowEnergy n P π f
  let W := windowVariance n P π f
  have hV : ∑ v ∈ A, π v * V v ≤ α * ((64 * (n : ℝ) * B + 48 * (n : ℝ)) * E) :=
    h₄ m n P π hm hn hP hlong f
  have hsingle (v : Fin m) (hv : v ∈ A) :
      W ≤ (64 * B ^ 2 + 8 * (n : ℝ) * B) * E + 2 * V v := by
    have hheavy : 1 ≤ 2 * (m : ℝ) * π v := (Finset.mem_filter.mp hv).2
    let c := ∑ w, p v w * f (K w)
    have hno : (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then
        pathWeight P π w * (f (K w) - c) ^ 2 else 0) ≤ (60 * B ^ 2 + 4 * (n : ℝ) * B) * E :=
      h₂ m n P π hm hn hP f v hheavy
    have hhit : (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then
        0 else pathWeight P π w * (f (K w) - c) ^ 2) ≤
        4 * ((n : ℝ) * B + B ^ 2) * E + 2 * V v :=
      h₃ m n P π hm hn hP f v hheavy
    have hcenter : W ≤ ∑ w : S_arxiv_2609_27836.Path m n, pathWeight P π w * (f (K w) - c) ^ 2 :=
      variance_le_center (pathWeight_mass hP) c
    have hsplit : (∑ w : S_arxiv_2609_27836.Path m n, pathWeight P π w * (f (K w) - c) ^ 2) =
        (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then pathWeight P π w * (f (K w) - c) ^ 2 else 0) +
        (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then 0 else pathWeight P π w * (f (K w) - c) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : K w v = 0 <;> simp [h]
    rw [hsplit] at hcenter
    linarith
  have hα : 0 < α := heavy_mass_pos hm hP
  have havg : W ≤ (64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ)) * E := by
    apply le_of_mul_le_mul_of_pos_left _ hα
    calc
      α * W = ∑ v ∈ A, π v * W := Finset.sum_mul _ _ _
      _ ≤ ∑ v ∈ A, π v * ((64 * B ^ 2 + 8 * (n : ℝ) * B) * E + 2 * V v) :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hsingle v hv) (hP.1 v).le
      _ = α * ((64 * B ^ 2 + 8 * (n : ℝ) * B) * E) + 2 * ∑ v ∈ A, π v * V v := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm (π _) 2,
          ← Finset.mul_sum]
        rfl
      _ ≤ _ := by linarith
  have hγ : 0 < γ := baseGap_pos hm hP
  have hγm : γ ≤ (m : ℝ) := (baseGap_le_two hm hP).trans (by exact_mod_cast hm)
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB : 0 ≤ B := div_nonneg (by positivity) hγ.le
  have hBg : B * γ = 3 * (m : ℝ) := div_mul_cancel₀ _ hγ.ne'
  have hBn : B ≤ 3 * (n : ℝ) := (div_le_iff₀ hγ).mpr (by linarith [hlong])
  have hquad : B ^ 2 ≤ 3 * (n : ℝ) * B := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hBn hB
  have hbound :
      γ * (64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ)) ≤ 1080 * (m : ℝ) * (n : ℝ) := by
    have h₅ := mul_le_mul_of_nonneg_left hquad hγ.le
    have h₆ := mul_le_mul_of_nonneg_left hγm hn₀
    have h₇ := congrArg (fun x : ℝ => (n : ℝ) * x) hBg
    nlinarith only [h₅, h₆, h₇]
  calc
    γ * W ≤ γ * ((64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ)) * E) :=
      mul_le_mul_of_nonneg_left havg hγ.le
    _ = (γ * (64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ))) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (windowEnergy_nonneg hP f)

end OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1

-- Adapted from proofs/arxiv-2609.27836.R1.H1.R1.H1.R1.H1.lean.
namespace Child0

/-! Finite path identities for the adjacent-block separation estimate. -/

open scoped BigOperators Matrix InnerProductSpace
open OMA.S_arxiv_2609_27836

namespace AdjacentBlockProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bb39be29af/reductions/arxiv-2609.27836.R1.H1.R1.H1.R1.lean#L203-L257
private lemma pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) : 0 ≤ pathWeight P π w :=
  mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.snoc p.2 p.1) *
      F (Fin.init (Fin.snoc (α := fun _ : Fin (n + 2) => Fin m) p.2 p.1))) = _
  simp only [pathWeight_snoc, Fin.init_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ a : Fin m, (pathWeight P π w * F w) * P (w (Fin.last n)) a :=
      Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, hP.2.2.2.1, mul_one]

-- The reversal identity generalizes the two-state version in the merged proof of R1.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2609.27836.R1.H2.lean#L184-L261
private def revPath {m n : ℕ} : OMA.S_arxiv_2609_27836.Path m n ≃ OMA.S_arxiv_2609_27836.Path m n where
  toFun w i := w i.rev
  invFun w i := w i.rev
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

private lemma pathWeight_rev {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (revPath w) = pathWeight P π w := by
  induction n with
  | zero => simp [pathWeight, revPath]
  | succ n ih =>
    have hstep : revPath w = Fin.cons (w (Fin.last (n + 1))) (revPath (Fin.init w)) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [revPath, Fin.rev_zero]
      · intro j
        simp only [revPath, Equiv.coe_fn_mk, Fin.cons_succ, Fin.init, Fin.rev_succ]
    rw [hstep, pathWeight_cons]
    have h0 : revPath (Fin.init w) 0 = w (Fin.last n).castSucc := by
      simp [revPath, Fin.init, Fin.rev_zero]
    rw [h0, hP.2.2.2.2.1 (w (Fin.last (n + 1))) (w (Fin.last n).castSucc)]
    have hm : π (w (Fin.last n).castSucc) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) *
        ∏ i : Fin n, P (revPath (Fin.init w) i.castSucc) (revPath (Fin.init w) i.succ) =
        pathWeight P π (revPath (Fin.init w)) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) := by
      rw [pathWeight, h0]
      ring
    rw [hm, ih (Fin.init w)]
    conv_rhs => rw [← Fin.snoc_init_self w, pathWeight_snoc]
    rfl

private lemma occupation_rev {m r : ℕ} (w : Fin r → Fin m) :
    occupation (fun i => w i.rev) = occupation w := by
  funext x
  unfold occupation
  have h (F : Fin r → ℕ) := Equiv.sum_comp Fin.revPerm F
  simpa only [Finset.sum_boole, Nat.cast_id, Fin.revPerm_apply] using
    h (fun i => if w i = x then 1 else 0)

private lemma pair_endpoints {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (k : ℕ) (u v : Fin m → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k => u (w 0) * v (w (Fin.last k))) =
      ∑ i, π i * u i * ((P ^ k) *ᵥ v) i := by
  induction k generalizing v with
  | zero =>
    unfold pathExpect
    rw [← (Equiv.funUnique (Fin 1) (Fin m)).sum_comp]
    simp [pathWeight, Matrix.one_mulVec, mul_assoc]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← ih]
    unfold pathExpect
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp]
    change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m k,
      pathWeight P π (Fin.snoc p.2 p.1) *
        (u (Fin.snoc (α := fun _ : Fin (k + 2) => Fin m) p.2 p.1 0) *
          v (Fin.snoc (α := fun _ : Fin (k + 2) => Fin m) p.2 p.1 (Fin.last (k + 1))))) = _
    have hz : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    simp only [pathWeight_snoc, hz, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

private lemma mulVec_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : P *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i
  simpa [Matrix.mulVec, dotProduct] using hP.2.2.2.1 i

private lemma power_mulVec_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) : P ^ k *ᵥ (fun _ => 1) = fun _ => 1 := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_one hP, ih]

private lemma mass_one {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : ∑ w : OMA.S_arxiv_2609_27836.Path m k, pathWeight P π w = 1 := by
  simpa [pathExpect, power_mulVec_one hP k, hP.2.1] using
    pair_endpoints (P := P) (π := π) k (fun _ => 1) (fun _ => 1)

private def factors {m k : ℕ} (P : StateKernel m) (w : OMA.S_arxiv_2609_27836.Path m k) : ℝ :=
  ∏ i : Fin k, P (w i.castSucc) (w i.succ)

private lemma weight_append {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (u v : OMA.S_arxiv_2609_27836.Path m k) :
    pathWeight (n := (k + 1) + k) P π (Fin.append (m := k + 1) (n := k + 1) u v) =
      pathWeight P π u * P (u (Fin.last k)) (v 0) * factors P v := by
  unfold pathWeight factors
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have hu₀ : Fin.append (m := k + 1) (n := k + 1) u v 0 = u 0 :=
    Fin.append_left u v 0
  have hu (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).succ) = P (u i.castSucc) (u i.succ) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k i.castSucc).succ = Fin.castAdd (k + 1) i.succ by ext; rfl,
      Fin.append_left]
  have hb :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).succ) = P (u (Fin.last k)) (v 0) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k (Fin.last k)).succ = Fin.natAdd (k + 1) (0 : Fin (k + 1))
      by ext; simp [Fin.val_last], Fin.append_right]
  have hv (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).succ) = P (v i.castSucc) (v i.succ) := by
    rw [Fin.castSucc_natAdd, Fin.succ_natAdd, Fin.append_right, Fin.append_right]
  simp_rw [hu₀, hu, hb, hv]
  ring

private noncomputable def startMean {m k : ℕ} (P : StateKernel m)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) (i : Fin m) : ℝ :=
  ∑ w, if w 0 = i then factors P w * F w else 0

private lemma endpoint_start {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) (q : Fin m → ℝ) :
    pathExpect P π (fun w => F w * q (w 0)) = ∑ i, π i * startMean P F i * q i := by
  symm
  unfold startMean
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold pathExpect
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [pathWeight, factors]
  ring

private lemma endpoint_end {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) (q : Fin m → ℝ) :
    pathExpect P π (fun w => F w * q (w (Fin.last k))) = ∑ i, π i * startMean P F i * q i := by
  rw [← endpoint_start]
  unfold pathExpect
  rw [← Equiv.sum_comp revPath]
  simp_rw [pathWeight_rev hP, hF]
  simp only [revPath, Equiv.coe_fn_mk, Fin.rev_last]

private lemma startMean_one {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (i : Fin m) : startMean (k := k) P (fun _ => 1) i = 1 := by
  let d : Fin m → ℝ := fun j => if j = i then 1 else 0
  have hp := pair_endpoints (P := P) (π := π) k d (fun _ => 1)
  rw [power_mulVec_one hP] at hp
  have h := endpoint_start (k := k) P π (fun _ => 1) d
  have heq : (∑ j, π j * startMean (k := k) P (fun _ => 1) j * d j) = ∑ j, π j * d j :=
    h.symm.trans (by simpa only [one_mul, mul_one] using hp)
  have hi : π i * startMean (k := k) P (fun _ => 1) i = π i * 1 := by
    simpa [d, mul_ite, ite_mul] using heq
  exact mul_left_cancel₀ (hP.1 i).ne' hi

private def firstBlock {m k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1))) :
    OMA.S_arxiv_2609_27836.Path m k := fun i => w ⟨i.val, by omega⟩

private def secondBlock {m k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1))) :
    OMA.S_arxiv_2609_27836.Path m k := fun i => w ⟨k + 1 + i.val, by omega⟩

private lemma pathExpect_cast {m a b : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (e : a = b) (H : OMA.S_arxiv_2609_27836.Path m a → ℝ) :
    pathExpect P π H = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m b =>
      H (w ∘ Fin.cast (congrArg (· + 1) e))) := by
  subst b
  rfl

private lemma blocks_cross {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1)) =>
      F (firstBlock w) * G (secondBlock w)) =
      ∑ i, π i * startMean P F i * (P *ᵥ startMean P G) i := by
  have hcut : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1)) =>
      F (firstBlock w) * G (secondBlock w)) =
      pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m ((k + 1) + k) =>
        F (fun i => w (Fin.castAdd (k + 1) i)) * G (fun i => w (Fin.natAdd (k + 1) i))) := by
    rw [pathExpect_cast P π (show 2 * (k + 1) = ((k + 1) + k) + 1 by omega)]
    symm
    rw [← pathExpect_init hP]
    rfl
  rw [hcut, ← endpoint_end hP F hF]
  unfold pathExpect
  refine (Equiv.sum_comp (Fin.appendEquiv (α := Fin m) (k + 1) (k + 1))
    (fun w : OMA.S_arxiv_2609_27836.Path m ((k + 1) + k) => pathWeight P π w *
      (F (fun i => w (Fin.castAdd (k + 1) i)) * G (fun i => w (Fin.natAdd (k + 1) i))))).symm.trans ?_
  change (∑ p : OMA.S_arxiv_2609_27836.Path m k × OMA.S_arxiv_2609_27836.Path m k,
    pathWeight (n := (k + 1) + k) P π (Fin.append (m := k + 1) (n := k + 1) p.1 p.2) *
      (F (fun i => Fin.append (m := k + 1) (n := k + 1) p.1 p.2 (Fin.castAdd (k + 1) i)) *
        G (fun i => Fin.append (m := k + 1) (n := k + 1) p.1 p.2 (Fin.natAdd (k + 1) i)))) = _
  simp only [Fin.append_left, Fin.append_right, weight_append, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  let R := P (u (Fin.last k))
  have hv := endpoint_start P R G (fun _ => 1)
  simp only [mul_one, pathExpect] at hv
  change (∑ v, R (v 0) * factors P v * G v) = _ at hv
  calc
    _ = (pathWeight P π u * F u) * (∑ v, R (v 0) * factors P v * G v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold R; ring
    _ = _ := by rw [hv, mul_assoc] <;> rfl

private lemma stationary_action {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    (∑ i, π i * (P *ᵥ f) i) = ∑ i, π i * f i := by
  simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

end AdjacentBlockProof

namespace AdjacentBlockProof

private def pair {m : ℕ} (π x y : Fin m → ℝ) : ℝ := ∑ i, π i * x i * y i

private noncomputable def scaled {m : ℕ} (π x : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => Real.sqrt (π i) * x i)

private noncomputable def scaledInv {m : ℕ} (π : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Fin m → ℝ := fun i => x.ofLp i / Real.sqrt (π i)

private lemma scaled_scaledInv {m : ℕ} {π : Fin m → ℝ} (hπ : ∀ i, 0 < π i)
    (x : EuclideanSpace ℝ (Fin m)) : scaled π (scaledInv π x) = x := by
  ext i
  change Real.sqrt (π i) * (x.ofLp i / Real.sqrt (π i)) = x.ofLp i
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne']

private lemma inner_scaled {m : ℕ} {π : Fin m → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (x y : Fin m → ℝ) : ⟪scaled π x, scaled π y⟫_ℝ = pair π x y := by
  rw [PiLp.inner_apply]
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  simp only [scaled, WithLp.ofLp_toLp, Real.inner_apply]
  calc
    (Real.sqrt (π i) * x i) * (Real.sqrt (π i) * y i) =
        Real.sqrt (π i) ^ 2 * x i * y i := by ring
    _ = _ := by rw [Real.sq_sqrt (hπ i)]

private noncomputable def symKernel {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ) :
    StateKernel m := fun i j => Real.sqrt (π i) * P i j / Real.sqrt (π j)

private lemma symKernel_hermitian {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : (symKernel P π).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change Real.sqrt (π j) * P j i / Real.sqrt (π i) =
    Real.sqrt (π i) * P i j / Real.sqrt (π j)
  rw [div_eq_div_iff (Real.sqrt_pos.2 (hP.1 i)).ne' (Real.sqrt_pos.2 (hP.1 j)).ne']
  calc
    Real.sqrt (π j) * P j i * Real.sqrt (π j) = π j * P j i := by
      rw [mul_right_comm, ← pow_two, Real.sq_sqrt (hP.1 j).le]
    _ = π i * P i j := (hP.2.2.2.2.1 i j).symm
    _ = _ := by rw [mul_right_comm, ← pow_two, Real.sq_sqrt (hP.1 i).le]

private lemma scaled_mulVec {m : ℕ} (P : StateKernel m) {π : Fin m → ℝ}
    (hπ : ∀ i, 0 < π i) (x : Fin m → ℝ) :
    (symKernel P π).toEuclideanLin (scaled π x) = scaled π (P *ᵥ x) := by
  ext i
  change (∑ j, (Real.sqrt (π i) * P i j / Real.sqrt (π j)) *
    (Real.sqrt (π j) * x j)) = Real.sqrt (π i) * ∑ j, P i j * x j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by field_simp [(Real.sqrt_pos.2 (hπ j)).ne']

private lemma column_mass {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma energy_pair {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (x : Fin m → ℝ) :
    (∑ i, ∑ j, π i * P i j * (x i - x j) ^ 2) =
      2 * (pair π x x - pair π x (P *ᵥ x)) := by
  have partL (i : Fin m) : ∑ j, π i * P i j * (x i * x i) = π i * x i * x i := by
    calc
      _ = ∑ j, P i j * (π i * x i * x i) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1 i, one_mul]
  have partR : (∑ i, ∑ j, π i * P i j * (x j * x j)) = pair π x x := by
    rw [Finset.sum_comm]
    unfold pair
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, column_mass hP j, mul_assoc]
  have partCross (i : Fin m) : (∑ j, π i * P i j * (x i * x j)) = π i * x i * (P *ᵥ x) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (∑ i, ∑ j, (π i * P i j * (x i * x i) + π i * P i j * (x j * x j) -
        2 * (π i * P i j * (x i * x j)))) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, partL, partCross]
      rw [partR]
      change pair π x x + pair π x x - 2 * pair π x (P *ᵥ x) = _
      ring

private lemma baseGap_le_quotient {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {x : Fin m → ℝ} (hx : 0 < variance π x) :
    baseGap P π ≤ (∑ i, ∑ j, π i * P i j * (x i - x j) ^ 2) / (2 * variance π x) := by
  unfold baseGap
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨y, hy, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)) (by positivity)
  · exact ⟨x, hx, rfl⟩

/-- The part of a centered endpoint mean in the nonnegative eigenspaces.
Only this part contributes positively to the covariance across one transition. -/
private theorem positive_part {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hgap : 0 < baseGap P π) (h : Fin m → ℝ)
    (hmean : ∑ i, π i * h i = 0) (k : ℕ) :
    ∃ g : Fin m → ℝ, let a := pair π g g
      let topVal := max 0 (1 - baseGap P π)
      pair π h g = a ∧ pair π h (P *ᵥ h) ≤ topVal * a ∧
        pair π g ((P ^ k) *ᵥ g) ≤ topVal ^ k * a := by
  classical
  let Q := symKernel P π
  let T := Q.toEuclideanLin
  have hQ : Q.IsHermitian := symKernel_hermitian hP
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ
  let B := hQ.eigenvectorBasis
  let eig := hQ.eigenvalues
  have heigen (i : Fin m) : T (B i) = eig i • B i := by
    ext j
    exact congrFun (hQ.mulVec_eigenvectorBasis i) j
  have hone : T (scaled π (fun _ => 1)) = scaled π (fun _ => 1) := by
    rw [scaled_mulVec P hP.1]
    congr 1
    funext i
    simpa [Matrix.mulVec, dotProduct] using hP.2.2.2.1 i
  have hinner (x y : EuclideanSpace ℝ (Fin m)) :
      ⟪x, y⟫_ℝ = ∑ i, (B.repr x).ofLp i * (B.repr y).ofLp i := by
    rw [← B.repr.inner_map_map x y, PiLp.inner_apply]
    simp only [Real.inner_apply]
  have hdiag (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
      (B.repr (T x)).ofLp i = eig i * (B.repr x).ofLp i := by
    rw [B.repr_apply_apply, ← hT (B i) x, heigen i, real_inner_smul_left, B.repr_apply_apply]
  have hpow (x : Fin m → ℝ) (s : ℕ) (i : Fin m) :
      (B.repr (scaled π ((P ^ s) *ᵥ x))).ofLp i = eig i ^ s * (B.repr (scaled π x)).ofLp i := by
    induction s with
    | zero => simp [Matrix.one_mulVec]
    | succ s ih =>
      rw [pow_succ' P, ← Matrix.mulVec_mulVec, ← scaled_mulVec P hP.1, hdiag, ih, pow_succ']
      ring
  let c (i : Fin m) := (B.repr (scaled π h)).ofLp i
  let d (i : Fin m) := if 0 ≤ eig i then c i else 0
  let topVal := max 0 (1 - baseGap P π)
  have htopVal : 0 ≤ topVal := le_max_left _ _
  have bound (i : Fin m) : c i = 0 ∨ eig i ≤ topVal := by
    let x := scaledInv π (B i)
    have hx : scaled π x = B i := scaled_scaledInv hP.1 _
    let μ := ∑ j, π j * x j
    have hμ : ⟪scaled π (fun _ => 1), B i⟫_ℝ = μ := by
      rw [← hx, inner_scaled (fun j => (hP.1 j).le)]
      simp [pair, μ]
    have hnorm : pair π x x = 1 := by
      rw [← inner_scaled (fun j => (hP.1 j).le), hx, B.inner_eq_ite, if_pos rfl]
    have hcov : pair π x (P *ᵥ x) = eig i := by
      rw [← inner_scaled (fun j => (hP.1 j).le), ← scaled_mulVec P hP.1, hx, heigen i,
        real_inner_smul_right, B.inner_eq_ite, if_pos rfl, mul_one]
    have henergy := energy_pair hP x
    rw [hnorm, hcov] at henergy
    by_cases hi : eig i = 1
    · left
      have hv : variance π x = 0 := by
        have hn : 0 ≤ variance π x := Finset.sum_nonneg fun j _ =>
          mul_nonneg (hP.1 j).le (sq_nonneg _)
        by_contra! hne
        have hquot := baseGap_le_quotient hP (lt_of_le_of_ne hn (Ne.symm hne))
        rw [henergy, hi, sub_self, mul_zero, zero_div] at hquot
        exact (not_le_of_gt hgap) hquot
      have hcst (j : Fin m) : x j = μ := by
        have hz := (Finset.sum_eq_zero_iff_of_nonneg
          (fun q (_ : q ∈ Finset.univ) => mul_nonneg (hP.1 q).le (sq_nonneg (x q - μ)))).mp hv
          j (Finset.mem_univ j)
        have hs := (mul_eq_zero.mp hz).resolve_left (hP.1 j).ne'
        nlinarith
      change (B.repr (scaled π h)).ofLp i = 0
      rw [B.repr_apply_apply, ← hx, inner_scaled (fun j => (hP.1 j).le)]
      unfold pair
      simp_rw [hcst]
      calc
        (∑ j, π j * μ * h j) = ∑ j, μ * (π j * h j) :=
          Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [← Finset.mul_sum, hmean, mul_zero]
    · right
      have hm : μ = eig i * μ := by
        calc
          μ = ⟪T (scaled π (fun _ => 1)), B i⟫_ℝ := by rw [hone, hμ]
          _ = ⟪scaled π (fun _ => 1), T (B i)⟫_ℝ := hT _ _
          _ = eig i * μ := by rw [heigen i, real_inner_smul_right, hμ]
      have hz : μ = 0 := by
        have heq : (eig i - 1) * μ = 0 := by linarith only [hm]
        exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hi)
      have hv : variance π x = 1 := by
        change (∑ j, π j * (x j - μ) ^ 2) = 1
        rw [hz]
        simpa [pow_two, pair, mul_assoc] using hnorm
      have hquot := baseGap_le_quotient hP (by rw [hv]; norm_num)
      rw [henergy, hv, mul_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hquot
      exact (by linarith : eig i ≤ 1 - baseGap P π).trans (le_max_right _ _)
  let g := scaledInv π (B.repr.symm (WithLp.toLp 2 d))
  have hg (i : Fin m) : (B.repr (scaled π g)).ofLp i = d i := by
    simp [g, scaled_scaledInv hP.1]
  have hgg : pair π g g = ∑ i, d i ^ 2 := by
    rw [← inner_scaled (fun j => (hP.1 j).le), hinner]
    simp_rw [hg, pow_two]
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [← inner_scaled (fun j => (hP.1 j).le), hinner, hgg]
    simp_rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    change c i * d i = d i ^ 2
    by_cases hp : 0 ≤ eig i <;> simp [d, hp, pow_two]
  · rw [← inner_scaled (fun j => (hP.1 j).le), hinner, ← scaled_mulVec P hP.1, hgg,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change c i * (B.repr (T (scaled π h))).ofLp i ≤ topVal * d i ^ 2
    rw [hdiag]
    change c i * (eig i * c i) ≤ topVal * d i ^ 2
    by_cases hp : 0 ≤ eig i
    · rw [show d i = c i by simp [d, hp]]
      rcases bound i with hz | hle
      · rw [hz]
        simp
      · calc
          c i * (eig i * c i) = eig i * c i ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · rw [show d i = 0 by simp [d, hp]]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (sq_nonneg (c i))]
  · rw [← inner_scaled (fun j => (hP.1 j).le), hinner, hgg, Finset.mul_sum]
    simp_rw [hpow, hg]
    apply Finset.sum_le_sum
    intro i _
    by_cases hp : 0 ≤ eig i
    · rcases bound i with hz | hle
      · simp [d, hp, hz]
      · calc
          d i * (eig i ^ k * d i) = eig i ^ k * d i ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hle k) (sq_nonneg _)
    · simp [d, hp]

private lemma reciprocal_bernoulli (n : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    min 1 ((n : ℝ) * r) ≤ 2 * (1 - (1 - r) ^ n) := by
  let z := (n : ℝ) * r
  have hz : 0 ≤ z := by positivity
  have hprod : (1 - r) * (1 + r) ≤ 1 := by nlinarith [sq_nonneg r]
  have hpower := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hr₁) (by positivity)) hprod n
  rw [mul_pow, one_pow] at hpower
  have hb : 1 + z ≤ (1 + r) ^ n := one_add_mul_le_pow (by linarith) n
  have hmul : (1 - r) ^ n * (1 + z) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.2 hr₁) n)).trans hpower
  have hmin : min 1 z * (1 + z) ≤ 2 * z := by
    rcases le_total z 1 with hz₁ | h₁z
    · rw [min_eq_right hz₁]
      nlinarith [mul_nonneg hz (sub_nonneg.2 hz₁)]
    · rw [min_eq_left h₁z]
      linarith
  have hfinal : min 1 z * (1 + z) ≤ (2 * (1 - (1 - r) ^ n)) * (1 + z) := by
    nlinarith only [hmul, hmin]
  exact (mul_le_mul_iff_of_pos_right (by linarith : 0 < 1 + z)).mp hfinal

/-- The scalar conclusion of the endpoint Cauchy–Schwarz argument. -/
private theorem separation_of_moments {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hgap : 0 < baseGap P π) (h : Fin m → ℝ)
    (hmean : ∑ i, π i * h i = 0) (V : ℝ) (hV : 0 ≤ V)
    (hcauchy : ∀ g : Fin m → ℝ, 4 * pair π h g ^ 2 ≤
      V * (2 * (pair π g g + pair π g ((P ^ k) *ᵥ g)))) :
    min 1 (((k + 1 : ℕ) : ℝ) * baseGap P π) * V ≤ 4 * (V - pair π h (P *ᵥ h)) := by
  obtain ⟨g, hid, hcross, hlag⟩ := positive_part hP hgap h hmean k
  let A := pair π g g
  let t := max 0 (1 - baseGap P π)
  have hA : 0 ≤ A := by
    unfold A pair
    exact Finset.sum_nonneg fun i _ => by nlinarith [mul_nonneg (hP.1 i).le (sq_nonneg (g i))]
  have ht₀ : 0 ≤ t := le_max_left _ _
  have ht₁ : t ≤ 1 := max_le (by norm_num) (by linarith)
  have hA_le : A ≤ (1 + t ^ k) * V / 2 := by
    by_cases hA0 : A = 0
    · rw [hA0]; positivity
    · have hApos := lt_of_le_of_ne hA (Ne.symm hA0)
      have hc := hcauchy g
      rw [hid] at hc
      have hcalc : 4 * A ^ 2 ≤ V * (2 * (A + t ^ k * A)) := hc.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add_right hlag _) (by norm_num)) hV)
      have hs : (4 * A) * A ≤ (2 * (1 + t ^ k) * V) * A := by nlinarith only [hcalc]
      have hd := (mul_le_mul_iff_of_pos_right hApos).mp hs
      linarith only [hd]
  have hcov : pair π h (P *ᵥ h) ≤ (1 + t ^ (k + 1)) * V / 2 := by
    calc
      _ ≤ t * A := hcross
      _ ≤ t * ((1 + t ^ k) * V / 2) := mul_le_mul_of_nonneg_left hA_le ht₀
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_right ht₁ hV]
  let r := min 1 (baseGap P π)
  have hr₀ : 0 ≤ r := le_min (by norm_num) hgap.le
  have hr₁ : r ≤ 1 := min_le_left _ _
  have htr : t = 1 - r := by
    by_cases hh : baseGap P π ≤ 1
    · simp [t, r, min_eq_right hh, max_eq_right (sub_nonneg.2 hh)]
    · simp [t, r, min_eq_left (le_of_not_ge hh), max_eq_left (sub_nonpos.2 (le_of_not_ge hh))]
  have hn : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hmin : min 1 (((k + 1 : ℕ) : ℝ) * baseGap P π) = min 1 (((k + 1 : ℕ) : ℝ) * r) := by
    by_cases hh : baseGap P π ≤ 1
    · simp [r, min_eq_right hh]
    · have hge : 1 ≤ ((k + 1 : ℕ) : ℝ) * baseGap P π := by
        nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 (le_of_not_ge hh))]
      rw [min_eq_left hge, show r = 1 by exact min_eq_left (le_of_not_ge hh), mul_one, min_eq_left hn]
  rw [hmin]
  calc
    _ ≤ 2 * (1 - t ^ (k + 1)) * V := by
      rw [htr]
      exact mul_le_mul_of_nonneg_right (reciprocal_bernoulli (k + 1) hr₀ hr₁) hV
    _ ≤ _ := by linarith only [hcov]

end AdjacentBlockProof

namespace AdjacentBlockProof

private lemma expect_add {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w + G w) = pathExpect P π F + pathExpect P π G := by
  simp only [pathExpect, mul_add, Finset.sum_add_distrib]

private lemma expect_sub {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w - G w) = pathExpect P π F - pathExpect P π G := by
  simp only [pathExpect, mul_sub, Finset.sum_sub_distrib]

private lemma expect_scale {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ) (a : ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => a * F w) = a * pathExpect P π F := by
  rw [pathExpect, pathExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

private lemma expect_cauchy {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w * G w) ^ 2 ≤
      pathExpect P π (fun w => F w ^ 2) * pathExpect P π (fun w => G w ^ 2) := by
  let s (w : OMA.S_arxiv_2609_27836.Path m k) := Real.sqrt (pathWeight P π w)
  have hs (w : OMA.S_arxiv_2609_27836.Path m k) : s w ^ 2 = pathWeight P π w :=
    Real.sq_sqrt (pathWeight_nonneg hP w)
  have hp : (∑ w, (s w * F w) * (s w * G w)) = pathExpect P π (fun w => F w * G w) := by
    unfold pathExpect
    exact Finset.sum_congr rfl fun w _ => by rw [← hs w]; ring
  have hq (J : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
      (∑ w, (s w * J w) ^ 2) = pathExpect P π (fun w => J w ^ 2) := by
    unfold pathExpect
    exact Finset.sum_congr rfl fun w _ => by rw [mul_pow, hs w]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun w => s w * F w) (fun w => s w * G w)
  rwa [hp, hq F, hq G] at hc

private lemma endpoint_cauchy {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) (g : Fin m → ℝ) :
    4 * pair π (startMean P F) g ^ 2 ≤ pathExpect P π (fun w => F w ^ 2) *
      (2 * (pair π g g + pair π g ((P ^ k) *ᵥ g))) := by
  let Z (w : OMA.S_arxiv_2609_27836.Path m k) := g (w 0) + g (w (Fin.last k))
  have hprod : pathExpect P π (fun w => F w * Z w) = 2 * pair π (startMean P F) g := by
    simp only [Z, mul_add, expect_add, endpoint_start, endpoint_end hP F hF, pair]
    ring
  have hl : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k => g (w 0) ^ 2) = pair π g g := by
    have hx := pair_endpoints (P := P) (π := π) k (fun i => g i ^ 2) (fun _ => 1)
    rw [power_mulVec_one hP] at hx
    simpa [pair, pow_two, mul_assoc] using hx
  have hr : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k =>
      g (w (Fin.last k)) ^ 2) = pair π g g := by
    rw [← hl]
    unfold pathExpect
    rw [← Equiv.sum_comp revPath]
    simp_rw [pathWeight_rev hP]
    simp only [revPath, Equiv.coe_fn_mk, Fin.rev_last]
  have hh : pathExpect P π (fun w => Z w ^ 2) = 2 * (pair π g g + pair π g ((P ^ k) *ᵥ g)) := by
    calc
      _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k =>
          g (w 0) ^ 2 + g (w (Fin.last k)) ^ 2 + 2 * (g (w 0) * g (w (Fin.last k)))) := by
        congr 1
        funext w
        dsimp [Z]
        ring
      _ = _ := by
        rw [expect_add, expect_add, expect_scale, hl, hr, pair_endpoints]
        change pair π g g + pair π g g + 2 * pair π g ((P ^ k) *ᵥ g) = _
        ring
  have hc := expect_cauchy hP F Z
  rw [hprod, hh] at hc
  nlinarith only [hc]

private lemma second_moments {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) :
    pathExpect P π (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) =
      2 * (pathExpect P π (fun w => F w ^ 2) - pair π (startMean P F) (P *ᵥ startMean P F)) := by
  have hconst : startMean (k := k) P (fun _ => 1) = fun _ => 1 := funext (startMean_one hP)
  have hl := blocks_cross hP (fun w => F w ^ 2) (fun _ => 1) (fun w => by rw [hF])
  simp only [mul_one, hconst, mulVec_one hP] at hl
  have hr := blocks_cross hP (fun _ => 1) (fun w => F w ^ 2) (fun _ => rfl)
  simp only [one_mul, hconst, mul_one] at hr
  rw [stationary_action hP] at hr
  have hm := endpoint_start P π (fun w => F w ^ 2) (fun _ => 1)
  simp only [mul_one] at hm
  calc
    _ = pathExpect P π (fun w => F (firstBlock w) ^ 2 + F (secondBlock w) ^ 2 -
        2 * (F (firstBlock w) * F (secondBlock w))) := by
      congr 1
      funext w
      ring
    _ = _ := by
      rw [expect_sub, expect_add, expect_scale, hl, hr, ← hm, blocks_cross hP F F hF]
      change pathExpect P π (fun w => F w ^ 2) + pathExpect P π (fun w => F w ^ 2) -
        2 * pair π (startMean P F) (P *ᵥ startMean P F) = _
      ring

end AdjacentBlockProof

open AdjacentBlockProof in
/-- Xiang and Zhang, Lemma 3.1, with the constant weakened to one quarter.
Source: https://arxiv.org/html/2609.27836v3#S3.Thmtheorem1 -/
theorem result : OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.H1 := by
  intro m n P π _ hn hP f
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let F (w : OMA.S_arxiv_2609_27836.Path m k) := f (occupation w)
  let μ := pathExpect P π F
  let H (w : OMA.S_arxiv_2609_27836.Path m k) := F w - μ
  let V := pathExpect P π (fun w => H w ^ 2)
  have hV : 0 ≤ V := Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)
  have hvar : windowVariance (k + 1) P π f = V := by
    unfold windowVariance variance
    have hμ : ∑ w : OMA.S_arxiv_2609_27836.Path m (k + 1), pathWeight P π w *
        f (occupation (fun i => w i.castSucc)) = μ := pathExpect_init hP F
    rw [hμ]
    exact pathExpect_init hP (fun w => H w ^ 2)
  change min 1 (((k + 1 : ℕ) : ℝ) * baseGap P π) * windowVariance (k + 1) P π f ≤
    4 * (pathExpect P π (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) / 2)
  rw [hvar]
  by_cases hg : 0 < baseGap P π
  · have hh : ∀ w, H (revPath w) = H w := by
      intro w
      change f (occupation (fun i => w i.rev)) - μ = f (occupation w) - μ
      rw [occupation_rev]
    have hcenter : pathExpect P π H = 0 := by
      unfold H
      rw [expect_sub]
      change μ - pathExpect P π (fun _ : OMA.S_arxiv_2609_27836.Path m k => μ) = 0
      simp [pathExpect, ← Finset.sum_mul, mass_one hP]
    have hmean : ∑ i, π i * startMean P H i = 0 := by
      have h₁ := endpoint_start P π H (fun _ => 1)
      simp only [mul_one, hcenter] at h₁
      exact h₁.symm
    have HD : pathExpect P π (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) / 2 =
        V - pair π (startMean P H) (P *ᵥ startMean P H) := by
      have hdiff : (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) =
          fun w => (H (firstBlock w) - H (secondBlock w)) ^ 2 := by
        funext w
        dsimp [H]
        ring
      rw [hdiff, second_moments hP H hh]
      change 2 * (V - _) / 2 = _
      ring
    rw [HD]
    exact separation_of_moments hP hg _ hmean V hV (endpoint_cauchy hP H hh)
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ hV) ?_
    · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hg))
    · exact mul_nonneg (by norm_num) (div_nonneg
        (Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)) (by norm_num))

end Child0

-- Adapted from proofs/arxiv-2609.27836.R1.H1.R1.H1.R1.H2.lean.
namespace Child1

-- Step arxiv-2609.27836.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2609.27836.R1.H1.R1.H1.R1
-- Credit: @zepedroc
-- H2 := ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →     ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),     1 ≤ 2 * (m : ℝ) * π v →     let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)     let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w     let c := ∑ w, p w * f (K w)     let B := 3 * (m : ℝ) / baseGap P π     (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then pathWeight P π w * (f (K w) - c) ^ 2 else 0) ≤       (60 * B ^ 2 + 4 * (n : ℝ) * B) * windowEnergy n P π f

/-! Finite-path proof of the centered anchor-free estimate. -/

open scoped BigOperators Matrix Classical Topology
open OMA.S_arxiv_2609_27836

namespace AnchorFreeProof

-- Base-gap positivity and path marginals follow the reduction by @zepedroc.
-- The path extensions also follow @claudevsmith-coder and the sibling proof by @sashaMSU.

private def baseEnergy₂ {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2

private lemma stationary {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma baseEnergy₂_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) : 0 ≤ baseEnergy₂ P π f :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)

private lemma variance_le_center {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∑ i, p i = 1) (c : ℝ) : variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  let μ := ∑ i, p i * f i
  have hzero : ∑ i, p i * (f i - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hshift :
      ∑ i, p i * (f i - c) ^ 2 = variance p f + (μ - c) ^ 2 := by
    calc
      _ = ∑ i, (p i * (f i - μ) ^ 2 +
          p i * (f i - μ) * (2 * (μ - c)) + p i * (μ - c) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, hp, zero_mul,
          add_zero, one_mul, variance, μ]
  rw [hshift]
  linarith [sq_nonneg (μ - c)]


private lemma edge_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {i j : Fin m} (hij : 0 < P i j)
    (f : Fin m → ℝ) : (f i - f j) ^ 2 ≤ (π i * P i j)⁻¹ * baseEnergy₂ P π f := by
  have hnonneg (x y : Fin m) : 0 ≤ π x * P x y * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (hP.1 x).le (hP.2.2.1 x y)) (sq_nonneg _)
  have hb : π i * P i j * (f i - f j) ^ 2 ≤ baseEnergy₂ P π f :=
    (Finset.single_le_sum (fun y _ => hnonneg i y) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnonneg x y)
        (Finset.mem_univ i))
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos (hP.1 i) hij), mul_comm]
  exact hb

private lemma pow_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) (i j : Fin m) (hij : 0 < (P ^ k) i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ, (f i - f j) ^ 2 ≤ C * baseEnergy₂ P π f := by
  induction k generalizing i j with
  | zero =>
    have heq : i = j := by
      by_contra hne
      simp [hne] at hij
    subst j
    exact ⟨1, one_pos, fun f => by simpa using baseEnergy₂_nonneg hP f⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hij
    have hpos : ∃ x, 0 < (P ^ k) i x * P x j := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos fun x _ => h x)) hij
    obtain ⟨x, hx⟩ := hpos
    have hik : 0 < (P ^ k) i x :=
      pos_of_mul_pos_left hx (hP.2.2.1 x j)
    have hxj : 0 < P x j := pos_of_mul_pos_right hx hik.le
    obtain ⟨C, hC, hbound⟩ := ih i x hik
    let c := (π x * P x j)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos (hP.1 x) hxj)
    refine ⟨2 * (C + c), by positivity, fun f => ?_⟩
    calc
      (f i - f j) ^ 2 ≤ 2 * ((f i - f x) ^ 2 + (f x - f j) ^ 2) := by
        nlinarith [sq_nonneg (f i - 2 * f x + f j)]
      _ ≤ 2 * (C * baseEnergy₂ P π f + c * baseEnergy₂ P π f) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hbound f) (edge_bound hP hxj f)) (by norm_num)
      _ = 2 * (C + c) * baseEnergy₂ P π f := by ring

private lemma baseGap_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < baseGap P π := by
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  let f₀ : Fin m → ℝ := fun i => if i = z then 1 else 0
  have ho : o ≠ z := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hex : 0 < variance π f₀ := by
    let μ := ∑ i, π i * f₀ i
    change 0 < ∑ i, π i * (f₀ i - μ) ^ 2
    have hterm (i : Fin m) (hi : f₀ i ≠ μ) :
        0 < ∑ j, π j * (f₀ j - μ) ^ 2 :=
      (mul_pos (hP.1 i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hP.1 j).le (sq_nonneg (f₀ j - μ)))
          (Finset.mem_univ i))
    by_cases hz : f₀ z = μ
    · apply hterm o
      rw [← hz]
      simp [f₀, ho]
    · exact hterm z hz
  have hpaths (i : Fin m) : ∃ C : ℝ, 0 < C ∧
      ∀ f : Fin m → ℝ, (f i - f z) ^ 2 ≤ C * baseEnergy₂ P π f := by
    obtain ⟨k, hk⟩ := hP.2.2.2.2.2 i z
    exact pow_bound hP k i z hk
  choose C hC hbound using hpaths
  let K := ∑ i, π i * C i
  have hK : 0 < K :=
    (mul_pos (hP.1 z) (hC z)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hP.1 i).le (hC i).le) (Finset.mem_univ z))
  have hvar (f : Fin m → ℝ) : variance π f ≤ K * baseEnergy₂ P π f := by
    refine (variance_le_center hP.2.1 (f z)).trans ?_
    rw [show K * baseEnergy₂ P π f = ∑ i, π i * C i * baseEnergy₂ P π f
      from Finset.sum_mul _ _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound i f) (hP.1 i).le
  have hlow : 1 / (2 * K) ≤ baseGap P π := by
    unfold baseGap
    refine le_csInf ?_ ?_
    · exact ⟨_, f₀, hex, rfl⟩
    · rintro a ⟨f, hf, rfl⟩
      change 1 / (2 * K) ≤ baseEnergy₂ P π f / (2 * variance π f)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hvar f]
  exact (by positivity : 0 < 1 / (2 * K)).trans_le hlow


-- Adapted from the energy identity in the sibling H1 proof by @sashaMSU.
private def pair {m : ℕ} (π x y : Fin m → ℝ) : ℝ := ∑ i, π i * x i * y i

private lemma energy_pair {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (x : Fin m → ℝ) :
    (∑ i, ∑ j, π i * P i j * (x i - x j) ^ 2) =
      2 * (pair π x x - pair π x (P *ᵥ x)) := by
  have partL (i : Fin m) : ∑ j, π i * P i j * (x i * x i) = π i * x i * x i := by
    calc
      _ = ∑ j, P i j * (π i * x i * x i) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1 i, one_mul]
  have partR : (∑ i, ∑ j, π i * P i j * (x j * x j)) = pair π x x := by
    rw [Finset.sum_comm]
    unfold pair
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, stationary hP j, mul_assoc]
  have partCross (i : Fin m) : (∑ j, π i * P i j * (x i * x j)) = π i * x i * (P *ᵥ x) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (∑ i, ∑ j, (π i * P i j * (x i * x i) + π i * P i j * (x j * x j) -
        2 * (π i * P i j * (x i * x j)))) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, partL, partCross]
      rw [partR]
      change pair π x x + pair π x x - 2 * pair π x (P *ᵥ x) = _
      ring

private lemma base_poincare {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (g : Fin m → ℝ) :
    baseGap P π * variance π g ≤ pair π g g - pair π g (P *ᵥ g) := by
  have henergy := energy_pair hP g
  change baseEnergy₂ P π g = _ at henergy
  have hnon := baseEnergy₂_nonneg hP g
  have hvar : 0 ≤ variance π g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP.1 i).le (sq_nonneg _)
  rcases hvar.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    linarith
  have hgap : baseGap P π ≤ baseEnergy₂ P π g / (2 * variance π g) := by
    unfold baseGap
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro a ⟨x, hx, rfl⟩
      exact div_nonneg (baseEnergy₂_nonneg hP x) (by positivity)
    · exact ⟨g, hp, rfl⟩
  have hb := (le_div_iff₀ (by positivity : 0 < 2 * variance π g)).mp hgap
  linarith

private lemma variance_eval {m : ℕ} {π g : Fin m → ℝ} (hπ : ∀ i, 0 < π i)
    {v y : Fin m} (hv : g v = 0) (hy : y ≠ v) :
    π y * (g y * g y) ≤ (1 + π y / π v) * variance π g := by
  classical
  let c := ∑ i, π i * g i
  let term (i : Fin m) := π i * (g i - c) ^ 2
  have ht (i : Fin m) : 0 ≤ term i := mul_nonneg (hπ i).le (sq_nonneg _)
  have hsum : term y + term v ≤ variance π g := by
    have hsub : ({y,v} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := term) hsub (fun i _ _ => ht i)
    simpa [hy, variance, term, c] using hs
  have htwo :
      (π y + π v) * (term y + term v) - π v * (π y * (g y * g y)) =
        (π y * (g y - c) - π v * c) ^ 2 := by
    simp only [term, hv, zero_sub]
    ring
  have hh := mul_le_mul_of_nonneg_left hsum (add_nonneg (hπ y).le (hπ v).le)
  have h' : π v * (π y * (g y * g y)) ≤ (π y + π v) * variance π g := by
    linarith [sq_nonneg (π y * (g y - c) - π v * c)]
  apply le_of_mul_le_mul_left _ (hπ v)
  calc
    _ ≤ (π y + π v) * variance π g := h'
    _ = _ := by field_simp [ne_of_gt (hπ v)]; ring

-- Truncated Green columns for the chain killed on its first visit to v.
-- The diagonal bound follows the Green-kernel argument of Xiang and Zhang, Lemma 3.3.
private noncomputable def visits {m : ℕ} (P : StateKernel m) (v y : Fin m) :
    ℕ → Fin m → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x => if x = v then 0 else
      (if x = y then 1 else 0) + ∑ z, P x z * visits P v y k z

private lemma visits_anchor {m : ℕ} (P : StateKernel m) (v y : Fin m) (k : ℕ) :
    visits P v y k v = 0 := by
  cases k <;> simp [visits]

private lemma visits_succ {m : ℕ} (P : StateKernel m) (v y : Fin m) (k : ℕ) (x : Fin m) :
    visits P v y (k + 1) x = if x = v then 0 else
      (if x = y then 1 else 0) + ∑ z, P x z * visits P v y k z := rfl

private lemma visits_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (k : ℕ) (x : Fin m) :
    0 ≤ visits P v y k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [visits_succ]
    split_ifs
    · rfl
    all_goals
      exact add_nonneg (by norm_num) (Finset.sum_nonneg fun z _ =>
        mul_nonneg (hP.2.2.1 x z) (ih z))

private lemma visits_mono {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (x : Fin m) :
    Monotone fun k => visits P v y k x := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x with
  | zero => exact visits_nonneg hP v y 1 x
  | succ k ih =>
    change visits P v y (k + 1) x ≤ visits P v y (k + 1 + 1) x
    rw [visits_succ P v y (k + 1) x, visits_succ P v y k x]
    split_ifs
    · rfl
    all_goals
      exact add_le_add_right (Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)) _

private lemma visits_le_diag {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (k : ℕ) (x : Fin m) :
    visits P v y k x ≤ visits P v y k y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases hxy : x = y
    · subst x
      rfl
    by_cases hxv : x = v
    · subst x
      rw [visits_anchor]
      exact visits_nonneg hP v y _ _
    rw [visits_succ P v y k x, if_neg hxv, if_neg hxy, zero_add]
    calc
      _ ≤ ∑ z, P x z * visits P v y k y := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)
      _ = visits P v y k y := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
      _ ≤ _ := visits_mono hP v y y (Nat.le_succ k)

private lemma visits_diag_bound {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v y : Fin m) (k : ℕ) :
    visits P v y k y ≤ (1 + π y / π v) / baseGap P π := by
  have hγ := baseGap_pos hm hP
  have hπ := hP.1
  by_cases hy : y = v
  · subst y
    rw [visits_anchor]
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg (hπ v).le (hπ v).le)) hγ.le
  let g := visits P v y k
  have hg (x : Fin m) : 0 ≤ g x := visits_nonneg hP v y k x
  have hv : g v = 0 := visits_anchor P v y k
  have hstep (x : Fin m) (hx : x ≠ v) :
      g x - (P *ᵥ g) x ≤ if x = y then 1 else 0 := by
    have h := visits_mono hP v y x (Nat.le_succ k)
    change visits P v y k x ≤ visits P v y (k + 1) x at h
    rw [visits_succ, if_neg hx] at h
    exact sub_le_iff_le_add.mpr (by simpa [g, Matrix.mulVec, dotProduct] using h)
  have henergy : pair π g g - pair π g (P *ᵥ g) ≤ π y * g y := by
    unfold pair
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x, if x = y then π y * g y else 0 := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x = v
        · subst x
          simp [hv, Ne.symm hy]
        have h := mul_le_mul_of_nonneg_left (hstep x hx) (mul_nonneg (hπ x).le (hg x))
        rw [mul_sub] at h
        split_ifs with he
        · subst x
          simpa using h
        · simpa [he] using h
      _ = _ := by simp
  change g y ≤ _
  have hA : 0 ≤ 1 + π y / π v :=
    add_nonneg zero_le_one (div_nonneg (hπ y).le (hπ v).le)
  by_cases hzero : g y = 0
  · rw [hzero]
    exact div_nonneg hA hγ.le
  have hgy := lt_of_le_of_ne (hg y) (Ne.symm hzero)
  have h₁ := mul_le_mul_of_nonneg_left (variance_eval hπ hv hy) hγ.le
  have h₂ := mul_le_mul_of_nonneg_left ((base_poincare hP g).trans henergy) hA
  apply (le_div_iff₀ hγ).mpr
  apply le_of_mul_le_mul_left _ (mul_pos (hπ y) hgy)
  calc
    (π y * g y) * (g y * baseGap P π) = baseGap P π * (π y * (g y * g y)) := by ring
    _ ≤ baseGap P π * ((1 + π y / π v) * variance π g) := h₁
    _ = (1 + π y / π v) * (baseGap P π * variance π g) := by ring
    _ ≤ (1 + π y / π v) * (π y * g y) := h₂
    _ = _ := mul_comm _ _

private lemma hitting_function {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (hheavy : 1 ≤ 2 * (m : ℝ) * π v) :
    ∃ h : Fin m → ℝ, h v = 0 ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x, h x ≤ 3 * (m : ℝ) / baseGap P π) ∧
      ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y := by
  let H (k : ℕ) (x : Fin m) := ∑ y, visits P v y k x
  let B := 3 * (m : ℝ) / baseGap P π
  have hγ := baseGap_pos hm hP
  have hmono (x : Fin m) : Monotone fun k => H k x := fun _ _ hab =>
    Finset.sum_le_sum fun y _ => visits_mono hP v y x hab
  have hbound (k : ℕ) (x : Fin m) : H k x ≤ B := by
    have hp : 1 / π v ≤ 2 * (m : ℝ) := (div_le_iff₀ (hP.1 v)).mpr hheavy
    calc
      _ ≤ ∑ y, (1 + π y / π v) / baseGap P π := Finset.sum_le_sum fun y _ =>
        (visits_le_diag hP v y k x).trans (visits_diag_bound hm hP v y k)
      _ = ((m : ℝ) + 1 / π v) / baseGap P π := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, hP.2.1]
        simp
      _ ≤ B := div_le_div_of_nonneg_right (by linarith) hγ.le
  let h (x : Fin m) := ⨆ k, H k x
  have ht (x : Fin m) : Filter.Tendsto (fun k => H k x) Filter.atTop (𝓝 (h x)) :=
    tendsto_atTop_ciSup (hmono x) ⟨B, by rintro _ ⟨k, rfl⟩; exact hbound k x⟩
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (ht v)
    have hv (k : ℕ) : H k v = 0 := by simp [H, visits_anchor]
    have hlim : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 0) := tendsto_const_nhds
    simpa only [hv] using hlim
  · intro x
    exact ge_of_tendsto' (ht x) fun k =>
      Finset.sum_nonneg fun y _ => visits_nonneg hP v y k x
  · exact fun x => le_of_tendsto' (ht x) fun k => hbound k x
  · intro x hx
    have hrec (k : ℕ) : H (k + 1) x = 1 + ∑ z, P x z * H k z := by
      simp only [H, visits_succ, hx, if_false, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have hlim : Filter.Tendsto (fun k => 1 + ∑ z, P x z * H k z) Filter.atTop
        (𝓝 (1 + ∑ z, P x z * h z)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun z _ =>
        tendsto_const_nhds.mul (ht z))
    have hshift := (ht x).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hshift (by simpa only [Function.comp_def, hrec] using hlim)

private lemma pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) : 0 ≤ pathWeight P π w :=
  mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.snoc p.2 p.1) *
      F (Fin.init (Fin.snoc (α := fun _ : Fin (n + 2) => Fin m) p.2 p.1))) = _
  simp only [pathWeight_snoc, Fin.init_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ a : Fin m, (pathWeight P π w * F w) * P (w (Fin.last n)) a :=
      Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]

private lemma pathExpect_tail {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.tail w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.cons p.1 p.2) *
      F (Fin.tail (Fin.cons (α := fun _ : Fin (n + 2) => Fin m) p.1 p.2))) = _
  simp only [pathWeight_cons, Fin.tail_cons]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = (∑ a : Fin m, π a * P a (w 0)) * ((∏ i : Fin n, P (w i.castSucc) (w i.succ)) * F w) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = _ := by rw [stationary hP]; simp only [pathWeight, mul_assoc]

private def segment {m L k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (t : ℕ) (h : t + k ≤ L) : OMA.S_arxiv_2609_27836.Path m k :=
  fun i => w ⟨t + i.val, by omega⟩

private lemma segment_zero {m L : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (h : 0 + L ≤ L) :
    segment w 0 h = w := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact Nat.zero_add _

private lemma pathExpect_segment {m L k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (t : ℕ) (h : t + k ≤ L) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m L => F (segment w t h)) = pathExpect P π F := by
  induction L generalizing k t with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp only [segment_zero]
  | succ L ih =>
    cases t with
    | zero =>
      by_cases hk : k = L + 1
      · subst k
        simp only [segment_zero]
      · let h' : 0 + k ≤ L := by omega
        calc
          _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
              F (segment (Fin.init w) 0 h')) := rfl
          _ = _ := (pathExpect_init hP.2.2.2.1 _).trans (ih 0 h' F)
    | succ t =>
      let h' : t + k ≤ L := by omega
      calc
        _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
            F (segment (Fin.tail w) t h')) := by
          congr 1
          funext w
          congr 1
          funext i
          apply congrArg w
          apply Fin.ext
          dsimp [segment, Fin.tail]
          omega
        _ = _ := (pathExpect_tail hP _).trans (ih t h' F)


-- The following factorization follows the sibling H1 proof by @sashaMSU.
private def factors {m k : ℕ} (P : StateKernel m) (w : OMA.S_arxiv_2609_27836.Path m k) : ℝ :=
  ∏ i : Fin k, P (w i.castSucc) (w i.succ)

private lemma weight_append {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (u v : OMA.S_arxiv_2609_27836.Path m k) :
    pathWeight (n := (k + 1) + k) P π (Fin.append (m := k + 1) (n := k + 1) u v) =
      pathWeight P π u * P (u (Fin.last k)) (v 0) * factors P v := by
  unfold pathWeight factors
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have hu₀ : Fin.append (m := k + 1) (n := k + 1) u v 0 = u 0 :=
    Fin.append_left u v 0
  have hu (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).succ) = P (u i.castSucc) (u i.succ) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k i.castSucc).succ = Fin.castAdd (k + 1) i.succ by ext; rfl,
      Fin.append_left]
  have hb :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).succ) = P (u (Fin.last k)) (v 0) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k (Fin.last k)).succ = Fin.natAdd (k + 1) (0 : Fin (k + 1))
      by ext; simp [Fin.val_last], Fin.append_right]
  have hv (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).succ) = P (v i.castSucc) (v i.succ) := by
    rw [Fin.castSucc_natAdd, Fin.succ_natAdd, Fin.append_right, Fin.append_right]
  simp_rw [hu₀, hu, hb, hv]
  ring


-- The expectation algebra follows the sibling H1 proof by @sashaMSU.
private lemma expect_mono {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {F G : OMA.S_arxiv_2609_27836.Path m k → ℝ}
    (h : ∀ w, F w ≤ G w) : pathExpect P π F ≤ pathExpect P π G :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (pathWeight_nonneg hP w)

private lemma expect_sub {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w - G w) = pathExpect P π F - pathExpect P π G := by
  simp only [pathExpect, mul_sub, Finset.sum_sub_distrib]

private lemma expect_add {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w + G w) = pathExpect P π F + pathExpect P π G := by
  simp only [pathExpect, mul_add, Finset.sum_add_distrib]

private lemma expect_scale {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (c : ℝ) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => c * F w) = c * pathExpect P π F := by
  simp only [pathExpect, mul_left_comm _ c, ← Finset.mul_sum]

private def avoids {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m k) : Prop :=
  ∀ i, w i ≠ v

private lemma avoids_tail {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m (k + 1))
    (hw : avoids v (Fin.init w)) : avoids v (Fin.tail w) ↔ w (Fin.last (k + 1)) ≠ v := by
  constructor
  · intro ht
    exact ht (Fin.last k)
  · intro h i
    refine Fin.lastCases h (fun j => ?_) i
    exact hw j.succ

private def exits {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) : Prop :=
  avoids v (Fin.init w) ∧ w (Fin.last (k + 1)) = v

private lemma init_cons_avoids {m k : ℕ} {v a : Fin m} {z : OMA.S_arxiv_2609_27836.Path m k}
    (ha : a ≠ v) (hz : avoids v z) :
    avoids v (Fin.init (Fin.cons (α := fun _ => Fin m) a z)) := by
  intro i
  refine Fin.cases ha (fun j => ?_) i
  exact hz j.castSucc

private noncomputable def backWeight {m k : ℕ} (v : Fin m) (h : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) : ℝ :=
  if avoids v (Fin.init w) then h (w 0) else 0

private lemma backward_marginal {m k : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (hv : h v = 0)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => backWeight v h w *
      (if avoids v (Fin.tail w) then F (Fin.tail w) else 0)) =
    pathExpect P π (fun z => if avoids v z then (∑ a, P (z 0) a * h a) * F z else 0) := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  change (∑ a : Fin m, pathWeight P π (Fin.cons a z) * (backWeight v h (Fin.cons a z) *
    (if avoids v z then F z else 0))) =
      pathWeight P π z * (if avoids v z then (∑ a, P (z 0) a * h a) * F z else 0)
  by_cases hz : avoids v z
  · simp only [if_pos hz, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hb : backWeight v h (Fin.cons a z) = h a := by
      by_cases ha : a = v
      · subst a
        simp [backWeight, hv]
      · simp [backWeight, init_cons_avoids ha hz]
    rw [hb, pathWeight_cons, hP.2.2.2.2.1 a (z 0)]
    unfold pathWeight
    ring
  · simp [hz]

private lemma killed_balance {m k : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (hv : h v = 0)
    (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun z => if avoids v z then F z else 0) =
    pathExpect P π (fun w => backWeight v h w *
      (F (Fin.init w) - (if avoids v (Fin.tail w) then F (Fin.tail w) else 0))) := by
  have hinit : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (k + 1) =>
      backWeight v h w * F (Fin.init w)) =
      pathExpect P π (fun z => if avoids v z then h (z 0) * F z else 0) := by
    rw [← pathExpect_init hP.2.2.2.1 (fun z => if avoids v z then h (z 0) * F z else 0)]
    apply congrArg (pathExpect P π)
    funext w
    simp only [backWeight, ite_mul, zero_mul]
    rfl
  simp_rw [mul_sub]
  rw [expect_sub, hinit, backward_marginal hP v hv, ← expect_sub]
  congr 1
  funext z
  by_cases hz : avoids v z
  · simp only [if_pos hz, hrec (z 0) (hz 0)]
    ring
  · simp [hz]

private lemma weighted_diff {B h x y : ℝ} (hh : 0 ≤ h) (hle : h ≤ B) :
    h * (x ^ 2 - y ^ 2) ≤ (1 / 2) * x ^ 2 + 2 * B ^ 2 * (x - y) ^ 2 := by
  have hsq := mul_le_mul hle hle hh (hh.trans hle)
  have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (x - y))
  have h₁ := mul_nonneg hh (sq_nonneg (x - y))
  have h₂ := sq_nonneg (x - 2 * (h * (x - y)))
  nlinarith only [hm, h₁, h₂]

-- A backward entrance-time weight gives a one-sided killed-window inequality.
private lemma killed_window {m k : ℕ} {P : StateKernel m} {π h : Fin m → ℝ} {B : ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (hv : h v = 0) (h₀ : ∀ x, 0 ≤ h x)
    (hB : ∀ x, h x ≤ B) (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun z => if avoids v z then F z ^ 2 else 0) ≤
      4 * B ^ 2 * pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2) +
      2 * B * pathExpect P π (fun w => if exits v w then F (Fin.tail w) ^ 2 else 0) := by
  have hpoint (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) :
      backWeight v h w * (F (Fin.init w) ^ 2 -
        (if avoids v (Fin.tail w) then F (Fin.tail w) ^ 2 else 0)) ≤
      (1 / 2) * (if avoids v (Fin.init w) then F (Fin.init w) ^ 2 else 0) +
        2 * B ^ 2 * (F (Fin.init w) - F (Fin.tail w)) ^ 2 +
        B * (if exits v w then F (Fin.tail w) ^ 2 else 0) := by
    by_cases hw : avoids v (Fin.init w)
    · have hdiff := weighted_diff (x := F (Fin.init w)) (y := F (Fin.tail w))
        (h₀ (w 0)) (hB (w 0))
      by_cases hl : w (Fin.last (k + 1)) = v
      · have ht : ¬ avoids v (Fin.tail w) := fun ht => (avoids_tail v w hw).mp ht hl
        simp only [backWeight, exits, hw, hl, ht, if_true, if_false, and_self, sub_zero]
        have he := mul_le_mul_of_nonneg_right (hB (w 0)) (sq_nonneg (F (Fin.tail w)))
        linarith
      · have ht := (avoids_tail v w hw).mpr hl
        simpa [backWeight, exits, hw, ht, hl] using hdiff
    · simp [backWeight, exits, hw]
      positivity
  have he := expect_mono hP hpoint
  rw [← killed_balance hP v hv hrec (fun z => F z ^ 2)] at he
  simp only [expect_add, expect_scale] at he
  rw [pathExpect_init hP.2.2.2.1 (fun z => if avoids v z then F z ^ 2 else 0)] at he
  linarith

private noncomputable def root {m : ℕ} (v : Fin m) (x : Fin m) : ℝ :=
  if x = v then 1 else 0

-- Adapted from the path mass identity in the reduction by @zepedroc.
private lemma root_mass {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    pathExpect (n := k) P (root v) (fun _ => 1) = 1 := by
  induction k with
  | zero =>
    simp only [pathExpect, pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact ((Equiv.funUnique (Fin 1) (Fin m)).sum_comp (root v)).trans (by simp [root])
  | succ k ih => exact (pathExpect_init hP.2.2.2.1 (fun _ => 1)).trans ih

private lemma root_jensen {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) (a : ℝ) :
    (a - pathExpect P (root v) F) ^ 2 ≤ pathExpect P (root v) (fun z => (a - F z) ^ 2) := by
  let c := pathExpect P (root v) F
  have hnon (z : OMA.S_arxiv_2609_27836.Path m k) : 0 ≤ pathWeight P (root v) z :=
    mul_nonneg (by simp [root]; split_ifs <;> norm_num)
      (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)
  have hs : 0 ≤ pathExpect P (root v) (fun z => ((a - F z) - (a - c)) ^ 2) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hnon z) (sq_nonneg _)
  have hid (z : OMA.S_arxiv_2609_27836.Path m k) :
      ((a - F z) - (a - c)) ^ 2 = (a - F z) ^ 2 -
        (2 * (a - c) * (a - F z) - (a - c) ^ 2 * 1) := by ring
  simp_rw [hid, expect_sub, expect_scale, root_mass hP v] at hs
  have ha : pathExpect (n := k) P (root v) (fun _ => a) = a := by
    rw [show (fun _ : OMA.S_arxiv_2609_27836.Path m k => a) = fun _ => a * 1 by
      funext; ring, expect_scale, root_mass hP v, mul_one]
  rw [expect_sub, ha] at hs
  change (a - c) ^ 2 ≤ _
  change 0 ≤ _ - (2 * (a - c) * (a - c) - (a - c) ^ 2 * 1) at hs
  nlinarith only [hs]

-- The append reindexing follows KLowH1Proof.lean by @zepedroc.
private def joinEquiv {m k : ℕ} :
    OMA.S_arxiv_2609_27836.Path m k × OMA.S_arxiv_2609_27836.Path m k ≃
      OMA.S_arxiv_2609_27836.Path m (k + 1 + k) :=
  (Equiv.sumArrowEquivProdArrow (Fin (k + 1)) (Fin (k + 1)) (Fin m)).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl _))

private lemma joinEquiv_apply {m k : ℕ} (u z : OMA.S_arxiv_2609_27836.Path m k) :
    joinEquiv (u, z) = Fin.append u z := by
  funext i
  refine Fin.addCases (m := k+1) (n := k+1) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, ← finSumFinEquiv_apply_left]
    show (Equiv.sumArrowEquivProdArrow _ _ _).symm (u, z)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = u j
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [Fin.append_right, ← finSumFinEquiv_apply_right]
    show (Equiv.sumArrowEquivProdArrow _ _ _).symm (u, z)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = z j
    rw [Equiv.symm_apply_apply]
    rfl

private def longExit {m k : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) : Prop :=
  avoids v (segment (k := k) w 0 (by omega)) ∧ w ⟨k + 1, by omega⟩ = v

private def suffixValue {m k : ℕ} (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) (j : ℕ) : ℝ :=
  if h : j + 1 + k ≤ k + 1 + k then F (segment w (j + 1) h) else 0

private lemma append_exit {m k : ℕ} (v : Fin m) (u z : OMA.S_arxiv_2609_27836.Path m k) :
    longExit (k := k) v (Fin.append (m := k+1) (n := k+1) u z) ↔ avoids v u ∧ z 0 = v := by
  have hpre : segment (k := k)
      (Fin.append (m := k+1) (n := k+1) u z : OMA.S_arxiv_2609_27836.Path m (k+1+k))
      0 (by change 0 + k ≤ k + 1 + k; omega) = u := by
    funext i
    calc
      _ = Fin.append u z (i.castAdd (k + 1)) := by
        apply congrArg (Fin.append (m := k+1) (n := k+1) u z)
        exact Fin.ext (Nat.zero_add _)
      _ = u i := Fin.append_left u z i
  have ha : Fin.append (m := k+1) (n := k+1) u z ⟨k+1, by omega⟩ =
    z 0 := Fin.append_right u z 0
  unfold longExit
  rw [hpre, ha]

private def nextWindow {m k : ℕ} (u : OMA.S_arxiv_2609_27836.Path m k) (a : Fin m) :
    OMA.S_arxiv_2609_27836.Path m k :=
  Fin.tail (Fin.snoc (α := fun _ : Fin (k + 2) => Fin m) u a)

private lemma append_values {m k : ℕ} (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (u z : OMA.S_arxiv_2609_27836.Path m k) :
    suffixValue F (Fin.append (m := k+1) (n := k+1) u z) 0 = F (nextWindow u (z 0)) ∧
      suffixValue F (Fin.append (m := k+1) (n := k+1) u z) k = F z := by
  constructor
  · simp only [suffixValue, dif_pos (show 0 + 1 + k ≤ k + 1 + k by omega)]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.append (m := k+1) (n := k+1) u z ⟨1 + k, by omega⟩ =
        Fin.snoc (α := fun _ : Fin (k+2) => Fin m) u (z 0) (Fin.last (k + 1))
      rw [Fin.snoc_last]
      convert Fin.append_right u z (0 : Fin (k+1)) using 2
      exact Fin.ext (by simp; omega)
    · change Fin.append (m := k+1) (n := k+1) u z ⟨1 + j.val, by omega⟩ =
        Fin.snoc (α := fun _ : Fin (k+2) => Fin m) u (z 0) j.castSucc.succ
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      convert Fin.append_left u z j.succ using 2
      exact Fin.ext (by simp; omega)
  · simp only [suffixValue, dif_pos (le_refl _)]
    congr 1
    funext i
    exact Fin.append_right u z i

private lemma exit_boundary_jensen {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π
      (fun w => if exits v w then (F (Fin.tail w) - pathExpect P (root v) F) ^ 2 else 0) ≤
    pathExpect P π (fun w => if longExit v w then
      (suffixValue F w 0 - suffixValue F w k) ^ 2 else 0) := by
  let c := pathExpect P (root v) F
  let a (u : OMA.S_arxiv_2609_27836.Path m k) := F (nextWindow u v)
  have hleft : pathExpect P π (fun w => if exits v w then (F (Fin.tail w) - c) ^ 2 else 0) =
      ∑ u, if avoids v u then pathWeight P π u * P (u (Fin.last k)) v * (a u - c) ^ 2 else 0 := by
    unfold pathExpect
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    change (∑ x : Fin m, pathWeight (n := k+1) P π (Fin.snoc u x) *
      (if exits (k := k) v (Fin.snoc u x) then (F (nextWindow u x) - c) ^ 2 else 0)) = _
    by_cases hu : avoids v u
    · simp only [exits, Fin.snoc_last, Fin.init_snoc, hu, true_and, if_true,
        pathWeight_snoc, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, a, c]
    · simp [exits, hu]
  change _ ≤ _
  rw [hleft]
  unfold pathExpect
  rw [← (joinEquiv (m := m) (k := k)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro u _
  change _ ≤ ∑ z, pathWeight P π (joinEquiv (u, z)) *
    (if longExit v (joinEquiv (u, z)) then
      (suffixValue F (joinEquiv (u, z)) 0 - suffixValue F (joinEquiv (u, z)) k) ^ 2 else 0)
  simp only [joinEquiv_apply, append_exit, append_values]
  by_cases hu : avoids v u
  · simp only [hu, true_and, if_true]
    refine (mul_le_mul_of_nonneg_left (root_jensen hP v F (a u))
      (mul_nonneg (pathWeight_nonneg hP u) (hP.2.2.1 _ _))).trans_eq ?_
    unfold pathExpect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [weight_append P π u z]
    by_cases hz : z 0 = v
    · simp only [hz, a, if_true, pathWeight, root, factors, mul_assoc,
        one_mul]
    · simp [hz, root, pathWeight]
  · simp [hu]

private def firstAnchorAt {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m k)
    (q : ℕ) : Prop :=
  ∃ i : Fin (k + 1), i.val = q ∧ w i = v ∧ ∀ j : Fin (k + 1), j.val < q → w j ≠ v

private lemma firstAnchor_unique {m k q r : ℕ} {v : Fin m}
    {w : OMA.S_arxiv_2609_27836.Path m k}
    (hq : firstAnchorAt v w q) (hr : firstAnchorAt v w r) : q = r := by
  obtain ⟨i, hi, hvi, hqi⟩ := hq
  obtain ⟨j, hj, hvj, hrj⟩ := hr
  rcases lt_trichotomy q r with h | h | h
  · exact (hrj i (hi ▸ h) hvi).elim
  · exact h
  · exact (hqi j (hj ▸ h) hvj).elim

-- The exit edge is extended to the right as in Xiang and Zhang, Lemma 4.5.
-- For each translated edge the first anchor lies at a different index.
private lemma exit_boundary_energy {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => if longExit v w then
      (suffixValue F w 0 - suffixValue F w k) ^ 2 else 0) ≤
      (k : ℝ) * pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2) := by
  let d (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) :=
    (F (Fin.init w) - F (Fin.tail w)) ^ 2
  let J (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) (j : ℕ) :=
    if longExit v w then (suffixValue F w (j + 1) - suffixValue F w j) ^ 2 else 0
  let G (j : ℕ) (s : OMA.S_arxiv_2609_27836.Path m (k + 1)) :=
    if firstAnchorAt v s (k - j) then d s else 0
  have hpoint (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) :
      (if longExit v w then (suffixValue F w 0 - suffixValue F w k) ^ 2 else 0) ≤
        (k : ℝ) * ∑ j ∈ Finset.range k, J w j := by
    by_cases hw : longExit v w
    · have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
        (fun j => suffixValue F w (j + 1) - suffixValue F w j) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      rw [Finset.sum_range_sub, mul_comm] at h
      simp only [hw, if_true, J]
      nlinarith only [h]
    · simp [hw, J]
  have htrace (j : ℕ) (hj : j < k) :
      pathExpect P π (fun w => J w j) ≤ pathExpect P π (G j) := by
    let b : j + 1 + (k + 1) ≤ k + 1 + k := by omega
    rw [← pathExpect_segment hP (j + 1) b (G j)]
    apply expect_mono hP
    intro w
    let s := segment w (j + 1) b
    have hs (hw : longExit v w) : firstAnchorAt v s (k - j) := by
      refine ⟨⟨k-j, by omega⟩, rfl, ?_, ?_⟩
      · change w ⟨j+1+(k-j), by omega⟩ = v
        convert hw.2 using 2
        exact Fin.ext (by dsimp; omega)
      · intro i hi
        have hpre := hw.1 ⟨j+1+i.val, by omega⟩
        simpa [s, segment] using hpre
    have hinit : segment (k := k) w (j + 1) (by omega) = Fin.init s := by
      funext i
      rfl
    have htail : segment (k := k) w (j + 1 + 1) (by omega) = Fin.tail s := by
      funext i
      apply congrArg w
      exact Fin.ext (by simp; omega)
    change J w j ≤ G j s
    by_cases hw : longExit v w
    · simp only [J, G, hw, hs hw, if_true, suffixValue,
        dif_pos (show j + 1 + k ≤ k + 1 + k by omega),
        dif_pos (show j + 1 + 1 + k ≤ k + 1 + k by omega), hinit, htail, d]
      nlinarith
    · simp only [J, G, if_neg hw]
      split_ifs <;> positivity
  have hdisjoint (s : OMA.S_arxiv_2609_27836.Path m (k + 1)) :
      (∑ j ∈ Finset.range k, G j s) ≤ d s := by
    by_cases hs : ∃ j ∈ Finset.range k, firstAnchorAt v s (k-j)
    · obtain ⟨j, hj, hja⟩ := hs
      rw [Finset.sum_eq_single j]
      · simp [G, hja]
      · intro l hl hlj
        have hn : ¬ firstAnchorAt v s (k-l) := by
          intro ha
          have he := firstAnchor_unique hja ha
          simp only [Finset.mem_range] at hj hl
          exact hlj (by omega)
        simp [G, hn]
      · exact fun hn => (hn hj).elim
    · have hz : (∑ j ∈ Finset.range k, G j s) = 0 := by
        exact Finset.sum_eq_zero fun j hj => if_neg (fun ha => hs ⟨j, hj, ha⟩)
      rw [hz]
      exact sq_nonneg _
  have hsum {l : ℕ} (g : ℕ → OMA.S_arxiv_2609_27836.Path m l → ℝ) :
      pathExpect P π (fun w => ∑ j ∈ Finset.range k, g j w) =
        ∑ j ∈ Finset.range k, pathExpect P π (g j) := by
    unfold pathExpect
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  calc
    _ ≤ pathExpect P π (fun w => (k : ℝ) * ∑ j ∈ Finset.range k, J w j) :=
      expect_mono hP hpoint
    _ = (k : ℝ) * ∑ j ∈ Finset.range k, pathExpect P π (fun w => J w j) := by
      rw [expect_scale, hsum]
    _ ≤ (k : ℝ) * ∑ j ∈ Finset.range k, pathExpect P π (G j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => htrace j (Finset.mem_range.mp hj))
        (Nat.cast_nonneg k)
    _ ≤ _ := by
      rw [← hsum]
      exact mul_le_mul_of_nonneg_left (expect_mono hP hdisjoint) (Nat.cast_nonneg k)

private lemma avoids_occupation {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m k) :
    occupation w v = 0 ↔ avoids v w := by
  simp [occupation, avoids, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

end AnchorFreeProof

open AnchorFreeProof in
theorem result : OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.H2 := by
  intro m n P π hm hn hP f v hheavy
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  dsimp only
  let F (z : OMA.S_arxiv_2609_27836.Path m k) := f (occupation z)
  let c := pathExpect P (root v) F
  let B := 3 * (m : ℝ) / baseGap P π
  let E := windowEnergy (k + 1) P π f
  obtain ⟨h, hv, h₀, hB, hrec⟩ := hitting_function hm hP v hheavy
  have hc : (∑ w : OMA.S_arxiv_2609_27836.Path m (k + 1),
      pathWeight P (root v) w * f (occupation (Fin.init w))) = c :=
    pathExpect_init hP.2.2.2.1 F
  change (∑ w, if occupation (Fin.init w) v = 0 then pathWeight P π w *
      (F (Fin.init w) - ∑ z : OMA.S_arxiv_2609_27836.Path m (k + 1),
        pathWeight P (root v) z * f (occupation (Fin.init z))) ^ 2 else 0) ≤
      (60 * B ^ 2 + 4 * ((k + 1 : ℕ) : ℝ) * B) * E
  rw [hc]
  simp only [avoids_occupation]
  have hmain : (∑ w : OMA.S_arxiv_2609_27836.Path m (k + 1), if avoids v (Fin.init w) then
      pathWeight P π w * (F (Fin.init w) - c) ^ 2 else 0) =
      pathExpect P π (fun w => if avoids v (Fin.init w) then (F (Fin.init w) - c) ^ 2 else 0) := by
    unfold pathExpect
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : avoids v (Fin.init w) <;> simp [hw]
  rw [hmain, pathExpect_init hP.2.2.2.1 (fun z => if avoids v z then (F z - c) ^ 2 else 0)]
  have hkill := killed_window hP v hv h₀ hB hrec (fun w => F w - c)
  have hE : pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2) = 2 * E := by
    let D := pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2)
    change D = 2 * (D / 2)
    ring
  have hdiff (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) :
      ((F (Fin.init w) - c) - (F (Fin.tail w) - c)) ^ 2 =
        (F (Fin.init w) - F (Fin.tail w)) ^ 2 := by ring
  simp only [hdiff, hE] at hkill
  have hex := (exit_boundary_jensen hP v F).trans (exit_boundary_energy hP v F)
  rw [hE] at hex
  have hB₀ : 0 ≤ B := div_nonneg (by positivity) (baseGap_pos hm hP).le
  have hE₀ : 0 ≤ E := by
    unfold E windowEnergy
    exact div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB₀)
  have hslack := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 52) (sq_nonneg B)) hE₀
  have hslack' := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB₀) hE₀
  push_cast
  linarith only [hkill, hmul, hslack, hslack']

end Child1

-- Adapted from proofs/arxiv-2609.27836.R1.H1.R1.H1.R1.H3.lean.
namespace Child2

-- Step arxiv-2609.27836.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction arxiv-2609.27836.R1.H1.R1.H1.R1
-- Credit: @zepedroc
-- H3 := ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →     ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),     1 ≤ 2 * (m : ℝ) * π v →     let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)     let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w     let c := ∑ w, p w * f (K w)     let B := 3 * (m : ℝ) / baseGap P π     (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then 0 else pathWeight P π w * (f (K w) - c) ^ 2) ≤       4 * ((n : ℝ) * B + B ^ 2) * windowEnergy n P π f +         2 * variance p (fun w => f (K w))

open scoped BigOperators
open OMA.S_arxiv_2609_27836

noncomputable section
namespace FirstAnchorProof
-- The finite Dirichlet estimates and gap positivity follow the parent reduction
-- and .oma/scratch/KLowRed.lean by @zepedroc.
private def baseEnergy₂ {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2

private lemma stationary {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma baseEnergy₂_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) : 0 ≤ baseEnergy₂ P π f :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)

private lemma variance_le_center {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∑ i, p i = 1) (c : ℝ) : variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  let μ := ∑ i, p i * f i
  have hzero : ∑ i, p i * (f i - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hshift :
      ∑ i, p i * (f i - c) ^ 2 = variance p f + (μ - c) ^ 2 := by
    calc
      _ = ∑ i, (p i * (f i - μ) ^ 2 +
          p i * (f i - μ) * (2 * (μ - c)) + p i * (μ - c) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, hp, zero_mul,
          add_zero, one_mul, variance, μ]
  rw [hshift]
  linarith [sq_nonneg (μ - c)]

private lemma edge_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {i j : Fin m} (hij : 0 < P i j)
    (f : Fin m → ℝ) : (f i - f j) ^ 2 ≤ (π i * P i j)⁻¹ * baseEnergy₂ P π f := by
  have hnonneg (x y : Fin m) : 0 ≤ π x * P x y * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (hP.1 x).le (hP.2.2.1 x y)) (sq_nonneg _)
  have hb : π i * P i j * (f i - f j) ^ 2 ≤ baseEnergy₂ P π f :=
    (Finset.single_le_sum (fun y _ => hnonneg i y) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnonneg x y)
        (Finset.mem_univ i))
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos (hP.1 i) hij), mul_comm]
  exact hb

private lemma pow_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) (i j : Fin m) (hij : 0 < (P ^ k) i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ, (f i - f j) ^ 2 ≤ C * baseEnergy₂ P π f := by
  induction k generalizing i j with
  | zero =>
    have heq : i = j := by
      by_contra hne
      simp [hne] at hij
    subst j
    exact ⟨1, one_pos, fun f => by simpa using baseEnergy₂_nonneg hP f⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hij
    have hpos : ∃ x, 0 < (P ^ k) i x * P x j := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos fun x _ => h x)) hij
    obtain ⟨x, hx⟩ := hpos
    have hik : 0 < (P ^ k) i x :=
      pos_of_mul_pos_left hx (hP.2.2.1 x j)
    have hxj : 0 < P x j := pos_of_mul_pos_right hx hik.le
    obtain ⟨C, hC, hbound⟩ := ih i x hik
    let c := (π x * P x j)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos (hP.1 x) hxj)
    refine ⟨2 * (C + c), by positivity, fun f => ?_⟩
    calc
      (f i - f j) ^ 2 ≤ 2 * ((f i - f x) ^ 2 + (f x - f j) ^ 2) := by
        nlinarith [sq_nonneg (f i - 2 * f x + f j)]
      _ ≤ 2 * (C * baseEnergy₂ P π f + c * baseEnergy₂ P π f) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hbound f) (edge_bound hP hxj f)) (by norm_num)
      _ = 2 * (C + c) * baseEnergy₂ P π f := by ring

private lemma baseGap_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < baseGap P π := by
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  let f₀ : Fin m → ℝ := fun i => if i = z then 1 else 0
  have ho : o ≠ z := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hex : 0 < variance π f₀ := by
    let μ := ∑ i, π i * f₀ i
    change 0 < ∑ i, π i * (f₀ i - μ) ^ 2
    have hterm (i : Fin m) (hi : f₀ i ≠ μ) :
        0 < ∑ j, π j * (f₀ j - μ) ^ 2 :=
      (mul_pos (hP.1 i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hP.1 j).le (sq_nonneg (f₀ j - μ)))
          (Finset.mem_univ i))
    by_cases hz : f₀ z = μ
    · apply hterm o
      rw [← hz]
      simp [f₀, ho]
    · exact hterm z hz
  have hpaths (i : Fin m) : ∃ C : ℝ, 0 < C ∧
      ∀ f : Fin m → ℝ, (f i - f z) ^ 2 ≤ C * baseEnergy₂ P π f := by
    obtain ⟨k, hk⟩ := hP.2.2.2.2.2 i z
    exact pow_bound hP k i z hk
  choose C hC hbound using hpaths
  let K := ∑ i, π i * C i
  have hK : 0 < K :=
    (mul_pos (hP.1 z) (hC z)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hP.1 i).le (hC i).le) (Finset.mem_univ z))
  have hvar (f : Fin m → ℝ) : variance π f ≤ K * baseEnergy₂ P π f := by
    refine (variance_le_center hP.2.1 (f z)).trans ?_
    rw [show K * baseEnergy₂ P π f = ∑ i, π i * C i * baseEnergy₂ P π f
      from Finset.sum_mul _ _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound i f) (hP.1 i).le
  have hlow : 1 / (2 * K) ≤ baseGap P π := by
    unfold baseGap
    refine le_csInf ?_ ?_
    · exact ⟨_, f₀, hex, rfl⟩
    · rintro a ⟨f, hf, rfl⟩
      change 1 / (2 * K) ≤ baseEnergy₂ P π f / (2 * variance π f)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hvar f]
  exact (by positivity : 0 < 1 / (2 * K)).trans_le hlow


private lemma gap_poincare {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    baseGap P π * variance π f ≤ baseEnergy₂ P π f / 2 := by
  have hv : 0 ≤ variance π f :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP.1 i).le (sq_nonneg _)
  rcases hv.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact div_nonneg (baseEnergy₂_nonneg hP f) (by norm_num)
  · have hb : baseGap P π ≤ baseEnergy₂ P π f / (2 * variance π f) := by
      unfold baseGap
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro a ⟨g, hg, rfl⟩
        exact div_nonneg (baseEnergy₂_nonneg hP g) (by positivity)
      · exact ⟨f, h, rfl⟩
    have hh := (le_div_iff₀ (show 0 < 2 * variance π f by positivity)).mp hb
    nlinarith only [hh]

-- Dirichlet form expansion adapted from energy_pair in the merged H1 proof
-- by @sashaMSU. The Rayleigh quotient argument also follows that proof.
private lemma dirichlet {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    baseEnergy₂ P π f / 2 =
      ∑ i, π i * f i * (f i - ∑ j, P i j * f j) := by
  have hL (i : Fin m) : ∑ j, π i * P i j * f i ^ 2 = π i * f i ^ 2 := by
    calc
      _ = ∑ j, P i j * (π i * f i ^ 2) := Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
  have hR : ∑ i, ∑ j, π i * P i j * f j ^ 2 = ∑ i, π i * f i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, stationary hP]
  have hh : baseEnergy₂ P π f =
      (∑ i, π i * f i ^ 2) + (∑ i, π i * f i ^ 2) -
        2 * ∑ i, π i * f i * (∑ j, P i j * f j) := by
    unfold baseEnergy₂
    simp only [Finset.mul_sum]
    nth_rw 2 [← hR]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hL i, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hh]
  simp only [mul_sub, Finset.sum_sub_distrib, pow_two, mul_assoc]
  ring

private def killed {m : ℕ} (P : StateKernel m) (v : Fin m) (g : Fin m → ℝ)
    (x : Fin m) : ℝ :=
  if x = v then 0 else ∑ y, P x y * g y

private def green {m : ℕ} (P : StateKernel m) (v y : Fin m) : ℕ → Fin m → ℝ
  | 0 => fun _ => 0
  | r + 1 => fun x => (if x = y ∧ x ≠ v then 1 else 0) + killed P v (green P v y r) x

private lemma green_anchor {m : ℕ} (P : StateKernel m) (v y : Fin m) (r : ℕ) :
    green P v y r v = 0 := by
  cases r <;> simp [green, killed]

private lemma green_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (r : ℕ) (x : Fin m) :
    0 ≤ green P v y r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [green]
    apply add_nonneg
    · split <;> norm_num
    · unfold killed
      split
      · exact le_rfl
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hP.2.2.1 _ _) (ih i)

private lemma green_mono {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (r : ℕ) (x : Fin m) :
    green P v y r x ≤ green P v y (r + 1) x := by
  induction r generalizing x with
  | zero => exact green_nonneg hP _ _ _ _
  | succ r ih =>
    rw [green, green]
    apply add_le_add_right
    unfold killed
    split
    · exact le_rfl
    · exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)

private lemma green_le_diagonal {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (r : ℕ) (x : Fin m) :
    green P v y r x ≤ green P v y r y := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    by_cases hxy : x = y
    · simp [hxy]
    by_cases hxv : x = v
    · rw [hxv, green_anchor]
      exact green_nonneg hP _ _ _ _
    have hstep : green P v y (r + 1) x = ∑ z, P x z * green P v y r z := by
      change (if x = y ∧ x ≠ v then 1 else 0) + killed P v (green P v y r) x = _
      simp [killed, hxy, hxv]
    rw [hstep]
    calc
      _ ≤ ∑ z, P x z * green P v y r y :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)
      _ = green P v y r y := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
      _ ≤ _ := green_mono hP _ _ _ _

private lemma variance_two_states {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {v y : Fin m} (hy : y ≠ v)
    (f : Fin m → ℝ) (hf : f v = 0) :
    π y * π v * (f y) ^ 2 ≤ (π y + π v) * variance π f := by
  let c := ∑ x, π x * f x
  have hsmall : π y * (f y - c) ^ 2 + π v * (f v - c) ^ 2 ≤ variance π f := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({y, v} : Finset (Fin m)) ⊆ Finset.univ from Finset.subset_univ _)
      (f := fun i => π i * (f i - c) ^ 2)
      (fun i _ _ => mul_nonneg (hP.1 i).le (sq_nonneg _))
    simpa [hy, c, variance] using h
  have hsq := sq_nonneg (π y * (f y - c) - π v * c)
  have hh := mul_le_mul_of_nonneg_left hsmall (add_nonneg (hP.1 y).le (hP.1 v).le)
  rw [hf] at hh
  nlinarith only [hh, hsq]

-- Finite Green-column version of Xiang and Zhang, Lemma 3.3.
-- Testing Poincaré on a column gives its diagonal bound using only two states.
private lemma green_diagonal_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hγ : 0 < baseGap P π) {v y : Fin m} (hy : y ≠ v)
    (r : ℕ) : green P v y r y ≤ (1 + π y / π v) / baseGap P π := by
  let g := green P v y r
  have hg (x : Fin m) : 0 ≤ g x := green_nonneg hP _ _ _ _
  have hv : g v = 0 := green_anchor _ _ _ _
  have hδ (x : Fin m) (hx : x ≠ v) :
      g x - (∑ z, P x z * g z) ≤ if x = y then 1 else 0 := by
    have h := green_mono hP v y r x
    change g x ≤ (if x = y ∧ x ≠ v then 1 else 0) + killed P v g x at h
    simp [killed, hx] at h
    linarith
  have hE : baseEnergy₂ P π g / 2 ≤ π y * g y := by
    rw [dirichlet hP]
    calc
      _ ≤ ∑ x, (if x = y then π y * g y else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x = v
        · subst x
          simp [hv, hy.symm]
        have h := mul_le_mul_of_nonneg_left (hδ x hx) (mul_nonneg (hP.1 x).le (hg x))
        by_cases hxy : x = y
        · simpa [hxy] using h
        · simpa [hxy] using h
      _ = _ := by simp
  change g y ≤ _
  rcases (hg y).eq_or_lt with hz | hp
  · rw [← hz]
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg (hP.1 y).le (hP.1 v).le)) hγ.le
  have h1 := mul_le_mul_of_nonneg_left (variance_two_states hP hy g hv) hγ.le
  have h2 := mul_le_mul_of_nonneg_left ((gap_poincare hP g).trans hE)
    (add_nonneg (hP.1 y).le (hP.1 v).le)
  have h3 : (π y * g y) * (baseGap P π * π v * g y) ≤
      (π y * g y) * (π y + π v) := by nlinarith only [h1, h2]
  have h4 := le_of_mul_le_mul_of_pos_left h3 (mul_pos (hP.1 y) hp)
  rw [le_div_iff₀ hγ, ← mul_le_mul_iff_right₀ (hP.1 v)]
  rw [mul_add, mul_one, mul_div_cancel₀ _ (hP.1 v).ne']
  nlinarith only [h4]

private def pastStep {m : ℕ} (P : StateKernel m) (v : Fin m)
    (g : Fin m → ℝ) (x : Fin m) : ℝ :=
  ∑ y, P x y * (if y = v then 0 else g y)

private def avoid {m : ℕ} (P : StateKernel m) (v : Fin m) (r : ℕ) (x : Fin m) : ℝ :=
  if x = v then 0 else ((pastStep P v)^[r] (fun _ => 1)) x

private lemma avoid_succ {m : ℕ} (P : StateKernel m) (v : Fin m) (r : ℕ) (x : Fin m) :
    avoid P v (r + 1) x = killed P v (avoid P v r) x := by
  simp only [avoid, killed, Function.iterate_succ_apply', pastStep]

private lemma sum_avoid_eq_green {m : ℕ} (P : StateKernel m) (v : Fin m) (r : ℕ) (x : Fin m) :
    ∑ s ∈ Finset.range r, avoid P v s x = ∑ y, green P v y r x := by
  induction r generalizing x with
  | zero => simp [green]
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [avoid_succ, green, Finset.sum_add_distrib]
    have hδ : (∑ y : Fin m, if x = y ∧ x ≠ v then (1 : ℝ) else 0) = avoid P v 0 x := by
      by_cases hx : x = v
      · simp [hx, avoid]
      · simp [hx, avoid]
    rw [hδ, add_comm _ (avoid P v 0 x)]
    congr 1
    by_cases hx : x = v
    · simp [killed, hx]
    simp only [killed, if_neg hx, Finset.sum_comm (s := Finset.range r), ← Finset.mul_sum, ih]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]

private lemma sum_avoid_le {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (hv : 1 ≤ 2 * (m : ℝ) * π v) (r : ℕ) (x : Fin m) :
    ∑ s ∈ Finset.range r, avoid P v s x ≤ 3 * (m : ℝ) / baseGap P π := by
  classical
  have hγ := baseGap_pos hm hP
  have hzero : green P v v r x = 0 := by
    refine le_antisymm ?_ (green_nonneg hP _ _ _ _)
    exact (green_le_diagonal hP v v r x).trans_eq (green_anchor P v v r)
  rw [sum_avoid_eq_green, ← Finset.sum_erase_add _ _ (Finset.mem_univ v), hzero, add_zero]
  calc
    _ ≤ ∑ y ∈ (Finset.univ : Finset (Fin m)).erase v, (1 + π y / π v) / baseGap P π :=
      Finset.sum_le_sum fun y hy => (green_le_diagonal hP v y r x).trans
        (green_diagonal_bound hP hγ (Finset.ne_of_mem_erase hy) r)
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      rw [div_le_div_iff_of_pos_right hγ]
      have hcard : ((Finset.univ.erase v).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset v Finset.univ)).trans_eq
          (by simp : (Finset.univ : Finset (Fin m)).card = m)
      have hmass : ∑ y ∈ Finset.univ.erase v, π y ≤ 1 := by
        rw [← hP.2.1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun y _ _ =>
          (hP.1 y).le
      have hratio : (∑ y ∈ Finset.univ.erase v, π y) / π v ≤ 2 * (m : ℝ) :=
        (div_le_iff₀ (hP.1 v)).mpr (hmass.trans hv)
      linarith only [hcard, hratio]

open scoped Classical

-- Finite path expectations and the snoc/cons identities follow the merged H1
-- proof by @sashaMSU and the parent reduction by @zepedroc. The extension
-- identities originate in the R1.H2 proof by @claudevsmith-coder.
private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.snoc p.2 p.1) *
      F (Fin.init (Fin.snoc (α := fun _ : Fin (n + 2) => Fin m) p.2 p.1))) = _
  simp only [pathWeight_snoc, Fin.init_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ a : Fin m, (pathWeight P π w * F w) * P (w (Fin.last n)) a :=
      Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]

private def segment {m L k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (t : ℕ) (h : t + k ≤ L) : OMA.S_arxiv_2609_27836.Path m k :=
  fun i => w ⟨t + i.val, by omega⟩

private lemma segment_zero {m L : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (h : 0 + L ≤ L) :
    segment w 0 h = w := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact Nat.zero_add _


private lemma expect_nonneg {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) (hF : ∀ w, 0 ≤ F w) :
    0 ≤ pathExpect P π F :=
  Finset.sum_nonneg fun w _ => mul_nonneg
    (mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)) (hF w)

private lemma expect_mono {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F G : OMA.S_arxiv_2609_27836.Path m L → ℝ)
    (h : ∀ w, F w ≤ G w) : pathExpect P π F ≤ pathExpect P π G :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w)
    (mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _))

private lemma expect_add {m L : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P π (fun w => F w + G w) = pathExpect P π F + pathExpect P π G := by
  simp only [pathExpect, mul_add, Finset.sum_add_distrib]

private lemma expect_scale {m L : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : ℝ) (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P π (fun w => a * F w) = a * pathExpect P π F := by
  simp only [pathExpect, Finset.mul_sum, mul_left_comm (pathWeight P π _) a]

private lemma expect_sum {α : Type*} {m L : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (s : Finset α) (F : α → OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P π (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, pathExpect P π (F i) := by
  simp only [pathExpect, Finset.mul_sum]
  exact Finset.sum_comm

private lemma expect_segment_zero {m L k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (h : 0 + k ≤ L) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P μ (fun w : OMA.S_arxiv_2609_27836.Path m L => F (segment w 0 h)) =
      pathExpect P μ F := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [segment_zero]
  | succ L ih =>
    by_cases hk : k = L + 1
    · subst k
      simp only [segment_zero]
    · have h' : 0 + k ≤ L := by omega
      calc
        _ = pathExpect P μ (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
            F (segment (Fin.init w) 0 h')) := rfl
        _ = _ := (pathExpect_init hrow _).trans (ih h')

private lemma expect_one {m L : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) :
    pathExpect P μ (fun _ : OMA.S_arxiv_2609_27836.Path m L => 1) = ∑ x, μ x := by
  have h := expect_segment_zero (L := L) (k := 0) P μ hrow (by omega) (fun _ => 1)
  rw [h]
  simp only [pathExpect, pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact (Equiv.funUnique (Fin 1) (Fin m)).sum_comp μ

private def prefixAvoid {m L : ℕ} (v : Fin m) (s : ℕ)
    (w : OMA.S_arxiv_2609_27836.Path m L) : Prop :=
  ∀ j : Fin (L + 1), j.val < s → w j ≠ v

private lemma prefixAvoid_succ {m L : ℕ} (v : Fin m) (s : ℕ)
    (w : OMA.S_arxiv_2609_27836.Path m (L + 1)) :
    prefixAvoid v (s + 1) w ↔ w 0 ≠ v ∧ prefixAvoid v s (Fin.tail w) := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun j hj => h j.succ (by simpa using Nat.succ_lt_succ hj)⟩
  · rintro ⟨h₀, ht⟩ j hj
    refine Fin.cases (fun _ => h₀) (fun i hi => ht i (by simpa using hi)) j hj

private lemma expect_tail_avoid {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (g : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P (fun x => π x * g x) (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
      if w 0 = v then 0 else F (Fin.tail w)) =
      pathExpect P (fun x => π x * pastStep P v g x) F := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (L + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m L,
    pathWeight P (fun x => π x * g x) (Fin.cons p.1 p.2) *
      (if (Fin.cons (α := fun _ : Fin (L + 2) => Fin m) p.1 p.2) 0 = v then 0 else
        F (Fin.tail (Fin.cons (α := fun _ : Fin (L + 2) => Fin m) p.1 p.2)))) = _
  simp only [pathWeight_cons, Fin.tail_cons, Fin.cons_zero]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [pathWeight, pastStep, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = v
  · simp [hx]
  · simp only [if_neg hx]
    rw [show π x * g x * P x (w 0) = (π x * P x (w 0)) * g x by ring,
      hP.2.2.2.2.1 x (w 0)]
    ring

private lemma expect_prefix {m L k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (s : ℕ) (h : s + k ≤ L)
    (g : Fin m → ℝ) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P (fun x => π x * g x) (fun w : OMA.S_arxiv_2609_27836.Path m L =>
      if prefixAvoid v s w then F (segment w s h) else 0) =
      pathExpect P (fun x => π x * ((pastStep P v)^[s] g) x) F := by
  induction s generalizing L g with
  | zero =>
    simp only [prefixAvoid, Nat.not_lt_zero, false_implies, implies_true, if_true,
      Function.iterate_zero, id_eq]
    exact expect_segment_zero P _ hP.2.2.2.1 h F
  | succ s ih =>
    cases L with
    | zero => omega
    | succ L =>
      have h' : s + k ≤ L := by omega
      calc
        _ = pathExpect P (fun x => π x * g x) (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
            if w 0 = v then 0 else
              if prefixAvoid v s (Fin.tail w) then F (segment (Fin.tail w) s h') else 0) := by
          congr 1
          funext w
          have hs : segment w (s + 1) h = segment (Fin.tail w) s h' := by
            funext i
            apply congrArg w
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
          simp only [prefixAvoid_succ, hs]
          by_cases h₀ : w 0 = v <;> simp [h₀]
        _ = pathExpect P (fun x => π x * ((pastStep P v)^[s] (pastStep P v g)) x) F :=
          (expect_tail_avoid hP v g _).trans (ih h' _)
        _ = _ := by simp only [Function.iterate_succ_apply]

private lemma expect_at_anchor {m L : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P μ (fun w => if w 0 = v then F w else 0) =
      μ v * pathExpect P (fun x => if x = v then 1 else 0) F := by
  unfold pathExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w 0 = v <;> simp [pathWeight, hw, mul_assoc]

private def windowStart {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) : ℝ :=
  f (occupation (fun i : Fin n => w i.castSucc))

private def windowNext {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) : ℝ :=
  f (occupation (fun i : Fin n => w i.succ))

-- The segment coordinates and window telescoping follow the parent reduction
-- by @zepedroc. Here the telescope stops at the first anchor.
private def slide {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (s : ℕ) : ℝ :=
  if h : s + n ≤ 2 * n then windowStart f (segment w s h) else 0

private lemma slide_succ {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (s : Fin n) :
    slide f w (s.val + 1) = windowNext f (segment w s.val (by omega : s.val + n ≤ 2 * n)) := by
  rw [slide, dif_pos (show s.val + 1 + n ≤ 2 * n by omega)]
  unfold windowStart windowNext
  congr 2
  funext i
  apply congrArg w
  apply Fin.ext
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

private def hitAt {m n : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (t : Fin n) : Prop :=
  prefixAvoid v t.val w ∧ w ⟨t.val, by omega⟩ = v

private def hasAnchor {m n : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) : Prop :=
  occupation (fun i : Fin n => (segment w 0 (by omega : 0 + n ≤ 2 * n)) i.castSucc) v ≠ 0

private lemma hitAt_exists {m n : ℕ} {v : Fin m}
    {w : OMA.S_arxiv_2609_27836.Path m (2 * n)} (h : hasAnchor v w) : ∃ t, hitAt v w t := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => w ⟨i.val, by omega⟩ = v)
  have he : S.Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    apply h
    unfold occupation
    have heq : (Finset.univ.filter fun i : Fin n =>
        (segment w 0 (by omega : 0 + n ≤ 2 * n)) i.castSucc = v) = S := by
      ext i
      simp [S, segment]
    rw [heq]
    simp [hz]
  let t := S.min' he
  have ht := (Finset.mem_filter.mp (Finset.min'_mem S he)).2
  refine ⟨t, ?_, ht⟩
  intro j hj hw
  let i : Fin n := ⟨j.val, by omega⟩
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  exact (not_le_of_gt (show i < t from hj)) (Finset.min'_le S i hi)

private lemma hitAt_unique {m n : ℕ} {v : Fin m}
    {w : OMA.S_arxiv_2609_27836.Path m (2 * n)} {s t : Fin n}
    (hs : hitAt v w s) (ht : hitAt v w t) : s = t := by
  have not_lt {a b : Fin n} (ha : hitAt v w a) (hb : hitAt v w b) : ¬ a < b :=
    fun h => hb.1 ⟨a.val, by omega⟩ h ha.2
  exact le_antisymm (le_of_not_gt (not_lt ht hs)) (le_of_not_gt (not_lt hs ht))

private lemma expect_first_hit {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (t : Fin n)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      if hitAt v w t then F (segment w t.val (by omega : t.val + n ≤ 2 * n)) else 0) =
      (π v * ((pastStep P v)^[t.val] (fun _ => 1)) v) *
        pathExpect P (fun x => if x = v then 1 else 0) F := by
  let h : t.val + n ≤ 2 * n := by omega
  have hpt (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (if hitAt v w t then F (segment w t.val h) else 0) =
        if prefixAvoid v t.val w then
          (if (segment w t.val h) 0 = v then F (segment w t.val h) else 0) else 0 := by
    simp only [hitAt, segment, Fin.val_zero, Nat.add_zero]
    by_cases hw : prefixAvoid v t.val w <;>
      by_cases hx : w ⟨t.val, by omega⟩ = v <;> simp [hw, hx]
  simp_rw [hpt]
  simpa only [mul_one] using
    (expect_prefix hP v t.val h (fun _ => 1) (fun z => if z 0 = v then F z else 0)).trans
      (expect_at_anchor P _ v F)

private lemma prefixAvoid_last {m L : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m L) (s : Fin (L + 1)) :
    prefixAvoid v (s.val + 1) w ↔ prefixAvoid v s.val w ∧ w s ≠ v := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h s (by omega)⟩
  · rintro ⟨h, hs⟩ j hj
    by_cases hj' : j.val < s.val
    · exact h j hj'
    · have heq : j = s := Fin.ext (by omega)
      exact heq.symm ▸ hs

private lemma expect_avoid_edge {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (s : Fin n) (f : Counts m → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      if prefixAvoid v (s.val + 1) w then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0) =
      ∑ z : OMA.S_arxiv_2609_27836.Path m n, pathWeight P π z *
        (windowNext f z - windowStart f z) ^ 2 * avoid P v s.val (z 0) := by
  let h : s.val + n ≤ 2 * n := by omega
  let G (z : OMA.S_arxiv_2609_27836.Path m n) :=
    if z 0 = v then 0 else (windowNext f z - windowStart f z) ^ 2
  have hpt (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (if prefixAvoid v (s.val + 1) w then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0) =
        if prefixAvoid v s.val w then G (segment w s.val h) else 0 := by
    rw [prefixAvoid_last v w (⟨s.val, by omega⟩ : Fin (2 * n + 1)),
      slide_succ f w s, slide, dif_pos h]
    simp only [G, segment, Fin.val_zero, Nat.add_zero]
    by_cases hw : prefixAvoid v s.val w <;> by_cases he : w ⟨s.val, by omega⟩ = v <;> simp [hw, he]
  simp_rw [hpt]
  have hp := expect_prefix hP v s.val h (fun _ => 1) G
  simp only [mul_one] at hp
  rw [hp]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z 0 = v
  · simp [G, avoid, hz]
  · simp only [G, avoid, hz, if_false, pathWeight]
    ring

private lemma stopped_telescope {m n : ℕ} (f : Counts m → ℝ) (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) {t : Fin n} (ht : hitAt v w t) :
    (slide f w 0 - slide f w t.val) ^ 2 ≤ (n : ℝ) *
      ∑ s : Fin n, if prefixAvoid v (s.val + 1) w
        then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0 := by
  let D (s : ℕ) := (slide f w (s + 1) - slide f w s) ^ 2
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t.val)
    (fun s => slide f w (s + 1) - slide f w s) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [Finset.sum_range_sub, mul_comm] at h
  have he : (slide f w t.val - slide f w 0) ^ 2 = (slide f w 0 - slide f w t.val) ^ 2 := by ring
  rw [he] at h
  have hD (s : ℕ) : 0 ≤ D s := sq_nonneg _
  have hsum : ∑ s ∈ Finset.range t.val, D s ≤ ∑ s : Fin n,
      if prefixAvoid v (s.val + 1) w then D s.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => if prefixAvoid v (s + 1) w then D s else 0) n]
    calc
      _ = ∑ s ∈ Finset.range t.val, if prefixAvoid v (s + 1) w then D s else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        have hst := Finset.mem_range.mp hs
        rw [if_pos (show prefixAvoid v (s + 1) w from fun j hj => ht.1 j (by omega))]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr t.isLt.le) fun s _ _ => by split <;> positivity
  calc
    _ ≤ (t.val : ℝ) * ∑ s ∈ Finset.range t.val, D s := h
    _ ≤ (n : ℝ) * ∑ s ∈ Finset.range t.val, D s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast t.isLt.le) (Finset.sum_nonneg fun s _ => hD s)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

private lemma expected_stopped_energy {m n : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) (f : Counts m → ℝ)
    (v : Fin m) (hv : 1 ≤ 2 * (m : ℝ) * π v) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      ∑ s : Fin n, if prefixAvoid v (s.val + 1) w
        then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0) ≤
      (3 * (m : ℝ) / baseGap P π) * (2 * windowEnergy n P π f) := by
  let d (z : OMA.S_arxiv_2609_27836.Path m n) :=
    pathWeight P π z * (windowNext f z - windowStart f z) ^ 2
  rw [expect_sum]
  simp_rw [expect_avoid_edge hP]
  change (∑ s : Fin n, ∑ z, d z * avoid P v s.val (z 0)) ≤ _
  rw [Finset.sum_comm]
  have he (z : OMA.S_arxiv_2609_27836.Path m n) :
      (∑ s : Fin n, d z * avoid P v s.val (z 0)) =
        d z * ∑ s ∈ Finset.range n, avoid P v s (z 0) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun s => avoid P v s (z 0)) n]
  simp_rw [he]
  calc
    _ ≤ ∑ z, d z * (3 * (m : ℝ) / baseGap P π) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_avoid_le hm hP v hv n (z 0))
        (mul_nonneg (mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _))
          (sq_nonneg _))
    _ = _ := by
      rw [← Finset.sum_mul, mul_comm, windowEnergy, mul_div_assoc' 2,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      unfold d windowNext windowStart
      ring

private lemma expected_first_hit {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) (hF : ∀ z, 0 ≤ F z) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      ∑ t : Fin n, if hitAt v w t then F (segment w t.val (by omega : t.val + n ≤ 2 * n)) else 0) ≤
      pathExpect P (fun x => if x = v then 1 else 0) F := by
  let μ (t : Fin n) := π v * ((pastStep P v)^[t.val] (fun _ => 1)) v
  let πv : Fin m → ℝ := fun x => if x = v then 1 else 0
  have hmass (L : ℕ) : pathExpect (n := L) P πv (fun _ => 1) = 1 := by
    rw [expect_one _ _ hP.2.2.2.1]
    simp [πv]
  have hcount (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (∑ t : Fin n, if hitAt v w t then (1 : ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ t, hitAt v w t
    · obtain ⟨t, ht⟩ := h
      rw [Finset.sum_eq_single t]
      · simp [ht]
      · intro s _ hst
        exact if_neg fun hs => hst (hitAt_unique hs ht)
      · simp
    · simp [not_exists.mp h]
  have hμ : ∑ t, μ t ≤ 1 := by
    have hh := expect_mono hP _ (fun _ => 1) hcount
    rw [expect_sum, expect_one _ _ hP.2.2.2.1, hP.2.1] at hh
    have hterm (t : Fin n) :
        pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
          if hitAt v w t then (1 : ℝ) else 0) = μ t := by
      have h := expect_first_hit hP v t (fun _ => 1)
      change _ = μ t * pathExpect (n := n) P πv (fun _ => 1) at h
      simpa only [hmass, mul_one] using h
    simpa only [hterm] using hh
  rw [expect_sum]
  simp_rw [expect_first_hit hP v]
  change ∑ t, μ t * pathExpect P πv F ≤ pathExpect P πv F
  rw [← Finset.sum_mul]
  have hpos : 0 ≤ pathExpect P πv F :=
    Finset.sum_nonneg fun z _ => mul_nonneg
      (mul_nonneg (by unfold πv; split <;> norm_num)
        (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)) (hF z)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ hpos

-- The two costs come from the stopped telescope and the rooted continuation
-- in Xiang and Zhang, Lemma 5.1. The telescope length is at most n.
private lemma first_anchor_bound {m n : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Counts m → ℝ) (v : Fin m) (hv : 1 ≤ 2 * (m : ℝ) * π v) (c : ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      if hasAnchor v w then (slide f w 0 - c) ^ 2 else 0) ≤
      4 * (n : ℝ) * (3 * (m : ℝ) / baseGap P π) * windowEnergy n P π f +
        2 * pathExpect P (fun x => if x = v then 1 else 0)
          (fun z : OMA.S_arxiv_2609_27836.Path m n => (windowStart f z - c) ^ 2) := by
  let A (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :=
    ∑ s : Fin n, if prefixAvoid v (s.val + 1) w
      then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0
  let R (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :=
    ∑ t : Fin n, if hitAt v w t then (slide f w t.val - c) ^ 2 else 0
  have hp (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (if hasAnchor v w then (slide f w 0 - c) ^ 2 else 0) ≤
        2 * ((n : ℝ) * A w) + 2 * R w := by
    have ha (s : Fin n) : 0 ≤ if prefixAvoid v (s.val + 1) w then
        (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0 := by split <;> positivity
    have hr (t : Fin n) : 0 ≤ if hitAt v w t then (slide f w t.val - c) ^ 2 else 0 := by
      split <;> positivity
    by_cases hw : hasAnchor v w
    · obtain ⟨t, ht⟩ := hitAt_exists hw
      have htA : (slide f w 0 - slide f w t.val) ^ 2 ≤ (n : ℝ) * A w :=
        stopped_telescope f v w ht
      have htR : (slide f w t.val - c) ^ 2 ≤ R w := by
        simpa [ht, R] using (Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ t))
      rw [if_pos hw]
      nlinarith only [htA, htR, sq_nonneg (slide f w 0 - 2 * slide f w t.val + c)]
    · rw [if_neg hw]
      have hA : 0 ≤ A w := Finset.sum_nonneg fun s _ => ha s
      have hR : 0 ≤ R w := Finset.sum_nonneg fun t _ => hr t
      positivity
  have hA := expected_stopped_energy (n := n) hm hP f v hv
  change pathExpect P π A ≤ _ at hA
  have hR := expected_first_hit hP v
    (fun z : OMA.S_arxiv_2609_27836.Path m n => (windowStart f z - c) ^ 2) (fun _ => sq_nonneg _)
  have heq : ∀ (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (t : Fin n),
      slide f w t.val = windowStart f (segment w t.val (by omega : t.val + n ≤ 2 * n)) :=
    fun w t => dif_pos (show t.val + n ≤ 2 * n by omega)
  simp_rw [← heq] at hR
  change pathExpect P π R ≤ _ at hR
  have h := expect_mono hP _ _ hp
  rw [expect_add, expect_scale, expect_scale, expect_scale] at h
  refine h.trans ?_
  have hA' := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)
  nlinarith only [hA', hR]

end FirstAnchorProof

open FirstAnchorProof in
open scoped Classical in
theorem result : OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.H3 := by
  intro m n P π hm _ hP f v hv
  let πv : Fin m → ℝ := fun x => if x = v then 1 else 0
  let c := pathExpect P πv (windowStart (n := n) f)
  let B := 3 * (m : ℝ) / baseGap P π
  let F (z : OMA.S_arxiv_2609_27836.Path m n) :=
    if occupation (fun i : Fin n => z i.castSucc) v ≠ 0 then (windowStart f z - c) ^ 2 else 0
  change (∑ z : OMA.S_arxiv_2609_27836.Path m n,
    if occupation (fun i : Fin n => z i.castSucc) v = 0 then 0
    else pathWeight P π z * (windowStart f z - c) ^ 2) ≤
    4 * ((n : ℝ) * B + B ^ 2) * windowEnergy n P π f +
      2 * pathExpect P πv (fun z : OMA.S_arxiv_2609_27836.Path m n => (windowStart f z - c) ^ 2)
  have hshort : (∑ z : OMA.S_arxiv_2609_27836.Path m n,
      if occupation (fun i : Fin n => z i.castSucc) v = 0 then 0
      else pathWeight P π z * (windowStart f z - c) ^ 2) = pathExpect P π F := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : occupation (fun i : Fin n => z i.castSucc) v = 0 <;> simp [F, hz]
  rw [hshort, ← expect_segment_zero (L := 2 * n) P π hP.2.2.2.1 (by omega) F]
  have hL (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      F (segment w 0 (by omega)) = if hasAnchor v w then (slide f w 0 - c) ^ 2 else 0 := by
    rw [slide, dif_pos (show 0 + n ≤ 2 * n by omega)]
    by_cases hz : occupation (fun i : Fin n =>
        (segment w 0 (by omega : 0 + n ≤ 2 * n)) i.castSucc) v = 0 <;>
      simp [F, hasAnchor, hz]
  simp_rw [hL]
  have hE : 0 ≤ windowEnergy n P π f := by
    exact div_nonneg
      (expect_nonneg hP (fun w => (windowStart f w - windowNext f w) ^ 2) (fun _ => sq_nonneg _))
      (by norm_num)
  exact (first_anchor_bound hm hP f v hv c).trans (by
    change 4 * (n : ℝ) * B * windowEnergy n P π f +
      2 * pathExpect P πv _ ≤ _
    nlinarith only [mul_nonneg (sq_nonneg B) hE])

end
end Child2

-- Adapted from proofs/arxiv-2609.27836.R1.H1.R1.H1.R1.H4.lean.
namespace Child3

-- Step arxiv-2609.27836.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction arxiv-2609.27836.R1.H1.R1.H1.R1
-- Credit: @zepedroc
-- H4 := ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →     ReversibleKernel P π → (m : ℝ) < (n : ℝ) * baseGap P π → ∀ f : Counts m → ℝ,     let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)     let V (v : Fin m) := variance (fun w : S_arxiv_2609_27836.Path m n =>       pathWeight P (fun x => if x = v then 1 else 0) w)       (fun w => f (occupation (fun i : Fin n => w i.castSucc)))     let B := 3 * (m : ℝ) / baseGap P π     (∑ v ∈ A, π v * V v) ≤ (∑ v ∈ A, π v) *       ((64 * (n : ℝ) * B + 48 * (n : ℝ)) * windowEnergy n P π f)

open scoped BigOperators Topology Matrix Classical
open Filter OMA.S_arxiv_2609_27836

/-!
Finite path proof of the averaged endpoint bound of Xiang and Zhang.
The variance is decomposed over successive visits to the anchor. Complete
excursions use a stopped estimate on the reversed excursion. The remaining
partial excursion uses the geometric bound on the probability of avoiding
the anchor. Averaging the marked edges cancels the factor from rooting the
path at the anchor.
-/

namespace EndpointVarianceProof

noncomputable section

-- The hitting potential is from sibling H2 by @zepedroc. Its Dirichlet form
-- identity was adapted there from sibling H1 by @sashaMSU.
private def baseEnergy₂ {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2

private lemma stationary {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma baseEnergy₂_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) : 0 ≤ baseEnergy₂ P π f :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)

private lemma variance_le_center {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∑ i, p i = 1) (c : ℝ) : variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  let μ := ∑ i, p i * f i
  have hzero : ∑ i, p i * (f i - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hshift :
      ∑ i, p i * (f i - c) ^ 2 = variance p f + (μ - c) ^ 2 := by
    calc
      _ = ∑ i, (p i * (f i - μ) ^ 2 +
          p i * (f i - μ) * (2 * (μ - c)) + p i * (μ - c) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, hp, zero_mul,
          add_zero, one_mul, variance, μ]
  rw [hshift]
  linarith [sq_nonneg (μ - c)]


private lemma edge_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {i j : Fin m} (hij : 0 < P i j)
    (f : Fin m → ℝ) : (f i - f j) ^ 2 ≤ (π i * P i j)⁻¹ * baseEnergy₂ P π f := by
  have hnonneg (x y : Fin m) : 0 ≤ π x * P x y * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (hP.1 x).le (hP.2.2.1 x y)) (sq_nonneg _)
  have hb : π i * P i j * (f i - f j) ^ 2 ≤ baseEnergy₂ P π f :=
    (Finset.single_le_sum (fun y _ => hnonneg i y) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnonneg x y)
        (Finset.mem_univ i))
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos (hP.1 i) hij), mul_comm]
  exact hb

private lemma pow_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) (i j : Fin m) (hij : 0 < (P ^ k) i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ, (f i - f j) ^ 2 ≤ C * baseEnergy₂ P π f := by
  induction k generalizing i j with
  | zero =>
    have heq : i = j := by
      by_contra hne
      simp [hne] at hij
    subst j
    exact ⟨1, one_pos, fun f => by simpa using baseEnergy₂_nonneg hP f⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hij
    have hpos : ∃ x, 0 < (P ^ k) i x * P x j := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos fun x _ => h x)) hij
    obtain ⟨x, hx⟩ := hpos
    have hik : 0 < (P ^ k) i x :=
      pos_of_mul_pos_left hx (hP.2.2.1 x j)
    have hxj : 0 < P x j := pos_of_mul_pos_right hx hik.le
    obtain ⟨C, hC, hbound⟩ := ih i x hik
    let c := (π x * P x j)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos (hP.1 x) hxj)
    refine ⟨2 * (C + c), by positivity, fun f => ?_⟩
    calc
      (f i - f j) ^ 2 ≤ 2 * ((f i - f x) ^ 2 + (f x - f j) ^ 2) := by
        nlinarith [sq_nonneg (f i - 2 * f x + f j)]
      _ ≤ 2 * (C * baseEnergy₂ P π f + c * baseEnergy₂ P π f) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hbound f) (edge_bound hP hxj f)) (by norm_num)
      _ = 2 * (C + c) * baseEnergy₂ P π f := by ring

private lemma baseGap_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < baseGap P π := by
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  let f₀ : Fin m → ℝ := fun i => if i = z then 1 else 0
  have ho : o ≠ z := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hex : 0 < variance π f₀ := by
    let μ := ∑ i, π i * f₀ i
    change 0 < ∑ i, π i * (f₀ i - μ) ^ 2
    have hterm (i : Fin m) (hi : f₀ i ≠ μ) :
        0 < ∑ j, π j * (f₀ j - μ) ^ 2 :=
      (mul_pos (hP.1 i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hP.1 j).le (sq_nonneg (f₀ j - μ)))
          (Finset.mem_univ i))
    by_cases hz : f₀ z = μ
    · apply hterm o
      rw [← hz]
      simp [f₀, ho]
    · exact hterm z hz
  have hpaths (i : Fin m) : ∃ C : ℝ, 0 < C ∧
      ∀ f : Fin m → ℝ, (f i - f z) ^ 2 ≤ C * baseEnergy₂ P π f := by
    obtain ⟨k, hk⟩ := hP.2.2.2.2.2 i z
    exact pow_bound hP k i z hk
  choose C hC hbound using hpaths
  let K := ∑ i, π i * C i
  have hK : 0 < K :=
    (mul_pos (hP.1 z) (hC z)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hP.1 i).le (hC i).le) (Finset.mem_univ z))
  have hvar (f : Fin m → ℝ) : variance π f ≤ K * baseEnergy₂ P π f := by
    refine (variance_le_center hP.2.1 (f z)).trans ?_
    rw [show K * baseEnergy₂ P π f = ∑ i, π i * C i * baseEnergy₂ P π f
      from Finset.sum_mul _ _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound i f) (hP.1 i).le
  have hlow : 1 / (2 * K) ≤ baseGap P π := by
    unfold baseGap
    refine le_csInf ?_ ?_
    · exact ⟨_, f₀, hex, rfl⟩
    · rintro a ⟨f, hf, rfl⟩
      change 1 / (2 * K) ≤ baseEnergy₂ P π f / (2 * variance π f)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hvar f]
  exact (by positivity : 0 < 1 / (2 * K)).trans_le hlow


-- Adapted from the energy identity in the sibling H1 proof by @sashaMSU.
private def pair {m : ℕ} (π x y : Fin m → ℝ) : ℝ := ∑ i, π i * x i * y i

private lemma energy_pair {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (x : Fin m → ℝ) :
    (∑ i, ∑ j, π i * P i j * (x i - x j) ^ 2) =
      2 * (pair π x x - pair π x (P *ᵥ x)) := by
  have partL (i : Fin m) : ∑ j, π i * P i j * (x i * x i) = π i * x i * x i := by
    calc
      _ = ∑ j, P i j * (π i * x i * x i) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1 i, one_mul]
  have partR : (∑ i, ∑ j, π i * P i j * (x j * x j)) = pair π x x := by
    rw [Finset.sum_comm]
    unfold pair
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, stationary hP j, mul_assoc]
  have partCross (i : Fin m) : (∑ j, π i * P i j * (x i * x j)) = π i * x i * (P *ᵥ x) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (∑ i, ∑ j, (π i * P i j * (x i * x i) + π i * P i j * (x j * x j) -
        2 * (π i * P i j * (x i * x j)))) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, partL, partCross]
      rw [partR]
      change pair π x x + pair π x x - 2 * pair π x (P *ᵥ x) = _
      ring

private lemma base_poincare {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (g : Fin m → ℝ) :
    baseGap P π * variance π g ≤ pair π g g - pair π g (P *ᵥ g) := by
  have henergy := energy_pair hP g
  change baseEnergy₂ P π g = _ at henergy
  have hnon := baseEnergy₂_nonneg hP g
  have hvar : 0 ≤ variance π g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP.1 i).le (sq_nonneg _)
  rcases hvar.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    linarith
  have hgap : baseGap P π ≤ baseEnergy₂ P π g / (2 * variance π g) := by
    unfold baseGap
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro a ⟨x, hx, rfl⟩
      exact div_nonneg (baseEnergy₂_nonneg hP x) (by positivity)
    · exact ⟨g, hp, rfl⟩
  have hb := (le_div_iff₀ (by positivity : 0 < 2 * variance π g)).mp hgap
  linarith

private lemma variance_eval {m : ℕ} {π g : Fin m → ℝ} (hπ : ∀ i, 0 < π i)
    {v y : Fin m} (hv : g v = 0) (hy : y ≠ v) :
    π y * (g y * g y) ≤ (1 + π y / π v) * variance π g := by
  classical
  let c := ∑ i, π i * g i
  let term (i : Fin m) := π i * (g i - c) ^ 2
  have ht (i : Fin m) : 0 ≤ term i := mul_nonneg (hπ i).le (sq_nonneg _)
  have hsum : term y + term v ≤ variance π g := by
    have hsub : ({y,v} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := term) hsub (fun i _ _ => ht i)
    simpa [hy, variance, term, c] using hs
  have htwo :
      (π y + π v) * (term y + term v) - π v * (π y * (g y * g y)) =
        (π y * (g y - c) - π v * c) ^ 2 := by
    simp only [term, hv, zero_sub]
    ring
  have hh := mul_le_mul_of_nonneg_left hsum (add_nonneg (hπ y).le (hπ v).le)
  have h' : π v * (π y * (g y * g y)) ≤ (π y + π v) * variance π g := by
    linarith [sq_nonneg (π y * (g y - c) - π v * c)]
  apply le_of_mul_le_mul_left _ (hπ v)
  calc
    _ ≤ (π y + π v) * variance π g := h'
    _ = _ := by field_simp [ne_of_gt (hπ v)]; ring

-- Truncated Green columns for the chain killed on its first visit to v.
-- The diagonal bound follows the Green-kernel argument of Xiang and Zhang, Lemma 3.3.
private noncomputable def visits {m : ℕ} (P : StateKernel m) (v y : Fin m) :
    ℕ → Fin m → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x => if x = v then 0 else
      (if x = y then 1 else 0) + ∑ z, P x z * visits P v y k z

private lemma visits_anchor {m : ℕ} (P : StateKernel m) (v y : Fin m) (k : ℕ) :
    visits P v y k v = 0 := by
  cases k <;> simp [visits]

private lemma visits_succ {m : ℕ} (P : StateKernel m) (v y : Fin m) (k : ℕ) (x : Fin m) :
    visits P v y (k + 1) x = if x = v then 0 else
      (if x = y then 1 else 0) + ∑ z, P x z * visits P v y k z := rfl

private lemma visits_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (k : ℕ) (x : Fin m) :
    0 ≤ visits P v y k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [visits_succ]
    split_ifs
    · rfl
    all_goals
      exact add_nonneg (by norm_num) (Finset.sum_nonneg fun z _ =>
        mul_nonneg (hP.2.2.1 x z) (ih z))

private lemma visits_mono {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (x : Fin m) :
    Monotone fun k => visits P v y k x := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x with
  | zero => exact visits_nonneg hP v y 1 x
  | succ k ih =>
    change visits P v y (k + 1) x ≤ visits P v y (k + 1 + 1) x
    rw [visits_succ P v y (k + 1) x, visits_succ P v y k x]
    split_ifs
    · rfl
    all_goals
      exact add_le_add_right (Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)) _

private lemma visits_le_diag {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (k : ℕ) (x : Fin m) :
    visits P v y k x ≤ visits P v y k y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases hxy : x = y
    · subst x
      rfl
    by_cases hxv : x = v
    · subst x
      rw [visits_anchor]
      exact visits_nonneg hP v y _ _
    rw [visits_succ P v y k x, if_neg hxv, if_neg hxy, zero_add]
    calc
      _ ≤ ∑ z, P x z * visits P v y k y := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)
      _ = visits P v y k y := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
      _ ≤ _ := visits_mono hP v y y (Nat.le_succ k)

private lemma visits_diag_bound {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v y : Fin m) (k : ℕ) :
    visits P v y k y ≤ (1 + π y / π v) / baseGap P π := by
  have hγ := baseGap_pos hm hP
  have hπ := hP.1
  by_cases hy : y = v
  · subst y
    rw [visits_anchor]
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg (hπ v).le (hπ v).le)) hγ.le
  let g := visits P v y k
  have hg (x : Fin m) : 0 ≤ g x := visits_nonneg hP v y k x
  have hv : g v = 0 := visits_anchor P v y k
  have hstep (x : Fin m) (hx : x ≠ v) :
      g x - (P *ᵥ g) x ≤ if x = y then 1 else 0 := by
    have h := visits_mono hP v y x (Nat.le_succ k)
    change visits P v y k x ≤ visits P v y (k + 1) x at h
    rw [visits_succ, if_neg hx] at h
    exact sub_le_iff_le_add.mpr (by simpa [g, Matrix.mulVec, dotProduct] using h)
  have henergy : pair π g g - pair π g (P *ᵥ g) ≤ π y * g y := by
    unfold pair
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x, if x = y then π y * g y else 0 := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x = v
        · subst x
          simp [hv, Ne.symm hy]
        have h := mul_le_mul_of_nonneg_left (hstep x hx) (mul_nonneg (hπ x).le (hg x))
        rw [mul_sub] at h
        split_ifs with he
        · subst x
          simpa using h
        · simpa [he] using h
      _ = _ := by simp
  change g y ≤ _
  have hA : 0 ≤ 1 + π y / π v :=
    add_nonneg zero_le_one (div_nonneg (hπ y).le (hπ v).le)
  by_cases hzero : g y = 0
  · rw [hzero]
    exact div_nonneg hA hγ.le
  have hgy := lt_of_le_of_ne (hg y) (Ne.symm hzero)
  have h₁ := mul_le_mul_of_nonneg_left (variance_eval hπ hv hy) hγ.le
  have h₂ := mul_le_mul_of_nonneg_left ((base_poincare hP g).trans henergy) hA
  apply (le_div_iff₀ hγ).mpr
  apply le_of_mul_le_mul_left _ (mul_pos (hπ y) hgy)
  calc
    (π y * g y) * (g y * baseGap P π) = baseGap P π * (π y * (g y * g y)) := by ring
    _ ≤ baseGap P π * ((1 + π y / π v) * variance π g) := h₁
    _ = (1 + π y / π v) * (baseGap P π * variance π g) := by ring
    _ ≤ (1 + π y / π v) * (π y * g y) := h₂
    _ = _ := mul_comm _ _

private lemma hitting_function {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (hheavy : 1 ≤ 2 * (m : ℝ) * π v) :
    ∃ h : Fin m → ℝ, h v = 0 ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x, h x ≤ 3 * (m : ℝ) / baseGap P π) ∧
      ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y := by
  let H (k : ℕ) (x : Fin m) := ∑ y, visits P v y k x
  let B := 3 * (m : ℝ) / baseGap P π
  have hγ := baseGap_pos hm hP
  have hmono (x : Fin m) : Monotone fun k => H k x := fun _ _ hab =>
    Finset.sum_le_sum fun y _ => visits_mono hP v y x hab
  have hbound (k : ℕ) (x : Fin m) : H k x ≤ B := by
    have hp : 1 / π v ≤ 2 * (m : ℝ) := (div_le_iff₀ (hP.1 v)).mpr hheavy
    calc
      _ ≤ ∑ y, (1 + π y / π v) / baseGap P π := Finset.sum_le_sum fun y _ =>
        (visits_le_diag hP v y k x).trans (visits_diag_bound hm hP v y k)
      _ = ((m : ℝ) + 1 / π v) / baseGap P π := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, hP.2.1]
        simp
      _ ≤ B := div_le_div_of_nonneg_right (by linarith) hγ.le
  let h (x : Fin m) := ⨆ k, H k x
  have ht (x : Fin m) : Filter.Tendsto (fun k => H k x) Filter.atTop (𝓝 (h x)) :=
    tendsto_atTop_ciSup (hmono x) ⟨B, by rintro _ ⟨k, rfl⟩; exact hbound k x⟩
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (ht v)
    have hv (k : ℕ) : H k v = 0 := by simp [H, visits_anchor]
    have hlim : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 0) := tendsto_const_nhds
    simpa only [hv] using hlim
  · intro x
    exact ge_of_tendsto' (ht x) fun k =>
      Finset.sum_nonneg fun y _ => visits_nonneg hP v y k x
  · exact fun x => le_of_tendsto' (ht x) fun k => hbound k x
  · intro x hx
    have hrec (k : ℕ) : H (k + 1) x = 1 + ∑ z, P x z * H k z := by
      simp only [H, visits_succ, hx, if_false, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have hlim : Filter.Tendsto (fun k => 1 + ∑ z, P x z * H k z) Filter.atTop
        (𝓝 (1 + ∑ z, P x z * h z)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun z _ =>
        tendsto_const_nhds.mul (ht z))
    have hshift := (ht x).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hshift (by simpa only [Function.comp_def, hrec] using hlim)

-- Path reversal and the accompanying path identities are from sibling H1
-- by @sashaMSU, building on R1.H2 by @claudevsmith-coder.
private lemma pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) : 0 ≤ pathWeight P π w :=
  mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.snoc p.2 p.1) *
      F (Fin.init (Fin.snoc (α := fun _ : Fin (n + 2) => Fin m) p.2 p.1))) = _
  simp only [pathWeight_snoc, Fin.init_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ a : Fin m, (pathWeight P π w * F w) * P (w (Fin.last n)) a :=
      Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]

private lemma pathExpect_tail {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.tail w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.cons p.1 p.2) *
      F (Fin.tail (Fin.cons (α := fun _ : Fin (n + 2) => Fin m) p.1 p.2))) = _
  simp only [pathWeight_cons, Fin.tail_cons]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = (∑ a : Fin m, π a * P a (w 0)) * ((∏ i : Fin n, P (w i.castSucc) (w i.succ)) * F w) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = _ := by rw [stationary hP]; simp only [pathWeight, mul_assoc]

private def segment {m L k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (t : ℕ) (h : t + k ≤ L) : OMA.S_arxiv_2609_27836.Path m k :=
  fun i => w ⟨t + i.val, by omega⟩

private lemma segment_zero {m L : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (h : 0 + L ≤ L) :
    segment w 0 h = w := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact Nat.zero_add _

private lemma pathExpect_segment {m L k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (t : ℕ) (h : t + k ≤ L) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m L => F (segment w t h)) = pathExpect P π F := by
  induction L generalizing k t with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp only [segment_zero]
  | succ L ih =>
    cases t with
    | zero =>
      by_cases hk : k = L + 1
      · subst k
        simp only [segment_zero]
      · let h' : 0 + k ≤ L := by omega
        calc
          _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
              F (segment (Fin.init w) 0 h')) := rfl
          _ = _ := (pathExpect_init hP.2.2.2.1 _).trans (ih 0 h' F)
    | succ t =>
      let h' : t + k ≤ L := by omega
      calc
        _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
            F (segment (Fin.tail w) t h')) := by
          congr 1
          funext w
          congr 1
          funext i
          apply congrArg w
          apply Fin.ext
          dsimp [segment, Fin.tail]
          omega
        _ = _ := (pathExpect_tail hP _).trans (ih t h' F)


-- The reversal identity generalizes the two-state version in the merged proof of R1.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2609.27836.R1.H2.lean#L184-L261
private def revPath {m n : ℕ} : OMA.S_arxiv_2609_27836.Path m n ≃ OMA.S_arxiv_2609_27836.Path m n where
  toFun w i := w i.rev
  invFun w i := w i.rev
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

private lemma pathWeight_rev {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (revPath w) = pathWeight P π w := by
  induction n with
  | zero => simp [pathWeight, revPath]
  | succ n ih =>
    have hstep : revPath w = Fin.cons (w (Fin.last (n + 1))) (revPath (Fin.init w)) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [revPath, Fin.rev_zero]
      · intro j
        simp only [revPath, Equiv.coe_fn_mk, Fin.cons_succ, Fin.init, Fin.rev_succ]
    rw [hstep, pathWeight_cons]
    have h0 : revPath (Fin.init w) 0 = w (Fin.last n).castSucc := by
      simp [revPath, Fin.init, Fin.rev_zero]
    rw [h0, hP.2.2.2.2.1 (w (Fin.last (n + 1))) (w (Fin.last n).castSucc)]
    have hm : π (w (Fin.last n).castSucc) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) *
        ∏ i : Fin n, P (revPath (Fin.init w) i.castSucc) (revPath (Fin.init w) i.succ) =
        pathWeight P π (revPath (Fin.init w)) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) := by
      rw [pathWeight, h0]
      ring
    rw [hm, ih (Fin.init w)]
    conv_rhs => rw [← Fin.snoc_init_self w, pathWeight_snoc]
    rfl

private def factors {m k : ℕ} (P : StateKernel m) (w : OMA.S_arxiv_2609_27836.Path m k) : ℝ :=
  ∏ i : Fin k, P (w i.castSucc) (w i.succ)

private noncomputable def root {m : ℕ} (v : Fin m) (x : Fin m) : ℝ :=
  if x = v then 1 else 0

-- Adapted from the path mass identity in the reduction by @zepedroc.
private lemma root_mass {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    pathExpect (n := k) P (root v) (fun _ => 1) = 1 := by
  induction k with
  | zero =>
    simp only [pathExpect, pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact ((Equiv.funUnique (Fin 1) (Fin m)).sum_comp (root v)).trans (by simp [root])
  | succ k ih => exact (pathExpect_init hP.2.2.2.1 (fun _ => 1)).trans ih

private abbrev Walk (m k : ℕ) := OMA.S_arxiv_2609_27836.Path m k

private abbrev Word (m k : ℕ) := Fin k → Fin m

private def joinAt {m k l : ℕ} (u : Walk m k) (b : Word m l) : Walk m (k + l) :=
  fun i => if h : i.val ≤ k then u ⟨i.val, Nat.lt_succ_of_le h⟩
    else b ⟨i.val - (k + 1), by omega⟩

private lemma joinAt_pre {m k l : ℕ} (u : Walk m k) (b : Word m l)
    (i : Fin (k + l + 1)) (h : i.val ≤ k) :
    joinAt u b i = u ⟨i.val, Nat.lt_succ_of_le h⟩ := dif_pos h

private lemma joinAt_post {m k l : ℕ} (u : Walk m k) (b : Word m l)
    (i : Fin (k + l + 1)) (h : k < i.val) :
    joinAt u b i = b ⟨i.val - (k + 1), by omega⟩ := dif_neg (not_le_of_gt h)

private def joinAtEquiv {m k l : ℕ} : Walk m k × Word m l ≃ Walk m (k + l) where
  toFun p := joinAt p.1 p.2
  invFun w := (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨k + 1 + i.val, by omega⟩)
  left_inv p := by
    apply Prod.ext
    · funext i
      simp [joinAt, show i.val ≤ k by omega]
    · funext i
      simp [joinAt, show ¬ k + 1 + i.val ≤ k by omega]
  right_inv w := by
    funext i
    by_cases h : i.val ≤ k
    · simp [joinAt, h]
    · simp only [joinAt, dif_neg h]
      apply congrArg w
      exact Fin.ext (by dsimp; omega)

private def moveExpect {m l : ℕ} (P : StateKernel m) (x : Fin m)
    (F : Word m l → ℝ) : ℝ :=
  ∑ b, factors P (Fin.cons x b) * F b

private lemma joinAt_inc {m k l : ℕ} (u : Walk m k) (b : Word m l)
    (i : Fin (l + 1)) :
    joinAt u b ⟨k + i.val, by omega⟩ =
      Fin.cons (α := fun _ : Fin (l + 1) => Fin m) (u (Fin.last k)) b i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, joinAt_pre _ _ _ (by simp)]
    congr
  · rw [Fin.cons_succ, joinAt_post]
    · congr
      simp
      omega
    · simp

private lemma factors_joinAt {m k l : ℕ} (P : StateKernel m) (u : Walk m k)
    (b : Word m l) :
    factors P (joinAt u b) = factors P u * factors P (Fin.cons (u (Fin.last k)) b) := by
  unfold factors
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [joinAt_pre, joinAt_pre]
    · rfl
    · simp
    · exact i.isLt.le
  · apply Finset.prod_congr rfl
    intro i _
    exact congrArg₂ P (joinAt_inc u b i.castSucc) (joinAt_inc u b i.succ)

private lemma pathWeight_joinAt {m k l : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (u : Walk m k) (b : Word m l) :
    pathWeight P μ (joinAt u b) = pathWeight P μ u * factors P (Fin.cons (u (Fin.last k)) b) := by
  change μ (joinAt u b 0) * factors P (joinAt u b) = _
  rw [joinAt_pre _ _ _ (by simp), factors_joinAt, ← mul_assoc]
  rfl

private lemma splitExpect {m k l : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (F : Walk m (k + l) → ℝ) :
    pathExpect P μ F = pathExpect (n := k) P μ (fun u =>
      moveExpect (l := l) P (u (Fin.last k)) (fun b => F (joinAt u b))) := by
  unfold pathExpect moveExpect
  rw [← joinAtEquiv.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change pathWeight P μ (joinAt u b) * F (joinAt u b) = _
  rw [pathWeight_joinAt, mul_assoc]

private lemma moveExpect_as_path {m k : ℕ} (P : StateKernel m) (x : Fin m)
    (F : Word m k → ℝ) :
    moveExpect P x F = pathExpect P (root x) (fun u => F (Fin.tail u)) := by
  unfold pathExpect moveExpect
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  change _ = ∑ a, root x a * factors P (Fin.cons a b) * F b
  simp [root, ite_mul]

private lemma moveExpect_nonneg {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (x : Fin m) (b : Word m k) :
    0 ≤ factors P (Fin.cons x b) :=
  Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _

-- The expectation algebra follows sibling H3 by @zepedroc. Its path
-- identities also credit @sashaMSU and @claudevsmith-coder.
private lemma expect_snoc {m k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (F : Walk m (k + 1) → ℝ) :
    pathExpect P μ F = pathExpect (n := k) P μ (fun u =>
      ∑ a, P (u (Fin.last k)) a * F (Fin.snoc u a)) := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change pathWeight P μ (Fin.snoc u a) * F (Fin.snoc u a) = _
  rw [pathWeight_snoc, mul_assoc]

private lemma expect_cons {m k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (F : Walk m (k + 1) → ℝ) :
    pathExpect P μ F = ∑ a, μ a * ∑ x, P a x *
      moveExpect (l := k) P x (fun b => F (Fin.cons a (Fin.cons x b))) := by
  unfold pathExpect moveExpect
  rw [← (Fin.consEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)).sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change pathWeight P μ (Fin.cons a (Fin.cons x b)) * _ = _
  rw [pathWeight_cons, Fin.cons_zero]
  unfold factors
  change μ a * P a x * _ * F (Fin.cons a (Fin.cons x b)) = _
  ring

private lemma expect_mono_weight {m k : ℕ} {P : StateKernel m} {μ : Fin m → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hμ : ∀ i, 0 ≤ μ i)
    {F G : Walk m k → ℝ} (h : ∀ w, F w ≤ G w) :
    pathExpect P μ F ≤ pathExpect P μ G :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w)
    (mul_nonneg (hμ _) (Finset.prod_nonneg fun _ _ => hP _ _))

private lemma expect_add {m k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (F G : Walk m k → ℝ) :
    pathExpect P μ (fun w => F w + G w) = pathExpect P μ F + pathExpect P μ G := by
  simp only [pathExpect, mul_add, Finset.sum_add_distrib]

private lemma expect_scale {m k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (c : ℝ) (F : Walk m k → ℝ) :
    pathExpect P μ (fun w => c * F w) = c * pathExpect P μ F := by
  simp only [pathExpect, mul_left_comm _ c, ← Finset.mul_sum]

private lemma expect_sum {α : Type*} {m k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (s : Finset α) (F : α → Walk m k → ℝ) :
    pathExpect P μ (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, pathExpect P μ (F i) := by
  simp only [pathExpect, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma root_nonneg {m : ℕ} (v : Fin m) (x : Fin m) : 0 ≤ root v x := by
  unfold root
  split <;> norm_num

private lemma expect_start {m k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (F : Walk m k → ℝ) :
    pathExpect P μ F = ∑ x, μ x * moveExpect P x (fun b => F (Fin.cons x b)) := by
  unfold pathExpect moveExpect
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change μ x * factors P (Fin.cons x b) * F (Fin.cons x b) = _
  rw [mul_assoc]

private def node {m k : ℕ} (w : Walk m k) (t : ℕ) : Fin m :=
  w ⟨min t k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private lemma node_eq {m k : ℕ} (w : Walk m k) (t : ℕ) (ht : t ≤ k) :
    node w t = w ⟨t, Nat.lt_succ_of_le ht⟩ := by
  simp [node, Nat.min_eq_left ht]

private def window {m k : ℕ} (n : ℕ) (f : Counts m → ℝ) (w : Walk m k) (t : ℕ) : ℝ :=
  f (occupation (fun i : Fin n => node w (t + i.val)))

private def active {m k : ℕ} (v : Fin m) (w : Walk m k) : Prop :=
  ∀ i : Fin k, w i.succ ≠ v

private lemma active_snoc {m k : ℕ} (v : Fin m) (u : Walk m k) (x : Fin m) :
    active v (Fin.snoc u x) ↔ active v u ∧ x ≠ v := by
  unfold active
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using h i.castSucc
    · simpa only [show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last] using
        h (Fin.last k)
  · rintro ⟨h, hx⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last] using hx
    · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using h j

private def survival {m : ℕ} (P : StateKernel m) (v : Fin m) : ℕ → Fin m → ℝ
  | 0, x => if x = v then 0 else 1
  | k + 1, x => if x = v then 0 else ∑ y, P x y * survival P v k y

private lemma survival_as_expect {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) (k : ℕ) :
    survival P v k x = if x = v then 0 else
      pathExpect (n := k) P (root x) (fun u => if active v u then 1 else 0) := by
  induction k generalizing x with
  | zero =>
    have ha (u : Walk m 0) : active v u := fun i => Fin.elim0 i
    simp only [survival, ha, if_true, root_mass hP x]
  | succ k ih =>
    by_cases hx : x = v
    · simp [survival, hx]
    rw [survival, if_neg hx, if_neg hx, expect_cons]
    simp only [root, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro y _
    have he : moveExpect P y (fun b : Word m k => if ∀ i, b i ≠ v then 1 else 0) =
        pathExpect (n := k) P (root y) (fun u => if active v u then 1 else 0) := by
      rw [moveExpect_as_path]
      congr 1
      funext u
      by_cases h : active v u
      · simp [h, show ∀ i, Fin.tail u i ≠ v from h]
      · simp [h, show ¬ ∀ i, Fin.tail u i ≠ v from h]
    rw [ih, ← he]
    congr 1
    unfold moveExpect
    split_ifs with hy
    · symm
      apply Finset.sum_eq_zero
      intro b _
      have hbad : ¬ active v (Fin.cons x (Fin.cons y b)) := fun h =>
        h 0 (by simpa using hy)
      simp [hbad]
    · apply Finset.sum_congr rfl
      intro b _
      have he : active v (Fin.cons x (Fin.cons y b)) ↔ ∀ i, b i ≠ v := by
        constructor
        · intro h i
          simpa using h i.succ
        · intro h i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hy
          · simpa using h j
      by_cases h : ∀ i, b i ≠ v <;> simp [h, he]

private lemma potential_contract {m : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {B : ℝ} (hB : 0 < B)
    (hmax : ∀ x, h x ≤ B)
    (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (x : Fin m) (hx : x ≠ v) :
    (1 + 1 / (2 * B)) * (∑ y, P x y * (1 + h y / B)) ≤ 1 + h x / B := by
  have hsum : (∑ y, P x y * (1 + h y / B)) = 1 + (h x - 1) / B := by
    simp only [mul_add, Finset.sum_add_distrib, mul_one, ← mul_div_assoc, ← Finset.sum_div,
      hP.2.2.2.1]
    congr 2
    linarith only [hrec x hx]
  rw [hsum]
  have hdiv : 1 + (h x - 1) / B ≤ 2 := by
    have hh := (div_le_iff₀ hB).mpr (show h x - 1 ≤ 1 * B by linarith [hmax x])
    linarith
  have hh := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 1 / (2 * B) by positivity)
  have hEq : 1 / (2 * B) * 2 = 1 / B := by ring
  rw [hEq] at hh
  linarith only [hh, sub_div (h x) 1 B]

private lemma survival_geometric {m : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {B : ℝ} (hB : 0 < B)
    (h₀ : ∀ x, 0 ≤ h x) (hmax : ∀ x, h x ≤ B)
    (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (k : ℕ) (x : Fin m) :
    survival P v k x ≤ (1 + h x / B) * ((1 + 1 / (2 * B))⁻¹) ^ k := by
  let a := 1 + 1 / (2 * B)
  have ha : 0 < a := by dsimp [a]; positivity
  have hpot (x : Fin m) : 0 ≤ 1 + h x / B :=
    add_nonneg zero_le_one (div_nonneg (h₀ x) hB.le)
  induction k generalizing x with
  | zero =>
    simp only [survival, pow_zero, mul_one]
    split_ifs
    · exact hpot x
    · linarith only [div_nonneg (h₀ x) hB.le]
  | succ k ih =>
    change survival P v (k + 1) x ≤ (1 + h x / B) * a⁻¹ ^ (k + 1)
    by_cases hx : x = v
    · rw [survival, if_pos hx]
      exact mul_nonneg (hpot x) (pow_nonneg (inv_nonneg.mpr ha.le) _)
    rw [survival, if_neg hx]
    calc
      _ ≤ ∑ y, P x y * ((1 + h y / B) * a⁻¹ ^ k) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP.2.2.1 _ _)
      _ = (∑ y, P x y * (1 + h y / B)) * a⁻¹ ^ k := by
        simp only [mul_assoc, Finset.sum_mul]
      _ ≤ ((1 + h x / B) * a⁻¹) * a⁻¹ ^ k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr ha.le) _)
        rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
        exact potential_contract hP v hB hmax hrec x hx
      _ = _ := by rw [pow_succ]; ring

private lemma heavy_mass_half {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hm : 2 ≤ m) (hP : ReversibleKernel P π) :
    1 / 2 ≤ ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v), π v := by
  let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
  let S := Finset.univ.filter (fun v => ¬ 1 ≤ 2 * (m : ℝ) * π v)
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsmall : ∑ v ∈ S, π v ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _v ∈ S, 1 / (2 * (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro v hv
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (lt_of_not_ge (Finset.mem_filter.mp hv).2).le
      _ ≤ ∑ _v : Fin m, 1 / (2 * (m : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
          div_nonneg zero_le_one (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have hsum : (∑ v ∈ A, π v) + ∑ v ∈ S, π v = 1 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).trans hP.2.1
  change 1 / 2 ≤ ∑ v ∈ A, π v
  linarith only [hsum, hsmall]

private lemma sq_step {B a b : ℝ} (hB : 0 < B) :
    b ^ 2 ≤ (1 + 1 / (2 * B)) * a ^ 2 + (2 * B + 1) * (b - a) ^ 2 := by
  have h := sq_nonneg (a - 2 * B * (b - a))
  have he : (1 + 1 / (2 * B)) * a ^ 2 + (2 * B + 1) * (b - a) ^ 2 - b ^ 2 =
      (a - 2 * B * (b - a)) ^ 2 / (2 * B) := by
    field_simp [hB.ne']
    ring
  rw [← sub_nonneg, he]
  exact div_nonneg h (by positivity)

private lemma potential_step {m : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) {B : ℝ} (hB : 0 < B)
    (h₀ : ∀ x, 0 ≤ h x) (hmax : ∀ x, h x ≤ B)
    (v : Fin m) (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (x : Fin m) (a : ℝ) (b : Fin m → ℝ) (hx : x ≠ v ∨ a = 0) :
    (∑ y, P x y * ((1 + h y / B) * b y ^ 2)) ≤
      (1 + h x / B) * a ^ 2 + (4 * B + 2) * ∑ y, P x y * (b y - a) ^ 2 := by
  let ψ (y : Fin m) := 1 + h y / B
  let c : ℝ := 1 + 1 / (2 * B)
  have hψ₀ (y : Fin m) : 0 ≤ ψ y :=
    add_nonneg zero_le_one (div_nonneg (h₀ y) hB.le)
  have hψ (y : Fin m) : ψ y ≤ 2 := by
    have h := (div_le_iff₀ hB).mpr (by simpa using hmax y : h y ≤ 1 * B)
    dsimp [ψ]
    linarith
  have hpoint (y : Fin m) :
      ψ y * b y ^ 2 ≤ c * ψ y * a ^ 2 + (4 * B + 2) * (b y - a) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (sq_step (a := a) (b := b y) hB) (hψ₀ y)
    have h2 := mul_le_mul_of_nonneg_right (hψ y)
      (show 0 ≤ (2 * B + 1) * (b y - a) ^ 2 by positivity)
    dsimp [c]
    nlinarith only [h1, h2]
  have hmain : c * (∑ y, P x y * ψ y) * a ^ 2 ≤ ψ x * a ^ 2 := by
    rcases hx with hx | ha
    · exact mul_le_mul_of_nonneg_right (potential_contract hP v hB hmax hrec x hx) (sq_nonneg a)
    · simp [ha]
  calc
    _ ≤ ∑ y, P x y * (c * ψ y * a ^ 2 + (4 * B + 2) * (b y - a) ^ 2) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpoint y) (hP.2.2.1 _ _)
    _ = c * (∑ y, P x y * ψ y) * a ^ 2 +
        (4 * B + 2) * ∑ y, P x y * (b y - a) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ _ := add_le_add_left hmain _

-- A finite stopped-energy inequality. The weight may depend on the fixed
-- future word, and it decreases as more of the backward excursion is exposed.
private lemma stopped_energy {m : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {B : ℝ} (hB : 0 < B)
    (hv : h v = 0) (h₀ : ∀ x, 0 ≤ h x) (hmax : ∀ x, h x ≤ B)
    (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (a : ℕ → ℝ) (a₀ : ∀ k, 0 ≤ a k) (ha : Antitone a)
    (D : ∀ k, Walk m k → ℝ) (D₀ : ∀ u, D 0 u = 0) (n : ℕ) :
    (∑ k ∈ Finset.range n, pathExpect P (root v) (fun u : Walk m (k + 1) =>
      if active v (Fin.init u) ∧ u (Fin.last (k + 1)) = v
      then a (k + 1) * D (k + 1) u ^ 2 else 0)) ≤
    (4 * B + 2) * ∑ k ∈ Finset.range n, pathExpect P (root v) (fun u : Walk m (k + 1) =>
      if active v (Fin.init u) then a (k + 1) * (D (k + 1) u - D k (Fin.init u)) ^ 2 else 0) := by
  let ψ (x : Fin m) := 1 + h x / B
  let W (k : ℕ) := pathExpect P (root v) (fun u : Walk m k =>
    if active v u then a k * (ψ (u (Fin.last k)) * D k u ^ 2) else 0)
  let Hit (k : ℕ) := pathExpect P (root v) (fun u : Walk m (k + 1) =>
    if active v (Fin.init u) ∧ u (Fin.last (k + 1)) = v
    then a (k + 1) * D (k + 1) u ^ 2 else 0)
  let Eng (k : ℕ) := pathExpect P (root v) (fun u : Walk m (k + 1) =>
    if active v (Fin.init u) then a (k + 1) * (D (k + 1) u - D k (Fin.init u)) ^ 2 else 0)
  have hψ (x : Fin m) : 0 ≤ ψ x :=
    add_nonneg zero_le_one (div_nonneg (h₀ x) hB.le)
  have hW (k : ℕ) : 0 ≤ W k := by
    apply Finset.sum_nonneg
    intro u _
    apply mul_nonneg (mul_nonneg (root_nonneg _ _) (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _))
    change 0 ≤ if active v u then a k * (ψ (u (Fin.last k)) * D k u ^ 2) else 0
    split_ifs
    · exact mul_nonneg (a₀ _) (mul_nonneg (hψ _) (sq_nonneg _))
    · exact le_rfl
  have hW₀ : W 0 = 0 := by simp [W, D₀, pathExpect]
  have hstep (k : ℕ) : W (k + 1) + Hit k ≤ W k + (4 * B + 2) * Eng k := by
    dsimp [W, Hit, Eng]
    rw [← expect_add, ← expect_scale, expect_snoc P (root v), expect_snoc P (root v)]
    rw [← expect_add]
    apply expect_mono_weight hP.2.2.1 (root_nonneg v)
    intro u
    by_cases hu : active v u
    · let w (x : Fin m) : Walk m (k + 1) := Fin.snoc u x
      have hsum (x : Fin m) :
          ((if active v (w x) then a (k + 1) *
            (ψ (w x (Fin.last (k + 1))) * D (k + 1) (w x) ^ 2) else 0) +
            (if active v (Fin.init (w x)) ∧ w x (Fin.last (k + 1)) = v
              then a (k + 1) * D (k + 1) (w x) ^ 2 else 0)) =
            a (k + 1) * (ψ x * D (k + 1) (w x) ^ 2) := by
        by_cases hx : x = v <;> simp [w, active_snoc, hu, hx, ψ, hv]
      have hsum' : (∑ x, P (u (Fin.last k)) x *
          ((if active v (w x) then a (k + 1) *
            (ψ (w x (Fin.last (k + 1))) * D (k + 1) (w x) ^ 2) else 0) +
            (if active v (Fin.init (w x)) ∧ w x (Fin.last (k + 1)) = v
              then a (k + 1) * D (k + 1) (w x) ^ 2 else 0))) =
            ∑ x, P (u (Fin.last k)) x * (a (k + 1) * (ψ x * D (k + 1) (w x) ^ 2)) :=
        Finset.sum_congr rfl fun x _ => congrArg (P (u (Fin.last k)) x * ·) (hsum x)
      change (∑ x, P (u (Fin.last k)) x *
          ((if active v (w x) then a (k + 1) *
            (ψ (w x (Fin.last (k + 1))) * D (k + 1) (w x) ^ 2) else 0) +
            (if active v (Fin.init (w x)) ∧ w x (Fin.last (k + 1)) = v
              then a (k + 1) * D (k + 1) (w x) ^ 2 else 0))) ≤ _
      rw [hsum']
      simp only [w, hu, if_true, Fin.init_snoc]
      have hx : u (Fin.last k) ≠ v ∨ D k u = 0 := by
        cases k with
        | zero => exact Or.inr (D₀ u)
        | succ k =>
          exact Or.inl (hu (Fin.last k))
      have ht := potential_step hP hB h₀ hmax v hrec (u (Fin.last k)) (D k u)
        (fun x => D (k + 1) (Fin.snoc u x)) hx
      have he := mul_le_mul_of_nonneg_left ht (a₀ (k + 1))
      have hL : (∑ x, P (u (Fin.last k)) x *
          (a (k + 1) * (ψ x * D (k + 1) (Fin.snoc u x) ^ 2))) =
          a (k + 1) * ∑ x, P (u (Fin.last k)) x *
            (ψ x * D (k + 1) (Fin.snoc u x) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
      have hR : (∑ x, P (u (Fin.last k)) x *
          ((4 * B + 2) * (a (k + 1) * (D (k + 1) (Fin.snoc u x) - D k u) ^ 2))) =
          (4 * B + 2) * a (k + 1) * ∑ x, P (u (Fin.last k)) x *
            (D (k + 1) (Fin.snoc u x) - D k u) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hL, hR]
      have hb := mul_le_mul_of_nonneg_right (ha (Nat.le_succ k))
        (mul_nonneg (hψ (u (Fin.last k))) (sq_nonneg (D k u)))
      nlinarith only [he, hb]
    · simp [active_snoc, hu]
  have htel (K : ℕ) : W K + ∑ k ∈ Finset.range K, Hit k ≤
      (4 * B + 2) * ∑ k ∈ Finset.range K, Eng k := by
    induction K with
    | zero => simp [hW₀]
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih, hstep K]
  exact (le_add_of_nonneg_left (hW n)).trans (htel n)

private lemma expect_root_start {m k : ℕ} (P : StateKernel m) (v : Fin m)
    (F : Walk m k → ℝ) :
    pathExpect P (root v) F = moveExpect P v (fun b => F (Fin.cons v b)) := by
  rw [expect_start]
  simp [root, ite_mul]

private lemma expect_reverse {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : Walk m k → ℝ) :
    pathExpect P π F = pathExpect P π (fun w => F (revPath w)) := by
  unfold pathExpect
  rw [← Equiv.sum_comp revPath]
  simp_rw [pathWeight_rev hP]

private def horizonPrefix {m k L : ℕ} (w : Walk m L) (hk : k ≤ L) : Walk m k :=
  fun i => w ⟨i.val, by omega⟩

private lemma expect_horizonPrefix {m k L : ℕ} {P : StateKernel m} {π μ : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hk : k ≤ L) (F : Walk m k → ℝ) :
    pathExpect P μ (fun w : Walk m L => F (horizonPrefix w hk)) = pathExpect P μ F := by
  induction L generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ L ih =>
    by_cases h : k = L + 1
    · subst k
      rfl
    · let hk' : k ≤ L := by omega
      change pathExpect P μ (fun w : Walk m (L + 1) =>
        F (horizonPrefix (Fin.init w) hk')) = _
      exact (pathExpect_init hP.2.2.2.1 _).trans (ih hk' F)

private lemma node_horizonPrefix {m k L : ℕ} (w : Walk m L) (hk : k ≤ L)
    (i : ℕ) (hi : i ≤ k) :
    node (horizonPrefix w hk) i = node w i := by
  rw [node_eq _ _ hi, node_eq _ _ (hi.trans hk)]
  rfl

private lemma rev_init_tail {m k : ℕ} (u : Walk m (k + 1)) :
    revPath (Fin.init u) = Fin.tail (revPath u) := by
  funext i
  simp [revPath, Fin.init, Fin.tail, Fin.rev_succ]

private lemma joinAt_tail {m k l : ℕ} (u : Walk m (k + 1)) (b : Word m l) :
    Fin.tail (joinAt u b) = (fun i : Fin (k + l + 1) =>
      joinAt (Fin.tail u) b i) ∘ Fin.cast (by omega) := by
  funext i
  simp only [Function.comp_apply, Fin.tail, joinAt, Fin.val_cast, Fin.val_succ]
  by_cases h : i.val ≤ k
  · rw [dif_pos (by omega), dif_pos h]
    rfl
  · rw [dif_neg (by omega), dif_neg h]
    apply congrArg b
    exact Fin.ext (by dsimp; omega)

private lemma joinAt_mid {m k l : ℕ} (u : Walk m k) (b : Word m l) :
    node (joinAt u b) k = u (Fin.last k) := by
  rw [node_eq _ _ (by omega), joinAt_pre _ _ _ le_rfl]
  rfl

private lemma joinAt_start {m k l : ℕ} (u : Walk m k) (b : Word m l) :
    node (joinAt u b) 0 = u 0 := by
  rw [node_eq _ _ (by omega), joinAt_pre _ _ _ (Nat.zero_le k)]
  rfl

private def suffixSteps {m k l : ℕ} (w : Walk m (k + l)) : Word m l :=
  fun i => w ⟨k + 1 + i.val, by omega⟩

private lemma joinAt_eta {m k l : ℕ} (w : Walk m (k + l)) :
    joinAt (horizonPrefix (k := k) w (by omega)) (suffixSteps w) = w :=
  joinAtEquiv.right_inv w

private lemma expect_center {m k l : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (G : Walk m k → Word m l → ℝ) :
    (∑ v, π v * moveExpect P v (fun a =>
      moveExpect P v (fun b => G (Fin.cons v a) b))) =
    pathExpect P π (fun w : Walk m (k + l) =>
      G (revPath (horizonPrefix w (by omega))) (suffixSteps w)) := by
  symm
  rw [splitExpect (k := k) (l := l)]
  have hpre (u : Walk m k) (b : Word m l) :
      horizonPrefix (k := k) (joinAt u b) (by omega) = u := by
    funext i
    exact joinAt_pre u b ⟨i.val, by omega⟩ (by
      change i.val ≤ k
      exact Nat.le_of_lt_succ i.isLt)
  have hsuf (u : Walk m k) (b : Word m l) : suffixSteps (k := k) (joinAt u b) = b := by
    funext i
    rw [suffixSteps, joinAt_post _ _ _ (by change k < k + 1 + i.val; omega)]
    apply congrArg b
    exact Fin.ext (by change k + 1 + i.val - (k + 1) = i.val; omega)
  simp only [hpre, hsuf]
  rw [expect_reverse hP, expect_start]
  have hrev (u : Walk m k) : revPath (revPath u) = u := revPath.left_inv u
  have hlast (u : Walk m k) : revPath u (Fin.last k) = u 0 := by simp [revPath]
  simp only [hrev, hlast, Fin.cons_zero]

private lemma expect_center_anchor {m k l : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (A : Finset (Fin m)) (G : Fin m → Walk m k → Word m l → ℝ) :
    (∑ v ∈ A, π v * pathExpect P (root v) (fun u =>
      moveExpect P v (fun b => G v u b))) =
      pathExpect P π (fun w : Walk m (k + l) =>
        if node w k ∈ A then G (node w k) (revPath (horizonPrefix w (by omega))) (suffixSteps w)
        else 0) := by
  have h := expect_center hP
    (fun u : Walk m k => fun b : Word m l => if u 0 ∈ A then G (u 0) u b else 0)
  have hmid (w : Walk m (k + l)) : revPath (horizonPrefix (k := k) w (by omega)) 0 = node w k := by
    rw [node_eq _ _ (by omega)]
    simp [revPath, horizonPrefix]
  simp only [hmid] at h
  rw [← h]
  have hA : (Finset.univ.filter (fun v => v ∈ A)) = A := by simp
  conv_lhs => rw [← hA, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [expect_root_start]
  by_cases hv : v ∈ A
  · simp [hv]
  · simp [hv, moveExpect]

private def futureHits {m n : ℕ} (v : Fin m) (b : Word m n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1 - k),
    if node (Fin.cons v b) j = v then 1 else 0

private lemma futureHits_nonneg {m n : ℕ} (v : Fin m) (b : Word m n) (k : ℕ) :
    0 ≤ futureHits v b k :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

private lemma futureHits_antitone {m n : ℕ} (v : Fin m) (b : Word m n) :
    Antitone (futureHits v b) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le_sub_left hij _))
  intro x _ _
  split_ifs <;> norm_num

private def reversedDiff {m n k : ℕ} (f : Counts m → ℝ) (u : Walk m k) (b : Word m n) : ℝ :=
  window n f (joinAt (revPath u) b) 0 - window n f (Fin.cons (u 0) b) 0

private lemma reversedDiff_zero {m n : ℕ} (f : Counts m → ℝ) (u : Walk m 0) (b : Word m n) :
    reversedDiff f u b = 0 := by
  unfold reversedDiff
  rw [sub_eq_zero]
  unfold window
  congr 2
  funext i
  have hi := i.isLt
  simp only [Nat.zero_add]
  rw [node_eq _ _ (by omega), node_eq _ _ (by omega)]
  by_cases h : i.val = 0
  · rw [joinAt_pre _ _ _ (by change i.val ≤ 0; omega)]
    rw [show (⟨i.val, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext h, Fin.cons_zero]
    exact congrArg u (@Subsingleton.elim (Fin 1) inferInstance _ _)
  · rw [joinAt_post _ _ _ (by change 0 < i.val; omega)]
    let j : Fin n := ⟨i.val - 1, by omega⟩
    rw [show (⟨i.val, by omega⟩ : Fin (n + 1)) = j.succ from Fin.ext (by dsimp [j]; omega),
      Fin.cons_succ]

private lemma reversedDiff_step {m n k : ℕ} (f : Counts m → ℝ) (u : Walk m (k + 1))
    (b : Word m n) :
    reversedDiff f u b - reversedDiff f (Fin.init u) b =
      window n f (joinAt (revPath u) b) 0 - window n f (joinAt (revPath u) b) 1 := by
  unfold reversedDiff
  rw [show Fin.init u 0 = u 0 from rfl]
  have h : window n f (joinAt (revPath (Fin.init u)) b) 0 =
      window n f (joinAt (revPath u) b) 1 := by
    unfold window
    congr 2
    funext i
    have hi := i.isLt
    rw [node_eq _ _ (by omega), node_eq _ _ (by omega), rev_init_tail]
    have ht := congrFun (joinAt_tail (revPath u) b) ⟨i.val, by omega⟩
    change joinAt (Fin.tail (revPath u)) b ⟨0 + i.val, by omega⟩ =
      joinAt (revPath u) b ⟨1 + i.val, by omega⟩
    simpa only [Fin.tail, Function.comp_apply, Fin.cast_mk, Fin.succ_mk, zero_add, Nat.add_comm 1]
      using ht.symm
  rw [h]
  ring

private def firstMarked {m L : ℕ} (v : Fin m) (k : ℕ) (w : Walk m L) : Prop :=
  node w (k + 1) = v ∧ ∀ j ∈ Finset.range k, node w (j + 1) ≠ v

private lemma firstMarked_unique {m L k l : ℕ} (v : Fin m) (w : Walk m L)
    (hk : firstMarked v k w) (hl : firstMarked v l w) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim (hl.2 k (Finset.mem_range.mpr h) hk.1)
  · exact h
  · exact False.elim (hk.2 l (Finset.mem_range.mpr h) hl.1)

private lemma firstMarked_reverse {m k l : ℕ} (v : Fin m) (w : Walk m (k + 1 + l)) :
    firstMarked v k w ↔ node w (k + 1) = v ∧
      active v (Fin.init (revPath (horizonPrefix (k := k + 1) w (by omega)))) := by
  unfold firstMarked active
  refine and_congr_right (fun _ => ?_)
  have ht (i : Fin k) :
      Fin.init (revPath (horizonPrefix (k := k + 1) w (by omega))) i.succ =
        node w (i.rev.val + 1) := by
    rw [node_eq _ _ (by have := i.rev.isLt; omega)]
    apply congrArg w
    exact Fin.ext (by
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      have := i.isLt
      omega)
  constructor
  · intro h i
    rw [ht]
    exact h i.rev.val (Finset.mem_range.mpr i.rev.isLt)
  · intro h j hj
    let t : Fin k := ⟨j, Finset.mem_range.mp hj⟩
    simpa only [ht, Fin.rev_rev] using h t.rev

private def markedMass {m n : ℕ} (v : Fin m) (k : ℕ) (w : Walk m n) : ℝ :=
  ∑ j ∈ Finset.range (n + 1 - (k + 1)),
    if node w (k + 1 + j) = v then 1 else 0

private lemma futureHits_markedMass {m n k : ℕ} (w : Walk m (k + 1 + n)) :
    futureHits (node w (k + 1)) (suffixSteps (k := k + 1) w) (k + 1) =
      ∑ j ∈ Finset.range (n + 1 - (k + 1)),
        if node w (k + 1 + j) = node w (k + 1) then 1 else 0 := by
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hk : j ≤ n := by omega
  rw [node_eq _ _ hk]
  cases j with
  | zero => simp
  | succ j =>
    change (if w ⟨k + 1 + 1 + j, by omega⟩ = node w (k + 1) then 1 else 0) = _
    rw [node_eq w (k + 1 + (j + 1)) (by omega)]
    have he : w ⟨k + 1 + 1 + j, by omega⟩ = w ⟨k + 1 + (j + 1), by omega⟩ :=
      congrArg w (Fin.ext (by dsimp; omega))
    rw [he]

private lemma markedMass_le {m n : ℕ} (v : Fin m) (k : ℕ) (w : Walk m n) :
    markedMass v k w ≤ ∑ t ∈ Finset.range n, if node w (t + 1) = v then (1 : ℝ) else 0 := by
  by_cases hk : k ≤ n
  · have hs := Finset.sum_range_add
      (fun t => if node w (t + 1) = v then (1 : ℝ) else 0) k (n - k)
    rw [Nat.add_sub_of_le hk] at hs
    rw [hs]
    unfold markedMass
    rw [show n + 1 - (k + 1) = n - k by omega]
    have he (j : ℕ) : k + 1 + j = k + j + 1 := by omega
    simp only [he]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  · simp only [markedMass, show n + 1 - (k + 1) = 0 by omega, Finset.range_zero,
      Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma charge_complete {m n : ℕ} (A : Finset (Fin m)) (w : Walk m n) :
    (∑ v ∈ A, ∑ k ∈ Finset.range n, if firstMarked v k w then markedMass v k w else 0) ≤ n := by
  calc
    _ ≤ ∑ v ∈ A, ∑ t ∈ Finset.range n, if node w (t + 1) = v then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro v _
      by_cases he : ∃ k ∈ Finset.range n, firstMarked v k w
      · obtain ⟨k, hk, hmark⟩ := he
        have h : ∀ l, firstMarked v l w ↔ l = k := fun l =>
          ⟨fun hl => firstMarked_unique v w hl hmark, fun el => el ▸ hmark⟩
        simp only [h, Finset.sum_ite_eq', hk, if_true]
        exact markedMass_le v k w
      · push Not at he
        rw [Finset.sum_eq_zero (fun k hk => if_neg (he k hk))]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ t ∈ Finset.range n, if node w (t + 1) ∈ A then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq]
    _ ≤ ∑ _t ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = _ := by simp

private def completeCost {m : ℕ} (n : ℕ) (P : StateKernel m) (f : Counts m → ℝ) (v : Fin m) : ℝ :=
  moveExpect (l := n) P v fun b =>
    ∑ k ∈ Finset.range n, pathExpect P (root v) (fun u : Walk m (k + 1) =>
      if active v (Fin.init u) ∧ u (Fin.last (k + 1)) = v
      then futureHits v b (k + 1) * reversedDiff f u b ^ 2 else 0)

private def markedCompleteEnergy {m n k : ℕ} (f : Counts m → ℝ) (v : Fin m)
    (u : Walk m (k + 1)) (b : Word m n) : ℝ :=
  if active v (Fin.init u) then futureHits v b (k + 1) *
    (reversedDiff f u b - reversedDiff f (Fin.init u) b) ^ 2 else 0

private lemma moveExpect_sum {ι : Type*} {m l : ℕ} (P : StateKernel m) (v : Fin m)
    (s : Finset ι) (G : ι → Word m l → ℝ) :
    moveExpect P v (fun b => ∑ i ∈ s, G i b) = ∑ i ∈ s, moveExpect P v (G i) := by
  simp only [moveExpect, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma moveExpect_comm {m k l : ℕ} (P : StateKernel m) (v : Fin m)
    (G : Walk m k → Word m l → ℝ) :
    moveExpect P v (fun b => pathExpect P (root v) (fun u => G u b)) =
      pathExpect P (root v) (fun u => moveExpect P v (fun b => G u b)) := by
  simp only [moveExpect, pathExpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

private lemma markedComplete_shift {m n k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (A : Finset (Fin m)) (hk : k < n) :
    (∑ v ∈ A, π v * pathExpect P (root v) (fun u : Walk m (k + 1) =>
      moveExpect (l := n) P v (markedCompleteEnergy f v u))) =
      pathExpect P π (fun w : Walk m n =>
        (∑ v ∈ A, if firstMarked v k w then markedMass v k w else 0) *
          (window n f w 0 - window n f w 1) ^ 2) := by
  rw [expect_center_anchor hP A]
  rw [← expect_horizonPrefix hP (show n ≤ k + 1 + n by omega)]
  congr 1
  funext w
  have ht : ∀ t, t ≤ n → node (horizonPrefix (k := n) w (by omega)) t = node w t :=
    node_horizonPrefix w (by omega)
  have hfirst (v : Fin m) :
      firstMarked v k (horizonPrefix (k := n) w (by omega)) ↔ firstMarked v k w := by
    unfold firstMarked
    rw [ht (k + 1) (by omega)]
    refine and_congr_right (fun _ => ?_)
    constructor <;> intro H j hj <;>
      simpa only [ht (j + 1) (by have := Finset.mem_range.mp hj; omega)] using H j hj
  have hmarks (v : Fin m) : markedMass v k (horizonPrefix (k := n) w (by omega)) =
      ∑ j ∈ Finset.range (n + 1 - (k + 1)), if node w (k + 1 + j) = v then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [ht (k + 1 + j) (by have := Finset.mem_range.mp hj; omega)]
  have hwin (t : ℕ) (hh : t ≤ 1) :
      window n f (horizonPrefix (k := n) w (by omega)) t = window n f w t := by
    unfold window
    congr 2
    funext i
    exact ht _ (by have := i.isLt; omega)
  have hr (u : Walk m (k + 1)) : revPath (revPath u) = u := revPath.left_inv u
  have hf := firstMarked_reverse (node w (k + 1)) w
  rw [and_iff_right rfl] at hf
  simp only [markedCompleteEnergy, reversedDiff_step, hr,
    joinAt_eta, hfirst, hmarks, hwin 0 (by omega), hwin 1 (by omega)]
  rw [← hf]
  have hsum : (∑ x ∈ A, if firstMarked x k w then
      ∑ j ∈ Finset.range (n + 1 - (k + 1)), if node w (k + 1 + j) = x then (1 : ℝ) else 0
      else 0) = if node w (k + 1) ∈ A then
        if firstMarked (node w (k + 1)) k w then
          ∑ j ∈ Finset.range (n + 1 - (k + 1)), if node w (k + 1 + j) = node w (k + 1) then 1 else 0
        else 0 else 0 := by
    unfold firstMarked
    by_cases hv : node w (k + 1) ∈ A
    · rw [if_pos hv]
      apply Finset.sum_eq_single
      · intro x _ hx
        exact if_neg fun h => hx h.1.symm
      · exact fun h => (h hv).elim
    · rw [if_neg hv]
      apply Finset.sum_eq_zero
      intro x hx
      apply if_neg
      intro h
      exact hv (h.1.symm ▸ hx)
  rw [hsum]
  split_ifs with hA havoid
  · rw [futureHits_markedMass]
  all_goals ring

private lemma slide_expect_eq {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f : Counts m → ℝ) :
    pathExpect P π (fun w : Walk m n => (window n f w 0 - window n f w 1) ^ 2) =
      2 * windowEnergy n P π f := by
  have hshift (w : Walk m n) :
      window n f w 0 = f (occupation (fun i : Fin n => w i.castSucc)) ∧
      window n f w 1 = f (occupation (fun i : Fin n => w i.succ)) := by
    constructor <;> unfold window <;> congr 2 <;> funext i
    · rw [node_eq _ _ (by have := i.isLt; omega)]
      exact congrArg w (Fin.ext (Nat.zero_add _))
    · rw [node_eq _ _ (by have := i.isLt; omega)]
      exact congrArg w (Fin.ext (by dsimp; omega))
  simp_rw [(hshift _).1, (hshift _).2]
  unfold pathExpect windowEnergy
  ring

private lemma completeCost_bound {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {B : ℝ} (hB : 0 < B) (A : Finset (Fin m))
    (hA : ∀ v ∈ A, ∃ h : Fin m → ℝ, h v = 0 ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ B) ∧
      ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (f : Counts m → ℝ) :
    ∑ v ∈ A, π v * completeCost n P f v ≤ (4 * B + 2) * (2 * (n : ℝ) * windowEnergy n P π f) := by
  let e (v : Fin m) (k : ℕ) := pathExpect P (root v) (fun u : Walk m (k + 1) =>
    moveExpect (l := n) P v (markedCompleteEnergy f v u))
  have he (v : Fin m) (hv : v ∈ A) :
      completeCost n P f v ≤ (4 * B + 2) * ∑ k ∈ Finset.range n, e v k := by
    obtain ⟨h, hz, h₀, hmax, hrec⟩ := hA v hv
    unfold completeCost
    calc
      _ ≤ moveExpect (l := n) P v (fun b =>
          (4 * B + 2) * ∑ k ∈ Finset.range n, pathExpect P (root v) (fun u : Walk m (k + 1) =>
            markedCompleteEnergy f v u b)) := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left
          (stopped_energy hP v hB hz h₀ hmax hrec (futureHits v b) (futureHits_nonneg v b)
            (futureHits_antitone v b) (fun _ u => reversedDiff f u b) (fun u => reversedDiff_zero f u b) n)
          (moveExpect_nonneg hP _ _)
      _ = _ := by
        have hscale (c : ℝ) (G : Word m n → ℝ) :
            moveExpect P v (fun b => c * G b) = c * moveExpect P v G := by
          simp only [moveExpect, mul_left_comm _ c, Finset.mul_sum]
        simp only [hscale, moveExpect_sum, moveExpect_comm, e]
  have hmark : (∑ k ∈ Finset.range n, ∑ v ∈ A, π v * e v k) ≤
      2 * (n : ℝ) * windowEnergy n P π f := by
    let Δ (w : Walk m n) := (window n f w 0 - window n f w 1) ^ 2
    have hΔ : pathExpect P π Δ = 2 * windowEnergy n P π f := slide_expect_eq P π f
    rw [show 2 * (n : ℝ) * windowEnergy n P π f = n * pathExpect P π Δ by rw [hΔ]; ring,
      ← expect_scale]
    rw [Finset.sum_congr rfl (fun k hk => markedComplete_shift hP f A (Finset.mem_range.mp hk)),
      ← expect_sum]
    apply expect_mono_weight hP.2.2.1 (fun i => (hP.1 i).le)
    intro w
    rw [← Finset.sum_mul, Finset.sum_comm]
    exact mul_le_mul_of_nonneg_right (charge_complete A w) (sq_nonneg _)
  calc
    _ ≤ ∑ v ∈ A, π v * ((4 * B + 2) * ∑ k ∈ Finset.range n, e v k) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (he v hv) (hP.1 v).le
    _ = (4 * B + 2) * ∑ k ∈ Finset.range n, ∑ v ∈ A, π v * e v k := by
      simp only [mul_left_comm (π _) (4 * B + 2), ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmark (by positivity)

private def lastMarked {m L : ℕ} (v : Fin m) (a b : ℕ) (w : Walk m L) : Prop :=
  node w a = v ∧ ∀ t, a < t → t ≤ b → node w t ≠ v

private lemma lastMarked_unique {m L a a' b : ℕ} (v : Fin m) (w : Walk m L)
    (ha : a ≤ b) (ha' : a' ≤ b) (h : lastMarked v a b w) (h' : lastMarked v a' b w) :
    a = a' := by
  rcases lt_trichotomy a a' with hlt | heq | hlt
  · exact False.elim (h.2 a' hlt ha' h'.1)
  · exact heq
  · exact False.elim (h'.2 a hlt ha h.1)

private def terminalCost {m : ℕ} (n : ℕ) (P : StateKernel m) (f : Counts m → ℝ) (v : Fin m) : ℝ :=
  pathExpect P (root v) (fun u : Walk m n => moveExpect P v (fun b : Word m n =>
    ∑ s ∈ Finset.range n,
      if lastMarked v (n + s) (n + n) (joinAt (revPath u) b)
      then (window n f (joinAt (revPath u) b) n - window n f (joinAt (revPath u) b) (s + 1)) ^ 2
      else 0))

private lemma terminal_telescope {n : ℕ} (W : ℕ → ℝ) (s : ℕ) (hs : s < n) :
    (W n - W (s + 1)) ^ 2 ≤ (n : ℝ) * ∑ j ∈ Finset.range n,
      if s + j + 1 < n then (W (n - (j + 1)) - W (n - j)) ^ 2 else 0 := by
  let d := n - (s + 1)
  have hd : d ≤ n := Nat.sub_le _ _
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d)
    (fun j => W (n - (j + 1)) - W (n - j)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have ht := Finset.sum_range_sub (fun t => W (n - t)) d
  rw [ht, Nat.sub_zero, show n - d = s + 1 by omega, mul_comm] at h
  have hsum : (∑ j ∈ Finset.range d, (W (n - (j + 1)) - W (n - j)) ^ 2) =
      ∑ j ∈ Finset.range n,
        if s + j + 1 < n then (W (n - (j + 1)) - W (n - j)) ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hnon : 0 ≤ ∑ j ∈ Finset.range d, (W (n - (j + 1)) - W (n - j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle := mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ n by exact_mod_cast hd) hnon
  rw [hsum] at hle
  rw [hsum] at h
  have he : (W n - W (s + 1)) ^ 2 = (W (s + 1) - W n) ^ 2 := by ring
  exact he.le.trans (h.trans hle)

private lemma terminalCost_stationary {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (A : Finset (Fin m)) :
    (∑ v ∈ A, π v * terminalCost n P f v) =
      pathExpect P π (fun w : Walk m (n + n) =>
        if node w n ∈ A then ∑ s ∈ Finset.range n,
          if lastMarked (node w n) (n + s) (n + n) w then
            (window n f w n - window n f w (s + 1)) ^ 2 else 0
        else 0) := by
  unfold terminalCost
  rw [expect_center_anchor hP A]
  have hrev (u : Walk m n) : revPath (revPath u) = u := revPath.left_inv u
  simp only [hrev, joinAt_eta]

private lemma node_segment {m L k : ℕ} (w : Walk m L) (s : ℕ) (h : s + k ≤ L)
    (t : ℕ) (ht : t ≤ k) :
    node (segment w s h) t = node w (s + t) := by
  rw [node_eq _ _ ht, node_eq _ _ (by omega)]
  rfl

private lemma window_segment {m L n k : ℕ} (f : Counts m → ℝ) (w : Walk m L)
    (s : ℕ) (h : s + k ≤ L) (t : ℕ) (ht : t + n ≤ k + 1) :
    window n f (segment w s h) t = window n f w (s + t) := by
  unfold window
  congr 2
  funext i
  rw [node_segment _ _ _ _ (by have := i.isLt; omega), Nat.add_assoc]

private lemma lastMarked_segment {m L k : ℕ} (w : Walk m L) (s : ℕ) (h : s + k ≤ L)
    (a b : ℕ) (ha : a ≤ b) (hb : b ≤ k) (v : Fin m) :
    lastMarked v a b (segment w s h) ↔ lastMarked v (s + a) (s + b) w := by
  unfold lastMarked
  rw [node_segment _ _ _ _ (ha.trans hb)]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro H j hj hj'
    have he : s + (j - s) = j := by omega
    rw [← he, ← node_segment w s h (j - s) (by omega)]
    exact H (j - s) (by omega) (by omega)
  · intro H j hj hj'
    rw [node_segment _ _ _ _ (hj'.trans hb)]
    exact H _ (by omega) (by omega)

private def terminalMarkedEnergy {m n l : ℕ} (f : Counts m → ℝ) (A : Finset (Fin m))
    (w : Walk m (n + l)) : ℝ :=
  if node w l ∈ A then ∑ s ∈ Finset.range (n - l),
    if lastMarked (node w l) (l + s) (n + l) w then
      (window n f w 0 - window n f w 1) ^ 2 else 0
  else 0

private lemma terminal_mark_shift {m n j : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (A : Finset (Fin m)) (hj : j < n) :
    pathExpect P π (fun w : Walk m (n + n) =>
      if node w n ∈ A then ∑ s ∈ Finset.range n,
        if s + j + 1 < n ∧ lastMarked (node w n) (n + s) (n + n) w then
          (window n f w (n - (j + 1)) - window n f w (n - j)) ^ 2 else 0
      else 0) =
    pathExpect P π (terminalMarkedEnergy (n := n) (l := j + 1) f A) := by
  let t := n - (j + 1)
  have ht : t + (n + (j + 1)) ≤ n + n := by omega
  rw [← pathExpect_segment hP t ht]
  congr 1
  funext w
  have hn : t + (j + 1) = n := by omega
  rw [terminalMarkedEnergy, node_segment _ _ _ _ (by omega), hn]
  by_cases hv : node w n ∈ A
  · simp only [hv, if_true]
    have hf : (Finset.range n).filter (fun s => s + j + 1 < n) =
        Finset.range (n - (j + 1)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← hf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s + j + 1 < n
    · have hlast := lastMarked_segment w t ht (j + 1 + s) (n + (j + 1))
        (by omega) le_rfl (node w n)
      rw [show t + (j + 1 + s) = n + s by omega,
        show t + (n + (j + 1)) = n + n by omega] at hlast
      simp only [hs, true_and, if_true, hlast]
      rw [window_segment _ _ _ _ _ (by omega), window_segment _ _ _ _ _ (by omega)]
      simp only [Nat.add_zero, show t + 1 = n - j by omega]
      split_ifs <;> rfl
    · simp [hs]
  · simp [hv]

private lemma node_joinAt_pre {m n l : ℕ} (u : Walk m n) (b : Word m l)
    (t : ℕ) (ht : t ≤ n) : node (joinAt u b) t = node u t := by
  rw [node_eq _ _ (by omega), node_eq _ _ ht, joinAt_pre _ _ _ ht]

private lemma lastMarked_joinAt {m n l : ℕ} (v : Fin m) (u : Walk m n) (b : Word m l)
    (a : ℕ) (ha : a ≤ n) :
    lastMarked v a (n + l) (joinAt u b) ↔ lastMarked v a n u ∧ ∀ i, b i ≠ v := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← node_joinAt_pre u b a ha]
      exact h.1
    · intro t h₁ h₂
      rw [← node_joinAt_pre u b t h₂]
      exact h.2 t h₁ (by omega)
    · intro i
      have h' := h.2 (n + 1 + i.val) (by omega) (by have := i.isLt; omega)
      rw [node_eq _ _ (by have := i.isLt; omega),
        joinAt_post _ _ _ (by change n < n + 1 + i.val; omega)] at h'
      have hi : (⟨n + 1 + i.val - (n + 1), by omega⟩ : Fin l) = i := by
        exact Fin.ext (by dsimp; omega)
      simpa only [hi] using h'
  · rintro ⟨h, hb⟩
    refine ⟨(node_joinAt_pre u b a ha).trans h.1, ?_⟩
    intro t h₁ h₂
    by_cases ht : t ≤ n
    · rw [node_joinAt_pre _ _ _ ht]
      exact h.2 t h₁ ht
    · rw [node_eq _ _ h₂, joinAt_post _ _ _ (lt_of_not_ge ht)]
      exact hb _

private lemma terminal_mark_bound {m n l : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {B : ℝ} (hB : 0 < B) (A : Finset (Fin m))
    (hA : ∀ v ∈ A, ∃ h : Fin m → ℝ, (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ B) ∧
      ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (f : Counts m → ℝ) (hl : l ≤ n) :
    pathExpect P π (terminalMarkedEnergy (n := n) (l := l) f A) ≤
      (2 * ((1 + 1 / (2 * B))⁻¹) ^ l) * (2 * windowEnergy n P π f) := by
  let q := (1 + 1 / (2 * B))⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  rw [← slide_expect_eq, ← expect_scale, splitExpect (k := n) (l := l)]
  apply expect_mono_weight hP.2.2.1 (fun i => (hP.1 i).le)
  intro u
  let v := node u l
  let x := u (Fin.last n)
  let Δ := (window n f u 0 - window n f u 1) ^ 2
  have hval (b : Word m l) :
      terminalMarkedEnergy f A (joinAt u b) =
        if v ∈ A then ∑ s ∈ Finset.range (n - l),
          if lastMarked v (l + s) n u ∧ ∀ i, b i ≠ v then Δ else 0
        else 0 := by
    unfold terminalMarkedEnergy
    rw [node_joinAt_pre _ _ _ hl]
    have hw (t : ℕ) (ht : t ≤ 1) : window n f (joinAt u b) t = window n f u t := by
      unfold window
      congr 2
      funext i
      exact node_joinAt_pre _ _ _ (by have := i.isLt; omega)
    simp only [hw 0 (by omega), hw 1 (by omega), v, Δ]
    by_cases hv : node u l ∈ A
    · simp only [hv, if_true]
      apply Finset.sum_congr rfl
      intro s hs
      rw [lastMarked_joinAt _ _ _ _ (by have := Finset.mem_range.mp hs; omega)]
      split_ifs <;> rfl
    · simp only [hv, if_false]
  change moveExpect P x (fun b => terminalMarkedEnergy f A (joinAt u b)) ≤ 2 * q ^ l * Δ
  simp_rw [hval]
  have hnon : 0 ≤ 2 * q ^ l * Δ := by dsimp [Δ]; positivity
  by_cases hv : v ∈ A
  · simp only [hv, if_true]
    by_cases hex : ∃ s ∈ Finset.range (n - l), lastMarked v (l + s) n u
    · obtain ⟨s, hs, hmark⟩ := hex
      have hn : l + s < n := by have := Finset.mem_range.mp hs; omega
      have hx : x ≠ v := by
        have he : node u n = x := node_eq u n le_rfl
        rw [← he]
        exact hmark.2 n hn le_rfl
      have huniq (t : ℕ) (ht : t ∈ Finset.range (n - l)) :
          lastMarked v (l + t) n u ↔ t = s := by
        refine ⟨fun h => ?_, fun h => h ▸ hmark⟩
        have hle : l + t ≤ n := by have := Finset.mem_range.mp ht; omega
        have he := lastMarked_unique v u hle hn.le h hmark
        omega
      have hsum (b : Word m l) : (∑ t ∈ Finset.range (n - l),
          if lastMarked v (l + t) n u ∧ ∀ i, b i ≠ v then Δ else 0) =
          if ∀ i, b i ≠ v then Δ else 0 := by
        by_cases hb : ∀ i, b i ≠ v
        · rw [if_pos hb]
          rw [Finset.sum_congr rfl (fun t ht => if_congr ((and_iff_left hb).trans (huniq t ht)) rfl rfl)]
          rw [Finset.sum_ite_eq']
          exact if_pos hs
        · rw [if_neg hb]
          exact Finset.sum_eq_zero fun t ht => if_neg (fun H => hb H.2)
      simp_rw [hsum]
      have hsurv : moveExpect P x (fun b : Word m l => if ∀ i, b i ≠ v then Δ else 0) =
          survival P v l x * Δ := by
        rw [moveExpect_as_path, survival_as_expect hP, if_neg hx]
        unfold pathExpect
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : active v w
        · have hw' : ∀ i, Fin.tail w i ≠ v := hw
          simp [hw, hw']
        · have hw' : ¬ ∀ i, Fin.tail w i ≠ v := hw
          simp [hw, hw']
      rw [hsurv]
      obtain ⟨h, h₀, hmax, hrec⟩ := hA v hv
      have hpot : 1 + h x / B ≤ 2 := by
        have he := (div_le_iff₀ hB).mpr (show h x ≤ 1 * B by simpa using hmax x)
        linarith only [he]
      have hsurv' : survival P v l x ≤ 2 * q ^ l :=
        (survival_geometric hP v hB h₀ hmax hrec l x).trans
          (mul_le_mul_of_nonneg_right hpot (pow_nonneg hq _))
      exact mul_le_mul_of_nonneg_right hsurv' (sq_nonneg _)
    · push Not at hex
      have hsum (b : Word m l) : (∑ t ∈ Finset.range (n - l),
          if lastMarked v (l + t) n u ∧ ∀ i, b i ≠ v then Δ else 0) = 0 := by
        exact Finset.sum_eq_zero fun t ht => if_neg (fun h => hex t ht h.1)
      simp only [hsum, moveExpect, mul_zero, Finset.sum_const_zero]
      exact hnon
  · simp only [hv, if_false, moveExpect, mul_zero, Finset.sum_const_zero]
    exact hnon

private lemma geometric_tail_sum (B : ℝ) (hB : 0 < B) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((1 + 1 / (2 * B))⁻¹) ^ (j + 1)) ≤ 2 * B := by
  let q := (1 + 1 / (2 * B))⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have he : q + q / (2 * B) = 1 := by
    calc
      _ = q * (1 + 1 / (2 * B)) := by ring
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have htel (j : ℕ) : q ^ (j + 1) / (2 * B) = q ^ j - q ^ (j + 1) := by
    rw [pow_succ]
    linear_combination (q ^ j) * he
  have hsum : (∑ j ∈ Finset.range n, q ^ (j + 1)) / (2 * B) = 1 - q ^ n := by
    rw [Finset.sum_div]
    simp only [htel]
    have ht := Finset.sum_range_sub (fun j => -(q ^ j)) n
    simp only [neg_sub_neg, pow_zero] at ht
    linarith only [ht]
  apply (div_le_one (show 0 < 2 * B by positivity)).mp
  change _ / (2 * B) ≤ 1
  rw [hsum]
  linarith only [pow_nonneg hq n]

private lemma terminalCost_bound {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {B : ℝ} (hB : 0 < B) (A : Finset (Fin m))
    (hA : ∀ v ∈ A, ∃ h : Fin m → ℝ, (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ B) ∧
      ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (f : Counts m → ℝ) :
    ∑ v ∈ A, π v * terminalCost n P f v ≤ (8 * (n : ℝ) * B) * windowEnergy n P π f := by
  let Z (j : ℕ) (w : Walk m (n + n)) : ℝ :=
    if node w n ∈ A then ∑ s ∈ Finset.range n,
      if s + j + 1 < n ∧ lastMarked (node w n) (n + s) (n + n) w then
        (window n f w (n - (j + 1)) - window n f w (n - j)) ^ 2 else 0
    else 0
  rw [terminalCost_stationary hP]
  have hsum : pathExpect P π (fun w : Walk m (n + n) =>
        if node w n ∈ A then ∑ s ∈ Finset.range n,
          if lastMarked (node w n) (n + s) (n + n) w then
            (window n f w n - window n f w (s + 1)) ^ 2 else 0
        else 0) ≤ (n : ℝ) * ∑ j ∈ Finset.range n, pathExpect P π (Z j) := by
    rw [← expect_sum, ← expect_scale]
    apply expect_mono_weight hP.2.2.1 (fun i => (hP.1 i).le)
    intro w
    by_cases hw : node w n ∈ A
    · simp only [Z, hw, if_true]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s hs
      by_cases h : lastMarked (node w n) (n + s) (n + n) w
      · simp only [h, if_true, and_true]
        exact terminal_telescope (window n f w) s (Finset.mem_range.mp hs)
      · simp only [h, if_false, and_false, Finset.sum_const_zero, mul_zero, le_rfl]
    · simp [Z, hw]
  have hE : 0 ≤ windowEnergy n P π f := by
    unfold windowEnergy
    exact div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)) (by norm_num)
  let q := (1 + 1 / (2 * B))⁻¹
  calc
    _ ≤ _ := hsum
    _ ≤ (n : ℝ) * ∑ j ∈ Finset.range n,
        (2 * q ^ (j + 1)) * (2 * windowEnergy n P π f) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show pathExpect P π (Z j) = _ from terminal_mark_shift hP f A hj']
      exact terminal_mark_bound hP hB A hA f (by omega)
    _ = (n : ℝ) * (4 * windowEnergy n P π f) * ∑ j ∈ Finset.range n, q ^ (j + 1) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      have hnE : 0 ≤ (n : ℝ) * (4 * windowEnergy n P π f) :=
        mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by norm_num) hE)
      have hb := mul_le_mul_of_nonneg_left (geometric_tail_sum B hB n) hnE
      exact hb.trans_eq (by ring)

private lemma lastMarked_exists {m L : ℕ} (v : Fin m) (w : Walk m L)
    (h₀ : node w 0 = v) (k : ℕ) :
    ∃ s ∈ Finset.range (k + 1), lastMarked v s k w := by
  induction k with
  | zero => exact ⟨0, by simp, h₀, fun _ h _ => by omega⟩
  | succ k ih =>
    by_cases hk : node w (k + 1) = v
    · exact ⟨k + 1, Finset.mem_range.mpr (by omega), hk, fun _ h _ => by omega⟩
    · obtain ⟨s, hs, hmark⟩ := ih
      refine ⟨s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega),
        hmark.1, ?_⟩
      intro t ht ht'
      by_cases he : t = k + 1
      · simpa only [he] using hk
      · exact hmark.2 t ht (by omega)

private lemma sum_lastMarked {m L k s : ℕ} (v : Fin m) (w : Walk m L)
    (hs : s ∈ Finset.range (k + 1)) (h : lastMarked v s k w) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range (k + 1), (if lastMarked v t k w then g t else 0) = g s := by
  have he (t : ℕ) (ht : t ∈ Finset.range (k + 1)) : lastMarked v t k w ↔ t = s := by
    refine ⟨fun h' => lastMarked_unique v w ?_ ?_ h' h, fun h' => h' ▸ h⟩
    · have := Finset.mem_range.mp ht
      omega
    · have := Finset.mem_range.mp hs
      omega
  rw [Finset.sum_congr rfl (fun t ht => if_congr (he t ht) rfl rfl),
    Finset.sum_ite_eq']
  exact if_pos hs

private lemma node_snoc_pre {m k : ℕ} (u : Walk m k) (x : Fin m) (t : ℕ) (ht : t ≤ k) :
    node (Fin.snoc u x) t = node u t := by
  rw [node_eq _ _ (by omega), node_eq _ _ ht]
  exact Fin.snoc_castSucc _ _ ⟨t, by omega⟩

private lemma node_snoc_last {m k : ℕ} (u : Walk m k) (x : Fin m) :
    node (Fin.snoc u x) (k + 1) = x := by
  rw [node_eq _ _ le_rfl]
  exact Fin.snoc_last _ _

private lemma lastMarked_snoc {m k s : ℕ} (v : Fin m) (u : Walk m k) (x : Fin m) (hs : s ≤ k) :
    lastMarked v s (k + 1) (Fin.snoc u x) ↔ lastMarked v s k u ∧ x ≠ v := by
  unfold lastMarked
  rw [node_snoc_pre _ _ _ hs]
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · intro t ht ht'
      rw [← node_snoc_pre u x t ht']
      exact h.2 t ht (by omega)
    · rw [← node_snoc_last u x]
      exact h.2 (k + 1) (by omega) le_rfl
  · rintro ⟨h, hx⟩
    refine ⟨h.1, ?_⟩
    intro t ht ht'
    by_cases he : t ≤ k
    · rw [node_snoc_pre _ _ _ he]
      exact h.2 t ht he
    · rw [show t = k + 1 by omega, node_snoc_last]
      exact hx

private lemma sum_center_shift {α : Type*} [Fintype α] (p F : α → ℝ)
    (hp : ∑ x, p x = 1) (c : ℝ) :
    (∑ x, p x * (F x - c) ^ 2) =
      (∑ x, p x * (F x - (∑ y, p y * F y)) ^ 2) + ((∑ y, p y * F y) - c) ^ 2 := by
  let a := ∑ x, p x * F x
  have hz : ∑ x, p x * (F x - a) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, sub_self, a]
  calc
    _ = ∑ x, (p x * (F x - a) ^ 2 + p x * (F x - a) * (2 * (a - c)) +
        p x * (a - c) ^ 2) := Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hz, hp, zero_mul, one_mul, add_zero, a]

private def readPrefix {m k : ℕ} (u : Walk m k) (s : ℕ) : Walk m s :=
  fun i => node u i.val

private lemma readPrefix_current {m k : ℕ} (u : Walk m k) : readPrefix u k = u := by
  funext i
  exact node_eq u i.val (Nat.le_of_lt_succ i.isLt)

private lemma readPrefix_snoc {m k : ℕ} (u : Walk m k) (x : Fin m) (s : ℕ) (hs : s ≤ k) :
    readPrefix (Fin.snoc u x) s = readPrefix u s := by
  funext i
  exact node_snoc_pre u x i.val ((Nat.le_of_lt_succ i.isLt).trans hs)

private def prevMarkCost {m : ℕ} (v : Fin m) (M : ∀ t, Walk m t → ℝ)
    (k : ℕ) (u : Walk m (k + 1)) : ℝ :=
  ∑ s ∈ Finset.range (k + 1), if lastMarked v s k (Fin.init u) then
    (M (k + 1) u - M s (readPrefix u s)) ^ 2 else 0

private def sinceMarkCost {m : ℕ} (v : Fin m) (M : ∀ t, Walk m t → ℝ)
    (k : ℕ) (u : Walk m k) : ℝ :=
  ∑ s ∈ Finset.range (k + 1), if lastMarked v s k u then
    (M k u - M s (readPrefix u s)) ^ 2 else 0

private lemma sinceMarkCost_snoc {m : ℕ} (v : Fin m) (M : ∀ t, Walk m t → ℝ)
    (k : ℕ) (u : Walk m k) (x : Fin m) :
    sinceMarkCost v M (k + 1) (Fin.snoc u x) =
      if x = v then 0 else prevMarkCost v M k (Fin.snoc u x) := by
  unfold sinceMarkCost prevMarkCost
  rw [Finset.sum_range_succ, readPrefix_current, sub_self]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), ite_self, add_zero, Fin.init_snoc]
  by_cases hx : x = v
  · rw [if_pos hx]
    exact Finset.sum_eq_zero fun s hs =>
      if_neg (fun h => (lastMarked_snoc v u x (by have := Finset.mem_range.mp hs; omega)).mp h |>.2 hx)
  · rw [if_neg hx]
    apply Finset.sum_congr rfl
    intro s hs
    rw [lastMarked_snoc _ _ _ (by have := Finset.mem_range.mp hs; omega), and_iff_left hx]

private lemma expect_root_ext {m k : ℕ} (P : StateKernel m) (v : Fin m) (F G : Walk m k → ℝ)
    (h : ∀ u, u 0 = v → F u = G u) :
    pathExpect P (root v) F = pathExpect P (root v) G := by
  unfold pathExpect
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u 0 = v
  · rw [h u hu]
  · simp [pathWeight, root, hu]

private lemma meanCheckpoint_step {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (M : ∀ t, Walk m t → ℝ) (k : ℕ)
    (hM : ∀ u : Walk m k, M k u = ∑ x, P (u (Fin.last k)) x * M (k + 1) (Fin.snoc u x)) :
    pathExpect P (root v) (sinceMarkCost v M (k + 1)) +
        pathExpect P (root v) (fun u : Walk m (k + 1) =>
          if node u (k + 1) = v then prevMarkCost v M k u else 0) +
        pathExpect P (root v) (fun u : Walk m k => M k u ^ 2) =
      pathExpect P (root v) (sinceMarkCost v M k) +
        pathExpect P (root v) (fun u : Walk m (k + 1) => M (k + 1) u ^ 2) := by
  have hsplit : pathExpect P (root v) (sinceMarkCost v M (k + 1)) +
      pathExpect P (root v) (fun u : Walk m (k + 1) =>
        if node u (k + 1) = v then prevMarkCost v M k u else 0) =
      pathExpect P (root v) (prevMarkCost v M k) := by
    rw [← expect_add]
    congr 1
    funext u
    have h := sinceMarkCost_snoc v M k (Fin.init u) (u (Fin.last (k + 1)))
    rw [Fin.snoc_init_self] at h
    have he : node u (k + 1) = u (Fin.last (k + 1)) := node_eq _ _ le_rfl
    rw [h, he]
    split_ifs <;> simp
  rw [hsplit, expect_snoc P (root v) (prevMarkCost v M k),
    expect_snoc P (root v) (fun u : Walk m (k + 1) => M (k + 1) u ^ 2)]
  rw [← expect_add, ← expect_add]
  apply expect_root_ext
  intro u hu
  obtain ⟨s, hs, hmark⟩ := lastMarked_exists v u (by simpa [node] using hu) k
  have hs' : s ≤ k := by have := Finset.mem_range.mp hs; omega
  let c := M s (readPrefix u s)
  have hcost (x : Fin m) :
      prevMarkCost v M k (Fin.snoc u x) = (M (k + 1) (Fin.snoc u x) - c) ^ 2 := by
    unfold prevMarkCost
    simp only [Fin.init_snoc]
    rw [sum_lastMarked v u hs hmark, readPrefix_snoc _ _ _ hs']
  have hsince : sinceMarkCost v M k u = (M k u - c) ^ 2 :=
    sum_lastMarked v u hs hmark _
  simp only [hcost, hsince]
  have h1 := sum_center_shift (P (u (Fin.last k)))
    (fun x => M (k + 1) (Fin.snoc u x)) (hP.2.2.2.1 _) c
  have h2 := sum_center_shift (P (u (Fin.last k)))
    (fun x => M (k + 1) (Fin.snoc u x)) (hP.2.2.2.1 _) 0
  simp only [← hM u, sub_zero] at h1 h2
  linarith only [h1, h2]

private lemma varianceCheckpoint {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (M : ∀ t, Walk m t → ℝ)
    (hM : ∀ k < n, ∀ u : Walk m k,
      M k u = ∑ x, P (u (Fin.last k)) x * M (k + 1) (Fin.snoc u x)) :
    variance (pathWeight P (root v)) (M n) =
      (∑ k ∈ Finset.range n, pathExpect P (root v) (fun u : Walk m (k + 1) =>
        if node u (k + 1) = v then prevMarkCost v M k u else 0)) +
        pathExpect P (root v) (sinceMarkCost v M n) := by
  let c := M 0 (fun _ => v)
  let W₂ (k : ℕ) := pathExpect P (root v) (fun u : Walk m k => M k u ^ 2)
  let G (k : ℕ) := pathExpect P (root v) (sinceMarkCost v M k)
  let H (k : ℕ) := pathExpect P (root v) (fun u : Walk m (k + 1) =>
    if node u (k + 1) = v then prevMarkCost v M k u else 0)
  have h₀ (u : Walk m 0) (hu : u 0 = v) : u = fun _ => v := by
    funext i
    rwa [@Subsingleton.elim (Fin 1) inferInstance i 0]
  have hW : W₂ 0 = c ^ 2 := by
    unfold W₂
    rw [expect_root_ext P v _ (fun _ => c ^ 2) (fun u hu => by rw [h₀ u hu])]
    rw [show (fun _ : Walk m 0 => c ^ 2) = fun _ => c ^ 2 * 1 by simp, expect_scale,
      root_mass hP, mul_one]
  have hG : G 0 = 0 := by
    unfold G sinceMarkCost
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, readPrefix_current, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), ite_self, pathExpect, mul_zero, Finset.sum_const_zero]
  have hr (k : ℕ) (hk : k ≤ n) : W₂ k = c ^ 2 + G k + ∑ j ∈ Finset.range k, H j := by
    induction k with
    | zero => simp [hW, hG]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h := meanCheckpoint_step hP v M k (hM k (by omega))
      change G (k + 1) + H k + W₂ k = G k + W₂ (k + 1) at h
      linarith only [h, ih (by omega)]
  have hc (k : ℕ) (hk : k ≤ n) : pathExpect P (root v) (M k) = c := by
    induction k with
    | zero =>
      rw [expect_root_ext P v _ (fun _ => c) (fun u hu => by rw [h₀ u hu])]
      rw [show (fun _ : Walk m 0 => c) = fun _ => c * 1 by simp,
        expect_scale, root_mass hP, mul_one]
    | succ k ih =>
      rw [expect_snoc]
      simp_rw [← hM k (by omega)]
      exact ih (by omega)
  have hd := sum_center_shift (pathWeight P (root v)) (M n)
    (by simpa only [pathExpect, mul_one] using root_mass hP (k := n) v) 0
  simp only [sub_zero] at hd
  change W₂ n = variance (pathWeight P (root v)) (M n) +
    (pathExpect P (root v) (M n)) ^ 2 at hd
  rw [hc n le_rfl] at hd
  change _ = (∑ k ∈ Finset.range n, H k) + G n
  linarith only [hr n le_rfl, hd]

private def letters {m L : ℕ} (u : Walk m L) (s k : ℕ) : Counts m :=
  fun v => ∑ i ∈ Finset.range k, if node u (s + i) = v then 1 else 0

private lemma letters_occupation {m L : ℕ} (u : Walk m L) (s k : ℕ) :
    letters u s k = occupation (fun i : Fin k => node u (s + i.val)) := by
  funext v
  unfold letters occupation
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_boole _ _

private lemma window_letters {m L : ℕ} (f : Counts m → ℝ) (u : Walk m L) (s n : ℕ) :
    window n f u s = f (letters u s n) := by
  rw [letters_occupation]
  rfl

private lemma letters_add {m L : ℕ} (u : Walk m L) (s a b : ℕ) :
    letters u s (a + b) = letters u s a + letters u (s + a) b := by
  funext v
  exact (Finset.sum_range_add (fun i => if node u (s + i) = v then 1 else 0) a b).trans
    (by simp only [← Nat.add_assoc]; rfl)

private lemma letters_prefix {m k L : ℕ} (u : Walk m L) (t : ℕ) (ht : t ≤ k) (hk : k ≤ L) :
    letters (horizonPrefix u hk) 0 t = letters u 0 t := by
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  rw [node_horizonPrefix _ _ _ (by have := Finset.mem_range.mp hi; omega)]

private lemma letters_joinAt_pre {m n l : ℕ} (u : Walk m n) (b : Word m l)
    (t : ℕ) (ht : t ≤ n + 1) : letters (joinAt u b) 0 t = letters u 0 t := by
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  rw [node_joinAt_pre _ _ _ (by have := Finset.mem_range.mp hi; omega)]

private lemma letters_joinAt_post {m n l : ℕ} (u : Walk m n) (b : Word m l)
    (t : ℕ) (ht : t ≤ l + 1) :
    letters (joinAt u b) n t = letters (Fin.cons (u (Fin.last n)) b) 0 t := by
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [Nat.zero_add]
  rw [node_eq _ _ (by omega), node_eq _ _ (by omega)]
  exact if_congr (congrArg (· = x) (joinAt_inc u b ⟨i, by omega⟩) |> Iff.of_eq) rfl rfl

private lemma letter_snoc_count {m k : ℕ} (u : Walk m k) (x : Fin m) :
    letters (Fin.snoc u x) 0 (k + 1) = letters u 0 k +
      fun z => if u (Fin.last k) = z then 1 else 0 := by
  funext z
  unfold letters
  rw [Finset.sum_range_succ, Nat.zero_add, node_snoc_pre _ _ _ le_rfl, node_eq _ _ le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [node_snoc_pre _ _ _ (by have := Finset.mem_range.mp hi; omega)]

private lemma letter_cons_count {m k : ℕ} (x : Fin m) (u : Walk m k) :
    letters (Fin.cons x u) 0 (k + 1) =
      (fun z => if x = z then 1 else 0) + letters u 0 k := by
  funext z
  unfold letters
  rw [Finset.sum_range_succ']
  change (∑ i ∈ Finset.range k, if node (Fin.cons x u) (0 + (i + 1)) = z then 1 else 0) +
    (if node (Fin.cons x u) (0 + 0) = z then 1 else 0) = _
  simp only [Nat.zero_add]
  have h₀ : node (Fin.cons x u) 0 = x := node_eq _ _ (Nat.zero_le _)
  rw [h₀]
  change (∑ i ∈ Finset.range k, if node (Fin.cons x u) (i + 1) = z then (1 : ℕ) else 0) +
    (if x = z then 1 else 0) = (if x = z then 1 else 0) +
      ∑ i ∈ Finset.range k, if node u i = z then 1 else 0
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [node_eq _ _ (by omega), node_eq _ _ (by omega)]
  exact if_congr Iff.rfl rfl rfl

private def countMean {m : ℕ} (P : StateKernel m) (f : Counts m → ℝ)
    (k : ℕ) (c : Counts m) (x : Fin m) : ℝ :=
  pathExpect (n := k) P (root x) (fun u => f (c + letters u 0 k))

private lemma countMean_succ {m k : ℕ} (P : StateKernel m) (f : Counts m → ℝ)
    (c : Counts m) (x : Fin m) :
    countMean P f (k + 1) c x =
      ∑ y, P x y * countMean P f k (c + fun z => if x = z then 1 else 0) y := by
  unfold countMean
  rw [expect_cons]
  simp only [root, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro y _
  rw [expect_root_start]
  congr 1
  unfold moveExpect
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [letter_cons_count x (Fin.cons y b), add_assoc]

private lemma countMean_zero {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (c : Counts m) (x : Fin m) :
    countMean P f 0 c x = f c := by
  have he (u : Walk m 0) : letters u 0 0 = 0 := by ext; simp [letters]
  simp only [countMean, he, add_zero]
  rw [show (fun _ : Walk m 0 => f c) = fun _ => f c * 1 by simp, expect_scale, root_mass hP, mul_one]

private def windowMean {m : ℕ} (n : ℕ) (P : StateKernel m) (f : Counts m → ℝ)
    (k : ℕ) (u : Walk m k) : ℝ :=
  countMean P f (n - k) (letters u 0 k) (u (Fin.last k))

private lemma windowMean_step {m n k : ℕ} (P : StateKernel m) (f : Counts m → ℝ)
    (hk : k < n) (u : Walk m k) :
    windowMean n P f k u = ∑ x, P (u (Fin.last k)) x *
      windowMean n P f (k + 1) (Fin.snoc u x) := by
  unfold windowMean
  rw [show n - k = (n - (k + 1)) + 1 by omega, countMean_succ]
  simp only [letter_snoc_count, Fin.snoc_last]

private lemma countMean_extend {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (c : Counts m) (x : Fin m)
    (k : ℕ) (hk : k ≤ L) :
    countMean P f k c x = pathExpect (n := L) P (root x) (fun u => f (c + letters u 0 k)) := by
  unfold countMean
  rw [← expect_horizonPrefix hP hk]
  simp only [letters_prefix _ _ le_rfl hk]

private lemma countMean_diff {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (x : Fin m)
    (a b : Counts m) (s t : ℕ) (hs : s ≤ L) (ht : t ≤ L) :
    (countMean P f s a x - countMean P f t b x) ^ 2 ≤
      pathExpect (n := L) P (root x) (fun u =>
        (f (a + letters u 0 s) - f (b + letters u 0 t)) ^ 2) := by
  rw [countMean_extend hP f a x s hs, countMean_extend hP f b x t ht]
  let F (u : Walk m L) := f (a + letters u 0 s) - f (b + letters u 0 t)
  have hm : pathExpect P (root x) F =
      pathExpect (n := L) P (root x) (fun u => f (a + letters u 0 s)) -
      pathExpect (n := L) P (root x) (fun u => f (b + letters u 0 t)) := by
    simp only [F, pathExpect, mul_sub, Finset.sum_sub_distrib]
  rw [← hm]
  have he := sum_center_shift (pathWeight P (root x)) F
    (by simpa only [pathExpect, mul_one] using root_mass hP (k := L) x) 0
  simp only [sub_zero] at he
  change pathExpect P (root x) (fun u => F u ^ 2) =
    pathExpect P (root x) (fun u => (F u - pathExpect P (root x) F) ^ 2) +
      pathExpect P (root x) F ^ 2 at he
  rw [he]
  apply le_add_of_nonneg_left
  exact Finset.sum_nonneg fun u _ => mul_nonneg
    (mul_nonneg (root_nonneg _ _) (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)) (sq_nonneg _)

private lemma node_readPrefix {m L : ℕ} (u : Walk m L) (s i : ℕ) (hi : i ≤ s) :
    node (readPrefix u s) i = node u i := by
  rw [node_eq _ _ hi]
  rfl

private lemma windowMean_readPrefix {m n L : ℕ} (P : StateKernel m) (f : Counts m → ℝ)
    (u : Walk m L) (s : ℕ) :
    windowMean n P f s (readPrefix u s) = countMean P f (n - s) (letters u 0 s) (node u s) := by
  unfold windowMean
  have he : letters (readPrefix u s) 0 s = letters u 0 s := by
    funext x
    apply Finset.sum_congr rfl
    intro i hi
    rw [node_readPrefix _ _ _ (by have := Finset.mem_range.mp hi; omega)]
  rw [he]
  rfl

private lemma windowMean_at_end {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (u : Walk m n) :
    windowMean n P f n u = f (letters u 0 n) := by
  unfold windowMean
  rw [Nat.sub_self, countMean_zero hP]

private lemma node_joinAt_from {m k l : ℕ} (u : Walk m k) (b : Word m l)
    (i : ℕ) (hi : i ≤ l) :
    node (joinAt u b) (k + i) = node (Fin.cons (u (Fin.last k)) b) i := by
  rw [node_eq _ _ (by omega), node_eq _ _ hi]
  exact joinAt_inc u b ⟨i, by omega⟩

private lemma lastMarked_joinAt_from {m k l : ℕ} (u : Walk m k) (b : Word m l)
    (v : Fin m) (s : ℕ) (hs : s ≤ l) :
    lastMarked v (k + s) (k + l) (joinAt u b) ↔
      lastMarked v s l (Fin.cons (u (Fin.last k)) b) := by
  unfold lastMarked
  rw [node_joinAt_from _ _ _ hs]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h j hj hj'
    rw [← node_joinAt_from _ _ _ hj']
    exact h (k + j) (by omega) (by omega)
  · intro h j hj hj'
    have he : k + (j - k) = j := by omega
    rw [← he, node_joinAt_from _ _ _ (by omega)]
    exact h (j - k) (by omega) (by omega)

private lemma letters_joinAt_split {m k l : ℕ} (u : Walk m k) (b : Word m l)
    (t : ℕ) (ht : t ≤ l + 1) :
    letters (joinAt u b) 0 (k + t) = letters u 0 k +
      letters (Fin.cons (u (Fin.last k)) b) 0 t := by
  rw [letters_add, letters_joinAt_pre _ _ _ (by omega), zero_add, letters_joinAt_post _ _ _ ht]

private lemma terminal_counts {m n : ℕ} (v : Fin m) (u : Walk m n) (hu : u 0 = v)
    (b : Word m n) (s : ℕ) (hs : s < n) (hv : node (Fin.cons v b) s = v) :
    letters (joinAt (revPath u) b) (s + 1) n =
      letters (Fin.cons v b) 0 s + letters u 0 (n - s) := by
  let d := n - (s + 1)
  have he : d + (s + 1) = n := by omega
  have hmid : s + 1 + d = n := by omega
  have hl : letters (joinAt (revPath u) b) (s + 1) d = letters u 1 d := by
    funext x
    unfold letters
    simp only [← Fin.sum_univ_eq_sum_range]
    rw [← Equiv.sum_comp (Fin.revPerm (n := d))]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have hp : s + 1 + i.rev.val ≤ n := by have := i.rev.isLt; omega
    rw [Fin.revPerm_apply, node_joinAt_pre _ _ _ hp, node_eq _ _ hp,
      node_eq _ _ (by omega)]
    have hz : revPath u ⟨s + 1 + i.rev.val, by omega⟩ = u ⟨1 + i.val, by omega⟩ := by
      apply congrArg u
      exact Fin.ext (by
        change n + 1 - (s + 1 + i.rev.val + 1) = 1 + i.val
        rw [Fin.val_rev]
        omega)
    rw [hz]
  have hlast : revPath u (Fin.last n) = v := by simpa [revPath] using hu
  have hf : letters (joinAt (revPath u) b) (s + 1 + d) (s + 1) =
      letters (Fin.cons v b) 0 (s + 1) := by
    rw [hmid, letters_joinAt_post _ _ _ (by omega), hlast]
  have hzero : letters u 0 1 = letters (Fin.cons v b) s 1 →
      letters (Fin.cons v b) 0 (s + 1) = letters (Fin.cons v b) 0 s + letters u 0 1 := by
    intro h
    rw [letters_add, zero_add, ← h]
  have ho : letters u 0 1 = fun x => if v = x then 1 else 0 := by
    funext x
    simp only [letters, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
    have h₀ : node u 0 = v := hu
    rw [h₀]
  -- The terminal window ends at the recorded visit to the anchor.
  have hvone : letters (Fin.cons v b) s 1 = letters u 0 1 := by
    funext x
    rw [ho]
    simp only [letters, Finset.range_one, Finset.sum_singleton, Nat.add_zero, hv]
  calc
    _ = letters (joinAt (revPath u) b) (s + 1) (d + (s + 1)) := by rw [he]
    _ = letters u 1 d + letters (Fin.cons v b) 0 (s + 1) := by rw [letters_add, hl, hf]
    _ = letters (Fin.cons v b) 0 s + letters u 0 (n - s) := by
      rw [hzero hvone.symm, show n - s = 1 + d by omega, letters_add, zero_add]
      abel

private def terminalByCounts {m n : ℕ} (P : StateKernel m) (f : Counts m → ℝ)
    (v : Fin m) (u : Walk m n) : ℝ :=
  pathExpect P (root v) (fun z : Walk m n =>
    ∑ s ∈ Finset.range n, if lastMarked v s n u then
      (f (letters u 0 n) - f (letters u 0 s + letters z 0 (n - s))) ^ 2 else 0)

private lemma terminalCost_eq {m n : ℕ} (P : StateKernel m) (f : Counts m → ℝ) (v : Fin m) :
    terminalCost n P f v = pathExpect P (root v) (terminalByCounts (n := n) P f v) := by
  unfold terminalCost
  rw [← moveExpect_comm, expect_root_start]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  unfold terminalByCounts
  apply expect_root_ext
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  have hs' := Finset.mem_range.mp hs
  have hlast : revPath u (Fin.last n) = v := by simpa [revPath] using hu
  rw [lastMarked_joinAt_from _ _ _ _ hs'.le, hlast]
  by_cases hm : lastMarked v s n (Fin.cons v b)
  · simp only [hm, if_true, window_letters]
    rw [letters_joinAt_post _ _ _ (by omega), hlast, terminal_counts v u hu b s hs' hm.1]
  · simp only [hm, if_false]

private lemma terminalCheckpoint_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (v : Fin m) :
    pathExpect P (root v) (sinceMarkCost v (windowMean n P f) n) ≤ terminalCost n P f v := by
  rw [terminalCost_eq]
  apply expect_mono_weight hP.2.2.1 (root_nonneg v)
  intro u
  unfold sinceMarkCost terminalByCounts
  rw [Finset.sum_range_succ, readPrefix_current, sub_self]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), ite_self, add_zero]
  rw [expect_sum]
  apply Finset.sum_le_sum
  intro s hs
  by_cases hv : lastMarked v s n u
  · simp only [hv, if_true, windowMean_at_end hP, windowMean_readPrefix, hv.1]
    have h := countMean_diff (L := n) hP f v (letters u 0 n) (letters u 0 s)
      0 (n - s) (Nat.zero_le n) (Nat.sub_le n s)
    have hz (z : Walk m n) : letters z 0 0 = 0 := by ext; simp [letters]
    simpa only [countMean_zero hP, hz, add_zero] using h
  · simp [hv, pathExpect]

private def returned {m r : ℕ} (v : Fin m) (e : Walk m (r + 1)) : Prop :=
  active v (Fin.init e) ∧ e (Fin.last (r + 1)) = v

private def removedDiff {m L : ℕ} (n s r : ℕ) (f : Counts m → ℝ)
    (p : Walk m s) (e : Walk m (r + 1)) (z : Walk m L) : ℝ :=
  f (letters p 0 s + letters e 0 (r + 1) + letters z 0 (n - (s + r + 1))) -
    f (letters p 0 s + letters z 0 (n - s))

private def completeByCounts {m : ℕ} (n s r : ℕ) (P : StateKernel m) (f : Counts m → ℝ)
    (v : Fin m) : ℝ :=
  pathExpect P (root v) (fun p : Walk m s =>
    if p (Fin.last s) = v then pathExpect P (root v) (fun e : Walk m (r + 1) =>
      if returned v e then pathExpect P (root v) (fun z : Walk m (n - s) =>
        (removedDiff n s r f p e z) ^ 2) else 0)
    else 0)

private lemma node_init_pre {m n : ℕ} (u : Walk m (n + 1)) (t : ℕ) (ht : t ≤ n) :
    node (Fin.init u) t = node u t := by
  rw [node_eq _ _ ht, node_eq _ _ (by omega)]
  rfl

private lemma return_mark_iff {m s r : ℕ} (v : Fin m) (p : Walk m s) (b : Word m (r + 1)) :
    (lastMarked v s (s + r) (Fin.init (joinAt p b)) ∧ node (joinAt p b) (s + r + 1) = v) ↔
      p (Fin.last s) = v ∧ returned v (Fin.cons (p (Fin.last s)) b) := by
  unfold lastMarked returned active
  rw [node_init_pre _ s (Nat.le_add_right s r), joinAt_mid]
  have hend : node (joinAt p b) (s + r + 1) =
      (Fin.cons (α := fun _ : Fin (r + 2) => Fin m) (p (Fin.last s)) b) (Fin.last (r + 1)) := by
    rw [show s + r + 1 = s + (r + 1) by omega, node_joinAt_from _ _ _ le_rfl, node_eq _ _ le_rfl]
    rfl
  rw [hend, and_assoc]
  refine and_congr_right (fun _ => and_congr_left (fun _ => ?_))
  let w : Walk m (s + r + 1) := joinAt (k := s) (l := r + 1) p b
  constructor
  · intro h i
    have hi := i.isLt
    have he := h (s + (i.val + 1)) (by omega) (by omega)
    change node (Fin.init w) (s + (i.val + 1)) ≠ v at he
    rw [node_init_pre w (s + (i.val + 1)) (by omega)]
      at he
    change node (joinAt (k := s) (l := r + 1) p b) (s + (i.val + 1)) ≠ v at he
    rw [
      node_joinAt_from p b (i.val + 1) (by omega),
      node_eq _ _ (by omega)] at he
    exact he
  · intro h t ht ht'
    have hd : 0 < t - s := by omega
    let i : Fin r := ⟨t - s - 1, by omega⟩
    change node (Fin.init w) t ≠ v
    rw [node_init_pre w _ ht']
    change node (joinAt (k := s) (l := r + 1) p b) t ≠ v
    rw [show t = s + (t - s) by omega,
      node_joinAt_from _ _ _ (by omega), node_eq _ _ (by omega)]
    have he : (⟨t - s, by omega⟩ : Fin (r + 1 + 1)) = i.succ.castSucc :=
      Fin.ext (by dsimp [i]; omega)
    rw [he]
    exact h i

private lemma readPrefix_joinAt {m s r : ℕ} (u : Walk m s) (b : Word m r) :
    readPrefix (joinAt u b) s = u := by
  funext i
  rw [readPrefix, node_joinAt_pre _ _ _ (Nat.le_of_lt_succ i.isLt), node_eq _ _ (Nat.le_of_lt_succ i.isLt)]

private lemma completeCheckpoint_term_le {m n s r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (v : Fin m) (hn : s + r < n) :
    pathExpect P (root v) (fun u : Walk m (s + r + 1) =>
      if lastMarked v s (s + r) (Fin.init u) ∧ node u (s + r + 1) = v then
        (windowMean n P f (s + r + 1) u - windowMean n P f s (readPrefix u s)) ^ 2 else 0) ≤
      completeByCounts n s r P f v := by
  rw [splitExpect (k := s) (l := r + 1)]
  unfold completeByCounts
  apply expect_mono_weight hP.2.2.1 (root_nonneg v)
  intro p
  simp only [return_mark_iff, readPrefix_joinAt]
  by_cases hp : p (Fin.last s) = v
  · simp only [hp, true_and, if_true]
    rw [expect_root_start]
    apply Finset.sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ (moveExpect_nonneg hP _ _)
    by_cases he : returned v (Fin.cons v b)
    · simp only [he, if_true]
      have hv : joinAt p b (Fin.last (s + r + 1)) = v := by
        have hmid := (return_mark_iff v p b).mpr ⟨hp, by simpa only [hp] using he⟩
        exact (node_eq _ _ le_rfl).symm.trans hmid.2
      unfold windowMean
      have hletters : letters (joinAt p b) 0 (s + r + 1) = letters p 0 s +
          letters (Fin.cons (p (Fin.last s)) b) 0 (r + 1) :=
        (congrArg (letters (joinAt p b) 0) (by omega : s + r + 1 = s + (r + 1))).trans
          (letters_joinAt_split p b (r + 1) (by omega))
      rw [hv, hp, hletters, hp]
      exact countMean_diff (L := n - s) hP f v
        (letters p 0 s + letters (Fin.cons v b) 0 (r + 1)) (letters p 0 s)
        (n - (s + r + 1)) (n - s) (by omega) le_rfl
    · simp only [he, if_false, le_rfl]
  · simp [moveExpect, hp]

private lemma active_init_rev {m r : ℕ} (v : Fin m) (e : Walk m (r + 1)) :
    active v (Fin.init (revPath e)) ↔ active v (Fin.init e) := by
  have hr (i : Fin r) : Fin.init (revPath e) i.succ = Fin.init e i.rev.succ := by
    change e i.succ.castSucc.rev = e i.rev.succ.castSucc
    apply congrArg e
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    have := i.isLt
    omega
  constructor
  · intro h i
    simpa only [hr, Fin.rev_rev] using h i.rev
  · intro h i
    rw [hr]
    exact h i.rev

private lemma expect_return_rev {m r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Walk m (r + 1) → ℝ) :
    pathExpect P (root v) (fun e => if returned v e then F (revPath e) else 0) =
      pathExpect P (root v) (fun e => if returned v e then F e else 0) := by
  unfold pathExpect
  conv_lhs => rw [← (revPath (m := m) (n := r + 1)).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have hrev : revPath (revPath e) = e := revPath.left_inv e
  have hstart : revPath e 0 = e (Fin.last (r + 1)) := by simp [revPath]
  have hend : revPath e (Fin.last (r + 1)) = e 0 := by simp [revPath]
  change pathWeight P (root v) (revPath e) * (if returned v (revPath e) then F (revPath (revPath e)) else 0) =
    pathWeight P (root v) e * (if returned v e then F e else 0)
  rw [hrev]
  by_cases h₀ : e 0 = v <;> by_cases he : e (Fin.last (r + 1)) = v
  · have hπ := pathWeight_rev hP e
    change π (revPath e 0) * factors P (revPath e) = π (e 0) * factors P e at hπ
    rw [hstart, he, h₀] at hπ
    have hf := mul_left_cancel₀ (hP.1 v).ne' hπ
    have hw : pathWeight P (root v) (revPath e) = pathWeight P (root v) e := by
      change root v (revPath e 0) * factors P (revPath e) = root v (e 0) * factors P e
      rw [hstart, he, h₀, hf]
    rw [hw]
    simp only [returned, active_init_rev, hend, h₀, he, and_true]
  · simp [pathWeight, root, hstart, he, returned]
  · simp [pathWeight, root, h₀, returned, hend]
  · simp [pathWeight, root, hstart, h₀, he]

private lemma expect_comm {m k l : ℕ} (P : StateKernel m) (μ ν : Fin m → ℝ)
    (F : Walk m k → Walk m l → ℝ) :
    pathExpect P μ (fun u => pathExpect P ν (F u)) =
      pathExpect P ν (fun w => pathExpect P μ (fun u => F u w)) := by
  simp only [pathExpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _

private lemma expect_comm_guarded {m k l : ℕ} (P : StateKernel m) (μ ν : Fin m → ℝ)
    (A : Walk m k → Prop) (B : Walk m l → Prop) [DecidablePred A] [DecidablePred B]
    (G : Walk m k → Walk m l → ℝ) :
    pathExpect P μ (fun u => if A u then pathExpect P ν (fun w => if B w then G u w else 0) else 0) =
      pathExpect P ν (fun w => if B w then pathExpect P μ (fun u => if A u then G u w else 0) else 0) := by
  let F (u : Walk m k) (w : Walk m l) := if A u then if B w then G u w else 0 else 0
  calc
    _ = pathExpect P μ (fun u => pathExpect P ν (F u)) := by
      apply congrArg (pathExpect P μ)
      funext u
      by_cases ha : A u <;> simp [F, ha, pathExpect]
    _ = pathExpect P ν (fun w => pathExpect P μ (fun u => F u w)) := expect_comm P μ ν F
    _ = _ := by
      apply congrArg (pathExpect P ν)
      funext w
      by_cases hb : B w <;> simp [F, hb, pathExpect]

private def completeAt {m : ℕ} (n s r : ℕ) (P : StateKernel m) (f : Counts m → ℝ)
    (v : Fin m) : ℝ :=
  pathExpect P (root v) (fun e : Walk m (r + 1) =>
    if returned v e then moveExpect (l := n) P v (fun b =>
      if node (Fin.cons v b) s = v then (reversedDiff f e b) ^ 2 else 0)
    else 0)

private lemma letters_joinAt_long {m k l : ℕ} (u : Walk m k) (b : Word m l)
    (t : ℕ) (ht : k ≤ t) (ht' : t ≤ k + l + 1) :
    letters (joinAt u b) 0 t = letters u 0 k +
      letters (Fin.cons (u (Fin.last k)) b) 0 (t - k) := by
  calc
    _ = letters (joinAt u b) 0 (k + (t - k)) := by rw [Nat.add_sub_of_le ht]
    _ = _ := letters_joinAt_split _ _ _ (by omega)

private lemma completeAt_eq {m n s r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (v : Fin m) (h : s + r < n) :
    completeAt n s r P f v = completeByCounts n s r P f v := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ n by omega)
  unfold completeAt completeByCounts
  have hrev (e : Walk m (r + 1)) : revPath (revPath e) = e := revPath.left_inv e
  have hflip := expect_return_rev hP v (fun e : Walk m (r + 1) =>
    moveExpect P v (fun b : Word m (s + l) =>
      if node (Fin.cons v b) s = v then (reversedDiff f (revPath e) b) ^ 2 else 0))
  simp only [hrev] at hflip
  rw [hflip, expect_comm_guarded P (root v) (root v)
    (fun p : Walk m s => p (Fin.last s) = v) (fun e : Walk m (r + 1) => returned v e)
    (fun p e => pathExpect P (root v) (fun z : Walk m (s + l - s) =>
      removedDiff (s + l) s r f p e z ^ 2))]
  apply expect_root_ext
  intro e he₀
  by_cases he : returned v e
  · simp only [he, if_true]
    have hlast : e (Fin.last (r + 1)) = v := he.2
    rw [moveExpect_as_path, splitExpect (k := s) (l := l)]
    apply expect_root_ext
    intro p hp₀
    have hnode (b : Word m l) :
        node (Fin.cons v (Fin.tail (joinAt p b))) s = p (Fin.last s) := by
      have hη : Fin.cons v (Fin.tail (joinAt p b)) = joinAt p b := by
        have he : joinAt p b 0 = v := (joinAt_start p b).trans hp₀
        rw [← he, Fin.cons_self_tail]
      rw [hη, joinAt_mid]
    by_cases hp : p (Fin.last s) = v
    · simp only [hnode, hp, if_true]
      have hlen := congrArg (fun t => pathExpect P (root v) (fun z : Walk m t =>
        removedDiff (s + l) s r f p e z ^ 2)) (Nat.add_sub_cancel_left s l)
      rw [hlen, expect_root_start]
      unfold moveExpect
      apply Finset.sum_congr rfl
      intro b _
      dsimp only
      congr 1
      unfold reversedDiff removedDiff
      simp only [hrev, window_letters]
      have hη : Fin.cons (revPath e 0) (Fin.tail (joinAt p b)) = joinAt p b := by
        have hz : joinAt p b 0 = v := (joinAt_start p b).trans hp₀
        have he' : revPath e 0 = v := by simpa [revPath] using hlast
        rw [he', ← hz, Fin.cons_self_tail]
      have hf : Fin.cons (e (Fin.last (r + 1))) (Fin.tail (joinAt p b)) = joinAt p b := by
        have hz : joinAt p b 0 = v := (joinAt_start p b).trans hp₀
        rw [hlast, ← hz, Fin.cons_self_tail]
      rw [hη, letters_joinAt_long _ _ _ (by omega) (by omega), hf,
        letters_joinAt_long p b (s + l - (r + 1)) (by omega) (by omega),
        letters_joinAt_split _ _ _ (by omega), hp]
      rw [show s + l - (r + 1) - s = s + l - (s + r + 1) by omega]
      simp only [Nat.add_sub_cancel_left]
      congr 2
      abel
    · simp [moveExpect, hnode, hp]
  · simp [he]

private lemma triangular_sum (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range n, ∑ s ∈ Finset.range (k + 1), g s (k - s)) =
    ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range (n - r), g s r := by
  rw [Finset.sum_sigma' (Finset.range n) (fun k => Finset.range (k + 1)),
    Finset.sum_sigma' (Finset.range n) (fun r => Finset.range (n - r))]
  refine Finset.sum_bij' (fun p _ => ⟨p.1 - p.2, p.2⟩) (fun p _ => ⟨p.1 + p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨k, s⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    rcases p with ⟨r, s⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    rcases p with ⟨k, s⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rw [Nat.sub_add_cancel (by omega : s ≤ k)]
  · intro p _
    rcases p with ⟨r, s⟩
    rw [Nat.add_sub_cancel]
  · intro p _
    rfl

private lemma completeCost_sum {m n : ℕ} (P : StateKernel m) (f : Counts m → ℝ) (v : Fin m) :
    completeCost n P f v =
      ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range (n - r), completeAt n s r P f v := by
  unfold completeCost
  rw [moveExpect_sum]
  apply Finset.sum_congr rfl
  intro r _
  let F (e : Walk m (r + 1)) (b : Word m n) (s : ℕ) :=
    if node (Fin.cons v b) s = v then (reversedDiff f e b) ^ 2 else 0
  have h (e : Walk m (r + 1)) (b : Word m n) :
      (if active v (Fin.init e) ∧ e (Fin.last (r + 1)) = v
        then futureHits v b (r + 1) * reversedDiff f e b ^ 2 else 0) =
        ∑ s ∈ Finset.range (n - r), if returned v e then F e b s else 0 := by
    by_cases hr : active v (Fin.init e) ∧ e (Fin.last (r + 1)) = v
    · rw [if_pos hr, Finset.sum_congr rfl (fun s _ => if_pos (show returned v e from hr))]
      simp only [futureHits, show n + 1 - (r + 1) = n - r by omega, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : node (Fin.cons v b) s = v <;> simp [F, hs]
    · rw [if_neg hr]
      symm
      exact Finset.sum_eq_zero fun _ _ => if_neg (show ¬ returned v e from hr)
  have hsum (b : Word m n) :
      pathExpect P (root v) (fun e : Walk m (r + 1) =>
        if active v (Fin.init e) ∧ e (Fin.last (r + 1)) = v
        then futureHits v b (r + 1) * reversedDiff f e b ^ 2 else 0) =
      ∑ s ∈ Finset.range (n - r), pathExpect P (root v) (fun e : Walk m (r + 1) =>
        if returned v e then F e b s else 0) := by
    rw [← expect_sum]
    apply congrArg (pathExpect P (root v))
    exact funext fun e => h e b
  simp only [hsum, moveExpect_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveExpect_comm]
  unfold completeAt
  apply congrArg (pathExpect P (root v))
  funext e
  by_cases he : returned v e <;> simp [he, F, moveExpect]

private lemma completeCheckpoint_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (v : Fin m) :
    (∑ k ∈ Finset.range n, pathExpect P (root v) (fun u : Walk m (k + 1) =>
        if node u (k + 1) = v then prevMarkCost v (windowMean n P f) k u else 0)) ≤
      completeCost n P f v := by
  rw [completeCost_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ∑ s ∈ Finset.range (k + 1), completeByCounts n s (k - s) P f v := by
      apply Finset.sum_le_sum
      intro k hk
      have hmove (u : Walk m (k + 1)) :
          (if node u (k + 1) = v then prevMarkCost v (windowMean n P f) k u else 0) =
            ∑ s ∈ Finset.range (k + 1),
              if lastMarked v s k (Fin.init u) ∧ node u (k + 1) = v then
                (windowMean n P f (k + 1) u - windowMean n P f s (readPrefix u s)) ^ 2 else 0 := by
        by_cases hu : node u (k + 1) = v <;> simp [hu, prevMarkCost]
      simp_rw [hmove, expect_sum]
      apply Finset.sum_le_sum
      intro s hs
      have hk' := Finset.mem_range.mp hk
      have hs' := Finset.mem_range.mp hs
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ k by omega)
      rw [Nat.add_sub_cancel_left]
      exact completeCheckpoint_term_le hP f v hk'
    _ = (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range (n - r), completeByCounts n s r P f v) :=
      triangular_sum n (fun s r => completeByCounts n s r P f v)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      exact (completeAt_eq hP f v (by
        have := Finset.mem_range.mp hr
        have := Finset.mem_range.mp hs
        omega)).symm

private lemma endpoint_costs {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) (v : Fin m) :
    variance (pathWeight P (root v)) (fun w : Walk m n =>
      f (occupation (fun i : Fin n => w i.castSucc))) ≤
      completeCost n P f v + terminalCost n P f v := by
  have hvalue (w : Walk m n) :
      f (occupation (fun i : Fin n => w i.castSucc)) = windowMean n P f n w := by
    rw [windowMean_at_end hP, letters_occupation]
    congr 2
    funext i
    rw [node_eq _ _ (by have := i.isLt; omega)]
    exact congrArg w (Fin.ext (Nat.zero_add _)).symm
  simp_rw [hvalue]
  rw [varianceCheckpoint hP v _ (fun k hk u => windowMean_step P f hk u)]
  exact add_le_add (completeCheckpoint_le hP f v) (terminalCheckpoint_le hP f v)

private lemma averaged_endpoint {m n : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) (f : Counts m → ℝ) :
    let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
    let B := 3 * (m : ℝ) / baseGap P π
    (∑ v ∈ A, π v * variance (pathWeight P (root v)) (fun w : Walk m n =>
      f (occupation (fun i : Fin n => w i.castSucc)))) ≤ (∑ v ∈ A, π v) *
        ((64 * (n : ℝ) * B + 48 * (n : ℝ)) * windowEnergy n P π f) := by
  dsimp only
  let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
  let B := 3 * (m : ℝ) / baseGap P π
  let E := windowEnergy n P π f
  have hB : 0 < B := div_pos (by have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); positivity)
    (baseGap_pos hm hP)
  have hA (v : Fin m) (hv : v ∈ A) :
      ∃ h : Fin m → ℝ, h v = 0 ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ B) ∧
        ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y :=
    hitting_function hm hP v (Finset.mem_filter.mp hv).2
  have hcompleted := completeCost_bound hP hB A hA f (n := n)
  have hterminal := terminalCost_bound hP hB A
    (fun v hv => by obtain ⟨h, _, H⟩ := hA v hv; exact ⟨h, H⟩) f (n := n)
  have hE : 0 ≤ E := by
    unfold E windowEnergy
    exact div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)) (by norm_num)
  have hα : 1 / 2 ≤ ∑ v ∈ A, π v := heavy_mass_half hm hP
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc
    _ ≤ ∑ v ∈ A, π v * (completeCost n P f v + terminalCost n P f v) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (endpoint_costs hP f v) (hP.1 v).le
    _ = (∑ v ∈ A, π v * completeCost n P f v) + ∑ v ∈ A, π v * terminalCost n P f v := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ (4 * B + 2) * (2 * (n : ℝ) * E) + (8 * (n : ℝ) * B) * E :=
      add_le_add hcompleted hterminal
    _ ≤ (1 / 2) * ((64 * (n : ℝ) * B + 48 * (n : ℝ)) * E) := by
      have h := mul_nonneg (mul_nonneg hn (show 0 ≤ 16 * B + 20 by positivity)) hE
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_right hα (by positivity)


end
end EndpointVarianceProof

theorem result : OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.H4 := by
  intro m n P π hm _ hP _ f
  exact EndpointVarianceProof.averaged_endpoint hm hP f


end Child3

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1.H1 := OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.main Child0.result Child1.result Child2.result Child3.result
