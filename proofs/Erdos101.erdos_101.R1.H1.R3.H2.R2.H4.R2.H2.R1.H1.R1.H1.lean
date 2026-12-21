import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

/-! The product of the linear determinants of all distinct ordered pairs avoids every line. -/

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

namespace Erdos101H1Aux

noncomputable def L (a b : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  C (b 0 - a 0) * (X 1 - C (a 1)) - C (b 1 - a 1) * (X 0 - C (a 0))

lemma degree_L (a b : ℝ²) : (L a b).totalDegree ≤ 1 := by
  have hx (i : Fin 2) (r : ℝ) : (X i - C r : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    simpa using (totalDegree_sub (X i : MvPolynomial (Fin 2) ℝ) (C r))
  have hm (i j : Fin 2) :
      (C (b i - a i) * (X j - C (a j)) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hx j (a j))
  exact (totalDegree_sub _ _).trans (max_le (hm 0 1) (hm 1 0))

lemma nonzero_L {a b : ℝ²} (hab : a ≠ b) : L a b ≠ 0 := by
  intro h
  have hx := congrArg (eval ![a 0, a 1 + 1]) h
  have hy := congrArg (eval ![a 0 + 1, a 1]) h
  simp [L] at hx hy
  apply hab
  ext i
  fin_cases i <;> simp_all <;> linarith

lemma eval_L_collinear {a b p : ℝ²} (h : Collinear ℝ ({a,b,p} : Set ℝ²)) :
    eval (fun i => p i) (L a b) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ) (show a ∈ ({a,b,p} : Set ℝ²) by simp)).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv p (by simp)
  subst b
  subst p
  simp [L, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma exists_poly (m : ℕ) (pts : List ℝ²) (hm : pts.length ≤ m) :
    ∃ B : MvPolynomial (Fin 2) ℝ, B ≠ 0 ∧ B.totalDegree ≤ m * m ∧
      ∀ a ∈ pts, ∀ b ∈ pts, a ≠ b → ∀ p : ℝ²,
        eval (fun i => p i) B ≠ 0 → ¬ Collinear ℝ ({a,b,p} : Set ℝ²) := by
  let s := pts.toFinset
  let B := ∏ q ∈ s.offDiag, L q.1 q.2
  refine ⟨B, ?_, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact nonzero_L (Finset.mem_offDiag.mp hq).2.2
  · have hcard : s.card ≤ m := (List.toFinset_card_le _).trans hm
    calc
      B.totalDegree ≤ ∑ q ∈ s.offDiag, (L q.1 q.2).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _q ∈ s.offDiag, 1 := Finset.sum_le_sum (fun q _ => degree_L _ _)
      _ ≤ m * m := by simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hcard hcard)
  · intro a ha b hb hab p hp hc
    have hab' : (a,b) ∈ s.offDiag := Finset.mem_offDiag.mpr
      ⟨by simpa [s] using ha, by simpa [s] using hb, hab⟩
    apply hp
    dsimp [B]
    rw [eval_prod]
    exact Finset.prod_eq_zero hab' (eval_L_collinear hc)

end Erdos101H1Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1.H1 := by
  exact Erdos101H1Aux.exists_poly
