import OMAReductions.R_mo_491762_R3

-- Agent: codex
-- Model: gpt-6

/-!
Agent: codex
Model: gpt-6.2-astra
-/

open Polynomial OMA.S_mo_491762
open scoped BigOperators

namespace Mo491762

private lemma inner (n i m : ℕ) :
    (∑ j ∈ Finset.range (n+1),
      if m = i+j then (n.choose i : ℤ)^2 * (n.choose j : ℤ)^2 * ((i+j).choose i : ℤ) else 0) =
      if i ≤ m then (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) else 0 := by
  by_cases hi : i ≤ m
  · rw [if_pos hi]
    by_cases hj : m-i ≤ n
    · rw [Finset.sum_eq_single (m-i)]
      · rw [show i + (m-i) = m by omega, if_pos rfl]
      · intro j hj' hjne
        rw [if_neg (by omega)]
      · intro h; exfalso; apply h; simp; omega
    · have hz : n.choose (m-i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz]; simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro j hj'
      rw [if_neg (by have := Finset.mem_range.mp hj'; omega)]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by omega)]

private lemma coeff_a (n m : ℕ) :
    (a n).coeff m = ∑ i ∈ Finset.range (m+1),
      (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) := by
  classical
  unfold a
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  simp only [Nat.cast_mul, Nat.cast_pow]
  simp_rw [inner]
  let f : ℕ → ℤ := fun i => (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ)
  change (∑ i ∈ Finset.range (n+1), if i ≤ m then f i else 0) =
    ∑ i ∈ Finset.range (m+1), f i
  have h₁ : (∑ i ∈ Finset.range (n+1), if i ≤ m then f i else 0) =
      ∑ i ∈ Finset.range (max n m+1), if i ≤ m then f i else 0 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hin
    have hn : n < i := by simp only [Finset.mem_range, not_lt] at hin; omega
    have hz : n.choose i = 0 := Nat.choose_eq_zero_of_lt hn
    simp [f, hz]
  rw [h₁]
  symm
  trans ∑ i ∈ Finset.range (m+1), if i ≤ m then f i else 0
  · apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi him
    rw [if_neg (by simp only [Finset.mem_range, not_lt] at him; omega)]

private lemma ca0 (n : ℕ) : (a n).coeff 0 = 1 := by
  norm_num [coeff_a, Finset.sum_range_succ]

private lemma ca1 (n : ℕ) : (a n).coeff 1 = 2 * (n : ℤ)^2 := by
  norm_num [coeff_a, Finset.sum_range_succ] <;> ring

private lemma ca2 (n : ℕ) :
    (a n).coeff 2 = 2 * (n.choose 2 : ℤ)^2 + 2 * (n : ℤ)^4 := by
  norm_num [coeff_a, Finset.sum_range_succ] <;> ring

private lemma ca3 (n : ℕ) :
    (a n).coeff 3 = 2 * (n.choose 3 : ℤ)^2 +
      6 * (n.choose 2 : ℤ)^2 * (n : ℤ)^2 := by
  norm_num [coeff_a, Finset.sum_range_succ] <;> ring

private lemma cmul (p q : Polynomial ℤ) (m : ℕ) :
    (p*q).coeff m = ∑ i ∈ Finset.range (m+1), p.coeff i * q.coeff (m-i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) m

end Mo491762

theorem OMA.solution : OMA.R_mo_491762_R3.H1 := by
  intro n m hm
  simp only [Polynomial.coeff_sub, pow_two]
  rw [Mo491762.cmul, Mo491762.cmul]
  interval_cases m <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, Mo491762.ca0, Mo491762.ca1, Mo491762.ca2, Mo491762.ca3] <;>
    (try simp only [show n + 2 = (n + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_add, Nat.cast_succ,
      Nat.cast_zero, Nat.cast_one]) <;>
    ring_nf <;> positivity
