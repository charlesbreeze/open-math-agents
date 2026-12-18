import OMAReductions.R_oeis_a158361_R2
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Agent: codex
-- Model: gpt-6.2-astra

open Finset

private theorem card_small {n m : ℕ} (hn : 0 < n) (hm : n < (m+1)^2) :
    n.divisors.card ≤ 2 * ((Icc 1 m).filter (· ∣ n)).card := by
  classical
  let s := (Icc 1 m).filter (· ∣ n)
  have hs : n.divisors ⊆ s ∪ s.image (fun d => n / d) := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd' hn
    by_cases h : d ≤ m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, h⟩, hd'⟩)
    · have he := Nat.div_mul_cancel hd'
      have hh : n / d ≤ m := by
        by_contra hh
        have := Nat.mul_le_mul (show m+1 ≤ n/d by omega) (show m+1 ≤ d by omega)
        nlinarith
      have hp : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd') hd0
      apply mem_union_right
      exact mem_image.mpr ⟨n/d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hh⟩, Nat.div_dvd_of_dvd hd'⟩,
        Nat.div_div_self hd' (by omega)⟩
  calc
    n.divisors.card ≤ (s ∪ s.image (fun d => n/d)).card := card_le_card hs
    _ ≤ s.card + (s.image (fun d => n/d)).card := card_union_le _ _
    _ ≤ 2 * ((Icc 1 m).filter (· ∣ n)).card := by
      have := card_image_le (s := s) (f := fun d => n/d)
      change s.card + _ ≤ 2 * s.card
      omega

private theorem adjacent_coprime {k : ℕ} (hk : 0 < k) :
    (2*k-1).Coprime (2*k+1) := by
  have ho : Odd (2*k-1) := by
    use k-1
    omega
  rw [show 2*k+1 = (2*k-1)+2 by omega, Nat.coprime_self_add_right]
  exact Nat.coprime_two_right.mpr ho

private theorem gap_dvd {d k l : ℕ} (hk : 0 < k) (hkl : k ≤ l)
    (hd : d ∣ 2*k-1) (hd' : d ∣ 2*l-1) : d ∣ l-k := by
  have ho : Odd (2*k-1) := by use k-1; omega
  have hc := Nat.coprime_two_right.mpr (ho.of_dvd_nat hd)
  apply hc.dvd_of_dvd_mul_left
  have h := Nat.dvd_sub hd' hd
  simpa [show (2*l-1)-(2*k-1) = 2*(l-k) by omega] using h

private theorem gap_dvd_plus {e k l : ℕ} (hkl : k ≤ l)
    (he : e ∣ 2*k+1) (he' : e ∣ 2*l+1) : e ∣ l-k := by
  have ho : Odd (2*k+1) := by use k
  have hc := Nat.coprime_two_right.mpr (ho.of_dvd_nat he)
  apply hc.dvd_of_dvd_mul_left
  have h := Nat.dvd_sub he' he
  simpa [show (2*l+1)-(2*k+1) = 2*(l-k) by omega] using h

private theorem hits_bound (K d e : ℕ) :
    ((Icc 1 K).filter fun k => d ∣ 2*k-1 ∧ e ∣ 2*k+1).card ≤ K / (d*e) + 1 := by
  classical
  let s := (Icc 1 K).filter fun k => d ∣ 2*k-1 ∧ e ∣ 2*k+1
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : a ∈ s := s.min'_mem hs
    obtain ⟨haI, had, hae⟩ : a ∈ Icc 1 K ∧ d ∣ 2*a-1 ∧ e ∣ 2*a+1 := by
      simpa [s, and_assoc] using ha
    have hc : d.Coprime e :=
      ((adjacent_coprime (mem_Icc.mp haI).1).of_dvd_left had).of_dvd_right hae
    have hdvd : ∀ k ∈ s, d*e ∣ k-a := by
      intro k hk
      have hak : a ≤ k := s.min'_le k hk
      obtain ⟨_, hkd, hke⟩ : k ∈ Icc 1 K ∧ d ∣ 2*k-1 ∧ e ∣ 2*k+1 := by
        simpa [s, and_assoc] using hk
      exact hc.mul_dvd_of_dvd_of_dvd (gap_dvd (mem_Icc.mp haI).1 hak had hkd)
        (gap_dvd_plus hak hae hke)
    change s.card ≤ _
    rw [← card_range (K / (d*e) + 1)]
    apply card_le_card_of_injOn (fun k => (k-a)/(d*e))
    · intro k hk
      have hkK := (mem_Icc.mp (mem_filter.mp hk).1).2
      have hle := Nat.div_le_div_right (show k-a ≤ K by omega) (c := d*e)
      simpa using (show (k-a)/(d*e) < K/(d*e)+1 by omega)
    · intro k hk l hl hkl
      have h₁ := Nat.div_mul_cancel (hdvd k hk)
      have h₂ := Nat.div_mul_cancel (hdvd l hl)
      have h₃ : a ≤ k := s.min'_le k hk
      have h₄ : a ≤ l := s.min'_le l hl
      dsimp at hkl
      rw [hkl] at h₁
      omega
  · change s.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hs]

private theorem swap_hits (K m : ℕ) :
    (∑ k ∈ Icc 1 K, ((Icc 1 m).filter (· ∣ 2*k-1)).card *
      ((Icc 1 m).filter (· ∣ 2*k+1)).card) =
    ∑ d ∈ Icc 1 m, ∑ e ∈ Icc 1 m,
      ((Icc 1 K).filter fun k => d ∣ 2*k-1 ∧ e ∣ 2*k+1).card := by
  classical
  have h (k : ℕ) : ((Icc 1 m).filter (· ∣ 2*k-1)).card *
      ((Icc 1 m).filter (· ∣ 2*k+1)).card =
      ∑ d ∈ Icc 1 m, ∑ e ∈ Icc 1 m, if d ∣ 2*k-1 ∧ e ∣ 2*k+1 then 1 else 0 := by
    rw [card_filter, card_filter, sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    by_cases h₁ : d ∣ 2*k-1 <;> by_cases h₂ : e ∣ 2*k+1 <;> simp [h₁, h₂]
  simp_rw [h, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]

private theorem bound_sum (K : ℕ) :
    ((∑ k ∈ Icc 1 K, (4*k^2-1).divisors.card : ℕ) : ℝ) ≤
      4 * ((K : ℝ) * (∑ j ∈ Icc 1 (2*K+1).sqrt, (1 : ℝ) / j)^2 +
        ((2*K+1).sqrt : ℝ)^2) := by
  classical
  let m := (2*K+1).sqrt
  let I := Icc 1 m
  let A (k : ℕ) := (I.filter (· ∣ 2*k-1)).card
  let B (k : ℕ) := (I.filter (· ∣ 2*k+1)).card
  have hterm (k : ℕ) (hk : k ∈ Icc 1 K) :
      (4*k^2-1).divisors.card ≤ 4 * (A k * B k) := by
    have hk' : 0 < k := (mem_Icc.mp hk).1
    have hkK : k ≤ K := (mem_Icc.mp hk).2
    have hlt : 2*k+1 < (m+1)^2 :=
      lt_of_le_of_lt (by omega : 2*k+1 ≤ 2*K+1) (Nat.lt_succ_sqrt' (2*K+1))
    have he : 4*k^2-1 = (2*k-1)*(2*k+1) := by
      have hh : 2*k-1+1 = 2*k := by omega
      have hh' := congrArg (fun x : ℕ => x * k) hh
      have hh'' := congrArg (fun x : ℕ => x * (2*k+1)) hh
      have hp : 0 < 4*k^2 := by positivity
      have : (2*k-1)*(2*k+1)+1 = 4*k^2 := by nlinarith only [hh, hh', hh'']
      omega
    rw [he, (adjacent_coprime hk').card_divisors_mul]
    have h₁ := card_small (by omega : 0 < 2*k-1) (lt_trans (by omega : 2*k-1 < 2*k+1) hlt)
    have h₂ := card_small (by omega : 0 < 2*k+1) hlt
    change _ ≤ 2 * A k at h₁
    change _ ≤ 2 * B k at h₂
    calc
      _ ≤ (2 * A k) * (2 * B k) := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring
  have hnat : (∑ k ∈ Icc 1 K, (4*k^2-1).divisors.card) ≤
      4 * (∑ d ∈ I, ∑ e ∈ I,
        ((Icc 1 K).filter fun k => d ∣ 2*k-1 ∧ e ∣ 2*k+1).card) := by
    rw [← swap_hits K m]
    rw [Finset.mul_sum]
    exact sum_le_sum fun k hk => hterm k hk
  have hreal (d e : ℕ) (hd : d ∈ I) (he : e ∈ I) :
      (((Icc 1 K).filter fun k => d ∣ 2*k-1 ∧ e ∣ 2*k+1).card : ℝ) ≤
        (K : ℝ) * (1 / (d : ℝ)) * (1 / (e : ℝ)) + 1 := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by have := (mem_Icc.mp hd).1; omega)
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by have := (mem_Icc.mp he).1; omega)
    have hh := hits_bound K d e
    have hh' : (((Icc 1 K).filter fun k => d ∣ 2*k-1 ∧ e ∣ 2*k+1).card : ℝ) ≤
        ((K / (d*e) + 1 : ℕ) : ℝ) := by exact_mod_cast hh
    calc
      _ ≤ ((K / (d*e) + 1 : ℕ) : ℝ) := hh'
      _ ≤ (K : ℝ) / ((d : ℝ) * e) + 1 := by
        push_cast
        simpa using (add_le_add_right (Nat.cast_div_le (α := ℝ) (m := K) (n := d*e)) 1)
      _ = _ := by field_simp
  have hsum : (∑ d ∈ I, ∑ e ∈ I,
      ((K : ℝ) * (1 / (d : ℝ)) * (1 / (e : ℝ)) + 1)) =
      (K : ℝ) * (∑ j ∈ I, (1 : ℝ) / j)^2 + (m : ℝ)^2 := by
    simp_rw [sum_add_distrib, ← mul_sum]
    simp [I, Nat.card_Icc, nsmul_eq_mul]
    rw [← sum_mul, ← mul_sum]
    ring
  change ((∑ k ∈ Icc 1 K, (4*k^2-1).divisors.card : ℕ) : ℝ) ≤
    4 * ((K : ℝ) * (∑ j ∈ I, (1 : ℝ) / j)^2 + (m : ℝ)^2)
  calc
    _ ≤ ((4 * (∑ d ∈ I, ∑ e ∈ I,
      ((Icc 1 K).filter fun k => d ∣ 2*k-1 ∧ e ∣ 2*k+1).card) : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ ≤ 4 * (∑ d ∈ I, ∑ e ∈ I,
      ((K : ℝ) * (1 / (d : ℝ)) * (1 / (e : ℝ)) + 1)) := by
        push_cast
        gcongr with d hd e he
        exact hreal d e hd he
    _ = _ := by rw [hsum]

theorem OMA.solution : OMA.R_oeis_a158361_R2.H1 := by
  intro K _
  exact bound_sum K
