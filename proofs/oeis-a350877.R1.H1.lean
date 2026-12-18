import OMAReductions.R_oeis_a350877_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA
open OMA.S_oeis_a350877

private noncomputable def st (n : ℕ) : ℕ × ℕ := (step^[n] (1,0))
private theorem st_succ (n : ℕ) : st (n+1) = step (st n) := by
  exact Function.iterate_succ_apply' _ n _

private theorem budget (n : ℕ) :
    n + (st n).1 ≤ 1 + (st n).2 * (Nat.nth Nat.Prime (st n).2 + 1) ∧
    0 < (st n).1 := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    rw [st_succ]
    let v := (st n).1
    let k := (st n).2
    change (n+1) + (step (st n)).1 ≤ 1 + (step (st n)).2 * (Nat.nth Nat.Prime (step (st n)).2 + 1) ∧ 0 < (step (st n)).1
    have hi : n+v ≤ 1+k*(Nat.nth Nat.Prime k+1) := ih.1
    have hv : 0 < v := ih.2
    by_cases h : Even v
    · have hv2 := Nat.even_iff.mp h
      change Even (st n).1 at h
      simp only [step, h, ↓reduceIte]
      change (n+1) + v/2 ≤ 1+k*(Nat.nth Nat.Prime k+1) ∧ 0 < v/2
      omega
    · change ¬ Even (st n).1 at h
      simp only [step, h, ↓reduceIte]
      change (n+1) + (v + Nat.nth Nat.Prime k) ≤ 1+(k+1)*(Nat.nth Nat.Prime (k+1)+1) ∧ 0 < v + Nat.nth Nat.Prime k
      have hp : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (k+1) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : k ≤ k+1)
      have hm := Nat.mul_le_mul_left k (Nat.add_le_add_right hp 1)
      constructor <;> nlinarith

private theorem growth (n d : ℕ) : sisyphus n ≤ 2^d * sisyphus (n+d) := by
  have one (i : ℕ) : sisyphus i ≤ 2 * sisyphus (i+1) := by
    change (st i).1 ≤ 2 * (st (i+1)).1
    rw [st_succ]
    unfold step
    split
    · have := Nat.even_iff.mp (show Even (st i).1 from ‹_›)
      dsimp
      omega
    · dsimp
      omega
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    calc
      sisyphus n ≤ 2*sisyphus (n+1) := one n
      _ ≤ 2*(2^d*sisyphus ((n+1)+d)) := Nat.mul_le_mul_left _ (ih (n+1))
      _ = 2^(d+1)*sisyphus (n+(d+1)) := by
        rw [show n+1+d = n+(d+1) by omega, pow_succ]
        ring

private theorem odd_bound (n : ℕ) (h : ¬ Even (sisyphus n)) :
    n ≤ (sisyphus (n+1))^2 := by
  have hb := (budget n).1
  let k := (st n).2
  let v := (st n).1
  let p := Nat.nth Nat.Prime k
  have hp : k+2 ≤ p := Nat.add_two_le_nth_prime k
  have hm := Nat.mul_le_mul_right (p+1) hp
  have hnext : sisyphus (n+1) = v+p := by
    change (st (n+1)).1 = v+p
    rw [st_succ]
    change ¬ Even (st n).1 at h
    simp only [step,h,↓reduceIte]
    rfl
  change n+v ≤ 1+k*(p+1) at hb
  rw [hnext]
  nlinarith

set_option maxHeartbeats 2000000 in
private theorem rigidity (n d : ℕ) :
    (2^d * sisyphus (n+d))^2 < n → sisyphus n = 2^d * sisyphus (n+d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    intro h
    by_cases he : Even (sisyphus n)
    · have hn := OMA.R_oeis_a350877_R1.even_step n he
      have hd : sisyphus n = 2 * sisyphus (n+1) := by
        rw [hn]
        have := Nat.even_iff.mp he
        omega
      have hpow : (2^d * sisyphus ((n+1)+d))^2 < n+1 := by
        have eq : n + (d+1) = (n+1)+d := by omega
        rw [eq, pow_succ] at h
        have hh : 2^d * sisyphus (n+1+d) ≤ 2^d * 2 * sisyphus (n+1+d) :=
          Nat.mul_le_mul_right _ (by omega)
        exact lt_trans (lt_of_le_of_lt (Nat.pow_le_pow_left hh 2) h) (by omega)
      rw [hd, ih (n+1) hpow]
      rw [pow_succ]
      rw [show n + (d+1) = (n+1)+d by omega]
      ring
    · have hb := odd_bound n he
      have hg := growth (n+1) d
      have heq : n + (d+1) = (n+1)+d := by omega
      have hl : 2^d ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm := Nat.mul_le_mul_right (sisyphus ((n+1)+d)) hl
      have hh := Nat.pow_le_pow_left (hg.trans hm) 2
      rw [heq] at h
      omega

end OMA

theorem OMA.solution : OMA.R_oeis_a350877_R1.H1 := OMA.rigidity
