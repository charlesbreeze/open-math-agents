import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

namespace Finite128

def lb (l m c : ℕ) : ℕ := if l < c then 0 else (l - c) / m + 1

lemma lb_le {l m c x : ℕ} (h : l < m * x + c) : lb l m c ≤ x := by
  unfold lb
  split_ifs with hc
  · omega
  · have hm : 0 < m := by
      by_contra! hm
      have : m = 0 := by omega
      simp [this] at h
      omega
    have hd : l - c < x * m := by
      rw [Nat.sub_lt_iff_lt_add (by omega : c ≤ l)]
      simpa [mul_comm, add_comm] using h
    have := (Nat.div_lt_iff_lt_mul hm).2 hd
    omega

def loX (n a r z : ℕ) : ℕ :=
  let k := n / 2
  max (lb (n^2*r^2) (50*((k-a)*r)) (50*(k-a)^2*z))
    (max (lb (n^2*a) (50*(k-r)) (50*a*z))
      (lb (n^2*(a-1)) (50*(k-r-1)) (50*(a-1)*z)))

def loY (n b r z : ℕ) : ℕ := loX n b r z

def pairOK (n a b : ℕ) : Bool :=
  decide (11*n < 20*(a+b) ∧ 5*(a+b) ≤ 3*n ∧
    87*n < 500*a ∧ 87*n < 500*b ∧ 8*a < 3*n ∧ 8*b < 3*n)

def cOK (n a b c : ℕ) : Bool :=
  let k := n/2
  decide (a+b ≤ c+1 ∧ 2*(a+b)^2 < 25*c ∧
    n^2*b < 50*((k-a)*c) ∧ n^2*a < 50*((k-b)*c) ∧
    n^2*(b-1) < 50*((k-a)*(c-a)) ∧ n^2*(a-1) < 50*((k-b)*(c-b)))

def zOK (n a b z : ℕ) : Bool :=
  let r := n-a-b
  let f := (n-1)/2
  decide (1000*z < 43*n^2 ∧ 91*n^2 < 30000*z ∧
    2*z ≤ r*(f-b) ∧ 2*z ≤ r*(f-a))

def shape (n a b c z : ℕ) : Bool :=
  pairOK n a b && cOK n a b c && zOK n a b z

def impossible (n a b c z : ℕ) : Bool :=
  let r := n-a-b
  let f := (n-1)/2
  let lx := loX n a r z
  let ly := loY n b r z
  let hx := r*(f-b)-2*z
  let hy := r*(f-a)-2*z
  decide (hx < lx ∨ hy < ly ∨ n^2 < 8*(c+lx+ly+z) ∨
    25*(c+hx+hy+z) ≤ 3*n^2)

def checkN (n : ℕ) : Bool :=
  (List.range (n+1)).all fun a =>
    (List.range (n-a+1)).all fun b =>
      if pairOK n a b then
        (List.range (a*b+1)).all fun c =>
          if cOK n a b c then
            (List.range ((43*n^2)/1000+1)).all fun z =>
              !zOK n a b z || impossible n a b c z
          else true
      else true

lemma checkN_sound {n a b c z : ℕ} (hab : a+b ≤ n) (hc : c ≤ a*b)
    (hz : 1000*z < 43*n^2) (h : checkN n = true) :
    shape n a b c z = true → impossible n a b c z = true := by
  unfold checkN at h
  rw [List.all_eq_true] at h
  have ha := h a (List.mem_range.mpr (by omega : a < n+1))
  rw [List.all_eq_true] at ha
  have hb := ha b (List.mem_range.mpr (by omega : b < n-a+1))
  intro hs
  have hs' : pairOK n a b = true ∧ cOK n a b c = true ∧ zOK n a b z = true := by
    simpa only [shape, Bool.and_eq_true, and_assoc] using hs
  rw [if_pos hs'.1, List.all_eq_true] at hb
  have hd := hb c (List.mem_range.mpr (by omega : c < a*b+1))
  rw [if_pos hs'.2.1, List.all_eq_true] at hd
  have hz' : z < 43*n^2/1000+1 := by omega
  have he := hd z (List.mem_range.mpr hz')
  simpa [hs'.2.2] using he

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in

lemma checks : ∀ n ∈ [12,13,14,15,16,17,19,20,21,22,23,25,27], checkN n = true := by
  decide

end Finite128


namespace Test128

def H1 : Prop :=
  ∀ n a b r c x y z : ℕ,
    let k := n/2
    let f := (n-1)/2
    12 ≤ n → (n ≤ 17 ∨ n = 19 ∨ (20 ≤ n ∧ n ≤ 23) ∨ n = 25 ∨ n = 27) → a+b+r = n → 11*n < 20*(a+b) → 5*(a+b) ≤ 3*n →
    87*n < 500*a → 87*n < 500*b → 8*a < 3*n → 8*b < 3*n →
    a+b ≤ c+1 → c ≤ a*b → 1000*z < 43*n^2 → 2*(a+b)^2 < 25*c → 91*n^2 < 30000*z →
    3*n^2 < 25*(c+x+y+z) → 8*(c+x+y+z) ≤ n^2 →
    x+2*z ≤ r*(f-b) → y+2*z ≤ r*(f-a) →
    n^2*r^2 < 50*((k-a)*r*x+(k-a)^2*z) →
    n^2*r^2 < 50*((k-b)*r*y+(k-b)^2*z) →
    n^2*a < 50*((k-r)*x+a*z) → n^2*b < 50*((k-r)*y+b*z) →
    n^2*b < 50*((k-a)*c) → n^2*a < 50*((k-b)*c) →
    n^2*(b-1) < 50*((k-a)*(c-a)) → n^2*(a-1) < 50*((k-b)*(c-b)) →
    n^2*(a-1) < 50*((k-r-1)*x+(a-1)*z) → n^2*(b-1) < 50*((k-r-1)*y+(b-1)*z) → False

open Finite128

lemma loX_le {n a r z x : ℕ}
    (h1 : n^2*r^2 < 50*((n/2-a)*r*x+(n/2-a)^2*z))
    (h2 : n^2*a < 50*((n/2-r)*x+a*z))
    (h3 : n^2*(a-1) < 50*((n/2-r-1)*x+(a-1)*z)) : loX n a r z ≤ x := by
  unfold loX
  apply max_le
  · apply lb_le
    simpa only [mul_add, mul_assoc] using h1
  · apply max_le
    · apply lb_le
      simpa only [mul_add, mul_assoc] using h2
    · apply lb_le
      simpa only [mul_add, mul_assoc] using h3

theorem solve : H1 := by
  intro n a b r c x y z
  dsimp only
  intro hn hcases habr hp1 hp2 ha1 hb1 ha2 hb2
    hc1 hc2 hz1 hcSq hz2 hs1 hs2 hix hiy hAx1 hAy1 hAx2 hAy2
    hAc hBc hAb hBa hAx3 hAy3
  have hr : r = n-a-b := by omega
  subst r
  have hab : a+b ≤ n := by omega
  have hnmem : n ∈ [12,13,14,15,16,17,19,20,21,22,23,25,27] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hs : shape n a b c z = true := by
    simp only [shape, pairOK, cOK, zOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hp1, hp2, ha1, hb1, ha2, hb2⟩,
      ⟨hc1, hcSq, hAc, hBc, hAb, hBa⟩⟩,
      ⟨hz1, hz2, by omega, by omega⟩⟩
  have hchk := checkN_sound hab hc2 hz1 (checks n hnmem) hs
  have hxl := loX_le hAx1 hAx2 hAx3
  have hyl : loY n b (n-a-b) z ≤ y := loX_le hAy1 hAy2 hAy3
  simp only [impossible, decide_eq_true_eq] at hchk
  omega

end Test128


theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1.H1 := Test128.solve

