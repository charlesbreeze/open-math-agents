import OMAReductions.R_oeis_a275300_R2

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA

private theorem norm_lift (d u v k : ℤ)
    (h : d^2 + 2*(u^2+u*v+v^2) = 3*k) :
    ∃ a b : ℤ, a^2+a*b+b^2 = u^2+u*v+v^2 ∧ (3 : ℤ) ∣ d+2*a+b := by
  have hh : (d : ZMod 3)^2 + 2*((u : ZMod 3)^2+(u : ZMod 3)*(v : ZMod 3)+(v : ZMod 3)^2) = 0 := by
    have ht := congrArg (fun z : ℤ => (z : ZMod 3)) h
    push_cast at ht
    simpa only [show (3 : ZMod 3) = 0 by decide, zero_mul] using ht
  have hf : ((d : ZMod 3)+(2*(u : ZMod 3)+(v : ZMod 3))) *
      ((d : ZMod 3)-(2*(u : ZMod 3)+(v : ZMod 3))) = 0 := by
    calc
      _ = (d : ZMod 3)^2 + 2*((u : ZMod 3)^2+(u : ZMod 3)*(v : ZMod 3)+(v : ZMod 3)^2) := by
        have h3 : (3 : ZMod 3) = 0 := by decide
        linear_combination -(2*(u : ZMod 3)^2+2*(u : ZMod 3)*(v : ZMod 3)+(v : ZMod 3)^2) * h3
      _ = 0 := hh
  rcases mul_eq_zero.mp hf with hp | hm
  · refine ⟨u, v, rfl, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    linear_combination hp
  · refine ⟨-u, -v, by ring, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    linear_combination hm

private theorem place_min (a b c : ℤ) (hs : 0 ≤ a+b+c)
    (hab : |a| ≤ |b|) (hac : |a| ≤ |c|) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = a^2+b^2+c^2 ∧ |y| ≤ x ∧ |y| ≤ |z| ∧ x+y+z = a+b+c := by
  have bound (e : ℤ) (he : |a| ≤ |e|) (hl : e < |a|) : e ≤ -|a| := by
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h] at he
      omega
    · rw [abs_of_nonpos h] at he
      omega
  have hor : |a| ≤ b ∨ |a| ≤ c := by
    by_contra! h
    have hb := bound b hab h.1
    have hc := bound c hac h.2
    have ha := le_abs_self a
    have ha0 := abs_nonneg a
    omega
  rcases hor with hb | hc
  · exact ⟨b, a, c, by ring, hb, hac, by ring⟩
  · exact ⟨c, a, b, by ring, hc, hab, by ring⟩

private theorem sort_triple (a b c : ℤ) (hs : 0 ≤ a+b+c) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = a^2+b^2+c^2 ∧ |y| ≤ x ∧ |y| ≤ |z| ∧ x+y+z = a+b+c := by
  by_cases hab : |a| ≤ |b|
  · by_cases hac : |a| ≤ |c|
    · exact place_min a b c hs hab hac
    · obtain ⟨x,y,z,h1,h2,h3,h4⟩ := place_min c a b (by linarith) (by omega) (by omega)
      exact ⟨x,y,z, by linarith, h2, h3, by linarith⟩
  · by_cases hbc : |b| ≤ |c|
    · obtain ⟨x,y,z,h1,h2,h3,h4⟩ := place_min b c a (by linarith) hbc (by omega)
      exact ⟨x,y,z, by linarith, h2, h3, by linarith⟩
    · obtain ⟨x,y,z,h1,h2,h3,h4⟩ := place_min c a b (by linarith) (by omega) (by omega)
      exact ⟨x,y,z, by linarith, h2, h3, by linarith⟩

set_option maxHeartbeats 2000000 in
private theorem lift_norm : OMA.R_oeis_a275300_R2.H1 := by
  intro n w s u v heq
  have he : ((s : ℤ)^2)^2 + 2*(u^2+u*v+v^2) = 3*((n : ℤ)-(w : ℤ)^3) := by
    linear_combination -heq
  obtain ⟨a,b,hab,hdiv⟩ := norm_lift ((s : ℤ)^2) u v ((n : ℤ)-(w : ℤ)^3) he
  let x : ℤ := (((s : ℤ)^2)+2*a+b)/3
  have hx : 3*x = (s : ℤ)^2+2*a+b := by
    exact Int.mul_ediv_cancel' hdiv
  have he' : ((s : ℤ)^2)^2 + 2*(a^2+a*b+b^2) = 3*((n : ℤ)-(w : ℤ)^3) := by
    rw [hab]
    exact he
  have ht : 3*x-2*a-b-(s : ℤ)^2 = 0 := by linarith
  have hp := congrArg (fun t : ℤ => t * (3*x-2*a-b+(s : ℤ)^2)) ht
  have hsq : x^2+(x-a)^2+(x-a-b)^2+(w : ℤ)^3 = n := by
    have hh : 3*(x^2+(x-a)^2+(x-a-b)^2+(w : ℤ)^3-(n : ℤ)) = 0 := by
      linear_combination hp + he'
    linarith
  have hsum : x+(x-a)+(x-a-b) = (s : ℤ)^2 := by linarith
  obtain ⟨p,q,r,h1,h2,h3,h4⟩ := sort_triple x (x-a) (x-a-b) (by nlinarith [sq_nonneg (s : ℤ)])
  refine ⟨p,q,r, ?_, ?_⟩
  · refine ⟨?_, h2, h3, ?_⟩
    · linarith
    · exact ⟨(s : ℤ), by rw [h4, hsum]; ring⟩
  · exact h4.trans hsum

end OMA

theorem OMA.solution : OMA.R_oeis_a275300_R2.H1 := OMA.lift_norm

