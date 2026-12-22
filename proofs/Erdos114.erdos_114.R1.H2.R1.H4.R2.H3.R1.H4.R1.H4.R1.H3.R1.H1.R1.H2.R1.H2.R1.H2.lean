import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and child proofs.

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 755/1000 →
    1/2 ≤ ‖F.coeff 5‖ →
    47/100 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 1024, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 1024 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/1024)) ((i+1:ℕ)*(Real.pi/1024)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/1024*(244989/1024) ≤ (Real.pi/1024)*∑ i ∈ Finset.range 1024,(A i+C i)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 755/1000 →
    1/2 ≤ ‖F.coeff 5‖ →
    47/100 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 1024, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 1024 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/1024)) ((i+1:ℕ)*(Real.pi/1024)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/1024*(244989/1024) ≤ (Real.pi/1024)*∑ i ∈ Finset.range 1024,(A i+C i)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  by_cases hcut0 : γ ≤ ((400:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    exact h1 F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hL0 hlow
  · have hR0 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    exact h2 F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hR0 hlow
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1



noncomputable section
namespace EHP
open Polynomial Complex Finset Metric Set
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree  ≤  p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree  ≤  p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree  ≤  1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def rotatedHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) : ℂ[X] :=
  C ((p.natDegree.choose d : ℂ)⁻¹) * hasseDeriv d (p.comp (C u * X))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (taylor ((h:ℂ)*I) (rotatedHasseSlice p d u))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    (rotatedHasseSlice p d u).coeff j =
      ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) * p.coeff (j+d) * u^(j+d) := by
  simp only [rotatedHasseSlice,coeff_C_mul,hasseDeriv_coeff,comp_C_mul_X_coeff]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem rotatedHasseSlice_natDegree_le (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    (rotatedHasseSlice p d u).natDegree  ≤  p.natDegree-d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d)]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_coeff_sum (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree  ≤  j+M+d) :
    (realHasseSlice p d u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j:ℂ)*(rotatedHasseSlice p d u).coeff (l+j)) *
        ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedHasseSlice p d u) j
  have hrot := rotatedHasseSlice_natDegree_le p d u
  rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedHasseSlice p d u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0  ≤  z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates

namespace EHP.Certificates



set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_nonneg (N d : ℕ) : 0  ≤  stripSineLower N d :=
  (by positivity : 0  ≤  2*((d:ℚ)/N)).trans (le_max_left ..)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_margin {x t : ℝ} (ht : 0  ≤  t)
    (hlo : Real.pi*t  ≤  x) (hhi : x  ≤  Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6)  ≤  |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t  ≤  y := le_min hlo (by linarith)
  have hy0 : 0  ≤  y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y  ≤  Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0  ≤  2/Real.pi)
    convert this using 1 <;> field_simp <;> ring
  · have h3 : 3*t  ≤  y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d  ≤  stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ))  ≤  θ)
    (hhi : θ  ≤  (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ)  ≤  |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start%N) (N-start%N-width))
  have h₂ := hd.trans (min_le_right (start%N) (N-start%N-width))
  have hsum : d + start%N + width  ≤  N := by omega
  have hlowNat : N*(start/N)+d  ≤  start := by omega
  have hhighNat : start+width+d  ≤  N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ)  ≤  start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ)  ≤  (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a  ≤  θ at hlo
  change θ  ≤  (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h

end EHP.Certificates

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedBin (N P Q i start width : ℕ) : ℕ :=
  if (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N then
    1+(2*Q*stripAngleMargin N start width)/N else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedUpper {K : Type*} [Field K] (Q bin : ℕ) (B b₀ b₁ X : K) : K :=
  if bin=0 then 2*B*b₁ else -(2*B*b₀*X*((bin-1:ℕ):K)/(Q:K))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem signed_sine_on_strip {N start width : ℕ} (hN : 0<N)
    (cover : start%N+width ≤ N) (t : ℝ)
    (hl : start*(Real.pi/N) ≤ t) (hr : t ≤ (start+width:ℕ)*(Real.pi/N)) :
    Real.sin t=(-1:ℝ)^((start/N)%2)*|Real.sin t| := by
  let k := start/N
  let a := Real.pi/(N:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have hk : ((N*k:ℕ):ℝ)*a=(k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have rem := Nat.mod_add_div start N
  have hlo : N*k ≤ start := by dsimp only [k]; omega
  have hhi : start+width ≤ N*k+N := by dsimp only [k]; omega
  have l := mul_le_mul_of_nonneg_right (show ((N*k:ℕ):ℝ) ≤ (start:ℝ) by exact_mod_cast hlo) ha
  have r := mul_le_mul_of_nonneg_right
    (show ((start+width:ℕ):ℝ) ≤ ((N*k+N:ℕ):ℝ) by exact_mod_cast hhi) ha
  change (start:ℝ)*a ≤ t at hl
  change t ≤ ((start+width:ℕ):ℝ)*a at hr
  rw [hk] at l
  have rkey : ((N*k+N:ℕ):ℝ)*a=(k:ℝ)*Real.pi+Real.pi := by rw [Nat.cast_add,add_mul,hk,hNa]
  rw [rkey] at r
  have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t-k*Real.pi by linarith only [hl,l])
    (show t-k*Real.pi ≤ Real.pi by linarith only [hr,r])
  have eqn := Real.sin_add_nat_mul_pi (t-(k:ℝ)*Real.pi) k
  rw [sub_add_cancel] at eqn
  have mag : |Real.sin t|=Real.sin (t-k*Real.pi) := by
    rw [eqn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nonneg]
  rw [mag,eqn,neg_one_pow_eq_pow_mod_two k]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedBin_le (N P Q i start width : ℕ) (hN : 0<N) :
    stripSignedBin N P Q i start width  ≤  Q+1 := by
  unfold stripSignedBin
  split_ifs
  · have h := Nat.mod_lt start hN
    have h₁ := min_le_left (start%N) (N-start%N-width)
    have h₂ := min_le_right (start%N) (N-start%N-width)
    have hmin : 2*stripAngleMargin N start width ≤ N := by
      unfold stripAngleMargin; omega
    have num : 2*Q*stripAngleMargin N start width ≤ Q*N := by
      calc _=Q*(2*stripAngleMargin N start width) := by ring
           _ ≤ _ := Nat.mul_le_mul_left Q hmin
    have hb := Nat.div_le_div_right (c:=N) num
    rw [Nat.mul_div_cancel _ hN] at hb
    omega
  · omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedUpper_sound {N P Q i start width : ℕ} (hN : 0<N) (hP : 0<P) (hQ : 0<Q)
    (t v X B b₀ b b₁ : ℝ)
    (hl : (i:ℝ)*(Real.pi/P) ≤ t) (hr : t ≤ (i+1:ℕ)*(Real.pi/P))
    (vl : (start:ℝ)*(Real.pi/N) ≤ v) (vr : v ≤ (start+width:ℕ)*(Real.pi/N))
    (hX : 0 ≤ X) (hx : X ≤ |Real.sin t|) (hB : 0 ≤ B) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) :
    -(2*Real.sin t*(B*(b*Real.sin v)))  ≤ 
      stripSignedUpper Q (stripSignedBin N P Q i start width) B b₀ b₁ X := by
  have bpos := hb₀.trans hb
  have b₁pos := bpos.trans hb₁
  by_cases ok : (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N
  · let M := stripAngleMargin N start width
    let J := 2*Q*M/N
    have nonnegSin := stripSineLower_le (start:=start) (width:=width) hN le_rfl v vl vr
    have l : 2*((M:ℚ)/N)  ≤  stripSineLower N M := le_max_left ..
    have lr : ((2*((M:ℚ)/N):ℚ):ℝ)  ≤  (stripSineLower N M:ℝ) := Rat.cast_le.mpr l
    push_cast at lr
    have l' : 2*((M:ℝ)/N)  ≤  |Real.sin v| := lr.trans nonnegSin
    have jj : J*N ≤ 2*Q*M := Nat.div_mul_le_self _ _
    have jy : (J:ℝ)/Q  ≤  2*((M:ℝ)/N) := by
      have jj' : (J:ℝ)*N ≤ 2*Q*M := by exact_mod_cast jj
      rw [div_le_iff₀ (by exact_mod_cast hQ : (0:ℝ)<Q)]
      field_simp [show (0:ℝ)<N by exact_mod_cast hN] at jj' ⊢
      linarith only [jj']
    have tphase := signed_sine_on_strip (start:=i) (width:=1) hP (by have := Nat.mod_lt i hP; omega) t hl hr
    have vphase := signed_sine_on_strip hN ok.2 v vl vr
    have product : Real.sin t*Real.sin v=|Real.sin t| * |Real.sin v| := by
      conv_lhs => rw [tphase,vphase,ok.1]
      calc _=((-1:ℝ)^((start/N)%2))^2*(|Real.sin t| * |Real.sin v|) := by ring
           _=_ := by rw [pow_right_comm]; norm_num
    have ordered : 2*B*b₀*X*((J:ℝ)/Q)  ≤  2*B*b*(|Real.sin t| * |Real.sin v|) := by
      rw [←mul_assoc]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*B)) hx hX
        (mul_nonneg (by positivity) bpos)) (jy.trans l') (by positivity) (by positivity)
    simp only [stripSignedBin,if_pos ok,stripSignedUpper,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,false_and,if_false,Nat.add_sub_cancel_left] 
    change -(2*Real.sin t*(B*(b*Real.sin v)))  ≤  -(2*B*b₀*X*(J:ℝ)/Q)
    calc _ = -(2*B*b*(Real.sin t*Real.sin v)) := by ring
         _  ≤  _ := by rw [product,mul_div_assoc]; linarith only [ordered]
  · simp only [stripSignedBin,if_neg ok,stripSignedUpper,if_pos rfl]
    have absprod : |2*Real.sin t*(B*(b*Real.sin v))|  ≤  2*B*b₁ := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg bpos,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have ht : |Real.sin t| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩
      have hv : |Real.sin v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin v,Real.sin_le_one v⟩
      calc _  ≤  2*1*(B*(b₁*1)) := by gcongr
           _ = _ := by ring
    exact (neg_le_abs _).trans absprod

end EHP.Certificates


noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem normalized_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (r i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi, sum_insert hi]
    let P : ℝ[X] := ∏ j ∈ s, (1 - C (r j) * X)
    change P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = _ at ih
    change ((1 - C (r i) * X) * P).coeff 0 = 1 ∧
      ((1 - C (r i) * X) * P).coeff 1 ^ 2 - 2 * ((1 - C (r i) * X) * P).coeff 2 = _
    simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, ih.1, mul_zero, sub_zero, mul_one, true_and]
    linarith only [ih.2]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem scaled_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (q : ℝ[X]) (a : ℝ) (he : q = C a * ∏ i ∈ s, (1 - C (r i) * X)) :
    q.coeff 1 ^ 2 - 2 * a * q.coeff 2 = a ^ 2 * ∑ i ∈ s, r i ^ 2 := by
  have h := (normalized_product_moment s r).2
  rw [he, coeff_C_mul, coeff_C_mul, ← h]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem reverse_linear_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
  classical
  have h1 : (1 : ℝ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ℝ)
  have hX : (X : ℝ[X]).reverse = 1 := by
    simpa only [one_mul] using ((reverse_mul_X (1 : ℝ[X])).trans h1)
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using h1
  | @insert i s hi ih =>
    simp only [prod_insert hi, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one, map_neg, neg_mul]
    rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem enumerate_split_real_roots (q : ℝ[X]) (hs : q.Splits) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots := by
  classical
  let L := q.roots.toList
  have hl : L.length = q.natDegree := by simp only [L, Multiset.length_toList, hs.natDegree_eq_card_roots]
  let r (i : Fin q.natDegree) := L.get (Fin.cast hl.symm i)
  have hlist : List.ofFn r = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [r, List.get_eq_getElem]
  have hr : (List.ofFn r : Multiset ℝ) = q.roots := by rw [hlist]; exact Multiset.coe_toList _
  exact ⟨r,hr⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_real_root_factorization (q : ℝ[X]) (hs : q.Splits) (r : Fin q.natDegree → ℝ)
    (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q = C q.leadingCoeff * ∏ i, (X - C (r i)) := by
  have hfac := hs.eq_prod_roots
  rw [← hr] at hfac
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply] at hfac
  exact hfac

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_forward_sum_numerator (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (r : Fin q.natDegree → ℝ) (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q.coeff (q.natDegree-1)^2 - 2*q.leadingCoeff*q.coeff (q.natDegree-2) =
      q.leadingCoeff^2 * ∑ i, r i^2 := by
  have hfac := split_real_root_factorization q hs r hr
  have hrq : q.reverse = C q.leadingCoeff * ∏ i, (1 - C (r i) * X) := by
    calc q.reverse = _ := congrArg Polynomial.reverse hfac
         _ = _ := by rw [reverse_mul_of_domain, reverse_C, reverse_linear_product]
  have h := scaled_product_moment univ r q.reverse q.leadingCoeff hrq
  rw [coeff_reverse, revAt_le (by omega : 1  ≤  q.natDegree),
    coeff_reverse, revAt_le hm] at h
  exact h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_centered_sum_nonneg (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree) :
    q.coeff (q.natDegree-1)^2  ≤  (q.natDegree:ℝ)*
      (q.coeff (q.natDegree-1)^2-2*q.leadingCoeff*q.coeff (q.natDegree-2)) := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have h₁ := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega),←hr] at h₁
  simp only [Multiset.sum_coe,List.sum_ofFn] at h₁
  rw [split_forward_sum_numerator q hs hm r hr,h₁]
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q.natDegree => (1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  calc
    _ = q.leadingCoeff^2 * (∑ i, r i)^2 := by ring
    _  ≤  q.leadingCoeff^2 * ((q.natDegree:ℝ) * ∑ i, r i^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_root_moments (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (hzero : q.coeff 0  ≠  0) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots ∧
      (∀ i, r i  ≠  0) ∧ q.coeff 0 = q.leadingCoeff * ∏ i, -r i ∧
      (∑ i, r i ^ 2) =
        (q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
          2 * q.coeff (q.natDegree - 2) / q.leadingCoeff ∧
      (∑ i, (r i)⁻¹ ^ 2) = (q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0 := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have hnz (i) : r i  ≠  0 := by
    intro h
    apply hzero
    have hmroot : r i ∈ q.roots := by
      rw [← hr]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [IsRoot, coeff_zero_eq_eval_zero, h] using isRoot_of_mem_roots hmroot
  have hfac := split_real_root_factorization q hs r hr
  have hconst := hs.eval_eq_prod_roots 0
  rw [← hr, ← coeff_zero_eq_eval_zero] at hconst
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply, zero_sub] at hconst
  refine ⟨r, hr, hnz, hconst, ?_, ?_⟩
  · have h := split_forward_sum_numerator q hs hm r hr
    have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun hq => hzero (by simp [hq]))
    field_simp [hlc]
    linarith only [h]
  · have factor (i) : (X - C (r i) : ℝ[X]) = C (-r i) * (1 - C (r i)⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz i)]
      simp [sub_eq_add_neg, add_comm]
    have hq : q = C (q.coeff 0) * ∏ i, (1 - C (r i)⁻¹ * X) := by
      calc q = _ := hfac
           _ = _ := by simp_rw [factor]; rw [prod_mul_distrib, ← map_prod, hconst, map_mul, mul_assoc]
    have h := scaled_product_moment univ (fun i => (r i)⁻¹) q (q.coeff 0) hq
    calc
      _ = (q.coeff 1^2 - 2*q.coeff 0*q.coeff 2) / q.coeff 0^2 :=
        (eq_div_iff (pow_ne_zero _ hzero)).mpr (by linarith only [h])
      _ = _ := by field_simp [hzero]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_moment_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ) ^ 2  ≤ 
      ((q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
        2 * q.coeff (q.natDegree - 2) / q.leadingCoeff) *
      ((q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0) := by
  obtain ⟨r, _, hnz, _, h₂, hneg⟩ := split_real_root_moments q hs hm hzero
  rw [← h₂, ← hneg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i => (r i)⁻¹)
  simpa only [mul_inv_cancel₀ (hnz _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2  ≤  q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2  ≤  g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP

noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem inverse_moment_upper (q : ℝ[X]) {D A B : ℝ} (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) :
    (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0  ≤  (A/D)^2 + B/D := by
  have hzero := hD.trans_le hd
  have h1 : |q.coeff 1 / q.coeff 0|  ≤  A/D := by
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hD hd
  have h2 : -(2 * q.coeff 2 / q.coeff 0)  ≤  B/D := by
    apply (neg_le_abs _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
    exact div_le_div₀ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans hb) hb hD hd
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hp
  linarith only [hp, h2]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_moment_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    (D A B T : ℝ) (hD : 0 < D) (hd : D  ≤  |q.coeff 0|)
    (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) (hT : 0  ≤  T)
    (htop : (q.coeff (q.natDegree-1) / q.leadingCoeff)^2 -
      2 * q.coeff (q.natDegree-2) / q.leadingCoeff  ≤  T)
    (htest : T * (A^2 + D*B) < (q.natDegree : ℝ)^2 * D^2) : ¬q.Splits := by
  intro hs
  have hzero := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r, _, _, _, _, he⟩ := split_real_root_moments q hs hm hzero
  have hnn : 0  ≤  (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 := by
    rw [← he]
    positivity
  have h := (split_real_reciprocal_moment_bound q hs hm hzero).trans
    (mul_le_mul htop (inverse_moment_upper q hD hd ha hb) hnn hT)
  have heq : T * ((A/D)^2 + B/D) = T * (A^2 + D*B) / D^2 := by
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hD)).mp h)) htest


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.leadingCoeff / q.coeff 0)^2  ≤ 
      ((q.coeff 1 / q.coeff 0)^2 - 2*q.coeff 2 / q.coeff 0)^q.natDegree := by
  classical
  obtain ⟨r, _, hnz, hconst, _, hsecond⟩ := split_real_root_moments q hs hm hzero
  have hdeg : 0 < q.natDegree := by omega
  have hdeg' : (0:ℝ) < q.natDegree := by exact_mod_cast hdeg
  have hp : ∏ i, (r i)⁻¹ ^ 2 = (q.leadingCoeff / q.coeff 0)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hzero)).mpr
    calc (∏ i, (r i)⁻¹ ^ 2) * q.coeff 0^2 =
        q.leadingCoeff^2 * ((∏ i, (r i)⁻¹ ^ 2) * ∏ i, (-r i)^2) := by
          simp only [hconst, mul_pow, prod_pow]
          ring
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [neg_sq, ←mul_pow, inv_mul_cancel₀ (hnz _), one_pow, prod_const_one, mul_one]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => (r i)⁻¹ ^ 2) (fun _ _ => zero_le_one) (by simpa using hdeg')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) h q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hdeg.ne',
    div_pow] at hpow
  rw [← hp, ← hsecond, mul_comm]
  exact (le_div_iff₀ (pow_pos hdeg' _)).mp hpow

end EHP

noncomputable section

open Polynomial

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D A B : ℝ} (hX : 0  ≤  X) (hl : X  ≤  |q.leadingCoeff|) (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2*|q.coeff 2|  ≤  B)
    (htest : (A^2/D+B)^q.natDegree <
      (q.natDegree : ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)) :
    ¬ q.Splits := by
  intro hs
  let s := |q.coeff 0|
  let v := (q.coeff 1/q.coeff 0)^2 - 2*q.coeff 2/q.coeff 0
  have hpos : 0 < s := hD.trans_le hd
  have hz := abs_pos.mp hpos
  have hprod := split_real_reciprocal_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at hprod
  obtain ⟨r, _, _, _, _, hv⟩ := split_real_root_moments q hs hm hz
  have hnn : 0  ≤  v := by dsimp [v]; rw [←hv]; positivity
  have hsquare : (q.coeff 0)^2 = s^2 := (sq_abs _).symm
  have hratio : (q.leadingCoeff/q.coeff 0)^2 * s^2 = |q.leadingCoeff|^2 := by
    rw [div_pow, ←hsquare, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  have hmain : (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2)
         ≤  (s*v)^q.natDegree := by
    calc
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) *
          (s^(q.natDegree-2)*s^2) := by rw [←hratio]; ring
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) * s^q.natDegree := by
        rw [←pow_add, Nat.sub_add_cancel hm]
      _  ≤  _ := by rw [mul_pow, mul_comm (s^q.natDegree)]; gcongr
  have h1 : s*(q.coeff 1/q.coeff 0)^2 = |q.coeff 1|^2/s := by
    rw [div_pow, hsquare, sq_abs]
    field_simp [hpos.ne'] <;> simp only [s, sq_abs] <;> ring
  have h2 : s* (-(2*q.coeff 2/q.coeff 0))  ≤  2*|q.coeff 2| := by
    calc
      _  ≤  s*|2*q.coeff 2/q.coeff 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
                  change s * (2*|q.coeff 2|/s) = _; field_simp
  have hbound : s*v  ≤  A^2/D+B := by
    dsimp only [v]
    rw [sub_eq_add_neg, mul_add, h1]
    exact add_le_add (div_le_div₀ (sq_nonneg A)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hD hd) (h2.trans hb)
  have hex := pow_le_pow_left₀ (mul_nonneg hpos.le hnn) hbound q.natDegree
  have hlower : (q.natDegree:ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)  ≤ 
      (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2) := by
    gcongr
  exact (not_lt_of_ge (hlower.trans (hmain.trans hex))) htest

end EHP

noncomputable section
open Polynomial Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_forward_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.coeff 0 / q.leadingCoeff)^2  ≤ 
      ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
        2*q.coeff (q.natDegree-2)/q.leadingCoeff)^q.natDegree := by
  classical
  obtain ⟨r, _, _, hconst, hsums, _⟩ := split_real_root_moments q hs hm hzero
  have hm' : 0 < q.natDegree := by omega
  have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun e => hzero (by simp [e]))
  have hp : (∏ i, r i ^ 2) = (q.coeff 0 / q.leadingCoeff)^2 := by
    rw [hconst, mul_div_cancel_left₀ _ hlc, ← prod_pow]
    simp only [neg_sq]
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => r i ^ 2) (fun _ _ => zero_le_one)
    (by simpa using (show (0:ℝ)<q.natDegree by exact_mod_cast hm')) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hg
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) hg q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hm'.ne',
    div_pow,hp,hsums] at hpow
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast hm' : (0:ℝ)<q.natDegree) _)).mp hpow


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_forward_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D T : ℝ} (hX : 0<X) (hx : X ≤ |q.leadingCoeff|) (hD : 0<D)
    (hd : D ≤ |q.coeff 0|)
    (htop : |q.leadingCoeff| * ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
      2*q.coeff (q.natDegree-2)/q.leadingCoeff)  ≤  T)
    (htest : T^q.natDegree < (q.natDegree:ℝ)^q.natDegree * X^(q.natDegree-2) * D^2) :
    ¬q.Splits := by
  intro hs
  let a := |q.leadingCoeff|
  let v := (q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
    2*q.coeff (q.natDegree-2)/q.leadingCoeff
  have ha : 0<a := hX.trans_le hx
  have hz := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r,_,_,_,hr,_⟩ := split_real_root_moments q hs hm hz
  have hv : 0 ≤ v := by dsimp only [v]; rw [←hr]; positivity
  have he := split_real_forward_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at he
  have hqa : q.leadingCoeff^2=a^2 := (sq_abs _).symm
  have hpow : a^(q.natDegree-2)*a^2=a^q.natDegree := by rw [←pow_add,Nat.sub_add_cancel hm]
  have hcancel : (q.coeff 0/q.leadingCoeff)^2 * a^2 = |q.coeff 0|^2 := by
    rw [div_pow,hqa,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'),sq_abs]
  have hid : ((q.natDegree:ℝ)^q.natDegree*(q.coeff 0/q.leadingCoeff)^2) * a^q.natDegree =
      (q.natDegree:ℝ)^q.natDegree * a^(q.natDegree-2) * |q.coeff 0|^2 := by
    rw [←hpow,←hcancel]
    ring
  have hscl := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le q.natDegree)
  rw [hid,←mul_pow,mul_comm v a] at hscl
  have hb := hscl.trans (pow_le_pow_left₀ (mul_nonneg ha.le hv) htop _)
  have hlow : (q.natDegree:ℝ)^q.natDegree*X^(q.natDegree-2)*D^2  ≤ 
      (q.natDegree:ℝ)^q.natDegree*a^(q.natDegree-2)*|q.coeff 0|^2 := by gcongr
  exact (not_lt_of_ge (hlow.trans hb)) htest

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_top (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := realHasseSlice p d u h
    let E := u^(m+d)
    let G := rotatedHasseSlice p d u
    q.coeff m=E.im ∧ q.coeff (m-1)=(m:ℝ)*h*E.re ∧
      q.coeff (m-2)=(G.coeff (m-2)).im-((m:ℝ)*((m:ℝ)-1)/2)*h^2*E.im := by
  dsimp only
  let G := rotatedHasseSlice p d u
  have hmd : 1 ≤ m := by omega
  have hmₙ : p.coeff (m+d)=1 := hd ▸ hp.coeff_natDegree
  have hc₁ : p.coeff (m-1+d)=0 := by
    rw [show m-1+d=p.natDegree-1 by omega]
    exact hc
  have htop : G.coeff m=u^(m+d) := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hd,hmₙ,div_self (by exact_mod_cast (Nat.choose_pos (by omega : d ≤ m+d)).ne')]
    simp
  have hzero : G.coeff (m-1)=0 := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hc₁]
    ring
  have top := realHasseSlice_coeff_sum p d u h m 0 (by omega)
  have sub := realHasseSlice_coeff_sum p d u h (m-1) 1 (by omega)
  have third := realHasseSlice_coeff_sum p d u h (m-2) 2 (by omega)
  change (realHasseSlice p d u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at top sub third
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.cast_one,
    one_mul,pow_zero,mul_one,htop] at top
  have e₁ : 1+(m-1)=m := by omega
  have e₂ : 1+(m-2)=m-1 := by omega
  have e₃ : 2+(m-2)=m := by omega
  have ch₁ : m.choose (m-1)=m := by rw [Nat.choose_symm hmd]; simp
  have ch₂ : (m.choose (m-2):ℂ)=(m:ℂ)*((m:ℂ)-1)/2 := by
    rw [Nat.choose_symm hm,Nat.cast_choose_two]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one,e₁,e₂,e₃,ch₁,ch₂,htop,hzero,mul_zero,zero_mul,
    add_zero,zero_add] at sub third
  refine ⟨top, ?_, ?_⟩
  · rw [sub]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  · rw [third]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,G]
    ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_natDegree_of_im_ne_zero (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) : (realHasseSlice p d u h).natDegree=m := by
  have ht := (realHasseSlice_top p hp hm hd hc u h).1
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero (ht ▸ ha))
  intro j hj
  rw [realHasseSlice_coeff_sum p d u h j 0 (by omega)]
  simp only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d),mul_zero,
    zero_mul,Complex.zero_im]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_moment (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ) :
    let q := realHasseSlice p d u h
    let a := (u^(m+d)).im
    q.coeff (m-1)^2-2*a*q.coeff (m-2) =
      (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨_,hb,he⟩ := realHasseSlice_top p hp hm hd hc u h
  dsimp only at hb he ⊢
  have hunit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at hunit
  rw [hb,he,mul_pow,mul_pow,←hunit]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_centered_moment_nonneg_of_hasse_splits (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) (hs : (realHasseSlice p d u h).Splits) :
    0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨ha',hb,_⟩ := realHasseSlice_top p hp hm hd hc u h
  have moment := realHasseSlice_moment p hp hm hd hc u hu h
  have deg := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have hv := split_real_centered_sum_nonneg _ hs (by omega)
  dsimp only at ha' hb moment
  rw [deg,leadingCoeff,deg,ha',moment,hb] at hv
  have unit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at unit
  rw [mul_pow,mul_pow,←unit] at hv
  have hp₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply (mul_nonneg_iff_of_pos_left hp₀).mp
  linarith only [hv]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_signed_product (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (h X D T : ℝ) (hx : 0<X) (hXa : X ≤ |(u^(m+d)).im|) (hD : 0<D)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hT : (m:ℝ)*h^2*((m:ℝ)-(u^(m+d)).im^2)-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im  ≤  T)
    (test : T^m < (m:ℝ)^m * X^(2*m-2) * D^2) : ¬(realHasseSlice p d u h).Splits := by
  intro hs
  let q := realHasseSlice p d u h
  let a := (u^(m+d)).im
  have ha : a ≠ 0 := abs_pos.mp (hx.trans_le hXa)
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  let V := (q.coeff (m-1)/a)^2 - 2*q.coeff (m-2)/a
  have hV : 0 ≤ V := by
    obtain ⟨r,_,_,_,hsum,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have hpos : 0 ≤ (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
        2*q.coeff (q.natDegree-2)/q.leadingCoeff := hsum ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [deg,top,V] using hpos
  have hVT : a^2*V ≤ T := by
    calc a^2*V = q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp [V]; field_simp [ha]
         _  ≤  T := (realHasseSlice_moment p hp hm hd hc u hu h).le.trans hT
  have hprod := split_real_forward_product_bound q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
  rw [deg,top] at hprod
  change (m:ℝ)^m*(q.coeff 0/a)^2  ≤  V^m at hprod
  have hscaled := mul_le_mul_of_nonneg_left hprod (pow_nonneg (sq_nonneg a) m)
  have hexp : 2*m=2*m-2+2 := by omega
  have heq : (a^2)^m*((m:ℝ)^m*(q.coeff 0/a)^2) =
      (m:ℝ)^m * |a|^(2*m-2) * |q.coeff 0|^2 := by
    rw [←pow_mul,←pow_abs_two_mul (n:=m) a]
    conv_lhs => rw [hexp,pow_add]
    rw [sq_abs,sq_abs,div_pow]
    field_simp [ha]
  have hlow : (m:ℝ)^m*X^(2*m-2)*D^2  ≤  (m:ℝ)^m*|a|^(2*m-2)*|q.coeff 0|^2 := by gcongr
  rw [heq,←mul_pow] at hscaled
  exact (not_lt_of_ge (hlow.trans (hscaled.trans (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg a) hV) hVT m)))) test

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenSliceTail {K : Type*} [CommSemiring K] (m : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ i ∈ range m, if Even (i+1) then B (i+1)*H^(i+1) else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem even_average (m : ℕ) (a : ℕ → ℂ) (t : ℂ) :
    ((∑ j ∈ range (m+1), a j*t^j)+(∑ j ∈ range (m+1), a j*(-t)^j))/2-a 0 =
      ∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0 := by
  have split : (∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0) =
      ((∑ j ∈ range m, a (j+1)*t^(j+1))+(∑ j ∈ range m, a (j+1)*(-t)^(j+1)))/2 := by
    rw [←sum_add_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro j _
    by_cases h : Even (j+1)
    · rw [if_pos h,h.neg_pow]
      ring
    · rw [if_neg h,(Nat.not_even_iff_odd.mp h).neg_pow]
      ring
  rw [split,sum_range_succ',sum_range_succ' (f:=fun j => a j*(-t)^j)]
  simp only [pow_zero,mul_one]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem realHasseSlice_constant_sum (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h : ℝ) :
    (realHasseSlice p d u h).coeff 0 =
      (∑ j ∈ range (m+1), (rotatedHasseSlice p d u).coeff j*((h:ℂ)*I)^j).im := by
  simpa only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    realHasseSlice_coeff_sum p d u h 0 m (by omega)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_constant_im (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    ((rotatedHasseSlice p d u).coeff 0).im = (p.coeff d*u^d).im/(p.natDegree.choose d:ℝ) := by
  rw [rotatedHasseSlice_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_div,mul_assoc,
    ←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree < k) (hj : j < k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖ ≤ H) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < k → ‖P.coeff t‖ ≤ B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖  ≤ 
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree  <  b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d) (u : ℂ)
    (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im| / (p.natDegree.choose d:ℝ) -
      (∑ j ∈ range m, B (j+1)*H^(j+1))  ≤  |(realHasseSlice p d u h).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have hbound := hasse_eval_tail_bound G (m+1) 0 (by
    have e := natDegree_hasseDeriv_le (p.comp (C u*X)) d
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    apply lt_of_le_of_lt e
    have hrot : (p.comp (C u*X)).natDegree  ≤  p.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
    omega) (by omega) H t ht B (fun j hj hj' => hB j hj (by omega))
  simp only [hasseDeriv_zero,LinearMap.id_apply,Nat.add_one_sub_one,Nat.sub_zero,
    Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hbound
  have hn := (abs_im_le_norm _).trans hbound
  rw [Complex.sub_im] at hn
  have hs : (realHasseSlice p d u h).coeff 0=(G.eval t).im := by
    rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff_zero]
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [hs,←hgabs]
  have hab := abs_sub_abs_le_abs_sub (G.coeff 0).im (G.eval t).im
  rw [abs_sub_comm] at hab
  linarith only [hab,hn]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_opposite_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im|/(p.natDegree.choose d:ℝ)-evenSliceTail m B H  ≤ 
      max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  let A := ∑ j ∈ range (m+1), G.coeff j*t^j
  let B' := ∑ j ∈ range (m+1), G.coeff j*(-t)^j
  have ha : (realHasseSlice p d u h).coeff 0=A.im := realHasseSlice_constant_sum p d m hd u h
  have hb : (realHasseSlice p d u (-h)).coeff 0=B'.im := by
    simpa only [B',t,G,Complex.ofReal_neg,neg_mul] using realHasseSlice_constant_sum p d m hd u (-h)
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have bound : ‖(A+B')/2-G.coeff 0‖  ≤  evenSliceTail m B H := by
    rw [show (A+B')/2-G.coeff 0=_ from even_average m G.coeff t]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j hj
    by_cases he : Even (j+1)
    · simp only [if_pos he,norm_mul,norm_pow]
      apply mul_le_mul (hB _ (by omega) (by have := mem_range.mp hj; omega))
        (pow_le_pow_left₀ (norm_nonneg t) ht _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB _ (by omega) (by have := mem_range.mp hj; omega)))
    · simp [he]
  have hdiff := (abs_im_le_norm _).trans bound
  rw [Complex.sub_im,Complex.div_ofNat_im,Complex.add_im] at hdiff
  have hsum : |(A.im+B'.im)/2|  ≤  max |A.im| |B'.im| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    linarith only [abs_add_le A.im B'.im,le_max_left |A.im| |B'.im|,le_max_right |A.im| |B'.im|]
  have he := abs_sub_abs_le_abs_sub (G.coeff 0).im ((A.im+B'.im)/2)
  rw [abs_sub_comm] at he
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [ha,hb,←hgabs]
  linarith only [hdiff,hsum,he]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseHeightCoefficient {K : Type*} [CommSemiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j+1), ((l+j).choose j:K)*B (l+j)*H^l

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_abs_coeff_le (p : ℂ[X]) {d m j : ℕ} (hd : p.natDegree=m+d)
    (hj : 1 ≤ j) (hm : j ≤ m) (u : ℂ) {h H : ℝ} (hh : |h| ≤ H) (B : ℕ→ℝ)
    (hB : ∀ k, 0<k → k ≤ m → ‖(rotatedHasseSlice p d u).coeff k‖ ≤ B k) :
    |(realHasseSlice p d u h).coeff j|  ≤  hasseHeightCoefficient m j B H := by
  rw [realHasseSlice_coeff_sum p d u h j (m-j) (by omega)]
  refine (abs_im_le_norm _).trans ((norm_sum_le ..).trans (sum_le_sum ?_))
  intro l hl
  have hk : l+j ≤ m := by have := mem_range.mp hl; omega
  simp only [norm_mul,norm_natCast,norm_pow,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _ (by omega) hk) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (abs_nonneg h) hh l) (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB _ (by omega) hk)))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def signedHasseStripTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (H X A D W Z : K) : Prop :=
  let T := (m:K)*H^2*((m:K)-X^2)+A
  0<X ∧ ((m:K)*((m:K)-1)*H^2+A<0 ∨ (0<D ∧
    ((W^2/D+Z)^m<(m:K)^m*X^2*D^(m-2) ∨
     T^m<(m:K)^m*X^(2*m-2)*D^2 ∨
     (T/X^2)*(W^2+D*Z)<(m:K)^2*D^2)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signedHasseStripTest_cast (m : ℕ) (H X A D W Z : ℚ)
    (ht : signedHasseStripTest m H X A D W Z) :
    signedHasseStripTest m (H:ℝ) X A D W Z := by
  unfold signedHasseStripTest at ht ⊢
  dsimp only at ht ⊢
  exact_mod_cast ht


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_strip_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    {h H X A D W Z : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤  A)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hW : |(realHasseSlice p d u h).coeff 1| ≤ W)
    (hZ : 2*|(realHasseSlice p d u h).coeff 2| ≤ Z)
    (test : signedHasseStripTest m H X A D W Z) : ¬(realHasseSlice p d u h).Splits := by
  let a := (u^(m+d)).im
  let b := ((rotatedHasseSlice p d u).coeff (m-2)).im
  let q := realHasseSlice p d u h
  let T := (m:ℝ)*H^2*((m:ℝ)-X^2)+A
  obtain ⟨hx,criteria⟩ := test
  change (m:ℝ)*((m:ℝ)-1)*H^2+A<0 ∨ 0<D ∧
    ((W^2/D+Z)^m<(m:ℝ)^m*X^2*D^(m-2) ∨ T^m<(m:ℝ)^m*X^(2*m-2)*D^2 ∨
     T/X^2*(W^2+D*Z)<(m:ℝ)^2*D^2) at criteria
  have hapos : 0 < |a| := hx.trans_le hX
  have ha := abs_pos.mp hapos
  have hh₂ : h^2 ≤ H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hA' : -(2*a*b) ≤ A := hA
  rcases criteria with center|⟨hD,tests⟩
  · intro hs
    have v := signed_centered_moment_nonneg_of_hasse_splits p hp hm hd hc u hu h ha hs
    change 0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*a*b at v
    have hh' := mul_le_mul_of_nonneg_left hh₂ (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm₁))
    linarith only [v,hA',hh',center]
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  have xa : X^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have aunit : |a| ≤ 1 := (abs_im_le_norm _).trans (by rw [norm_pow,hu,one_pow])
  have a₂ : a^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg a) aunit 2
  have prod := mul_le_mul (mul_le_mul_of_nonneg_left hh₂ (Nat.cast_nonneg m))
    (sub_le_sub_left xa (m:ℝ)) (sub_nonneg.mpr (a₂.trans hm₁))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg H))
  have hT : (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*b  ≤  T := by
    dsimp only [T]; linarith only [prod,hA']
  rcases tests with hr|hf|hM
  · apply not_splits_of_reciprocal_product_test q (by omega) hx.le (top ▸ hX) hD hDq hW hZ
    simpa only [deg] using hr
  · exact nonsplit_hasse_of_signed_product p hp hm hd hc u hu h X D T hx hX hD hDq hT hf
  · intro hs
    let V := (q.coeff (m-1)/a)^2-2*q.coeff (m-2)/a
    obtain ⟨r,_,_,_,hv,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have vnonneg : 0 ≤ V := by
      have hn : 0  ≤  (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
          2*q.coeff (q.natDegree-2)/q.leadingCoeff := hv ▸ sum_nonneg (fun _ _ => sq_nonneg _)
      simpa only [deg,top,V] using hn
    have raw := realHasseSlice_moment p hp hm hd hc u hu h
    have vT : a^2*V ≤ T := by
      calc a^2*V=q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp only [V]; field_simp [ha]
           _  ≤  T := raw.le.trans hT
    have vbound : V ≤ T/X^2 := (le_div_iff₀ (sq_pos_of_pos hx)).mpr
      ((mul_le_mul_of_nonneg_left xa vnonneg).trans ((mul_comm V (a^2)).le.trans vT))
    apply not_splits_of_reciprocal_moment_test q (by omega) D W Z (T/X^2) hD hDq hW hZ
      (vnonneg.trans vbound) _ _ hs
    · simpa only [deg,top] using vbound
    · simpa only [deg] using hM


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_coefficient_envelope {x X X₁ b b₀ b₁ j j₀ B : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hx : X ≤ x) (hx₁ : x ≤ X₁)
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) (hj : j₀ ≤ j) :
    -(2*B*b*x*j)  ≤  if 0 ≤ j₀ then -(2*B*b₀*X*j₀) else -(2*B*b₁*X₁*j₀) := by
  have hb' : 0 ≤ b := hb₀.trans hb
  have hx' : 0 ≤ x := hX.trans hx
  have base := mul_le_mul_of_nonneg_left hj (mul_nonneg (mul_nonneg (by positivity) hb') hx')
  split_ifs with hz
  · have v : 2*B*b₀*X*j₀  ≤  2*B*b*x*j₀ := by gcongr
    linarith only [base,v]
  · have v := mul_le_mul_of_nonpos_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by positivity : 0 ≤ 2*B)) hx₁ hx'
        (mul_nonneg (by positivity) (hb'.trans hb₁))) (le_of_not_ge hz)
    linarith only [base,v]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseRatio (K : Type*) [DivisionSemiring K] (n d k : ℕ) : K :=
  (k.choose d:K)/(n.choose d:K)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseCoeffBound {K : Type*} [DivisionSemiring K] (n d : ℕ) (cap : ℕ→K) (j : ℕ) : K :=
  hasseRatio K n d (j+d) * cap (j+d)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_im (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    ((rotatedHasseSlice p d u).coeff j).im =
      hasseRatio ℝ p.natDegree d (j+d)*(p.coeff (j+d)*u^(j+d)).im := by
  rw [rotatedHasseSlice_coeff,mul_assoc]
  have scalar : ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) =
      (hasseRatio ℝ p.natDegree d (j+d):ℂ) := by simp [hasseRatio]
  rw [scalar,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_norm (p : ℂ[X]) (d : ℕ) (u : ℂ) (hu : ‖u‖=1) (j : ℕ) :
    ‖(rotatedHasseSlice p d u).coeff j‖ =
      hasseRatio ℝ p.natDegree d (j+d)*‖p.coeff (j+d)‖ := by
  simp [rotatedHasseSlice_coeff,hasseRatio,norm_mul,norm_div,norm_pow,hu]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseStripConstant {K : Type*} [Field K] (m n d : ℕ) (B : ℕ→K) (H S : K) (pair : Bool) : K :=
  S/(n.choose d:K) - if pair then evenSliceTail m B H else ∑ j ∈ range m, B (j+1)*H^(j+1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseGridTest {K : Type*} [Field K] [LinearOrder K] (m d : ℕ) (cap : ℕ→K)
    (H X S A : K) (pair : Bool) : Prop :=
  let B := hasseCoeffBound (m+d) d cap
  signedHasseStripTest m H X A (hasseStripConstant m (m+d) d B H S pair)
    (hasseHeightCoefficient m 1 B H) (2*hasseHeightCoefficient m 2 B H)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasseGridTest_cast (m d : ℕ) (cap : ℕ→ℚ) (H X S A : ℚ) (pair : Bool)
    (ht : hasseGridTest m d cap H X S A pair) :
    hasseGridTest m d (fun j => (cap j:ℝ)) (H:ℝ) X S A pair := by
  let B := hasseCoeffBound (m+d) d cap
  have hB : hasseCoeffBound (m+d) d (fun j => (cap j:ℝ)) = fun j => (B j:ℝ) := by
    funext j
    simp [B,hasseCoeffBound,hasseRatio]
  have hcoef (j : ℕ) : hasseHeightCoefficient m j (fun k => (B k:ℝ)) (H:ℝ) =
      (hasseHeightCoefficient m j B H:ℚ) := by
    simp [hasseHeightCoefficient,Rat.cast_sum]
  have hconst : hasseStripConstant m (m+d) d (fun k => (B k:ℝ)) H S pair =
      (hasseStripConstant m (m+d) d B H S pair:ℚ) := by
    cases pair <;> simp [hasseStripConstant,evenSliceTail,Rat.cast_sum,apply_ite]
  unfold hasseGridTest
  dsimp only
  rw [hB,hcoef,hcoef,hconst]
  have ht' := signedHasseStripTest_cast m _ _ _ _ _ _ ht
  push_cast only [Rat.cast_mul,Rat.cast_ofNat] at ht'
  exact ht'

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_grid_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (cap : ℕ→ℝ)
    (hcap : ∀ j, d<j → j ≤ m+d → ‖p.coeff j‖ ≤ cap j)
    {h H X S A : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|) (hS : S ≤ |(p.coeff d*u^d).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im) ≤ A)
    (pair : Bool) (test : hasseGridTest m d cap H X S A pair) :
    if pair then (¬(realHasseSlice p d u h).Splits ∨ ¬(realHasseSlice p d u (-h)).Splits)
    else ¬(realHasseSlice p d u h).Splits := by
  let B := hasseCoeffBound (m+d) d cap
  have bounds (j : ℕ) (hj : 0<j) (hjm : j ≤ m) : ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j := by
    rw [rotatedHasseSlice_coeff_norm p d u hu j,hd]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by unfold hasseRatio; positivity)
  let D := hasseStripConstant m (m+d) d B H S pair
  have bad (t : ℝ) (ht : |t| ≤ H) (hD : D ≤ |(realHasseSlice p d u t).coeff 0|) :
      ¬(realHasseSlice p d u t).Splits :=
    nonsplit_hasse_of_strip_test p hp hm hd hc u hu ht hX hA hD
      (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 1) (by omega) u ht B bounds)
      (mul_le_mul_of_nonneg_left (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 2) hm u ht B bounds)
        (by norm_num : (0:ℝ) ≤ 2)) test
  have hdiv := div_le_div_of_nonneg_right hS (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ _)
  cases pair with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply bad h hh
    have e := hasse_constant_lower p d m hd u h H hh B bounds
    exact (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
  | true =>
    simp only [if_true]
    have e := hasse_opposite_constant_lower p d m hd u h H hh B bounds
    have choice : D  ≤  max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| :=
      (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
    rcases le_max_iff.mp choice with yes|yes
    · left; exact bad h hh yes
    · right; exact bad (-h) (by simpa only [abs_neg] using hh) yes

end EHP

open Finset

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired


namespace EHP
open Polynomial Complex
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem coefficient_phase_projection (z : ℂ) (k : ℕ) (θ φ : ℝ)
    (hz : z=(‖z‖:ℂ)*exp ((φ:ℂ)*I)) :
    (z*exp ((θ:ℂ)*I)^k).im=‖z‖*Real.sin ((k:ℝ)*θ+φ) := by
  rw [source_rotation_pow]
  conv_lhs => rw [hz,mul_assoc,←Complex.exp_add,←add_mul,
    ←Complex.ofReal_add,add_comm φ]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im]


end EHP

namespace EHP.Certificates
namespace FineStrip

/- Index of the sine sample nearest the midpoint. Soundness only uses
the distances to that sample at the two ends of the angular interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def center (N l w : ℕ) := ((2*l+w)*512+N)/(2*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gap (a b : ℕ) := (a-b)+(b-a)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def reach (N l w k : ℕ) := max (gap (512*l) (N*k)) (gap (512*(l+w)) (N*k))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def padding (N e : ℕ) := 3 + 2816*e/(7*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sinBox (N l w : ℕ) : IntSpan :=
  let k := center N l w
  let p : ℤ := padding N (reach N l w k)
  let v := QuinticSineGrid.sample QuinticPaired.quarter k
  ⟨max (-65536) (v-p), min 65536 (v+p)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_gap (a b : ℕ) : |(a:ℝ)-(b:ℝ)|=(gap a b:ℝ) := by
  rcases le_total b a with h|h
  · simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ a by exact_mod_cast h))]
  · rw [abs_sub_comm]
    simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem endpoint_distance (N j k : ℕ) (hN : 0 < N) :
    |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| =
      (gap (512*j) (N*k):ℝ)*(Real.pi/(512*(N:ℝ))) := by
  rw [←cast_gap,←abs_of_nonneg (by positivity : 0 ≤ Real.pi/(512*(N:ℝ))),←abs_mul]
  congr 1
  unfold QuinticSineGrid.angle
  push_cast
  field_simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem pad_ge (N e : ℕ) (hN : 0 < N) :
    2+65536*((e:ℝ)*(Real.pi/(512*(N:ℝ))))  ≤  (padding N e:ℝ) := by
  have hd : 0 < 7*N := by omega
  have hmod := Nat.mod_lt (2816*e) hd
  have heq := Nat.mod_add_div (2816*e) (7*N)
  have hint : 2816*e ≤ (7*N)*(2816*e/(7*N)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hrat : (2816:ℝ)*e  ≤  (7*(N:ℝ))*((2816*e/(7*N):ℕ)+1) := by exact_mod_cast hint
  have hπ : Real.pi  ≤  22/7 := by linarith only [Real.pi_lt_d4]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg e : 0 ≤ (e:ℝ))
  simp only [padding,Nat.cast_add,Nat.cast_ofNat]
  field_simp [hN'.ne']
  nlinarith only [hrat,hh]

/- A rational enclosure for sine on the entire closed cell in units of π/N. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sinBox_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sinBox N l w).Contains (65536*Real.sin t) := by
  let k := center N l w
  let e := reach N l w k
  let d := (e:ℝ)*(Real.pi/(512*(N:ℝ)))
  have dist (j : ℕ) (le : gap (512*j) (N*k) ≤ e) :
      |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| ≤ d := by
    rw [endpoint_distance N j k hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have L := (abs_le.mp (dist l (le_max_left ..))).1
  have U := (abs_le.mp (dist (l+w) (le_max_right ..))).2
  have hd : |t-QuinticSineGrid.angle k| ≤ d := abs_le.mpr ⟨by linarith only [hl,L],by linarith only [hu,U]⟩
  have hsin := (Real.abs_sin_sub_sin_le t (QuinticSineGrid.angle k)).trans hd
  have old := QuinticSineGrid.sample_correct _ QuinticPaired.quarter_valid k
  have near := abs_le.mp hsin
  have sample := abs_le.mp old
  have pad : 2+65536*d ≤ (padding N e:ℝ) := pad_ge N e hN
  have lower := Real.neg_one_le_sin t
  have upper := Real.sin_le_one t
  change ((max (-65536) (QuinticSineGrid.sample QuinticPaired.quarter k-(padding N e:ℤ)):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min 65536 (QuinticSineGrid.sample QuinticPaired.quarter k+(padding N e:ℤ)):ℤ):ℝ)
  push_cast
  constructor
  · apply max_le <;> linarith only [near.1,sample.1,pad,lower]
  · apply le_min <;> linarith only [near.2,sample.2,pad,upper]

end FineStrip
end EHP.Certificates


namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def magBin (Q : ℕ) (s : IntSpan) : ℕ := s.absLo.toNat*Q/65536
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def productBin (Q : ℕ) (s t : IntSpan) : ℤ := ((s.mul t).lo*(Q:ℤ))/4294967296

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem magBin_le (Q : ℕ) (hQ : 0 < Q) (s : IntSpan) (x : ℝ)
    (hx : s.Contains (65536*x)) :
    (magBin Q s:ℝ)/Q  ≤  |x| := by
  have hn : 0 ≤ s.absLo := le_max_left ..
  have habs : (s.absLo:ℝ)  ≤  |65536*x| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 65536)] at habs
  have hin : magBin Q s * 65536  ≤  s.absLo.toNat*Q := Nat.div_mul_le_self _ _
  have hr : (magBin Q s:ℝ)*65536  ≤  ((s.absLo.toNat:ℕ):ℝ)*Q := by exact_mod_cast hin
  rw [show ((s.absLo.toNat:ℕ):ℝ)=(s.absLo:ℝ) by exact_mod_cast Int.toNat_of_nonneg hn] at hr
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem productBin_le (Q : ℕ) (hQ : 0 < Q) (s t : IntSpan) (x y : ℝ)
    (hx : s.Contains (65536*x)) (hy : t.Contains (65536*y)) :
    (productBin Q s t:ℝ)/Q  ≤  x*y := by
  have hm := (IntSpan.mul_mem hx hy).1
  have hi : productBin Q s t*4294967296  ≤  (s.mul t).lo*(Q:ℤ) := by
    unfold productBin
    omega
  have hr : (productBin Q s t:ℝ)*4294967296  ≤  ((s.mul t).lo:ℝ)*(Q:ℝ) := by exact_mod_cast hi
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

structure Grid where
  count : ℕ
  xDen : ℕ
  yDen : ℕ
  prodDen : ℕ
  heightDen : ℕ

/- Endpoints of both closed phase intervals in units of π/count. -/
structure Phase where
  topStart : ℕ
  topWidth : ℕ
  lowStart : ℕ
  lowWidth : ℕ

structure Bin where
  x : ℕ
  y : ℕ
  prod : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.bin (g : Grid) (n d : ℕ) (b : Phase) (i : ℕ) : Bin :=
  let X := sinBox g.count (n*i) n
  let Y := sinBox g.count (d*i+b.lowStart) (d+b.lowWidth)
  let T := sinBox g.count ((n-2)*i+b.topStart) (n-2+b.topWidth)
  ⟨magBin g.xDen X,magBin g.yDen Y,productBin g.prodDen X T⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def correction {K : Type*} [Field K] [LinearOrder K] (b lo hi A : K) : K :=
  -(2*b*((if 0 ≤ A then lo else hi)*A))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem correction_bound (b lo v hi A actual : ℝ) (hb : 0 ≤ b) (hlo : 0 ≤ lo)
    (hlo' : lo ≤ v) (hv : v ≤ hi) (ha : A ≤ actual) :
    -(2*b*(v*actual)) ≤ correction b lo hi A := by
  have pos := hlo.trans hlo'
  have hvA := mul_le_mul_of_nonneg_left ha pos
  unfold correction
  split_ifs with hA
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hlo' hA).trans hvA) (by positivity))
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonpos_right hv (le_of_not_ge hA)).trans hvA) (by positivity))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.test (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Prop :=
  let B := hasseRatio ℚ (m+d) d (m+d-2)
  hasseGridTest m d caps ((h:ℚ)/g.heightDen) ((s.x:ℚ)/g.xDen)
    (lower*((s.y:ℚ)/g.yDen)) (correction B top (caps (m+d-2)) ((s.prod:ℚ)/g.prodDen)) pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Decidable (g.test m d caps lower top s h pair) := by
  unfold Grid.test hasseGridTest signedHasseStripTest
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.valid (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Prop :=
  h.1 ≤ h.2 ∧ (0 < h.1 → g.test m d caps lower top s h.1 false) ∧
    (0 < h.2 → g.test m d caps lower top s h.2 true)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Decidable (g.valid m d caps lower top s h) := by
  unfold Grid.valid
  infer_instance

end EHP.Certificates.FineStrip


noncomputable section
open Polynomial Complex Set Finset
open EHP.Certificates EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Phase.Contains (b : Phase) (step φ γ : ℝ) : Prop :=
  φ∈Icc ((b.topStart:ℝ)*step) ((b.topStart+b.topWidth:ℕ)*step) ∧
  γ∈Icc ((b.lowStart:ℝ)*step) ((b.lowStart+b.lowWidth:ℕ)*step)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.mass (g : Grid) (n d : ℕ) (height : Bin → ℕ×ℕ) (b : Phase) : ℕ :=
  ∑ i ∈ range g.count, let h := height (g.bin n d b i); h.1+h.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem phase_bounds (k i l w : ℕ) (a θ φ : ℝ)
    (hθ : θ∈Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hφ : φ∈Icc ((l:ℝ)*a) ((l+w:ℕ)*a)) :
    (k:ℝ)*θ+φ∈Icc ((k*i+l:ℕ)*a) ((k*i+l+(k+w):ℕ)*a) := by
  have hl := add_le_add (mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg k)) hφ.1
  have hr := add_le_add (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg k)) hφ.2
  constructor
  · convert hl using 1 <;> push_cast <;> ring
  · convert hr using 1 <;> push_cast <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Grid.slice_of_test (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (p : ℂ[X]) (hp : p.Monic) (m d : ℕ)
    (hm : 3 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (caps : ℕ→ℚ)
    (v top : ℚ) (htop₀ : 0 ≤ top)
    (hcap : ∀j,d < j → j ≤ m+d → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff d‖) (htop : (top:ℝ) ≤ ‖p.coeff (m+d-2)‖)
    (φ γ θ : ℝ) (phase : p.coeff (m+d-2)=(‖p.coeff (m+d-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff d*exp ((t:ℂ)*I)).im|=‖p.coeff d‖*|Real.sin (t+γ)|)
    (b : Phase) (phasebox : b.Contains (Real.pi/g.count) φ γ) (i : ℕ)
    (hθ : θ∈Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)))
    (t : ℕ) (pa : Bool) (test : g.test m d caps v top (g.bin (m+d) d b i) t pa)
    (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :
    if pa then (¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits ∨
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) (-h)).Splits)
    else ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits := by
  let n := m+d
  let u := exp ((θ:ℂ)*I)
  let s := g.bin n d b i
  let B := hasseRatio ℚ n d (n-2)
  let magX : ℚ := s.x/g.xDen
  let Y : ℚ := s.y/g.yDen
  let A : ℚ := s.prod/g.prodDen
  have bnd (k start width : ℕ) (β : ℝ)
      (hm' : β∈Icc ((start:ℝ)*(Real.pi/g.count)) ((start+width:ℕ)*(Real.pi/g.count))) :=
    phase_bounds k i start width _ θ β hθ hm'
  have θ₀ := bnd n 0 0 0 (by simp)
  simp only [add_zero] at θ₀
  have tX := sinBox_mem g.count (n*i) n gN _ θ₀.1 θ₀.2
  have tl := bnd d _ _ γ phasebox.2
  have tY := sinBox_mem g.count _ _ gN _ tl.1 tl.2
  have tt := bnd (n-2) _ _ φ phasebox.1
  have tT := sinBox_mem g.count _ _ gN _ tt.1 tt.2
  have castX : (magX:ℝ)=(s.x:ℝ)/g.xDen := by simp [magX]
  have castY : (Y:ℝ)=(s.y:ℝ)/g.yDen := by simp [Y]
  have castA : (A:ℝ)=(s.prod:ℝ)/g.prodDen := by simp [A]
  have lead : (u^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [show u^n=_ from source_rotation_pow θ n,exp_ofReal_mul_I_im]
  have hx : (magX:ℝ) ≤ |(u^n).im| := by rw [lead,castX]; exact magBin_le _ gx _ _ tX
  have hy : (Y:ℝ) ≤ |Real.sin ((d:ℝ)*θ+γ)| := by rw [castY]; exact magBin_le _ gy _ _ tY
  have hY : 0 ≤ (Y:ℝ) := by rw [castY]; positivity
  have hS : ((v*Y:ℚ):ℝ) ≤ |(p.coeff d*u^d).im| := by
    rw [show u^d=_ from source_rotation_pow θ d,low,Rat.cast_mul]
    exact mul_le_mul hlin hy hY (norm_nonneg _)
  have prod : (A:ℝ) ≤ Real.sin ((n:ℝ)*θ)*Real.sin ((n-2:ℕ)*θ+φ) := by
    rw [castA]; exact productBin_le _ ga _ _ _ _ tX tT
  have hB : (B:ℝ)=hasseRatio ℝ n d (n-2) := by simp [B,hasseRatio]
  have subcoeff : ((rotatedHasseSlice p d u).coeff (m-2)).im=
      (B:ℝ)*(‖p.coeff (n-2)‖*Real.sin ((n-2:ℕ)*θ+φ)) := by
    rw [rotatedHasseSlice_coeff_im,show m-2+d=n-2 by dsimp only [n]; omega,hd,hB,
      show (p.coeff (n-2)*u^(n-2)).im = _ from coefficient_phase_projection _ (n-2) θ φ phase]
  have hcorr : -(2*(u^n).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤ 
      ((correction B top (caps (n-2)) A:ℚ):ℝ) := by
    have cast : ((correction B top (caps (n-2)) A:ℚ):ℝ)=
        correction (B:ℝ) (top:ℝ) (caps (n-2):ℝ) (A:ℝ) := by
      unfold correction
      split_ifs <;> push_cast at * <;> first | rfl | norm_cast at *
    rw [cast,lead,subcoeff]
    convert correction_bound (B:ℝ) (top:ℝ) ‖p.coeff (n-2)‖ _ (A:ℝ) _
      (by rw [hB]; unfold hasseRatio; positivity) (by exact_mod_cast htop₀) htop
      (hcap _ (by dsimp [n]; omega) (by dsimp [n]; omega)) prod using 1 <;> ring
  have ok := hasseGridTest_cast m d caps ((t:ℚ)/g.heightDen) magX (v*Y)
    (correction B top (caps (n-2)) A) pa test
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ok
  exact nonsplit_hasse_of_grid_test p hp (by omega) hd hc u (norm_exp_ofReal_mul_I _) _ hcap hh hx hS hcorr pa ok

end EHP.Certificates.FineStrip


namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section

def localCheck (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  g.valid m 1 caps v top (g.bin (m+1) 1 b i) (heights i)

instance (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Decidable (localCheck g m caps v top b heights i) := by
  unfold localCheck
  infer_instance

theorem localWitness (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (gh : 0 < g.heightDen)
    (m : ℕ) (hm : 3 ≤ m) (caps : ℕ → ℚ) (v top : ℚ) (htop : 0 ≤ top)
    (b : Phase) (heights : ℕ → ℕ × ℕ) (units : ℕ)
    (checked : ∀ i < g.count, localCheck g m caps v top b heights i)
    (mass : units ≤ ∑ i ∈ range g.count, ((heights i).1+(heights i).2))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+1) (hc : IsCentered p)
    (hcap : ∀ j, 1 < j → j ≤ m+1 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff 1‖) (hsmall : (top:ℝ) ≤ ‖p.coeff (m+1-2)‖)
    (φ γ : ℝ) (phase : p.coeff (m+1-2)=(‖p.coeff (m+1-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff 1*exp ((t:ℂ)*I)).im|=‖p.coeff 1‖*|Real.sin (t+γ)|)
    (hb : b.Contains (Real.pi/g.count) φ γ) :
    ∃ A C : ℕ → ℝ,
      (∀ i < g.count, 0 ≤ A i ∧ A i ≤ C i) ∧
      (let bad := fun θ h : ℝ => ¬(realHasseSlice p 1 (exp ((θ:ℂ)*I)) h).Splits
       ∀ i < g.count, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)),
         (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
         (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
      (Real.pi/g.count)*((units:ℝ)/g.heightDen) ≤
        (Real.pi/g.count)*∑ i ∈ range g.count,(A i+C i) := by
  let A (i : ℕ) := ((heights i).1:ℝ)/g.heightDen
  let C (i : ℕ) := ((heights i).2:ℝ)/g.heightDen
  have pos (i : ℕ) (hi : i < g.count) : 0 ≤ A i ∧ A i ≤ C i := by
    have h : (heights i).1 ≤ (heights i).2 := (checked i hi).1
    exact ⟨by dsimp [A]; positivity,div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  refine ⟨A,C,pos,?_,?_⟩
  · dsimp only
    intro i hi θ hθ
    have useTest (t : ℕ) (pair : Bool)
        (ht : g.test m 1 caps v top (g.bin (m+1) 1 b i) t pair)
        (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :=
      g.slice_of_test gN gx gy ga p hp m 1 hm hd hc caps v top htop hcap hlin hsmall
        φ γ θ phase low b hb i hθ t pair ht h hh
    constructor
    · intro h hh
      have ht : 0 < (heights i).1 := by
        by_contra! hz
        have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hh.1)
      have y : |h| ≤ A i := by rw [abs_of_pos hh.1]; exact hh.2
      exact ⟨useTest _ false ((checked i hi).2.1 ht) h y,
        useTest _ false ((checked i hi).2.1 ht) (-h) (by simpa only [abs_neg] using y)⟩
    · intro h hh
      have hpos : 0 < h := (pos i hi).1.trans_lt hh.1
      have ht : 0 < (heights i).2 := by
        by_contra! hz
        have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hpos)
      have y : |h| ≤ C i := by rw [abs_of_pos hpos]; exact hh.2
      exact useTest _ true ((checked i hi).2.2 ht) h y
  · have sum : (units:ℝ) ≤ ∑ i ∈ range g.count,(((heights i).1:ℝ)+(heights i).2) := by exact_mod_cast mass
    have h := div_le_div_of_nonneg_right sum (Nat.cast_nonneg g.heightDen : (0:ℝ) ≤ g.heightDen)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [A,C,←add_div,sum_div] using h
end
end EHP.Certificates.FineStrip


namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1800,0x401800,0xe000e401801,0x190018401802,0x2e002d411803,0x350034411804,0x440043421805,0x4b0049421806,0x580056431907,0x5f005c431908,0x6b0067441909,0x72006d44190a,0x7c007745190b,0x83007d45190c,0x86008146190c,0x8d008746190d,0x97008f47190e,0x9e009547190f,0xa1009848190f,0xa8009d481910,0xb100a5491911,0xb800ab491912,0xbb00af4a1a12,0xc200b44a1a13,0xcb00bb4b1a14,0xd400c34c1a15,0xdb00c84c1a16,0xdd00ca4d1a16,0xe400ce4d1a17,0xe600d04e1a17,0xed00d54e1a18,0xef00d74f1a18,0xf600db4f1a19,0xfe00e1501a1a,0x10700e7511a1b,0x10900ea511b1b,0x11100ef521b1c,0x11800f4521b1d,0x11a00f5531b1d,0x12100f9531b1e,0x12300fa541b1e,0x12a00fe541b1f,0x12c0101541c1f,0x12a0100531c1f,0x12300fc531c1e,0x12100fa521c1e,0x11a00f6521c1d,0x11800f5511c1d,0x11100f1511c1c,0x10f00ef501c1c,0x10700e94f1c1b,0x10800eb4f1d1b,0x10100e64f1d1a,0xff00e54e1d1a,0xf800e04e1d19,0xf600de4d1d19,0xef00d94d1d18,0xed00d74c1d18,0xe600d24c1d17,0xe400d04b1d17,0xdc00cb4b1d16,0xd300c34a1d15,0xca00bc491d14,0xc300b6491d13]
  | 1 => #[0xc000b4481d13,0xb900ae481d12,0xb700ab471d12,0xaf00a5471d11,0xa6009d461d10,0x9e0096461d0f,0x9c0094451d0f,0x94008d451d0e,0x8d0087451d0d,0x8a0084441d0d,0x82007d441d0c,0x770073431d0b,0x70006d431e0a,0x690066431e09,0x5d005a421e08,0x550053421e07,0x470046411e06,0x3f003e411e05,0x370036411e04,0x2e002d401e04,0x240024401e03,0x1a0019401e02,0xe000e401e01,0x401e00,0x3f1e00,0x3f1e01,0x3f1e02,0x3e1e03,0x200013e1e04,0x1700163e1e05,0x2800273e1e06,0x3600343e1e07,0x41003f3e1e08,0x4c00493e1e09,0x5600523e1e0a,0x60005c3e1e0b,0x6900643e1e0c,0x72006c3e1e0d,0x7b00753e1e0e,0x84007c3e1e0f,0x9100893f1e10,0x9900903f1e11,0xa200973f1e12,0xa6009b401e12,0xae00a2401e13,0xb600a9401e14,0xc000b2411e15,0xc800b8411e16,0xd200c0421e17,0xdc00c8431e18,0xe500d0431f19,0xe700d2441f19,0xef00d8441f1a,0xf100da451f1a,0xf900df451f1b,0xfb00e1461f1b,0x10200e7461f1c,0x10400e8471f1c,0x10c00ee471f1d,0x10e00ef481f1d,0x10f00f1491f1d,0x11700f6491f1e,0x11900f74a1f1e,0x12200fd4b1f1f]
  | 2 => #[0x12400ff4c1f1f,0x12501004d1f1f,0x12701014e1f1f,0x12901034f1f1f,0x12100fe4f1f1e,0x12300ff501f1e,0x11b00fb501f1d,0x11400f6501f1c,0x10c00f1501f1b,0x10b00ef501e1b,0x10400ea501e1a,0x10200e84f1e1a,0xfb00e34f1e19,0xf400de4f1e18,0xed00d94f1e17,0xeb00d74e1e17,0xe300d24e1e16,0xdc00cd4e1e15,0xda00cb4d1e15,0xd300c54d1e14,0xca00be4c1e13,0xc300b84c1e12,0xba00b04b1e11,0xb100a84a1e10,0xaa00a24a1e0f,0xa00099491e0e,0x990093491e0d,0x90008b481e0c,0x860081471e0b,0x7b0078461e0a,0x750072461e09,0x71006e451e09,0x6a0067451e08,0x630061451e07,0x5f005d441e07,0x580056441e06,0x4b004a431e05,0x3e003d421e04,0x370037421e03,0x2f002e411e03,0x270027411e02,0x200020411e01,0x3e1e00,0x3e1e01,0x3d1e02,0x3c1e03,0x200013c1e04,0xd000a3b1e05,0x1600113a1e06,0x11000c3a1d06,0x180012391d07,0x1f0017391d08,0x25001b381d09,0x2a001f371d0a,0x2e0022371d0b,0x330026361d0c,0x36002a361d0d,0x3a0031351d0e,0x470041351d0f,0x4e0046341d10,0x5c0053341d11,0x69005f341d12,0x620059331d12,0x6e0064331d13]
  | 3 => #[0x7a006f331d14,0x850079331d15,0x900082331d16,0x9b008b331d17,0xa50093331d18,0xad009a331c19,0xb700a1331c1a,0xc000a9331c1b,0xca00b0331c1c,0xcd00b4341c1c,0xd600bb341c1d,0xda00be351c1d,0xe300c4351c1e,0xe600c7361c1e,0xe900ca371c1e,0xf200d0371c1f,0xf500d3381c1f,0xf300d0381b1f,0xf600d2391b1f,0xf800d53a1b1f,0xfb00d73b1b1f,0xfe00da3c1b1f,0x10100dc3d1b1f,0xfb00d93e1b1e,0xfe00dc3f1b1e,0xf600d63f1b1d,0xf900d9401b1d,0xf700d6401a1d,0xf900d8411a1d,0xf100d3411a1c,0xf300d4421a1c,0xec00cf421a1b,0xe600cc431a1a,0xde00c6431a19,0xe000c8441a19,0xd900c3441a18,0xd100bd441a17,0xcc00ba451a16,0xc400b2451915,0xbc00ad451914,0xb500a7451913,0xae00a1451912,0xa7009b451911,0x9f0096451910,0x98009045190f,0x91008a45190e,0x8a008345190d,0x79007444190b,0x78007344180b,0x71006d44180a,0x6a0066441809,0x5f005c431808,0x580055431807,0x51004f431806,0x3d003c421804,0x260026411802,0x200020411801,0x401700,0x3f1700,0x3e1700,0x3e1701,0x3d1702,0x3c1703,0x3c1704]
  | 4 => #[0x3b1704,0x3b1705,0x3a1706,0x391707,0x391708,0x381708,0x381609,0x37160a,0x36160b,0x1000036160c,0x1000035160c,0x5000335160d,0x5000334160d,0xa000634160e,0x2d002634160f,0x1b001433160f,0x34002c331610,0x26001e321610,0x3c0032321611,0x430038311612,0x500044311513,0x47003b301513,0x560049301514,0x4e00412f1514,0x5d004e2f1515,0x6300532e1516,0x70005f2e1517,0x6a00592d1517,0x7700632d1518,0x71005e2c1518,0x7d00682c1519,0x7a00652c1419,0x8000692b141a,0x87006e2a141b,0x9200772a141c,0x8d007229141c,0x99007b29141d,0x9c007b28131e,0xa6008328131f,0xa3007f28121f,0xa7008229121f,0xab00862a121f,0xa500832b121e,0xa2007e2b111e,0xa600822c111e,0xa1007f2d111d,0xa500822e111d,0x9b007c2e111c,0xa0007f2f111c,0x9a007c30111b,0x97007830101b,0x92007531101a,0x97007a32101a,0x8d0073321019,0x920077331019,0x890070331018,0x8e0074341018,0x890072351017,0x7d0067350f16,0x82006c360f16,0x790065360f15,0x7f006a370f15,0x750063370f14,0x7b0068380f14]
  | 5 => #[0x720061380f13,0x6e005f390f12,0x6b005d3a0f11,0x6200563a0f10,0x6000533a0e10,0x5e00523b0e0f,0x54004a3b0e0e,0x5200493c0e0d,0x4900413c0e0c,0x5100493d0e0c,0x4800413d0e0b,0x3e00383d0e0a,0x3e00393e0e09,0x33002f3e0d08,0x2700243e0d07,0x2b00293f0d06,0x20001f3f0d05,0x1200113f0d04,0x3f0d03,0x3f0d02,0x3f0c02,0x3f0c01,0x3f0c00,0x3f0c03,0x3e0c03,0x3e0c04,0x3e0b05,0x1400123e0b06,0x3d0b06,0x400023d0b07,0x3c0b08,0x1b00163c0b09,0x2b00253c0b0a,0x1800133b0b0a,0x2b00243b0b0b,0x2700203b0a0b,0x27001f3a0a0c,0x35002b3a0a0d,0x27001e390a0d,0x36002b390a0e,0x430035390a0f,0x38002b380a0f,0x450036380a10,0x3a002c370a10,0x470037370a11,0x4a0038360a12,0x450032360912,0x480034350913,0x53003c350914,0x4b0035340914,0x56003d340915,0x4e0036330915,0x5a003f330916,0x520038320916,0x5d0040320917,0x56003a310917,0x4f0032310817,0x530034300818,0x5700362f0819,0x5b00382e081a,0x5f003a2d081b,0x5800342c081b,0x64003b2c081c,0x5b00322c071c]
  | 6 => #[0x53002c2b071c,0x5f00342b071d,0x58002e2a071d,0x50002829071d,0x5d003029071e,0x55002b28071e,0x48001f28061e,0x56002728061f,0x46001a28051f,0x15000328041e,0x28041d,0x5000029041d,0x29041c,0x2a031c,0x2a031b,0x2b031b,0x2b031a,0x2b0319,0x2c0319,0x2c0218,0x2d0218,0x2d0217,0x2e0216,0x2e0215,0x2f0215,0x2f0214,0x300214,0x300113,0x310112,0x320111,0x320110,0x33010f,0x34010e,0x34000e,0x35000d,0x35000c,0x36000c,0x36000b,0x37000a,0x380009,0x390008,0x390007,0x3a0006,0x3b0005,0x3c0005,0x3c0004,0x3c0003,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x400002,0x200020410003,0x200020410004,0x200020410005,0x2d002d420005,0x2d002d420006,0x2d002d420007,0x2d002d420008,0x2d002d420009,0x4a003743010a,0x4d003743010b]
  | 7 => #[0x50003743010c,0x53003743010d,0x56003743010e,0x5a003743010f,0x5c0037430110,0x680037430210,0x6c0037430211,0x6c002d420212,0x70002d420213,0x74002d420214,0x750022410215,0x7f0032410315,0x830032410316,0x880032410317,0x850032400317,0x890032400318,0x8900323f0319,0x9800413f041a,0x9400403e041a,0x9900413e041b,0x9500403d041b,0x9a00403d041c,0x96003f3c041c,0x97003f3b041d,0x9c004c3a051d,0xa2004c3a051e,0x9e004b39051e,0x9a004a38051e,0x9c004937051f,0xa4005637061f,0xa0005436061f,0x9c005235061f,0x98005034061f,0x94004e33061f,0x9c005933071f,0x97005632071f,0x8b005031071e,0x86004d30071e,0x85005230081d,0x7c004e30081c,0x76004a2f081c,0x6d00442f081b,0x62003d2f081a,0x6900452f091a,0x5e003e2f0919,0x5200352f0918,0x44002b2f0917,0x4e0033300917,0x400028300916,0x460030300a16,0x370023300a15,0x31001f310a14,0x18000b310a13,0x310a12,0xc0003320a12,0x320a11,0x320a10,0x330a10,0x330b0f,0x340b0e,0x350b0d,0x360b0c,0x360b0b,0x370b0b]
  | 8 => #[0x370b0a,0x380b09,0x380c09,0x390c08,0x390c07,0x3a0c07,0x3a0c06,0x3b0c05,0x3c0c04,0x3c0c03,0x3d0c03,0x3d0c02,0x3e0c01,0x3e0d01,0x3f0d00,0x400d00,0x200020410d01,0x250024410d02,0x340033420d03,0x3a0038420d04,0x410040430e04,0x470045430e05,0x52004f440e06,0x580054440e07,0x62005e450e08,0x6c0066460e09,0x72006b460e0a,0x75006f470e0a,0x7b0073470e0b,0x810077470e0c,0x85007c480f0c,0x8b0081480f0d,0x940088490f0e,0x9a008c490f0f,0x9d008e4a0f0f,0xa200924a0f10,0xa800964a0f11,0xb1009c4b0f12,0xb700a04b0f13,0xbb00a54c1013,0xc100a84c1014,0xc700ac4c1015,0xcf00b14d1016,0xd500b44d1017,0xdb00b64d1018,0xe100b94d1019,0xe300bd4d1119,0xea00c04d111a,0xec00c24e111a,0xf000c34d111b,0xf200c44e111b,0xf600c54d111c,0xfd00c84d111d,0xff00cd4d121d,0x10600cf4d121e,0x10400ce4c121e,0x10900cf4b121f,0x10700ce4a121f,0x10a00d34a131f,0x10800d249131f,0x10600d148131f,0x10400d047131f,0x10500d346141f,0xfe00d046141e]
  | 9 => #[0xfc00ce45141e,0xfa00cd44141e,0xf300c944141d,0xf100c843141d,0xe800c242141c,0xe100c041151b,0xd700b940151a,0xd000b4401519,0xcd00b13f1519,0xc500ac3f1518,0xc200a93e1518,0xba00a43e1517,0xb2009e3e1516,0xb0009d3d1616,0xa800963d1615,0xa000903d1614,0x9300853c1613,0x8b007e3c1612,0x8200773c1611,0x7900703c1610,0x7100683c160f,0x6700603c160e,0x5e00573c160d,0x5f00583c170d,0x55004f3c170c,0x4a00453c170b,0x3e003a3c170a,0x31002e3c1709,0x20001e3c1708,0x3c1707,0x3d1706,0x3d1705,0x3d1704,0x3e1703,0x3e1802,0x3e1801,0x3f1900,0x401900,0xe000e401901,0x190019401902,0x2e002d411903,0x350035411904,0x440043421905,0x4b004a421906,0x60005d431a08,0x6b0068441a09,0x72006e441a0a,0x7d0078451a0b,0x84007e451a0c,0x870081461a0c,0x8e0087461a0d,0x980090471a0e,0x9f0096471a0f,0xa20099481a0f,0xa8009f481a10,0xb200a7491a11,0xb900ac491a12,0xcc00bd4b1b14,0xd500c44c1b15,0xdc00c94c1b16,0xde00cb4d1b16,0xe500d04d1b17,0xe700d24e1b17,0xee00d74e1b18]
  | 10 => #[0xf000d94f1b18,0xf700de4f1b19,0x10000e4501b1a,0x11c00f8531c1d,0x12400fd541c1e,0x12c0102531d1f,0x12400fe531d1e,0x12300fd521d1e,0x11b00f9521d1d,0x11a00f7511d1d,0x11300f3511d1c,0x11100f1501d1c,0xcb00bd491e14,0xc400b7491e13,0xc100b5481e13,0xba00af481e12,0xb800ad471e12,0xb000a6471e11,0xa6009e461e10,0x9f0097461e0f,0x9c0095451e0f,0x95008e451e0e,0x8e0088451e0d,0x8a0085441e0d,0x83007e441e0c,0x780074431e0b,0x9a00913f1f11,0xa200983f1f12,0xa7009c401f12,0xaf00a3401f13,0xb700aa401f14,0xc100b3411f15,0xc900b9411f16,0xd300c2421f17,0xdd00ca431f18,0x12701004f1e1f,0x11f00fc4f1e1e,0x12100fd501e1e,0x11a00f8501e1d,0x11200f4501e1c,0x2e002e411d03,0x270027411d02,0x200020411d01,0x401d00,0x3f1d00,0x3e1d00,0x3e1d01,0x3d1d02,0x3c1d03,0x3c1d04,0x700053b1d05,0x5a0052341c11,0x67005d341c12,0x600057331c12,0x6d0062331c13,0x79006d331c14,0x840077331c15,0x8f0080331c16,0x990089331c17,0xa30091331c18,0xcb00b1341b1c,0xd400b8341b1d,0xd800bb351b1d,0xe100c2351b1e]
  | 11 => #[0xe400c4361b1e,0xe700c7371b1e,0xf000cd371b1f,0xf900d53b1a1f,0xfc00d73c1a1f,0xff00d93d1a1f,0xfa00d73e1a1e,0xfc00d93f1a1e,0xf500d43f1a1d,0xf200d242191c,0xea00cd42191b,0xe400c943191a,0xdd00c4431919,0xdf00c6441919,0xd700c1441918,0xd000bb441917,0xcb00b8451916,0xbb00ab451814,0xb400a6451813,0xad00a0451812,0xa6009a451811,0x9f0094451810,0x97008e45180f,0x90008845180e,0x89008345180d,0x82007d45180c,0x77007244170b,0x70006c44170a,0x690066441709,0x5e005b431708,0x570055431707,0x50004f431706,0x4b0049421706,0x440042421705,0x3d003c421704,0x2d002d411703,0x260026411702,0x200020411701,0xe000d401701,0x401600,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3c1604,0x3b1604,0x3b1605,0x3a1606,0x391607,0x391608,0x381608,0x381509,0x37150a,0x36150b,0x36150c,0x35150c,0x35150d,0x34150d,0x34150e,0x2a002234150f,0x15000e33150f,0x310029331510,0x210019321510]
  | 12 => #[0x39002f321511,0x3d0032311412,0x4d0041311413,0x440038301413,0x540046301414,0x4b003e2f1414,0x5a004b2f1415,0x6100502e1416,0x6e005b2e1417,0x6700552d1417,0x7400602d1418,0x6e005a2c1418,0x6a00562c1318,0x7700612c1319,0x7d00652b131a,0x84006a2a131b,0x8f00732a131c,0x8a006e29131c,0x92007329121d,0x98007728121e,0x9f007a28111f,0xa4007e29111f,0xa800812a111f,0xa4007c2a101f,0x9e00792b101e,0xa3007d2c101e,0x9d007a2d101d,0xa2007e2e101d,0x9400722e0f1c,0x9900762f0f1c,0x940074300f1b,0x8f0071310f1a,0x940075320f1a,0x8a006f320f19,0x8f0073330f19,0x86006c330f18,0x88006c340e18,0x84006a350e17,0x7a0063350e16,0x800068360e16,0x760061360e15,0x7c0066370e15,0x73005f370e14,0x780065380e14,0x6f005e380e13,0x6a0059390d12,0x6700583a0d11,0x5e00503a0d10,0x5c004f3b0d0f,0x5200473b0d0e,0x5000473c0d0d,0x45003c3c0c0c,0x4e00453d0c0c,0x44003d3d0c0b,0x3a00343d0c0a,0x3b00363e0c09,0x31002d3e0c08,0x2600223e0c07,0x2a00283f0c06,0x1f001d3f0c05,0xf000e3f0b04,0x3f0b03,0x3f0b02,0x3f0b01]
  | 13 => #[0x3f0b00,0x3f0a01,0x3f0a02,0x3f0a03,0x3e0a03,0x3e0a04,0x3e0a05,0x12000f3e0a06,0x3d0a06,0x3d0a07,0x3c0a08,0x13000e3c0909,0x26001f3c090a,0xc00073b090a,0x24001c3b090b,0x23001a3a090c,0x3200273a090d,0x22001939090d,0x32002739090e,0x3f003139090f,0x2e002138080f,0x3c002c380810,0x300021370810,0x3e002c370811,0x40002c360812,0x42002d350813,0x4e0036350814,0x45002e340814,0x510037340815,0x48002f330815,0x4d0030330716,0x440029320716,0x500031320717,0x47002a310717,0x4b002b300718,0x4f002d2f0719,0x53002f2e071a,0x4800242e061a,0x4c00262d061b,0x43001f2c061b,0x5000272c061c,0x4800212b061c,0x5500292b061d,0x4c00232a061d,0x3d00172a051d,0x31001029051d,0x41001929051e,0x36001228051e,0x2f000c28041f,0x28031f,0x28031e,0x28021d,0x29021d,0x29021c,0x2a021c,0x2a021b,0x2b011b,0x2b011a,0x2b0119,0x2c0119,0x2c0118,0x2d0118,0x2d0117,0x2e0016]
  | 14 => #[0x2e0015,0x2f0015,0x2f0014,0x300014,0x300013,0x310012,0x320011,0x320010,0x33000f,0x3f0100,0x400100,0x80007400101,0xe000c400102,0x230020410103,0x270020410104,0x2b0020410105,0x34002d420105,0x3a002d420206,0x3e002d420207,0x42002d420208,0x47002d420209,0x50003743020a,0x54003743020b,0x58003743020c,0x5d003743030c,0x62003743030d,0x66003743030e,0x6b003743030f,0x6f0037430310,0x730037430311,0x740032420312,0x7a0041420412,0x7f0041420413,0x840041420414,0x860041410415,0x8b0041410416,0x900041410417,0x8d0041400417,0x920041400418,0x99004f400518,0x9a004f3f0519,0x9f004f3f051a,0x9b004e3e051a,0xa1004f3e051b,0x9d004e3d051b,0xa2004e3d051c,0xa9005b3d061c,0xa5005a3c061c,0xa800593b061d,0xa400583a061d,0xaa00593a061e,0xa6005839061e,0xad006339071e,0xa9006138071e,0xac006137071f,0xa8005f36071f,0xa4005d35071f,0xab006735081f,0xa7006534081f,0xa3006333081f,0x9e006032081f,0x92005a31081e,0x98006231091e,0x94005f30091e]
  | 15 => #[0x8b005b30091d,0x82005630091c,0x8300592f0a1c,0x7900532f0a1b,0x6f004c2f0a1a,0x6400452f0a19,0x58003c2f0a18,0x5100392f0b17,0x590040300b17,0x4c0036300b16,0x3d002a300b15,0x380026310b14,0x230015310b13,0x310c12,0x240017320c12,0x320c11,0x320c10,0x330c10,0x330c0f,0x340c0e,0x350c0d,0x360c0c,0x360d0b,0x370d0b,0x370d0a,0x380d09,0x390d08,0x390d07,0x3a0d07,0x3a0d06,0x3b0d05,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e03,0x3d0e02,0x3e0e01,0x3f0e00,0x400e00,0x200020410e01,0x250025410f02,0x340034420f03,0x3a0039420f04,0x410040430f04,0x470045430f05,0x520050440f06,0x580055440f07,0x63005f450f08,0x6d0068460f09,0x73006d46100a,0x77007147100a,0x7d007647100b,0x83007a47100c,0x86007e48100c,0x8c008248100d,0x95008949100e,0x9b008e49100f,0x9e00904a100f,0xa400954a1010,0xaa00994a1011,0xab009b4a1111,0xb400a14b1112,0xba00a54b1113,0xbc00a74c1113]
  | 16 => #[0xc200ab4c1114,0xc800af4c1115,0xd100b44d1116,0xd700b74d1117,0xd900bb4d1217,0xdf00be4d1218,0xe500c14d1219,0xec00c44d121a,0xee00c64e121a,0xf200c74d121b,0xf400c94e121b,0xf900ca4d121c,0xfb00ce4d131c,0x10100d14d131d,0x10800d44d131e,0x10600d34c131e,0x10b00d44b131f,0x10e00d94b141f,0x10c00d84a141f,0x10a00d749141f,0x10900d548141f,0x10700d447141f,0x10900d847151f,0x10700d746151f,0x10000d446151e,0xfe00d245151e,0xfd00d144151e,0xf500cd44151d,0xf300cc43151d,0xea00c642151c,0xec00c942161c,0xe300c341161b,0xd900bc40161a,0xd200b7401619,0xce00b43f1619,0xc700af3f1618,0xc300ac3e1618,0xbc00a63e1617,0xb400a03e1616,0xb1009f3d1716,0xa900983d1715,0xa100923d1714,0x9500873c1713,0x8c00803c1712,0x8400793c1711,0x7b00713c1710,0x7200693c170f,0x6800613c170e,0x60005a3c180d,0x5600503c180c,0x4b00473c180b,0x3f003c3c180a,0x32002f3c1809,0x22001f3c1808,0x3c1807,0x600043d1806,0x3d1805,0x3d1804,0x3e1803,0x3e1902,0x3e1901,0x2e002d411a03,0x360035411a04,0x440043421a05]
  | 17 => #[0x4c004a421a06,0x580056431a07,0x760072451a0a,0x91008a471a0d,0xa900a0481b10,0xac00a2491b10,0xb300a8491b11,0xbc00b04a1b12,0xc300b54a1b13,0xc500b84b1b13,0xce00bf4c1b14,0xd700c64d1b15,0xf900df501b19,0x10200e5511b1a,0x10a00eb521b1b,0x11300f2521c1c,0x11500f3531c1c,0x11d00f9541c1d,0x12600fe551c1e,0x12d0102551c1f,0x12f0103561c1f,0x12f0105551d1f,0x1270101551d1e,0x1260100541d1e,0x11f00fb541d1d,0x11d00fa531d1d,0x11400f4521d1c,0x10b00ee511d1b,0x10300e8501d1a,0xfa00e24f1d19,0xf100db4e1d18,0xe800d44d1d17,0xe000cf4d1d16,0xde00cd4c1d16,0xd700c74c1d15,0xd500c54b1d15,0xce00c04b1d14,0xcc00be4a1d14,0xc500b84a1d13,0xbb00b0491d12,0xb200a8481d11,0xa8009f471d10,0xa10099471d0f,0x970090461d0e,0x90008a461d0d,0x860081451d0c,0x7b0077441d0b,0x740071441e0a,0x61005f431e08,0x4d004c421e06,0xe400ce431e19,0xe600d0441e19,0xee00d6441e1a,0xf000d8451e1a,0xf700dd451e1b,0xf900df461e1b,0x10100e4461e1c,0x10300e6471e1c,0x10a00eb471e1d,0x10c00ed481e1d,0x10e00ee491e1d,0x11600f3491e1e,0x11700f54a1e1e,0x11900f64b1e1e]
  | 18 => #[0x12100fb4b1e1f,0x12200fc4c1e1f,0x12400fe4d1e1f,0x12500ff4e1e1f,0x12500fd4f1d1f,0x12700ff501d1f,0x12000fa501d1e,0x11800f6501d1d,0x10a00ed501d1b,0xfb00e3501d19,0xf400de501d18,0xf200dd4f1d18,0xeb00d74f1d17,0xe400d24f1d16,0xdb00cb4e1d15,0xd500c64e1d14,0xd200c44d1d14,0xcc00be4d1d13,0xc200b74c1d12,0xbc00b14c1d11,0xb900af4b1d11,0xb200a94b1d10,0xa900a14a1d0f,0xa2009b4a1d0e,0xa00099491d0e,0x980092491c0d,0x92008c491c0c,0x8f0089481c0c,0x880083481c0b,0x850080471c0b,0x7e007a471c0a,0x740071461c09,0x690066451c08,0x620060451c07,0x570056441c06,0x50004f441c05,0x4b004a431c05,0x440044431c04,0x370036421c03,0x270026411c02,0x200020411c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x100013b1c05,0x3b1b05,0x400033a1b06,0xc0008391b07,0x12000d391b08,0x180012381b09,0x1e0015381b0a,0x1e0015371b0a,0x220019371b0b,0x27001f371b0c,0x27001c361b0c,0x2b0026361b0d,0x3e0038361b0e,0x32002c351b0e,0x44003d351b0f,0x53004b351b10]
  | 19 => #[0x590050341b11,0x65005c341b12,0x710066341b13,0x6b0060331b13,0x77006b331b14,0x800073331a15,0x8b007c331a16,0x950085331a17,0xa0008d331a18,0xa90095331a19,0xb3009d331a1a,0xbc00a4331a1b,0xc900af341a1c,0xd000b334191d,0xd400b635191d,0xdd00bc35191e,0xe000bf36191e,0xe300c237191e,0xec00c737191f,0xef00ca38191f,0xf200cd39191f,0xf400cf3a191f,0xf500ce3b181f,0xf800d13c181f,0xfb00d33d181f,0xf600d13e181e,0xf900d33f181e,0xf100ce3f181d,0xf400d140181d,0xf600d241181d,0xec00cb41171c,0xee00cc42171c,0xe700c742171b,0xe100c443171a,0xda00bf431719,0xdc00c1441719,0xd500bc441718,0xcd00b7441717,0xcf00b9451717,0xc700b2451616,0xc000ad451615,0xb900a7451614,0xb200a2451613,0xab009d451612,0xa40097451611,0x9d0092451610,0x96008c45160f,0x8f008645160e,0x87007f45150d,0x80007a45150c,0x76007044150b,0x6f006a44150a,0x680064441509,0x62005f441508,0x560054431507,0x50004e431506,0x4a0048421506,0x430042421505,0x3c003b421404,0x350035421403,0x2d002c411403,0x260025411402,0x200020411401,0xd000d401401]
  | 20 => #[0x401400,0x3f1400,0x3e1400,0x3e1401,0x3d1402,0x3d1403,0x3c1304,0x3b1304,0x3b1305,0x3a1306,0x391307,0x391308,0x381308,0x381309,0x37130a,0x36130b,0x36130c,0x35130c,0x35120d,0x34120d,0x34120e,0x1d001634120f,0x33120f,0x26001d331210,0xc0005321210,0x2e0024321211,0x36002a311212,0x47003a311213,0x3d0030301213,0x4d003f301214,0x4400362f1214,0x5000402f1115,0x5700452e1116,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a,0x7300592b101a,0x79005d2a101b,0x8400662a101c,0x7f006129101c,0x8a006929101d,0x8c0068280f1e,0x97006f280f1f,0x97006e290e1f,0x9c00722a0e1f,0xa000752b0e1f,0x9200692b0d1e,0x96006d2c0d1e,0x9b00712d0d1e,0x91006a2d0d1d,0x96006e2e0d1d,0x91006c2f0d1c,0x8d00662f0c1c,0x880064300c1b,0x8d0068310c1b,0x840062310c1a,0x890067320c1a,0x800060320c19,0x850065330c19,0x7b005e330c18,0x810063340c18]
  | 21 => #[0x79005c350b17,0x76005b360b16,0x6d0055360b15,0x73005a370b15,0x6a0053370b14,0x700059380b14,0x670052380b13,0x61004d390a12,0x5f004d3a0a11,0x5600463a0a10,0x5400463b0a0f,0x4b003e3b0a0e,0x4a003f3c0a0d,0x4000373c0a0c,0x4a00403d0a0c,0x3e00353d090b,0x34002d3d090a,0x3600303e0909,0x2c00273e0908,0x20001c3e0907,0x2700243f0906,0x1c001a3f0905,0x900073f0804,0x3f0803,0x3f0802,0x3f0801,0x3f0800,0x3f0701,0x3f0702,0x3f0703,0x500033f0704,0x3e0705,0x300013e0706,0x1b00173e0707,0x3d0707,0x11000c3d0708,0x1f00183d0609,0x2b00223d060a,0x1800103c060a,0x28001d3c060b,0x2500193b060c,0x3200243b060d,0x3000213a060e,0x3c002a3a060f,0x3600233a050f,0x350021390510,0x35001f380511,0x400027380512,0x35001e370512,0x410026370513,0x420025360514,0x38001a350415,0x430020350416,0x390019340416,0x44001f340417,0x3a0019330417,0x3c0019320418,0x3e0019310419,0x29000b310319,0x2a000b30031a,0x2c000b2f031b,0x1b00042e031b,0x2e000c2e031c,0x1e00052d031c]
  | 22 => #[0x31000c2d031d,0x2200062c031d,0x2c021d,0x2b021d,0x2b021e,0x2a021e,0x29021f,0x29011f,0x28011f,0x28001f,0x28001e,0x28001d,0x29001d,0x29001c,0x2a001c,0x2a001b,0x2b001b,0x2b001a,0x2b0019,0x2c0019,0x2c0018,0x2d0018,0x2d0017,0x37000b,0x38010a,0x380109,0x390109,0x390108,0x3a0107,0x3a0106,0x3b0106,0x3b0105,0x3c0105,0x3c0104,0x3d0203,0x3d0202,0x3e0202,0x3e0201,0x3e0200,0x3f0200,0x400200,0x90008400201,0x220021410302,0x260023410303,0x34002e420304,0x38002f420305,0x3c0030420306,0x470037430307,0x4b0037430308,0x500037430309,0x57004043040a,0x60004144040b,0x65004144040c,0x6a004144040d,0x6e004144040e,0x73004144040f,0x780041440410,0x7c004f440510,0x810050440511,0x860050440512,0x8b0050440513,0x900050440514,0x8d0050430514,0x920050430515]
  | 23 => #[0x96005d430615,0x9c005d430616,0xa1005d430617,0x9e005d420617,0xa4005d420618,0xa9005d420619,0xa6005d410619,0xb1006941071a,0xb4006940071b,0xb700693f071c,0xb300683e071c,0xb900693e071d,0xb500673d071d,0xbb00723d081d,0xc100733d081e,0xbd00723c081e,0xba00713b081e,0xbd00703a081f,0xbf007839091f,0xbb007738091f,0xb8007537091f,0xb4007336091f,0xb9007b360a1f,0xb60079350a1f,0xb20076340a1f,0xaa0073340a1e,0xa60070330a1e,0x9e006c330a1d,0x9f0070320b1d,0x96006c320b1c,0x890062310b1b,0x7f005c310b1a,0x7a005c310c19,0x700054310c18,0x65004c310c17,0x590043310c16,0x61004a320c16,0x550040320c15,0x590045320d15,0x4c003b320d14,0x3e002e320d13,0x38002a330d12,0x240019330d11,0x1d0013340d10,0x340d0f,0x350d0e,0x350e0e,0x350e0d,0x360e0d,0x360e0c,0x360e0b,0x370e0b,0x370e0a,0x380e09,0x390e08,0x390e07,0x3a0e07,0x3a0f06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f03,0x3d0f02,0x3e0f01]
  | 24 => #[0x3f0f00,0x400f00,0x401000,0x200020411001,0x250025411002,0x2f002f421002,0x350034421003,0x420040431004,0x470046431005,0x530050441006,0x5e005a451007,0x63005f451008,0x680064461108,0x6e0069461109,0x78007247110a,0x81007a48110b,0x87007f48110c,0x90008749110d,0x99008e4a110e,0x9f00924a110f,0xa9009b4b1210,0xaf009f4b1211,0xb700a64c1212,0xbd00aa4c1213,0xc000ac4d1213,0xc600b04d1214,0xcc00b44d1215,0xce00b54e1215,0xd400b94e1216,0xdb00bc4e1217,0xdc00c04e1317,0xe500c54f1318,0xeb00c84f1319,0xf100cb4f131a,0xf800ce4f131b,0xfe00d14f131c,0x10000d54f141c,0x10700d84f141d,0x10e00db4f141e,0x10c00da4e141e,0x11300dc4e141f,0x11100db4d141f,0x11300e04d151f,0x11200df4c151f,0x11000dd4b151f,0x10e00dc4a151f,0x10d00db49151f,0x10f00df49161f,0x10800db49161e,0x10600da48161e,0x10400d947161e,0xfb00d446161d,0xf900d245161d,0xf200ce45161c,0xf000cc44161c,0xe900c844161b,0xe700c643161b,0xe900c943171b,0xdf00c342171a,0xd800be421719,0xd600bc411719,0xce00b6411718,0xcc00b4401718,0xc400af401717]
  | 25 => #[0xbd00a9401716,0xb900a63f1716,0xb100a03f1715,0xa9009a3f1714,0xa700983e1814,0x9f00913e1813,0x97008b3e1812,0x8f00843e1811,0x8100783d1810,0x7900703d180f,0x7000683d180e,0x6700603d180d,0x5d00583d180c,0x53004f3d180b,0x4900453d180a,0x3f003c3d1909,0x3200303d1908,0x2300213d1907,0x900083d1906,0x3d1905,0x3e1904,0x3e1903,0x3f1901,0x260026411902,0x3d003c421a04,0x510050431a06,0x640061441a08,0x80007b461a0b,0x9b0093481a0e,0xa4009c491a0f,0xb500aa4a1b11,0xbe00b24b1b12,0xc800ba4c1b13,0xd100c14d1b14,0xe000cd4e1b16,0xe900d44f1b17,0xf200da501b18,0xfb00e1511b19,0x10300e7521b1a,0x10c00ed531b1b,0x12d0104541d1f,0x600053f1e03,0x1d001c3f1e04,0x5400513f1e09,0x5d005a3f1e0a,0x6600623f1e0b,0x6f006a3f1e0c,0x7800723f1e0d,0x80007a3f1e0e,0x85007f401e0e,0x8d0086401e0f,0x96008d401e10,0x9e0094401e11,0xa00097411e11,0xa8009e411e12,0xb000a4411e13,0xbb00ad421e14,0xc200b4421e15,0xc500b6431e15,0xcc00bc431e16,0xd600c4441e17,0xe000cc451e18,0xe800d2451e19,0xea00d4461e19]
  | 26 => #[0xf100d9461e1a,0xf300db471e1a,0xfb00e1471e1b,0xfd00e2481e1b,0x10500e8481e1c,0x10600e9491e1c,0x11000f04a1e1d,0x11100f14b1e1d,0x11b00f84c1e1e,0x11c00f94d1e1e,0x1290101501e1f,0x1290100511d1f,0x12100fc511d1e,0x10400ea511d1a,0xfd00e5511d19,0xed00d9501d17,0xde00cd4f1d15,0xc500b94d1d12,0x5e005c441c07,0x400033b1b06,0xc00083a1b07,0x180012391b09,0x220019381b0b,0x380033371b0d,0x4d0046361b0f,0x600057351b11,0x6c0062351b12,0x77006c351b13,0x820075351b14,0x7d0070341b14,0x860078341a15,0x900081341a16,0x9a0089341a17,0xa40091341a18,0xb1009d351a19,0xbb00a4351a1a,0xc400ab351a1b,0xc700ae361a1b,0xd000b5361a1c,0xda00bc37191d,0xe600c438191e,0xe900c739191e,0xf700d23b191f,0xfa00d43c191f,0xfd00d63d191f,0xfe00d53e181f,0x10000d83f181f,0x10300da40181f,0xfb00d540181e,0xfd00d741181e,0xff00d842181e,0xf700d442181d,0xf900d543181d,0xf000ce43171c,0xf200cf44171c,0xeb00cb44171b,0xec00cd45171b,0xe500c845171a,0xde00c3451719,0xe000c5461719,0xd900c0461718,0xd200bb461717,0xc900b4461616,0xc400b1471615]
  | 27 => #[0xbd00ac471614,0xb700a7471613,0xb000a2471612,0xa9009c471611,0xa6009a461611,0x9f0094461610,0x99008f46160f,0x92008946160e,0x8a008346150d,0x7a007445150b,0x73006e45150a,0x5b0059441507,0x3c1403,0x91006c290f1e,0x9b0073290f1f,0xa000772a0f1f,0xa400792c0e1f,0x9f00742e0d1e,0xa400782f0d1e,0x9a00722f0d1d,0x9f0076300d1d,0x960070300d1c,0x9a0074310d1c,0x96006e310c1c,0x92006c320c1b,0x960070330c1b,0x8e006b330c1a,0x92006f340c1a,0x8a0069340c19,0x8f006d350c19,0x860068350c18,0x8b006c360c18,0x7f0061360b17,0x840065370b17,0x7b0060370b16,0x810064380b16,0x78005f380b15,0x7e0064390b15,0x76005e390b14,0x73005d3a0b13,0x6700533a0a12,0x6e00593b0a12,0x6600533b0a11,0x5d004d3b0a10,0x6400533c0a10,0x5c004d3c0a0f,0x5b004d3d0a0e,0x5200473d0a0d,0x5200483e0a0c,0x48003f3e090b,0x3f00383e090a,0x41003b3f0909,0x3900343f0908,0x30002c3f0907,0x1d001c400803,0x140014400802,0xb000b400801,0x400800,0x3e0703,0x3e0704,0x3d0706,0x3c0708,0x3c0609,0x3b060a]
  | 28 => #[0x1100093b060b,0x800023a060c,0x2200163a060d,0x21001339060e,0x30002039060f,0x12000738050f,0x270015380510,0x270014370511,0x270013360512,0x280013350513,0x37001d350514,0x2a0013340514,0x2b0011340415,0x180006330415,0x2c0011330416,0x1a0006320416,0x2e0011320417,0x1d0007310417,0x300011310418,0x200008300418,0x320012300419,0x2f0319,0x1700032f031a,0x2e031a,0x2d031b,0x2c031c,0x2b031c,0x2b031d,0x2a021d,0x29021e,0x28021e,0x28021f,0x330010,0x34000f,0x35000e,0x36000d,0x37000c,0x38000a,0x3a0108,0x110010400302,0x2b0026410304,0x300029410305,0x410031420307,0x450031420308,0x4a0031420309,0x5c004043040b,0x61004143040c,0x65004143040d,0x6a004143040e,0x6f004143040f,0x740041430410,0x78004f430510,0x7d004f430511,0x7f004e420512,0x84004f420513,0x8a004f420514,0x8c004f410515,0x91005b410615,0x96005c410616,0x9c005c410617,0x99005b400617,0x9e005c400618,0xa0005b3f0619,0xab00683f071a]
  | 29 => #[0xa700663e071a,0xad00673e071b,0xa900663d071b,0xaf00673d071c,0xac00653c071c,0xae00653b071d,0xb0006d3a081d,0xb6006f3a081e,0xb3006d39081e,0xaf006b38081e,0xb2006b37081f,0xb0007035091f,0xad006e34091f,0xa9006c33091f,0xae0074330a1f,0xaa0071320a1f,0xa2006d320a1e,0x9e006a310a1e,0x950066310a1d,0x910062300a1d,0x960069300b1d,0x8d0064300b1c,0x84005e300b1b,0x7e005a2f0b1b,0x7400532f0b1a,0x7900592f0c1a,0x6e00512f0c19,0x740057300c19,0x6a004f300c18,0x5e0046300c17,0x52003c300c16,0x4d0039310c15,0x51003e310d15,0x430032310d14,0x320023310d13,0x2b001e320d12,0x20000320d11,0x330d10,0x340d0e,0x340e0e,0x7e007747110b,0x96008b49110e,0xa600984a1210,0xb500a34b1212,0xc400ae4c1214,0xd200b74d1216,0xda00be4d1317,0xe300c34e1318,0xe900c74e1319,0xf000ca4e131a,0xf600cd4e131b,0xfd00d04e131c,0xff00d44e141c,0x10300d64d141d,0x10a00d84d141e,0x10900d74c141e,0x10f00da4c141f,0x10b00da48151f,0x10b00dc47161f,0x10200d746161e,0x10000d645161e,0xff00d544161e,0xf700d144161d,0xf500cf43161d]
  | 30 => #[0xe500c641171b,0xdb00bf40171a,0xd300ba401719,0xd000b73f1719,0xc800b13f1718,0xc500ae3e1718,0xbd00a83e1717,0xb500a23e1716,0xa300943d1814,0x9600893c1813,0x8d00823c1812,0x85007a3c1811,0x7c00733c1810,0x73006b3c180f,0x6a00623c180e,0x3300303c1909,0x2300213c1908,0x3c1907,0x3d1904,0x3f1b00,0x401b00,0xe000e401b01,0x190019401b02,0x2e002e411b03,0x360035411b04,0x450044421b05,0x4c004b421b06,0x590057431b07,0x60005d431b08,0x6b0068441b09,0x73006f441b0a,0x760072451b0a,0x7d0079451b0b,0x84007f451b0c,0x880083461c0c,0x8f0089461c0d,0x92008c471c0d,0x990092471c0e,0xa00098471c0f,0xa3009b481c0f,0xaa00a1481c10,0xad00a3491c10,0xb400a9491c11,0xbd00b14a1c12,0xc400b74a1c13,0xc600b94b1c13,0xcd00be4b1c14,0xcf00c04c1c14,0xd600c64c1c15,0xd800c84d1c15,0xdf00cd4d1c16,0xe800d44e1c17,0xf100db4f1c18,0xfa00e1501c19,0x10300e8511c1a,0x10c00ee521c1b,0x10d00f0521d1b,0x11600f6531d1c,0x1300106561d1f,0x10d00f0511e1b,0xf200dd4e1e18,0xe900d64d1e17,0xe200d04d1e16,0xdf00ce4c1e16]
  | 31 => #[0xd800c94c1e15,0xd600c74b1e15,0xcf00c14b1e14,0xcd00bf4a1e14,0xc600b94a1e13,0xbc00b1491e12,0xb300a9481e11,0xa900a0471e10,0xa2009a471e0f,0x980091461e0e,0x91008b461e0d,0x860081451e0c,0x7c0077441e0b,0xe500ce441d19,0xec00d4441d1a,0xee00d6451d1a,0xf600db451d1b,0xf800dd461d1b,0xff00e2461d1c,0x10100e4471d1c,0x10900e9471d1d,0x10b00ea481d1d,0x10c00ec491d1d,0x11400f1491d1e,0x11600f24a1d1e,0x11700f44b1d1e,0x11f00f84b1d1f,0x12100fa4c1d1f,0x12200fb4d1d1f,0x12400fc4e1d1f,0x10a00ec511c1b,0x10800eb501c1b,0x10100e6501c1a,0xf300dc501c18,0xea00d64f1c17,0xe300d14f1c16,0xda00ca4e1c15,0xd400c44e1c14,0xd200c24d1c14,0xcb00bd4d1c13,0xc200b64c1c12,0xbb00b04c1c11,0xb800ae4b1c11,0xb200a84b1c10,0xa800a04a1c0f,0xa1009a4a1b0e,0x9e0097491b0e,0x980091491b0d,0x91008b491b0c,0x8e0088481b0c,0x870083481b0b,0x84007f471b0b,0x7e007a471b0a,0x730070461b09,0x690066451b08,0x620060451b07,0x570055441b06,0x50004f441b05,0x4b004a431b05,0x440043431b04,0x370036421b03,0x270026411b02,0x200020411b01,0x3e1b00]
  | 32 => #[0x3e1a01,0x3d1a02,0x3c1a03,0x3c1a04,0x3b1a05,0x3a1a06,0x50003391a07,0xc0008391a08,0x12000c381a09,0x170010381a0a,0x170010371a0a,0x1c0014371a0b,0x22001d371a0c,0x200017361a0c,0x290024361a0d,0x3c0036361a0e,0x2e002835190e,0x40003935190f,0x4f0047351910,0x55004c341911,0x620058341912,0x6e0062341913,0x68005c331913,0x730067331914,0x7f0071331915,0x89007a331916,0x940082331917,0x9e008b331918,0xa60090331819,0xaf009833181a,0xb8009f33181b,0xc500a934181c,0xce00b034181d,0xd200b335181d,0xda00b935181e,0xdc00b936171e,0xdf00bb37171e,0xe700c137171f,0xea00c438171f,0xed00c639171f,0xf000c93a171f,0xf300cb3b171f,0xf100c83b161f,0xf400ca3c161f,0xf700cc3d161f,0xf200ca3e161e,0xf500cc3f161e,0xed00c83f161d,0xf000ca40161d,0xf200cc41161d,0xe800c441151c,0xe300c142151b,0xde00bf43151a,0xd600ba431519,0xd800bc441519,0xd100b7441518,0xca00b2441517,0xc900b0441417,0xcb00b2451417,0xc400ad451416,0xbd00a8451415,0xb600a3451414,0xaf009e451413,0xa80099451412]
  | 33 => #[0xa10094451411,0x9a008f451410,0x99008d451310,0x93008845130f,0x8c008245130e,0x85007d45130d,0x7f007845130c,0x74006e44130b,0x6e006944130a,0x670063441309,0x61005d441308,0x550053431307,0x550052431207,0x4e004c431206,0x490047421206,0x420040421205,0x3b003a421204,0x350034421203,0x2c002c411203,0x260025411202,0x200020411201,0xd000d401201,0x401200,0x3f1200,0x3e1200,0x3e1101,0x3d1102,0x3d1103,0x3c1104,0x3b1104,0x3b1105,0x3a1106,0x391107,0x391108,0x381108,0x381009,0x37100a,0x36100b,0x36100c,0x35100c,0x35100d,0x34100d,0x34100e,0xf000834100f,0x33100f,0x1b0012331010,0x320f10,0x1e0014320f11,0x27001b310f12,0x3c002e310f13,0x2f0022300f13,0x420032300f14,0x3700282f0f14,0x4800372f0f15,0x4f003c2e0f16,0x5800432e0e17,0x50003b2d0e17,0x5e00472d0e18,0x5700402c0e18,0x64004b2c0e19,0x6a004f2b0e1a,0x7000522a0e1b,0x6b004d2a0d1b,0x7700562a0d1c]
  | 34 => #[0x710050290d1c,0x7d0059290d1d,0x82005c280d1e,0x7d0056280c1e,0x88005d280c1f,0x8d0061290c1f,0x87005a290b1f,0x8c005e2a0b1f,0x9100622b0b1f,0x87005c2b0b1e,0x8600592c0a1e,0x8b005c2d0a1e,0x8200572d0a1d,0x87005b2e0a1d,0x7f0058300a1b,0x79005030091b,0x7e005531091b,0x75004f31091a,0x7b005432091a,0x71004e320919,0x770053330919,0x6e004d330918,0x740052340918,0x6c004a350817,0x690049360816,0x600044360815,0x660049370815,0x5d0043370814,0x640049380814,0x5b0043380813,0x55003d390712,0x54003e3a0711,0x4b00373a0710,0x4a00393b070f,0x4100323b070e,0x4100333c070d,0x37002c3c070c,0x4200363d070c,0x36002a3d060b,0x2f00273e0609,0x25001f3e0608,0x1800133e0607,0x22001e3f0606,0x1700143f0605,0x3f0504,0x3f0503,0x3f0502,0x3f0501,0x3f0500,0x3f0401,0x3f0402,0x3f0403,0x3f0404,0x3e0405,0x3e0406,0xe00083e0407,0x3d0307,0x3d0308,0x3d0309,0x1a000f3d030a,0x3c030a,0xe00053c030b,0x3b030c,0x19000a3b030d]
  | 35 => #[0x1000043a030e,0x23000f3a030f,0xa00013a020f,0x390210,0x380211,0x110003380212,0x370212,0x60000370213,0x360214,0x350115,0x350116,0x340116,0x340117,0x330117,0x320118,0x310119,0x310019,0x30001a,0x2f001b,0x2e001b,0x2e001c,0x2d001c,0x2d001d,0x2c001d,0x2b001d,0x2b001e,0x2a001e,0x29001f,0x300213,0x310212,0x320311,0x320310,0x33030f,0x34030e,0x35030d,0x35030c,0x36030c,0x37030b,0x37030a,0x38040a,0x380409,0x390409,0x390408,0x3a0407,0x3a0406,0x3b0406,0x3b0405,0x3c0405,0x3c0404,0x3d0503,0x3d0502,0x3e0502,0x3e0501,0x3e0500,0x400500,0xa000a400501,0x230022410602,0x280027410603,0x360034420604,0x3b0038420605,0x40003b420606,0x4c0045430607,0x510048430608,0x58004e430709]
  | 36 => #[0x5d005143070a,0x67005844070b,0x6c005b44070c,0x72005d44070d,0x77006044070e,0x7c006244070f,0x820063440710,0x84006a440810,0x8a006c440811,0x90006e440812,0x950070440813,0x9b0071440814,0x980070430814,0x9e0071430815,0xa10079430915,0xa7007b430916,0xad007c430917,0xaa007b420917,0xb0007d420918,0xb6007e420919,0xb4007d410919,0xbe0087410a1a,0xc20087400a1b,0xc500873f0a1c,0xc100853e0a1c,0xc800873e0a1d,0xc400853d0a1d,0xc8008d3d0b1d,0xcf008f3d0b1e,0xcc008d3c0b1e,0xc8008b3b0b1e,0xcc008b3a0b1f,0xcd0091390c1f,0xc9008f380c1f,0xc6008c370c1f,0xc2008a360c1f,0xbf0088350c1f,0xc3008e350d1f,0xbf008b340d1f,0xb70087340d1e,0xb40084330d1e,0xab0080330d1d,0xa7007d320d1d,0xab0082320e1d,0xa2007d320e1c,0x950073310e1b,0x8c006d310e1a,0x820066310e19,0x7b0062310f18,0x71005a310f17,0x650051310f16,0x6c0057320f16,0x60004e320f15,0x540043320f14,0x460037320f13,0x440037331012,0x330028331011,0x2d0023341010,0x35100e,0x36100d,0x36110b,0x37110b,0x37110a,0x381109]
  | 37 => #[0x3a1107,0x3c1203,0x3d1203,0x3d1202,0x3e1201,0x30002f421202,0x420041431204,0x420041431304,0x480047431305,0x540052441306,0x5f005c451307,0x650062451308,0x690066461308,0x6f006b461309,0x79007447130a,0x83007c48130b,0x89008148130c,0x92008949130d,0x93008a49140d,0x9c00924a140e,0xa200974a140f,0xab009e4b1410,0xb100a34b1411,0xba00aa4c1412,0xc000ae4c1413,0xc200b04d1413,0xc900b44d1414,0xcf00b94d1415,0xd200bd4e1515,0xd900c14e1516,0xdf00c54e1517,0xe800cb4f1518,0xee00cf4f1519,0xf500d24f151a,0xfc00d64f151b,0xfd00d94f161b,0x10400dd4f161c,0x10b00e04f161d,0x11200e34f161e,0x11000e24e161e,0x11700e54e161f,0x11900e94e171f,0x11700e84d171f,0x11600e64c171f,0x11400e54b171f,0x11200e44a171f,0x11100e349171f,0x11300e649181f,0x10b00e249181e,0x10a00e148181e,0x10800e047181e,0xff00da46181d,0xfd00d845181d,0xf600d445181c,0xf400d244181c,0xec00ce44181b,0xea00cc43181b,0xe300c743181a,0xe200c842191a,0xdb00c2421919,0xd900c0411919,0xd100bb411918,0xcf00b9401918,0xc700b3401917]
  | 38 => #[0xbf00ad401916,0xbc00aa3f1916,0xb400a43f1915,0xac009d3f1914,0xa8009a3e1914,0xa000933e1913,0x98008c3e1912,0x9000853e1911,0x83007b3d1a10,0x7b00733d1a0f,0x72006b3d1a0e,0x6900633d1a0d,0x5f005a3d1a0c,0x5500513d1a0b,0x4b00473d1a0a,0x40003d3d1a09,0x3300313d1a08,0x2400223d1a07,0xc000a3d1a06,0x3d1a05,0x3e1a04,0x3e1b04,0x3e1b03,0x3e1b02,0x3e1b01,0x3f1b01,0xe000e401d01,0x1a0019401d02,0x360036411d04,0x450044421d05,0x4d004b421d06,0x590058431d07,0x61005e431d08,0x6c0069441d09,0x740070441d0a,0x770074451d0a,0x7e007a451d0b,0x890084461d0c,0x93008d471d0d,0x9a0093471d0e,0xa4009c481d0f,0xab00a2481d10,0xad00a4491d10,0xb400aa491d11,0xbe00b24a1d12,0xc700ba4b1d13,0xd100c34c1e14,0xfd00e5501e19,0x10600ec511e1a,0x10e00f2521e1b,0x11600f7521e1c,0x11700f8531e1c,0x11f00fd531e1d,0x12000fe541e1d,0x1270102541e1e,0x1290104551e1e,0x1300108551e1f,0x1320109561e1f,0x11700f9521f1c,0x10e00f3511f1b,0x10500ec501f1a,0xfc00e54f1f19,0xf300de4e1f18,0xea00d74d1f17]
  | 39 => #[0xe300d24d1f16,0xe100d04c1f16,0xd900ca4c1f15,0xd700c84b1f15,0xd000c24b1f14,0xce00c04a1f14,0xc700ba4a1f13,0xbd00b2491f12,0xb400aa481f11,0xaa00a1471f10,0xa3009b471f0f,0x980092461f0e,0x91008c461f0d,0x8e0088451f0d,0x870082451f0c,0x7c0078441f0b,0x750071441f0a,0x690066431f09,0x62005f431f08,0x550053421f07,0x4d004c421f06,0x3f003e411f05,0x370036411f04,0x2f002e411f03,0x1a001a401f02,0xe000e401f01,0x401f00,0x3f1f00,0xb800ad4b1b11,0xb100a74b1b10,0xa8009f4a1b0f,0x360036421a03,0x260026411a02,0x200020411a01,0x401a00,0x3f1a00,0x3e1a00,0xa0007381909,0x10000b38190a,0x10000b37190a,0x15000e37190b,0x1f001a37190c,0x19001236190c,0x26002136190d,0x3a003436190e,0x720065331814,0x7d006e331815,0x870077331816,0x920080331817,0x9c0088331818,0xb6009c33171b,0xc300a634171c,0xcc00ad34171d,0xd000b035171d,0xd800b635171e,0xe500be37161f,0xe800c038161f,0xeb00c339161f,0xee00c53a161f,0xf400c83d151f,0xef00c63e151e,0xf200c93f151e,0xeb00c53f151d,0xee00c740151d]
  | 40 => #[0xf000c841151d,0xe100be42141b,0xdc00bc43141a,0xd500b7431419,0xd700b9441419,0xd000b4441418,0xc200ab451316,0xbb00a6451315,0xb400a1451314,0xae009c451313,0xa70097451312,0xa00092451311,0x98008b451210,0x91008645120f,0x8b008145120e,0x84007c45120d,0x7e007645120c,0x74006d44120b,0x6d006844120a,0x660062441209,0x60005d441208,0x540051431107,0x4e004c431106,0x480046421106,0x410040421105,0x3b003a421104,0x350034421103,0x2c002b411103,0x250025411102,0x200020411101,0xd000d401101,0x401100,0x3f1100,0x3f1000,0x3e1000,0x3e1001,0x3d1002,0x3d1003,0x3c1004,0x3b1004,0x3b1005,0x3a1006,0x391007,0x390f08,0x380f08,0x380f09,0x370f0a,0x360f0b,0x360f0c,0x350f0c,0x350f0d,0x340f0d,0x340f0e,0x340f0f,0x330e0f,0x330e10,0x320e10,0x15000c320e11,0x200015310e12,0x370029310e13,0x29001c300e13,0x3d002d300e14,0x3100222f0e14,0x4400322f0e15]
  | 41 => #[0x4500312e0d16,0x54003e2e0d17,0x4b00362d0d17,0x5900412d0d18,0x51003a2c0d18,0x5f00452c0d19,0x6500492b0d1a,0x6000432b0c1a,0x6500462a0c1b,0x72004f2a0c1c,0x6b004a290c1c,0x770052290c1d,0x77004e280b1e,0x820056280b1f,0x7b004e280a1f,0x810052290a1f,0x8600572a0a1f,0x7f004e2a091f,0x8500522b091f,0x7b004c2b091e,0x8000512c091e,0x8500552d091e,0x7c004f2d091d,0x7a004b2e081d,0x73004930081b,0x78004d31081b,0x6f004731081a,0x75004c32081a,0x6c0046320819,0x6b0043330719,0x62003e330718,0x690043340718,0x660042350717,0x630042360716,0x5a003c360715,0x610042370715,0x520035370614,0x5a003b380614,0x510035380613,0x500036390612,0x4f00373a0611,0x4600313a0610,0x4600333b060f,0x41002c3b050f,0x3700253b050e,0x3900283c050d,0x2f00213c050c,0x3b002c3d050c,0x3200253d050b,0x27001d3d050a,0x2c00233e0509,0x1e00163e0408,0x1d00183f0406,0x11000d3f0405,0x3f0300,0x3f0301,0x3f0302,0x3f0303,0x3f0304,0x3e0205,0x3e0206,0x3e0207,0x3d0207,0x3d0208]
  | 42 => #[0x3d0209,0xb00033d020a,0x3c020a,0x3c020b,0x3c010b,0x3b010c,0x3b010d,0x3a010e,0x3a010f,0x390110,0x380111,0x380011,0x380012,0x370012,0x370013,0x360014,0x350015,0x350016,0x340016,0x340017,0x330017,0x320018,0x28031d,0x29031d,0x29031c,0x2a041b,0x2b041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0516,0x2e0515,0x2f0515,0x2f0514,0x300514,0x300513,0x310512,0x320611,0x320610,0x33060f,0x34060e,0x35060d,0x35060c,0x36060c,0x37070b,0x37070a,0x38070a,0x380709,0x390709,0x390708,0x3a0707,0x3a0706,0x3b0706,0x3b0705,0x3c0805,0x3c0804,0x3d0803,0x3d0802,0x3e0802,0x3e0801,0x3e0800]
  | 43 => #[0x240023410902,0x2a0028410903,0x380036420904,0x3d003b420905,0x430040420906,0x4f004a430907,0x54004e430908,0x5b0054430a09,0x610059430a0a,0x6b0061440a0b,0x710065440a0c,0x770069440a0d,0x7d006d440a0e,0x830070440a0f,0x890074440a10,0x8b0077440b10,0x91007b440b11,0x97007e440b12,0x9d0081440b13,0xa30084440b14,0xa00082430b14,0xa70085430b15,0xa9008a430c15,0xaf008d430c16,0xb60090430c17,0xb3008e420c17,0xba0091420c18,0xc00094420c19,0xbe0092410c19,0xc40095410c1a,0xcc009c400d1b,0xcf009c3f0d1c,0xcc009a3e0d1c,0xd3009d3e0d1d,0xcf009b3d0d1d,0xd300a13d0e1d,0xda00a43d0e1e,0xd700a13c0e1e,0xd3009f3b0e1e,0xd700a03a0e1f,0xd4009e390e1f,0xd400a1380f1f,0xd1009f370f1f,0xce009c360f1f,0xca009a350f1f,0xca009c34101f,0xc2009734101e,0xbe009433101e,0xb6008f33101d,0xb2008c32101d,0xa9008632101c,0xac008b32111c,0x9f008031111b,0x95007931111a,0x8c0072311119,0x81006a311118,0x7a0065311217,0x6f005c311216,0x750062321216,0x690058321215,0x5d004e321214,0x500043321213,0x4b003e331212,0x3b0030331211]
  | 44 => #[0x38002f341310,0x22001a34130f,0x19001335130e,0x35130d,0xe000936130d,0x37130b,0x381409,0x391408,0x391407,0x3a1407,0x3a1406,0x3b1405,0x3c1404,0x3f1500,0x401500,0x200020411501,0x260026411502,0x300030421502,0x360035421503,0x430042431504,0x490048431505,0x550053441506,0x60005d451507,0x660063451508,0x6b0068461608,0x71006d461609,0x7b007647160a,0x85007f48160b,0x8b008448160c,0x94008d49160d,0x9d00944a160e,0xa4009a4a160f,0xad00a14b1610,0xb300a64b1611,0xbc00ad4c1612,0xbd00af4c1712,0xc300b44c1713,0xc600b64d1713,0xcc00ba4d1714,0xd300bf4d1715,0xd500c14e1715,0xdb00c64e1716,0xe200ca4e1717,0xeb00d04f1718,0xf100d44f1719,0xfa00db4f181a,0x10100df4f181b,0x10800e34f181c,0x10f00e74f181d,0x11600ea4f181e,0x11600ec4e191e,0x11d00f04e191f,0x11b00ef4d191f,0x11a00ee4c191f,0x11800ec4b191f,0x11600eb4a191f,0x11800ee4a1a1f,0x11700ed491a1f,0x10f00e9491a1e,0x10d00e7481a1e,0x10c00e6471a1e,0x10200e0461a1d,0x10100de451a1d,0xf900d9451a1c]
  | 45 => #[0xf700d8441a1c,0xf000d3441a1b,0xee00d1431a1b,0xe500cc421b1a,0xde00c7421b19,0xdc00c5411b19,0xd400bf411b18,0xd200bd401b18,0xca00b7401b17,0xc200b1401b16,0xbe00ad3f1b16,0xb700a73f1b15,0xaf00a13f1b14,0xab009d3e1b14,0xa200963e1b13,0x9a008f3e1b12,0x9200883e1b11,0x84007c3d1b10,0x7d00753d1c0f,0x74006d3d1c0e,0x6a00653d1c0d,0x61005c3d1c0c,0x5700533d1c0b,0x4c00493d1c0a,0x41003e3d1c09,0x3500323d1c08,0x2600243d1c07,0xf000e3d1c06,0x100013d1c05,0x3e1c04,0x3e1c03,0x3e1c02,0x3f1c01,0x3d003d421b04,0x520050431b06,0x640062441b08,0x81007c461b0b,0x880082461b0c,0x9c0095481c0e,0xa6009e491c0f,0xb600ab4a1c11,0xbf00b34b1c12,0xc800bb4c1c13,0xe100cf4e1c16,0xfc00e3511c19,0x10500e9521c1a,0x10f00f1531d1b,0xf900e24e1e19,0xf700e04d1e19,0xf000db4d1e18,0xe700d44c1e17,0xdd00cc4b1e16,0xd400c54a1e15,0xe900d2461d19,0xf000d8461d1a,0xf200d9471d1a,0xfa00df471d1b,0xfb00e0481d1b,0x10300e5481d1c,0x10500e7491d1c,0x10e00ed4a1d1d,0x11000ef4b1d1d,0x11900f54c1d1e,0x11b00f64d1d1e]
  | 46 => #[0xec00d8501c17,0xdd00cc4f1c15,0xc400b84d1c12,0x5e005b441b07,0x3b1a06,0x500033a1a07,0x12000c391a09,0x1c0016381a0b,0x370031371a0d,0x4a004336190f,0x5d0053351911,0x69005e351912,0x740068351913,0x7f0072351914,0x79006c341914,0x840076341915,0x8e007e341916,0x980087341917,0xa2008f341918,0xae0098351819,0xb7009f35181a,0xc000a635181b,0xc300a936181b,0xcc00b036181c,0xd800b937181d,0xe400c138181e,0xe200be38171e,0xe500c139171e,0xf600cd3c171f,0xf900d03d171f,0xfc00d23e171f,0xf900ce3e161f,0xfc00d13f161f,0xff00d340161f,0xf700cf40161e,0xf900d041161e,0xfb00d242161e,0xf400cd42161d,0xec00c743151c,0xee00c944151c,0xe700c544151b,0xe900c645151b,0xe200c245151a,0xdb00be451519,0xdd00c0461519,0xd600bb461518,0xcf00b6461517,0xcd00b4461417,0xc600af461416,0xc200ad471415,0xbb00a8471414,0xb400a3471413,0xad009e471412,0xa70099471411,0xa40097461411,0x9d0091461410,0x9c0090461310,0x96008b46130f,0x8f008546130e,0x88008046130d,0x78007245130b,0x72006d45130a,0x5a0058441307,0x3c1103]
  | 47 => #[0x880061290d1e,0x82005a290c1e,0x9200652a0c1f,0x9600662c0b1f,0x9100642d0b1e,0x9000602e0a1e,0x9500642f0a1e,0x8c005f2f0a1d,0x88005d300a1c,0x8d0061310a1c,0x890060320a1b,0x84005932091b,0x89005d33091b,0x80005833091a,0x85005c34091a,0x7d0057340919,0x82005b350919,0x7a0056350918,0x7f005a360918,0x72004f360817,0x770053370817,0x6f004e370816,0x750053380816,0x6d004e380815,0x730053390815,0x6b004e390814,0x69004e3a0813,0x5c00433a0712,0x6300493b0712,0x5b00443b0711,0x53003f3b0710,0x5b00453c0710,0x5300403c070f,0x5200413d070e,0x4a003c3d070d,0x4b003e3e070c,0x4100343e060b,0x38002e3e060a,0x3b00333f0609,0x34002d3f0608,0x2b00263f0607,0x1b0019400503,0x130012400502,0x3e0403,0x3e0404,0x3d0406,0x3d0407,0x3c0308,0x3c0309,0x3b030a,0x3b030b,0x3a030c,0x3a030d,0x39030e,0x39030f,0x38020f,0x380210,0x370211,0x360212,0x350213,0x350214,0x340214,0x340115,0x330115]
  | 48 => #[0x330116,0x320116,0x320117,0x310117,0x310118,0x300118,0x300119,0x2f0019,0x2f001a,0x2e001a,0x2d001b,0x2c001c,0x2b001c,0x2a001d,0x29001e,0x330310,0x34030f,0x35030e,0x36030d,0x37030c,0x38030a,0x3a0408,0x130013400602,0x2e002b410604,0x340030410605,0x46003f420607,0x4b0043420608,0x530049420709,0x63005543070b,0x68005843070c,0x6e005a43070d,0x73005d43070e,0x79005f43070f,0x7f0061430710,0x810067430810,0x87006a430811,0x8a006a420812,0x8f006c420813,0x95006e420814,0x98006e410815,0x9c0075410915,0xa20078410916,0xa8007a410917,0xa50078400917,0xab007a400918,0xae00793f0919,0xb800833f0a1a,0xb400813e0a1a,0xbb00833e0a1b,0xb700813d0a1b,0xbe00833d0a1c,0xba00813c0a1c,0xbd00813b0a1d,0xbe00873a0b1d,0xc500893a0b1e,0xc10087390b1e,0xbe0085380b1e,0xc20085370b1f,0xbb0085340c1f,0xb80082330c1f,0xbc0089330d1f,0xb80086320d1f,0xb00081320d1e,0xac007e310d1e]
  | 49 => #[0xa30079310d1d,0xa3007b300e1d,0x9a0075300e1c,0x90006f300e1b,0x8b006b2f0e1b,0x8100642f0e1a,0x77005c2f0e19,0x7c0061300e19,0x75005d300f18,0x6a0054300f17,0x5e004b300f16,0x590047310f15,0x4b003b310f14,0x3a002d321012,0x24001a321011,0x7f007947130b,0x99008f49140e,0xa8009c4a1410,0xb700a74b1412,0xc600b24c1414,0xd000bb4d1515,0xd700bf4d1516,0xdd00c34d1517,0xe600c94e1518,0xec00cd4e1519,0xf300d14e151a,0xfa00d44e151b,0xfc00d84e161b,0x10200db4e161c,0x10700dd4d161d,0x10e00e14d161e,0x10d00df4c161e,0x11400e34c161f,0x10f00e148171f,0x10d00e047171f,0x10f00e447181f,0x10600de46181e,0x10400dd45181e,0x10300db44181e,0xfb00d744181d,0xf000cf42181c,0xe600c841181b,0xdd00c140181a,0xde00c440191a,0xd700be401919,0xd300bc3f1919,0xcc00b63f1918,0xc800b33e1918,0xc000ad3e1917,0xb800a63e1916,0xb400a33d1916,0xac009c3d1915,0xa400963d1914,0x97008b3c1913,0x8f00833c1912,0x86007c3c1911,0x7e00753c1a10,0x75006d3c1a0f,0x6c00653c1a0e,0x62005c3c1a0d,0x5800533c1a0c,0x4d00493c1a0b,0x41003e3c1a0a,0x3400313c1a09]
  | 50 => #[0x2400223c1a08,0x500033c1a07,0x3d1a04,0x3d1b04,0x3e003d421d04,0x520051431d06,0x650063441d08,0x82007d461d0b,0x9d0096481d0e,0xa6009e491d0f,0xb700ad4a1d11,0xc000b54b1d12,0xc900bc4c1d13,0xd000c24c1d14,0xf500e0501e18,0xfe00e7511e19,0x10700ed521e1a,0x11000f3531e1b,0x12f0106541e1f,0x1260101531e1e,0x11d00fb521e1d,0x11400f5511e1c,0x11500f7511f1c,0x10300ea4f1f1a,0xfa00e44e1f19,0xf800e24d1f19,0xf100dd4d1f18,0xe800d54c1f17,0xde00ce4b1f16,0xd500c64a1f15,0xcc00be491f14,0xc400b8491f13,0xc200b6481f13,0xbb00b0481f12,0xb100a7471f11,0xa7009f461f10,0xa00098461f0f,0x96008f451f0e,0x84007f441f0c,0x780074431f0b,0x71006d431f0a,0x5d005b421f08,0x480046411f06,0x240024401f03,0xba00af4c1b11,0xa0007391909,0x17001338190b,0x35002f37190d,0x7d0070351814,0x77006a341814,0x820073341815,0x8c007c341816,0x960085341817,0xa0008c341818,0xbe00a335171b,0xc100a636171b,0xca00ad36171c,0xd600b637171d,0xfa00cd3f151f,0xfd00cf40151f,0xf500cb40151e,0xf700cd41151e,0xf900ce42151e,0xf200ca42151d]
  | 51 => #[0xec00c644141c,0xe500c244141b,0xe700c345141b,0xe000bf45141a,0xd900bb451419,0xdb00bd461419,0xd400b8461418,0xc400ad461316,0xc000aa471315,0xb900a6471314,0xb300a1471313,0xac009c471312,0xa50097471311,0xa30095461311,0x9b008e461210,0x94008946120f,0x8e008446120e,0x88007f46120d,0x77007145120b,0x71006c45120a,0x5a0057441207,0x3c1003,0x7d0053290b1e,0x8b005a2b0a1f,0x90005e2c0a1f,0x8a00562c091f,0x8a00582e091e,0x8f005c2f091e,0x8600572f091d,0x81005231081c,0x7e005132081b,0x83005533081b,0x7b005033081a,0x80005434081a,0x770050340819,0x77004c350719,0x6f0047350718,0x74004c360718,0x6c0047360717,0x72004c370717,0x6a0047370716,0x70004c380716,0x680047380715,0x6e004c390715,0x610040390614,0x6000413a0613,0x58003c3a0612,0x5f00423b0612,0x57003e3b0611,0x4f00383b0610,0x57003f3c0610,0x4f003a3c060f,0x4a00333c050f,0x4b00363d050e,0x4300313d050d,0x4500343e050c,0x3d002f3e050b,0x35002a3e050a,0x39002f3f0509,0x2e00253f0408,0x26001f3f0407,0x1a0018400403,0x120011400402,0xa000a400401]
  | 52 => #[0x400300,0x3e0303,0x3e0304,0x3d0206,0x3c0208,0x3c0209,0x3b020a,0x3b020b,0x3b010b,0x3a010c,0x3a010d,0x39010e,0x39010f,0x38010f,0x380110,0x370111,0x370011,0x360012,0x350013,0x350014,0x340014,0x340015,0x330015,0x330016,0x320016,0x320017,0x310017,0x310018,0x300018,0x300019,0x330610,0x34060f,0x35060e,0x36060d,0x37060c,0x3a0708,0x150014400902,0x30002e410904,0x360034410905,0x490045420907,0x4f0049420908,0x570050420a09,0x67005d430a0b,0x6d0062430a0c,0x730066430a0d,0x79006a430a0e,0x80006d430a0f,0x860071430a10,0x880075430b10,0x8e0078430b11,0x910079420b12,0x97007d420b13,0x9e0080420b14,0xa10081410b15,0xa40086410c15,0xaa0089410c16,0xb1008d410c17,0xae008b400c17,0xb5008e400c18,0xb8008e3f0c19,0xbf00913f0c1a,0xbb008e3e0c1a,0xc500973e0d1b,0xc100953d0d1b]
  | 53 => #[0xc800983d0d1c,0xc500953c0d1c,0xc900963b0d1d,0xc900993a0e1d,0xd0009d3a0e1e,0xcd009a390e1e,0xc90098380e1e,0xce0099370e1f,0xca0097360e1f,0xc70097340f1f,0xc30094330f1f,0xc00091320f1f,0xc3009732101f,0xbb009132101e,0xb7008e31101e,0xae008931101d,0xaa008530101d,0xa1007f30101c,0xa4008330111c,0x9600782f111b,0x8c00712f111a,0x8100692f1119,0x87006e301119,0x7c0065301118,0x740060301217,0x680056301216,0x630052311215,0x560047311214,0x410035321212,0x2a0021331310,0x34130e,0x81007c47160b,0x9b009249160e,0xaa009f4a1610,0xb900ab4b1612,0xbb00ac4b1712,0xca00b84c1714,0xd900c44d1716,0xe000c84d1717,0xe900ce4e1718,0xf000d34e1719,0xf800d94e181a,0xff00de4e181b,0x10600e24e181c,0x10b00e44d181d,0x11200e84d181e,0x11200ea4c191e,0x11500ea49191f,0x11300e848191f,0x11100e747191f,0x11300ea471a1f,0x10a00e4461a1e,0x10800e3451a1e,0x10600e1441a1e,0xff00dd441a1d,0xfd00db431a1d,0xea00ce411a1b,0xe000c6401a1a,0xe100c9401b1a,0xda00c3401b19,0xd600c03f1b19,0xce00ba3f1b18,0xcb00b73e1b18,0xc300b03e1b17]
  | 54 => #[0xbb00aa3e1b16,0xb700a73d1b16,0xaf00a03d1b15,0xa700993d1b14,0x9a008e3c1b13,0x9100863c1b12,0x88007f3c1b11,0x7f00773c1b10,0x7700703c1c0f,0x6e00673c1c0e,0x64005e3c1c0d,0x5a00553c1c0c,0x4f004b3c1c0b,0x4300403c1c0a,0x3600333c1c09,0x2600243c1c08,0x12000d3c1c07,0x3d1c04]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 3474 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
instance (phase : Phase) (a : Array ℕ) (i : ℕ) : Decidable (refOK phase a i) := by
  unfold refOK
  infer_instance
theorem bin_eq (s t : Bin) (x : s.x=t.x) (y : s.y=t.y) (z : s.prod=t.prod) : s=t := by
  cases s
  cases t
  simp_all

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_0 : ∀ i : Fin 32, validPacked (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_32 : ∀ i : Fin 32, validPacked (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_64 : ∀ i : Fin 32, validPacked (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_96 : ∀ i : Fin 32, validPacked (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_128 : ∀ i : Fin 32, validPacked (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_160 : ∀ i : Fin 32, validPacked (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_192 : ∀ i : Fin 32, validPacked (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_224 : ∀ i : Fin 32, validPacked (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_256 : ∀ i : Fin 32, validPacked (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_288 : ∀ i : Fin 32, validPacked (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_320 : ∀ i : Fin 32, validPacked (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_352 : ∀ i : Fin 32, validPacked (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_384 : ∀ i : Fin 32, validPacked (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_416 : ∀ i : Fin 32, validPacked (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_448 : ∀ i : Fin 32, validPacked (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_480 : ∀ i : Fin 32, validPacked (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_512 : ∀ i : Fin 32, validPacked (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_544 : ∀ i : Fin 32, validPacked (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_576 : ∀ i : Fin 32, validPacked (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_608 : ∀ i : Fin 32, validPacked (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_640 : ∀ i : Fin 32, validPacked (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_672 : ∀ i : Fin 32, validPacked (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_704 : ∀ i : Fin 32, validPacked (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_736 : ∀ i : Fin 32, validPacked (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_768 : ∀ i : Fin 32, validPacked (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_800 : ∀ i : Fin 32, validPacked (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_832 : ∀ i : Fin 32, validPacked (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_864 : ∀ i : Fin 32, validPacked (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_896 : ∀ i : Fin 32, validPacked (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_928 : ∀ i : Fin 32, validPacked (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_960 : ∀ i : Fin 32, validPacked (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_992 : ∀ i : Fin 32, validPacked (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1024 : ∀ i : Fin 32, validPacked (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1056 : ∀ i : Fin 32, validPacked (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1088 : ∀ i : Fin 32, validPacked (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1120 : ∀ i : Fin 32, validPacked (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1152 : ∀ i : Fin 32, validPacked (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1184 : ∀ i : Fin 32, validPacked (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1216 : ∀ i : Fin 32, validPacked (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1248 : ∀ i : Fin 32, validPacked (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1280 : ∀ i : Fin 32, validPacked (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1312 : ∀ i : Fin 32, validPacked (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1344 : ∀ i : Fin 32, validPacked (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1376 : ∀ i : Fin 32, validPacked (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1408 : ∀ i : Fin 32, validPacked (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1440 : ∀ i : Fin 32, validPacked (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1472 : ∀ i : Fin 32, validPacked (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1504 : ∀ i : Fin 32, validPacked (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1536 : ∀ i : Fin 32, validPacked (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1568 : ∀ i : Fin 32, validPacked (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1600 : ∀ i : Fin 32, validPacked (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1632 : ∀ i : Fin 32, validPacked (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1664 : ∀ i : Fin 32, validPacked (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1696 : ∀ i : Fin 32, validPacked (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1728 : ∀ i : Fin 32, validPacked (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1760 : ∀ i : Fin 32, validPacked (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1792 : ∀ i : Fin 32, validPacked (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1824 : ∀ i : Fin 32, validPacked (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1856 : ∀ i : Fin 32, validPacked (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1888 : ∀ i : Fin 32, validPacked (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1920 : ∀ i : Fin 32, validPacked (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1952 : ∀ i : Fin 32, validPacked (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1984 : ∀ i : Fin 32, validPacked (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2016 : ∀ i : Fin 32, validPacked (2016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2048 : ∀ i : Fin 32, validPacked (2048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2080 : ∀ i : Fin 32, validPacked (2080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2112 : ∀ i : Fin 32, validPacked (2112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2144 : ∀ i : Fin 32, validPacked (2144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2176 : ∀ i : Fin 32, validPacked (2176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2208 : ∀ i : Fin 32, validPacked (2208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2240 : ∀ i : Fin 32, validPacked (2240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2272 : ∀ i : Fin 32, validPacked (2272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2304 : ∀ i : Fin 32, validPacked (2304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2336 : ∀ i : Fin 32, validPacked (2336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2368 : ∀ i : Fin 32, validPacked (2368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2400 : ∀ i : Fin 32, validPacked (2400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2432 : ∀ i : Fin 32, validPacked (2432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2464 : ∀ i : Fin 32, validPacked (2464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2496 : ∀ i : Fin 32, validPacked (2496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2528 : ∀ i : Fin 32, validPacked (2528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2560 : ∀ i : Fin 32, validPacked (2560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2592 : ∀ i : Fin 32, validPacked (2592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2624 : ∀ i : Fin 32, validPacked (2624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2656 : ∀ i : Fin 32, validPacked (2656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2688 : ∀ i : Fin 32, validPacked (2688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2720 : ∀ i : Fin 32, validPacked (2720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2752 : ∀ i : Fin 32, validPacked (2752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2784 : ∀ i : Fin 32, validPacked (2784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2816 : ∀ i : Fin 32, validPacked (2816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2848 : ∀ i : Fin 32, validPacked (2848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2880 : ∀ i : Fin 32, validPacked (2880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2912 : ∀ i : Fin 32, validPacked (2912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2944 : ∀ i : Fin 32, validPacked (2944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2976 : ∀ i : Fin 32, validPacked (2976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3008 : ∀ i : Fin 32, validPacked (3008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3040 : ∀ i : Fin 32, validPacked (3040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3072 : ∀ i : Fin 32, validPacked (3072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3104 : ∀ i : Fin 32, validPacked (3104+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3136 : ∀ i : Fin 32, validPacked (3136+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3168 : ∀ i : Fin 32, validPacked (3168+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3200 : ∀ i : Fin 32, validPacked (3200+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3232 : ∀ i : Fin 32, validPacked (3232+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3264 : ∀ i : Fin 32, validPacked (3264+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3296 : ∀ i : Fin 32, validPacked (3296+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3328 : ∀ i : Fin 32, validPacked (3328+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3360 : ∀ i : Fin 32, validPacked (3360+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3392 : ∀ i : Fin 32, validPacked (3392+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3424 : ∀ i : Fin 32, validPacked (3424+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3456 : ∀ i : Fin 18, validPacked (3456+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3474) : validPacked i := by
  by_cases h0 : i < 32
  · have hh := validCert_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := validCert_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := validCert_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := validCert_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := validCert_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := validCert_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := validCert_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := validCert_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := validCert_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := validCert_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := validCert_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := validCert_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := validCert_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := validCert_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := validCert_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := validCert_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := validCert_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := validCert_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := validCert_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := validCert_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := validCert_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := validCert_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := validCert_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := validCert_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := validCert_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := validCert_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := validCert_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := validCert_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := validCert_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := validCert_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := validCert_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := validCert_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := validCert_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := validCert_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := validCert_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := validCert_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := validCert_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := validCert_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := validCert_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := validCert_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := validCert_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := validCert_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := validCert_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := validCert_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := validCert_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := validCert_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := validCert_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := validCert_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := validCert_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := validCert_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := validCert_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := validCert_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := validCert_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := validCert_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := validCert_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := validCert_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := validCert_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := validCert_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := validCert_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := validCert_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := validCert_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := validCert_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := validCert_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2016 : i < 2048
  · have hh := validCert_2016 ⟨i-2016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2048 : i < 2080
  · have hh := validCert_2048 ⟨i-2048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2080 : i < 2112
  · have hh := validCert_2080 ⟨i-2080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2112 : i < 2144
  · have hh := validCert_2112 ⟨i-2112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2144 : i < 2176
  · have hh := validCert_2144 ⟨i-2144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2176 : i < 2208
  · have hh := validCert_2176 ⟨i-2176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2208 : i < 2240
  · have hh := validCert_2208 ⟨i-2208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2240 : i < 2272
  · have hh := validCert_2240 ⟨i-2240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2272 : i < 2304
  · have hh := validCert_2272 ⟨i-2272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2304 : i < 2336
  · have hh := validCert_2304 ⟨i-2304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2336 : i < 2368
  · have hh := validCert_2336 ⟨i-2336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2368 : i < 2400
  · have hh := validCert_2368 ⟨i-2368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2400 : i < 2432
  · have hh := validCert_2400 ⟨i-2400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2432 : i < 2464
  · have hh := validCert_2432 ⟨i-2432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2464 : i < 2496
  · have hh := validCert_2464 ⟨i-2464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2496 : i < 2528
  · have hh := validCert_2496 ⟨i-2496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2528 : i < 2560
  · have hh := validCert_2528 ⟨i-2528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2560 : i < 2592
  · have hh := validCert_2560 ⟨i-2560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2592 : i < 2624
  · have hh := validCert_2592 ⟨i-2592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2624 : i < 2656
  · have hh := validCert_2624 ⟨i-2624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2656 : i < 2688
  · have hh := validCert_2656 ⟨i-2656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2688 : i < 2720
  · have hh := validCert_2688 ⟨i-2688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2720 : i < 2752
  · have hh := validCert_2720 ⟨i-2720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2752 : i < 2784
  · have hh := validCert_2752 ⟨i-2752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2784 : i < 2816
  · have hh := validCert_2784 ⟨i-2784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2816 : i < 2848
  · have hh := validCert_2816 ⟨i-2816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2848 : i < 2880
  · have hh := validCert_2848 ⟨i-2848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2880 : i < 2912
  · have hh := validCert_2880 ⟨i-2880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2912 : i < 2944
  · have hh := validCert_2912 ⟨i-2912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2944 : i < 2976
  · have hh := validCert_2944 ⟨i-2944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2976 : i < 3008
  · have hh := validCert_2976 ⟨i-2976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3008 : i < 3040
  · have hh := validCert_3008 ⟨i-3008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3040 : i < 3072
  · have hh := validCert_3040 ⟨i-3040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3072 : i < 3104
  · have hh := validCert_3072 ⟨i-3072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3104 : i < 3136
  · have hh := validCert_3104 ⟨i-3104,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3136 : i < 3168
  · have hh := validCert_3136 ⟨i-3136,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3168 : i < 3200
  · have hh := validCert_3168 ⟨i-3168,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3200 : i < 3232
  · have hh := validCert_3200 ⟨i-3200,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3232 : i < 3264
  · have hh := validCert_3232 ⟨i-3232,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3264 : i < 3296
  · have hh := validCert_3264 ⟨i-3264,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3296 : i < 3328
  · have hh := validCert_3296 ⟨i-3296,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3328 : i < 3360
  · have hh := validCert_3328 ⟨i-3328,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3360 : i < 3392
  · have hh := validCert_3360 ⟨i-3360,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3392 : i < 3424
  · have hh := validCert_3392 ⟨i-3392,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3424 : i < 3456
  · have hh := validCert_3424 ⟨i-3424,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_3456 ⟨i-3456,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨146,73,288,16⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x17001700160015001400130013001200110010000f000f000e000d000c000b,0x210021002100200020001f001e001e001d001c001b001a0019001900180018,0x28002800280027002700270026002600260025002400240024002300230022,0x2a002a002a002a002a002a002a002a002a0029002900290029002900290029,0x31003100310030002f002f002e002e002d002d002c002c002c002c002b002b,0x3d003d003c003c003b003a0039003800370037003600350035003400330032,0x4a004a00490048004700460045004400430043004200410040003f003e003e,0x5600550055005400530052005100500050004f004e004e004d004c004c004b,0x60005f005f005e005d005d005c005b005b005a005900590058005800570057,0x6a006900690068006800670066006600650065006400630063006200610061,0x730073007200710071007000700070006f006f006e006e006d006d006c006b,0x7e007d007d007c007b007b007b007a00790078007800770076007600750074,0x820082008200820081008100810081008000800080007f007f007f007e007e,0x87008700860086008600860085008500850084008400840083008300830083,0x900090008f008e008d008d008c008c008c008b008a00890089008800870087,0x9a009900990098009700970096009600950095009400940093009300920091,0xa700a600a500a400a400a300a200a100a0009f009e009d009c009c009b009b,0xb100b000af00af00ae00ad00ac00ac00ab00aa005800580057005700a900a8,0xbc00bb00ba00ba00b900b900b800b700b700b600b500b500b400b400b300b2,0xc500c400c400c300c300c200c200c100c100c000c000bf00bf00be00bd00bc,0xcc00cb00cb00ca00ca00c900c900c900c800c700c700c700c600c600c500c5,0xd400d300d300d200d200d200d100d000d000cf00cf00ce00cd00cd00cd00cc,0xdb00da00da00d900d800d800d700d700d700d600d600d500d500d500d400d4,0xe400e400e300e300e200e100e000e000e000df00df00df00de00dd00dd00dc,0xec00ec00eb00eb00ea00ea00e900e900e800e700e700e600e600e500e500e4,0xf60006000700f500f400f400f300f200f100f100f000ef000d00ee00ee00ed,0x101010000ff00fe00fd00fd00fc00fb00fa00fa00f9000200f800f700040004,0x10f010e010d010c010b010a0109010801070107010601050104010301020102,0x11c011b011a0119011901180118011701160115011401130113011201110110,0x12401240124012301220122012101210121012001200120011f011e011d011d,0x127012701270126012601260126012601260125012501250125012501250124,0x12d012c012c012c012b012a012a012901290129012801280128012801280127,0x13801370136013501340133013301320132013101300130012f012e012d012d,0x144014301420141014101400140013f013e013d013c013b013a013901390138,0x14f014f014e014d014d014c014b014b014a0149014801470147014601450145,0x158015701540155015501560156015601560155015401530152015101510150,0x1670166016501640163016201610160015f015e015d015d015c015b015a0159,0x176017501740173017201710170016f016e016d016c016c016b016a01690168,0x1810180017f017e017d017c017c017b017b017b017a017a0179017901780177,0x187018701870187018701870187018601860185018401840183018301820182,0x189018901890189018901880188018801880188018801880188018801880187,0x192019101900190018f018e018e018d018d018c018c018b018b018b018a0189,0x19d019c019c019b019b019a0199019801970196019601950195019401930192,0x1a901a801a701a701a601a601a501a401a301a201a101a0019f019f019e019d,0x1b501b401b301b301b201b201b101b001af01af01ae01ad01ac01ab01aa01aa,0x1c001c001bf01bf01be01bd01bd01bc01bb01bb01ba01b901b801b701b601b6,0x1cb01ca01c901c901c801c801c701c701c601c601c501c401c301c201c201c1,0x1d501d501d401d301d301d201d101d001d001d001cf01cf01ce01cd01cc01cc,0x1dd01dc01dc01dc01db01db01da01da01d901d901d801d701d701d701d601d6,0x1e401e401e301e301e301e201e201e101e001e001e001df01df01df01de01de,0x1eb01ea01e901e901e901e801e801e701e601e601e601e601e601e501e401e4,0x1f501f401f301f301f201f201f101f001ef01ef01ee01ed01ed01ec01ec01ec,0x2020201020001ff01fe01fd01fc01fc01fb01fb01fa01f901f801f701f701f6,0x20f020f020e020e020d020c020b020a02090208020702070206020502040203,0x21c021b021a0219021802180217021602160215021402130212021102110210,0x22802280227022602250225022402240223022202210220021f021f021e021d,0x23202310230022f022f022e022e022d022c022c022b022b022a022a02290229,0x238023802370237023702370236023602350235023502340233023302330233,0x23e023d023d023d023c023c023c023b023b023b023a023a023a023902380238,0x2450245024502440244024402430243024202420241024102400240023f023f,0x24f024f024e024e024d024c024b024b024a0249024902480247024602460246,0x25a025902580258025702560255025402540253025302520251025102500250,0x26302630262026102600260025f025e025e025d025c025c025b025a]
def localHeights0 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs0 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_0 : ∀ i : Fin 32, refOK localPhase0 refs0 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_32 : ∀ i : Fin 32, refOK localPhase0 refs0 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_64 : ∀ i : Fin 32, refOK localPhase0 refs0 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_96 : ∀ i : Fin 32, refOK localPhase0 refs0 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_128 : ∀ i : Fin 32, refOK localPhase0 refs0 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_160 : ∀ i : Fin 32, refOK localPhase0 refs0 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_192 : ∀ i : Fin 32, refOK localPhase0 refs0 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_224 : ∀ i : Fin 32, refOK localPhase0 refs0 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_256 : ∀ i : Fin 32, refOK localPhase0 refs0 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_288 : ∀ i : Fin 32, refOK localPhase0 refs0 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_320 : ∀ i : Fin 32, refOK localPhase0 refs0 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_352 : ∀ i : Fin 32, refOK localPhase0 refs0 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_384 : ∀ i : Fin 32, refOK localPhase0 refs0 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_416 : ∀ i : Fin 32, refOK localPhase0 refs0 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_448 : ∀ i : Fin 32, refOK localPhase0 refs0 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_480 : ∀ i : Fin 32, refOK localPhase0 refs0 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_512 : ∀ i : Fin 32, refOK localPhase0 refs0 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_544 : ∀ i : Fin 32, refOK localPhase0 refs0 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_576 : ∀ i : Fin 32, refOK localPhase0 refs0 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_608 : ∀ i : Fin 32, refOK localPhase0 refs0 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_640 : ∀ i : Fin 32, refOK localPhase0 refs0 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_672 : ∀ i : Fin 32, refOK localPhase0 refs0 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_704 : ∀ i : Fin 32, refOK localPhase0 refs0 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_736 : ∀ i : Fin 32, refOK localPhase0 refs0 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_768 : ∀ i : Fin 32, refOK localPhase0 refs0 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_800 : ∀ i : Fin 32, refOK localPhase0 refs0 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_832 : ∀ i : Fin 32, refOK localPhase0 refs0 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_864 : ∀ i : Fin 32, refOK localPhase0 refs0 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_896 : ∀ i : Fin 32, refOK localPhase0 refs0 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_928 : ∀ i : Fin 32, refOK localPhase0 refs0 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_960 : ∀ i : Fin 32, refOK localPhase0 refs0 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_992 : ∀ i : Fin 32, refOK localPhase0 refs0 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
  by_cases h0 : i < 32
  · have hh := refChecked0_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked0_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked0_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked0_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked0_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked0_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked0_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked0_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked0_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked0_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked0_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked0_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked0_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked0_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked0_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked0_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked0_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked0_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked0_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked0_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked0_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked0_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked0_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked0_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked0_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked0_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked0_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked0_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked0_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked0_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked0_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨146,73,304,16⟩
def refs1 : Array ℕ := #[0x26e026d026c00090008026b026b026a02690269026802670266026602650264,0x170017001602780277027602760275027402730272027202710270026f026e,0x28202820282028102810280027f027f027e027d027c027b027a027a02790018,0x28402840284002c002c002c0283028302830025002400240024002300230023,0x2a002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a,0x28b028b028b028a02890289028802880287028702860286028602860285002b,0x3d003d003c003c003b003a0039003800370037003600350035003400330033,0x2980298029702960295029402930292029102910290028f028e028d028c003e,0x5600550055005400530052005100500050004f004e004e004d004c004c0299,0x60005f005f005e005d005d005c005b005b005a005900590058005800570057,0x29b029a029a0068006800670066006600650065006400630063006200610061,0x730073007202a202a202a102a102a102a002a0029f029f029e029e029d029c,0x7e007d007d007c007b007b007b007a00790078007800770076007600750074,0x820082008200820081008100810081008000800080007f007f007f007e007e,0x2a702a702a602a602a602a602a502a502a502a402a402a402a3008300830083,0x900090008f008e008d008d008c008c008c008b008a00890089008902a702a7,0x9a009900990098009700970096009600950095009400940093009300920091,0x2a800a600a500a400a400a300a200a100a0009f009e009d009c009c009b009b,0xb100b102b202b202b102b002af02af02ae02ad02ac02ac02ab02ab02aa02a9,0x2b300bb00ba00ba00b900b900b800b700b700b600b500b500b400b400b300b2,0xc502bb02bb02ba02ba02b902b902b802b802b702b702b602b602b502b402b3,0x2bf02be02be02bd02bd02bc02bc00c900c800c700c700c700c600c600c500c5,0x2c300d300d300d200d200d200d100d100d102c202c202c102c002c002c002bf,0xdb00db00db02c802c702c702c602c602c602c502c502c402c402c402c302c3,0x2cf02cf02ce02ce02cd02cc02cb02cb02cb02ca02ca02ca02c900dd00dd00dc,0x2d602d602d502d502d402d402d302d302d202d102d100e600e602d002d002cf,0x2e202e102e002df02de02de02dd02dc02db02db02da00f002d902d802d802d7,0x2ef02ee02ed02ec02eb02eb02ea02e902e802e802e702e602e502e402e302e3,0x2fd02fc02fb02fa02f902f802f702f602f502f502f402f302f202f102f002f0,0x30a030903080307030703060306030503040303030203010301030002ff02fe,0x31203120312031103100310030f030f030f030e030e030e030d030d030c030b,0x314031403140314031401270127012701270313031303130313031303130312,0x31a031903190319031803180318031703170316031503150315031503150314,0x3240323032203210320031f031f031e031e031e031d031d031c031b031a031a,0x32f032f032e032d032d032c032c032b032a0329032803270326032503250324,0x33a033a03390338033803370336033603350334033303320332033103300330,0x34403430342034103410340034003400340033f033e033e033d033c033c033b,0x35203510350034f034e034e034d034c034b034a034903490348034703460345,0x360035f035e035d035c035b035a035903580358035703570356035503540353,0x36a036903680368036703660366036503650364036303630362036203610361,0x370037003700370037001880188036f036f036f036e036e036d036d036c036b,0x372037203720372037203710371037103710370037003700370037003700370,0x37b037a03790379037803770377037603760375037503740374037403730372,0x38603850385038403840383038203810380037f037f037e037e037d037c037b,0x1a901a801a701a701a601a601a501a401a301a201a101a10388038803870386,0x38c038b038a038a038901b201b101b001af01af01ae01ad01ac01ab01aa01aa,0x39803970396039603950394039403930392039203910390038f038e038d038d,0x3a203a203a103a103a003a0039f039e039d039d039c039c039b039a039a0399,0x3ae03ad03ac03ab03ab03aa03a903a803a803a803a703a603a503a403a303a3,0x3b603b603b603b603b503b503b403b303b203b203b103b003b003b003af03af,0x3be03bd03bc03bc03bc03bb03bb03bb03ba03ba03ba03b903b903b803b703b7,0x3c403c403c303c303c303c203c203c103c003c003c003c003c003bf03be03be,0x3cd03cc03cb03cb03ca03ca03c903c903c803c803c703c603c603c503c503c5,0x3d903d903d803d703d603d503d403d403d303d303d203d103d003cf03cf03ce,0x3e603e603e503e503e403e403e303e203e103e003df03de03dd03dc03db03da,0x3f303f203f103f003ef03ef03ee03ed03ed03ec03eb03ea03e903e803e803e7,0x400040003ff03fe03fd03fd03fc03fb03fa03f903f803f703f603f603f503f4,0x40a040904080407040704060406040604050405040404030402040204010401,0x4110410040f040f040f040f040e040e040d040d040d040d040c040b040b040b,0x417041604160415041404140414041304130413041204120412041204110411,0x41f041f041f041e041e041d041c041c041b041b041a041a0419041904180418,0x429042904280428042704260425042504240423042304220421042004200420,0x43304320431043104300257042f042e042e042d042d042c042b042b042a042a,0x2640264043c043c043b043a0439043904380437043704360435043504340433]
def localHeights1 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs1 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_0 : ∀ i : Fin 32, refOK localPhase1 refs1 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_32 : ∀ i : Fin 32, refOK localPhase1 refs1 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_64 : ∀ i : Fin 32, refOK localPhase1 refs1 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_96 : ∀ i : Fin 32, refOK localPhase1 refs1 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_128 : ∀ i : Fin 32, refOK localPhase1 refs1 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_160 : ∀ i : Fin 32, refOK localPhase1 refs1 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_192 : ∀ i : Fin 32, refOK localPhase1 refs1 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_224 : ∀ i : Fin 32, refOK localPhase1 refs1 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_256 : ∀ i : Fin 32, refOK localPhase1 refs1 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_288 : ∀ i : Fin 32, refOK localPhase1 refs1 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_320 : ∀ i : Fin 32, refOK localPhase1 refs1 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_352 : ∀ i : Fin 32, refOK localPhase1 refs1 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_384 : ∀ i : Fin 32, refOK localPhase1 refs1 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_416 : ∀ i : Fin 32, refOK localPhase1 refs1 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_448 : ∀ i : Fin 32, refOK localPhase1 refs1 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_480 : ∀ i : Fin 32, refOK localPhase1 refs1 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_512 : ∀ i : Fin 32, refOK localPhase1 refs1 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_544 : ∀ i : Fin 32, refOK localPhase1 refs1 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_576 : ∀ i : Fin 32, refOK localPhase1 refs1 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_608 : ∀ i : Fin 32, refOK localPhase1 refs1 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_640 : ∀ i : Fin 32, refOK localPhase1 refs1 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_672 : ∀ i : Fin 32, refOK localPhase1 refs1 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_704 : ∀ i : Fin 32, refOK localPhase1 refs1 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_736 : ∀ i : Fin 32, refOK localPhase1 refs1 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_768 : ∀ i : Fin 32, refOK localPhase1 refs1 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_800 : ∀ i : Fin 32, refOK localPhase1 refs1 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_832 : ∀ i : Fin 32, refOK localPhase1 refs1 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_864 : ∀ i : Fin 32, refOK localPhase1 refs1 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_896 : ∀ i : Fin 32, refOK localPhase1 refs1 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_928 : ∀ i : Fin 32, refOK localPhase1 refs1 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_960 : ∀ i : Fin 32, refOK localPhase1 refs1 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_992 : ∀ i : Fin 32, refOK localPhase1 refs1 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
  by_cases h0 : i < 32
  · have hh := refChecked1_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked1_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked1_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked1_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked1_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked1_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked1_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked1_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked1_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked1_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked1_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked1_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked1_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked1_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked1_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked1_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked1_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked1_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked1_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked1_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked1_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked1_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked1_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked1_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked1_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked1_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked1_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked1_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked1_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked1_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked1_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨146,36,320,32⟩
def refs2 : Array ℕ := #[0x26e026d026c026c044104400440043f043e043e043d02670266026602650264,0x4490448044704470446044504440275027402730443027202710270026f0442,0x44d044d044d044c044c028002800280027e027e027c027c044b027a044a0279,0x45204520452045202840284045104510451028304500450044f044e044e044e,0x453045304530453045404540454045404540454045404540453045304530453,0x45a045a045a045a045904590459045804570457045704570456045604550453,0x463046204610460045f045f045e045e045d045d045d045c045c045c045b045b,0x46d046d0048046c046b046a046a046904680468046704670466046604650464,0x560055005500a700520052005104710471004f04700470004d046f046f046e,0x60005f005f005e005d005d005c005b005b005a005900590058005800570057,0x6a006900690068006800670066006600650065006400630063006200610061,0x4730473047200710071007000700070006f006f006e006e006d006d006c006b,0x47e047e047d047c047b047b047b047a04790479047804770476047604750474,0x4840483048304830483048204820482048204810481048104800480047f047e,0x28a028a02890289028904870486048604860486048604860485048404840484,0x48d048d048c048c048b048a048904890489045c045c0488045b045b028a028a,0x499049804970496049504950494049304920492049104910490048f048e048e,0x4a604a604a504a404a304a204a104a104a0049f049f049e049d049c049b049a,0x4b204b204b104b004af04ae04ad04ad04ac04ab04aa04aa04a904a904a804a7,0x4c004bf04be04be04bd04bc04bb04ba04b904b804b704b604b504b504b404b3,0x4c904c804c804c704c704c604c604c504c504c404c404c304c204c104c104c0,0x4cf04ce04ce04cd04cd04cc04cc04cc04cc04cb04cb04cb04ca04ca04c904c9,0x4d604d504d504d404d404d404d304d304d304d204d204d104d004d004d004cf,0x4dc04dc04dc04db04da04da04d904d904d904d804d804d704d704d704d604d6,0x4e504e504e404e404e304e204e104e104e104e004e004e004df04de04de04dd,0x4ee04ee04ed04ed04ec04ec04eb04eb04ea04e904e904e804e804e704e704e6,0x4fa04f904f804f704f604f604f504f404f304f304f204f204f104f004f004ef,0x508050705060505050405040503050205010501050004ff04fe04fd04fc04fb,0x516051505140513051205110510050f050e050e050d050c050b050a05090509,0x5230522052105200520051f051f051e051d051c051b051a051a051905180517,0x52b052b052b052a052905290528052805280527052705260525052505240524,0x52e052e052e052d052d052d052d052d052d052c052c052c052c052c052c052b,0x5340533053205320532053105310530052f052f052f052f052f052e052e052e,0x53f053e053d053c053b053b053a053905380538053705360536053505350534,0x54905490548054705470546054605450544054305420541054105400540053f,0x5540554055305520552055105500550054f054e054d054c054c054b054a054a,0x55d055d055c055b055b055a055a055a055a0559055805580557055605560555,0x56a0569056905680567056705660565056405630562056105600560055f055e,0x57605750574057305730572057205710570056f056e056e056d056d056c056b,0x580057f057f057e057d057c057c057b057b057b057a05790578057805770577,0x588058805870587058705860586058505850585058405840583058205820581,0x58a058a058a058a058a05890589058905890589058905880588058805880588,0x5930592059105910590058f058f058e058e058d058d058c058c058c058b058a,0x38603850385038403840383038203810380037f037f05960596059505940593,0x59c059b059a0599059801a6059701a401a301a201a101a10388038803870386,0x5aa05a905a805a805a705a705a605a505a405a305a205a105a0059f059e059d,0x5b405b405b305b305b205b105b105b005af05af05ae05ad05ad05ac05ab05ab,0x5c005bf05be05bd05bc05bc05bb05bb05ba05ba05b905b805b705b605b605b5,0x5c905c905c805c805c805c705c705c605c605c505c405c405c305c205c105c1,0x5d205d105d105d105d005d005d005cf05cf05ce05cd05cc05cb05cb05ca05c9,0x5d905d905d805d705d705d705d605d505d505d405d405d405d305d305d305d2,0x53a05df05de05de05de05dd05dd05dd05dc05dc05dc05db05db05da05da05d9,0x5e905e805e705e705e605e505e405e305e205e205e205e105e105e005e005e0,0x5f505f505f405f305f205f105f005ef05ee05ed05ec05eb05eb05ea05ea05e9,0x60206010600060005ff05ff05fe05fd05fc05fb05fa05fa05f905f805f705f6,0x60f060e060e060d060c060b060a060906090608060706070606060506040603,0x619061906180617061606160615061506140613061306120611061106100610,0x6220622062106210621062006200620061f061f061e061d061c061c061b061a,0x628062806270627062706260626062606250625062506250624062306230623,0x62f062e062d062d062d062c062c062c062c062b062b062b062a062a062a0629,0x639063806370636063606350634063306330633063206320632063106310630,0x64406430642064206410640063f063f063e063d063d063c063b063a063a04e1,0x64e064d064c064c064b064b064a064906490648064806470646064606450645,0x26402640656043c043b065506540654065306520652065106500650064f064e]
def localHeights2 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs2 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_0 : ∀ i : Fin 32, refOK localPhase2 refs2 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_32 : ∀ i : Fin 32, refOK localPhase2 refs2 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_64 : ∀ i : Fin 32, refOK localPhase2 refs2 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_96 : ∀ i : Fin 32, refOK localPhase2 refs2 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_128 : ∀ i : Fin 32, refOK localPhase2 refs2 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_160 : ∀ i : Fin 32, refOK localPhase2 refs2 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_192 : ∀ i : Fin 32, refOK localPhase2 refs2 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_224 : ∀ i : Fin 32, refOK localPhase2 refs2 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_256 : ∀ i : Fin 32, refOK localPhase2 refs2 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_288 : ∀ i : Fin 32, refOK localPhase2 refs2 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_320 : ∀ i : Fin 32, refOK localPhase2 refs2 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_352 : ∀ i : Fin 32, refOK localPhase2 refs2 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_384 : ∀ i : Fin 32, refOK localPhase2 refs2 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_416 : ∀ i : Fin 32, refOK localPhase2 refs2 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_448 : ∀ i : Fin 32, refOK localPhase2 refs2 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_480 : ∀ i : Fin 32, refOK localPhase2 refs2 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_512 : ∀ i : Fin 32, refOK localPhase2 refs2 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_544 : ∀ i : Fin 32, refOK localPhase2 refs2 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_576 : ∀ i : Fin 32, refOK localPhase2 refs2 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_608 : ∀ i : Fin 32, refOK localPhase2 refs2 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_640 : ∀ i : Fin 32, refOK localPhase2 refs2 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_672 : ∀ i : Fin 32, refOK localPhase2 refs2 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_704 : ∀ i : Fin 32, refOK localPhase2 refs2 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_736 : ∀ i : Fin 32, refOK localPhase2 refs2 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_768 : ∀ i : Fin 32, refOK localPhase2 refs2 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_800 : ∀ i : Fin 32, refOK localPhase2 refs2 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_832 : ∀ i : Fin 32, refOK localPhase2 refs2 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_864 : ∀ i : Fin 32, refOK localPhase2 refs2 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_896 : ∀ i : Fin 32, refOK localPhase2 refs2 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_928 : ∀ i : Fin 32, refOK localPhase2 refs2 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_960 : ∀ i : Fin 32, refOK localPhase2 refs2 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_992 : ∀ i : Fin 32, refOK localPhase2 refs2 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
  by_cases h0 : i < 32
  · have hh := refChecked2_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked2_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked2_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked2_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked2_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked2_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked2_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked2_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked2_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked2_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked2_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked2_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked2_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked2_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked2_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked2_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked2_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked2_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked2_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked2_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked2_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked2_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked2_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked2_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked2_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked2_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked2_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked2_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked2_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked2_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked2_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨182,37,320,32⟩
def refs3 : Array ℕ := #[0x442026d065a065a044106590440043f0658043e043d06570266026602650264,0x6600449065f0447065e04450445065d0275065c0443044302710271065b0442,0x666044d044d0665044c0664066402800663066306620662044b044b0661044a,0x4520452045204520452028404510451045104510450045004500667044e044e,0x453045304530453045304530453045304530453045304530453045304530453,0x28b028a028a028a02880288028804590286028602860457045704570668002a,0x3d003d003c003c003a003a0038003800370036003600340034003404880488,0x4a004a00480048004700450045004400430043004100410040003f003e0465,0x5600550055005400520052005100500050004f004e004e004d004c004c004b,0x60005f005f005e005d005d066a06690669005a005900590058005800570057,0x6760675067406730673067206710670066f066f066e066d066d066c066b066b,0x67f067f067e067d067d067c067c067c067b067b067a06790678067806770676,0x6880688047f0687068706860686047c06850685068406830683068206810680,0x68b068a068a068a068a02a302a302a302a30483048304830482048206890688,0x45a045a0288028802880288028702870287068c068c068c068b068b068b068b,0x48d048d068f068f048a048a0489068e068e068d068d045b045b045b045a045a,0x49904980497049604950495049304930492069104910491048f048f048e0690,0x4a604a604a504a404a404a2069204a104a0049f049f049e049d049c049b049a,0x4b2069304b104b004af04ae04ad04ad04ac04ab04aa04aa04a904a904a804a7,0x69904bf0698069804bc04bc069704b904b9069604b604b60695069504b40694,0x6a206a106a106a006a0069f069f069e069e069d069c069b069b069a069a0699,0x6a806a706a706a706a706a606a606a606a606a506a406a406a306a306a206a2,0x4d806ac06ab06ab06ab06aa06aa06aa04d504d504d506a906a906a906a806a8,0x6b406b306b306b306b206b106b106b006b006af06ae06ae06ae06ad06ad06ad,0x6bd06bd06bc06bc06bb06ba06b906b906b906b806b706b706b606b606b506b4,0x6c606c606c506c506c406c306c206c206c106c006c006bf06bf06be06be06bd,0x4fa04f904f704f704f606cb04f504f406ca06ca06c906c904f106c806c806c7,0x5080507050606cc050405040503050205010501050004ff04fe04fd04fc04fb,0x516051505140513051205110510050f050e050e050d050c050b050a05090509,0x5230522052105200520051f051f051e051d051c051b051a051a051905180517,0x52b052b052b052a052905290528052805280527052705260525052505240524,0x52f052f052f06cf06ce06ce06ce06ce06ce06cd06cd06cd06cd06cd06cd052b,0x6d306d206d106d105330533053306d006d006d006d00530053005300530052f,0x6df06de06dd06dc06db06da06da06d906d806d806d706d606d506d406d406d3,0x6ec06eb06ea06e906e806e706e706e606e606e506e406e306e206e106e006df,0x554055406f506f406f406f306f206f206f106f0054e06ef06ef06ee06ed06ed,0x6fa055d055c055b055b055a055a055a06f906f806f706f706f6055605560555,0x7030702070207010700070006ff056606fe06fd0562056206fc0560055f06fb,0x710070f070e070d070c070b070a070907080708070707070706070607050704,0x71b071a0719071907180718057d071707170716071507140713071207110710,0x5880588058805880588071f071f071e071d071d071d071d071c071c0583071b,0x58a058a058a058a058a05890589058905890589058905880588058805880588,0x5930592059105910590058f058f058e058e058d058d058c058c058c058b058a,0x38603850385038403840383038203810380037f037f05960596059505940593,0x59c0726059a059a059807250597072401a40723072201a10721038807200386,0x72705a905a805a805a705a705a705a505a405a305a205a105a0059f059e059e,0x72e072e072d072d05b205b1072c072b072a072a05ae05ad0729072805ab05ab,0x73907380737073707360736073507350734073407330732073107300730072f,0x74307430742074107410740073f073e073e073e073d073d073c073b073a073a,0x5d4074a074a074a074907490748074807470747074607450745074507440744,0x7510750074f074f074e074e074e074d074c074c074c074b074b074b05d505d5,0x759075807560757075607550755075507540754075407530752075107510751,0x7630762076107610760075f075e075e075d075d075d075c075c075b075b075a,0x5f505f505f405f305f205f105ef05ef0767076605ec0765076505ea07640763,0x60206010600060005ff05ff05fe05fd05fc05fb05fa05fa05f905f805f705f6,0x768060e060e060d060c060b060a060906090608060706070606060506040603,0x76c076c06170617076b076b06150615076a0613061307690611061106100610,0x7720772077107710771077007700770076f076f076e0404076d076d061a061a,0x778077807770777077707760776077607750775077507750774077307730773,0x77a04160416041607790779062e062e062e062e062d062d062d062c062c0411,0x780041f041f041e041e041e077f077f077e077e077d077c077c077c077b077b,0x788042904280428042707870786078607850784078407830782078107810781,0x43304320431043104300430078e078d078d078c078c078b078a078a07890789,0x26402640656043c043b065507920792065306520652079107900790078f0433]
def localHeights3 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs3 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_0 : ∀ i : Fin 32, refOK localPhase3 refs3 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_32 : ∀ i : Fin 32, refOK localPhase3 refs3 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_64 : ∀ i : Fin 32, refOK localPhase3 refs3 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_96 : ∀ i : Fin 32, refOK localPhase3 refs3 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_128 : ∀ i : Fin 32, refOK localPhase3 refs3 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_160 : ∀ i : Fin 32, refOK localPhase3 refs3 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_192 : ∀ i : Fin 32, refOK localPhase3 refs3 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_224 : ∀ i : Fin 32, refOK localPhase3 refs3 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_256 : ∀ i : Fin 32, refOK localPhase3 refs3 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_288 : ∀ i : Fin 32, refOK localPhase3 refs3 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_320 : ∀ i : Fin 32, refOK localPhase3 refs3 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_352 : ∀ i : Fin 32, refOK localPhase3 refs3 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_384 : ∀ i : Fin 32, refOK localPhase3 refs3 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_416 : ∀ i : Fin 32, refOK localPhase3 refs3 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_448 : ∀ i : Fin 32, refOK localPhase3 refs3 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_480 : ∀ i : Fin 32, refOK localPhase3 refs3 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_512 : ∀ i : Fin 32, refOK localPhase3 refs3 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_544 : ∀ i : Fin 32, refOK localPhase3 refs3 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_576 : ∀ i : Fin 32, refOK localPhase3 refs3 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_608 : ∀ i : Fin 32, refOK localPhase3 refs3 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_640 : ∀ i : Fin 32, refOK localPhase3 refs3 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_672 : ∀ i : Fin 32, refOK localPhase3 refs3 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_704 : ∀ i : Fin 32, refOK localPhase3 refs3 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_736 : ∀ i : Fin 32, refOK localPhase3 refs3 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_768 : ∀ i : Fin 32, refOK localPhase3 refs3 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_800 : ∀ i : Fin 32, refOK localPhase3 refs3 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_832 : ∀ i : Fin 32, refOK localPhase3 refs3 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_864 : ∀ i : Fin 32, refOK localPhase3 refs3 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_896 : ∀ i : Fin 32, refOK localPhase3 refs3 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_928 : ∀ i : Fin 32, refOK localPhase3 refs3 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_960 : ∀ i : Fin 32, refOK localPhase3 refs3 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_992 : ∀ i : Fin 32, refOK localPhase3 refs3 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
  by_cases h0 : i < 32
  · have hh := refChecked3_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked3_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked3_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked3_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked3_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked3_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked3_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked3_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked3_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked3_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked3_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked3_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked3_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked3_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked3_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked3_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked3_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked3_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked3_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked3_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked3_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked3_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked3_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked3_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked3_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked3_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked3_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked3_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked3_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked3_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked3_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨146,36,352,32⟩
def refs4 : Array ℕ := #[0x79e079d079c079c079b079a079a079907980798079707960795079507940793,0x7ad07ac07ab07ab07aa07a907a807a707a607a507a407a307a207a107a0079f,0x7b607b607b607b507b507b407b407b407b307b307b207b207b107b007af07ae,0x45604560456045604570457045804580458045907b907b9045a07b807b807b7,0x45504550455045507ba07ba07ba07ba07ba07ba07ba07ba0455045504550455,0x45a045a045a045a045904590459045804570457045704570456045604550455,0x7c107c007bf07be07bd07bd07bc07bc008c008c008c008a008a008a07bb045b,0x7cb07cb029607ca07c907c807c807c707c607c607c507c507c407c407c307c2,0x560055005500a700520052005104710471004f04700470004d046f046f07cc,0x60005f005f005e005d005d005c005b005b005a005900590058005800570057,0x6a006900690068006800670066006600650065006400630063006200610061,0x7cd0473047200710071007000700070006f006f006e006e006d006d006c006b,0x7d807d807d707d607d507d507d507d407d307d307d207d107d007d007cf07ce,0x48407dd07dd07dd07dd07dc07dc07dc07dc07db07db07db07da07da07d907d8,0x30028a02890289028904870486048604860486048604860485048404840484,0x7e307e307e207e207b407e107b507b507b507e007e007df07de07de00300030,0x7ef07ee07ed07ec07eb07eb07ea07e907e807e807e707e707e607e507e407e4,0x7fc07fc07fb07fa07f907f807f707f707f607f507f507f407f307f207f107f0,0x8050805080408040803080208010801080007ff079307930794079407fe07fd,0x8130812081108110810080f080e080d080c080b080a08090808080808070806,0x81c081b081b081a081a08190819081808180817081708160815081408140813,0x8220821082108200820081f081f081f081f081e081e081e081d081d081c081c,0x829082808280827082708270826082608260825082508240823082308230822,0x83008300830082f082e082e082d082d082d082c082c082b082b082b082a0829,0x83908380837083708360835083408340834083308330833041d083208320831,0x84308430842084108400840083f083f083e083d083d083c083c083b083b083a,0x850084f084e084d084c084b084a084908480848084708470846084508450844,0x85e085d085c085b085a085a0859085808570857085608550854085308520851,0x86c086b086a08690868086708660865086408640863086208610860085f085f,0x879087808770876087608750875087408730872087108700870086f086e086d,0x881088108810880087f087f087e087d087d087c087c087c087b087b087a087a,0x885088508850884088408840884088408840883088308820882088208820881,0x88c088b088a088a088a08890889088808870887088708870887088608860885,0x8960895089408930892089208910890088f088e03c203c203c2088d088d088c,0x8a008a0089f089e089e089d089d089c089b089a089908980898089708970896,0x8aa08aa08a908a808a808a70565056508a608a508a408a308a308a208a108a1,0x8b308b308b208b108b108b008b008b008b008af08ae08ae08ad08ac08ac08ab,0x8c008bf08bf08be08bd08bd08bc08bb08ba08b908b808b708b608b608b508b4,0x8cc08cb08ca08c908c908c808c808c708c608c508c408c408c308c308c208c1,0x8d608d508d508d408d308d208d208d108d108d108d008cf08ce08ce08cd08cd,0x589058908db08db08db08db08db08da08da08da08d908d908d808d708d708d7,0x58a058a058a058a058a05890589058905890589058905890589058905890589,0x37b037a037903790378058f058f058e058e058d058d058c058c058c058b058a,0x8de08dd08dd08dc08dc019a01990198019701960196037e037e037d037c037b,0x8eb08ea08e908e808e708e608e508e408e308e208e108e108e008e008df08de,0x8f808f708f608f608b008b008f508f408f308f208f108f008ef08ee08ed08ec,0x902090209010901090008ff08ff08fe08fd08fd08fc08fb08fb08fa08f908f9,0x90e090d090c090b090a090a0909090909080908090709060905090409040903,0x9170917091609160916091509150914091409130912091209110910090f090f,0x920091f091f091f091e091e091e091d091d091c091b091a0919091909180917,0x927092709260925092509240923092309230922092209220921092109210920,0x92e092e092d092d092d092c092c092c092b092a092a09290929092809280927,0x937093609350935093409340933093209310931093109300930092f092f092f,0x93f093f093e093d093c0866093b0868093a093a086b09390939093809380937,0x85608560857085709440944094309420941085c085e085e085f094008600861,0x94f094e094e094d094c094b094a094909490948094709460851094508530854,0x95a095a09590958095709570956095609550954095409530952095109500950,0x9630962096109610961096009600960095f095f095e095e095d095d095c095b,0x969096809670967096709660966096609650965096509650964096409640964,0x96f096e096d096d096d096c096c096c096c096b096b096b096a096a096a096a,0x978097809770976097609750974097309730973097209720972097109710970,0x98409830982098209810980097f097f097e097d097d097c097b097a097a0979,0x98e098d098c098c098b098b098a098909890988098809870986098609850985,0x7930793099909980997099609950994099309920992099109900990098f098e]
def localHeights4 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs4 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_0 : ∀ i : Fin 32, refOK localPhase4 refs4 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_32 : ∀ i : Fin 32, refOK localPhase4 refs4 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_64 : ∀ i : Fin 32, refOK localPhase4 refs4 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_96 : ∀ i : Fin 32, refOK localPhase4 refs4 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_128 : ∀ i : Fin 32, refOK localPhase4 refs4 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_160 : ∀ i : Fin 32, refOK localPhase4 refs4 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_192 : ∀ i : Fin 32, refOK localPhase4 refs4 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_224 : ∀ i : Fin 32, refOK localPhase4 refs4 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_256 : ∀ i : Fin 32, refOK localPhase4 refs4 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_288 : ∀ i : Fin 32, refOK localPhase4 refs4 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_320 : ∀ i : Fin 32, refOK localPhase4 refs4 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_352 : ∀ i : Fin 32, refOK localPhase4 refs4 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_384 : ∀ i : Fin 32, refOK localPhase4 refs4 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_416 : ∀ i : Fin 32, refOK localPhase4 refs4 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_448 : ∀ i : Fin 32, refOK localPhase4 refs4 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_480 : ∀ i : Fin 32, refOK localPhase4 refs4 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_512 : ∀ i : Fin 32, refOK localPhase4 refs4 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_544 : ∀ i : Fin 32, refOK localPhase4 refs4 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_576 : ∀ i : Fin 32, refOK localPhase4 refs4 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_608 : ∀ i : Fin 32, refOK localPhase4 refs4 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_640 : ∀ i : Fin 32, refOK localPhase4 refs4 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_672 : ∀ i : Fin 32, refOK localPhase4 refs4 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_704 : ∀ i : Fin 32, refOK localPhase4 refs4 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_736 : ∀ i : Fin 32, refOK localPhase4 refs4 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_768 : ∀ i : Fin 32, refOK localPhase4 refs4 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_800 : ∀ i : Fin 32, refOK localPhase4 refs4 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_832 : ∀ i : Fin 32, refOK localPhase4 refs4 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_864 : ∀ i : Fin 32, refOK localPhase4 refs4 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_896 : ∀ i : Fin 32, refOK localPhase4 refs4 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_928 : ∀ i : Fin 32, refOK localPhase4 refs4 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_960 : ∀ i : Fin 32, refOK localPhase4 refs4 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_992 : ∀ i : Fin 32, refOK localPhase4 refs4 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
  by_cases h0 : i < 32
  · have hh := refChecked4_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked4_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked4_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked4_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked4_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked4_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked4_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked4_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked4_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked4_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked4_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked4_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked4_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked4_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked4_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked4_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked4_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked4_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked4_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked4_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked4_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked4_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked4_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked4_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked4_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked4_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked4_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked4_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked4_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked4_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked4_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨146,36,384,16⟩
def refs5 : Array ℕ := #[0x9a209a109a009a0099f099e099e099d099c099c02a8099b099a099a02ab04aa,0x9ad046609ac09ac09ab09aa09a909a8046a09a709a6046c09a5046d09a409a3,0x9b009b009b009af09af008d008d008d008f008f07be07be009207c009ae0464,0x9b709b709b709b709b609b609b509b509b509b409b309b309b209b109b109b1,0x9b809b809b809b809b909b909b909b909b909b909b909b909b809b809b809b8,0x9ba09ba09ba09b209b409b409b409b509b609b609b609b609b709b709b809b8,0x9c309c209c109c009bf09bf09be09be09bd09bd09bd09bc09bc09bc09bb09bb,0x9ce09ce09cd09cc09cb09ca09ca09c909c809c809c709c709c609c609c509c4,0x9d909d809d809d709d609d609d509d409d409d309d209d209d109d009d009cf,0x60005f005f005e005d005d005c005b005b005a00590059005809db09da09da,0x6a006900690068006800670066006600650065006400630063006200610061,0x4730473047200710071007000700070006f006f006e006e006d006d006c006b,0x7d8047e047d047c047b047b047b047a04790479047804770476047604750474,0x48407dd07dd07dd07dd07dc07dc07dc07dc07db07db07db07da07da07d907d8,0x30028a02890289028904870486048604860486048604860485048404840484,0x7e307e307e207e207b407e107b507b507b507e007e007df07de07de00300030,0x7ef07ee07ed09de09dd09dd09dc07e907e807e807e707e707e607e507e407e4,0x9df07fc07fb07fa07f907f807f707f707f607f507f507f407f307f207f107f0,0x8050805080408040803080208010801080009e409e309e309e209e209e109e0,0x813081208110811081009ec09eb09ea09e909e809e709e609e5080808070806,0x81c09f109f109f009f009ef09ef09ee09ee09ed09ed08160815081408140813,0x9f609f509f509f409f409f309f309f309f309f209f2081e081d081d081c081c,0x82a09fa09fa09f909f909f909f809f809f809f709f7082408230823082309f6,0x9ff09ff09ff09fe09fd09fd09fc09fc09fc09fb09fb082b082b082b082a082a,0x83908390a050a050a040a030a020a020a020a010a010a010244083208320a00,0xa0d0a0d0a0c08420a0b0a0b0a0a0a0a0a090a080a080a070a070a060a06083a,0xa190a180a170a160a15084c0a140a130a120a120a110a110a100a0f0a0f0a0e,0xa280a270a260a250a240a240a230a220a210a200a1f0a1e0a1d0a1c0a1b0a1a,0xa360a350a340a330a320a310a300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a290a29,0xa430a420a410a400a400a3f0a3f0a3e0a3d0a3c0a3b0a3a0a3a0a390a380a37,0xa4b0a4b0a4b0a4a0a490a490a480a480a480a470a470a460a450a450a440a44,0xa4f0a4f0a4f0a4e0a4e0a4d0a4d0a4d0a4d0a4c0a4c0a4c0a4c0a4c0a4c0a4b,0xa560a550a540a540a540a530a530a520a510a500a500a500a500a4f0a4f0a4f,0xa5f0a5e0a5d0a5c0a5b0a5b0a5a0a590a580a5801e801e801e80a570a570a56,0xa690a690a680a670a670a660a660a650a640a630a620a610a610a600a600a5f,0xa740a7408b70a730a730a720a710a710a700a6f0a6e0a6d0a6d0a6c0a6b0a6a,0xa790a790a780a770a770a760a760a760a7608b108b208b208b308b408b40a75,0xa870a860a860a850a840a830a820a810a800a7f0a7e0a7d0a7c0a7c0a7b0a7a,0xa930a920a910a900a900a8f0a8f0a8e0a8d0a8c0a8b0a8a0a890a890a880a88,0x8d608d508d508d408d308d208d208d108d108d108d008d00a950a950a940a94,0x588058805870587058708db08db08da08da08da08d908d908d808d708d708d7,0x372071e071e071e071e071f071f071f071f071f071f05880588058805880588,0xa9d0a9c0a9b0a9b0a9a0a990a99018d018d0a980a980a970a970a970a960372,0xaa80aa70aa70aa60aa60aa50aa40aa30aa20aa10aa10aa00aa00a9f0a9e0a9d,0xab50ab40ab30ab20ab10ab00aaf0aae0aad0aac0aab0aab0aaa0aaa0aa90aa8,0xac006f806f906f9055a055a0abf0abe0abd0abc0abb0aba0ab90ab80ab70ab6,0xaca0aca0ac90ac90ac80ac70ac70ac60ac50ac50ac40ac30ac30ac20ac10ac1,0xad60ad50ad40ad30ad20ad20ad10ad10ad00ad00acf0ace0acd0acc0acc0acb,0xadf0adf0ade0ade0ade0add0add0adc0adc0adb0ada0ada0ad90ad80ad70ad7,0xae80ae70ae70ae70ae60ae60ae60ae50ae50ae40ae30ae20ae10ae10ae00adf,0xaee0aee0aed0aec0aec0aec0aeb0aeb0aeb0aea0aea0aea0ae90ae90ae90ae8,0xaf50af50af40af40af40af30af30af20af10af10af10af00af00aef0aef0aee,0xafe0afd0afc0afc0afb0afb0afa0af90af80af80af80af70af70af60af60af6,0xb06050d050e0b05050f05100b040b030b020b020b010b000b000aff0aff0afe,0xb0e0b0e0b0d0501050305030504050506cc0b0c0b0b0b0b0b0a0b090b080b07,0xb1b0b1a0b1a0b190b180b170b160b150b150b140b130b130b120b110b100b0f,0xb260b260b250b240b230b220b210b210b200b1f0b1f0b1e0b1d0b1d0b1c0b1c,0xb2e0b2e0b2d0b2d0b2d0b2c0b2c0b2c0b2b0b2b0b2a0b2a0b290b290b280b27,0xb330b330b320b320b320b310b310b310b300b300b300b300b2f0b2f0b2f0b2f,0xb390b390b380b370b370b360b360b360b360b350b350b350b340b340b340b34,0xb420b420b410b400b400b3f0b3e0b3d0b3d0b3d0b3c0b3c0b3c0b3b0b3b0b3a,0xb4d0b4c0b4b0b4b0b4a0b490b480b480b470b460b460b450b440b430b4300e0,0xb570b560b550b550b540b540b530b520b520b510b510b500b4f0b4f0b4e0b4e,0x4aa04aa0b6004ac0b5f0b5e0b5d0b5d0b5c0b5b0b5b0b5a0b590b590b580b57]
def localHeights5 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs5 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_0 : ∀ i : Fin 32, refOK localPhase5 refs5 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_32 : ∀ i : Fin 32, refOK localPhase5 refs5 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_64 : ∀ i : Fin 32, refOK localPhase5 refs5 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_96 : ∀ i : Fin 32, refOK localPhase5 refs5 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_128 : ∀ i : Fin 32, refOK localPhase5 refs5 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_160 : ∀ i : Fin 32, refOK localPhase5 refs5 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_192 : ∀ i : Fin 32, refOK localPhase5 refs5 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_224 : ∀ i : Fin 32, refOK localPhase5 refs5 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_256 : ∀ i : Fin 32, refOK localPhase5 refs5 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_288 : ∀ i : Fin 32, refOK localPhase5 refs5 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_320 : ∀ i : Fin 32, refOK localPhase5 refs5 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_352 : ∀ i : Fin 32, refOK localPhase5 refs5 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_384 : ∀ i : Fin 32, refOK localPhase5 refs5 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_416 : ∀ i : Fin 32, refOK localPhase5 refs5 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_448 : ∀ i : Fin 32, refOK localPhase5 refs5 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_480 : ∀ i : Fin 32, refOK localPhase5 refs5 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_512 : ∀ i : Fin 32, refOK localPhase5 refs5 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_544 : ∀ i : Fin 32, refOK localPhase5 refs5 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_576 : ∀ i : Fin 32, refOK localPhase5 refs5 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_608 : ∀ i : Fin 32, refOK localPhase5 refs5 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_640 : ∀ i : Fin 32, refOK localPhase5 refs5 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_672 : ∀ i : Fin 32, refOK localPhase5 refs5 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_704 : ∀ i : Fin 32, refOK localPhase5 refs5 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_736 : ∀ i : Fin 32, refOK localPhase5 refs5 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_768 : ∀ i : Fin 32, refOK localPhase5 refs5 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_800 : ∀ i : Fin 32, refOK localPhase5 refs5 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_832 : ∀ i : Fin 32, refOK localPhase5 refs5 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_864 : ∀ i : Fin 32, refOK localPhase5 refs5 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_896 : ∀ i : Fin 32, refOK localPhase5 refs5 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_928 : ∀ i : Fin 32, refOK localPhase5 refs5 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_960 : ∀ i : Fin 32, refOK localPhase5 refs5 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_992 : ∀ i : Fin 32, refOK localPhase5 refs5 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
  by_cases h0 : i < 32
  · have hh := refChecked5_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked5_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked5_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked5_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked5_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked5_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked5_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked5_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked5_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked5_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked5_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked5_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked5_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked5_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked5_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked5_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked5_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked5_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked5_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked5_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked5_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked5_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked5_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked5_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked5_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked5_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked5_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked5_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked5_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked5_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked5_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨182,37,352,32⟩
def refs6 : Array ℕ := #[0x79f079d0b630b63079b0b62079a07990b610798079707fd0795079507940793,0xb6a07ad0b6907ab0b6807a907a90b6707a70b6607a407a407a20b650b64079f,0xb6d07b607b60b6c07b507e107e107b407e207e20b6b0b6b07b107b107e607af,0x45604560456045604560457045804580458045807b907b907b90b6e07b807b7,0x455045504550455045504550455045504550455045504550455045504550455,0x28b028a028a028a028802880288045902860286028604570457045706680668,0xb740b740b730b730b720b720b710b710b700b6f0b6f008b008b008b00890488,0x298029802960296029502930293029202910291028f028f028e028d028c07c3,0x5600550055005400520052005100500050004f004e004e004d004c004c0299,0x60005f005f005e005d005d066a06690669005a005900590058005800570057,0x6760675067406730673067206710670066f066f066e066d066d066c066b066b,0xb75067f067e067d067d067c067c067c067b067b067a06790678067806770676,0xb7e0b7e07d90b7d0b7d0b7c0b7c07d60b7b0b7b0b7a0b790b790b780b770b76,0x68b0485048504850485048404840484048407dd07dd07dd07dc07dc0b7f0b7e,0x44f045a0288028802880288028702870287068c068c068c068b068b068b068b,0x7e307e30b800b8007e107e107b50b6c0b6c07b607b607de07de07de044f044f,0x7ef07ee07ed07ec07eb07eb07e907e907e80b8207e707e707e507e507e40b81,0x7fc07fc07fb07fa07fa07f80b8307f707f607f507f507f407f307f207f107f0,0x8050b84080408040803080208010801080007ff079307930794079407fe07fd,0xb8a08120b890b8909ec080f0b88080c080c0b87080908090b860b8608070b85,0xb930b920b920b910b910b900b900b8f0b8f0b8e0b8d0b8c0b8c0b8b0b8b0b8a,0xb990b980b980b980b980b970b970b970b970b960b950b950b940b940b930b93,0xb9d0b9d0b9c0b9c0b9c0829082908290828082808280b9b0b9b0b9b0b9a0b99,0x77f0ba50ba50ba50ba40ba30ba30ba20ba20ba10ba00ba00ba00b9f0b9f0b9e,0xbaf0bae0bad0bad0bac0bab0baa0baa0baa0ba90ba80ba80ba70ba70ba6077f,0xbb90bb90bb80bb70bb60bb50bb40bb40bb30bb20bb20bb10bb10bb00bb00baf,0x850084f084d084d084c0bbe084a08490bbd0bbd0bbc0bbc08460bbb0bbb0bba,0x85e085d085c0bbf085a085a0859085808570857085608550854085308520851,0x86c086b086a08690868086708660865086408640863086208610860085f085f,0x879087808770876087608750875087408730872087108700870086f086e086d,0x881088108810880087f087f087e087d087d087c087c087c087b087b087a087a,0xbc20bc20bc20bc2088508850885088508850bc10bc10bc00bc00bc00bc00881,0xbc70bc60bc50bc5088b0bc40bc40bc30bc30bc30bc308880888088808880bc2,0xbd20bd10bd00bcf0bce0bcd0bcd0bcc0bcb0bca0bc90bc90bc8075307530bc7,0xbdf0bde0bdd0bdc0bdb0bda0bda0bd90bd90bd80bd70bd60bd50bd40bd30bd2,0x8aa08aa0be80be70be70be60be50be50be40be308a50be20be20be10be00be0,0xbeb08b308b208b108b108b008b008b008f608f70bea0bea0be908ac08ac08ab,0xbf50bf40bf40bf30bf20bf20bf108bc0bf00bef08b80bee0bed08b608b50bec,0xc020c010c000bff0bfe0bfd0bfc0bfb0bfa0bfa0bf90bf90bf80bf80bf70bf6,0x8d80c0c0c0b0c0b0c0a0c0a08d30c090c090c080c070c060c050c040c030c02,0x589058905890589058905890589058a0c0e0c0e0c0e0c0e0c0d0c0d08d808d8,0x58a058a058a058a058a05890589058905890589058905890589058905890589,0x37b037a037903790378058f058f058e058e058d058d058c058c058c058b058a,0x8de08dd08dd08dc08dc019a01990198019701960196037e037e037d037c037b,0x8eb0c1508e908e908e70c1408e50c1308e40c120c1108e10c1008e00c0f08de,0xc1608f708f608f608b008b008b008f408f308f208f108f008ef08ee08ed08ed,0xc1d0c1d0c1c0c1c090008ff0c1b0c1a0c190c1908fc08fb0c180c1708f908f9,0xc280c270c260c260c250c250c240c240c230c230c220c210c200c1f0c1f0c1e,0xc320c320c310c300c300c2f0c2e0c2d0c2d0c2d0c2c0c2c0c2b0c2a0c290c29,0x9220c390c390c390c380c380c370c370c360c360c350c340c340c340c330c33,0xc3f0c3e0c3d0c3d0c3c0c3b0c3b0c3b0c3a0c3a0c3a09240924092409230923,0xc450c450c430c440c430c420c420c420c4106d406d406d40c400c3f0c3f0c3f,0xc4d08710c4c0c4c0c4b0c4b0c4a0c4a0c490c490c490c480c480c470c470c46,0x93f093f093e093d093c086608680868086a086a086b086d086d09380c4e0c4d,0x85608560857085709440944094309420941085c085e085e085f094008600861,0xc4f094e094e094d094c094b094a094909490948094709460851094508530854,0xc530c53095809580c520c52095609560c51095409540c500952095109500950,0xc5b0c5a0c590c590c590c580c580c580c570c570c560c560c550c550c54095b,0x96b0c600c5f0c5f0c5f0c5e0c5e0c5e0c5d0c5d0c5d0c5d0c5c0c5c0c5c0c5c,0xc630c620c620c620c610c61096e096e096e096e096d096d096d096c096c096c,0xc690c690c690c680c680c6806b406b40c670c670c660c650c650c650c640c64,0xc740c740c730c730c720c710c700c700c6f0c6e0c6e0c6d0c6c0c6b0c6b0c6a,0xc7e0c7d0c7c0c7c0c7b0c7b0c7a0c790c790c780c780c770c760c760c750c75,0x793079309990998099709960c830c820993099209920c810c800c800c7f0c7e]
def localHeights6 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs6 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0 : ∀ i : Fin 32, refOK localPhase6 refs6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32 : ∀ i : Fin 32, refOK localPhase6 refs6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64 : ∀ i : Fin 32, refOK localPhase6 refs6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96 : ∀ i : Fin 32, refOK localPhase6 refs6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128 : ∀ i : Fin 32, refOK localPhase6 refs6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160 : ∀ i : Fin 32, refOK localPhase6 refs6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192 : ∀ i : Fin 32, refOK localPhase6 refs6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224 : ∀ i : Fin 32, refOK localPhase6 refs6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256 : ∀ i : Fin 32, refOK localPhase6 refs6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288 : ∀ i : Fin 32, refOK localPhase6 refs6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320 : ∀ i : Fin 32, refOK localPhase6 refs6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352 : ∀ i : Fin 32, refOK localPhase6 refs6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384 : ∀ i : Fin 32, refOK localPhase6 refs6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416 : ∀ i : Fin 32, refOK localPhase6 refs6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448 : ∀ i : Fin 32, refOK localPhase6 refs6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480 : ∀ i : Fin 32, refOK localPhase6 refs6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512 : ∀ i : Fin 32, refOK localPhase6 refs6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544 : ∀ i : Fin 32, refOK localPhase6 refs6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576 : ∀ i : Fin 32, refOK localPhase6 refs6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608 : ∀ i : Fin 32, refOK localPhase6 refs6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640 : ∀ i : Fin 32, refOK localPhase6 refs6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672 : ∀ i : Fin 32, refOK localPhase6 refs6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704 : ∀ i : Fin 32, refOK localPhase6 refs6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736 : ∀ i : Fin 32, refOK localPhase6 refs6 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨182,37,384,16⟩
def refs7 : Array ℕ := #[0x9a309a10c860c86099f0c85099e099d0c84099c02a802a9099a099a02ab04aa,0xc8c09ad0c8b09ac0c8a09aa09aa0c8909a80c8809a609a609a509a50c8709a3,0xc9009b009b00c8f09af0c8e0c8e008d008e008e009000900092009200930c8d,0x9b709b709b709b709b709b609b509b509b509b509b309b309b30c9109b109b1,0x9b809b809b809b809b809b809b809b809b809b809b809b809b809b809b809b8,0x870c960c960c950c940c940c9409b40c930c930c9309b609b609b60c920c92,0xc9d0c9d0c9c0c9c0c9b0c9b0c9a0c9a0c990c980c980c970c970c9700880088,0xca60ca609cd09cd0ca50ca40ca40ca30ca20ca20ca10ca10ca00c9f0c9e09c5,0x9d909d809d80cab09d609d609d50caa0caa09d30ca90ca909d10ca80ca80ca7,0x60005f005f005e005d005d066a06690669005a00590059005809db09da09da,0x6760675067406730673067206710670066f066f066e066d066d066c066b066b,0x67f067f067e067d067d067c067c067c067b067b067a06790678067806770676,0xb7e0688047f0687068706860686047c06850685068406830683068206810680,0x68b0485048504850485048404840484048407dd07dd07dd07dc07dc0b7f0b7e,0x44f045a0288028802880288028702870287068c068c068c068b068b068b068b,0x7e307e30b800b8007e107e107b50b6c0b6c07b607b607de07de07de044f044f,0x7ef07ee07ed09de09dd09dd0cac07e907e80b8207e707e707e507e507e40b81,0x9df07fc07fb07fa07fa07f80b8307f707f607f507f507f407f307f207f107f0,0x8050b84080408040803080208010801080009e409e309e309e209e209e109e0,0xb8a08120b890b8909ec09ec0caf09e909e90cae09e609e60cad0b8608070b85,0xb930cb50cb50cb40cb40cb30cb30cb20cb20cb10cb00b8c0b8c0b8b0b8b0b8a,0xb9a0cb90cb90cb90cb90cb80cb80cb80cb80cb70cb60b950b940b940b930b93,0x82c082c082b082b082b082a082a082a09fa09fa09fa0b9b0b9b0b9b0b9a0b9a,0x41c0cbf0cbf0cbf0cbe0cbd0cbd0cbc0cbc0cbb0cba0ba00ba00b9f0b9f0b9f,0xbaf0baf0cc60cc60cc50cc40cc30cc30cc30cc20cc10cc10cc00ba70ba6041c,0xccf0ccf0cce0bb80ccd0ccc0ccb0ccb0cca0cc90cc90cc80cc80cc70cc70baf,0xa190a180a160a160a150cd40a140a130cd30cd30cd20cd20a100cd10cd10cd0,0xa280a270a260cd50a240a240a230a220a210a200a1f0a1e0a1d0a1c0a1b0a1a,0xa360a350a340a330a320a310a300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a290a29,0xa430a420a410a400a400a3f0a3f0a3e0a3d0a3c0a3b0a3a0a3a0a390a380a37,0xa4b0a4b0a4b0a4a0a490a490a480a480a480a470a470a460a450a450a440a44,0xa500a500a500a500a4f08860886088608860cd60cd60cd60cd60cd60cd60a4b,0xcdc0cdb0cda0cda0a550a550a550cd90cd90cd80cd80cd70cd70cd70cd70a50,0xce50ce40ce30ce20ce10ce00ce00cdf0cde0cde0cdd0cdd01e701e601e60cdc,0xcf20cf10cf00cef0cee0ced0ced0cec0cec0ceb0cea0ce90ce80ce70ce60ce5,0xa740a740cfc0cfb0cfb0cfa0cf90cf90cf80cf70a6f0cf60cf60cf50cf40cf3,0xd010a790a780a770a770a760a760a760d000cff0cfe0cfe0cfd08b408b40a75,0xd0b0d0a0d0a0d090d080d070d060a820d050d040a7e0a7e0d030a7c0a7b0d02,0xd190d180d170d160d150d140d130d120d110d110d100d0f0d0e0d0e0d0d0d0c,0x8d80c0c0c0b0c0b0c0a0c0a08d30c090c090c080c070d1d0d1c0d1b0d1a0d19,0x588058805880588058805890589058a0c0e0c0e0c0e0c0e0c0d0c0d08d808d8,0x372071e071e071e071e071f071f071f071f071f071f05880588058805880588,0xa9d0a9c0a9b0a9b0a9a0a990a99018d018d0a980a980a970a970a970a960372,0xaa80aa70aa70aa60aa60aa50aa40aa30aa20aa10aa10aa00aa00a9f0a9e0a9d,0xab50d230ab30ab30ab10ab10aaf0d220aae0d210d200aab0d1f0aaa0d1e0aa8,0xd2406f806f906f9055a055a055a0abe0abd0abc0abb0aba0ab90ab80ab70ab7,0xd2b0d2b0d2a0d2a0ac80ac70d290d280d270d270ac40ac30d260d250ac10ac1,0xd360d350d340d340d330d330d320d320d310d310d300d2f0d2e0d2d0d2d0d2c,0xd400d400d3f0d3e0d3e0d3d0d3c0d3b0d3b0d3b0d3a0d3a0d390d380d370d37,0xd470d470d470d470d460d460d450d450d440d440d430d420d420d420d410d41,0xd4e0d4d0d4c0d4b0d4a0d4a0d4a0d4a0d490d490d490aec0aec0aec0aeb0d48,0xd540d5401310d5301310d520d520d510d500d500d500d500d4f0d4e0d4e0d4e,0xd5c051b0d5b0d5b0d5a0d5a0d590d590d580d580d580d570d570d560d560d55,0xb06050d050e0b05050f05100b030b030d5e0d5e0b010d5d0d5d0aff05190d5c,0xb0e0b0e0b0d0501050305030504050506cc0b0c0b0b0b0b0b0a0b090b080b07,0xd5f0b1a0b1a0b190b180b170b160b150b150b140b130b130b120b110b100b0f,0xd640d640b240b240d630d620b210b210d610b1f0b1f0d600b1d0b1d0b1c0b1c,0xd6a0d6a0d690d690d690d680d680d680d670d670d660d660d650d650b270b27,0xb350b350d6e0d6e0d6e0d6d0d6d0d6d0d6c0d6c0d6c0d6c0d6b0d6b0d6b0d6b,0xd720d720d720d710d700d700d6f0d6f0d6f0d6f0b370b370b370b360b360b36,0xd780d780d7800de00de00de0d770d770d760d760d750d740d740d740d730d73,0xd830d830d820d820d810d800d7f0d7f0d7e0d7d0d7d0d7c0d7b0d7a0d7a0d79,0xd8d0d8c0d8b0d8b0d8a0d8a0d890d880d880d870d870d860d850d850d840d84,0x4aa04aa0b6004ac0b5f0b5e0d910d910b5c0b5b0b5b0d900d8f0d8f0d8e0d8d]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
private theorem child1 : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 7 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 7 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c3]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((352:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((320:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((320:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((304:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((304:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((304:ℝ)*(Real.pi/1024)) ((320:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((320:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((182:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w

namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section
def localGridPartB : Grid := ⟨1024,32,32,24,1024⟩
def localCapsPartB : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRowsPartB : ℕ → Array ℕ
  | 0 => #[0x3f1d00,0x401d00,0xe000e401d01,0x1a0019401d02,0x2e002e411d03,0x360036411d04,0x450044421d05,0x4d004b421d06,0x590058431d07,0x61005e431d08,0x6c0069441d09,0x740070441d0a,0x770074451d0a,0x7f007b451e0b,0x860081451e0c,0x890084461e0c,0x91008b461e0d,0x94008e471e0d,0x9b0094471e0e,0xa2009a471e0f,0xa5009d481e0f,0xac00a3481e10,0xae00a5491e10,0xb500ab491e11,0xbf00b34a1e12,0xc600b94a1e13,0xc800bb4b1e13,0xcf00c14b1e14,0xd100c34c1e14,0xd800c94c1e15,0xda00cb4d1e15,0xe200d04d1e16,0xeb00d74e1e17,0xf400de4f1e18,0xfd00e5501e19,0x10600ec511e1a,0x10e00f2521e1b,0x11600f7521e1c,0x11700f8531e1c,0x11f00fd531e1d,0x12000fe541e1d,0x1270102541e1e,0x1290104551e1e,0x1300108551e1f,0x1320109561e1f,0x132010a551f1f,0x12a0106551f1e,0x1290105541f1e,0x1220100541f1d,0x12000ff531f1d,0x11700f9521f1c,0x10e00f3511f1b,0x10500ec501f1a,0xfc00e54f1f19,0xf300de4e1f18,0xea00d74d1f17,0xe300d24d1f16,0xe100d04c1f16,0xd900ca4c1f15,0xd700c84b1f15,0xd000c24b1f14,0xce00c04a1f14,0xc700ba4a1f13,0xbd00b2491f12]
  | 1 => #[0xb400aa481f11,0xaa00a1471f10,0xa3009b471f0f,0x980092461f0e,0x91008c461f0d,0x8e0088451f0d,0x870082451f0c,0x7c0078441f0b,0x750071441f0a,0x690066431e09,0x61005f431e08,0x550053421e07,0x4d004c421e06,0x3f003e411e05,0x370036411e04,0x2f002e411e03,0x1a0019401e02,0xe000e401e01,0x401e00,0x3f1e00,0x3f1e01,0x3f1e02,0x3e1e03,0x200013e1e04,0x1700163e1e05,0x2800273e1e06,0x3600343e1e07,0x41003f3e1e08,0x4c00493e1e09,0x5600523e1e0a,0x60005c3e1e0b,0x6900643e1e0c,0x72006c3e1e0d,0x7b00753e1e0e,0x84007c3e1e0f,0x9100893f1e10,0x9900903f1e11,0xa200973f1e12,0xa6009b401e12,0xae00a2401e13,0xb600a9401e14,0xc000b2411e15,0xc800b8411e16,0xd200c0421e17,0xdc00c8431e18,0xe400ce431e19,0xe600d0441e19,0xe500ce441d19,0xec00d4441d1a,0xee00d6451d1a,0xf600db451d1b,0xf800dd461d1b,0xff00e2461d1c,0x10100e4471d1c,0x10900e9471d1d,0x10b00ea481d1d,0x10c00ec491d1d,0x11400f1491d1e,0x11600f24a1d1e,0x11700f44b1d1e,0x11f00f84b1d1f,0x12100fa4c1d1f,0x12200fb4d1d1f,0x12400fc4e1d1f]
  | 2 => #[0x12400fb4f1c1f,0x12500fc501c1f,0x11e00f8501c1e,0x11700f4501c1d,0x11800f5511c1d,0x11100f1511c1c,0x10a00ec511c1b,0x10800eb501c1b,0x10100e6501c1a,0xfa00e1501c19,0xf900df501b19,0xf200da501b18,0xf000d94f1b18,0xe900d44f1b17,0xe200cf4f1b16,0xd900c84e1b15,0xd300c34e1b14,0xd100c14d1b14,0xca00bc4d1b13,0xc100b44c1b12,0xba00af4c1b11,0xb800ad4b1b11,0xb100a74b1b10,0xa8009f4a1b0f,0xa1009a4a1b0e,0x9e0097491b0e,0x970090491a0d,0x90008b491a0c,0x8d0088481a0c,0x870082481a0b,0x84007f471a0b,0x7d0079471a0a,0x73006f461a09,0x680066451a08,0x620060451a07,0x560055441a06,0x50004f441a05,0x4a0049431a05,0x440043431a04,0x360036421a03,0x260026411a02,0x200020411a01,0x401a00,0x401900,0x3f1900,0x3e1900,0x3e1901,0x3d1902,0x3c1903,0x3c1904,0x3b1905,0x3a1906,0x391907,0x40003391908,0xa0007381909,0x10000b38190a,0x8000637180a,0xd000937180b,0x1c001737180c,0x12000c36180c,0x24001e36180d,0x38003236180e,0x2b002535180e,0x3e003735180f]
  | 3 => #[0x4e0045351810,0x53004a341811,0x600056341812,0x6c0060341813,0x66005a331813,0x700062331714,0x7b006c331715,0x860075331716,0x90007e331717,0x9a0086331718,0xa3008e331719,0xad009533171a,0xb6009c33171b,0xb4009933161b,0xc100a334161c,0xca00aa34161d,0xcd00ad35161d,0xd600b335161e,0xd900b536161e,0xdc00b837161e,0xe200ba37151f,0xe500bc38151f,0xe900bf39151f,0xec00c13a151f,0xee00c43b151f,0xf100c63c151f,0xef00c23c141f,0xf200c53d141f,0xed00c33e141e,0xf000c53f141e,0xe900c13f141d,0xec00c340141d,0xee00c541141d,0xe400bd41131c,0xe600bf42131c,0xdf00bb42131b,0xda00b843131a,0xd300b4431319,0xd500b6441319,0xce00b2441318,0xcc00ae441218,0xc500aa441217,0xc700ac451217,0xc100a8451216,0xba00a3451215,0xb3009f451214,0xac009a451213,0xa60095451212,0x9f0090451211,0x9d008e451111,0x970089451110,0x90008445110f,0x8a007f45110e,0x83007a45110d,0x7d007545110c,0x73006c44110b,0x6c006744110a,0x6b006644100a,0x650060441009,0x5f005b441008,0x540051431007,0x4d004b431006,0x480045421006,0x41003f421005]
  | 4 => #[0x3b003a421004,0x350034421003,0x2c002b411003,0x250025411002,0x200020410f01,0xd000c400f01,0x400f00,0x3f0f00,0x3e0f00,0x3e0f01,0x3d0f02,0x3d0f03,0x3c0f04,0x3b0f04,0x3b0e05,0x3a0e06,0x390e07,0x390e08,0x380e08,0x380e09,0x370e0a,0x360e0b,0x360e0c,0x350e0c,0x350d0d,0x340d0d,0x340d0e,0x340d0f,0x330d0f,0x330d10,0x320d10,0x20000320d11,0x17000c310d12,0x2b001c310c13,0x17000b300c13,0x320022300c14,0x2200142f0c14,0x3800262f0c15,0x3f002b2e0c16,0x4e00382e0c17,0x4500302d0c17,0x54003c2d0c18,0x4c00342c0c18,0x45002d2c0b18,0x5400392c0b19,0x5a003c2b0b1a,0x5f00402a0b1b,0x6c00492a0b1c,0x6500412a0a1c,0x5e003b290a1c,0x6b0044290a1d,0x700047280a1e,0x74004628091f,0x7a004a29091f,0x72004129081f,0x7800452a081f,0x7d00492b081f,0x7300442b081e,0x7900482c081e,0x71003e2c071e,0x7600432d071e,0x6d003d2d071d,0x7300422e071d,0x6f00412f071c]
  | 5 => #[0x6b004030071b,0x63003630061b,0x69003b31061b,0x60003531061a,0x67003a32061a,0x5d0035320619,0x64003a330619,0x5a0035330618,0x61003a340618,0x570030350517,0x560031360516,0x4c002b360515,0x540031370515,0x4b002c370514,0x530032380514,0x4a002d380513,0x420025390412,0x4200273a0411,0x3900213a0410,0x3a00243b040f,0x30001d3b040e,0x3300213c040d,0x28001a3c040c,0x3600253d040c,0x2600173d030b,0x1a000f3d030a,0x2300173e0309,0x18000f3e0308,0x3e0307,0x1900133f0306,0xc00083f0305,0x3f0204,0x3f0203,0x3f0202,0x3f0201,0x3f0200,0x3f0101,0x3f0102,0x3f0103,0x3f0104,0x3e0105,0x3e0106,0x3e0107,0x3d0007,0x3d0008,0x3d0009,0x3d000a,0x3c000a,0x3c000b,0x3b000c,0x3b000d,0x3a000e,0x3a000f,0x390010,0x380011,0x380012,0x370012,0x370013,0x360014,0x350015,0x350016,0x340016,0x340017,0x330017]
  | 6 => #[0x320018,0x310019,0x30001a,0x2f001b,0x2e011b,0x2e011c,0x2d011c,0x2d011d,0x2c011d,0x2b011d,0x2b011e,0x2b021e,0x2a021e,0x29021f,0x28021f,0x28031f,0x2f000c28041f,0x15000328041e,0x28041d,0x5000029041d,0x16000429051c,0x2b000d2a051c,0x500002a051b,0x24000a2b051b,0x2b051a,0x2b0519,0x1b00082c0619,0x2c0618,0x1100032d0618,0x2d0617,0x2e0616,0x2e0615,0x2f0615,0x2f0714,0x300714,0x300713,0x310712,0x320711,0x320710,0x33070f,0x33080f,0x34080e,0x35080d,0x35080c,0x36080c,0x37080b,0x37080a,0x38080a,0x380809,0x390809,0x390808,0x3a0907,0x3a0906,0x3b0906,0x3b0905,0x3c0905,0x3c0904,0x3d0903,0x3d0902,0x3e0902,0x3e0901,0x3e0a00,0x3f0a00,0x400a00]
  | 7 => #[0xc000c400a01,0x240024410a02,0x2a0029410a03,0x380037420a04,0x3e003c420a05,0x450042420b06,0x51004c430b07,0x560051430b08,0x5c0056430b09,0x63005b430b0a,0x6d0063440b0b,0x730068440b0c,0x74006a440c0c,0x7a006e440c0d,0x800072440c0e,0x860077440c0f,0x8d007b440c10,0x93007f440c11,0x990082440c12,0x9f0086440c13,0xa1008a440d13,0xa8008d440d14,0xa5008b430d14,0xab008f430d15,0xb20092430d16,0xb80095430d17,0xb60093420d17,0xbc0097420d18,0xbf009b420e18,0xc6009f420e19,0xc3009d410e19,0xca00a0410e1a,0xcf00a1400e1b,0xd200a23f0e1c,0xd200a53e0f1c,0xd900a83e0f1d,0xd600a63d0f1d,0xdd00a93d0f1e,0xda00a73c0f1e,0xd700a53b0f1e,0xdb00a63a0f1f,0xde00ab3a101f,0xdb00a939101f,0xd800a738101f,0xd400a437101f,0xd100a236101f,0xd400a636111f,0xd100a435111f,0xce00a134111f,0xc5009c34111e,0xc2009933111e,0xb9009433111d,0xb8009532121d,0xaf008f32121c,0xa2008431121b,0x98007d31121a,0x8e0076311219,0x870071311318,0x7c0069311317,0x71005f311316,0x770065321316,0x6c005c321315,0x600051321314,0x530046321313]
  | 8 => #[0x500044331412,0x410037331411,0x3b0032341410,0x26001f34140f,0x1e001735140e,0x35140d,0x15000f36140d,0x36140c,0x36140b,0x37140b,0x37150a,0x381509,0x391508,0x391507,0x3a1507,0x3a1506,0x3b1505,0x3c1504,0x3c1503,0x3d1503,0x3d1502,0x3e1501,0x3e1601,0x3f1600,0x401600,0x200020411601,0x260026411602,0x300030421602,0x360035421603,0x430042431604,0x490048431605,0x550053441606,0x60005e451607,0x660063451608,0x6b0068461708,0x71006e461709,0x7b007747170a,0x85008048170b,0x8b008548170c,0x95008e49170d,0x9e00964a170e,0xa5009b4a170f,0xae00a24b1710,0xb400a74b1711,0xbd00af4c1712,0xbe00b04c1812,0xc400b54c1813,0xc700b74d1813,0xcd00bc4d1814,0xd400c14d1815,0xd600c34e1815,0xdd00c84e1816,0xe300cc4e1817,0xec00d24f1818,0xf300d74f1819,0xfb00dd4f191a,0x10200e24f191b,0x10900e64f191c,0x11000ea4f191d,0x11700ee4f191e,0x11600ec4e191e,0x11700ef4e1a1e,0x11f00f34e1a1f,0x11d00f24d1a1f]
  | 9 => #[0x11b00f14c1a1f,0x11a00ef4b1a1f,0x11800ee4a1a1f,0x11700ed491a1f,0x10f00e9491a1e,0x10f00ea481b1e,0x10d00e9471b1e,0x10400e2461b1d,0x10200e1451b1d,0xfb00dc451b1c,0xf900da441b1c,0xf100d5441b1b,0xef00d3431b1b,0xe700ce431b1a,0xe500cc421b1a,0xde00c7421b19,0xdc00c5411b19,0xd400bf411b18,0xd300bf401c18,0xcb00b9401c17,0xc300b3401c16,0xc000af3f1c16,0xb800a93f1c15,0xb000a23f1c14,0xac009e3e1c14,0xa400973e1c13,0x9b00903e1c12,0x9300893e1c11,0x86007d3d1c10,0x7d00753d1c0f,0x74006d3d1c0e,0x6a00653d1c0d,0x61005c3d1c0c,0x5700533d1c0b,0x4c00493d1c0a,0x42003f3d1d09,0x3500333d1d08,0x2700253d1d07,0x11000f3d1d06,0x700053d1d05,0x3e1d04,0x3e1d03,0x3e1d02,0x3e1d01,0x3f1d01,0x450044421e05,0x5a0058431e07,0x6d006a441e09,0x740071441e0a,0x780074451e0a,0x133010b561f1f,0xbc00b1491e12,0xb300a9481e11,0xa900a0471e10,0x980091461e0e,0x8e0088451e0d,0x7c0077441e0b,0xa100963f1d12,0xa5009a401d12,0xad00a1401d13,0xb500a7401d14,0xbf00b0411d15,0xc700b6411d16,0xd100bf421d17]
  | 10 => #[0xdb00c7431d18,0xe300cc431d19,0x11400f04a1c1e,0x11600f14b1c1e,0x11d00f54b1c1f,0x11f00f74c1c1f,0x12100f84d1c1f,0x12200f94e1c1f,0x11c00f5501b1e,0x11500f1501b1d,0x11700f2511b1d,0x11000ee511b1c,0x10900ea511b1b,0x10700e8501b1b,0x10000e4501b1a,0xe100cd4f1a16,0xd800c74e1a15,0xd200c24e1a14,0xcf00bf4d1a14,0xc900ba4d1a13,0xc000b34c1a12,0xb900ae4c1a11,0xb700ab4b1a11,0xb000a64b1a10,0xa7009e4a1a0f,0xa000994a1a0e,0x9e0096491a0e,0x83007e47190b,0x7c007847190a,0x72006f461909,0x680065451908,0x61005f451907,0x560054441906,0x50004f441905,0x4a0049431905,0x440043431904,0x360036421903,0x260026411902,0x200020411901,0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3b1805,0x3a1806,0x391807,0x391808,0x30002381809,0x8000638180a,0x37170a,0x5000337170b,0x19001437170c,0xa000636170c,0x21001b36170d,0x36003036170e,0x28002235170e,0x3c003535170f,0x4c0043351710,0x510048341711,0x5e0053341712,0x6a005e341713,0x640058331713]
  | 11 => #[0x6e0060331614,0x79006a331615,0x830073331616,0x8e007b331617,0x980083331618,0xa1008b331619,0xab009233161a,0xb2009633151b,0xbf00a034151c,0xc700a634151d,0xcb00a935151d,0xd400af35151e,0xd700b236151e,0xd400ae36141e,0xd800b137141e,0xe000b637141f,0xe300b938141f,0xe600bb39141f,0xe900be3a141f,0xec00c03b141f,0xe900bc3b131f,0xec00be3c131f,0xef00c03d131f,0xeb00bf3e131e,0xee00c13f131e,0xe600bd3f131d,0xe700bb40121d,0xe900bd41121d,0xe200b941121c,0xe400bb42121c,0xdd00b742121b,0xd800b543121a,0xd100b1431219,0xd100af441119,0xca00ab441118,0xc300a7441117,0xc600a9451117,0xbf00a5451116,0xb800a1451115,0xb1009c451114,0xa90095451013,0xa30091451012,0x9c008c451011,0x960087451010,0x8f008345100f,0x89007e45100e,0x82007945100d,0x7b0072450f0c,0x71006a440f0b,0x6b0065440f0a,0x64005f440f09,0x5e005a440f08,0x530050430f07,0x4d004b430f06,0x470045420f06,0x41003f420f05,0x3a0039420e04,0x340033420e03,0x2b002a410e03,0x250025410e02,0x200020410e01,0xc000c400e01,0x400e00,0x3f0e00]
  | 12 => #[0x3e0e00,0x3e0e01,0x3d0e02,0x3d0d02,0x3d0d03,0x3c0d04,0x3b0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d08,0x380c09,0x370c0a,0x360c0b,0x360c0c,0x350c0c,0x350c0d,0x340c0d,0x340c0e,0x340c0f,0x330c0f,0x330c10,0x320b10,0x320b11,0x310b12,0x230015310b13,0x300b13,0x2a001a300b14,0x1600092f0b14,0x31001f2f0b15,0x30001c2e0a16,0x42002a2e0a17,0x3700212d0a17,0x47002e2d0a18,0x3d00252c0a18,0x4d00312c0a19,0x5300352b0a1a,0x5100302a091b,0x5e00392a091c,0x56003329091c,0x63003c29091d,0x60003528081e,0x6c003c28081f,0x68003729071f,0x6f003c2a071f,0x6400312a061f,0x6b00352b061f,0x60002f2b061e,0x6700342c061e,0x6d00382d061e,0x6300332d061d,0x5f002c2e051d,0x5c002c2f051c,0x59002b30051b,0x60003031051b,0x56002b31051a,0x5d003032051a,0x52002432041a,0x47001f320419,0x500024330419,0x46001f330418,0x4e0024340418,0x4d0025350417]
  | 13 => #[0x4c0026360416,0x420021360415,0x4b0027370415,0x350016370314,0x40001c380314,0x360017380313,0x370019390312,0x39001c3a0311,0x2f00173a0310,0x32001a3b030f,0x25000d3b020f,0x1700073b020e,0x1f000c3c020d,0xf00043c020c,0x2700123d020c,0x1c000c3d020b,0xb00033d020a,0x1b000e3e0209,0x3e0108,0x800023f0106,0x3f0105,0x3f0002,0x3f0001,0x3f0000,0x3f0003,0x3f0004,0x3e0005,0x3e0006,0x3e0007,0x350115,0x350116,0x340116,0x340117,0x330117,0x320118,0x310119,0x310219,0x30021a,0x2f021b,0x2e021b,0x2e021c,0x2d021c,0x31000c2d031d,0x2200062c031d,0x2b031d,0x2600072b031e,0xd00002a031e,0x3b001229041f,0x46001a28051f,0x36001228051e,0x48001f28061e,0x38001628061d,0x43001d29061d,0x32001329061c,0x3e001a2a061c,0x3b001c2a071b,0x4600232b071b,0x3500182b071a,0x1e00092b0719,0x2f00152c0719,0x1200042c0718,0x2800112d0718,0x1f000c2d0817,0x1400062e0816]
  | 14 => #[0x2e0815,0x2f0815,0x2f0814,0x300814,0x300813,0x310812,0x320911,0x320910,0x33090f,0x34090e,0x35090d,0x35090c,0x36090c,0x370a0b,0x370a0a,0x380a0a,0x380a09,0x390a09,0x390a08,0x3a0a07,0x3a0a06,0x3b0a06,0x3b0a05,0x3c0a05,0x3c0a04,0x3d0b03,0x3d0b02,0x3e0b02,0x3e0b01,0x3e0b00,0x3f0b00,0x400b00,0xc000c400b01,0x250024410c02,0x2b002a410c03,0x390038420c04,0x3f003d420c05,0x450043420c06,0x51004d430c07,0x570052430c08,0x5d0057430c09,0x65005e430d0a,0x6f0067440d0b,0x75006c440d0c,0x7b0070440d0d,0x820075440d0e,0x880079440d0f,0x8e007e440d10,0x900080440e10,0x960085440e11,0x9d0089440e12,0xa3008d440e13,0xaa0091440e14,0xa7008f430e14,0xae0093430e15,0xb40096430e16,0xb6009a430f16,0xbd009e430f17,0xba009c420f17,0xc100a0420f18,0xc800a3420f19,0xc600a1410f19,0xcd00a5410f1a,0xd100a7400f1b]
  | 15 => #[0xd400ab40101b,0xd800ac3f101c,0xd500aa3e101c,0xdc00ad3e101d,0xd900ab3d101d,0xe000af3d101e,0xdd00ac3c101e,0xdc00af3b111e,0xe100b03a111f,0xde00ae39111f,0xdb00ab38111f,0xd700a937111f,0xda00ae37121f,0xd700ab36121f,0xd400a835121f,0xd100a634121f,0xc800a034121e,0xc5009e33121e,0xbf009c33131d,0xbb009932131d,0xb2009232131c,0xa5008831131b,0x9b008131131a,0x9e008431141a,0x94007d311419,0x8a0074311418,0x7f006c311417,0x740063311416,0x7a0068321416,0x6e005f321415,0x630054321414,0x650057321514,0x58004c321513,0x520047331512,0x44003a331511,0x3d0035341510,0x2a002234150f,0x22001b35150e,0x35150d,0x19001436150d,0x36150c,0x36160b,0x37160b,0x37160a,0x381609,0x391608,0x391607,0x3a1607,0x3a1606,0x3b1605,0x3c1604,0x3c1603,0x3d1603,0x3d1602,0x3e1701,0x3f1700,0x401700,0x200020411701,0x260026411702,0x300030421702,0x360035421703,0x430042431704,0x4a0048431705,0x560054441706]
  | 16 => #[0x61005e451707,0x670064451708,0x6c0069461808,0x72006e461809,0x7c007847180a,0x86008148180b,0x8c008648180c,0x96008f49180d,0x9f00974a180e,0xa5009c4a180f,0xae00a44b1810,0xb500a94b1811,0xbf00b24c1912,0xc600b74c1913,0xc800b94d1913,0xce00be4d1914,0xd500c34d1915,0xd700c54e1915,0xde00ca4e1916,0xe500ce4e1917,0xed00d54f1918,0xf400d94f1919,0xfd00e04f1a1a,0x10400e44f1a1b,0x10b00e94f1a1c,0x11200ed4f1a1d,0x11900f14f1a1e,0x11f00f54d1b1f,0x11d00f44c1b1f,0x11c00f34b1b1f,0x11a00f14a1b1f,0x11800f0491b1f,0x11100eb491b1e,0x10600e5461c1d,0x10400e3451c1d,0xfc00de451c1c,0xfa00dd441c1c,0xf300d7441c1b,0xf100d6431c1b,0xe900d0431c1a,0xe700ce421c1a,0xdf00c9421c19,0xdd00c7411c19,0xd500c1411c18,0xa500993e1d13,0x9c00923e1d12,0x94008a3e1d11,0x86007e3d1d10,0x7e00763d1d0f,0x74006e3d1d0e,0x6b00663d1d0d,0x62005d3d1d0c,0x5800543d1d0b,0x4d004a3d1d0a,0x10700ee511f1a,0x11000f4521f1b,0x11900fa531f1c,0x10400ea501e1a,0xfb00e34f1e19,0xf200dd4e1e18,0xe900d64d1e17,0xdf00ce4c1e16,0xd600c74b1e15,0xcd00bf4a1e14]
  | 17 => #[0x41003e3e1d08,0x4b00483e1d09,0x5500523e1d0a,0x5f005b3e1d0b,0x6800633e1d0c,0x71006c3e1d0d,0x7a00743e1d0e,0x83007b3e1d0f,0x9000883f1d10,0x98008f3f1d11,0xe300cc441c19,0xeb00d2441c1a,0xed00d4451c1a,0xf400d9451c1b,0xf600db461c1b,0xfe00e0461c1c,0x10000e2471c1c,0x10700e6471c1d,0x10900e8481c1d,0x10b00e9491c1d,0x11200ee491c1e,0x12000f64e1b1f,0x12200f84f1b1f,0x12400f9501b1f,0x10e00eb511a1c,0x10700e7511a1b,0x10500e6501a1b,0xfe00e1501a1a,0xf800dd501a19,0xf100d8501a18,0xef00d74f1a18,0xe800d24f1a17,0xb800ad4c1911,0xb600aa4b1911,0xaf00a54b1910,0xa6009d4a190f,0xa000984a190e,0x9d009549190e,0x96008f49190d,0x90008a49190c,0x8d008748190c,0x86008148190b,0x670065451808,0x61005f451807,0x560054441806,0x50004e441805,0x4a0049431805,0x430043431804,0x360036421803,0x260026411802,0x200020411801,0x401800,0x3e1700,0x3d1702,0x3c1703,0x3c1704,0x3b1705,0x3a1706,0x391707,0x391708,0x381709,0x38170a,0x15001037160c,0x1000036160c]
  | 18 => #[0x1d001836160d,0x34002d36160e,0x25001f35160e,0x3a003235160f,0x4a0041351610,0x4f0045341611,0x5c0051341612,0x68005c341613,0x620055331613,0x6b005d331514,0x770067331515,0x810070331516,0x8c0078331517,0x950080331518,0x9f0088331519,0xa9008f33151a,0xa6008c33141a,0xaf009333141b,0xbc009d34141c,0xc500a334141d,0xc800a635141d,0xd100ab35141e,0xd200aa36131e,0xd500ad37131e,0xdd00b237131f,0xe000b438131f,0xe300b739131f,0xe400b53a121f,0xe700b73b121f,0xea00ba3c121f,0xed00bc3d121f,0xe800ba3e121e,0xeb00bd3f121e,0xe900b83f111e,0xe100b53f111d,0xe400b740111d,0xe600b841111d,0xdf00b541111c,0xe100b642111c,0xda00b342111b,0xd300ad43101a,0xcd00a9431019,0xcf00ab441019,0xc800a7441018,0xc100a4441017,0xc400a5451017,0xbd00a2451016,0xb4009a450f15,0xae0096450f14,0xa80092450f13,0xa1008e450f12,0x9b008a450f11,0x940085450f10,0x8e0081450f0f,0x8d007f450e0f,0x86007a450e0e,0x800075450e0d,0x7a0071450e0c,0x700068440e0b,0x6a0063440e0a,0x64005e440e09,0x5e0059440e08,0x53004f430e07,0x52004e430d07]
  | 19 => #[0x4c0049430d06,0x460043420d06,0x40003e420d05,0x3a0038420d04,0x340033420d03,0x2b002a410d03,0x250024410d02,0x200020410d01,0xc000c400d01,0x400c00,0x3f0c00,0x3e0c00,0x3e0c01,0x3d0c02,0x3d0c03,0x3c0c04,0x3b0c04,0x3b0c05,0x3a0c06,0x3a0b06,0x390b07,0x390b08,0x380b08,0x380b09,0x370b0a,0x360b0b,0x360b0c,0x350b0c,0x350a0d,0x340a0d,0x340a0e,0x340a0f,0x330a0f,0x330a10,0x320a10,0x320a11,0x310a12,0x18000b310a13,0x300a13,0x120006300914,0x2f0914,0x1c000d2f0915,0x2500122e0916,0x3a00222e0917,0x2d00172d0917,0x3f00262d0918,0x34001c2c0918,0x2700112c0818,0x3b00202c0819,0x4100232b081a,0x4700262a081b,0x5500302a081c,0x4d002a29081c,0x50002829071d,0x55002b28071e,0x56002728061f,0x5d002c29061f,0x4f002029051f,0x5700252a051f,0x5e00292b051f,0x5300242b051e,0x4b001b2c041e,0x5300202d041e,0x48001b2d041d]
  | 20 => #[0x50001f2e041d,0x4e001f2f041c,0x4c001f30041b,0x39001130031b,0x43001631031b,0x37001131031a,0x42001632031a,0x360011320319,0x410017330319,0x350012330318,0x400018340318,0x29000a350217,0x2b000b360216,0x1c0006360215,0x2d000d370215,0x200007370214,0x2f000e380214,0x23000a380213,0x390112,0x3a0111,0x3a0110,0x3b010f,0x3b010e,0x3c010d,0x3c000c,0x3d000c,0x3d000b,0x3e0009,0x3e0008,0x3f0006,0x3f0005,0x3c010b,0x3b010c,0x3b010d,0x3a010e,0x3a010f,0x390110,0x380111,0x380211,0x110003380212,0x370212,0x60000370213,0x360214,0x350215,0x190004350216,0x340216,0x350012340317,0x27000b330317,0x28000b320318,0x29000b310319,0x2a000b30031a,0x42001a2f041b,0x3800132e041b,0x45001a2e041c,0x3b00142d041c,0x3e00152c041d,0x33000f2b041d,0x4200162b041e,0x4b001e2a051e,0x62003228071f,0x47002228071d,0x5a003329081d,0x50002d2b081b,0x2f00162b0819]
  | 21 => #[0x4500292c0919,0x2e0915,0x2f0a14,0x210011300a14,0x340b0e,0x350b0d,0x370b0b,0x380b0a,0x390b09,0x3a0c07,0x3b0c06,0x3c0c05,0x3e0c02,0x3f0d00,0x400d00,0x470044420e06,0x590055430e08,0x5f005a430e09,0x66005f430e0a,0x76006d440e0c,0x7d0072440e0d,0x840079440f0e,0x8b007e440f0f,0x910082440f10,0x980087440f11,0x9e008c440f12,0xa50090440f13,0xab0094440f14,0xab0095431014,0xb10099431015,0xb8009e431016,0xbf00a2431017,0xbd00a0421017,0xc300a4421018,0xca00a7421019,0xc800a6411019,0xd100ad41111a,0xd600b040111b,0xda00b13f111c,0xd700ae3e111c,0xde00b23e111d,0xdb00b03d111d,0xde00b43d121d,0xe500b83d121e,0xe200b63c121e,0xdf00b33b121e,0xe100b339121f,0xde00b038121f,0xda00af36131f,0xd700ad35131f,0xd300aa34131f,0xcb00a534131e,0xce00a834141e,0xca00a533141e,0xc100a033141d,0xbe009c32141d,0xb5009632141c,0xa7008c31141b,0xaa008f31151b,0xa0008731151a,0x960080311519,0x8c0077311518,0x81006f311517,0x760065311516]
  | 22 => #[0x7c006b321516,0x710061321515,0x730064321615,0x67005a321614,0x5a004e321613,0x55004a331612,0x46003c331611,0x400037341610,0x2d002634160f,0x5000335160d,0x5000336170b,0x3a1707,0x3d1703,0x300030421802,0x6c0069461908,0xd600c54d1a15,0xdf00cb4e1a16,0xe600d04e1a17,0xf600db4f1a19,0x10c00eb4f1b1c,0x11400ef4f1b1d,0x11b00f44f1b1e,0x11900f24e1b1e,0x11c00f44a1c1f,0x11a00f3491c1f,0x11100ed481c1e,0x10f00eb471c1e,0xe800d0421d1a,0xe000cb421d19,0xde00c9411d19,0xd700c3411d18,0xd400c1401d18,0xcc00ba401d17,0xc500b4401d16,0xc100b13f1d16,0xb900aa3f1d15,0xb100a43f1d14,0xad00a03e1d14,0x4300403d1e09,0x3600343d1e08,0x2800263d1e07,0x1600113d1e06,0xd000a3d1e05,0x3e1e02,0x3e1e01,0xc000b54a1f12,0xc900bd4b1f13,0xd200c44c1f14,0xdb00cc4d1f15,0xec00d94e1f17,0xf500e04f1f18,0xfe00e7501f19,0x10d00f0511e1b,0x3f1d02,0x1600153e1d05,0x2800263e1d06,0x3500333e1d07,0xa000953f1c12,0xa40099401c12,0xac009f401c13,0xb400a6401c14,0xbe00af411c15,0xc600b5411c16,0xd000bd421c17]
  | 23 => #[0xd900c5431c18,0xe100cb431c19,0x10800e5481b1d,0x10900e7491b1d,0x11200ed4a1b1e,0x11400ee4b1b1e,0x12000f54f1a1f,0x12200f6501a1f,0x11b00f2501a1e,0x11400ee501a1d,0x11500ef511a1d,0x10600e551191b,0x10400e350191b,0xfd00df50191a,0xf600db501919,0xef00d6501918,0xe700d04f1917,0xe000cb4f1916,0xd100c04e1914,0xb700ab4c1811,0x9c009449180e,0x8f008949180c,0x82007d47180b,0x4f004e441705,0x3e1600,0x38160a,0x37150b,0x10000b37150c,0x32002b36150e,0x37003035150f,0x47003e351510,0x4d0043341511,0x5a004f341512,0x640057341413,0x5d0050331413,0x69005b331414,0x740064331415,0x7f006d331416,0x890076331417,0x93007d331418,0x9d0085331419,0x9a0082331319,0xa4008933131a,0xad008f33131b,0xba009934131c,0xc2009f34131d,0xc3009e35121d,0xcc00a335121e,0xcf00a636121e,0xd200a937121e,0xe400b33b111f,0xe700b53c111f,0xea00b73d111f,0xe300b13e101e,0xe600b33f101e,0xdf00b03f101d,0xe200b240101d,0xe400b341101d,0xdd00b041101c,0xdc00ad420f1c,0xd600aa420f1b,0xd100a8430f1a,0xca00a5430f19,0xcc00a7440f19]
  | 24 => #[0xc600a3440f18,0xbf00a0440f17,0xbd009c440e17,0xbf009e450e17,0xb9009a450e16,0xb30097450e15,0xac0093450e14,0xa6008f450e13,0x9f008b450e12,0x990087450e11,0x970084450d11,0x910080450d10,0x8b007c450d0f,0x850078450d0e,0x7f0074450d0d,0x79006f450d0c,0x6e0065440c0b,0x680061440c0a,0x62005c440c09,0x5c0057440c08,0x4b0048430c06,0x340033420c03,0x2a0029410b03,0x240024410b02,0x200020410b01,0x3d0a02,0x3d0a03,0x3b0a04,0x390a07,0x380a08,0x37090a,0x36090b,0x34090d,0x34090f,0x330910,0x320810,0x320811,0x310813,0x21000d2e0717,0x2d0717,0x2b000f2a061b,0x4500172a041f,0x2900082a031f,0x37000d2b031f,0x34000d2c031e,0x3f00122d031e,0x1200012e021d,0x1100012f021c,0x10000130021b,0x26000731021b,0x10000131021a,0x26000732021a,0x32011a,0x320119,0x330119,0x330118,0x340118,0x350117,0x360116,0x360015,0x370015,0x370014,0x380014,0x380013]
  | 25 => #[0x390012,0x3a0011,0x3a0010,0x3b000f,0x3b000e,0x3c000d,0x3d0207,0x3d0208,0x3d0209,0x3c020a,0x3c020b,0x3b020c,0x3b020d,0x1000043a030e,0x23000f3a030f,0x1f000c390310,0x1b0009380311,0x2b0011380312,0x170006370312,0x29000f370313,0x37001a360414,0x38001a350415,0x430020350416,0x390019340416,0x44001f340417,0x3a0019330417,0x3c0019320418,0x3e0019310419,0x4b0025310519,0x4e002530051a,0x5100262f051b,0x4900202e051b,0x5400272e051c,0x4c00212d051c,0x5c002e2c061d,0x5500292b061d,0x59002b2a061e,0x68003e28091e,0x5c003628091d,0x5900382a0a1b,0x60003e2b0a1b,0x4400292b0a19,0x3800242e0b16,0x2100112e0b15,0x320c11,0x320c10,0x370c0b,0x380d0a,0x380d09,0x390d09,0x3a0d07,0x3b0d06,0x3c0d05,0x3d0e03,0x3e0e02,0x2b002b410f03,0x3a0039420f04,0x5a0056430f08,0x60005b430f09,0x660061430f0a,0x72006b44100b,0x78007044100c,0x7f007644100d,0x85007b44100e]
  | 26 => #[0x8c008044100f,0x930085441010,0x990089441011,0xa0008e441012,0xa10091441112,0xa80095441113,0xaf009a441114,0xac0098431114,0xb3009c431115,0xba00a1431116,0xc100a5431117,0xbf00a3421117,0xc600a7421118,0xc800ab421218,0xcf00af421219,0xcc00ad411219,0xd400b141121a,0xd900b440121b,0xdd00b53f121c,0xda00b33e121c,0xe100b73e121d,0xe300bb3e131d,0xe000b83d131d,0xe800bc3d131e,0xe500ba3c131e,0xe200b73b131e,0xe600b93a131f,0xdd00b336141f,0xd900b135141f,0xd900b234151f,0xd000ac34151e,0xcd00a933151e,0xc400a333151d,0xc000a032151d,0xb7009932151c,0xac009231161b,0xa2008a31161a,0x990083311619,0x8e007a311618,0x840072311617,0x790068311616,0x7e006e321616,0x750067321715,0x69005c321714,0x5d0051321713,0x57004c331712,0x48003f331711,0x42003a341710,0x30002934170f,0xe000935170d,0xd000936180b,0x3a1807,0x3d1803,0x300030421902,0xc700b84c1a13,0xe000cd4e1b16,0xe700d24e1b17,0xf700de4f1b19,0xfe00e24f1b1a,0x10500e74f1b1b,0x11500f24f1c1d,0x11c00f64f1c1e,0x11b00f54e1c1e,0x11200ef481d1e]
  | 27 => #[0x11100ee471d1e,0x10700e7461d1d,0x10500e6451d1d,0xfe00e1451d1c,0xfc00df441d1c,0xf400da441d1b,0xf200d8431d1b,0xea00d2431d1a,0xa6009a3e1e13,0x9d00933e1e12,0x95008c3e1e11,0x87007f3d1e10,0x7e00773d1e0f,0x75006f3d1e0e,0x6c00673d1e0d,0x62005e3d1e0c,0x5800543d1e0b,0x4e004b3d1e0a,0x270027411d02,0x3e003d421d04,0x520051431d06,0x650063441d08,0x82007e461e0b,0x9e0097481e0e,0xa7009f491e0f,0xb800ae4a1e11,0xc100b64b1e12,0xca00be4c1e13,0xd300c54d1e14,0xe300d24e1e16,0xed00d94f1e17,0xf500e0501e18,0xfe00e7511e19,0x10700ed521e1a,0x11000f3531e1b,0x1300109541f1f,0x1270103531f1e,0x11e00fe521f1d,0x11500f7511f1c,0x11400f6501f1c,0x10c00f1501f1b,0x10300ea4f1f1a,0xfa00e44e1f19,0xf800e24d1f19,0xf100dd4d1f18,0xe800d54c1f17,0xde00ce4b1f16,0xd500c64a1f15,0xcc00be491f14,0xc400b8491f13,0xc200b6481f13,0xbb00b0481f12,0xb100a7471f11,0xa7009f461f10,0xa00098461f0f,0x96008f451f0e,0x84007f441f0c,0x780074431f0b,0x71006d431f0a,0x5d005a421e08,0x470046411e06,0x240024401e03,0x600053f1e03,0x1d001c3f1e04]
  | 28 => #[0x5400513f1e09,0x5d005a3f1e0a,0x6600623f1e0b,0x6f006a3f1e0c,0x7800723f1e0d,0x80007a3f1e0e,0x85007f401e0e,0x8d0086401e0f,0x96008d401e10,0x9e0094401e11,0xa00097411e11,0xa8009e411e12,0xb000a4411e13,0xbb00ad421e14,0xc200b4421e15,0xc500b6431e15,0xcc00bc431e16,0xd600c4441e17,0xe000cc451e18,0xe800d2451e19,0xea00d4461e19,0xe900d2461d19,0xf000d8461d1a,0xf200d9471d1a,0xfa00df471d1b,0xfb00e0481d1b,0x10300e5481d1c,0x10500e7491d1c,0x10e00ed4a1d1d,0x11000ef4b1d1d,0x11900f54c1d1e,0x11b00f64d1d1e,0x12500fd4f1d1f,0x12700ff501d1f,0x12700fd511c1f,0x12000f9511c1e,0x12100fa521c1e,0x11a00f6521c1d,0x11300f2521c1c,0x10300e8511c1a,0xfc00e3511c19,0xeb00d6501b17,0xdb00ca4f1b15,0xc300b74d1b12,0x5d005b441a07,0x3b1906,0x3a1907,0xa0007391909,0x14001038180b,0x33002d37180d,0x48004136180f,0x5b0051351811,0x67005c351812,0x720066351813,0x7b006d351714,0x760068341714,0x800071341715,0x8b007a341716,0x940082341717,0x9e008a341718,0xac0095351719,0xb5009c35171a,0xbe00a335171b,0xbc00a035161b]
  | 29 => #[0xbf00a336161b,0xc800aa36161c,0xd400b337161d,0xe000bb38161e,0xe300be39161e,0xf400c83d151f,0xf700cb3e151f,0xf800c93f141f,0xfa00cb40141f,0xf300c740141e,0xf500c941141e,0xf700ca42141e,0xef00c642141d,0xf100c843141d,0xe800c043131c,0xea00c244131c,0xe300be44131b,0xe500c045131b,0xde00bc45131a,0xd700b8451319,0xd900b9461319,0xd200b5461318,0xd000b2461218,0xca00ae461217,0xc300aa461216,0xbe00a8471215,0xb800a3471214,0xb1009f471213,0xab009a471212,0xa40095471211,0xa00091461111,0x9a008c461110,0x93008746110f,0x8d008246110e,0x87007d46110d,0x77007045110b,0x70006b45110a,0x6f006a45100a,0x590056441007,0x3c0f03,0x76004c290a1e,0x7f004e2a091f,0x82004d2c081f,0x7e004c2d081e,0x8400502e081e,0x7c00462e071e,0x81004a2f071e,0x7800462f071d,0x7e004930071d,0x75004530071c,0x7a004931071c,0x77004832071b,0x70003f32061b,0x75004233061b,0x6d003e33061a,0x73004234061a,0x6a003e340619,0x700043350619,0x68003e350618,0x6e0043360618,0x5e0035360517,0x650039370517,0x5d0036370516,0x64003a380516]
  | 30 => #[0x5c0036380515,0x62003b390515,0x5b0037390514,0x5a00393a0513,0x4b002b3a0412,0x5300303b0412,0x4b002d3b0411,0x4300293b0410,0x4c002f3c0410,0x45002b3c040f,0x46002e3d040e,0x3e002a3d040d,0x41002e3e040c,0x3400223e030b,0x2c001d3e030a,0x3200243f0309,0x2b001f3f0308,0x23001a3f0307,0x170014400203,0x10000f400202,0x90008400201,0x400200,0x3e0103,0x3e0104,0x3d0106,0x3d0107,0x3c0008,0x3c0009,0x3b000a,0x3b000b,0x3a000c,0x3a000d,0x39000e,0x39000f,0x38000f,0x380010,0x370011,0x360012,0x350013,0x350014,0x340014,0x340015,0x330015,0x330016,0x320016,0x320017,0x310017,0x310018,0x300018,0x300019,0x2f0019,0x2f001a,0x2e001a,0x2e001b,0x2d001b,0x2d011b,0x2c011c,0x2b011c,0x2a011d,0x29011e,0x29021e,0x28021e,0x330710,0x34080f]
  | 31 => #[0x35080e,0x36080d,0x37080c,0x3a0808,0x150015400a02,0x30002f410a04,0x370034410a05,0x4b0047420b07,0x51004c420b08,0x580051420b09,0x69005f430b0b,0x6f0064430b0c,0x700066430c0c,0x76006b430c0d,0x7d006f430c0e,0x830074430c0f,0x890078430c10,0x90007c430c11,0x93007d420c12,0x9a0081420c13,0x9c0085420d13,0xa20089420d14,0xa6008a410d15,0xad008e410d16,0xb30091410d17,0xb1008f400d17,0xb80093400d18,0xba0098400e18,0xbd00983f0e19,0xc4009c3f0e1a,0xc100993e0e1a,0xc8009d3e0e1b,0xc4009a3d0e1b,0xcc009d3d0e1c,0xc8009b3c0e1c,0xcb00a03c0f1c,0xcf00a13b0f1d,0xcc009f3a0f1d,0xd300a23a0f1e,0xd000a0390f1e,0xcd009d380f1e,0xd1009f370f1f,0xce009f35101f,0xca009c34101f,0xc7009933101f,0xca009e33111f,0xc7009b32111f,0xbe009632111e,0xba009331111e,0xb1008d31111d,0xad008a30111d,0xb0008e30121d,0xa7008730121c,0x9d008030121b,0x99007c2f121b,0x8f00752f121a,0x84006d2f1219,0x8a0071301219,0x82006c301318,0x770063301317,0x6b005a301316,0x650055311315,0x59004a311314,0x4a003e311313]
  | 32 => #[0x47003c321412,0x36002c321411,0x2e0025331410,0x34140e,0x82007d47170b,0x9b009349170e,0xab00a04a1710,0xbb00ac4b1712,0xbc00ae4b1812,0xcb00ba4c1814,0xdb00c64d1816,0xe100ca4d1817,0xea00d14e1818,0xf100d54e1819,0xf900dc4e191a,0x10000e04e191b,0x10700e44e191c,0x10d00e74d191d,0x11400eb4d191e,0x11200ea4c191e,0x11400ed4c1a1e,0x11500ec481a1f,0x11300ea471a1f,0x10a00e4461a1e,0x10c00e7461b1e,0x10a00e6451b1e,0x10800e4441b1e,0x10000df441b1d,0xff00de431b1d,0xf500d7421b1c,0xeb00d0411b1b,0xe100c9401b1a,0xda00c3401b19,0xd600c03f1b19,0xce00ba3f1b18,0xcc00b93e1c18,0xc400b23e1c17,0xbc00ac3e1c16,0xb800a83d1c16,0xb000a13d1c15,0xa8009b3d1c14,0x9b008f3c1c13,0x9200883c1c12,0x8900803c1c11,0x8000783c1c10,0x7700703c1c0f,0x6e00673c1c0e,0x64005e3c1c0d,0x5a00553c1c0c,0x4f004b3c1c0b,0x4300403c1c0a,0x3700343c1d09,0x2700253c1d08,0x1800123c1d07,0x3d1d04,0x270027411e02,0x3e003d421e04,0x530051431e06,0x660063441e08,0xc100b5481e13,0xba00af481e12,0xb000a6471e11,0xa6009e461e10,0x9f0097461e0f]
  | 33 => #[0x95008e451e0e,0x83007e441e0c,0x780074431e0b,0x70006d431e0a,0xa7009d411d12,0xaf00a3411d13,0xba00ac421d14,0xc100b2421d15,0xc400b5431d15,0xcb00bb431d16,0xd500c3441d17,0xdf00ca451d18,0xe700d0451d19,0x11700f24c1c1e,0x11900f44d1c1e,0x12000f8521b1e,0x11800f4521b1d,0x11100ef521b1c,0x10200e5511b1a,0xfb00e1511b19,0xda00c84f1a15,0xc200b54d1a12,0x5d005b441907,0x3b1806,0x30002391809,0x10000c38170b,0x31002b37170d,0x46003f36170f,0x59004f351711,0x65005a351712,0x700064351713,0x79006b351614,0x740066341614,0x7e006f341615,0x890077341616,0x920080341617,0x9c0087341618,0xaa0093351619,0xb3009a35161a,0xb9009d35151b,0xbd00a036151b,0xc600a636151c,0xd200af37151d,0xdd00b738151e,0xe000ba39151e,0xde00b639141e,0xf500c73e141f,0xf200c23e131f,0xf500c53f131f,0xf800c740131f,0xf100c340131e,0xf200c541131e,0xf400c642131e,0xed00c242131d,0xeb00be42121d,0xed00c043121d,0xe600bc43121c,0xe800be44121c,0xe100ba44121b,0xe300bc45121b,0xdc00b845121a,0xd500b4451219,0xd500b2461119,0xce00af461118]
  | 34 => #[0xc800ab461117,0xc100a7461116,0xbd00a5471115,0xb600a1471114,0xae009a471013,0xa80096471012,0xa20091471011,0x9f008f461011,0x99008a461010,0x92008646100f,0x8c008146100e,0x86007c46100d,0x75006d450f0b,0x6f0068450f0a,0x580055440f07,0x3c0d03,0x67003a29081e,0x7500402b071f,0x7a00442c071f,0x7100392c061f,0x73003c2e061e,0x7900402f061e,0x70003b2f061d,0x6b003430051d,0x62003030051c,0x69003431051c,0x66003432051b,0x6d003833051b,0x64003433051a,0x60002c34041a,0x580029340419,0x5f002d350419,0x560029350418,0x5d002d360418,0x55002a360417,0x5c002e370417,0x54002b370416,0x5b002f380416,0x53002c380415,0x5b0030390415,0x490022390314,0x4a00233a0313,0x4200203a0312,0x4b00253b0312,0x4300223b0311,0x3b001f3b0310,0x4500253c0310,0x3d00223c030f,0x3300153c020f,0x3700193d020e,0x2f00163d020d,0x34001a3e020c,0x2d00183e020b,0x2500143e020a,0x2d001b3f0209,0x1d000c3f0108,0x1500093f0107,0x14000e400103,0xe000c400102,0x400002,0x400001,0x400000,0x3e0003,0x3e0004]
  | 35 => #[0x3d0006,0x340115,0x330115,0x330116,0x320116,0x320117,0x310117,0x310118,0x300118,0x300119,0x2f0219,0x2f021a,0x2e021a,0x2d021b,0x2c021c,0x2b021c,0x2a031d,0x29031e,0x28031e,0x35090e,0x36090d,0x37090c,0x3a0a08,0x160016400c02,0x310030410c04,0x380036410c05,0x4c0048420c07,0x52004d420c08,0x590053420c09,0x6b0063430d0b,0x710068430d0c,0x78006d430d0d,0x7e0072430d0e,0x850076430d0f,0x8b007b430d10,0x8d007d430e10,0x930082430e11,0x970084420e12,0x9e0088420e13,0xa4008c420e14,0xa8008e410e15,0xaf0092410e16,0xb10096410f16,0xb8009a410f17,0xb60098400f17,0xbd009c400f18,0xc0009d3f0f19,0xc700a13f0f1a,0xc4009e3e0f1a,0xcb00a23e0f1b,0xca00a33d101b,0xd100a73d101c,0xce00a53c101c,0xd200a63b101d,0xcf00a43a101d,0xd600a83a101e,0xd300a539101e,0xd600aa39111e,0xd300a738111e,0xcd00a333121f,0xca00a032121f,0xc1009a32121e,0xbd009731121e,0xb7009531131d]
  | 36 => #[0xb3009230131d,0xaa008b30131c,0xa0008430131b,0x9c00802f131b,0x9200782f131a,0x95007c2f141a,0x8a00742f1419,0x8f0078301419,0x840070301418,0x790067301417,0x6e005d301416,0x680059311415,0x5b004d311414,0x5e0050311514,0x500044311513,0x4a003f321512,0x39002f321511,0x310029331510,0x34150e,0xac00a14a1810,0xbd00af4b1912,0xcc00bc4c1914,0xdc00c84d1916,0xe300cd4d1917,0xec00d34e1918,0xf200d74e1919,0xfb00de4e1a1a,0x10200e34e1a1b,0x10900e74e1a1c,0x10f00ea4d1a1d,0x11600ee4d1a1e,0x11700ef481b1f,0x11500ed471b1f,0x10200e2441c1d,0x10000e0431c1d,0xf700d9421c1c,0xed00d2411c1b,0xe300cb401c1a,0xdb00c5401c19,0xd800c23f1c19,0xd000bc3f1c18,0x9c00913c1d13,0x9300893c1d12,0x8a00813c1d11,0x8100793c1d10,0x7800713c1d0f,0x6f00683c1d0e,0x65005f3c1d0d,0x5b00563c1d0c,0x50004c3c1d0b,0x4400413c1d0a,0x10800ef521f1a,0x11100f6531f1b,0x10200e84f1e1a,0xf900e24e1e19,0xf700e04d1e19,0xf000db4d1e18,0xe700d44c1e17,0xdd00cc4b1e16,0xd400c54a1e15,0xcb00bd491e14,0xc400b7491e13,0x5300513f1d09,0x5d00593f1d0a]
  | 37 => #[0x6600613f1d0b,0x6e00693f1d0c,0x7700713f1d0d,0x7f00793f1d0e,0x85007e401d0e,0x8d0085401d0f,0x95008c401d10,0x9d0093401d11,0xa00096411d11,0xe700d0461c19,0xef00d5461c1a,0xf100d7471c1a,0xf800dc471c1b,0xfa00de481c1b,0x10200e3481c1c,0x10300e5491c1c,0x10d00eb4a1c1d,0x10e00ec4b1c1d,0x12500fa511b1f,0x11e00f6511b1e,0x11000ed521a1c,0x10000e3511a1a,0xf900df511a19,0xea00d4501a17,0xc100b44d1912,0x5c005a441807,0x3b1706,0x391709,0xa000638160b,0x2f002937160d,0x44003d36160f,0x57004d351611,0x630058351612,0x6f0062351613,0x770069351514,0x720063341514,0x7c006c341515,0x870075341516,0x90007d341517,0x9a0085341518,0xa80090351519,0xb1009735151a,0xae009435141a,0xb7009a35141b,0xbb009d36141b,0xc300a336141c,0xcf00ac37141d,0xdb00b438141e,0xd800b038131e,0xdb00b239131e,0xf000be3e121f,0xf300c03f121f,0xf500c240121f,0xee00bf40121e,0xf000c041121e,0xef00bd42111e,0xe800ba42111d,0xea00bb43111d,0xe300b843111c,0xe500b944111c,0xdf00b644111b,0xe100b845111b,0xd800b045101a,0xd100ad451019]
  | 38 => #[0xd300ae461019,0xcc00ab461018,0xc600a7461017,0xbf00a4461016,0xb9009e470f15,0xb3009b470f14,0xad0097470f13,0xa60093470f12,0xa0008f470f11,0x9d008c460f11,0x970088460f10,0x910084460f0f,0x900081460e0f,0x89007d460e0e,0x830079460e0d,0x74006c450e0b,0x6e0067450e0a,0x580054440e07,0x3c0c03,0x5d003029071e,0x65002d2c051f,0x62002d2d051e,0x5b00242e041e,0x6100282f041e,0x5800242f041d,0x5f002830041d,0x56002430041c,0x5d002831041c,0x5b002832041b,0x4c001b32031b,0x53001f33031b,0x4b001b33031a,0x52001f34031a,0x4a001c340319,0x520020350319,0x49001d350318,0x510021360318,0x36000f360217,0x400014370217,0x370011370216,0x410015380216,0x390012380215,0x430017390215,0x3b0014390214,0x3d00163a0213,0x1900043a0112,0x2a00093b0112,0x2100063b0111,0x1500033b0110,0x2800093c0110,0x1f00073c010f,0x28000b3d010e,0x1f00083d010d,0x3e000c,0x3e000b,0x3e000a,0x3f0009,0x3f0008,0x3f0007,0x400003,0x3b010b,0x3a010c,0x3a010d,0x39010e]
  | 39 => #[0x39010f,0x38010f,0x380110,0x370111,0x370211,0x360212,0x350213,0x350214,0x340214,0x340215,0x330215,0x330216,0x320216,0x100002320317,0x310317,0x120002310318,0x300318,0x140003300319,0x2f0319,0x1700032f031a,0x2e031a,0x2b000c2d041b,0x2f000e2c041c,0x1e00062b041c,0x2400082a041d,0x2a000a29041e,0x41001929051e,0x350b0e,0x360b0d,0x370b0c,0x3a0b08,0x160016400d02,0x320030410d04,0x390037410d05,0x4d004a420e07,0x540050420e08,0x5b0055420e09,0x6c0065430e0b,0x73006a430e0c,0x79006f430e0d,0x810076430f0e,0x88007b430f0f,0x8e0080430f10,0x950084430f11,0x990086420f12,0x9f008b420f13,0xa60090420f14,0xa80093421014,0xac0095411015,0xb30099411016,0xba009e411017,0xb8009b401017,0xbf00a0401018,0xc200a13f1019,0xcc00a93f111a,0xc800a63e111a,0xd000aa3e111b,0xcc00a83d111b,0xd400ac3d111c,0xd100a93c111c,0xd500ab3b111d,0xd400ac3a121d,0xdc00b13a121e,0xd900ae39121e]
  | 40 => #[0xd600ac38121e,0xd000a733131f,0xcd00a432131f,0xc4009f32131e,0xc3009f31141e,0xba009931141d,0xb6009630141d,0xad008f30141c,0xa3008830141b,0x9f00842f141b,0xa6008b30151b,0x97007f2f151a,0x8d00772f1519,0x91007b301519,0x870073301518,0x7c006a301517,0x700060301516,0x6b005b311515,0x6d005e311615,0x600053311614,0x530047311613,0x4c0042321612,0x3c0032321611,0x34002c331610,0xa000634160e,0xad00a24a1910,0xcd00bd4c1a14,0xdd00ca4d1a16,0xe400ce4d1a17,0xed00d54e1a18,0xf400da4e1a19,0x10b00ea4e1b1c,0x11000ed4d1b1d,0x11700f14d1b1e,0x11600f04c1b1e,0x11800f1481c1f,0x11700f0471c1f,0x10d00ea461c1e,0x10c00e8451c1e,0x10a00e7441c1e,0xe400cd401d1a,0xdc00c7401d19,0xd900c43f1d19,0xd100be3f1d18,0xce00ba3e1d18,0xc600b43e1d17,0xbd00ad3e1d16,0xba00aa3d1d16,0xb100a33d1d15,0xa9009c3d1d14,0x3800353c1e09,0x2800263c1e08,0x1e00163c1e07,0x200013d1e04,0xc200b74b1f12,0xcb00bf4c1f13,0xd400c64d1f14,0xe500d34e1f16,0xee00db4f1f17,0xf700e2501f18,0x10000e9511f19,0x1260101531e1e,0x11d00fb521e1d,0x11400f5511e1c]
  | 41 => #[0x11200f4501e1c,0x10b00ef501e1b,0x400043f1d03,0x1c001c3f1d04,0xa6009b411c12,0xae00a2411c13,0xb800ab421c14,0xc000b1421c15,0xc200b3431c15,0xca00b9431c16,0xd400c1441c17,0xde00c9451c18,0xe500ce451c19,0x10b00e84a1b1d,0x10d00ea4b1b1d,0x12300f7511a1f,0x11c00f3511a1e,0x11e00f5521a1e,0x11700f1521a1d,0xff00e151191a,0xf800dc511919,0xe900d2501917,0xd900c74f1915,0xc000b24d1812,0x5c005a441707,0x3b1606,0x391609,0x38150a,0x38150b,0x2c002637150d,0x42003a36150f,0x55004b351511,0x610056351512,0x6b005d351413,0x750066351414,0x6f0061341414,0x7a006a341415,0x840072341416,0x8e007a341417,0x980082341418,0xa5008d351419,0xa3008a351319,0xac009035131a,0xb5009635131b,0xb9009a36131b,0xc100a036131c,0xcd00a837131d,0xca00a437121d,0xed00b93e111f,0xf000bb3f111f,0xf300bd40111f,0xe900b540101e,0xeb00b641101e,0xed00b842101e,0xe600b542101d,0xe800b643101d,0xe100b343101c,0xe300b544101c,0xe000af440f1c,0xda00ad440f1b,0xdc00ae450f1b,0xd500ab450f1a,0xcf00a8450f19,0xd100aa460f19]
  | 42 => #[0xca00a7460f18,0xc400a4460f17,0xc2009f460e17,0xbb009c460e16,0xb7009b470e15,0xb10097470e14,0xab0094470e13,0xa50090470e12,0x9f008c470e11,0x9a0087460d11,0x940083460d10,0x8e007f460d0f,0x88007b460d0e,0x820077460d0d,0x73006b450d0b,0x720069450c0b,0x6c0065450c0a,0x560053440c07,0x3c0a03,0x4e001c2b041f,0x5600202c041f,0x4100122c031f,0x4800162e031e,0x50001a2f031e,0x4600162f031d,0x34000b30021d,0x26000630021c,0x34000b31021c,0x34000c32021b,0x3e001033021b,0x34000c33021a,0xa000034011a,0x340119,0x130001350119,0x350118,0x190002360118,0x360117,0x1f0004370117,0xd0000370116,0x240005380116,0x380015,0x390015,0x390014,0x3a0013,0x3a0012,0x3b0012,0x3b0011,0x3b0010,0x3c0010,0x3c000f,0x3d000e,0x3d000d,0x3c0208,0x3c0209,0x3b020a,0x3b020b,0x3a020c,0x3a020d,0x39030e,0x39030f,0x38030f,0x380310,0x370311,0x360312]
  | 43 => #[0x350313,0x2a0011350414,0x160006340414,0x2b0011340415,0x180006330415,0x2c0011330416,0x1a0006320416,0x2e0011320417,0x1d0007310417,0x300011310418,0x200008300418,0x320012300419,0x3700172f0519,0x45001f2f051a,0x3b00192e051a,0x3f001a2d051b,0x43001b2c051c,0x3800152b051c,0x4c00232a061d,0x51002529061e,0x350c0e,0x360c0d,0x370c0c,0x380c0a,0x3a0d08,0x170016400e02,0x320031410f04,0x3a0038410f05,0x4e004b420f07,0x550051420f08,0x5b0056420f09,0x6d0066430f0b,0x6e006743100b,0x75006d43100c,0x7b007243100d,0x82007743100e,0x89007d43100f,0x900082431010,0x960087431011,0x9a0089421012,0x9c008b421112,0xa30090421113,0xaa0095421114,0xae0098411115,0xb5009c411116,0xbc00a1411117,0xba009f401117,0xc100a3401118,0xc300a7401218,0xc700a83f1219,0xce00ad3f121a,0xcb00aa3e121a,0xd200ae3e121b,0xcf00ac3d121b,0xd600b03d121c,0xd300ad3c121c,0xd700af3b121d,0xda00b33b131d,0xd700b03a131d,0xdf00b53a131e,0xd600ae34141f,0xd300ab33141f,0xd000a832141f,0xd200ac32151f]
  | 44 => #[0xc900a632151e,0xc600a331151e,0xbd009d31151d,0xb9009930151d,0xaf009230151c,0xa8008e30161b,0xa4008a2f161b,0x9a00822f161a,0x8f007a2f1619,0x94007e301619,0x890076301618,0x7e006c301617,0x730063301616,0x6f0061311715,0x630056311714,0x55004a311713,0x4f0044321712,0x3e0035321711,0x37002f331710,0x12000c34170e,0xae00a44a1a10,0xbd00b14b1a12,0xd700c64d1b15,0xde00cb4d1b16,0xe500d04d1b17,0xee00d74e1b18,0xf500dc4e1b19,0xfc00e14e1b1a,0x10300e54e1b1b,0x11200ef4d1c1d,0x10f00ec461d1e,0x10d00eb451d1e,0x10b00e9441d1e,0x10400e4441d1d,0x10200e3431d1d,0xf800dc421d1c,0xee00d4411d1b,0x9d00923c1e13,0x94008a3c1e12,0x8c00833c1e11,0x82007a3c1e10,0x7900723c1e0f,0x7000693c1e0e,0x6600603c1e0d,0x5b00573c1e0c,0x51004d3c1e0b,0x4500423c1e0a]
  | _ => #[]

def packedEntryPartB (i : ℕ) : ℕ := ((packedRowsPartB (i/64))[i%64]?).getD 0
def packedBinPartB (i : ℕ) : Bin :=
  ⟨packedEntryPartB i%256,(packedEntryPartB i >>> 8)%256,((packedEntryPartB i >>> 16)%256:ℤ)-64⟩
def packedHeightsPartB (i : ℕ) : ℕ×ℕ := ((packedEntryPartB i >>> 24)%65536,(packedEntryPartB i >>> 40)%65536)
def validPackedPartB (i : ℕ) : Prop :=
  localGridPartB.valid 6 1 localCapsPartB (470/1000) (500/1000) (packedBinPartB i) (packedHeightsPartB i)
instance (i : ℕ) : Decidable (validPackedPartB i) := by unfold validPackedPartB; infer_instance
def refAtPartB (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOKPartB (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAtPartB a i
  let s := localGridPartB.bin 7 1 phase i
  let t := packedBinPartB k
  k < 2863 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
instance (phase : Phase) (a : Array ℕ) (i : ℕ) : Decidable (refOKPartB phase a i) := by
  unfold refOKPartB
  infer_instance
theorem bin_eqPartB (s t : Bin) (x : s.x=t.x) (y : s.y=t.y) (z : s.prod=t.prod) : s=t := by
  cases s
  cases t
  simp_all

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_0PartB : ∀ i : Fin 32, validPackedPartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_32PartB : ∀ i : Fin 32, validPackedPartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_64PartB : ∀ i : Fin 32, validPackedPartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_96PartB : ∀ i : Fin 32, validPackedPartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_128PartB : ∀ i : Fin 32, validPackedPartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_160PartB : ∀ i : Fin 32, validPackedPartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_192PartB : ∀ i : Fin 32, validPackedPartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_224PartB : ∀ i : Fin 32, validPackedPartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_256PartB : ∀ i : Fin 32, validPackedPartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_288PartB : ∀ i : Fin 32, validPackedPartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_320PartB : ∀ i : Fin 32, validPackedPartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_352PartB : ∀ i : Fin 32, validPackedPartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_384PartB : ∀ i : Fin 32, validPackedPartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_416PartB : ∀ i : Fin 32, validPackedPartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_448PartB : ∀ i : Fin 32, validPackedPartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_480PartB : ∀ i : Fin 32, validPackedPartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_512PartB : ∀ i : Fin 32, validPackedPartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_544PartB : ∀ i : Fin 32, validPackedPartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_576PartB : ∀ i : Fin 32, validPackedPartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_608PartB : ∀ i : Fin 32, validPackedPartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_640PartB : ∀ i : Fin 32, validPackedPartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_672PartB : ∀ i : Fin 32, validPackedPartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_704PartB : ∀ i : Fin 32, validPackedPartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_736PartB : ∀ i : Fin 32, validPackedPartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_768PartB : ∀ i : Fin 32, validPackedPartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_800PartB : ∀ i : Fin 32, validPackedPartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_832PartB : ∀ i : Fin 32, validPackedPartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_864PartB : ∀ i : Fin 32, validPackedPartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_896PartB : ∀ i : Fin 32, validPackedPartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_928PartB : ∀ i : Fin 32, validPackedPartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_960PartB : ∀ i : Fin 32, validPackedPartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_992PartB : ∀ i : Fin 32, validPackedPartB (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1024PartB : ∀ i : Fin 32, validPackedPartB (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1056PartB : ∀ i : Fin 32, validPackedPartB (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1088PartB : ∀ i : Fin 32, validPackedPartB (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1120PartB : ∀ i : Fin 32, validPackedPartB (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1152PartB : ∀ i : Fin 32, validPackedPartB (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1184PartB : ∀ i : Fin 32, validPackedPartB (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1216PartB : ∀ i : Fin 32, validPackedPartB (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1248PartB : ∀ i : Fin 32, validPackedPartB (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1280PartB : ∀ i : Fin 32, validPackedPartB (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1312PartB : ∀ i : Fin 32, validPackedPartB (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1344PartB : ∀ i : Fin 32, validPackedPartB (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1376PartB : ∀ i : Fin 32, validPackedPartB (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1408PartB : ∀ i : Fin 32, validPackedPartB (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1440PartB : ∀ i : Fin 32, validPackedPartB (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1472PartB : ∀ i : Fin 32, validPackedPartB (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1504PartB : ∀ i : Fin 32, validPackedPartB (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1536PartB : ∀ i : Fin 32, validPackedPartB (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1568PartB : ∀ i : Fin 32, validPackedPartB (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1600PartB : ∀ i : Fin 32, validPackedPartB (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1632PartB : ∀ i : Fin 32, validPackedPartB (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1664PartB : ∀ i : Fin 32, validPackedPartB (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1696PartB : ∀ i : Fin 32, validPackedPartB (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1728PartB : ∀ i : Fin 32, validPackedPartB (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1760PartB : ∀ i : Fin 32, validPackedPartB (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1792PartB : ∀ i : Fin 32, validPackedPartB (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1824PartB : ∀ i : Fin 32, validPackedPartB (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1856PartB : ∀ i : Fin 32, validPackedPartB (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1888PartB : ∀ i : Fin 32, validPackedPartB (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1920PartB : ∀ i : Fin 32, validPackedPartB (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1952PartB : ∀ i : Fin 32, validPackedPartB (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1984PartB : ∀ i : Fin 32, validPackedPartB (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2016PartB : ∀ i : Fin 32, validPackedPartB (2016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2048PartB : ∀ i : Fin 32, validPackedPartB (2048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2080PartB : ∀ i : Fin 32, validPackedPartB (2080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2112PartB : ∀ i : Fin 32, validPackedPartB (2112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2144PartB : ∀ i : Fin 32, validPackedPartB (2144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2176PartB : ∀ i : Fin 32, validPackedPartB (2176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2208PartB : ∀ i : Fin 32, validPackedPartB (2208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2240PartB : ∀ i : Fin 32, validPackedPartB (2240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2272PartB : ∀ i : Fin 32, validPackedPartB (2272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2304PartB : ∀ i : Fin 32, validPackedPartB (2304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2336PartB : ∀ i : Fin 32, validPackedPartB (2336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2368PartB : ∀ i : Fin 32, validPackedPartB (2368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2400PartB : ∀ i : Fin 32, validPackedPartB (2400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2432PartB : ∀ i : Fin 32, validPackedPartB (2432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2464PartB : ∀ i : Fin 32, validPackedPartB (2464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2496PartB : ∀ i : Fin 32, validPackedPartB (2496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2528PartB : ∀ i : Fin 32, validPackedPartB (2528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2560PartB : ∀ i : Fin 32, validPackedPartB (2560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2592PartB : ∀ i : Fin 32, validPackedPartB (2592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2624PartB : ∀ i : Fin 32, validPackedPartB (2624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2656PartB : ∀ i : Fin 32, validPackedPartB (2656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2688PartB : ∀ i : Fin 32, validPackedPartB (2688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2720PartB : ∀ i : Fin 32, validPackedPartB (2720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2752PartB : ∀ i : Fin 32, validPackedPartB (2752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2784PartB : ∀ i : Fin 32, validPackedPartB (2784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2816PartB : ∀ i : Fin 32, validPackedPartB (2816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2848PartB : ∀ i : Fin 15, validPackedPartB (2848+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCertPartB (i : ℕ) (hi : i < 2863) : validPackedPartB i := by
  by_cases h0 : i < 32
  · have hh := validCert_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := validCert_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := validCert_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := validCert_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := validCert_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := validCert_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := validCert_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := validCert_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := validCert_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := validCert_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := validCert_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := validCert_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := validCert_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := validCert_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := validCert_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := validCert_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := validCert_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := validCert_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := validCert_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := validCert_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := validCert_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := validCert_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := validCert_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := validCert_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := validCert_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := validCert_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := validCert_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := validCert_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := validCert_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := validCert_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := validCert_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := validCert_992PartB ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := validCert_1024PartB ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := validCert_1056PartB ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := validCert_1088PartB ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := validCert_1120PartB ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := validCert_1152PartB ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := validCert_1184PartB ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := validCert_1216PartB ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := validCert_1248PartB ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := validCert_1280PartB ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := validCert_1312PartB ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := validCert_1344PartB ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := validCert_1376PartB ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := validCert_1408PartB ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := validCert_1440PartB ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := validCert_1472PartB ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := validCert_1504PartB ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := validCert_1536PartB ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := validCert_1568PartB ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := validCert_1600PartB ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := validCert_1632PartB ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := validCert_1664PartB ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := validCert_1696PartB ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := validCert_1728PartB ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := validCert_1760PartB ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := validCert_1792PartB ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := validCert_1824PartB ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := validCert_1856PartB ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := validCert_1888PartB ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := validCert_1920PartB ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := validCert_1952PartB ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := validCert_1984PartB ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2016 : i < 2048
  · have hh := validCert_2016PartB ⟨i-2016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2048 : i < 2080
  · have hh := validCert_2048PartB ⟨i-2048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2080 : i < 2112
  · have hh := validCert_2080PartB ⟨i-2080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2112 : i < 2144
  · have hh := validCert_2112PartB ⟨i-2112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2144 : i < 2176
  · have hh := validCert_2144PartB ⟨i-2144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2176 : i < 2208
  · have hh := validCert_2176PartB ⟨i-2176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2208 : i < 2240
  · have hh := validCert_2208PartB ⟨i-2208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2240 : i < 2272
  · have hh := validCert_2240PartB ⟨i-2240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2272 : i < 2304
  · have hh := validCert_2272PartB ⟨i-2272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2304 : i < 2336
  · have hh := validCert_2304PartB ⟨i-2304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2336 : i < 2368
  · have hh := validCert_2336PartB ⟨i-2336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2368 : i < 2400
  · have hh := validCert_2368PartB ⟨i-2368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2400 : i < 2432
  · have hh := validCert_2400PartB ⟨i-2400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2432 : i < 2464
  · have hh := validCert_2432PartB ⟨i-2432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2464 : i < 2496
  · have hh := validCert_2464PartB ⟨i-2464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2496 : i < 2528
  · have hh := validCert_2496PartB ⟨i-2496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2528 : i < 2560
  · have hh := validCert_2528PartB ⟨i-2528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2560 : i < 2592
  · have hh := validCert_2560PartB ⟨i-2560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2592 : i < 2624
  · have hh := validCert_2592PartB ⟨i-2592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2624 : i < 2656
  · have hh := validCert_2624PartB ⟨i-2624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2656 : i < 2688
  · have hh := validCert_2656PartB ⟨i-2656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2688 : i < 2720
  · have hh := validCert_2688PartB ⟨i-2688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2720 : i < 2752
  · have hh := validCert_2720PartB ⟨i-2720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2752 : i < 2784
  · have hh := validCert_2752PartB ⟨i-2752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2784 : i < 2816
  · have hh := validCert_2784PartB ⟨i-2784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2816 : i < 2848
  · have hh := validCert_2816PartB ⟨i-2816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_2848PartB ⟨i-2848,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0PartB : Phase := ⟨146,36,400,16⟩
def refs0PartB : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x1a00190018001800170016001500140013001200110010000f000e000d000c,0x23002300230022002200210021002100200020001f001f001e001d001c001b,0x2a002a002a002a002900290028002800280027002600260025002400240024,0x2d002d002d002b002c002c002c002c002c002c002c002c002b002b002b002b,0x320032003200320031003100310030002f002f002f002f002e002e002d002d,0x3b003a00390038003700370036003600350035003500340034003400330033,0x46004600450044004300420042004100400040003f003f003e003e003d003c,0x5100500050004f004e004e004d004c004c004b004a004a0049004800480047,0x5b005a005a0059005800580057005600560055005400540053005300520052,0x65006400640063006300620061006100600060005f005e005e005d005c005c,0x6f006e006d006c006c006b006b006b006a006a006900690068006800670066,0x7a007a00790078007700770077007600750075007400730072007200710070,0x80007f007f007f007f007e007e007e007e007d007d007d007c007c007b007a,0x85008500840084008400830082008200820082008200820081008000800080,0x8e008e008d008d008c008b008a008900890088008800870086008600850085,0x9a0099009800970096009600950094009300930092009200910090008f008f,0xa700a700a600a500a400a300a200a200a100a000a0009f009e009d009c009b,0xb300b300b200b200b100b000af00af00ae00ad00ac00ac00ab00aa00a900a8,0xc100c000bf00bf00be00bd00bc00bb00ba00b900b800b700b600b600b500b4,0xca00c900c900c800c800c700c700c600c600c500c500c400c300c200c200c1,0xd100d000d000cf00cf00ce00ce00ce00ce00cd00cd00cc00cb00cb00ca00ca,0xd800d700d700d600d600d600d500d500d500d400d400d300d200d200d200d1,0xdf00df00df00de00dd00dd00dc00dc00dc00db00db00da00da00d900d800d8,0xe900e900e800e700e600e500e400e400e400e300e300e300e200e100e100e0,0xf300f300f200f200f100f000ef00ef00ee00ed00ed00ec00ec00eb00eb00ea,0x10000ff00fe00fd00fc00fc00fb00fa00f900f800f700f700f600f500f500f4,0x10e010d010c010b010a010a0109010801070107010601050104010301020101,0x11c011b011a01190118011701160115011401140113011201110110010f010f,0x129012801270126012601250125012401230122012101200120011f011e011d,0x1320132013201310130012f012e012e012e012d012d012d012c012c012b012a,0x135013501350134013401340134013401340133013301330133013301330132,0x13d013c013b013a013a01390139013801370137013701370137013601360135,0x148014701460145014401440143014201410140013f013f013f013e013e013d,0x1520152015101500150014f014f014e014d014c014b014a014a014901490148,0x15d015d015c015b015b015a0159015901580157015601550155015401530153,0x166016601650164016401630163016301630162016101610160015f015f015e,0x17301720172017101700170016f016e016d016c016b016a0169016901680167,0x17e017d017c017b017b017a017a017901780177017601760175017501740174,0x1870186018601850184018301830182018201820181018101800180017f017f,0x18f018e018d018d018d018d018d018c018c018c018b018a0189018801880188,0x191019101910191019101900190018f018f018f018f018f018f018f018f018f,0x19a019901980198019701960196019501950194019401930193019301920191,0x1a501a401a401a301a301a201a101a0019f019e019e019d019d019c019b019a,0x1b301b201b101b001af01ae01ad01ac01ab01aa01a901a901a801a701a601a5,0x1c101c001bf01bf01be01be01bd01bc01bb01ba01b901b801b701b601b501b4,0x1cc01cb01ca01ca01c901c801c801c701c601c601c501c401c401c301c201c2,0x1d701d701d601d501d401d301d201d201d101d101d001d001cf01ce01ce01cd,0x1e101e101e001e001e001df01df01de01de01dd01dc01db01da01d901d801d8,0x1ea01e901e901e801e701e701e701e601e601e501e401e401e301e301e201e1,0x1f101f101f001ef01ef01ef01ee01ed01ed01ec01ec01ec01eb01eb01eb01ea,0x1f701f701f601f601f601f501f501f501f401f401f401f301f301f201f201f1,0x20001ff01fe01fe01fd01fd01fc01fb01fa01fa01fa01f901f901f801f801f8,0x20b020b020a0209020802070206020502040204020302020202020102010200,0x21802180217021702160215021402130212021102100210020f020e020d020c,0x225022402240223022202210220021f021f021e021d021d021c021b021a0219,0x2300230022f022e022d022c022b022b022a0229022902280227022702260226,0x238023802370237023702360236023602350235023402340233023302320231,0x23e023e023d023c023c023b023b023b023a023a023a023a0239023902390239,0x24302430242024202420241024102410241024002400240023f023f023f023f,0x24c024c024b024a024a02490248024702470247024602460246024502450244,0x25802570256025602550254025302530252025102510250024f024e024e024d,0x262026102600260025f025f025e025d025d025c025c025b025a025a02590259,0x26c026b026a02690268026802670266026602650264026402630262]
def localHeights0PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs0PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_0PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_32PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_64PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_96PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_128PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_160PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_192PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_224PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_256PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_288PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_320PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_352PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_384PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_416PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_448PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_480PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_512PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_544PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_576PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_608PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_640PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_672PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_704PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_736PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_768PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_800PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_832PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_864PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_896PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_928PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_960PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_992PartB : ∀ i : Fin 32, refOKPartB localPhase0PartB refs0PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase0PartB refs0PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked0_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked0_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked0_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked0_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked0_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked0_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked0_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked0_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked0_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked0_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked0_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked0_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked0_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked0_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked0_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked0_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked0_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked0_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked0_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked0_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked0_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked0_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked0_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked0_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked0_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked0_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked0_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked0_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked0_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked0_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked0_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase0PartB localHeights0PartB i := by
  have ok := refChecked0PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase0PartB i = packedBinPartB (refAtPartB refs0PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights0PartB i).1+(localHeights0PartB i).2) := by decide +kernel

def localPhase1PartB : Phase := ⟨146,36,416,16⟩
def refs1PartB : Array ℕ := #[0x270026f004a004a026e004c004c026d004e004e004f00500051005100520000,0x1a00190018001800170016001500140013001200110010000f000e000d0271,0x23002300230022002200210021002100200020001f001f001e001d001c001b,0x2e002e002e002a002900290028002800280027002600260025002400240024,0x2d002d002d002d02720272027202720272027202720272002d002d002d002d,0x320032003200320031003100310030002f002f002f002f002e002e002d002d,0x3b003a00390038003700370036003600350035003500340034003400330033,0xe000e02770010027600130013027502740274027302730019003e003d003c,0x5100500050004f004e004e004d004c004c004b004a004a0049027002700278,0x5b005a005a0059005800580057005600560055005400540053005300520052,0x279006400640063006300620061006100600060005f005e005e005d005c005c,0x6f006f028102800280027f027f027f027e027e027d027d027c027c027b027a,0x282007a00790078007700770077007600750075007400730072007200710070,0x80028702870287028702860286028602860285028502850284028402830282,0x28b028b028a028a028a02890288008200820082008200820081008000800080,0x28f008e008d008d008c008b008a008a008a028e028e028d028c028c028b028b,0x9a029a02990298029702970296029502940294029302930292029102900290,0x2a402a402a302a202a102a0029f029f029e029d029d029c029b009d009c009b,0x2ae02ae02ad02ad02ac02ab02aa02aa02a902a802a700ac00ab00ab02a602a5,0x2bc02bb02ba02ba02b902b802b702b602b502b402b302b202b102b102b002af,0x2c502c402c402c302c302c202c202c102c102c002c002bf02be02bd02bd02bc,0x2cb02ca02ca02c902c902c802c802c802c802c702c700cd02c602c602c502c5,0x2d302d202d202d102d102d102d002d002d002cf02cf02ce02cd02cc02cc02cb,0x2da02da02da02d902d802d802d702d702d702d602d602d502d502d502d402d3,0x2e302e302e202e202e102e002df02df02df02de02de02de02dd02dc02dc02db,0x2ec02ec02eb02eb02ea02ea02e902e902e802e702e702e602e602e502e502e4,0x2f802f702f602f502f402f402f302f202f102f102f002f002ef02ee02ee02ed,0x307030603050304030303020301030002ff02ff02fe02fd02fc02fb02fa02f9,0x31503140313031203110310030f030e030d030d030c030b030a030903080308,0x32203210320031f031f031e031e031d031c031b031a03190319031803170316,0x329032903290328032703270326032603260325032503250324032403230323,0x32c032c032c032b032b032b032b032b032b032a032a032a032a032a032a0329,0x333033203310331033103300330032f032e032d032d032d032d032c032c032c,0x33e033d033c033b033a03390338033703360336033503350335033403340333,0x348034803470346034603450345034403430342034103400340033f033f033e,0x3530353016a03520352035103500350034f034e034d034c034c034b034a0349,0x358035803550356035603570357035703570356035501650166016701670354,0x17301720172017101700170016f016e016d016c016b035c035b035b035a0359,0x360035f035e035d035d017a017a017901780177017601760175017501740174,0x36a036903690368036703660366036503650365036403630362036203610361,0x1900190036f036f036f036f036f036e036e036e036d036d036c036b036b036b,0x372037103710371037103700370037003700370037001900190019001900190,0x37b037a03790379037803770377037603760375037503740374037403730372,0x38603850385038403840383038203810380037f037f037e037e037d037c037b,0x393039203910390038f038e038d038c038b038a038903890388038803870386,0x3a103a0039f039f039e039e039d039c039b039a039903980397039603950394,0x3ab03ab03aa03aa03a903a803a803a703a603a603a503a403a403a303a203a2,0x3b603b603b503b403b303b303b203b203b103b103b003af03ae03ad03ad03ac,0x3c103c103c003bf03bf03be03be03bd03bd03bc03bb03bb03ba03b903b803b7,0x3c903c803c803c803c703c703c703c603c603c503c403c403c303c303c203c1,0x3d003d003cf03ce03ce03ce03cd03cd03cd03cc03cc03cb03ca03ca03ca03c9,0x3d703d603d503d503d503d403d403d403d303d303d303d203d203d103d103d0,0x3e103e003df03de03dd03dd03dc03db03da03da03da03d903d903d803d803d8,0x3ec03ec03eb03ea03e903e803e703e603e503e503e403e303e303e203e203e1,0x3f803f803f703f703f6021603f503f403f303f203f103f103f003ef03ee03ed,0x40504040404040304020401040003ff03ff03fe03fd03fd03fc03fb03fa03f9,0x40f040f040e040d040c022d040b040b040a0409040904080407040704060406,0x417041704160237023704150415041504140414041304130412041204110410,0x23e023e023d023d023d041a041a041a04190419041904190418041804180418,0x41f041f041e041e041e041d041d041d041d041c041c041c041b041b041b023f,0x426042604250424042404230422042104210247024602460246024502450420,0x25802570256025602550254025302530252042b042b042a0429042804280427,0x43504340433043304320432043104300430042f042f042e042d042d042c0259,0x26c026b026a02690268026802670266026602650264026402630435]
def localHeights1PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs1PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_0PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_32PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_64PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_96PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_128PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_160PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_192PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_224PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_256PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_288PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_320PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_352PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_384PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_416PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_448PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_480PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_512PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_544PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_576PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_608PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_640PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_672PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_704PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_736PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_768PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_800PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_832PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_864PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_896PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_928PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_960PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_992PartB : ∀ i : Fin 32, refOKPartB localPhase1PartB refs1PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase1PartB refs1PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked1_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked1_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked1_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked1_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked1_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked1_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked1_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked1_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked1_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked1_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked1_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked1_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked1_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked1_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked1_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked1_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked1_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked1_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked1_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked1_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked1_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked1_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked1_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked1_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked1_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked1_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked1_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked1_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked1_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked1_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked1_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase1PartB localHeights1PartB i := by
  have ok := refChecked1PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase1PartB i = packedBinPartB (refAtPartB refs1PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights1PartB i).1+(localHeights1PartB i).2) := by decide +kernel

def localPhase2PartB : Phase := ⟨146,36,432,16⟩
def refs2PartB : Array ℕ := #[0x270026f004a004a026e004c004c026d004e004e004f00500051005100520053,0x1a00190018001800170016001500140013001200110010000f000e000d0271,0x436043604360022002200210021002100200020001f001f001e001d001c001b,0x2e002e002e002e002f002f0030003000300031043804380032043704370437,0x2d002d002d002d02720272027202720272027202720272002d002d002d002d,0x320032003200320031003100310030002f002f002f002f002e002e002d002d,0x43e001d043d001f043c043c043b043b043a043a043a04390439003400330033,0xe000e027700100276001300130275027402740273027300190019043f001b,0x5100500050004f004e004e004d004c004c004b004a004a0049027002700278,0x440005a005a0059005800580057005600560055005400540053005300520052,0x279044904490448044804470446044604450445044404430443044204410441,0x44a006f028102800280027f027f027f027e027e027d027d027c027c027b027a,0x282028204540453045204520452045104500450044f044e044d044d044c044b,0x4560455045504550455041b041b028602860285028502850284028402830282,0x458028b028a028a028a02890288028802880288028802880457045604560456,0x28f028f045f045f045e045d045c045c045c045b045b045a0459045904580458,0x4660465046404630462046204610460040c040c040e040e040f029102900290,0x4700470046f046e046d046c046b046b046a04030403029c029b046904680467,0x479047904780478047704760475047503f6047403f702a70473047304720471,0x485048404830483048204810480047f047e03ea03eb047d047c047c047b047a,0x48e048d048d048c048c048b048b048a048a0489048904880487048604860485,0x495049404940493049304920492049204920491049104910490048f048e048e,0x49c049b049b049a049a049a0499049904990498049804970496049604960495,0x4a304a304a304a204a104a0049f049f049f049e049e049d049d049d049c049c,0x4ac04ac04ab04ab04aa04a904a804a804a804a704a704a704a604a504a504a4,0x4b604b504b404b404b304b304b204b204b104b004b004af04af04ae04ae04ad,0x4c304c204c104c004bf04be04bd04bc04bb04bb04ba04ba04b904b804b804b7,0x4d104d004cf04ce04cd04cd04cc04cb04ca04ca04c904c804c704c604c504c4,0x4e004df04de04dd04dc04db04da04d904d804d804d704d604d504d404d304d2,0x4ed04ec04eb04ea04ea04e904e904e804e704e604e504e404e404e304e204e1,0x4f504f504f504f404f304f304f204f204f204f104f104f104f004f004ef04ee,0x4f804f804f804f704f704f704f704f704f704f604f604f604f604f604f604f5,0x4ff04fe04fd04fd04fd04fc04fc04fb04fa04fa04fa04fa04fa04f904f904f8,0x50a0509050805070506050605050504050305020501050105010500050004ff,0x5140514051305120512051105110510050f050e050d050c050c050b050b050a,0x51d051d035c051c051c051b016e016e051a0519051805170517051605150515,0x35803580355035603560357035703570357035603550355035803590359051e,0x522052105210520051f0170016f016e016d016c016b035c035b035b035a0359,0x52e052d052c052b052b052a052a052905280527052605250524052405230523,0x4ff0536053605350534053305330532053205320531053105300530052f052f,0x4f7037004f904f904f904f904f9053a053a053a04fc05390538053705370537,0x4f604f604f604f604f6053b053b04f704f704f704f704f704f704f704f704f7,0x540053f04f104f1053e04f204f204f304f304f404f4053d053d04f5053c04f6,0x4e304e404e404e604e60543054204e9054104ea04ea04ec04ec04ed04ee0540,0x54904d5054804d7054704d8054604da04db0545054404de04e004e004e204e3,0x4c604c8054e054e054d04ca04cb04cc054c04cd04ce04cf054b04d1054a04d2,0x553055304ba04ba055205510551055004be04be054f04c204c204c304c504c5,0x55d055d055c055b055a055a0559055905580558055705570556055505550554,0x566056605650565056505640564056305630562056105610560055f055e055e,0x56e049b049b049b056d056d056d056c056c056b056a05690568056805670566,0x574057305720571057105710570057005700498049804980499056f056f056e,0x57b057b057a0579057905780578057805770577057705760576057505750574,0x585058405830583058205810580057f057e057e057e057d057d057c057c057c,0x47c047c02b302b4058a047f0480058904820482058805870587058605860585,0x473047302a702a702a903f60475058c04760477047804780479058b047a047b,0x469029c029c029d058e046a046b046c046c046e046f046f0470058d04710472,0x29202920293040d040c040c0461046104620463046304640466046604680468,0x4170417041604160416059205920592045e045e05910591059005900290058f,0x455045505960596059605950595059505940594059405940593059305930418,0x59805980597059705970284028402840284041c041c041c041b041b041b041b,0x426042604250424042404230422042104210421059a059a059a059905990454,0x5a505a405a305a305a205a105a005a0059f059e059e059d059c059b059b0427,0x43504340433043304320432043104300430042f042f042e042d042d042c042c,0x530053005405ac05ab00560057005705aa05a905a905a805a705a705a60435]
def localHeights2PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs2PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_0PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_32PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_64PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_96PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_128PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_160PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_192PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_224PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_256PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_288PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_320PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_352PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_384PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_416PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_448PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_480PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_512PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_544PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_576PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_608PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_640PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_672PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_704PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_736PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_768PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_800PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_832PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_864PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_896PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_928PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_960PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_992PartB : ∀ i : Fin 32, refOKPartB localPhase2PartB refs2PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase2PartB refs2PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked2_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked2_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked2_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked2_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked2_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked2_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked2_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked2_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked2_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked2_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked2_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked2_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked2_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked2_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked2_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked2_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked2_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked2_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked2_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked2_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked2_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked2_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked2_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked2_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked2_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked2_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked2_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked2_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked2_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked2_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked2_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase2PartB localHeights2PartB i := by
  have ok := refChecked2PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase2PartB i = packedBinPartB (refAtPartB refs2PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights2PartB i).1+(localHeights2PartB i).2) := by decide +kernel

def localPhase3PartB : Phase := ⟨146,36,448,16⟩
def refs3PartB : Array ℕ := #[0x270026f004a004a026e004c004c026d004e004e004f00500051005100520053,0x5ae003e05ad001800170016001500140013001200110010000f000e000d0271,0x4360436043605b305b305b205b205b205b105b10038003805b0003a05af003c,0x2e002e002e002e002f002f0030003000300031043804380032043704370437,0x2d002d002d002d02720272027202720272027202720272002d002d002d002d,0x2500250025002500270027002700280029002900290029002a002e002d002d,0x43e001d043d001f043c043c043b043b043a043a043a04390439043905b405b4,0xe000e027700100276001300130275027402740273027300190019043f001b,0x200500050004f004e004e004d004c004c004b004a004a0049027002700278,0x44005b805b805b705b605b602680269026905b5026c026c0000000000010001,0x5b9044904490448044804470446044604450445044404430443044204410441,0x44a044a05c105c005c005bf05bf05bf05be05be05bd05bd05bc05bc05bb05ba,0x5c405c4042005c305c205c205c2045104500450044f044e044d044d044c044b,0x5c60455045504550455041b041b041b041b041c041c041c041d041d05c505c4,0x458045805ca05ca05ca05c905c805c805c805c805c805c805c705c605c605c6,0x5d105d105d005d0041405cf05ce05ce05ce05cd05cd05cc05cb045904580458,0x40705d404080409040a040a040b05d3022d022d022f040e040f05d204110411,0x3fc03fc03fd03fe05d703ff04000400040102230223040405d60405040605d5,0x3f003f003f103f103f203f303f503f5021605d8021703f703f803f803f903fa,0x5df05de05dd05dd03e505dc03e703e805db05da020a05d903ec03ec03ed03ee,0x5e805e705e705e605e605e505e505e405e405e305e305e205e105e005e005df,0x5ef05ee05ee05ed05ed05ec05ec05ec05ec05eb05eb05eb05ea05ea05e905e8,0x5f203c803c803c903c9056e056f056f056f03cc03cc05f105f005f005f005ef,0x5f805f805f805f705f605f605f505f505f505f405f405f305f305f305f205f2,0x60206010600060005ff05fe05fd05fd05fd05fc05fc05fc05fb05fa05fa05f9,0x60c060c060b060b060a06090608060806070606060606050605060406040603,0x3a303a403a5061403a603a60613061206110611061003aa060f060e060e060d,0x396061b0398061a0619039a039c039d039e039e039f03a00618061706160615,0x388062103890620038a038b038c061f061e038e0390061d0392061c03940394,0x37d06270626037f037f03810381038203830384062503850385062406230622,0x37403740374037503760376062806280628037903790379037b037b037c037c,0x36f036f036f0190019003700370037003700371037103710371037103710374,0x36a062d062c062c062c036d036d062b062a0629062906290629036f036f036f,0x638063706360635063406330632063106300630062f062f062f062e062e036a,0x6420642064106400640063f063f063e063d063c063b063a063a063906390638,0x51d051d035c051c051c051b016e016e051a0519051806450645064406430643,0x16601660165016401640357035703570357035603550355035803590359051e,0x64d064c064c064b064a064a06490350064806470646016a0169016901680167,0x65806570656065506550654065406530652065106500650064f064f064e064e,0x333066106610660065f065e065e065d065d065d065c065b065a065a06590659,0x53b053b032c032c032c032c032c066406640664033003300663066206620662,0x665032a032a032a032a032b032b032b032b032b032b032b032b053b053b053b,0x324066903250325066806670667032703270328032803290329032906660665,0x66c03190319031b031b031c031d031e066b066a066a03210321032203230324,0x672030a06710670066f030d066e030f031003110313031303150315066d066c,0x2fb02fd02fe02fe02ff02ff0300030106760302067503050674030706730308,0x67d067d067c02f0067b067a067a067902f402f402f602f702f70678067702fa,0x688068806870686068506850684068306820682068106810680067f067f067e,0x692069206910691069106900690068f068f068e068d068c068b068a06890689,0x2d1069a069a069a069906990699069806980697069606960695069406930692,0x69e069e069d069c069c069c069b069b069b02cf02cf02cf02d002d002d002d1,0x6a406a406a306a306a306a206a206a206a106a106a106a006a0069f069f069e,0x6ad06ac06ab06ab06aa058206a906a806a706a706a706a606a606a506a506a5,0x2b102b100b800b906b202b602b706b102b902b906b006af06af06ae06ae06ad,0xab00ab00ac00ac00ae02a902aa06b402ab02ac02ad02ad02ae06b302af02b0,0x9d009f009f029d058e029e029f02a002a002a202a302a302a406b502a502a6,0x2920292029306b602940294029602960297029802980299009a009a009c009c,0x6bb06bb06ba06ba06ba06b906b906b9008c008c06b806b806b706b7008f058f,0x287028706be06be06be06bd06bd06bd06bc0594059405940593059305930593,0x598059805970597059702840284028402840285028502850286028602860286,0x6c606c606c506c406c406c306c206c106c106c106c006c006c006bf06bf0454,0x5a505a405a305a305a205a105a005a0059f059e059e059d059c059b059b06c7,0x6d106d006cf06cf06ce06ce06cd06cc06cc06cb06cb06ca06c906c906c8042c,0x530053005405ac05ab00560057005705aa05a905a905a805a705a705a606d1]
def localHeights3PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs3PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_0PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_32PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_64PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_96PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_128PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_160PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_192PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_224PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_256PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_288PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_320PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_352PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_384PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_416PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_448PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_480PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_512PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_544PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_576PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_608PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_640PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_672PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_704PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_736PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_768PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_800PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_832PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_864PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_896PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_928PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_960PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_992PartB : ∀ i : Fin 32, refOKPartB localPhase3PartB refs3PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase3PartB refs3PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked3_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked3_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked3_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked3_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked3_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked3_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked3_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked3_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked3_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked3_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked3_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked3_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked3_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked3_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked3_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked3_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked3_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked3_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked3_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked3_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked3_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked3_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked3_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked3_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked3_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked3_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked3_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked3_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked3_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked3_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked3_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase3PartB localHeights3PartB i := by
  have ok := refChecked3PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase3PartB i = packedBinPartB (refAtPartB refs3PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights3PartB i).1+(localHeights3PartB i).2) := by decide +kernel

def localPhase4PartB : Phase := ⟨182,37,400,16⟩
def refs4PartB : Array ℕ := #[0xc000a06d506d5000806d40007000606d30005000406d20002000200010000,0x6db001a06da001806d90016001606d8001406d700110011000f000f06d6000c,0x6e10023002306e0002206df06df002106de06de06dd06dd001e001e06dc001c,0x2a002a002a002a002a0029002800280028002800260026002606e200240024,0x2d002d002d002b002b002b002b002b002b002b002b002b002b002b002b002b,0x6e706e606e606e606e506e506e5003106e406e406e4002f002f002f06e306e3,0x6ef06ef06ee06ee06ed06ed06ec06ec06eb06ea06ea06e906e906e906e806e8,0x6f806f80045004506f706f606f606f506f406f406f306f306f206f106f0003d,0x510050005006fd004e004e004d06fc06fc004b06fb06fb004906fa06fa06f9,0x5b005a005a00590058005806ff06fe06fe0055005400540053005300520052,0x70b070a07090708070807070706070507040704070307020702070107000700,0x715071407130712071207110711071107100710070f070e070d070d070c070b,0x71e071e007b071d071d071c071c0078071b071b071a07190719071807170716,0x72207210721072107210720072007200720007f007f007f007e007e071f071e,0x726072607250725072507250724072407240723072307230722072207220722,0x8e008e07290729008b008b008a072807280727072700860086008607260726,0x9a00990098009700960096009400940093072b0092009200900090008f072a,0xa700a700a600a500a500a3072c00a200a100a000a0009f009e009d009c009b,0xb3072d00b200b200b100b000af00af00ae00ad00ac00ac00ab00aa00a900a8,0x73300c00732073200bd00bd073100ba00ba073002b200b7072f072f00b5072e,0x73c073b073b073a073a07390739073807380737073607350735073407340733,0x743074207420742074207410741074107410740073f073e073d073d073c073c,0x745074500d900d900d900d800d800d800d700d700d707440744074407430743,0x74d074c074c074c074b074a074a074907490748074707470747074607460746,0x75707570756075507540753075207520752075107500750074f074f074e074d,0x7600760075f075f075e075d075c075c075b075a075a07590759075807580757,0x10000ff00fd00fd00fc076600fb00fa076507640763076300f6076207620761,0x10e010d010c0767010a010a0109010801070107010601050104010301020101,0x11c011b011a01190118011701160115011401140113011201110110010f010f,0x129012801270126012601250125012401230122012101200120011f011e011d,0x1320132013201310130012f012e012e012e012d012d012d012c012c012b012a,0x769076907690769013501350135013501350768076807680768076807680132,0x76f076e076d076c076b076b076b076a076a076a076a01380138013801380769,0x77b077a0779077807770776077607750774077307720772077107700770076f,0x7880787078607850784078307830782078207810780077f077e077d077c077b,0x15d015d079107900790078f078e078e078d078c0157078b078b078a07890789,0x796016601650164016401630163016307950794079307930792015f015f015e,0x7a0079f079f079e079d079d079c016f079b079a016b07990798016901680797,0x7ad07ac07ab07aa07a907a807a707a607a507a507a407a407a307a307a207a1,0x18907b907b807b807b707b607b507b407b407b307b207b107b007af07ae07ad,0x18f018e018e018e018e018e018e07bd07bc07bc07bc07bb07ba07ba01890189,0x191019101910191019101900190018f018f018f018f018f018f018f018f018f,0x19a019901980198019701960196019501950194019401930193019301920191,0x1a501a401a401a301a301a201a101a0019f019e019e019d019d019c019b019a,0x1b307c301b101b101af01af01ad07c201ac07c107c001a907bf01a707be01a5,0x7c401c001bf01bf01be01be01be01bc01bb01ba01b901b801b701b601b501b5,0x7cc07cb07ca07ca01c901c807c907c807c707c701c501c407c607c501c201c2,0x7d607d607d507d507d407d307d207d207d107d107d007d007cf07ce07ce07cd,0x7e107e107e007df07df07de07dd07dc07dc07dc07db07da07d907d807d707d7,0x1ec01ec01ec07e907e807e807e707e707e607e607e507e407e407e407e307e2,0x7f007ef07ee07ee07ed07ed07ed07ec07eb07eb07eb07ea07ea07ea01ed01ed,0x7f707f707f507f607f507f407f407f407f307f307f307f207f107f007f007f0,0x80007ff07fe07fe07fd07fd07fc07fc07fb07fb07fb07fa07fa07f907f907f8,0x20b020b020a0209020802070205020508030803020308020802020108010800,0x21802180217021702160215021402130212021102100210020f020e020d020c,0x804022402240223022202210220021f021f021e021d021d021c021b021a0219,0x8090809022e022e08080807022b022b08060229022908050227022702260226,0x80f080f080e080e080e080d080d080d080c080c080b080b080a080a02310231,0x240024008140813081308120812081208110811081108110810081008100810,0x816081608160816081508150243024302430243024202420242024102410241,0x81e081e081e081d081d081d081c081c081b081b081a08190819081908180817,0x828082808270827082608250824082408230822082208210820081f081f081f,0x832083108300830082f082f082e082d082d082c082c082b082a082a08290829,0x26c026b026a02690836083602670266026608350834083408330832]
def localHeights4PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs4PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_0PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_32PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_64PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_96PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_128PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_160PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_192PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_224PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_256PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_288PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_320PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_352PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_384PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_416PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_448PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_480PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_512PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_544PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_576PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_608PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_640PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_672PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_704PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_736PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_768PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_800PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_832PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_864PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_896PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_928PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_960PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_992PartB : ∀ i : Fin 32, refOKPartB localPhase4PartB refs4PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase4PartB refs4PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked4_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked4_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked4_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked4_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked4_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked4_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked4_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked4_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked4_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked4_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked4_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked4_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked4_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked4_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked4_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked4_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked4_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked4_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked4_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked4_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked4_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked4_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked4_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked4_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked4_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked4_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked4_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked4_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked4_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked4_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked4_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase4PartB localHeights4PartB i := by
  have ok := refChecked4PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase4PartB i = packedBinPartB (refAtPartB refs4PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights4PartB i).1+(localHeights4PartB i).2) := by decide +kernel

def localPhase5PartB : Phase := ⟨182,37,416,16⟩
def refs5PartB : Array ℕ := #[0x271026f083a083a026e0839004c026d0838004e004f08370051005100520000,0x6db001a06da001806d90016001606d8001406d700110011000f000f06d60271,0x6e10023002306e0002206df06df002106de06de06dd06dd001e001e06dc001c,0x2e002e002e002a002a0029002800280028002800260026002606e200240024,0x2d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d,0x6e706e606e606e606e506e506e5003106e406e406e4002f002f002f06e306e3,0x6ef06ef06ee06ee06ed06ed06ec06ec06eb06ea06ea06e906e906e906e806e8,0x8410841027702770840083f083f083e083d083d083c083c083b06f106f0003d,0x510050005006fd004e004e004d06fc06fc004b06fb06fb0049084308430842,0x5b005a005a00590058005806ff06fe06fe0055005400540053005300520052,0x844070a07090708070807070706070507040704070307020702070107000700,0x7150715084c084b084b084a084a084a08490849084808470846084608450844,0x84d071e007b071d071d071c071c0078071b071b071a07190719071807170716,0x7220081008100810081008000800080008002870287028702860286084e084d,0x85108510850085008500850084f072407240723072307230722072207220722,0x28f008e07290729008b008b008a0853085308520852028c028c028c08510851,0x9a029a02990298029702970295029502940855029302930291029102900854,0x2a402a402a302a202a202a00856029f029e029d029d029c029b009d009c009b,0x2ae085702ad02ad02ac02ab02aa02aa02a902a802a700ac00ab00ab02a602a5,0x85c02bb085b085b02b802b8085a02b502b50859047d02b20858085802b006b3,0x865086408640863086308620862086108610860085f085e085e085d085d085c,0x86b086a086a086a086a086908690869086908680867073f0866086608650865,0xdb00db00da00da00da02d302d302d302d202d202d2086d086d086c086b086b,0x877087608760875087408730873087208720871087008700870086f086f086e,0x8800880087f087f087e087d087c087c087c087b087a087a0879087908780877,0x889088908880888088708860885088508840883088308820882088108810880,0x2f802f702f502f502f4088e02f302f2088d088d088c088c02ef088b088b088a,0x30703060305088f030303020301030002ff02ff02fe02fd02fc02fb02fa02f9,0x31503140313031203110310030f030e030d030d030c030b030a030903080308,0x32203210320031f031f031e031e031d031c031b031a03190319031803170316,0x329032903290328032703270326032603260325032503250324032403230323,0x32d032d032d0137013601360136013601360890089008900890089008900329,0x89608950894089403320332033208930893089208920891089108910891032d,0x8a108a0089f089e089d089c089c089b089a089a089908990898089708970896,0x8ae08ad08ac08ab08aa08a908a908a808a808a708a608a508a408a308a208a1,0x353035308b808b708b708b608b508b508b408b3034e08b208b208b108b008af,0x8be035803550356035603570357035708bd08bc08bb08ba08b9016701670354,0x7a0079f079f079e079d079d079c016f079b079a016b016b08c0035b035a08bf,0x8c508c408c308c208c107a807a707a607a507a507a407a407a307a307a207a1,0x36c08cf08ce08ce08cd08cd036708cc08cc08cb08ca08c908c808c708c608c5,0x19001900190019001900190019008d208d108d108d108d108d008d0036c036c,0x372037103710371037103700370037003700370037001900190019001900190,0x37b037a03790379037803770377037603760375037503740374037403730372,0x38603850385038403840383038203810380037f037f037e037e037d037c037b,0x39308d603910391038f038f038d08d5038c08d408d303890621038806220386,0x8d703a0039f039f039e039e039e039c039b039a039903980397039603950395,0x8de08de08dd08dd03a903a808dc08db08da08da03a503a408d908d803a203a2,0x8e808e808e708e708e608e608e508e508e408e408e308e208e108e008e008df,0x8f308f308f208f108f108f008ef08ee08ee08ee08ed08ed08ec08eb08ea08e9,0x3cb03cb03cb03cb08fa08fa08f908f808f708f708f608f508f508f508f408f4,0x8fe08fd08fc08fc08fb08fb08fb08fb03cf03cf03cf01ef01ef01ef01ee01ee,0x9050904090209030902090109010901090009000900090008ff08fe08fe08fe,0x90f090e090d090c090b090b090a090a09090909090909080908090709070906,0x3ec03ec03eb03ea03e903e803e603e60912091203e40911091103e20910090f,0x3f803f803f703f703f6021603f503f403f303f203f103f103f003ef03ee03ed,0x5d604040404040304020401040003ff03ff03fe03fd03fd03fc03fb03fa03f9,0x9150915040d040d09140808040b040b09130409040905d40407040704060406,0x91b091b091a080e080e09190919091909180918091709170916091604100410,0x2400240081408140814091e091e091e091d091d091d091d091c091c091c091c,0x920092009200920091f091f041f041f041f041f041e041e041e041d041d0241,0x92409240924092309230923092209220921081b081a08190819081908180818,0x828082808270827082608250824082408230928092809270926092509250925,0x932093109300930092f092f092e092d092d092c092c092b092a092a09290829,0x26c026b026a02690836083602670266026608350834083408330932]
def localHeights5PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs5PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_0PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_32PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_64PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_96PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_128PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_160PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_192PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_224PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_256PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_288PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_320PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_352PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_384PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_416PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_448PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_480PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_512PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_544PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_576PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_608PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_640PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_672PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_704PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_736PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_768PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_800PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_832PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_864PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_896PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_928PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_960PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_992PartB : ∀ i : Fin 32, refOKPartB localPhase5PartB refs5PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase5PartB refs5PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked5_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked5_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked5_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked5_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked5_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked5_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked5_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked5_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked5_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked5_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked5_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked5_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked5_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked5_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked5_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked5_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked5_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked5_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked5_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked5_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked5_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked5_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked5_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked5_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked5_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked5_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked5_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked5_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked5_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked5_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked5_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase5PartB localHeights5PartB i := by
  have ok := refChecked5PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase5PartB i = packedBinPartB (refAtPartB refs5PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights5PartB i).1+(localHeights5PartB i).2) := by decide +kernel

def localPhase6PartB : Phase := ⟨182,37,432,16⟩
def refs6PartB : Array ℕ := #[0x271026f083a083a026e0839004c026d0838004e004f08370051005100520053,0x6db001a06da001806d90016001606d8001406d700110011000f000f06d60271,0x9330436043606e0002206df06df002106de06de06dd06dd001e001e06dc001c,0x2e002e002e002e002e002f0030003000300030043804380438093404370437,0x2d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d,0x6e706e606e606e606e506e506e5003106e406e406e4002f002f002f06e306e3,0x93b093b093a093a09390939093809380937093609360935093506e906e806e8,0x8410841027702770840083f083f083e083d083d083c083c083b093d093c043f,0x510050005006fd004e004e004d06fc06fc004b06fb06fb0049084308430842,0x440005a005a00590058005806ff06fe06fe0055005400540053005300520052,0x844094809470946094609450944094309420942094109400940093f093e093e,0x9490715084c084b084b084a084a084a08490849084808470846084608450844,0x84d084d028309510951095009500453094f094f094e094d094d094c094b094a,0x9520457045704570457045604560080008002870287028702860286084e084d,0x95408510850085008500850084f084f084f0953095309530952095209520952,0x28f028f09570957045d045d045c095609560955095504590459045909540954,0x4660465046404630462046204600460040c0958040e040e05d2029102900854,0x4700470046f046e046e046c0959046b046a04030403029c029b046904680467,0x479095a04780478047704760475047503f6047403f702a70473047304720471,0x95f0484095e095e04810481095d047e047e095c05d9047d095b095b047b058b,0x96809670967096609660965096509640964096309620961096109600960095f,0x96f096e096e096e096e096d096d096d096d096c096b096b096a096909680968,0x49e049e049d02d502d502d402d402d4069a069a069a0971097109710970096f,0x979097809780978097709760976097509750974097309730973097209720972,0x9820982098109810980097f097e097e097e097d097c097c097b097b097a0979,0x98c098b098a098a098909880987098709860985098509840984098309830982,0x4c304c204c004c004bf099104bd04bc09900990098f098f04b9098e098e098d,0x4d104d004cf099204cd04cd04cc04cb04ca04ca04c904c804c704c604c504c4,0x4e004df04de04dd04dc04db04da04d904d804d804d704d604d504d404d304d2,0x4ed04ec04eb04ea04ea04e904e904e804e704e604e504e404e404e304e204e1,0x4f504f504f504f404f304f304f204f204f204f104f104f104f004f004ef04ee,0x32e032e032e032e04f804f804f804f804f809930993099309930993099304f5,0x99809970996099604fe09950995099409940994099404fb04fb04fb04fb032e,0x9a409a309a209a109a0099f099f099e099d099c099b099b099a099909990998,0x9b109b009af09ae09ad09ac09ac09ab09ab09aa09a909a809a709a609a509a4,0x51d051d09ba09b909b909b809b709b709b609b5051909b409b409b309b209b2,0x8be035803550356035603570357035708bd08bc08bb08bb09bb03590359051e,0x9bf09be09be09bd09bc079d079c016f079b079a016b016b08c0035b035a08bf,0x9cd09cc09cb09ca09c909c809c709c609c509c509c409c309c209c209c109c0,0x53809d709d609d609d509d5053409d409d409d309d209d109d009cf09ce09cd,0x4f7037003700370037003700370037109da09da09da09d909d809d805380538,0x4f604f604f604f604f6053b053b04f704f704f704f704f704f704f704f704f7,0x540053f04f104f1053e04f204f204f304f304f404f4053d053d04f5053c04f6,0x4e304e404e404e604e60543054204e9054104ea04ea04ec04ec04ed04ee0540,0x54909de0548054805470547054609dd04da09dc09db04de04df04e004e104e3,0x9df04c8054e054e054d04ca04ca04cc054c04cd04ce04cf054b04d1054a054a,0x9e609e609e509e50552055109e409e309e209e2054f04c209e109e004c504c5,0x9f009f009ef09ee09ed09ed09ec09ec09eb09eb09ea09ea09e909e809e809e7,0x9fa09fa09f909f809f809f709f609f509f509f509f409f409f309f209f109f1,0x3cc03cc03cc03cc0a000a0009ff09ff09fe09fe09fd09fc09fc09fc09fb09fb,0xa040a030a020a020a010a010a010a010572057205720571057103ce03cd03cd,0xa0b0a0b0a0a0a090a080a070a070a070a060a060a060a060a050a040a040a04,0xa150a140a130a130a120a110a100a100a0f0a0f0a0f0a0e0a0e0a0d0a0d0a0c,0x47c047c02b302b4058a047f058905890a180a1805880a170a1705860a160a15,0x473047302a702a702a903f60475058c04760477047804780479058b047a047b,0x29b029c029c029d058e046a046b046c046c046e046f046f0470058d04710472,0xa1a0a1a06b6040d09140914046104610a190463046304650466046604680468,0x91b091b091a091a091a0a1e0a1e0a1e0a1d0a1d0a1c0a1c0a1b0a1b058f058f,0x41c041c0a220a220a220a210a210a210a200a200a200a200a1f0a1f0a1f091c,0xa240a240a240a240a230a23059805980598041f041e041e041e041d041d041d,0x9240924092409230923092309220922092109210a270a260a260a260a250a25,0xa310a310a300a300a2f0a2e0a2d0a2d0a2c0a2b0a2b0a2a0a290a280a280925,0x932093109300930092f092f092e092d092d092c092c092b092a092a09290929,0x530053005405ac05ab00560a350a3505aa05a905a90a340a330a330a320932]
def localHeights6PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs6PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992PartB : ∀ i : Fin 32, refOKPartB localPhase6PartB refs6PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase6PartB refs6PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked6_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase6PartB localHeights6PartB i := by
  have ok := refChecked6PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase6PartB i = packedBinPartB (refAtPartB refs6PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights6PartB i).1+(localHeights6PartB i).2) := by decide +kernel

def localPhase7PartB : Phase := ⟨182,37,448,16⟩
def refs7PartB : Array ℕ := #[0x271026f083a083a026e0839004c026d0838004e004f08370051005100520053,0xa3705ae0a36001806d90016001606d8001406d700110011000f000f06d60271,0x933043604360a3c05b30a3b0a3b05b20a3a0a3a0a390a3905b005b00a3805af,0x2e002e002e002e002e002f0030003000300030043804380438093404370437,0x2d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d,0xa400a3f0a3f0a3f0a3e0a3e0a3e00270a3d0a3d0a3d00290029002f06e306e3,0x93b093b093a093a09390939093809380937093609360935093509350a410a41,0x8410841027702770840083f083f083e083d083d083c083c083b093d093c043f,0x20050005006fd004e004e004d06fc06fc004b06fb06fb0049084308430842,0x44005b805b805b705b605b60a430a420a4205b5026c026c0000000000010001,0xa44094809470946094609450944094309420942094109400940093f093e093e,0x94909490a4c0a4b0a4b0a4a0a4a0a4a0a490a490a480a470a460a460a450a44,0xa220a2205c50a4e0a4e0a4d0a4d0453094f094f094e094d094d094c094b094a,0xa4f04570457045704570456045604560456045504550455041b041b0a210a22,0x95409540a520a520a520a520a510a510a510a500a500a500a4f0a4f0a4f0a4f,0x5d105d10a550a5505cf05cf05ce0a540a540a530a5305cb05cb045909540954,0x40705d404080409040a040a05d305d3022d0a57022f040e05d205d204110a56,0x3fc03fc03fd03fe03fe03ff0a580400040102230223040405d60405040605d5,0x3f00a5903f103f103f203f303f503f5021605d8021703f703f803f803f903fa,0xa5f05de0a5e0a5e05dc05dc0a5d05db05db0a5c0a5b05d90a5a0a5a03ed03ef,0xa680a670a670a660a660a650a650a640a640a630a620a610a610a600a600a5f,0xa000a6f0a6f0a6e0a6e0a6d0a6d0a6d0a6d0a6c0a6b0a6b0a6a0a6a0a690a68,0x5f405f405f305f305f3049c049c049c049b049b049b09ff09ff09ff0a000a00,0xa770a760a760a760a750a740a740a730a730a720a710a710a710a700a700a70,0xa820a810a800a800a7f0a7e0a7d0a7d0a7d0a7c0a7b0a7b0a7a0a790a780a77,0xa8b0a8b0a8a0a8a0a890a880a870a870a860a850a850a840a840a830a830a82,0x3a303a40614061403a60a91061306120a900a900a8f0a8e060f0a8d0a8d0a8c,0x396061b03980a920619039a039c039d039e039e039f03a00618061706160615,0x388062103890620038a038b038c061f061e038e0390061d0392061c03940394,0x37d06270626037f037f03810381038203830384062503850385062406230622,0x37403740374037503760376062806280628037903790379037b037b037c037c,0x629062906290629036f04f904f904f904f909da09da09da09da09da09da0374,0xa980a970a960a96062d062d062d0a950a950a940a940a930a930a930a930629,0xaa30aa20aa10aa00a9f0a9e0a9e0a9d0a9c0a9c0a9b0a9b0a9a0a990a990a98,0xab00aaf0aae0aad0aac0aab0aab0aaa0aaa0aa90aa80aa70aa60aa50aa40aa3,0x51d051d09ba09b909b909b809b709b709b609b505190ab30ab30ab20ab10ab1,0x796016601650164016403570357035708bd08bc08bb08bb09bb03590359051e,0xaba0ab90ab90ab80ab70ab70ab606490ab50ab4064607990798016901680797,0xac70ac60ac50ac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abd0abc0abb,0x6630ad10ad00ad00acf0acf065f0ace0ace0acd0acc0acb0aca0ac90ac80ac7,0x53b053b053b053b053b053b053b03720ad30ad30ad30ad30ad20ad206630663,0x665032a032a032a032a032b032b032b032b032b032b032b032b053b053b053b,0x324066903250325066806670667032703270328032803290329032906660665,0x66c03190319031b031b031c031d031e066b066a066a03210321032203230324,0x6720ad806710671066f0ad7066e0ad6030f0ad50ad40313031403150316066c,0xad902fd02fe02fe02ff02ff02ff030106760302067503050674030706730673,0xae10ae10ae00adf067b067a0ade0add0adc0adc02f602f70adb0ada067702fa,0xaeb0aeb0aea0aea0ae90ae90ae80ae70ae60ae60ae50ae50ae40ae30ae30ae2,0xaf60af60af50af40af40af30af20af10af10af10af00aef0aee0aed0aec0aec,0x2cf04980498049809700970097109710afb0afb0afa0af90af90af80af70af7,0xb010b000aff0afe0afd0afd0afd0afd0afc0afc0afc069c069c069c069b069b,0xb070b070b050b060b050b040b040b040b030b030b030b030b020b010b010b01,0xb100b0f0b0e0b0e0b0d0a120b0c0b0c0b0b0b0b0b0b0b0a0b0a0b090b090b08,0x2b102b100b800b906b202b606b106b10b130b1306b00b120b1206ae0b110b10,0xab00ab00ac00ac00ae02a902aa06b402ab02ac02ad02ad02ae06b302af02b0,0x9e009f009f029d058e029e029f02a002a002a202a302a302a406b502a502a6,0xa1a0a1a06b606b60b150b15029602960b1402980298029a009a009a009c009c,0xb1c0b1c0b1b0b1b0b1b0b1a0b1a0b1a0b190b190b180b180b170b170b16058f,0x2850285084d084d084d084e084e084e0b1d0a200a200a200a1f0a1f0a1f0a1f,0xa240a240a240a240a230a230598059805980598059705970597028402840284,0xb240b240b240b230b230b230b220b220b210b210b200b1f0b1f0b1f0b1e0a25,0xa310a310a300a300a2f0a2e0a2d0a2d0a2c0a2b0a2b0a2a0a290a280a280a28,0xb2e0b2d0b2c0b2c0b2b0b2b0b2a0b290b290b280b280b270b260b260b250929,0x530053005405ac05ab00560a350a3505aa05a905a90a340a330a330a320b2e]
def localHeights7PartB (i : ℕ) : ℕ×ℕ := packedHeightsPartB (refAtPartB refs7PartB i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992PartB : ∀ i : Fin 32, refOKPartB localPhase7PartB refs7PartB (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7PartB (i : ℕ) (hi : i < 1024) : refOKPartB localPhase7PartB refs7PartB i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0PartB ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32PartB ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64PartB ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96PartB ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128PartB ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160PartB ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192PartB ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224PartB ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256PartB ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288PartB ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320PartB ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352PartB ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384PartB ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416PartB ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448PartB ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480PartB ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512PartB ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544PartB ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576PartB ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608PartB ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640PartB ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672PartB ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704PartB ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked7_736PartB ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768PartB ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800PartB ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832PartB ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864PartB ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896PartB ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928PartB ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960PartB ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992PartB ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7PartB (i : ℕ) (hi : i < localGridPartB.count) : localCheck localGridPartB 6 localCapsPartB (470/1000) (500/1000) localPhase7PartB localHeights7PartB i := by
  have ok := refChecked7PartB i hi
  have eq : localGridPartB.bin 7 1 localPhase7PartB i = packedBinPartB (refAtPartB refs7PartB i) :=
    bin_eqPartB _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7PartB
  rw [eq]
  exact validCertPartB _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7PartB : 244989 ≤ ∑ i ∈ range localGridPartB.count, ((localHeights7PartB i).1+(localHeights7PartB i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
private theorem child2 : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 7 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 7 → ‖F.coeff j‖ ≤ (localCapsPartB j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCapsPartB] <;> linarith only [c0]
    · norm_num [localCapsPartB] <;> linarith only [c1]
    · norm_num [localCapsPartB] <;> linarith only [c2]
    · norm_num [localCapsPartB] <;> linarith only [c3]
    · simp [localCapsPartB,hc]
    · simp [localCapsPartB,htop]
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : φ ≤ ((182:ℝ)*(Real.pi/1024))
  · have hL0 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((432:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((416:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase0PartB,localGridPartB] using And.intro hL0 hL2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase0PartB localHeights0PartB
          244989 checked0PartB mass0PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase1PartB,localGridPartB] using And.intro hL0 hR2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase1PartB localHeights1PartB
          244989 checked1PartB mass1PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((448:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase2PartB,localGridPartB] using And.intro hL0 hL2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase2PartB localHeights2PartB
          244989 checked2PartB mass2PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase3PartB,localGridPartB] using And.intro hL0 hR2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase3PartB localHeights3PartB
          244989 checked3PartB mass3PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((432:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((416:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase4PartB,localGridPartB] using And.intro hR0 hL2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase4PartB localHeights4PartB
          244989 checked4PartB mass4PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase5PartB,localGridPartB] using And.intro hR0 hR2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase5PartB localHeights5PartB
          244989 checked5PartB mass5PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((448:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase6PartB,localGridPartB] using And.intro hR0 hL2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase6PartB localHeights6PartB
          244989 checked6PartB mass6PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase7PartB.Contains (Real.pi/localGridPartB.count) φ γ := by
          simpa [Phase.Contains,localPhase7PartB,localGridPartB] using And.intro hR0 hR2
        have w := localWitness localGridPartB (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCapsPartB (470/1000) (500/1000) (by norm_num) localPhase7PartB localHeights7PartB
          244989 checked7PartB mass7PartB F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGridPartB,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w

end
end
end
end
end
end
end
end
end
end
end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.main child1 child2
