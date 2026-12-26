import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @ashnewmanjones
-- Source: https://www.erdosproblems.com/128

private theorem bound128 (n m x y k : ℕ)
    (h : 2*(x+y+m+k) ≤ n) (hm : 20*m ≤ n) (hk : 12*k ≤ n) :
    50*(min x y*min m (max x y)+k*(2*m)+k^2/4) ≤ n^2 := by
  have hmin : 2 * min x y ≤ x+y := by omega
  have hmin' : min m (max x y) ≤ m := min_le_left _ _
  have hdiv : k^2/4*4 ≤ k^2 := Nat.div_mul_le_self _ _
  suffices hh : (50:ℝ)*( (min x y : ℕ) * (min m (max x y) : ℕ) + k*(2*m) + (k^2/4 : ℕ)) ≤ (n:ℝ)^2 by
    exact_mod_cast hh
  have A : (2:ℝ)*(min x y : ℕ) ≤ (x:ℝ)+y := by exact_mod_cast hmin
  have B : (min m (max x y) : ℝ) ≤ (m:ℝ) := by exact_mod_cast hmin'
  have C : ( (k^2/4 : ℕ) : ℝ)*4 ≤ (k:ℝ)^2 := by exact_mod_cast hdiv
  have D : (2:ℝ)*(x+y+m+k) ≤ n := by exact_mod_cast h
  have E : (20:ℝ)*m ≤ n := by exact_mod_cast hm
  have F : (12:ℝ)*k ≤ n := by exact_mod_cast hk
  have g : ( (min x y : ℕ) : ℝ) * (min m (max x y) : ℕ) ≤ ((x:ℝ)+y)*m/2 := by
    have B' : ((min m (max x y) : ℕ) : ℝ) ≤ m := by exact_mod_cast hmin'
    nlinarith only [mul_le_mul_of_nonneg_left B' (show (0:ℝ) ≤ (min x y : ℕ) by positivity),
      mul_le_mul_of_nonneg_right A (show (0:ℝ) ≤ m by positivity)]
  have h1 : ((x:ℝ)+y)*m ≤ ((n:ℝ)/2-m-k)*m := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [D]
  have h2 : (0:ℝ) ≤ ((n:ℝ)/20-m)*( (25:ℝ)/2*n-25*((n:ℝ)/20+m)+75*k) := by
    apply mul_nonneg
    · linarith only [E]
    · have : (0:ℝ) ≤ k := by positivity
      linarith only [E, this]
  have h3 : (0:ℝ) ≤ ((n:ℝ)/12-k)*( (75:ℝ)*(n/20)+(25/2)*(n/12+k)) := by
    apply mul_nonneg
    · linarith only [F]
    · positivity
  push_cast at g
  push_cast
  nlinarith only [g, C, h1, h2, h3, sq_nonneg (n:ℝ)]

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n m x y k h hm hk
  exact bound128 n m x y k h hm hk
