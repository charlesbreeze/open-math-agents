import OMAReductions.R_oeis_a284027_R2_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! Finite light cone certificate, starting from the parent's checked time 22 grid. -/

open OMA.S_oeis_a284027

private def rows : Array (Array ℕ) := #[
#[8126464,1048576,20512768,24969216,134201344,24969216,19464192,2621440,4456448,11141120,91045888,100712448,136847360,306483200,70422580240,69395032080,533719434364,70942605840,1345568941369,1644192143101,2164667187263,1644192143101,1345568941369,70942605840,533719434364,69395032080,70422580240,306483200,136847360,100712448,91045888,11141120,4456448,2621440,19464192,24969216,134201344,24969216,20512768,1048576,8126464],
#[14024704,21299200,59998208,70795264,226320384,69746688,58949632,19464192,4456448,82722816,222650368,38043648,136847360,70099702800,243831883320,292750174276,920308597974,1393813832261,1726218940179,251547947704,1580549013533,251547947704,1726218940179,1393813832261,920308597974,292750174276,243831883320,70099702800,136847360,38043648,222650368,82722816,4456448,19464192,58949632,69746688,226320384,70795264,59998208,21299200,14024704],
#[9568256,32440320,43155456,76693504,426586112,78266368,46563328,19464192,88424448,116310016,419508224,46563328,69997192208,70099702800,178585228072,294906178116,632499963282,2115938798191,642834738002,663862186674,1511829536781,663862186674,642834738002,2115938798191,632499963282,294906178116,178585228072,70099702800,69997192208,46563328,419508224,116310016,88424448,19464192,46563328,78266368,426586112,76693504,43155456,32440320,9568256],
#[9568256,29032448,34635776,345133056,1002944512,351162368,38043648,86589440,222650368,330010624,959002624,70108222480,244488760888,74411513104,185027678632,363604355668,634748086162,1892864481851,125249071472,596217501346,2061587972111,596217501346,125249071472,1892864481851,634748086162,363604355668,185027678632,74411513104,244488760888,70108222480,959002624,330010624,222650368,86589440,38043648,351162368,1002944512,345133056,34635776,29032448,9568256],
#[8519680,20512768,302026752,347754496,2123561984,342642688,306483200,95109120,138682368,330010624,69745604624,70636575760,536819433084,74420032784,250525930680,363598457428,561712342658,1316894110361,56776735072,733692663466,755917914138,733692663466,56776735072,1316894110361,561712342658,363598457428,250525930680,74420032784,536819433084,70636575760,69745604624,330010624,138682368,95109120,306483200,342642688,2123561984,347754496,302026752,20512768,8519680],
#[11141120,292360192,981645312,1168851968,3599947264,1143489536,977582080,368005120,172269568,69032644624,240906784824,292632692804,922686871254,296394850628,250528552120,368971624276,696869586058,1591503577757,580662106562,1833270367915,68720525328,1833270367915,580662106562,1591503577757,696869586058,368971624276,250528552120,296394850628,922686871254,292632692804,240906784824,69032644624,172269568,368005120,977582080,1143489536,3599947264,1168851968,981645312,292360192,11141120],
#[284037120,298258432,730048512,1193919488,6758503168,1152009216,776267776,527298560,68891746320,69535930384,172187308072,294788696644,1730136266387,304984785348,199005787368,512850406876,971814618254,2030127114807,1748624771539,1283478345385,68720525328,1283478345385,1748624771539,2030127114807,971814618254,512850406876,199005787368,304984785348,1730136266387,294788696644,172187308072,69535930384,68891746320,527298560,776267776,1152009216,6758503168,1193919488,730048512,298258432,284037120],
#[943994880,276959232,690563072,5740483840,16013638528,5736715520,608454656,69175193616,241227311160,70408358928,174301205032,1467314768725,1899787474107,1456040477077,192554817128,219735730584,319013176484,586950978082,1224772987249,527565149884,68723146768,527565149884,1224772987249,586950978082,319013176484,219735730584,192554817128,1456040477077,1899787474107,1467314768725,174301205032,70408358928,241227311160,69175193616,608454656,5736715520,16013638528,5740483840,690563072,276959232,943994880]
]

private def fast (t : ℕ) (i j : ℤ) : Bool :=
  ((rows[t-22]!)[(i+20).toNat]!).testBit (j+20).toNat

private def rule (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  (782:ℕ).testBit ((f i j).toNat + 2 * ((f (i+1) j).toNat +
    (f (i-1) j).toNat + (f i (j+1)).toNat + (f i (j-1)).toNat))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem initial : ∀ a b : Fin 41,
    cell 782 22 ((a.val:ℤ)-20) ((b.val:ℤ)-20) =
      fast 22 ((a.val:ℤ)-20) ((b.val:ℤ)-20) := by
  simp only [OMA.R_oeis_a284027_R2.cell_eq_gridVal 22 le_rfl]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem step22 : ∀ a b : Fin 39,
    fast 23 ((a.val:ℤ)-19) ((b.val:ℤ)-19) =
      rule (fast 22) ((a.val:ℤ)-19) ((b.val:ℤ)-19) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem step23 : ∀ a b : Fin 39,
    fast 24 ((a.val:ℤ)-19) ((b.val:ℤ)-19) =
      rule (fast 23) ((a.val:ℤ)-19) ((b.val:ℤ)-19) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem step24 : ∀ a b : Fin 39,
    fast 25 ((a.val:ℤ)-19) ((b.val:ℤ)-19) =
      rule (fast 24) ((a.val:ℤ)-19) ((b.val:ℤ)-19) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem step25 : ∀ a b : Fin 39,
    fast 26 ((a.val:ℤ)-19) ((b.val:ℤ)-19) =
      rule (fast 25) ((a.val:ℤ)-19) ((b.val:ℤ)-19) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem step26 : ∀ a b : Fin 39,
    fast 27 ((a.val:ℤ)-19) ((b.val:ℤ)-19) =
      rule (fast 26) ((a.val:ℤ)-19) ((b.val:ℤ)-19) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem step27 : ∀ a b : Fin 39,
    fast 28 ((a.val:ℤ)-19) ((b.val:ℤ)-19) =
      rule (fast 27) ((a.val:ℤ)-19) ((b.val:ℤ)-19) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem step28 : ∀ a b : Fin 39,
    fast 29 ((a.val:ℤ)-19) ((b.val:ℤ)-19) =
      rule (fast 28) ((a.val:ℤ)-19) ((b.val:ℤ)-19) := by
  decide

set_option maxHeartbeats 4000000 in
private theorem step (t : ℕ) (ht : 22 ≤ t) (hu : t < 29) (i j : ℤ)
    (hi : -19 ≤ i ∧ i ≤ 19) (hj : -19 ≤ j ∧ j ≤ 19) :
    fast (t+1) i j = rule (fast t) i j := by
  let a : Fin 39 := ⟨(i+19).toNat, by omega⟩
  let b : Fin 39 := ⟨(j+19).toNat, by omega⟩
  have ha : (a.val:ℤ)-19 = i := by dsimp [a]; omega
  have hb : (b.val:ℤ)-19 = j := by dsimp [b]; omega
  interval_cases t
  · simpa only [ha, hb] using step22 a b
  · simpa only [ha, hb] using step23 a b
  · simpa only [ha, hb] using step24 a b
  · simpa only [ha, hb] using step25 a b
  · simpa only [ha, hb] using step26 a b
  · simpa only [ha, hb] using step27 a b
  · simpa only [ha, hb] using step28 a b

set_option maxHeartbeats 4000000 in
private theorem evaluate (t : ℕ) (ht : 22 ≤ t) (hu : t ≤ 29) (i j : ℤ)
    (h : (t:ℤ) + |i| + |j| ≤ 42) : cell 782 t i j = fast t i j := by
  induction t, ht using Nat.le_induction generalizing i j with
  | base =>
    have hi : -20 ≤ i ∧ i ≤ 20 := by
      have := abs_nonneg j
      have := le_abs_self i
      have := neg_le_abs i
      omega
    have hj : -20 ≤ j ∧ j ≤ 20 := by
      have := abs_nonneg i
      have := le_abs_self j
      have := neg_le_abs j
      omega
    let a : Fin 41 := ⟨(i+20).toNat, by omega⟩
    let b : Fin 41 := ⟨(j+20).toNat, by omega⟩
    have ha : (a.val:ℤ)-20 = i := by dsimp [a]; omega
    have hb : (b.val:ℤ)-20 = j := by dsimp [b]; omega
    simpa only [ha, hb] using initial a b
  | succ t ht ih =>
    have hi : -19 ≤ i ∧ i ≤ 19 := by
      have := abs_nonneg j
      have := le_abs_self i
      have := neg_le_abs i
      omega
    have hj : -19 ≤ j ∧ j ≤ 19 := by
      have := abs_nonneg i
      have := le_abs_self j
      have := neg_le_abs j
      omega
    have h0 : (t:ℤ) + |i| + |j| ≤ 42 := by omega
    have h1 : (t:ℤ) + |i+1| + |j| ≤ 42 := by
      have hh : |i+1| ≤ |i| + 1 := by simpa using abs_add_le i 1
      omega
    have h2 : (t:ℤ) + |i-1| + |j| ≤ 42 := by
      have hh : |i-1| ≤ |i| + 1 := by simpa [sub_eq_add_neg] using abs_add_le i (-1)
      omega
    have h3 : (t:ℤ) + |i| + |j+1| ≤ 42 := by
      have hh : |j+1| ≤ |j| + 1 := by simpa using abs_add_le j 1
      omega
    have h4 : (t:ℤ) + |i| + |j-1| ≤ 42 := by
      have hh : |j-1| ≤ |j| + 1 := by simpa [sub_eq_add_neg] using abs_add_le j (-1)
      omega
    change rule (cell 782 t) i j = fast (t+1) i j
    rw [step t ht (by omega) i j hi hj]
    unfold rule
    rw [ih (by omega) i j h0, ih (by omega) (i+1) j h1,
      ih (by omega) (i-1) j h2, ih (by omega) i (j+1) h3,
      ih (by omega) i (j-1) h4]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a284027_R2_H2_R1.H1 := by
  have ev (t : ℕ) (ht : 22 ≤ t) (hu : t ≤ 29) (i j : ℤ)
      (h : (t:ℤ) + |i| + |j| ≤ 42) : cell 782 t i j = fast t i j :=
    evaluate t ht hu i j h
  refine ⟨?_, ?_, ?_⟩
  · rw [ev 25 (by decide) (by decide) 3 1 (by norm_num)]
    decide
  · intro x hx hu
    rw [ev 29 (by decide) (by decide) x 0 (by
      rw [abs_of_nonneg (by omega : (0:ℤ) ≤ x), abs_zero]; omega)]
    have hx' : x ≤ 13 := by omega
    interval_cases x <;> decide
  · rw [ev 29 (by decide) (by decide) 2 0 (by norm_num),
      ev 29 (by decide) (by decide) 2 1 (by norm_num),
      ev 29 (by decide) (by decide) 2 2 (by norm_num),
      ev 29 (by decide) (by decide) 3 1 (by norm_num),
      ev 29 (by decide) (by decide) 3 2 (by norm_num),
      ev 29 (by decide) (by decide) 3 3 (by norm_num),
      ev 29 (by decide) (by decide) 4 1 (by norm_num),
      ev 29 (by decide) (by decide) 4 2 (by norm_num)]
    decide
