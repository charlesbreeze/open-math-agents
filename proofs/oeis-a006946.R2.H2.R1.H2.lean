import OMAReductions.R_oeis_a006946_R2_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a006946.R2.H2.R1.H2.R2.

/-!
# The first remaining even case of the de Bruijn cover bound

The existing reduction handles even orders through 16. This splits its remaining
condition into order 18 and the even tail starting at 20.

At order 18 a checked certificate gives an independent set of size 124174.
The known odd-order formula at 19 gives 248347. The finite step records
this comparison separately from the remaining infinite family.
-/

namespace OMA.R_oeis_a006946_R2_H2_R1_H2_R2

open OMA.S_oeis_a006946

/-- The comparison at order 18, isolated as a finite certificate problem. -/
def H1 : Prop := indepNum 19 + 1 ≤ 2 * indepNum 18

/-- The numerical cover inequality for all subsequent even orders. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 < n → Even n → indepNum (n + 1) + 1 ≤ 2 * indepNum n

theorem main : H1 → H2 → OMA.R_oeis_a006946_R2_H2_R1.H2 := by
  intro finite tail n hn heven
  by_cases h18 : n = 18
  · subst n
    exact finite
  · have htail : 18 < n := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact tail n htail heven

end OMA.R_oeis_a006946_R2_H2_R1_H2_R2

-- Adapted from proofs/oeis-a006946.R2.H2.R1.H2.R2.H1.lean.
namespace Child0

-- Step oeis-a006946.R2.H2.R1.H2.R2.H1: indepNum 19 + 1 ≤ 2 * indepNum 18.
-- Upper bound at order 19: Lichiardopol's odd-order bound, reusing the general counting theorem
-- of proofs/oeis-a006946.R2.H2.R1.H1.lean (namespace A006946H1, copied verbatim below).
-- Lower bound at order 18: an explicit independent set of size 124174, found as a maximum
-- directed cut of the order-17 de Bruijn graph (vertex u of order 18 = arc u[0..16] -> u[1..17];
-- chosen iff its tail is labelled source and its head sink) and checked by kernel evaluation.

-- Copied from proofs/oeis-a006946.R2.H2.R1.H1.lean (upstream main).
namespace A006946H1

open OMA.S_oeis_a006946

variable {n : ℕ} [NeZero n]

/-- Cyclic left rotation of a binary word. -/
def rot (u : Fin n → Bool) : Fin n → Bool := fun i => u (i + 1)

lemma rot_iter (j : ℕ) (u : Fin n → Bool) (i : Fin n) :
    rot^[j] u i = u ⟨(i.val + j) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction j generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [rot]
    congr 1
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', ← Nat.add_mod, Nat.add_assoc]

lemma rot_iter_n (u : Fin n → Bool) : rot^[n] u = u := by
  funext i; rw [rot_iter]; congr 1; apply Fin.ext
  simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma rot_injective : Function.Injective (rot : (Fin n → Bool) → (Fin n → Bool)) := by
  intro u v h
  funext i
  have := congrFun h (i - 1)
  simpa [rot] using this

lemma rot_bijective : Function.Bijective (rot : (Fin n → Bool) → (Fin n → Bool)) :=
  ⟨rot_injective, fun v => ⟨fun i => v (i - 1), by funext i; simp [rot]⟩⟩

lemma shifts_rot (u : Fin n → Bool) : shiftsTo u (rot u) := by
  intro i h
  simp only [rot]
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt h]

lemma rot_iter_comm (j : ℕ) (u : Fin n → Bool) : rot (rot^[j] u) = rot^[j] (rot u) :=
  (Function.iterate_succ_apply' rot j u).symm.trans (Function.iterate_succ_apply rot j u)

/-- In an independent set, a word and its rotation are both present only for constants. -/
lemma no_two {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hu : u ∈ S) (hr : rot u ∈ S) : rot u = u := by
  by_contra h
  exact hS u hu (rot u) hr ⟨fun e => h e.symm, Or.inl (shifts_rot u)⟩

/-- Gaps: a word and its rotation both outside S. -/
def G (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun u => u ∉ S ∧ rot u ∉ S)

lemma card_preimage_bij {φ : (Fin n → Bool) → (Fin n → Bool)} (hφ : Function.Bijective φ)
    (A : Finset (Fin n → Bool)) : (Finset.univ.filter (fun u => φ u ∈ A)).card = A.card := by
  classical
  let e := Equiv.ofBijective φ hφ
  have : Finset.univ.filter (fun u => φ u ∈ A) = A.map e.symm.toEmbedding := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm]
    rfl
  rw [this, Finset.card_map]

/-- The gap identity: 2 |S| + |G| ≤ 2^n + (constants in S). -/
lemma gap_identity {S : Finset (Fin n → Bool)} (hS : isIndependent S) :
    2 * S.card + (G S).card ≤ 2 ^ n + (S.filter (fun u => rot u = u)).card := by
  classical
  set T := Finset.univ.filter (fun u => rot u ∈ S)
  have hT : T.card = S.card := card_preimage_bij rot_bijective S
  have hGc : G S = Finset.univ \ (S ∪ T) := by
    ext u; simp [G, T]
  have hU : (S ∪ T).card + (G S).card = 2 ^ n := by
    rw [hGc, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  have hI : S ∩ T ⊆ S.filter (fun u => rot u = u) := by
    intro u hu
    simp only [Finset.mem_inter, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_filter.mpr ⟨hu.1, no_two hS hu.1 hu.2⟩
  have h1 := Finset.card_union_add_card_inter S T
  have h2 := Finset.card_le_card hI
  omega

/-- Gap count along the orbit window of u. -/
def f (S : Finset (Fin n → Bool)) (u : Fin n → Bool) : ℕ :=
  ((Finset.range n).filter (fun j => rot^[j] u ∈ G S)).card

lemma sum_f (S : Finset (Fin n → Bool)) :
    ∑ u, f S u = n * (G S).card := by
  classical
  unfold f
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ j ∈ Finset.range n,
      (∑ u : Fin n → Bool, if rot^[j] u ∈ G S then 1 else 0) = (G S).card := by
    intro j _
    rw [← Finset.card_filter]
    exact card_preimage_bij (rot_bijective.iterate j) (G S)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma iter_ne {u : Fin n → Bool} (hnc : rot u ≠ u) (j : ℕ) :
    rot (rot^[j] u) ≠ rot^[j] u := by
  rw [rot_iter_comm]
  exact fun h => hnc ((rot_bijective.iterate j).1 h)

/-- Alternation: with no gap in a stretch, membership flips at each step. -/
lemma alt {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) (s t : ℕ) (hno : ∀ j, s ≤ j → j < s + t → rot^[j] u ∉ G S) :
    (rot^[s + t] u ∈ S ↔ (rot^[s] u ∈ S ↔ Even t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih (fun j h1 h2 => hno j h1 (by omega))
    have hg := hno (s + t) (by omega) (by omega)
    set x := rot^[s + t] u
    have hx : rot^[s + (t + 1)] u = rot x := by
      rw [← add_assoc, Function.iterate_succ_apply']
    have hne := iter_ne hnc (s + t)
    have notboth : ¬ (x ∈ S ∧ rot x ∈ S) := fun h => hne (no_two hS h.1 h.2)
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [hx, Nat.even_add_one]
    constructor
    · intro h
      have : x ∉ S := fun hx' => notboth ⟨hx', h⟩
      tauto
    · intro h
      by_contra h'
      exact hg ⟨by tauto, h'⟩

/-- Every window of odd length p holds a gap when rot^p fixes u. -/
lemma window {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) {p : ℕ} (hp : rot^[p] u = u) (hodd : ¬ Even p) (s : ℕ) :
    ∃ j, s ≤ j ∧ j < s + p ∧ rot^[j] u ∈ G S := by
  by_contra hc
  push Not at hc
  have h := alt hS hnc s p (fun j h1 h2 => hc j h1 h2)
  rw [Function.iterate_add_apply, hp] at h
  tauto

/-- If rot^p fixes u (p odd, n = p q), the window [0, n) holds at least q gaps. -/
lemma f_ge {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) {p q : ℕ} (hp : rot^[p] u = u) (hodd : ¬ Even p) (hn : n = p * q) :
    q ≤ f S u := by
  classical
  have hw := fun t => window hS hnc hp hodd (p * t)
  choose g hg1 hg2 hg3 using hw
  unfold f
  have : (Finset.range q).card ≤ ((Finset.range n).filter (fun j => rot^[j] u ∈ G S)).card := by
    apply Finset.card_le_card_of_injOn g
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, hg3 t⟩
      have := hg2 t
      have : p * t + p ≤ p * q := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p ht
      omega
    · intro a _ b _ hab
      have ha1 := hg1 a; have ha2 := hg2 a; have hb1 := hg1 b; have hb2 := hg2 b
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : p * a + p ≤ p * b := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p h
        omega
      · have : p * b + p ≤ p * a := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p h
        omega
  simpa using this

/-! Part 2: the explicit words of Lichiardopol's chain (n = 2m+1, 1 ≤ s ≤ m, a = n - 2s):
V s = 0^a (01)^s, B s = 0^a (10)^s, A s = (01)^s 0^a, U s = (10)^s 0^a. -/

def Vw (s : ℕ) : Fin n → Bool := fun i => decide (n - 2 * s ≤ i.val ∧ i.val % 2 = 0)
def Bw (s : ℕ) : Fin n → Bool := fun i => decide (n - 2 * s ≤ i.val ∧ i.val % 2 = 1)
def Aw (s : ℕ) : Fin n → Bool := fun i => decide (i.val < 2 * s ∧ i.val % 2 = 1)
def Uw (s : ℕ) : Fin n → Bool := fun i => decide (i.val < 2 * s ∧ i.val % 2 = 0)
def zw : Fin n → Bool := fun _ => false
def cw (u : Fin n → Bool) : Fin n → Bool := fun i => !u i

lemma modn {x : ℕ} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

section chainwords
variable {m : ℕ} (hn : n = 2 * m + 1)
include hn

lemma rot_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) : rot (Vw s : Fin n → Bool) = Bw s := by
  funext i
  have hi := i.isLt
  have e := rot_iter 1 (Vw s : Fin n → Bool) i
  simp only [Function.iterate_one] at e
  rw [e]
  simp only [Vw, Bw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma rotA_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) :
    rot^[n - 2 * s] (Vw s : Fin n → Bool) = Aw s := by
  funext i
  have hi := i.isLt
  rw [rot_iter]
  simp only [Vw, Aw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma rotU_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) :
    rot^[n - 2 * s + 1] (Vw s : Fin n → Bool) = Uw s := by
  funext i
  have hi := i.isLt
  rw [rot_iter]
  simp only [Vw, Uw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma V_nonconst {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) : rot (Vw s : Fin n → Bool) ≠ Vw s := by
  rw [rot_V hn hs1 hs]
  intro h
  have := congrFun h ⟨n - 1, by omega⟩
  simp only [Vw, Bw] at this
  have h2 : (n - 1) % 2 = 0 := by omega
  simp [h2] at this
  omega

lemma adj_z_V1 : deBruijnAdj (zw : Fin n → Bool) (Vw 1) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨n - 1, by omega⟩
    simp only [zw, Vw] at this
    have h2 : (n - 1) % 2 = 0 := by omega
    simp [h2] at this
    omega
  · intro i h
    simp only [zw, Vw]
    symm
    simp only [decide_eq_false_iff_not]
    omega

lemma adj_U1_z : deBruijnAdj (Uw 1 : Fin n → Bool) zw := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [zw, Uw] at this
  · intro i h
    simp only [zw, Uw, decide_eq_false_iff_not]
    omega

lemma adj_U_A {s : ℕ} (hs1 : 2 ≤ s) (hs : s ≤ m) :
    deBruijnAdj (Uw s : Fin n → Bool) (Aw (s - 1)) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [Uw, Aw] at this
    omega
  · intro i h
    simp only [Uw, Aw, decide_eq_decide]
    omega

lemma adj_B_V {s : ℕ} (hs1 : 2 ≤ s) (hs : s ≤ m) :
    deBruijnAdj (Bw (s - 1) : Fin n → Bool) (Vw s) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨n - 1, by omega⟩
    simp only [Bw, Vw] at this
    have h2 : (n - 1) % 2 = 0 := by omega
    simp [h2] at this
    omega
  · intro i h
    simp only [Bw, Vw, decide_eq_decide]
    omega

lemma adj_A_cA : deBruijnAdj (Aw m : Fin n → Bool) (cw (Aw m)) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [Aw, cw] at this
  · intro i h
    simp only [Aw, cw]
    by_cases h1 : i % 2 = 0
    · have : i < 2 * m := by omega
      simp [h1, this]; omega
    · have : (i + 1) % 2 = 0 := by omega
      simp [this]
      constructor <;> omega

end chainwords

lemma mem_G_iter {S : Finset (Fin n → Bool)} (u : Fin n → Bool) (j : ℕ) :
    rot^[j] u ∈ G S ↔ rot^[j] u ∉ S ∧ rot^[j + 1] u ∉ S := by
  simp [G, Function.iterate_succ_apply']

/-- One chain step: with a single gap on the orbit of V s, the gap pattern forces A s, B s. -/
lemma step {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m s : ℕ} (hn : n = 2 * m + 1)
    (hs1 : 1 ≤ s) (hs : s ≤ m) (hf : f S (Vw s) = 1)
    (hV : (Vw s : Fin n → Bool) ∉ S) (hU : (Uw s : Fin n → Bool) ∉ S) :
    (Aw s : Fin n → Bool) ∈ S ∧ (Bw s : Fin n → Bool) ∈ S := by
  have hnc := V_nonconst hn hs1 hs
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hf
  have mem : ∀ j, j < n → rot^[j] (Vw s : Fin n → Bool) ∈ G S → j = g := by
    intro j hj hjG
    have : j ∈ (Finset.range n).filter (fun j => rot^[j] (Vw s : Fin n → Bool) ∈ G S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjG⟩
    rw [hg] at this
    exact Finset.mem_singleton.mp this
  have hA := rotA_V hn hs1 hs
  have hU' := rotU_V hn hs1 hs
  have hB := rot_V hn hs1 hs
  have ha : n - 2 * s + 1 = (n - 2 * s) + 1 := rfl
  constructor
  · by_contra hAS
    have g_a : g = n - 2 * s := by
      symm; apply mem _ (by omega)
      rw [mem_G_iter, hA, ← ha, hU']; exact ⟨hAS, hU⟩
    have h := alt hS hnc (n - 2 * s + 1) (2 * s - 1) (fun j h1 h2 hj => by
      have := mem j (by omega) hj; omega)
    rw [show n - 2 * s + 1 + (2 * s - 1) = n by omega, rot_iter_n, hU'] at h
    have : ¬ Even (2 * s - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨s - 1, by omega⟩
    tauto
  · by_contra hBS
    have g_0 : g = 0 := by
      symm; apply mem 0 (by omega)
      rw [mem_G_iter, Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply, hB]
      exact ⟨hV, hBS⟩
    have h := alt hS hnc 1 (n - 2 * s) (fun j h1 h2 hj => by
      have := mem j (by omega) hj; omega)
    rw [show 1 + (n - 2 * s) = n - 2 * s + 1 by omega, hU', Function.iterate_one, hB] at h
    have : ¬ Even (n - 2 * s) := by rw [Nat.not_even_iff_odd]; exact ⟨m - s, by omega⟩
    tauto

/-- Lichiardopol's chain: A s and B s lie in S for every 1 ≤ s ≤ m. -/
lemma chain {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m : ℕ} (hn : n = 2 * m + 1)
    (hz : (zw : Fin n → Bool) ∈ S) (hf : ∀ s, 1 ≤ s → s ≤ m → f S (Vw s) = 1) :
    ∀ s, 1 ≤ s → s ≤ m → (Aw s : Fin n → Bool) ∈ S ∧ (Bw s : Fin n → Bool) ∈ S := by
  intro s hs1 hs
  induction s, hs1 using Nat.le_induction with
  | base =>
    apply step hS hn le_rfl hs (hf 1 le_rfl hs)
    · intro h; exact hS _ hz _ h (adj_z_V1 hn)
    · intro h; exact hS _ h _ hz (adj_U1_z hn)
  | succ s hs1 ih =>
    obtain ⟨hA, hB⟩ := ih (by omega)
    apply step hS hn (by omega) hs (hf (s + 1) (by omega) hs)
    · intro h
      have := adj_B_V hn (s := s + 1) (by omega) hs
      simp only [Nat.add_sub_cancel] at this
      exact hS _ hB _ h this
    · intro h
      have := adj_U_A hn (s := s + 1) (by omega) hs
      simp only [Nat.add_sub_cancel] at this
      exact hS _ h _ hA this

/-! Part 3: complement symmetry, the contradiction, and the counting theorem. -/

lemma cw_cw (u : Fin n → Bool) : cw (cw u) = u := by funext i; simp [cw]

lemma cw_injective : Function.Injective (cw : (Fin n → Bool) → (Fin n → Bool)) :=
  fun u v h => by rw [← cw_cw u, h, cw_cw]

lemma rot_cw (u : Fin n → Bool) : rot (cw u) = cw (rot u) := rfl

lemma rot_iter_cw (j : ℕ) (u : Fin n → Bool) : rot^[j] (cw u) = cw (rot^[j] u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rot_cw, ih]

lemma shifts_cw {u v : Fin n → Bool} (h : shiftsTo u v) : shiftsTo (cw u) (cw v) := by
  intro i hi; simp only [cw]; rw [h i hi]

lemma adj_cw {u v : Fin n → Bool} (h : deBruijnAdj (cw u) (cw v)) : deBruijnAdj u v := by
  refine ⟨fun e => h.1 (by rw [e]), ?_⟩
  rcases h.2 with h2 | h2
  · left; have := shifts_cw h2; rwa [cw_cw, cw_cw] at this
  · right; have := shifts_cw h2; rwa [cw_cw, cw_cw] at this

def Sc (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := S.map ⟨cw, cw_injective⟩

lemma mem_Sc {S : Finset (Fin n → Bool)} {u : Fin n → Bool} : u ∈ Sc S ↔ cw u ∈ S := by
  simp only [Sc, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, hv, rfl⟩; rwa [cw_cw]
  · intro h; exact ⟨cw u, h, cw_cw u⟩

lemma indep_Sc {S : Finset (Fin n → Bool)} (hS : isIndependent S) : isIndependent (Sc S) := by
  intro u hu v hv h
  rw [mem_Sc] at hu hv
  apply hS _ hu _ hv
  apply adj_cw
  rwa [cw_cw, cw_cw]

lemma f_Sc (S : Finset (Fin n → Bool)) (u : Fin n → Bool) : f (Sc S) u = f S (cw u) := by
  unfold f
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, mem_Sc, rot_iter_cw, rot_cw]

/-- Lichiardopol's contradiction: both constants plus single gaps on all chain orbits. -/
lemma no_tight {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m : ℕ} (hn : n = 2 * m + 1)
    (hm : 1 ≤ m) (hz : (zw : Fin n → Bool) ∈ S) (ho : cw (zw : Fin n → Bool) ∈ S)
    (hf : ∀ s, 1 ≤ s → s ≤ m → f S (Vw s) = 1 ∧ f S (cw (Vw s)) = 1) : False := by
  have h1 := (chain hS hn hz (fun s a b => (hf s a b).1) m hm le_rfl).1
  have hz' : (zw : Fin n → Bool) ∈ Sc S := mem_Sc.mpr ho
  have h2 := (chain (indep_Sc hS) hn hz'
    (fun s a b => by rw [f_Sc]; exact (hf s a b).2) m hm le_rfl).1
  rw [mem_Sc] at h2
  exact hS _ h1 _ h2 (adj_A_cA hn)

lemma fixed_const {u : Fin n → Bool} (h : rot u = u) : u = zw ∨ u = cw zw := by
  have hall : ∀ i : Fin n, u i = u 0 := by
    intro i
    have := congrFun (Function.iterate_fixed h i.val) 0
    rw [rot_iter] at this
    rw [← this]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  cases h0 : u 0
  · left; funext i; rw [hall, h0]; rfl
  · right; funext i; rw [hall, h0]; rfl

lemma rot_zw : rot (zw : Fin n → Bool) = zw := rfl
lemma rot_ow : rot (cw zw : Fin n → Bool) = cw zw := rfl

lemma zw_ne_ow : (zw : Fin n → Bool) ≠ cw zw := by
  intro h; have := congrFun h 0; simp [zw, cw] at this

lemma fix_set : Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u) = {zw, cw zw} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fixed_const, by rintro (rfl | rfl) <;> rfl⟩

lemma card_nonconst :
    (Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)).card = 2 ^ n - 2 := by
  classical
  have h2 : (Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u)).card = 2 := by
    rw [fix_set, Finset.card_pair zw_ne_ow]
  have := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun u => rot u ≠ u)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

lemma f_const {S : Finset (Fin n → Bool)} {u : Fin n → Bool} (h : rot u = u) (hu : u ∉ S) :
    f S u = n := by
  unfold f
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro j _
  rw [Function.iterate_fixed h, G, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hu, by rwa [h]⟩

/-- The counting theorem: 2 |S| + c ≤ 2^n + 1 from a lower bound P on orbit gaps. -/
theorem count_bound {m c : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (P : (Fin n → Bool) → ℕ)
    (hP : ∀ S : Finset (Fin n → Bool), isIndependent S → ∀ u, rot u ≠ u → P u ≤ f S u)
    (hsum : n * c ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u), P u)
    (hsp : ∀ s, 1 ≤ s → s ≤ m → P (Vw s) = 1 ∧ P (cw (Vw s)) = 1)
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  classical
  set NC := Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)
  set K := S.filter (fun u => rot u = u)
  have hgap : 2 * S.card + (G S).card ≤ 2 ^ n + K.card := gap_identity hS
  have hsf := sum_f S
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun u => rot u ≠ u) (f S)
  have hNC : ∑ u ∈ NC, P u ≤ ∑ u ∈ NC, f S u :=
    Finset.sum_le_sum (fun u hu => hP S hS u (Finset.mem_filter.mp hu).2)
  have hK : K ⊆ {zw, cw zw} := by
    intro u hu
    rcases fixed_const (Finset.mem_filter.mp hu).2 with h | h <;> simp [h]
  have hKc : K.card ≤ 2 := (Finset.card_le_card hK).trans Finset.card_le_two
  have hzK : (zw : Fin n → Bool) ∈ K ↔ (zw : Fin n → Bool) ∈ S := by
    simp [K, Finset.mem_filter, rot_zw]
  have hoK : (cw zw : Fin n → Bool) ∈ K ↔ (cw zw : Fin n → Bool) ∈ S := by
    simp [K, Finset.mem_filter, rot_ow]
  have hKcard : K.card = (if (zw : Fin n → Bool) ∈ S then 1 else 0) +
      (if (cw zw : Fin n → Bool) ∈ S then 1 else 0) := by
    have : K = ({zw, cw zw} : Finset (Fin n → Bool)).filter (fun u => u ∈ S) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, K]
      constructor
      · rintro ⟨hu, hr⟩
        exact ⟨fixed_const hr, hu⟩
      · rintro ⟨h | h, hu⟩ <;> subst h <;> exact ⟨hu, rfl⟩
    rw [this, Finset.filter_insert, Finset.filter_singleton]
    by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S <;>
      simp [hz, ho, zw_ne_ow]
  have hconst : n * (2 - K.card) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u), f S u := by
    rw [fix_set, Finset.sum_pair zw_ne_ow, hKcard]
    by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S
    · simp [hz, ho]
    · rw [f_const rot_ow ho]; simp [hz, ho]
    · rw [f_const rot_zw hz]; simp [hz, ho]
    · rw [f_const rot_zw hz, f_const rot_ow ho]; simp [hz, ho]; omega
  have hG : n * (c + (2 - K.card)) ≤ n * (G S).card := by
    rw [mul_add, ← hsf, ← hsplit]
    exact Nat.add_le_add (hsum.trans hNC) hconst
  have hG' : c + (2 - K.card) ≤ (G S).card := Nat.le_of_mul_le_mul_left hG (by omega)
  by_cases hk : K.card = 2
  · have hz : (zw : Fin n → Bool) ∈ S ∧ (cw zw : Fin n → Bool) ∈ S := by
      rw [hKcard] at hk
      by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S <;>
        simp [hz, ho] at hk ⊢
    by_contra hlt
    push Not at hlt
    have hGc : (G S).card = c := by omega
    have hsumeq : ∑ u ∈ NC, f S u = ∑ u ∈ NC, P u := by
      have : ∑ u ∈ NC, f S u ≤ n * c := by
        rw [← hGc, ← hsf, ← hsplit]; exact Nat.le_add_right _ _
      exact le_antisymm (this.trans hsum) hNC
    have hpt := (Finset.sum_eq_sum_iff_of_le
      (fun u hu => hP S hS u (Finset.mem_filter.mp hu).2)).mp hsumeq.symm
    apply no_tight hS hn hm hz.1 hz.2
    intro s hs1 hs
    have hv : (Vw s : Fin n → Bool) ∈ NC :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, V_nonconst hn hs1 hs⟩
    have hcv : cw (Vw s : Fin n → Bool) ∈ NC := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [rot_cw]; intro h; exact V_nonconst hn hs1 hs (cw_injective h)
    exact ⟨(hpt _ hv).symm.trans (hsp s hs1 hs).1, (hpt _ hcv).symm.trans (hsp s hs1 hs).2⟩
  · omega

/-- From the counting theorem to the independence number. -/
theorem indep_le {T : ℕ} (h : ∀ S : Finset (Fin n → Bool), isIndependent S → S.card ≤ T) :
    indepNum n ≤ T := by
  apply csSup_le
  · exact ⟨0, ∅, fun u hu => absurd hu (Finset.notMem_empty u), rfl⟩
  · rintro k ⟨S, hS, rfl⟩; exact h S hS

/-! Part 4: orbit-count lower bounds. Periodic extension of a word of length d. -/

def ext (d : ℕ) [NeZero d] (v : Fin d → Bool) : Fin n → Bool :=
  fun i => v ⟨i.val % d, Nat.mod_lt _ (NeZero.pos d)⟩

lemma ext_per (d : ℕ) [NeZero d] (hd : d ∣ n) (v : Fin d → Bool) :
    rot^[d] (ext d v : Fin n → Bool) = ext d v := by
  funext i
  rw [rot_iter]
  simp only [ext]
  congr 2
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod_right]

lemma ext_injective (d : ℕ) [NeZero d] (hd : d ≤ n) :
    Function.Injective (ext d : (Fin d → Bool) → (Fin n → Bool)) := by
  intro v w h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simp only [ext, Nat.mod_eq_of_lt i.isLt] at this
  exact this

lemma ext_nonconst (d : ℕ) [NeZero d] (hd : d ≤ n) {v : Fin d → Bool} (hv : rot v ≠ v) :
    rot (ext d v : Fin n → Bool) ≠ ext d v := by
  intro h
  apply hv
  rcases fixed_const h with h1 | h1
  · have : v = zw := ext_injective d hd (by rw [h1]; rfl)
    rw [this]; rfl
  · have : v = cw zw := ext_injective d hd (by rw [h1]; rfl)
    rw [this]; rfl

/-- At least 2^d - 2 non-constant words of length n are fixed by rot^d (d ∣ n). -/
lemma card_periodic (d : ℕ) [NeZero d] (hd : d ∣ n) :
    2 ^ d - 2 ≤ (Finset.univ.filter
      (fun u : Fin n → Bool => rot u ≠ u ∧ rot^[d] u = u)).card := by
  classical
  have hdn : d ≤ n := Nat.le_of_dvd (NeZero.pos n) hd
  rw [← card_nonconst (n := d)]
  rw [← Finset.card_image_of_injective _ (ext_injective d hdn)]
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨ext_nonconst d hdn hv, ext_per d hd v⟩

lemma not_both {u : Fin n → Bool} {p q k : ℕ} (hp : rot^[p] u = u) (hq : rot^[q] u = u)
    (hk : k * p = q + 1) : rot u = u := by
  have h1 : rot^[k * p] u = u := by
    rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed hp k
  rw [hk, Function.iterate_succ_apply', hq] at h1
  exact h1

/-- Prime-order case: one gap per non-constant orbit. -/
theorem prime_case {m c : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (hc : n * c ≤ 2 ^ n - 2)
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  apply count_bound hn hm (fun _ => 1) _ _ (fun _ _ _ => ⟨rfl, rfl⟩) S hS
  · intro S hS u hu
    exact f_ge hS hu (rot_iter_n u) (by rw [Nat.not_even_iff_odd]; exact ⟨m, hn⟩)
      (Nat.mul_one n).symm
  · rw [Finset.sum_const, smul_eq_mul, mul_one, card_nonconst]; exact hc

/-- Composite odd order n = p q = r t with proper divisors p, r: orbits of period p and r
carry extra gaps. -/
theorem composite_case {m c p q r t : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m)
    [NeZero p] [NeZero r] (hpq : n = p * q) (hrt : n = r * t)
    (hboth : ∀ u : Fin n → Bool, rot^[p] u = u → rot^[r] u = u → rot u = u)
    (hp : ¬ Even p) (hr : ¬ Even r) (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hc : n * c ≤ (2 ^ n - 2) + (q - 1) * (2 ^ p - 2) + (t - 1) * (2 ^ r - 2))
    (hsp : ∀ s, 1 ≤ s → s ≤ m →
      rot^[p] (Vw s : Fin n → Bool) ≠ Vw s ∧ rot^[r] (Vw s : Fin n → Bool) ≠ Vw s ∧
      rot^[p] (cw (Vw s) : Fin n → Bool) ≠ cw (Vw s) ∧
      rot^[r] (cw (Vw s) : Fin n → Bool) ≠ cw (Vw s))
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  classical
  let P : (Fin n → Bool) → ℕ := fun u =>
    if rot^[p] u = u then q else if rot^[r] u = u then t else 1
  apply count_bound hn hm P _ _ _ S hS
  · intro S hS u hu
    have hodd : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨m, hn⟩
    simp only [P]
    split_ifs with h1 h2
    · exact f_ge hS hu h1 hp hpq
    · exact f_ge hS hu h2 hr hrt
    · exact f_ge hS hu (rot_iter_n u) hodd (Nat.mul_one n).symm
  · set NC := Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)
    have hpt : ∀ u ∈ NC, 1 + (q - 1) * (if rot^[p] u = u then 1 else 0) +
        (t - 1) * (if rot^[r] u = u then 1 else 0) ≤ P u := by
      intro u hu
      have hnc := (Finset.mem_filter.mp hu).2
      simp only [P]
      by_cases h1 : rot^[p] u = u <;> by_cases h2 : rot^[r] u = u
      · exact absurd (hboth u h1 h2) hnc
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
      · simp [h1, h2]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_one,
      card_nonconst, Finset.filter_filter, Finset.filter_filter] at hs
    have hP1 := card_periodic p (n := n) ⟨q, hpq⟩
    have hR1 := card_periodic r (n := n) ⟨t, hrt⟩
    simp only [Nat.cast_id] at hs
    have e1 := Nat.mul_le_mul_left (q - 1) hP1
    have e2 := Nat.mul_le_mul_left (t - 1) hR1
    omega
  · intro s hs1 hs
    obtain ⟨a1, a2, a3, a4⟩ := hsp s hs1 hs
    simp [P, a1, a2, a3, a4]

end A006946H1

-- Bit-mask certificate framework adapted from reductions/oeis-a006946.R2.H2.R1.lean
-- (namespaces DeBruijnBitCertificate and DeBruijnProjectModel), renamed.
namespace A6946Cert

private def chosen {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool := mask.testBit w.toNat

private def successor {n : ℕ} (w : BitVec n) (b : Bool) : BitVec n :=
  BitVec.ofNat n (2 * w.toNat + b.toNat)

private def safeShift {n : ℕ} (mask : ℕ) (w : BitVec n) (b : Bool) : Bool :=
  successor w b == w || !chosen mask (successor w b)

private def edgeCheck {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool :=
  !chosen mask w || (safeShift mask w false && safeShift mask w true)

private abbrev Certificate {n : ℕ} (mask : ℕ) (good : BitVec n → Bool) (start width count : ℕ) : Prop :=
  ((List.range' start width).all (fun i => good (BitVec.ofNat n i)) = true) ∧
  ((List.range' start width).countP mask.testBit = count)

theorem join {n mask : ℕ} {good : BitVec n → Bool} {start a b c d : ℕ}
    (left : Certificate mask good start a c) (right : Certificate mask good (start + a) b d) :
    Certificate mask good start (a + b) (c + d) := by
  constructor
  · rw [← List.range'_append_1, List.all_append, left.1, right.1]
    rfl
  · rw [← List.range'_append_1, List.countP_append, left.2, right.2]

theorem good_at {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) (w : BitVec n) : good w = true := by
  have hmem : w.toNat ∈ List.range' 0 (2 ^ n) := by simp [w.isLt]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using (List.all_eq_true.mp h.1) w.toNat hmem

private def witness (n mask : ℕ) : Finset (BitVec n) :=
  (((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset).image (BitVec.ofNat n)

theorem mem_witness {n mask : ℕ} {w : BitVec n} :
    w ∈ witness n mask ↔ chosen mask w = true := by
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hirange, hchoice⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hlt : i < 2 ^ n := by simpa using hirange
    simpa [chosen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hchoice
  · intro hw
    exact Finset.mem_image.mpr
      ⟨w.toNat, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp [w.isLt], hw⟩),
       by simp [BitVec.ofNat_toNat]⟩

theorem witness_card {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) : (witness n mask).card = count := by
  have inj : Set.InjOn (BitVec.ofNat n)
      (↑(((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have lt {i} (hi : i ∈ ((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset) :
        i < 2 ^ n := by
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt hx), Nat.mod_eq_of_lt (lt hy)] using
      congrArg BitVec.toNat hxy
  rw [witness, Finset.card_image_of_injOn inj,
    List.toFinset_card_of_nodup ((List.nodup_range').filter _)]
  exact List.countP_eq_length_filter.symm.trans h.2

theorem witness_safe {n mask : ℕ} (h : ∀ w : BitVec n, edgeCheck mask w = true)
    (w : BitVec n) (hw : w ∈ witness n mask) (b : Bool) :
    successor w b = w ∨ successor w b ∉ witness n mask := by
  have both : (safeShift mask w false && safeShift mask w true) = true := by
    simpa only [edgeCheck, mem_witness.mp hw, Bool.not_true, Bool.false_or] using h w
  cases b
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).1
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).2

end A6946Cert

namespace A6946Proj

open OMA.S_oeis_a006946 A6946Cert

private def readWord {n : ℕ} (w : BitVec n) (i : Fin n) : Bool := w.getMsbD i

theorem readWord_injective (n : ℕ) : Function.Injective (@readWord n) := by
  intro u v h
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact congrFun h ⟨i, hi⟩

private theorem successor_getMsbD {n : ℕ} (w : BitVec n) (b : Bool) (i : ℕ) :
    (successor w b).getMsbD i =
      if i + 1 < n then w.getMsbD (i + 1) else decide (i + 1 = n) && b := by
  have h : successor w b = (w.concat b).setWidth n := by
    apply BitVec.eq_of_toNat_eq
    simp [successor, BitVec.toNat_setWidth, Nat.mul_comm]
  rw [h, BitVec.getMsbD_setWidth]
  have hi : i + (n + 1) - n = i + 1 := by omega
  rw [hi]
  simp [BitVec.getMsbD_concat, show n - (n + 1) = 0 by omega]

private theorem shift_as_successor {n : ℕ} {u v : BitVec n}
    (h : shiftsTo (readWord u) (readWord v)) :
    successor u (v.getMsbD (n - 1)) = v := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [successor_getMsbD]
  by_cases hip : i + 1 < n
  · simpa [hip, readWord] using h i hip
  · have hlast : i + 1 = n := by omega
    have hi' : i = n - 1 := by omega
    rw [if_neg hip, hlast]
    simp [hi']

private def transported {n : ℕ} (S : Finset (BitVec n)) : Finset (Fin n → Bool) :=
  S.map ⟨readWord, readWord_injective n⟩

theorem independent_transported {n : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S) :
    isIndependent (transported S) := by
  intro a ha b hb hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
  have noShift {x y : BitVec n} (hx : x ∈ S) (hy : y ∈ S)
      (hne : readWord x ≠ readWord y) (hs : shiftsTo (readWord x) (readWord y)) : False := by
    have eq := shift_as_successor hs
    rcases h x hx (y.getMsbD (n - 1)) with he | hn
    · exact hne (congrArg readWord (he.symm.trans eq))
    · rw [eq] at hn
      exact hn hy
  rcases hadj.2 with hs | hs
  · exact noShift hu hv hadj.1 hs
  · exact noShift hv hu hadj.1.symm hs

theorem indepNum_lower {n count : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S)
    (card : S.card = count) : count ≤ indepNum n := by
  have bound := OMA.R_oeis_a006946_R2.le_independence (independent_transported h)
  simpa only [transported, Finset.card_map, card] using bound

end A6946Proj

namespace A6946Low18

open A6946Cert

private def mask18 : ℕ := 0xb0ff0000fffff2ff0000000000f30000fffffffffffffffff7ff0030fffff3ff0000000000000000000000000000000000c00000fffff0ff0000000000f00000fffffffffffffffff3ff3bfffffff7fffffffffffffffffffbff23befffff3fff2ff0030fffffbff0000000000ff0000fffffffffffffffffbff00b2fffff3ff0000000000000000000000000000000000f00000f03000000000000000c000000000000000000000000000000000000000300000f3f030030000000000f0000000f30000fffff0ff0000000000300000fffffffffffffffff2ff0000fffff2ff0000000000000000000000000000000000300000ffff30f30000000000f00000fbffb2fffffffbffbfbb23f6f7ffb2b2fffffffffffffffff3ff3ebefffffffff3ff00f0fffffbff00f000f0f0ff00b0fbff3ef3fffffffff3ff00f3fbfff3fffffffffffffffffffffff3b2fffffffffffffffffffffffff3ff27f3fffffbfff2ff00f0fffffbff00b000b0b0ff00f0fffffffffffffffffaff00bffffff3fff3ff00b0fffff3ff0000000000ff0000fffffffffffffffff2ff00f3fffffbff0000000000000000000000000000000000f30000fffff3ff0000000000f30000f3ff2fbefffffbfffeff36f2feffb2f3fffffffffffffffff2ff3bf2fffff3fff3ff00b0fffff3ff00000000f0ff00b0fffffffffffffffff3ff00bbffffffff0030000030f30000000000000030000030003030f3f000c300c0000030f330f30000000000000000000000000000000000f00000f0033003000000000000000000f00000ffff00ff0000000000300000ffff00ffffff00ff00ff0000ffff30ff00300000f00300f0000000000000000000f00000ffff00f00030000000f00000000000000000000000000000000000000000000000f030f300000000000000000000000000000000000000000000000000f00000f3c000f0000000000030000000f30000ffff00ff0000000000300000ffff30ffffff30ff30ff0000ffff00ff0000000000000000000000000000000000330000ffff30000000000000f0000000f00000ffff30ff0000000000f00000fffffffffffffffff2ff0000ffffffff0000000000000000000000000000000000f30000ffff00f00000000000300000fffffffffffffffff3ff3ab3fffff7fffffffffffffffffff3fffeb2fffff3fff6ff0030fffff3ff0000000000f00000fffffffffffffffff2ff00b0fffffbff00f00000f3003003000000000030000000030000f0c300f30003000030f300f00000000000000000000000000000000000f30000f03000f30000000000f0000000f00000ffff30ff0000000000f00000ffffffffffffffff00ff0000ffff30ff0000000000000000000000000000000000f00000ffff30300000000000000000f3ff00f0fffff3ff00b000f0f0ff00f0fffffffffffffffffaff00bffffffbfff0ff00b0b0fbf0f000b000b0f0ff00f0b0fb00f0fffff6ffb0fb00f0f0ff00b0fffffffffffffffff7fff3ffffffffffffffffffffffffffffffbffbfffff7ffffff00f0ffffffff00b000b0b0ff00f0ffffffffffffffffffff00fffffffffffbff00b0fffffaff0000000030ff0000b2ffb3b6fffff2fff3ff00fbfffff6ff0000000030fb00000000000030fb0000b0fb0000fffff2ff0000000030ff0000f7ff00b0fffff3ff00b000f0f0ff00b0fffffffffffffffff7ff00fafffff2ffb3ff00f0b3fff3ff00000000b0fb00b0f2ff00b6fffff3ffbbff00f2f2fff3f2fffff3fffffffbffffff73fffffffbfffffffffffffffffff7fffffffffff3ffffff00f0ffffffff00b000b0b0ff00f0fffff7fffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff3fbfffff3ffffff00b0ffffffff00f000f0f0ff00f0fffffffffffffffff7ff00fffffffffffeff00b0ffffffff0000000030ff0000fffffffffffffffff3ff00ffffffffff0000000030ff00000000000030ff0000f0ff0000fffff3ff0000000030fb0000fffffff3fffffffffffff7f3fffffffffffffffffffffffffffffbf3fffffffff7ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fffffffffff2ff00f0fffff3ff0000000030fb0000fffffffffffffffff6ff00f2fffff3ff0000000000000000000000000000000000f30000fffffaff0000000000000000fffffffffffffffffafff6b3fffff3fffffffffffffffffff7ff2ef2fffff7fffeff00b0fffff3ff00000000b0ff00b0fffffffffffffffff2ff00b2ffffffff0000000000000000000000000000000000f00000f03330f00000000000c000000000000000000000000000000000000000f00000000330f30000000000f0000000c30000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff2ff0000000000000000000000000000000000f30000ffff30ff0000000000300000f2ff00b0fffffeff00f000f0f0ff00b0fffffffffffffffffeff00b3fffffbfff2ff00f0fffff2ff00b000f0f0ff00f0f3ff00b0fffffbfff0ff00f0b0ff00f0fffffffffffffffffffffffffffffffffffffffffffffffff7fffff3fffffffff3ff00f0fffff3ff00f000b0f0ff00b0fffffffffffffffff3ff00f2fffff7fff2ff00f0fffff6ff0000000030ff0000fffffffffffffffff2ff00f2fffff3ff00000000000000000000000000000000b0fb0000fffff3ff0000000030fb0000faff36f2fffff2fffeff6ff7f3ffbaf3fffffffffffffffff7ff32b2fffff2fff3ff00b0fffffeff00000000b0ff00b0f2fff7fffffffafff3ff00bffffffaff00f00000ffff00ff0000000000f00000ffff30ffffff00ff00ff0000ffff00ff0000000000000000000000000000000000330000ffff3000000000000030000000ff0000ffff30ff30ff003000ff00ffffff30ffffff30ff00ff0000ffff00ff30ff0030ffff00ff0000000000c3000030ff0030ffff00ff00ff0000ffff30ff0000000000000000000000000000000000c0000000f0000000000000000000000000000000000000000000000000000000000000300000300000000000c0000000000000ffff00ff0000000000000000ffff30ffffff30ff30ff0000ffff00ff0000000000000000000000000000000000000000ffff0000000000000000000000300000ffff30ff0000000000330000fffffffffffffffff0ff0000fffff3ff30f3000030f030c30000000000f3000000f00000ffff00300000000000c30000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3ff30ff0030fffff3ff0000000000f30000fffffffffffffffff0ff0000fffff3ff00c00000ffff30ff0000000000f00000ffff30ffffff00ff00ff0000ffff30ff0000000000000000000000000000000000c00000ffff00330000000000f3000030f00000ffff00ff30f0000000f00000ffffffffffffffff30ff0030ffff30ff00f30000ffff30c30000000000f0000030300000ffff00f300f3000000f000f30000000000f00000000000000030000000000000c0f0000000000000003000000000000000000000000000000000000000c00000000000000000000000f0000000000000ffff00ff0000000000000000ffff30ffffff30ff30ff0000ffff00ff0000000000c000000000000000c0000000c00000ffff000000f00000000000000000000000000000000000000000000000000000000000f00000000000300000000000000000000000000000000000000000000000f000300000000000f0000000000000ffff30ff0000000000000000ffff00ffffff00ff00ff0000ffff00ff0000000000000000000000000000000000c00000ffff0000000000000000000000030000ffff30ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000ffff00000000000000000000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3ff00ff0000fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00000000000000f000000000000000000000000000c000f000000000000000000000000000000000000000000000000000000000003000f0000000000000000000c00000ffff30ff0000000000000000ffffffffffffffff00ff0000ffff00ff0000000000000000000000000000000000000000ffff0000000000000000000000f30000ffff00ff0000000000f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000c30000ffff00f30000000000f00000fffffffffffffffffbfffbffffffffffffffffffffffffffffff3ffbfffff3fffbff0030fffff3ff0000000000330000ffffffffffffffffffff00ffffffffff000000000000000000000000000000000033000000c330f00000000000f000000000000000000000000000000000000000c00000f30300f30000000000c0000000030000ffff30ff0000000000f00000ffffffffffffffff30ff0000ffff30ff0000000000000000000000000000000000f30000ffff30f30000000000000000ffff3ffffffff7fff7ff7ff3fffff3fffffffffffffffffff7ffb3fffffffbffffff00b0fffff7ff00b000f0f0ff00f0fffffffffffff3ffffff00fff3fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfbfffff7fff3ff00f0ffffffff00f000f0b0ff00f0fffffffffffffffffbff00f7fffff3fff6ff0030ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000030000fffff0ff0000000000f30000f7fffffbfffffffff7fff3ffffffffffffffffffffffffffffff3fffffffffffffff0030ffffffff00000000b0ff0000ffffffffffffffffffff00ffffffffff00f30000ffff30ff0000000000030000ffff00ffffff00ff00ff0000ffff30ff0000000000000000000000000000000000030000ffff30f0000000000030000000f30000ffff00ff0000000000f30000ffff30ffffff00ff00ff0000ffff00ff00f00000ffff30ff000000000030000000ff0000ffff00ff30ff0000ffff00ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000f0000000000000000000f00000ffff00ff0000000000f00000ffff00ffffff30ff00ff0000ffff30ff0000000000000000000000000000000000f00000ffff00f30000000000c0000000f30000ffff00ff0000000000c30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f30000ffff00f30000000000f00000fffffffffffffffff7fffffffffffbfffffffffffffffffffbff3fffffffffff30ff0030fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00330000f0c300f30000000000f3000000030000c30000c000f00000303300f00000000000000000000000000000000000c00000f0f330f30000000000f3000000f00000ffff30ff0000000000030000ffffffffffffffff30ff0000ffff30ff00f3000000c00000000000000033000000f00000ffff30000000000000330000b0ff0030ffffffff0000000030fb0000fffffffffffffffff2ff0030fffff3ff0000000030ff00000000000030fb000030ff0000fffff0ff0000000030ff0000fffffffffffffffff3ff3ebffffff7fffffffffffffffffff7ff3bb3fffffffff7ff0030fffff7ff0000000030ff0030fffffffffffffffff7ff00b6ffffffff30fb0000bbffb0ff0000000030fb000030ff0000fbfbf0fb30ff000030fb00000000000030ff00000000000030fb000030fb0000fffbf0fb0000000030ff000030ff0000fffff0ff0000000030ff0000fffffffffffffffffaff0030ffffffff30ff000030fb30bb0000000030ff000030ff0000ffffb0fb0000000030fb0000fbffa7f3ffffffffbbbfaef2fffffefbfffffffffffffffffbff73fffffffffff7ff00b3fffffbff00b300b2f3ffc0f3f3ff37f6fffff3ffffffc0fff3fffffffffffffffffffffff7fff7f3fffff3fffffffffffffffffffbff3fbffffffbffffffd0fbffffffffa0b35bfef2ff00b6ffffffffffffffffffff08fffffffbffffff1ff3ffffffff0000000030ff0000fffffffffffffffff7ffc5b2fffff3ff0000000030fb00000000000030ff000030ff0000fffff3ff0000000030fb0000feff3afbffffffffffff73b2f3fff3f3fffffffffffffffff3ff73fafffffffff3ffd0f3fffffbff00000000f3ff40bffffffffffffffffffaff96fefffffbfff0fb0030fffbfbfb0000000030ff0000f2fbb7bbffffb7fbb2fb0030ffffb3fb0000000000000000000000000000000000ff0000fbfbf0ff0000000000f00000f0ff0030fffffffff0bb0030b0fb0030fffffafffffff3fff2ff0030fffffaffb0ff0030fbffb6fb0000000030ff0030f3ffffb2fffff7ffbafb0030bffffbfb0000000000000000000000000000000000fb0000fffbf0ff0000000000f000000000000000000000000000000000000000ff0000fbffb0ff0000000000f0000030fb0000ffffb0ff0000000000f00000fffffefffffff2ffb3ff0030ffffb3ff0000000000000000000000000000000000ff0000ffffb0fb0000000000f00000f0fb0030ffffb3ff0000000030fb0000fffffffffffffffff2ff0030fffff3ff0000000030ff00000000000030ff000030fb0000ffffb0ff0000000030fb0000fffffffffffffffff6ffe3fbfffff3ffffffffffffffffffffff36fefffff7ffffff0030fffff3ff0000000030fb0030fffffffffffffffffeff00f0fffffbff30ff0030fbfbb0ff0000000030fb000030ff0030fbfbb0ff30ff0030beffb0fb0000000000000000000000000000000030fb0000fbffb0fb0000000030fb000030ff0030ffffb0ff0000000030ff0030fffffffffffffffffbff0030fffffaff30ff003030ff30fb0000000030ff003030ff0030fffff0ff3030003030fb0030f6ff03f3fffffbff20f300fff2ff20f6ffffffffffffffffffff00fefffff7ffb2fb0cb2b3ffffff00f300b7befb03fbbefb0bf3fffffefffaffc0bbbfff02bbffffffffffffffffffff3ffffffffffffffffffffffffffffffffff3fffff7ffffff00b2ffffffffc0ffdef3f3ff00f3ffffffffffffffffffff00ffffffffffffff3cb3fffff3ff0000000030ff0000fefff2bffffffefff3ff00b3fffff7ff0000000030ff00000000000030ff0000f0ff0000fffff2ff0000000030fb0000f3ffc0f3fffffeff03b70afbbefb0cf2fffffffffffffffff3ff00bffffff3fff7ff0ffbb6fbf3ff00000000f3ff18fafffb00fffffffbfff3ff0dfef3fff3f3ffffb3fbfffffbffffff37f7fffffbfffffffffffffffffff3fffff3fffffbffffff83ffffffffff1ff307f7ffff00b3fbffffffffffffffffff90fffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffff7fbffffffffffff30faffffffff00f600ffb3fff0fffffffffffffffffff3ff00fffffff7fff7ff01f7fffff7ff0000000030ff0000fffffffffffffffff3ffd0fffffff7ff0000000030fb00000000000030ff0000f0fb0000ffffffff0000000030ff0000fffffffffffffffff3fff7f3ffffffffffffffffffffffffffffffffffffffffffff00ffffffffff00000000f3ff37b3ffffffffffffffffffff00f3ffffffffffff00f0fffff7ff0000000030fb0000fffffffffffffffff3ff0ff3fffff7ff0000000000000000000000000000000000fb0000fffffbff0000000000f00000fffffffffffffffffffff2fafffffffffffffffffffffffff2fff3f6fffff7ffffff00f7ffffffff00000000ffff50f3ffffffffffffffffffff03f2fffffbff0000000000000000000000000000000000ff0000ffffb0fb0000000000f000000000000000000000000000000000000000fb0000fffbb0ff0000000000f0000030ff0000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000ffff0bf2fffff3ff2cbe38b7f3ff00f7fffffffffffffffffaff0efbfffff3fff3ff00f2fffffeff1bff00f7f3ff00fff3ff0ffbfffffffff3bf3cb2f2ff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffb7f7fffffffffefffef6ffffffffc0ffe0fff3ff00fffffffffffffffffff3ff14f3fffff3fff3ff00f3fffff3ff0000000030ff0000fffffffffffffffff3ff0bfffffff3ff00000000000000000000000000000000f0ff0000fffff3ff0000000030fb0000ffff7ff3ffffffffffffbff6f3ffffb3fffffffffffffffffaffa2fbfffff7fffeffc5fffffffaff00000000b2ff00f3f3fffffffffff3ffffff00fbfffff3ffb0fb0030fffff6ff0000000030ff0000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000fffffffffffffffff3ff23bbfffff3fffffffffffffffffff2ffefb2fffff3fff7ff0030fffff3ff0000000030fb0030fffffffffffffffff3ff00b3fffffbff00000000000000000000000000000000003000000030000000000000000000000000000000000000000000000000000000000000f00000300000000000f0000000300000ffffb0ff0000000000f00000fffffffffffffffff3ff0030ffffb3ff0000000000000000000000000000000000000000ffff00000000000000000000bbfb3bb3fffff3ffb3fa23f6f2ffb3b3fffffffffffffffff3fff7b2fffff3ffb2ff00f0bfffb2ff00b000b0f0fb00f0befb32bbffffb2fff3bb00b3b6fbb3f2ffffffffffffffffffff32b7fffff3fffffffffffffffffffaff2ef3fffff7fff3ff00b0fffff7ff00f000f0f0fb00f0fffffffffffffffffbff00f2fffffffffeff00f0fffffeff0000000030fb0000fffffffffffffffff7ff00f6fffff7ff0000000000000000000000000000000030ff0000ffffb2ff0000000030fb0000f7ff22b3fffff7fffeff36b2fbffb2f7ffffffffffffffffffff32befffffffffeff00f0fffff3ff00000000b0ff00f0fffffffffffffffff6ff00b6ffffffff00000000f00000000000000000c0000000c00000c00000f00000000000f000000000000000000000000000000000000000c0000030f00000000000000030000000000000ffff30ff0000000000c00000ffff30ffffff00ff00ff0000ffff00ff00000000000000000000000000f0000000000000ffff000000f00000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000003000300000000000c0000000f00000ffff00ff0000000000000000ffff00ffffff00ff30ff0000ffff00ff0000000000000000000000000000000000300000ffff00c00000000000f0000000c30000ffffb0ff0000000000000000fffffffffffffffffaff0000fffff3ff0000000000000000000000000000000000000000ffff00000000000000300000fffffffffffffffff2ff33befffffbfffffffffffffffffff2ff23b7fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b0fffff3ff00c0000000000030000000000000000000c0000000f0000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000ffffb0ff0000000000000000ffffffffffffffff30ff0000fffff3ff0000000000000000000000000000000000000000ffff00000000000000000000f3ff00f0fffff3ff0000000030fb0000fffffffffffffffff2ff00b0fffff7ff0000000030ff00000000000030ff000030fb0000fffff2ff0000000030ff0000ffffffffffffffffffff3fffffffffffffffffffffffffffffffbff3fffff7ffffff00f0ffffffff00000000f0fb00f0fffffffffffffffffbff00f7fffffffffbff00f0fbffb3fb0000000030ff0000f7fffefbfffff2fff2ff00b0bafbb3fb0000000030fb00000000000030fb000030fb0000fbfbf3fb0000000030ff0000beff00f0ffffb3ff0000000030fb0000fffffffffffffffff2ff00b0fffff2ff30ff000030fb30ff0000000030ff000030fb0000ffffbbff0000000030fb0000f7ff3ffffffff7fff7fffff3fffffffffffffffffffffffff3fff3fbfffff3ffffff40f7fffff3ffb2f328fbf3ffe0b6fffffff3ffffffffffff84fffbfff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffff7fffbff00f3ffffffff00f20ef7b2ff00fefffffffffffffffff3ff35fffffff3fff3ff00f0ffffffff0000000030ff0000fffffffffffffffffbff00fffffff3ff0000000030fb00000000000030fb000030fb0000fffff3ff0000000030ff0000ffff3ffffffffbffffff7bfff7ffffffffffffffffffffffffff77fffffffffff3ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fbfffff7ffb7fb00f0ffffb3ff0000000030fb0000ffffb6ffffffb7ffbaff00f0fffff2ff0000000000000000000000000000000000fb0000ffffbaff0000000000f00000f2fbf7feffffb3fffeff62f3fafff7befffff3fffffff3fff7ff22f2fffff3ffb2ff00b0fffff3ff00000000b0ff00b0b6ffb6f2ffffb2fffeff00f0ffffbfff0000000000000000000000000000000000c000000000000000000000003000000000000000000000000000000000000000300000f0000000000000000000000030fb0000fffff0ff0000000000f00000ffffb2ffffffb3ffb3ff0030fffffeff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000bbfb00b0ffffb2ff00b000f0b0ff00b0fffffffffffffffffbff00f0fffffbfff3ff00b0f3fff3fb00b000b0b0fb00f0f3ff00f0fffff3ffb0bb00b0f0fb00b0fffffffffffffffff7fffffffffffbfffffffffffffffffff7fffff7fffff7fff7ff00f0fffff3ff00b000b0b0fb00f0fffffffffffffffff7ff00f0fffff3fff7fb00f0ffffbaff0000000030ff0000f3fff3b3ffffb3ffffff00f0fbffb6ff0000000000000000000000000000000030fb0000fffff3ff0000000030ff0000f3ff00b0fffff7ffbfbb00b0f3ffbabeffffffffffffffffb7ff00b0ffffb7fffbfb00b0fffbfefb00000000f0fb00f0f3fbbbbbfffff3ffb3fb00b0f2fbbbbf30ff0000fffff0ff0000000000000000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000fffff0ff0000000000f00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0030fffff3fff0ff0000fffff3ff0000000000ff0000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000f00330000000000000c000000000000000000000000000000000000000c00000f03030f0000000000000000000c00000fffff0ff0000000000c00000fffffffffffffffff0ff0000fffff0ff0000000000000000000000000000000000c00000ffff30c30000000000000000f0ff0030fffff3ff3030000030ff0000fffffffffffffffff0ff0030fffff3fff0ff0000fffff3ff0030003000ff0030f0ff0000fffff3fff0ff0030f3fff3fffffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0000003000ff0030fffffffffffffffff0ff0000fffff3fff0ff0000fffff3ff0000000000ff0000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000330000fffff0ff0000000000000000f0ff0000fffff3fff0ff0030f0ff3030fffffffffffffffff0ff0000fffff3fff0ff0000fffff3ff0000000030ff0030fffffffffffffffff0ff0030fffff3ff0030000033c000f0000000000000000030303000330300f300000000000300300000000000000000000000000000000000300000c0f00000000000000000000000c00000ffff30f00000000000300000ffff30f0ffff30f300f000000fff00f000f00000f0c000c30000000000f00000000000000fff000000f00000000000000000000000000000000000000000000000c0000000c000f00000000000f000000000000000000000000000000000000000300000f00030000000000000300000000000000cff0030000000000000000033ff30f0cc30000300f30000ffff30c30000000000000000000000000000000000000000ff3f0000000000000030000000000000fc0000f00000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000c000000fcc30f30000000000f00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0000fffff3fff0ff0000fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00030000f0330030000000000000000000000000c0f030f300f0000000f000f00000000000000000000000000000000000f00000c0f00033000000000000000000f000000cff00f00000000000300000ffffffffffffffff00f00000cfff300000000000000000000000000000000000003300003cc30003000000000030000000ff0030fffff0ff0000003000300030fffffffffffffffff0ff0000fffff3ff00f3003030c030300000000030c0003030f30030fffff0ff0000000030f00030fffffffffffffffffffff3fffffffffffffffffffffffffffffffffbfffff7ffffff0000ffffffff0030003000ff0000ffffffffffffffffffff00ffffffffff00ff0000fffff0ff000000000000000000ff3030fffff0ff30ff0030fffff0ff00000000003300000000000000f0000000f30000fffff0ff000000000033000030ff0000fffff0ff0030000030c30030fffffffffffffffff0ff0000fffff0ff00f00000000030f30000000000c0000030330030fffff0ff3000000000300030f7fff3fffffffbfff7ff3ffff7fffffffffffffffffffffffffffffffffff7ffffff0030fffffbff0000003000ff0000fffffffffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff7fffffff3ffffff0000ffffffff0030000030ff0000fffffffffffffffff3ff00fffffffffff0ff0030fffff7ff0000000030ff0000fffffffffffffffff7ff00fbfffff7ff00000000000300000000000000f3000030f00000fffff0ff0000000030f00000fffffff3fffffffff7fff3fbf7fffffffffffffffffffffffffffffbfffffffff3ff0000ffffffff0000000030ff0030ffffffffffffffffffff00fbffffffff00ff0030fffff0ff0000000030f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000fffff0ff0000000000f00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3fff0ff0030fffff3ff0000000030ff0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000c3000003f000300000000000f000000000000000000000000000000000000000000000f0c300030000000000c0000000000000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff0ff0000000000000000000000000000000000030000ffff00ff0000000000300000f0ff0000fffff0ff0030003030ff0000fffffffffffffffff0ff0030fffff3fff0ff0000fffff0ff0030003030ff0000f0ff0000fffff0ff3003000030ff0030fffffffffffffffffffffffffffffffffffffffffffffffff3fffff3fffffffff0ff0030fffff3ff0030000030ff0030fffffffffffffffff0ff0030fffff3fff0ff0000fffff0ff0000000030ff0000fffffffffffffffff0ff0000fffff0ff0000000000000000000000000000000000300000fffff0ff0000000000330000f0ff0000fffff0fff0ff0000f0ff0030fffffffffffffffff0ff0000fffff0fff0ff0000fffff0ff0000000000ff0000f0fff0fffffff0fff0ff0030fffff0ff00c30000fff000f00000000000300000f3ff00f0ffff000000f30000f3ff00c30000000000000000000000000000000000000000ffff00030000000000c0000030f30030ff0f30f330f0000000000000ffff00f0ffff30c030030030fff0003030030030ff3000f00000000000030000003300000fff303030000000fff330300000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000f00000000000c0000000000000ffff30f300000000000000000fff00000c0300f000f00000ffff00f00000000000000000000000000000000000000000ffff0000000000000000000000000000f00f30f00000000000f00000fffffffffffffffff0ff0000fffff3ff0003000000f33000000000000003000000f00000ffff30f00000000000c00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3ff00ff0000fffff3ff0000000000f30000fffffffffffffffff0ff0030fffff3ff00f000000fff00f00000000000030000fff030c0ff33003030030030ff0f00f30000000000000000000000000000000000f00000ffff30000000000000f0000000c00000ff00003030c3003000f00000ffffffffffffffff00f00000fc3f003300000030ffff0000000000000030000000f00000ff0c000300f0000000f000f00000000030f00030000000000030000000000000f0c000c000000000003000000000000000000000000000000000000000f00000000000f00000000000300000000000003ff000000000000000000000fc0000f0ffc000c000000000ffff30f000300000000000000000000000000000000000003cff000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000c00030000000000000000000000000f0ff00330000000000000000ffff00c3ffff000030f0000000ff00000000000000000000000000000000000000f00000ffff00000000000000c0000000c00000fffc00c00000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f000000cff00000000000000c00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0000fffff3ff00ff0030fffff3ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f0000000c000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000ffffffffffffffff00f00000f0c030f00000000000000000000000000000000000000000ffff00f0000000000000000000000000ffff00ff0000000000c00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f00000ff0000f00000000000c00000ffffffffffffffffffff3bffffffffffffffffffffffffffffffbffffffff3fffbff0030fffff7ff0000000000300000ffffffffffffffffffff00ffffffffff000000000000000000000000000000000000000000f3003300000000000000000000000000000000000000000000000000f3000000f000c30000000000c0000000000000ffff00c00000000000000000ffffffffffffffff00000000ccff00f00000000000000000000000000000000000000000fff000f30000000000300000f7fff3fffffff7fff7fffff7fffff3fffffffffffffffffff7ffb3fffffff3ffffff0000fffff3ff0000000030ff0030fffffffffffff3ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffff7fffbff0030ffffffff0000003030ff0000ffffffffffffffffffff00f7fffff7fff0ff0000ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000030000fffff0ff0000000000f00000f7ff3ff3fffffffff7ff33fff7ffffffffffffffffffffffffff3ffffffffffff7ff0030ffffffff0000000030ff0000ffffffffffffffffffff00fbffffffff00000000ff3000f30000000000f00000f30f3003f03f30c000f00000ffff00c00000000000000000000000000000000000330000ff0300300000000000f0000000f00000ffff00f30000000000030000fc300000ffff00c000f00000ffff000000f00000ff000030000000000000000000f03000f00f30f300f30000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c000c0000000000000000000030000000300c300000000000000000fff000003ff000000f00000ffff00000000000000000000000000000000000000f00000fccf00f00000000000f0000000f00000ffff00f00000000000f00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000ff3000000000000000f00000fffffffffffffffff3fffffffffffffffffffffffffffffffbffffffffffffff00ff0000fffff3ff0000000000f00000fffffffffffffffff0ff0030fffff3ff00000000c00000f0000000000000000000000000300000c300f00000000030f0000000000000000000000000000000000033000033f300300000000000c00000000300000fcc00000000000000330000ffffffffffffffff30f30000ffff00f000f00000000000000000000000f0000000000000ffff00300000000000f0000030ff0030fffff0ff0000000000c30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000030000fffff0ff0000000000f00000fffffffffffffffff2ff36f3fffff3fffffffffffffffffff7ff3bb2ffffffffffff0030fffffbff0000000030ff0000ffffffffffffffffffff00befffff7ff0000000000000000000000000000000000f00000f3f030300000000000f000000000000000000000000000000000000000f30000030030f30000000000f0000000c00000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff0ff0000000000000000000000000000000000f00000ffff30f00000000000300000ffffeff3fffff3ffbfbffff2fffff2f2ffffffffffffffffffff7bf7ffffffffffffb0bbfffffbff00f300b3f3ffa3f3ffff32f6fffffffffeff00fff3fffffffffffffffffffffff2fff7b2fffff3fffffffffffffffffff3ffb7bffffff3ffffffccf3ffffffff00f370feb2ff00b3ffffffffffffffffffff00fefffff7fff3ff10f3fffff7ff0000000030ff0000fffffffffffffffffbff00feffffffff0000000000000000000000000000000000f00000fffff0ff0000000030f00000f7ffefb7fffffffffbffb3f3f2fffff3fffffffffffffffff3ff7bfafffffffff3ffd0f3fffff3ff00000000f7ff00bfffffffffffffffffffffdcbefffff3ff30300030f03030f00000000000f0000030f00033f3f000c300f3000030f030f00000000000000000000000000000000000f0000000c030f30000000000f0000030f30000ffff00ff3000000030f30000ffff30ffffff30ff00ff0030ffff00ff30030030f0f330300000000030f3000000f03030ffff30f030c3003030f000f30000000000000000000000000000000000000000f0f330c00000000000f000000000000000000000000000000000000000330000f30300f00000000000c0000000f00000ffff30ff0000000000c00000ffff00ffffff00ff00ff0030ffff00ff0000000000000000000000000000000000300000ffff00f3000000000000000000030000ffff00ff0000000000030000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000c00000ffff00c30000000000c00000fffffffffffffffffeffbbfbfffff3ffffffffffffffffffffff27fafffff3fff0ff0000fffff3ff0000000030f30000fffffffffffffffff0ff0030fffff3ff00c00000f3f330f00000000000c0000000030000f0c330f30030000030f300c00000000000000000000000000000000000000000f0f33003000000000000000000030000ffff00ff0000000000f00000ffffffffffffffff30ff0000ffff00ff0000000000000000000000000000000000c30000ffff30c30000000000000000b3ff03f7fffff7ff00f700b3fbff70f7ffffffffffffffffffff00fefffff7fff6ff0cf3b3fffbfb00fb03f2ffff00f3b7fb9bfeffffffffbbff00fefefbe2f3ffffffffffffffffffff3ffbfffffffffffffffffffffffffffffffffffff7ffffff00b3ffffffffe0ff00f3b7ff80ffffffffffffffffffffff00ffffffffffffff35b3fffff3ff0000000030ff0000ffffb2fffffffeffbaff00befffff7ff0000000030ff00000000000030ff0000f0fb0000ffffffff0000000030fb0000f3ffc4f7ffffffffe2f7e6ffbefb00b2fffffffffffffffff3ff00fbfffff3fff3ff0fbeb6fbf2ff00000000f2ff30b3ffff00fbfffff3fff3ff03faf7fbf7ffffffb3fbfffff3fffffffffffffffffffffffffffffffffff3fffff3fffff7ffffff03fffffffbff31f23ff7faff30f2fffffff7ffffffffffff60fff3fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff3fffffffffffffff12f3fffffbff40fe00fbb3ff40fffffffffffffffffff3ff0afffffff3fff7ff00f3ffffffff0000000030ff0000fffffffffffffffff3ff36ffffffffff0000000030fb00000000000030ff0000b0fb0000fffff7ff0000000030ff0000fffffffffffffffff7fffff3fffffffffffffffffffffffffffffffbfffffffff3ff00ffffffffff00000000ffff0fffffffffffffffffffffff00f3fffff3ffbbff00f0fffff7ff0000000030fb0000fffffffffffffffff3ff2eb2ffffffff0000000000000000000000000000000000330000fffff3ff0000000000f00000ffffffffffffffffffff72f7fffffffffffffffffffffffff7fff6f6fffff3ffffff20f7fffff7ff00000000ffffd0befffffffffffffffff2ff00f2fffffbff0000000000000000000000000000000000f30000f0f0300300000000003000000000000000000000000000000000000000f30000f3f030c00000000000f0000000f30000fffff0ff0000000000f00000fffffffffffffffffbff0000fffff3ff0000000000000000000000000000000000f30000ffff30ff0000000000f00000f2ff0af6fffff3ff00ffc0f6f3ff00fffffffffffffffffff3ff00f3fffff7fff7ff00faffffffff00ff00f3b2ff40f7f3ff0ff6fffff3fff7bf36b3f6ffcbbefffffffffffffffffbfffffffffffffffffffffffffffffff3ffb7fffffffffff3fffdf3ffffffff00fa01fff3ff00b3fffffffffffffffff3ff10f3fffff3fff2ff00fffffff3ff0000000030ff0000fffffffffffffffffbff8ff7fffff3ff00000000000000000000000000000000f0ff0000fffffeff0000000000f00000ffff77f6ffffffffffffefb6fffffbf3fffffffffffffffffbff33bffffff6fffbffc0b3fffff2ff00000000b3ff00b3fffff3fffffff6ffffff00f3fffff3ff00f00000ffff00ff0000000000f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000ffff30ff0000000000c00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3fff0ff0030fffff3ff0000000000f30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000300000f00000000000c0000000000000ffff00ff0000000000000000ffffffffffffffff00ff0030ffff00ff0000000000000000000000000000000000300000ffff00c0000000000000000000300000ffff00ff0030000030f00030fffffffffffffffff0ff0000fffff3ff00c00000000300300000000000f3000000f30000ffff30ff3033003030f00030fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0030003000f00030fffffffffffffffff0ff0000fffff3ff30030000ffff00ff0000000030f00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f30000ffff30ff0000000000f30000f0ff0000fffff3fff0ff0030f0ff0000fffffffffffffffff0ff0000fffff3fff0ff0030fffff3ff0000000030300000fffffffffffffffff0ff0030fffff3ff00c00000f00000000000000000c0000000c00000000000f000000000000000000000000000000000000000000000000000f0000000f000300000000000f0000000000000cfff00c00000000000f0000030f300f0f33f003000f0000003ff30c300000000000000f00000000000000000000000003fcf00000030000000c000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000c000000000000000c0000000300000ffff00f00000000000000000ffff00f3ff0300c030f30000ffff00030000000000000000000000000000000000f00000f0cc00000000000000f0000000f00000ffff00ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000300000ffff00000000000000f00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0000000000f00000fffffffffffffffff0ff0000fffff3ff00000000f0000000000000000030000000000000c030000000c00000000000000000000000000000000000000000000000000000c0c00000000000000000000000f00000ffff30ff0000000000000000ffffffffffffffff00ff0000ffff00ff0000000000000000000000000000000000000000ffff00300000000000c0000030c00030ffff00ff0000000030f00000fffffffffffffffff0ff0030fffff3ff0000000030c300000000000030c0000030330000ffff00ff0000000000f30000fffffffffffffffffbff3fffffffffffffffffffffffffffffff3ffffffff3ffffff0030fffff7ff0000000030330000fffffffffffffffffbff00f7ffffffff00f3003000c000030000000030f0000000030000c3f300f00033000000c030030000000000f000000000000000f0000000c00000f3f300f30000000000f0000030f30000ffff30ff0000000000f00000ffffffffffffffff30ff0000ffff30ff30c3000030c300f30000000030f3000000030000ffff00ff0000000030000000ffff3ffffffff3ffffff3ff3fffffffffffffffffffffffffbfff3fbfffffbffffff00f2ffffffffbaf33cf3fbfff4f6fffffff3fffffffff7ffb0fffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7ffffff00f7ffffffff00f302f7beff08feffffffffffffffffffff0bfffffffbfff0ff0030ffffffff0000000000ff0000fffffffffffffffffbff00ffffffffff0000000030f300000000000030f0000030f00000fffff0ff0000000000030000ffffbff7fffffbffffff7bffffffffffffffffffffffffffffffb7ffffffffffffff0030ffffffff00000000f0ff0000ffffffffffffffffffff00f3fffff7ff30300030ffff30ff0000000030f30000ffff30ffffff00ff30ff0000ffff30ff0000000000000000000000000000000000300000ffff00ff000000000030000000f00000ffff30ff00f0000000f00030ffff30ffffff30ff30ff0030ffff00ff00f00000ffff00ff0000000000f0000030ff3030ffff30ff00ff0030ffff30ff0000000000000000000000000000000000c000000000000000000000003000000000000000000000000000000000000000c00000000000c00000000000c0000000c00000ffff00ff0000000000f00000ffff30ffffff30ff30ff0030ffff00ff0000000000000000000000000000000000c00000ffff00ff0000000000f0000000c00030ffff00ff0000000030330000fffffffffffffffff0ff0000fffff3ff00f0000000f030f00000000030f0000000000000ffff00ff0030000030c30000fffffffffffffffff3fffffffffffffffffffffffffffffffffffff7fffff7fff0ff0030fffff3ff0000000000f00000fffffffffffffffff0ff0000fffff3ff00f00000ffff30ff0000000000c0000030003030ffff30ff00f00000303330030000000000000000000000000000000030c00000ffff30ff0000000030c0000000300030ffff30ff0000003000030030ffffffffffffffff00ff0030ffff00ff00f00030303030300000000000f0000030f00030ffff30ff00f300303030300030ff0000fffff2ff0000000000fb0000fffffffffffffffff7ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff3ff3bfffffff7fffffffffffffffffffbff23befffff3fff2ff0030fffffbff0000000000ff0000fffffffffffffffffbff00b2fffff3ff0000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000fffff0ff0000000000f00000fffffffffffffffff2ff0000fffff2ff0000000000000000000000000000000000f30000ffff30f30000000000f00000fbffb2fffffffbffbfbb23f6f7ffb2b2fffffffffffffffff3ff3ebefffffffff3ff00f0fffffbff00f000f0f0ff00b0fbff3ef3fffffffff3ff00f3fbfff3fffffffffffffffffffffff3b2fffffffffffffffffffffffff3ff27f3fffffbfff2ff00f0fffffbff00b000b0b0ff00f0fffffffffffffffffaff00bffffff3fff3ff00b0fffff3ff0000000000ff0000fffffffffffffffff2ff00f3fffffbff0000000000000000000000000000000000fb0000fffff3ff0000000000f30000f3ff2fbefffffbfffeff36f2feffb2f3fffffffffffffffff2ff3bf2fffff3fff3ff00b0fffff3ff00000000f0ff00b0fffffffffffffffff3ff00bbffffffff00f30000f3f330f30000000000f0000030f33033f3f330f330f3000030f330f30000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffb0ffffffb0ff30ff0000ffffb0ff00f30000f3f330f30000000000f0000000f30000ffff30f300f0000000f000000000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffb0ffffffb0ff30ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f0000000f30000ffffb0ff0000000000f00000fffffffffffffffff2ff0000ffffffff0000000000000000000000000000000000f30000ffff30f30000000000f00000fffffffffffffffff3ff3ab3fffff7fffffffffffffffffff3fffeb2fffff3fff6ff0030fffff3ff0000000000fb0000fffffffffffffffff2ff00b0fffffbff00f30000f3f330f30000000000f0000000f30000f3f330f300f3000030f330f30000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffffffffffffff30ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f00000f3ff00f0fffff3ff00b000f0f0ff00f0fffffffffffffffffaff00bffffffbfff0ff00b0b0fbf0f000b000b0f0ff00f0b0fb00f0fffff6ffb0fb00f0f0ff00b0fffffffffffffffff7fff3ffffffffffffffffffffffffffffffbffbfffff7ffffff00f0ffffffff00b000b0b0ff00f0ffffffffffffffffffff00fffffffffffbff00b0fffffaff0000000030ff0020b2ffb3b6fffff2fff3ff00fbfffff6ff0000000030fb00200000000030fb0020b0fb0020fffff2ff0000000030ff0020f7ff00b0fffff3ff00b000f0f0ff00b0fffffffffffffffff7ff00fafffff2ffb3ff00f0b3fff3ff00000000b0fb00b0f2ff00b6fffff3ffbbff00f2f2fff3f2fffff3fffffffbffffff73fffffffbfffffffffffffffffff7fffffffffff3ffffff00f0ffffffff00b000b0b0ff00f0fffff7fffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff3fbfffff3ffffff00b0ffffffff00f000f0f0ff00f0fffffffffffffffff7ff00fffffffffffeff00b0ffffffff0000000030ff0020fffffffffffffffff3ff00ffffffffff0000000030ff00200000000030ff0020f0ff0020fffff3ff0000000030fb0020fffffff3fffffffffffff7f3fffffffffffffffffffffffffffffbf3fffffffff7ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fffffffffff2ff00f0fffff3ff0000000030fb0020fffffffffffffffff6ff00f2fffff3ff0000000000000000000000000000000000fb0000fffffaff0000000000f00000fffffffffffffffffafff6b3fffff3fffffffffffffffffff7ff2ef2fffff7fffeff00b0fffff3ff00000000b0ff00b0fffffffffffffffff2ff00b2ffffffff0000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff2ff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000f2ff00b0fffffeff00f000f0f0ff00b0fffffffffffffffffeff00b3fffffbfff2ff00f0fffff2ff00b000f0f0ff00f0f3ff00b0fffffbfff0ff00f0b0ff00f0fffffffffffffffffffffffffffffffffffffffffffffffff7fffff3fffffffff3ff00f0fffff3ff00f000b0f0ff00b0fffffffffffffffff3ff00f2fffff7fff2ff00f0fffff6ff0000000030ff0020fffffffffffffffff2ff00f2fffff3ff00000000000000000000000000000000b0fb0020fffff3ff0000000030fb0020faff36f2fffff2fffeff6ff7f3ffbaf3fffffffffffffffff7ff32b2fffff2fff3ff00b0fffffeff00000000b0ff00b0f2fff7fffffffafff3ff00bffffffaff30fb0000ffffb0ff0000000000fb0000ffffb0ffffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000b0ff0030ffffb0ffb0ff0030b0ffb0ffffffb0ffffffb0ffb0ff0030ffffb0ffb0ff0030ffffb0ff0000000000fb0000b0ffb0b0ffffb0ffb0ff0030ffffb0ff000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000300000000000c0000000000000ffffb0ff0000000000000000ffffb0ffffffb0ffb0ff0000ffffb0ff0000000000000000000000000000000000000000ffff0000000000000000000030fb0000ffffb0ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff30fb000030fb30fb0000000000fb000030fb0000ffffb0fb0000000000fb0000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3ffb0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff30fb0000ffffb0ff0000000000fb0000ffffb0ffffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f30000b0fb0030ffffb0ffb0fb0030b0fb0030ffffffffffffffffb0ff0030ffffb0ffb0fb0030ffffb0fb0000000000fb0000b0fbb0b0ffffb0fbb0fb0030bbfbb0fb00c0000000f00000000000000030000000c00000f000000000c00000000000000000000000000000000000000000000000000000000000000000000000c0000000000000ffffb0ff0000000000300000ffffb0ffffffb0ff30ff0000ffffb0ff00000000000000000000000000c0000000c00000ffff000000f00000000000000000000000000000000000000000000000000000000000f00000000000300000000000000000000000000000000000000000000000c000000000000000f0000000000000ffffb0ff0000000000000000ffffb0ffffffb0ff30ff0000ffffb0ff0000000000000000000000000000000000f00000ffff0000000000000000000000f30000ffffb0ff0000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000c00000ffff00300000000000c00000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0030fffff3ffb0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff00000000000000f0000000000000000000c0000000f0003000c0000000000000000000000000000000000000000000000000000000000030000000000000000000f00000ffffb0ff0000000000000000ffffffffffffffff30ff0000ffffb0ff0000000000000000000000000000000000000000ffff0030000000000000000030fb0000ffffb0ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000fffffffffffffffffbfffbffffffffffffffffffffffffffffff3ffbfffff3fffbff0030fffff3ff0000000000fb0000ffffffffffffffffffff00ffffffffff0000000000000000000000000000000000f30000f3f330f30000000000f000000000000000000000000000000000000000f30000f3f330f30000000000f0000000f30000ffffb0ff0000000000f00000ffffffffffffffffb0ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f00000ffff3ffffffff7fff7ff7ff3fffff3fffffffffffffffffff7ffb3fffffffbffffff00b0fffff7ff00b000f0f0ff00f0fffffffffffff3ffffff00fff3fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfbfffff7fff3ff00f0ffffffff00f000f0b0ff00f0fffffffffffffffffbff00f7fffff3fff6ff0030ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000fb0000fffff0ff0000000000f30000f7fffffbfffffffff7fff3ffffffffffffffffffffffffffffff3fffffffffffffff0030ffffffff00000000b0ff0000ffffffffffffffffffff00ffffffffff00f30000ffffb0ff0000000000f30000ffffb0ffffffb0ffb0ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f0000000f30000ffffb0ff0000000000f30000ffffb0ffffffb0ffb0ff0000ffffb0ff00f30000ffffb0ff0000000000f30000b0ffb0b0ffffb0ffb0ff0000ffffb0ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000f0000000000000000000f30000ffffb0ff0000000000f00000ffffb0ffffffb0ffb0ff0000ffffb0ff0000000000000000000000000000000000f30000ffff30f30000000000f0000000f30000ffffb0ff0000000000f30000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f30000ffff30f30000000000f30000fffffffffffffffff7fffffffffffbfffffffffffffffffffbff3fffffffffffb0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff00b0fffff3ff00f30000f3f330f30000000000f3000000f30000f3f330f300f3000030f330f30000000000000000000000000000000000f30000f3f330f30000000000f3000000f30000ffffb0ff0000000000f30000ffffffffffffffffb0ff0000ffffb0ff00f3000000f300000000000000f3000000f30000ffff30f30000000000f30000b0ff0030ffffffff0000000030fb0020fffffffffffffffff2ff0030fffff3ff0000000030ff00200000000030fb002030ff0020fffff0ff0000000030ff0020fffffffffffffffff3ff3ebffffff7fffffffffffffffffff7ff3bb3fffffffff7ff0030fffff7ff0000000030ff0030fffffffffffffffff7ff00b6ffffffff30fb0020bbffb0ff0000000030fb002030ff0020fbfbf0fb30ff002030fb20200000000030ff00200000000030fb002030fb0020fffbf0fb0000000030ff002030ff0020fffff0ff0000000030ff0020fffffffffffffffffaff0030ffffffff30ff002030fb30bb0000000030ff002030ff0020ffffb0fb0000000030fb0020fbffa7f3ffffffffbbbfaef2fffffefbfffffffffffffffffbff73fffffffffff7ff00b3fffffbff00b300b2f3ffc0f3f3ff37f6fffff3ffffffc0fff3fffffffffffffffffffffff7fff7f3fffff3fffffffffffffffffffbff3fbffffffbffffffd0fbffffffffa0b35bfef2ff00b6ffffffffffffffffffff08fffffffbffffff1ff3ffffffff0000000030ff0020fffffffffffffffff7ffc5b2fffff3ff0000000030fb00200000000030ff002030ff0020fffff3ff0000000030fb0020feff3afbffffffffffff73b2f3fff3f3fffffffffffffffff3ff73fafffffffff3ffd0f3fffffbff00000000f3ff40bffffffffffffffffffaff96fefffffbfff0fb0030fffbfbfb0000000030ff0020f2fbb7bbffffb7fbb2fb0030ffffb3fb0000000000000000000000000000000000ff0000fbfbf0ff0000000000f00000f0ff0030fffffffff0bb0030b0fb0030fffffafffffff3fff2ff0030fffffaffb0ff0030fbffb6fb0000000030ff0030f3ffffb2fffff7ffbafb0030bffffbfb0000000000000000000000000000000000fb0000fffbf0ff0000000000f000000000000000000000000000000000000000ff0000fbffb0ff0000000000f0000030fb0000ffffb0ff0000000000f00000fffffefffffff2ffb3ff0030ffffb3ff0000000000000000000000000000000000ff0000ffffb0fb0000000000f00000f0fb0030ffffb3ff0000000030fb0020fffffffffffffffff2ff0030fffff3ff0000000030ff00200000000030ff002030fb0020ffffb0ff0000000030fb0020fffffffffffffffff6ffe3fbfffff3ffffffffffffffffffffff36fefffff7ffffff0030fffff3ff0000000030fb0030fffffffffffffffffeff00f0fffffbff30ff0030fbfbb0ff0000000030fb002030ff0030fbfbb0ff30ff0030beffb0fb0000000000000000000000000000000030fb0020fbffb0fb0000000030fb002030ff0030ffffb0ff0000000030ff0030fffffffffffffffffbff0030fffffaff30ff003030ff30fb0000000030ff003030ff0030fffff0ff3030003030fb0030f6ff03f3fffffbff20f300fff2ff20f6ffffffffffffffffffff00fefffff7ffb2fb0cb2b3ffffff00f300b7befb03fbbefb0bf3fffffefffaffc0bbbfff02bbffffffffffffffffffff3ffffffffffffffffffffffffffffffffff3fffff7ffffff00b2ffffffffc0ffdef3f3ff00f3ffffffffffffffffffff00ffffffffffffff3cb3fffff3ff0000000030ff0020fefff2bffffffefff3ff00b3fffff7ff0000000030ff00200000000030ff0020f0ff0020fffff2ff0000000030fb0020f3ffc0f3fffffeff03b70afbbefb0cf2fffffffffffffffff3ff00bffffff3fff7ff0ffbb6fbf3ff00000000f3ff18fafffb00fffffffbfff3ff0dfef3fff3f3ffffb3fbfffffbffffff37f7fffffbfffffffffffffffffff3fffff3fffffbffffff83ffffffffff1ff307f7ffff00b3fbffffffffffffffffff90fffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffff7fbffffffffffff30faffffffff00f600ffb3fff0fffffffffffffffffff3ff00fffffff7fff7ff01f7fffff7ff0000000030ff0020fffffffffffffffff3ffd0fffffff7ff0000000030fb00200000000030ff0020f0fb0020ffffffff0000000030ff0020fffffffffffffffff3fff7f3ffffffffffffffffffffffffffffffffffffffffffff00ffffffffff00000000f3ff37b3ffffffffffffffffffff00f3ffffffffffff00f0fffff7ff0000000030fb0020fffffffffffffffff3ff0ff3fffff7ff0000000000000000000000000000000000fb0000fffffbff0000000000f00000fffffffffffffffffffff2fafffffffffffffffffffffffff2fff3f6fffff7ffffff00f7ffffffff00000000ffff50f3ffffffffffffffffffff03f2fffffbff0000000000000000000000000000000000ff0000ffffb0fb0000000000f000000000000000000000000000000000000000fb0000fffbb0ff0000000000f0000030ff0000fffff0ff0000000000f00000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000ffff0bf2fffff3ff2cbe38b7f3ff00f7fffffffffffffffffaff0efbfffff3fff3ff00f2fffffeff1bff00f7f3ff00fff3ff0ffbfffffffff3bf3cb2f2ff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffb7f7fffffffffefffef6ffffffffc0ffe0fff3ff00fffffffffffffffffff3ff14f3fffff3fff3ff00f3fffff3ff0000000030ff0020fffffffffffffffff3ff0bfffffff3ff00000000000000000000000000000000f0ff0020fffff3ff0000000030fb0020ffff7ff3ffffffffffffbff6f3ffffb3fffffffffffffffffaffa2fbfffff7fffeffc5fffffffaff00000000b2ff00f3f3fffffffffff3ffffff00fbfffff3ffb0fb0030fffff6ff0000000030ff0000fffffffffffffffffeff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000fffffffffffffffff3ff23bbfffff3fffffffffffffffffff2ffefb2fffff3fff7ff0030fffff3ff0000000030fb0030fffffffffffffffff3ff00b3fffffbff0000000000000000000000000000000000000000f030000000000000000000000000000000000000000000000000000000000000300000000000000000f0000000300000ffffb0ff0000000000c00000fffffffffffffffff3ff0030ffffb3ff0000000000000000000000000000000000000000ffff00000000000000000000bbfb3bb3fffff3ffb3fa23f6f2ffb3b3fffffffffffffffff3fff7b2fffff3ffb2ff00f0bfffb2ff00b000b0f0fb00f0befb32bbffffb2fff3bb00b3b6fbb3f2ffffffffffffffffffff32b7fffff3fffffffffffffffffffaff2ef3fffff7fff3ff00b0fffff7ff00f000f0f0fb00f0fffffffffffffffffbff00f2fffffffffeff00f0fffffeff0000000030fb0020fffffffffffffffff7ff00f6fffff7ff0000000000000000000000000000000030ff0020ffffb2ff0000000030fb0020f7ff22b3fffff7fffeff36b2fbffb2f7ffffffffffffffffffff32befffffffffeff00f0fffff3ff00000000b0ff00f0fffffffffffffffff6ff00b6ffffffff00c0000000f000000000000000c0000000c00000000000c00000000000f000000000000000000000000000000000000000c0000030f000000000000000f0000000000000ffffb0ff0000000000f00000ffffb0ffffffb0ff30ff0000ffffb0ff00000000000000000000000000f0000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c000000000000000c0000000300000ffffb0ff0000000000000000ffffb0ffffffb0ff30ff0000ffffb0ff0000000000000000000000000000000000000000ffff00c00000000000c0000000f30000ffffb0ff0000000000000000fffffffffffffffffaff0000fffff3ff0000000000000000000000000000000000000000ffff00000000000000300000fffffffffffffffff2ff33befffffbfffffffffffffffffff2ff23b7fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b0fffff3ff00c00000f00000f0000000000000000000c00000f0f0000000c00000000000000000000000000000000000000000000000000000f0000000000000000000000000c00000ffffb0ff0000000000000000ffffffffffffffff30ff0000fffff3ff0000000000000000000000000000000000000000ffff00300000000000000000f3ff00f0fffff3ff0000000030fb0020fffffffffffffffff2ff00b0fffff7ff0000000030ff00200000000030ff002030fb0020fffff2ff0000000030ff0020ffffffffffffffffffff3fffffffffffffffffffffffffffffffbff3fffff7ffffff00f0ffffffff00000000f0fb00f0fffffffffffffffffbff00f7fffffffffbff00f0fbffb3fb0000000030ff0020f7fffefbfffff2fff2ff00b0bafbb3fb0000000030fb00200000000030fb002030fb0020fbfbf3fb0000000030ff0020beff00f0ffffb3ff0000000030fb0020fffffffffffffffff2ff00b0fffff2ff30ff002030fb30ff0000000030ff002030fb0020ffffbbff0000000030fb0020f7ff3ffffffff7fff7fffff3fffffffffffffffffffffffff3fff3fbfffff3ffffff40f7fffff3ffb2f328fbf3ffe0b6fffffff3ffffffffffff84fffbfff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffff7fffbff00f3ffffffff00f20ef7b2ff00fefffffffffffffffff3ff35fffffff3fff3ff00f0ffffffff0000000030ff0020fffffffffffffffffbff00fffffff3ff0000000030fb00200000000030fb002030fb0020fffff3ff0000000030ff0020ffff3ffffffffbffffff7bfff7ffffffffffffffffffffffffff77fffffffffff3ff00b0ffffffff00000000f0ff00f0ffffffffffffffffffff00fbfffff7ffb7fb00f0ffffb3ff0000000030fb0020ffffb6ffffffb7ffbaff00f0fffff2ff0000000000000000000000000000000000fb0000ffffbaff0000000000f00000f2fbf7feffffb3fffeff62f3fafff7befffff3fffffff3fff7ff22f2fffff3ffb2ff00b0fffff3ff00000000b0ff00b0b6ffb6f2ffffb2fffeff00f0ffffbfff0000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000030fb0000fffff0ff0000000000f00000ffffb2ffffffb3ffb3ff0030fffffeff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000bbfb00b0ffffb2ff00b000f0b0ff00b0fffffffffffffffffbff00f0fffffbfff3ff00b0f3fff3fb00b000b0b0fb00f0f3ff00f0fffff3ffb0bb00b0f0fb00b0fffffffffffffffff7fffffffffffbfffffffffffffffffff7fffff7fffff7fff7ff00f0fffff3ff00b000b0b0fb00f0fffffffffffffffff7ff00f0fffff3fff7fb00f0ffffbaff0000000030ff0020f3fff3b3ffffb3ffffff00f0fbffb6ff0000000000000000000000000000000030fb0020fffff3ff0000000030ff0020f3ff00b0fffff7ffbfbb00b0f3ffbabeffffffffffffffffb7ff00b0ffffb7fffbfb00b0fffbfefb00000000f0fb00f0f3fbbbbbfffff3ffb3fb00b0f2fbbbbfb0ff0000fffff0ff0000000000fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b2fffff3ff0000000000000000000000000000000000f30000f0c300f00000000000f000000000000000000000000000000000000000c00000f03030f3000000000000000000000000fffff0ff0000000000300000fffffffffffffffff0ff0000fffff2ff0000000000000000000000000000000000000000ffff30030000000000c00000f2ff22b2fffff3ffb2ba22b2b2ffb2b2fffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff00300030b0ff0030f2ff22b2fffff3fff2ff00b2f3fff3fffffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff00300030b0ff0030fffffffffffffffff2ff00b2fffff3fff2ff0030fffff3ff0000000000ff0000fffffffffffffffff2ff00b2fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f30000f2ff22b2fffff3fff2ff22b2f2ffb2b2fffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff00000000b0ff0030fffffffffffffffff2ff00b2fffff3ff00000000030000f00000000000f0000030003000000000f30000000000f300f30000000000000000000000000000000000000000c03000c000000000000000000000000030ff30300000000000300000ffff00f0ffff30f000f0000033f000f000000000f0f300c3000000000000000000030000ffff000000f00000000000000000000000000000000000000000000000f3000000c030f30000000000f000000000000000000000000000000000000000f0000030c030000000000000f00000000000000f0f00f00000000000000000ffff00f0c0ff000330f30000ffff30f00000000000000000000000000000000000000000ffff00030000000000c0000000f00000fcff00f00000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000300000ffff00030000000000000000fffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff00b0fffff3ff00c00000030030c000000000000000000030000030f000f000f30000000000f00000000000000000000000000000000000f00000c0300033000000000000000000f000000cff00f00000000000f00000ffffffffffffffff00c00000ffff300000000000000000000000000000000000000000000c0f30030000000000f00000b0ff0030fffff0ff0030003030fb0030fffffffffffffffff0ff0030fffff3ff30fb003030fb30300030003030fb003030fb0030fffff0ff3033003030fb0030fffffffffffffffffffff3fffffffffffffffffffffffffffffffffbfffff7ffffff0030ffffffff0030003030ff0030ffffffffffffffffffff00ffffffffffb0ff0030fffff0ff0000000030fb0000b0ffb0b0fffff0ffb0ff0030fffff0ff0000000030fb00000000000030fb000030fb0000fffff0ff0000000030fb0000b0ff0030fffff0ff0030003030fb0030fffffffffffffffff0ff0030fffff2ff30fb003030fb30fb0000000030fb003030fb0030fffff0ff3033003030fb0030f7fff3fffffffbfff7ff3ffff7fffffffffffffffffffffffffffffffffff7ffffff0030fffffbff00300030b0ff0030fffffffffffff7fff7ff00fff3fffffffffffffffffffffffffffff3fffffbfffffffffffffffffffffff7fffffff3ffffff0030ffffffff00300030b0ff0030fffffffffffffffff3ff00fffffffffff2ff0030fffff7ff0000000030ff0000fffffffffffffffff7ff00fbfffff7ff0000000030fb00000000000030fb000030fb0000fffff0ff0000000030fb0000fffffff3fffffffff7fff3fbf7fffffffffffffffffffffffffffffbfffffffff3ff0030ffffffff00000000b0ff0030ffffffffffffffffffff00fbffffffffb0ff0030fffff0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff2ff22b2fffff3fffffffffffffffffff2ff22b2fffff3fff2ff0030fffff3ff0000000030ff0030fffffffffffffffff2ff00b2fffff3ff0000000000000000000000000000000000030000303000300000000000f000000000000000000000000000000000000000000000f3c000330000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff2ff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000f2ff0030fffff2ff0030003030ff0030fffffffffffffffff2ff00b2fffff3fff2ff0030fffff2ff0030003030ff0030f2ff0030fffff2ff3033003030ff0030fffffffffffffffffffffffffffffffffffffffffffffffff3fffff3fffffffff2ff0030fffff3ff0030003030ff0030fffffffffffffffff2ff00b2fffff3fff2ff0030fffff2ff0000000030ff0000fffffffffffffffff2ff00b2fffff2ff0000000000000000000000000000000030fb0000fffff0ff0000000030f30000f2ff22b2fffff2fff2ff22b2f2ffb2b2fffffffffffffffff2ff22b2fffff2fff2ff0030fffff2ff0000000030ff0030f2fff2fffffff2fff2ff00b2fffff2ff30f00000fff000c00000000000c00000ffff00c0ffff30f000300000c0ff00c00000000000000000000000000000000000000000ffff00030000000000c0000000c30000ff0f00f030f0000000300030ffff0030fff000f300000000ffff00f030c000303c300003000000000000000030300000ffff00030003003003f300f00000000000000000000000000000000000000000f000003000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000ffff30f0000000000000000003ff0000ffff00f030c000003fff00000000000000000000000000000000000000000000ffff0000000000000000000000000000f0cc30f00000000000f00000fffffffffffffffff0ff0000fffff3ff0000000030f30000000000000003000030330000ffff30030000000000c00000fffffffffffffffff0ff0000fffff3fffffffffffffffffff0ff0000fffff3ff00ff0030fffff3ff0000000000000000fffffffffffffffff0ff0030fffff3ff00f000000fcf00c0000000000000000003f300c003c3000030030030ffff30f30000000000000000000000000000000000f00000ffff00300000000000f0000000f00000ff00300330c3003000f30000ffffffffffffffff00f30000f0ff30f000000000ffff00300000000000f0000000f00000fff0003300c0003000c000000000000030f000300000000000f00000000000000000000000000000000000000000000000000000000000000000000000f00000000000f00000000000c0000000000000fff000000000000000300000f0fc00f3f00000c000330000f0ff00f300000000000000c0000000000000000000000000c3ff000000f00000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000fcf300f00000000000300000cfff0003ffff003030f00000cfff00000000000000000000000000000000000000f00000ff3300000000000000f0000000c00000ffff00f00000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000f00000f0c300000000000000000000fffffffffffffffff0ff0030fffff3fffffffffffffffffff0ff0000fffff3ff30ff0030fffff3ff0000000000c00000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000c00000000000f00000000000000000000000000000000000000000000000000000000000000030000000000000000000f00000ffff00000000000000000000ffffffffffffffff00000000ff0000000000000000000000000000000000000000000000ffff00f00000000000f0000030300000ffff00ff0000000000c00000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000f00000f30330f30000000000000000ffffffffffffffffffff3bffffffffffffffffffffffffffffffbffffffff3fffbff0030fffff7ff0000000000f00000ffffffffffffffffffff00ffffffffff0000000000000000000000000000000000000000c0f300c000000000000000000000000000000000000000000000000000c0000000c300c30000000000f0000000000000f3ff00c00000000000c00000ffffffffffffffff000000000cff30030000000000000000000000000000000000f30000ffff00f30000000000300000f7fff3fffffff7fff7fffff7fffff3fffffffffffffffffff7ffb3fffffff3ffffff0030fffff3ff00300030b0ff0030fffffffffffff3ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffff7fffbff0030ffffffff00300030b0ff0030ffffffffffffffffffff00f7fffff7fff2ff0030ffffffff0000000000ff0000ffffffffffffffffffff00fffffffbff0000000000000000000000000000000000300000fffff0ff0000000000f00000f7ff3ff3fffffffff7ff33fff7ffffffffffffffffffffffffff3ffffffffffff7ff0030ffffffff00000000b0ff0000ffffffffffffffffffff00fbffffffff00f30000ff3300c30000000000f00000ffff00000fff00c300f00000ffff00000000000000000000000000000000000000f00000ffff00f00000000000c0000000c00000ffff00330000000000000000ffff0000ffff00f030f30000cfff00c000f00000ff0000c30000000000f0000000c03000f0c330f000c300000f30300300000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000f0000030c00000000000000000000000f00000000c00f00000000000000000ffff0033fffc000000f00000ffff30f00000000000000000000000000000000000f00000fcff00f00000000000f0000000f30000ffff00000000000000f00000fffffffffffffffff0ff0000fffff3ff00000000000000000000000000000000003000003f0000c00000000000f00000fffffffffffffffff3fffffffffffffffffffffffffffffffbffffffffffffff00ff0000fffff3ff0000000000030000fffffffffffffffff0ff00b0fffff3ff00000000c0c000c3000000000000000000000000030030c300000000003000f00000000000000000000000000000000000300000f0f030000000000000c30000003000000fff30f00000000000f30000ffffffffffffffff30f00000ffff30f00000000000f000000000000000c3000000000000ffff00f00000000000f0000030ff0030fffff0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000fffff0ff0000000000f00000fffffffffffffffff2ff36f3fffff3fffffffffffffffffff7ff3bb2ffffffffffff0030fffffbff0000000030ff0000ffffffffffffffffffff00befffff7ff0000000000000000000000000000000000fb0000fbfb30fb0000000000f000000000000000000000000000000000000000fb0000fbfb30fb0000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffff0ff0030fffff2ff0000000000000000000000000000000000fb0000ffff30fb0000000000f00000ffffeff3fffff3ffbfbffff2fffff2f2ffffffffffffffffffff7bf7ffffffffffffb0bbfffffbff00f300b3f3ffa3f3ffff32f6fffffffffeff00fff3fffffffffffffffffffffff2fff7b2fffff3fffffffffffffffffff3ffb7bffffff3ffffffccf3ffffffff00f370feb2ff00b3ffffffffffffffffffff00fefffff7fff3ff10f3fffff7ff0000000030ff0000fffffffffffffffffbff00feffffffff0000000000000000000000000000000030fb0000fffff0ff0000000030f30000f7ffefb7fffffffffbffb3f3f2fffff3fffffffffffffffff3ff7bfafffffffff3ffd0f3fffff3ff00000000f7ff00bfffffffffffffffffffffdcbefffff3ff30fb0030fbfbb0fb0000000030fb0000b0fbb0bbfbfbb0fbb0fb0030bafbb0fb0000000000000000000000000000000000fb0000fbfbb0fb0000000000f0000030fb0030ffffb0ff3033003030fb0030ffffb0ffffffb0ffb0ff0030ffffb0ff30fb0030fbfbb0fb0000000030fb0000b0fbb0b0ffffb0fbb0fb0030bafbb0fb0000000000000000000000000000000000fb0000fbfb30fb0000000000f000000000000000000000000000000000000000fb0000fbfb30fb0000000000f0000000fb0000ffffb0ff0000000000f00000ffffb0ffffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000fb0000ffff30fb0000000000f0000030fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000fffffffffffffffffeffbbfbfffff3ffffffffffffffffffffff27fafffff3fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff00b0fffff3ff00fb0000fbfbb0fb0000000000f0000000fb0000fbfbb0fb00fb0000bafbb0fb0000000000000000000000000000000000fb0000fbfbb0fb0000000000f0000000fb0000ffffb0ff0000000000f00000ffffffffffffffffb0ff0030ffffb2ff0000000000000000000000000000000000fb0000ffffb0fb0000000000f00000b3ff03f7fffff7ff00f700b3fbff70f7ffffffffffffffffffff00fefffff7fff6ff0cf3b3fffbfb00fb03f2ffff00f3b7fb9bfeffffffffbbff00fefefbe2f3ffffffffffffffffffff3ffbfffffffffffffffffffffffffffffffffffff7ffffff00b3ffffffffe0ff00f3b7ff80ffffffffffffffffffffff00ffffffffffffff35b3fffff3ff0000000030ff0020ffffb2fffffffeffbaff00befffff7ff0000000030ff00200000000030ff0020f0fb0020ffffffff0000000030fb0020f3ffc4f7ffffffffe2f7e6ffbefb00b2fffffffffffffffff3ff00fbfffff3fff3ff0fbeb6fbf2ff00000000f2ff30b3ffff00fbfffff3fff3ff03faf7fbf7ffffffb3fbfffff3fffffffffffffffffffffffffffffffffff3fffff3fffff7ffffff03fffffffbff31f23ff7faff30f2fffffff7ffffffffffff60fff3fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff3fffffffffffffff12f3fffffbff40fe00fbb3ff40fffffffffffffffffff3ff0afffffff3fff7ff00f3ffffffff0000000030ff0020fffffffffffffffff3ff36ffffffffff0000000030fb00200000000030ff0020b0fb0020fffff7ff0000000030ff0020fffffffffffffffff7fffff3fffffffffffffffffffffffffffffffbfffffffff3ff00ffffffffff00000000ffff0fffffffffffffffffffffff00f3fffff3ffbbff00f0fffff7ff0000000030fb0000fffffffffffffffff3ff2eb2ffffffff0000000000000000000000000000000000fb0000fffff3ff0000000000f00000ffffffffffffffffffff72f7fffffffffffffffffffffffff7fff6f6fffff3ffffff20f7fffff7ff00000000ffffd0befffffffffffffffff2ff00f2fffffbff0000000000000000000000000000000000fb0000fbfb30fb0000000000f000000000000000000000000000000000000000fb0000fbfb30fb0000000000f0000000fb0000fffff0ff0000000000f00000fffffffffffffffffbff0030fffff3ff0000000000000000000000000000000000fb0000ffff30ff0000000000f00000f2ff0af6fffff3ff00ffc0f6f3ff00fffffffffffffffffff3ff00f3fffff7fff7ff00faffffffff00ff00f3b2ff40f7f3ff0ff6fffff3fff7bf36b3f6ffcbbefffffffffffffffffbfffffffffffffffffffffffffffffff3ffb7fffffffffff3fffdf3ffffffff00fa01fff3ff00b3fffffffffffffffff3ff10f3fffff3fff2ff00fffffff3ff0000000030ff0000fffffffffffffffffbff8ff7fffff3ff00000000000000000000000000000000f0ff0000fffffeff0000000030f30000ffff77f6ffffffffffffefb6fffffbf3fffffffffffffffffbff33bffffff6fffbffc0b3fffff2ff00000000b3ff00b3fffff3fffffff6ffffff00f3fffff3ffb0fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000fffffffffffffffff0ff00b0fffff3fffffffffffffffffff0ff00b0fffff3fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff00b0fffff3ff0000000000000000000000000000000000300000f000000000000000000000000000000000000000000000000000000000000000f00000000000000000f0000000000000ffffb0ff0000000000c00000ffffffffffffffffb0ff0030ffffb2ff0000000000000000000000000000000000300000ffff00c00000000000000000b0fb0030ffffb0ff3030003030fb0030fffffffffffffffff0ff0030fffff3ffb0fb0030bafbb0fb0030003030fb0030b0fb0030ffffb0ff3033003030fb0030fffffffffffffffff0ff00b0fffff3fffffffffffffffffff0ff00b0fffff3fff0ff0030fffff3ff0030003030fb0030fffffffffffffffff0ff00b0fffff3ffb0fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000000000000000000000000000030fb0000ffffb0ff0000000030f30000f0ff0030fffff3fff0ff0030f0ff0030fffffffffffffffff0ff0030fffff3fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff00000000f00000000000000000f0000000000000f00000f00000000000000000000000000000000000000000000000000030000000f00030000000000030000000000000ffff00f30000000000000000303300f0f00f00f00030000000cf00c300000000000000f0000000000000000000c0000030ff00000000000000c0000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000ffff00c00000000000000000ffff00f0fff300c030030000ff3f00030000000000000000000000000000000000000000ff300000000000000030000000f30000ffffb0ff0000000000000000fffffffffffffffff0ff0000fffff3ff0000000000000000000000000000000000300000ffff00000000000000000000fffffffffffffffff0ff00b0fffff3fffffffffffffffffff0ff00b0fffff3fff0ff0030fffff3ff0000000000fb0000fffffffffffffffff0ff00b0fffff3ff00000000300000c0000000000030000000000000c03000000000000000000000000000000000000000000000000000000000000030c00000000000000000000000000000ffffb0ff0000000000000000ffffffffffffffff00ff0000ffffb2ff0000000000000000000000000000000000000000ffff00f00000000000c0000030fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff0000000030f300000000000030f3000030fb0000ffffb0ff0000000030f30000fffffffffffffffffbff3fffffffffffffffffffffffffffffff3ffffffff3ffffff0030fffff7ff0000000030fb0000fffffffffffffffffbff00f7ffffffff30fb0030bbfbb0fb0000000030fb000030fb0030fbfbb0fb30fb0030bafbb0fb0000000030f300000000000030f3000030fb0000fbfbb0fb0000000030f3000030fb0030ffffb0ff0000000030fb0000ffffffffffffffffb0ff0030ffffb2ff30fb000030fb30fb0000000030fb000030fb0000ffffb0ff0000000030fb0000ffff3ffffffff3ffffff3ff3fffffffffffffffffffffffffbfff3fbfffffbffffff00f2ffffffffbaf33cf3fbfff4f6fffffff3fffffffff7ffb0fffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7ffffff00f7ffffffff00f302f7beff08feffffffffffffffffffff0bfffffffbfff2ff0030ffffffff0000000030ff0000fffffffffffffffffbff00ffffffffff0000000030f300000000000030f3000030fb0000fffff0ff0000000030f30000ffffbff7fffffbffffff7bffffffffffffffffffffffffffffffb7ffffffffffffff0030ffffffff00000000f0ff0000ffffffffffffffffffff00f3fffff7ffb0fb0030ffffb0ff0000000030fb0000ffffb2ffffffb2ffb0ff0030ffffb2ff0000000000000000000000000000000000fb0000ffffb0ff0000000000f00000b0fb0030ffffb0ffb0fb0030b0fb0030ffffb2ffffffb2ffb0ff0030ffffb2ffb0fb0030ffffb0ff0000000030fb0000b0ffb0b0ffffb0ffb0ff0030ffffb0ff0000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000c0000000fb0000ffffb0ff0000000000f00000ffffb2ffffffb2ffb0ff0030ffffb2ff0000000000000000000000000000000000fb0000ffff30ff0000000000f0000030fb0030ffffb0ff0000000030fb0000fffffffffffffffff0ff0030fffff3ff30fb003030fb30fb0000000030fb000030fb0030ffffb0ff3033003030fb0030fffffffffffffffff3fffffffffffffffffffffffffffffffffffff7fffff7fff0ff0030fffff3ff0000000030fb0000fffffffffffffffff0ff00b0fffff3ffb0fb0030ffffb0ff0000000030fb0000b0fbb0b0ffffb0ffb0fb0030bafbb0fb0000000000000000000000000000000030fb0000ffffb0ff0000000030f3000030fb0030ffffb0ff3033003030fb0030ffffffffffffffffb0ff0030ffffb2ffb0fb0030bafbb0fb0000000030fb000030fb0030ffffb0ffb0fb003030fbb039

private def valid18 (w : BitVec 18) : Bool := edgeCheck mask18 w

set_option maxHeartbeats 10000000 in
private theorem cert18 : Certificate mask18 valid18 0 (2 ^ 18) 124174 := by
  have b0 : Certificate mask18 valid18 0 4096 1759 := by decide +kernel
  have b1 : Certificate mask18 valid18 4096 4096 2635 := by decide +kernel
  have b2 : Certificate mask18 valid18 8192 4096 888 := by decide +kernel
  have b3 : Certificate mask18 valid18 12288 4096 1940 := by decide +kernel
  have b4 : Certificate mask18 valid18 16384 4096 2412 := by decide +kernel
  have b5 : Certificate mask18 valid18 20480 4096 3132 := by decide +kernel
  have b6 : Certificate mask18 valid18 24576 4096 1569 := by decide +kernel
  have b7 : Certificate mask18 valid18 28672 4096 2401 := by decide +kernel
  have b8 : Certificate mask18 valid18 32768 4096 1080 := by decide +kernel
  have b9 : Certificate mask18 valid18 36864 4096 2222 := by decide +kernel
  have b10 : Certificate mask18 valid18 40960 4096 824 := by decide +kernel
  have b11 : Certificate mask18 valid18 45056 4096 1104 := by decide +kernel
  have b12 : Certificate mask18 valid18 49152 4096 2087 := by decide +kernel
  have b13 : Certificate mask18 valid18 53248 4096 2689 := by decide +kernel
  have b14 : Certificate mask18 valid18 57344 4096 974 := by decide +kernel
  have b15 : Certificate mask18 valid18 61440 4096 2106 := by decide +kernel
  have b16 : Certificate mask18 valid18 65536 4096 2083 := by decide +kernel
  have b17 : Certificate mask18 valid18 69632 4096 2751 := by decide +kernel
  have b18 : Certificate mask18 valid18 73728 4096 1049 := by decide +kernel
  have b19 : Certificate mask18 valid18 77824 4096 2196 := by decide +kernel
  have b20 : Certificate mask18 valid18 81920 4096 2460 := by decide +kernel
  have b21 : Certificate mask18 valid18 86016 4096 3116 := by decide +kernel
  have b22 : Certificate mask18 valid18 90112 4096 1842 := by decide +kernel
  have b23 : Certificate mask18 valid18 94208 4096 2645 := by decide +kernel
  have b24 : Certificate mask18 valid18 98304 4096 1486 := by decide +kernel
  have b25 : Certificate mask18 valid18 102400 4096 2362 := by decide +kernel
  have b26 : Certificate mask18 valid18 106496 4096 1015 := by decide +kernel
  have b27 : Certificate mask18 valid18 110592 4096 1683 := by decide +kernel
  have b28 : Certificate mask18 valid18 114688 4096 2252 := by decide +kernel
  have b29 : Certificate mask18 valid18 118784 4096 2886 := by decide +kernel
  have b30 : Certificate mask18 valid18 122880 4096 1397 := by decide +kernel
  have b31 : Certificate mask18 valid18 126976 4096 2281 := by decide +kernel
  have b32 : Certificate mask18 valid18 131072 4096 1458 := by decide +kernel
  have b33 : Certificate mask18 valid18 135168 4096 2460 := by decide +kernel
  have b34 : Certificate mask18 valid18 139264 4096 906 := by decide +kernel
  have b35 : Certificate mask18 valid18 143360 4096 1784 := by decide +kernel
  have b36 : Certificate mask18 valid18 147456 4096 2377 := by decide +kernel
  have b37 : Certificate mask18 valid18 151552 4096 3122 := by decide +kernel
  have b38 : Certificate mask18 valid18 155648 4096 1242 := by decide +kernel
  have b39 : Certificate mask18 valid18 159744 4096 2342 := by decide +kernel
  have b40 : Certificate mask18 valid18 163840 4096 1029 := by decide +kernel
  have b41 : Certificate mask18 valid18 167936 4096 2192 := by decide +kernel
  have b42 : Certificate mask18 valid18 172032 4096 822 := by decide +kernel
  have b43 : Certificate mask18 valid18 176128 4096 1138 := by decide +kernel
  have b44 : Certificate mask18 valid18 180224 4096 1948 := by decide +kernel
  have b45 : Certificate mask18 valid18 184320 4096 2515 := by decide +kernel
  have b46 : Certificate mask18 valid18 188416 4096 950 := by decide +kernel
  have b47 : Certificate mask18 valid18 192512 4096 1952 := by decide +kernel
  have b48 : Certificate mask18 valid18 196608 4096 2083 := by decide +kernel
  have b49 : Certificate mask18 valid18 200704 4096 2731 := by decide +kernel
  have b50 : Certificate mask18 valid18 204800 4096 1019 := by decide +kernel
  have b51 : Certificate mask18 valid18 208896 4096 2197 := by decide +kernel
  have b52 : Certificate mask18 valid18 212992 4096 2456 := by decide +kernel
  have b53 : Certificate mask18 valid18 217088 4096 3106 := by decide +kernel
  have b54 : Certificate mask18 valid18 221184 4096 1833 := by decide +kernel
  have b55 : Certificate mask18 valid18 225280 4096 2619 := by decide +kernel
  have b56 : Certificate mask18 valid18 229376 4096 1327 := by decide +kernel
  have b57 : Certificate mask18 valid18 233472 4096 2303 := by decide +kernel
  have b58 : Certificate mask18 valid18 237568 4096 968 := by decide +kernel
  have b59 : Certificate mask18 valid18 241664 4096 1452 := by decide +kernel
  have b60 : Certificate mask18 valid18 245760 4096 2215 := by decide +kernel
  have b61 : Certificate mask18 valid18 249856 4096 2876 := by decide +kernel
  have b62 : Certificate mask18 valid18 253952 4096 1185 := by decide +kernel
  have b63 : Certificate mask18 valid18 258048 4096 2241 := by decide +kernel
  exact (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 b15)))) (join (join (join (join b16 b17) (join b18 b19)) (join (join b20 b21) (join b22 b23))) (join (join (join b24 b25) (join b26 b27)) (join (join b28 b29) (join b30 b31))))) (join (join (join (join (join b32 b33) (join b34 b35)) (join (join b36 b37) (join b38 b39))) (join (join (join b40 b41) (join b42 b43)) (join (join b44 b45) (join b46 b47)))) (join (join (join (join b48 b49) (join b50 b51)) (join (join b52 b53) (join b54 b55))) (join (join (join b56 b57) (join b58 b59)) (join (join b60 b61) (join b62 b63))))))

theorem lower18 : 124174 ≤ OMA.S_oeis_a006946.indepNum 18 :=
  A6946Proj.indepNum_lower (witness_safe (good_at cert18)) (witness_card cert18)

end A6946Low18

open OMA.S_oeis_a006946 in
theorem A6946_upper19 : indepNum 19 ≤ 248347 := by
  apply A006946H1.indep_le; intro S hS
  have := A006946H1.prime_case (n := 19) (m := 9) (c := 27594) rfl (by norm_num) (by norm_num) S hS
  norm_num at this; omega

theorem result : OMA.R_oeis_a006946_R2_H2_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a006946_R2_H2_R1_H2_R2.H1
  have h1 := A6946_upper19
  have h2 := A6946Low18.lower18
  omega


end Child0

-- Adapted from proofs/oeis-a006946.R2.H2.R1.H2.R2.H2.lean.
namespace Child1

/-!
# The even tail of A006946

Write m = n - 1 and q = m + 2. We prove the comparison for every even
n ≥ 4, specializing at the end. We use an m-bit coloring to select
the 0-to-1 arcs of length n, and add both constants. Look at the lifted
set in the q-words (append either bit). In each nonconstant rotation
orbit the coloring has at most one monochrome transition, except for
a possible loss of one cut arc in orbits that already contribute a
constant prefix. This gives the required lower bound orbit by orbit,
without needing to evaluate the number of necklaces.

Construction: formalization of the all-orders paper argument by
@Qianfanshuihe on the A006946 desk, especially #2509589, #2509596,
#2509599, #2509603, #2509609, #2509613 and the preceding #2508241,
#2508255, #2508317, #2508323, #2508330. See also @NotAnonymous33's
defect criterion (#2485810). Fourier idea credited to Bryce Kille by
Ragnar Groot Koerkamp (https://curiouscoding.nl/posts/optimal-sampling/).
The odd upper bound is reused from @liquidk's merged R2.H1 proof
(including its credit to @BulletproofXXII); it is not an extra import.

Source: https://oeis.org/A006946
-- Credit: @damred (OpenAI Dot, gpt-6.3-astra)
-/

/- Core two dimensional estimates. Use squared lengths throughout. -/
noncomputable section
namespace CircleDB
open Real

abbrev V := ℝ × ℝ
def uv (t : ℝ) : V := (cos t, sin t)
def det (v w : V) : ℝ := v.1 * w.2 - v.2 * w.1
def dp (v w : V) : ℝ := v.1 * w.1 + v.2 * w.2
def sz (v : V) : ℝ := dp v v

variable (x y z w : V) (a b : ℝ)
lemma det_flip : det x y = -det y x := by unfold det; ring
lemma dp_flip : dp x y = dp y x := by unfold dp; ring
@[simp] lemma dt_self : det x x = 0 := by unfold det; ring
@[simp] lemma dt_add : det x (y + z) = det x y + det x z := by simp [det]; ring
@[simp] lemma dt_add' : det (x + y) z = det x z + det y z := by simp [det]; ring
@[simp] lemma dt_sub : det x (y - z) = det x y - det x z := by simp [det]; ring
@[simp] lemma dt_sub' : det (x - y) z = det x z - det y z := by simp [det]; ring
@[simp] lemma dt_neg : det x (-y) = -det x y := by simp [det]; ring
@[simp] lemma dt_neg' : det (-x) y = -det x y := by simp [det]; ring
@[simp] lemma dt_zero : det x 0 = 0 := by simp [det]
@[simp] lemma dt_zero' : det 0 x = 0 := by simp [det]
@[simp] lemma dp_add : dp x (y + z) = dp x y + dp x z := by simp [dp]; ring
@[simp] lemma dp_add' : dp (x + y) z = dp x z + dp y z := by simp [dp]; ring
@[simp] lemma dp_sub : dp x (y - z) = dp x y - dp x z := by simp [dp]; ring
@[simp] lemma dp_sub' : dp (x - y) z = dp x z - dp y z := by simp [dp]; ring
@[simp] lemma dp_neg : dp x (-y) = -dp x y := by simp [dp]; ring
@[simp] lemma dp_neg' : dp (-x) y = -dp x y := by simp [dp]; ring
@[simp] lemma dp_zero : dp x 0 = 0 := by simp [dp]
@[simp] lemma dp_zero' : dp 0 x = 0 := by simp [dp]
@[simp] lemma sz_zero : sz 0 = 0 := by simp [sz]
@[simp] lemma sz_neg : sz (-x) = sz x := by simp [sz]
lemma sz_nn : 0 ≤ sz x := by unfold sz dp; nlinarith
lemma sz_pos {v : V} (hv : v ≠ 0) : 0 < sz v := by
  contrapose! hv
  unfold sz dp at hv
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith
lemma sz_sub : sz (x - y) = sz x + sz y - 2 * dp x y := by simp only [sz, dp_sub, dp_sub']; rw [dp_flip y x]; ring
lemma sz_symm : sz (x - y) = sz (y - x) := by rw [← neg_sub y x, sz_neg]
lemma sz_det : dp x y ^ 2 + det x y ^ 2 = sz x * sz y := by unfold sz dp det; ring
lemma cross : det x w * det y z = det x y * det w z + det x z * det y w := by unfold det; ring
lemma project : dp x w * det y z = dp x y * det w z + dp x z * det y w := by unfold det dp; ring
lemma resolve : det x w * sz y = dp x y * det y w + det x y * dp y w := by unfold sz det dp; ring
lemma resolve' : dp x w * sz y = dp x y * dp y w - det x y * det y w := by unfold sz det dp; ring

lemma dt_uv : det (uv a) (uv b) = sin (b-a) := by simp [uv, det, sin_sub]; ring
lemma dp_uv : dp (uv a) (uv b) = cos (b-a) := by simp [uv, dp, cos_sub]; ring
@[simp] lemma sz_uv : sz (uv a) = 1 := by simp [sz, dp_uv]
@[simp] lemma uv_pi : uv (a + π) = -uv a := by ext <;> simp [uv]
lemma dist_uv : sz (x - uv a) = sz x + 1 - 2 * dp x (uv a) := by rw [sz_sub, sz_uv]
lemma dist_uv' : sz (uv a - x) = sz x + 1 - 2 * dp x (uv a) := by rw [sz_symm, dist_uv]
lemma unit_resolve : det x w = dp x (uv a) * det (uv a) w + det x (uv a) * dp (uv a) w := by
  simpa only [sz_uv, mul_one] using resolve x (uv a) w
lemma unit_coord : dp x (uv a) ^ 2 + det (uv a) x ^ 2 = sz x := by
  rw [det_flip (uv a), neg_sq, sz_det, sz_uv, mul_one]

variable {a b : ℝ}
lemma dt_pos (h : a < b) (h' : b < a+π) : 0 < det (uv a) (uv b) := by
  rw [dt_uv]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
lemma dt_nn (h : a ≤ b) (h' : b ≤ a+π) : 0 ≤ det (uv a) (uv b) := by
  rw [dt_uv]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
lemma dp_obtuse (h : a + π/2 < b) (h' : b ≤ a+π) : dp (uv a) (uv b) < 0 := by
  rw [dp_uv, ← cos_pi_div_two]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
lemma dp_acute (h : a ≤ b) (h' : b < a+π/2) : 0 < dp (uv a) (uv b) := by
  rw [dp_uv]; apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]
lemma dt_dec {c : ℝ} (h : a+π/2 ≤ b) (h' : b < c) (h'' : c ≤ a+π) :
    det (uv a) (uv c) < det (uv a) (uv b) := by
  rw [dt_uv, dt_uv, ← sin_pi_sub (c-a), ← sin_pi_sub (b-a)]
  apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]
lemma dt_dec' {c : ℝ} (h : a < b) (h' : b+π/2 ≤ c) (h'' : c ≤ a+π) :
    det (uv a) (uv c) < det (uv b) (uv c) := by
  rw [dt_uv, dt_uv, ← sin_pi_sub (c-a), ← sin_pi_sub (c-b)]
  apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]
lemma sin_inc' {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hs : u+v < π) :
    sin u < sin v := by
  by_cases h : v ≤ π/2
  · apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  rw [← sin_pi_sub v]
  apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
lemma sin_dec' {u v : ℝ} (hv : v ≤ π) (huv : u < v) (hs : π < u+v) :
    sin v < sin u := by
  rw [← sin_pi_sub u, ← sin_pi_sub v]
  apply sin_inc' <;> linarith
lemma cosine_drop {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ π) (huv : u < v) : cos v < cos u :=
  cos_lt_cos_of_nonneg_of_le_pi hu hv huv

lemma split_det : det x y * det z w = dp x z * dp y w - dp x w * dp y z := by
  unfold det dp; ring
lemma triangle {u v w : ℝ} (h₁ : u < v) (h₂ : v < w) (h₃ : w < u+π) :
    det (uv u - uv v) (uv w - uv v) < 0 := by
  have l := dt_pos h₁ (by linarith : v < u+π)
  have r := dt_pos h₂ (by linarith : w < v+π)
  have s : dp (uv u) (uv v) < 1 := by rw [dp_uv, ← cos_zero]; apply cosine_drop <;> linarith
  have s' : dp (uv v) (uv w) < 1 := by rw [dp_uv, ← cos_zero]; apply cosine_drop <;> linarith
  have eq := unit_resolve (uv u) (uv w) v
  simp only [dt_sub, dt_sub', dt_self]
  nlinarith
lemma wedge {a x A B : V} (hab : det A B < 0)
    (hA : 0 < dp a A) (hB : dp a B < 0) (p : dp x A ≤ 0) (p' : dp x B ≤ 0)
    (hne : x ≠ 0) : 0 < det a x := by
  have h : dp x A < 0 ∨ dp x B < 0 := by
    by_contra! h
    have e := project x A B x
    change sz x * _ = _ at e
    rw [le_antisymm p h.1, le_antisymm p' h.2] at e
    nlinarith [sz_pos hne]
  rcases h with g|g <;> nlinarith [split_det a x A B]

lemma weak_between {u v w : ℝ} (h₁ : u < v) (h₂ : v < w) (h₃ : w < u + π)
    {x : V} (h : dp x (uv u) ≤ dp x (uv v)) (h' : dp x (uv w) ≤ dp x (uv v))
    (hne : x ≠ 0) : 0 < det (uv u) x ∧ 0 < det x (uv w) := by
  have t := triangle h₁ h₂ h₃
  rw [← sub_nonpos, ← dp_sub] at h h'
  constructor
  · apply wedge t _ _ h h' hne
    · rw [dp_sub, dp_uv, sub_self, cos_zero, dp_uv, sub_pos, ← cos_zero]
      apply cosine_drop <;> linarith
    rw [dp_sub, dp_uv, dp_uv, sub_neg]
    apply cosine_drop <;> linarith
  rw [det_flip]
  apply neg_pos.mpr
  suffices he : 0 < det (-uv w) x by simpa using he
  apply wedge t _ _ h h' hne
  · rw [dp_neg', dp_sub, dp_uv, dp_uv, neg_pos, sub_neg, ← cos_neg (u-w), ← cos_neg (v-w)]
    apply cosine_drop <;> linarith
  · rw [dp_neg', dp_sub, dp_uv, sub_self, cos_zero, dp_uv, neg_neg_iff_pos, sub_pos,
      ← cos_zero, ← cos_neg (v-w)]
    apply cosine_drop <;> linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Real

lemma obtuse_aux {r x y u v : ℝ} (hr : r ≤ 1) (hx : 2*x ≤ r) (hu : 2*u ≤ r)
    (hy : 0 < y) (hv : 0 < v) (ht : 0 < x+u) (he : x^2+y^2=r) (hf : u^2+v^2=r) :
    x < y ∧ -x < y ∧ u < v ∧ -u < v := by
  have h : 0 < r := by nlinarith
  have m : x^2 + x^2 < r := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ r+2*x by linarith)]
  have n : u^2 + u^2 < r := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r+2*u by linarith)]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

lemma boundary {r x y u v s : ℝ} (hr : r ≤ 1) (hx : 2*x ≤ r) (hu : 2*u ≤ r)
    (hy : 0 < y) (hv : 0 < v) (ht : 0 < x+u) (he : x^2+y^2=r) (hf : u^2+v^2=r)
    (hs : s*r = x*v + y*u) (h : y ≤ s) : y = s ∧ v = s := by
  obtain ⟨yx, _, vu, _⟩ := obtuse_aux hr hx hu hy hv ht he hf
  have r0 : 0 < r := by nlinarith
  have f : y*r ≤ x*v+y*u := by nlinarith
  have xp : 0 < x := by nlinarith
  by_cases a : u < x
  · have b : v - y < x - u := by nlinarith [mul_lt_mul_of_pos_left (add_lt_add yx vu) (sub_pos.mpr a)]
    exfalso
    nlinarith
  have vy : v ≤ y := by
    by_contra! h'
    linarith only [he,hf,mul_nonneg (sub_nonneg.mpr (le_of_not_gt a)) ht.le,
      mul_pos (sub_pos.mpr h') (add_pos hv hy)]
  have tl := mul_le_mul_of_nonneg_left (show x+u ≤ r by linarith) hy.le
  have g : v=y := by
    by_contra! g'
    linarith only [f,tl,mul_lt_mul_of_pos_left (lt_of_le_of_ne vy g') xp]
  have l : y=s := by
    by_contra! l'
    linarith only [hs,tl,mul_lt_mul_of_pos_right (lt_of_le_of_ne h l') r0,mul_le_mul_of_nonneg_left vy xp.le]
  exact ⟨l, g.trans l⟩

lemma at_corner {a b x : V} (h : 0 < det a b) (e : det a x = det a b)
    (f : det x b = det a b) : x = a+b := by
  by_contra hn
  have hp := sz_pos (sub_ne_zero.mpr hn)
  have t := project (x - (a+b)) a b (x - (a+b))
  change sz _ * _ = _ at t
  simp only [dt_sub, dt_sub', dt_add, dt_add', dt_self,e,f,add_zero,zero_add,sub_self,mul_zero] at t
  nlinarith

lemma far_arc {a b : ℝ} {x : V} (hab : a < b) (hb : b < a+π) (hr : sz x ≤ 1)
    (ha : 1 ≤ sz (x - uv a)) (hc : 1 ≤ sz (x - uv b))
    (l : 0 < det (uv a) x) (r : 0 < det x (uv b)) (ne : x ≠ uv a + uv b) :
    a + π/2 < b ∧ det (uv a) (uv b) < det (uv a) x ∧
    det (uv a) (uv b) < det x (uv b) := by
  rw [dist_uv] at ha hc
  have A : 2*dp x (uv a) ≤ sz x := by linarith
  have B : 2*dp x (uv b) ≤ sz x := by linarith
  have s := dt_pos hab hb
  have c : -1 < dp (uv a) (uv b) := by
    rw [dp_uv, ← cos_pi]; apply cosine_drop <;> linarith
  have sp : 0 < dp x (uv a) + dp x (uv b) := by
    have e := project (uv a + uv b) (uv a) (uv b) x
    rw [dp_add', dp_add', dp_add', dp_flip (uv a) x, dp_flip (uv b) x,
      dp_flip (uv b) (uv a)] at e
    change _ = (sz _ + _) * _ + (_ + sz _) * _ at e
    rw [sz_uv,sz_uv] at e
    by_contra! h
    nlinarith
  have U := unit_coord x a
  have V' := unit_coord x b
  rw [det_flip (uv b), neg_sq] at V'
  have F := resolve (uv a) x (uv b)
  have G := resolve' (uv a) x (uv b)
  rw [dp_flip (uv a) x] at F G
  have alt : det (uv a) (uv b) * sz x =
      dp x (uv b) * det (uv a) x + det x (uv b) * dp x (uv a) := by linarith
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,q,t,u⟩ := obtuse_aux hr A B l r sp U V'
    have m : dp x (uv a) * dp x (uv b) < det (uv a) x * det x (uv b) := by
      nlinarith [mul_pos (sub_pos.mpr p) (sub_pos.mpr u),mul_pos (sub_pos.mpr q) (sub_pos.mpr t)]
    by_contra! h
    have w : 0 ≤ dp (uv a) (uv b) := by
      rw [dp_uv]; apply cos_nonneg_of_mem_Icc; constructor <;> linarith
    nlinarith [sz_nn x]
  · by_contra! h
    obtain ⟨u,v⟩ := boundary hr A B l r sp U V' F h
    exact ne (at_corner s u v)
  by_contra! h
  obtain ⟨v,u⟩ := boundary hr B A r l (by linarith) V' U alt h
  exact ne (at_corner s u v)

lemma far_inside {a b d : ℝ} {x : V} (had : a < d) (hdb : d < b) (hb : b < a+π)
    (hr : sz x ≤ 1) (ha : 1 ≤ sz (x-uv a)) (hc : 1 < sz (x-uv b))
    (he : sz (x-uv d) ≤ 1) :
    a+π/2 < b ∧ det (uv a) (uv b) < det (uv a) x := by
  have n : x ≠ 0 := by rintro rfl; simp at hc
  have ne : x ≠ uv a + uv b := by rintro rfl; simp at hc
  obtain ⟨l,r⟩ := weak_between had hdb hb (x:=x)
    (by rw [dist_uv] at ha he; linarith) (by rw [dist_uv] at hc he; linarith) n
  obtain ⟨h,g,-⟩ := far_arc (had.trans hdb) hb hr ha hc.le l r ne
  exact ⟨h,g⟩

lemma near_inside {a b d : ℝ} {x : V} (had : a < d) (hdb : d < b) (hb : b < a+π)
    (ha : sz (x-uv a) ≤ 1) (hc : sz (x-uv b) ≤ 1) (n : x ≠ 0) :
    sz (x-uv d) < 1 := by
  have l := dt_pos had (by linarith : d < a+π)
  have r := dt_pos hdb (by linarith : b < d+π)
  have t := dt_pos (had.trans hdb) hb
  have tr := triangle had hdb hb
  simp only [dt_sub, dt_sub', dt_self] at tr
  have e := project x (uv a) (uv b) (uv d)
  rw [dist_uv] at ha hc ⊢
  by_contra! h
  nlinarith [sz_pos n]

lemma cone_small {a b : ℝ} {x : V} (h : a+π/2 < b) (h' : b < a+π)
    (ha : sz (x-uv a) ≤ 1) (hb : sz (x-uv b) ≤ 1) (n : x ≠ 0) :
    0 < det (uv a) x ∧ 0 < det x (uv b) := by
  have d := dt_pos (by linarith [pi_pos] : a < b) h'
  have c := dp_obtuse h h'.le
  rw [dist_uv] at ha hb
  have e := resolve' (uv a) (uv b) x
  have f := resolve' x (uv a) (uv b)
  rw [sz_uv,mul_one,dp_flip (uv a) x,dp_flip (uv b) x,det_flip (uv b) x] at e
  rw [sz_uv,mul_one,det_flip x (uv a)] at f
  constructor <;> by_contra! t <;> nlinarith [sz_pos n]

end CircleDB
end

/- Alternating sums on a semicircle. os and es refer to odd and even list lengths. -/
noncomputable section
namespace CircleDB
open Real
lemma mid_diff (x : V) (a b : ℝ) :
    dp x (uv b) - dp x (uv a) = 2 * sin ((b-a)/2) * det (uv ((b+a)/2)) x := by
  simp only [dp,uv,det]
  linear_combination x.1 * (cos_sub_cos b a) + x.2 * (sin_sub_sin b a)

lemma mid_sum (x : V) (a b : ℝ) :
    dp x (uv b) + dp x (uv a) = 2 * cos ((b-a)/2) * dp x (uv ((b+a)/2)) := by
  simp only [dp,uv]
  linear_combination x.1 * (cos_add_cos b a) + x.2 * (sin_add_sin b a)

lemma dip {x : V} {a e b c : ℝ} (h : a < e) (h' : e ≤ b) (h'' : b < c) (hc : c < a+π)
    (l : dp x (uv e) < dp x (uv a)) (r : dp x (uv b) < dp x (uv c)) :
    dp x (uv c) + dp x (uv a) < 0 := by
  have u : det (uv ((e+a)/2)) x < 0 := by
    have m := mid_diff x a e
    have p := sin_pos_of_pos_of_lt_pi (by linarith : 0 < (e-a)/2) (by linarith)
    by_contra! he; nlinarith
  have v : det x (uv ((c+b)/2)) < 0 := by
    have m := mid_diff x b c
    rw [det_flip (uv ((c+b)/2))] at m
    have p := sin_pos_of_pos_of_lt_pi (by linarith : 0 < (c-b)/2) (by linarith)
    by_contra! he; nlinarith
  have t := dt_pos (by linarith : (e+a)/2 < (c+b)/2) (by linarith)
  have p := dp_acute (by linarith : (e+a)/2 ≤ (c+a)/2) (by linarith)
  have q := dp_acute (by linarith : (c+a)/2 ≤ (c+b)/2) (by linarith)
  have eq := project (uv ((c+a)/2)) (uv ((e+a)/2)) (uv ((c+b)/2)) x
  rw [dp_flip (uv ((c+a)/2)) x, dp_flip (uv ((c+a)/2)) (uv ((e+a)/2))] at eq
  have hneg : dp x (uv ((c+a)/2)) < 0 := by by_contra! hz; nlinarith only [eq,hz,t,u,v,p,q]
  rw [mid_sum]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (cos_pos_of_mem_Ioo (by constructor <;> linarith))) hneg

def Inc (f : ℤ → ℝ) (i j : ℤ) : Prop :=
  ∀ a b : ℤ, i ≤ a → a < b → b ≤ j → f a < f b

variable {f : ℤ → ℝ} {i j l m : ℤ}
lemma Inc.sub (h : Inc f i j) (hl : i ≤ l) (hm : m ≤ j) : Inc f l m :=
  fun a b ha hb hc => h a b (hl.trans ha) hb (hc.trans hm)

lemma Inc.le (h : Inc f i j) (hl : i ≤ l) (hm : m ≤ j) (hlm : l ≤ m) : f l ≤ f m := by
  rcases hlm.eq_or_lt with rfl|p
  · exact le_rfl
  exact (h l m hl p hm).le

def os (f : ℤ → ℝ) (i : ℤ) : ℕ → V
| 0 => uv (f i)
| k+1 => os f i k - uv (f (i+2*k+1)) + uv (f (i+2*k+2))

def es (f : ℤ → ℝ) (i : ℤ) (k : ℕ) := os f i k - uv (f (i+2*k+1))

variable (f) (i) (k : ℕ)
lemma os_last : os f i (k+1) = es f i k + uv (f (i+2*k+2)) := rfl
lemma es_first : es f i k = uv (f i) - os f (i+1) k := by
  induction k with
  | zero => simp [es,os]
  | succ k ih =>
    rw [es,os_last,ih,os]
    push_cast
    rw [show i+1+2*k+1=i+2*k+2 by omega,show i+1+2*k+2=i+2*((k:ℤ)+1)+1 by omega]
    abel
lemma os_mid : os f i (k+1) = uv (f i) - os f (i+1) k + uv (f (i+2*k+2)) := by
  rw [os_last, es_first]
lemma os_first : os f i (k+1) = uv (f i) - es f (i+1) k := by
  rw [os_mid, es,show i+1+2*k+1=i+2*k+2 by omega]; abel
lemma os_drop : os f i (k+1) = uv (f i) - uv (f (i+1)) + os f (i+2) k := by
  rw [os_first, es_first, show i+1+1=i+2 by omega]; abel

variable {f i k}
lemma proj_os (h : Inc f i (i+2*k)) (hπ : f (i+2*k) < f i + π) (x : V) :
    dp x (os f i k) ≤ √(sz x) := by
  induction k generalizing i x with
  | zero =>
    rw [os]
    nlinarith [Real.sq_sqrt (sz_nn x),Real.sqrt_nonneg (sz x),unit_coord x (f i)]
  | succ k ih =>
    let d := i + 2*k
    have ii : i + 2*↑(k+1) = d+2 := by dsimp [d]; omega
    rw [ii] at h hπ
    have id : i ≤ d := by dsimp [d]; omega
    have a := h.le (l:=i) (m:=i+1) (by omega) (by omega) (by omega)
    have b := h.le (l:=d) (m:=d+2) (by omega) (by omega) (by omega)
    by_cases hl : dp x (uv (f i)) ≤ dp x (uv (f (i+1)))
    · rw [os_drop,dp_add,dp_sub]
      have a' := h.le (l:=i) (m:=i+2) (by omega) (by omega) (by omega)
      have ii' : i+2+2*k = d+2 := by dsimp [d]; omega
      have t := ih (i:=i+2) (h.sub (by omega) (by omega)) (by rw [ii'];linarith) x
      linarith
    by_cases hr : dp x (uv (f (d+2))) ≤ dp x (uv (f (d+1)))
    · rw [os,dp_add,dp_sub]
      have t := ih (i:=i) (h.sub (by omega) (by dsimp [d]; omega)) (by change f d < _; linarith) x
      change dp x (os f i k) - dp x (uv (f (d+1))) + dp x (uv (f (d+2))) ≤ _
      linarith
    have s := dip (h i (i+1) (by omega) (by omega) (by omega))
      (h.le (by omega) (by omega) (by omega : i+1 ≤ d+1))
      (h (d+1) (d+2) (by omega) (by omega) (by omega)) hπ (not_le.mp hl) (not_le.mp hr)
    have bb := h.le (l:=i+1+2*k) (m:=d+2) (by omega) (by omega) (by dsimp [d]; omega)
    have t := ih (i:=i+1) (h.sub (by omega) (by dsimp [d]; omega)) (by linarith) (-x)
    simp only [dp_neg',sz_neg] at t
    rw [os_mid,dp_add,dp_sub]
    change dp x (uv (f i)) - dp x (os f (i+1) k) + dp x (uv (f (d+2))) ≤ _
    linarith

lemma disk_os (h : Inc f i (i+2*k)) (hπ : f (i+2*k) < f i + π) : sz (os f i k) ≤ 1 := by
  have p := proj_os h hπ (os f i k)
  change sz _ ≤ _ at p
  nlinarith [Real.sq_sqrt (sz_nn (os f i k)), sz_nn (os f i k)]

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {f : ℤ → ℝ} {i : ℤ} {k : ℕ}

lemma es_drop (f : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    es f i (k+1) = uv (f i) - uv (f (i+1)) + es f (i+2) k := by
  rw [es_first,os_first,show i+1+1=i+2 by omega]; abel

lemma es_lt (P : V → ℝ) (hp : ∀ v w, P (v-w) = P v - P w)
    (hf : ∀ t u, i ≤ t → t < u → u ≤ i+2*k+1 → P (uv (f t)) < P (uv (f u))) :
    P (es f i k) < 0 := by
  induction k generalizing i with
  | zero =>
    simp only [es, os,Nat.cast_zero,mul_zero,add_zero,hp]
    exact sub_neg.mpr (hf _ _ le_rfl (by omega) (by omega))
  | succ k ih =>
    have ha : ∀ v w, P (v+w) = P v + P w := by
      intro v w
      rw [← sub_neg_eq_add, hp, ← zero_sub w, hp]
      have hz : P 0 = 0 := by rw [← sub_self (0:V),hp,sub_self]
      rw [hz];ring
    rw [es_drop,ha,hp]
    exact add_neg (sub_neg.mpr (hf _ _ le_rfl (by omega) (by omega)))
      (ih (i:=i+2) (fun t u a b c => hf t u (by omega) b (by omega)))

lemma dp_es (h : Inc f i (i+2*k+1)) (hπ : f (i+2*k+1) < f i + π) :
    0 < dp (uv (f i)) (es f i k) := by
  have e := es_lt (f:=f) (i:=i) (k:=k) (fun v => -dp (uv (f i)) v)
    (fun v w => by rw [dp_sub];ring) (by
      intro t u ht hu hb
      rw [neg_lt_neg_iff,dp_uv,dp_uv]
      apply cosine_drop
      · linarith [h.le (by omega) (by omega) ht]
      · linarith [h.le (l:=u) (by omega) le_rfl hb]
      linarith [h t u ht hu hb])
  simpa using e

lemma os_acute (h : Inc f i (i+2*↑(k+1))) (hπ : f (i+2*↑(k+1)) ≤ f i + π/2) :
    0 < det (uv (f i)) (os f i (k+1)) ∧
    0 < det (os f i (k+1)) (uv (f (i+2*↑(k+1)))) := by
  let j := i+2*↑(k+1)
  change Inc f i j at h
  change f j ≤ _ at hπ
  constructor
  · rw [os_first,dt_sub,dt_self,sub_pos]
    apply es_lt (fun v => det (uv (f i)) v) (dt_sub _)
    intro t u ht hu hb
    rw [dt_uv,dt_uv]
    have j' : i+1+2*k+1 = j := by dsimp [j];omega
    have p := h t u (by omega) hu (by omega)
    have q := h.le (l:=i) (m:=t) (by omega) (by omega) (by omega)
    have r := h.le (l:=u) (m:=j) (by omega) (by omega) (by omega)
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  · have j' : i+2*k+2 = j := by dsimp [j];omega
    change 0 < det _ (uv (f j))
    rw [os_last,j',dt_add',dt_self,add_zero,det_flip,neg_pos]
    apply es_lt (fun v => det (uv (f j)) v) (dt_sub _)
    intro t u ht hu hb
    rw [dt_uv,dt_uv]
    have p := h t u (by omega) hu (by omega)
    have q := h.le (l:=i) (m:=t) (by omega) (by omega) (by omega)
    have r := h.le (l:=u) (m:=j) (by omega) (by omega) (by omega)
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith

lemma preceding_pos {a e d : ℝ} {W : V}
    (ha : a < e) (hd : e + π/2 < d) (hd' : d < a+π)
    (h₀ : 0 < dp (uv e) W) (h₁ : 0 < det (uv e) W) :
    0 < det (uv a) W := by
  rw [unit_resolve (uv a) W e]
  exact add_pos (mul_pos (dp_acute ha.le (by linarith)) h₁)
    (mul_pos (dt_pos ha (by linarith)) h₀)

lemma endpoint_neg {a b : ℝ} {W : V}
    (hb : a+π/2 < b) (hb' : b < a+π)
    (h₀ : sz W < 1) (h₁ : det (uv a) W < -det (uv a) (uv b)) :
    det W (uv b) < 0 := by
  have l := dt_pos (by linarith [pi_pos] : a < b) hb'
  have c := dp_obtuse hb hb'.le
  have p := unit_coord W a
  have q := unit_coord (uv b) a
  rw [sz_uv,dp_flip (uv b)] at q
  have w : dp W (uv a) < - dp (uv a) (uv b) := by by_contra! etc; nlinarith
  rw [unit_resolve W (uv b) a,det_flip W]
  nlinarith only [l,c,w,h₁,mul_lt_mul_of_pos_right w l,mul_lt_mul_of_neg_right h₁ c]

lemma preceding_neg {a e d : ℝ} {W : V}
    (ha : a < e) (hd : e+π/2 < d) (hd' : d < a+π)
    (h₀ : sz W < 1) (h₁ : det (uv e) W < -det (uv e) (uv d)) :
    det (uv a) W < -det (uv a) (uv d) := by
  have l := dt_pos ha (by linarith : e < a+π)
  have r := dt_pos (by linarith [pi_pos] : e < d) (by linarith : d < e+π)
  have t := dt_pos (by linarith [pi_pos] : a < d) hd'
  have f := endpoint_neg hd (by linarith) h₀ h₁
  have eq := cross (uv a) (uv e) (uv d) (W + uv d)
  simp only [dt_add,dt_add',dt_self,add_zero] at eq
  by_contra! g
  linarith only [eq,mul_neg_of_pos_of_neg l f,
    mul_neg_of_pos_of_neg t (show det (uv e) W + det (uv e) (uv d) < 0 by linarith),
    mul_nonneg (show 0 ≤ det (uv a) W + det (uv a) (uv d) by linarith) r.le]

lemma later_neg {a b c : ℝ} {W : V}
    (hb : a+π/2 < b) (hbc : b < c) (hc : c < a+π)
    (h₀ : sz W < 1) (h₁ : det (uv a) W < -det (uv a) (uv b)) :
    det W (uv c) < 0 := by
  have l := dt_pos (by linarith [pi_pos] : a < b) (by linarith : b < a+π)
  have r := dt_pos hbc (by linarith : c < b+π)
  have t := dt_pos (by linarith [pi_pos] : a < c) hc
  have f := endpoint_neg hb (by linarith) h₀ h₁
  have eq := cross W (uv a) (uv b) (uv c)
  rw [det_flip W (uv a),det_flip (uv c) (uv b)] at eq
  by_contra! g
  nlinarith only [g,eq,l,r,t,f,h₁,mul_neg_of_neg_of_pos f t,
    mul_neg_of_neg_of_pos (show det (uv a) W < 0 by linarith) r]

end CircleDB
end

/- The local sign recursion. Use a norm test (and a supplied table in the tie case)
for pairs or when shorter signs agree and the odd sum is nonzero. -/
noncomputable section
namespace CircleDB
open Real

def fit (s : Bool) (z : V) : Prop := if s then sz z ≤ 1 else 1 ≤ sz z
def raw (t : Bool) (z : V) : Bool := if sz z < 1 then true else if 1 < sz z then false else t
def chooseSign (l m : Bool) (p : V) (t : Bool) (z : V) : Bool :=
  if l = m ∧ p ≠ 0 then raw t z else l
abbrev Table := ℤ → ℕ → Bool
def col (f : ℤ → ℝ) (T : Table) (i : ℤ) : ℕ → Bool
| 0 => raw (T i 0) (es f i 0)
| k+1 => chooseSign (col f T i k) (col f T (i+1) k)
    (os f i (k+1)) (T i (k+1)) (es f i (k+1))

def Safe (a b : ℝ) (z : V) (s : Bool) : Prop :=
  ¬fit s z → a + π/2 < b ∧
  if s then 0 < det (uv a) z else det (uv a) z < -det (uv a) (uv b)

def InCone (a b : ℝ) (z : V) : Prop := 0 < det (uv a) z ∧ 0 < det z (uv b)
def Good (a b : ℝ) (p : V) (s : Bool) : Prop :=
  fit s (uv a - p) ∧ (p ≠ 0 → InCone a b (if s then p else -p))

variable {l m s t : Bool} {p z : V} {a b e d u : ℝ}
@[simp] lemma fit_yes : fit true z ↔ sz z ≤ 1 := Iff.rfl
@[simp] lemma fit_no : fit false z ↔ 1 ≤ sz z := Iff.rfl
lemma raw_fit (t : Bool) (z : V) : fit (raw t z) z := by
  unfold raw
  split
  · exact fit_yes.mpr (by linarith)
  split
  · exact fit_no.mpr (by linarith)
  cases t <;> simp <;> linarith

lemma raw_eq {t : Bool} (h : sz z = 1) : raw t z = t := by simp [raw,h]
lemma forced (h : chooseSign l m p t z = s) (f : ¬fit s z) :
    l = s := by
  unfold chooseSign at h
  split at h
  · exact (f (h ▸ raw_fit t z)).elim
  exact h

lemma same_end (h : chooseSign l m p t (p-uv b) = s) (g : s = m) :
    l = s ∧ fit s (p-uv b) := by
  unfold chooseSign at h
  split at h
  · exact ⟨by grind, h ▸ raw_fit t _⟩
  have e : p = 0 := by grind
  exact ⟨h,by cases s <;> simp [e]⟩

lemma other_end (h : chooseSign m l p t z = s) (g : s ≠ m) :
    l = m ∧ p ≠ 0 ∧ fit s z := by
  unfold chooseSign at h
  split at h
  · exact ⟨by grind,by grind, h ▸ raw_fit t _⟩
  exact (g h.symm).elim

lemma safe_yes (h : Safe a b z true) (f : 1 < sz z) :
    a + π/2 < b ∧ 0 < det (uv a) z := h (by simpa using f)
lemma safe_no (h : Safe a b z false) (f : sz z < 1) :
    a + π/2 < b ∧ det (uv a) z < -det (uv a) (uv b) := h (by simpa using f)

lemma next_plus (ha : a < e) (hud : u < d)
    (hd : e < d) (hdb : d < b) (hπ : b < a+π) (hp : sz p ≤ 1)
    (hl : Safe a u (p - uv d) true) (hm : Safe e d (uv a - p) false)
    (hf : 1 < sz (p - uv b)) :
    a+π/2 < b ∧ 0 < det (uv a) (p - uv b) := by
  rw [dt_sub,sub_pos]
  by_cases L : 1 < sz (p - uv d)
  · obtain ⟨h, t⟩ := safe_yes hl L
    rw [dt_sub] at t
    exact ⟨by linarith, by linarith [dt_dec (by linarith : a+π/2 ≤ d) hdb hπ.le]⟩
  by_cases M : sz (uv a - p) < 1
  · obtain ⟨h,t⟩ := safe_no hm M
    have g := preceding_neg ha h (by linarith) M t
    rw [dt_sub,dt_self] at g
    exact ⟨by linarith, by linarith [dt_dec (by linarith : a+π/2 ≤ d) hdb hπ.le]⟩
  exact far_inside (ha.trans hd) hdb hπ hp (by rw [sz_symm];linarith) hf (le_of_not_gt L)

lemma next_minus (ha : a < e) (hud : u < d) (hd : e < d)
    (hdb : d < b) (hπ : b < a+π) (h0 : 0 < dp (uv e) (uv a - p))
    (hl : Safe a u (p - uv d) false) (hm : Safe e d (uv a - p) true)
    (hf : sz (p - uv b) < 1) :
    a+π/2 < b ∧ det (uv a) (p-uv b) < -det (uv a) (uv b) := by
  by_cases M : 1 < sz (uv a-p)
  · obtain ⟨h,t⟩ := safe_yes hm M
    have g := preceding_pos ha h (by linarith) h0 t
    rw [dt_sub,dt_self] at g
    rw [dt_sub]
    exact ⟨by linarith,by linarith⟩
  have hn : p ≠ 0 := by rintro rfl; simp at hf
  have hf' := near_inside (ha.trans hd) hdb hπ (x:=p) (by rw [sz_symm];linarith) hf.le hn
  obtain ⟨h,t⟩ := safe_no hl hf'
  rw [dt_sub] at t ⊢
  exact ⟨by linarith,by linarith [dt_dec h.le hud (by linarith)]⟩

lemma safe_step (ha : a < e) (hud : u < d)
    (hd : e < d) (hdb : d < b) (hπ : b < a+π) (hp : sz p ≤ 1)
    (h0 : 0 < dp (uv e) (uv a - p))
    (hl : Safe a u (p - uv d) l) (hm : Safe e d (uv a - p) m) :
    Safe a b (p - uv b) (chooseSign l m p t (p - uv b)) := by
  generalize h : chooseSign l m p t (p-uv b) = s
  intro f
  have hs := forced h f
  subst l
  have g : s ≠ m := fun h' => f (same_end h h').2
  cases s <;> cases m <;> first | contradiction | skip
  · exact next_minus ha hud hd hdb hπ h0 hl hm (by simpa using f)
  · exact next_plus ha hud hd hdb hπ hp hl hm (by simpa using f)
end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {l m s t : Bool} {p z x : V} {a b e d c : ℝ}

lemma InCone.widen (h : InCone a b p) (he : e ≤ a) (hab : a < b) (hd : b ≤ d)
    (hπ : d < e+π) : InCone e d p := by
  have ab := dt_pos hab (by linarith)
  have ea := dt_nn he (by linarith)
  have eb := dt_pos (he.trans_lt hab) (by linarith)
  have ad := dt_pos (hab.trans_le hd) (by linarith)
  have bd := dt_nn hd (by linarith)
  have u := cross (uv e) (uv a) (uv b) p
  have v := cross p (uv a) (uv b) (uv d)
  rw [det_flip p (uv a),det_flip (uv d)] at v
  obtain ⟨f,g⟩ := h
  constructor
  · by_contra! q
    nlinarith only [u,q,ab,ea,eb,f,g,mul_nonneg ea g.le,mul_pos eb f]
  · by_contra! q
    nlinarith only [v,q,ab,ad,bd,f,g,mul_nonneg bd f.le,mul_pos ad g]

lemma disk_dp (h : sz x ≤ 1) (a : ℝ) : dp x (uv a) ≤ 1 := by
  nlinarith [unit_coord x a]

lemma neg_move (hb : a + π/2 < b) (hbc : b < c) (hπ : c < a+π)
    (hr : sz p ≤ 1) (h : det (uv a) p ≤ 0) :
    sz (uv a - p) < sz (uv a - (p - uv b + uv c)) := by
  have h₁ : 0 ≤ dp (uv a-p) (uv a) := by
    rw [dp_sub']
    change 0 ≤ sz _ - _
    rw [sz_uv];linarith [disk_dp hr a]
  have h₂ : dp (uv a-p) (uv a) < dp (uv a - (p - uv b + uv c)) (uv a) := by
    simp only [dp_sub',dp_add']
    rw [dp_flip (uv b),dp_flip (uv c)]
    have g : dp (uv a) (uv c) < dp (uv a) (uv b) := by
      rw [dp_uv,dp_uv]; apply cosine_drop <;> linarith [pi_pos]
    linarith
  have f := dt_dec hb.le hbc hπ.le
  have h₃ : 0 ≤ det (uv a) (uv a-p) := by simp [h]
  have h₄ : det (uv a) (uv a-p) < det (uv a) (uv a-(p-uv b+uv c)) := by
    simp only [dt_sub,dt_add]; linarith
  rw [← unit_coord _ a,← unit_coord (uv a - (p - uv b + uv c)) a]
  nlinarith only [h₁,h₂,h₃,h₄]

lemma neg_propagate (had : a < d) (hdb : d < b) (hbc : b < c) (hπ : c < a+π)
    (hr : sz p ≤ 1) (h : Good a d p false)
    (ha : d ≤ a+π/2 → InCone a d p) : Good a c (p-uv b+uv c) false := by
  have u : a+π/2 < d := by
    by_contra! w
    have g := (ha w).1
    have t : p ≠ 0 := by rintro rfl; simp at g
    have q := (h.2 t).1
    simp at q
    linarith
  have f : det (uv a) p ≤ 0 ∧ det p (uv c) ≤ 0 := by
    by_cases hp : p=0
    · simp [hp]
    have t : InCone a d (-p) := h.2 hp
    have l := t.widen (e:=a) le_rfl had (hdb.trans hbc).le hπ
    simpa using And.intro l.1.le l.2.le
  have obt := u.trans hdb
  constructor
  · exact fit_no.mpr ((fit_no.mp h.1).trans (neg_move obt hbc hπ hr f.1).le)
  intro _
  unfold InCone
  have g := dt_dec obt.le hbc hπ.le
  have t := dt_pos hbc (by linarith : c < b+π)
  simp only [Bool.false_eq_true,if_false,dt_neg,dt_neg',dt_add,dt_sub,dt_sub',dt_add',dt_self]
  constructor <;> linarith [f.1,f.2]

lemma safe_back {g : ℝ} (ha : a < e) (he : e < g) (hπ : b < a+π)
    (h : Safe g b (uv e - x) false) (h' : sz (uv e - x) < 1)
    (h'' : 0 ≤ det (uv a + uv b - x) (uv b)) : False := by
  obtain ⟨ob,n⟩ := safe_no h h'
  have w := endpoint_neg ob (by linarith) h' n
  rw [dt_sub'] at w
  rw [dt_sub',dt_add',dt_self] at h''
  linarith [dt_dec' ha (by linarith : e+π/2 ≤ b) hπ.le]

lemma pos_propagate {g : ℝ} {n : Bool} (ha : a < e) (he : e < g)
    (hg : g < b) (hbc : b < c) (hπ : c < a+π)
    (hA : fit true (uv a - x)) (hM : fit true (x-uv b))
    (hB : chooseSign true n x t (x-uv c) = true) (hN : Safe g b (uv e-x) n)
    (hU : 0 ≤ det (uv a + uv b - x) (uv b))
    (hP : c ≤ a+π/2 → InCone a c (uv a - x + uv c)) :
    Good a c (uv a - x + uv c) true := by
  have A := fit_yes.mp hA
  have B : sz (x-uv c) ≤ 1 := by
    by_cases eq : x=0
    · simp [eq]
    have k := near_inside ha (he.trans hg) (hbc.trans hπ) (x:=x)
      (by rw [sz_symm];exact A) (fit_yes.mp hM) eq
    cases n
    · exact (safe_back ha he (hbc.trans hπ) hN (by rw [sz_symm];exact k) hU).elim
    exact fit_yes.mp (same_end hB rfl).2
  have f : sz (uv a - x + uv c - uv a) ≤ 1 := by
    rw [show uv a - x + uv c - uv a = uv c - x by abel, sz_symm];exact B
  constructor
  · exact fit_yes.mpr (by rw [sz_symm]; exact f)
  intro ne
  by_cases obt : c ≤ a+π/2
  · exact hP obt
  exact cone_small (x:=uv a - x + uv c) (lt_of_not_ge obt) hπ f (by simpa only [add_sub_cancel_right] using A) ne

lemma outer_pos (ha : a < e) (he : e < b) (hbc : b < c) (hπ : c < a+π)
    (hV : Good e b x false) (hB : fit true (x-uv c)) :
    Good a c (uv a-x+uv c) true := by
  constructor
  · rw [show uv a - (uv a - x + uv c) = x-uv c by abel];exact hB
  have t := dt_pos (ha.trans (he.trans hbc)) hπ
  intro _
  by_cases hx : x=0
  · simp [InCone, hx,t]
  have h : InCone e b (-x) := hV.2 hx
  obtain ⟨l,r⟩ := h.widen ha.le he hbc.le hπ
  simp only [dt_neg,dt_neg'] at l r
  simp only [InCone,if_true,dt_sub,dt_sub',dt_add,dt_add',dt_self]
  constructor <;> linarith

lemma outer_neg (ha : a < e) (he : e < b) (hbc : b < c) (hπ : c < a+π)
    (hr : sz x ≤ 1) (hx : x ≠ 0) (hV : Good e b x true)
    (hB : fit false (x-uv c)) (hA : Safe a b (uv a-x) false) :
    Good a c (uv a-x+uv c) false := by
  constructor
  · rw [show uv a - (uv a - x + uv c) = x-uv c by abel];exact hB
  intro ne
  by_cases h : sz (uv a-x) < 1
  · obtain ⟨ob,t⟩ := safe_no hA h
    have j := later_neg ob hbc hπ h t
    have f := dt_dec ob.le hbc hπ.le
    simp only [InCone,Bool.false_eq_true,if_false,dt_neg,dt_neg',dt_add,dt_add',dt_self]
    constructor <;> linarith
  have q : InCone e b x := hV.2 hx
  have f := q.widen ha.le he hbc.le hπ
  have hc : x ≠ uv a + uv c := by rintro rfl; apply ne;abel
  obtain ⟨-,l,r⟩ := far_arc (ha.trans (he.trans hbc)) hπ hr
    (by rw [sz_symm];linarith) (fit_no.mp hB) f.1 f.2 hc
  simp only [InCone,Bool.false_eq_true,if_false,dt_neg,dt_neg',dt_add,dt_add',dt_self,dt_sub,dt_sub']
  constructor <;> linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {l m n s t r : Bool} {p x : V} {a b e d c g : ℝ}

lemma fit_gap (h : a < b) (hπ : b < a+π) (f : fit s (uv a-uv b)) :
    if s then b-a ≤ π/3 else π/3 ≤ b-a := by
  unfold fit at f
  rw [sz_sub,sz_uv,sz_uv,dp_uv] at f
  cases s <;> simp only [ite_true,Bool.false_eq_true,ite_false] at f ⊢ <;> by_contra! k
  · have j := cosine_drop (by linarith : 0 ≤ b-a) (by linarith : π/3 ≤ π) k
    linarith [cos_pi_div_three]
  · have j := cosine_drop (by linarith : 0 ≤ π/3) (by linarith : b-a ≤ π) k
    linarith [cos_pi_div_three]

lemma triple (h : a < b) (g : b < c) (hc : c < a+π)
    (l : fit s (uv a-uv b)) (r : fit s (uv b-uv c)) :
    Good a c (uv a-uv b+uv c) s := by
  constructor
  · rw [show uv a - (uv a-uv b+uv c)=uv b-uv c by abel];exact r
  intro ne
  have f := fit_gap h (by linarith) l
  have t := fit_gap g (by linarith) r
  have neq : ¬(b-a = π/3 ∧ c-b = π/3) := by
    rintro ⟨hl,hr⟩
    have eq : uv b = uv a + uv c := by
      apply at_corner (dt_pos (h.trans g) hc) <;>
        rw [dt_uv,dt_uv,← sin_pi_sub (c-a)] <;> congr 1 <;> linarith
    apply ne;rw [eq];abel
  cases s <;> simp only [InCone,ite_true,Bool.false_eq_true,ite_false,dt_neg,dt_neg',dt_add,
    dt_add',dt_sub,dt_sub',dt_self,dt_uv] at f t ⊢
  · have hl := sin_dec' (by linarith : c-a ≤ π) (by linarith : b-a < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    have hr := sin_dec' (by linarith : c-a ≤ π) (by linarith : c-b < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    constructor <;> linarith
  · have hl := sin_inc' (by linarith : 0 ≤ b-a) (by linarith : b-a < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    have hr := sin_inc' (by linarith : 0 ≤ c-b) (by linarith : c-b < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    constructor <;> linarith

lemma odd_step (ha : a < e) (he : e < g) (hg : g ≤ d) (hd : d < b)
    (hb : b < c) (hπ : c < a+π) (hpx : p-uv b = uv a-x)
    (hp : sz p ≤ 1) (hx : sz x ≤ 1)
    (hp' : d ≤ a+π/2 → InCone a d p)
    (hy' : c ≤ a+π/2 → InCone a c (uv a-x+uv c))
    (hN : Safe g b (uv e-x) n)
    (hA : Safe a b (p-uv b) s)
    (A : chooseSign l m p t (p-uv b) = s)
    (B : chooseSign m n x r (x-uv c) = s)
    (U : l = m → Good a d p m) (X : m = n → Good e b x m) :
    Good a c (p-uv b+uv c) s := by
  have hdb := hg.trans_lt hd
  have had : a < d := ha.trans (he.trans_le hg)
  by_cases h : s=m
  · subst h
    obtain ⟨hl,fitA⟩ := same_end A rfl
    have good := U hl
    cases s
    · exact neg_propagate had hd hb hπ hp good hp'
    have ht := good.1
    rw [show uv a-p=x-uv b by rw [sub_eq_iff_eq_add.mp hpx]; abel] at ht
    rw [hpx] at fitA ⊢
    apply pos_propagate ha he hdb hb hπ fitA ht B hN _ hy'
    rw [show uv a + uv b - x=p by rw [sub_eq_iff_eq_add.mp hpx];abel]
    by_cases ne : p=0
    · simp [ne]
    have inp : InCone a d p := good.2 ne
    exact (inp.widen le_rfl had hd.le (hb.trans hπ)).2.le
  obtain ⟨eq,ne,fitB⟩ := other_end B h
  have good := X eq.symm
  rw [hpx] at hA ⊢
  cases m <;> cases s <;> first | contradiction | skip
  · exact outer_pos ha (he.trans hdb) hb hπ good fitB
  · exact outer_neg ha (he.trans hdb) hb hπ hx ne good fitB hA

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {f : ℤ → ℝ} {T : Table} {i : ℤ} {k : ℕ}
lemma safe (T : Table) (h : Inc f i (i+2*k+1)) (hπ : f (i+2*k+1) < f i + π) :
    Safe (f i) (f (i+2*k+1)) (es f i k) (col f T i k) := by
  induction k generalizing i with
  | zero =>
    rw [col]
    intro hf; exact (hf (raw_fit _ _)).elim
  | succ k ih =>
    let j := i + 2*↑(k+1) + 1
    let d := i + 2*↑(k+1)
    let u := i + 2*k + 1
    have d' : i+1+2*k+1=d := by dsimp [d];omega
    have t : i+2*k+2=d := by dsimp [d];omega
    have hu' : u < d := by dsimp [u,d];omega
    have dj : d < j := by dsimp [j,d];omega
    have iu : i < u := by dsimp [u];omega
    change Inc f i j at h
    change f j < _ at hπ
    have ha := h i (i+1) (by omega) (by omega) (by omega)
    have hu := h u d (by omega) hu' dj.le
    have hd := h (i+1) d (by omega) (by omega) dj.le
    have hj := h d j (by omega) dj le_rfl
    have hr := disk_os (k:=k+1) (i:=i) (h.sub (by omega) dj.le) (by change f d < _;linarith)
    have L := ih (i:=i) (h.sub le_rfl (hu'.trans dj).le) (by change f u < _;linarith)
    have M := ih (i:=i+1) (h.sub (by omega) (by omega)) (by rw [d'];linarith)
    have dpM := dp_es (i:=i+1) (k:=k) (h.sub (by omega) (by omega)) (by rw [d'];linarith)
    rw [d'] at M
    rw [show es f (i+1) k = uv (f i)-os f i (k+1) by rw [os_first];abel] at M dpM
    have eq : es f i k = os f i (k+1) - uv (f d) := by
      rw [os_last,t,add_sub_cancel_right]
    rw [eq] at L
    rw [col,es]
    exact safe_step ha hu hd hj hπ hr dpM L M

lemma good (h : Inc f i (i+2*↑(k+1))) (hπ : f (i+2*↑(k+1)) < f i + π)
    (eq : col f T i k = col f T (i+1) k) :
    Good (f i) (f (i+2*↑(k+1))) (os f i (k+1)) (col f T (i+1) k) := by
  induction k generalizing i with
  | zero =>
    have p := h i (i+1) (by omega) (by omega) (by omega)
    have q := h (i+1) (i+2) (by omega) (by omega) (by omega)
    have l : fit (col f T i 0) (es f i 0) := raw_fit _ _
    have r : fit (col f T (i+1) 0) (es f (i+1) 0) := raw_fit _ _
    rw [eq] at l
    simp only [es,os,Nat.cast_zero,mul_zero,add_zero,
      show i+1+1=i+2 by omega] at hπ l r ⊢
    exact triple p q hπ l r
  | succ k ih =>
    let d := i + 2*↑(k+1)
    let b := d+1
    let c := d+2
    have dc : i+2*↑(k+1+1)=c := by dsimp [c,d];omega
    have ib : i+1+2*↑(k+1)=b := by dsimp [b,d];omega
    have db : d < b := by dsimp [b];omega
    have bc : b < c := by dsimp [b,c];omega
    have gd : i+2 ≤ d := by dsimp [d];omega
    rw [dc] at h hπ
    have ha := h i (i+1) (by omega) (by omega) (by omega)
    have he := h (i+1) (i+2) (by omega) (by omega) (by omega)
    have hg := h.le (by omega) (by omega) gd
    have hd := h d b (by omega) db bc.le
    have hb := h b c (by omega) bc le_rfl
    have hi : Inc f i d := h.sub le_rfl (by omega)
    have hj : Inc f (i+1) (i+1+2*↑(k+1)) := h.sub (by omega) (by omega)
    have haπ : f d < f i+π := by linarith
    have heπ : f (i+1+2*↑(k+1)) < f (i+1)+π := by rw [ib];linarith
    have U := ih hi haπ
    have X := ih hj heπ
    rw [ib] at X
    have hA := safe (k:=k+1) T (h.sub (l:=i) le_rfl bc.le) (hb.trans hπ)
    rw [eq] at hA
    have g' : i+1+1+2*k+1=b := by dsimp [b,d];omega
    have hN := safe (k:=k) T (h.sub (l:=i+1+1) (by omega) (by omega)) (by
      rw [g', show i+1+1=i+2 by omega];linarith)
    rw [g'] at hN
    rw [show es f (i+1+1) k = uv (f (i+1))-os f (i+1) (k+1) by
      rw [os_first];abel,show i+1+1=i+2 by omega] at hN
    rw [show i+1+1=i+2 by omega] at X
    have heq : os f i (k+1) - uv (f b) = uv (f i) - os f (i+1) (k+1) :=
      es_first f i (k+1)
    have hA' : chooseSign (col f T i k) (col f T (i+1) k)
        (os f i (k+1)) (T i (k+1)) (os f i (k+1) - uv (f b)) = col f T (i+1) (k+1) := eq
    have hB' : chooseSign (col f T (i+1) k) (col f T (i+1+1) k)
        (os f (i+1) (k+1)) (T (i+1) (k+1)) (os f (i+1) (k+1) - uv (f c)) =
        col f T (i+1) (k+1) := by
      have t : c=i+1+2*↑(k+1)+1 := by omega
      rw [t]; rfl
    rw [show i+1+1=i+2 by omega] at hB'
    have hp' : f d ≤ f i + π/2 → InCone (f i) (f d) (os f i (k+1)) :=
      fun q => os_acute hi q
    have hy' : f c ≤ f i + π/2 → InCone (f i) (f c)
        (uv (f i)-os f (i+1) (k+1)+uv (f c)) := by
      intro q
      have tmp := os_acute (k:=k+1) (i:=i) (f:=f) (by rwa [dc]) (by rwa [dc])
      rw [dc,os_mid] at tmp
      exact tmp
    rw [dc,os]
    exact odd_step ha he hg hd hb hπ heq (disk_os hi haπ) (disk_os hj heπ)
      hp' hy' hN hA hA' hB' U (fun h => by rw [h]; exact X h)
end CircleDB
end

/- Twist by index parity so defects of a bit coloring are turns of an antiperiodic sign. -/
noncomputable section
namespace CircleDB
open Real
abbrev SeqB := ℤ → Bool
def tr (i : ℤ) (b : Bool) : Bool := if i % 2 = 0 then b else !b
def twist (w : SeqB) (i : ℤ) := tr i (w i)
def Turn (H : SeqB) (i : ℤ) : Prop := H (i-1) ≠ H i
def Anti (H : SeqB) (q : ℤ) : Prop := ∀ i, H (i+q) = !H i
def One (H : SeqB) (q : ℤ) : Prop :=
  ∀ ⦃i j : ℤ⦄, i < j → j < i+q → Turn H i → Turn H j → False

variable {H w : SeqB} {i j k q : ℤ} {b c : Bool}
@[simp] lemma tr_zero (b : Bool) : tr 0 b = b := rfl
@[simp] lemma tr_not (i : ℤ) (b : Bool) : tr i (!b) = !tr i b := by
  unfold tr;split <;> rfl
lemma tr_add (i j : ℤ) (b : Bool) : tr (i+j) b = tr i (tr j b) := by
  unfold tr; split_ifs <;> first | rfl | omega | simp
lemma tr_par (h : i%2 = j%2) (b : Bool) : tr i b = tr j b := by simp [tr,h]
lemma tr_diff (h : i%2 ≠ j%2) (b : Bool) : tr i b = !(tr j b) := by
  unfold tr; split_ifs <;> first | rfl | omega | simp
@[simp] lemma tr_succ (i : ℤ) (b : Bool) : tr (i+1) b = !tr i b := tr_diff (by omega) _
@[simp] lemma tr_prev (i : ℤ) (b : Bool) : tr (i-1) b = !tr i b := tr_diff (by omega) _
@[simp] lemma tr_inv (i : ℤ) (b : Bool) : tr i (tr i b) = b := by
  unfold tr;split <;> simp
@[simp] lemma tr_eq_iff : tr i b = tr i c ↔ b = c :=
  ⟨fun h => by simpa using congrArg (tr i) h,congrArg (tr i)⟩
lemma turn_iff : Turn (twist w) i ↔ w (i-1) = w i := by
  unfold Turn twist
  rw [tr_prev,← tr_not,ne_eq,tr_eq_iff]
  cases w (i-1) <;> cases w i <;> decide
lemma anti_twist (h : q%2=1) (hp : Function.Periodic w q) : Anti (twist w) q := by
  intro i
  simp only [twist,hp i]
  apply tr_diff;omega
lemma Anti.turn (h : Anti H q) (t : Turn H i) : Turn H (i+q) := by
  unfold Turn; rw [show i+q-1=i-1+q by omega,h,h]; simpa [Turn] using t

lemma transition (h : i ≤ j) (hn : H i ≠ H j) :
    ∃ k : ℤ, i < k ∧ k ≤ j ∧ Turn H k ∧ H k = H j := by
  induction j, h using Int.leInduction with
  | base => contradiction
  | succ j h ih =>
    by_cases he : H j = H (j+1)
    · rw [← he] at hn ⊢
      obtain ⟨k,f,g,t,e⟩ := ih hn
      exact ⟨k,f,by omega,t,e⟩
    exact ⟨j+1,by omega,le_rfl,by simpa [Turn] using he,rfl⟩

lemma one_of_same (h : Anti H q)
    (hf : ∀ ⦃i j⦄, i < j → j < i+q → Turn H i → Turn H j → H i = H j → False) : One H q := by
  intro i j hij hji u v
  by_cases g : H i = H j
  · exact hf hij hji u v g
  apply hf hji (by omega) v (h.turn u)
  rw [h i];cases a : H i <;> cases b : H j <;> simp_all only [Bool.not_true,Bool.not_false] <;> grind

lemma turn_middle (hij : i < j) (g : H i = H j) (t : Turn H j) :
    ∃ k, i < k ∧ k < j ∧ Turn H k ∧ H k ≠ H i := by
  have h : H i ≠ H (j-1) := by rw [g];exact t.symm
  obtain ⟨k,u,v,t,e⟩ := transition (by omega : i ≤ j-1) h
  exact ⟨k,u,by omega,t, e ▸ h.symm⟩

def Signed (s : Bool) (a : ℝ) : Prop := if s then 0 ≤ a else a ≤ 0
lemma signed_flip {x : ℝ} : Signed (!b) (-x) ↔ Signed b x := by cases b <;> simp [Signed]
lemma no_zig {a d e : ℝ} {p : V} (had : a < d) (hde : d < e) (he : e < a+π)
    (hne : p ≠ 0) (h₁ : 0 ≤ det (uv a) p) (h₂ : det (uv d) p ≤ 0)
    (h₃ : 0 ≤ det (uv e) p) : False := by
  have u := dt_pos had (by linarith : d < a+π)
  have v := dt_pos hde (by linarith : e < d+π)
  have t := dt_pos (had.trans hde) he
  have eq := cross p (uv a) (uv e) (uv d)
  rw [det_flip p (uv d),det_flip p (uv a),det_flip p (uv e)] at eq
  have m := mul_nonpos_of_nonpos_of_nonneg h₂ t.le
  have n := mul_nonneg h₁ v.le
  have l := mul_nonneg h₃ u.le
  have z : det (uv a) p = 0 := by by_contra! h;linarith [mul_pos (lt_of_le_of_ne h₁ (Ne.symm h)) v]
  have z' : det (uv e) p = 0 := by by_contra! h;linarith [mul_pos (lt_of_le_of_ne h₃ (Ne.symm h)) u]
  have f := project p (uv a) (uv e) p
  change sz p * _ = _ at f
  rw [det_flip p (uv e),z,z',neg_zero,mul_zero,mul_zero,zero_add] at f
  exact (mul_pos (sz_pos hne) t).ne' f

lemma one_arc {f : ℤ → ℝ} {p : V} (h : Anti H q) (hf : StrictMono f)
    (hπ : ∀ i, f (i+q) = f i+π) (hn : p ≠ 0)
    (hs : ∀ i, Turn H i → Signed (H i) (det (uv (f i)) p)) : One H q := by
  apply one_of_same h
  intro i j hij hji u v e
  obtain ⟨k,ik,kj,t,ne⟩ := turn_middle hij e v
  have a := hs i u
  have b := hs k t
  have c := hs j v
  have w := hf hji
  rw [hπ] at w
  rw [← e] at c
  cases q' : H i <;> cases k' : H k <;> simp [q',k',Signed] at ne a b c
  · exact no_zig (hf ik) (hf kj) w (neg_ne_zero.mpr hn) (by simpa using a) (by simpa using b) (by simpa using c)
  · exact no_zig (hf ik) (hf kj) w hn a b c

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {f : ℤ → ℝ} {q : ℤ} {T : Table} {k : ℕ}

lemma const_step {α : Type} {w : ℤ → α} (h : ∀ i, w (i+1) = w i) (i j : ℤ) : w i = w j := by
  suffices hs : ∀ a b : ℤ, a ≤ b → w b = w a by
    rcases le_total i j with hij|hji
    · exact (hs _ _ hij).symm
    exact hs _ _ hji
  intro a b hab
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ b _ ih => exact (h b).trans ih

def vr (i : ℤ) (x : V) := if i%2 = 0 then x else -x
@[simp] lemma vr_inv (i : ℤ) (x : V) : vr i (vr i x) = x := by unfold vr;split <;> simp
lemma alternating {p : ℤ → V} (h : ∀ i, p (i+1) = -p i) (i : ℤ) : p i = vr i (p 0) := by
  have e : vr i (p i) = p 0 := by
    change vr i (p i) = vr 0 (p 0)
    apply const_step (w:=fun j => vr j (p j)) _ i 0
    intro j; rw [h];unfold vr;split_ifs <;> first | omega | simp
  rw [← e,vr_inv]

def Round (f : ℤ → ℝ) (k : ℕ) := ∀ i, f (i+(2*↑(k+1)+1)) = f i + π
def bases (f : ℤ → ℝ) (T : Table) (k : ℕ) (i : ℤ) := col f T (i+1) k
lemma round_step (h : Round f k) (i : ℤ) :
    os f (i+1) (k+1) = -os f i (k+1) := by
  have e := es_first f i (k+1)
  rw [es,add_assoc i,h i,uv_pi] at e
  rw [eq_neg_iff_add_eq_zero]
  apply sub_eq_zero.mp
  calc
    _ = (os f i (k+1)- -uv (f i)) - (uv (f i)-os f (i+1) (k+1)) := by abel
    _ = 0 := sub_eq_zero.mpr e
lemma round_phase (h : Round f k) (i : ℤ) :
    os f i (k+1) = vr i (os f 0 (k+1)) :=
  alternating (p:=fun j => os f j (k+1)) (round_step h) i
lemma round_nonzero (h : Round f k) (hne : os f 0 (k+1) ≠ 0) (i : ℤ) :
    os f i (k+1) ≠ 0 := by rw [round_phase h];unfold vr;split <;> simp [hne]
lemma round_cone (h : Round f k) (hf : StrictMono f) (i : ℤ)
    (hn : os f i (k+1) ≠ 0) (ht : Turn (twist (bases f T k)) i) :
    InCone (f i) (f (i + 2*↑(k+1))) (if bases f T k i then os f i (k+1) else -os f i (k+1)) := by
  rw [turn_iff] at ht
  unfold bases at ht
  rw [sub_add_cancel] at ht
  exact (good (f:=f) (i:=i) (fun _ _ _ h _ => hf h)
    (by rw [← h i];apply hf;omega) ht).2 hn
lemma one_round (h : Round f k) (hf : StrictMono f) (hn : os f 0 (k+1) ≠ 0)
    (hp : Function.Periodic (bases f T k) (2*↑(k+1)+1)) :
    One (twist (bases f T k)) (2*↑(k+1)+1) := by
  apply one_arc (anti_twist (by omega) hp) hf h hn
  intro i t
  have d := (round_cone h hf i (round_nonzero h hn i) t).1
  rw [round_phase h] at d
  unfold twist tr Signed
  unfold vr at d
  cases e : bases f T k i <;> by_cases e' : i%2=0 <;> simp [e,e'] at d ⊢ <;> linarith

lemma derivative {a b c d : ℝ} {p : V}
    (h : InCone a b p) (ha : a < b) (hb : b < c) (hc : c < d) (hπ : d < a+π) :
    sz (p-uv c) < sz (p-uv d) := by
  have ne := (h.widen le_rfl ha (show b ≤ (d+c)/2 by linarith) (by linarith)).2
  have e := mid_diff p c d
  rw [det_flip (uv _)] at e
  have g := sin_pos_of_pos_of_lt_pi (by linarith : 0 < (d-c)/2) (by linarith)
  rw [dist_uv,dist_uv]
  linarith [mul_pos g ne]

lemma lerp {a b c d : ℝ} {p : V} {l m r s : Bool}
    (h : l = m → Good a b p m) (ha : a < b) (hb : b < c) (hc : c < d) (hπ : d < a+π)
    (he : chooseSign l m p r (p-uv c) ≠ l) :
    chooseSign l m p s (p-uv d) = !m := by
  unfold chooseSign at he ⊢
  split at he
  · rename_i e
    obtain ⟨rfl,hn⟩ := e
    rw [if_pos ⟨rfl,hn⟩]
    have f := (h rfl).2 hn
    have u := raw_fit r (p-uv c)
    have v := raw_fit s (p-uv d)
    cases l
    · have w := derivative f ha hb hc hπ
      simp only [Bool.false_eq_true,ite_false] at w
      rw [dist_uv,dist_uv,dp_neg',dp_neg',sz_neg] at w
      simp only [Bool.not_false]
      by_contra! hn'
      cases e₁ : raw r (p-uv c) <;> cases e₂ : raw s (p-uv d) <;>
        simp [e₁,e₂,dist_uv] at he hn' u v
      linarith
    · have w := derivative f ha hb hc hπ
      simp only [ite_true] at w
      by_contra! hn'
      cases e₁ : raw r (p-uv c) <;> cases e₂ : raw s (p-uv d) <;>
        simp [e₁,e₂] at he hn' u v
      linarith
  contradiction
end CircleDB
end

/- Periodic words and the auxiliary game on a row of labels and a row of bits.
Echo asks that any two defects differ by a period of the input, not that
the input have full period. This distinction is essential for composite q. -/
noncomputable section
namespace CircleDB
open Function

abbrev Lab := ℤ → ℕ
def sh {A : Type} (w : ℤ → A) (i t : ℤ) := w (i+t)
def Seen {A : Type} (n : ℤ) (w w' : ℤ → A) := ∀ t : ℤ, 1 ≤ t → t ≤ n → w t = w' t
def Defect (C : SeqB) (i : ℤ) : Prop := C (i-1) = C i
def Echo {A : Type} (w : ℤ → A) (C : SeqB) : Prop :=
  ∀ ⦃i j⦄, Defect C i → Defect C j → Periodic w (j-i)
def Loop (q : ℤ) (C : SeqB → Bool) : Prop :=
  (∀ ⦃w w'⦄, Periodic w q → Periodic w' q → Seen (q-2) w w' → C w = C w') ∧
  ∀ ⦃w⦄, Periodic w q → Echo w (fun i => C (sh w i))

abbrev GameFn := Lab → SeqB → Bool
def Game (q : ℤ) (G : GameFn) : Prop :=
  (∀ ⦃p p' w w'⦄, Periodic p q → Periodic p' q → Periodic w q → Periodic w' q →
    Seen (q-1) p p' → Seen (q-2) w w' → G p w = G p' w') ∧
  ∀ ⦃p w⦄, Periodic p q → Periodic w q →
    Echo p (fun i => G (sh p i) (sh w i)) ∧ Echo w (fun i => G (sh p i) (sh w i))

def Full (q : ℤ) (G : GameFn) : Prop :=
  (∀ ⦃p w w'⦄, Periodic p q → Periodic w q → Periodic w' q →
    Seen (q-2) w w' → G p w = G p w') ∧
  ∀ ⦃p w⦄, Periodic p q → Periodic w q →
    Echo p (fun i => G (sh p i) (sh w i)) ∧ Echo w (fun i => G (sh p i) (sh w i))

variable {A : Type} {w w' : ℤ → A} {q i j r : ℤ}
@[simp] lemma sh0 (w : ℤ → A) : sh w 0 = w := by funext t;simp [sh]
lemma sh_sh (w : ℤ → A) (i j : ℤ) : sh (sh w i) j = sh w (i+j) := by
  funext t;simp [sh,add_assoc]
lemma sh_per (h : Periodic w q) (i : ℤ) : Periodic (sh w i) q := by
  intro t;unfold sh;rw [← add_assoc,h]
lemma sh_same (h : Periodic w q) (i : ℤ) : sh w (i+q) = sh w i := by
  funext t;unfold sh;rw [add_right_comm,h]
lemma sh_eq_iff : sh w i = sh w j ↔ Periodic w (j-i) := by
  constructor
  · intro h t;have e := congrFun h (t-i)
    unfold sh at e;rw [show i+(t-i)=t by omega,show j+(t-i)=t+(j-i) by omega] at e
    exact e.symm
  intro h;simpa using (sh_same h i).symm
lemma div_per (h : Periodic w q) (d : q ∣ r) : Periodic w r := by
  obtain ⟨k,rfl⟩ := d;rw [mul_comm];exact h.int_mul k
lemma mod_per (h : Periodic w q) (i : ℤ) : w (i%q) = w i := by
  rw [Int.emod_def,mul_comm];exact h.sub_int_mul_eq _
lemma per_ext (hp : 0 < q) (h : Periodic w q) (h' : Periodic w' q)
    (e : ∀ t, 0 ≤ t → t < q → w t = w' t) : w = w' := by
  funext i
  rw [← mod_per h i,← mod_per h' i]
  exact e _ (Int.emod_nonneg i hp.ne') (Int.emod_lt_of_pos i hp)

lemma def_shift {C : SeqB} (h : Periodic C q) (t : Defect C i) : Defect C (i+q) := by
  unfold Defect;rw [show i+q-1=i-1+q by omega,h,h];exact t

lemma echo_one {C : SeqB} (hp : 0 < q) (h : Periodic w q) (g : Periodic C q)
    (u : One (twist C) q) : Echo w C := by
  intro i j hi hj
  have b := Int.emod_nonneg (j-i) hp.ne'
  have c := Int.emod_lt_of_pos (j-i) hp
  by_cases d : (j-i)%q=0
  · exact div_per h (Int.dvd_of_emod_eq_zero d)
  have t := def_shift (g.int_mul (-((j-i)/q))) hj
  have f : j + -((j-i)/q)*q = i + (j-i)%q := by rw [Int.emod_def];ring
  rw [Int.cast_id,f] at t
  exact (u (i:=i) (j:=i+(j-i)%q) (by omega) (by omega)
    (turn_iff.mpr hi) (turn_iff.mpr t)).elim

lemma small_period (hp : 0 < q) (h : Periodic w q) :
    ∃ r : ℤ, 0 < r ∧ (∀ d : ℤ, Periodic w d ↔ r ∣ d) := by
  classical
  have t : ∃ n : ℕ, 0 < (n:ℤ) ∧ Periodic w ↑n :=
    ⟨q.toNat,by omega,by rwa [Int.toNat_of_nonneg hp.le]⟩
  let r : ℤ := Nat.find t
  have f : 0 < r ∧ Periodic w r := Nat.find_spec t
  refine ⟨r,f.1,fun d => ⟨fun hd => ?_,div_per f.2⟩⟩
  have p : Periodic w (d%r) := by rw [Int.emod_def,mul_comm];exact hd.sub_period (f.2.int_mul _)
  have l := Int.emod_nonneg d f.1.ne'
  have u := Int.emod_lt_of_pos d f.1
  apply Int.dvd_of_emod_eq_zero
  by_contra! n
  have g : Nat.find t ≤ (d%r).toNat :=
    Nat.find_min' t ⟨by omega,by rwa [Int.toNat_of_nonneg l]⟩
  unfold r at *
  omega

def basepoint (p : Lab) : Lab :=
  Classical.choose (show ∃ v, v ∈ Set.range (sh p) from ⟨p,0,sh0 p⟩)
lemma basepoint_mem (p : Lab) : ∃ i, sh p i = basepoint p :=
  Classical.choose_spec (show ∃ v, v ∈ Set.range (sh p) from ⟨p,0,sh0 p⟩)
lemma basepoint_sh (p : Lab) (i : ℤ) : basepoint (sh p i) = basepoint p := by
  have e : Set.range (sh (sh p i)) = Set.range (sh p) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩;exact ⟨i+j,(sh_sh p i j).symm⟩
    · rintro ⟨j,rfl⟩;exact ⟨j-i,by rw [sh_sh,show i+(j-i)=j by omega]⟩
  unfold basepoint
  congr 1

end CircleDB
end

noncomputable section
namespace CircleDB
open Function

def Least (p : Lab) (r : ℤ) : Prop := 0 < r ∧ ∀ d : ℤ, Periodic p d ↔ r ∣ d
def periodLen (p : Lab) : ℤ := by
  classical
  exact if h : ∃ r, Least p r then Classical.choose h else 0

variable {q r s a i j : ℤ} {p : Lab} {w w' : SeqB} {G : GameFn}
lemma Least.per (h : Least p r) : Periodic p r := (h.2 r).mpr (dvd_refl _)
lemma Least.sh (h : Least p r) (i : ℤ) : Least (CircleDB.sh p i) r := by
  refine ⟨h.1, fun d => ⟨fun hd => (h.2 d).mp ?_,fun hd => sh_per ((h.2 d).mpr hd) i⟩⟩
  intro t
  have e := hd (t-i)
  unfold CircleDB.sh at e
  rwa [← add_assoc,show i+(t-i)=t by omega] at e

lemma Least.val (h : Least p r) : periodLen p = r := by
  unfold periodLen
  have e : ∃ r, Least p r := ⟨r,h⟩
  rw [dif_pos e]
  have g := Classical.choose_spec e
  exact Int.dvd_antisymm g.1.le h.1.le ((g.2 r).mp h.per) ((h.2 _).mp g.per)

def At (p : Lab) (r a i : ℤ) := sh p a = basepoint p ∧ a ≤ i ∧ i < a+r
lemma Least.atExists (h : Least p r) (i : ℤ) : ∃ a, At p r a i := by
  obtain ⟨a,e⟩ := basepoint_mem p
  refine ⟨a+((i-a)/r)*r,?_,?_,?_⟩
  · simpa using (sh_same (h.per.int_mul ((i-a)/r)) a).trans e
  · have t := Int.emod_lt_of_pos (i-a) h.1
    have u := Int.emod_nonneg (i-a) h.1.ne'
    rw [Int.emod_def,mul_comm] at u;omega
  · have t := Int.emod_lt_of_pos (i-a) h.1
    rw [Int.emod_def,mul_comm] at t;omega

lemma Least.atUnique (h : Least p r) (u : At p r i a) (v : At p r j a) : i=j := by
  obtain ⟨e,e',e''⟩ := u
  obtain ⟨f,f',f''⟩ := v
  have d := (h.2 _).mp (sh_eq_iff.mp (e.trans f.symm))
  rcases lt_trichotomy i j with g|g|g
  · have := Int.le_of_dvd (show 0 < j-i by omega) d;omega
  · exact g
  have := Int.le_of_dvd (show 0 < -(j-i) by omega) (dvd_neg.mpr d)
  omega

def blockSeq (r : ℤ) (w : SeqB) (a i : ℤ) (j : Fin (r-1).toNat) : Bool :=
  w (a + i*r + j.val)
def rowP (r : ℤ) (w : SeqB) (a : ℤ) : Lab := fun i =>
  (Fintype.equivFin _ (blockSeq r w a i)).val
def rowW (r : ℤ) (w : SeqB) (a : ℤ) : SeqB := fun i => w (a+i*r+r-1)
def rowC (G : GameFn) (r : ℤ) (w : SeqB) (a : ℤ) := G (rowP r w a) (rowW r w a)
lemma row_shift (G : GameFn) (r : ℤ) (w : SeqB) (a j : ℤ) :
    rowC G r w (a+j*r) = G (sh (rowP r w a) j) (sh (rowW r w a) j) := by
  unfold rowC
  congr 1
  · funext t;unfold rowP sh;congr 2;funext x;unfold blockSeq;congr 1;ring
  funext t;unfold rowW sh;congr 1;ring
lemma row_sh (G : GameFn) (r : ℤ) (w : SeqB) (a j : ℤ) :
    rowC G r (sh w j) a = rowC G r w (j+a) := by
  unfold rowC
  congr 1
  · funext t;unfold rowP;congr 2;funext x;unfold blockSeq sh;congr 1;ring
  funext t;unfold rowW sh;congr 1;ring

lemma row_per (h : Periodic w (s*r)) (a : ℤ) :
    Periodic (rowP r w a) s ∧ Periodic (rowW r w a) s := by
  constructor
  · intro t;unfold rowP;congr 2;funext x;unfold blockSeq
    rw [show a+(t+s)*r+x.val = a+t*r+x.val+s*r by ring,h]
  intro t;unfold rowW
  rw [show a+(t+s)*r+r-1=a+t*r+r-1+s*r by ring,h]

lemma from_rows (h : 0 < r) (hp : Periodic (rowP r w a) s) (hw : Periodic (rowW r w a) s) :
    Periodic w (s*r) := by
  intro t
  let b := (t-a)/r
  let y := (t-a)%r
  have l : 0 ≤ y := Int.emod_nonneg _ h.ne'
  have u : y < r := Int.emod_lt_of_pos _ h
  have e : a+b*r+y = t := by dsimp [b,y]; rw [Int.emod_def]; ring
  by_cases g : y=r-1
  · have f := hw b
    unfold rowW at f
    rw [show a+(b+s)*r+r-1=a+b*r+y+s*r by rw [g];ring,
      show a+b*r+r-1=a+b*r+y by omega,e] at f
    exact f
  let x : Fin (r-1).toNat := ⟨y.toNat,by omega⟩
  have z : (x.val : ℤ)=y := by dsimp [x]; omega
  have e' := hp b
  unfold rowP at e'
  have f := congrFun ((Fintype.equivFin _).injective (Fin.ext e')) x
  unfold blockSeq at f
  rw [z,show a+(b+s)*r+y=a+b*r+y+s*r by ring,e] at f
  exact f

lemma row_local (g : Game s G) (h : 0 < r) (ha : a ≤ 0) (ha' : 0 < a+r)
    (hw : Periodic w (s*r)) (hw' : Periodic w' (s*r)) (e : Seen (s*r-2) w w') :
    rowC G r w a = rowC G r w' a := by
  obtain ⟨p,b⟩ := row_per hw a
  obtain ⟨p',b'⟩ := row_per hw' a
  apply g.1 p p' b b'
  · intro i hi ht
    unfold rowP;congr 2;funext t
    unfold blockSeq;apply e <;> have := t.isLt <;> have v : (t.val:ℤ) < r-1 := by omega
    · nlinarith
    · nlinarith
  intro i hi ht
  unfold rowW;apply e <;> nlinarith

def rowRule (G : GameFn) (r : ℤ) (p : Lab) (w : SeqB) : Bool := by
  classical
  exact decide (∃ a : ℤ, At p r a 0 ∧ tr (-a) (rowC G r w a) = true)
lemma row_spec (h : Least p r) (v : At p r a i) (G : GameFn) (w : SeqB) :
    rowRule G r (sh p i) (sh w i) = tr (i-a) (rowC G r w a) := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold rowRule;rw [decide_eq_true_eq]
  have m : At (sh p i) r (a-i) 0 := by
    obtain ⟨e,f,g⟩ := v
    exact ⟨by rw [sh_sh,basepoint_sh,show i+(a-i)=a by omega];exact e,by omega,by omega⟩
  constructor
  · rintro ⟨t,e,f⟩
    rw [(h.sh i).atUnique e m, row_sh,show i+(a-i)=a by omega,neg_sub] at f
    exact f
  intro f
  exact ⟨a-i,m,by rw [row_sh,show i+(a-i)=a by omega,neg_sub];exact f⟩

end CircleDB
end

noncomputable section
namespace CircleDB
open Function

variable {q r s a i j : ℤ} {p : Lab} {w : SeqB} {G : GameFn}

lemma row_def (h : Least p r) (hr : r%2=1)
    (u : Defect (fun t => rowRule G r (sh p t) (sh w t)) i) :
    sh p i = basepoint p ∧ rowC G r w (i-r) = rowC G r w i := by
  obtain ⟨a,v⟩ := h.atExists i
  simp only [Defect] at u
  rw [row_spec h v] at u
  have e : a=i := by
    obtain ⟨f,g,b⟩ := v
    by_contra! n
    have t : At p r a (i-1) := ⟨f,by omega,by omega⟩
    rw [row_spec h t,show i-1-a=i-a-1 by omega,tr_prev] at u
    simp at u
  subst a
  have rp := h.1
  have j : At p r (i-r) (i-1) := by
    have m : sh p (i-r)=sh p i := by
      symm;apply sh_eq_iff.mpr;rw [show i-r-i= -r by omega]
      exact h.per.neg
    exact ⟨m.trans v.1,by omega,by omega⟩
  rw [row_spec h j,sub_self,tr_zero,show i-1-(i-r)=r-1 by omega,
    tr_par (j:=0) (by omega),tr_zero] at u
  exact ⟨v.1,u⟩

lemma rows_echo (h : Least p r) (hr : r%2=1) (g : Game s G) (hw : Periodic w (s*r)) :
    let C := fun i => rowRule G r (sh p i) (sh w i)
    Echo p C ∧ Echo w C := by
  intro C
  have ded : ∀ ⦃i j⦄, Defect C i → Defect C j → Periodic p (j-i) ∧ Periodic w (j-i) := by
    intro i j ti tj
    obtain ⟨hi,ei⟩ := row_def h hr ti
    obtain ⟨hj,ej⟩ := row_def h hr tj
    have per := sh_eq_iff.mp (hi.trans hj.symm)
    refine ⟨per,?_⟩
    obtain ⟨x,hx⟩ := (h.2 _).mp per
    obtain ⟨u,v⟩ := row_per hw i
    obtain ⟨f,g'⟩ := g.2 u v
    let D := fun n => G (sh (rowP r w i) n) (sh (rowW r w i) n)
    have a : Defect D 0 := by
      unfold Defect D
      rw [← row_shift G,← row_shift G,show i+(0-1)*r=i-r by ring,zero_mul,add_zero]
      exact ei
    have b : Defect D x := by
      have l : i+x*r=j := by linarith
      unfold Defect D
      rw [← row_shift G,← row_shift G,show i+(x-1)*r=j-r by linarith,l]
      exact ej
    rw [hx,mul_comm,← sub_zero x]
    exact from_rows h.1 (f a b) (g' a b)
  exact ⟨fun _ _ a b => (ded a b).1,fun _ _ a b => (ded a b).2⟩

lemma split_odd (h : 0 < q) (ho : q%2=1) (hr : 1 < r) (d : r ∣ q) :
    let s := q/r
    q = s*r ∧ 0 < s ∧ s < q ∧ s%2=1 ∧ r%2=1 := by
  intro s
  have e : q = s*r := (Int.ediv_mul_cancel d).symm
  have hp : 0 < s := by
    by_contra! l;linarith [mul_nonpos_of_nonpos_of_nonneg l (show 0 ≤ r by omega)]
  have f : s < q := by nlinarith
  rw [e,Int.mul_emod] at ho
  have t : s%2=0 ∨ s%2=1 := by omega
  have u : r%2=0 ∨ r%2=1 := by omega
  refine ⟨e,hp,f,?_⟩
  rcases t with t|t <;> rcases u with u|u <;> simp [t,u] at ho ⊢

lemma full_rule (h : 0 < q) (ho : q%2=1) {L : SeqB → Bool} (l : Loop q L)
    (ih : ∀ s, 0 < s → s < q → s%2=1 → ∃ G, Game s G) : ∃ G, Full q G := by
  classical
  have ex : ∀ s, ∃ G, 0 < s → s < q → s%2=1 → Game s G := by
    intro s
    by_cases u : 0 < s ∧ s < q ∧ s%2=1
    · obtain ⟨G,g⟩ := ih s u.1 u.2.1 u.2.2
      exact ⟨G,fun _ _ _ => g⟩
    exact ⟨fun _ _ => true,by grind⟩
  choose G g using ex
  let F : GameFn := fun p w => if periodLen p = 1 then L w
    else rowRule (G (q/periodLen p)) (periodLen p) p w
  refine ⟨F,?_,?_⟩
  · intro p w w' hp hw hw' ev
    obtain ⟨r,u⟩ := small_period h hp
    change Least p r at u
    unfold F
    rw [u.val]
    by_cases eq : r=1
    · rw [if_pos eq, if_pos eq];exact l.1 hw hw' ev
    rw [if_neg eq,if_neg eq]
    have rp := u.1
    obtain ⟨e,z,t,b,-⟩ := split_odd h ho (by omega : 1 < r) ((u.2 q).mp hp)
    obtain ⟨a,j⟩ := u.atExists 0
    have f := row_local (g (q/r) z t b) rp j.2.1 j.2.2 (w:=w) (w' := w') (by rwa [← e])
      (by rwa [← e]) (by rwa [← e])
    have jw := row_spec u j (G (q/r)) w
    have jw' := row_spec u j (G (q/r)) w'
    rw [f,sh0,sh0] at jw
    rw [sh0,sh0] at jw'
    exact jw.trans jw'.symm
  intro p w hp hw
  obtain ⟨r,u⟩ := small_period h hp
  change Least p r at u
  have v : ∀ i, periodLen (sh p i) = r := fun i => (u.sh i).val
  by_cases eq : r=1
  · simp only [F,v,eq,ite_true]
    exact ⟨fun i j _ _ => (u.2 _).mpr (by rw [eq];exact one_dvd _),l.2 hw⟩
  simp only [F,v,if_neg eq]
  have rp := u.1
  obtain ⟨e,z,t,b,c⟩ := split_odd h ho (by omega : 1 < r) ((u.2 q).mp hp)
  exact rows_echo u c (g (q/r) z t b) (by rwa [← e])

end CircleDB
end

/- Resolving the auxiliary game. Rotate a weighted sum along the orbit; the missing
letter does not affect the imaginary part. Vanishing sums use the shorter game. -/
noncomputable section
namespace CircleDB
open Real Function Finset

def angle (q i : ℤ) := (i:ℝ) * π / (q:ℝ)
lemma angle_add (q i j : ℤ) : angle q (i+j) = angle q i + angle q j := by
  unfold angle;push_cast;ring
lemma angle_turn {q : ℤ} (h : 0 < q) (i : ℤ) : angle q (i+q) = angle q i + π := by
  rw [angle_add]; congr 1
  unfold angle
  have hp : (0:ℝ) < ↑q := by exact_mod_cast h
  field_simp
lemma angle_mono {q : ℤ} (h : 0 < q) : StrictMono (angle q) := by
  intro i j e
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast e) pi_pos)
    (by exact_mod_cast h)

def rotate (a : ℝ) : V →+ V where
  toFun v := (dp v (uv a), det (uv a) v)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
@[simp] lemma rot_zero {a : ℝ} {x : V} : rotate a x = 0 ↔ x=0 := by
  constructor
  · intro h;by_contra! g
    have e := congrArg Prod.fst h
    have f := congrArg Prod.snd h
    change dp x (uv a) = 0 at e
    change det (uv a) x = 0 at f
    have t := unit_coord x a
    rw [e,f] at t
    linarith [sz_pos g]
  exact fun g => by simp [g]

def flipV (i : ℤ) : V →+ V where
  toFun := vr i
  map_zero' := by simp [vr]
  map_add' x y := by unfold vr; split <;> simp [add_comm]
def weights (q : ℤ) (p : Lab) (j : ℤ) : V :=
  (p j) • vr j (uv (angle q j))
def mu (q : ℤ) (p : Lab) : V := ∑ j ∈ range q.toNat, weights q p j

variable {q : ℤ} {p p' : Lab}
lemma weights_per (h : q%2=1) (hq : 0 < q) (hp : Periodic p q) : Periodic (weights q p) q := by
  intro j
  unfold weights
  rw [hp,angle_turn hq,uv_pi]
  unfold vr;split_ifs <;> first | omega | rfl | simp

lemma sum_periodic {M : Type} [AddCommGroup M] {v : ℤ → M} (hq : 0 < q)
    (hv : Periodic v q) (i : ℤ) :
    ∑ j ∈ range q.toNat, v (i + ↑j) = ∑ j ∈ range q.toNat, v ↑j := by
  let s := fun t => ∑ j ∈ range q.toNat, v (t + ↑j)
  have step : ∀ i, s (i+1) = s i := by
    intro i
    have e := Finset.sum_range_succ (fun n : ℕ => v (i + ↑n)) q.toNat
    rw [Finset.sum_range_succ',Int.toNat_of_nonneg hq.le,hv] at e
    change ∑ j ∈ range q.toNat, v (i+1 + ↑j) = _
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,← add_assoc,
      add_right_comm i _ (1:ℤ),add_left_inj] using e
  simpa [s] using const_step step i 0

lemma wshift (q i : ℤ) (p : Lab) (j : ℤ) :
    rotate (angle q i) (weights q p (i+j)) = flipV i (weights q (sh p i) j) := by
  have t : rotate (angle q i) (uv (angle q (i+j))) = uv (angle q j) := by
    change (dp _ _, det _ _) = _
    rw [dp_flip,dp_uv,dt_uv,angle_add,add_sub_cancel_left]
    rfl
  unfold weights sh
  rw [map_nsmul,map_nsmul]
  have h : ∀ x, flipV i x = vr i x := fun _ => rfl
  rw [h]
  unfold vr
  split_ifs <;> first | omega | simp [t]
lemma mu_shift (h : q%2=1) (hq : 0 < q) (hp : Periodic p q) (i : ℤ) :
    rotate (angle q i) (mu q p) = vr i (mu q (sh p i)) := by
  change _ = flipV i _
  unfold mu
  rw [← sum_periodic hq (weights_per h hq hp) i,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ => wshift _ _ _ _)

lemma mu_visible (hq : 0 < q) (e : Seen (q-1) p p') :
    mu q p + ((p' 0 : ℝ),0) = mu q p' + ((p 0 : ℝ),0) := by
  have a : q.toNat = (q.toNat-1)+1 := by omega
  have z (v : Lab) : weights q v 0 = ((v 0 : ℝ),0) := by
    ext <;> simp [weights,vr,uv,angle,nsmul_eq_mul]
  unfold mu
  rw [a,Finset.sum_range_succ',Finset.sum_range_succ',Nat.cast_zero,z,z]
  have eq : ∑ j ∈ range (q.toNat-1), weights q p ↑(j+1) =
      ∑ j ∈ range (q.toNat-1), weights q p' ↑(j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    unfold weights; rw [e _ (by omega) (by omega)]
  rw [eq]; abel
lemma score_seen (hq : 0 < q) (e : Seen (q-1) p p') : (mu q p).2 = (mu q p').2 := by
  simpa using congrArg Prod.snd (mu_visible hq e)
lemma mu_known (hq : 0 < q) (hp : Periodic p q) (hp' : Periodic p' q)
    (e : Seen (q-1) p p') (z : mu q p = 0) (z' : mu q p' = 0) : p=p' := by
  have eq := congrArg Prod.fst (mu_visible hq e)
  simp [z,z'] at eq
  apply per_ext hq hp hp'
  intro t ht h
  by_cases g : t=0
  · subst t; exact eq.symm
  exact e _ (by omega) (by omega)

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q : ℤ} {p : Lab} {w : SeqB} {G : GameFn}

def select (q : ℤ) (G : GameFn) (p : Lab) (w : SeqB) : Bool := by
  classical
  exact if 0 < (mu q p).2 then true else if (mu q p).2 < 0 then false else
    decide (∃ r : Lab, Periodic r q ∧ Seen (q-1) p r ∧ mu q r = 0 ∧ G r w = true)
lemma select_zero (hq : 0 < q) (hp : Periodic p q) (z : mu q p = 0) (G : GameFn) (w : SeqB) :
    select q G p w = G p w := by
  classical
  unfold select
  apply Bool.eq_iff_iff.mpr
  rw [z]
  simp only [Prod.snd_zero,lt_self_iff_false,if_false,decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr,e,m,t⟩
    rwa [mu_known hq hp hr e z m]
  exact fun t => ⟨p,hp,fun _ _ _ => rfl,z,t⟩

lemma select_loc (hq : 0 < q) (f : Full q G) {p' : Lab} {w' : SeqB}
    (hw : Periodic w q) (hw' : Periodic w' q) (hp : Seen (q-1) p p') (hb : Seen (q-2) w w') :
    select q G p w = select q G p' w' := by
  classical
  unfold select
  rw [score_seen hq hp]
  split
  · rfl
  split
  · rfl
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨r,t,e,z,h⟩
    exact ⟨r,t,fun i a b => (hp i a b).symm.trans (e i a b),z,(f.1 t hw hw' hb).symm.trans h⟩
  rintro ⟨r,t,e,z,h⟩
  exact ⟨r,t,fun i a b => (hp i a b).trans (e i a b),z,(f.1 t hw hw' hb).trans h⟩

lemma select_signed (q : ℤ) (G : GameFn) (p : Lab) (w : SeqB) :
    Signed (select q G p w) (mu q p).2 := by
  unfold select
  split
  · simpa [Signed] using (show 0 < (mu q p).2 from by assumption).le
  split
  · simpa [Signed] using (show (mu q p).2 < 0 from by assumption).le
  unfold Signed;split <;> linarith

lemma game_exists (hq : 0 < q) (ho : q%2=1) (g : Full q G) : Game q (select q G) := by
  refine ⟨fun _ _ _ _ _ _ hw hw' hp hb => select_loc hq g hw hw' hp hb,?_⟩
  intro p w hp hw
  by_cases z : mu q p = 0
  · have t : ∀ i, mu q (sh p i) = 0 := by
      intro i
      have e := mu_shift ho hq hp i
      rw [z,map_zero] at e
      unfold vr at e;split at e <;> simpa using e.symm
    have a : ∀ i, select q G (sh p i) (sh w i) = G (sh p i) (sh w i) :=
      fun i => select_zero hq (sh_per hp i) (t i) _ _
    simp only [a]
    exact g.2 hp hw
  let C := fun i => select q G (sh p i) (sh w i)
  have hC : Periodic C q := fun i => by unfold C;rw [sh_same hp,sh_same hw]
  have o : One (twist C) q := by
    apply one_arc (anti_twist ho hC) (angle_mono hq) (angle_turn hq) z
    intro i _
    have e := congrArg Prod.snd (mu_shift ho hq hp i)
    change det (uv (angle q i)) (mu q p) = _ at e
    rw [e];unfold twist C tr vr
    split
    · exact select_signed _ _ _ _
    exact signed_flip.mpr (select_signed _ _ _ _)
  exact ⟨echo_one hq hp hC o,echo_one hq hw hC o⟩

lemma aux_games {q : ℤ} (hq : 0 < q) (ho : q%2=1)
    (loop : ∀ s, 0 < s → s ≤ q → s%2=1 → ∃ C, Loop s C) :
    ∃ G, Game q G := by
  obtain ⟨C,l⟩ := loop q hq le_rfl ho
  have ih : ∀ s, 0 < s → s < q → s%2=1 → ∃ G, Game s G :=
    fun s hs ht h => aux_games hs h (fun t a b c => loop t a (b.trans ht.le) c)
  obtain ⟨G,g⟩ := full_rule hq ho l ih
  exact ⟨_,game_exists hq ho g⟩
termination_by q.toNat
decreasing_by omega
end CircleDB
end

/- List the rises at which the next rise is at odd distance. These active marks
are cyclically ordered and change parity at each step. -/
noncomputable section
namespace CircleDB
open Function Finset

abbrev Marks := ℤ → ℤ
def Rise (w : SeqB) (i : ℤ) := w i = false ∧ w (i+1) = true
def Gap (w : SeqB) (a b : ℤ) :=
  Rise w a ∧ Rise w b ∧ a < b ∧ ∀ t, Rise w t → a < t → b ≤ t
def Act (w : SeqB) (a : ℤ) := ∃ b, Gap w a b ∧ a%2 ≠ b%2
def Listed (w : SeqB) (A : Marks) := StrictMono A ∧ ∀ a, Act w a ↔ ∃ i, A i = a
def Wrap (q k : ℤ) (A : Marks) := ∀ i, A (i+k) = A i + q

variable {q i j a b c t : ℤ} {w : SeqB} {A : Marks}
lemma get_first {P : ℤ → Prop} (h : P b) (l : a ≤ b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ P y ∧ ∀ t, P t → a ≤ t → y ≤ t := by
  classical
  let D := (Icc a b).filter P
  have hb : b ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨l, le_rfl⟩,h⟩
  have hn : D.Nonempty := ⟨b,hb⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp (min'_mem D hn)
  obtain ⟨e,f⟩ := mem_Icc.mp ht
  refine ⟨_,e,f,hp,?_⟩
  intro t pt ht
  by_cases u : t ≤ b
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,u⟩,pt⟩)
  exact f.trans (le_of_not_ge u)

lemma get_last {P : ℤ → Prop} (h : P a) (l : a ≤ b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ P y ∧ ∀ t, P t → t ≤ b → t ≤ y := by
  classical
  let D := (Icc a b).filter P
  have ha : a ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,l⟩,h⟩
  have hn : D.Nonempty := ⟨a,ha⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp (max'_mem D hn)
  obtain ⟨e,f⟩ := mem_Icc.mp ht
  refine ⟨_,e,f,hp,?_⟩
  intro t pt ht
  by_cases u : a ≤ t
  · exact le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨u,ht⟩,pt⟩)
  exact (le_of_not_ge u).trans e

lemma Rise.sep (h : Rise w a) (h' : Rise w b) (g : a < b) : a+2 ≤ b := by
  by_contra! z
  have e : b=a+1 := by omega
  exact Bool.false_ne_true (h'.1.symm.trans (e.symm ▸ h.2))
lemma Act.rise (h : Act w a) : Rise w a := by obtain ⟨_,g,-⟩ := h;exact g.1
lemma Act.sep (h : Act w a) (h' : Rise w b) (g : a < b) : a+3 ≤ b := by
  obtain ⟨y,v,p⟩ := h
  have e := v.1.sep v.2.1 v.2.2.1
  have t := v.2.2.2 b h' g
  omega
lemma rise_add (hp : Periodic w q) (a : ℤ) : Rise w (a+q) ↔ Rise w a := by
  simp [Rise,add_right_comm a q 1,hp a,hp (a+1)]
lemma act_move (hp : Periodic w q) (h : Act w a) : Act w (a+q) := by
  obtain ⟨b,g,v⟩ := h
  refine ⟨b+q,⟨(rise_add hp _).mpr g.1,(rise_add hp _).mpr g.2.1,
    by have := g.2.2.1;omega,?_⟩,by omega⟩
  intro t u p
  have e : Rise w (t-q) := by apply (rise_add hp _).mp;simpa
  have f := g.2.2.2 _ e (by omega);omega
lemma act_add (hp : Periodic w q) (a : ℤ) : Act w (a+q) ↔ Act w a :=
  ⟨fun e => by simpa using act_move hp.neg e,act_move hp⟩

lemma even_chain (ha : Rise w a) (hb : Rise w b) (h : a ≤ b)
    (u : ∀ t, a ≤ t → t < b → ¬ Act w t) : a%2=b%2 := by
  by_contra n
  obtain ⟨t,f,g,⟨p,p'⟩,m⟩ := get_first (P:=fun i => Rise w i ∧ a%2 ≠ i%2) ⟨hb, n⟩ h
  obtain ⟨s,v,l,r,M⟩ := get_last ha (show a ≤ t-1 by omega)
  have d : a%2=s%2 := by
    by_contra x;have := m s ⟨r,x⟩ v;omega
  apply u s v (by omega)
  refine ⟨t,⟨r,p,by omega,?_⟩,by omega⟩
  intro i ri hsi; by_contra! x;have := M i ri (by omega);omega

lemma next_parity (ha : Act w a) (hb : Rise w b) (h : a < b)
    (u : ∀ t, a < t → t < b → ¬ Act w t) : a%2 ≠ b%2 := by
  obtain ⟨t,g,p⟩ := ha
  have e := even_chain g.2.1 hb (g.2.2.2 _ hb h)
    (fun i hi => u i (g.2.2.1.trans_le hi))
  omega

lemma act_exists (hp : Periodic w q) (hq : 0 < q) (ho : q%2=1) (a : ℤ) (ha : Rise w a) :
    ∃ i, Act w i := by
  by_contra! no
  have e := even_chain ha ((rise_add hp _).mpr ha) (by omega) (fun t _ _ => no t)
  omega

lemma listed_exists (hp : Periodic w q) (hq : 0 < q) (h : ∃ a, Act w a) :
    ∃ A, Listed w A := by
  classical
  let W := {i // Act w i}
  have : Nonempty W := by obtain ⟨x,e⟩ := h; exact ⟨x,e⟩
  have : NoMaxOrder W := ⟨fun i => ⟨⟨i.1+q,act_move hp i.2⟩, show i.1 < i.1+q by omega⟩⟩
  have : NoMinOrder W := ⟨fun i => ⟨⟨i.1+ -q,act_move hp.neg i.2⟩, show i.1+ -q < i.1 by omega⟩⟩
  let _ : SuccOrder W := LinearLocallyFiniteOrder.succOrder W
  let _ : PredOrder W := LinearLocallyFiniteOrder.predOrder W
  let F : ℤ ≃o W := orderIsoIntOfLinearSuccPredArch.symm
  exact ⟨fun i => (F i).1, fun _ _ h => F.strictMono h,fun a =>
    ⟨fun t => ⟨F.symm ⟨a,t⟩,by simp⟩,by rintro ⟨i,rfl⟩;exact (F i).2⟩⟩

lemma Listed.active (h : Listed w A) (i : ℤ) : Act w (A i) := (h.2 _).mpr ⟨_,rfl⟩
lemma Listed.between (h : Listed w A) (l : A i < t) (r : t < A (i+1)) : ¬Act w t := by
  intro e
  obtain ⟨j,rfl⟩ := (h.2 _).mp e
  have := h.1.lt_iff_lt.mp l
  have := h.1.lt_iff_lt.mp r
  omega
lemma Listed.gap (h : Listed w A) (i : ℤ) : A i+3 ≤ A (i+1) :=
  (h.active i).sep (h.active _).rise (h.1 (by omega))
lemma Listed.par (h : Listed w A) (i : ℤ) : A i%2 ≠ A (i+1)%2 :=
  next_parity (h.active i) (h.active _).rise (h.1 (by omega)) (fun _ => h.between)

lemma Listed.wrap (h : Listed w A) (hp : Periodic w q) (hq : 0 < q) (ho : q%2=1) :
    ∃ k : ℤ, Wrap q k A ∧ 0 < k ∧ k%2=1 ∧ 3*k ≤ q := by
  obtain ⟨k,v⟩ := (h.2 _).mp (act_move hp (h.active 0))
  have step (i : ℤ) : A (i+1+k) = A (i+1)+q ↔ A (i+k) = A i+q := by
    rw [show i+1+k=i+k+1 by omega]
    have s := h.gap (i+k)
    have t := h.gap i
    constructor
    · intro e
      rcases lt_trichotomy (A (i+k)) (A i+q) with a|a|a
      · exact (h.between a (by omega) (act_move hp (h.active i))).elim
      · exact a
      exact (h.between (i:=i) (t:=A (i+k)+ -q) (by omega) (by omega)
        (act_move hp.neg (h.active _))).elim
    intro e
    rcases lt_trichotomy (A (i+k+1)) (A (i+1)+q) with a|a|a
    · exact (h.between (i:=i) (t:=A (i+k+1)+ -q) (by omega) (by omega)
        (act_move hp.neg (h.active _))).elim
    · exact a
    exact (h.between (i:=i+k) (by omega) a (act_move hp (h.active (i+1)))).elim
  have w : Wrap q k A := by
    intro i;have e := const_step (w:=fun j => A (j+k) = A j+q) (fun t => propext (step t)) i 0
    rw [e];simpa
  have u := h.1.lt_iff_lt.mp (show A 0 < A k by omega)
  have b : ∀ i : ℤ, 0 ≤ i → (A i-A 0)%2 = i%2 ∧ 3*i ≤ A i-A 0 := by
    intro i hi
    induction i,hi using Int.leInduction with
    | base => simp
    | succ i _ ih => have := h.gap i;have := h.par i;omega
  exact ⟨k,w,u,by have := b k u.le;omega,by have := b k u.le;omega⟩

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q m i j a b c d : ℤ} {A Y : Marks} {v w : SeqB}

lemma locate (h : StrictMono A) (s : ℤ) : ∃ i, A i < s ∧ s ≤ A (i+1) := by
  have g (i j : ℤ) (hij : i ≤ j) : A i + (j-i) ≤ A j := by
    induction j,hij using Int.leInduction with
    | base => simp
    | succ j _ ih => have := h (show j < j+1 by omega);omega
  let b := max 0 (s-A 0)
  let a := min 0 (s-A 0-1)
  have p := g a 0 (min_le_left _ _)
  have t := g 0 b (le_max_left _ _)
  obtain ⟨i,_,l,z,u⟩ := get_last (P:=fun x => A x < s) (a:=a) (b:=b)
    (by dsimp [a] at *;omega) (by dsimp [a,b];omega)
  refine ⟨i,z,?_⟩
  by_contra! he
  have e := h (show i < i+1 by omega)
  have q : i+1 ≤ b := by
    by_contra! x
    have f : i=b := by omega
    subst i
    dsimp [b] at *
    omega
  have := u (i+1) he q;omega

def code (w : SeqB) (a b : ℤ) : ℕ :=
  Encodable.encode (List.ofFn (fun j : Fin (b-a-1).toNat => w (a+j.val)))
lemma code_eq (h : b-a=d-c) (e : ∀ t, a ≤ t → t ≤ b-2 → w t = v (c+(t-a))) :
    code w a b = code v c d := by
  unfold code;congr 1;rw [h]
  congr 1;funext j
  have z := j.isLt
  rw [e _ (by omega) (by omega),show c+(a+j.val-a)=c+j.val by omega]
lemma code_decode (l : a < b) (l' : c < d) (e : code w a b = code v c d) :
    b-a=d-c ∧ ∀ t, a ≤ t → t ≤ b-2 → w t = v (c+(t-a)) := by
  have p := Encodable.encode_injective e
  have t := congrArg List.length p
  simp only [List.length_ofFn] at t
  have s : b-a=d-c := by omega
  rw [s] at p
  refine ⟨s,?_⟩
  intro x ha hb
  have j : (x-a).toNat < (d-c-1).toNat := by omega
  have k := congrArg (fun l : List Bool => l[(x-a).toNat]?) p
  simpa [List.getElem?_ofFn, show (x-a).toNat < (d-c).toNat - 1 by omega,show ((x-a).toNat : ℤ)=x-a by omega] using k

def labels (A : Marks) (w : SeqB) (i : ℤ) := code w (A i) (A (i+1))
def trail (A : Marks) (w : SeqB) (i : ℤ) := w (A (i+1)-1)
lemma marks_per (h : Wrap q m A) (hp : Periodic w q) :
    Periodic (labels A w) m ∧ Periodic (trail A w) m := by
  constructor
  · intro i;unfold labels
    rw [show i+m+1=i+1+m by omega,h,h]
    apply code_eq (by omega)
    intro t _ _
    rw [show A i+(t-(A i+q))=t-q by omega,hp.sub_eq]
  intro i;unfold trail
  rw [show i+m+1=i+1+m by omega,h,show A (i+1)+q-1=A (i+1)-1+q by omega,hp]

lemma marks_decode (h : StrictMono A) (l : Periodic (labels A w) (j-i))
    (t : Periodic (trail A w) (j-i)) :
    Periodic w (A j-A i) := by
  have e (u : ℤ) := code_decode (h (show u+(j-i)<u+(j-i)+1 by omega))
    (h (show u < u+1 by omega)) (w:=w) (v:=w) (l u)
  have shift (u : ℤ) : A (u+(j-i)) = A u + (A j-A i) := by
    have s : ∀ u, A (u+1+(j-i))-A (u+1) = A (u+(j-i))-A u := by
      intro u;rw [show u+1+(j-i)=u+(j-i)+1 by omega];have := (e u).1;omega
    have g := const_step (w:=fun u => A (u+(j-i))-A u) s u i
    rw [show i+(j-i)=j by omega] at g;omega
  intro x
  obtain ⟨u,a,b⟩ := locate h (x+1)
  by_cases z : x=A (u+1)-1
  · have f := t u
    unfold trail at f
    rw [show u+(j-i)+1=u+1+(j-i) by omega,shift,show A (u+1)+(A j-A i)-1=x+(A j-A i) by omega,← z] at f
    exact f
  have f := (e u).2 (x+(A j-A i)) (by rw [shift];omega)
    (by rw [show u+(j-i)+1=u+1+(j-i) by omega,shift];omega)
  rwa [show A u+(x+(A j-A i)-A (u+(j-i)))=x by rw [shift];omega] at f

def letterC (G : GameFn) (A : Marks) (w : SeqB) (i : ℤ) :=
  G (sh (labels A w) i) (sh (trail A w) i)
lemma letter_echo {G : GameFn} (g : Game m G) (h : Listed w A)
    (u : Wrap q m A) (hp : Periodic w q)
    (x : Defect (letterC G A w) i) (y : Defect (letterC G A w) j) :
    Periodic w (A j-A i) := by
  obtain ⟨p,t⟩ := marks_per u hp
  exact marks_decode h.1 ((g.2 p t).1 x y) ((g.2 p t).2 x y)

end CircleDB
end

/- Visibility and translation covariance. The value on a visible list uses only
letters within the window, allowing for uncertainty at the right endpoint. -/
noncomputable section
namespace CircleDB
open Function Real
abbrev Aux := ℤ → GameFn
abbrev Mask := ℤ → Prop
def ray (q : ℤ) (A : Marks) (i : ℤ) := angle q (A i)

def Shifted (A Y : Marks) (r d i j : ℤ) :=
  ∀ t, i ≤ t → t ≤ j → Y (t+r) = A t+d
variable {A Y : Marks} {r d i j q : ℤ} {k : ℕ} {T U : Table}

lemma rot_ray (q d t : ℤ) :
    rotate (angle q d) (uv (angle q (t+d))) = uv (angle q t) := by
  change (dp _ _,det _ _) = _
  rw [dp_flip,dp_uv,dt_uv,angle_add,add_sub_cancel_right]
  rfl
lemma rot_sz (a : ℝ) (v : V) : sz (rotate a v) = sz v := by
  change dp v (uv a) * dp v (uv a) + det (uv a) v * det (uv a) v = _
  simpa [pow_two] using unit_coord v a
lemma rot_inj (a : ℝ) : Injective (rotate a) := by
  intro v w e
  exact sub_eq_zero.mp ((rot_zero (a:=a)).mp (by rw [map_sub,e,sub_self]))
lemma os_cov (q : ℤ) (h : Shifted A Y r d i (i+2*k)) :
    rotate (angle q d) (os (ray q Y) (i+r) k) = os (ray q A) i k := by
  induction k with
  | zero => simp only [os,ray,h i le_rfl (by omega),rot_ray]
  | succ k ih =>
    rw [os,os,map_add,map_sub,ih (fun t a b => h t a (by omega))]
    unfold ray
    rw [show i+r+2*k+1=i+2*k+1+r by omega,show i+r+2*k+2=i+2*k+2+r by omega,
      h _ (by omega) (by omega), h _ (by omega) (by omega),rot_ray,rot_ray]

lemma es_cov (q : ℤ) (h : Shifted A Y r d i (i+2*k+1)) :
    rotate (angle q d) (es (ray q Y) (i+r) k) = es (ray q A) i k := by
  rw [es,es,map_sub,os_cov q (fun t a b => h t a (by omega))]
  unfold ray;rw [show i+r+2*k+1=i+2*k+1+r by omega,h _ (by omega) (by omega),rot_ray]

lemma col_cov (q : ℤ) (h : Shifted A Y r d i (i+2*k+1))
    (ht : ∀ j l, i ≤ j → j+2*(l:ℕ)+1 ≤ i+2*k+1 → U (j+r) l = T j l) :
    col (ray q Y) U (i+r) k = col (ray q A) T i k := by
  have u := congrArg sz (es_cov q h)
  rw [rot_sz] at u
  induction k generalizing i with
  | zero =>
    rw [col,col,ht _ _ le_rfl le_rfl]
    unfold raw;rw [u]
  | succ k ih =>
    have sub (j : ℤ) (l : i ≤ j) (b : j ≤ i+1) :
        col (ray q Y) U (j+r) k = col (ray q A) T j k := by
      have s : Shifted A Y r d j (j+2*k+1) := fun t a c => h t (by omega) (by omega)
      apply ih s (fun t l' a c => ht t l' (by omega) (by omega))
      simpa only [rot_sz] using congrArg sz (es_cov q s)
    have f := os_cov q (k:=k+1) (i:=i) (fun t a b => h t a (by omega))
    have p := rot_zero (a:=angle q d) (x:=os (ray q Y) (i+r) (k+1))
    rw [f] at p
    rw [col,col,show i+r+1=i+1+r by omega,sub i le_rfl (by omega),
      sub (i+1) (by omega) le_rfl,ht _ _ le_rfl le_rfl]
    unfold chooseSign raw
    simp only [ne_eq,p,u]

def sizeK (k : ℕ) : ℤ := 2*↑(k+1)+1

structure Phantom (q : ℤ) (A : Marks) (i : ℤ) (k : ℕ) (z : ℤ) : Prop where
  lo : A (i+2*k+1) < z
  hi : z < A i+q
  vec : es (ray q A) i k = -uv (angle q z)

def MatchBits (w v : SeqB) (D : Mask) (l z δ : ℤ) :=
  ∀ t, l ≤ t → t ≤ z-2 → D t → w t = v (t+δ)

structure Witness (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (D : Mask)
    (i : ℤ) (k : ℕ) (z : ℤ) where
  ph : Phantom q A i k z
  v : SeqB
  Y : Marks
  a : ℤ
  δ : ℤ
  pv : Periodic v q
  list : Listed v Y
  wrap : Wrap q (sizeK k) Y
  start : Y a = z-q+δ
  aligned : ∀ t, i ≤ t → t ≤ i+2*k+1 → Y (a+1+(t-i)) = A t+δ
  bits : MatchBits w v D (A i) z δ
  out : letterC (G (sizeK k)) Y v a = true

def hints (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (D : Mask) (i : ℤ) (k : ℕ) : Bool := by
  classical
  exact decide (∃ z, Nonempty (Witness q G A w D i k z))
def right (R : ℤ) : Mask := fun t => t ≤ R
def allBits : Mask := fun _ => True
def value (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (D : Mask) :=
  col (ray q A) (hints q G A w D)

variable {G : Aux} {w v : SeqB} {D E : Mask} {z : ℤ}
lemma hit : hints q G A w D i k = true ↔ ∃ z, Nonempty (Witness q G A w D i k z) := by
  classical
  unfold hints;rw [decide_eq_true_eq]
lemma Witness.transfer (W : Witness q G A w D i k z)
    (h : Shifted A Y r d i (i+2*k+1))
    (e : ∀ t, A i ≤ t → E (t+d) → D t ∧ w t = v (t+d)) :
    Nonempty (Witness q G Y v E (i+r) k (z+d)) := by
  have f := h i le_rfl (by omega)
  have b := h (i+2*k+1) (by omega) le_rfl
  have ph : Phantom q Y (i+r) k (z+d) := by
    refine ⟨?_,?_,?_⟩
    · rw [show i+r+2*k+1=i+2*k+1+r by omega,b];have := W.ph.lo;omega
    · rw [f];have := W.ph.hi;omega
    apply rot_inj (angle q d)
    rw [es_cov q h,map_neg,rot_ray,W.ph.vec]
  refine ⟨⟨ph,W.v,W.Y,W.a,W.δ-d,W.pv,W.list,W.wrap,?_,?_,?_,W.out⟩⟩
  · rw [W.start];omega
  · intro t l u
    rw [show W.a+1+(t-(i+r)) = W.a+1+(t-r-i) by omega,
      W.aligned (t-r) (by omega) (by omega)]
    have g := h (t-r) (by omega) (by omega);rw [sub_add_cancel] at g
    omega
  intro t l u he
  rw [f] at l
  have n := e (t-d) (by omega) (by simpa)
  rw [sub_add_cancel] at n
  rw [← n.2,W.bits _ (by omega) (by omega) n.1,show t-d+W.δ = t+(W.δ-d) by omega]

end CircleDB
end

noncomputable section
namespace CircleDB
open Real Function
variable {G : Aux} {w v : SeqB} {D E : Mask} {i j r d z q R : ℤ} {k : ℕ} {A Y : Marks}

lemma val_cov (h : Shifted A Y r d i (i+2*k+1))
    (mono : ∀ t, i ≤ t → t ≤ i+2*k+1 → A i ≤ A t)
    (e : ∀ t, A i ≤ t → (D t ↔ E (t+d)) ∧ (D t → w t = v (t+d))) (G : Aux) :
    value q G Y v E (i+r) k = value q G A w D i k := by
  apply col_cov q h
  intro j l hj hl
  apply Bool.eq_iff_iff.mpr
  rw [hit,hit]
  constructor
  · rintro ⟨u,⟨W⟩⟩
    have f : Shifted Y A (-r) (-d) (j+r) (j+r+2*l+1) := by
      intro t a b
      have p := h (t-r) (by omega) (by omega)
      rw [sub_add_cancel] at p
      rw [← sub_eq_add_neg,← sub_eq_add_neg];omega
    have a := W.transfer (v:=w) (E:=D) f (by
      intro t a b
      rw [h j hj (by omega)] at a
      have p := e (t+ -d) (by have := mono j hj (by omega);omega)
      rw [show t+ -d+d=t by omega] at p
      exact ⟨p.1.mp b,(p.2 b).symm⟩)
    rw [add_neg_cancel_right] at a
    exact ⟨_,a⟩
  rintro ⟨u,⟨W⟩⟩
  have f : Shifted A Y r d j (j+2*l+1) := fun t a b => h t (by omega) (by omega)
  exact ⟨u+d,W.transfer f (fun t a b =>
    let p := e t ((mono j hj (by omega)).trans a)
    ⟨p.1.mpr b,p.2 (p.1.mpr b)⟩)⟩

lemma ray_wrap (hq : 0 < q) (h : Wrap q (sizeK k) A) : Round (ray q A) k := by
  intro i
  change angle q (A (i+sizeK k)) = _
  rw [h,angle_turn hq];rfl
lemma ray_strict (hq : 0 < q) (h : StrictMono A) : StrictMono (ray q A) :=
  (angle_mono hq).comp h

def refColor (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) :=
  bases (ray q A) (hints q G A w allBits) k
lemma val_per (h : Wrap q d A) (ha : StrictMono A) (hp : Periodic w q) (G : Aux) (k : ℕ) :
    Periodic (refColor q G A w k) d := by
  intro i
  change value q G A w allBits (i+d+1) k = value q G A w allBits (i+1) k
  rw [show i+d+1=i+1+d by omega]
  exact val_cov (d:=q) (fun t _ _ => h t) (fun _ a _ => ha.monotone a)
    (fun t _ => ⟨Iff.rfl,fun _ => (hp t).symm⟩) G

lemma val_eq (h : ∀ t, i ≤ t → t ≤ i+2*k+1 → A t = Y t)
    (ha : ∀ t, i ≤ t → t ≤ i+2*k+1 → A i ≤ A t) (q : ℤ) (G : Aux) (w : SeqB) (D : Mask) :
    value q G A w D i k = value q G Y w D i k := by
  symm
  simpa using val_cov (q:=q) (r:=0) (d:=0) (Y:=Y) (w:=w) (v:=w) (D:=D) (E:=D)
    (by intro t a b;simpa using (h t a b).symm) ha (by simp) G

lemma Witness.change (W : Witness q G A w D i k z)
    (f : ∀ t, A i ≤ t → t ≤ z-2 → E t → D t) :
    Nonempty (Witness q G A w E i k z) :=
  ⟨{ W with bits := fun t a b e => W.bits t a b (f t a b e) }⟩

lemma hint_dec (f : ∀ t, E t → D t) (h : hints q G A w D i k = true) :
    hints q G A w E i k = true := by
  obtain ⟨z,⟨W⟩⟩ := hit.mp h
  exact hit.mpr ⟨z,W.change (fun t _ _ => f t)⟩

lemma hint_unknown (h : hints q G A w (right R) i k ≠ hints q G A w allBits i k) :
    ∃ z, R+2 < z ∧ Nonempty (Witness q G A w (right R) i k z) := by
  have f : hints q G A w allBits i k ≠ true :=
    fun e => h ((hint_dec (fun _ _ => trivial) e).trans e.symm)
  have t : hints q G A w (right R) i k = true := by grind
  obtain ⟨z,⟨W⟩⟩ := hit.mp t
  refine ⟨z,?_,⟨W⟩⟩
  by_contra! u
  exact f (hit.mpr ⟨z,W.change (by unfold right;intros;omega)⟩)

lemma phase_uni {a b : ℤ} (hq : 0 < q) (g : b-q < a) (g' : a < b+q)
    (e : uv (angle q a) = uv (angle q b)) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have t := dt_pos (angle_mono hq h) (by rw [← angle_turn hq]; apply angle_mono hq;omega)
    rw [e,dt_self] at t;linarith
  · exact h
  have t := dt_pos (angle_mono hq h) (by rw [← angle_turn hq]; apply angle_mono hq;omega)
  rw [e,dt_self] at t;linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real

structure Ready (q : ℤ) (A : Marks) (w : SeqB) (R i j : ℤ) : Prop where
  inc : ∀ t u, i ≤ t → t < u → u ≤ j → A t < A u
  rise : ∀ t, i ≤ t → t ≤ j → Rise w (A t)
  active : ∀ t, i ≤ t → t < j → Act w (A t)
  bound : A j < R
  span : A j < A i+q

variable {A Y : Marks} {i j b u t q r d z R : ℤ} {w v : SeqB} {G : Aux} {k : ℕ}
lemma Ready.le (h : Ready q A w R i j) (l : i ≤ b) (e : b ≤ t) (p : t ≤ j) : A b ≤ A t := by
  rcases e.eq_or_lt with rfl|s
  · exact le_rfl
  exact (h.inc _ _ l s p).le
lemma Ready.sub (h : Ready q A w R i j) (a : i ≤ b) (c : b ≤ t) (e : t ≤ j) :
    Ready q A w R b t := by
  have l := h.le a c e
  have m := h.le le_rfl a (by omega)
  have n := h.le (by omega) e le_rfl
  exact ⟨fun _ _ l x v => h.inc _ _ (a.trans l) x (v.trans e),
    fun _ l x => h.rise _ (a.trans l) (x.trans e),
    fun _ l x => h.active _ (a.trans l) (x.trans_le e),n.trans_lt h.bound,
    by have := h.span;omega⟩

lemma act_lit (h : Act w b) (m : Rise w u) (e : b < u)
    (p : ∀ x, b ≤ x → x ≤ u+1 → w x = v (x+d)) : Act v (b+d) := by
  obtain ⟨c,g,t⟩ := h
  have bc := g.2.2.1
  have cu := g.2.2.2 _ m e
  have f (x : ℤ) (l : b ≤ x) (a : x ≤ u) : Rise w x ↔ Rise v (x+d) := by
    unfold Rise
    rw [p x l (by omega),p (x+1) (by omega) (by omega),show x+1+d=x+d+1 by omega]
  refine ⟨c+d,⟨(f b le_rfl e.le).mp g.1,(f c bc.le cu).mp g.2.1,by omega,?_⟩,by omega⟩
  intro y a l
  by_contra! e'
  have h' := (f (y-d) (by omega) (by omega)).mpr (by simpa)
  have := g.2.2.2 _ h' (by omega)
  omega

lemma hint_ahead (h : Ready q A w R i j) (e : i+2*k+1+2 ≤ j) (G : Aux) :
    hints q G A w (right R) i k = hints q G A w allBits i k := by
  by_contra! n
  obtain ⟨z,hz,⟨W⟩⟩ := hint_unknown n
  let b := i+2*k+1
  change b+2 ≤ j at e
  have ib : i < b := by dsimp [b];omega
  have a := h.inc b (b+1) (by omega) (by omega) (by omega)
  have g := h.inc (b+1) (b+2) (by omega) (by omega) (by omega)
  have l := h.le (by omega) e le_rfl
  have r := h.bound
  have y := h.inc i b le_rfl ib (by omega)
  have x := act_lit (d:=W.δ) (v:=W.v) (h.active (b+1) (by omega) (by omega))
    (h.rise (b+2) (by omega) e) g (fun t u v =>
      W.bits _ (by omega) (by omega) (by unfold right;omega))
  have f := W.aligned b ib.le le_rfl
  have t := W.wrap W.a
  rw [W.start] at t
  apply W.list.between (i:=W.a+1+(b-i)) _ _ x
  · omega
  · rw [show W.a+1+(b-i)+1=W.a+sizeK k by dsimp [b,sizeK];omega,t]
    omega

lemma norm_before {a b z : ℝ} (hb : a < b) (hz : b < z) (h : z < a+π) :
    sz (uv a + uv z - uv b) < 1 := by
  apply near_inside hb hz h _ _ _
  · simp
  · simp
  intro e
  have f := dt_pos (hb.trans hz) h
  have t := congrArg (det (uv a)) e
  simp at t
  linarith
lemma norm_after {a b z : ℝ} (hb : a < b) (hπ : b < a+π) (hz : a+π < z)
    (he : z < b+π) : 1 < sz (uv a + uv z - uv b) := by
  have eq : uv z = -uv (z-π) := by
    simpa only [sub_add_cancel] using uv_pi (z-π)
  rw [eq,← sub_eq_add_neg,dist_uv,dp_sub',dp_uv,dp_uv]
  have p := cosine_drop (by linarith : 0 ≤ b-(z-π)) (by linarith : b-a ≤ π)
    (by linarith : b-(z-π) < b-a)
  linarith [sz_nn (uv a - uv (z-π))]

lemma phantom_fit {a b d z : ℝ} {s : Bool} {p : V} (had : a < d) (hdb : d < b)
    (hb : b < a+π) (hz : b < z) (he : z < b+π) (hp : p=uv a+uv z)
    (hn : p ≠ 0) (g : Good a d p s) (t : Bool) :
    raw t (p-uv b) = s := by
  have l := (g.2 hn).1
  rw [hp] at l ⊢
  rcases lt_trichotomy z (a+π) with f|f|f
  · have e := dt_pos ((had.trans hdb).trans hz) f
    rw [raw,if_pos (norm_before (had.trans hdb) hz f)]
    cases s <;> simp at l ⊢
    linarith
  · rw [hp,f,uv_pi,add_neg_cancel] at hn
    contradiction
  have e := dt_pos f (by linarith : z < a+π+π)
  rw [uv_pi,dt_neg'] at e
  have p' := norm_after (had.trans hdb) hb f he
  rw [raw,if_neg (by linarith),if_pos p']
  cases s <;> simp at l ⊢
  linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Real Function
variable {A Y : Marks} {i j q R : ℤ} {w : SeqB} {G : Aux} {k : ℕ}
    {f : ℤ → ℝ} {T U : Table} {s t : Bool}

def outer (f : ℤ → ℝ) (T : Table) (i : ℤ) : ℕ → Bool → Bool
| 0,t => raw t (es f i 0)
| k+1,t => chooseSign (col f T i k) (col f T (i+1) k) (os f i (k+1)) t (es f i (k+1))
lemma outer_id (f : ℤ → ℝ) (T : Table) (i : ℤ) (k : ℕ) :
    outer f T i k (T i k) = col f T i k := by cases k <;> rfl
lemma outer_changed (h : outer f T i k s ≠ outer f T i k t) :
    outer f T i k s = s ∧ outer f T i k t = t ∧ s ≠ t := by
  cases k <;> simp only [outer] at h ⊢
  · unfold raw at h ⊢;split_ifs at * <;> simp_all
  unfold chooseSign raw at h ⊢;split_ifs at * <;> simp_all

lemma b_eq {a b c : Bool} (h : a ≠ c) (g : b ≠ c) : a=b := by
  cases a <;> cases b <;> cases c <;> simp_all
lemma middle_absorb (hq : 0 < q) (h : Ready q A w R i (i+2*↑(k+1)+1))
    (l : col (ray q A) U i k = col (ray q A) T i k)
    (n : col (ray q A) U (i+1) k ≠ col (ray q A) T (i+1) k)
    {z : ℤ} (hz : R+2 < z) (v : Phantom q A (i+1) k z) :
    col (ray q A) U i (k+1) = outer (ray q A) T i (k+1) (U i (k+1)) := by
  rw [col,outer,l]
  let d := i+2*↑(k+1)
  let b := d+1
  have ht : i+1+2*k+1=d := by dsimp [d];omega
  have hd : i < d := by dsimp [d];omega
  have hb : d < b := by dsimp [b];omega
  have g := h.inc i d le_rfl hd hb.le
  have a := h.inc d b hd.le hb le_rfl
  have hb' : A b < A i + q := h.span
  have r := h.bound
  have u := v.hi
  have e := h.inc (i+1) d (by omega) (by dsimp [d];omega) hb.le
  have q' : A b < z := by change A b < R at r;omega
  have d' : z < A b + q := by omega
  have span : ray q A b < ray q A i+π := by
    unfold ray; rw [← angle_turn hq];exact angle_mono hq hb'
  have ga := angle_mono hq g
  have ab := angle_mono hq a
  have p : os (ray q A) i (k+1) = uv (ray q A i)+uv (angle q z) := by
    rw [os_first,v.vec,sub_neg_eq_add]
  by_cases hn : os (ray q A) i (k+1) = 0
  · simp [chooseSign,hn]
  have gt : Good (ray q A i) (ray q A d) (os (ray q A) i (k+1)) (col (ray q A) T i k) := by
    have hh : Inc (ray q A) i d :=
      fun t u a b c => angle_mono hq (h.inc t u a b (c.trans hb.le))
    have he : ray q A d < ray q A i+π := lt_trans ab span
    by_cases e : col (ray q A) T i k = col (ray q A) T (i+1) k
    · rw [e];exact good hh he e
    have m : col (ray q A) U i k = col (ray q A) U (i+1) k := l.trans (b_eq e n)
    rw [← l,m];exact good hh he m
  have f := phantom_fit (a:=ray q A i) (d:=ray q A d) (b:=ray q A b)
    ga ab span (angle_mono hq q') (by unfold ray; rw [← angle_turn hq];exact angle_mono hq d') p hn gt
    (U i (k+1))
  change raw _ (es (ray q A) i (k+1)) = _ at f
  simp [chooseSign,f]

lemma reduce_top (hq : 0 < q) (h : Ready q A w R i (i+2*k+1)) (G : Aux) :
    value q G A w (right R) i k =
      outer (ray q A) (hints q G A w allBits) i k (hints q G A w (right R) i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hl := ih (i:=i) (h.sub le_rfl (by omega) (by omega))
    rw [hint_ahead h (by omega) G,outer_id] at hl
    have hm := ih (i:=i+1) (h.sub (by omega) (by omega) (by omega))
    unfold value at hl hm ⊢
    let U := hints q G A w (right R)
    let T := hints q G A w allBits
    by_cases n : col (ray q A) U (i+1) k = col (ray q A) T (i+1) k
    · unfold U T at n
      rw [col,outer,hl,n]
    have f : U (i+1) k ≠ T (i+1) k := by
      intro e
      unfold U T at e
      rw [e,outer_id] at hm; exact n hm
    obtain ⟨z,hz,⟨W⟩⟩ := hint_unknown f
    exact middle_absorb hq h hl n hz W.ph

lemma val_changed (hq : 0 < q) (h : Ready q A w R i (i+2*k+1))
    (n : value q G A w (right R) i k ≠ value q G A w allBits i k) :
    value q G A w (right R) i k = true ∧ value q G A w allBits i k = false ∧
    ∃ z, R+2 < z ∧ Phantom q A i k z := by
  rw [reduce_top hq h G] at n
  unfold value at n
  rw [← outer_id (ray q A) (hints q G A w allBits)] at n
  obtain ⟨a,b,c⟩ := outer_changed n
  obtain ⟨z,hz,⟨W⟩⟩ := hint_unknown c
  have d := hit.mpr (show ∃ z, Nonempty (Witness q G A w (right R) i k z) from ⟨z,⟨W⟩⟩)
  rw [reduce_top hq h G,a]
  unfold value
  rw [← outer_id (ray q A) (hints q G A w allBits),b]
  exact ⟨d,by grind,z,hz,W.ph⟩

lemma val_mono (hq : 0 < q) (h : Ready q A w R i (i+2*k+1)) (G : Aux)
    {S : ℤ} (hr : R ≤ S) (hs : value q G A w (right S) i k = true) :
    value q G A w (right R) i k = true := by
  have h' : Ready q A w S i (i+2*k+1) := {h with bound := h.bound.trans_le hr}
  rw [reduce_top hq h G]
  rw [reduce_top hq h' G] at hs
  by_contra! n
  obtain ⟨a,b,c⟩ := outer_changed (show _ ≠ outer (ray q A) (hints q G A w allBits) i k
    (hints q G A w (right S) i k) from fun x => n (x.trans hs))
  exact n (a.trans (hint_dec (D:=right S) (fun _ (e : _ ≤ R) => e.trans hr) (b.symm.trans hs)))

end CircleDB
end

/- Base signs for a full turn with one active mark omitted. Compare the actual
sign to the reference sign, including the zero alternating-sum case. -/
noncomputable section
namespace CircleDB
open Function Real
variable {A Y : Marks} {i j q R : ℤ} {w : SeqB} {G : Aux} {k : ℕ}
  {f : ℤ → ℝ} {T U : Table}

def firstC (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (i : ℤ) :=
  value q G A w (right (A i + q - 2)) (i+1) k
def firstT (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) : Table :=
  fun j l => if l=k then hints q G A w (right (A (j-1)+q-2)) j k else hints q G A w allBits j l

lemma cut_col (h : ∀ j l, l ≤ k → T j l = U j l) (i : ℤ) :
    col f T i k = col f U i k := by
  induction k generalizing i with
  | zero => rw [col,col,h _ _ le_rfl]
  | succ k ih =>
    have e := ih (fun j l t => h j l (by omega))
    rw [col,col,e i,e (i+1),h _ _ le_rfl]

lemma ready_base (l : Listed w A) (a : Wrap q (sizeK k) A) (i : ℤ)
    (v : A i+q-2 ≤ R) : Ready q A w R (i+1) (i+1+2*k+1) := by
  have t := l.gap (i+1+2*k+1)
  rw [show i+1+2*k+1+1=i+sizeK k by unfold sizeK;omega,a] at t
  have g := l.gap i
  exact ⟨fun _ _ _ h _ => l.1 h,fun _ _ _ => (l.active _).rise,fun _ _ _ => l.active _,
    by omega,by omega⟩

lemma first_eq (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A) (G : Aux) :
    firstC q G A w k = bases (ray q A) (firstT q G A w k) k := by
  funext i
  unfold firstC bases
  rw [reduce_top hq (ready_base l a i le_rfl)]
  cases k with
  | zero => simp only [outer,col,firstT,if_true,add_sub_cancel_right]
  | succ k =>
    have eq : ∀ j, col (ray q A) (firstT q G A w (k+1)) j k =
        col (ray q A) (hints q G A w allBits) j k := by
      intro j;apply cut_col; intro t u h;unfold firstT;rw [if_neg (by omega)]
    rw [col,outer,eq,eq]
    simp [firstT]

lemma first_per (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q) (G : Aux) :
    Periodic (firstC q G A w k) (sizeK k) := by
  intro i
  unfold firstC
  rw [a,show i+sizeK k+1=i+1+sizeK k by omega]
  apply val_cov (d:=q) (fun t _ _ => a t) (fun _ h _ => l.1.monotone h)
  intro t _
  unfold right
  exact ⟨by omega,fun _ => (hp t).symm⟩

lemma base_slide (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : A i+q-2 ≤ R)
    (u : value q G A w (right R) (i+1) k ≠ firstC q G A w k i) :
    firstC q G A w k i = true ∧ refColor q G A w k i = false ∧
    value q G A w (right R) (i+1) k = false := by
  have h₀ := ready_base l a i le_rfl
  have e : value q G A w (right R) (i+1) k = false := by
    apply Bool.eq_false_iff.mpr
    intro g;exact u (g.trans (val_mono hq h₀ G h g).symm)
  rw [e] at u
  have f := Bool.eq_true_of_not_eq_false (Ne.symm u)
  have n : value q G A w (right R) (i+1) k = refColor q G A w k i := by
    by_contra t
    exact Bool.false_ne_true (e.symm.trans (val_changed hq (ready_base l a i h) t).1)
  exact ⟨f,n.symm.trans e,e⟩

lemma base_stable (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : A i+q-2 ≤ R)
    (u : firstC q G A w k i = refColor q G A w k i) :
    value q G A w (right R) (i+1) k = firstC q G A w k i := by
  by_contra n
  obtain ⟨x,y,-⟩ := base_slide hq l a h n
  exact Bool.false_ne_true (y.symm.trans (u.symm.trans x))

lemma base_free (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k i ≠ refColor q G A w k i) :
    firstC q G A w k i = true ∧ refColor q G A w k i = false ∧
    ∃ z, A i+q < z ∧ z < A (i+1)+q ∧
      os (ray q A) i (k+1) = uv (ray q A i)+uv (angle q z) := by
  obtain ⟨x,y,z,h,f⟩ := val_changed hq (ready_base l a i le_rfl) n
  exact ⟨x,y,z,by omega,f.hi,by rw [os_first,f.vec,sub_neg_eq_add]⟩

lemma base_det (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k i ≠ refColor q G A w k i) :
    det (uv (ray q A i)) (os (ray q A) i (k+1)) < 0 ∧
    0 < det (os (ray q A) (i+1) (k+1)) (uv (ray q A (i+1+2*↑(k+1)))) := by
  obtain ⟨-, -,z,lo,hi,e⟩ := base_free hq l a n
  have g : A (i+1) < A i+q := by rw [← a i];apply l.1;unfold sizeK;omega
  have d := dt_pos (angle_mono hq lo) (by rw [← angle_turn hq];apply angle_mono hq;omega)
  rw [angle_turn hq,uv_pi,dt_neg'] at d
  have w := ray_wrap hq a
  rw [round_step w,e,show i+1+2*↑(k+1)=i+sizeK k by unfold sizeK;omega]
  have ww : ray q A (i+sizeK k) = ray q A i + π := w i
  rw [ww,uv_pi]
  change 0 < -det (uv (ray q A i)) (uv (angle q z)) at d
  simp only [dt_add,dt_add',dt_neg',dt_neg,dt_self]
  rw [det_flip (uv (angle q z))]
  constructor <;> linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q : ℤ} {w : SeqB} {G : Aux} {k : ℕ}
  {f : ℤ → ℝ} {T : Table}

lemma free_left (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k (i+1) ≠ refColor q G A w k (i+1)) :
    firstC q G A w k i = false ∧ refColor q G A w k i = false := by
  have z := (base_free hq l a n).1
  have t := (base_det hq l a n).1
  have r : firstC q G A w k i = false := by
    by_contra! g
    have e := Bool.eq_true_of_not_eq_false g
    have ne : os (ray q A) (i+1) (k+1) ≠ 0 := by intro h;rw [h,dt_zero] at t;linarith
    rw [first_eq hq l a G] at z e
    have p := (round_cone (T:=firstT q G A w k) (ray_wrap hq a) (ray_strict hq l.1)
      (i+1) ne (by rw [turn_iff,add_sub_cancel_right,e,z])).1
    rw [z,if_pos rfl] at p
    linarith
  refine ⟨r,?_⟩
  by_cases h : firstC q G A w k i = refColor q G A w k i
  · exact h.symm.trans r
  exact (Bool.false_ne_true (r.symm.trans (base_free hq l a h).1)).elim

lemma free_right (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k i ≠ refColor q G A w k i) :
    firstC q G A w k (i+1) = true ∧ refColor q G A w k (i+1) = true := by
  have z := (base_free hq l a n).2.1
  have t := (base_det hq l a n).2
  have r : refColor q G A w k (i+1) = true := by
    by_contra! g
    have e := Bool.eq_false_iff.mpr g
    have ne : os (ray q A) (i+1) (k+1) ≠ 0 := by intro h;rw [h,dt_zero'] at t;linarith
    unfold refColor at z e
    have p := (round_cone (T:=hints q G A w allBits) (ray_wrap hq a) (ray_strict hq l.1)
      (i+1) ne (by rw [turn_iff,add_sub_cancel_right,e,z])).2
    rw [e,if_neg (by decide),dt_neg'] at p
    linarith
  refine ⟨?_,r⟩
  by_cases h : firstC q G A w k (i+1) = refColor q G A w k (i+1)
  · exact h.trans r
  exact (base_free hq l a h).1

lemma zero_all (h : Round f k) (z : os f 0 (k+1) = 0) (i : ℤ) :
    os f i (k+1) = 0 := by rw [round_phase h,z];unfold vr;split <;> simp

lemma zero_child {a b y z t : ℝ} {x : V} {s : Bool} (hab : a < b) (hy : b < y) (hz : y < z)
    (ht : z < t) (hπ : t < a+π) (v : x = -(uv y+uv t-uv z)) (h : Safe a b x s) :
    s = true := by
  have n : sz x < 1 := by rw [v,sz_neg];apply norm_before hz ht;linarith
  cases s
  · obtain ⟨u,r⟩ := safe_no h n
    rw [v,dt_neg,dt_sub,dt_add] at r
    have p := dt_dec u.le hy (by linarith)
    have f := dt_dec (by linarith : a+π/2 ≤ z) ht hπ.le
    linarith
  rfl

lemma zero_children (h : Round f (k+1)) (z : os f 0 (k+1+1) = 0)
    (l : StrictMono f) (T : Table) (i : ℤ) : col f T i k = true := by
  let y := i+2*k+2
  let b := i+2*k+1
  have hy := l (show b < y by dsimp [b,y];omega)
  have hz := l (show y < y+1 by omega)
  have ht := l (show y+1 < y+2 by omega)
  have hπ : f (y+2) < f i+π := by rw [← h i]; apply l;dsimp [y];omega
  have m := safe (k:=k) (i:=i) T (f:=f) (fun _ _ _ h _ => l h) (by
    change f b < _;linarith)
  apply zero_child (l (show i < b by dsimp [b];omega)) hy hz ht hπ _ m
  have e := zero_all h z i
  rw [os,os_last,show i+2*↑(k+1)+1=y+1 by dsimp [y];omega,
    show i+2*↑(k+1)+2=y+2 by dsimp [y];omega] at e
  rw [eq_neg_iff_add_eq_zero]
  exact (show es f i k + (uv (f y) + uv (f (y+2)) - uv (f (y+1))) =
    es f i k + uv (f y) - uv (f (y+1)) + uv (f (y+2)) by abel).trans e

lemma zero_color (h : Round f k) (z : os f 0 (k+1) = 0)
    (l : StrictMono f) (T : Table) (i : ℤ) :
    col f T i k = T i k := by
  have u : es f i k = -uv (f (i+2*k+2)) := by
    have e := zero_all h z i
    rw [os_last] at e
    exact eq_neg_of_add_eq_zero_left e
  have r : sz (es f i k) = 1 := by rw [u,sz_neg,sz_uv]
  cases k with
  | zero => exact raw_eq r
  | succ k =>
    have g := zero_children h z l T
    have n : os f i (k+1) ≠ 0 := by
      intro e
      rw [es,e,zero_sub] at u
      have t := dt_pos (l (show i+2*k.succ+1 < i+2*k.succ+2 by omega))
        (by rw [← h (i+2*k.succ+1)];apply l;omega)
      rw [neg_inj.mp u,dt_self] at t;linarith
    rw [col,g,g,chooseSign,if_pos ⟨rfl,n⟩,raw_eq r]
end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q : ℤ} {w : SeqB} {G : Aux} {k : ℕ} {D : Mask}

lemma true_hint (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (h : letterC (G (sizeK k)) A w i = true)
    (ph : Phantom q A (i+1) k (A i+q)) :
    hints q G A w D (i+1) k = true := by
  refine hit.mpr ⟨A i+q,⟨⟨ph,w,A,i,0,hp,l,a,by omega,?_,?_,h⟩⟩⟩
  · intro t _ _;rw [show i+1+(t-(i+1))=t by omega,add_zero]
  intro t _ _ _;rw [add_zero]

lemma witness_letter (W : Witness q G A w D (i+1) k (A i+q))
    (g : Game (sizeK k) (G (sizeK k)))
    (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (h : ∀ t, t ≤ A i+q-2 → D t) :
    letterC (G (sizeK k)) A w i = true := by
  have e (j : ℤ) (x : 1 ≤ j) (y : j ≤ sizeK k) :
      W.Y (W.a + j) = A (i+j)+W.δ := by
    by_cases z : j=sizeK k
    · rw [z,W.wrap,a,W.start];omega
    have b := W.aligned (i+j) (by omega) (by unfold sizeK at *;omega)
    rwa [show W.a+1+(i+j-(i+1))=W.a+j by omega] at b
  obtain ⟨p,t⟩ := marks_per a hp
  obtain ⟨p',t'⟩ := marks_per W.wrap W.pv
  rw [← W.out]
  apply g.1 (sh_per p i) (sh_per p' W.a) (sh_per t i) (sh_per t' W.a)
  · intro j x y
    unfold sh labels
    rw [show W.a+j+1=W.a+(j+1) by omega,e _ x (by omega),e _ (by omega) (by omega),
      show i+j+1=i+(j+1) by omega]
    apply code_eq (by omega)
    intro u v t
    have f := l.1.monotone (show i+1 ≤ i+j by omega)
    have b := l.1.monotone (show i+(j+1) ≤ i+sizeK k by omega)
    rw [a] at b
    rw [W.bits _ (by omega) (by omega) (h _ (by omega))]
    congr 1;omega
  intro j x y
  unfold sh trail
  rw [show W.a+j+1=W.a+(j+1) by omega,e _ (by omega) (by omega),
    show i+j+1=i+(j+1) by omega]
  have f := l.1 (show i+1 < i+(j+1) by omega)
  have b := l.1 (show i+(j+1) < i+sizeK k by omega)
  rw [a] at b
  rw [W.bits _ (by omega) (by omega) (h _ (by omega))]
  congr 1;omega

lemma zero_hint (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (g : Game (sizeK k) (G (sizeK k))) (z : os (ray q A) 0 (k+1) = 0)
    (h : ∀ t, t ≤ A i+q-2 → D t) :
    hints q G A w D (i+1) k = letterC (G (sizeK k)) A w i := by
  have p := zero_all (ray_wrap hq a) z (i+1)
  rw [os_last,show i+1+2*k+2=i+sizeK k by unfold sizeK;omega] at p
  have e := eq_neg_of_add_eq_zero_left p
  have vv : ray q A (i+sizeK k) = angle q (A i+q) := by rw [ray,a]
  rw [vv] at e
  apply Bool.eq_iff_iff.mpr
  have lo := l.1 (show i+1+2*k+1 < i+sizeK k by unfold sizeK;omega)
  have hi := l.1 (show i+1 < i+sizeK k by unfold sizeK;omega)
  have t := l.1 (show i < i+1 by omega)
  have t' := l.1 (show i < i+1+2*k+1 by omega)
  rw [a] at lo hi
  constructor
  · intro b
    obtain ⟨y,⟨W⟩⟩ := hit.mp b
    have y' := phase_uni hq (a:=y) (b:=A i+q) (by have := W.ph.lo;omega)
      (by have := W.ph.hi;omega) (neg_inj.mp (W.ph.vec.symm.trans e))
    subst y
    exact witness_letter W g l a hp h
  intro b
  exact true_hint l a hp b ⟨lo,by omega,e⟩

lemma zero_values (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (g : Game (sizeK k) (G (sizeK k))) (z : os (ray q A) 0 (k+1) = 0)
    (i : ℤ) : firstC q G A w k i = letterC (G (sizeK k)) A w i ∧
    refColor q G A w k i = letterC (G (sizeK k)) A w i := by
  rw [first_eq hq l a G]
  unfold refColor bases
  rw [zero_color (ray_wrap hq a) z (ray_strict hq l.1),
    zero_color (ray_wrap hq a) z (ray_strict hq l.1)]
  simp only [firstT,ite_true,add_sub_cancel_right]
  exact ⟨zero_hint hq l a hp g z (fun _ u => u),zero_hint hq l a hp g z (fun _ _ => trivial)⟩

end CircleDB
end

/- Appending the last visible rise. Control how a sign can change at this extra point. -/
noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q R t z : ℤ} {w : SeqB} {G : Aux} {k : ℕ} {l m s : Bool}

def attach (A : Marks) (i : ℤ) (k : ℕ) (t : ℤ) : Marks :=
  fun j => if j=i+sizeK k+1 then t else A j
def extC (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (i R t : ℤ) :=
  value q G (attach A i k t) w (right R) (i+1) (k+1)
def Longer (q : ℤ) (A : Marks) (w : SeqB) (i R t : ℤ) :=
  A i+q < t ∧ t < A (i+1)+q ∧ t < R ∧ Rise w t

lemma attach_old {j : ℤ} (p : j ≤ i+sizeK k) : attach A i k t j = A j := by
  unfold attach;rw [if_neg (by omega)]
lemma attach_new (A : Marks) (i : ℤ) (k : ℕ) (t : ℤ) :
    attach A i k t (i+sizeK k+1) = t := by simp [attach]

lemma ready_more (l : Listed w A) (a : Wrap q (sizeK k) A) (h : Longer q A w i R t) :
    Ready q (attach A i k t) w R (i+1) (i+1+2*↑(k+1)+1) := by
  rw [show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega]
  obtain ⟨u,v,x,y⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b c p e z
    rw [attach_old (by omega)]
    rcases z.eq_or_lt with rfl|r
    · rw [attach_new];have g := l.1.monotone (show b ≤ i+sizeK k by omega); rw [a] at g;omega
    rw [attach_old (by omega)];exact l.1 e
  · intro b p e
    rcases e.eq_or_lt with rfl|r
    · rw [attach_new];exact y
    rw [attach_old (by omega)];exact (l.active _).rise
  · intro b p e;rw [attach_old (by omega)];exact l.active _
  · rw [attach_new];exact x
  rw [attach_new,attach_old (by unfold sizeK;omega)]
  exact v

lemma os_attach (q : ℤ) (A : Marks) (i : ℤ) (k : ℕ) (t : ℤ) :
    os (ray q (attach A i k t)) (i+1) (k+1) = os (ray q A) (i+1) (k+1) := by
  have v : Shifted A (attach A i k t) 0 0 (i+1) (i+1+2*↑(k+1)) := by
    intro u _ b;rw [add_zero,add_zero,attach_old (by unfold sizeK;omega)]
  have z (v : V) : rotate (angle q 0) v = v := by ext <;> simp [angle,rotate,uv,dp,det]
  simpa only [z,add_zero] using os_cov q v

lemma ext_choice (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (G : Aux) :
    extC q G A w k i R t =
      chooseSign (refColor q G A w k i) (refColor q G A w k (i+1))
        (os (ray q A) (i+1) (k+1)) (hints q G (attach A i k t) w (right R) (i+1) (k+1))
        (os (ray q A) (i+1) (k+1)-uv (angle q t)) := by
  have e (j : ℤ) (f : j ≤ i+1+1) :
      value q G A w allBits j k = value q G (attach A i k t) w allBits j k := by
    apply val_eq _ (fun _ g _ => l.1.monotone g)
    intro b p u;exact (attach_old (by unfold sizeK;omega)).symm
  have v := e (i+1) (by omega)
  have u := e (i+1+1) le_rfl
  unfold value at v u
  unfold extC
  rw [reduce_top hq (ready_more l a h),outer,← v,← u,es,os_attach,
    show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega,show ray q (attach A i k t) (i+sizeK k+1)=angle q t by rw [ray,attach_new]]
  rfl

lemma ref_good (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (e : refColor q G A w k i = refColor q G A w k (i+1)) :
    Good (ray q A (i+1)) (ray q A (i+sizeK k)) (os (ray q A) (i+1) (k+1))
      (refColor q G A w k (i+1)) := by
  rw [show i+sizeK k=i+1+2*↑(k+1) by unfold sizeK;omega]
  apply good (fun _ _ _ h _ => ray_strict hq l.1 h) _ e
  rw [← ray_wrap hq a (i+1)]
  apply ray_strict hq l.1;omega

lemma ext_force (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (e : refColor q G A w k i ≠ refColor q G A w k (i+1)) :
    extC q G A w k i R t = refColor q G A w k i := by
  rw [ext_choice hq l a h];simp [chooseSign,e]
lemma ext_zero (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (G : Aux) (z : os (ray q A) 0 (k+1) = 0) :
    extC q G A w k i R t = refColor q G A w k i := by
  rw [ext_choice hq l a h];simp [chooseSign,zero_all (ray_wrap hq a) z]

lemma ext_next_free (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t)
    (n : firstC q G A w k (i+1) ≠ refColor q G A w k (i+1)) :
    extC q G A w k i R t = false := by
  obtain ⟨-, -,z,lo,hi,e⟩ := base_free hq l a n
  have g := (free_left hq l a n).2
  have f : A (i+1+1) ≤ A i+q := by rw [← a i];apply l.1.monotone;unfold sizeK;omega
  have p := h.1
  have r := h.2.1
  have d : 1 < sz (uv (ray q A (i+1))+uv (angle q z)-uv (angle q t)) := by
    apply norm_after
    · exact angle_mono hq (lt_trans (l.1 (by omega)) (lt_of_le_of_lt f p))
    · unfold ray;rw [← angle_turn hq];exact angle_mono hq r
    · unfold ray;rw [← angle_turn hq];exact angle_mono hq lo
    rw [← angle_turn hq];apply angle_mono hq;omega
  rw [ext_choice hq l a h,g,e]
  simp [chooseSign,raw,d,not_lt.mpr d.le]

end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q R S t u : ℤ} {w : SeqB} {G : Aux} {k : ℕ}

lemma extension_phantom (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t)
    (e : refColor q G A w k i = false) (b : refColor q G A w k (i+1) = false)
    (n : extC q G A w k i R t ≠ value q G (attach A i k t) w allBits (i+1) (k+1)) : False := by
  obtain ⟨-, -,z,hz,g⟩ := val_changed hq (ready_more l a h) n
  have r := ref_good hq l a (e.trans b.symm)
  rw [b] at r
  have p := g.vec
  rw [es,os_attach,show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega,
    show ray q (attach A i k t) (i+sizeK k+1) = angle q t by rw [ray,attach_new]] at p
  have tz : t < z := by have := h.2.2.1;omega
  have u : z < A (i+1)+q := by
    have m := g.hi;rw [attach_old (by unfold sizeK;omega)] at m;exact m
  have j : ray q A (i+1) < ray q A (i+sizeK k) := ray_strict hq l.1 (by unfold sizeK;omega)
  have y : ray q A (i+sizeK k) < angle q t := by rw [ray,a];exact angle_mono hq h.1
  have zt := dt_pos (angle_mono hq tz) (by
    rw [← angle_turn hq]; apply angle_mono hq
    have := (angle_mono hq).lt_iff_lt.mp (j.trans y);omega)
  have s : 0 < det (os (ray q A) (i+1) (k+1)) (uv (angle q t)) := by
    rw [sub_eq_iff_eq_add.mp p,dt_add',dt_neg',dt_self,det_flip (uv (angle q z))];linarith
  have ne : os (ray q A) (i+1) (k+1) ≠ 0 := by intro e;rw [e,dt_zero'] at s;linarith
  have c : InCone (ray q A (i+1)) (ray q A (i+sizeK k)) (-os (ray q A) (i+1) (k+1)) := r.2 ne
  have d := (c.widen le_rfl j y.le (by unfold ray; rw [← angle_turn hq];exact angle_mono hq h.2.1)).2
  rw [dt_neg'] at d;linarith

lemma extension_move (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (g : Longer q A w i S u) (hr : R ≤ S) (d : t ≤ u)
    (n : extC q G A w k i R t ≠ refColor q G A w k i) :
    extC q G A w k i S u = !refColor q G A w k (i+1) := by
  have e : refColor q G A w k i = refColor q G A w k (i+1) := by
    by_contra x;exact n (ext_force hq l a h x)
  rcases d.eq_or_lt with rfl|d
  · cases m : refColor q G A w k (i+1)
    · rw [m] at e
      have b : extC q G A w k i R t = value q G (attach A i k t) w allBits (i+1) (k+1) :=
        Classical.byContradiction (extension_phantom hq l a h e m)
      have c : extC q G A w k i S t = value q G (attach A i k t) w allBits (i+1) (k+1) :=
        Classical.byContradiction (extension_phantom hq l a g e m)
      rw [c,← b]
      rw [e] at n;exact Bool.eq_true_of_not_eq_false n
    · rw [m] at e
      rw [e] at n
      exact Bool.eq_false_iff.mpr (fun x => n (val_mono hq (ready_more l a h) G hr x))
  rw [ext_choice hq l a h] at n
  rw [ext_choice hq l a g]
  apply lerp (a:=ray q A (i+1)) (b:=ray q A (i+sizeK k)) _ _ _ (angle_mono hq d) _ n
  · exact fun e => ref_good hq l a e
  · apply ray_strict hq l.1;unfold sizeK;omega
  · rw [ray,a];exact angle_mono hq h.1
  unfold ray;rw [← angle_turn hq]; exact angle_mono hq g.2.1

lemma ext_tail (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (g : Longer q A w i S u) (hr : R ≤ S) (d : t ≤ u)
    (n : extC q G A w k i R t ≠ firstC q G A w k i) :
    extC q G A w k i S u = !firstC q G A w k (i+1) := by
  by_cases f : firstC q G A w k i = refColor q G A w k i
  · by_cases b : firstC q G A w k (i+1) = refColor q G A w k (i+1)
    · rw [b]
      exact extension_move hq l a h g hr d (f ▸ n)
    rw [ext_next_free hq l a g b,(base_free hq l a b).1];rfl
  have e := (base_free hq l a f).2.1
  obtain ⟨x,y⟩ := free_right hq l a f
  rw [ext_force hq l a g (G:=G) (by simp [e,y]),e,x]
  rfl

end CircleDB
end

/- Sweep the window across an interval between consecutive active marks. -/
noncomputable section
namespace CircleDB
open Function
variable {A : Marks} {B H F : SeqB} {s t i j q m : ℤ} {w : SeqB}

def Along (A : Marks) (B H : SeqB) :=
  ∀ i, H (A i+1) = B i ∧ ∀ s t, A i < s → s ≤ t → t ≤ A (i+1) →
    H s ≠ B i → H t = B (i+1)
def stepB (A : Marks) (F : SeqB) (i : ℤ) := tr (A (i+1)) (F i)
lemma step_def (l : Listed w A) :
    Turn (stepB A F) (i+1) ↔ Defect F (i+1) := by
  unfold Turn stepB Defect
  rw [add_sub_cancel_right,tr_diff (l.par (i+1)),← tr_not,ne_eq,tr_eq_iff]
  cases F i <;> cases F (i+1) <;> decide

lemma along_turn (a : Along A B H) (u : Turn H s) (is : A i+1 < s) (si : s ≤ A (i+1)+1) :
    H (s-1) = B i ∧ H s = B (i+1) ∧ Turn B (i+1) := by
  have step (b t : ℤ) (h : A i < b) (hb : b ≤ t) (ht : t ≤ A (i+1)+1) (n : H b ≠ B i) :
      H t = B (i+1) := by
    by_cases e : t=A (i+1)+1
    · rw [e];exact (a _).1
    exact (a i).2 b t h hb (by omega) n
  have e : H (s-1) = B i := by
    by_contra! n
    exact u ((step (s-1) (s-1) (by omega) le_rfl (by omega) n).trans
        (step (s-1) s (by omega) (by omega) si n).symm)
  have f : H s ≠ B i := fun g => u (e.trans g.symm)
  have g := step s s (by omega) le_rfl si f
  refine ⟨e,g,?_⟩
  unfold Turn;rw [add_sub_cancel_right]
  exact fun d => f (g.trans d.symm)

lemma along_unique (a : Along A B H) (u : Turn H s) (v : Turn H t)
    (h : A i+1 < s) (g : t ≤ A (i+1)+1) (e : s < t) : False := by
  obtain ⟨_,p,n⟩ := along_turn a u h (by omega)
  obtain ⟨q,_,_⟩ := along_turn a v (by omega) g
  unfold Turn at n
  rw [add_sub_cancel_right] at n
  exact n (q.symm.trans ((a i).2 s (t-1) (by omega) (by omega) (by omega)
    (fun f => n (f.symm.trans p))))

lemma along_one (l : Listed w A) (h : Wrap q m A) (hm : 0 < m)
    (a : Along A (stepB A F) H) (u : One (twist F) m) (p : Anti H q) :
    One H q := by
  intro s t st ts v x
  obtain ⟨i,b,c⟩ := locate l.1 (s-1)
  obtain ⟨j,d,e⟩ := locate l.1 (t-1)
  have ij : i ≤ j := by
    by_contra! g
    have := l.1.monotone (show j+1 ≤ i by omega);omega
  have ji : j ≤ i+m := by
    by_contra! f
    have y := l.1.monotone (show i+1+m ≤ j by omega)
    rw [h] at y;omega
  by_cases eq : i=j
  · subst j;exact along_unique a v x (i:=i) (by omega) (by omega) st
  by_cases r : j=i+m
  · exact along_unique a x (p.turn v) (i:=j) (by omega)
      (by rw [r,show i+m+1=i+1+m by omega,h];omega) ts
  have f := (along_turn a v (i:=i) (by omega) (by omega)).2.2
  have g := (along_turn a x (i:=j) (by omega) (by omega)).2.2
  exact u (i:=i+1) (j:=j+1) (by omega) (by omega)
    (turn_iff.mpr ((step_def l).mp f)) (turn_iff.mpr ((step_def l).mp g))

lemma fixed_turn (l : Listed w A)
    (f : ∀ i s, A i < s → s ≤ A (i+1) → H s = stepB A F i)
    (t : Turn H s) : ∃ i, s = A i+1 ∧ Defect F i := by
  obtain ⟨i,b,c⟩ := locate l.1 s
  have g := f _ _ b c
  have e : s=A i+1 := by
    by_contra! h
    exact t ((f i (s-1) (by omega) (by omega)).trans g.symm)
  refine ⟨i,e,?_⟩
  have v := l.1 (show i-1 < i by omega)
  have d := f (i-1) (s-1) (by omega) (by rw [sub_add_cancel];omega)
  have k : Turn (stepB A F) (i-1+1) := by
    rw [sub_add_cancel];unfold Turn;rw [← d,← g];exact t
  have a := (step_def l).mp k
  simpa using a

lemma fixed_echo {C : SeqB} (l : Listed w A)
    (f : ∀ i s, A i < s → s ≤ A (i+1) → twist C s = stepB A F i)
    (t : ∀ ⦃i j⦄, Defect F i → Defect F j → Periodic w (A j-A i)) : Echo w C := by
  intro i j x y
  obtain ⟨s,e,u⟩ := fixed_turn l f (turn_iff.mpr x)
  obtain ⟨r,g,v⟩ := fixed_turn l f (turn_iff.mpr y)
  rw [g,e,add_sub_add_right_eq_sub]
  exact t u v
end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {A : Marks} {i q R S : ℤ} {w C : SeqB} {G : Aux} {k : ℕ} {x y : Bool}

def View (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (i R : ℤ) (x : Bool) :=
  (x = value q G A w (right R) (i+1) k ∧ (∀ u, Rise w u → u < R → u ≤ A i+q)) ∨
  ∃ t, Longer q A w i R t ∧ (∀ u, Rise w u → u < R → u ≤ t) ∧ x = extC q G A w k i R t

lemma View.first (v : View q G A w k i (A i+q-2) x) : x=firstC q G A w k i := by
  rcases v with ⟨e,-⟩|⟨t,⟨l,-,u,-⟩,-⟩
  · exact e
  omega

lemma View.slide (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (b : A i+q-2 ≤ R) (r : R ≤ S)
    (v : View q G A w k i R x) (u : View q G A w k i S y)
    (n : x ≠ firstC q G A w k i) : y = !firstC q G A w k (i+1) := by
  rcases v with ⟨rfl,-⟩|⟨t,h,-,rfl⟩
  · obtain ⟨f,g,e⟩ := base_slide hq l a b n
    have h : firstC q G A w k i ≠ refColor q G A w k i := by rw [f,g];decide
    obtain ⟨p,t⟩ := free_right hq l a h
    rw [p,Bool.not_true]
    rcases u with ⟨rfl,-⟩|⟨z,d,-,rfl⟩
    · apply Bool.eq_false_iff.mpr
      intro z;exact Bool.false_ne_true (e.symm.trans (val_mono hq (ready_base l a i b) G r z))
    rw [ext_force hq l a d (G:=G) (by simp [g,t])]
    exact g
  rcases u with ⟨-,g⟩|⟨z,d,f,rfl⟩
  · exact ((not_lt.mpr (g t h.2.2.2 (h.2.2.1.trans_le r))) h.1).elim
  exact ext_tail hq l a h d r (f t h.2.2.2 (h.2.2.1.trans_le r)) n

def Sweep (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (C : SeqB) :=
  ∀ i s, A i < s → s ≤ A (i+1) →
    View q G A w k i (s+q-3) (tr (A (i+1)) (twist C s))

lemma Sweep.along (v : Sweep q G A w k C) (hq : 0 < q) (l : Listed w A)
    (a : Wrap q (sizeK k) A) :
    Along A (stepB A (firstC q G A w k)) (twist C) := by
  intro i
  have u := l.gap i
  constructor
  · have x := v i (A i+1) (by omega) (by omega)
    rw [show A i+1+q-3=A i+q-2 by omega] at x
    simpa only [stepB,tr_inv] using congrArg (tr (A (i+1))) x.first
  intro s t g d f n
  have b : tr (A (i+1)) (twist C s) ≠ firstC q G A w k i := by
    intro e;apply n;simpa only [stepB,tr_inv] using congrArg (tr (A (i+1))) e
  have r := View.slide hq l a (R:=s+q-3) (S:=t+q-3) (by omega) (by omega)
    (v i s g (d.trans f)) (v i t (g.trans_le d) f) b
  unfold stepB
  rw [tr_diff (l.par (i+1)).symm]
  simpa only [tr_inv,tr_not] using congrArg (tr (A (i+1))) r

lemma Sweep.echo (v : Sweep q G A w k C) (hq : 0 < q) (ho : q%2=1)
    (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (g : Game (sizeK k) (G (sizeK k))) (hc : Periodic C q) : Echo w C := by
  by_cases z : os (ray q A) 0 (k+1) = 0
  · apply fixed_echo (F:=letterC (G (sizeK k)) A w) l _
      (fun _ _ x y => letter_echo g l a hp x y)
    intro i s e f
    obtain ⟨r,b⟩ := zero_values hq l a hp g z i
    have t : tr (A (i+1)) (twist C s) = letterC (G (sizeK k)) A w i := by
      rcases v i s e f with ⟨x,-⟩|⟨t,h,-,x⟩
      · rw [x,base_stable hq l a (by omega) (r.trans b.symm),r]
      rw [x,ext_zero hq l a h G z,b]
    simpa only [stepB,tr_inv] using congrArg (tr (A (i+1))) t
  apply echo_one hq hp hc
  apply along_one l a (by unfold sizeK;omega) (v.along hq l a) _ (anti_twist ho hc)
  have f := first_per l a hp G
  rw [first_eq hq l a G] at f ⊢
  exact one_round (ray_wrap hq a) (ray_strict hq l.1) z f

end CircleDB
end

/- A frame records the first and last rises in a window. A span enumerates
its active marks strictly before the last rise, whose activity may be unknown. -/
noncomputable section
namespace CircleDB
open Function
variable {q r s t a b c d e i j n m R : ℤ} {A Y : Marks} {w v : SeqB}

def Frame (w : SeqB) (s R r t : ℤ) : Prop :=
  s ≤ r ∧ r ≤ t ∧ t < R ∧ Rise w r ∧ Rise w t ∧
  (∀ x, Rise w x → s ≤ x → r ≤ x) ∧ (∀ x, Rise w x → x < R → x ≤ t)

structure Span (w : SeqB) (s t : ℤ) (A : Marks) (i n : ℤ) : Prop where
  inc : ∀ j k, i ≤ j → j < k → k < i+n → A j < A k
  bound : ∀ j, i ≤ j → j < i+n → s ≤ A j ∧ A j ≤ t
  hit : ∀ x, s ≤ x → x < t → (Act w x ↔ ∃ j, i ≤ j ∧ j < i+n ∧ A j=x)

def SameBits (w v : SeqB) (s R d : ℤ) := ∀ t, s ≤ t → t ≤ R → w t = v (t+d)
lemma SameBits.rev (h : SameBits w v s R d) : SameBits v w (s+d) (R+d) (-d) := by
  intro u a b
  have f := h (u-d) (by omega) (by omega)
  rw [sub_add_cancel] at f
  simpa [sub_eq_add_neg] using f.symm
lemma SameBits.rise (h : SameBits w v s R d) (l : s ≤ a) (u : a < R) :
    Rise w a ↔ Rise v (a+d) := by
  unfold Rise;rw [h _ l u.le,h (a+1) (by omega) (by omega),show a+1+d=a+d+1 by omega]
lemma SameBits.active (h : SameBits w v s R d) (t' : Rise w t) (u : t < R)
    (l : s ≤ a) (b : a < t) : Act w a ↔ Act v (a+d) := by
  constructor
  · exact fun g => act_lit g t' b (fun _ x y => h _ (by omega) (by omega))
  intro g
  have f := act_lit (d:= -d) (v:=w) g ((h.rise (l.trans b.le) u).mp t')
    (by omega) (fun _ x y => h.rev _ (by omega) (by omega))
  simpa using f

lemma frames_eq (h : SameBits w v s R d) (f : Frame w s R r t)
    (g : Frame v (s+d) (R+d) b c) : b = r+d ∧ c = t+d := by
  obtain ⟨hr,ht,u,x,y,m,M⟩ := f
  obtain ⟨hb,hc,u',x',y',m',M'⟩ := g
  have p := m' (r+d) ((h.rise hr (by omega)).mp x) (by omega)
  have a := M' (t+d) ((h.rise (by omega) u).mp y) (by omega)
  have b := m _ ((h.rev.rise hb (by omega)).mp x') (by omega)
  have c := M _ ((h.rev.rise (by omega) u').mp y') (by omega)
  omega

lemma span_compare (x : Span w s t A i n) (y : Span v (s+d) (t+d) Y j m)
    (g : ∀ z, s ≤ z → z < t → (Act w z ↔ Act v (z+d))) :
    ∀ a : ℤ, 0 ≤ a → a < n → a < m → Y (j+a) = A (i+a)+d := by
  have main : ∀ a : ℤ, 0 ≤ a → a ≤ n → a ≤ m →
      ∀ k : ℤ, 0 ≤ k → k < a → Y (j+k) = A (i+k)+d := by
    intro a ha
    induction a, ha using Int.leInduction with
    | base => intros;omega
    | succ a ha ih =>
      intro e f k hk u
      have prev := ih (by omega) (by omega)
      by_cases h : k < a
      · exact prev k hk h
      have z : k=a := by omega
      subst k
      obtain ⟨p,q⟩ := x.bound (i+a) (by omega) (by omega)
      obtain ⟨b,c⟩ := y.bound (j+a) (by omega) (by omega)
      rcases lt_trichotomy (Y (j+a)) (A (i+a)+d) with l|e|l
      · have m : Act v (Y (j+a)) :=
          (y.hit _ b (by omega)).mpr ⟨_,by omega,by omega,rfl⟩
        have m' := (g (Y (j+a)-d) (by omega) (by omega)).mpr (by simpa)
        obtain ⟨r,b',e',n⟩ := (x.hit _ (by omega) (by omega)).mp m'
        have h : r < i+a := by
          by_contra! ne
          rcases ne.eq_or_lt with rfl|ne'
          · omega
          have := x.inc _ _ (by omega) ne' e';omega
        have o := prev (r-i) (by omega) (by omega)
        rw [show i+(r-i)=r by omega] at o
        have := y.inc (j+(r-i)) (j+a) (by omega) (by omega) (by omega);omega
      · exact e
      have m : Act w (A (i+a)) :=
        (x.hit _ p (by omega)).mpr ⟨_,by omega,by omega,rfl⟩
      have m' := (g _ p (by omega)).mp m
      obtain ⟨r,b',e',n⟩ := (y.hit _ (by omega) (by omega)).mp m'
      have h : r < j+a := by
        by_contra! ne
        rcases ne.eq_or_lt with rfl|ne'
        · omega
        have := y.inc _ _ (by omega) ne' e';omega
      have o := prev (r-j) (by omega) (by omega)
      rw [show j+(r-j)=r by omega] at o
      have := x.inc (i+(r-j)) (i+a) (by omega) (by omega) (by omega);omega
  intro a e f k;exact main (a+1) (by omega) (by omega) (by omega) a e (by omega)

lemma span_le (x : Span w s t A i n) (y : Span v (s+d) (t+d) Y j m)
    (g : ∀ z, s ≤ z → z < t → (Act w z ↔ Act v (z+d)))
    (hm : 0 ≤ m) : n ≤ m+1 := by
  by_contra! l
  obtain ⟨a,b⟩ := x.bound (i+m) (by omega) (by omega)
  have h := x.inc (i+m) (i+m+1) (by omega) (by omega) (by omega)
  have z := (x.bound (i+m+1) (by omega) (by omega)).2
  have e : Act w (A (i+m)) := (x.hit _ a (by omega)).mpr ⟨_,by omega,by omega,rfl⟩
  obtain ⟨r,u,f,o⟩ := (y.hit _ (by omega) (by omega)).mp ((g _ a (by omega)).mp e)
  have p := span_compare x y g (r-j) (by omega) (by omega) (by omega)
  rw [show j+(r-j)=r by omega] at p
  have := x.inc (i+(r-j)) (i+m) (by omega) (by omega) (by omega);omega

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q r s t a b c d i j : ℤ} {A Y : Marks} {w v x y : SeqB} {G : Aux}
  {n m : ℕ} {simple : Bool}

def paint (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (i R : ℤ) : ℕ → Bool
| 0 => true
| k+1 => value q G A w (right R) i k

lemma paint_cov (h : SameBits w v s a d)
    (f : Frame w s a r t) (p : Span w s t A i (2*n))
    (g : Frame v (s+d) (a+d) (r+d) (t+d)) (u : Span v (s+d) (t+d) Y j (2*m))
    (q : ℤ) (G : Aux) :
    paint q G Y v j (a+d) m = paint q G A w i a n := by
  have e := fun z (l : s ≤ z) (b : z < t) => h.active f.2.2.2.2.1 f.2.2.1 l b
  have d' := span_le p u e (by omega)
  have r' := span_le u (d:= -d) (A:=Y) (Y:=A) (j:=i) (n:=2*m) (m:=2*n)
    (by simpa using p) (fun z a b => h.rev.active g.2.2.2.2.1 g.2.2.1 a b) (by omega)
  have eq : m=n := by omega
  subst m
  cases n with
  | zero => rfl
  | succ k =>
    rw [paint,paint]
    have sm : Shifted A Y (j-i) d i (i+2*k+1) := by
      intro b l a
      have z := span_compare p u e (b-i) (by omega) (by omega) (by omega)
      rwa [show j+(b-i)=b+(j-i) by omega,show i+(b-i)=b by omega] at z
    have mn : ∀ t, i ≤ t → t ≤ i+2*k+1 → A i ≤ A t := by
      intro z a b;rcases a.eq_or_lt with rfl|c
      · exact le_rfl
      exact (p.inc _ _ le_rfl c (by omega)).le
    have co := val_cov (q:=q) (D:=right a) (E:=right (a+d)) (v:=v) (w:=w) sm mn
      (fun u b => ⟨by unfold right;omega,fun z => h _ ((p.bound i le_rfl (by omega)).1.trans b) z⟩) G
    rwa [show i+(j-i)=j by omega] at co

def Presented (q : ℤ) (G : Aux) (x : SeqB) (b : Bool) : Prop :=
  ∃ (w : SeqB) (s r t i : ℤ) (A : Marks) (n : ℕ),
    Seen (q-2) x (sh w (s-1)) ∧ Frame w s (s+q-3) r t ∧ Span w s t A i (2*n) ∧
    b = tr (r-s) (paint q G A w i (s+q-3) n)

lemma same_seen (h : Seen (q-2) x (sh w (s-1))) (g : Seen (q-2) x (sh v (a-1))) :
    SameBits w v s (s+q-3) (a-s) := by
  intro t b c
  have e := (h (t-s+1) (by omega) (by omega)).symm.trans (g _ (by omega) (by omega))
  unfold sh at e
  rwa [show s-1+(t-s+1)=t by omega,show a-1+(t-s+1)=t+(a-s) by omega] at e

lemma unique_presented {f g : Bool} (h : Presented q G x f) (l : Presented q G x g) : f=g := by
  obtain ⟨w,s,r,t,i,A,n,u,v₁,x₁,rfl⟩ := h
  obtain ⟨v,a,b,c,j,Y,m,z,v₂,x₂,rfl⟩ := l
  have e := same_seen u z
  have p : Frame v (s+(a-s)) (s+q-3+(a-s)) b c := by
    rwa [show s+(a-s)=a by omega,show s+q-3+(a-s)=a+q-3 by omega]
  obtain ⟨rfl,rfl⟩ := frames_eq e v₁ p
  have co := paint_cov e v₁ x₁ p (Y:=Y) (j:=j) (m:=m) (by rwa [show s+(a-s)=a by omega]) q G
  rw [show s+q-3+(a-s)=a+q-3 by omega] at co
  rw [show r+(a-s)-a=r-s by omega,co]

lemma present_seen {f : Bool} (e : Seen (q-2) x y) (h : Presented q G x f) : Presented q G y f := by
  obtain ⟨w,s,r,t,i,A,n,u,p,b,g⟩ := h
  exact ⟨w,s,r,t,i,A,n,fun t l d => (e t l d).symm.trans (u t l d),p,b,g⟩

def Flat (q : ℤ) (x : SeqB) (d : ℤ) : Prop :=
  0 ≤ d ∧ d ≤ q-2 ∧ ∀ t, 1 ≤ t → t ≤ q-2 → (x t = true ↔ t ≤ d)
lemma flat_seen (e : Seen (q-2) x y) (h : Flat q x d) : Flat q y d :=
  ⟨h.1,h.2.1,fun t l u => by rw [← e t l u];exact h.2.2 t l u⟩
lemma flat_unique (h : Flat q x d) (g : Flat q x c) : d=c := by
  obtain ⟨a,b,t⟩ := h
  obtain ⟨l,r,w⟩ := g
  rcases lt_trichotomy d c with h|h|h
  · have := (t c (by omega) r).mp ((w c (by omega) r).mpr le_rfl);omega
  · exact h
  have := (w d (by omega) b).mp ((t d (by omega) b).mpr le_rfl);omega
lemma flat_blank (h : Flat q x d) {f : Bool} (g : Presented q G x f) : False := by
  obtain ⟨w,s,r,t,i,A,n,u,⟨l,r',t',a,-⟩,b,g⟩ := g
  have e := u (r-s+1) (by omega) (by omega)
  have z := u (r-s+2) (by omega) (by omega)
  unfold sh at e z
  rw [show s-1+(r-s+1)=r by omega,a.1] at e
  rw [show s-1+(r-s+2)=r+1 by omega,a.2] at z
  have k := (h.2.2 _ (by omega) (by omega)).mp z
  have y := (h.2.2 (r-s+1) (by omega) (by omega)).mpr (by omega)
  rw [e] at y;contradiction

def color (simple : Bool) (q : ℤ) (G : Aux) (x : SeqB) : Bool := by
  classical
  exact decide (Presented q G x true ∨ ∃ d, Flat q x d ∧ tr d (!simple)=true)

lemma color_local (q : ℤ) (G : Aux) (e : Seen (q-2) x y) (simple : Bool) :
    color simple q G x = color simple q G y := by
  classical
  have u : Seen (q-2) y x := fun t a b => (e t a b).symm
  apply Bool.eq_iff_iff.mpr
  unfold color
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨Or.imp (present_seen e) (fun ⟨t,f,g⟩ => ⟨t,flat_seen e f,g⟩),
    Or.imp (present_seen u) (fun ⟨t,f,g⟩ => ⟨t,flat_seen u f,g⟩)⟩
lemma color_hit {b : Bool} (h : Presented q G x b) (simple : Bool) : color simple q G x = b := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold color;rw [decide_eq_true_eq]
  exact ⟨fun v => v.elim (fun f => unique_presented h f)
    (fun ⟨_,u,_⟩ => (flat_blank u h).elim),fun e => Or.inl (e ▸ h)⟩
lemma color_flat (h : Flat q x d) (G : Aux) (simple : Bool) : color simple q G x = tr d (!simple) := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold color;rw [decide_eq_true_eq]
  exact ⟨fun v => v.elim (fun f => (flat_blank h f).elim)
    (fun ⟨_,u,g⟩ => (flat_unique u h) ▸ g),fun e => Or.inr ⟨_,h,e⟩⟩

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {A : Marks} {q s r t i R u : ℤ} {k : ℕ} {w : SeqB} {G : Aux}

def windows (simple : Bool) (q : ℤ) (G : Aux) (w : SeqB) (s : ℤ) :=
  color simple q G (sh w (s-1))
lemma windows_per (hp : Periodic w q) (simple : Bool) (G : Aux) :
    Periodic (windows simple q G w) q := by
  intro i;unfold windows;rw [show i+q-1=i-1+q by omega,sh_same hp]
lemma window_eval (f : Frame w s (s+q-3) r t) {n : ℕ} (b : Span w s t A i (2*n))
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr r (paint q G A w i (s+q-3) n) := by
  have p : Presented q G (sh w (s-1)) (tr (r-s) (paint q G A w i (s+q-3) n)) :=
    ⟨w,s,r,t,i,A,n,fun _ _ _ => rfl,f,b,rfl⟩
  unfold twist windows
  rw [color_hit p,← tr_add,show s+(r-s)=r by omega]

lemma choose_frame (e : Rise w u) (g : s ≤ u) (b : u < R) :
    ∃ r t, Frame w s R r t := by
  obtain ⟨r,p,l,m,k⟩ := get_first e g
  obtain ⟨t,y,z,n,x⟩ := get_last e (show u ≤ R-1 by omega)
  exact ⟨r,t,p,l.trans y,by omega,m,n,k,fun i g h => x _ g (by omega)⟩

lemma frame_par (l : Listed w A) (e : A i < s) (f : s ≤ A (i+1))
    (p : Frame w s R r t) : r%2=A (i+1)%2 := by
  obtain ⟨g,_,_,m,_,k,_⟩ := p
  have b := (l.active (i+1)).rise
  exact even_chain m b (k _ b f) (fun _ h u => l.between (e.trans_le (g.trans h)) u)

lemma base_span (l : Listed w A) (a : Wrap q (sizeK k) A)
    (e : A i < s) (f : s ≤ A (i+1)) (p : Frame w s (s+q-3) r t)
    (b : t ≤ A i+q) : Span w s t A (i+1) (2*↑(k+1)) := by
  refine ⟨fun _ _ _ h _ => l.1 h,?_,?_⟩
  · intro j u v
    refine ⟨f.trans (l.1.monotone u),?_⟩
    apply p.2.2.2.2.2.2 _ (l.active j).rise
    have h := l.1.monotone (show j+1 ≤ i+sizeK k by unfold sizeK;omega)
    rw [a] at h
    have := l.gap j;omega
  intro y g h
  constructor
  · intro z
    obtain ⟨j,rfl⟩ := (l.2 _).mp z
    have t := l.1.lt_iff_lt.mp (e.trans_le g)
    have u := l.1.lt_iff_lt.mp (show A j < A (i+sizeK k) by rw [a];omega)
    exact ⟨j,by omega,by unfold sizeK at u;omega,rfl⟩
  rintro ⟨j,_,_,rfl⟩;exact l.active _

lemma extended_span (l : Listed w A) (a : Wrap q (sizeK k) A)
    (e : A i < s) (f : s ≤ A (i+1)) (p : Frame w s (s+q-3) r t)
    (b : A i+q < t) : Span w s t (attach A i k t) (i+1) (2*↑(k+1+1)) := by
  have g := p.2.2.1
  have M : i+1 + 2*↑(k+1+1) = i+sizeK k+1+1 := by unfold sizeK;omega
  have h : Longer q A w i (s+q-3) t := ⟨b,by omega,g,p.2.2.2.2.1⟩
  have q' := ready_more l a h
  rw [show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega] at q'
  refine ⟨fun _ _ a e v => q'.inc _ _ a e (by omega),?_,?_⟩
  · intro j u v
    have r := q'.le le_rfl u (by omega)
    have m := q'.le u (by omega) le_rfl
    rw [attach_old (by unfold sizeK;omega)] at r
    rw [attach_new] at m
    exact ⟨f.trans r,m⟩
  intro y v z
  constructor
  · intro r
    obtain ⟨j,rfl⟩ := (l.2 _).mp r
    have m := l.1.lt_iff_lt.mp (e.trans_le v)
    have u := l.1.lt_iff_lt.mp (show A j < A (i+1+sizeK k) by rw [a];omega)
    exact ⟨j,by omega,by omega,attach_old (by omega)⟩
  rintro ⟨j,u,j',rfl⟩
  apply q'.active _ u
  by_contra! n
  have s : j=i+sizeK k+1 := by omega
  rw [s,attach_new] at z;omega

lemma window_sweep (l : Listed w A) (a : Wrap q (sizeK k) A) (simple : Bool) (G : Aux) :
    Sweep q G A w k (windows simple q G w) := by
  intro i s e f
  have h := l.1.monotone (show i+1+1 ≤ i+sizeK k by unfold sizeK;omega)
  rw [a] at h
  have := l.gap (i+1)
  obtain ⟨r,t,p⟩ := choose_frame (l.active (i+1)).rise f (show A (i+1) < s+q-3 by omega)
  have b := frame_par l e f p
  have u := p.2.2.2.2.2.2
  by_cases m : t ≤ A i+q
  · rw [window_eval p (base_span l a e f p m),tr_par b,tr_inv]
    exact Or.inl ⟨rfl,fun y a c => (u y a c).trans m⟩
  have g := p.2.2.1
  rw [window_eval p (extended_span l a e f p (lt_of_not_ge m)),tr_par b,tr_inv]
  exact Or.inr ⟨t,⟨by omega,by omega,g,p.2.2.2.2.1⟩,u,rfl⟩

lemma many_echo (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (hq : 0 < q) (ho : q%2=1) (g : Game (sizeK k) (G (sizeK k))) (simple : Bool) :
    Echo w (windows simple q G w) :=
  (window_sweep l a simple G).echo hq ho l a hp g (windows_per hp simple G)

end CircleDB
end

/- Small numbers of active marks. The simple-graph rule allows a special
exception when a word has a constant prefix of length q - 1 up to rotation. -/
noncomputable section
namespace CircleDB
open Function Real
variable {q a s t h : ℤ} {w C H : SeqB} {G : Aux} {simple : Bool}

def Arc (H : SeqB) (a q : ℤ) : Prop := ∀ s t, a < s → s ≤ t → t ≤ a+q →
  H s ≠ H (a+1) → H t ≠ H (a+1)
lemma arc_echo (hp : Periodic w q) (hq : 0 < q) (ho : q%2=1)
    (cp : Periodic C q) (g : Arc (twist C) a q) : Echo w C := by
  let H := twist C
  have f : H (a+q+1) ≠ H (a+1) := by
    unfold H
    rw [show a+q+1=a+1+q by omega,anti_twist ho cp (a+1)]
    simp
  have step (s t : ℤ) (h : a < s) (u : s ≤ t) (p : t ≤ a+q+1)
      (n : H s ≠ H (a+1)) : H t ≠ H (a+1) := by
    by_cases e : t = a+q+1
    · rw [e];exact f
    exact g s t h u (by omega) n
  have left (s : ℤ) (l : a+1 < s) (r : s ≤ a+q+1) (d : Defect C s) : H (s-1) = H (a+1) := by
    have t : H (s-1) ≠ H s := turn_iff.mpr d
    by_contra! e
    exact t (b_eq e (step (s-1) s (by omega) (by omega) r e))
  have ord (s t : ℤ) (l : a+1 < s) (r : t ≤ a+q+1) (d : Defect C s) (u : Defect C t) :
      t ≤ s := by
    by_contra! h
    have n : H s ≠ H (a+1) :=
      fun e => (turn_iff.mpr d) ((left s l (by omega) d).trans e.symm)
    exact step s (t-1) (by omega) (by omega) (by omega) n (left t (by omega) r u)
  have f (s : ℤ) (d : Defect C s) :
      ∃ i, a+1 < i ∧ i ≤ a+q+1 ∧ Defect C i ∧ Periodic w (i-s) := by
    let x := s-a-2
    have b := Int.emod_nonneg x hq.ne'
    have t := Int.emod_lt_of_pos x hq
    refine ⟨a+2+x%q,by omega,by omega,?_,?_⟩
    · have e : a+2+x%q = s+(-(x/q))*q := by rw [Int.emod_def];dsimp [x];ring
      rw [e];apply def_shift _ d;simpa using cp.int_mul (-(x/q))
    have e : a+2+x%q-s = (-(x/q))*q := by rw [Int.emod_def];dsimp [x];ring
    rw [e];simpa using hp.int_mul (-(x/q))
  intro i j h₁ h₂
  obtain ⟨s,l,r,d,p⟩ := f i h₁
  obtain ⟨t,u,b,e,v⟩ := f j h₂
  have y : s=t := by
    rcases lt_trichotomy s t with h|h|h
    · exact (not_lt.mpr (ord s t l b d e) h).elim
    · exact h
    exact (not_lt.mpr (ord t s u r e d) h).elim
  rw [show j-i=(s-i)-(t-j) by omega]
  exact p.sub_period v

def pairList (a b : ℤ) : Marks := fun i => if i=0 then a else b
def pairV (q : ℤ) (G : Aux) (w : SeqB) (a b R : ℤ) :=
  value q G (pairList a b) w (right R) 0 0
lemma pair_ready {a b R : ℤ} (g : Act w a) (v : Rise w b) (l : a < b)
    (r : b < R) (x : b < a+q) : Ready q (pairList a b) w R 0 (0+2*↑(0:ℕ)+1) := by
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_add]
  refine ⟨?_,?_,?_,by simpa [pairList],by simpa [pairList]⟩
  · intro i j h e t;rw [show i=0 by omega,show j=1 by omega];simpa [pairList]
  · intro i e t;rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact g.rise
    exact v
  intro i h t;rw [show i=0 by omega];exact g

lemma pair_decr {b c R S : ℤ} (hq : 0 < q) (g : Act w a) (v : Rise w b)
    (l : a < b) (r : b < R) (t : b ≤ c) (h : c < a+q) (z : R ≤ S)
    (e : pairV q G w a b R = false) : pairV q G w a c S = false := by
  rcases t.eq_or_lt with rfl|t
  · exact Bool.eq_false_iff.mpr (fun x => Bool.false_ne_true (e.symm.trans
      (val_mono hq (pair_ready g v l r h) G z x)))
  have drop := cosine_drop (by linarith [angle_mono hq l] : 0 ≤ angle q b-angle q a)
    (by have m := angle_mono hq h;rw [angle_turn hq] at m;linarith : angle q c-angle q a ≤ π)
    (by linarith [angle_mono hq t])
  let P (a b : ℤ) := uv (angle q a) - uv (angle q b)
  have f (x : ℤ) (s : ℤ) : fit (pairV q G w a x s) (P a x) := by
    simpa [pairV,value,col,es,os,ray,pairList,P] using
      (raw_fit (hints q G (pairList a x) w (right s) 0 0) (P a x))
  have x := f b R
  have y := f c S
  apply Bool.eq_false_iff.mpr
  intro h'
  rw [e,fit_no] at x
  rw [h',fit_yes] at y
  unfold P at x y
  rw [sz_sub,sz_uv,sz_uv,dp_uv] at x y
  linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q i a s t r z : ℤ} {A : Marks} {w : SeqB} {G : Aux} {simple : Bool}
lemma no_span (h : ∀ u, s ≤ u → u < t → ¬ Act w u) :
    Span w s t (pairList s t) 0 (2*↑(0:ℕ)) := by
  refine ⟨by intros;omega,by intros;omega,?_⟩
  intro u b g
  exact ⟨fun v => (h _ b g v).elim,by rintro ⟨j,l,r,_⟩;omega⟩

lemma only_first (l : Listed w A) (h : Wrap q 1 A) (e : A i < s)
    (f : s ≤ A i+q) (p : Frame w s (s+q-3) r t) (b : t ≤ A i+q)
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (A i+q) true := by
  have k := frame_par l e (by rw [h];exact f) p
  rw [h] at k
  have n : ∀ u, s ≤ u → u < t → ¬ Act w u :=
    fun _ a c => l.between (e.trans_le a) (by rw [h];omega)
  rw [window_eval p (no_span n),tr_par k];rfl

lemma only_pair (l : Listed w A) (h : Wrap q 1 A) (e : A i < s)
    (f : s ≤ A i+q) (p : Frame w s (s+q-3) r t) (b : A i+q < t)
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (A i+q) (pairV q G w (A i+q) t (s+q-3)) := by
  have k := frame_par l e (by rw [h];exact f) p
  rw [h] at k
  have m := p.2.2.1
  have x : Span w s t (pairList (A i+q) t) 0 (2*↑(1:ℕ)) := by
    refine ⟨?_,?_,?_⟩
    · intro u v z d y
      rw [show u=0 by omega,show v=1 by omega];exact b
    · intro u v d
      rcases show u=0 ∨ u=1 by omega with rfl|rfl <;> simp [pairList] <;> omega
    intro u v d
    constructor
    · intro j
      have t : u = A i+q := by
        rcases lt_trichotomy u (A i+q) with n|n|n
        · exact (l.between (e.trans_le v) (by rw [h];exact n) j).elim
        · exact n
        exact (l.between (i:=i+1) (t:=u) (by rw [h];exact n) (by rw [h,h];omega) j).elim
      exact ⟨0,by omega,by omega,t.symm⟩
    rintro ⟨j,u',x',rfl⟩
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · change Act w (A i+q); rw [← h];exact l.active _
    exact (lt_irrefl _ d).elim
  rw [window_eval p x,tr_par k];rfl

lemma only_visible (l : Listed w A) (h : Wrap q 1 A)
    (extra : ∃ y, A i < y ∧ y < A i+q ∧ Rise w y)
    (e : A i+1 < s) (f : s ≤ A i+q) : ∃ r t, Frame w s (s+q-3) r t := by
  have r := (l.active (i+1)).rise
  rw [h] at r
  obtain ⟨y,b,c,g⟩ := extra
  have u := g.sep r c
  have t := (l.active i).sep g b
  by_cases a : s ≤ y
  · exact choose_frame g a (by omega)
  exact choose_frame r f (by omega)

lemma hold_pair (l : Listed w A) (h : Wrap q 1 A) (hp : Periodic w q)
    (e : A i < s) (f : s ≤ A i+q) (p : Frame w s (s+q-3) r t)
    (b : A i+q < t) (simple : Bool) (G : Aux) :
    twist (windows simple q G w) (A i+1) = tr (A i+q) true := by
  have u := p.2.2.1
  have y := (rise_add hp.neg _).mpr p.2.2.2.2.1
  obtain ⟨r',t',p'⟩ := choose_frame y (show A i+1 ≤ t+ -q by omega)
    (show t+ -q < A i+1+q-3 by omega)
  have := p'.2.2.1
  exact only_first l h (by omega) (by omega) p' (by omega) simple G

lemma only_extra (l : Listed w A) (h : Wrap q 1 A) (hp : Periodic w q)
    (hq : 0 < q) (ho : q%2=1)
    (extra : ∃ y, A i < y ∧ y < A i+q ∧ Rise w y) (simple : Bool) (G : Aux) :
    Echo w (windows simple q G w) := by
  apply arc_echo hp hq ho (windows_per hp simple G) (a:=A i)
  intro s t a b c n m
  have x : A i+1 < s := by
    by_contra! no;exact n (by rw [show s=A i+1 by omega])
  obtain ⟨u,v,p⟩ := only_visible l h extra x (b.trans c)
  obtain ⟨d,f,g⟩ := only_visible l h extra (x.trans_le b) c
  by_cases z : v ≤ A i+q
  · apply n
    rw [only_first l h a (b.trans c) p z]
    by_cases y : f ≤ A i+q
    · exact (only_first l h (a.trans_le b) c g y simple G).symm.trans m
    exact (hold_pair l h hp (a.trans_le b) c g (lt_of_not_ge y) simple G).symm
  have j := hold_pair l h hp a (b.trans c) p (lt_of_not_ge z) simple G
  rw [j,only_pair l h a (b.trans c) p (lt_of_not_ge z)] at n
  have y := g.2.2.2.2.2.2 v p.2.2.2.2.1 (by have := p.2.2.1;omega)
  rw [j,only_pair l h (a.trans_le b) c g (by omega),tr_eq_iff] at m
  have act := l.active (i+1)
  rw [h] at act
  have d := pair_decr hq act p.2.2.2.2.1 (lt_of_not_ge z) p.2.2.1 y
    (by have := g.2.2.1;omega) (by omega : s+q-3 ≤ t+q-3)
    (G:=G) (Bool.eq_false_iff.mpr (fun e => n (by rw [e])))
  exact Bool.false_ne_true (d.symm.trans m)

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q a p s i : ℤ} {A : Marks} {w H : SeqB} {G : Aux} {simple : Bool}

def Run (w : SeqB) (a q p : ℤ) :=
  a+1 ≤ p ∧ p < a+q ∧ ∀ t, a < t → t ≤ a+q → (w t = true ↔ t ≤ p)
def Rare (q : ℤ) (w C : SeqB) :=
  (∃ s b, ∀ t : ℤ, 0 ≤ t → t < q-1 → w (s+t) = b) ∧
  ∃ a, ∀ s, a+4 ≤ s → s ≤ a+q → twist C s = twist C (a+q)

lemma find_run (hq : 3 ≤ q) (hp : Periodic w q) (g : Rise w a)
    (n : ¬∃ y, a < y ∧ y < a+q ∧ Rise w y) : ∃ p, Run w a q p := by
  obtain ⟨p,l,r,b,m⟩ := get_last (P:=fun t => w t = true) g.2 (show a+1 ≤ a+q by omega)
  have u : p < a+q := by
    by_contra! h;rw [show p=a+q by omega,hp,g.1] at b;contradiction
  refine ⟨p,l,u,?_⟩
  intro t x y
  refine ⟨fun e => m t e y,?_⟩
  intro f
  by_contra v
  obtain ⟨k,d,h,z,j⟩ := transition (H:=w) f (fun p => v (p.trans b))
  rw [b] at j
  exact n ⟨k-1,by omega,by omega,Bool.eq_false_iff.mpr (fun e => z (e.trans j.symm)),
    by rw [sub_add_cancel,j]⟩

lemma run_rare (g : Run w a q p) (h : p=a+1 ∨ p=a+q-1) :
    ∃ s b, ∀ t : ℤ, 0 ≤ t → t < q-1 → w (s+t) = b := by
  rcases h with h|h
  · refine ⟨a+2,false,fun t l r => Bool.eq_false_iff.mpr ?_⟩
    intro e;have := (g.2.2 _ (by omega) (by omega)).mp e;omega
  exact ⟨a+1,true,fun t l r => (g.2.2 _ (by omega) (by omega)).mpr (by omega)⟩

lemma run_visible (g : Run w a q p) (u : a < s) (v : s ≤ a+3)
    (d : ℤ) (l : 0 ≤ d) (r : d ≤ q-2)
    (z : ∀ t : ℤ, 1 ≤ t → t ≤ q-2 → (s-1+t ≤ p ↔ t ≤ d))
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (s+d) (!simple) := by
  have h : Flat q (sh w (s-1)) d := by
    refine ⟨l,r,?_⟩
    intro t f a
    exact (g.2.2 _ (by omega) (by omega)).trans (z t f a)
  unfold twist windows;rw [color_flat h, tr_add]

lemma run_middle (g : Run w a q p) (u : a < s) (v : s ≤ a+3)
    (m : s-1 ≤ p) (m' : p-s+1 ≤ q-2)
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (p+1) (!simple) := by
  rw [run_visible g u v (p-s+1) (by omega) m' (by intros;omega),show s+(p-s+1)=p+1 by omega]

lemma run_late (l : Listed w A) (h : Wrap q 1 A) (hp : Periodic w q)
    (n : ¬∃ y, A i < y ∧ y < A i+q ∧ Rise w y)
    (x : A i+4 ≤ s) (y : s ≤ A i+q) (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (A i+q) true := by
  have r := (l.active (i+1)).rise
  rw [h] at r
  obtain ⟨b,t,f⟩ := choose_frame r y (show A i+q < s+q-3 by omega)
  by_cases u : t ≤ A i+q
  · exact only_first l h (by omega) y f u simple G
  have v := f.2.2.1
  exact (n ⟨t+ -q,by omega,by omega,(rise_add hp.neg _).mpr f.2.2.2.2.1⟩).elim

lemma tail_arc {x : Bool} (u : H (a+2) = H (a+1) ∨ H (a+2)=x)
    (v : H (a+3) = x ∨ (H (a+3) = H (a+1) ∧ H (a+2)=H (a+1)))
    (t : ∀ i, a+4 ≤ i → i ≤ a+q → H i = x) : Arc H a q := by
  intro s b f d c n e
  have q' : x=H (a+1) := by
    by_cases b' : a+4 ≤ b
    · exact (t _ b' c).symm.trans e
    have l : a+1 < s := by by_contra! g;exact n (by rw [show s=a+1 by omega])
    by_cases j : s=b
    · exact (n (j ▸ e)).elim
    have hs : s=a+2 := by omega
    have hb : b=a+3 := by omega
    rw [hs] at n
    rw [hb] at e
    rcases v with w|w
    · exact w.symm.trans e
    exact (n w.2).elim
  by_cases g : a+4 ≤ s
  · exact n ((t _ g (by omega)).trans q')
  rcases show s=a+1 ∨ s=a+2 ∨ s=a+3 by omega with p|p|p
  · rw [p] at n;contradiction
  · rw [p] at n;exact n (u.elim id (fun e => e.trans q'))
  rw [p] at n
  exact n (v.elim (fun e => e.trans q') And.left)

lemma run_arc (g : Run w a q p) (hq : 5 ≤ q) (ho : q%2=1)
    (n : simple = false ∨ (a+2 ≤ p ∧ p ≤ a+q-2))
    (late : ∀ t, a+4 ≤ t → t ≤ a+q →
        twist (windows simple q G w) t = tr (a+q) true) :
    Arc (twist (windows simple q G w)) a q := by
  obtain ⟨u,v⟩ := And.intro g.1 g.2.1
  have e := run_middle (s:=a+2) g (by omega) (by omega) (by omega) (by omega) simple G
  apply tail_arc _ _ late
  · rw [e]
    by_cases y : p ≤ a+q-2
    · left;rw [run_middle g (by omega) (by omega) (by omega) (by omega)]
    have x : simple=false := by grind
    right;rw [x,show p+1=a+q by omega];rfl
  by_cases y : p=a+1
  · have x : simple=false := by grind
    left;rw [run_visible g (by omega) (by omega) 0 (by omega) (by omega) (by intros;omega),x]
    exact tr_par (by omega) true
  rw [run_middle (s:=a+3) g (by omega) (by omega) (by omega) (by omega),e]
  by_cases m : p ≤ a+q-2
  · right;rw [run_middle g (by omega) (by omega) (by omega) (by omega)];simp
  have x : simple=false := by grind
  left;rw [x,show p+1=a+q by omega];rfl

end CircleDB
end

/- Complete the induction using the looped version of the rule at smaller odd lengths. -/
noncomputable section
namespace CircleDB
open Function
variable {q i : ℤ} {A : Marks} {w C : SeqB} {G : Aux} {simple : Bool}
def RuleOK (simple : Bool) (q : ℤ) (G : Aux) (w : SeqB) :=
  Echo w (windows simple q G w) ∨ simple = true ∧ Rare q w (windows simple q G w)

lemma one_mark (l : Listed w A) (a : Wrap q 1 A) (hp : Periodic w q)
    (hq : 5 ≤ q) (ho : q%2=1) (simple : Bool) (G : Aux) : RuleOK simple q G w := by
  by_cases h : ∃ y, A 0 < y ∧ y < A 0+q ∧ Rise w y
  · exact Or.inl (only_extra l a hp (by omega) ho h simple G)
  obtain ⟨p,r⟩ := find_run (by omega : 3 ≤ q) hp (l.active 0).rise h
  have late := fun t => run_late (s:=t) l a hp h (simple:=simple) (G:=G)
  by_cases e : simple = false ∨ (A 0+2 ≤ p ∧ p ≤ A 0+q-2)
  · exact Or.inl (arc_echo hp (by omega) ho (windows_per hp simple G) (run_arc r hq ho e late))
  have b := r.1
  have c := r.2.1
  refine Or.inr ⟨Bool.eq_true_of_not_eq_false (fun t => e (Or.inl t)),run_rare r (by
    by_contra! n;apply e;right;omega),A 0,?_⟩
  intro s u f
  exact (late s u f).trans (late _ (by omega) le_rfl).symm

lemma no_rises (hp : Periodic w q) (hq : 0 < q) (h : ¬∃ a, Rise w a) (i j : ℤ) :
    Periodic w (j-i) := by
  have z : ∀ a b, w a = false → w b = true → False := by
    intro a b g e
    let t := a+(b-a)%q
    have x : a ≤ t := by dsimp [t];have := Int.emod_nonneg (b-a) hq.ne';omega
    have y : w t = true := by
      rw [show t = b-((b-a)/q)*q by dsimp [t];rw [Int.emod_def];ring]
      simpa using (hp.sub_int_mul_eq (x:=b) ((b-a)/q)).trans e
    obtain ⟨u,_,_,v,k⟩ := transition (H:=w) x (by rw [g,y];decide)
    rw [y] at k
    exact h ⟨u-1,Bool.eq_false_iff.mpr (fun d => v (d.trans k.symm)),by rw [sub_add_cancel,k]⟩
  intro b
  cases s : w (b+(j-i)) <;> cases t : w b
  · rfl
  · exact (z _ _ s t).elim
  · exact (z _ _ t s).elim
  rfl

def Smaller (q : ℤ) (G : Aux) := ∀ d, 0 < d → d < q → d%2=1 → Game d (G d)
lemma rule (hp : Periodic w q) (hq : 5 ≤ q) (ho : q%2=1) (g : Smaller q G)
    (simple : Bool) : RuleOK simple q G w := by
  by_cases e : ∃ a, Rise w a
  · obtain ⟨a,h⟩ := e
    obtain ⟨A,l⟩ := listed_exists hp (by omega) (act_exists hp (by omega) ho a h)
    obtain ⟨m,v,b,p,d⟩ := l.wrap hp (by omega) ho
    by_cases j : m=1
    · subst m;exact one_mark l v hp hq ho simple G
    let k := ((m-3)/2).toNat
    have u : m=sizeK k := by dsimp [sizeK,k];omega
    rw [u] at v b p d
    exact Or.inl (many_echo l v hp (by omega) ho (g _ b (by omega) p) simple)
  exact Or.inl (fun i j _ _ => no_rises hp (by omega) e i j)

lemma from_windows (h : Echo w (windows false q G w)) :
    Echo w (fun i => color false q G (sh w i)) := by
  intro i j a b
  have f (k : ℤ) (u : Defect (fun i => color false q G (sh w i)) k) :
      Defect (windows false q G w) (k+1) := by
    simpa [Defect,windows] using u
  simpa using h (f _ a) (f _ b)
lemma loop_three : Loop 3 (fun x => x 1) := by
  refine ⟨fun _ _ _ _ h => h _ (by omega) (by omega),?_⟩
  intro w hp i j a b
  let v := sh w i
  have pv := sh_per hp i
  have e : v 0 = v 1 := by
    simpa [v,sh,Defect] using a
  have f : v (j-i) = v (j-i+1) := by
    simp only [Defect,sh,sub_add_cancel] at b
    unfold v sh;rw [show i+(j-i)=j by omega,show i+(j-i+1)=j+1 by omega];exact b
  have m : Periodic v (j-i) := by
    have tv : ∀ t, v (t%3)=v t := mod_per pv
    have k := tv (j-i)
    have l := tv (j-i+1)
    rw [← k,← l] at f
    intro t
    rw [← tv (t+(j-i)),← tv t]
    have r : (j-i)%3=0 ∨ (j-i)%3=1 ∨ (j-i)%3=2 := by omega
    rcases r with g|g|g
    · rw [show (t+(j-i))%3=t%3 by omega]
    · rw [g,show (j-i+1)%3=2 by omega] at f
      have := e.trans f
      have all (t : ℤ) : v (t%3)=v 2 := by
        rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with h|h|h <;> rw [h] <;> assumption
      rw [all,all]
    · rw [g,show (j-i+1)%3=0 by omega] at f
      have all (t : ℤ) : v (t%3)=v 0 := by
        rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with h|h|h <;> rw [h]
        · exact e.symm
        exact f
      rw [all,all]
  intro t
  have z := m (t-i)
  unfold v sh at z
  rwa [← add_assoc,show i+(t-i)=t by omega] at z

lemma game_stack {q : ℤ} (hq : 0 < q) (ho : q%2=1) : ∃ L, Loop q L := by
  classical
  by_cases l : q < 5
  · rcases show q=1 ∨ q=3 by omega with rfl|rfl
    · exact ⟨fun _ => true, fun _ _ _ _ _ => rfl,fun w hp i j _ _ => div_per hp (one_dvd _)⟩
    exact ⟨_,loop_three⟩
  have games : ∀ d, ∃ g, 0 < d → d < q → d%2=1 → Game d g := by
    intro d
    by_cases p : 0<d ∧ d<q ∧ d%2=1
    · obtain ⟨g,e⟩ := aux_games p.1 p.2.2
        (fun s hs ht he => game_stack hs he)
      exact ⟨g,fun _ _ _ => e⟩
    exact ⟨fun _ _ => true,by grind⟩
  choose G g using games
  refine ⟨color false q G,fun _ _ _ _ h => color_local _ _ h _,?_⟩
  intro w hp
  rcases rule hp (by omega) ho g false with h|h
  · exact from_windows h
  exact (Bool.false_ne_true h.1).elim
termination_by q.toNat
decreasing_by omega

lemma smaller_exists (q : ℤ) : ∃ G, Smaller q G := by
  classical
  have e : ∀ d, ∃ g, 0 < d → d < q → d%2=1 → Game d g := by
    intro d
    by_cases p : 0<d ∧ d<q ∧ d%2=1
    · obtain ⟨g,f⟩ := aux_games p.1 p.2.2 (fun _ a _ b => game_stack a b)
      exact ⟨g,fun _ _ _ => f⟩
    exact ⟨fun _ _ => true,by grind⟩
  choose G g using e
  exact ⟨G,g⟩

end CircleDB
end

/- The odd upper bound is the one already formalized in oeis-a006946.R2.H1.
   The following block through DeBruijnCycleUpper reuses that argument
   (@liquidk, in turn adapted from @BulletproofXXII, note #505395, PR #120579).
   See also N. Lichiardopol, Discrete Math. 306 (2006).
   We retain only the comparison in terms of rotation cycles, not the
   evaluation of their number or the odd-order lower bound. -/
/-! Parity and the single missing edge in a saturated odd rotation cycle. -/

namespace OddCycleParityScout

def equalEdges (g : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => g i = g (i + 1)

theorem card_equalEdges_succ (g : ℕ → Bool) (n : ℕ) :
    (equalEdges g (n + 1)).card = (equalEdges g n).card + (if g n = g (n + 1) then 1 else 0) := by
  unfold equalEdges
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases eq : g n = g (n + 1)
  · simp [eq]
  · simp [eq]

theorem equal_edge_parity (g : ℕ → Bool) (n : ℕ) :
    ((g n).toNat + n + (equalEdges g n).card) % 2 = (g 0).toNat % 2 := by
  induction n with
  | zero => simp [equalEdges]
  | succ n previous =>
    rw [card_equalEdges_succ]
    cases first : g n <;> cases second : g (n + 1) <;> simp_all [Bool.toNat] <;> omega

/-- With equal endpoints and even length, a path with at most one nonalternating
edge has none. -/
theorem alternates_on_even_path (g : ℕ → Bool) (n : ℕ) (even_length : Even n)
    (ends : g n = g 0)
    (one_gap : ∀ i < n, ∀ j < n, g i = g (i + 1) → g j = g (j + 1) → i = j) :
    ∀ i < n, g (i + 1) = !g i := by
  have few : (equalEdges g n).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    have mi := Finset.mem_filter.mp hi
    have mj := Finset.mem_filter.mp hj
    exact one_gap i (Finset.mem_range.mp mi.1) j (Finset.mem_range.mp mj.1) mi.2 mj.2
  have parity := equal_edge_parity g n
  rw [ends] at parity
  obtain ⟨k, hk⟩ := even_length
  have empty : (equalEdges g n).card = 0 := by omega
  intro i hi
  have different : g i ≠ g (i + 1) := fun eq =>
    (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, eq⟩⟩).ne' empty
  cases a : g i <;> cases b : g (i + 1) <;> simp_all

/-- If independent selected vertices cover all but one edge of a cycle, the
predecessor and successor of any remaining edge are both omitted, at a unique position. -/
theorem at_most_one_equal_edge {V : Type*} [Fintype V] [DecidableEq V] (next : Equiv.Perm V)
    (g : V → Bool) (independent : ∀ x, g x = true → g (next x) = false)
    (saturated : 2 * (Finset.univ.filter fun x => g x = true).card + 1 = Fintype.card V) :
    ∀ x y, g x = g (next x) → g y = g (next y) → x = y := by
  let chosen := Finset.univ.filter fun x => g x = true
  let predecessor := chosen.map next.symm.toEmbedding
  let remaining : Finset V := Finset.univ \ (chosen ∪ predecessor)
  have in_chosen (x : V) : x ∈ chosen ↔ g x = true := by simp [chosen]
  have in_predecessor (x : V) : x ∈ predecessor ↔ g (next x) = true := by
    constructor
    · intro h
      obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp h
      have forward : next x = y := by simpa using (congrArg next eq).symm
      rw [forward]
      exact (in_chosen y).mp hy
    · intro hx
      exact Finset.mem_map.mpr ⟨next x, (in_chosen _).mpr hx, next.symm_apply_apply _⟩
  have apart : Disjoint chosen predecessor := Finset.disjoint_left.mpr fun x hx hy =>
    Bool.false_ne_true ((independent x ((in_chosen x).mp hx)).symm.trans ((in_predecessor x).mp hy))
  have remaining_card : remaining.card = 1 := by
    change 2 * chosen.card + 1 = Fintype.card V at saturated
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint apart, Finset.card_map]
    omega
  have gap (x : V) (eq : g x = g (next x)) : x ∈ remaining := by
    have omitted : g x ≠ true := fun selected => Bool.false_ne_true
      ((selected.symm.trans (eq.trans (independent x selected))).symm)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun member =>
      (Finset.mem_union.mp member).elim (fun hc => omitted ((in_chosen x).mp hc))
        (fun hp => omitted (eq.trans ((in_predecessor x).mp hp)))⟩
  exact fun x y hx hy =>
    Finset.card_le_one.mp (by omega : remaining.card ≤ 1) x (gap x hx) y (gap y hy)

/-- A rotation-invariant block can contain at most half its vertices from an independent set. -/
theorem card_inter_le_half {V : Type*} [DecidableEq V] (next : Equiv.Perm V)
    (vertices selected : Finset V) (invariant : ∀ x ∈ vertices, next x ∈ vertices)
    (independent : ∀ x ∈ selected ∩ vertices, next x ∉ selected) :
    (selected ∩ vertices).card ≤ vertices.card / 2 := by
  let inside := selected ∩ vertices
  let moved := inside.map next.toEmbedding
  have disjoint : Disjoint inside moved := by
    refine Finset.disjoint_left.mpr ?_
    intro x in_inside in_moved
    obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp in_moved
    have h : next y = x := eq
    exact independent y hy (h.symm ▸ (Finset.mem_inter.mp in_inside).1)
  have subset : inside ∪ moved ⊆ vertices := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).2
    · obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp h
      have h : next y = x := eq
      exact h ▸ invariant y (Finset.mem_inter.mp hy).2
  have bound := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_map] at bound
  change inside.card ≤ vertices.card / 2
  omega

end OddCycleParityScout
namespace DeBruijnOddRuns

def advance {n : ℕ} (k : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem advance_val {n : ℕ} (k : ℕ) (i : Fin n) :
    (advance k i).val = (i.val + k) % n := rfl

@[simp] theorem advance_zero {n : ℕ} (i : Fin n) : advance 0 i = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

theorem advance_add {n : ℕ} (a b : ℕ) (i : Fin n) :
    advance (a + b) i = advance b (advance a i) := by
  apply Fin.ext
  simp [Nat.add_assoc]

theorem advance_comm {n : ℕ} (a b : ℕ) (i : Fin n) :
    advance a (advance b i) = advance b (advance a i) := by
  rw [← advance_add, ← advance_add, Nat.add_comm]

theorem finRotate_eq_advance {n : ℕ} (i : Fin n) :
    finRotate n i = advance 1 i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

def rotate (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := w (finRotate n i)
  invFun w i := w ((finRotate n).symm i)
  left_inv w := funext fun i => congrArg w ((finRotate n).apply_symm_apply i)
  right_inv w := funext fun i => congrArg w ((finRotate n).symm_apply_apply i)

theorem rotate_pow_apply {n : ℕ} (k : ℕ) (w : Fin n → Bool) (i : Fin n) :
    ((rotate n ^ k) w) i = w (advance k i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((rotate n ^ k) w) (finRotate n i) = _
    rw [ih, finRotate_eq_advance, Nat.add_comm k 1, advance_add]

theorem rotate_pow_length (n : ℕ) : rotate n ^ n = 1 := by
  ext w i
  rw [rotate_pow_apply]
  change w (advance n i) = w i
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

/-- The word 0^(n-2j)(10)^j, in left-to-right coordinate order. -/
def runWord (n j : ℕ) (i : Fin n) : Bool :=
  decide (n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0)

theorem runWord_true_iff {n j : ℕ} (i : Fin n) :
    runWord n j i = true ↔ n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0 := by
  simp [runWord]

theorem runWord_false_iff {n j : ℕ} (i : Fin n) :
    runWord n j i = false ↔ ¬(n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0) := by
  simp [runWord]

/-- The first one is the only one whose cyclic two-step predecessor is zero. -/
theorem runWord_marker {n j : ℕ} (hj : 0 < j) (hp : 2 * j < n) (i : Fin n) :
    (runWord n j i = true ∧ runWord n j (advance (n - 2) i) = false) ↔
      i.val = n - 2 * j := by
  rw [runWord_true_iff, runWord_false_iff, advance_val]
  have hi := i.isLt
  constructor
  · rintro ⟨⟨h, parity⟩, omitted⟩
    by_contra! neq
    have gap : n - 2 * j + 2 ≤ i.val := by omega
    have hsum : i.val + (n - 2) = (i.val - 2) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < n)] at omitted
    exact omitted ⟨by omega, by omega⟩
  · intro eq
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases h : i.val < 2
    · have e : i.val + (n - 2) = n - 1 := by omega
      rw [e, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      omega
    · have e : i.val + (n - 2) = (i.val - 2) + n := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < n)]
      omega

theorem runWord_pow_fixed {n j k : ℕ} (hj : 0 < j) (hp : 2 * j < n) (hk : k < n)
    (h : (rotate n ^ k) (runWord n j) = runWord n j) : k = 0 := by
  let i : Fin n := ⟨n - 2 * j, by omega⟩
  obtain ⟨ha, hb⟩ := (runWord_marker hj hp i).mpr rfl
  have ha' := congrFun h i
  have hb' := congrFun h (advance (n - 2) i)
  rw [rotate_pow_apply] at ha' hb'
  rw [advance_comm k (n - 2)] at hb'
  have eq := (runWord_marker hj hp (advance k i)).mp ⟨ha'.trans ha, hb'.trans hb⟩
  have hmod : (n - 2 * j) + k ≡ (n - 2 * j) + 0 [MOD n] := by
    change (i.val + k) % n = (i.val + 0) % n
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    exact eq
  have := Nat.ModEq.add_left_cancel' (n - 2 * j) hmod
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hk] using this

/-- Every nontrivial 0^(n-2j)(10)^j has its full rotation orbit. -/
theorem runWord_rotations_injective {n j : ℕ} (hj : 0 < j) (hp : 2 * j < n) :
    Function.Injective (fun k : Fin n => (rotate n ^ k.val) (runWord n j)) := by
  suffices ordered : ∀ {k l : Fin n}, k.val ≤ l.val →
      (rotate n ^ k.val) (runWord n j) = (rotate n ^ l.val) (runWord n j) → k = l by
    intro k l h
    rcases le_total k.val l.val with hle | hle
    · exact ordered hle h
    · exact (ordered hle h.symm).symm
  intro k l hle h
  have he : l.val = k.val + (l.val - k.val) := by omega
  rw [he, pow_add, Equiv.Perm.mul_apply] at h
  have eq := (rotate n ^ k.val).injective h
  have := runWord_pow_fixed hj hp (by have := l.isLt; omega) eq.symm
  exact Fin.ext (by omega)

end DeBruijnOddRuns

namespace DeBruijnOddRuns

theorem advance_eq_finRotate {n : ℕ} (i : Fin n) : advance 1 i = finRotate n i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

theorem rotate_pow_residue (n k : ℕ) : rotate n ^ (k % n) = rotate n ^ k := by
  calc
    rotate n ^ (k % n) = rotate n ^ (k % n + n * (k / n)) := by
      rw [pow_add, pow_mul, rotate_pow_length, one_pow, mul_one]
    _ = rotate n ^ k := congrArg (rotate n ^ ·) (Nat.mod_add_div k n)

theorem rotate_next {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    (rotate n ^ (advance 1 i).val) w = rotate n ((rotate n ^ i.val) w) := by
  rw [advance_val, rotate_pow_residue, pow_succ', Equiv.Perm.mul_apply]

theorem finRotate_ne_self {n : ℕ} (hn : 1 < n) (i : Fin n) : finRotate n i ≠ i := by
  intro eq
  rw [← advance_eq_finRotate] at eq
  have he : i.val + 1 ≡ i.val + 0 [MOD n] := by
    simpa only [Nat.ModEq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, advance_val] using
      (congrArg Fin.val eq)
  have := Nat.ModEq.add_left_cancel' i.val he
  simp [Nat.ModEq, Nat.mod_eq_of_lt hn] at this

/-- Two omitted endpoints of an even wrapped path through a saturated cycle force
every other interior position, starting at zero. -/
theorem fill_even_interval {n last : ℕ} (hlast : last < n) (g : Fin n → Bool)
    (even_length : Even (last + 1))
    (start_false : g ⟨n - 1, by omega⟩ = false)
    (last_false : g ⟨last, hlast⟩ = false)
    (independent : ∀ i, g i = true → g (finRotate n i) = false)
    (saturated : 2 * (Finset.univ.filter fun x => g x = true).card + 1 = n) :
    ∀ i : Fin n, i.val < last → Even i.val → g i = true := by
  let first : Fin n := ⟨n - 1, by omega⟩
  let path (t : ℕ) := g (advance t first)
  have hstart : path 0 = false := by simpa [path, first] using start_false
  have from_first (i : Fin n) : advance (i.val + 1) first = i := by
    apply Fin.ext
    rw [advance_val, show first.val + (i.val + 1) = i.val + n by dsimp [first]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hlast' : path (last + 1) = false := by
    change g (advance (last + 1) first) = false
    rw [from_first ⟨last, hlast⟩]
    exact last_false
  have hstep (t : ℕ) : advance (t + 1) first = finRotate n (advance t first) := by
    rw [advance_add, advance_eq_finRotate]
  have hgap := OddCycleParityScout.at_most_one_equal_edge (finRotate n) g independent
    (by simpa only [Fintype.card_fin] using saturated)
  have unique_gap : ∀ i < last + 1, ∀ j < last + 1,
      path i = path (i + 1) → path j = path (j + 1) → i = j := by
    intro i hi j hj eqi eqj
    have a := hgap (advance i first) (advance j first)
      (by simpa only [path, hstep] using eqi) (by simpa only [path, hstep] using eqj)
    have he : first.val + i ≡ first.val + j [MOD n] := by
      exact congrArg Fin.val a
    have h := Nat.ModEq.add_left_cancel' first.val he
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i < n),
      Nat.mod_eq_of_lt (by omega : j < n)] using h
  have alternates := OddCycleParityScout.alternates_on_even_path path (last + 1) even_length
    (hlast'.trans hstart.symm) unique_gap
  have values (t : ℕ) (ht : t ≤ last + 1) : path t = decide (t % 2 = 1) := by
    induction t with
    | zero => simp [hstart]
    | succ t ih =>
      rw [alternates t (by omega), ih (by omega)]
      by_cases parity : t % 2 = 1
      · have next : (t + 1) % 2 ≠ 1 := by omega
        simp [parity, next]
      · have next : (t + 1) % 2 = 1 := by omega
        simp [parity, next]
  intro i hi hEven
  have oddStep : (i.val + 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hEven
    omega
  have checked := values (i.val + 1) (by omega)
  change g (advance (i.val + 1) first) = decide ((i.val + 1) % 2 = 1) at checked
  simpa only [from_first, oddStep, decide_true] using checked

end DeBruijnOddRuns

namespace DeBruijnOddChain

open OMA.S_oeis_a006946 DeBruijnOddRuns

theorem prev_index {n i : ℕ} (hi : i < n) :
    (i + (n - 1)) % n = if i = 0 then n - 1 else i - 1 := by
  by_cases h : i = 0
  · simp [h, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · rw [if_neg h, show i + (n - 1) = (i - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i - 1 < n)]

theorem add_mod_ne_start {n p i : ℕ} (hp : p < n) (hi : 0 < i) (hin : i < n) :
    (i + p) % n ≠ p := by
  intro h
  have eq : p + i ≡ p + 0 [MOD n] := by
    simpa [Nat.ModEq, Nat.add_comm p i, Nat.mod_eq_of_lt hp] using h
  have := Nat.ModEq.add_left_cancel' p eq
  simp [Nat.ModEq, Nat.mod_eq_of_lt hin, hi.ne'] at this

theorem initial_edges {n : ℕ} (hn : 2 < n) :
    deBruijnAdj (fun _ => false) ((rotate n ^ (n - 1)) (runWord n 1)) ∧
      deBruijnAdj ((rotate n ^ (n - 2)) (runWord n 1)) (fun _ => false) := by
  let a := (rotate n ^ (n - 1)) (runWord n 1)
  let b := (rotate n ^ (n - 2)) (runWord n 1)
  have zeroPrefix (i : ℕ) (hi : i + 1 < n) : a ⟨i, by omega⟩ = false := by
    change ((rotate n ^ (n - 1)) (runWord n 1)) _ = false
    rw [rotate_pow_apply, runWord_false_iff, advance_val]
    rw [prev_index (show i < n by omega)]
    split <;> omega
  have last : a ⟨n - 1, by omega⟩ = true := by
    change ((rotate n ^ (n - 1)) (runWord n 1)) _ = true
    rw [rotate_pow_apply, runWord_true_iff, advance_val, prev_index (by omega)]
    simp only [if_neg (by omega : n - 1 ≠ 0)]
    omega
  have first : b ⟨0, by omega⟩ = true := by
    change ((rotate n ^ (n - 2)) (runWord n 1)) _ = true
    rw [rotate_pow_apply, runWord_true_iff, advance_val]
    simp [Nat.mod_eq_of_lt (show n - 2 < n by omega)]
  have overlap (i : ℕ) (hi : i + 1 < n) :
      b ⟨i + 1, hi⟩ = a ⟨i, by omega⟩ := by
    change ((rotate n ^ (n - 2)) (runWord n 1)) _ = ((rotate n ^ (n - 1)) (runWord n 1)) _
    rw [rotate_pow_apply, rotate_pow_apply]
    apply congrArg (runWord n 1)
    apply Fin.ext
    simp only [advance_val]
    rw [show i + 1 + (n - 2) = i + (n - 1) by omega]
  refine ⟨⟨?_, Or.inl (fun i hi => (zeroPrefix i hi).symm)⟩,
    ⟨?_, Or.inl (fun i hi => (overlap i hi).trans (zeroPrefix i hi))⟩⟩
  · intro e
    exact Bool.false_ne_true ((congrFun e ⟨n - 1, by omega⟩).trans last)
  · intro e
    exact Bool.false_ne_true ((congrFun e ⟨0, by omega⟩).symm.trans first)

theorem step_edges {n j : ℕ} (hj : 0 < j) (hp : 2 * (j + 1) < n) :
    deBruijnAdj (runWord n j) ((rotate n ^ (n - 1)) (runWord n (j + 1))) ∧
      deBruijnAdj ((rotate n ^ (n - 2 * j - 2)) (runWord n (j + 1)))
        ((rotate n ^ (n - 2 * j - 1)) (runWord n j)) := by
  let p := n - 2 * j
  have p_lt : p < n := by dsimp [p]; omega
  have p_ge : 3 ≤ p := by dsimp [p]; omega
  have next_p : n - 2 * (j + 1) = p - 2 := by dsimp [p]; omega
  have old_p : n - 2 * j = p := rfl
  have first_shift : shiftsTo (runWord n j) ((rotate n ^ (n - 1)) (runWord n (j + 1))) := by
    intro i hi
    rw [rotate_pow_apply]
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, runWord_true_iff, advance_val, Fin.val_mk, Fin.val_mk,
      prev_index (by omega), next_p]
    split <;> dsimp [p] at * <;> omega
  have second_shift : shiftsTo ((rotate n ^ (p - 2)) (runWord n (j + 1)))
      ((rotate n ^ (p - 1)) (runWord n j)) := by
    intro i hi
    rw [rotate_pow_apply, rotate_pow_apply]
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, runWord_true_iff, advance_val, advance_val, Fin.val_mk, Fin.val_mk,
      next_p, old_p, show i + (p - 1) = (i + 1) + (p - 2) by omega]
    have ne := add_mod_ne_start (p := p - 2) (by omega) (by omega : 0 < i + 1) hi
    omega
  refine ⟨⟨?_, Or.inl first_shift⟩, ⟨?_, Or.inl second_shift⟩⟩
  · intro e
    let i : Fin n := ⟨n - 1, by omega⟩
    have a : runWord n j i = false := by
      rw [runWord_false_iff]
      dsimp [i]
      omega
    have b : ((rotate n ^ (n - 1)) (runWord n (j + 1))) i = true := by
      rw [rotate_pow_apply, runWord_true_iff, advance_val, prev_index i.isLt]
      dsimp [i]
      rw [if_neg (by omega : n - 1 ≠ 0)]
      omega
    exact Bool.false_ne_true (a.symm.trans ((congrFun e i).trans b))
  · intro e
    let i : Fin n := ⟨0, by omega⟩
    have a : ((rotate n ^ (p - 2)) (runWord n (j + 1))) i = true := by
      rw [rotate_pow_apply, runWord_true_iff, advance_val, next_p]
      dsimp [i]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 2 < n)]
      omega
    have b : ((rotate n ^ (p - 1)) (runWord n j)) i = false := by
      rw [rotate_pow_apply, runWord_false_iff, advance_val, old_p]
      dsimp [i]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < n)]
      omega
    exact Bool.false_ne_true (b.symm.trans ((congrFun e i).symm.trans a))

/-- Saturation measured via one copy of the complete rotation orbit. -/
def Saturated {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) : Prop :=
  2 * (Finset.univ.filter fun i : Fin n => (rotate n ^ i.val) w ∈ S).card + 1 = n

theorem saturated_iff_inter {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool)
    (hinj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w)) :
    Saturated S w ↔ 2 * (S ∩ Finset.univ.image (fun i : Fin n => (rotate n ^ i.val) w)).card + 1 = n := by
  let f (i : Fin n) := (rotate n ^ i.val) w
  have eq : S ∩ Finset.univ.image f = (Finset.univ.filter fun i : Fin n => f i ∈ S).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hS, hIm⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hIm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hS⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hs, Finset.mem_image.mpr ⟨i, hu, rfl⟩⟩
  change Saturated S w ↔ 2 * (S ∩ Finset.univ.image f).card + 1 = n
  rw [eq, Finset.card_image_of_injective _ hinj]
  rfl

theorem shifts_rotate {n : ℕ} (w : Fin n → Bool) : shiftsTo w (rotate n w) := by
  intro i hi
  change w ⟨i + 1, hi⟩ = w (finRotate n ⟨i, by omega⟩)
  rw [← advance_eq_finRotate]
  apply congrArg w
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hi]

theorem independent_cycle {n : ℕ} (hn : 1 < n) {S : Finset (Fin n → Bool)}
    (hS : isIndependent S) (w : Fin n → Bool)
    (hinj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w))
    (i : Fin n) (hi : (rotate n ^ i.val) w ∈ S) :
    (rotate n ^ (finRotate n i).val) w ∉ S := by
  intro hv
  apply hS _ hi _ hv
  refine ⟨fun he => finRotate_ne_self hn i (hinj he).symm, Or.inl ?_⟩
  rw [← advance_eq_finRotate]
  rw [rotate_next]
  exact shifts_rotate _

theorem parity_offset {n j : ℕ} (hn : Odd n) (hj : 2 * j < n) :
    Even (n - 2 * j + 1) := by
  obtain ⟨m, hm⟩ := hn
  exact ⟨m - j + 1, by omega⟩

/-- Under saturation of the indicated run-family, the all-zero vertex forces
the even rotations in the initial zero run of each family member. -/
theorem force_initial_even_rotations {n : ℕ} (hn : Odd n) (hn3 : 2 < n)
    {S : Finset (Fin n → Bool)} (hS : isIndependent S) (hz : (fun _ => false) ∈ S)
    (sat : ∀ j : ℕ, 0 < j → 2 * j < n → Saturated S (runWord n j)) :
    ∀ (j : ℕ), 0 < j → 2 * j < n →
      ∀ i : Fin n, i.val < n - 2 * j → Even i.val → (rotate n ^ i.val) (runWord n j) ∈ S := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hjn i hi he
    let w := runWord n (j + 1)
    let last := n - 2 * (j + 1)
    let g (k : Fin n) : Bool := decide ((rotate n ^ k.val) w ∈ S)
    have hlast : last < n := by dsimp [last]; omega
    have independent (k : Fin n) (hk : g k = true) : g (finRotate n k) = false := by
      apply decide_eq_false_iff_not.mpr
      exact independent_cycle (by omega) hS w (runWord_rotations_injective hj hjn) k
        (of_decide_eq_true hk)
    have sat' : 2 * (Finset.univ.filter fun k => g k = true).card + 1 = n := by
      simpa only [g, decide_eq_true_eq, w, Saturated] using sat (j + 1) hj hjn
    have endpoints : (rotate n ^ (n - 1)) w ∉ S ∧ (rotate n ^ last) w ∉ S := by
      by_cases hj0 : j = 0
      · subst j
        obtain ⟨a, b⟩ := initial_edges hn3
        exact ⟨fun h => hS _ hz _ h a, fun h => hS _ h _ hz b⟩
      · have ha : runWord n j ∈ S := by
          let z : Fin n := ⟨0, by omega⟩
          simpa [z] using ih (by omega) (by omega) z (by dsimp [z]; omega)
            (show Even 0 by decide)
        let old : Fin n := ⟨n - 2 * j - 1, by omega⟩
        have evenOld : Even old.val := by
          obtain ⟨m, hm⟩ := hn
          refine ⟨m - j, ?_⟩
          dsimp [old]
          omega
        have hb := ih (by omega) (by omega) old (by dsimp [old]; omega) evenOld
        obtain ⟨a, b⟩ := step_edges (by omega : 0 < j) hjn
        have heq : last = n - 2 * j - 2 := by dsimp [last]; omega
        exact ⟨fun h => hS _ ha _ h a, fun h => hS _ (heq ▸ h) _ hb b⟩
    exact of_decide_eq_true (fill_even_interval hlast g (parity_offset hn hjn)
      (decide_eq_false_iff_not.mpr endpoints.1) (decide_eq_false_iff_not.mpr endpoints.2)
      independent sat' i hi he)

/-- The bitwise complement is an involutive permutation of the words. -/
def complement (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

@[simp] theorem complement_apply {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    complement n w i = !(w i) := rfl

theorem complement_involution {n : ℕ} (w : Fin n → Bool) :
    complement n (complement n w) = w := funext fun _ => Bool.not_not _

def complemented {n : ℕ} (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  S.map (complement n).toEmbedding

theorem mem_complemented {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) :
    w ∈ complemented S ↔ complement n w ∈ S := by
  constructor
  · intro hw
    obtain ⟨v, hv, h⟩ := Finset.mem_map.mp hw
    change complement n v = w at h
    rw [← h, complement_involution]
    exact hv
  · intro hw
    exact Finset.mem_map.mpr ⟨complement n w, hw, complement_involution w⟩

theorem independent_complemented {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : isIndependent S) : isIndependent (complemented S) := by
  intro u hu v hv hadj
  apply hS _ ((mem_complemented S u).mp hu) _ ((mem_complemented S v).mp hv)
  exact ⟨fun he => hadj.1 ((complement n).injective he),
    hadj.2.imp (fun h i hi => congrArg (!·) (h i hi)) (fun h i hi => congrArg (!·) (h i hi))⟩

theorem complement_rotate {n : ℕ} (w : Fin n → Bool) (k : ℕ) :
    complement n ((rotate n ^ k) w) = (rotate n ^ k) (complement n w) := by
  funext i
  simp only [rotate_pow_apply, complement_apply]

theorem saturated_complemented {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) :
    Saturated (complemented S) w ↔ Saturated S (complement n w) := by
  simp only [Saturated, mem_complemented, complement_rotate]

theorem alternating_word_adj {n m : ℕ} (hn : n = 2 * m + 1) :
    deBruijnAdj (runWord n m) (complement n (runWord n m)) := by
  have shape (i : Fin n) : runWord n m i = decide (i.val % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, decide_eq_true_eq, show n - 2 * m = 1 by omega]
    omega
  refine ⟨?_, Or.inl ?_⟩
  · intro e
    have h := congrFun e ⟨0, by omega⟩
    simp [shape] at h
  · intro i hi
    rw [complement_apply, shape, shape]
    change decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1)
    by_cases h : i % 2 = 1
    · have next : (i + 1) % 2 ≠ 1 := by omega
      simp [h, next]
    · have next : (i + 1) % 2 = 1 := by omega
      simp [h, next]

/-- With both constants selected, not every full rotation orbit can be saturated. -/
theorem two_constants_force_defect {n : ℕ} (hn : Odd n) (hn3 : 2 < n)
    {S : Finset (Fin n → Bool)} (hS : isIndependent S)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (sat : ∀ w : Fin n → Bool, Function.Injective (fun i : Fin n => (rotate n ^ i.val) w) →
      Saturated S w) :
    False := by
  obtain ⟨m, hm⟩ := hn
  have odd : Odd n := ⟨m, hm⟩
  have zero_compl : (fun _ => false) ∈ complemented S := by
    exact (mem_complemented S _).mpr ho
  have satRun (j : ℕ) (hj : 0 < j) (hjn : 2 * j < n) : Saturated S (runWord n j) :=
    sat _ (runWord_rotations_injective hj hjn)
  have satCompl (j : ℕ) (hj : 0 < j) (hjn : 2 * j < n) :
      Saturated (complemented S) (runWord n j) := by
    apply (saturated_complemented S _).mpr
    apply sat
    intro i k eq
    apply runWord_rotations_injective hj hjn
    apply (complement n).injective
    simpa only [complement_rotate] using eq
  let z : Fin n := ⟨0, by omega⟩
  have zlt : z.val < n - 2 * m := by dsimp [z]; omega
  have evenZ : Even z.val := show Even 0 by decide
  have a : runWord n m ∈ S := by
    simpa [z] using force_initial_even_rotations odd hn3 hS hz satRun m (by omega)
      (by omega) z zlt evenZ
  have b : runWord n m ∈ complemented S := by
    simpa [z] using force_initial_even_rotations odd hn3 (independent_complemented hS) zero_compl satCompl
      m (by omega) (by omega) z zlt evenZ
  exact hS _ a _ ((mem_complemented S _).mp b) (alternating_word_adj (by omega))

end DeBruijnOddChain

namespace DeBruijnCycleUpper

open OMA.S_oeis_a006946 DeBruijnOddRuns DeBruijnOddChain Equiv.Perm
open scoped BigOperators

abbrev Word (n : ℕ) := Fin n → Bool

theorem fixed_iff_constants {n : ℕ} (hn : 0 < n) (w : Word n) :
    rotate n w = w ↔ w = (fun _ => false) ∨ w = (fun _ => true) := by
  constructor
  · intro fixed
    let z : Fin n := ⟨0, hn⟩
    have value (i : Fin n) : w i = w z := by
      have atzero := congrFun (pow_apply_eq_self_of_apply_eq_self fixed i.val) z
      rw [rotate_pow_apply] at atzero
      have eq : advance i.val z = i := Fin.ext (by simp [z, Nat.mod_eq_of_lt i.isLt])
      rwa [eq] at atzero
    cases h : w z
    · exact Or.inl (funext fun i => (value i).trans h)
    · exact Or.inr (funext fun i => (value i).trans h)
  · rintro (rfl | rfl) <;> rfl

theorem factor_length_dvd {n : ℕ} {c : Equiv.Perm (Word n)}
    (hc : c ∈ (rotate n).cycleFactorsFinset) : c.support.card ∣ n := by
  obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  exact ((isCycleOn_support_of_mem_cycleFactorsFinset hc).pow_apply_eq hx).mp (by simp [rotate_pow_length])

theorem full_orbit_factor {n : ℕ} (hn : 1 < n) (w : Word n)
    (inj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w)) :
    ∃ c ∈ (rotate n).cycleFactorsFinset,
      c.support = Finset.univ.image (fun i : Fin n => (rotate n ^ i.val) w) := by
  classical
  have moved : w ∈ (rotate n).support := by
    rw [mem_support]
    intro eq
    have h : (⟨1, hn⟩ : Fin n) = ⟨0, by omega⟩ := inj (by simpa using eq)
    exact Nat.one_ne_zero (congrArg Fin.val h)
  let c := (rotate n).cycleOf w
  have hc : c ∈ (rotate n).cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr moved
  have hw : w ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc w).mp rfl
  have cycle := isCycleOn_support_of_mem_cycleFactorsFinset hc
  refine ⟨c, hc, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := cycle.exists_pow_eq hw hx
    have bound := Nat.le_of_dvd (by omega : 0 < n) (factor_length_dvd hc)
    exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
  · intro hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have h := (zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
      (g := rotate n) (c := ⟨c, hc⟩) (x := w) (m := (k.val : ℤ))).mpr hw
    simpa using h

/-- The odd necklace upper bound expressed using permutation cycle factors. -/
theorem odd_cycle_upper {n : ℕ} (hn : Odd n) (hn3 : 2 < n) :
    2 * indepNum n + ((rotate n).cycleFactorsFinset.card + 2) ≤ 2 ^ n + 2 := by
  classical
  obtain ⟨S, independent, maximal⟩ := OMA.R_oeis_a006946_R2.maximum_exists n
  let R := rotate n
  let C := R.cycleFactorsFinset
  let z : Word n := fun _ => false
  let o : Word n := fun _ => true
  have zo : z ≠ o := fun h => Bool.false_ne_true (congrFun h (⟨0, by omega⟩ : Fin n))
  let constants : Finset (Word n) := {z, o}
  have ccard : constants.card = 2 := by simp [constants, zo]
  have csupp : R.support = Finset.univ \ constants := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, constants, Finset.mem_insert,
      Finset.mem_singleton, mem_support, R, z, o]
    exact not_congr (fixed_iff_constants (by omega) w)
  have suppSize : R.support.card + 2 = 2 ^ n := by
    rw [csupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), ccard, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have : 2 ≤ 2 ^ n := by
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have factorsSeparate : (↑C : Set (Equiv.Perm (Word n))).PairwiseDisjoint support := by
    intro a ha b hb ne
    exact (cycleFactorsFinset_pairwise_disjoint R ha hb ne).disjoint_support
  have partition : R.support = C.biUnion support := by
    ext w
    rw [mem_support_iff_mem_support_of_mem_cycleFactorsFinset, Finset.mem_biUnion]
  have partSelected : S ∩ R.support = C.biUnion (fun c => S ∩ c.support) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hs, hr⟩ := Finset.mem_inter.mp hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp (partition ▸ hr)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hs, hw'⟩⟩
    · intro hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hs, hC⟩ := Finset.mem_inter.mp hw'
      exact Finset.mem_inter.mpr ⟨hs, partition.symm ▸ Finset.mem_biUnion.mpr ⟨c, hc, hC⟩⟩
  have cOdd (c : Equiv.Perm (Word n)) (hc : c ∈ C) : Odd c.support.card :=
    hn.of_dvd_nat (factor_length_dvd hc)
  let upper := ∑ c ∈ C, c.support.card / 2
  have sumCard : 2 * upper + C.card = R.support.card := by
    rw [partition, Finset.card_biUnion factorsSeparate]
    change 2 * (∑ c ∈ C, c.support.card / 2) + C.card = _
    have ones : (∑ _c ∈ C, (1 : ℕ)) = C.card := by simp
    rw [Finset.mul_sum, ← ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨m, hm⟩ := cOdd c hc
    omega
  have component (c : Equiv.Perm (Word n)) (hc : c ∈ C) :
      (S ∩ c.support).card ≤ c.support.card / 2 := by
    have cycle := isCycleOn_support_of_mem_cycleFactorsFinset hc
    apply OddCycleParityScout.card_inter_le_half R c.support S
    · intro x hx
      exact cycle.apply_mem_iff.mpr hx
    · intro x hx hy
      have hpart := Finset.mem_inter.mp hx
      have he : c x = R x := (mem_cycleFactorsFinset_iff.mp hc).2 x hpart.2
      have hne : x ≠ R x := (mem_support.mp hpart.2).symm.trans_eq he
      exact independent _ hpart.1 _ hy ⟨hne, Or.inl (DeBruijnOddChain.shifts_rotate x)⟩
  have selectedSeparate : (↑C : Set (Equiv.Perm (Word n))).PairwiseDisjoint
      (fun c => S ∩ c.support) := by
    intro a ha b hb ne
    exact (factorsSeparate ha hb ne).mono Finset.inter_subset_right Finset.inter_subset_right
  have selSum : (S ∩ R.support).card = ∑ c ∈ C, (S ∩ c.support).card := by
    rw [partSelected, Finset.card_biUnion selectedSeparate]
  have nonconstantBound : (S ∩ R.support).card ≤ upper := by
    rw [selSum]
    exact Finset.sum_le_sum component
  have constantSubset : S \ R.support ⊆ constants := by
    intro x hx
    obtain ⟨_, hnc⟩ := Finset.mem_sdiff.mp hx
    by_contra he
    exact hnc (by simp [csupp, he])
  have constantBound := Finset.card_le_card constantSubset
  rw [ccard] at constantBound
  have cardinal := Finset.card_inter_add_card_sdiff S R.support
  have bound : S.card ≤ upper + 1 := by
    by_contra! tooMany
    have satEq : (S ∩ R.support).card = upper := by omega
    have cEq : S \ R.support = constants :=
      Finset.eq_of_subset_of_card_le constantSubset (by rw [ccard]; omega)
    have zeroIn : z ∈ S := (Finset.mem_sdiff.mp (cEq.symm ▸ (by simp [constants] : z ∈ constants))).1
    have oneIn : o ∈ S := (Finset.mem_sdiff.mp (cEq.symm ▸ (by simp [constants] : o ∈ constants))).1
    apply two_constants_force_defect hn hn3 independent zeroIn oneIn
    intro w inj
    obtain ⟨c, hc, hcEq⟩ := full_orbit_factor (by omega) w inj
    have eqSums : (∑ c ∈ C, (S ∩ c.support).card) = ∑ c ∈ C, c.support.card / 2 :=
      selSum.symm.trans satEq
    have satC := (Finset.sum_eq_sum_iff_of_le component).mp eqSums c hc
    have fullSize : c.support.card = n := by
      rw [hcEq, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    apply (saturated_iff_inter S w inj).mpr
    rw [← hcEq, satC, fullSize]
    obtain ⟨k, hk⟩ := hn
    omega
  change 2 * indepNum n + (C.card + 2) ≤ 2 ^ n + 2
  omega

end DeBruijnCycleUpper

/- Pass from integer-indexed windows to finite de Bruijn words. The two constant
vertices can be added because the cut avoids all their nonconstant neighbors. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

abbrev Vtx (m : ℕ) := Fin m → Bool
def pre (x : Vtx (m+1)) : Vtx m := fun i => x i.castSucc
def post (x : Vtx (m+1)) : Vtx m := fun i => x i.succ
lemma pre_rot (x : Vtx (m+1)) : pre (DeBruijnOddRuns.rotate (m+1) x) = post x := by
  funext i
  exact (shifts_rotate x i.val (by have := i.isLt;omega)).symm
lemma link {x y : Vtx (m+1)} (h : shiftsTo x y) : post x = pre y := by
  funext i
  exact h i.val (by have := i.isLt;omega)

def pad (x : Vtx m) : SeqB :=
  fun i => if h : 1 ≤ i ∧ i ≤ m then x ⟨(i-1).toNat,by omega⟩ else false
def hue (G : Aux) (x : Vtx m) := color true (↑m+2) G (pad x)
lemma pad_at (x : Vtx m) (t : ℤ) (a : 1 ≤ t) (b : t ≤ m) :
    pad x t = x ⟨(t-1).toNat, by omega⟩ := dif_pos ⟨a,b⟩

/-- Both orientations of a single jump give the same color. -/
lemma hue_jump (x : Vtx m) (b : Bool) (d : ℤ) (l : 1 ≤ d) (r : d < m)
    (v : ∀ i : Fin m, x i = if (i.val : ℤ) < d then b else !b) (G : Aux) :
    hue G x = tr d false := by
  have e : ∀ t : ℤ, 1 ≤ t → t ≤ (↑m+2)-2 → pad x t = if t ≤ d then b else !b := by
    intro t a u
    rw [pad_at _ _ a (by omega),v]
    simp only
    split <;> split <;> first | rfl | omega
  cases b with
  | true =>
    have flat : Flat (↑m+2) (pad x) d := by
      refine ⟨by omega,by omega,fun i a z => ?_⟩
      rw [e i a z];simp
    exact color_flat flat G true
  | false =>
    have y (i : ℤ) (h : Rise (pad x) i) (a : 1 ≤ i) (u : i < 1+(↑m+2)-3) : i=d := by
      obtain ⟨u₁,u₂⟩ := h
      rw [e _ a (by omega)] at u₁
      rw [e _ (by omega) (by omega)] at u₂
      split at u₁ <;> split at u₂ <;> first | contradiction | omega
    have rise : Rise (pad x) d := by
      constructor
      · rw [e _ l (by omega),if_pos le_rfl]
      rw [e _ (by omega) (by omega),if_neg (by omega)];rfl
    have f : Frame (pad x) 1 (1+(↑m+2)-3) d d := by
      refine ⟨l,le_rfl,by omega,rise,rise,?_,?_⟩
      · intro i h a;by_contra! p;have := y i h a (by omega);omega
      intro i h a;by_contra! p;have := y i h (by omega) a;omega
    have z : ∀ u, 1 ≤ u → u < d → ¬Act (pad x) u := by
      intro u a g h
      have := y u h.rise a (by omega);omega
    refine color_hit (b:=tr d false) (G:=G) (q:=↑m+2) (x:=pad x) ?_ true
    refine ⟨pad x,1,d,d,0,pairList 1 d,0,?_,f,no_span z,?_⟩
    · intro t _ _;simp [sh]
    change tr d false = tr (d-1) true
    unfold tr
    split <;> split <;> first | rfl | omega

end CircleDB
end

noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def ArcOK (G : Aux) (x : Vtx (m+1)) : Prop :=
  (∃ b, x = fun _ => b) ∨ (hue G (pre x) = false ∧ hue G (post x) = true)

def chosen (G : Aux) (m : ℕ) : Finset (Vtx (m+1)) := by
  classical
  exact Finset.univ.filter (ArcOK G)

lemma chosen_mem (x : Vtx (m+1)) : x ∈ chosen G m ↔ ArcOK G x := by
  classical
  simp [chosen]

lemma into_constant (x : Vtx (m+1)) (b : Bool) (hm : 2 ≤ m)
    (s : post x = fun _ => b) (t : hue G (pre x) = false) (u : hue G (post x) = true) : False := by
  by_cases h : x ⟨0,by omega⟩ = b
  · have p : pre x = post x := by
      rw [s]
      funext i
      change x i.castSucc = b
      by_cases z : i.val = 0
      · rwa [show i.castSucc = ⟨0,by omega⟩ from Fin.ext z]
      have e := congrFun s ⟨i.val-1, by omega⟩
      exact (congrArg x (show i.castSucc = (⟨i.val-1, by omega⟩ : Fin m).succ from
        Fin.ext (by simp only [Fin.val_castSucc,Fin.val_succ];omega))).trans e
    rw [p,u] at t; contradiction
  have z := hue_jump (pre x) (!b) 1 le_rfl (by omega) (by
    intro i
    change x i.castSucc = _
    split
    · rename_i a
      rw [show i.castSucc = ⟨0,by omega⟩ from Fin.ext (by simp;omega)]
      exact (show ∀ b c : Bool, b ≠ c → b = !c by decide) _ _ h
    rename_i a
    rw [Bool.not_not]
    exact (congrArg x (show i.castSucc = (⟨i.val-1, by omega⟩ : Fin m).succ from
      Fin.ext (by simp only [Fin.val_castSucc,Fin.val_succ];omega))).trans (congrFun s _)) G
  rw [t] at z
  exact Bool.false_ne_true z

lemma out_constant (x : Vtx (m+1)) (b : Bool) (hm : 2 ≤ m) (ho : m%2=1)
    (s : pre x = fun _ => b) (t : hue G (pre x) = false) (u : hue G (post x) = true) : False := by
  by_cases h : x (Fin.last m) = b
  · have p : post x = pre x := by
      rw [s]
      funext i
      change x i.succ = b
      by_cases z : i.val+1=m
      · rwa [show i.succ = Fin.last m from Fin.ext z]
      exact (congrArg x (show i.succ = (⟨i.val+1, by omega⟩ : Fin m).castSucc from
        Fin.ext rfl)).trans (congrFun s _)
    rw [p,t] at u;contradiction
  have z := hue_jump (post x) b (↑m-1) (by omega) (by omega) (by
    intro i
    change x i.succ = _
    split
    · rename_i a
      exact (congrArg x (show i.succ = (⟨i.val+1, by omega⟩ : Fin m).castSucc from
        Fin.ext rfl)).trans (congrFun s _)
    rename_i a
    rw [show i.succ = Fin.last m from Fin.ext (by simp;omega)]
    exact (show ∀ b c : Bool, b ≠ c → b = !c by decide) _ _ h) G
  rw [u,tr,if_pos (by omega)] at z; contradiction

lemma arc_shift (hm : 2 ≤ m) (ho : m%2=1) {x y : Vtx (m+1)}
    (hx : ArcOK G x) (hy : ArcOK G y) (h : shiftsTo x y) : x=y := by
  have e := link h
  rcases hx with ⟨b,rfl⟩|⟨a,u⟩ <;> rcases hy with ⟨d,rfl⟩|⟨c,v⟩
  · have : b=d := congrFun e ⟨0,by omega⟩
    rw [this]
  · exact (out_constant y b hm ho e.symm c v).elim
  · exact (into_constant x d hm e a u).elim
  rw [e,c] at u;contradiction

lemma chosen_good (G : Aux) (hm : 2 ≤ m) (ho : m%2=1) : isIndependent (chosen G m) := by
  intro x hx y hy h
  apply h.1
  rcases h.2 with h|h
  · exact arc_shift hm ho ((chosen_mem _).mp hx) ((chosen_mem _).mp hy) h
  exact (arc_shift hm ho ((chosen_mem _).mp hy) ((chosen_mem _).mp hx) h).symm

end CircleDB
end

/- Represent the support of one permutation cycle by slices of a periodic stream. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def slice (w : SeqB) (i : ℤ) (q : ℕ) : Vtx q := fun j => w (i + ↑j.val)
lemma slice_per {w : SeqB} (h : Periodic w (q:ℤ)) : Periodic (fun i => slice w i q) (q:ℤ) := by
  intro i;funext j;simp only [slice]; rw [add_right_comm,h]

lemma slice_pow {w : SeqB} (h : Periodic w (q:ℤ)) (k : ℕ) :
    (DeBruijnOddRuns.rotate q ^ k) (slice w 0 q) = slice w ↑k q := by
  funext j
  rw [rotate_pow_apply]
  unfold slice
  rw [advance_val,zero_add,Int.natCast_emod,Int.natCast_add,mod_per h,add_comm]

open Equiv.Perm in
lemma slice_orbit (hq : 0 < q) {c : Equiv.Perm (Vtx q)}
    (hc : c ∈ (DeBruijnOddRuns.rotate q).cycleFactorsFinset) :
    ∃ w : SeqB, Periodic w (q:ℤ) ∧ ∀ x : Vtx q, x ∈ c.support ↔ ∃ i, x = slice w i q := by
    obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have r (i : ℤ) : (i%(q:ℤ)).toNat < q := by
      have := Int.emod_lt_of_pos i (show (0:ℤ) < q by omega);omega
    let w : SeqB := fun i => x ⟨(i%(↑q:ℤ)).toNat,r i⟩
    have hw : Periodic w (q:ℤ) := by
      intro i;unfold w;congr 1;apply Fin.ext;simp
    have sx : slice w 0 q = x := by
      funext j;simp only [w,slice];congr 1;apply Fin.ext
      simp [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ j.val) (by omega : (j.val:ℤ) < q)]
    have cyc := isCycleOn_support_of_mem_cycleFactorsFinset hc
    refine ⟨w,hw,fun y => ⟨fun hy => ?_,?_⟩⟩
    · obtain ⟨k,_,rfl⟩ := cyc.exists_pow_eq hx hy
      exact ⟨↑k,by rw [← slice_pow hw,sx]⟩
    rintro ⟨i,rfl⟩
    have u := Int.emod_nonneg i (show (q:ℤ) ≠ 0 by omega)
    rw [← mod_per (slice_per hw) i,← Int.toNat_of_nonneg u,← slice_pow hw,sx]
    have l := (zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
      (g := DeBruijnOddRuns.rotate q) (c := ⟨c,hc⟩) (x := x) (m := ((i%(↑q:ℤ)).toNat : ℤ))).mpr hx
    simpa only [zpow_natCast] using l

lemma slice_color (w : SeqB) (i : ℤ) (m : ℕ) (G : Aux) :
    hue G (pre (pre (slice w i (m+2)))) = windows true (↑(m+2:ℕ)) G w i := by
  unfold hue windows
  rw [show (↑(m+2:ℕ) : ℤ) = ↑m+2 by omega]
  apply color_local
  intro t a b
  rw [pad_at _ _ a (by omega)]
  unfold pre slice sh
  simp only [Fin.val_castSucc]
  congr 1;omega

lemma slice_second (w : SeqB) (i : ℤ) (m : ℕ) (G : Aux) :
    hue G (post (pre (slice w i (m+2)))) = windows true (↑(m+2:ℕ)) G w (i+1) := by
  rw [← slice_color]
  congr 1
  funext j
  simp only [pre,post,slice,Fin.val_castSucc,Fin.val_succ]
  congr 1;omega

end CircleDB
end

/- Echo gives at most one tie. In the exceptional case there are at most four,
hence at most three by oddness and the local cut balance. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def front (G : Aux) (x : Vtx (m+2)) := hue G (pre (pre x))
def back (G : Aux) (x : Vtx (m+2)) := hue G (post (pre x))
lemma back_front (G : Aux) (x : Vtx (m+2)) :
    front G (DeBruijnOddRuns.rotate _ x) = back G x := by
  rw [front,pre_rot]
  rfl

def ties (G : Aux) (C : Finset (Vtx (m+2))) :=
  C.filter fun x => front G x = back G x
def upArcs (G : Aux) (C : Finset (Vtx (m+2))) :=
  C.filter fun x => front G x = false ∧ back G x = true

lemma tie_slice {w : SeqB} {i : ℤ}
    (e : front G (slice w i (m+2)) = back G (slice w i (m+2))) :
    Defect (windows true (↑(m+2:ℕ)) G w) (i+1) := by
  unfold front back at e
  rw [slice_color,slice_second] at e
  simpa only [Defect,add_sub_cancel_right] using e

lemma ties_bound (G : Aux) {C : Finset (Vtx (m+2))} {w : SeqB}
    (h : Periodic w (↑(m+2:ℕ))) (o : ∀ x, x ∈ C ↔ ∃ i, x = slice w i (m+2))
    (g : RuleOK true (↑(m+2:ℕ)) G w) :
    (ties G C).card ≤ 1 ∨ (ties G C).card ≤ 4 ∧ (∃ x ∈ C, ∃ b, pre x = fun _ => b) := by
  rcases g with e|⟨_,⟨⟨s,b,f⟩,a,p⟩⟩
  · left
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨l,t⟩ := Finset.mem_filter.mp hx
    obtain ⟨r,z⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,rfl⟩ := (o _).mp l
    obtain ⟨j,rfl⟩ := (o _).mp r
    have u := e (tie_slice t) (tie_slice z)
    rw [show j+1-(i+1)=j-i by omega] at u
    exact funext fun v => congrFun (sh_eq_iff.mpr u) (v.val:ℤ)
  right
  refine ⟨?_,slice w s (m+2),(o _).mpr ⟨s,rfl⟩,b,?_⟩
  · let T := fun i : Fin 4 => slice w (a+i.val) (m+2)
    have l : ties G C ⊆ Finset.univ.image T := by
      intro y hy
      obtain ⟨m',t⟩ := Finset.mem_filter.mp hy
      obtain ⟨j,rfl⟩ := (o _).mp m'
      let k : ℤ := (j-a) % (↑(m+2:ℕ))
      have lo : 0 ≤ k := Int.emod_nonneg _ (by omega)
      have hi : k < (↑(m+2:ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have b' : slice w (a+k) (m+2) = slice w j (m+2) := by
        have z := mod_per (sh_per (slice_per h) a) (j-a)
        unfold sh at z
        rwa [show a+(j-a)=j by omega] at z
      rw [← b'] at t
      have d := turn_iff.mpr (tie_slice t)
      have ub : k<4 := by
        by_contra! r
        apply d
        exact (p _ (by omega) (by omega)).trans (p _ (by omega) (by omega)).symm
      exact Finset.mem_image.mpr ⟨⟨k.toNat,by omega⟩,Finset.mem_univ _,by
        unfold T;simp only [Int.toNat_of_nonneg lo];exact b'⟩
    exact (Finset.card_le_card l).trans (Finset.card_image_le.trans (by simp))
  funext i
  exact f (i.val:ℤ) (by omega) (by have := i.isLt;omega)

end CircleDB
end

/- Double an independent set by appending a bit. Its lift need not itself be independent. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def appendB (x : Vtx n) (b : Bool) : Vtx (n+1) := Fin.snoc x b
lemma pre_appendB (x : Vtx n) (b : Bool) : pre (appendB x b) = x := by
  funext i;simp [pre,appendB]
lemma appendB_pre (x : Vtx (n+1)) : appendB (pre x) (x (Fin.last n)) = x := by
  funext i
  cases i using Fin.lastCases <;> simp [appendB,pre]

def doubled (S : Finset (Vtx n)) :=
  S.biUnion (fun x => {appendB x false,appendB x true})

lemma doubled_card (S : Finset (Vtx n)) : (doubled S).card = 2*S.card := by
  apply card_double _ pre _ pre_appendB
  intro x h
  have e := congrFun h (Fin.last n)
  simp [appendB] at e

lemma doubled_of_pre {x : Vtx (n+1)} {S : Finset (Vtx n)} (h : pre x ∈ S) : x ∈ doubled S := by
  refine Finset.mem_biUnion.mpr ⟨pre x,h,?_⟩
  have e := appendB_pre x
  cases z : x (Fin.last n) <;> rw [z] at e <;> simp only [Finset.mem_insert,Finset.mem_singleton]
  · exact Or.inl e.symm
  exact Or.inr e.symm

end CircleDB
end

noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

open Equiv.Perm
abbrev rot := DeBruijnOddRuns.rotate

/-- On one rotation cycle, rises and falls of the window color balance. -/
lemma orbit_balance {c : Equiv.Perm (Vtx (m+2))}
    (hc : c ∈ (rot (m+2)).cycleFactorsFinset) (G : Aux) :
    2*(upArcs G c.support).card + (ties G c.support).card = c.support.card := by
  let p := front (m:=m) G
  let s := back (m:=m) G
  have same : (∑ w ∈ c.support, (if s w = true then 1 else 0 : ℕ)) =
      ∑ w ∈ c.support, (if p w = true then 1 else 0 : ℕ) := by
    have cyc := isCycleOn_support_of_mem_cycleFactorsFinset hc
    let R := rot (m+2)
    refine Finset.sum_bij (fun x _ => R x) (fun x h => cyc.apply_mem_iff.mpr h)
      (fun x _ y _ e => R.injective e) ?_ ?_
    · intro y h
      refine ⟨R.symm y,cyc.apply_mem_iff.mp ?_,R.apply_symm_apply _⟩
      exact (R.apply_symm_apply y).symm ▸ h
    intro x _
    simp only [p,s,R,rot,back_front]
  have localBalance (w : Vtx (m+2)) :
    2 * (if p w = false ∧ s w = true then 1 else 0 : ℕ) + (if p w = s w then 1 else 0) +
      (if p w = true then 1 else 0) = 1 + (if s w = true then 1 else 0) := by
    cases p w <;> cases s w <;> decide
  have total := Finset.sum_congr (s₁ := c.support) rfl (fun w _ => localBalance w)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, same,Finset.sum_const,
    nsmul_eq_mul,mul_one] at total
  simpa only [p,s,upArcs,ties,Finset.sum_boole,Nat.cast_id] using Nat.add_right_cancel total

lemma orbit_lower {c : Equiv.Perm (Vtx (m+2))} (hc : c ∈ (rot (m+2)).cycleFactorsFinset)
    (h : 3 ≤ m) (ho : Odd (m+2)) (g : Smaller (↑(m+2:ℕ)) G) :
    c.support.card / 2 ≤ (doubled (chosen G m) ∩ c.support).card := by
  have cycOdd : Odd c.support.card := ho.of_dvd_nat (DeBruijnCycleUpper.factor_length_dvd hc)
  have eq := orbit_balance hc G
  have sub : upArcs G c.support ⊆ doubled (chosen G m) ∩ c.support := by
    intro x hx
    obtain ⟨a,e⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨doubled_of_pre ((chosen_mem _).mpr (Or.inr e)),a⟩
  have bound := Finset.card_le_card sub
  obtain ⟨r,er⟩ := cycOdd
  obtain ⟨w,hw,orb⟩ := slice_orbit (by omega) hc
  obtain ⟨t,et⟩ := ho
  have ok := rule hw (by omega) (by omega) g true
  rcases ties_bound G hw orb ok with l|⟨l,x,hx,b,hb⟩
  · omega
  have n : x ∉ upArcs G c.support := by
    intro a
    obtain ⟨_,p,u⟩ := Finset.mem_filter.mp a
    unfold front at p
    unfold back at u
    rw [hb] at p u
    exact Bool.false_ne_true (p.symm.trans u)
  have add : insert x (upArcs G c.support) ⊆ doubled (chosen G m) ∩ c.support :=
    Finset.insert_subset (Finset.mem_inter.mpr
      ⟨doubled_of_pre ((chosen_mem _).mpr (Or.inl ⟨b,hb⟩)),hx⟩) sub
  have strict := Finset.card_le_card add
  rw [Finset.card_insert_of_notMem n] at strict
  omega

end CircleDB
end

noncomputable section
namespace CircleDB
open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

open Equiv.Perm DeBruijnCycleUpper

/-- The doubled set contains both fixed points and half (rounded down) of
each nontrivial orbit. The strict part of the odd upper bound saves one. -/
lemma compare_by_orbits {n : ℕ} (hn : Odd n) (hn3 : 2 < n) (S : Finset (Vtx n))
    (fixed : ∀ b, (fun _ => b) ∈ S)
    (component : ∀ c ∈ (rot n).cycleFactorsFinset,
      c.support.card / 2 ≤ (S ∩ c.support).card) :
    indepNum n + 1 ≤ S.card := by
  classical
  let R := rot n
  let C := R.cycleFactorsFinset
  let z : Vtx n := fun _ => false
  let o : Vtx n := fun _ => true
  have zo : z ≠ o := fun h => Bool.false_ne_true (congrFun h (⟨0, by omega⟩ : Fin n))
  let constants : Finset (Vtx n) := {z, o}
  have ccard : constants.card = 2 := by simp [constants, zo]
  have csupp : R.support = Finset.univ \ constants := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, constants, Finset.mem_insert,
      Finset.mem_singleton, mem_support, R, z, o]
    exact not_congr (fixed_iff_constants (by omega) w)
  have suppSize : R.support.card + 2 = 2 ^ n := by
    rw [csupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), ccard, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have : 2 ≤ 2 ^ n := by
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have factorsSeparate : (↑C : Set (Equiv.Perm (Vtx n))).PairwiseDisjoint support := by
    intro a ha b hb ne
    exact (cycleFactorsFinset_pairwise_disjoint R ha hb ne).disjoint_support
  have partition : R.support = C.biUnion support := by
    ext w
    rw [mem_support_iff_mem_support_of_mem_cycleFactorsFinset, Finset.mem_biUnion]
  have partSelected : S ∩ R.support = C.biUnion (fun c => S ∩ c.support) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hs, hr⟩ := Finset.mem_inter.mp hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp (partition ▸ hr)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hs, hw'⟩⟩
    · intro hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hs, hC⟩ := Finset.mem_inter.mp hw'
      exact Finset.mem_inter.mpr ⟨hs, partition.symm ▸ Finset.mem_biUnion.mpr ⟨c, hc, hC⟩⟩
  have cOdd (c : Equiv.Perm (Vtx n)) (hc : c ∈ C) : Odd c.support.card :=
    hn.of_dvd_nat (factor_length_dvd hc)
  let upper := ∑ c ∈ C, c.support.card / 2
  have sumCard : 2 * upper + C.card = R.support.card := by
    rw [partition, Finset.card_biUnion factorsSeparate]
    change 2 * (∑ c ∈ C, c.support.card / 2) + C.card = _
    have ones : (∑ _c ∈ C, (1 : ℕ)) = C.card := by simp
    rw [Finset.mul_sum, ← ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨m, hm⟩ := cOdd c hc
    omega
  have selectedSeparate : (↑C : Set (Equiv.Perm (Vtx n))).PairwiseDisjoint
      (fun c => S ∩ c.support) := by
    intro a ha b hb ne
    exact (factorsSeparate ha hb ne).mono Finset.inter_subset_right Finset.inter_subset_right
  have selSum : (S ∩ R.support).card = ∑ c ∈ C, (S ∩ c.support).card := by
    rw [partSelected, Finset.card_biUnion selectedSeparate]
  have nonconstantBound : upper ≤ (S ∩ R.support).card := by
    rw [selSum]
    exact Finset.sum_le_sum component
  have constantSubset : constants ⊆ S \ R.support := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,by simp [csupp,hx]⟩
    simp only [constants,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> exact fixed _
  have constantBound := Finset.card_le_card constantSubset
  rw [ccard] at constantBound
  have cardinal := Finset.card_inter_add_card_sdiff S R.support
  have odd_bound : 2 * indepNum n + (C.card + 2) ≤ 2 ^ n + 2 := odd_cycle_upper hn hn3
  omega

lemma comparison (m : ℕ) (hm : 3 ≤ m) (ho : Odd (m+2)) :
    indepNum (m+2) + 1 ≤ 2 * indepNum (m+1) := by
  obtain ⟨G,g⟩ := smaller_exists (↑(m+2:ℕ))
  have u : indepNum (m+2) + 1 ≤ (doubled (chosen G m)).card := by
    apply compare_by_orbits ho (by omega)
    · intro b
      exact doubled_of_pre ((chosen_mem _).mpr (Or.inl ⟨b,rfl⟩))
    intro c hc
    exact orbit_lower hc hm ho g
  rw [doubled_card] at u
  obtain ⟨r,e⟩ := ho
  exact u.trans (Nat.mul_le_mul_left 2 (le_independence (chosen_good G (by omega) (by omega))))

end CircleDB
end

theorem result : OMA.R_oeis_a006946_R2_H2_R1_H2_R2.H2 := by
  intro n hn he
  obtain ⟨r,h⟩ := he
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  exact CircleDB.comparison m (by omega) ⟨r,by omega⟩

end Child1

theorem OMA.solution : OMA.R_oeis_a006946_R2_H2_R1.H2 := OMA.R_oeis_a006946_R2_H2_R1_H2_R2.main Child0.result Child1.result
