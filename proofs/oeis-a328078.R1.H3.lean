import OMAReductions.R_oeis_a328078_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from reductions/oeis-a328078.R1.H3.R1.lean

/-!
# Reduction oeis-a328078.R1.H3.R1 of step oeis-a328078.R1.H3

The step asks for Barker's order-12 linear recurrence for the number of regions `a n`
of Conant's dissection. We split it through the discrete Euler formula for the wall graph.

The walls of `grid n` form a plane graph whose vertices are lattice points and whose edges
are the drawn unit segments. Every drawn segment starts at an existing wall (the pen is
down from the boundary), so this graph is connected, and its bounded faces are exactly the
regions counted by `a n`. Euler's formula then gives `a n = E - V + 1`, where `E` counts
drawn unit edges and `V` counts lattice points on a drawn edge (`wallEdges` and
`wallVertices`; `eulerCount n := E - V + 1`). Only the hypotheses may be declared in a
reduction file, so these three counts are written inline with `let`.

* `H1`: for every `n`, `(a n : ℤ)` equals the Euler count of `grid n` (topology / graph theory).
* `H2`: the Euler count satisfies the order-12 recurrence for `n > 12` (pure combinatorics of
  the wall pattern, no connected components involved).

Both were checked numerically for `n ≤ 16` (the values 1, 2, 3, 5, 9, 15, 27, 48, 91, ...
agree with OEIS A328078). `main` rewrites every `a (n - k)` through `H1` and closes with `H2`.
-/

namespace OMA.R_oeis_a328078_R1_H3_R1

open OMA.S_oeis_a328078

/-- Discrete Euler formula: the number of regions after `n` generations equals
`wallEdges n - wallVertices n + 1`. -/
def H1 : Prop :=
  let eulerCount : ℕ → ℤ := fun n =>
    let wallEdges : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n)).filter
          (fun p => (grid n).vertical p.1 p.2 = true)).card +
        ((Finset.range (side n) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).horizontal p.1 p.2 = true)).card
    let wallVertices : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).vertical p.1 p.2 = true ∨
            (0 < p.2 ∧ (grid n).vertical p.1 (p.2 - 1) = true) ∨
            (grid n).horizontal p.1 p.2 = true ∨
            (0 < p.1 ∧ (grid n).horizontal (p.1 - 1) p.2 = true))).card
    (wallEdges : ℤ) - (wallVertices : ℤ) + 1
  ∀ n : ℕ, (a n : ℤ) = eulerCount n

/-- The Euler count of the wall graph satisfies Barker's order-12 recurrence beyond index 12. -/
def H2 : Prop :=
  let eulerCount : ℕ → ℤ := fun n =>
    let wallEdges : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n)).filter
          (fun p => (grid n).vertical p.1 p.2 = true)).card +
        ((Finset.range (side n) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).horizontal p.1 p.2 = true)).card
    let wallVertices : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).vertical p.1 p.2 = true ∨
            (0 < p.2 ∧ (grid n).vertical p.1 (p.2 - 1) = true) ∨
            (grid n).horizontal p.1 p.2 = true ∨
            (0 < p.1 ∧ (grid n).horizontal (p.1 - 1) p.2 = true))).card
    (wallEdges : ℤ) - (wallVertices : ℤ) + 1
  let eulerRecurrenceAt : ℕ → Prop := fun n =>
    eulerCount n = 2 * eulerCount (n-1) + 2 * eulerCount (n-2) - 6 * eulerCount (n-3)
      + 7 * eulerCount (n-4) - 4 * eulerCount (n-5) - 12 * eulerCount (n-6)
      + 20 * eulerCount (n-7) - 12 * eulerCount (n-8) + 12 * eulerCount (n-10)
      - 16 * eulerCount (n-11) + 8 * eulerCount (n-12)
  ∀ n : ℕ, 12 < n → eulerRecurrenceAt n

theorem main : H1 → H2 → OMA.R_oeis_a328078_R1.H3 := by
  intro h1 h2 n hn
  have e := h1
  have r := h2 n hn
  simp only [H1] at e
  simp only at r
  unfold recurrenceAt
  rw [e n, e (n-1), e (n-2), e (n-3), e (n-4), e (n-5), e (n-6), e (n-7), e (n-8),
    e (n-10), e (n-11), e (n-12)]
  exact r

end OMA.R_oeis_a328078_R1_H3_R1


-- Adapted from proofs/oeis-a328078.R1.H3.R1.H1.lean
namespace Child0

namespace A328078Euler

open OMA.S_oeis_a328078

/-- A fresh prefix crossing cannot change the pen state if there is no wall. -/
theorem penDown_eq_of_gap (wall : ℕ → Bool) {a b : ℕ} (hab : a ≤ b)
    (gap : ∀ i, a < i → i ≤ b → wall i = false) :
    penDown wall a = penDown wall b := by
  have eq :
      ((Finset.Icc 1 a).filter (fun i => wall i = true)) =
      ((Finset.Icc 1 b).filter (fun i => wall i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨low, high⟩, on⟩
      exact ⟨⟨low, high.trans hab⟩, on⟩
    · rintro ⟨⟨low, high⟩, on⟩
      refine ⟨⟨low, ?_⟩, on⟩
      by_contra h
      rw [gap i (Nat.lt_of_not_ge h) high] at on
      cases on
  unfold penDown
  rw [eq]

/-- Every pen-down segment is joined by pen-down edges to the last crossed wall
or to the starting boundary if no wall has been crossed. -/
theorem penDown_run (wall : ℕ → Bool) {b : ℕ} (down : penDown wall b = true) :
    ∃ a ≤ b, (a = 0 ∨ wall a = true) ∧
      ∀ i, a ≤ i → i ≤ b → penDown wall i = true := by
  let crossed := insert 0 ((Finset.Icc 1 b).filter (fun i => wall i = true))
  have ne : crossed.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let a := crossed.max' ne
  have a_mem : a ∈ crossed := Finset.max'_mem _ _
  have bound : a ≤ b := by
    rcases Finset.mem_insert.mp a_mem with h | h
    · simp [h]
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  have start : a = 0 ∨ wall a = true := by
    rcases Finset.mem_insert.mp a_mem with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mp h).2
  refine ⟨a, bound, start, fun i hia hib => ?_⟩
  rw [penDown_eq_of_gap wall hib ?_, down]
  intro j hij hjb
  cases h : wall j with
  | false => rfl
  | true =>
    have j_mem : j ∈ crossed := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjb⟩, h⟩)
    have hja : j ≤ a := Finset.le_max' _ _ j_mem
    omega

/-- Every new vertical segment lies in an uninterrupted run starting on an
older horizontal wall, with the bottom boundary as the default. -/
theorem vertical_weave_run {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d true g).vertical x y = true)
    (new : g.vertical x y = false) :
    x < s ∧ ∃ a ≤ y, (a = 0 ∨ g.horizontal x a = true) ∧
      ∀ i, a ≤ i → i ≤ y → (weave s d true g).vertical x i = true := by
  simp only [weave, if_true, new, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at drawn
  obtain ⟨⟨interior, below⟩, down⟩ := drawn
  obtain ⟨a, ha, start, run⟩ := penDown_run (g.horizontal x) down
  refine ⟨interior.2.1, a, ha, start, fun i hia hiy => ?_⟩
  simp only [weave, if_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨⟨interior, hiy.trans_lt below⟩, run i hia hiy⟩

/-- Every new horizontal segment lies in an uninterrupted run starting on an
older vertical wall, with the left boundary as the default. -/
theorem horizontal_weave_run {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d false g).horizontal x y = true)
    (new : g.horizontal x y = false) :
    y < s ∧ ∃ a ≤ x, (a = 0 ∨ g.vertical a y = true) ∧
      ∀ i, a ≤ i → i ≤ x → (weave s d false g).horizontal i y = true := by
  simp only [weave, Bool.false_eq_true, if_false, new, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at drawn
  obtain ⟨⟨interior, below⟩, down⟩ := drawn
  obtain ⟨a, ha, start, run⟩ := penDown_run (fun i => g.vertical i y) down
  refine ⟨interior.2.1, a, ha, start, fun i hia hix => ?_⟩
  simp only [weave, Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact Or.inr ⟨⟨interior, hix.trans_lt below⟩, run i hia hix⟩

/-- Two lattice vertices are joined exactly along drawn unit segments. -/
def wallGraph (g : Grid) : SimpleGraph (ℕ × ℕ) :=
  SimpleGraph.fromRel fun u v =>
    (v = (u.1, u.2 + 1) ∧ g.vertical u.1 u.2 = true) ∨
    (v = (u.1 + 1, u.2) ∧ g.horizontal u.1 u.2 = true)

theorem vertical_adj (g : Grid) {x y : ℕ} (h : g.vertical x y = true) :
    (wallGraph g).Adj (x, y) (x, y + 1) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  exact ⟨by simp, Or.inl (Or.inl ⟨rfl, h⟩)⟩

theorem horizontal_adj (g : Grid) {x y : ℕ} (h : g.horizontal x y = true) :
    (wallGraph g).Adj (x, y) (x + 1, y) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  exact ⟨by simp, Or.inl (Or.inr ⟨rfl, h⟩)⟩

/-- A consecutive chain of adjacent vertices gives a graph walk. -/
private theorem reachable_of_run {V : Type} (G : SimpleGraph V)
    (point : ℕ → V) {a b : ℕ} (hab : a ≤ b)
    (run : ∀ i, a ≤ i → i < b → G.Adj (point i) (point (i+1))) :
    G.Reachable (point a) (point b) := by
  induction b, hab using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.rfl
  | succ b hab ih =>
    exact (ih (fun i hai hib => run i hai (by omega))).trans
      (run b hab (by omega)).reachable

/-- Every new vertical edge is joined in the augmented graph to its start. -/
theorem vertical_weave_reachable {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d true g).vertical x y = true)
    (new : g.vertical x y = false) :
    x < s ∧ ∃ a ≤ y, (a = 0 ∨ g.horizontal x a = true) ∧
      (wallGraph (weave s d true g)).Reachable (x, a) (x, y + 1) := by
  obtain ⟨bound, a, ha, start, run⟩ := vertical_weave_run g drawn new
  exact ⟨bound, a, ha, start, reachable_of_run _ (fun i => (x,i)) (by omega)
    (fun i hai hiy => vertical_adj _ (run i hai (by omega)))⟩

/-- Every new horizontal edge is joined in the augmented graph to its start. -/
theorem horizontal_weave_reachable {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d false g).horizontal x y = true)
    (new : g.horizontal x y = false) :
    y < s ∧ ∃ a ≤ x, (a = 0 ∨ g.vertical a y = true) ∧
      (wallGraph (weave s d false g)).Reachable (a, y) (x + 1, y) := by
  obtain ⟨bound, a, ha, start, run⟩ := horizontal_weave_run g drawn new
  exact ⟨bound, a, ha, start, reachable_of_run _ (fun i => (i,y)) (by omega)
    (fun i hai hix => horizontal_adj _ (run i hai (by omega)))⟩

theorem weave_keeps_vertical (g : Grid) {s d x y : ℕ} (upright : Bool)
    (h : g.vertical x y = true) : (weave s d upright g).vertical x y = true := by
  cases upright <;> simp [weave, h]

theorem weave_keeps_horizontal (g : Grid) {s d x y : ℕ} (upright : Bool)
    (h : g.horizontal x y = true) : (weave s d upright g).horizontal x y = true := by
  cases upright <;> simp [weave, h]

theorem wallGraph_le_weave (g : Grid) (s d : ℕ) (upright : Bool) :
    wallGraph g ≤ wallGraph (weave s d upright g) := by
  intro u v h
  have preserve (a b : ℕ × ℕ) :
      ((b = (a.1, a.2 + 1) ∧ g.vertical a.1 a.2 = true) ∨
       (b = (a.1 + 1, a.2) ∧ g.horizontal a.1 a.2 = true)) →
       (wallGraph (weave s d upright g)).Adj a b := by
    rintro (⟨rfl, wall⟩ | ⟨rfl, wall⟩)
    · exact vertical_adj _ (weave_keeps_vertical g upright wall)
    · exact horizontal_adj _ (weave_keeps_horizontal g upright wall)
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, forward | reverse⟩
  · exact preserve u v forward
  · exact (preserve v u reverse).symm

/-- All four boundary sides are reachable from the bottom-left corner. -/
theorem boundary_vertical_start {s x y : ℕ} (h : (boundary s).vertical x y = true) :
    (wallGraph (boundary s)).Reachable (0,0) (x,y) := by
  have hx : x = 0 ∨ x = s := (by simpa [boundary] using h : (x = 0 ∨ x = s) ∧ y < s).1
  have hy : y < s := (by simpa [boundary] using h : (x = 0 ∨ x = s) ∧ y < s).2
  have bottom : (wallGraph (boundary s)).Reachable (0,0) (x,0) :=
    reachable_of_run _ (fun i => (i,0)) (Nat.zero_le x)
      (fun i _ hi => horizontal_adj _ (by simp [boundary]; omega))
  exact bottom.trans (reachable_of_run _ (fun i => (x,i)) (Nat.zero_le y)
    (fun i _ hi => vertical_adj _ (by simp [boundary, hx]; omega)))

theorem boundary_horizontal_start {s x y : ℕ} (h : (boundary s).horizontal x y = true) :
    (wallGraph (boundary s)).Reachable (0,0) (x,y) := by
  have hy : y = 0 ∨ y = s := (by simpa [boundary] using h : (y = 0 ∨ y = s) ∧ x < s).1
  have hx : x < s := (by simpa [boundary] using h : (y = 0 ∨ y = s) ∧ x < s).2
  have left : (wallGraph (boundary s)).Reachable (0,0) (0,y) :=
    reachable_of_run _ (fun i => (0,i)) (Nat.zero_le y)
      (fun i _ hi => vertical_adj _ (by simp [boundary]; omega))
  exact left.trans (reachable_of_run _ (fun i => (i,y)) (Nat.zero_le x)
    (fun i _ hi => horizontal_adj _ (by simp [boundary, hy]; omega)))

/-- Every drawn segment starts at a vertex reachable from the bottom-left corner. -/
def Rooted (g : Grid) : Prop :=
  (∀ x y, g.vertical x y = true → (wallGraph g).Reachable (0,0) (x,y)) ∧
  (∀ x y, g.horizontal x y = true → (wallGraph g).Reachable (0,0) (x,y))

theorem weave_rooted (g : Grid) (s d : ℕ) (upright : Bool)
    (bottom : ∀ x < s, g.horizontal x 0 = true)
    (left : ∀ y < s, g.vertical 0 y = true) (rooted : Rooted g) :
    Rooted (weave s d upright g) := by
  have preserve := wallGraph_le_weave g s d upright
  cases upright with
  | false =>
    refine ⟨fun x y h => (rooted.1 x y h).mono preserve, fun x y h => ?_⟩
    cases old : g.horizontal x y with
    | true => exact (rooted.2 x y old).mono preserve
    | false =>
      obtain ⟨bound, a, _, start, reaches⟩ := horizontal_weave_reachable g h old
      have atStart : (wallGraph g).Reachable (0,0) (a,y) := by
        rcases start with rfl | wall
        · exact rooted.1 0 y (left y bound)
        · exact rooted.1 a y wall
      exact ((atStart.mono preserve).trans reaches).trans (horizontal_adj _ h).reachable.symm
  | true =>
    refine ⟨fun x y h => ?_, fun x y h => (rooted.2 x y h).mono preserve⟩
    cases old : g.vertical x y with
    | true => exact (rooted.1 x y old).mono preserve
    | false =>
      obtain ⟨bound, a, _, start, reaches⟩ := vertical_weave_reachable g h old
      have atStart : (wallGraph g).Reachable (0,0) (x,a) := by
        rcases start with rfl | wall
        · exact rooted.2 x 0 (bottom x bound)
        · exact rooted.2 x a wall
      exact ((atStart.mono preserve).trans reaches).trans (vertical_adj _ h).reachable.symm

/-- Keeping the final lattice fixed, every pass preserves the boundary and
joins every drawn segment to its bottom-left corner. -/
theorem passes_rooted (s k : ℕ) :
    (∀ x < s, (passes s k).horizontal x 0 = true) ∧
    (∀ y < s, (passes s k).vertical 0 y = true) ∧ Rooted (passes s k) := by
  induction k with
  | zero =>
    exact ⟨fun x hx => by simp [passes, boundary, hx],
      fun y hy => by simp [passes, boundary, hy],
      fun _ _ h => boundary_vertical_start h,
      fun _ _ h => boundary_horizontal_start h⟩
  | succ k ih =>
    rw [passes]
    exact ⟨fun x hx => weave_keeps_horizontal _ _ (ih.1 x hx),
      fun y hy => weave_keeps_vertical _ _ (ih.2.1 y hy),
      weave_rooted _ _ _ _ ih.1 ih.2.1 ih.2.2⟩

theorem grid_rooted (n : ℕ) : Rooted (grid n) :=
  (passes_rooted (side n) n).2.2

theorem passes_keeps_vertical_boundary (s k : ℕ) {x y : ℕ}
    (h : (boundary s).vertical x y = true) : (passes s k).vertical x y = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [passes]
    exact weave_keeps_vertical _ _ ih

theorem passes_keeps_horizontal_boundary (s k : ℕ) {x y : ℕ}
    (h : (boundary s).horizontal x y = true) : (passes s k).horizontal x y = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [passes]
    exact weave_keeps_horizontal _ _ ih

/-- All segment endpoints lie in the square lattice, including its boundary. -/
def WallsInSquare (s : ℕ) (g : Grid) : Prop :=
  (∀ x y, g.vertical x y = true → x ≤ s ∧ y < s) ∧
  (∀ x y, g.horizontal x y = true → x < s ∧ y ≤ s)

theorem weave_wallsInSquare (g : Grid) (s d : ℕ) (upright : Bool)
    (bounds : WallsInSquare s g) : WallsInSquare s (weave s d upright g) := by
  cases upright with
  | false =>
    refine ⟨bounds.1, fun x y drawn => ?_⟩
    simp only [weave, Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at drawn
    rcases drawn with old | ⟨⟨⟨_, hy, _⟩, hx⟩, _⟩
    · exact bounds.2 x y old
    · exact ⟨hx, hy.le⟩
  | true =>
    refine ⟨fun x y drawn => ?_, bounds.2⟩
    simp only [weave, if_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at drawn
    rcases drawn with old | ⟨⟨⟨_, hx, _⟩, hy⟩, _⟩
    · exact bounds.1 x y old
    · exact ⟨hx.le, hy⟩

theorem passes_wallsInSquare (s k : ℕ) : WallsInSquare s (passes s k) := by
  induction k with
  | zero =>
    constructor <;> intro x y h <;> simp [passes, boundary] at h <;> omega
  | succ k ih =>
    rw [passes]
    exact weave_wallsInSquare _ _ _ _ ih

theorem grid_wallsInSquare (n : ℕ) : WallsInSquare (side n) (grid n) :=
  passes_wallsInSquare (side n) n


/-- Orient the walls upwards and to the right, and retain only unit
segments inside the square. -/
abbrev VerticalWall (s : ℕ) (g : Grid) :=
  {p : Fin (s+1) × Fin s // g.vertical p.1 p.2 = true}

abbrev HorizontalWall (s : ℕ) (g : Grid) :=
  {p : Fin s × Fin (s+1) // g.horizontal p.1 p.2 = true}

abbrev WallEdge (s : ℕ) (g : Grid) := VerticalWall s g ⊕ HorizontalWall s g

def wallStart {s : ℕ} {g : Grid} : WallEdge s g → ℕ × ℕ
  | .inl e => (e.val.1, e.val.2)
  | .inr e => (e.val.1, e.val.2)

def wallEnd {s : ℕ} {g : Grid} : WallEdge s g → ℕ × ℕ
  | .inl e => (e.val.1, e.val.2.val + 1)
  | .inr e => (e.val.1.val + 1, e.val.2)

/-- The finite incidence matrix only needs vertices incident to a wall. -/
def activeVertices (s : ℕ) (g : Grid) : Finset (ℕ × ℕ) :=
  (Finset.univ.image (wallStart (s := s) (g := g))) ∪
  (Finset.univ.image (wallEnd (s := s) (g := g)))

def activeStart {s : ℕ} {g : Grid} (e : WallEdge s g) : ↥(activeVertices s g) :=
  ⟨wallStart e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩

def activeEnd {s : ℕ} {g : Grid} (e : WallEdge s g) : ↥(activeVertices s g) :=
  ⟨wallEnd e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩

theorem wall_edge_adj {s : ℕ} {g : Grid} (e : WallEdge s g) :
    (wallGraph g).Adj (wallStart e) (wallEnd e) := by
  cases e with
  | inl edge => exact vertical_adj g edge.property
  | inr edge => exact horizontal_adj g edge.property

theorem wall_adj_of_inSquare {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {u v : ℕ × ℕ} (adj : (wallGraph g).Adj u v) :
    ∃ e : WallEdge s g, (wallStart e = u ∧ wallEnd e = v) ∨
      (wallStart e = v ∧ wallEnd e = u) := by
  have oriented (a b : ℕ × ℕ) :
      ((b = (a.1, a.2 + 1) ∧ g.vertical a.1 a.2 = true) ∨
       (b = (a.1 + 1, a.2) ∧ g.horizontal a.1 a.2 = true)) →
       ∃ e : WallEdge s g, wallStart e = a ∧ wallEnd e = b := by
    rintro (⟨rfl, wall⟩ | ⟨rfl, wall⟩)
    · obtain ⟨hx, hy⟩ := bounds.1 _ _ wall
      exact ⟨.inl ⟨(⟨a.1, by omega⟩, ⟨a.2, hy⟩), wall⟩, rfl, rfl⟩
    · obtain ⟨hx, hy⟩ := bounds.2 _ _ wall
      exact ⟨.inr ⟨(⟨a.1, hx⟩, ⟨a.2, by omega⟩), wall⟩, rfl, rfl⟩
  rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_, forward | reverse⟩
  · obtain ⟨e, he⟩ := oriented u v forward
    exact ⟨e, Or.inl he⟩
  · obtain ⟨e, he⟩ := oriented v u reverse
    exact ⟨e, Or.inr he⟩

section Incidence

variable {V E : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- The oriented incidence map sends each edge coefficient to opposite
contributions at its two endpoints. -/
def incidence (source target : E → V) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  ∑ e, (LinearMap.proj e).smulRight (Pi.single (target e) 1 - Pi.single (source e) 1)

def vertexSum : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ v, LinearMap.proj v

omit [Fintype V] in
theorem incidence_single (source target : E → V) (e : E) :
    incidence source target (Pi.single e 1) =
      Pi.single (target e) 1 - Pi.single (source e) 1 := by
  simp [incidence, LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.single_apply]

omit [DecidableEq E] in
theorem vertexSum_incidence (source target : E → V) (weight : E → ZMod 2) :
    vertexSum (incidence source target weight) = 0 := by
  rw [incidence, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro e _
  simp [vertexSum, LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.single_apply,
    Finset.sum_sub_distrib]

/-- The edge relation includes both directions through `fromRel`. -/
def incidenceGraph (source target : E → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ e, source e = a ∧ target e = b

omit [Fintype V] in
theorem endpoint_difference_mem_range (source target : E → V) {a b : V}
    (walk : (incidenceGraph source target).Reachable a b) :
    Pi.single b (1 : ZMod 2) - Pi.single a 1 ∈ LinearMap.range (incidence source target) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => simp
  | @tail b c _ adj ih =>
    have step : Pi.single c (1 : ZMod 2) - Pi.single b 1 ∈
        LinearMap.range (incidence source target) := by
      rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_, ⟨e, he₁, he₂⟩ | ⟨e, he₁, he₂⟩⟩
      · exact ⟨Pi.single e 1, by rw [incidence_single, he₁, he₂]⟩
      · exact ⟨-Pi.single e 1, by rw [map_neg, incidence_single, he₁, he₂, neg_sub]⟩
    convert (LinearMap.range (incidence source target)).add_mem step ih using 1
    abel

/-- In a rooted connected graph, any loading with total zero can be
assembled from paths leading from the root to individual vertices. -/
theorem incidence_range_eq_ker (source target : E → V) (root : V)
    (connected : ∀ v, (incidenceGraph source target).Reachable root v) :
    LinearMap.range (incidence source target) = (vertexSum (V := V)).ker := by
  apply le_antisymm
  · rintro _ ⟨weight, rfl⟩
    exact LinearMap.mem_ker.mpr (vertexSum_incidence source target weight)
  · intro w hw
    have total : ∑ v, w v = 0 := by
      simpa [vertexSum, LinearMap.sum_apply] using LinearMap.mem_ker.mp hw
    have indicators : (∑ v, w v • Pi.single v (1 : ZMod 2)) = w := by
      ext v
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have expand :
        (∑ v, w v • (Pi.single v (1 : ZMod 2) - Pi.single root 1)) = w := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [total, zero_smul, sub_zero, indicators]
    rw [← expand]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
      (endpoint_difference_mem_range source target (connected v))

/-- The nullity of a connected graph's incidence map is its edge count
minus its vertex count plus one, expressed without truncated subtraction. -/
theorem incidence_nullity (source target : E → V) (root : V)
    (connected : ∀ v, (incidenceGraph source target).Reachable root v) :
    Module.finrank (ZMod 2) (incidence source target).ker + Fintype.card V =
      Fintype.card E + 1 := by
  have onto : Function.Surjective (vertexSum (V := V)) :=
    fun z => ⟨Pi.single root z, by simp [vertexSum, LinearMap.sum_apply, Pi.single_apply]⟩
  have rank : Module.finrank (ZMod 2) (vertexSum (V := V)).range = 1 := by
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self]
  have sumRank := (vertexSum (V := V)).finrank_range_add_finrank_ker
  have edgeRank := (incidence source target).finrank_range_add_finrank_ker
  rw [rank, Module.finrank_fintype_fun_eq_card] at sumRank
  rw [incidence_range_eq_ker source target root connected, Module.finrank_fintype_fun_eq_card]
    at edgeRank
  omega


end Incidence

/-- Adjacency of the finite wall graph agrees with adjacency in the lattice. -/
theorem active_adj_of_wall_adj {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {u v : ↥(activeVertices s g)} (adj : (wallGraph g).Adj u.val v.val) :
    (incidenceGraph activeStart activeEnd).Adj u v := by
  obtain ⟨e, he | he⟩ := wall_adj_of_inSquare bounds adj
  · exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun eq => adj.ne (congrArg Subtype.val eq),
        Or.inl ⟨e, Subtype.ext he.1, Subtype.ext he.2⟩⟩
  · exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun eq => adj.ne (congrArg Subtype.val eq),
        Or.inr ⟨e, Subtype.ext he.1, Subtype.ext he.2⟩⟩

/-- A wall walk between active vertices lifts to the finite incidence graph. -/
theorem active_reachable_of_wall {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {u v : ↥(activeVertices s g)} (path : (wallGraph g).Reachable u.val v.val) :
    (incidenceGraph activeStart activeEnd).Reachable u v := by
  have lift {b : ℕ × ℕ} (walk : Relation.ReflTransGen (wallGraph g).Adj u.val b) :
      ∀ hb : b ∈ activeVertices s g,
        (incidenceGraph activeStart activeEnd).Reachable u ⟨b,hb⟩ := by
    induction walk with
    | refl => intro _; exact SimpleGraph.Reachable.rfl
    | @tail a b _ step ih =>
      intro hb
      have ha : a ∈ activeVertices s g := by
        obtain ⟨e, he | he⟩ := wall_adj_of_inSquare bounds step
        · exact he.1 ▸ (activeStart e).property
        · exact he.2 ▸ (activeEnd e).property
      exact (ih ha).trans
        (active_adj_of_wall_adj bounds (u := ⟨a,ha⟩) (v := ⟨b,hb⟩) step).reachable
  exact lift ((SimpleGraph.reachable_iff_reflTransGen _ _).mp path) v.property

/-- The active vertices of the Conant grid form one finite component. -/
theorem grid_incidence_connected (n : ℕ) :
    ∃ root : ↥(activeVertices (side n) (grid n)),
      ∀ v, (incidenceGraph activeStart activeEnd).Reachable root v := by
  have positive : 0 < side n := by simp [side]
  let e : WallEdge (side n) (grid n) :=
    .inr ⟨(⟨0,positive⟩,⟨0,by omega⟩), (passes_rooted (side n) n).1 0 positive⟩
  refine ⟨activeStart e, fun v => active_reachable_of_wall (grid_wallsInSquare n) ?_⟩
  change (wallGraph (grid n)).Reachable (0,0) v.val
  have fromRoot (edge : WallEdge (side n) (grid n)) :
      (wallGraph (grid n)).Reachable (0,0) (wallStart edge) := by
    cases edge with
    | inl edge => exact (grid_rooted n).1 _ _ edge.property
    | inr edge => exact (grid_rooted n).2 _ _ edge.property
  rcases Finset.mem_union.mp v.property with start | finish
  · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp start
    exact he ▸ fromRoot edge
  · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp finish
    exact he ▸ (fromRoot edge).trans (wall_edge_adj edge).reachable

theorem grid_incidence_nullity (n : ℕ) :
    Module.finrank (ZMod 2)
      (incidence (activeStart (s := side n) (g := grid n)) activeEnd).ker +
      (activeVertices (side n) (grid n)).card =
    Fintype.card (WallEdge (side n) (grid n)) + 1 := by
  obtain ⟨root, connected⟩ := grid_incidence_connected n
  simpa using incidence_nullity activeStart activeEnd root connected


/-- An active vertex is precisely one of the four possible endpoints counted
by the wall-vertex predicate of the reduction. -/
theorem mem_activeVertices {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {x y : ℕ} :
    (x,y) ∈ activeVertices s g ↔
      g.vertical x y = true ∨ (0 < y ∧ g.vertical x (y-1) = true) ∨
      g.horizontal x y = true ∨ (0 < x ∧ g.horizontal (x-1) y = true) := by
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with start | finish
    · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp start
      cases edge with
      | inl e =>
        simp only [wallStart, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inl e.property
      | inr e =>
        simp only [wallStart, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inr (Or.inr (Or.inl e.property))
    · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp finish
      cases edge with
      | inl e =>
        simp only [wallEnd, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inr (Or.inl ⟨by omega, by simpa using e.property⟩)
      | inr e =>
        simp only [wallEnd, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inr (Or.inr (Or.inr ⟨by omega, by simpa using e.property⟩))
  · rintro (v | ⟨hy, v⟩ | h | ⟨hx, h⟩)
    · obtain ⟨hx, hy⟩ := bounds.1 _ _ v
      let e : WallEdge s g := .inl ⟨(⟨x, by omega⟩, ⟨y, hy⟩), v⟩
      exact (activeStart e).property
    · obtain ⟨hx, below⟩ := bounds.1 _ _ v
      let e : WallEdge s g := .inl ⟨(⟨x, by omega⟩, ⟨y-1, below⟩), v⟩
      have eq : wallEnd e = (x,y) := by simp [e, wallEnd, Nat.sub_add_cancel (by omega : 1 ≤ y)]
      exact eq ▸ (activeEnd e).property
    · obtain ⟨hx, hy⟩ := bounds.2 _ _ h
      let e : WallEdge s g := .inr ⟨(⟨x, hx⟩, ⟨y, by omega⟩), h⟩
      exact (activeStart e).property
    · obtain ⟨before, hy⟩ := bounds.2 _ _ h
      let e : WallEdge s g := .inr ⟨(⟨x-1,before⟩, ⟨y, by omega⟩), h⟩
      have eq : wallEnd e = (x,y) := by simp [e, wallEnd, Nat.sub_add_cancel (by omega : 1 ≤ x)]
      exact eq ▸ (activeEnd e).property

section GridPotential

variable {A : Type} [AddCommGroup A]

/-- Integrate vertical edge labels from the left exterior. -/
def cellPotential (vertical : ℕ → ℕ → A) (x y : ℕ) : A :=
  ∑ i ∈ Finset.range x, vertical i y

theorem cellPotential_step_x (vertical : ℕ → ℕ → A) (x y : ℕ) :
    cellPotential vertical (x+1) y - cellPotential vertical x y = vertical x y := by
  simp [cellPotential, Finset.sum_range_succ]

/-- The vertex equations telescope to recover the horizontal edge label.
The shift by one puts the exterior at row and column zero. -/
theorem cellPotential_step_y (vertical horizontal : ℕ → ℕ → A)
    (left : ∀ y, horizontal 0 y = 0)
    (vertex : ∀ x y, vertical x (y+1) - vertical x y =
      horizontal (x+1) y - horizontal x y) (x y : ℕ) :
    cellPotential vertical x (y+1) - cellPotential vertical x y = horizontal x y := by
  induction x with
  | zero => simp [cellPotential, left]
  | succ x ih =>
    calc
      _ = (cellPotential vertical x (y+1) - cellPotential vertical x y) +
          (vertical x (y+1) - vertical x y) := by
            simp only [cellPotential, Finset.sum_range_succ]
            abel
      _ = _ := by rw [ih, vertex]; abel

/-- At the right exterior the integrated potential stays zero from row to row. -/
theorem cellPotential_right_zero (vertical horizontal : ℕ → ℕ → A) (width : ℕ)
    (left : ∀ y, horizontal 0 y = 0) (right : ∀ y, horizontal width y = 0)
    (bottom : ∀ x, vertical x 0 = 0)
    (vertex : ∀ x y, vertical x (y+1) - vertical x y =
      horizontal (x+1) y - horizontal x y) (y : ℕ) :
    cellPotential vertical width y = 0 := by
  induction y with
  | zero => simp [cellPotential, bottom]
  | succ y ih =>
    have step := cellPotential_step_y vertical horizontal left vertex width y
    rwa [ih, sub_zero, right] at step


end GridPotential

section WallLabels

private def endpointLoad {E V : Type} [Fintype E] [DecidableEq V]
    (endpoint : E → V) (w : E → ZMod 2) (p : V) : ZMod 2 :=
  ∑ e, if endpoint e = p then w e else 0

def verticalLabel {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (x y : ℕ) : ZMod 2 :=
  endpointLoad (fun e : VerticalWall s g => ((e.val.1 : ℕ), e.val.2.val + 1))
    (fun e => w (.inl e)) (x,y)

def horizontalLabel {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (x y : ℕ) : ZMod 2 :=
  endpointLoad (fun e : HorizontalWall s g => (e.val.1.val + 1, (e.val.2 : ℕ)))
    (fun e => w (.inr e)) (x,y)

theorem verticalLabel_bottom {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (x : ℕ) :
    verticalLabel w x 0 = 0 := by
  simp [verticalLabel, endpointLoad, Prod.mk.injEq]

theorem horizontalLabel_left {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (y : ℕ) :
    horizontalLabel w 0 y = 0 := by
  simp [horizontalLabel, endpointLoad, Prod.mk.injEq]

private theorem incidence_eq_load {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (p : ↥(activeVertices s g)) :
    incidence activeStart activeEnd w p =
      endpointLoad wallEnd w p.val - endpointLoad wallStart w p.val := by
  simp only [incidence, LinearMap.sum_apply, LinearMap.smulRight_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, endpointLoad, Subtype.ext_iff, activeStart, activeEnd,
    LinearMap.proj_apply, eq_comm]

/-- At each active vertex the incidence map is the difference of incoming
and outgoing labels in the two directions. -/
theorem incidence_at {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (p : ↥(activeVertices s g)) :
    incidence activeStart activeEnd w p =
      verticalLabel w p.val.1 p.val.2 - verticalLabel w p.val.1 (p.val.2 + 1) +
      (horizontalLabel w p.val.1 p.val.2 - horizontalLabel w (p.val.1 + 1) p.val.2) := by
  rcases p with ⟨⟨x,y⟩,hp⟩
  rw [incidence_eq_load]
  simp only [endpointLoad, Fintype.sum_sum_type, wallStart, wallEnd,
    verticalLabel, horizontalLabel, Prod.mk.injEq, Nat.add_right_cancel_iff]
  abel

/-- Evaluating a vertical label at a drawn segment recovers its coefficient. -/
theorem verticalLabel_at {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (e : VerticalWall s g) :
    verticalLabel w e.val.1.val (e.val.2.val+1) = w (.inl e) := by
  unfold verticalLabel endpointLoad
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ different
    apply if_neg
    intro eq
    apply different
    obtain ⟨hx,hy⟩ : f.val.1.val = e.val.1.val ∧ f.val.2.val = e.val.2.val := by simpa using eq
    exact Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))
  · simp

theorem horizontalLabel_at {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (e : HorizontalWall s g) :
    horizontalLabel w (e.val.1.val+1) e.val.2.val = w (.inr e) := by
  unfold horizontalLabel endpointLoad
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ different
    apply if_neg
    intro eq
    apply different
    obtain ⟨hx,hy⟩ : f.val.1.val = e.val.1.val ∧ f.val.2.val = e.val.2.val := by simpa using eq
    exact Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))
  · simp

theorem verticalLabel_gap {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    {x y : ℕ} (gap : g.vertical x y = false) : verticalLabel w x (y+1) = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  split
  next eq =>
    obtain ⟨hx, hy⟩ : (e.val.1 : ℕ) = x ∧ (e.val.2 : ℕ) = y := by simpa using eq
    have wall := e.property
    rw [hx, hy, gap] at wall
    cases wall
  next => rfl

theorem horizontalLabel_gap {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    {x y : ℕ} (gap : g.horizontal x y = false) : horizontalLabel w (x+1) y = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  split
  next eq =>
    obtain ⟨hx, hy⟩ : (e.val.1 : ℕ) = x ∧ (e.val.2 : ℕ) = y := by simpa using eq
    have wall := e.property
    rw [hx, hy, gap] at wall
    cases wall
  next => rfl

/-- A kernel element obeys the signed vertex equation on the entire lattice.
Outside the active vertices every incident label is zero. -/
theorem kernel_vertex_equation {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    (w : (incidence (activeStart (s := s) (g := g)) activeEnd).ker) (x y : ℕ) :
    verticalLabel w.val x (y+1) - verticalLabel w.val x y =
      (-horizontalLabel w.val (x+1) y) - (-horizontalLabel w.val x y) := by
  by_cases active : (x,y) ∈ activeVertices s g
  · have eq := congrFun (LinearMap.mem_ker.mp w.property) (⟨(x,y), active⟩ : ↥(activeVertices s g))
    rw [incidence_at] at eq
    change verticalLabel w.val x y - verticalLabel w.val x (y+1) +
      (horizontalLabel w.val x y - horizontalLabel w.val (x+1) y) = 0 at eq
    linear_combination -eq
  · have noWall := mt (mem_activeVertices bounds).mpr active
    push Not at noWall
    obtain ⟨vout, vin, hout, hin⟩ := noWall
    have prevV : verticalLabel w.val x y = 0 := by
      cases y with
      | zero => exact verticalLabel_bottom _ _
      | succ y => exact verticalLabel_gap _ (Bool.eq_false_iff.mpr (vin (by omega)))
    have prevH : horizontalLabel w.val x y = 0 := by
      cases x with
      | zero => exact horizontalLabel_left _ _
      | succ x => exact horizontalLabel_gap _ (Bool.eq_false_iff.mpr (hin (by omega)))
    rw [prevV, prevH, verticalLabel_gap _ (Bool.eq_false_iff.mpr vout),
      horizontalLabel_gap _ (Bool.eq_false_iff.mpr hout)]
    simp


end WallLabels

section CellComponents

variable {V : Type} (G : SimpleGraph V)

/-- Potentials are constant across each edge of the cell graph. -/
def EdgeConstants : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {f | ∀ u v, G.Adj u v → f u = f v}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hf hg := fun u v h => congrArg₂ (· + ·) (hf u v h) (hg u v h)
  smul_mem' r _ hf := fun u v h => congrArg (r • ·) (hf u v h)

theorem edgeConstant_eq_of_reachable (f : EdgeConstants G) {u v : V}
    (walk : G.Reachable u v) : f.val u = f.val v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => rfl
  | tail _ step ih => exact ih.trans (f.property _ _ step)

/-- Gap-constant potentials are the functions on connected components. -/
def componentEquiv : (G.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] EdgeConstants G where
  toFun f := ⟨f ∘ G.connectedComponentMk,
    fun _ _ adj => congrArg f (SimpleGraph.ConnectedComponent.sound adj.reachable)⟩
  invFun f := SimpleGraph.ConnectedComponent.lift f.val
    (fun _ _ walk _ => edgeConstant_eq_of_reachable G f walk.reachable)
  left_inv f := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind
    rfl
  right_inv f := by
    apply Subtype.ext
    funext v
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cellConstants_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (EdgeConstants (cells n)) = a n := by
  classical
  rw [← (componentEquiv (cells n)).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact (Nat.card_eq_fintype_card).symm


end CellComponents

abbrev GridKernel (n : ℕ) :=
  (incidence (activeStart (s := side n) (g := grid n)) activeEnd).ker

/-- An even edge assignment extends uniquely to a potential by integrating
along each row from the left exterior. -/
def kernelPotential {n : ℕ} (w : GridKernel n) (x y : ℕ) : ZMod 2 :=
  cellPotential (verticalLabel w.val) x y

theorem kernelPotential_step_x {n : ℕ} (w : GridKernel n) (x y : ℕ) :
    kernelPotential w (x+1) y - kernelPotential w x y = verticalLabel w.val x y :=
  cellPotential_step_x _ _ _

theorem kernelPotential_step_y {n : ℕ} (w : GridKernel n) (x y : ℕ) :
    kernelPotential w x (y+1) - kernelPotential w x y = -horizontalLabel w.val x y := by
  apply cellPotential_step_y _ (fun x y => -horizontalLabel w.val x y)
  · intro j
    simp [horizontalLabel_left]
  · exact kernel_vertex_equation (grid_wallsInSquare n) w

theorem kernelPotential_zero_left {n : ℕ} (w : GridKernel n) (y : ℕ) :
    kernelPotential w 0 y = 0 := by
  simp [kernelPotential, cellPotential]

theorem kernelPotential_zero_bottom {n : ℕ} (w : GridKernel n) (x : ℕ) :
    kernelPotential w x 0 = 0 := by
  simp [kernelPotential, cellPotential, verticalLabel_bottom]

theorem kernelPotential_zero_top {n : ℕ} (w : GridKernel n) (x : ℕ) :
    kernelPotential w x (side n + 1) = 0 := by
  unfold kernelPotential cellPotential
  apply Finset.sum_eq_zero
  intro i _
  apply verticalLabel_gap
  rw [Bool.eq_false_iff]
  exact fun drawn => (lt_irrefl _ ((grid_wallsInSquare n).1 _ _ drawn).2)

theorem kernelPotential_zero_right {n : ℕ} (w : GridKernel n) (y : ℕ) :
    kernelPotential w (side n + 1) y = 0 := by
  apply cellPotential_right_zero (verticalLabel w.val) (fun x y => -horizontalLabel w.val x y)
  · intro j
    simp [horizontalLabel_left]
  · intro j
    rw [horizontalLabel_gap, neg_zero]
    rw [Bool.eq_false_iff]
    exact fun drawn => (lt_irrefl _ ((grid_wallsInSquare n).2 _ _ drawn).1)
  · exact verticalLabel_bottom _
  · exact kernel_vertex_equation (grid_wallsInSquare n) w

/-- The integrated values agree across every gap, so they descend to
functions on the connected components of the cell graph. -/
def kernelCells (n : ℕ) (w : GridKernel n) : EdgeConstants (cells n) := by
  refine ⟨fun p => kernelPotential w (p.1.val+1) (p.2.val+1), ?_⟩
  have oriented (a b : Fin (side n) × Fin (side n)) :
      ((b.1.val = a.1.val+1 ∧ b.2 = a.2 ∧ (grid n).vertical b.1 b.2 = false) ∨
       (b.2.val = a.2.val+1 ∧ b.1 = a.1 ∧ (grid n).horizontal b.1 b.2 = false)) →
      kernelPotential w (a.1.val+1) (a.2.val+1) =
        kernelPotential w (b.1.val+1) (b.2.val+1) := by
    rintro (⟨hx, hy, gap⟩ | ⟨hy, hx, gap⟩)
    · have step := kernelPotential_step_x w b.1.val (b.2.val+1)
      rw [verticalLabel_gap _ gap] at step
      simpa only [hx,hy] using (sub_eq_zero.mp step).symm
    · have step := kernelPotential_step_y w (b.1.val+1) b.2.val
      rw [horizontalLabel_gap _ gap, neg_zero] at step
      simpa only [hx,hy] using (sub_eq_zero.mp step).symm
  intro a b adj
  rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_, forward | reverse⟩
  · exact oriented a b forward
  · exact (oriented b a reverse).symm

theorem kernelCells_injective (n : ℕ) : Function.Injective (kernelCells n) := by
  intro u v eq
  have potential (x y : ℕ) (hx : x ≤ side n + 1) (hy : y ≤ side n + 1) :
      kernelPotential u x y = kernelPotential v x y := by
    by_cases xl : x = 0
    · simp [xl, kernelPotential_zero_left]
    by_cases xr : x = side n + 1
    · simp [xr, kernelPotential_zero_right]
    by_cases yb : y = 0
    · simp [yb, kernelPotential_zero_bottom]
    by_cases yt : y = side n + 1
    · simp [yt, kernelPotential_zero_top]
    let p : Fin (side n) × Fin (side n) :=
      (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩)
    have h := congrArg (fun f : EdgeConstants (cells n) => f.val p) eq
    change kernelPotential u ((x-1)+1) ((y-1)+1) =
      kernelPotential v ((x-1)+1) ((y-1)+1) at h
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ x), Nat.sub_add_cancel (by omega : 1 ≤ y)] using h
  apply Subtype.ext
  funext e
  cases e with
  | inl e =>
    have hu := kernelPotential_step_x u e.val.1.val (e.val.2.val+1)
    have hv := kernelPotential_step_x v e.val.1.val (e.val.2.val+1)
    rw [verticalLabel_at] at hu hv
    rw [← hu, ← hv, potential, potential] <;>
      have := e.val.1.isLt <;> have := e.val.2.isLt <;> omega
  | inr e =>
    have hu := kernelPotential_step_y u (e.val.1.val+1) e.val.2.val
    have hv := kernelPotential_step_y v (e.val.1.val+1) e.val.2.val
    rw [horizontalLabel_at] at hu hv
    apply neg_injective
    change -u.val (.inr e) = -v.val (.inr e)
    rw [← hu, ← hv, potential, potential] <;>
      have := e.val.1.isLt <;> have := e.val.2.isLt <;> omega


/-- Extend values on the cells by zero on the exterior. The cell at
lattice coordinates `(x,y)` is accessed at `(x+1,y+1)`. -/
def extendCells {s : ℕ} (f : Fin s × Fin s → ZMod 2) : ℕ → ℕ → ZMod 2
  | x+1,y+1 => if hx : x < s then if hy : y < s then f (⟨x,hx⟩,⟨y,hy⟩) else 0 else 0
  | _,_ => 0

def verticalDifference {s : ℕ} (f : Fin s × Fin s → ZMod 2) (x y : ℕ) : ZMod 2 :=
  extendCells f (x+1) (y+1) - extendCells f x (y+1)

def horizontalDifference {s : ℕ} (f : Fin s × Fin s → ZMod 2) (x y : ℕ) : ZMod 2 :=
  extendCells f (x+1) y - extendCells f (x+1) (y+1)

theorem verticalDifference_gap {n x y : ℕ} (f : EdgeConstants (cells n))
    (gap : (grid n).vertical x y = false) :
    verticalDifference f.val x y = 0 := by
  by_cases hy : y < side n
  · by_cases hx : x ≤ side n
    swap
    · cases x with
      | zero => omega
      | succ i =>
        have hi : ¬ i < side n := by omega
        have hj : ¬ i+1 < side n := by omega
        simp [verticalDifference, extendCells, hi, hj]
    have notBoundary (h : x = 0 ∨ x = side n) : False := by
      have drawn := passes_keeps_vertical_boundary (side n) n
        (show (boundary (side n)).vertical x y = true by simp [boundary,h,hy])
      change (grid n).vertical x y = true at drawn
      simp [gap] at drawn
    have xpos : 0 < x := Nat.pos_of_ne_zero (fun h => notBoundary (Or.inl h))
    have xlt : x < side n := lt_of_le_of_ne hx (fun h => notBoundary (Or.inr h))
    obtain ⟨i,rfl⟩ : ∃ i, x = i+1 := ⟨x-1, by omega⟩
    have hi : i < side n := by omega
    let a : Fin (side n) × Fin (side n) := (⟨i,hi⟩,⟨y,hy⟩)
    let b : Fin (side n) × Fin (side n) := (⟨i+1,xlt⟩,⟨y,hy⟩)
    have different : a ≠ b := by
      intro eq
      have h := congrArg (fun p : Fin (side n) × Fin (side n) => p.1.val) eq
      simp [a,b] at h
    have adj : (cells n).Adj a b := (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨different, Or.inl (Or.inl ⟨rfl,rfl,gap⟩)⟩
    simpa [verticalDifference, extendCells, hi, xlt, hy, a, b] using
      sub_eq_zero.mpr (f.property a b adj).symm
  · cases x <;> simp [verticalDifference, extendCells, hy]

theorem horizontalDifference_gap {n x y : ℕ} (f : EdgeConstants (cells n))
    (gap : (grid n).horizontal x y = false) :
    horizontalDifference f.val x y = 0 := by
  by_cases hx : x < side n
  · by_cases hy : y ≤ side n
    swap
    · cases y with
      | zero => omega
      | succ i =>
        have hi : ¬ i < side n := by omega
        have hj : ¬ i+1 < side n := by omega
        simp [horizontalDifference, extendCells, hi, hj]
    have notBoundary (h : y = 0 ∨ y = side n) : False := by
      have drawn := passes_keeps_horizontal_boundary (side n) n
        (show (boundary (side n)).horizontal x y = true by simp [boundary,h,hx])
      change (grid n).horizontal x y = true at drawn
      simp [gap] at drawn
    have ypos : 0 < y := Nat.pos_of_ne_zero (fun h => notBoundary (Or.inl h))
    have ylt : y < side n := lt_of_le_of_ne hy (fun h => notBoundary (Or.inr h))
    obtain ⟨i,rfl⟩ : ∃ i, y = i+1 := ⟨y-1, by omega⟩
    have hi : i < side n := by omega
    let a : Fin (side n) × Fin (side n) := (⟨x,hx⟩,⟨i,hi⟩)
    let b : Fin (side n) × Fin (side n) := (⟨x,hx⟩,⟨i+1,ylt⟩)
    have different : a ≠ b := by
      intro eq
      have h := congrArg (fun p : Fin (side n) × Fin (side n) => p.2.val) eq
      simp [a,b] at h
    have adj : (cells n).Adj a b := (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨different, Or.inl (Or.inr ⟨rfl,rfl,gap⟩)⟩
    simpa [horizontalDifference, extendCells, hi, ylt, hx, a, b] using
      sub_eq_zero.mpr (f.property a b adj)
  · cases y <;> simp [horizontalDifference, extendCells, hx]

private def gradient {n : ℕ} (f : EdgeConstants (cells n)) :
    WallEdge (side n) (grid n) → ZMod 2
  | .inl e => verticalDifference f.val e.val.1.val e.val.2.val
  | .inr e => horizontalDifference f.val e.val.1.val e.val.2.val

private theorem gradient_vertical {n : ℕ} (f : EdgeConstants (cells n)) (x y : ℕ) :
    verticalLabel (gradient f) x y = extendCells f.val (x+1) y - extendCells f.val x y := by
  cases y with
  | zero => simp [verticalLabel_bottom, extendCells]
  | succ y =>
    change verticalLabel (gradient f) x (y+1) = verticalDifference f.val x y
    cases drawn : (grid n).vertical x y with
    | false => rw [verticalLabel_gap _ drawn, verticalDifference_gap f drawn]
    | true =>
      obtain ⟨hx,hy⟩ := (grid_wallsInSquare n).1 _ _ drawn
      let e : VerticalWall (side n) (grid n) := ⟨(⟨x,by omega⟩,⟨y,hy⟩),drawn⟩
      exact verticalLabel_at (gradient f) e

private theorem gradient_horizontal {n : ℕ} (f : EdgeConstants (cells n)) (x y : ℕ) :
    horizontalLabel (gradient f) x y = extendCells f.val x y - extendCells f.val x (y+1) := by
  cases x with
  | zero => simp [horizontalLabel_left, extendCells]
  | succ x =>
    change horizontalLabel (gradient f) (x+1) y = horizontalDifference f.val x y
    cases drawn : (grid n).horizontal x y with
    | false => rw [horizontalLabel_gap _ drawn, horizontalDifference_gap f drawn]
    | true =>
      obtain ⟨hx,hy⟩ := (grid_wallsInSquare n).2 _ _ drawn
      let e : HorizontalWall (side n) (grid n) := ⟨(⟨x,hx⟩,⟨y,by omega⟩),drawn⟩
      exact horizontalLabel_at (gradient f) e

/-- Differences of cell potentials satisfy the vertex equations. -/
def cellsKernel (n : ℕ) (f : EdgeConstants (cells n)) : GridKernel n := by
  refine ⟨gradient f, LinearMap.mem_ker.mpr ?_⟩
  funext p
  rw [incidence_at, gradient_vertical, gradient_vertical, gradient_horizontal, gradient_horizontal]
  change _ = (0 : ZMod 2)
  abel

theorem kernelCells_surjective (n : ℕ) : Function.Surjective (kernelCells n) := by
  intro f
  refine ⟨cellsKernel n f, ?_⟩
  have recover (x y : ℕ) :
      kernelPotential (cellsKernel n f) x y = extendCells f.val x y := by
    induction x with
    | zero => simp [kernelPotential_zero_left, extendCells]
    | succ x ih =>
      have step := kernelPotential_step_x (cellsKernel n f) x y
      change _ = verticalLabel (gradient f) x y at step
      rw [ih, gradient_vertical] at step
      exact sub_left_inj.mp step
  apply Subtype.ext
  funext p
  change kernelPotential (cellsKernel n f) (p.1.val+1) (p.2.val+1) = f.val p
  rw [recover]
  simp [extendCells, p.1.isLt, p.2.isLt]


theorem gridKernel_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (GridKernel n) = a n := by
  classical
  have eq := Fintype.card_congr (Equiv.ofBijective (kernelCells n)
    ⟨kernelCells_injective n, kernelCells_surjective n⟩)
  have left : Fintype.card (GridKernel n) = 2 ^ Module.finrank (ZMod 2) (GridKernel n) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have right : Fintype.card (EdgeConstants (cells n)) = 2 ^ a n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, cellConstants_finrank]
  rw [left, right] at eq
  exact (Nat.pow_right_injective (by decide : 1 < 2)) eq

private theorem card_grid_filter (m n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Fintype.card {p : Fin m × Fin n // P (p.1.val,p.2.val)} =
      ((Finset.range m ×ˢ Finset.range n).filter P).card := by
  let e : {p : Fin m × Fin n // P (p.1.val,p.2.val)} ≃
      ↥((Finset.range m ×ˢ Finset.range n).filter P) := {
    toFun p := ⟨(p.val.1.val,p.val.2.val), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.val.1.isLt,
        Finset.mem_range.mpr p.val.2.isLt⟩, p.property⟩⟩
    invFun p :=
      let bounds := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
      ⟨(⟨p.val.1,Finset.mem_range.mp bounds.1⟩,⟨p.val.2,Finset.mem_range.mp bounds.2⟩),
        (Finset.mem_filter.mp p.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  simpa using Fintype.card_congr e

theorem gridEuler : OMA.R_oeis_a328078_R1_H3_R1.H1 := by
  intro n
  have size := grid_incidence_nullity n
  rw [gridKernel_finrank, Fintype.card_sum,
    card_grid_filter (side n + 1) (side n) (fun p => (grid n).vertical p.1 p.2 = true),
    card_grid_filter (side n) (side n + 1) (fun p => (grid n).horizontal p.1 p.2 = true)] at size
  have vertices :
      activeVertices (side n) (grid n) =
        ((Finset.range (side n + 1) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).vertical p.1 p.2 = true ∨
            (0 < p.2 ∧ (grid n).vertical p.1 (p.2 - 1) = true) ∨
            (grid n).horizontal p.1 p.2 = true ∨
            (0 < p.1 ∧ (grid n).horizontal (p.1 - 1) p.2 = true))) := by
    ext ⟨x,y⟩
    rw [mem_activeVertices (grid_wallsInSquare n), Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_range]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    rcases h with v | ⟨hy,v⟩ | h | ⟨hx,h⟩
    · have b := (grid_wallsInSquare n).1 _ _ v
      omega
    · have b := (grid_wallsInSquare n).1 _ _ v
      omega
    · have b := (grid_wallsInSquare n).2 _ _ h
      omega
    · have b := (grid_wallsInSquare n).2 _ _ h
      omega
  rw [vertices] at size
  dsimp only
  omega


end A328078Euler

theorem result : OMA.R_oeis_a328078_R1_H3_R1.H1 := A328078Euler.gridEuler

end Child0

-- Adapted from proofs/oeis-a328078.R1.H3.R1.H2.lean
namespace Child1

/-!
# The order-12 recurrence for the wall-graph Euler characteristic
Step oeis-a328078.R1.H3.R1.H2. Credit: @samuelkahessay.

We count edge origins directly. The boundary and the T-rule identify the only
sink as the top-right corner. Thus E - V + 1 is the number of points with two
outgoing edges. In particular this proof never counts connected components.
The pass, T-rule and state calculations below come from @JamesSlash’s merged
grid proof, adapted to count just the local two-edge statistic.
-/
open OMA.S_oeis_a328078

namespace Conant

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L24 (via LTS Wiki)
def DELTA : Nat := 8143527887656848165525508833265326103521305370892864051193204914923802003311632000854529063405723222396654616273223908839492875054537972265613422785440137532670433941705083029418337823447335501456386289292262053172170417342702439292570863014514838448636242057661918511879947774032283537639420537789441384711096081778869085046053302319896006822700652458762082569586177592324165474939313661085173683398502377324154462031378491929848421615393868258586855909470435752209842822102261840663511946294887354331437525928237628760657573427304443208991902093125806998091936186411859071960036187604067969609840679614767702186143663080573055088223151303966605909772411404557984697548395541201024
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L25 (via LTS Wiki)
def OUTV : Nat := 1508480012368997479677759
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L26 (via LTS Wiki)
def OUTH : Nat := 1789763635998807131906551
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L27 (via LTS Wiki)
def VPM : Nat := 178493159646530272388044026758116934210870847420415796043871356071669273969692608516579981141872173662439029086543987463055779347922658442453036023212255415700835862557014817862472205097250074796078653567260221089285584764202294500385625429320293299762591139068525881203081141579730193418652090808348604071088103727990345704019269882727280468153720992691822655056020268154967901589628312284977858044254501968399930592091677983134965309893868839196823538580496931161534610170353731080325326858836347604090382152507453230936734169117537033234613859091951055953339509794039384460667919906819931306288585125869021433920580388478618094956910780263034114530301780879489744522881455679029016834760528538646126542351808883984951774046251864894672996219779993642032013549500403599613189998281391434350860777153152800857861200825008929819987030399810521534933809769312607677818408468490005910732436737082773623005178044825226833389352815001625518131348862315875875270022100479841856994584504802466479006788629021750613006373686417693146002505517185077130341073366058121439421970851344523203616619837871212643729281560424509956334024884318069437500135575799187705935144738890940092668819043219521430542971891556423563085878654751385083874747184628647888777389836438292410159563096684548144307093404129449548374580842534313913946614715493382463196243296779913856446651921324181224705441041711364260454330190207034675350591217114310176293100864818376347343774094784446218053733150899523021181148392776225251120318236705457102413282327029162828188915525369346796402997865414622660568052125408454385358706890590640962861887558220325512431108838657002409103055908654873458006590384944775351091571505178965559873640810663306488504712453294421913966406776541942249452296265916597448188916955052023856251799732606358955410265691536190729610424895403072165464552645487487567116672592429867116567954766151235962118136391607145337132968753741173340746298811348175338945863922781215690104573526274
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L28 (via LTS Wiki)
def HPM : Nat := 87154863108657359564474621316167925316883784103517816790353187749324471599971120366231221633895207486123472063557937527527940043175690422740460512174748885421340757481856893253452322833750939044896171938703240406091050992575660086335404959679510477109862053666556156837761267287525691703922791270515287157450370985351654455057187928080552347584839704485511178315697328953485693255710598395130728807527733158821286846642978738031918290352333988097060235249225105570153122667440052435415873765417032806113615180479848316939339570102964900458178252214421095946474204158854737205608986715185906040022068439341094707682750097909203612244720201102868941639590863947228504455161929785455171371683618809686539239701664839772086851761737957652300342309144004596936776851119081504581197512146088081406749744125854827481018685138426647712226911786784409189467556657130970029836989293391148794363478168207678668601534426603125463337862466978684736716647106290344421191980318426970330784406910279419063448312247510129448963140058982701158222419795982790274087062933262521567076564365334338860477680736877860824873340521935673285383351492617961326444055771702409413993774835037586272589196444496895645035079373560303387695527894913710734814864489965193374563394172096438003772216042498765133548228848472955020431401786004910949444851101769197766439870124181837143142535055018609203737398811763034387303293140311033029444968548536176015202240461165342955392203205800800340743084077698804141664593721246348222690230686329118999788871540504948005204332973690367636890746140103295330882276224078903097615359021441226965550945389398530963439931862736479778181745009068309596104518163137358564189541026392367448354530046533964402472965241430588783793276446343537035823347848685848478210030559359753594309778847879932133133771131186704140369220727768171512090556584639811161320011199530743047277042945009178395454170804829294025276327766861718875329430931760302558583618009011619505071210500
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L31 (via LTS Wiki)
def LC0 : Nat := 20815864389328872117785080167518593035650389823737095696074070440630248770144728947620137648053211306883026213019460876163863843057676063142949467063809184907498241159983527935810744552943276922027641776887298724922133979028037617651080172168384888839395697833518436550816798472764872935948974418916910003770514444357901240831908697468678086782385968583383656065281744605060205201391617
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L32 (via LTS Wiki)
def LC1 : Nat := 20815864389328872118913544874393935505659270393936939698364356424290553004013350325581703119690482035972547221609756951083559571698106231450519082400717656172272501490009701510985949792681041785961021224207401918772200839676869064687438537116987680242488017477172026507228774451227175531615681888747329126865372165409695802201906937586193843906818162330121397706089491619669499898363907
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L33 (via LTS Wiki)
def LC2 : Nat := 124895821600280538860049735654743646614438486052784458312534770456759240457167692382048584962323855856570991246753105218146343453110052992251249317608542527506702764273382686194793917829962659380297478362145268970248628976085192945869870444772615726842105742405718214958858873676414567293508109264774861195800352195641179842469841700915989290651354491487103608100685959713916351362236425
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L34 (via LTS Wiki)
def LC3 : Nat := 437136963727824597381377008847526621544996775795929887472275342076903527560688234513183922609507800382080286478265215360325295135055988485795915697258485588454129250566770028932693158905489813994678527230164613971731860346145511705326317104005814307930055750137963689640913780450659615354809540203360372370862300715774326968936379228957407566638835990950980350291718750765119574509944859
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L35 (via LTS Wiki)
def LC4 : Nat := 1706919302376632777916516264951843515254600761937802361684307586312546170855728316255597224496682860967606524458908533746038837727009271908601628654573796415271083994246529725530299142970599502597839458111671706084990043484190619299510394795385222747871311338536991684724246907627815928906899300076361811154084926378171184252386150186498122901227986380734331893955934639560682508366250075
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L36 (via LTS Wiki)
def LC5 : Nat := 6432180868044419782583981322473758883956779197954239069541994808811597759173923683751778385998996795619573645010522870704455319913693506653159259641481030480101449499828977565035258931828596434986915107860529083261669497940052045886947352752648084758680687395636892148371413658129875826023898101842986293991750422003143819130361356017711741133420522402977319327336818794482184107329913157
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L37 (via LTS Wiki)
def LC6 : Nat := 24354883410030711374221779013592400266602846695221208501202352394766957936191346464390926869439524715812538983896427419551058104531611135098951034322679399815060350277192150963227781906040365583186091601624812490261292795428605794911356862564099255148034175338982448623747729017024750984086269199740922629201621134547452714656515372187087776743666968463066207968203218589407334975982666929
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L38 (via LTS Wiki)
def LC7 : Nat := 92527799155468910147965521342493029528950243270817040980040455862288088046887181424912706699449893108542735558012320359851446313142833566151479069276932935802192953300193964796038579995414858001223005051685116886062738648760947563493578097330597666337540295265660257485777400579656176475041925573124629178300505354200212535426781995143453260856279443873232410654726275764240727490625343919
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L39 (via LTS Wiki)
def LO0 : Nat := 20815864389328872117785097385998049421401008824544676216616429553743451639439665066625103010371498650614571256824466160971603876413664223905844075607674519027435775923873512336153478707360510691012779006661911122005269618633098918061655538048903562673477012383780696343679513912400053247480279054846265231685372885949367836937730973924502630239154745760581122769509744879903685457543170
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L40 (via LTS Wiki)
def LO1 : Nat := 62447910797716983879163762737136730482728540452538665167504536588830877593760202224486095104572209185947678434838484042532244472280243956525360472193911731577429326243999233072978536898758224274195705127625853293666989400774450374436272669181973237763119939125542090100115983223257254918499230958409415824706381879426500780444875323301087917429212656744340959172715752064428796847325189
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L41 (via LTS Wiki)
def LO2 : Nat := 208160867291708521408940821338685750733293393966571376607856822854630736300724475160255195495364258163978579224556529748294648013001945103813147751608081711867156303312051589292756001293174798858997210511637223900647244463147801038103920090083024818548997941821075026533337517382615752070358852451503302532345748115084802480507818537359446207460345651248698789863106776162173778102321167
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L42 (via LTS Wiki)
def LO3 : Nat := 770197464118420250044836134710339238574811263943308041592577919693197948324014707420658386806760593295690281840693527060546883130157089345487622141193228416390054377336318669086498329139871741349272304308043340588862679380750503015557535046308941802730609040359817811887706800669972994344902217962286366424015238489344795805381219437287361768336618267167054068332367008521518069049917488
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L43 (via LTS Wiki)
def LO4 : Nat := 2955896893497355294669574577789353802723423193159988705388390605186220372125952806892772861011231725743146249386563980057386351838973499527462847878558541177552170885221491148891711131209502701137541502802106733550088947662768879771945466712620348731729713814592363940798547869752365410375768658457285898382805438603712419940330928619156134316137975335837682066870070746786160184965988521
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L44 (via LTS Wiki)
def LO5 : Nat := 11428085197654515572939921006627353873114232311444948615860922397802500123046436589481325427499600720603444223435348282090557983397117285797372635943338944311554940109193873793621182254784231905582923356787125647064568851386465561261951166241446419092120776802256504229789859997619033256956672376276320796609031514226607617041975434097634399773122607435002620637735508244087118103732224618
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L45 (via LTS Wiki)
def LO6 : Nat := 44421740364171810669612315008620612286015123980699466395465530726994083116784101029771097586963609312432429544979932956555279708854787108822177051399095952616791078935396284413099162365936061170825382677593374688952577702812108994495827009086120181232759809562185691623140454849404387709554318002693580397395128916299049130361254345604290785012877751253965558976543222286351945148573681935
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L46 (via LTS Wiki)
def LO7 : Nat := 172462085794922201798005721313695301922629698747894548554204627626689676115582895909341155068192590877457191919287705742658218192525744330041145049022996153341117788328628165585963700303283140016644824905153833846533686028827715012655528960247015959501639441102724565752501820309829423668262091993094469999730605445020392941038675647858261999343889523492883018286938438797982790928652771940

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L48 (via LTS Wiki)
def dl (q d : ℕ) : ℕ := (DELTA >>> (7 * (4 * q + d))) % 128
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L49 (via LTS Wiki)
def outv (q : ℕ) : Bool := OUTV.testBit q
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L50 (via LTS Wiki)
def outh (q : ℕ) : Bool := OUTH.testBit q
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L51 (via LTS Wiki)
def vp (a b : ℕ) : Bool := VPM.testBit (81 * a + b)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L52 (via LTS Wiki)
def hp (a b : ℕ) : Bool := HPM.testBit (81 * a + b)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L54 (via LTS Wiki)
def pq (q : ℕ) : Bool := outv (dl q 2)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L55 (via LTS Wiki)
def bot (q : ℕ) : Bool := q == 0 || q == 2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L56 (via LTS Wiki)
def lef (q : ℕ) : Bool := q == 0 || q == 1 || q == 4 || q == 5
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L57 (via LTS Wiki)
def cq (q : ℕ) : ℕ := if (outv q && outh q) = true then 1 else 0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L58 (via LTS Wiki)
def oq (q : ℕ) : ℕ := cq (dl q 0) + cq (dl q 2)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L59 (via LTS Wiki)
def rd (L q : ℕ) : ℕ := (L >>> (16 * q)) % 65536
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L60 (via LTS Wiki)
def lc (k : ℕ) : ℕ := [LC0, LC1, LC2, LC3, LC4, LC5, LC6, LC7].getD k 0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L61 (via LTS Wiki)
def lo (k : ℕ) : ℕ := [LO0, LO1, LO2, LO3, LO4, LO5, LO6, LO7].getD k 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L63 (via LTS Wiki)
def allB (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i r => f i && r) n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L65 (via LTS Wiki)
theorem allB_succ (n : ℕ) (f : ℕ → Bool) : allB (n+1) f = (f n && allB n f) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L67 (via LTS Wiki)
theorem allB_spec {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [allB_succ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h.2 i h1
    · subst h1; exact h.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L77 (via LTS Wiki)
theorem chk_dl : allB 81 (fun q => allB 4 (fun d => decide (dl q d < 81))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L80 (via LTS Wiki)
theorem chk_c1 : allB 81 (fun q => (outv (dl q 0) == outv q) && (outv (dl q 1) == outv q)
    && (outh (dl q 0) == outh q) && (outh (dl q 2) == outh q)
    && (outv (dl q 3) == outv (dl q 2))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L85 (via LTS Wiki)
theorem chk_bot : allB 81 (fun q => !bot q || (bot (dl q 0) && bot (dl q 2) && pq q)) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L88 (via LTS Wiki)
theorem chk_lef : allB 81 (fun q => !lef q || (lef (dl q 0) && lef (dl q 1) && outh (dl q 1))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L91 (via LTS Wiki)
theorem chk_vp0 : allB 81 (fun q => vp (dl q 0) (dl q 1) && vp (dl q 2) (dl q 3)) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L94 (via LTS Wiki)
theorem chk_vp1 : allB 81 (fun a => allB 81 (fun b => !vp a b ||
    (vp (dl a 1) (dl b 0) && vp (dl a 3) (dl b 2) && (pq b == xor (pq a) (outh b))))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L98 (via LTS Wiki)
theorem chk_hp0 : allB 81 (fun q => hp (dl q 0) (dl q 2) && hp (dl q 1) (dl q 3)
    && (outh (dl q 3) == xor (outh (dl q 1)) (outv (dl q 3)))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L102 (via LTS Wiki)
theorem chk_hp1 : allB 81 (fun a => allB 81 (fun b => !hp a b ||
    (hp (dl a 2) (dl b 0) && hp (dl a 3) (dl b 1)
      && (outh (dl b 1) == xor (outh (dl a 3)) (outv (dl b 1)))))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L113 (via LTS Wiki)
theorem chk_l0 : allB 81 (fun q => (rd (lc 0) q == cq q) && (rd (lo 0) q == oq q)) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L116 (via LTS Wiki)
theorem chk_lc : allB 7 (fun k => allB 81 (fun q => rd (lc (k+1)) q ==
    rd (lc k) (dl q 0) + rd (lc k) (dl q 1) + rd (lc k) (dl q 2) + rd (lc k) (dl q 3))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L120 (via LTS Wiki)
theorem chk_lo : allB 7 (fun k => allB 81 (fun q => rd (lo (k+1)) q ==
    rd (lo k) (dl q 0) + rd (lo k) (dl q 1) + rd (lo k) (dl q 2) + rd (lo k) (dl q 3))) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L124 (via LTS Wiki)
theorem chk_rec : allB 81 (fun q =>
    (rd (lo 6) q + 6 * rd (lc 5) q + 4 * rd (lc 4) q + 12 * rd (lo 3) q + 12 * rd (lo 2) q
        + 16 * rd (lc 1) q ==
      2 * rd (lc 6) q + 2 * rd (lo 5) q + 7 * rd (lo 4) q + 20 * rd (lc 3) q + 12 * rd (lo 1) q
        + 8 * rd (lo 0) q)
    && (rd (lc 7) q + 6 * rd (lo 5) q + 4 * rd (lo 4) q + 12 * rd (lc 4) q + 12 * rd (lc 3) q
        + 16 * rd (lo 1) q ==
      2 * rd (lo 6) q + 2 * rd (lc 6) q + 7 * rd (lc 5) q + 20 * rd (lo 3) q + 12 * rd (lc 2) q
        + 8 * rd (lc 1) q)) = true := by
  decide +kernel

/-! ### penDown -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L143 (via LTS Wiki)
theorem penDown_zero (w : ℕ → Bool) : penDown w 0 = true := by
  simp [penDown]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L146 (via LTS Wiki)
theorem penDown_succ (w : ℕ → Bool) (j : ℕ) :
    penDown w (j+1) = xor (penDown w j) (w (j+1)) := by
  unfold penDown
  have hI : Finset.Icc 1 (j+1) = insert (j+1) (Finset.Icc 1 j) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : (j+1) ∉ Finset.filter (fun t => w t = true) (Finset.Icc 1 j) := by
    simp
  rw [hI, Finset.filter_insert]
  by_cases hw : w (j+1) = true
  · rw [if_pos hw, Finset.card_insert_of_notMem hn, hw]
    have hc : ∀ c : ℕ, decide ((c + 1) % 2 = 0) = xor (decide (c % 2 = 0)) true := by
      intro c
      rcases Nat.mod_two_eq_zero_or_one c with h | h
      · have h2 : (c + 1) % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : (c + 1) % 2 = 0 := by omega
        simp [h, h2]
    exact hc _
  · rw [if_neg hw]
    have hw' : w (j+1) = false := by simpa using hw
    rw [hw']
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L171 (via LTS Wiki)
theorem penDown_congr {w w' : ℕ → Bool} : ∀ (j : ℕ), (∀ t, 1 ≤ t → t ≤ j → w t = w' t) →
    penDown w j = penDown w' j := by
  intro j
  induction j with
  | zero => intro _; rw [penDown_zero, penDown_zero]
  | succ j ih =>
    intro h
    rw [penDown_succ, penDown_succ, ih (fun t h1 h2 => h t h1 (by omega)), h (j+1) (by omega) le_rfl]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L180 (via LTS Wiki)
theorem penDown_dbl (w : ℕ → Bool) (y : ℕ) :
    penDown (fun j => decide (j % 2 = 0) && w (j/2)) y = penDown w (y/2) := by
  induction y with
  | zero => simp [penDown_zero]
  | succ y ih =>
    rw [penDown_succ, ih]
    rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
    · have h1 : (2*t+1) % 2 = 1 := by omega
      have h2 : (2*t+1)/2 = t := by omega
      have h3 : (2*t)/2 = t := by omega
      simp [h1, h2, h3]
    · have h1 : (2*t+1+1) % 2 = 0 := by omega
      have h2 : (2*t+1+1)/2 = t+1 := by omega
      have h3 : (2*t+1)/2 = t := by omega
      simp [h1, h2, h3, penDown_succ]

/-! ### weave, unfolded -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L198 (via LTS Wiki)
theorem weave_true_v (s d : ℕ) (g : Grid) (x y : ℕ) :
    (weave s d true g).vertical x y = (g.vertical x y ||
      (decide (0 < x ∧ x < s ∧ x % (2*d) = d) && decide (y < s) &&
        penDown (fun j => g.horizontal x j) y)) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L203 (via LTS Wiki)
theorem weave_true_h (s d : ℕ) (g : Grid) (x y : ℕ) :
    (weave s d true g).horizontal x y = g.horizontal x y := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L206 (via LTS Wiki)
theorem weave_false_v (s d : ℕ) (g : Grid) (x y : ℕ) :
    (weave s d false g).vertical x y = g.vertical x y := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L209 (via LTS Wiki)
theorem weave_false_h (s d : ℕ) (g : Grid) (x y : ℕ) :
    (weave s d false g).horizontal x y = (g.horizontal x y ||
      (decide (0 < y ∧ y < s ∧ y % (2*d) = d) && decide (x < s) &&
        penDown (fun i => g.vertical i y) x)) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L214 (via LTS Wiki)
theorem passes_succ (s k : ℕ) :
    passes s (k+1) = weave s (s / 2^(k/2+1)) (decide (k%2 = 0)) (passes s k) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L217 (via LTS Wiki)
theorem weave_v_keep {s d : ℕ} {u : Bool} {g : Grid} {x y : ℕ} (h : g.vertical x y = true) :
    (weave s d u g).vertical x y = true := by
  cases u
  · rw [weave_false_v]; exact h
  · rw [weave_true_v, h]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L223 (via LTS Wiki)
theorem weave_h_keep {s d : ℕ} {u : Bool} {g : Grid} {x y : ℕ} (h : g.horizontal x y = true) :
    (weave s d u g).horizontal x y = true := by
  cases u
  · rw [weave_false_h, h]; rfl
  · rw [weave_true_h]; exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L229 (via LTS Wiki)
theorem passes_v_mono (s : ℕ) {k : ℕ} {x y : ℕ} (h : (passes s k).vertical x y = true) :
    ∀ j, (passes s (k+j)).vertical x y = true := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => rw [← Nat.add_assoc, passes_succ]; exact weave_v_keep ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L236 (via LTS Wiki)
theorem passes_h_mono (s : ℕ) {k : ℕ} {x y : ℕ} (h : (passes s k).horizontal x y = true) :
    ∀ j, (passes s (k+j)).horizontal x y = true := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => rw [← Nat.add_assoc, passes_succ]; exact weave_h_keep ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L243 (via LTS Wiki)
theorem passes_left (s k : ℕ) {y : ℕ} (hy : y < s) : (passes s k).vertical 0 y = true := by
  have h0 : (passes s 0).vertical 0 y = true := by
    show decide ((0 = 0 ∨ 0 = s) ∧ y < s) = true
    simp [hy]
  have := passes_v_mono s h0 k
  rwa [Nat.zero_add] at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L250 (via LTS Wiki)
theorem passes_right (s k : ℕ) {y : ℕ} (hy : y < s) : (passes s k).vertical s y = true := by
  have h0 : (passes s 0).vertical s y = true := by
    show decide ((s = 0 ∨ s = s) ∧ y < s) = true
    simp [hy]
  have := passes_v_mono s h0 k
  rwa [Nat.zero_add] at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L257 (via LTS Wiki)
theorem passes_bottom (s k : ℕ) {x : ℕ} (hx : x < s) : (passes s k).horizontal x 0 = true := by
  have h0 : (passes s 0).horizontal x 0 = true := by
    show decide ((0 = 0 ∨ 0 = s) ∧ x < s) = true
    simp [hx]
  have := passes_h_mono s h0 k
  rwa [Nat.zero_add] at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L264 (via LTS Wiki)
theorem passes_top (s k : ℕ) {x : ℕ} (hx : x < s) : (passes s k).horizontal x s = true := by
  have h0 : (passes s 0).horizontal x s = true := by
    show decide ((s = 0 ∨ s = s) ∧ x < s) = true
    simp [hx]
  have := passes_h_mono s h0 k
  rwa [Nat.zero_add] at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L271 (via LTS Wiki)
theorem passes_v_range (s : ℕ) : ∀ (k x y : ℕ), (passes s k).vertical x y = true → x ≤ s ∧ y < s := by
  intro k
  induction k with
  | zero =>
    intro x y h
    have h' : decide ((x = 0 ∨ x = s) ∧ y < s) = true := h
    simp only [decide_eq_true_eq] at h'
    omega
  | succ k ih =>
    intro x y h
    rw [passes_succ] at h
    cases hu : decide (k % 2 = 0)
    · rw [hu, weave_false_v] at h; exact ih x y h
    · rw [hu, weave_true_v] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ih x y h
      · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L290 (via LTS Wiki)
theorem passes_h_range (s : ℕ) : ∀ (k x y : ℕ), (passes s k).horizontal x y = true → x < s ∧ y ≤ s := by
  intro k
  induction k with
  | zero =>
    intro x y h
    have h' : decide ((y = 0 ∨ y = s) ∧ x < s) = true := h
    simp only [decide_eq_true_eq] at h'
    omega
  | succ k ih =>
    intro x y h
    rw [passes_succ] at h
    cases hu : decide (k % 2 = 0)
    · rw [hu, weave_false_h] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ih x y h
      · omega
    · rw [hu, weave_true_h] at h; exact ih x y h

/-- The first pass draws the whole middle line. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L310 (via LTS Wiki)
theorem passes_middle (t k : ℕ) (ht : 0 < t) {y : ℕ} (hy : y < 2*t) :
    (passes (2*t) (k+1)).vertical t y = true := by
  have h1 : (passes (2*t) 1).vertical t y = true := by
    have e : passes (2*t) 1 = weave (2*t) (2*t / 2^(0/2+1)) true (passes (2*t) 0) := rfl
    have hd : 2*t / 2^(0/2+1) = t := by
      norm_num
    rw [e, hd, weave_true_v]
    have hp : penDown (fun j => (passes (2*t) 0).horizontal t j) y = true := by
      have hc : penDown (fun j => (passes (2*t) 0).horizontal t j) y = penDown (fun _ => false) y := by
        apply penDown_congr
        intro j h1 h2
        show decide ((j = 0 ∨ j = 2*t) ∧ t < 2*t) = false
        have : ¬ ((j = 0 ∨ j = 2*t) ∧ t < 2*t) := by omega
        simpa using this
      rw [hc]
      clear hc
      induction y with
      | zero => exact penDown_zero _
      | succ y ih => rw [penDown_succ, ih (by omega)]; rfl
    have hi : decide (0 < t ∧ t < 2*t ∧ t % (2*t) = t) = true := by
      have : t % (2*t) = t := Nat.mod_eq_of_lt (by omega)
      simp only [decide_eq_true_eq]
      omega
    rw [hp, hi]
    simp [hy]
  have := passes_v_mono (2*t) h1 k
  rwa [Nat.add_comm 1 k] at this

/-! ### doubling -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L340 (via LTS Wiki)
def dbl (g : Grid) : Grid where
  vertical x y := decide (x % 2 = 0) && g.vertical (x/2) (y/2)
  horizontal x y := decide (y % 2 = 0) && g.horizontal (x/2) (y/2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L344 (via LTS Wiki)
theorem interior_dbl (s d i : ℕ) : decide (0 < i ∧ i < 2*s ∧ i % (2*(2*d)) = 2*d) =
    (decide (i % 2 = 0) && decide (0 < i/2 ∧ i/2 < s ∧ (i/2) % (2*d) = d)) := by
  rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
  · have h3 : (2*t)/2 = t := by omega
    have h4 : (2*t) % (2*(2*d)) = 2 * (t % (2*d)) := Nat.mul_mod_mul_left 2 t (2*d)
    have h5 : (2*t) % 2 = 0 := by omega
    rw [h3, h4, h5]
    have : (0 < 2*t ∧ 2*t < 2*s ∧ 2*(t % (2*d)) = 2*d) ↔ (0 < t ∧ t < s ∧ t % (2*d) = d) := by
      omega
    rw [decide_eq_decide.mpr this]
    rfl
  · have h4 : ¬ (0 < 2*t+1 ∧ 2*t+1 < 2*s ∧ (2*t+1) % (2*(2*d)) = 2*d) := by
      rintro ⟨_, _, h⟩
      have h6 := Nat.mod_mod_of_dvd (2*t+1) (Dvd.intro (2*d) rfl : 2 ∣ 2*(2*d))
      rw [h] at h6
      omega
    have h5 : (2*t+1) % 2 = 1 := by omega
    rw [decide_eq_false h4, h5]
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L364 (via LTS Wiki)
theorem weave_dbl (s d : ℕ) (u : Bool) (g : Grid) :
    weave (2*s) (2*d) u (dbl g) = dbl (weave s d u g) := by
  cases u
  · have hv : (weave (2*s) (2*d) false (dbl g)).vertical = (dbl (weave s d false g)).vertical := rfl
    have hh : (weave (2*s) (2*d) false (dbl g)).horizontal = (dbl (weave s d false g)).horizontal := by
      funext x y
      rw [weave_false_h]
      show ((dbl g).horizontal x y || (decide (0 < y ∧ y < 2*s ∧ y % (2*(2*d)) = 2*d) && decide (x < 2*s) &&
          penDown (fun i => (dbl g).vertical i y) x)) =
        (decide (y % 2 = 0) && (weave s d false g).horizontal (x/2) (y/2))
      rw [weave_false_h, interior_dbl]
      have hp : penDown (fun i => (dbl g).vertical i y) x = penDown (fun i => g.vertical i (y/2)) (x/2) :=
        penDown_dbl (fun i => g.vertical i (y/2)) x
      rw [hp]
      have hx : decide (x < 2*s) = decide (x/2 < s) := by
        have : x < 2*s ↔ x/2 < s := by omega
        simp [this]
      rw [hx]
      show ((decide (y % 2 = 0) && g.horizontal (x/2) (y/2)) || _) = _
      cases decide (y % 2 = 0) <;> simp
    calc weave (2*s) (2*d) false (dbl g)
        = ⟨(weave (2*s) (2*d) false (dbl g)).vertical, (weave (2*s) (2*d) false (dbl g)).horizontal⟩ := rfl
      _ = ⟨(dbl (weave s d false g)).vertical, (dbl (weave s d false g)).horizontal⟩ := by rw [hv, hh]
      _ = dbl (weave s d false g) := rfl
  · have hh : (weave (2*s) (2*d) true (dbl g)).horizontal = (dbl (weave s d true g)).horizontal := rfl
    have hv : (weave (2*s) (2*d) true (dbl g)).vertical = (dbl (weave s d true g)).vertical := by
      funext x y
      rw [weave_true_v]
      show ((dbl g).vertical x y || (decide (0 < x ∧ x < 2*s ∧ x % (2*(2*d)) = 2*d) && decide (y < 2*s) &&
          penDown (fun j => (dbl g).horizontal x j) y)) =
        (decide (x % 2 = 0) && (weave s d true g).vertical (x/2) (y/2))
      rw [weave_true_v, interior_dbl]
      have hp : penDown (fun j => (dbl g).horizontal x j) y = penDown (fun j => g.horizontal (x/2) j) (y/2) :=
        penDown_dbl (fun j => g.horizontal (x/2) j) y
      rw [hp]
      have hy : decide (y < 2*s) = decide (y/2 < s) := by
        have : y < 2*s ↔ y/2 < s := by omega
        simp [this]
      rw [hy]
      show ((decide (x % 2 = 0) && g.vertical (x/2) (y/2)) || _) = _
      cases decide (x % 2 = 0) <;> simp
    calc weave (2*s) (2*d) true (dbl g)
        = ⟨(weave (2*s) (2*d) true (dbl g)).vertical, (weave (2*s) (2*d) true (dbl g)).horizontal⟩ := rfl
      _ = ⟨(dbl (weave s d true g)).vertical, (dbl (weave s d true g)).horizontal⟩ := by rw [hv, hh]
      _ = dbl (weave s d true g) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L410 (via LTS Wiki)
theorem boundary_dbl (s : ℕ) : boundary (2*s) = dbl (boundary s) := by
  have hv : (boundary (2*s)).vertical = (dbl (boundary s)).vertical := by
    funext x y
    show decide ((x = 0 ∨ x = 2*s) ∧ y < 2*s) = (decide (x % 2 = 0) && decide ((x/2 = 0 ∨ x/2 = s) ∧ y/2 < s))
    have : ((x = 0 ∨ x = 2*s) ∧ y < 2*s) ↔ (x % 2 = 0 ∧ ((x/2 = 0 ∨ x/2 = s) ∧ y/2 < s)) := by omega
    simp [this]
  have hh : (boundary (2*s)).horizontal = (dbl (boundary s)).horizontal := by
    funext x y
    show decide ((y = 0 ∨ y = 2*s) ∧ x < 2*s) = (decide (y % 2 = 0) && decide ((y/2 = 0 ∨ y/2 = s) ∧ x/2 < s))
    have : ((y = 0 ∨ y = 2*s) ∧ x < 2*s) ↔ (y % 2 = 0 ∧ ((y/2 = 0 ∨ y/2 = s) ∧ x/2 < s)) := by omega
    simp [this]
  calc boundary (2*s) = ⟨(boundary (2*s)).vertical, (boundary (2*s)).horizontal⟩ := rfl
    _ = ⟨(dbl (boundary s)).vertical, (dbl (boundary s)).horizontal⟩ := by rw [hv, hh]
    _ = dbl (boundary s) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L425 (via LTS Wiki)
theorem pow_div_dbl (m j : ℕ) (hj : j ≤ m) : 2^(m+1) / 2^j = 2 * (2^m / 2^j) := by
  obtain ⟨c, rfl⟩ : ∃ c, m = j + c := ⟨m - j, by omega⟩
  have h1 : 2^(j+c+1) = 2^j * (2 * 2^c) := by ring
  have h2 : 2^(j+c) = 2^j * 2^c := by ring
  rw [h1, h2, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by positivity)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L431 (via LTS Wiki)
theorem passes_dbl (m : ℕ) : ∀ k, k ≤ 2*m → passes (2^(m+1)) k = dbl (passes (2^m) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    show boundary (2^(m+1)) = dbl (boundary (2^m))
    rw [pow_succ, Nat.mul_comm]
    exact boundary_dbl _
  | succ k ih =>
    intro hk
    rw [passes_succ, passes_succ, ih (by omega), pow_div_dbl m (k/2+1) (by omega)]
    have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
    rw [e]
    exact weave_dbl _ _ _ _

/-! ### the two families -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L448 (via LTS Wiki)
def E (m : ℕ) : Grid := passes (2^m) (2*m)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L449 (via LTS Wiki)
def O (m : ℕ) : Grid := passes (2^(m+1)) (2*m+1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L451 (via LTS Wiki)
theorem side_even (m : ℕ) : side (2*m) = 2^m := by
  unfold side
  have : (2*m+1)/2 = m := by omega
  rw [this]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L456 (via LTS Wiki)
theorem side_odd (m : ℕ) : side (2*m+1) = 2^(m+1) := by
  unfold side
  have : (2*m+1+1)/2 = m+1 := by omega
  rw [this]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L461 (via LTS Wiki)
theorem grid_even (m : ℕ) : grid (2*m) = E m := by
  unfold grid E
  rw [side_even]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L465 (via LTS Wiki)
theorem grid_odd (m : ℕ) : grid (2*m+1) = O m := by
  unfold grid O
  rw [side_odd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L469 (via LTS Wiki)
theorem O_eq (m : ℕ) : O m = weave (2^(m+1)) 1 true (dbl (E m)) := by
  unfold O E
  rw [passes_succ, passes_dbl m (2*m) le_rfl]
  have h1 : (2*m)/2+1 = m+1 := by omega
  have h2 : decide ((2*m) % 2 = 0) = true := by simp
  rw [h1, h2, Nat.div_self (by positivity)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L476 (via LTS Wiki)
theorem E_succ_eq (m : ℕ) : E (m+1) = weave (2^(m+1)) 1 false (O m) := by
  unfold O E
  have e : 2*(m+1) = (2*m+1)+1 := by ring
  rw [e, passes_succ]
  have h1 : (2*m+1)/2+1 = m+1 := by omega
  have h2 : decide ((2*m+1) % 2 = 0) = false := by
    have : (2*m+1) % 2 = 1 := by omega
    simp [this]
  rw [h1, h2, Nat.div_self (by positivity)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L486 (via LTS Wiki)
theorem O_v_even (m x y : ℕ) : (O m).vertical (2*x) y = (E m).vertical x (y/2) := by
  rw [O_eq, weave_true_v]
  have h1 : (2*x) % (2*1) = 0 := by omega
  have h3 : (dbl (E m)).vertical (2*x) y = (decide ((2*x) % 2 = 0) && (E m).vertical ((2*x)/2) (y/2)) := rfl
  have h4 : (2*x)/2 = x := by omega
  have h5 : (2*x) % 2 = 0 := by omega
  rw [h3, h4, h5]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L495 (via LTS Wiki)
theorem O_v_odd (m x y : ℕ) (hx : 2*x+1 < 2^(m+1)) (hy : y < 2^(m+1)) :
    (O m).vertical (2*x+1) y = penDown (fun j => (E m).horizontal x j) (y/2) := by
  rw [O_eq, weave_true_v]
  have h2 : (0 < 2*x+1 ∧ 2*x+1 < 2^(m+1) ∧ (2*x+1) % (2*1) = 1) := by omega
  have h3 : (dbl (E m)).vertical (2*x+1) y =
      (decide ((2*x+1) % 2 = 0) && (E m).vertical ((2*x+1)/2) (y/2)) := rfl
  have h5 : (2*x+1) % 2 = 1 := by omega
  have hp : penDown (fun j => (dbl (E m)).horizontal (2*x+1) j) y =
      penDown (fun j => (E m).horizontal ((2*x+1)/2) j) (y/2) :=
    penDown_dbl (fun j => (E m).horizontal ((2*x+1)/2) j) y
  have h4 : (2*x+1)/2 = x := by omega
  rw [h3, h5, hp, h4]
  simp [h2, hy]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L509 (via LTS Wiki)
theorem O_h_even (m x y : ℕ) : (O m).horizontal x (2*y) = (E m).horizontal (x/2) y := by
  rw [O_eq, weave_true_h]
  have h3 : (dbl (E m)).horizontal x (2*y) = (decide ((2*y) % 2 = 0) && (E m).horizontal (x/2) ((2*y)/2)) := rfl
  have h4 : (2*y)/2 = y := by omega
  have h5 : (2*y) % 2 = 0 := by omega
  rw [h3, h4, h5]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L517 (via LTS Wiki)
theorem O_h_odd (m x y : ℕ) : (O m).horizontal x (2*y+1) = false := by
  rw [O_eq, weave_true_h]
  have h3 : (dbl (E m)).horizontal x (2*y+1) =
      (decide ((2*y+1) % 2 = 0) && (E m).horizontal (x/2) ((2*y+1)/2)) := rfl
  have h5 : (2*y+1) % 2 = 1 := by omega
  rw [h3, h5]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L525 (via LTS Wiki)
theorem E_v (m x y : ℕ) : (E (m+1)).vertical x y = (O m).vertical x y := by
  rw [E_succ_eq, weave_false_v]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L528 (via LTS Wiki)
theorem E_h_even (m x y : ℕ) : (E (m+1)).horizontal x (2*y) = (E m).horizontal (x/2) y := by
  rw [E_succ_eq, weave_false_h, O_h_even]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L532 (via LTS Wiki)
theorem E_h_odd (m x y : ℕ) (hy : 2*y+1 < 2^(m+1)) (hx : x < 2^(m+1)) :
    (E (m+1)).horizontal x (2*y+1) = penDown (fun i => (O m).vertical i (2*y+1)) x := by
  rw [E_succ_eq, weave_false_h, O_h_odd]
  have h2 : (0 < 2*y+1 ∧ 2*y+1 < 2^(m+1) ∧ (2*y+1) % (2*1) = 1) := by omega
  simp [h2, hx]

/-! ### walls and ranges for the two families -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L540 (via LTS Wiki)
theorem E_left (m : ℕ) {y : ℕ} (hy : y < 2^m) : (E m).vertical 0 y = true := passes_left _ _ hy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L541 (via LTS Wiki)
theorem E_right (m : ℕ) {y : ℕ} (hy : y < 2^m) : (E m).vertical (2^m) y = true := passes_right _ _ hy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L542 (via LTS Wiki)
theorem E_bottom (m : ℕ) {x : ℕ} (hx : x < 2^m) : (E m).horizontal x 0 = true := passes_bottom _ _ hx
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L543 (via LTS Wiki)
theorem E_top (m : ℕ) {x : ℕ} (hx : x < 2^m) : (E m).horizontal x (2^m) = true := passes_top _ _ hx
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L544 (via LTS Wiki)
theorem O_left (m : ℕ) {y : ℕ} (hy : y < 2^(m+1)) : (O m).vertical 0 y = true := passes_left _ _ hy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L545 (via LTS Wiki)
theorem O_bottom (m : ℕ) {x : ℕ} (hx : x < 2^(m+1)) : (O m).horizontal x 0 = true :=
  passes_bottom _ _ hx
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L547 (via LTS Wiki)
theorem O_top (m : ℕ) {x : ℕ} (hx : x < 2^(m+1)) : (O m).horizontal x (2^(m+1)) = true :=
  passes_top _ _ hx
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L549 (via LTS Wiki)
theorem E_v_range (m : ℕ) {x y : ℕ} (h : (E m).vertical x y = true) : x ≤ 2^m ∧ y < 2^m :=
  passes_v_range _ _ _ _ h
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L551 (via LTS Wiki)
theorem E_h_range (m : ℕ) {x y : ℕ} (h : (E m).horizontal x y = true) : x < 2^m ∧ y ≤ 2^m :=
  passes_h_range _ _ _ _ h
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L553 (via LTS Wiki)
theorem O_v_range (m : ℕ) {x y : ℕ} (h : (O m).vertical x y = true) : x ≤ 2^(m+1) ∧ y < 2^(m+1) :=
  passes_v_range _ _ _ _ h
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L555 (via LTS Wiki)
theorem O_h_range (m : ℕ) {x y : ℕ} (h : (O m).horizontal x y = true) : x < 2^(m+1) ∧ y ≤ 2^(m+1) :=
  passes_h_range _ _ _ _ h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L558 (via LTS Wiki)
theorem O_middle (m : ℕ) {y : ℕ} (hy : y < 2^(m+1)) : (O m).vertical (2^m) y = true := by
  have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
  unfold O
  rw [e]
  rw [e] at hy
  exact passes_middle (2^m) (2*m) (by positivity) hy

/-- At an interior grid point a line that stops must stop on a line that goes through. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L566 (via LTS Wiki)
def TRule (g : Grid) (s : ℕ) : Prop := ∀ x y, 0 < x → x < s → 0 < y → y < s →
  (g.vertical x y ≠ g.vertical x (y-1) → g.horizontal x y = true ∧ g.horizontal (x-1) y = true) ∧
  (g.horizontal x y ≠ g.horizontal (x-1) y → g.vertical x y = true ∧ g.vertical x (y-1) = true)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L570 (via LTS Wiki)
theorem trule_E0 : TRule (E 0) (2^0) := by
  intro x y hx0 hxs hy0 hys
  have : (2:ℕ)^0 = 1 := rfl
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L575 (via LTS Wiki)
theorem bool_t1 (P W : Bool) : (xor P W ≠ P → W = true ∧ W = true) ∧
    (W ≠ W → xor P W = true ∧ P = true) := by
  cases P <;> cases W <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L579 (via LTS Wiki)
theorem bool_t2 (U D L : Bool) (h : U = D) : (U ≠ D → xor L U = true ∧ L = true) ∧
    (xor L U ≠ L → U = true ∧ D = true) := by
  subst h
  cases U <;> cases L <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L584 (via LTS Wiki)
theorem bool_t3 (A : Bool) (X Y : Prop) : (A ≠ A → false = true ∧ false = true) ∧
    ((false : Bool) ≠ false → X ∧ Y) := by
  constructor
  · intro h; exact absurd rfl h
  · intro h; exact absurd rfl h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L590 (via LTS Wiki)
theorem trule_O (m : ℕ) (h : TRule (E m) (2^m)) : TRule (O m) (2^(m+1)) := by
  intro x y hx0 hxs hy0 hys
  rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩
  · rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · have a1 : (2*y')/2 = y' := by omega
      have a2 : (2*y'-1)/2 = y'-1 := by omega
      have a3 : (2*x')/2 = x' := by omega
      have a4 : (2*x'-1)/2 = x'-1 := by omega
      have hU : (O m).vertical (2*x') (2*y') = (E m).vertical x' y' := by
        rw [O_v_even, a1]
      have hD : (O m).vertical (2*x') (2*y'-1) = (E m).vertical x' (y'-1) := by
        rw [O_v_even, a2]
      have hR : (O m).horizontal (2*x') (2*y') = (E m).horizontal x' y' := by
        rw [O_h_even, a3]
      have hL : (O m).horizontal (2*x'-1) (2*y') = (E m).horizontal (x'-1) y' := by
        rw [O_h_even, a4]
      rw [hU, hD, hR, hL]
      exact h x' y' (by omega) (by omega) (by omega) (by omega)
    · have a1 : (2*y'+1)/2 = y' := by omega
      have a2 : (2*y'+1-1)/2 = y' := by omega
      have hU : (O m).vertical (2*x') (2*y'+1) = (E m).vertical x' y' := by
        rw [O_v_even, a1]
      have hD : (O m).vertical (2*x') (2*y'+1-1) = (E m).vertical x' y' := by
        rw [O_v_even, a2]
      rw [hU, hD, O_h_odd, O_h_odd]
      exact bool_t3 _ _ _
  · rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · obtain ⟨t, rfl⟩ : ∃ t, y' = t+1 := ⟨y'-1, by omega⟩
      have a1 : (2*(t+1))/2 = t+1 := by omega
      have a2 : (2*(t+1)-1)/2 = t := by omega
      have a3 : (2*x'+1)/2 = x' := by omega
      have a4 : (2*x'+1-1)/2 = x' := by omega
      have hU : (O m).vertical (2*x'+1) (2*(t+1)) =
          xor (penDown (fun j => (E m).horizontal x' j) t) ((E m).horizontal x' (t+1)) := by
        rw [O_v_odd m x' _ hxs hys, a1, penDown_succ]
      have hD : (O m).vertical (2*x'+1) (2*(t+1)-1) = penDown (fun j => (E m).horizontal x' j) t := by
        rw [O_v_odd m x' _ hxs (by omega), a2]
      have hR : (O m).horizontal (2*x'+1) (2*(t+1)) = (E m).horizontal x' (t+1) := by
        rw [O_h_even, a3]
      have hL : (O m).horizontal (2*x'+1-1) (2*(t+1)) = (E m).horizontal x' (t+1) := by
        rw [O_h_even, a4]
      rw [hU, hD, hR, hL]
      exact bool_t1 _ _
    · have a1 : (2*y'+1)/2 = y' := by omega
      have a2 : (2*y'+1-1)/2 = y' := by omega
      have hU : (O m).vertical (2*x'+1) (2*y'+1) = penDown (fun j => (E m).horizontal x' j) y' := by
        rw [O_v_odd m x' _ hxs hys, a1]
      have hD : (O m).vertical (2*x'+1) (2*y'+1-1) = penDown (fun j => (E m).horizontal x' j) y' := by
        rw [O_v_odd m x' _ hxs (by omega), a2]
      rw [hU, hD, O_h_odd, O_h_odd]
      exact bool_t3 _ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L642 (via LTS Wiki)
theorem trule_E_succ (m : ℕ) (h : TRule (O m) (2^(m+1))) : TRule (E (m+1)) (2^(m+1)) := by
  intro x y hx0 hxs hy0 hys
  rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
  · have hR : (E (m+1)).horizontal x (2*y') = (O m).horizontal x (2*y') := by
      rw [E_h_even, O_h_even]
    have hL : (E (m+1)).horizontal (x-1) (2*y') = (O m).horizontal (x-1) (2*y') := by
      rw [E_h_even, O_h_even]
    rw [E_v, E_v, hR, hL]
    exact h x (2*y') hx0 hxs hy0 hys
  · obtain ⟨t, rfl⟩ : ∃ t, x = t+1 := ⟨x-1, by omega⟩
    have hR : (E (m+1)).horizontal (t+1) (2*y'+1) =
        xor (penDown (fun i => (O m).vertical i (2*y'+1)) t) ((O m).vertical (t+1) (2*y'+1)) := by
      rw [E_h_odd m (t+1) y' hys hxs, penDown_succ]
    have hL : (E (m+1)).horizontal (t+1-1) (2*y'+1) = penDown (fun i => (O m).vertical i (2*y'+1)) t := by
      rw [Nat.add_sub_cancel, E_h_odd m t y' hys (by omega)]
    have hUD : (O m).vertical (t+1) (2*y'+1) = (O m).vertical (t+1) (2*y'+1-1) := by
      by_contra hne
      have := ((h (t+1) (2*y'+1) hx0 hxs hy0 hys).1 hne).1
      rw [O_h_odd] at this
      exact absurd this (by simp)
    rw [E_v, E_v, hR, hL]
    exact bool_t2 _ _ _ hUD

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L665 (via LTS Wiki)
theorem trule_both : ∀ m, TRule (E m) (2^m) ∧ TRule (O m) (2^(m+1)) := by
  intro m
  induction m with
  | zero => exact ⟨trule_E0, trule_O 0 trule_E0⟩
  | succ m ih =>
    have h1 := trule_E_succ m ih.2
    exact ⟨h1, trule_O (m+1) h1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L673 (via LTS Wiki)
theorem trule_grid (n : ℕ) : TRule (grid n) (side n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [grid_even, side_even]; exact (trule_both m).1
  · rw [grid_odd, side_odd]; exact (trule_both m).2

/-! ### consequences of the table checks -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L966 (via LTS Wiki)
theorem dl_lt {q d : ℕ} (hq : q < 81) (hd : d < 4) : dl q d < 81 := by
  have h := allB_spec (allB_spec chk_dl q hq) d hd
  simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L970 (via LTS Wiki)
theorem c1 {q : ℕ} (hq : q < 81) : outv (dl q 0) = outv q ∧ outv (dl q 1) = outv q ∧
    outh (dl q 0) = outh q ∧ outh (dl q 2) = outh q ∧ outv (dl q 3) = outv (dl q 2) := by
  have h := allB_spec chk_c1 q hq
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L976 (via LTS Wiki)
theorem bot_step {q : ℕ} (hq : q < 81) (hb : bot q = true) :
    bot (dl q 0) = true ∧ bot (dl q 2) = true ∧ pq q = true := by
  have h := allB_spec chk_bot q hq
  rw [hb] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, and_assoc] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L983 (via LTS Wiki)
theorem lef_step {q : ℕ} (hq : q < 81) (hb : lef q = true) :
    lef (dl q 0) = true ∧ lef (dl q 1) = true ∧ outh (dl q 1) = true := by
  have h := allB_spec chk_lef q hq
  rw [hb] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, and_assoc] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L990 (via LTS Wiki)
theorem vp_base {q : ℕ} (hq : q < 81) : vp (dl q 0) (dl q 1) = true ∧ vp (dl q 2) (dl q 3) = true := by
  have h := allB_spec chk_vp0 q hq
  simp only [Bool.and_eq_true] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L995 (via LTS Wiki)
theorem vp_step {a b : ℕ} (ha : a < 81) (hb : b < 81) (h : vp a b = true) :
    vp (dl a 1) (dl b 0) = true ∧ vp (dl a 3) (dl b 2) = true ∧ pq b = xor (pq a) (outh b) := by
  have h1 := allB_spec (allB_spec chk_vp1 a ha) b hb
  rw [h] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, and_assoc] at h1
  exact h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1002 (via LTS Wiki)
theorem hp_base {q : ℕ} (hq : q < 81) : hp (dl q 0) (dl q 2) = true ∧ hp (dl q 1) (dl q 3) = true ∧
    outh (dl q 3) = xor (outh (dl q 1)) (outv (dl q 3)) := by
  have h := allB_spec chk_hp0 q hq
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1008 (via LTS Wiki)
theorem hp_step {a b : ℕ} (ha : a < 81) (hb : b < 81) (h : hp a b = true) :
    hp (dl a 2) (dl b 0) = true ∧ hp (dl a 3) (dl b 1) = true ∧
      outh (dl b 1) = xor (outh (dl a 3)) (outv (dl b 1)) := by
  have h1 := allB_spec (allB_spec chk_hp1 a ha) b hb
  rw [h] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, and_assoc] at h1
  exact h1

/-! ### the state reached at a lattice point -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1028 (via LTS Wiki)
def st : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m+1, x, y => dl (st m (x/2) (y/2)) (2 * (x%2) + y%2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1032 (via LTS Wiki)
theorem st_succ (m x y : ℕ) : st (m+1) x y = dl (st m (x/2) (y/2)) (2 * (x%2) + y%2) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1034 (via LTS Wiki)
theorem st_lt : ∀ m x y, st m x y < 81 := by
  intro m
  induction m with
  | zero => intro x y; show (0:ℕ) < 81; omega
  | succ m ih =>
    intro x y
    rw [st_succ]
    exact dl_lt (ih _ _) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1043 (via LTS Wiki)
theorem st_ee (m x y : ℕ) : st (m+1) (2*x) (2*y) = dl (st m x y) 0 := by
  rw [st_succ]
  have h1 : (2*x)/2 = x := by omega
  have h2 : (2*y)/2 = y := by omega
  have h3 : 2 * ((2*x)%2) + (2*y)%2 = 0 := by omega
  rw [h1, h2, h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1050 (via LTS Wiki)
theorem st_eo (m x y : ℕ) : st (m+1) (2*x) (2*y+1) = dl (st m x y) 1 := by
  rw [st_succ]
  have h1 : (2*x)/2 = x := by omega
  have h2 : (2*y+1)/2 = y := by omega
  have h3 : 2 * ((2*x)%2) + (2*y+1)%2 = 1 := by omega
  rw [h1, h2, h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1057 (via LTS Wiki)
theorem st_oe (m x y : ℕ) : st (m+1) (2*x+1) (2*y) = dl (st m x y) 2 := by
  rw [st_succ]
  have h1 : (2*x+1)/2 = x := by omega
  have h2 : (2*y)/2 = y := by omega
  have h3 : 2 * ((2*x+1)%2) + (2*y)%2 = 2 := by omega
  rw [h1, h2, h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1064 (via LTS Wiki)
theorem st_oo (m x y : ℕ) : st (m+1) (2*x+1) (2*y+1) = dl (st m x y) 3 := by
  rw [st_succ]
  have h1 : (2*x+1)/2 = x := by omega
  have h2 : (2*y+1)/2 = y := by omega
  have h3 : 2 * ((2*x+1)%2) + (2*y+1)%2 = 3 := by omega
  rw [h1, h2, h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1071 (via LTS Wiki)
theorem st_bot : ∀ m x, bot (st m x 0) = true := by
  intro m
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    have hs := bot_step (st_lt m (x/2) 0) (ih (x/2))
    rcases Nat.even_or_odd' x with ⟨t, rfl | rfl⟩
    · have := st_ee m t 0
      rw [Nat.mul_zero] at this
      rw [this]
      have e : (2*t)/2 = t := by omega
      rw [e] at hs
      exact hs.1
    · have := st_oe m t 0
      rw [Nat.mul_zero] at this
      rw [this]
      have e : (2*t+1)/2 = t := by omega
      rw [e] at hs
      exact hs.2.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1092 (via LTS Wiki)
theorem st_lef : ∀ m y, lef (st m 0 y) = true := by
  intro m
  induction m with
  | zero => intro y; rfl
  | succ m ih =>
    intro y
    have hs := lef_step (st_lt m 0 (y/2)) (ih (y/2))
    rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
    · have := st_ee m 0 t
      rw [Nat.mul_zero] at this
      rw [this]
      have e : (2*t)/2 = t := by omega
      rw [e] at hs
      exact hs.1
    · have := st_eo m 0 t
      rw [Nat.mul_zero] at this
      rw [this]
      have e : (2*t+1)/2 = t := by omega
      rw [e] at hs
      exact hs.2.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1113 (via LTS Wiki)
theorem st_vp : ∀ m x y, y + 1 < 2^m → vp (st m x y) (st m x (y+1)) = true := by
  intro m
  induction m with
  | zero => intro x y h; have : (2:ℕ)^0 = 1 := rfl; omega
  | succ m ih =>
    intro x y h
    have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
    rcases Nat.even_or_odd' x with ⟨s, rfl | rfl⟩
    · rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
      · rw [st_ee, st_eo]; exact (vp_base (st_lt m s t)).1
      · have e2 : 2*t+1+1 = 2*(t+1) := by ring
        rw [e2, st_eo, st_ee]
        exact (vp_step (st_lt m s t) (st_lt m s (t+1)) (ih s t (by omega))).1
    · rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
      · rw [st_oe, st_oo]; exact (vp_base (st_lt m s t)).2
      · have e2 : 2*t+1+1 = 2*(t+1) := by ring
        rw [e2, st_oo, st_oe]
        exact (vp_step (st_lt m s t) (st_lt m s (t+1)) (ih s t (by omega))).2.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1132 (via LTS Wiki)
theorem st_hp : ∀ m x y, x + 1 < 2^m → hp (st m x y) (st m (x+1) y) = true := by
  intro m
  induction m with
  | zero => intro x y h; have : (2:ℕ)^0 = 1 := rfl; omega
  | succ m ih =>
    intro x y h
    have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
    rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
    · rcases Nat.even_or_odd' x with ⟨s, rfl | rfl⟩
      · rw [st_ee, st_oe]; exact (hp_base (st_lt m s t)).1
      · have e2 : 2*s+1+1 = 2*(s+1) := by ring
        rw [e2, st_oe, st_ee]
        exact (hp_step (st_lt m s t) (st_lt m (s+1) t) (ih s t (by omega))).1
    · rcases Nat.even_or_odd' x with ⟨s, rfl | rfl⟩
      · rw [st_eo, st_oo]; exact (hp_base (st_lt m s t)).2.1
      · have e2 : 2*s+1+1 = 2*(s+1) := by ring
        rw [e2, st_oo, st_eo]
        exact (hp_step (st_lt m s t) (st_lt m (s+1) t) (ih s t (by omega))).2.1

/-- Pen state along a column of horizontal walls. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1152 (via LTS Wiki)
theorem col_pen (m i : ℕ) : ∀ j, j < 2^m →
    penDown (fun j' => outh (st m i j')) j = pq (st m i j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [penDown_zero]
    exact (bot_step (st_lt m i 0) (st_bot m i)).2.2.symm
  | succ j ih =>
    intro hj
    rw [penDown_succ, ih (by omega)]
    exact (vp_step (st_lt m i j) (st_lt m i (j+1)) (st_vp m i j hj)).2.2.symm

/-- Pen state along an odd row of vertical walls. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1166 (via LTS Wiki)
theorem row_pen (m t : ℕ) : ∀ x, x < 2^(m+1) →
    penDown (fun i => outv (st (m+1) i (2*t+1))) x = outh (st (m+1) x (2*t+1)) := by
  intro x
  have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
  induction x with
  | zero =>
    intro _
    rw [penDown_zero]
    have := st_eo m 0 t
    rw [Nat.mul_zero] at this
    rw [this]
    exact (lef_step (st_lt m 0 t) (st_lef m t)).2.2.symm
  | succ x ih =>
    intro hx
    rw [penDown_succ, ih (by omega)]
    rcases Nat.even_or_odd' x with ⟨s, rfl | rfl⟩
    · rw [st_eo, st_oo]
      exact (hp_base (st_lt m s t)).2.2.symm
    · have e2 : 2*s+1+1 = 2*(s+1) := by ring
      rw [e2, st_oo, st_eo]
      exact (hp_step (st_lt m s t) (st_lt m (s+1) t) (st_hp m s t (by omega))).2.2.symm

/-! ### the automaton computes the even generations -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1190 (via LTS Wiki)
theorem auto_v_succ (m : ℕ)
    (ih : ∀ x y, x < 2^m → y < 2^m → (E m).vertical x y = outv (st m x y) ∧
      (E m).horizontal x y = outh (st m x y)) :
    ∀ x y, x < 2^(m+1) → y < 2^(m+1) → (O m).vertical x y = outv (st (m+1) x y) := by
  intro x y hx hy
  have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
  rcases Nat.even_or_odd' x with ⟨s, rfl | rfl⟩
  · rw [O_v_even, (ih s (y/2) (by omega) (by omega)).1]
    have hc := c1 (st_lt m s (y/2))
    rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
    · have e1 : (2*t)/2 = t := by omega
      rw [st_ee, e1]
      rw [e1] at hc
      exact hc.1.symm
    · have e1 : (2*t+1)/2 = t := by omega
      rw [st_eo, e1]
      rw [e1] at hc
      exact hc.2.1.symm
  · rw [O_v_odd m s y hx hy]
    have hp : penDown (fun j => (E m).horizontal s j) (y/2) =
        penDown (fun j' => outh (st m s j')) (y/2) := by
      apply penDown_congr
      intro j _ h2
      exact (ih s j (by omega) (by omega)).2
    rw [hp, col_pen m s (y/2) (by omega)]
    have hc := c1 (st_lt m s (y/2))
    rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
    · have e1 : (2*t)/2 = t := by omega
      rw [st_oe, e1]
      rfl
    · have e1 : (2*t+1)/2 = t := by omega
      rw [st_oo, e1]
      rw [e1] at hc
      exact hc.2.2.2.2.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1225 (via LTS Wiki)
theorem auto : ∀ m x y, x < 2^m → y < 2^m → (E m).vertical x y = outv (st m x y) ∧
    (E m).horizontal x y = outh (st m x y) := by
  intro m
  induction m with
  | zero =>
    intro x y hx hy
    have h1 : (2:ℕ)^0 = 1 := rfl
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0
    subst hy0
    constructor
    · have : (E 0).vertical 0 0 = true := E_left 0 (by omega)
      rw [this]; decide
    · have : (E 0).horizontal 0 0 = true := E_bottom 0 (by omega)
      rw [this]; decide
  | succ m ih =>
    intro x y hx hy
    have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
    have hv := auto_v_succ m ih
    refine ⟨by rw [E_v]; exact hv x y hx hy, ?_⟩
    rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
    · rw [E_h_even, (ih (x/2) t (by omega) (by omega)).2]
      have hc := c1 (st_lt m (x/2) t)
      rcases Nat.even_or_odd' x with ⟨s, rfl | rfl⟩
      · have e1 : (2*s)/2 = s := by omega
        rw [st_ee, e1]
        rw [e1] at hc
        exact hc.2.2.1.symm
      · have e1 : (2*s+1)/2 = s := by omega
        rw [st_oe, e1]
        rw [e1] at hc
        exact hc.2.2.2.1.symm
    · rw [E_h_odd m x t hy hx]
      have hp : penDown (fun i => (O m).vertical i (2*t+1)) x =
          penDown (fun i => outv (st (m+1) i (2*t+1))) x := by
        apply penDown_congr
        intro i _ h2
        exact hv i (2*t+1) (by omega) hy
      rw [hp, row_pen m t x hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1266 (via LTS Wiki)
theorem auto_O_h (m x y : ℕ) (hx : x < 2^(m+1)) (hy : 2*y < 2^(m+1)) :
    (O m).horizontal x (2*y) = outh (st (m+1) x (2*y)) := by
  have h := (auto (m+1) x (2*y) hx hy).2
  rw [E_h_even] at h
  rw [O_h_even]
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1273 (via LTS Wiki)
theorem auto_O_v (m x y : ℕ) (hx : x < 2^(m+1)) (hy : y < 2^(m+1)) :
    (O m).vertical x y = outv (st (m+1) x y) := by
  have h := (auto (m+1) x y hx hy).1
  rw [E_v] at h
  exact h

/-! ### counting corner cells with the automaton -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1281 (via LTS Wiki)
theorem sum_range_two_mul (f : ℕ → ℕ) (n : ℕ) :
    ∑ x ∈ Finset.range (2*n), f x = ∑ x ∈ Finset.range n, (f (2*x) + f (2*x+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2*(n+1) = 2*n+1+1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1290 (via LTS Wiki)
def Sm (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2^m), ∑ y ∈ Finset.range (2^m), f (st m x y)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1293 (via LTS Wiki)
def Tq (f : ℕ → ℕ) (q : ℕ) : ℕ := f (dl q 0) + f (dl q 1) + f (dl q 2) + f (dl q 3)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1295 (via LTS Wiki)
theorem Sm_succ (m : ℕ) (f : ℕ → ℕ) : Sm (m+1) f = Sm m (Tq f) := by
  unfold Sm
  have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
  rw [e, sum_range_two_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_range_two_mul, sum_range_two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [st_ee, st_eo, st_oe, st_oo]
  unfold Tq
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1308 (via LTS Wiki)
def Nf (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, q => f q
  | k+1, q => Nf f k (dl q 0) + Nf f k (dl q 1) + Nf f k (dl q 2) + Nf f k (dl q 3)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1312 (via LTS Wiki)
theorem Nf_succ (f : ℕ → ℕ) (k q : ℕ) : Nf f (k+1) q =
    Nf f k (dl q 0) + Nf f k (dl q 1) + Nf f k (dl q 2) + Nf f k (dl q 3) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1315 (via LTS Wiki)
theorem Tq_Nf (f : ℕ → ℕ) (k : ℕ) : Tq (Nf f k) = Nf f (k+1) := by
  funext q
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1319 (via LTS Wiki)
theorem Sm_Nf (f : ℕ → ℕ) : ∀ m k, Sm m (Nf f k) = Nf f (k+m) 0 := by
  intro m
  induction m with
  | zero =>
    intro k
    simp [Sm, st]
  | succ m ih =>
    intro k
    rw [Sm_succ, Tq_Nf, ih (k+1)]
    have e : k + 1 + m = k + (m + 1) := by omega
    rw [e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1331 (via LTS Wiki)
theorem Sm_zero_Nf (f : ℕ → ℕ) (m : ℕ) : Sm m f = Nf f m 0 := by
  have h := Sm_Nf f m 0
  rw [Nat.zero_add] at h
  have h0 : Nf f 0 = f := by funext q; rfl
  rw [h0] at h
  exact h

def corners (n : ℕ) : ℕ := ∑ x ∈ Finset.range (side n), ∑ y ∈ Finset.range (side n),
    (if ((grid n).vertical x y && (grid n).horizontal x y) = true then 1 else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1338 (via LTS Wiki)
theorem corners_even (m : ℕ) : corners (2*m) = Nf cq m 0 := by
  rw [corners, side_even, grid_even, ← Sm_zero_Nf]
  unfold Sm
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mem_range] at hx hy
  obtain ⟨h1, h2⟩ := auto m x y hx hy
  rw [h1, h2]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1350 (via LTS Wiki)
theorem corners_odd (m : ℕ) : corners (2*m+1) = Nf oq m 0 := by
  rw [corners, side_odd, grid_odd, ← Sm_zero_Nf]
  have e : (2:ℕ)^(m+1) = 2 * 2^m := by ring
  unfold Sm
  rw [e, sum_range_two_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  rw [sum_range_two_mul, sum_range_two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mem_range] at hy
  rw [O_h_odd, O_h_odd, auto_O_v m (2*x) (2*y) (by omega) (by omega),
    auto_O_h m (2*x) y (by omega) (by omega), auto_O_v m (2*x+1) (2*y) (by omega) (by omega),
    auto_O_h m (2*x+1) y (by omega) (by omega), st_ee, st_oe]
  simp [oq, cq]

/-! ### the recurrence on all states -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1369 (via LTS Wiki)
theorem Nc_list : ∀ k, k ≤ 7 → ∀ q, q < 81 → Nf cq k q = rd (lc k) q := by
  intro k
  induction k with
  | zero =>
    intro _ q hq
    have h := allB_spec chk_l0 q hq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.symm
  | succ k ih =>
    intro hk q hq
    have h := allB_spec (allB_spec chk_lc k (by omega)) q hq
    rw [beq_iff_eq] at h
    rw [Nf_succ, h, ih (by omega) _ (dl_lt hq (by omega)), ih (by omega) _ (dl_lt hq (by omega)),
      ih (by omega) _ (dl_lt hq (by omega)), ih (by omega) _ (dl_lt hq (by omega))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1384 (via LTS Wiki)
theorem No_list : ∀ k, k ≤ 7 → ∀ q, q < 81 → Nf oq k q = rd (lo k) q := by
  intro k
  induction k with
  | zero =>
    intro _ q hq
    have h := allB_spec chk_l0 q hq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2.symm
  | succ k ih =>
    intro hk q hq
    have h := allB_spec (allB_spec chk_lo k (by omega)) q hq
    rw [beq_iff_eq] at h
    rw [Nf_succ, h, ih (by omega) _ (dl_lt hq (by omega)), ih (by omega) _ (dl_lt hq (by omega)),
      ih (by omega) _ (dl_lt hq (by omega)), ih (by omega) _ (dl_lt hq (by omega))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1399 (via LTS Wiki)
theorem Nf_shift (f : ℕ → ℕ) (k j q : ℕ) : Nf f (k+1+j) q =
    Nf f (k+j) (dl q 0) + Nf f (k+j) (dl q 1) + Nf f (k+j) (dl q 2) + Nf f (k+j) (dl q 3) := by
  have e : k + 1 + j = (k + j) + 1 := by omega
  rw [e]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1405 (via LTS Wiki)
theorem rec_both : ∀ k q, q < 81 →
    (Nf oq (k+6) q + 6 * Nf cq (k+5) q + 4 * Nf cq (k+4) q + 12 * Nf oq (k+3) q
        + 12 * Nf oq (k+2) q + 16 * Nf cq (k+1) q =
      2 * Nf cq (k+6) q + 2 * Nf oq (k+5) q + 7 * Nf oq (k+4) q + 20 * Nf cq (k+3) q
        + 12 * Nf oq (k+1) q + 8 * Nf oq k q) ∧
    (Nf cq (k+7) q + 6 * Nf oq (k+5) q + 4 * Nf oq (k+4) q + 12 * Nf cq (k+4) q
        + 12 * Nf cq (k+3) q + 16 * Nf oq (k+1) q =
      2 * Nf oq (k+6) q + 2 * Nf cq (k+6) q + 7 * Nf cq (k+5) q + 20 * Nf oq (k+3) q
        + 12 * Nf cq (k+2) q + 8 * Nf cq (k+1) q) := by
  intro k
  induction k with
  | zero =>
    intro q hq
    have h := allB_spec chk_rec q hq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [Nat.zero_add]
    have c1 := Nc_list 1 (by omega) q hq
    have c2 := Nc_list 2 (by omega) q hq
    have c3 := Nc_list 3 (by omega) q hq
    have c4 := Nc_list 4 (by omega) q hq
    have c5 := Nc_list 5 (by omega) q hq
    have c6 := Nc_list 6 (by omega) q hq
    have c7 := Nc_list 7 (by omega) q hq
    have o0 := No_list 0 (by omega) q hq
    have o1 := No_list 1 (by omega) q hq
    have o2 := No_list 2 (by omega) q hq
    have o3 := No_list 3 (by omega) q hq
    have o4 := No_list 4 (by omega) q hq
    have o5 := No_list 5 (by omega) q hq
    have o6 := No_list 6 (by omega) q hq
    rw [c1, c2, c3, c4, c5, c6, c7, o0, o1, o2, o3, o4, o5, o6]
    exact h
  | succ k ih =>
    intro q hq
    have h0 := ih (dl q 0) (dl_lt hq (by omega))
    have h1 := ih (dl q 1) (dl_lt hq (by omega))
    have h2 := ih (dl q 2) (dl_lt hq (by omega))
    have h3 := ih (dl q 3) (dl_lt hq (by omega))
    have o0 := Nf_succ oq k q
    have o1 := Nf_shift oq k 1 q
    have o2 := Nf_shift oq k 2 q
    have o3 := Nf_shift oq k 3 q
    have o4 := Nf_shift oq k 4 q
    have o5 := Nf_shift oq k 5 q
    have o6 := Nf_shift oq k 6 q
    have c1 := Nf_shift cq k 1 q
    have c2 := Nf_shift cq k 2 q
    have c3 := Nf_shift cq k 3 q
    have c4 := Nf_shift cq k 4 q
    have c5 := Nf_shift cq k 5 q
    have c6 := Nf_shift cq k 6 q
    have c7 := Nf_shift cq k 7 q
    constructor
    · omega
    · omega

def cornerRecurrence (n : ℕ) : Prop :=
  (corners n : ℤ) = 2*(corners (n-1) : ℤ) + 2*(corners (n-2) : ℤ) - 6*(corners (n-3) : ℤ)
    + 7*(corners (n-4) : ℤ) - 4*(corners (n-5) : ℤ) - 12*(corners (n-6) : ℤ)
    + 20*(corners (n-7) : ℤ) - 12*(corners (n-8) : ℤ) + 12*(corners (n-10) : ℤ)
    - 16*(corners (n-11) : ℤ) + 8*(corners (n-12) : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/oeis-a328078.lean#L1463 (via LTS Wiki)
theorem corner_recurrence (n : ℕ) (hn : 12 < n) : cornerRecurrence n := by
  unfold cornerRecurrence
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 7 := ⟨j - 7, by omega⟩
    have e0 : corners (2*(k+7)) = Nf cq (k+7) 0 := corners_even _
    have e1 : corners (2*(k+7)-1) = Nf oq (k+6) 0 := by
      have : 2*(k+7)-1 = 2*(k+6)+1 := by omega
      rw [this]; exact corners_odd _
    have e2 : corners (2*(k+7)-2) = Nf cq (k+6) 0 := by
      have : 2*(k+7)-2 = 2*(k+6) := by omega
      rw [this]; exact corners_even _
    have e3 : corners (2*(k+7)-3) = Nf oq (k+5) 0 := by
      have : 2*(k+7)-3 = 2*(k+5)+1 := by omega
      rw [this]; exact corners_odd _
    have e4 : corners (2*(k+7)-4) = Nf cq (k+5) 0 := by
      have : 2*(k+7)-4 = 2*(k+5) := by omega
      rw [this]; exact corners_even _
    have e5 : corners (2*(k+7)-5) = Nf oq (k+4) 0 := by
      have : 2*(k+7)-5 = 2*(k+4)+1 := by omega
      rw [this]; exact corners_odd _
    have e6 : corners (2*(k+7)-6) = Nf cq (k+4) 0 := by
      have : 2*(k+7)-6 = 2*(k+4) := by omega
      rw [this]; exact corners_even _
    have e7 : corners (2*(k+7)-7) = Nf oq (k+3) 0 := by
      have : 2*(k+7)-7 = 2*(k+3)+1 := by omega
      rw [this]; exact corners_odd _
    have e8 : corners (2*(k+7)-8) = Nf cq (k+3) 0 := by
      have : 2*(k+7)-8 = 2*(k+3) := by omega
      rw [this]; exact corners_even _
    have e10 : corners (2*(k+7)-10) = Nf cq (k+2) 0 := by
      have : 2*(k+7)-10 = 2*(k+2) := by omega
      rw [this]; exact corners_even _
    have e11 : corners (2*(k+7)-11) = Nf oq (k+1) 0 := by
      have : 2*(k+7)-11 = 2*(k+1)+1 := by omega
      rw [this]; exact corners_odd _
    have e12 : corners (2*(k+7)-12) = Nf cq (k+1) 0 := by
      have : 2*(k+7)-12 = 2*(k+1) := by omega
      rw [this]; exact corners_even _
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e10, e11, e12]
    have h := (rec_both k 0 (by omega)).2
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 6 := ⟨j - 6, by omega⟩
    have e0 : corners (2*(k+6)+1) = Nf oq (k+6) 0 := corners_odd _
    have e1 : corners (2*(k+6)+1-1) = Nf cq (k+6) 0 := by
      have : 2*(k+6)+1-1 = 2*(k+6) := by omega
      rw [this]; exact corners_even _
    have e2 : corners (2*(k+6)+1-2) = Nf oq (k+5) 0 := by
      have : 2*(k+6)+1-2 = 2*(k+5)+1 := by omega
      rw [this]; exact corners_odd _
    have e3 : corners (2*(k+6)+1-3) = Nf cq (k+5) 0 := by
      have : 2*(k+6)+1-3 = 2*(k+5) := by omega
      rw [this]; exact corners_even _
    have e4 : corners (2*(k+6)+1-4) = Nf oq (k+4) 0 := by
      have : 2*(k+6)+1-4 = 2*(k+4)+1 := by omega
      rw [this]; exact corners_odd _
    have e5 : corners (2*(k+6)+1-5) = Nf cq (k+4) 0 := by
      have : 2*(k+6)+1-5 = 2*(k+4) := by omega
      rw [this]; exact corners_even _
    have e6 : corners (2*(k+6)+1-6) = Nf oq (k+3) 0 := by
      have : 2*(k+6)+1-6 = 2*(k+3)+1 := by omega
      rw [this]; exact corners_odd _
    have e7 : corners (2*(k+6)+1-7) = Nf cq (k+3) 0 := by
      have : 2*(k+6)+1-7 = 2*(k+3) := by omega
      rw [this]; exact corners_even _
    have e8 : corners (2*(k+6)+1-8) = Nf oq (k+2) 0 := by
      have : 2*(k+6)+1-8 = 2*(k+2)+1 := by omega
      rw [this]; exact corners_odd _
    have e10 : corners (2*(k+6)+1-10) = Nf oq (k+1) 0 := by
      have : 2*(k+6)+1-10 = 2*(k+1)+1 := by omega
      rw [this]; exact corners_odd _
    have e11 : corners (2*(k+6)+1-11) = Nf cq (k+1) 0 := by
      have : 2*(k+6)+1-11 = 2*(k+1) := by omega
      rw [this]; exact corners_even _
    have e12 : corners (2*(k+6)+1-12) = Nf oq k 0 := by
      have : 2*(k+6)+1-12 = 2*k+1 := by omega
      rw [this]; exact corners_odd _
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e10, e11, e12]
    have h := (rec_both k 0 (by omega)).1
    omega

end Conant


open OMA.S_oeis_a328078 Finset

namespace WallOrigins

def up (g : Grid) (s : ℕ) :=
  (range (s+1) ×ˢ range s).filter fun p => g.vertical p.1 p.2 = true

def right (g : Grid) (s : ℕ) :=
  (range s ×ˢ range (s+1)).filter fun p => g.horizontal p.1 p.2 = true

def incident (g : Grid) (s : ℕ) :=
  (range (s+1) ×ˢ range (s+1)).filter fun p =>
    g.vertical p.1 p.2 = true ∨
    (0 < p.2 ∧ g.vertical p.1 (p.2-1) = true) ∨
    g.horizontal p.1 p.2 = true ∨
    (0 < p.1 ∧ g.horizontal (p.1-1) p.2 = true)

def excess (g : Grid) (s : ℕ) : ℤ :=
  (((up g s).card + (right g s).card : ℕ) : ℤ) - ((incident g s).card : ℤ) + 1

/-- No interior wall can end with both of the outgoing directions absent.
The statement only uses incidence, not the process that produced the grid. -/
theorem one_sink (g : Grid) (s : ℕ) (hs : 0 < s) (ht : Conant.TRule g s)
    (l : ∀ y, y < s → g.vertical 0 y = true)
    (r : ∀ y, y < s → g.vertical s y = true)
    (b : ∀ x, x < s → g.horizontal x 0 = true)
    (t : ∀ x, x < s → g.horizontal x s = true) :
    incident g s = insert (s,s) (up g s ∪ right g s) := by
  ext ⟨x,y⟩
  simp only [incident, up, right, mem_filter, mem_product, mem_range, mem_insert,
    mem_union, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx,hy⟩, h⟩
    by_cases ex : x = s
    · subst x
      by_cases ey : y = s
      · exact Or.inl ⟨rfl,ey⟩
      · exact Or.inr (Or.inl ⟨⟨hx, by omega⟩, r y (by omega)⟩)
    by_cases ey : y = s
    · subst y
      exact Or.inr (Or.inr ⟨⟨by omega,hy⟩, t x (by omega)⟩)
    have ox : g.vertical x y = true ∨ g.horizontal x y = true := by
      by_cases hx0 : x = 0
      · exact Or.inl (hx0.symm ▸ l y (by omega))
      by_cases hy0 : y = 0
      · exact Or.inr (hy0.symm ▸ b x (by omega))
      have tr := ht x y (by omega) (by omega) (by omega) (by omega)
      rcases h with hv | ⟨_,hv⟩ | hh | ⟨_,hh⟩
      · exact Or.inl hv
      · by_cases v : g.vertical x y = true
        · exact Or.inl v
        · exact Or.inr (tr.1 (fun e => v (e.trans hv))).1
      · exact Or.inr hh
      · by_cases q : g.horizontal x y = true
        · exact Or.inr q
        · exact Or.inl (tr.2 (fun e => q (e.trans hh))).1
    exact Or.inr (ox.imp (fun v => ⟨⟨hx,by omega⟩,v⟩) (fun q => ⟨⟨by omega,hy⟩,q⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨⟨hx,hy⟩,v⟩ | ⟨⟨hx,hy⟩,q⟩)
    · exact ⟨⟨by omega,by omega⟩, Or.inr (Or.inl ⟨hs,r _ (by omega)⟩)⟩
    · exact ⟨⟨hx, by omega⟩, Or.inl v⟩
    · exact ⟨⟨by omega,hy⟩, Or.inr (Or.inr (Or.inl q))⟩

/-- Edge count minus vertex count plus one is the number of double origins. -/
theorem two_origins (g : Grid) (s : ℕ)
    (hh : incident g s = insert (s,s) (up g s ∪ right g s)) :
    excess g s = ((∑ x ∈ range s, ∑ y ∈ range s,
       if (g.vertical x y && g.horizontal x y) = true then 1 else 0 : ℕ) : ℤ) := by
  have miss : (s,s) ∉ up g s ∪ right g s := by simp [up, right]
  have hi : up g s ∩ right g s = (range s ×ˢ range s).filter
      (fun p => (g.vertical p.1 p.2 && g.horizontal p.1 p.2) = true) := by
    ext ⟨x,y⟩
    simp only [up, right, mem_inter, mem_product, mem_filter, mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨⟨_,hy⟩,v⟩,⟨⟨hx,_⟩,q⟩⟩
      exact ⟨⟨hx,hy⟩,v,q⟩
    · rintro ⟨⟨hx,hy⟩,v,q⟩
      exact ⟨⟨⟨by omega,hy⟩,v⟩,⟨⟨hx,by omega⟩,q⟩⟩
  have hh' := card_union_add_card_inter (up g s) (right g s)
  rw [hi, card_filter, sum_product] at hh'
  unfold excess
  rw [hh, card_insert_of_notMem miss, ← hh']
  push_cast
  ring

theorem euler_corners (n : ℕ) :
    excess (grid n) (side n) = (Conant.corners n : ℤ) := by
  refine two_origins _ _ (one_sink _ _ (by unfold side; positivity) (Conant.trule_grid n)
    (fun _ h => Conant.passes_left _ _ h) (fun _ h => Conant.passes_right _ _ h)
    (fun _ h => Conant.passes_bottom _ _ h) (fun _ h => Conant.passes_top _ _ h))

end WallOrigins

open WallOrigins in
theorem result : OMA.R_oeis_a328078_R1_H3_R1.H2 := by
  let e := fun j => excess (grid j) (side j)
  intro n hn
  change e n = 2 * e (n-1) + 2 * e (n-2) - 6 * e (n-3) + 7 * e (n-4)
    - 4 * e (n-5) - 12 * e (n-6) + 20 * e (n-7) - 12 * e (n-8)
    + 12 * e (n-10) - 16 * e (n-11) + 8 * e (n-12)
  simp only [e, euler_corners]
  exact Conant.corner_recurrence n hn

end Child1

theorem OMA.solution : OMA.R_oeis_a328078_R1.H3 :=
  OMA.R_oeis_a328078_R1_H3_R1.main Child0.result Child1.result
