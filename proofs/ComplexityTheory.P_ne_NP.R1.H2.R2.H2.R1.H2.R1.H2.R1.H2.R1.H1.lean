import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra


namespace ParserScratch

private def unary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def triple : List Bool → Option ((ℕ × ℕ × ℕ) × List Bool) := fun s => do
  let (a, r) ← unary s
  let (b, r) ← unary r
  let (c, r) ← unary r
  some ((a, b, c), r)

private def clauses : ℕ → List Bool → Option (List (ℕ × ℕ × ℕ)) :=
  Nat.rec (fun s => if s.isEmpty then some [] else none)
    (fun _ prev s => if s.isEmpty then some [] else do
      let (t, r) ← triple s
      let ts ← prev r
      some (t :: ts))

private def code (t : ℕ × ℕ × ℕ) : List Bool :=
  (List.replicate t.1 true ++ [false]) ++
    (List.replicate t.2.1 true ++ [false]) ++ (List.replicate t.2.2 true ++ [false])

private def enc (cs : List (ℕ × ℕ × ℕ)) : List Bool := cs.flatMap code

private theorem unary_spec (n : ℕ) (r : List Bool) :
    unary (List.replicate n true ++ false :: r) = some (n, r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (unary (List.replicate n true ++ false :: r)).map
      (fun p => (p.1 + 1, p.2)) = some (n + 1, r)
    rw [ih]
    rfl

private theorem triple_spec (t : ℕ × ℕ × ℕ) (r : List Bool) :
    triple (code t ++ r) = some (t, r) := by
  rcases t with ⟨a, b, c⟩
  simp [triple, code, List.append_assoc, unary_spec]

private theorem code_pos (t : ℕ × ℕ × ℕ) : 0 < (code t).length := by
  simp [code]

private theorem enc_cons (t : ℕ × ℕ × ℕ) (cs : List (ℕ × ℕ × ℕ)) :
    enc (t :: cs) = code t ++ enc cs := rfl

theorem clauses_spec (cs : List (ℕ × ℕ × ℕ)) (k : ℕ)
    (hk : (enc cs).length ≤ k) : clauses k (enc cs) = some cs := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons t cs ih =>
    rw [enc_cons] at hk ⊢
    have ht := code_pos t
    cases k with
    | zero =>
      simp only [List.length_append] at hk
      omega
    | succ k =>
      have hk' : (enc cs).length ≤ k := by
        simp only [List.length_append] at hk
        omega
      have he : (code t ++ enc cs).isEmpty = false := by
        cases h : code t with
        | nil => simp [h] at ht
        | cons a l => simp
      change (if (code t ++ enc cs).isEmpty then some [] else do
        let (u, r) ← triple (code t ++ enc cs)
        let us ← clauses k r
        some (u :: us)) = some (t :: cs)
      simp [he, triple_spec, ih k hk']

end ParserScratch

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact fun cs => ParserScratch.clauses_spec cs _ le_rfl
