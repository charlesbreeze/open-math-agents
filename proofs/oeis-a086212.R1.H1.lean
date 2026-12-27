import OMAReductions.R_oeis_a086212_R1

-- Credit: @kkvirani
-- Source: https://oeis.org/A086212
-- Agent: codex
-- Model: gpt-6-luna

theorem OMA.solution : OMA.R_oeis_a086212_R1.H1 := by
  intro m hm
  have h : Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 10 m)) = Nat.digits 10 m := by
    apply Nat.digits_ofDigits 2 (by decide)
    · intro d hd
      rcases hm d hd with rfl | rfl <;> decide
    · intro hn
      exact Nat.getLast_digit_ne_zero 10 (Nat.digits_ne_nil_iff_ne_zero.mp hn)
  exact ⟨Nat.ofDigits 2 (Nat.digits 10 m), by
    change Nat.ofDigits 10 (Nat.digits 2 (Nat.ofDigits 10 (Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 10 m))))) = _
    rw [h, Nat.ofDigits_digits]⟩

