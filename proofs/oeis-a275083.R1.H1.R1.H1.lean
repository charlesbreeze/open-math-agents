import OMAReductions.R_oeis_a275083_R1_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a275083

namespace A275083Exceptions

private structure Q where
  val : ℕ
  prime : val.Prime
  mod3 : val % 4 = 3

private instance : Inhabited Q := ⟨⟨3, by decide, by decide⟩⟩

private def q3 : Q := ⟨3, by norm_num, by decide⟩
private def q7 : Q := ⟨7, by norm_num, by decide⟩
private def q11 : Q := ⟨11, by norm_num, by decide⟩
private def q19 : Q := ⟨19, by norm_num, by decide⟩
private def q23 : Q := ⟨23, by norm_num, by decide⟩
private def q31 : Q := ⟨31, by norm_num, by decide⟩
private def q43 : Q := ⟨43, by norm_num, by decide⟩
private def q47 : Q := ⟨47, by norm_num, by decide⟩
private def q59 : Q := ⟨59, by norm_num, by decide⟩
private def q67 : Q := ⟨67, by norm_num, by decide⟩
private def q71 : Q := ⟨71, by norm_num, by decide⟩
private def q79 : Q := ⟨79, by norm_num, by decide⟩
private def q83 : Q := ⟨83, by norm_num, by decide⟩
private def q103 : Q := ⟨103, by norm_num, by decide⟩
private def q107 : Q := ⟨107, by norm_num, by decide⟩
private def q127 : Q := ⟨127, by norm_num, by decide⟩
private def q131 : Q := ⟨131, by norm_num, by decide⟩
private def q139 : Q := ⟨139, by norm_num, by decide⟩
private def q167 : Q := ⟨167, by norm_num, by decide⟩
private def q179 : Q := ⟨179, by norm_num, by decide⟩
private def q211 : Q := ⟨211, by norm_num, by decide⟩
private def q223 : Q := ⟨223, by norm_num, by decide⟩
private def q227 : Q := ⟨227, by norm_num, by decide⟩
private def q239 : Q := ⟨239, by norm_num, by decide⟩
private def q251 : Q := ⟨251, by norm_num, by decide⟩
private def q271 : Q := ⟨271, by norm_num, by decide⟩
private def q283 : Q := ⟨283, by norm_num, by decide⟩
private def q307 : Q := ⟨307, by norm_num, by decide⟩
private def q311 : Q := ⟨311, by norm_num, by decide⟩
private def q331 : Q := ⟨331, by norm_num, by decide⟩
private def q347 : Q := ⟨347, by norm_num, by decide⟩
private def q359 : Q := ⟨359, by norm_num, by decide⟩
private def q383 : Q := ⟨383, by norm_num, by decide⟩
private def q431 : Q := ⟨431, by norm_num, by decide⟩
private def q491 : Q := ⟨491, by norm_num, by decide⟩
private def q499 : Q := ⟨499, by norm_num, by decide⟩
private def q503 : Q := ⟨503, by norm_num, by decide⟩
private def q599 : Q := ⟨599, by norm_num, by decide⟩
private def q631 : Q := ⟨631, by norm_num, by decide⟩
private def q719 : Q := ⟨719, by norm_num, by decide⟩
private def q727 : Q := ⟨727, by norm_num, by decide⟩
private def q739 : Q := ⟨739, by norm_num, by decide⟩
private def q751 : Q := ⟨751, by norm_num, by decide⟩
private def q883 : Q := ⟨883, by norm_num, by decide⟩
private def q911 : Q := ⟨911, by norm_num, by decide⟩
private def q919 : Q := ⟨919, by norm_num, by decide⟩
private def q991 : Q := ⟨991, by norm_num, by decide⟩
private def q1051 : Q := ⟨1051, by norm_num, by decide⟩
private def q1123 : Q := ⟨1123, by norm_num, by decide⟩
private def q1259 : Q := ⟨1259, by norm_num, by decide⟩
private def q1303 : Q := ⟨1303, by norm_num, by decide⟩
private def q1319 : Q := ⟨1319, by norm_num, by decide⟩
private def q1451 : Q := ⟨1451, by norm_num, by decide⟩
private def q1627 : Q := ⟨1627, by norm_num, by decide⟩
private def q1951 : Q := ⟨1951, by norm_num, by decide⟩
private def q1987 : Q := ⟨1987, by norm_num, by decide⟩
private def q2011 : Q := ⟨2011, by norm_num, by decide⟩
private def q2083 : Q := ⟨2083, by norm_num, by decide⟩
private def q2087 : Q := ⟨2087, by norm_num, by decide⟩
private def q2207 : Q := ⟨2207, by norm_num, by decide⟩
private def q2239 : Q := ⟨2239, by norm_num, by decide⟩
private def q2999 : Q := ⟨2999, by norm_num, by decide⟩
private def q3299 : Q := ⟨3299, by norm_num, by decide⟩
private def q3691 : Q := ⟨3691, by norm_num, by decide⟩
private def q5147 : Q := ⟨5147, by norm_num, by decide⟩
private def q5743 : Q := ⟨5743, by norm_num, by decide⟩
private def q6911 : Q := ⟨6911, by norm_num, by decide⟩
private def q11699 : Q := ⟨11699, by norm_num, by decide⟩
private def q13883 : Q := ⟨13883, by norm_num, by decide⟩
private def q15731 : Q := ⟨15731, by norm_num, by decide⟩
private def q19543 : Q := ⟨19543, by norm_num, by decide⟩
private def q32359 : Q := ⟨32359, by norm_num, by decide⟩
private def q34267 : Q := ⟨34267, by norm_num, by decide⟩
private def q38723 : Q := ⟨38723, by norm_num, by decide⟩

private theorem no_rep_of_certificate (n : ℕ) (hn : n < 37^3) (qs : List Q)
    (h : ∀ x : Fin 37, x.val^3 ≤ n →
      let q := (qs.getD x.val default).val
      let m := n - x.val^3
      (q ∣ m ∧ ¬ q^2 ∣ m) ∨ (q^3 ∣ m ∧ ¬ q^4 ∣ m)) :
    ¬ Rep n := by
  rintro ⟨x, y, z, he⟩
  have hx : x < 37 := by
    by_contra! hx
    have hp := Nat.pow_le_pow_left hx 3
    omega
  have hle : x^3 ≤ n := by omega
  have hd := h ⟨x, hx⟩ hle
  let q := (qs.getD x default).val
  let m := n - x^3
  have hq : q.Prime := (qs.getD x default).prime
  have hmod : q % 4 = 3 := (qs.getD x default).mod3
  change (q ∣ m ∧ ¬ q^2 ∣ m) ∨ (q^3 ∣ m ∧ ¬ q^4 ∣ m) at hd
  have hm : m ≠ 0 := by
    intro hz
    rcases hd with hd | hd <;> simp [hz] at hd
  have hv : padicValNat q m % 2 = 1 := by
    rcases hd with ⟨hd, hn⟩ | ⟨hd, hn⟩
    · have h1 : 1 ≤ padicValNat q m :=
        (Nat.pow_dvd_iff_le_padicValNat hq.ne_one hm).mp (by simpa using hd : q^1 ∣ m)
      have h2 : ¬ 2 ≤ padicValNat q m :=
        fun hh => hn ((Nat.pow_dvd_iff_le_padicValNat hq.ne_one hm).mpr hh)
      omega
    · have h3 : 3 ≤ padicValNat q m :=
        (Nat.pow_dvd_iff_le_padicValNat hq.ne_one hm).mp hd
      have h4 : ¬ 4 ≤ padicValNat q m :=
        fun hh => hn ((Nat.pow_dvd_iff_le_padicValNat hq.ne_one hm).mpr hh)
      omega
  have hmem : q ∈ m.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hq, ?_, hm⟩
    rcases hd with hd | hd
    · exact hd.1
    · exact (dvd_pow_self q (by decide : 3 ≠ 0)).trans hd.1
  have hs : ∃ a b : ℕ, m = a^2 + b^2 := ⟨y, z, by dsimp [m]; omega⟩
  have hev := (Nat.eq_sq_add_sq_iff.mp hs) q hmem hmod
  have := Nat.even_iff.mp hev
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem exceptions (n : ℕ) (hn : n ∈ known) : ¬ Rep n := by
  simp only [known, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
  · exact no_rep_of_certificate 120 (by decide) [q3, q7, q7, q3, q7, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 312 (by decide) [q3, q311, q19, q3, q31, q11, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 813 (by decide) [q3, q7, q7, q3, q7, q43, q3, q47, q7, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 2136 (by decide) [q3, q7, q7, q3, q7, q2011, q3, q11, q7, q3, q71, q7, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 2680 (by decide) [q67, q3, q167, q7, q3, q7, q7, q3, q271, q1951, q3, q19, q7, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 3224 (by decide) [q31, q11, q3, q23, q79, q3, q47, q43, q3, q499, q139, q3, q11, q79, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 4404 (by decide) [q3, q7, q7, q3, q7, q11, q3, q31, q7, q3, q23, q7, q3, q2207, q83, q3, q7, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 5340 (by decide) [q3, q19, q31, q3, q1319, q7, q3, q19, q71, q3, q7, q19, q3, q7, q11, q3, q311, q7, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 6420 (by decide) [q3, q131, q7, q3, q7, q1259, q3, q59, q7, q3, q271, q7, q3, q103, q919, q3, q7, q11, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 10060 (by decide) [q503, q3, q7, q79, q3, q1987, q23, q3, q7, q7, q3, q7, q2083, q3, q31, q7, q3, q5147, q7, q3, q103, q47, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 11320 (by decide) [q283, q3, q7, q23, q3, q2239, q347, q3, q7, q7, q3, q7, q11, q3, q67, q7, q3, q43, q7, q3, q83, q71, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 11824 (by decide) [q739, q3, q7, q47, q3, q11699, q1451, q3, q7, q7, q3, q7, q631, q3, q227, q7, q3, q6911, q7, q3, q239, q11, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 14008 (by decide) [q103, q3, q7, q11, q3, q13883, q431, q3, q7, q271, q3, q7, q307, q3, q11, q7, q3, q107, q7, q3, q751, q47, q3, q7, q23, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 15856 (by decide) [q991, q3, q7, q11, q3, q15731, q23, q3, q7, q7, q3, q7, q883, q3, q11, q7, q3, q31, q7, q3, q491, q1319, q3, q7, q127, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 26544 (by decide) [q3, q11, q31, q3, q331, q911, q3, q7, q1627, q3, q31, q19, q3, q251, q7, q3, q23, q223, q3, q31, q19, q3, q1987, q11, q3, q179, q19, q3, q7, q431, q3, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 28804 (by decide) [q19, q3, q23, q7, q3, q7, q7, q3, q11, q1123, q3, q83, q7, q3, q1303, q59, q3, q7, q5743, q3, q7, q19543, q3, q127, q7, q3, q7, q7, q3, q883, q11, q3, q3, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 34392 (by decide) [q3, q7, q7, q3, q7, q34267, q3, q79, q7, q3, q2087, q7, q3, q47, q23, q3, q7, q719, q3, q11, q3299, q3, q7, q7, q3, q383, q1051, q3, q311, q7, q3, q43, q7, q3, q3, q3, q3] (by decide)
  · exact no_rep_of_certificate 47984 (by decide) [q2999, q3691, q3, q7, q599, q3, q7, q11, q3, q727, q7, q3, q59, q7, q3, q31, q211, q3, q11, q7, q3, q38723, q359, q3, q7, q32359, q3, q7, q1627, q3, q43, q7, q3, q7, q7, q3, q83] (by decide)

end A275083Exceptions

theorem OMA.solution : OMA.R_oeis_a275083_R1_H1_R1.H1 := by
  exact A275083Exceptions.exceptions
