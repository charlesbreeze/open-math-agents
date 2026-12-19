import OMAStatements.S_oeis_a359736
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a359736.R2.

/-!
# OEIS A359736: recurring distance words and the permutation question

Use the two strings of digits built from the sequence and from the distance
of each entry to the nearest square. At any finite stage the distance
string is a prefix of the input string. A spare first digit d can always
be emitted by selecting a fresh integer k²+d. If the two streams agree
exactly at a boundary, a sufficiently large power of 100 plus one works.
Iterating gives an infinite continuation. Consequently the lexicographically
least sequence exists, is injective, and has the advertised digit equality.

We prove that a(0)=0, a(1)=10, and a(n)≤(n+10)²+9 for every n. Moreover
every positive decimal word is the leading block of arbitrarily late
input terms. At each decimal length there is a positive distance d such
that every integer whose distance to the nearest square is d occurs.
This covers infinitely many entire infinite classes unconditionally.

For a fixed d, exhausting its whole class is equivalent to the word for d
starting at arbitrarily late distance-word boundaries while the word is
already visible in the input. If such boundaries occur, any unused member
of the class bounds the greedy choice there; injectivity precludes this
happening infinitely often. Conversely, the class has arbitrarily large
members, and the number of spare input digits tends to infinity. This gives
the zero and positive boundary recurrence obligations H1 and H2 below.

Source: OEIS A359736, by Eric Angelini and M. F. Hasler. Registered Lean
statement by Sudharsan Rajendiran. The earlier #129600 split by josephabickel
separates injectivity from surjectivity. This file gives direct proofs of
injectivity and of the additional coverage and growth theorems above.
-/

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- Every fixed distance occurs arbitrarily far out; k²+d has nearest square k² for d≤k. -/
theorem square_distance (k d : ℕ) (room : d≤k) : dsq (k^2+d)=d := by
  let S : Set ℕ := {t : ℕ | ∃ j : ℕ, (t : ℤ) = |((k^2+d : ℕ) : ℤ) - (j : ℤ)^2|}
  have attained : d ∈ S := by
    refine ⟨k,?_⟩
    push_cast
    simp
  have lower (t : ℕ) (ht : t∈S) : d≤t := by
    obtain ⟨j,hj⟩ := ht
    push_cast at hj
    by_cases h : j≤k
    · have sq := Nat.pow_le_pow_left h 2
      have bound : (j : ℤ)^2 ≤ (k : ℤ)^2 := by exact_mod_cast sq
      rw [abs_of_nonneg (by omega)] at hj
      omega
    · have h' : k+1≤j := by omega
      have sq := Nat.pow_le_pow_left h' 2
      have bound : ((k : ℤ)+1)^2 ≤ (j : ℤ)^2 := by exact_mod_cast sq
      have neg : (k : ℤ)^2+(d : ℤ)-(j : ℤ)^2 ≤ 0 := by
        have dk : (d : ℤ) ≤ k := by exact_mod_cast room
        nlinarith
      rw [abs_of_nonpos neg] at hj
      have dk : (d : ℤ) ≤ k := by exact_mod_cast room
      exact_mod_cast (show (d : ℤ) ≤ (t : ℤ) by nlinarith)
  change sInf S=d
  exact le_antisymm (Nat.sInf_le attained) (lower _ (Nat.sInf_mem ⟨d,attained⟩))

theorem arbitrarily_far (d N : ℕ) : ∃ m>N, dsq m=d := by
  let k := N+d+1
  refine ⟨k^2+d,?_,square_distance k d (by dsimp [k]; omega)⟩
  dsimp [k]
  nlinarith

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem terms_length (n : ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem terms_agree {i n : ℕ} (inside : i<n) : (terms n).getD i 0=a i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=n
    · subst i
      rfl
    · have small : i<n := by omega
      rw [terms,List.getD_append _ _ _ _ (by rwa [terms_length]),ih small]

theorem extend_one (l : List ℕ) (good : Extendable l) :
    ∃ m : ℕ, Extendable (l++[m]) := by
  obtain ⟨f,valid,agree⟩ := good
  refine ⟨f l.length,f,valid,?_⟩
  intro i inside
  by_cases small : i<l.length
  · rw [List.getD_append _ _ _ _ small]
    exact agree _ small
  · have eq : i=l.length := by
      simp only [List.length_append,List.length_singleton] at inside
      omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl

theorem canonical_viable (root : Extendable []) (n : ℕ) : Extendable (terms n) := by
  induction n with
  | zero => exact root
  | succ n ih =>
    exact Nat.sInf_mem (extend_one (terms n) ih)

theorem canonical_overlap (root : Extendable []) (n : ℕ) :
    ∃ f : ℕ → ℕ, Valid f ∧ ∀ i<n, f i=a i := by
  obtain ⟨f,hf,agr⟩ := canonical_viable root n
  exact ⟨f,hf,fun i hi => (agr _ (by rwa [terms_length])).trans (terms_agree hi)⟩

theorem canonical_valid (root : Extendable []) : Valid a := by
  constructor
  · intro i j hij
    obtain ⟨f,hf,agree⟩ := canonical_overlap root (max i j+1)
    apply hf.1
    rwa [agree i (by omega),agree j (by omega)]
  · intro N
    obtain ⟨f,hf,agree⟩ := canonical_overlap root N
    have cat_eq (g : ℕ→ℕ) :
        cat (fun i => g (f i)) N = cat (fun i => g (a i)) N := by
      have onList (l : List ℕ) (small : ∀ i∈l, i<N) :
          l.flatMap (fun i => dstr (g (f i))) = l.flatMap (fun i => dstr (g (a i))) := by
        induction l with
        | nil => rfl
        | cons i xs ih =>
          simp only [List.flatMap_cons]
          rw [agree i (small i (by simp)),ih (fun j hj => small j (List.mem_cons_of_mem i hj))]
      exact onList (List.range N) (fun _ hi => List.mem_range.mp hi)
    have left := cat_eq id
    change cat f N = cat a N at left
    have right := cat_eq dsq
    simpa only [left,right] using hf.2 N

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem small_word {d : ℕ} (h : d<10) : dstr d=[d] := by
  by_cases z : d=0
  · simp [z,dstr]
  · simp [dstr,z,Nat.digits_of_lt 10 d z h]

theorem digit_bound {n d : ℕ} (h : d∈dstr n) : d<10 := by
  by_cases z : n=0
  · simp [dstr,z] at h
    omega
  · simp only [dstr,if_neg z,List.mem_reverse] at h
    exact Nat.digits_lt_base (by decide) h

theorem marker (k : ℕ) : ∃ suffix : List ℕ, dstr ((10^(k+1))^2+1)=1::suffix := by
  have one : Nat.digits 10 1 = [1] := by decide
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (n:=1) (m:=1) (k:=2*k+1)
    (by decide) (by decide)
  rw [one] at h
  simp only [List.length_singleton,Nat.mul_one] at h
  have ex : 1+(2*k+1)=(k+1)*2 := by omega
  rw [ex,pow_mul,add_comm 1] at h
  rw [dstr,if_neg (by positivity),←h]
  simp

theorem element_le_sum {n : ℕ} {l : List ℕ} (hn : n∈l) : n≤l.sum := by
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    rcases List.mem_cons.mp hn with rfl|hm
    · simp
    · simp only [List.sum_cons]
      have h:=ih hm
      omega

/-- Every injective, digit-compatible finite path has another digit-compatible
step. If the two streams meet exactly, a large square plus one starts with
the digit one and has distance one. Otherwise pay the first outstanding
digit d by using a fresh number at distance d from a square. -/
theorem compatible_step (l : List ℕ) (nd : l.Nodup)
    (ok : l.flatMap (fun z => dstr (dsq z)) <+: l.flatMap dstr) :
    ∃ m : ℕ, (l++[m]).Nodup ∧
      (l++[m]).flatMap (fun z => dstr (dsq z)) <+: (l++[m]).flatMap dstr := by
  obtain ⟨rest,eq⟩ := ok
  have append (m : ℕ) (fresh : l.sum < m)
      (align : dstr (dsq m) <+: rest++dstr m) : (l++[m]).Nodup ∧
      (l++[m]).flatMap (fun z => dstr (dsq z)) <+: (l++[m]).flatMap dstr := by
    have nonmem : m∉l := fun hm => (Nat.not_le_of_gt fresh) (element_le_sum hm)
    constructor
    · rw [List.nodup_append_comm]
      simpa using And.intro nonmem nd
    · obtain ⟨tail,ht⟩ := align
      refine ⟨tail,?_⟩
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [←eq,List.append_assoc,ht,List.append_assoc]
  cases rest with
  | nil =>
    let k := l.sum
    let q := 10^(k+1)
    have qp : 0<q := by dsimp [q]; positivity
    have big : l.sum<q := by
      change k<10^(k+1)
      have := Nat.lt_pow_self (n:=k+1) (by decide : 1<(10:ℕ))
      omega
    obtain ⟨suffix,h⟩ := marker k
    refine ⟨q^2+1,append _ (by nlinarith) ?_⟩
    change dstr (dsq (q^2+1)) <+: dstr (q^2+1)
    rw [square_distance q 1 qp,small_word (by decide),h]
    exact ⟨suffix,rfl⟩
  | cons d ds =>
    have mem : d∈l.flatMap dstr := by rw [←eq]; simp
    obtain ⟨x,_,dx⟩ := List.mem_flatMap.mp mem
    obtain ⟨m,large,dist⟩ := arbitrarily_far d l.sum
    refine ⟨m,append m large ?_⟩
    rw [dist,small_word (digit_bound dx)]
    exact ⟨ds++dstr m,rfl⟩

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem flatten_prefix {l m : List ℕ} (hpref : l <+: m) (g : ℕ→List ℕ) :
    l.flatMap g <+: m.flatMap g := by
  obtain ⟨t,rfl⟩ := hpref
  exact ⟨t.flatMap g,by simp⟩

/-- A finite list of distinct numbers has an infinite continuation whenever
the distance digits form a prefix of its own digits. -/
theorem infinite_extension (l : List ℕ) (nd : l.Nodup)
    (ok : l.flatMap (fun z => dstr (dsq z)) <+: l.flatMap dstr) : Extendable l := by
  classical
  let P (s : List ℕ) := s.Nodup ∧ (s.flatMap (fun z => dstr (dsq z)) <+: s.flatMap dstr)
  have step (s : Subtype P) : ∃ m : ℕ, P (s.val++[m]) := compatible_step s.val s.property.1 s.property.2
  let next (s : Subtype P) : Subtype P := ⟨s.val++[(step s).choose],(step s).choose_spec⟩
  let A (i : ℕ) : Subtype P := next^[i] ⟨l,nd,ok⟩
  have edge (i : ℕ) : (A (i+1)).val=(A i).val++[(step (A i)).choose] := by
    unfold A
    rw [Function.iterate_succ_apply']
  have len (i : ℕ) : (A i).val.length=l.length+i := by
    induction i with
    | zero => simp [A]
    | succ i ih => rw [edge,List.length_append,ih]; simp [Nat.add_assoc]
  have chain {i j : ℕ} (h : i≤j) : (A i).val <+: (A j).val := by
    induction j,h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j hj ih =>
      rw [edge]
      exact ih.trans ((A j).val.prefix_append _)
  let f (i : ℕ) := (A (i+1)).val.getD i 0
  have agree {i N : ℕ} (h : i<N) : f i=(A N).val.getD i 0 := by
    obtain ⟨t,eq⟩ := chain h
    rw [←eq,List.getD_append _ _ _ _ (by rw [len]; omega)]
  have first (N : ℕ) : (List.range N).map f=(A N).val.take N := by
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      have small : i<N := by simpa using hi
      have valid : i<(A N).val.length := by rw [len]; omega
      simp only [List.getElem_map,List.getElem_range,List.getElem_take]
      exact (agree small).trans (List.getD_eq_getElem _ _ valid)
  have prefixN (N : ℕ) : (List.range N).map f <+: (A N).val := by
    rw [first]; exact List.take_prefix _ _
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i j eq
    let N:=max i j+1
    have si : i<N := by dsimp [N]; omega
    have sj : j<N := by dsimp [N]; omega
    have vi : i<(A N).val.length := by rw [len]; omega
    have vj : j<(A N).val.length := by rw [len]; omega
    rw [agree si,agree sj,List.getD_eq_getElem _ _ vi,List.getD_eq_getElem _ _ vj] at eq
    exact (List.Nodup.getElem_inj_iff (A N).property.1).mp eq
  · intro N
    have left := flatten_prefix (prefixN N) dstr
    have right := (flatten_prefix (prefixN N) (fun z => dstr (dsq z))).trans (A N).property.2
    have comp := List.prefix_or_prefix_of_prefix left right
    simpa only [cat,List.flatMap_map,Function.comp_def] using comp
  · intro i hi
    obtain ⟨t,eq⟩ := chain (Nat.zero_le (i+1))
    change l++t=(A (i+1)).val at eq
    change (A (i+1)).val.getD i 0=l.getD i 0
    rw [←eq,List.getD_append _ _ _ _ hi]

theorem root_viable : Extendable [] := infinite_extension [] (by simp) (by simp)

theorem digit_stream_valid : Valid a := canonical_valid root_viable

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem distance_le (n : ℕ) : dsq n ≤ n := by
  apply Nat.sInf_le
  exact ⟨0,by simp⟩

theorem word_length (n : ℕ) : (dstr n).length=Nat.log 10 n+1 := by
  by_cases h : n=0
  · simp [h,dstr]
  · simp [dstr,h,Nat.length_digits 10 n (by decide) h]

theorem length_mono {x y : ℕ} (h : x ≤ y) : (dstr x).length ≤ (dstr y).length := by
  rw [word_length,word_length]
  exact Nat.add_le_add_right (Nat.log_mono_right h) _

theorem wide_gap (n : ℕ) (large : 400 ≤ n) : (dstr (dsq n)).length < (dstr n).length := by
  let s:=Nat.sqrt n
  have lo : s^2 ≤ n := Nat.sqrt_le' n
  have sqbig : 20 ≤ s := (Nat.le_sqrt).mpr (by omega)
  have hi := Nat.sqrt_le_add n
  have candidate : dsq n ≤ n-s^2 := by
    apply Nat.sInf_le
    refine ⟨s,?_⟩
    have hiZ : (s : ℤ)^2 ≤ (n : ℤ) := by exact_mod_cast lo
    rw [Nat.cast_sub lo,Nat.cast_pow,abs_of_nonneg (by omega)]
  have bound : n ≤ s^2+s+s := by simpa only [s,pow_two] using hi
  have small : dsq n ≤ 2*s := by omega
  have scl := Nat.mul_le_mul_left 10 small
  have scale : 10*dsq n ≤ n := by nlinarith [Nat.mul_le_mul_right s sqbig]
  by_cases z : dsq n=0
  · rw [z]
    have a := length_mono (show 10 ≤ n by omega)
    exact lt_of_lt_of_le (by decide : (dstr 0).length < (dstr 10).length) a
  · have len := length_mono scale
    rw [word_length,word_length, Nat.mul_comm 10, Nat.log_mul_base (by decide : 1<(10:ℕ)) z] at len
    rw [word_length,word_length]
    omega

theorem escapes {f : ℕ→ℕ} (inj : Function.Injective f) (K : ℕ) :
    ∃ N, ∀ n≥N, K ≤ f n := by
  induction K with
  | zero => exact ⟨0,by simp⟩
  | succ K ih =>
    obtain ⟨N,bound⟩ := ih
    by_cases hit : ∃ i, f i=K
    · obtain ⟨i,eq⟩ := hit
      refine ⟨max N (i+1),?_⟩
      intro n hn
      have h:=bound n (by omega)
      by_contra! bad
      have same := inj (show f n=f i by omega)
      omega
    · refine ⟨N,?_⟩
      intro n hn
      have := bound n hn
      by_contra! bad
      exact hit ⟨n,by omega⟩

theorem cat_succ (f : ℕ→ℕ) (n : ℕ) : cat f (n+1)=cat f n++dstr (f n) := by
  simp [cat,List.range_succ]

theorem global_length (f : ℕ→ℕ) (n : ℕ) :
    (cat (fun i => dsq (f i)) n).length ≤ (cat f n).length := by
  induction n with
  | zero => simp [cat]
  | succ n ih =>
    simp only [cat_succ,List.length_append]
    have := length_mono (distance_le (f n))
    omega

/-- On any injective stream the spare input digits grow without bound. -/
theorem growing_lag {f : ℕ→ℕ} (inj : Function.Injective f) (k : ℕ) :
    ∃ N, ∀ n≥N, (cat (fun i => dsq (f i)) n).length+k ≤ (cat f n).length := by
  obtain ⟨B,ready⟩ := escapes inj 400
  have margins (t : ℕ) : (cat (fun i => dsq (f i)) (B+t)).length+t ≤ (cat f (B+t)).length := by
    induction t with
    | zero => simpa using global_length f B
    | succ t ih =>
      rw [show B+(t+1)=(B+t)+1 by omega,cat_succ,cat_succ,List.length_append,List.length_append]
      have := wide_gap (f (B+t)) (ready _ (by omega))
      omega
  refine ⟨B+k,?_⟩
  intro n hn
  have h := margins (n-B)
  rw [show B+(n-B)=n by omega] at h
  omega

theorem terms_map (n : ℕ) : (List.range n).map a=terms n := by
  apply List.ext_getElem
  · simp [terms_length]
  · intro i hi hj
    have small : i < n := by simpa using hi
    simp only [List.getElem_map,List.getElem_range]
    rw [←terms_agree small,List.getD_eq_getElem _ _ hj]

theorem term_word (g : ℕ→ℕ) (n : ℕ) :
    (terms n).flatMap (fun m => dstr (g m)) = cat (fun i => g (a i)) n := by
  rw [←terms_map]
  simp [cat,List.flatMap_map]

theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  rw [←terms_map]
  exact List.Nodup.map digit_stream_valid.1 List.nodup_range

theorem terms_mem {x n : ℕ} : x∈terms n ↔ ∃ j < n, a j=x := by
  simp [←terms_map,List.mem_map]

theorem local_minimal {n m : ℕ} (eligible : Extendable (terms n++[m])) : a n ≤ m := by
  unfold a
  rw [terms,List.getD_append_right _ _ _ _ (by rw [terms_length]),terms_length,Nat.sub_self]
  exact Nat.sInf_le eligible

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- The output stream is always the shorter of the two comparable prefixes. -/
theorem emitted (n : ℕ) : cat (fun i => dsq (a i)) n <+: cat a n := by
  rcases digit_stream_valid.2 n with rev|direct
  · exact List.prefix_of_prefix_length_le List.prefix_rfl rev (global_length a n)
  · exact direct

/-- A distance word already visible at the next unread digit makes each unused
number with that distance an eligible next term. -/
theorem opportunity {m n : ℕ} (fresh : m∉terms n)
    (look : cat (fun i => dsq (a i)) n++dstr (dsq m) <+: cat a n) : a n ≤ m := by
  apply local_minimal
  apply infinite_extension
  · rw [List.nodup_append_comm]
    simpa using And.intro fresh (terms_nodup n)
  · simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [term_word dsq,←show (terms n).flatMap (fun z => dstr (id z))=(terms n).flatMap dstr by rfl,term_word id]
    exact look.trans ((cat a n).prefix_append _)

/-- A distance word recurs at arbitrarily late digit boundaries exactly when
every number at that distance from a square occurs in the canonical stream. -/
theorem recurring_iff_covered (d : ℕ) :
    (∀ N : ℕ, ∃ n≥N, cat (fun i => dsq (a i)) n++dstr d <+: cat a n) ↔
    (∀ m : ℕ, dsq m=d → ∃ j : ℕ, a j=m) := by
  constructor
  · intro recurrent m dist
    by_contra absent
    obtain ⟨B,late⟩ := escapes digit_stream_valid.1 (m+1)
    obtain ⟨n,nb,look⟩ := recurrent B
    have fresh : m∉terms n := by
      intro h
      obtain ⟨j,_,jm⟩ := terms_mem.mp h
      exact absent ⟨j,jm⟩
    rw [←dist] at look
    have bound := opportunity fresh look
    have := late n nb
    omega
  · intro full N
    obtain ⟨B,lag⟩ := growing_lag digit_stream_valid.1 (dstr d).length
    let start:=max N B
    obtain ⟨m,large,dist⟩ := arbitrarily_far d (terms start).sum
    obtain ⟨j,hit⟩ := full m dist
    have late : start≤j := by
      by_contra! early
      have mem := terms_mem.mpr (show ∃ i<start, a i=m from ⟨j,early,hit⟩)
      have le:=element_le_sum mem
      omega
    have jb : B≤j := (Nat.le_max_right _ _).trans late
    have jn : N≤j := (Nat.le_max_left _ _).trans late
    refine ⟨j,jn,?_⟩
    have h := emitted (j+1)
    rw [cat_succ,cat_succ,hit,dist] at h
    exact (List.isPrefix_append_of_length (by simpa using lag j jb)).mp h

/-- If any one distance occurs arbitrarily late as an actual output, the
greedy sequence exhausts the entire infinite set of numbers with that distance. -/
theorem distance_fiber (d : ℕ) :
    (∀ N : ℕ, ∃ j≥N, dsq (a j)=d) ↔ (∀ m : ℕ, dsq m=d → ∃ j, a j=m) := by
  constructor
  · intro hits
    apply (recurring_iff_covered d).mp
    intro N
    obtain ⟨B,lag⟩ := growing_lag digit_stream_valid.1 (dstr d).length
    obtain ⟨j,late,eq⟩ := hits (max N B)
    refine ⟨j,(Nat.le_max_left _ _).trans late,?_⟩
    have h := emitted (j+1)
    rw [cat_succ,cat_succ,eq] at h
    apply (List.isPrefix_append_of_length _).mp h
    simpa using lag j ((Nat.le_max_right _ _).trans late)
  · intro all N
    obtain ⟨m,large,dist⟩ := arbitrarily_far d (terms N).sum
    obtain ⟨j,hit⟩ := all m dist
    refine ⟨j,?_,by rwa [hit]⟩
    by_contra! early
    have := element_le_sum (terms_mem.mpr (show ∃ i<N, a i=m from ⟨j,early,hit⟩))
    omega

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem word_nonempty (m : ℕ) : dstr m≠[] := by
  have := word_length m
  intro eq
  rw [eq] at this
  simp at this

/-- When at least one input digit is outstanding, the next unread digit is
available to every unused integer at that one-digit distance. -/
theorem seen_digit (n : ℕ) (lag : (cat (fun i => dsq (a i)) n).length+1 ≤ (cat a n).length) :
    ∃ d : ℕ, d < 10 ∧ cat (fun i => dsq (a i)) n++[d] <+: cat a n := by
  obtain ⟨d,t,head⟩ : ∃ d t, dstr (dsq (a n))=d::t := by
    cases h : dstr (dsq (a n)) with
    | nil => exact (word_nonempty _ h).elim
    | cons d t => exact ⟨d,t,rfl⟩
  have inside : d∈dstr (dsq (a n)) := by simp [head]
  refine ⟨d,digit_bound inside,?_⟩
  have h := emitted (n+1)
  rw [cat_succ,cat_succ,head] at h
  have trunc : cat (fun i => dsq (a i)) n++[d] <+: cat (fun i => dsq (a i)) n++(d::t) :=
    ⟨t,by simp⟩
  exact (List.isPrefix_append_of_length (by simpa using lag)).mp (trunc.trans h)

/-- Some entire nearest-square-distance class among 0,...,9 is exhausted. -/
theorem covered_digit : ∃ d : ℕ, d < 10 ∧ ∀ m, dsq m=d → ∃ j, a j=m := by
  classical
  by_contra! excluded
  have excluded' (d : Fin 10) : ∃ m : ℕ, dsq m=d.val ∧ ∀ j : ℕ, a j≠m :=
    excluded d d.isLt
  choose absent dist never using excluded'
  let bound := ∑ d : Fin 10, absent d
  obtain ⟨B,large⟩ := escapes digit_stream_valid.1 (bound+1)
  obtain ⟨T,lag⟩ := growing_lag digit_stream_valid.1 1
  let n:=max B T
  obtain ⟨d,dl,look⟩ := seen_digit n (lag _ (Nat.le_max_right _ _))
  let e : Fin 10 := ⟨d,dl⟩
  have lower := large n (Nat.le_max_left _ _)
  have upper : a n ≤ absent e := by
    apply opportunity
    · intro mem
      obtain ⟨i,_,eq⟩ := terms_mem.mp mem
      exact never e i eq
    · rw [dist e,small_word e.isLt]
      exact look
  have le : absent e ≤ bound := Finset.single_le_sum (fun i _ => Nat.zero_le (absent i)) (Finset.mem_univ e)
  omega

theorem spare_square (l : List ℕ) (d : ℕ) :
    ∃ i : ℕ, i ≤ l.length ∧ (i+10)^2+d∉l := by
  classical
  by_contra! contrary
  let g (i : ℕ) := (i+10)^2+d
  have injective : Function.Injective g := by
    intro i j eq
    change (i+10)^2+d=(j+10)^2+d at eq
    rcases lt_trichotomy i j with lt|same|gt
    · nlinarith [Nat.mul_self_lt_mul_self (show i+10 < j+10 by omega)]
    · exact same
    · nlinarith [Nat.mul_self_lt_mul_self (show j+10 < i+10 by omega)]
  have sub : (Finset.range (l.length+1)).image g ⊆ l.toFinset := by
    intro y mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    exact List.mem_toFinset.mpr (contrary i (by have := Finset.mem_range.mp hi; omega))
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective,Finset.card_range] at card
  have := List.toFinset_card_le l
  omega

/-- After the first spare digit appears, the greedy choices have quadratic growth. -/
theorem growth_at {n : ℕ} (lag : (cat (fun i => dsq (a i)) n).length+1 ≤ (cat a n).length) :
    a n ≤ (n+10)^2+9 := by
  obtain ⟨d,dl,look⟩ := seen_digit n lag
  obtain ⟨i,il,fresh⟩ := spare_square (terms n) d
  rw [terms_length] at il
  have upper : a n ≤ (i+10)^2+d := by
    apply opportunity fresh
    rw [square_distance _ _ (by omega),small_word dl]
    exact look
  have sq := Nat.pow_le_pow_left (show i+10 ≤ n+10 by omega) 2
  omega

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem zero_distance : dsq 0=0 := Nat.eq_zero_of_le_zero (distance_le 0)

theorem ten_distance : dsq 10=1 := square_distance 3 1 (by decide)

theorem first_zero : a 0=0 := by
  apply Nat.eq_zero_of_le_zero
  apply local_minimal
  apply infinite_extension
  · change [0].Nodup
    simp
  · simp [terms,zero_distance]

theorem distance_lt {m : ℕ} (pos : 0 < m) : dsq m < m := by
  have u : dsq m ≤ m-1 := by
    apply Nat.sInf_le
    refine ⟨1,?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    simp [abs_of_nonneg (show 0 ≤ (m : ℤ)-1 by omega)]
  omega

theorem second_ten : a 1=10 := by
  have terms1 : terms 1=[0] := by rw [←terms_map]; simp [first_zero,List.range_succ]
  have upper : a 1 ≤ 10 := by
    apply local_minimal
    rw [terms1]
    apply infinite_extension
    · decide
    · simp only [List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,zero_distance,ten_distance]
      change [0,1] <+: [0,1,0]
      exact ⟨[0],rfl⟩
  have positive : 0 < a 1 := by
    by_contra! hz
    have same : a 1=a 0 := by rw [first_zero]; omega
    have := digit_stream_valid.1 same
    omega
  by_contra diff
  have small : a 1 < 10 := by omega
  have ds := distance_lt positive
  have h := emitted (1+1)
  rw [cat_succ,cat_succ,show (1:ℕ)=0+1 by decide,cat_succ,cat_succ] at h
  simp only [cat,List.range_zero,List.flatMap_nil,List.nil_append,first_zero,zero_distance,
    small_word (by decide : (0:ℕ) < 10),small_word small,small_word (ds.trans small)] at h
  obtain ⟨t,ht⟩ := h
  simp at ht
  omega

theorem spare_after_two (n : ℕ) (hn : 2 ≤ n) :
    (cat (fun i => dsq (a i)) n).length+1 ≤ (cat a n).length := by
  induction n,hn using Nat.le_induction with
  | base =>
    change (cat (fun i => dsq (a i)) ((0+1)+1)).length+1 ≤ (cat a ((0+1)+1)).length
    simp only [cat_succ,first_zero,second_ten,zero_distance,ten_distance]
    decide
  | succ n hn ih =>
    simp only [cat_succ,List.length_append]
    have := length_mono (distance_le (a n))
    omega

theorem quadratic_growth (n : ℕ) : a n ≤ (n+10)^2+9 := by
  by_cases hn : 2 ≤ n
  · exact growth_at (spare_after_two n hn)
  · interval_cases n <;> simp [first_zero,second_ten]

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem positive_head {m h : ℕ} {t : List ℕ} (pos : 0 < m) (head : dstr m=h::t) : 0 < h := by
  have nz : m≠0 := by omega
  have rev := congrArg List.reverse head
  simp [dstr,nz] at rev
  have nonzero := Nat.getLast_digit_ne_zero 10 nz
  have dig : (Nat.digits 10 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr nz)=h := by
    simp [rev]
  omega

theorem positive_word_sum {m : ℕ} (pos : 0 < m) : 0 < (dstr m).sum := by
  cases eq : dstr m with
  | nil => exact (word_nonempty _ eq).elim
  | cons h t =>
    have := positive_head pos eq
    simp only [List.sum_cons]
    omega

theorem word_count (f : ℕ→ℕ) (n : ℕ) : n ≤ (cat f n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cat_succ,List.length_append,word_length]
    omega

theorem cat_prefix (f : ℕ→ℕ) {n m : ℕ} (h : n ≤ m) : cat f n <+: cat f m := by
  induction m,h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih => rw [cat_succ]; exact ih.trans ((cat f m).prefix_append _)

/-- Each value-side prefix can be read in a sufficiently long distance-side prefix. -/
theorem read_input (n : ℕ) : cat a n <+: cat (fun i => dsq (a i)) ((cat a n).length+n) := by
  let m := (cat a n).length+n
  have h : n ≤ m := by dsimp [m]; omega
  have len := word_count (fun i => dsq (a i)) m
  exact List.prefix_of_prefix_length_le (cat_prefix a h) (emitted m) (by dsimp [m] at *; omega)

/-- Positive distance words occur arbitrarily late. Otherwise the digit sum of
the output stream would become constant while the input sum grows indefinitely. -/
theorem positive_emissions (N : ℕ) : ∃ n≥N, 0 < dsq (a n) := by
  by_contra! stopped
  have flat (t : ℕ) : (cat (fun i => dsq (a i)) (N+t)).sum=(cat (fun i => dsq (a i)) N).sum := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show N+(t+1)=(N+t)+1 by omega,cat_succ,List.sum_append,ih]
      have z : dsq (a (N+t))=0 := by have := stopped (N+t) (by omega); omega
      rw [z,small_word (by decide : (0:ℕ) < 10)]
      simp
  have bound (n : ℕ) : n ≤ (cat a (n+1)).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [cat_succ,List.sum_append]
      have pos : 0 < a (n+1) := by
        by_contra! z
        have eq : a (n+1)=a 0 := by rw [first_zero]; omega
        have := digit_stream_valid.1 eq
        omega
      have := positive_word_sum pos
      omega
  let n := N+(cat (fun i => dsq (a i)) N).sum+1
  obtain ⟨t,eq⟩ := read_input (n+1)
  have sums := congrArg List.sum eq
  rw [List.sum_append] at sums
  let m := (cat a (n+1)).length+(n+1)
  have mn : N ≤ m := by dsimp [m,n]; omega
  have once := flat (m-N)
  rw [show N+(m-N)=m by omega] at once
  change (cat a (n+1)).sum+t.sum=(cat (fun i => dsq (a i)) m).sum at sums
  have := bound n
  have big : (cat (fun i => dsq (a i)) N).sum < n := by dsimp [n]; omega
  omega

/-- A finite decimal word with nonzero leading digit spells a natural number. -/
theorem read_word {h : ℕ} {t : List ℕ} (pos : 0 < h) (digits : ∀ d∈h::t,d < 10) :
    ∃ m, dstr m=h::t := by
  let L := (h::t).reverse
  have ne : L≠[] := by simp [L]
  have last (nz : L≠[]) : L.getLast nz≠0 := by simpa [L] using (Nat.ne_of_gt pos)
  have decode := Nat.digits_ofDigits 10 (by decide) L (fun d hd => digits d (by simpa only [L,List.mem_reverse] using hd)) last
  have nz : Nat.ofDigits 10 L≠0 := by
    intro z
    rw [z,Nat.digits_zero] at decode
    exact ne decode.symm
  refine ⟨Nat.ofDigits 10 L,?_⟩
  rw [dstr,if_neg nz,decode]
  exact List.reverse_reverse _

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- At arbitrarily late boundaries the next k+1 visible digits form a positive
decimal number of that length. -/
theorem visible_words (k N : ℕ) : ∃ n≥N, ∃ d : ℕ, 0 < d ∧ (dstr d).length=k+1 ∧
    cat (fun i => dsq (a i)) n++dstr d <+: cat a n := by
  obtain ⟨B,lag⟩ := growing_lag digit_stream_valid.1 (k+1)
  obtain ⟨n,nb,pos⟩ := positive_emissions (max B N)
  have free := lag n ((Nat.le_max_left _ _).trans nb)
  obtain ⟨h,t,hd⟩ : ∃ h t, dstr (dsq (a n))=h::t := by
    cases eq : dstr (dsq (a n)) with
    | nil => exact (word_nonempty _ eq).elim
    | cons h t => exact ⟨h,t,rfl⟩
  have hp := positive_head pos hd
  have step := emitted (n+1)
  rw [cat_succ,cat_succ,hd] at step
  have first : cat (fun i => dsq (a i)) n++[h] <+: cat (fun i => dsq (a i)) n++(h::t) :=
    ⟨t,by simp⟩
  have inside : cat (fun i => dsq (a i)) n++[h] <+: cat a n :=
    (List.isPrefix_append_of_length (by simp; omega)).mp (first.trans step)
  obtain ⟨u,shape⟩ := inside
  have total := congrArg List.length shape
  simp only [List.length_append,List.length_singleton] at total
  have long : k ≤ u.length := by omega
  have segment : cat (fun i => dsq (a i)) n++(h::u.take k) <+: cat a n := by
    refine ⟨u.drop k,?_⟩
    rw [←shape,List.append_assoc,List.append_assoc]
    simp
  have digits (z : ℕ) (hz : z∈h::u.take k) : z < 10 := by
    obtain ⟨rest,eq⟩ := segment
    have mem : z∈cat a n := by
      rw [←eq]
      exact List.mem_append_left rest (List.mem_append_right _ hz)
    obtain ⟨i,_,inWord⟩ := List.mem_flatMap.mp mem
    exact digit_bound inWord
  obtain ⟨d,dd⟩ := read_word hp digits
  have dp : 0 < d := by
    by_contra! nonpos
    obtain dz : d=0 := by omega
    rw [dz,small_word (by decide : (0:ℕ) < 10)] at dd
    have heq:=List.cons.inj dd
    omega
  refine ⟨n,(Nat.le_max_right _ _).trans nb,d,dp,?_,?_⟩
  · rw [dd,List.length_cons,List.length_take,min_eq_left long]
  · rwa [dd]

/-- Some positive distance of each prescribed decimal length is completely
exhausted by the canonical sequence. Thus infinitely many entire infinite
distance classes occur, even without assuming the permutation conjecture. -/
theorem full_fiber_every_length (k : ℕ) : ∃ d : ℕ, 0 < d ∧ (dstr d).length=k+1 ∧
    ∀ m : ℕ, dsq m=d → ∃ j, a j=m := by
  classical
  by_contra! excluded
  let C := {d : Fin (10^(k+1)) // 0 < d.val ∧ (dstr d.val).length=k+1}
  have absent (c : C) : ∃ m : ℕ, dsq m=c.val.val ∧ ∀ j, a j≠m :=
    excluded _ c.property.1 c.property.2
  choose skip dist never using absent
  let S := ∑ c : C, skip c
  obtain ⟨B,large⟩ := escapes digit_stream_valid.1 (S+1)
  obtain ⟨n,nb,d,dp,len,look⟩ := visible_words k B
  have cap := Nat.lt_pow_succ_log_self (by decide : 1 < (10:ℕ)) d
  rw [word_length] at len
  let c : C := ⟨⟨d,by simpa only [Nat.succ_eq_add_one,len] using cap⟩,dp,by rwa [word_length]⟩
  have u : a n ≤ skip c := by
    apply opportunity
    · intro mem
      obtain ⟨j,_,eq⟩ := terms_mem.mp mem
      exact never c j eq
    · rw [dist c]
      exact look
  have bound : skip c ≤ S := Finset.single_le_sum (fun i _ => Nat.zero_le (skip i)) (Finset.mem_univ c)
  have := large n nb
  omega

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- Every distance class has arbitrarily large representatives in each
positive leading decimal block. The gap between successive large squares
is smaller than the width of a sufficiently long decimal field. -/
theorem square_prefix (w d N : ℕ) (wp : 0 < w) :
    ∃ m k : ℕ, N < m ∧ dsq m=d ∧ m/10^k=w := by
  let e := N+2*w+d+3
  let q := 10^e
  let s := Nat.sqrt (w*q^2)
  have large : e < q := Nat.lt_pow_self (by decide)
  have qp : 0 < q := by omega
  have lo : s^2 ≤ w*q^2 := Nat.sqrt_le' _
  have hi : w*q^2 < (s+1)^2 := Nat.lt_succ_sqrt' _
  have qs : q ≤ s := (Nat.le_sqrt).mpr (by nlinarith [Nat.le_mul_of_pos_left (q^2) wp])
  have sqbound : s ≤ w*q := by
    by_contra! bad
    have gt := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    nlinarith [Nat.mul_le_mul_right (q^2) (Nat.le_mul_self w)]
  have de : 2*w+d+3 ≤ e := by dsimp [e]; omega
  have dsmall : d ≤ s+1 := by omega
  have medium : (2*w+d+3)*q ≤ q^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right q (show 2*w+d+3 ≤ q by omega)
  have dq : d ≤ d*q := Nat.le_mul_of_pos_right _ qp
  have cap : (s+1)^2+d < (w+1)*q^2 := by nlinarith
  have factor : 10^(e*2)=q^2 := pow_mul _ _ _
  refine ⟨(s+1)^2+d,e*2,?_,square_distance _ _ dsmall,?_⟩
  · have ne : N ≤ e := by dsimp [e]; omega
    nlinarith
  · rw [factor]
    exact Nat.div_eq_of_lt_le (by omega) cap

theorem quotient_prefix {m w k : ℕ} (wp : 0 < w) (quot : m/10^k=w) : dstr w <+: dstr m := by
  let r := m%10^k
  let L := (Nat.digits 10 r).length
  have rp : r < 10^k := Nat.mod_lt _ (by positivity)
  have len : L ≤ k := (Nat.digits_length_le_iff (by decide) r).mpr rp
  have join := Nat.digits_append_zeroes_append_digits (b:=10) (n:=r) (m:=w) (k:=k-L) (by decide) wp
  change Nat.digits 10 r++List.replicate (k-L) 0++Nat.digits 10 w=Nat.digits 10 (r+10^(L+(k-L))*w) at join
  rw [show L+(k-L)=k by omega,←quot,show r+10^k*(m/10^k)=m from Nat.mod_add_div _ _] at join
  have mp : m≠0 := by intro z; subst m; simp at quot; omega
  simp only [dstr,if_neg (Nat.ne_of_gt wp),if_neg mp]
  rw [←join,List.reverse_append,quot]
  exact List.prefix_append _ _

/-- Every positive decimal word occurs at the beginning of arbitrarily late
input terms. This establishes unrestricted occurrence in their common digit
stream, while the conjecture asks for occurrence at distance-word boundaries. -/
theorem all_input_prefixes (w N : ℕ) (wp : 0 < w) :
    ∃ n≥N, dstr w <+: dstr (a n) := by
  obtain ⟨d,_,full⟩ := covered_digit
  obtain ⟨m,k,large,dist,quot⟩ := square_prefix w d (terms N).sum wp
  obtain ⟨n,hit⟩ := full m dist
  refine ⟨n,?_,by rw [hit]; exact quotient_prefix wp quot⟩
  by_contra! small
  have inside : m∈terms N := terms_mem.mpr ⟨n,small,hit⟩
  have := element_le_sum inside
  omega

end SquareDigitStream

namespace OMA.R_oeis_a359736_R2
open OMA.S_oeis_a359736 SquareDigitStream

/-- A zero is the next unread digit at arbitrarily late boundaries. -/
def H1 : Prop := ∀ N : ℕ, ∃ n≥N,
  cat (fun i => dsq (a i)) n ++ [0] <+: cat a n

/-- Each positive decimal word starts at arbitrarily late distance-word boundaries,
with its entire length already present among the input digits. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → ∀ N : ℕ, ∃ n≥N,
  cat (fun i => dsq (a i)) n ++ dstr d <+: cat a n

theorem necessary (full : type_of% @OMA.S_oeis_a359736.main) : H1 ∧ H2 := by
  have all (d : ℕ) := (recurring_iff_covered d).mpr (fun m _ => full.2 m)
  exact ⟨by simpa only [H1,small_word (by decide : (0:ℕ)<10)] using all 0,fun d _ => all d⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359736.main := by
  intro zero positive
  refine ⟨digit_stream_valid.1,?_⟩
  intro m
  apply (recurring_iff_covered (dsq m)).mp _ m rfl
  by_cases eq : dsq m=0
  · rw [eq,small_word (by decide : (0:ℕ)<10)]
    exact zero
  · exact positive (dsq m) (Nat.pos_of_ne_zero eq)

end OMA.R_oeis_a359736_R2

-- Adapted from proofs/oeis-a359736.R2.H1.lean.
namespace Child0

-- Step oeis-a359736.R2.H1: hypothesis H1 of reduction oeis-a359736.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a359736
open OMA.S_oeis_a359736 SquareDigitStream


namespace OMA.AuxStep
open OMA.S_oeis_a359736 SquareDigitStream

noncomputable def D (n : ℕ) := cat (fun i => dsq (a i)) n

theorem nextD (n : ℕ) : D (n+1) = D n ++ dstr (dsq (a n)) := cat_succ _ _

theorem lag_bound {B : ℕ} (h : ∀ i≥B, 400 ≤ a i) (n : ℕ) :
    (D n).length + n ≤ (cat a n).length + B := by
  by_cases hn : B ≤ n
  · induction n, hn using Nat.le_induction with
    | base => exact Nat.add_le_add_right (global_length a B) _
    | succ n hn ih =>
      rw [nextD,cat_succ,List.length_append,List.length_append]
      have := wide_gap _ (h n hn)
      omega
  · exact Nat.add_le_add (global_length a n) (by omega)

theorem used {j m : ℕ} (lt : m < a j) (pre : dstr (dsq m) <+: dstr (dsq (a j)))
    (lag : (D j).length + (dstr (dsq m)).length ≤ (cat a j).length) :
    ∃ i < j, a i = m := by
  apply terms_mem.mp
  by_contra fresh
  apply (Nat.not_le_of_gt lt)
  apply opportunity fresh
  have p : D j ++ dstr (dsq m) <+: D (j+1) := by
    rw [nextD]
    exact (List.prefix_append_right_inj _).mpr pre
  have q : D (j+1) <+: cat a j ++ dstr (a j) := by
    rw [←cat_succ]
    exact emitted _
  exact (List.isPrefix_append_of_length (by rw [List.length_append]; exact lag)).mp (p.trans q)

theorem block {m r : ℕ} (hr : 0 < r) (le : r ≤ (dstr m).length) :
    ∃ d, (dstr d).length = r ∧ dstr d <+: dstr m := by
  by_cases z : m = 0
  · refine ⟨m,?_,List.prefix_rfl⟩
    rw [z,small_word (by decide),List.length_singleton] at le ⊢
    omega
  cases eq : dstr m with
  | nil => exact (word_nonempty _ eq).elim
  | cons h t =>
    have p : h :: t.take (r-1) <+: dstr m := by
      rw [eq]
      exact ⟨t.drop (r-1),by simp⟩
    obtain ⟨d,hd⟩ := read_word (positive_head (by omega) eq)
      (fun x hx => digit_bound (p.subset hx))
    refine ⟨d,?_,by rwa [hd,←eq]⟩
    rw [eq,List.length_cons] at le
    rw [hd,List.length_cons,List.length_take]
    omega

theorem sumD (j : ℕ) :
    (D j).length = ∑ i ∈ Finset.range j, (dstr (dsq (a i))).length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [nextD,List.length_append,ih,Finset.sum_range_succ]

-- A long distance word makes each of 500 shorter prefixes available.
-- For each prefix, Q smaller candidates must already have been used.
theorem count {j E Q C : ℕ} (hc : C = 500) (big : 1100 ≤ E) (q : 10^(E-2) = Q)
    (lag : (D j).length + E ≤ (cat a j).length)
    (long : E ≤ (dstr (dsq (a j))).length) :
    C * Q * (E-501) ≤ (D j).length := by
  classical
  have qp : 0 < Q := q ▸ (by positivity : 0 < (10:ℕ)^(E-2))
  have large : 10*Q ≤ dsq (a j) := by
    by_contra! h
    have eq : 10*Q = 10^(E-1) := by
      rw [←q,←pow_succ',show E-2+1=E-1 by omega]
    rw [eq] at h
    have := (Nat.digits_length_le_iff (by decide : 1 < (10:ℕ)) _).mpr h
    by_cases hz : dsq (a j) = 0
    · rw [hz,small_word (by decide),List.length_singleton] at long
      omega
    simp only [dstr,if_neg hz,List.length_reverse] at long
    omega
  have lower : (3*Q)^2 < a j := by
    by_contra! h
    have small : dsq (a j) ≤ 2 * Nat.sqrt (a j) := by
      have lo := Nat.sqrt_le' (a j)
      have hi := Nat.sqrt_le_add (a j)
      have cand : dsq (a j) ≤ a j - (Nat.sqrt (a j))^2 := by
        apply Nat.sInf_le
        refine ⟨Nat.sqrt (a j),?_⟩
        have l : (Nat.sqrt (a j) : ℤ)^2 ≤ (a j : ℤ) := by exact_mod_cast lo
        rw [Nat.cast_sub lo,Nat.cast_pow,abs_of_nonneg (by omega)]
      rw [pow_two] at cand
      omega
    have := Nat.sqrt_le' (a j)
    nlinarith
  have existsD (b : Fin C) := block (m:=dsq (a j)) (r:=E-501+b.val)
    (by omega) (by omega)
  choose d len pre using existsD
  have tiny (b : Fin C) : d b < Q := by
    rw [←q,←Nat.digits_length_le_iff (by decide : 1 < (10:ℕ))]
    have h := len b
    by_cases z : d b = 0
    · simp [z]
    simp only [dstr,if_neg z,List.length_reverse] at h
    omega
  let m (x : Fin C × Fin Q) := (Q+x.2.val)^2+d x.1
  have dist (x : Fin C × Fin Q) : dsq (m x) = d x.1 :=
    square_distance _ _ (by have := tiny x.1; omega)
  have hits (x : Fin C × Fin Q) : ∃ i < j, a i = m x := by
    apply used
    · unfold m
      have := tiny x.1
      nlinarith [Nat.pow_le_pow_left (show Q+x.2.val ≤ 2*Q by omega) 2]
    · rw [dist]; exact pre _
    · rw [dist,len]; omega
  choose f hf he using hits
  have inj : Function.Injective f := by
    rintro ⟨b,u⟩ ⟨c,v⟩ eq
    have same := (he (b,u)).symm.trans ((congrArg a eq).trans (he (c,v)))
    have hd := congrArg dsq same
    rw [dist,dist] at hd
    change d b = d c at hd
    have hb := len b
    rw [hd,len] at hb
    have bc : b = c := Fin.ext (by omega)
    subst c
    change (Q+u.val)^2+d b = (Q+v.val)^2+d b at same
    have uv : u = v := Fin.ext (by nlinarith)
    rw [uv]
  rw [sumD]
  let S := Finset.univ.image f
  have sub : S ⊆ Finset.range j := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hf x)
  calc
    _ = ∑ _i ∈ S, (E-501) := by simp [S,Finset.card_image_of_injective _ inj]
    _ ≤ ∑ i ∈ S, (dstr (dsq (a i))).length := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      rw [he,dist,len]
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

theorem upper {i E : ℕ} (big : 1100 ≤ E) (prev : ∀ n < i, a n ≤ 10^E+9) :
    (cat a i).length ≤ (10^E+10)*(E+2) := by
  have sub : (Finset.range i).image a ⊆ Finset.range (10^E+10) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (by have := prev n (Finset.mem_range.mp hn); omega)
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ digit_stream_valid.1,Finset.card_range,
    Finset.card_range] at size
  apply le_trans _ (Nat.mul_le_mul_right (E+2) size)
  clear size sub
  induction i with
  | zero => simp [cat]
  | succ i ih =>
    have h := ih (fun n hn => prev n (by omega))
    have sm : a i ≤ 10^(E+1) := by
      have := prev i (by omega)
      have := Nat.lt_pow_self (n:=E) (by decide : 1 < (10:ℕ))
      rw [pow_succ]
      omega
    have hh := length_mono sm
    rw [word_length (10^_),Nat.log_pow (by decide)] at hh
    rw [cat_succ,List.length_append,Nat.succ_mul]
    omega

theorem marked {E d : ℕ} (big : 1100 ≤ E) (pos : 0 < d) (lt : d < 10) :
    dstr (10^E+d) = 1 :: (List.replicate (E-1) 0 ++ [d]) := by
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (n:=d) (m:=1)
    (k:=E-1) (by decide) (by decide)
  rw [Nat.digits_of_lt 10 d (by omega) lt,show Nat.digits 10 1 = [1] by decide,
    List.length_singleton,show 1+(E-1)=E by omega,Nat.mul_one,add_comm d] at h
  rw [dstr,if_neg (by positivity),←h]
  simp

theorem power_bound (t : ℕ) (ht : 10 ≤ t) : (3*t+10)^2+9 ≤ 10^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 10]; nlinarith

theorem zero_at {A L : List ℕ} {E d : ℕ} (p : L <+: A ++ (1 :: (List.replicate (E-1) 0 ++ [d])))
    (lo : A.length < L.length) (hi : L.length < A.length+E) :
    L ++ [0] <+: A ++ (1 :: (List.replicate (E-1) 0 ++ [d])) := by
  obtain ⟨u,hu⟩ := p
  have h := congrArg (List.drop L.length) hu
  rw [List.drop_left,List.drop_append, List.drop_eq_nil_of_le (by omega : A.length ≤ L.length),
    List.nil_append,show L.length-A.length = (L.length-A.length-1)+1 by omega,
    List.drop_succ_cons,List.drop_append_of_le_length (by rw [List.length_replicate]; omega),
    List.drop_replicate] at h
  rw [show E-1-(L.length-A.length-1) = (E-1-(L.length-A.length-1)-1)+1 by omega,
    List.replicate_succ,List.cons_append] at h
  rw [←hu,h]
  exact ⟨List.replicate (E-1-(L.length-A.length-1)-1) 0 ++ [d],by simp⟩

-- Locate the distance word covering the initial 1. The count above
-- prevents it from covering all the zeros that follow.
theorem cross {r E d B : ℕ} (big : 1100 ≤ E) (late : B+E ≤ r)
    (esc : ∀ i≥B, 400 ≤ a i)
    (mark : dstr (a r) = 1 :: (List.replicate (E-1) 0 ++ [d]))
    (prev : ∀ n < r, a n ≤ 10^E+9) :
    ∃ n ≥ r, D n ++ [0] <+: cat a n := by
  classical
  have ex : ∃ j, (cat a r).length < (D (j+1)).length :=
    ⟨(cat a r).length,word_count _ _⟩
  let j := Nat.find ex
  have hi : (cat a r).length < (D (j+1)).length := Nat.find_spec ex
  have lo : (D j).length ≤ (cat a r).length := by
    by_cases h : j = 0
    · simp [h,D,cat]
    have hmin : ¬ (cat a r).length < (D (j-1+1)).length :=
      Nat.find_min ex (show j-1 < j by omega)
    rw [Nat.sub_add_cancel (by omega)] at hmin
    omega
  have jr : r ≤ j := by
    by_contra! h
    have le : D (j+1) <+: cat a r := (emitted _).trans (cat_prefix a h)
    exact (Nat.not_le_of_lt hi) le.length_le
  have lag : (D j).length + E ≤ (cat a j).length := by
    have := lag_bound esc j
    omega
  have small : (D (j+1)).length < (cat a r).length + E := by
    by_contra! h
    rw [nextD,List.length_append] at h
    let Q := 10^(E-2)
    have low := count (j:=j) (Q:=Q) (C:=500) rfl big rfl lag (by omega)
    have up := upper big prev
    have eq : 10^E = 100*Q := by
      unfold Q
      conv => lhs; rw [show E=2+(E-2) by omega,pow_add]
      rfl
    rw [eq] at up
    have qp : 1 ≤ Q := by unfold Q; exact Nat.one_le_pow _ _ (by decide)
    have ineq := Nat.mul_le_mul_right (E+2) (show 100*Q+10 ≤ 110*Q by omega)
    have diff := Nat.mul_lt_mul_of_pos_left (show 110*(E+2) < 500*(E-501) by omega) qp
    nlinarith only [lo,low,up,ineq,diff]
  have p : cat a (r+1) <+: cat a (j+1) := cat_prefix _ (by omega)
  have incl : D (j+1) <+: cat a (r+1) := by
    apply List.prefix_of_prefix_length_le (show D (j+1) <+: cat a (j+1) from emitted _) p
    rw [cat_succ a r,mark,List.length_append,List.length_cons,List.length_append,
      List.length_replicate,List.length_singleton]
    omega
  refine ⟨j+1,by omega,List.IsPrefix.trans ?_ p⟩
  rw [cat_succ a r,mark] at incl ⊢
  exact zero_at incl hi small

end OMA.AuxStep

open OMA.S_oeis_a359736 SquareDigitStream OMA.AuxStep

theorem result : OMA.R_oeis_a359736_R2.H1 := by
  classical
  unfold OMA.R_oeis_a359736_R2.H1
  intro N
  obtain ⟨B,esc⟩ := escapes digit_stream_valid.1 400
  obtain ⟨t,ht⟩ : ∃ t : ℕ, B+N+600 ≤ t := ⟨_,le_rfl⟩
  let E := t*2
  have big : 1100 ≤ E := by unfold E; omega
  have late (i : ℕ) (h : 10^E ≤ a i) : B+E+N ≤ i := by
    by_contra! early
    have it : i ≤ 3*t := by unfold E at *; omega
    have p := Nat.pow_le_pow_left (show i+10 ≤ 3*t+10 by omega) 2
    have q := power_bound t (by omega)
    have z : 10^t < (10:ℕ)^E := Nat.pow_lt_pow_right (by decide) (by unfold E; omega)
    have := quadratic_growth i
    omega
  -- At the first crossing of the threshold, the leading distance digit d
  -- forces an earlier occurrence of the marker 10^E + d unless d is zero.
  obtain ⟨M,hm⟩ := escapes digit_stream_valid.1 (10^E+10)
  have ex : ∃ i, 10^E+9 < a i := ⟨M,hm M le_rfl⟩
  let i := Nat.find ex
  have large : 10^E+9 < a i := Nat.find_spec ex
  have il := late i (by omega)
  have lag : (D i).length + E ≤ (cat a i).length := by
    have := lag_bound esc i
    omega
  obtain ⟨d,hlt,look⟩ := seen_digit i (by change (D i).length + 1 ≤ _; omega)
  by_cases z : d = 0
  · exact ⟨i,by omega,by rwa [z] at look⟩
  have dist : dsq (10^E+d) = d := by
    unfold E
    rw [pow_mul]
    exact square_distance _ _ (by
      have := Nat.lt_pow_self (n:=t) (by decide : 1 < (10:ℕ))
      omega)
  have fresh : 10^E+d ∈ terms i := by
    by_contra h
    have le := opportunity h (by rw [dist,small_word hlt]; exact look)
    omega
  obtain ⟨r,ri,eq⟩ := terms_mem.mp fresh
  have rl := late r (by omega)
  have prev (n : ℕ) (hn : n < r) : a n ≤ 10^E+9 :=
    le_of_not_gt (Nat.find_min ex (show n < i by omega))
  obtain ⟨n,hn,h⟩ := cross (B:=B) (r:=r) (E:=E) (d:=d) big (by omega) esc
    (by rw [eq]; exact marked big (by omega) hlt) prev
  exact ⟨n,by omega,h⟩

end Child0

-- Adapted from proofs/oeis-a359736.R2.H2.lean.
namespace Child1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/259559 (proofs/oeis-a359736.lean, @mariebks)
-- The stream notation and the next three lemmas are by @vadimloginov, from R2.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a359736.R2.H1.lean (via LTS Wiki)
namespace Spine
open OMA.S_oeis_a359736 SquareDigitStream

noncomputable def D (n : ℕ) := cat (fun i => dsq (a i)) n

theorem nextD (n : ℕ) : D (n+1) = D n ++ dstr (dsq (a n)) := cat_succ _ _

theorem lag_bound {B : ℕ} (h : ∀ i≥B, 400 ≤ a i) (n : ℕ) :
    (D n).length + n ≤ (cat a n).length + B := by
  by_cases hn : B ≤ n
  · induction n, hn using Nat.le_induction with
    | base => exact Nat.add_le_add_right (global_length a B) _
    | succ n hn ih =>
      rw [nextD,cat_succ,List.length_append,List.length_append]
      have := wide_gap _ (h n hn)
      omega
  · exact Nat.add_le_add (global_length a n) (by omega)

theorem used {j m : ℕ} (lt : m < a j) (pre : dstr (dsq m) <+: dstr (dsq (a j)))
    (lag : (D j).length + (dstr (dsq m)).length ≤ (cat a j).length) :
    ∃ i < j, a i = m := by
  apply terms_mem.mp
  by_contra fresh
  apply (Nat.not_le_of_gt lt)
  apply opportunity fresh
  have p : D j ++ dstr (dsq m) <+: D (j+1) := by
    rw [nextD]
    exact (List.prefix_append_right_inj _).mpr pre
  have q : D (j+1) <+: cat a j ++ dstr (a j) := by
    rw [←cat_succ]
    exact emitted _
  exact (List.isPrefix_append_of_length (by rw [List.length_append]; exact lag)).mp (p.trans q)

end Spine

namespace Spine

/-- The two independent scale factors 4 and 25 allow integral shifts of both exponents. -/
def scales : AddSubgroup ℝ where
  carrier := {x | ∃ i j : ℤ, x = i * Real.log 4 + j * Real.log 25}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    exact ⟨i+k,j+l, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨-i,-j, by push_cast; ring⟩

theorem scales_dense : Dense (scales : Set ℝ) := by
  rcases scales.dense_or_cyclic with h | ⟨x,hx⟩
  · exact h
  have h4 : Real.log 4 ∈ scales := ⟨1,0, by simp⟩
  have h25 : Real.log 25 ∈ scales := ⟨0,1, by simp⟩
  rw [hx, ← AddSubgroup.zmultiples_eq_closure] at h4 h25
  obtain ⟨m,hm⟩ := h4
  obtain ⟨n,hn⟩ := h25
  change m • x = Real.log 4 at hm
  change n • x = Real.log 25 at hn
  rw [zsmul_eq_mul] at hm hn
  have pos4 := Real.log_pos (show (1:ℝ) < 4 by norm_num)
  have pos25 := Real.log_pos (show (1:ℝ) < 25 by norm_num)
  have nn : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul] at hn
    exact pos25.ne hn
  have rel : (n:ℝ) * Real.log 4 = (m:ℝ) * Real.log 25 := by rw [←hm, ←hn]; ring
  have both := congrArg abs rel
  have ac (i : ℤ) : |(i:ℝ)| = (i.natAbs:ℝ) := by
    rw [←Int.cast_abs, ←Int.natCast_natAbs, Int.cast_natCast]
  simp only [abs_mul,abs_of_pos pos4,abs_of_pos pos25,ac] at both
  rw [←Real.log_pow,←Real.log_pow] at both
  have pows : (4:ℝ)^n.natAbs = 25^m.natAbs :=
    Real.strictMonoOn_log.injOn (show (0:ℝ) < 4^n.natAbs by positivity)
      (show (0:ℝ) < 25^m.natAbs by positivity) both
  have ne : (4:ℕ)^n.natAbs = 25^m.natAbs := by exact_mod_cast pows
  have he : 2 ∣ (4:ℕ)^n.natAbs :=
    dvd_trans (by decide : 2 ∣ (4:ℕ)) (dvd_pow_self _ (Int.natAbs_ne_zero.mpr nn))
  rw [ne] at he
  exfalso
  exact (by decide : ¬ 2 ∣ (25:ℕ)) (Nat.prime_two.dvd_of_dvd_pow he)

theorem shifted_scales (w : ℕ) (hw : 0 < w) :
    ∃ u v k : ℕ, w * 100^k < 4^u * 25^v ∧ 4^u * 25^v < (w+1)*100^k := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  obtain ⟨y,hy,low,high⟩ := scales_dense.exists_between
    (Real.log_lt_log hw' (show (w:ℝ) < w+1 by linarith))
  obtain ⟨i,j,rfl⟩ := hy
  let k := i.natAbs + j.natAbs
  let u := (i+(k:ℤ)).toNat
  let v := (j+(k:ℤ)).toNat
  have eu : (u:ℝ) = i+(k:ℝ) := by
    have h : (u:ℤ) = i+(k:ℤ) := Int.toNat_of_nonneg (by dsimp [k]; omega)
    exact_mod_cast h
  have ev : (v:ℝ) = j+(k:ℝ) := by
    have h : (v:ℤ) = j+(k:ℤ) := Int.toNat_of_nonneg (by dsimp [k]; omega)
    exact_mod_cast h
  have h100 : Real.log 100 = Real.log 4 + Real.log 25 := by
    rw [←Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (25:ℝ) ≠ 0)]
    norm_num
  have ll : (w:ℝ) * 100^k < 4^u * 25^v := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,eu,ev,h100]
    linarith
  have uu : (4:ℝ)^u * 25^v < (w+1) * 100^k := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,eu,ev,h100]
    linarith
  exact ⟨u,v,k,by exact_mod_cast ll,by exact_mod_cast uu⟩

/-- A square with any prescribed leading word, a margin for the last digit,
and a root dividing a power of ten. -/
theorem get_root (w : ℕ) (hw : 0 < w) :
    ∃ b h e : ℕ, 0 < b ∧ 8*b^3 ∣ 10^e ∧
      ∀ d : ℕ, d < 10 → w * 10^h ≤ b^2+d ∧ b^2+d < (w+1)*10^h := by
  obtain ⟨u,v,k,lo,hi⟩ := shifted_scales w hw
  let b := 10*(2^u * 5^v)
  have db : b * (5^u * 2^v) = 10^(1+u+v) := by
    rw [pow_add,pow_add,pow_one]
    calc
      _ = 10 * ((2*5)^u * (5*2)^v) := by unfold b; rw [mul_pow (2:ℕ) 5, mul_pow (5:ℕ) 2]; ring
      _ = _ := by norm_num; ring
  have bs : b^2 = 100 * (4^u * 25^v) := by
    dsimp [b]
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm u 2,Nat.mul_comm v 2,
      pow_mul,pow_mul]
    norm_num
  refine ⟨b,2*(k+1),3+3*(1+u+v),by dsimp [b]; positivity,?_,?_⟩
  · refine ⟨125*(5^u * 2^v)^3,?_⟩
    rw [pow_add, Nat.mul_comm 3 (1+u+v),pow_mul,←db]
    ring
  · intro d hd
    rw [bs,pow_mul,show 10^2=(100:ℕ) by decide,pow_succ]
    constructor <;> nlinarith

end Spine

namespace Spine

/-- A quadratic approximation makes the remainder a multiple of the cube of u.
The sign of the approximate root is chosen so the natural number is positive. -/
theorem cubic_remainder (b u : ℕ) (hb : 0 < b) (hu : 0 < u) :
    ∃ k : ℕ, 8*b^3*u ≤ k ∧ k ≤ (8*b^3*u)^2 ∧
      k^2 + 8*b^3*u = b^2 + u^3 * (64*b^5 + 64*b^6*u) := by
  let d := 8*b^3*u
  let k := 4*b^2*u + d*u - b
  have b2 : b ≤ b^2 := by nlinarith
  have b3 : b^2 ≤ b^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hb
  have l : b ≤ 4*b^2*u := by
    have := Nat.le_mul_of_pos_right (4*b^2) hu
    omega
  have hi : 4*b^2*u ≤ d := Nat.mul_le_mul_right _ (by omega)
  have uh : 1 + u ≤ d := by
    have t : 2*u ≤ d := Nat.mul_le_mul_right _ (by omega)
    omega
  have ke : k+b = 4*b^2*u+d*u := Nat.sub_add_cancel (by omega)
  refine ⟨k, ?_, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right d hu
    change d ≤ k
    omega
  · change k ≤ d^2
    calc
      k ≤ d+d*u := by omega
      _ = d*(1+u) := by ring
      _ ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_left d uh
  · unfold d at ke
    have E : k^2 + 2*b*k+b^2 = (4*b^2*u+8*b^3*u*u)^2 := by
      rw [←ke]
      ring
    have F := congrArg (fun x => 2*b*x) ke
    nlinarith only [E,F]

/-- The short part of a distance prefix can be used at a much smaller square.
For a run of length 20q, truncate the prefix at 8q+e of its zeroes. -/
theorem amplify_root {b e q c : ℕ} (hb : 0 < b) (he : 8*b^3 ∣ 10^e)
    (be : e ≤ q) (hc : 0 < c) (cs : c < 10^(2*q)) :
    ∃ k z : ℕ, c*10^(8*q+e) ≤ k ∧ k ≤ c*10^(20*q) ∧ 0 < z ∧
      k^2 + c*10^(8*q+e) = b^2 + 10^(24*q)*z := by
  obtain ⟨v,hv⟩ := he
  have vp : 0 < v := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hv)
  let t := c*v
  let u := 10^(8*q)*t
  have tp : 0 < t := by unfold t; positivity
  have up : 0 < u := by unfold u; positivity
  have repr : c*10^(8*q+e) = 8*b^3*u := by
    rw [pow_add,hv]
    unfold u t
    ring
  obtain ⟨k,lk,hk,eq⟩ := cubic_remainder b u hb up
  refine ⟨k,t^3 * (64*b^5 + 64*b^6*u),by rwa [repr],?_,by positivity,?_⟩
  · rw [←repr] at hk
    apply hk.trans
    calc
      _ = c*(c*10^((8*q+e)*2)) := by rw [pow_mul]; ring
      _ ≤ c*(10^(2*q)*10^((8*q+e)*2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cs.le)
      _ ≤ c*10^(20*q) := by
        rw [←pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · have u3 : u^3 = 10^(24*q)*t^3 := by
      unfold u
      rw [mul_pow,←pow_mul,show 8*q*3 = 24*q by omega]
    rw [repr,eq,u3]
    ring

end Spine

/-! Longer zero blocks inside individual input terms. -/

namespace Spine
open OMA.S_oeis_a359736 SquareDigitStream

def Shows (L w x : ℕ) : Prop :=
  ∃ A : List ℕ, A ++ List.replicate L 0 ++ dstr w <+: dstr x

theorem zero_shift {c : ℕ} (hc : 0 < c) (j : ℕ) :
    dstr (c*10^j) = dstr c ++ List.replicate j 0 := by
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (n:=0) (m:=c) (k:=j)
    (by decide) hc
  simp only [Nat.digits_zero,List.length_nil,List.nil_append,zero_add] at h
  rw [dstr,if_neg (by positivity), dstr,if_neg hc.ne', Nat.mul_comm c,←h]
  simp

theorem prefix_scale {c x : ℕ} (hc : 0 < c) (hx : 0 < x)
    (p : dstr c <+: dstr x) {j : ℕ} (len : (dstr c).length + j ≤ (dstr x).length) :
    c * 10^j ≤ x := by
  obtain ⟨s,h⟩ := p
  rw [←h,List.length_append] at len
  have js : j ≤ s.length := by omega
  rw [dstr,if_neg hc.ne',dstr,if_neg hx.ne'] at h
  have r := congrArg List.reverse h
  simp only [List.reverse_append,List.reverse_reverse] at r
  have hv := congrArg (Nat.ofDigits 10) r
  rw [Nat.ofDigits_append,List.length_reverse,Nat.ofDigits_digits,Nat.ofDigits_digits] at hv
  calc
    c * 10^j ≤ c * 10^s.length :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) js)
    _ ≤ x := by rw [Nat.mul_comm]; omega

theorem padded {z x h L w : ℕ} (hz : 0 < z) (hx : 0 < x)
    (room : (dstr x).length + L + 1 ≤ h)
    (head : w=0 ∨ dstr w <+: dstr x) :
    Shows L w (x + 10^h*z) := by
  let n := (Nat.digits 10 x).length
  have xn : (dstr x).length = n := by simp [dstr,hx.ne',n]
  have join := Nat.digits_append_zeroes_append_digits (b:=10) (n:=x) (m:=z)
    (k:=h-n) (by decide) hz
  change Nat.digits 10 x ++ List.replicate (h-n) 0 ++ Nat.digits 10 z =
    Nat.digits 10 (x+10^(n+(h-n))*z) at join
  rw [show n+(h-n) = h by omega] at join
  have rep : dstr (x+10^h*z) = dstr z ++ List.replicate (h-n) 0 ++ dstr x := by
    simp only [dstr,if_neg (by positivity : x+10^h*z≠0),if_neg hx.ne',
      if_neg hz.ne',←join,List.reverse_append,List.reverse_replicate,List.append_assoc]
  rw [show h-n = h-n-L-1+(L+1) by omega,List.replicate_add] at rep
  unfold Shows
  rw [rep]
  rcases head with rfl|⟨s,hs⟩
  · refine ⟨dstr z ++ List.replicate (h-n-L-1) 0,dstr x,?_⟩
    rw [small_word (by decide : (0:ℕ)<10), List.replicate_succ']
    simp only [List.append_assoc]
  · refine ⟨dstr z ++ List.replicate (h-n-L-1) 0 ++ [0],s,?_⟩
    rw [List.replicate_succ, ←hs]
    simp only [List.append_assoc,List.singleton_append]

structure Root (w b e : ℕ) : Prop where
  pos : 0 < b
  divides : 8*b^3 ∣ 10^e
  word : ∀ d : ℕ, d < 10 → w=0 ∨ dstr w <+: dstr (b^2+d)

theorem choose_root (w : ℕ) : ∃ b e, Root w b e := by
  by_cases zw : w=0
  · exact ⟨1,3,by decide,by decide, fun _ _ => .inl zw⟩
  have pos := Nat.pos_of_ne_zero zw
  obtain ⟨b,h,e,hb,he,hs⟩ := get_root w pos
  refine ⟨b,e,hb,he,fun d hd => .inr ?_⟩
  apply quotient_prefix (k:=h) pos
  obtain ⟨lo, hi⟩ := hs d hd
  exact Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hi))
    ((Nat.le_div_iff_mul_le (by positivity)).mpr lo)

theorem root_padded {w b e q z d h : ℕ} (r : Root w b e)
    (large : 100+e+b+b^2 ≤ q) (hz : 0 < z) (hd : d < 10) (hh : 22*q ≤ h) :
    Shows (21*q) w (b^2+d+10^h*z) := by
  have := r.pos
  apply padded hz (by positivity) _ (r.word d hd)
  rw [word_length]
  have := Nat.log_le_self 10 (b^2+d)
  omega

theorem direct_block {w b e q d : ℕ} (r : Root w b e)
    (large : 100+e+b+b^2 ≤ q) (hd : d < 10) :
    Shows (21*q) w ((10^(22*q)+b)^2+d) := by
  rw [show (10^(22*q)+b)^2+d = b^2+d+10^(22*q)*(10^(22*q)+2*b) by ring]
  exact root_padded r large (by positivity) hd (by omega)

theorem short_block {w b e q c : ℕ} (r : Root w b e)
    (large : 100+e+b+b^2 ≤ q) (hc : 0 < c) (cs : c < 10^(2*q)) :
    ∃ k : ℕ, c*10^(8*q+e) ≤ k ∧ k ≤ c*10^(20*q) ∧
      Shows (21*q) w (k^2+c*10^(8*q+e)) := by
  obtain ⟨k,z,lo,hi,hz,eq⟩ := amplify_root r.pos r.divides (by omega) hc cs
  refine ⟨k,lo,hi,?_⟩
  rw [eq]
  simpa only [Nat.add_zero] using
    (root_padded (h:=24*q) r large hz (by decide : (0:ℕ)<10) (by omega))

end Spine

/-! An output word that runs past a block of zeroes forces a stronger input block. -/
namespace Spine
open OMA.S_oeis_a359736 SquareDigitStream

theorem crosses {A E : List ℕ} {L z : ℕ} (p : E <+: A ++ List.replicate L 0)
    (q : A ++ List.replicate L 0 <+: E ++ dstr z)
    (l : E.length < A.length+L) (r : A.length+L < E.length+(dstr z).length) :
    ∃ c : ℕ, 0 < c ∧ dstr c ++ List.replicate L 0 <+: dstr z ∧
      c * 10^(L+1) ≤ z := by
  have nz : 0 < z := by
    by_contra! bad
    rw [show z=0 by omega,small_word (by decide),List.length_singleton] at r
    omega
  have beginA : E.length < A.length := by
    by_contra! bad
    have ae : A <+: E := List.prefix_of_prefix_length_le (List.prefix_append _ _) p bad
    obtain ⟨v,ve⟩ := ae
    obtain ⟨s,es⟩ := p
    have sub : s <+: dstr z := by
      rw [←es] at q
      exact (List.prefix_append_right_inj _).mp q
    have vs : v++s = List.replicate L 0 := by
      apply List.append_cancel_left (as:=A)
      rw [←List.append_assoc,ve,es]
    have suf : ∃ a t, s = a::t := by
      cases s with
      | nil => rw [List.append_nil] at es; rw [es,List.length_append,List.length_replicate] at l; omega
      | cons a t => exact ⟨a,t,rfl⟩
    obtain ⟨a,t,rfl⟩ := suf
    obtain ⟨u,hu⟩ := sub
    have pos := positive_head nz (show dstr z = a::(t++u) from hu.symm)
    have mem : a ∈ List.replicate L 0 := by rw [←vs]; simp
    have aa := (List.mem_replicate.mp mem).2
    omega
  have ea : E <+: A := List.prefix_of_prefix_length_le p (List.prefix_append _ _) beginA.le
  obtain ⟨u,hu⟩ := ea
  cases u with
  | nil => rw [List.append_nil] at hu; rw [hu] at beginA; omega
  | cons a t =>
    have sub : (a::t) ++ List.replicate L 0 <+: dstr z := by
      rw [←hu,List.append_assoc] at q
      exact (List.prefix_append_right_inj _).mp q
    have pos : 0 < a := by
      obtain ⟨v,hv⟩ := sub
      exact positive_head nz (show dstr z = a::(t++List.replicate L 0++v) from hv.symm)
    have ps : a::t <+: dstr z := (List.prefix_append _ _).trans sub
    obtain ⟨c,cd⟩ := read_word pos (fun x hx => digit_bound (ps.subset hx))
    have cp : 0 < c := by
      by_contra! hh
      rw [show c=0 by omega,small_word (by decide)] at cd
      simp at cd
      omega
    refine ⟨c,cp,by rwa [cd],prefix_scale cp nz (by rwa [cd]) ?_⟩
    have lens := congrArg List.length hu
    rw [List.length_append] at lens
    rw [cd]
    omega

-- The estimate follows by using the square below n, as in the proof of
-- SquareDigitStream.wide_gap by @jh005479-sudo.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a359736.R2.lean (via LTS Wiki)
theorem distance_cost (x : ℕ) : dsq x ≤ 2*Nat.sqrt x := by
  let s := Nat.sqrt x
  have lo : s^2 ≤ x := Nat.sqrt_le' x
  have candidate : dsq x ≤ x-s^2 := by
    apply Nat.sInf_le
    refine ⟨s,?_⟩
    have hiZ : (s : ℤ)^2 ≤ (x : ℤ) := by exact_mod_cast lo
    rw [Nat.cast_sub lo,Nat.cast_pow,abs_of_nonneg (by omega)]
  have bound : x ≤ s^2+s+s := by simpa only [s,pow_two] using Nat.sqrt_le_add x
  change dsq x ≤ 2*s
  omega

theorem cheaper {k d T x : ℕ} (hd : d ≤ k) (ht : 0 < T) (hk : k ≤ 2*T)
    (hz : T*10 ≤ dsq x) : k^2+d < x := by
  have big := distance_cost x
  have hkl : k+1 ≤ Nat.sqrt x := by omega
  have hs := Nat.sqrt_le' x
  exact lt_of_lt_of_le (show k^2+d < (k+1)^2 by nlinarith)
    ((Nat.pow_le_pow_left hkl 2).trans hs)

theorem new_input {w b e q x c : ℕ} (r : Root w b e)
    (large : 100+e+b+b^2 ≤ q) (hc : 0 < c)
    (prefixWord : dstr c ++ List.replicate (20*q) 0 <+: dstr (dsq x))
    (hz : c*10^(20*q+1) ≤ dsq x) :
    ∃ y, y < x ∧ dstr (dsq y) <+: dstr (dsq x) ∧ Shows (21*q) w y := by
  let T := c*10^(20*q)
  have tp : 0 < T := by unfold T; positivity
  rw [pow_succ,←Nat.mul_assoc] at hz
  by_cases cs : c < 10^(2*q)
  · obtain ⟨k,lo,hi,showing⟩ := short_block r large hc cs
    refine ⟨k^2+c*10^(8*q+e), cheaper lo tp (by unfold T; omega) hz, ?_, showing⟩
    rw [square_distance _ _ lo,zero_shift hc]
    apply List.IsPrefix.trans _ prefixWord
    apply (List.prefix_append_right_inj _).mpr
    exact ⟨List.replicate (20*q-(8*q+e)) 0,by
      rw [←List.replicate_add, Nat.add_sub_of_le (by omega)]⟩
  · let k := 10^(22*q)+b
    have base : 10^(22*q) ≤ T := by
      unfold T
      rw [show 22*q=2*q+20*q by omega,pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
    have big : 22*q < (10:ℕ)^(22*q) := Nat.lt_pow_self (by decide)
    have bound : k ≤ 2*T := by unfold k; omega
    cases hh : dstr c with
    | nil => exact (word_nonempty _ hh).elim
    | cons d t =>
      have hd : d < 10 := digit_bound (show d ∈ dstr c by rw [hh]; simp)
      have dk : d ≤ k := by unfold k; omega
      refine ⟨k^2+d,cheaper dk tp bound hz,?_,direct_block r large hd⟩
      rw [square_distance _ _ dk,small_word hd]
      apply List.IsPrefix.trans _ prefixWord
      rw [hh]
      exact ⟨t ++ List.replicate (20*q) 0,rfl⟩

end Spine

/-! Bounds on the two streams and the position of the crossing. -/
namespace Spine
open OMA.S_oeis_a359736 SquareDigitStream

-- The next elementary bound is from @vadimloginov's proof of H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a359736.R2.H1.lean (via LTS Wiki)
theorem power_bound (t : ℕ) (ht : 10 ≤ t) : (3*t+10)^2+9 ≤ 10^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 10]; nlinarith

theorem length_cap {n t : ℕ} (le : n ≤ 10^t) : (dstr n).length ≤ t+1 := by
  have h := length_mono le
  rwa [word_length (10^_),Nat.log_pow (by decide)] at h

theorem room_eventually (w N : ℕ) :
    ∃ J, ∀ j ≥ J, N ≤ j ∧
      (D j).length + (dstr w).length ≤ (cat a j).length ∧
      (D (j+1)).length ≤ (cat a j).length := by
  obtain ⟨B,esc⟩ := escapes digit_stream_valid.1 400
  refine ⟨3*(10+B+N+(dstr w).length),?_⟩
  intro j hj
  have lb := lag_bound esc j
  refine ⟨by omega,by omega,?_⟩
  let t := j/3+1
  have coef : j ≤ 3*t := by unfold t; omega
  have bound : a j ≤ 10^t := by
    apply (quadratic_growth j).trans
    apply le_trans _ (power_bound t (by unfold t; omega))
    gcongr
  have dist := length_cap ((distance_le _).trans bound)
  rw [nextD,List.length_append]
  unfold t at dist
  omega

theorem term_digits {i s : ℕ} (small : i < 10^(s^2)) :
    (dstr (a i)).length ≤ 2*s^2+4 := by
  apply length_cap (t:=2*s^2+3)
  apply (quadratic_growth i).trans
  have u : 0 < (10:ℕ)^(s^2) := by positivity
  rw [pow_add, Nat.mul_comm 2 (s^2),pow_mul]
  nlinarith

theorem time_cap {i s : ℕ} (hs : 10 ≤ s) (small : i < 10^(s^2)) :
    (cat a (i+1)).length ≤ 10^((s+1)^2) := by
  have total (k : ℕ) (hk : k ≤ 10^(s^2)) : (cat a k).length ≤ k*(2*s^2+4) := by
    induction k with
    | zero => simp [cat]
    | succ k ih =>
      rw [cat_succ,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (term_digits hk)
  have factor : 2*s^2+4 ≤ 10^(2*s+1) := by
    calc
      _ ≤ (3*s+10)^2+9 := by nlinarith
      _ ≤ 10^s := power_bound s hs
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply (total _ small).trans
  rw [show (s+1)^2 = s^2+(2*s+1) by ring,pow_add]
  exact Nat.mul_le_mul small factor

theorem locate (t : ℕ) :
    ∃ j : ℕ, (D j).length ≤ t ∧ t < (D (j+1)).length := by
  classical
  have ex : ∃ j, t < (D (j+1)).length := ⟨t,word_count _ _⟩
  let j := Nat.find ex
  refine ⟨j,?_,Nat.find_spec ex⟩
  by_cases h : j=0
  · simp [h,D,cat]
  have hm : ¬t < (D (j-1+1)).length :=
    Nat.find_min ex (show j-1<j by omega)
  rw [Nat.sub_add_cancel (by omega)] at hm
  omega

/-- A block in a single term produces an occurrence in the input stream. -/
theorem in_stream {i L w : ℕ} (hs : Shows L w (a i)) :
    ∃ A : List ℕ, A ++ List.replicate L 0 ++ dstr w <+: cat a (i+1) := by
  obtain ⟨B,s,hs⟩ := hs
  refine ⟨cat a i ++ B,s,?_⟩
  rw [cat_succ,←hs]
  simp only [List.append_assoc]

theorem skip_block {w b e q i s N J : ℕ}
    (r : Root w b e) (large : 100+e+b+b^2 ≤ q)
    (late : (D J).length ≤ 20*q)
    (room : ∀ j ≥ J, N ≤ j ∧
      (D j).length + (dstr w).length ≤ (cat a j).length ∧
      (D (j+1)).length ≤ (cat a j).length)
    (miss : ∀ j ≥ N, ¬(D j ++ dstr w <+: cat a j))
    (hs : 10 ≤ s) (small : i < 10^(s^2)) (hsw : Shows (20*q) w (a i)) :
    ∃ i' < 10^((s+1)^2), Shows (21*q) w (a i') := by
  obtain ⟨A,mark⟩ := in_stream hsw
  let P := A ++ List.replicate (20*q) 0
  have lp : P.length = A.length + 20*q := by simp [P]
  change P ++ dstr w <+: cat a (i+1) at mark
  obtain ⟨j,lo,hi⟩ := locate P.length
  have lj : J ≤ j := by
    by_contra! early
    have bnd : (D (j+1)).length ≤ (D J).length :=
      (cat_prefix (fun n => dsq (a n)) early).length_le
    omega
  obtain ⟨nj,look,cap⟩ := room j lj
  let U := cat a (i+j+2)
  have ig : cat a (i+1) <+: U := cat_prefix a (by omega)
  have jg : cat a j <+: U := cat_prefix a (by omega)
  have j1 : D (j+1) <+: U := (emitted (j+1)).trans (cat_prefix a (by omega))
  have j0 : D j <+: U := (emitted j).trans jg
  have mg : P <+: U := (List.prefix_append P _).trans (mark.trans ig)
  have dp : D j <+: P := List.prefix_of_prefix_length_le j0 mg lo
  have lt : (D j).length < P.length := by
    by_contra! longer
    have eq : D j = P := dp.eq_of_length (by omega)
    apply miss j nj
    refine List.prefix_of_prefix_length_le ?_ jg ?_
    · rw [eq]; exact mark.trans ig
    · rw [List.length_append]; exact look
  have pd : P <+: D (j+1) := List.prefix_of_prefix_length_le mg j1 hi.le
  rw [nextD] at pd hi cap
  simp only [List.length_append,List.length_replicate] at hi cap
  obtain ⟨c,hc,pr,scale⟩ := crosses (A:=A) (L:=20*q) dp pd (by omega) (by omega)
  obtain ⟨y,cheap,pre,better⟩ := new_input r large hc pr scale
  obtain ⟨k,ltkj,hit⟩ := used cheap pre (Nat.le_trans (Nat.add_le_add_left pre.length_le _) cap)
  refine ⟨k,?_,by rwa [hit]⟩
  have cnt : j ≤ (D j).length := word_count _ _
  have width := mark.length_le.trans (time_cap hs small)
  rw [List.length_append] at width
  omega

end Spine

/-! Growth of the zero blocks outruns the maximum word length. -/
namespace Spine
open OMA.S_oeis_a359736 SquareDigitStream

theorem trim_block {L M w x : ℕ} (le : M ≤ L) (s : Shows L w x) :
    Shows M w x := by
  obtain ⟨A,p⟩ := s
  refine ⟨A++List.replicate (L-M) 0,?_⟩
  rwa [List.append_assoc A,←List.replicate_add,Nat.sub_add_cancel le]

theorem cube_ge {n : ℕ} (hn : 1 ≤ n) : n ≤ n^3 := by
  have b : n^2 ≤ n^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hn
  nlinarith

theorem cube_step {n : ℕ} (hn : 100 ≤ n) : 20*(n+1)^3 ≤ 21*n^3 := by
  nlinarith [Nat.mul_le_mul_right (n^2) hn, Nat.mul_le_mul_right n hn]

theorem seed {w b e q : ℕ} (r : Root w b e) (large : 100+e+b+b^2 ≤ q) :
    ∃ i : ℕ, Shows (20*q) w (a i) := by
  obtain ⟨d,hd,all⟩ := covered_digit
  have big : 22*q < (10:ℕ)^(22*q) := Nat.lt_pow_self (by decide)
  obtain ⟨i,hi⟩ := all _ (square_distance (10^(22*q)+b) d (by omega))
  refine ⟨i,?_⟩
  rw [hi]
  exact trim_block (by omega) (direct_block r large hd)

theorem every_boundary_word (w N : ℕ) : ∃ j ≥ N, D j ++ dstr w <+: cat a j := by
  by_contra! miss
  obtain ⟨b,e,r⟩ := choose_root w
  obtain ⟨J,room⟩ := room_eventually w N
  let K := 100+e+b+b^2+(D J).length
  have kbig : 100 ≤ K := by unfold K; omega
  have large (n : ℕ) : 100+e+b+b^2 ≤ (K+n)^3 := by
    apply le_trans _ (cube_ge (by omega : 1 ≤ K+n))
    unfold K
    omega
  have late (n : ℕ) : (D J).length ≤ 20*(K+n)^3 := by
    have h := cube_ge (by omega : 1 ≤ K+n)
    unfold K at *
    omega
  obtain ⟨i,hi⟩ := seed r (large 0)
  let s := i+10
  have hs : 10 ≤ s := by unfold s; omega
  have base : i < 10^(s^2) := by
    have big : s^2 < (10:ℕ)^(s^2) := Nat.lt_pow_self (by decide)
    have : s ≤ s^2 := by nlinarith
    unfold s at *
    omega
  have chain (n : ℕ) : ∃ t < 10^((s+n)^2), Shows (20*(K+n)^3) w (a t) := by
    induction n with
    | zero => exact ⟨i,base,hi⟩
    | succ n ih =>
      obtain ⟨t,ht,mark⟩ := ih
      obtain ⟨u,hu,next⟩ := skip_block r (large n) (late n) room miss (by omega) ht mark
      refine ⟨u,?_,?_⟩
      · rwa [←Nat.add_assoc]
      · rw [←Nat.add_assoc]
        exact trim_block (cube_step (by omega)) next
  obtain ⟨t,ht,A,p⟩ := chain s
  have bound := p.length_le.trans (term_digits ht)
  simp only [List.length_append,List.length_replicate] at bound
  have bigger : (K+s)^2 ≤ (K+s)^3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

end Spine

theorem result : OMA.R_oeis_a359736_R2.H2 := by
  intro d _ N
  exact Spine.every_boundary_word d N

end Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a359736.main := OMA.R_oeis_a359736_R2.main Child0.result Child1.result
