import OMAStatements.S_reversible_3_states_3_symbols
import Mathlib.Computability.Halting
import Mathlib.Tactic

-- Reduction reversible-3-states-3-symbols.R1
-- Credit: @Ethant35

/-!
## Separating finite observations of total reversible tapes

The first hypothesis compiles two bit-output searches into a cyclic tag
program. The second is a finite comparison problem. It asks only for a
distinguishing visit, with no requirement to simulate a tag transition,
to produce an output, or to use the same probe on different input pairs.

A finite family of questions suffices to distinguish two recursively
inseparable classes only if at least one question is undecidable.
The proof implements a port-visit question by deleting one rule from a
permutation on the nine state-symbol pairs. It proves agreement of the
two finite stacks with the original integer-indexed tape.
-/

namespace OMA.R_reversible_3_states_3_symbols_R1

open OMA.S_reversible_3_states_3_symbols
open Relation
open Nat.Partrec (Code)

lemma forward_unique {T : List Quint} (h : Deterministic T) {a b c : ID}
    (hb : StepR T a b) (hc : StepR T a c) : b = c := by
  obtain ⟨r,hr,hp,hs,rfl⟩ := hb
  obtain ⟨s,ht,hq,hu,rfl⟩ := hc
  obtain rfl := h r hr s ht (hp.trans hq.symm) (hs.trans hu.symm)
  rfl

/-- A single finite choice recurs at unbounded precisions. -/
lemma recurrent {ι : Type} [Fintype ι] (P : ℕ → ι → Prop)
    (h : ∀ m, ∃ i, P m i) : ∃ i, ∀ b : ℕ, ∃ m, b ≤ m ∧ P m i := by
  classical
  by_contra! hbad
  choose u hu using hbad
  obtain ⟨i,hi⟩ := h (∑ j, u j)
  exact hu i _ (Finset.single_le_sum (f := u) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hi

lemma stop_mono {A : Type} {F : Option A → Option A} (hf : F none = none)
    {i j : ℕ} {a : A} (h : F^[i] (some a) = none) (hij : i ≤ j) :
    F^[j] (some a) = none := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply, h, Function.iterate_fixed hf]

lemma halting_transfer {T : List Quint} (det : Deterministic T)
    (R : ID → Input → Prop) (f : Input → Option Input)
    (done : ∀ a c, R a c → f c = none → ∀ b, ¬ StepR T a b)
    (next : ∀ a c d, R a c → f c = some d → ∃ b, StepR T a b ∧ R b d)
    {a : ID} {c : Input} (h : R a c) :
    Halts T a ↔ ∃ k, (fun o : Option Input => o.bind f)^[k] (some c) = none := by
  let F := fun o : Option Input => o.bind f
  constructor
  · intro stop
    induction stop generalizing c with
    | now a empty =>
      cases e : f c with
      | none => exact ⟨1,e⟩
      | some d =>
        obtain ⟨b,ab,_⟩ := next a c d h e
        exact (empty b ab).elim
    | later a b ab _ ih =>
      cases e : f c with
      | none => exact ⟨1,e⟩
      | some d =>
        obtain ⟨b',ab',hb'⟩ := next a c d h e
        obtain rfl := forward_unique det ab ab'
        obtain ⟨k,hk⟩ := ih hb'
        refine ⟨k+1,?_⟩
        rw [Function.iterate_succ_apply]
        change F^[k] (f c) = none
        rw [e]
        exact hk
  · rintro ⟨k, hk⟩
    induction k generalizing a c with
    | zero => cases hk
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change F^[k] (f c) = none at hk
      cases e : f c with
      | none => exact Halts.now a (done a c h e)
      | some d =>
        obtain ⟨b,ab,hb⟩ := next a c d h e
        rw [e] at hk
        exact Halts.later a b ab (ih hb hk)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/mo-225204.lean#L278-L282 (via LTS Wiki)
private lemma compPred {A B : Type} [Primcodable A] [Primcodable B]
    {p : B → Prop} (h : ComputablePred p) {f : A → B} (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun a => d (f a),hd.comp hf⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/mo-486445.R1.lean#L92-L100 (via LTS Wiki)
private theorem computable_union {A : Type} [Primcodable A] {p q : A → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun D => p D ∨ q D) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr ⟨fun D => f D || g D,
    (Primrec.or.to_comp : Computable₂ Bool.or).comp hf hg, ?_⟩
  funext D
  exact propext (by simp)

lemma finite_query {A J : Type} [Primcodable A] [Fintype J] (p : J → A → Prop)
    (h : ∀ j, ComputablePred (p j)) : ComputablePred (fun a => ∃ j, p j a) := by
  classical
  have aux (s : Finset J) : ComputablePred (fun a => ∃ j ∈ s, p j a) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const _, by simp⟩
    | @insert j s _ ih =>
      exact (computable_union (h j) ih).of_eq (fun a => by simp)
  exact (aux Finset.univ).of_eq (fun a => by simp)

/-- No computable predicate separates the zero and one outputs at input zero. -/
lemma diagonal (S : Code → Prop) (hs : ComputablePred S)
    (hz : ∀ e : Code, 0 ∈ e.eval 0 → S e)
    (ho : ∀ e : Code, 1 ∈ e.eval 0 → ¬ S e) : False := by
  obtain ⟨g,hg,rfl⟩ := ComputablePred.computable_iff.mp hs
  have hf : Computable (fun p : Code × ℕ => bif g p.1 then (1:ℕ) else 0) :=
    (hg.comp Computable.fst).cond (Computable.const _) (Computable.const _)
  have hf' : Partrec₂ (fun e : Code => fun _ : ℕ => Part.some (bif g e then (1:ℕ) else 0)) := hf
  obtain ⟨e,he⟩ := Code.fixed_point₂ hf'
  have he0 := congrFun he 0
  cases h : g e with
  | false =>
    have h0 : 0 ∈ e.eval 0 := by rw [he0]; simp [h]
    exact Bool.false_ne_true (h.symm.trans (hz e h0))
  | true =>
    have h1 : 1 ∈ e.eval 0 := by rw [he0]; simp [h]
    exact ho e h1 h

/-- Distinguishing every opposed pair with a finite menu of yes/no questions
suffices. No individual question has to recognize either of the two classes. -/
lemma finite_separation {I : Type} [Fintype I] (p : I → Code → Prop)
    (hp : ∀ i, ComputablePred (p i))
    (sep : ∀ a b : Code, 0 ∈ a.eval 0 → 1 ∈ b.eval 0 →
      ∃ i, ¬ (p i a ↔ p i b)) : False := by
  classical
  let J := {s : I → Bool // ∃ a : Code, 0 ∈ a.eval 0 ∧ ∀ i, s i = true ↔ p i a}
  let same (s : J) (a : Code) := ∀ i, s.val i = true ↔ p i a
  have cs (s : J) : ComputablePred (same s) := by
    have eq (i : I) : ComputablePred (fun a => s.val i = true ↔ p i a) := by
      cases h : s.val i with
      | false => exact (hp i).not.of_eq (fun a => by simp)
      | true => exact (hp i).of_eq (fun a => by simp)
    have miss := finite_query (fun i a => ¬ (s.val i = true ↔ p i a)) (fun i => (eq i).not)
    exact miss.not.of_eq (fun a => by simp [same])
  apply diagonal _ (finite_query same cs)
  · intro a ha
    have his (i : I) : decide (p i a) = true ↔ p i a := by simp
    exact ⟨⟨fun i => decide (p i a),a,ha,his⟩,his⟩
  · rintro b hb ⟨s,hb'⟩
    obtain ⟨a,ha,ha'⟩ := s.property
    obtain ⟨i,hi⟩ := sep a b ha hb
    exact hi ((ha' i).symm.trans (hb' i))

/-- The separating test may change at every finite stage. A recurring test
still separates the eventual outcomes because an observed visit persists. -/
lemma separate_limits {I : Type} [Fintype I] (A B : I → ℕ → Prop)
    (ma : ∀ i n k, n ≤ k → A i n → A i k)
    (mb : ∀ i n k, n ≤ k → B i n → B i k)
    (tests : ∀ b : ℕ, ∃ k, b ≤ k ∧ ∃ i, ¬ (A i k ↔ B i k)) :
    ∃ i, ¬ ((∃ k, A i k) ↔ ∃ k, B i k) := by
  have one (b : ℕ) : ∃ i, ∃ k, b ≤ k ∧ ¬ (A i k ↔ B i k) := by
    obtain ⟨k,hk,i,hi⟩ := tests b
    exact ⟨i,k,hk,hi⟩
  obtain ⟨i,hi⟩ := recurrent _ one
  refine ⟨i,?_⟩
  intro same
  by_cases a : ∃ k, A i k
  · obtain ⟨n,hn⟩ := same.mp a
    obtain ⟨m,hm⟩ := a
    obtain ⟨b,hb,k,hk,diff⟩ := hi (max n m)
    exact diff ⟨fun _ => mb i n k (by omega) hn, fun _ => ma i m k (by omega) hm⟩
  · obtain ⟨_,_,k,_,diff⟩ := hi 0
    exact diff ⟨fun ha => (a ⟨k,ha⟩).elim,fun hb => (a (same.mpr ⟨k,hb⟩)).elim⟩

/-- One row for each defined input port. The second coordinate of the output
port is the symbol written. The target state alone selects the displacement. -/
lemma compile_gate (g : Fin 3 × Fin 3 → Option (Fin 3 × Fin 3)) (dir : Fin 3 → Fin 3)
    (inj : ∀ i j o, g i = some o → g j = some o → i = j) :
    ∃ T : List Quint, Deterministic T ∧ Reversible T ∧ Size T 3 3 ∧
      ∀ r : Quint, r ∈ T ↔ ∃ i o, g i = some o ∧
        r = ⟨i.1.val, i.2.val, o.2.val, (dir o.1).val - (1:ℤ), o.1.val⟩ := by
  classical
  let make (i o : Fin 3 × Fin 3) : Quint :=
    ⟨i.1.val,i.2.val,o.2.val,(dir o.1).val - (1:ℤ),o.1.val⟩
  let T := (Finset.univ : Finset (Fin 3 × Fin 3)).toList.filterMap
    (fun i => (g i).map (make i))
  have mem (r : Quint) : r ∈ T ↔ ∃ i o, g i = some o ∧ r = make i o := by
    simp only [T, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
      true_and, Option.map_eq_some_iff]
    constructor
    · rintro ⟨i,o,ho,h⟩
      exact ⟨i,o,ho,h.symm⟩
    · rintro ⟨i,o,ho,h⟩
      exact ⟨i,o,ho,h.symm⟩
  refine ⟨T,?_,?_,?_,mem⟩
  · intro r hr s hs p a
    obtain ⟨i,o,hi,rfl⟩ := (mem r).mp hr
    obtain ⟨j,b,hj,rfl⟩ := (mem s).mp hs
    obtain rfl : i = j := Prod.ext (Fin.ext p) (Fin.ext a)
    obtain rfl : o = b := Option.some.inj (hi.symm.trans hj)
    rfl
  · intro r hr s hs ne p
    obtain ⟨i,o,hi,rfl⟩ := (mem r).mp hr
    obtain ⟨j,b,hj,rfl⟩ := (mem s).mp hs
    have he : o.1 = b.1 := Fin.ext p
    refine ⟨?_,?_⟩
    · simp only [make, he]
    · intro eq
      obtain rfl : o = b := Prod.ext he (Fin.ext eq)
      obtain rfl := inj i j o hi hj
      exact ne rfl
  · intro r hr
    obtain ⟨i,o,_,rfl⟩ := (mem r).mp hr
    refine ⟨i.1.isLt,o.1.isLt,i.2.isLt,o.2.isLt,?_⟩
    simp only [make]
    have h := (dir o.1).isLt
    omega

lemma tail_read (l : List ℕ) (n : ℕ) : l.tail.getD n 0 = l.getD (n+1) 0 := by
  cases l <;> simp

lemma head_read (l : List ℕ) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

lemma zipper (c : Input) (q t : ℕ) (d : Fin 3) :
    let r := c.2.1.tail
    let l := c.2.2
    let b : Input := if d.val = 0 then (q,l.headD 0 :: t :: r,l.tail)
      else if d.val = 1 then (q,t :: r,l) else (q,r,t :: l)
    b.1 = q ∧ ∀ j : ℤ, (start b).tape (j - (d.val - (1:ℤ))) =
      if j = 0 then t else (start c).tape j := by
  dsimp only
  have hd := d.isLt
  rcases show d.val = 0 ∨ d.val = 1 ∨ d.val = 2 by omega with h | h | h
  · simp only [h, ↓reduceIte, Nat.cast_zero, zero_sub, sub_neg_eq_add, true_and]
    intro j
    simp only [start]
    by_cases hj : j = 0
    · subst j
      simp
    by_cases hm : j = -1
    · subst j
      rw [head_read]
      simp
    by_cases hp : 0 ≤ j
    · rw [if_pos (by omega : 0 ≤ j+1), if_neg hj, if_pos hp]
      rw [show (j+1).toNat = (j.toNat - 1 + 1) + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ, tail_read]
      rw [show j.toNat - 1 + 1 = j.toNat by omega]
    · rw [if_neg (by omega : ¬0 ≤ j+1), if_neg hj, if_neg hp, tail_read]
      rw [show (-(j+1)-1).toNat + 1 = (-j-1).toNat by omega]
  · simp only [h, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, sub_self, sub_zero, true_and]
    intro j
    simp only [start]
    by_cases hj : j = 0
    · subst j
      simp
    rw [if_neg hj]
    by_cases hp : 0 ≤ j
    · rw [if_pos hp, if_pos hp, show j.toNat = (j.toNat - 1) + 1 by omega,
        List.getD_cons_succ, tail_read]
    · rw [if_neg hp, if_neg hp]
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat, true_and]
    intro j
    simp only [start, show (2:ℤ)-1 = 1 by norm_num]
    by_cases hj : j = 0
    · subst j
      simp
    by_cases hp : 0 ≤ j
    · rw [if_pos (by omega : 0 ≤ j-1), if_neg hj, if_pos hp, tail_read]
      rw [show (j-1).toNat + 1 = j.toNat by omega]
    · rw [if_neg (by omega : ¬0 ≤ j-1), if_neg hj, if_neg hp]
      rw [show (-(j-1)-1).toNat = (-j-1).toNat + 1 by omega, List.getD_cons_succ]

/-- Interpret the gate at a moving head. R describes a tape relative to its
current head, so translations and padding by blanks need no quotient. -/
lemma gate_equivalence (g : Fin 3 × Fin 3 → Option (Fin 3 × Fin 3)) (dir : Fin 3 → Fin 3)
    (inj : ∀ i j o, g i = some o → g j = some o → i = j)
    (step : Input → Option Input)
    (spec : ∀ c : Input, step c =
      (if h : c.1 < 3 ∧ c.2.1.headD 0 < 3 then g (⟨c.1,h.1⟩,⟨c.2.1.headD 0,h.2⟩)
       else none).map (fun o =>
        let q := o.1.val
        let t := o.2.val
        let r := c.2.1.tail
        let l := c.2.2
        if (dir o.1).val = 0 then (q,l.headD 0 :: t :: r,l.tail)
        else if (dir o.1).val = 1 then (q,t :: r,l) else (q,r,t :: l))) :
    ∃ T : List Quint, Deterministic T ∧ Reversible T ∧ Size T 3 3 ∧ ∀ c : Input,
      Halts T (start c) ↔ ∃ k, (fun o : Option Input => o.bind step)^[k] (some c) = none := by
  obtain ⟨T,det,rev,sz,mem⟩ := compile_gate g dir inj
  let R : ID → Input → Prop := fun a c =>
    a.st = c.1 ∧ ∀ i, a.tape i = (start c).tape (i - a.pos)
  have read (a : ID) (c : Input) (h : R a c) : a.tape a.pos = c.2.1.headD 0 := by
    rw [h.2 a.pos, sub_self, head_read]
    simp only [start, le_refl, ↓reduceIte, Int.toNat_zero]
  have done : ∀ a c, R a c → step c = none → ∀ b, ¬StepR T a b := by
    intro a c h he b hab
    obtain ⟨r,hr,rp,rs,_⟩ := hab
    obtain ⟨i,o,hi,rfl⟩ := (mem r).mp hr
    have hp : i.1.val = c.1 := rp.trans h.1
    have hs : i.2.val = c.2.1.headD 0 := rs.trans (read a c h)
    have hb : c.1 < 3 ∧ c.2.1.headD 0 < 3 := by rw [← hp, ← hs]; exact ⟨i.1.isLt,i.2.isLt⟩
    have eq : ((⟨c.1,hb.1⟩,⟨c.2.1.headD 0,hb.2⟩) : Fin 3 × Fin 3) = i :=
      Prod.ext (Fin.ext hp.symm) (Fin.ext hs.symm)
    rw [spec c, Option.map_eq_none_iff, dif_pos hb, eq, hi] at he
    contradiction
  have next : ∀ a c d, R a c → step c = some d → ∃ b, StepR T a b ∧ R b d := by
    intro a c d h he
    rw [spec c] at he
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp he
    split at ho
    next hb =>
      let i : Fin 3 × Fin 3 := (⟨c.1,hb.1⟩,⟨c.2.1.headD 0,hb.2⟩)
      let r : Quint := ⟨i.1.val,i.2.val,o.2.val,(dir o.1).val - (1:ℤ),o.1.val⟩
      let b : ID := ⟨o.1.val, a.pos + r.d, fun j => if j = a.pos then o.2.val else a.tape j⟩
      have hr : r ∈ T := (mem r).mpr ⟨i,o,ho,rfl⟩
      have z := zipper c o.1.val o.2.val (dir o.1)
      refine ⟨b,⟨r,hr,h.1.symm,(read a c h).symm,rfl⟩,z.1.symm,?_⟩
      intro j
      change (if j = a.pos then o.2.val else a.tape j) =
        (start _).tape (j - (a.pos + ((dir o.1).val - (1:ℤ))))
      rw [← sub_sub, z.2 (j-a.pos), h.2 j]
      simp only [sub_eq_zero]
    next => contradiction
  refine ⟨T,det,rev,sz,?_⟩
  intro c
  exact halting_transfer det R step done next (a := start c) (c := c)
    ⟨rfl,fun i => by simp only [start, sub_zero]⟩

lemma first_symbol {l : List ℕ} (h : ∀ x ∈ l, x < 3) : l.headD 0 < 3 := by
  cases l with
  | nil => exact Nat.zero_lt_succ _
  | cons a l => exact h a List.mem_cons_self

lemma shift_valid (c : Input) (o : Fin 3 × Fin 3) (d : Fin 3) (h : valid 3 3 c) :
    let r := c.2.1.tail
    let l := c.2.2
    valid 3 3 (if d.val = 0 then (o.1.val,l.headD 0 :: o.2.val :: r,l.tail)
      else if d.val = 1 then (o.1.val,o.2.val :: r,l) else (o.1.val,r,o.2.val :: l)) := by
  have hr (x) (hx : x ∈ c.2.1.tail) := h.2 x (List.mem_append_left _ (List.mem_of_mem_tail hx))
  have hl (x) (hx : x ∈ c.2.2) := h.2 x (List.mem_append_right _ hx)
  have hh := first_symbol hl
  have ht (x) (hx : x ∈ c.2.2.tail) := hl x (List.mem_of_mem_tail hx)
  dsimp only
  split
  · refine ⟨o.1.isLt,?_⟩
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with (rfl | rfl | he) | he
    · exact hh
    · exact o.2.isLt
    · exact hr _ he
    · exact ht _ he
  split
  · refine ⟨o.1.isLt,?_⟩
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with (rfl | he) | he
    · exact o.2.isLt
    · exact hr _ he
    · exact hl _ he
  · refine ⟨o.1.isLt,?_⟩
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with he | rfl | he
    · exact hr _ he
    · exact o.2.isLt
    · exact hl _ he

/-- Disable a single port. Its first visit ends the partial run, even
when the initial configuration already reads that port. -/
lemma first_visit (f : Input → Option Input) (walk : Input → Input) (atPort : Input → Prop)
    [DecidablePred atPort] (keep : ∀ c, valid 3 3 c → valid 3 3 (walk c))
    (cut : ∀ c, valid 3 3 c → f c = if atPort c then none else some (walk c))
    (c : Input) (hc : valid 3 3 c) :
    (∃ n, (fun a : Option Input => a.bind f)^[n] (some c) = none) ↔
      ∃ n, atPort (walk^[n] c) := by
  let F := fun a : Option Input => a.bind f
  constructor
  · rintro ⟨n,hn⟩
    induction n generalizing c with
    | zero => cases hn
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      change F^[n] (f c) = none at hn
      by_cases h : atPort c
      · exact ⟨0,h⟩
      rw [cut c hc,if_neg h] at hn
      obtain ⟨m,hm⟩ := ih (walk c) (keep c hc) hn
      exact ⟨m+1,by rw [Function.iterate_succ_apply]; exact hm⟩
  · rintro ⟨n,hn⟩
    induction n generalizing c with
    | zero => exact ⟨1,(cut c hc).trans (if_pos hn)⟩
    | succ n ih =>
      by_cases h : atPort c
      · exact ⟨1,(cut c hc).trans (if_pos h)⟩
      rw [Function.iterate_succ_apply] at hn
      obtain ⟨m,hm⟩ := ih (walk c) (keep c hc) hn
      refine ⟨m+1,?_⟩
      rw [Function.iterate_succ_apply]
      change F^[m] (f c) = none
      rw [cut c hc,if_neg h]
      exact hm

/-- A total permutation probe is realized by a reversible table with one
disabled pair. The modular reads are exact on the valid configurations. -/
lemma probe_machine (σ : Equiv.Perm (Fin 3 × Fin 3)) (p : Fin 3 × Fin 3)
    (d : Fin 3 → Fin 3) :
    let read (c : Input) := (Fin.ofNat 3 c.1,Fin.ofNat 3 (c.2.1.headD 0))
    let walk (c : Input) : Input :=
      let o := σ (read c)
      let q := o.1.val
      let t := o.2.val
      let r := c.2.1.tail
      let l := c.2.2
      if (d o.1).val = 0 then (q,l.headD 0 :: t :: r,l.tail)
      else if (d o.1).val = 1 then (q,t :: r,l) else (q,r,t :: l)
    ∃ T : List Quint, Deterministic T ∧ Reversible T ∧ Size T 3 3 ∧ ∀ c,
      valid 3 3 c → (Halts T (start c) ↔ ∃ n : ℕ, read (walk^[n] c) = p) := by
  intro read walk
  let g (i : Fin 3 × Fin 3) := if i = p then none else some (σ i)
  let move (c : Input) (o : Fin 3 × Fin 3) : Input :=
    let q := o.1.val
    let t := o.2.val
    let r := c.2.1.tail
    let l := c.2.2
    if (d o.1).val = 0 then (q,l.headD 0 :: t :: r,l.tail)
    else if (d o.1).val = 1 then (q,t :: r,l) else (q,r,t :: l)
  let step (c : Input) :=
    (if h : c.1 < 3 ∧ c.2.1.headD 0 < 3 then g (⟨c.1,h.1⟩,⟨c.2.1.headD 0,h.2⟩)
     else none).map (move c)
  have inj : ∀ i j o, g i = some o → g j = some o → i = j := by
    intro i j o hi hj
    unfold g at hi hj
    split at hi
    · contradiction
    split at hj
    · contradiction
    exact σ.injective (Option.some.inj (hi.trans hj.symm))
  obtain ⟨T,det,rev,sz,run⟩ := gate_equivalence g d inj step (fun _ => rfl)
  have keep (c : Input) (hc : valid 3 3 c) : valid 3 3 (walk c) :=
    shift_valid c (σ (read c)) (d (σ (read c)).1) hc
  have cut (c : Input) (hc : valid 3 3 c) :
      step c = if read c = p then none else some (walk c) := by
    have hv : c.1 < 3 ∧ c.2.1.headD 0 < 3 :=
      ⟨hc.1,first_symbol (fun x hx => hc.2 x (List.mem_append_left _ hx))⟩
    have eq : ((⟨c.1,hv.1⟩,⟨c.2.1.headD 0,hv.2⟩) : Fin 3 × Fin 3) = read c :=
      Prod.ext (Fin.ext (Nat.mod_eq_of_lt hv.1).symm) (Fin.ext (Nat.mod_eq_of_lt hv.2).symm)
    unfold step
    rw [dif_pos hv,eq]
    unfold g
    split <;> rfl
  refine ⟨T,det,rev,sz,?_⟩
  intro c hc
  exact (run c).trans (first_visit step walk (fun a => read a = p) keep cut c hc)

/-- Compile the two possible bit outputs to two halting searches in one
fixed cyclic tag program. Under Yokoyama, arXiv:2611.00153v2, Definition 5,
phase zero is the stop appendant. P stores phases one through P.length. -/
def H1 : Prop :=
  ∃ P : List (List Bool), ∃ f : Code → List Bool × List Bool, Computable f ∧
    let tag : ℕ × List Bool → Option (ℕ × List Bool) := fun s =>
      match s.2 with
      | [] => none
      | b :: w => if b = true ∧ s.1 = 0 then none else
          some ((s.1+1) % (P.length+1), if b then w ++ P.getD (s.1-1) [] else w)
    let stop (w : List Bool) := ∃ t : ℕ,
      (fun a : Option (ℕ × List Bool) => a.bind tag)^[t] (some (0,w)) = none
    ∀ e : Code, (0 ∈ e.eval 0 ↔ stop (f e).1) ∧ (1 ∈ e.eval 0 ↔ stop (f e).2)

/-- Finite separation tests. Fix finitely many computable encodings per
program. On bounded pairs of words, use two sufficiently large horizons.
Compare pairs where just the first word has stopped to those where just
the second has stopped. Each comparison may choose a different encoding,
permutation of the nine ports, distinguished port and direction map.
One finite orbit visits the port and the other does not. The choice
and the visiting side may change at every comparison. Directions are
indexed from zero in the order left, stationary and right. -/
def H2 : Prop :=
  ∀ P : List (List Bool),
    let tag : ℕ × List Bool → Option (ℕ × List Bool) := fun s =>
      match s.2 with
      | [] => none
      | b :: w => if b = true ∧ s.1 = 0 then none else
          some ((s.1+1) % (P.length+1), if b then w ++ P.getD (s.1-1) [] else w)
    let stop (n : ℕ) (w : List Bool) :=
      (fun a : Option (ℕ × List Bool) => a.bind tag)^[n] (some (0,w)) = none
    let W := List Bool × List Bool
    let V := Fin 3 × Fin 3
    ∃ u : ℕ, ∃ enc : Fin u → W → Input, (∀ j, Computable (enc j)) ∧
      (∀ j w, valid 3 3 (enc j w)) ∧ ∀ m : ℕ, ∃ n k : ℕ, m ≤ n ∧ m ≤ k ∧
      ∀ x y : W, x.1.length + x.2.length ≤ m → y.1.length + y.2.length ≤ m →
      stop n x.1 → ¬ stop n x.2 → ¬ stop n y.1 → stop n y.2 →
      ∃ j : Fin u, ∃ σ : Equiv.Perm V, ∃ p : V, ∃ d : Fin 3 → Fin 3,
        let read (c : Input) := (Fin.ofNat 3 c.1,Fin.ofNat 3 (c.2.1.headD 0))
        let walk (c : Input) : Input :=
          let o := σ (read c)
          let q := o.1.val
          let t := o.2.val
          let r := c.2.1.tail
          let l := c.2.2
          if (d o.1).val = 0 then (q,l.headD 0 :: t :: r,l.tail)
          else if (d o.1).val = 1 then (q,t :: r,l) else (q,r,t :: l)
        let test (w : W) := ∃ t < k, read (walk^[t] (enc j w)) = p
        ¬ (test x ↔ test y)

theorem main : H1 → H2 → type_of% @OMA.S_reversible_3_states_3_symbols.main := by
  intro h1 h2
  obtain ⟨P,f,hf,hcode⟩ := h1
  obtain ⟨u,enc,henc,hv,tests⟩ := h2 P
  let tag : ℕ × List Bool → Option (ℕ × List Bool) := fun s =>
    match s.2 with
    | [] => none
    | b :: w => if b = true ∧ s.1 = 0 then none else
        some ((s.1+1) % (P.length+1), if b then w ++ P.getD (s.1-1) [] else w)
  let src := fun a : Option (ℕ × List Bool) => a.bind tag
  let V := Fin 3 × Fin 3
  let I := Fin u × Equiv.Perm V × V × (Fin 3 → Fin 3)
  let read (c : Input) := (Fin.ofNat 3 c.1,Fin.ofNat 3 (c.2.1.headD 0))
  let walk (i : I) (c : Input) : Input :=
    let o := i.2.1 (read c)
    let q := o.1.val
    let t := o.2.val
    let r := c.2.1.tail
    let l := c.2.2
    if (i.2.2.2 o.1).val = 0 then (q,l.headD 0 :: t :: r,l.tail)
    else if (i.2.2.2 o.1).val = 1 then (q,t :: r,l) else (q,r,t :: l)
  let seen (e : Code) (i : I) (k : ℕ) :=
    ∃ t < k, read ((walk i)^[t] (enc i.1 (f e))) = i.2.2.1
  have mono (e : Code) (i : I) (n k : ℕ) (h : n ≤ k) : seen e i n → seen e i k := by
    rintro ⟨t,ht,he⟩
    exact ⟨t,ht.trans_le h,he⟩
  by_contra no
  apply finite_separation (fun i e => ∃ k, seen e i k)
  · intro i
    obtain ⟨T,det,rev,sz,run⟩ := probe_machine i.2.1 i.2.2.1 i.2.2.2
    have dec : ComputablePred (fun c => valid 3 3 c ∧ Halts T (start c)) := by
      by_contra hd
      exact no ⟨T,det,rev,sz,hd⟩
    apply (compPred dec ((henc i.1).comp hf)).of_eq
    intro e
    rw [and_iff_right (hv i.1 _),run _ (hv i.1 _)]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t+1,t,Nat.lt_succ_self t,ht⟩
    · rintro ⟨_,t,_,ht⟩
      exact ⟨t,ht⟩
  · intro a b ha hb
    apply separate_limits (seen a) (seen b) (mono a) (mono b)
    intro bound
    obtain ⟨s,hs⟩ := (hcode a).1.mp ha
    obtain ⟨t,ht⟩ := (hcode b).2.mp hb
    let m := bound + s + t + (f a).1.length + (f a).2.length +
      (f b).1.length + (f b).2.length
    obtain ⟨n,k,hn,hk,h⟩ := tests m
    have x : src^[n] (some (0,(f a).1)) = none :=
      stop_mono (F := src) rfl hs (show s ≤ n by unfold m at hn; omega)
    have y : src^[n] (some (0,(f b).2)) = none :=
      stop_mono (F := src) rfl ht (show t ≤ n by unfold m at hn; omega)
    have ax : ¬ src^[n] (some (0,(f a).2)) = none := fun z =>
      Nat.zero_ne_one (Part.mem_unique ha ((hcode a).2.mpr ⟨n,z⟩))
    have by0 : ¬ src^[n] (some (0,(f b).1)) = none := fun z =>
      Nat.zero_ne_one (Part.mem_unique ((hcode b).1.mpr ⟨n,z⟩) hb)
    obtain ⟨j,σ,p,d,hsep⟩ := h (f a) (f b) (by unfold m; omega) (by unfold m; omega) x ax by0 y
    exact ⟨k,by unfold m at hk; omega, (j,σ,p,d),hsep⟩

end OMA.R_reversible_3_states_3_symbols_R1
