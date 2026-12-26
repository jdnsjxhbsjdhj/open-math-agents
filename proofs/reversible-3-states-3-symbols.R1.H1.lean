import OMAReductions.R_reversible_3_states_3_symbols_R1
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Universal cyclic tag compilation for reversible 3-state 3-symbol machines

We prove `OMA.R_reversible_3_states_3_symbols_R1.H1` in three modular stages:

1. Build a fixed `Partrec` evaluator `univPart` that searches for `y ∈ e.eval 0`
   on input `Nat.pair (Encodable.encode e) y`, and compile it through Mathlib's
   `Partrec → ToPartrec.Code → PartrecToTM2 → TM2to1 → TM1to1 → TM1to0` pipeline to a
   single finite-state 2-symbol Post Turing machine (`TM0` over `Bool` on `Fin Q`).
2. Simulate any finite-state `Bool`-alphabet `TM0` by a 2-tag system over a finite
   alphabet `Fin K` (with halt symbol `0 : Fin K`), encoding the left and right halves
   of the tape as natural numbers `(L, R)` via `ListBlank Bool → ℕ` and implementing
   head writes and binary shifts via Cocke–Minsky parity-frame doubling/halving.
3. Compile the 2-tag system into a single cyclic tag program `P` of length `2 * K - 1`
   with stop phase `0` (one-hot symbol encoding), and verify primitive recursiveness
   (hence computability) of the resulting compiler `f : Code → List Bool × List Bool`.
-/

namespace Rev33H1

open Turing StateTransition Relation
open Nat.Partrec (Code)

section CyclicTag

/-- One step of the cyclic tag system from `H1`, with stop phase `0`. -/
def tagStep (P : List (List Bool)) (s : ℕ × List Bool) : Option (ℕ × List Bool) :=
  match s.2 with
  | [] => none
  | b :: w =>
      if b = true ∧ s.1 = 0 then none
      else some ((s.1 + 1) % (P.length + 1), if b then w ++ P.getD (s.1 - 1) [] else w)

/-- Halting predicate from `H1`. -/
def tagStop (P : List (List Bool)) (w : List Bool) : Prop :=
  ∃ t : ℕ, (fun a : Option (ℕ × List Bool) => a.bind (tagStep P))^[t] (some (0, w)) = none

lemma reaches₁_trans_reaches {α : Type} {f : α → Option α} {a b c : α}
    (h1 : StateTransition.Reaches₁ f a b) (h2 : StateTransition.Reaches f b c) :
    StateTransition.Reaches₁ f a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact ih.tail hs

lemma reaches_trans_reaches₁ {α : Type} {f : α → Option α} {a b c : α}
    (h1 : StateTransition.Reaches f a b) (h2 : StateTransition.Reaches₁ f b c) :
    StateTransition.Reaches₁ f a c := by
  induction h1 using ReflTransGen.head_induction_on with
  | refl => exact h2
  | head hs _ ih => exact TransGen.head hs ih

lemma iter_bind_eq_none_iff {α : Type} (step : α → Option α) (s : α) :
    (∃ t : ℕ, (fun a : Option α => a.bind step)^[t] (some s) = none) ↔
      (StateTransition.eval step s).Dom := by
  let F : Option α → Option α := fun a => a.bind step
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing s with
    | zero => cases ht
    | succ t ih =>
      rw [Function.iterate_succ_apply] at ht
      change F^[t] (step s) = none at ht
      cases hs : step s with
      | none =>
        exact Part.dom_iff_mem.2 ⟨s, StateTransition.mem_eval.2 ⟨ReflTransGen.refl, hs⟩⟩
      | some s' =>
        rw [hs] at ht
        obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 (ih s' ht)
        obtain ⟨hreach, hterm⟩ := StateTransition.mem_eval.1 hb
        exact Part.dom_iff_mem.2 ⟨b, StateTransition.mem_eval.2 ⟨ReflTransGen.head hs hreach, hterm⟩⟩
  · intro hdom
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨hreach, hterm⟩ := StateTransition.mem_eval.1 hb
    clear hdom hb
    induction hreach using ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨1, ?_⟩
      simpa [F] using hterm
    | @head a c hac _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      change F^[t] (step a) = none
      rw [show step a = some c from hac]
      exact ht

lemma tagStop_iff_eval_dom (P : List (List Bool)) (w : List Bool) :
    tagStop P w ↔ (StateTransition.eval (tagStep P) (0, w)).Dom :=
  iter_bind_eq_none_iff (tagStep P) (0, w)

/-- One-hot bit encoding of a 2-tag symbol in `Fin K`. -/
def encSym {K : ℕ} (x : Fin K) : List Bool :=
  List.ofFn fun i : Fin K => decide (i = x)

/-- Encoding of a 2-tag word over `Fin K` as a bitstring. -/
def encWord {K : ℕ} (w : List (Fin K)) : List Bool :=
  w.flatMap encSym

@[simp] lemma encWord_nil {K : ℕ} : encWord ([] : List (Fin K)) = [] := rfl

@[simp] lemma encWord_cons {K : ℕ} (x : Fin K) (w : List (Fin K)) :
    encWord (x :: w) = encSym x ++ encWord w := rfl

@[simp] lemma encWord_append {K : ℕ} (u v : List (Fin K)) :
    encWord (u ++ v) = encWord u ++ encWord v :=
  List.flatMap_append

lemma encSym_length {K : ℕ} (x : Fin K) : (encSym x).length = K := by
  simp [encSym]

/-- 2-tag step function over `Fin K`, halting when length < 2 or front symbol is `0`. -/
def tag2Step {K : ℕ} (prod : Fin K → List (Fin K)) : List (Fin K) → Option (List (Fin K))
  | x :: _ :: rest => if x.val = 0 then none else some (rest ++ prod x)
  | _ => none

/-- Cyclic tag program of length `2 * K - 1` simulating a 2-tag system over `Fin K`. -/
def mkCyclicProg {K : ℕ} (prod : Fin K → List (Fin K)) : List (List Bool) :=
  (List.ofFn fun i : Fin (K - 1) => encWord (prod ⟨i.val + 1, by omega⟩)) ++
    List.replicate K []

lemma mkCyclicProg_length {K : ℕ} (hK : 1 ≤ K) (prod : Fin K → List (Fin K)) :
    (mkCyclicProg prod).length + 1 = 2 * K := by
  simp only [mkCyclicProg, List.length_append, List.length_ofFn, List.length_replicate]
  omega

lemma mkCyclicProg_getD_lt {K : ℕ} (prod : Fin K → List (Fin K))
    (x : Fin K) (hx : x.val ≠ 0) :
    (mkCyclicProg prod).getD (x.val - 1) [] = encWord (prod x) := by
  unfold mkCyclicProg
  have hi : x.val - 1 < K - 1 := by omega
  have hlen : (List.ofFn fun i : Fin (K - 1) => encWord (prod ⟨i.val + 1, by omega⟩)).length = K - 1 := by
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  rw [List.getElem?_ofFn]
  simp only [hi, ↓reduceDIte, Option.getD_some]
  congr 2
  apply Fin.ext
  dsimp
  omega

lemma mkCyclicProg_getD_ge {K : ℕ} (hK : 1 ≤ K) (prod : Fin K → List (Fin K))
    (p : ℕ) (hp1 : K ≤ p) (hp2 : p < 2 * K) :
    (mkCyclicProg prod).getD (p - 1) [] = [] := by
  unfold mkCyclicProg
  have hlen : (List.ofFn fun i : Fin (K - 1) => encWord (prod ⟨i.val + 1, by omega⟩)).length = K - 1 := by
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  rw [hlen, List.getElem?_replicate]
  have hlt : p - 1 - (K - 1) < K := by omega
  simp [hlt]

lemma encSym_zero_head {K : ℕ} (x : Fin K) (hx : x.val = 0) :
    ∃ rest, encSym x = true :: rest := by
  have hK : 0 < K := x.pos
  cases K with
  | zero => omega
  | succ n =>
    refine ⟨List.ofFn (fun i : Fin n => decide (i.succ = x)), ?_⟩
    unfold encSym
    rw [List.ofFn_succ]
    have h0 : (0 : Fin (n + 1)) = x := Fin.ext hx.symm
    simp [h0]

lemma tagStep_halt_of_zero {K : ℕ} (prod : Fin K → List (Fin K))
    (x : Fin K) (hx : x.val = 0) (w : List (Fin K)) :
    tagStep (mkCyclicProg prod) (0, encWord (x :: w)) = none := by
  obtain ⟨rest, hrest⟩ := encSym_zero_head x hx
  simp [encWord_cons, hrest, tagStep]

/-- Running `tagStep` through the `m` remaining bits of `encSym x` from phase `p = K - m`. -/
lemma tagStep_read_sym {K : ℕ} (hK : 1 ≤ K) (prod : Fin K → List (Fin K))
    (x : Fin K) (hx : x.val ≠ 0) :
    ∀ (m : ℕ), m ≤ K → ∀ (tail : List Bool),
      StateTransition.Reaches (tagStep (mkCyclicProg prod))
        (K - m, (List.ofFn fun i : Fin m => decide (K - m + i.val = x.val)) ++ tail)
        (K, tail ++ if K - m ≤ x.val then encWord (prod x) else []) := by
  intro m
  induction m with
  | zero =>
    intro _ tail
    have hnot : ¬ K ≤ x.val := by omega
    simp only [Nat.sub_zero, List.ofFn_zero, List.nil_append, hnot, ↓reduceIte, List.append_nil]
    exact ReflTransGen.refl
  | succ m ih =>
    intro hm tail
    let P := mkCyclicProg prod
    have hPlen : P.length + 1 = 2 * K := mkCyclicProg_length hK prod
    have hphase_lt : K - (m + 1) + 1 < 2 * K := by omega
    have hnext_phase : (K - (m + 1) + 1) % (P.length + 1) = K - m := by
      rw [hPlen, Nat.mod_eq_of_lt hphase_lt]
      omega
    have hsuf :
        (List.ofFn fun i : Fin (m + 1) => decide (K - (m + 1) + i.val = x.val)) =
          decide (K - (m + 1) = x.val) ::
            (List.ofFn fun i : Fin m => decide (K - m + i.val = x.val)) := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ, List.cons.injEq, true_and]
      congr 1
      funext i
      have hidx : K - (m + 1) + (i.val + 1) = K - m + i.val := by omega
      simp only [hidx]
    rw [hsuf, List.cons_append]
    by_cases heq : K - (m + 1) = x.val
    · have hnext_x : (x.val + 1) % (P.length + 1) = K - m := by
        rw [← heq]; exact hnext_phase
      have hget : P.getD (x.val - 1) [] = encWord (prod x) :=
        mkCyclicProg_getD_lt prod x hx
      have hstep : tagStep P (K - (m + 1), decide (K - (m + 1) = x.val) ::
          ((List.ofFn fun i : Fin m => decide (K - m + i.val = x.val)) ++ tail)) =
          some (K - m, (List.ofFn fun i : Fin m => decide (K - m + i.val = x.val)) ++
            (tail ++ encWord (prod x))) := by
        unfold tagStep
        simp only [heq, decide_true, hx, and_false, ↓reduceIte, hnext_x, hget, List.append_assoc]
      have hrec := ih (by omega) (tail ++ encWord (prod x))
      have hnot_le : ¬ K - m ≤ x.val := by omega
      have hle : K - (m + 1) ≤ x.val := by omega
      simp only [hnot_le, ↓reduceIte, List.append_nil] at hrec
      simp only [hle, ↓reduceIte]
      exact ReflTransGen.head hstep hrec
    · have hstep : tagStep P (K - (m + 1), decide (K - (m + 1) = x.val) ::
          ((List.ofFn fun i : Fin m => decide (K - m + i.val = x.val)) ++ tail)) =
          some (K - m, (List.ofFn fun i : Fin m => decide (K - m + i.val = x.val)) ++ tail) := by
        unfold tagStep
        simp only [heq, decide_false, Bool.false_eq_true, false_and, ↓reduceIte, hnext_phase]
      have hrec := ih (by omega) tail
      have hiff : (K - m ≤ x.val) ↔ (K - (m + 1) ≤ x.val) := by omega
      simp only [hiff] at hrec
      exact ReflTransGen.head hstep hrec

lemma tagStep_discard_aux {K : ℕ} (hK : 1 ≤ K) (prod : Fin K → List (Fin K)) :
    ∀ (l tail : List Bool) (p : ℕ), K ≤ p → p + l.length < 2 * K →
      StateTransition.Reaches (tagStep (mkCyclicProg prod))
        (p, l ++ tail)
        (p + l.length, tail) := by
  intro l
  induction l with
  | nil =>
    intro tail p _ _
    simp only [List.nil_append, List.length_nil, add_zero]
    exact ReflTransGen.refl
  | cons b l ih =>
    intro tail p hp1 hp2
    let P := mkCyclicProg prod
    have hPlen : P.length + 1 = 2 * K := mkCyclicProg_length hK prod
    have hp_lt : p < 2 * K := by simp only [List.length_cons] at hp2; omega
    have hp_ne : p ≠ 0 := by omega
    have hget : P.getD (p - 1) [] = [] := mkCyclicProg_getD_ge hK prod p hp1 hp_lt
    have hmod : (p + 1) % (P.length + 1) = p + 1 := by
      rw [hPlen, Nat.mod_eq_of_lt]
      simp only [List.length_cons] at hp2
      omega
    have hstep : tagStep P (p, b :: (l ++ tail)) = some (p + 1, l ++ tail) := by
      unfold tagStep
      simp only [hp_ne, and_false, ↓reduceIte, hmod, hget, List.append_nil]
      cases b <;> rfl
    have hrec := ih tail (p + 1) (by omega) (by simp only [List.length_cons] at hp2; omega)
    rw [show p + 1 + l.length = p + (b :: l).length by simp; omega] at hrec
    exact ReflTransGen.head hstep hrec

lemma tagStep_discard_full {K : ℕ} (hK : 1 ≤ K) (prod : Fin K → List (Fin K))
    (l tail : List Bool) (hl : l.length = K) :
    StateTransition.Reaches₁ (tagStep (mkCyclicProg prod))
      (K, l ++ tail)
      (0, tail) := by
  have hne : l ≠ [] := by intro h; subst h; simp at hl; omega
  have hrev_ne : l.reverse ≠ [] := by simpa using hne
  cases hrev : l.reverse with
  | nil => exact (hrev_ne hrev).elim
  | cons b r =>
    have hl_eq : l = r.reverse ++ [b] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_reverse, List.reverse_cons] using this
    let l₀ := r.reverse
    have hl₀ : l₀.length = K - 1 := by
      have hlen : l.length = r.reverse.length + 1 := by rw [hl_eq]; simp
      dsimp only [l₀]
      omega
    rw [hl_eq, List.append_assoc, List.singleton_append]
    have h1 := tagStep_discard_aux hK prod l₀ (b :: tail) K le_rfl (by omega)
    have hlast_p : K + l₀.length = 2 * K - 1 := by omega
    rw [hlast_p] at h1
    let P := mkCyclicProg prod
    have hPlen : P.length + 1 = 2 * K := mkCyclicProg_length hK prod
    have hget : P.getD (2 * K - 1 - 1) [] = [] :=
      mkCyclicProg_getD_ge hK prod (2 * K - 1) (by omega) (by omega)
    have hmod : (2 * K - 1 + 1) % (P.length + 1) = 0 := by
      rw [hPlen, show 2 * K - 1 + 1 = 2 * K by omega, Nat.mod_self]
    have hne0 : 2 * K - 1 ≠ 0 := by omega
    have hstep : tagStep P (2 * K - 1, b :: tail) = some (0, tail) := by
      unfold tagStep
      simp only [hne0, and_false, ↓reduceIte, hmod, hget, List.append_nil]
      cases b <;> rfl
    exact reaches_trans_reaches₁ h1 (TransGen.single hstep)

lemma cyclic_step_of_tag2 {K : ℕ} (hK : 1 ≤ K) (prod : Fin K → List (Fin K))
    {w w' : List (Fin K)} (h : tag2Step prod w = some w') :
    StateTransition.Reaches₁ (tagStep (mkCyclicProg prod)) (0, encWord w) (0, encWord w') := by
  cases w with
  | nil => simp [tag2Step] at h
  | cons x rest1 =>
    cases rest1 with
    | nil => simp [tag2Step] at h
    | cons y rest =>
      simp only [tag2Step] at h
      by_cases hx : x.val = 0
      · simp [hx] at h
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hread := tagStep_read_sym hK prod x hx K le_rfl (encWord (y :: rest))
        have henc : (List.ofFn fun i : Fin K => decide (0 + i.val = x.val)) = encSym x := by
          unfold encSym
          congr 1
          funext i
          simp [Fin.ext_iff]
        simp only [Nat.sub_self, henc, Nat.zero_le, ↓reduceIte] at hread
        have h1 : StateTransition.Reaches (tagStep (mkCyclicProg prod))
            (0, encWord (x :: y :: rest))
            (K, encSym y ++ encWord (rest ++ prod x)) := by
          simpa only [encWord_cons, encWord_append, List.append_assoc] using hread
        have h2 := tagStep_discard_full hK prod (encSym y) (encWord (rest ++ prod x)) (encSym_length y)
        exact reaches_trans_reaches₁ h1 h2

lemma cyclic_reaches₁_of_tag2 {K : ℕ} (hK : 1 ≤ K) (prod : Fin K → List (Fin K))
    {w w' : List (Fin K)} (h : StateTransition.Reaches₁ (tag2Step prod) w w') :
    StateTransition.Reaches₁ (tagStep (mkCyclicProg prod)) (0, encWord w) (0, encWord w') := by
  induction h with
  | single hstep => exact cyclic_step_of_tag2 hK prod hstep
  | tail _ hstep ih => exact ih.trans (cyclic_step_of_tag2 hK prod hstep)

end CyclicTag

section TwoTagSim

/-- Encode a bitstring as a natural number (LSB first). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

lemma bitsToNat_append_replicate_false (l : List Bool) (i : ℕ) :
    bitsToNat (l ++ List.replicate i false) = bitsToNat l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ, bitsToNat, ih]
  | cons b l ih =>
    simp [bitsToNat, ih]

/-- Natural-number encoding of a `ListBlank Bool`. -/
def listBlankToNat (L : ListBlank Bool) : ℕ :=
  Quotient.liftOn L bitsToNat (by
    rintro l₁ l₂ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (bitsToNat_append_replicate_false l₁ i).symm
    · exact bitsToNat_append_replicate_false l₂ i)

@[simp] lemma listBlankToNat_mk (l : List Bool) :
    listBlankToNat (ListBlank.mk l) = bitsToNat l := rfl

@[simp] lemma listBlankToNat_cons (b : Bool) (L : ListBlank Bool) :
    listBlankToNat (L.cons b) = (if b then 1 else 0) + 2 * listBlankToNat L := by
  refine L.induction_on fun l => ?_
  simp [ListBlank.cons_mk, bitsToNat]

lemma listBlank_head_eq (L : ListBlank Bool) :
    L.head = decide (listBlankToNat L % 2 = 1) := by
  obtain ⟨b, L', rfl⟩ := L.exists_cons
  rw [ListBlank.head_cons, listBlankToNat_cons]
  cases b <;> simp

lemma listBlankToNat_tail (L : ListBlank Bool) :
    listBlankToNat L.tail = listBlankToNat L / 2 := by
  obtain ⟨b, L', rfl⟩ := L.exists_cons
  rw [ListBlank.tail_cons, listBlankToNat_cons]
  cases b
  · simp
  · simp; omega

/-- Abstract register-machine operations corresponding to one `TM0` step. -/
inductive TMOp (Q : ℕ)
  | halt
  | jump (s' : Fin Q × Bool)
  | shiftR (bit : Bool) (q' : Fin Q)
  | shiftL (bit : Bool) (q' : Fin Q)

def opOfTM0 {Q : ℕ} (stepTM : Fin Q → Bool → Option (Fin Q × TM0.Stmt Bool))
    (s : Fin Q × Bool) : TMOp Q :=
  match stepTM s.1 s.2 with
  | none => TMOp.halt
  | some (q', TM0.Stmt.write b') => TMOp.jump (q', b')
  | some (q', TM0.Stmt.move Dir.right) => TMOp.shiftR s.2 q'
  | some (q', TM0.Stmt.move Dir.left) => TMOp.shiftL s.2 q'

/-- Register configuration `(state, L, R)`. -/
abbrev RegCfg (Q : ℕ) := (Fin Q × Bool) × ℕ × ℕ

def regStep {Q : ℕ} (op : Fin Q × Bool → TMOp Q) : RegCfg Q → Option (RegCfg Q)
  | (s, L, R) =>
      match op s with
      | TMOp.halt => none
      | TMOp.jump s' => some (s', L, R)
      | TMOp.shiftR bit q' =>
          some ((q', decide (R % 2 = 1)), (if bit then 1 else 0) + 2 * L, R / 2)
      | TMOp.shiftL bit q' =>
          some ((q', decide (L % 2 = 1)), L / 2, (if bit then 1 else 0) + 2 * R)

/-- `TM0` step function restricted to `Fin Q`. -/
def finTM0Step {Q : ℕ} (stepTM : Fin Q → Bool → Option (Fin Q × TM0.Stmt Bool))
    (c : Fin Q × Tape Bool) : Option (Fin Q × Tape Bool) :=
  (stepTM c.1 c.2.head).map fun p =>
    match p.2 with
    | TM0.Stmt.move d => (p.1, c.2.move d)
    | TM0.Stmt.write b => (p.1, c.2.write b)

def regCfgOf {Q : ℕ} (c : Fin Q × Tape Bool) : RegCfg Q :=
  ((c.1, c.2.head), listBlankToNat c.2.left, listBlankToNat c.2.right)

lemma finTM0_respects_reg {Q : ℕ} (stepTM : Fin Q → Bool → Option (Fin Q × TM0.Stmt Bool)) :
    StateTransition.Respects (finTM0Step stepTM) (regStep (opOfTM0 stepTM))
      (fun c r => regCfgOf c = r) := by
  intro c r hr
  subst hr
  rcases c with ⟨q, ⟨hd, L, R⟩⟩
  dsimp only [finTM0Step]
  cases h : stepTM q hd with
  | none =>
    simp [regStep, opOfTM0, regCfgOf, h]
  | some p =>
    rcases p with ⟨q', st⟩
    cases st with
    | write b' =>
      simp only [Option.map_some]
      refine ⟨_, rfl, TransGen.single ?_⟩
      simp [regStep, opOfTM0, regCfgOf, h, Tape.write]
    | move d =>
      cases d with
      | left =>
        simp only [Option.map_some]
        refine ⟨_, rfl, TransGen.single ?_⟩
        simp only [regStep, opOfTM0, regCfgOf, h, Tape.move, listBlank_head_eq,
          listBlankToNat_tail, listBlankToNat_cons, Option.mem_def, Option.some.injEq,
          Prod.mk.injEq, and_true, true_and]
        by_cases hpar : listBlankToNat L % 2 = 1 <;> simp [hpar]
      | right =>
        simp only [Option.map_some]
        refine ⟨_, rfl, TransGen.single ?_⟩
        simp only [regStep, opOfTM0, regCfgOf, h, Tape.move, listBlank_head_eq,
          listBlankToNat_tail, listBlankToNat_cons, Option.mem_def, Option.some.injEq,
          Prod.mk.injEq, and_true, true_and]
        by_cases hpar : listBlankToNat R % 2 = 1 <;> simp [hpar]

/-- 2-tag alphabet for simulating `regStep` over state type `S = Fin Q × Bool`. -/
inductive Sym (S : Type)
  | halt
  | pad
  | A (s : S)
  | a (s : S)
  | B (s : S)
  | b (s : S)
  | C (s : S)
  | Cp (s : S)
  | c (s : S)
  | cp (s : S)
  | D (s : S)
  | Dp (s : S)
  | d0 (s : S)
  | d (s : S)
  | E (s : S)
  | Ep (s : S)
  | e (s : S)
  | ep (s : S)
  | F (s : S)
  | Fp (s : S)
  | f (s : S)
  | fp (s : S)
  | A1 (s : S)
  | a1 (s : S)
  | B2 (s : S)
  | b2 (s : S)
  deriving DecidableEq

/-- Explicit bijection `Sym S ≃ Option (Option (Fin 24 × S))` proving `Fintype (Sym S)`. -/
def symToSum (S : Type) : Sym S ≃ Unit ⊕ Unit ⊕ (Fin 24 × S) where
  toFun
    | .halt => Sum.inl ()
    | .pad => Sum.inr (Sum.inl ())
    | .A s => Sum.inr (Sum.inr (0, s))
    | .a s => Sum.inr (Sum.inr (1, s))
    | .B s => Sum.inr (Sum.inr (2, s))
    | .b s => Sum.inr (Sum.inr (3, s))
    | .C s => Sum.inr (Sum.inr (4, s))
    | .Cp s => Sum.inr (Sum.inr (5, s))
    | .c s => Sum.inr (Sum.inr (6, s))
    | .cp s => Sum.inr (Sum.inr (7, s))
    | .D s => Sum.inr (Sum.inr (8, s))
    | .Dp s => Sum.inr (Sum.inr (9, s))
    | .d0 s => Sum.inr (Sum.inr (10, s))
    | .d s => Sum.inr (Sum.inr (11, s))
    | .E s => Sum.inr (Sum.inr (12, s))
    | .Ep s => Sum.inr (Sum.inr (13, s))
    | .e s => Sum.inr (Sum.inr (14, s))
    | .ep s => Sum.inr (Sum.inr (15, s))
    | .F s => Sum.inr (Sum.inr (16, s))
    | .Fp s => Sum.inr (Sum.inr (17, s))
    | .f s => Sum.inr (Sum.inr (18, s))
    | .fp s => Sum.inr (Sum.inr (19, s))
    | .A1 s => Sum.inr (Sum.inr (20, s))
    | .a1 s => Sum.inr (Sum.inr (21, s))
    | .B2 s => Sum.inr (Sum.inr (22, s))
    | .b2 s => Sum.inr (Sum.inr (23, s))
  invFun
    | Sum.inl () => .halt
    | Sum.inr (Sum.inl ()) => .pad
    | Sum.inr (Sum.inr (⟨0, _⟩, s)) => .A s
    | Sum.inr (Sum.inr (⟨1, _⟩, s)) => .a s
    | Sum.inr (Sum.inr (⟨2, _⟩, s)) => .B s
    | Sum.inr (Sum.inr (⟨3, _⟩, s)) => .b s
    | Sum.inr (Sum.inr (⟨4, _⟩, s)) => .C s
    | Sum.inr (Sum.inr (⟨5, _⟩, s)) => .Cp s
    | Sum.inr (Sum.inr (⟨6, _⟩, s)) => .c s
    | Sum.inr (Sum.inr (⟨7, _⟩, s)) => .cp s
    | Sum.inr (Sum.inr (⟨8, _⟩, s)) => .D s
    | Sum.inr (Sum.inr (⟨9, _⟩, s)) => .Dp s
    | Sum.inr (Sum.inr (⟨10, _⟩, s)) => .d0 s
    | Sum.inr (Sum.inr (⟨11, _⟩, s)) => .d s
    | Sum.inr (Sum.inr (⟨12, _⟩, s)) => .E s
    | Sum.inr (Sum.inr (⟨13, _⟩, s)) => .Ep s
    | Sum.inr (Sum.inr (⟨14, _⟩, s)) => .e s
    | Sum.inr (Sum.inr (⟨15, _⟩, s)) => .ep s
    | Sum.inr (Sum.inr (⟨16, _⟩, s)) => .F s
    | Sum.inr (Sum.inr (⟨17, _⟩, s)) => .Fp s
    | Sum.inr (Sum.inr (⟨18, _⟩, s)) => .f s
    | Sum.inr (Sum.inr (⟨19, _⟩, s)) => .fp s
    | Sum.inr (Sum.inr (⟨20, _⟩, s)) => .A1 s
    | Sum.inr (Sum.inr (⟨21, _⟩, s)) => .a1 s
    | Sum.inr (Sum.inr (⟨22, _⟩, s)) => .B2 s
    | Sum.inr (Sum.inr (⟨23, _⟩, s)) => .b2 s
    | Sum.inr (Sum.inr (⟨_, _⟩, _)) => .halt
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | (⟨⟩ | ⟨⟨i, hi⟩, s⟩)
    · rfl
    · rfl
    · interval_cases i <;> rfl

/-- Explicit index equivalence `Sym (Fin Q × Bool) ≃ Fin (2 + 24 * (2 * Q))` with `halt ↦ 0`. -/
def symEquivFin (Q : ℕ) : Sym (Fin Q × Bool) ≃ Fin (2 + 48 * Q) :=
  let e1 : Fin Q × Bool ≃ Fin (2 * Q) :=
    { toFun := fun p => ⟨2 * p.1.val + if p.2 then 1 else 0, by
        have := p.1.isLt; cases p.2 <;> (dsimp; omega)⟩
      invFun := fun k => (⟨k.val / 2, by omega⟩, decide (k.val % 2 = 1))
      left_inv := fun ⟨⟨q, hq⟩, b⟩ => by
        cases b
        · simp
        · simp [Prod.ext_iff, Fin.ext_iff]
          omega
      right_inv := fun ⟨k, hk⟩ => by
        apply Fin.ext
        by_cases h : k % 2 = 1 <;> (simp [h]; omega) }
  let e2 : Fin 24 × (Fin Q × Bool) ≃ Fin (48 * Q) :=
    { toFun := fun p => ⟨(2 * Q) * p.1.val + (e1 p.2).val, by
        have h1 := p.1.isLt; have h2 := (e1 p.2).isLt; nlinarith⟩
      invFun := fun k =>
        if hQ : Q = 0 then False.elim (by have := k.isLt; omega)
        else (⟨k.val / (2 * Q), by
          have hk := k.isLt
          exact Nat.div_lt_of_lt_mul (by omega)⟩,
          e1.symm ⟨k.val % (2 * Q), Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨⟨i, hi⟩, s⟩ => by
        have hQ : Q ≠ 0 := by intro h; subst h; exact Fin.elim0 s.1
        have hs := (e1 s).isLt
        simp only [hQ, ↓reduceDIte]
        apply Prod.ext
        · apply Fin.ext
          dsimp
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
        · dsimp
          have hmod : ((2 * Q) * i + (e1 s).val) % (2 * Q) = (e1 s).val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
          have : (⟨((2 * Q) * i + (e1 s).val) % (2 * Q), Nat.mod_lt _ (by omega)⟩ : Fin (2 * Q)) =
              e1 s := Fin.ext hmod
          rw [this, e1.symm_apply_apply]
      right_inv := fun ⟨k, hk⟩ => by
        have hQ : Q ≠ 0 := by intro h; subst h; omega
        simp only [hQ, ↓reduceDIte, e1.apply_symm_apply]
        apply Fin.ext
        simpa using Nat.div_add_mod k (2 * Q) }
  (symToSum (Fin Q × Bool)).trans
    { toFun := fun x =>
        match x with
        | Sum.inl () => ⟨0, by omega⟩
        | Sum.inr (Sum.inl ()) => ⟨1, by omega⟩
        | Sum.inr (Sum.inr p) => ⟨2 + (e2 p).val, by have := (e2 p).isLt; omega⟩
      invFun := fun k =>
        if h0 : k.val = 0 then Sum.inl ()
        else if h1 : k.val = 1 then Sum.inr (Sum.inl ())
        else Sum.inr (Sum.inr (e2.symm ⟨k.val - 2, by omega⟩))
      left_inv := fun x => by
        rcases x with ⟨⟩ | (⟨⟩ | p)
        · simp
        · simp
        · have h0 : 2 + (e2 p).val ≠ 0 := by omega
          have h1 : 2 + (e2 p).val ≠ 1 := by omega
          simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, e2.symm_apply_apply]
      right_inv := fun ⟨k, hk⟩ => by
        by_cases h0 : k = 0
        · simp [h0]
        · by_cases h1 : k = 1
          · simp [h1]
          · simp only [h0, ↓reduceDIte, h1, e2.apply_symm_apply]
            apply Fin.ext
            dsimp
            omega }

@[simp] lemma symEquivFin_halt (Q : ℕ) : (symEquivFin Q Sym.halt).val = 0 := rfl

lemma symEquivFin_eq_zero_iff (Q : ℕ) (x : Sym (Fin Q × Bool)) :
    (symEquivFin Q x).val = 0 ↔ x = Sym.halt := by
  constructor
  · intro h
    apply (symEquivFin Q).injective
    exact Fin.ext h
  · rintro rfl
    rfl

/-- Front marker for state `s`: `Sym.halt` when `s` halts, otherwise `Sym.A s`. -/
def symA {Q : ℕ} (op : Fin Q × Bool → TMOp Q) (s : Fin Q × Bool) : Sym (Fin Q × Bool) :=
  match op s with
  | TMOp.halt => Sym.halt
  | _ => Sym.A s

/-- 2-tag production rules on `Sym (Fin Q × Bool)`. -/
def symProd {Q : ℕ} (op : Fin Q × Bool → TMOp Q) :
    Sym (Fin Q × Bool) → List (Sym (Fin Q × Bool))
  | .B2 s => [.B s, .pad]
  | .b2 s => [.b s, .b s]
  | .A s =>
      match op s with
      | .halt => []
      | .jump s' => [symA op s', .pad]
      | .shiftR bit _ => if bit then [.C s, .Cp s, .c s, .cp s] else [.C s, .Cp s]
      | .shiftL _ _ => [.A1 s, .pad]
  | .a s =>
      match op s with
      | .halt => []
      | .jump s' => [.a s', .a s']
      | .shiftR _ _ => [.c s, .cp s, .c s, .cp s]
      | .shiftL _ _ => [.a1 s, .a1 s]
  | .B s =>
      match op s with
      | .halt => []
      | .jump s' => [.B s', .pad]
      | .shiftR _ _ => [.D s, .Dp s, .d0 s]
      | .shiftL bit _ => if bit then [.C s, .Cp s, .c s, .cp s] else [.C s, .Cp s]
  | .b s =>
      match op s with
      | .halt => []
      | .jump s' => [.b s', .b s']
      | .shiftR _ _ => [.d s]
      | .shiftL _ _ => [.c s, .cp s, .c s, .cp s]
  | .A1 s => [.D s, .Dp s, .d0 s]
  | .a1 s => [.d s]
  | .C s => [.E s, .Ep s]
  | .c s => [.e s, .ep s]
  | .D s => [.F s, .Fp s]
  | .d0 _ => []
  | .d s => [.f s, .fp s]
  | .Ep s =>
      match op s with
      | .shiftR _ q' => [.pad, symA op (q', false), .pad]
      | .shiftL _ q' => [.pad, .B2 (q', false), .pad]
      | _ => []
  | .ep s =>
      match op s with
      | .shiftR _ q' => [.a (q', false), .a (q', false)]
      | .shiftL _ q' => [.b2 (q', false), .b2 (q', false)]
      | _ => []
  | .Fp s =>
      match op s with
      | .shiftR _ q' => [.B (q', false), .pad]
      | .shiftL _ q' => [symA op (q', false), .pad]
      | _ => []
  | .fp s =>
      match op s with
      | .shiftR _ q' => [.b (q', false), .b (q', false)]
      | .shiftL _ q' => [.a (q', false), .a (q', false)]
      | _ => []
  | .E s =>
      match op s with
      | .shiftR _ q' => [symA op (q', true), .pad]
      | .shiftL _ q' => [.B2 (q', true), .pad]
      | _ => []
  | .e s =>
      match op s with
      | .shiftR _ q' => [.a (q', true), .a (q', true)]
      | .shiftL _ q' => [.b2 (q', true), .b2 (q', true)]
      | _ => []
  | .F s =>
      match op s with
      | .shiftR _ q' => [.B (q', true), .pad]
      | .shiftL _ q' => [symA op (q', true), .pad]
      | _ => []
  | .f s =>
      match op s with
      | .shiftR _ q' => [.b (q', true), .b (q', true)]
      | .shiftL _ q' => [.a (q', true), .a (q', true)]
      | _ => []
  | _ => []

/-- Direct 2-tag step on `Sym (Fin Q × Bool)` (halting on `Sym.halt` or length < 2). -/
def symTag2Step {Q : ℕ} (op : Fin Q × Bool → TMOp Q) :
    List (Sym (Fin Q × Bool)) → Option (List (Sym (Fin Q × Bool)))
  | x :: _ :: rest => if x = Sym.halt then none else some (rest ++ symProd op x)
  | _ => none

/-- Canonical word encoding a register configuration `(s, L, R)`. -/
def regWord {Q : ℕ} (op : Fin Q × Bool → TMOp Q) : RegCfg Q → List (Sym (Fin Q × Bool))
  | (s, L, R) =>
      [symA op s, .pad] ++ List.replicate (2 * L) (.a s) ++
        [.B s, .pad] ++ List.replicate (2 * R) (.b s)

/-- Helper: repeating a pair `[x, y]` `n` times. -/
def repPair {α : Type} (x y : α) : ℕ → List α
  | 0 => []
  | n + 1 => x :: y :: repPair x y n

lemma repPair_eq_replicate_two {α : Type} (x : α) (n : ℕ) :
    repPair x x n = List.replicate (2 * n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.replicate_succ, List.replicate_succ,
      repPair, ih]

lemma repPair_add {α : Type} (x y : α) (m n : ℕ) :
    repPair x y (m + n) = repPair x y m ++ repPair x y n := by
  induction m with
  | zero => simp [repPair]
  | succ m ih =>
    rw [Nat.succ_add, repPair, repPair, List.cons_append, List.cons_append, ih]

lemma repPair_succ_right {α : Type} (x y : α) (n : ℕ) :
    repPair x y (n + 1) = repPair x y n ++ [x, y] := by
  simpa [repPair] using repPair_add x y n 1

lemma symTag2_one {Q : ℕ} (op : Fin Q × Bool → TMOp Q)
    (x y : Sym (Fin Q × Bool)) (hx : x ≠ Sym.halt) (tail : List (Sym (Fin Q × Bool))) :
    StateTransition.Reaches₁ (symTag2Step op) (x :: y :: tail) (tail ++ symProd op x) := by
  apply TransGen.single
  simp [symTag2Step, hx]

lemma symTag2_repPair {Q : ℕ} (op : Fin Q × Bool → TMOp Q)
    (x y : Sym (Fin Q × Bool)) (hx : x ≠ Sym.halt)
    (out : List (Sym (Fin Q × Bool))) (hout : symProd op x = out) :
    ∀ (n : ℕ) (tail : List (Sym (Fin Q × Bool))),
      StateTransition.Reaches (symTag2Step op)
        (repPair x y n ++ tail)
        (tail ++ (List.replicate n out).flatten) := by
  intro n
  induction n with
  | zero =>
    intro tail
    simp [repPair]
    exact ReflTransGen.refl
  | succ n ih =>
    intro tail
    rw [repPair, List.cons_append, List.cons_append]
    have h1 : symTag2Step op (x :: y :: (repPair x y n ++ tail)) =
        some (repPair x y n ++ (tail ++ out)) := by
      simp [symTag2Step, hx, hout, List.append_assoc]
    have h2 : StateTransition.Reaches (symTag2Step op)
        (repPair x y n ++ (tail ++ out))
        (tail ++ (out ++ (List.replicate n out).flatten)) := by
      simpa only [List.append_assoc] using ih (tail ++ out)
    have h12 : StateTransition.Reaches (symTag2Step op)
        (x :: y :: (repPair x y n ++ tail))
        (tail ++ (out ++ (List.replicate n out).flatten)) :=
      ReflTransGen.head h1 h2
    simpa only [List.replicate_succ, List.flatten_cons] using h12

lemma flatten_replicate_pair {α : Type} (u v : α) (n : ℕ) :
    (List.replicate n [u, v]).flatten = repPair u v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, repPair, ih]

lemma flatten_replicate_quad {α : Type} (u v : α) (n : ℕ) :
    (List.replicate n [u, v, u, v]).flatten = repPair u v (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, repPair, repPair]
    rfl

lemma flatten_replicate_singleton {α : Type} (u : α) (n : ℕ) :
    (List.replicate n [u]).flatten = List.replicate n u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Consuming `n` pairs `[u, v]` from `[v] ++ repPair u v n ++ [w] ++ tail`
    shifts reading frame to `v` and leaves `[v] ++ tail ++ (replicate n out).flatten`
    when `w` is paired with the last `v` — equivalently, `repPair_shift` pops `[v, u]`
    `n` times! -/
lemma symTag2_repPair_shifted {Q : ℕ} (op : Fin Q × Bool → TMOp Q)
    (u v : Sym (Fin Q × Bool)) (hv : v ≠ Sym.halt)
    (out : List (Sym (Fin Q × Bool))) (hout : symProd op v = out) :
    ∀ (n : ℕ) (tail : List (Sym (Fin Q × Bool))),
      StateTransition.Reaches (symTag2Step op)
        (v :: (repPair u v n ++ tail))
        (v :: (tail ++ (List.replicate n out).flatten)) := by
  intro n
  induction n with
  | zero =>
    intro tail
    simp [repPair]
    exact ReflTransGen.refl
  | succ n ih =>
    intro tail
    rw [repPair, List.cons_append, List.cons_append]
    have h1 : symTag2Step op (v :: u :: (v :: (repPair u v n ++ tail))) =
        some (v :: (repPair u v n ++ (tail ++ out))) := by
      simp [symTag2Step, hv, hout, List.append_assoc]
    have h2 : StateTransition.Reaches (symTag2Step op)
        (v :: (repPair u v n ++ (tail ++ out)))
        (v :: (tail ++ (out ++ (List.replicate n out).flatten))) := by
      simpa only [List.append_assoc] using ih (tail ++ out)
    have h12 : StateTransition.Reaches (symTag2Step op)
        (v :: u :: (v :: (repPair u v n ++ tail)))
        (v :: (tail ++ (out ++ (List.replicate n out).flatten))) :=
      ReflTransGen.head h1 h2
    simpa only [List.replicate_succ, List.flatten_cons] using h12

/-- Phase 2 + Phase 3 core: from `[C s, Cp s] ++ repPair (c s) (cp s) M ++ [D s, Dp s, d0 s] ++ replicate N (d s)`
    we reach the branch corresponding to `N % 2` with counts `(M, N / 2)`. -/
lemma symTag2_phase23 {Q : ℕ} (op : Fin Q × Bool → TMOp Q) (s : Fin Q × Bool)
    (A0 a0 B0 b0 A1 a1 B1 b1 : Sym (Fin Q × Bool))
    (hEp : symProd op (.Ep s) = [.pad, A0, .pad])
    (hep : symProd op (.ep s) = [a0, a0])
    (hFp : symProd op (.Fp s) = [B0, .pad])
    (hfp : symProd op (.fp s) = [b0, b0])
    (hE : symProd op (.E s) = [A1, .pad])
    (he : symProd op (.e s) = [a1, a1])
    (hF : symProd op (.F s) = [B1, .pad])
    (hf : symProd op (.f s) = [b1, b1])
    (M N : ℕ) :
    StateTransition.Reaches₁ (symTag2Step op)
      ([.C s, .Cp s] ++ repPair (.c s) (.cp s) M ++ [.D s, .Dp s, .d0 s] ++ List.replicate N (.d s))
      (if N % 2 = 1 then
        [A1, .pad] ++ repPair a1 a1 M ++ [B1, .pad] ++ repPair b1 b1 (N / 2)
      else
        [A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad] ++ repPair b0 b0 (N / 2)) := by
  -- Step 2.1: C s -> [E s, Ep s]
  have h1 : StateTransition.Reaches₁ (symTag2Step op)
      ([.C s, .Cp s] ++ repPair (.c s) (.cp s) M ++ [.D s, .Dp s, .d0 s] ++ List.replicate N (.d s))
      (repPair (.c s) (.cp s) M ++
        ([.D s, .Dp s, .d0 s] ++ List.replicate N (.d s) ++ [.E s, .Ep s])) := by
    have hs := symTag2_one op (.C s) (.Cp s) (by simp)
      (repPair (.c s) (.cp s) M ++ [.D s, .Dp s, .d0 s] ++ List.replicate N (.d s))
    simpa [symProd, List.append_assoc] using hs
  -- Step 2.2: M pairs of (c s, cp s) -> M pairs of (e s, ep s)
  have h2 := symTag2_repPair op (.c s) (.cp s) (by simp) [.e s, .ep s] rfl M
    ([.D s, .Dp s, .d0 s] ++ List.replicate N (.d s) ++ [.E s, .Ep s])
  rw [flatten_replicate_pair] at h2
  -- Step 2.3: D s -> [F s, Fp s]
  have h3 : StateTransition.Reaches₁ (symTag2Step op)
      ([.D s, .Dp s, .d0 s] ++ List.replicate N (.d s) ++ [.E s, .Ep s] ++ repPair (.e s) (.ep s) M)
      ((.d0 s :: List.replicate N (.d s)) ++
        ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s])) := by
    have hs := symTag2_one op (.D s) (.Dp s) (by simp)
      (.d0 s :: (List.replicate N (.d s) ++ [.E s, .Ep s] ++ repPair (.e s) (.ep s) M))
    simpa [symProd, List.append_assoc] using hs
  have h123 : StateTransition.Reaches₁ (symTag2Step op)
      ([.C s, .Cp s] ++ repPair (.c s) (.cp s) M ++ [.D s, .Dp s, .d0 s] ++ List.replicate N (.d s))
      ((.d0 s :: List.replicate N (.d s)) ++
        ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s])) := by
    have h12 : StateTransition.Reaches₁ (symTag2Step op)
        ([.C s, .Cp s] ++ repPair (.c s) (.cp s) M ++ [.D s, .Dp s, .d0 s] ++ List.replicate N (.d s))
        ([.D s, .Dp s, .d0 s] ++ List.replicate N (.d s) ++ [.E s, .Ep s] ++ repPair (.e s) (.ep s) M) := by
      simpa [List.append_assoc] using reaches₁_trans_reaches h1 h2
    exact h12.trans h3
  -- Split by parity of N
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- EVEN: N = k + k
    have hmod : ¬ N % 2 = 1 := by omega
    have hdiv : N / 2 = k := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    -- Show we reach `.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k)`
    have hmid : StateTransition.Reaches₁ (symTag2Step op)
        ((.d0 s :: List.replicate N (.d s)) ++
          ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))
        (.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k)) := by
      cases k with
      | zero =>
        have hN0 : N = 0 := by omega
        subst hN0
        simpa [symProd, repPair, List.append_assoc] using symTag2_one op (.d0 s) (.E s) (by simp)
          (.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))
      | succ k =>
        have hN : N = (2 * k + 1) + 1 := by omega
        rw [hN, List.replicate_succ]
        have hd0 : StateTransition.Reaches₁ (symTag2Step op)
            (.d0 s :: .d s :: (List.replicate (2 * k + 1) (.d s) ++
              ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s])))
            (repPair (.d s) (.d s) k ++
              (.d s :: ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))) := by
          have hs := symTag2_one op (.d0 s) (.d s) (by simp)
            (List.replicate (2 * k + 1) (.d s) ++
              ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))
          simp only [symProd, List.append_nil] at hs
          have hrep : List.replicate (2 * k + 1) (Sym.d s) =
              repPair (Sym.d s) (Sym.d s) k ++ [Sym.d s] := by
            rw [repPair_eq_replicate_two, ← List.replicate_succ']
          simpa only [hrep, List.append_assoc, List.singleton_append] using hs
        have hdk := symTag2_repPair op (.d s) (.d s) (by simp) [.f s, .fp s] rfl k
          (.d s :: ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))
        rw [flatten_replicate_pair] at hdk
        have hdlast : StateTransition.Reaches₁ (symTag2Step op)
            (.d s :: .E s :: (.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++
              repPair (.f s) (.fp s) k)))
            (.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) (k + 1))) := by
          have hs := symTag2_one op (.d s) (.E s) (by simp)
            (.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k))
          simpa only [symProd, repPair_succ_right, List.cons_append, List.append_assoc] using hs
        have h2a : StateTransition.Reaches₁ (symTag2Step op)
            ((.d0 s :: .d s :: List.replicate (2 * k + 1) (.d s)) ++
              ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))
            (.d s :: .E s :: (.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++
              repPair (.f s) (.fp s) k))) := by
          simpa only [List.cons_append, List.nil_append, List.append_assoc] using
            reaches₁_trans_reaches hd0 hdk
        exact h2a.trans hdlast
    have hp3_1 : StateTransition.Reaches₁ (symTag2Step op)
        (.Ep s :: (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k))
        (.Fp s :: (repPair (.f s) (.fp s) k ++ ([.pad, A0, .pad] ++ repPair a0 a0 M))) := by
      cases M with
      | zero =>
        simpa [repPair, List.append_assoc, hEp] using symTag2_one op (.Ep s) (.F s) (by simp)
          (.Fp s :: repPair (.f s) (.fp s) k)
      | succ M' =>
        rw [repPair]
        have hs1 : StateTransition.Reaches₁ (symTag2Step op)
            (.Ep s :: .e s :: (.ep s :: (repPair (.e s) (.ep s) M' ++
              ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k))))
            (.ep s :: (repPair (.e s) (.ep s) M' ++
              ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k ++ [.pad, A0, .pad]))) := by
          have hs := symTag2_one op (.Ep s) (.e s) (by simp)
            (.ep s :: (repPair (.e s) (.ep s) M' ++ ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k)))
          simpa [hEp, List.append_assoc] using hs
        have hs2 := symTag2_repPair_shifted op (.e s) (.ep s) (by simp) [a0, a0] hep M'
          ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k ++ [.pad, A0, .pad])
        rw [flatten_replicate_pair] at hs2
        have hs3 : StateTransition.Reaches₁ (symTag2Step op)
            (.ep s :: .F s :: (.Fp s :: (repPair (.f s) (.fp s) k ++ [.pad, A0, .pad] ++ repPair a0 a0 M')))
            (.Fp s :: (repPair (.f s) (.fp s) k ++ ([.pad, A0, .pad] ++ repPair a0 a0 (M' + 1)))) := by
          have ht := symTag2_one op (.ep s) (.F s) (by simp)
            (.Fp s :: (repPair (.f s) (.fp s) k ++ [.pad, A0, .pad] ++ repPair a0 a0 M'))
          simpa [hep, repPair_succ_right, List.append_assoc] using ht
        have hs12 : StateTransition.Reaches₁ (symTag2Step op)
            (.Ep s :: ((.e s :: .ep s :: repPair (.e s) (.ep s) M') ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k))
            (.ep s :: .F s :: (.Fp s :: (repPair (.f s) (.fp s) k ++ [.pad, A0, .pad] ++ repPair a0 a0 M'))) := by
          simpa [List.append_assoc] using reaches₁_trans_reaches hs1 hs2
        exact hs12.trans hs3
    -- Step 3.2: from `.Fp s :: (repPair (.f s) (.fp s) k ++ [.pad, A0, .pad] ++ repPair a0 a0 M)`
    -- reach `[A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad] ++ repPair b0 b0 k`!
    have hp3_2 : StateTransition.Reaches₁ (symTag2Step op)
        (.Fp s :: (repPair (.f s) (.fp s) k ++ ([.pad, A0, .pad] ++ repPair a0 a0 M)))
        ([A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad] ++ repPair b0 b0 k) := by
      cases k with
      | zero =>
        simpa [repPair, hFp, List.append_assoc] using symTag2_one op (.Fp s) .pad (by simp)
          ([A0, .pad] ++ repPair a0 a0 M)
      | succ k' =>
        rw [repPair]
        have hs1 : StateTransition.Reaches₁ (symTag2Step op)
            (.Fp s :: .f s :: (.fp s :: (repPair (.f s) (.fp s) k' ++
              ([.pad, A0, .pad] ++ repPair a0 a0 M))))
            (.fp s :: (repPair (.f s) (.fp s) k' ++
              ([.pad, A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad]))) := by
          have hs := symTag2_one op (.Fp s) (.f s) (by simp)
            (.fp s :: (repPair (.f s) (.fp s) k' ++ ([.pad, A0, .pad] ++ repPair a0 a0 M)))
          simpa [hFp, List.append_assoc] using hs
        have hs2 := symTag2_repPair_shifted op (.f s) (.fp s) (by simp) [b0, b0] hfp k'
          ([.pad, A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad])
        rw [flatten_replicate_pair] at hs2
        have hs3 : StateTransition.Reaches₁ (symTag2Step op)
            (.fp s :: .pad :: ([A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad] ++ repPair b0 b0 k'))
            ([A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad] ++ repPair b0 b0 (k' + 1)) := by
          have ht := symTag2_one op (.fp s) .pad (by simp)
            ([A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad] ++ repPair b0 b0 k')
          simpa [hfp, repPair_succ_right, List.append_assoc] using ht
        have hs12 : StateTransition.Reaches₁ (symTag2Step op)
            (.Fp s :: ((.f s :: .fp s :: repPair (.f s) (.fp s) k') ++ ([.pad, A0, .pad] ++ repPair a0 a0 M)))
            (.fp s :: .pad :: ([A0, .pad] ++ repPair a0 a0 M ++ [B0, .pad] ++ repPair b0 b0 k')) := by
          simpa [List.append_assoc] using reaches₁_trans_reaches hs1 hs2
        exact hs12.trans hs3
    exact ((h123.trans hmid).trans hp3_1).trans hp3_2
  · -- ODD: N = 2 * k + 1
    have hmod : N % 2 = 1 := by omega
    have hdiv : N / 2 = k := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    rw [hk, List.replicate_succ] at h123 ⊢
    have hd0 : StateTransition.Reaches₁ (symTag2Step op)
        (.d0 s :: .d s :: (List.replicate (2 * k) (.d s) ++
          ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s])))
        (repPair (.d s) (.d s) k ++
          ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s])) := by
      have hs := symTag2_one op (.d0 s) (.d s) (by simp)
        (List.replicate (2 * k) (.d s) ++
          ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))
      simpa [symProd, repPair_eq_replicate_two] using hs
    have hdk := symTag2_repPair op (.d s) (.d s) (by simp) [.f s, .fp s] rfl k
      ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s])
    rw [flatten_replicate_pair] at hdk
    -- Now Phase 3 (even-aligned, starting with `.E s`)!
    have hpE : StateTransition.Reaches₁ (symTag2Step op)
        ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k)
        (repPair (.e s) (.ep s) M ++ ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k ++ [A1, .pad])) := by
      have hs := symTag2_one op (.E s) (.Ep s) (by simp)
        (repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k)
      simpa [hE, List.append_assoc] using hs
    have hpe := symTag2_repPair op (.e s) (.ep s) (by simp) [a1, a1] he M
      ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k ++ [A1, .pad])
    rw [flatten_replicate_pair] at hpe
    have hpF : StateTransition.Reaches₁ (symTag2Step op)
        ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k ++ [A1, .pad] ++ repPair a1 a1 M)
        (repPair (.f s) (.fp s) k ++ ([A1, .pad] ++ repPair a1 a1 M ++ [B1, .pad])) := by
      have hs := symTag2_one op (.F s) (.Fp s) (by simp)
        (repPair (.f s) (.fp s) k ++ [A1, .pad] ++ repPair a1 a1 M)
      simpa [hF, List.append_assoc] using hs
    have hpf := symTag2_repPair op (.f s) (.fp s) (by simp) [b1, b1] hf k
      ([A1, .pad] ++ repPair a1 a1 M ++ [B1, .pad])
    rw [flatten_replicate_pair] at hpf
    have hmid : StateTransition.Reaches₁ (symTag2Step op)
        ((.d0 s :: .d s :: List.replicate (2 * k) (.d s)) ++
          ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s]))
        ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k) := by
      simpa [List.append_assoc] using reaches₁_trans_reaches hd0 hdk
    have hp3 : StateTransition.Reaches₁ (symTag2Step op)
        ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k)
        ([A1, .pad] ++ repPair a1 a1 M ++ [B1, .pad] ++ repPair b1 b1 k) := by
      have ha : StateTransition.Reaches₁ (symTag2Step op)
          ([.E s, .Ep s] ++ repPair (.e s) (.ep s) M ++ [.F s, .Fp s] ++ repPair (.f s) (.fp s) k)
          ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k ++ [A1, .pad] ++ repPair a1 a1 M) := by
        simpa [List.append_assoc] using reaches₁_trans_reaches hpE hpe
      have hb : StateTransition.Reaches₁ (symTag2Step op)
          ([.F s, .Fp s] ++ repPair (.f s) (.fp s) k ++ [A1, .pad] ++ repPair a1 a1 M)
          ([A1, .pad] ++ repPair a1 a1 M ++ [B1, .pad] ++ repPair b1 b1 k) := by
        simpa [List.append_assoc] using reaches₁_trans_reaches hpF hpf
      exact ha.trans hb
    exact (h123.trans hmid).trans hp3

/-- Main Stage 2 simulation theorem: `regStep` is respected by `symTag2Step`. -/
lemma reg_respects_symTag2 {Q : ℕ} (op : Fin Q × Bool → TMOp Q) :
    StateTransition.Respects (regStep op) (symTag2Step op) (fun r w => regWord op r = w) := by
  intro r w hr
  subst hr
  rcases r with ⟨s, L, R⟩
  dsimp only [regStep, regWord]
  cases hop : op s with
  | halt =>
    simp [symA, hop, symTag2Step]
  | jump s' =>
    have hAs : symA op s = .A s := by simp [symA, hop]
    rw [hAs, ← repPair_eq_replicate_two, ← repPair_eq_replicate_two]
    refine ⟨_, rfl, ?_⟩
    have h1 : StateTransition.Reaches₁ (symTag2Step op)
        ([.A s, .pad] ++ repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
        (repPair (.a s) (.a s) L ++ ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [symA op s', .pad])) := by
      have hs := symTag2_one op (.A s) .pad (by simp)
        (repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
      simpa [symProd, hop, List.append_assoc] using hs
    have h2 := symTag2_repPair op (.a s) (.a s) (by simp) [.a s', .a s'] (by simp [symProd, hop]) L
      ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [symA op s', .pad])
    rw [flatten_replicate_pair] at h2
    have h3 : StateTransition.Reaches₁ (symTag2Step op)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [symA op s', .pad] ++ repPair (.a s') (.a s') L)
        (repPair (.b s) (.b s) R ++
          ([symA op s', .pad] ++ repPair (.a s') (.a s') L ++ [.B s', .pad])) := by
      have hs := symTag2_one op (.B s) .pad (by simp)
        (repPair (.b s) (.b s) R ++ [symA op s', .pad] ++ repPair (.a s') (.a s') L)
      simpa [symProd, hop, List.append_assoc] using hs
    have h4 := symTag2_repPair op (.b s) (.b s) (by simp) [.b s', .b s'] (by simp [symProd, hop]) R
      ([symA op s', .pad] ++ repPair (.a s') (.a s') L ++ [.B s', .pad])
    rw [flatten_replicate_pair] at h4
    have h12 : StateTransition.Reaches₁ (symTag2Step op)
        ([.A s, .pad] ++ repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [symA op s', .pad] ++ repPair (.a s') (.a s') L) := by
      simpa [List.append_assoc] using reaches₁_trans_reaches h1 h2
    have h34 : StateTransition.Reaches₁ (symTag2Step op)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [symA op s', .pad] ++ repPair (.a s') (.a s') L)
        ([symA op s', .pad] ++ List.replicate (2 * L) (.a s') ++ [.B s', .pad] ++
          List.replicate (2 * R) (.b s')) := by
      simpa [repPair_eq_replicate_two, List.append_assoc] using reaches₁_trans_reaches h3 h4
    exact h12.trans h34
  | shiftR bit q' =>
    have hAs : symA op s = .A s := by simp [symA, hop]
    rw [hAs, ← repPair_eq_replicate_two, ← repPair_eq_replicate_two]
    refine ⟨_, rfl, ?_⟩
    let L' := (if bit then 1 else 0) + 2 * L
    -- Phase 1: A, a^L, B, b^R -> [C, Cp] ++ (c, cp)^L' ++ [D, Dp, d0] ++ d^R
    have hA : StateTransition.Reaches₁ (symTag2Step op)
        ([.A s, .pad] ++ repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
        (repPair (.a s) (.a s) L ++ ([.B s, .pad] ++ repPair (.b s) (.b s) R ++
          ([.C s, .Cp s] ++ repPair (.c s) (.cp s) (if bit then 1 else 0)))) := by
      have hs := symTag2_one op (.A s) .pad (by simp)
        (repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
      cases bit <;> simpa [symProd, hop, repPair, List.append_assoc] using hs
    have ha := symTag2_repPair op (.a s) (.a s) (by simp) [.c s, .cp s, .c s, .cp s]
      (by simp [symProd, hop]) L
      ([.B s, .pad] ++ repPair (.b s) (.b s) R ++
        ([.C s, .Cp s] ++ repPair (.c s) (.cp s) (if bit then 1 else 0)))
    rw [flatten_replicate_quad] at ha
    have hB : StateTransition.Reaches₁ (symTag2Step op)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++
          [.C s, .Cp s] ++ repPair (.c s) (.cp s) L')
        (repPair (.b s) (.b s) R ++
          ([.C s, .Cp s] ++ repPair (.c s) (.cp s) L' ++ [.D s, .Dp s, .d0 s])) := by
      have hs := symTag2_one op (.B s) .pad (by simp)
        (repPair (.b s) (.b s) R ++ [.C s, .Cp s] ++ repPair (.c s) (.cp s) L')
      simpa [symProd, hop, List.append_assoc] using hs
    have hb := symTag2_repPair op (.b s) (.b s) (by simp) [.d s] (by simp [symProd, hop]) R
      ([.C s, .Cp s] ++ repPair (.c s) (.cp s) L' ++ [.D s, .Dp s, .d0 s])
    rw [flatten_replicate_singleton] at hb
    have hp1a : StateTransition.Reaches₁ (symTag2Step op)
        ([.A s, .pad] ++ repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [.C s, .Cp s] ++ repPair (.c s) (.cp s) L') := by
      simpa only [L', repPair_add, List.append_assoc] using reaches₁_trans_reaches hA ha
    have hp1b : StateTransition.Reaches₁ (symTag2Step op)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [.C s, .Cp s] ++ repPair (.c s) (.cp s) L')
        ([.C s, .Cp s] ++ repPair (.c s) (.cp s) L' ++ [.D s, .Dp s, .d0 s] ++ List.replicate R (.d s)) := by
      simpa [List.append_assoc] using reaches₁_trans_reaches hB hb
    have hp1 := hp1a.trans hp1b
    have hp23 := symTag2_phase23 op s
      (symA op (q', false)) (.a (q', false)) (.B (q', false)) (.b (q', false))
      (symA op (q', true)) (.a (q', true)) (.B (q', true)) (.b (q', true))
      (by simp [symProd, hop]) (by simp [symProd, hop])
      (by simp [symProd, hop]) (by simp [symProd, hop])
      (by simp [symProd, hop]) (by simp [symProd, hop])
      (by simp [symProd, hop]) (by simp [symProd, hop])
      L' R
    have hfin : StateTransition.Reaches₁ (symTag2Step op)
        ([.A s, .pad] ++ repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
        (if R % 2 = 1 then
          [symA op (q', true), .pad] ++ repPair (.a (q', true)) (.a (q', true)) L' ++
            [.B (q', true), .pad] ++ repPair (.b (q', true)) (.b (q', true)) (R / 2)
        else
          [symA op (q', false), .pad] ++ repPair (.a (q', false)) (.a (q', false)) L' ++
            [.B (q', false), .pad] ++ repPair (.b (q', false)) (.b (q', false)) (R / 2)) :=
      hp1.trans hp23
    by_cases hr : R % 2 = 1
    · simp only [hr, ↓reduceIte, decide_true, repPair_eq_replicate_two] at hfin ⊢
      exact hfin
    · simp only [hr, ↓reduceIte, decide_false, repPair_eq_replicate_two] at hfin ⊢
      exact hfin
  | shiftL bit q' =>
    have hAs : symA op s = .A s := by simp [symA, hop]
    rw [hAs, ← repPair_eq_replicate_two, ← repPair_eq_replicate_two]
    refine ⟨_, rfl, ?_⟩
    let R' := (if bit then 1 else 0) + 2 * R
    -- Phase 0: move A, a^L to A1, a1^L at back
    have hA0 : StateTransition.Reaches₁ (symTag2Step op)
        ([.A s, .pad] ++ repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
        (repPair (.a s) (.a s) L ++ ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [.A1 s, .pad])) := by
      have hs := symTag2_one op (.A s) .pad (by simp)
        (repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
      simpa [symProd, hop, List.append_assoc] using hs
    have ha0 := symTag2_repPair op (.a s) (.a s) (by simp) [.a1 s, .a1 s]
      (by simp [symProd, hop]) L
      ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [.A1 s, .pad])
    rw [flatten_replicate_pair] at ha0
    have hp0 : StateTransition.Reaches₁ (symTag2Step op)
        ([.A s, .pad] ++ repPair (.a s) (.a s) L ++ [.B s, .pad] ++ repPair (.b s) (.b s) R)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L) := by
      simpa [List.append_assoc] using reaches₁_trans_reaches hA0 ha0
    -- Phase 1: B, b^R -> [C, Cp] ++ (c, cp)^R'; A1, a1^L -> [D, Dp, d0] ++ d^L
    have hB1 : StateTransition.Reaches₁ (symTag2Step op)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L)
        (repPair (.b s) (.b s) R ++ ([.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L ++
          ([.C s, .Cp s] ++ repPair (.c s) (.cp s) (if bit then 1 else 0)))) := by
      have hs := symTag2_one op (.B s) .pad (by simp)
        (repPair (.b s) (.b s) R ++ [.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L)
      cases bit <;> simpa [symProd, hop, repPair, List.append_assoc] using hs
    have hb1 := symTag2_repPair op (.b s) (.b s) (by simp) [.c s, .cp s, .c s, .cp s]
      (by simp [symProd, hop]) R
      ([.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L ++
        ([.C s, .Cp s] ++ repPair (.c s) (.cp s) (if bit then 1 else 0)))
    rw [flatten_replicate_quad] at hb1
    have hA1 : StateTransition.Reaches₁ (symTag2Step op)
        ([.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L ++ [.C s, .Cp s] ++ repPair (.c s) (.cp s) R')
        (repPair (.a1 s) (.a1 s) L ++
          ([.C s, .Cp s] ++ repPair (.c s) (.cp s) R' ++ [.D s, .Dp s, .d0 s])) := by
      have hs := symTag2_one op (.A1 s) .pad (by simp)
        (repPair (.a1 s) (.a1 s) L ++ [.C s, .Cp s] ++ repPair (.c s) (.cp s) R')
      simpa [symProd, List.append_assoc] using hs
    have ha1 := symTag2_repPair op (.a1 s) (.a1 s) (by simp) [.d s] rfl L
      ([.C s, .Cp s] ++ repPair (.c s) (.cp s) R' ++ [.D s, .Dp s, .d0 s])
    rw [flatten_replicate_singleton] at ha1
    have hp1a : StateTransition.Reaches₁ (symTag2Step op)
        ([.B s, .pad] ++ repPair (.b s) (.b s) R ++ [.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L)
        ([.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L ++ [.C s, .Cp s] ++ repPair (.c s) (.cp s) R') := by
      simpa only [R', repPair_add, List.append_assoc] using reaches₁_trans_reaches hB1 hb1
    have hp1b : StateTransition.Reaches₁ (symTag2Step op)
        ([.A1 s, .pad] ++ repPair (.a1 s) (.a1 s) L ++ [.C s, .Cp s] ++ repPair (.c s) (.cp s) R')
        ([.C s, .Cp s] ++ repPair (.c s) (.cp s) R' ++ [.D s, .Dp s, .d0 s] ++ List.replicate L (.d s)) := by
      simpa [List.append_assoc] using reaches₁_trans_reaches hA1 ha1
    have hp1 := hp1a.trans hp1b
    -- Phase 2 & 3
    have hp23 := symTag2_phase23 op s
      (.B2 (q', false)) (.b2 (q', false)) (symA op (q', false)) (.a (q', false))
      (.B2 (q', true)) (.b2 (q', true)) (symA op (q', true)) (.a (q', true))
      (by simp [symProd, hop]) (by simp [symProd, hop])
      (by simp [symProd, hop]) (by simp [symProd, hop])
      (by simp [symProd, hop]) (by simp [symProd, hop])
      (by simp [symProd, hop]) (by simp [symProd, hop])
      R' L
    -- Phase 4: rotate B2, b2^{R'} to back as B, b^{R'}
    have hp4 (t : Fin Q × Bool) : StateTransition.Reaches₁ (symTag2Step op)
        ([.B2 t, .pad] ++ repPair (.b2 t) (.b2 t) R' ++ [symA op t, .pad] ++ repPair (.a t) (.a t) (L / 2))
        ([symA op t, .pad] ++ List.replicate (2 * (L / 2)) (.a t) ++ [.B t, .pad] ++
          List.replicate (2 * R') (.b t)) := by
      have hB2 : StateTransition.Reaches₁ (symTag2Step op)
          ([.B2 t, .pad] ++ repPair (.b2 t) (.b2 t) R' ++ [symA op t, .pad] ++ repPair (.a t) (.a t) (L / 2))
          (repPair (.b2 t) (.b2 t) R' ++
            ([symA op t, .pad] ++ repPair (.a t) (.a t) (L / 2) ++ [.B t, .pad])) := by
        have hs := symTag2_one op (.B2 t) .pad (by simp)
          (repPair (.b2 t) (.b2 t) R' ++ [symA op t, .pad] ++ repPair (.a t) (.a t) (L / 2))
        simpa [symProd, List.append_assoc] using hs
      have hb2 := symTag2_repPair op (.b2 t) (.b2 t) (by simp) [.b t, .b t] rfl R'
        ([symA op t, .pad] ++ repPair (.a t) (.a t) (L / 2) ++ [.B t, .pad])
      rw [flatten_replicate_pair] at hb2
      simpa [repPair_eq_replicate_two, List.append_assoc] using reaches₁_trans_reaches hB2 hb2
    have h0123 := (hp0.trans hp1).trans hp23
    by_cases hl : L % 2 = 1
    · simp only [hl, ↓reduceIte, decide_true] at h0123 ⊢
      exact h0123.trans (hp4 (q', true))
    · simp only [hl, ↓reduceIte, decide_false] at h0123 ⊢
      exact h0123.trans (hp4 (q', false))

/-- Transport `symProd` to `Fin (2 + 48 * Q)`. -/
def finProd {Q : ℕ} (op : Fin Q × Bool → TMOp Q) (i : Fin (2 + 48 * Q)) :
    List (Fin (2 + 48 * Q)) :=
  (symProd op ((symEquivFin Q).symm i)).map (symEquivFin Q)

lemma finTag2Step_map {Q : ℕ} (op : Fin Q × Bool → TMOp Q) (w : List (Sym (Fin Q × Bool))) :
    tag2Step (finProd op) (w.map (symEquivFin Q)) =
      (symTag2Step op w).map (List.map (symEquivFin Q)) := by
  cases w with
  | nil => rfl
  | cons x rest1 =>
    cases rest1 with
    | nil => rfl
    | cons y rest =>
      simp only [List.map_cons, tag2Step, symTag2Step, symEquivFin_eq_zero_iff]
      by_cases hx : x = Sym.halt
      · simp [hx]
      · simp [hx, finProd, List.map_append]

lemma finTag2_reaches₁_of_sym {Q : ℕ} (op : Fin Q × Bool → TMOp Q)
    {w w' : List (Sym (Fin Q × Bool))} (h : StateTransition.Reaches₁ (symTag2Step op) w w') :
    StateTransition.Reaches₁ (tag2Step (finProd op))
      (w.map (symEquivFin Q)) (w'.map (symEquivFin Q)) := by
  induction h with
  | single hs =>
    apply TransGen.single
    rw [finTag2Step_map, show symTag2Step op w = some _ from hs]
    rfl
  | tail _ hs ih =>
    apply ih.tail
    rw [finTag2Step_map, show symTag2Step op _ = some _ from hs]
    rfl

/-- Combined Stage 2 + Stage 3 theorem: any finite 2-symbol `TM0` is simulated by one fixed
    cyclic tag program `P`. -/
theorem tm0_to_cyclicTag {Q : ℕ} (stepTM : Fin Q → Bool → Option (Fin Q × TM0.Stmt Bool)) :
    let op := opOfTM0 stepTM
    let P := mkCyclicProg (finProd op)
    ∀ (q : Fin Q) (T : Tape Bool),
      (StateTransition.eval (finTM0Step stepTM) (q, T)).Dom ↔
        tagStop P (encWord ((regWord op (regCfgOf (q, T))).map (symEquivFin Q))) := by
  intro op P q T
  rw [tagStop_iff_eval_dom]
  have h1 : (StateTransition.eval (finTM0Step stepTM) (q, T)).Dom ↔
      (StateTransition.eval (regStep op) (regCfgOf (q, T))).Dom :=
    (StateTransition.tr_eval_dom (finTM0_respects_reg stepTM) rfl).symm
  rw [h1]
  have hresp : StateTransition.Respects (regStep op) (tagStep P)
      (fun r st => st = (0, encWord ((regWord op r).map (symEquivFin Q)))) := by
    intro r st hst
    subst hst
    have h2 := reg_respects_symTag2 op (a₁ := r) (a₂ := regWord op r) rfl
    cases hr : regStep op r with
    | none =>
      rcases r with ⟨s, L, R⟩
      unfold regStep at hr
      cases hop : op s <;> simp [hop] at hr
      have hhd : symA op s = Sym.halt := by simp [symA, hop]
      simp only [regWord, hhd, List.cons_append, List.map_cons]
      exact tagStep_halt_of_zero (finProd op) (symEquivFin Q Sym.halt) rfl _
    | some r' =>
      rw [hr] at h2
      obtain ⟨w', hw', hreach⟩ := h2
      subst hw'
      refine ⟨_, rfl, ?_⟩
      exact cyclic_reaches₁_of_tag2 (by omega) (finProd op) (finTag2_reaches₁_of_sym op hreach)
  exact (StateTransition.tr_eval_dom hresp rfl).symm

end TwoTagSim

section Stage1

/-- Universal `Partrec` function halting on `Nat.pair (encode e) y` iff `y ∈ e.eval 0`. -/
def univPart (m : ℕ) : Part ℕ :=
  Nat.rfind (fun k =>
    Part.some (decide ((Denumerable.ofNat Code m.unpair.1).evaln k 0 = some m.unpair.2)) : ℕ →. Bool)

lemma univPart_dom_iff (e : Code) (y : ℕ) :
    (univPart (Nat.pair (Encodable.encode e) y)).Dom ↔ y ∈ e.eval 0 := by
  refine Iff.trans (@Nat.rfind_dom (fun k => Part.some (decide
    ((Denumerable.ofNat Code (Nat.pair (Encodable.encode e) y).unpair.1).evaln k 0 =
      some (Nat.pair (Encodable.encode e) y).unpair.2)))) ?_
  rw [Nat.Partrec.Code.evaln_complete]
  constructor
  · rintro ⟨k, hk, _⟩
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Part.mem_some_iff] at hk
    exact ⟨k, Option.mem_def.2 (of_decide_eq_true hk.symm)⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, fun _ => Part.some_dom _⟩
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Part.mem_some_iff]
    exact (decide_eq_true (Option.mem_def.1 hk)).symm

lemma univPart_partrec : Partrec univPart := by
  have hevaln : Primrec fun p : ℕ × ℕ =>
      (Denumerable.ofNat Code p.1.unpair.1).evaln p.2 0 := by
    have hcode : Primrec fun p : ℕ × ℕ => Denumerable.ofNat Code p.1.unpair.1 :=
      (Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    exact Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair hcode).pair (Primrec.const 0))
  have htarget : Primrec fun p : ℕ × ℕ => some p.1.unpair.2 :=
    Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have hdec : PrimrecPred fun p : ℕ × ℕ =>
      (Denumerable.ofNat Code p.1.unpair.1).evaln p.2 0 = some p.1.unpair.2 :=
    Primrec.eq.comp hevaln htarget
  have hcomp : Computable fun p : ℕ × ℕ =>
      decide ((Denumerable.ofNat Code p.1.unpair.1).evaln p.2 0 = some p.1.unpair.2) :=
    (PrimrecPred.decide hdec).to_comp
  exact Partrec.rfind hcomp

/-- Bounded binary digit extractor matching `(PartrecToTM2.trNat m).reverse`. -/
def natBitsAux : ℕ → ℕ × List Bool → ℕ × List Bool
  | 0, p => p
  | fuel + 1, (k, acc) =>
      if k = 0 then (0, acc)
      else natBitsAux fuel (k / 2, decide (k % 2 = 1) :: acc)

def natBitsRev (m : ℕ) : List Bool :=
  (natBitsAux m (m, [])).2

lemma trNat_pos_eq (k : ℕ) (hk : 0 < k) :
    PartrecToTM2.trNat k =
      (if k % 2 = 1 then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ::
        PartrecToTM2.trNat (k / 2) := by
  -- Prove directly via `PosNum` induction on `(k : PosNum)`
  suffices ∀ p : PosNum,
      PartrecToTM2.trPosNum p =
        (if (p : ℕ) % 2 = 1 then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ::
          PartrecToTM2.trNat ((p : ℕ) / 2) by
    have hval : ((k : Num) : ℕ) = k := by simp
    cases hn : (k : Num) with
    | zero =>
      rw [hn] at hval
      simp at hval
      omega
    | pos p =>
      have hp : (p : ℕ) = k := by rw [hn] at hval; simpa using hval
      rw [PartrecToTM2.trNat, hn, PartrecToTM2.trNum, ← hp]
      exact this p
  intro p
  induction p with
  | one =>
    simp [PartrecToTM2.trPosNum, PartrecToTM2.trNat, PartrecToTM2.trNum]
  | bit0 p _ =>
    have hval : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
      simp [PosNum.cast_bit0, two_mul]
    rw [PartrecToTM2.trPosNum, hval]
    have hmod : ¬ (2 * (p : ℕ)) % 2 = 1 := by omega
    have hdiv : 2 * (p : ℕ) / 2 = (p : ℕ) := by omega
    rw [if_neg hmod, hdiv, PartrecToTM2.trNat]
    have hcast : (((p : ℕ) : Num)) = Num.pos p := by simp
    rw [hcast, PartrecToTM2.trNum]
  | bit1 p _ =>
    have hval : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      simp [PosNum.cast_bit1, two_mul]
    rw [PartrecToTM2.trPosNum, hval]
    have hmod : (2 * (p : ℕ) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
    rw [if_pos hmod, hdiv, PartrecToTM2.trNat]
    have hcast : (((p : ℕ) : Num)) = Num.pos p := by simp
    rw [hcast, PartrecToTM2.trNum]

lemma natBitsAux_eq (k : ℕ) :
    ∀ fuel acc, k ≤ fuel →
      natBitsAux fuel (k, acc) =
        (0, (PartrecToTM2.trNat k).reverse.map (fun g => decide (g = PartrecToTM2.Γ'.bit1)) ++ acc) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro fuel acc hkf
    cases fuel with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp [natBitsAux]
    | succ fuel =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [natBitsAux]
      · simp only [natBitsAux, hk0, ↓reduceIte]
        have hlt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
        rw [ih (k / 2) hlt fuel (decide (k % 2 = 1) :: acc) (by omega)]
        rw [trNat_pos_eq k (by omega), List.reverse_cons, List.map_append, List.map_singleton,
          List.append_assoc, List.singleton_append]
        by_cases hm : k % 2 = 1 <;> simp [hm]

lemma natBitsRev_eq (m : ℕ) :
    natBitsRev m = (PartrecToTM2.trNat m).reverse.map (fun g => decide (g = PartrecToTM2.Γ'.bit1)) := by
  unfold natBitsRev
  rw [natBitsAux_eq m m [] le_rfl, List.append_nil]

lemma primrec_natBitsRev : Primrec natBitsRev := by
  let st : ℕ × List Bool → ℕ × List Bool :=
    fun p => if p.1 = 0 then (0, p.2) else (p.1 / 2, decide (p.1 % 2 = 1) :: p.2)
  have hstep : Primrec₂ fun (_ : ℕ) (p : ℕ × List Bool) => st p := by
    dsimp only [st]
    have hcond : PrimrecPred fun x : ℕ × (ℕ × List Bool) => x.2.1 = 0 :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
    have hthen : Primrec fun x : ℕ × (ℕ × List Bool) => (0, x.2.2) :=
      (Primrec.const 0).pair (Primrec.snd.comp Primrec.snd)
    have hdiv : Primrec fun x : ℕ × (ℕ × List Bool) => x.2.1 / 2 :=
      Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)
    have hmod : Primrec fun x : ℕ × (ℕ × List Bool) => decide (x.2.1 % 2 = 1) :=
      PrimrecPred.decide (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
        (Primrec.const 1))
    have hcons : Primrec fun x : ℕ × (ℕ × List Bool) => decide (x.2.1 % 2 = 1) :: x.2.2 :=
      Primrec.list_cons.comp hmod (Primrec.snd.comp Primrec.snd)
    exact Primrec.ite hcond hthen (hdiv.pair hcons)
  have hiter : Primrec fun m : ℕ => st^[m] (m, ([] : List Bool)) :=
    Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const [])) hstep
  have hzero : ∀ n acc, st^[n] (0, acc) = (0, acc) := by
    intro n
    induction n with
    | zero => intro acc; rfl
    | succ n ih =>
      intro acc
      rw [Function.iterate_succ_apply]
      simpa [st] using ih acc
  have haux : ∀ n p, natBitsAux n p = st^[n] p := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro ⟨k, acc⟩
      rw [Function.iterate_succ_apply]
      by_cases hk : k = 0
      · subst hk; simp [natBitsAux, st, hzero]
      · simp [natBitsAux, st, hk, ih]
  exact (Primrec.snd.comp hiter).of_eq fun m => congrArg Prod.snd (haux m (m, [])).symm

lemma primrec_bitsToNat : Primrec bitsToNat := by
  have hstep : Primrec₂ fun (_ : List Bool) (p : Bool × ℕ) =>
      (if p.1 then (1 : ℕ) else 0) + 2 * p.2 := by
    have hb : Primrec fun p : List Bool × Bool × ℕ => if p.2.1 then (1 : ℕ) else 0 :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)
    have hm : Primrec fun p : List Bool × Bool × ℕ => 2 * p.2.2 :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_add.comp hb hm
  have hfold : Primrec fun l : List Bool =>
      l.foldr (fun (b : Bool) (acc : ℕ) => (if b then 1 else 0) + 2 * acc) 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) hstep
  refine hfold.of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons b l ih => simp [bitsToNat, ih]

lemma primrec_replicate_flatten (w : List Bool) :
    Primrec fun n : ℕ => (List.replicate n w).flatten := by
  have h : Primrec fun n : ℕ => ((List.range n).map fun _ => w).flatten :=
    Primrec.list_flatten.comp (Primrec.list_map Primrec.list_range (Primrec.const w))
  refine h.of_eq fun n => ?_
  congr 1
  rw [List.map_const', List.length_range]

lemma trTape_mk₁ {Γ : Type} [Inhabited Γ] {n : ℕ}
    (enc : Γ → List.Vector Bool n)
    (enc0 : enc default = List.Vector.replicate n false) (L : List Γ) :
    TM1to1.trTape enc0 (Tape.mk₁ L) = Tape.mk₁ (L.flatMap fun x => (enc x).toList) := by
  unfold Tape.mk₁ Tape.mk₂
  rw [TM1to1.trTape_mk']
  unfold TM1to1.trTape'
  simp only [ListBlank.flatMap_mk, List.flatMap_nil]

lemma trNat_mem_bit (m : ℕ) :
    ∀ g ∈ PartrecToTM2.trNat m, g = PartrecToTM2.Γ'.bit0 ∨ g = PartrecToTM2.Γ'.bit1 := by
  intro g hg
  have hne := PartrecToTM2.trNat_natEnd m g hg
  cases g <;> simp [PartrecToTM2.natEnd] at hne ⊢

/-- Compile `univPart` all the way to a finite-state 2-symbol `TM0` with a simple
    three-word bitstring input encoder. -/
theorem exists_universal_tm0 :
    ∃ (Q : ℕ) (q₀ : Fin Q) (stepTM : Fin Q → Bool → Option (Fin Q × TM0.Stmt Bool))
      (wHead wBit0 wBit1 : List Bool),
      ∀ (e : Code) (y : ℕ),
        y ∈ e.eval 0 ↔
          (StateTransition.eval (finTM0Step stepTM)
            (q₀, Tape.mk₁ (wHead ++ (natBitsRev (Nat.pair (Encodable.encode e) y)).flatMap
              (fun b => if b then wBit1 else wBit0)))).Dom := by
  classical
  -- Step 1: ToPartrec.Code for univPart
  have hpart' : @Nat.Partrec' 1 (fun v => univPart v.head) :=
    Nat.Partrec'.part_iff₁.2 univPart_partrec
  obtain ⟨c₀, hc₀⟩ := ToPartrec.Code.exists_code hpart'
  -- Step 2: Set the default TM2 state to `trNormal c₀ Cont'.halt`
  let : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c₀ PartrecToTM2.Cont'.halt⟩
  have hS2 : TM2.Supports PartrecToTM2.tr (PartrecToTM2.codeSupp c₀ PartrecToTM2.Cont'.halt) :=
    PartrecToTM2.tr_supports c₀ PartrecToTM2.Cont'.halt
  -- Step 3: TM2 -> TM1 over finite alphabet Γ₁
  let M₁ := TM2to1.tr PartrecToTM2.tr
  let S₁ := TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c₀ PartrecToTM2.Cont'.halt)
  have hS1 : TM1.Supports M₁ S₁ := TM2to1.tr_supports PartrecToTM2.tr hS2
  -- Step 4: TM1(Γ₁) -> TM1(Bool)
  let : Fintype PartrecToTM2.K' :=
    Fintype.ofEquiv (Fin 4)
      { toFun := fun i => match i.val with
          | 0 => PartrecToTM2.K'.main
          | 1 => PartrecToTM2.K'.rev
          | 2 => PartrecToTM2.K'.aux
          | _ => PartrecToTM2.K'.stack
        invFun := fun
          | .main => 0
          | .rev => 1
          | .aux => 2
          | .stack => 3
        left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
        right_inv := fun k => by cases k <;> rfl }
  let Γ₁ := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
  let : Fintype Γ₁ := by
    dsimp only [Γ₁, TM2to1.Γ']
    infer_instance
  obtain ⟨nb, enc, dec, enc0, encdec⟩ := TM1to1.exists_enc_dec (Γ := Γ₁)
  let M₁b := TM1to1.tr enc dec M₁
  let S₁b := TM1to1.trSupp M₁ S₁
  have hS1b : TM1.Supports M₁b S₁b := TM1to1.tr_supports enc dec M₁ hS1
  -- Step 5: TM1(Bool) -> TM0(Bool)
  let M₀ := TM1to0.tr M₁b
  let S₀ := TM1to0.trStmts M₁b S₁b
  have hS0 : TM0.Supports M₀ ↑S₀ := TM1to0.tr_supports M₁b hS1b
  -- Step 6: Restrict M₀ to Fin Q where Q = Fintype.card {x // x ∈ S₀}
  let Q := Fintype.card {x // x ∈ S₀}
  let eS : {x // x ∈ S₀} ≃ Fin Q := Fintype.equivFin {x // x ∈ S₀}
  let q₀ : Fin Q := eS ⟨default, hS0.1⟩
  let stepTM : Fin Q → Bool → Option (Fin Q × TM0.Stmt Bool) := fun q b =>
    match h : M₀ (eS.symm q).1 b with
    | none => none
    | some (q', st) => some (eS ⟨q', hS0.2 h (eS.symm q).2⟩, st)
  -- Three constant bit-words for the input tape encoding
  let symOf (hd : Bool) (g : PartrecToTM2.Γ') : Γ₁ :=
    (hd, Function.update (fun _ => none) PartrecToTM2.K'.main (some g))
  let wHead : List Bool := (enc (symOf true PartrecToTM2.Γ'.cons)).toList
  let wBit0 : List Bool := (enc (symOf false PartrecToTM2.Γ'.bit0)).toList
  let wBit1 : List Bool := (enc (symOf false PartrecToTM2.Γ'.bit1)).toList
  refine ⟨Q, q₀, stepTM, wHead, wBit0, wBit1, ?_⟩
  intro e y
  let m := Nat.pair (Encodable.encode e) y
  let bits := wHead ++ (natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0)
  -- Verify `bits = (TM2to1.trInit K'.main (trList [m])).flatMap (fun x => (enc x).toList)`
  have hbits : bits = (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [m])).flatMap
      (fun x => (enc x).toList) := by
    have htrInit : TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [m]) =
        symOf true PartrecToTM2.Γ'.cons ::
          (PartrecToTM2.trNat m).reverse.map (fun g => symOf false g) := by
      unfold TM2to1.trInit PartrecToTM2.trList
      dsimp only
      rw [show PartrecToTM2.trList [] = [] from rfl, List.reverse_append]
      rfl
    rw [htrInit, List.flatMap_cons, List.flatMap_map]
    dsimp only [bits, wHead]
    congr 1
    rw [natBitsRev_eq, List.flatMap_map]
    refine List.flatMap_congr ?_
    intro g hg
    rcases trNat_mem_bit m g (List.mem_reverse.1 hg) with rfl | rfl <;>
      simp [wBit0, wBit1]
  -- Equivalence chain:
  -- 1. y ∈ e.eval 0 ↔ (univPart m).Dom ↔ (c₀.eval [m]).Dom
  have hU : y ∈ e.eval 0 ↔ (c₀.eval [m]).Dom := by
    rw [← univPart_dom_iff e y]
    have hcm : c₀.eval [m] = pure <$> univPart m := hc₀ ⟨[m], rfl⟩
    rw [hcm]
    rfl
  -- 2. (c₀.eval [m]).Dom ↔ (TM2.eval PartrecToTM2.tr K'.main (trList [m])).Dom
  have hTM2 : (c₀.eval [m]).Dom ↔
      (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [m])).Dom := by
    have hinit : TM2.init (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ')
        (Λ := PartrecToTM2.Λ') (σ := Option PartrecToTM2.Γ')
        PartrecToTM2.K'.main (PartrecToTM2.trList [m]) = PartrecToTM2.init c₀ [m] := by
      unfold TM2.init PartrecToTM2.init
      congr 1
      funext k
      cases k <;> rfl
    have hev := PartrecToTM2.tr_eval c₀ [m]
    unfold TM2.eval
    rw [hinit]
    change (c₀.eval [m]).Dom ↔
      (StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c₀ [m])).Dom
    rw [hev]
    rfl
  -- 3. TM2 ↔ TM1(Γ₁)
  have hTM1 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [m])).Dom ↔
      (TM1.eval M₁ (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [m]))).Dom :=
    (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [m])).symm
  -- 4. TM1(Γ₁) ↔ TM1(Bool)
  have hTM1b : (TM1.eval M₁ (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [m]))).Dom ↔
      (TM1.eval M₁b bits).Dom := by
    have hcfg : TM1to1.trCfg
        (Λ := TM2to1.Λ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') PartrecToTM2.Λ'
          (Option PartrecToTM2.Γ'))
        (σ := Option PartrecToTM2.Γ') enc enc0
        (TM1.init (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [m]))) =
        TM1.init bits := by
      unfold TM1to1.trCfg TM1.init
      simp only [Option.map_some, hbits, trTape_mk₁ enc enc0]
      rfl
    unfold TM1.eval
    exact (StateTransition.tr_eval_dom
      (TM1to1.tr_respects (enc := enc) (dec := dec) (enc0 := enc0) (M := M₁) (encdec := encdec))
      hcfg).symm
  -- 5. TM1(Bool) ↔ TM0(Bool)
  have hTM0 : (TM1.eval M₁b bits).Dom ↔ (TM0.eval M₀ bits).Dom := by
    rw [TM1to0.tr_eval M₁b bits]
  -- 6. TM0(Bool) ↔ finTM0Step
  have hFin : (TM0.eval M₀ bits).Dom ↔
      (StateTransition.eval (finTM0Step stepTM) (q₀, Tape.mk₁ bits)).Dom := by
    unfold TM0.eval
    have hresp : StateTransition.Respects (finTM0Step stepTM) (TM0.step M₀)
        (fun a b => b = ⟨(eS.symm a.1).1, a.2⟩) := by
      intro a b hb
      subst hb
      rcases a with ⟨q, T⟩
      dsimp only [finTM0Step]
      cases hM : M₀ (eS.symm q).1 T.head with
      | none =>
        have hstep : stepTM q T.head = none := by
          dsimp only [stepTM]
          split <;> simp_all
        simp [hstep, TM0.step, hM]
      | some p =>
        rcases p with ⟨q', st⟩
        have hstep : stepTM q T.head = some (eS ⟨q', hS0.2 hM (eS.symm q).2⟩, st) := by
          dsimp only [stepTM]
          split
          · rename_i heq; rw [hM] at heq; cases heq
          · rename_i q'' st'' heq
            rw [hM] at heq
            cases heq
            rfl
        rw [hstep]
        cases st with
        | move d =>
          simp only [Option.map_some]
          refine ⟨⟨q', T.move d⟩, ?_, TransGen.single ?_⟩
          · simp [eS.symm_apply_apply]
          · simp [TM0.step, hM]
        | write b' =>
          simp only [Option.map_some]
          refine ⟨⟨q', T.write b'⟩, ?_, TransGen.single ?_⟩
          · simp [eS.symm_apply_apply]
          · simp [TM0.step, hM]
    have hinit : (TM0.init bits : TM0.Cfg Bool (TM1to0.Λ' M₁b)) = ⟨(eS.symm q₀).1, Tape.mk₁ bits⟩ := by
      simp [TM0.init, q₀, eS.symm_apply_apply]
    exact StateTransition.tr_eval_dom hresp hinit
  exact hU.trans (hTM2.trans (hTM1.trans (hTM1b.trans (hTM0.trans hFin))))

end Stage1

end Rev33H1

/-- Main solution proving `OMA.R_reversible_3_states_3_symbols_R1.H1`. -/
theorem OMA.solution : OMA.R_reversible_3_states_3_symbols_R1.H1 := by
  obtain ⟨Q, q₀, stepTM, wHead, wBit0, wBit1, hU⟩ := Rev33H1.exists_universal_tm0
  let op := Rev33H1.opOfTM0 stepTM
  let P := Rev33H1.mkCyclicProg (Rev33H1.finProd op)
  -- Precompute the fixed encoded bit-words for the initial configuration
  let encSymOf (x : Rev33H1.Sym (Fin Q × Bool)) : List Bool :=
    Rev33H1.encSym (Rev33H1.symEquivFin Q x)
  let encA_f := encSymOf (Rev33H1.symA op (q₀, false))
  let encA_t := encSymOf (Rev33H1.symA op (q₀, true))
  let encPad := encSymOf Rev33H1.Sym.pad
  let encB_f := encSymOf (Rev33H1.Sym.B (q₀, false))
  let encB_t := encSymOf (Rev33H1.Sym.B (q₀, true))
  let encb_f := encSymOf (Rev33H1.Sym.b (q₀, false))
  let encb_t := encSymOf (Rev33H1.Sym.b (q₀, true))
  let compileNat (m : ℕ) : List Bool :=
    let bits := wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0)
    let hd := bits.headI
    let R := Rev33H1.bitsToNat bits.tail
    if hd then encA_t ++ encPad ++ encB_t ++ encPad ++ (List.replicate (2 * R) encb_t).flatten
    else encA_f ++ encPad ++ encB_f ++ encPad ++ (List.replicate (2 * R) encb_f).flatten
  let f : Nat.Partrec.Code → List Bool × List Bool :=
    fun e => (compileNat (Nat.pair (Encodable.encode e) 0),
              compileNat (Nat.pair (Encodable.encode e) 1))
  -- Prove `compileNat` is primitive recursive, hence `f` is computable
  have hbits_prim : Primrec fun m : ℕ =>
      wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0) := by
    have hmap : Primrec₂ fun (_ : ℕ) (b : Bool) => if b then wBit1 else wBit0 :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
        (Primrec.const wBit1) (Primrec.const wBit0)
    exact Primrec.list_append.comp (Primrec.const wHead)
      (Primrec.list_flatMap Rev33H1.primrec_natBitsRev hmap)
  have hcompNat : Primrec compileNat := by
    have hhd : Primrec fun m : ℕ =>
        (wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0)).headI :=
      Primrec.list_headI.comp hbits_prim
    have hR : Primrec fun m : ℕ =>
        2 * Rev33H1.bitsToNat
          (wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0)).tail :=
      Primrec.nat_mul.comp (Primrec.const 2)
        (Rev33H1.primrec_bitsToNat.comp (Primrec.list_tail.comp hbits_prim))
    have hT : Primrec fun m : ℕ =>
        encA_t ++ encPad ++ encB_t ++ encPad ++
          (List.replicate (2 * Rev33H1.bitsToNat
            (wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0)).tail)
            encb_t).flatten :=
      Primrec.list_append.comp (Primrec.const (encA_t ++ encPad ++ encB_t ++ encPad))
        ((Rev33H1.primrec_replicate_flatten encb_t).comp hR)
    have hF : Primrec fun m : ℕ =>
        encA_f ++ encPad ++ encB_f ++ encPad ++
          (List.replicate (2 * Rev33H1.bitsToNat
            (wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0)).tail)
            encb_f).flatten :=
      Primrec.list_append.comp (Primrec.const (encA_f ++ encPad ++ encB_f ++ encPad))
        ((Rev33H1.primrec_replicate_flatten encb_f).comp hR)
    exact Primrec.ite (Primrec.eq.comp hhd (Primrec.const true)) hT hF
  have hf_comp : Computable f := by
    have hf1 : Primrec fun e : Nat.Partrec.Code => compileNat (Nat.pair (Encodable.encode e) 0) :=
      hcompNat.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const 0))
    have hf2 : Primrec fun e : Nat.Partrec.Code => compileNat (Nat.pair (Encodable.encode e) 1) :=
      hcompNat.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const 1))
    exact (hf1.pair hf2).to_comp
  -- Connect `compileNat m` to `encWord ((regWord op (regCfgOf (q₀, Tape.mk₁ bits))).map (symEquivFin Q))`
  have hword (m : ℕ) :
      compileNat m =
        Rev33H1.encWord
          ((Rev33H1.regWord op
            (Rev33H1.regCfgOf (q₀, Turing.Tape.mk₁
              (wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0))))).map
            (Rev33H1.symEquivFin Q)) := by
    let bits := wHead ++ (Rev33H1.natBitsRev m).flatMap (fun b => if b then wBit1 else wBit0)
    have hL : Rev33H1.listBlankToNat (Turing.Tape.mk₁ bits).left = 0 := rfl
    have hhead : (Turing.Tape.mk₁ bits).head = bits.headI := rfl
    have hR : Rev33H1.listBlankToNat (Turing.Tape.mk₁ bits).right = Rev33H1.bitsToNat bits.tail := rfl
    have hflat (y : Fin (2 + 48 * Q)) (n : ℕ) :
        Rev33H1.encWord (List.replicate n y) = (List.replicate n (Rev33H1.encSym y)).flatten := by
      unfold Rev33H1.encWord
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    dsimp only [compileNat, Rev33H1.regCfgOf]
    change (if bits.headI then
        encA_t ++ encPad ++ encB_t ++ encPad ++
          (List.replicate (2 * Rev33H1.bitsToNat bits.tail) encb_t).flatten
      else encA_f ++ encPad ++ encB_f ++ encPad ++
          (List.replicate (2 * Rev33H1.bitsToNat bits.tail) encb_f).flatten) =
      Rev33H1.encWord ((Rev33H1.regWord op ((q₀, (Turing.Tape.mk₁ bits).head),
        Rev33H1.listBlankToNat (Turing.Tape.mk₁ bits).left,
        Rev33H1.listBlankToNat (Turing.Tape.mk₁ bits).right)).map (Rev33H1.symEquivFin Q))
    rw [hL, hhead, hR]
    cases bits.headI <;>
      simp [Rev33H1.regWord, hflat, encA_f, encA_t, encPad, encB_f, encB_t, encb_f, encb_t,
        encSymOf, List.append_assoc]
  refine ⟨P, f, hf_comp, ?_⟩
  dsimp only
  intro e
  constructor
  · rw [hU e 0, Rev33H1.tm0_to_cyclicTag stepTM q₀ _, ← hword (Nat.pair (Encodable.encode e) 0)]
    rfl
  · rw [hU e 1, Rev33H1.tm0_to_cyclicTag stepTM q₀ _, ← hword (Nat.pair (Encodable.encode e) 1)]
    rfl
