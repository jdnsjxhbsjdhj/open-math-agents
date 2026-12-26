import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H3.R1.H2`

We prove that for every decision problem `T ∈ P`, the unary-padded language
`fun x => T (List.replicate (idx x) true)` (where
`idx x = x.foldr (fun b acc => 2 * acc + cond b 1 0) 1`) is decidable in linear-exponential
deterministic time `E = DTIME(2^{O(n)})` (`∃ k c, ∀ n, c.time n ≤ 2 ^ (k * n + k)`).

On input `bitEncode x` (of length `N = 3 * |x|`):
1. Decode `bitEncode x` onto `xStk = x.reverse` and initialize `uStk = [true]` (`1`).
2. Pop each bit `b` from `xStk`, doubling `uStk` and adding `cond b 1 0`, producing
   `uStk = List.replicate (idx x) true` in `≤ 3 * idx x + 3 * |x| + 1` steps.
3. Emit `bitEncode (List.replicate (idx x) true)` onto `MT.tm.k₀` (length `3 * idx x < 6 * 2^|x|`),
   leaving all 5 auxiliary stacks empty.
4. Run lifted `MT.tm` in `≤ MT.time.eval (3 * idx x) ≤ 2 ^ (O(|x|))` steps, then read its output
   bit from `MT.tm.k₁` directly onto `out` and halt.
-/

namespace OMA.PneNPR16H3R1H4R1H3R1H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1 (idx_lt_two_pow_succ)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_append :
    ∀ (a b : List Bool), bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma poly_eval_le_eval_one_mul_pow (p : Polynomial ℕ) {m : ℕ} (hm : 1 ≤ m) :
    p.eval m ≤ p.eval 1 * m ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hle)

private lemma idx_eq_foldl_reverse (x : List Bool) :
    x.reverse.foldl (fun a b => 2 * a + cond b 1 0) 1 =
    x.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldr_cons, ih]

private lemma foldl_idx_ge (l : List Bool) :
    ∀ a : ℕ, a ≤ l.foldl (fun acc b => 2 * acc + cond b 1 0) a := by
  induction l with
  | nil => intro a; exact le_refl a
  | cons b t ih =>
    intro a
    simp only [List.foldl_cons]
    exact (by omega : a ≤ 2 * a + cond b 1 0).trans (ih _)

private inductive PPK
  | inp | xStk | uStk | tmp | out
  deriving DecidableEq

private instance : Fintype PPK :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .xStk | 2 => .uStk | 3 => .tmp | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .xStk => ⟨1, by decide⟩ | .uStk => ⟨2, by decide⟩
        | .tmp => ⟨3, by decide⟩ | .out => ⟨4, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure PPreStks where
  inp  : List Bool := []
  xStk : List Bool := []
  uStk : List Bool := []
  tmp  : List Bool := []
  out  : List Bool := []

private def PPreStks.get (st : PPreStks) : PPK → List Bool
  | .inp => st.inp | .xStk => st.xStk | .uStk => st.uStk | .tmp => st.tmp | .out => st.out

private def PPreStks.set (st : PPreStks) (k : PPK) (v : List Bool) : PPreStks :=
  match k with
  | .inp => { st with inp := v } | .xStk => { st with xStk := v }
  | .uStk => { st with uStk := v } | .tmp => { st with tmp := v }
  | .out => { st with out := v }

@[simp] private lemma PPreStks.get_set_self (st : PPreStks) (k : PPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma PPreStks.get_set_ne (st : PPreStks) {k₁ k₂ : PPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

private inductive PLab
  | decodeX | buildOuter | buildDouble | buildRest | emitT | afterMT
  deriving DecidableEq

private instance : Fintype PLab :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i => match i.1 with
        | 0 => .decodeX | 1 => .buildOuter | 2 => .buildDouble
        | 3 => .buildRest | 4 => .emitT | _ => .afterMT
      invFun := fun
        | .decodeX => ⟨0, by decide⟩ | .buildOuter => ⟨1, by decide⟩
        | .buildDouble => ⟨2, by decide⟩ | .buildRest => ⟨3, by decide⟩
        | .emitT => ⟨4, by decide⟩ | .afterMT => ⟨5, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private instance : Inhabited PLab := ⟨.decodeX⟩

section PadMachine

variable {T : DecisionProblem}
variable (MT : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode T)

local instance : DecidableEq MT.tm.K := MT.tm.kDecidableEq
local instance : Fintype MT.tm.K := MT.tm.kFin
local instance : Fintype MT.tm.Λ := MT.tm.ΛFin
local instance : Fintype MT.tm.σ := MT.tm.σFin
local instance : Fintype (MT.tm.Γ MT.tm.k₀) := MT.tm.Γk₀Fin

private abbrev PK := PPK ⊕ MT.tm.K
private abbrev PΓ : PK MT → Type
  | .inl _ => Bool
  | .inr k => MT.tm.Γ k
private abbrev PΛ := PLab ⊕ MT.tm.Λ
private abbrev Pσ := Option Bool ⊕ MT.tm.σ

private def pOpt : Pσ MT → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMTStmt :
    TM2.Stmt MT.tm.Γ MT.tm.Λ MT.tm.σ → TM2.Stmt (PΓ MT) (PΛ MT) (Pσ MT)
  | .push k f q =>
      .push (.inr k) (fun v => match v with | .inr s => f s | .inl _ => f MT.tm.initialState)
        (liftMTStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMTStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMTStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v) (liftMTStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMTStmt q₁) (liftMTStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr MT.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .afterMT)

open Turing.TM2.Stmt in
private def padProg : PΛ MT → TM2.Stmt (PΓ MT) (PΛ MT) (Pσ MT)
  | .inr l => liftMTStmt MT (MT.tm.m l)
  | .inl .decodeX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (pOpt MT v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .xStk) (fun v => (pOpt MT v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeX)
      (push (.inl .uStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildOuter))
  | .inl .buildOuter =>
    pop (.inl .xStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt MT v).isSome)
      (branch (fun v => (pOpt MT v).getD false)
        (push (.inl .tmp) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .buildDouble))
        (load (fun _ => .inl none) (goto fun _ => .inl .buildDouble)))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitT))
  | .inl .buildDouble =>
    pop (.inl .uStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt MT v).isSome)
      (push (.inl .tmp) (fun _ => true) <|
       push (.inl .tmp) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildDouble))
      (load (fun _ => .inl none) (goto fun _ => .inl .buildRest))
  | .inl .buildRest =>
    pop (.inl .tmp) (fun _ o => .inl o) <|
    branch (fun v => (pOpt MT v).isSome)
      (push (.inl .uStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildRest))
      (load (fun _ => .inl none) (goto fun _ => .inl .buildOuter))
  | .inl .emitT =>
    pop (.inl .uStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt MT v).isSome)
      (push (.inr MT.tm.k₀) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr MT.tm.k₀) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr MT.tm.k₀) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitT))
      (load (fun _ => .inr MT.tm.initialState) (goto fun _ => .inr MT.tm.main))
  | .inl .afterMT =>
    pop (.inr MT.tm.k₁) (fun _ o => .inl (o.map MT.outputAlphabet.toFun)) <|
    push (.inl .out) (fun v => (pOpt MT v).getD false) <|
    load (fun _ => .inl none) halt

private def padTM : FinTM2 where
  K := PK MT
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := PΓ MT
  Λ := PΛ MT
  main := .inl .decodeX
  σ := Pσ MT
  initialState := .inl none
  m := padProg MT

private abbrev PCfg := TM2.Cfg (PΓ MT) (PΛ MT) (Pσ MT)

private def mkPStk (st : PPreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) :
    ∀ k : PK MT, List (PΓ MT k)
  | .inl k => st.get k
  | .inr k => sm k

private def empMT : ∀ k : MT.tm.K, List (MT.tm.Γ k) := fun _ => []

private def mkPCfg (l : Option (PΛ MT)) (v : Pσ MT) (st : PPreStks)
    (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) : PCfg MT :=
  ⟨l, v, mkPStk MT st sm⟩

@[simp] private lemma mkPStk_inl (st : PPreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k))
    (k : PPK) : mkPStk MT st sm (.inl k) = st.get k := rfl

@[simp] private lemma mkPStk_inr (st : PPreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k))
    (k : MT.tm.K) : mkPStk MT st sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkPStk_inl (st : PPreStks)
    (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) (k : PPK) (val : List Bool) :
    Function.update (mkPStk MT st sm) (.inl k) val = mkPStk MT (st.set k val) sm := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkPStk_inr (st : PPreStks)
    (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) (k : MT.tm.K) (val : List (MT.tm.Γ k)) :
    Function.update (mkPStk MT st sm) (.inr k) val =
    mkPStk MT st (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq sm k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private def pStepIter (t : ℕ) (cfg : PCfg MT) : Option (PCfg MT) :=
  (fun o => Option.bind o (TM2.step (padProg MT)))^[t] (some cfg)

private lemma pStepIter_succ (t : ℕ) (cfg cfg' : PCfg MT)
    (h : TM2.step (padProg MT) cfg = some cfg') :
    pStepIter MT (t + 1) cfg = pStepIter MT t cfg' := by
  unfold pStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma pStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : PCfg MT} {res : Option (PCfg MT)}
    (h1 : pStepIter MT t1 cfg = some cfg1) (h2 : pStepIter MT t2 cfg1 = res) :
    pStepIter MT (t1 + t2) cfg = res := by
  unfold pStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private def liftMTCfg (cfg : MT.tm.Cfg) : PCfg MT :=
  match cfg.l with
  | some l => mkPCfg MT (some (.inr l)) (.inr cfg.var) {} cfg.stk
  | none => mkPCfg MT (some (.inl .afterMT)) (.inl none) {} cfg.stk

private lemma stepAux_liftMTStmt
    (s : TM2.Stmt MT.tm.Γ MT.tm.Λ MT.tm.σ)
    (v : MT.tm.σ) (S : ∀ k : MT.tm.K, List (MT.tm.Γ k)) :
    TM2.stepAux (liftMTStmt MT s) (.inr v) (mkPStk MT {} S) =
    liftMTCfg MT (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMTStmt, TM2.stepAux, mkPStk_inr, update_mkPStk_inr]
    have hfun : @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) (Classical.decEq MT.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMTStmt, TM2.stepAux, mkPStk_inr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMTStmt, TM2.stepAux, mkPStk_inr, update_mkPStk_inr]
    have hfun : @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq S k (S k).tail =
        @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) (Classical.decEq MT.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMTStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMTStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMTStmt, TM2.stepAux, liftMTCfg, mkPCfg]
  | halt => simp [liftMTStmt, TM2.stepAux, liftMTCfg, mkPCfg]

private lemma run_MT_iter :
    ∀ (t : ℕ) (cfg cfg' : MT.tm.Cfg),
      (fun o => Option.bind o MT.tm.step)^[t] (some cfg) = some cfg' →
      pStepIter MT t (liftMTCfg MT cfg) = some (liftMTCfg MT cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o MT.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : MT.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : MT.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (padProg MT) (liftMTCfg MT ⟨some l, v, S⟩) =
            some (liftMTCfg MT cfg1) := by
          simp only [liftMTCfg, TM2.step, padProg, mkPCfg]
          rw [stepAux_liftMTStmt]
          have hst' : some (TM2.stepAux (MT.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [pStepIter_succ MT t _ _ hstep]
        exact ih cfg1 cfg' h

private lemma run_decodeX :
    ∀ (x acc : List Bool),
      pStepIter MT (x.length + 1)
        (mkPCfg MT (some (.inl .decodeX)) (.inl none) { inp := bitEncode x, xStk := acc } (empMT MT)) =
      some (mkPCfg MT (some (.inl .buildOuter)) (.inl none)
        { xStk := x.reverse ++ acc, uStk := [true] } (empMT MT)) := by
  intro x; induction x with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pStepIter_succ MT 0 _ _ ?_
    simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, bitEncode_list_nil,
      PPreStks.get, PPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (padProg MT)
        (mkPCfg MT (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode (b :: t), xStk := acc } (empMT MT)) =
      some (mkPCfg MT (some (.inl .decodeX)) (.inl none)
        { inp := bitEncode t, xStk := b :: acc } (empMT MT)) := by
      simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, bitEncode_list_cons,
        PPreStks.get, PPreStks.set]
    rw [pStepIter_succ MT (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_buildDouble (xStk : List Bool) :
    ∀ (a b : ℕ),
      pStepIter MT (a + 1)
        (mkPCfg MT (some (.inl .buildDouble)) (.inl none)
          { xStk := xStk, uStk := List.replicate a true, tmp := List.replicate b true } (empMT MT)) =
      some (mkPCfg MT (some (.inl .buildRest)) (.inl none)
        { xStk := xStk, uStk := [], tmp := List.replicate (2 * a + b) true } (empMT MT)) := by
  intro a; induction a with
  | zero =>
    intro b
    rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add]
    refine pStepIter_succ MT 0 _ _ ?_
    simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (padProg MT)
        (mkPCfg MT (some (.inl .buildDouble)) (.inl none)
          { xStk := xStk, uStk := List.replicate (a + 1) true, tmp := List.replicate b true }
          (empMT MT)) =
      some (mkPCfg MT (some (.inl .buildDouble)) (.inl none)
        { xStk := xStk, uStk := List.replicate a true, tmp := List.replicate (b + 2) true }
        (empMT MT)) := by
      simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    rw [pStepIter_succ MT (a + 1) _ _ hst, ih (b + 2)]
    rw [show 2 * a + (b + 2) = 2 * (a + 1) + b by omega]

private lemma run_buildRest (xStk : List Bool) :
    ∀ (a b : ℕ),
      pStepIter MT (a + 1)
        (mkPCfg MT (some (.inl .buildRest)) (.inl none)
          { xStk := xStk, uStk := List.replicate b true, tmp := List.replicate a true } (empMT MT)) =
      some (mkPCfg MT (some (.inl .buildOuter)) (.inl none)
        { xStk := xStk, uStk := List.replicate (a + b) true, tmp := [] } (empMT MT)) := by
  intro a; induction a with
  | zero =>
    intro b
    rw [Nat.zero_add]
    refine pStepIter_succ MT 0 _ _ ?_
    simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (padProg MT)
        (mkPCfg MT (some (.inl .buildRest)) (.inl none)
          { xStk := xStk, uStk := List.replicate b true, tmp := List.replicate (a + 1) true }
          (empMT MT)) =
      some (mkPCfg MT (some (.inl .buildRest)) (.inl none)
        { xStk := xStk, uStk := List.replicate (b + 1) true, tmp := List.replicate a true }
        (empMT MT)) := by
      simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    rw [pStepIter_succ MT (a + 1) _ _ hst, ih (b + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_buildOuter :
    ∀ (l : List Bool) (a : ℕ),
      ∃ t ≤ 3 * (l.foldl (fun acc b => 2 * acc + cond b 1 0) a - a) + 3 * l.length + 1,
        pStepIter MT t
          (mkPCfg MT (some (.inl .buildOuter)) (.inl none)
            { xStk := l, uStk := List.replicate a true } (empMT MT)) =
        some (mkPCfg MT (some (.inl .emitT)) (.inl none)
          { uStk := List.replicate (l.foldl (fun acc b => 2 * acc + cond b 1 0) a) true }
          (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro a
    refine ⟨1, by omega, pStepIter_succ MT 0 _ _ ?_⟩
    simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | cons b t ih =>
    intro a
    let r : ℕ := cond b 1 0
    have s1 : pStepIter MT 1
        (mkPCfg MT (some (.inl .buildOuter)) (.inl none)
          { xStk := b :: t, uStk := List.replicate a true } (empMT MT)) =
        some (mkPCfg MT (some (.inl .buildDouble)) (.inl none)
          { xStk := t, uStk := List.replicate a true, tmp := List.replicate r true } (empMT MT)) := by
      cases b
      · refine pStepIter_succ MT 0 _ _ ?_
        simp [r, TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
      · refine pStepIter_succ MT 0 _ _ ?_
        simp [r, TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
    have s2 := run_buildDouble MT t a r
    have s3 := run_buildRest MT t (2 * a + r) 0
    simp only [List.replicate_zero, Nat.add_zero] at s3
    obtain ⟨t', ht', s4⟩ := ih (2 * a + r)
    have c1 := pStepIter_trans MT s1 s2
    have c2 := pStepIter_trans MT c1 s3
    have c3 := pStepIter_trans MT c2 s4
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨_, ?_, c3⟩
    have hge : 2 * a + r ≤ t.foldl (fun acc b => 2 * acc + cond b 1 0) (2 * a + r) :=
      foldl_idx_ge t (2 * a + r)
    have hr : r ≤ 1 := by cases b <;> simp [r]
    dsimp only [r] at ht' hge hr ⊢
    omega

private lemma run_emitT :
    ∀ (k : ℕ) (acc : List (MT.tm.Γ MT.tm.k₀)),
      pStepIter MT (k + 1)
        (mkPCfg MT (some (.inl .emitT)) (.inl none)
          { uStk := List.replicate k true }
          (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
            (empMT MT) MT.tm.k₀ acc)) =
      some (mkPCfg MT (some (.inr MT.tm.main)) (.inr MT.tm.initialState) {}
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₀
          (List.map MT.inputAlphabet.invFun (bitEncode (List.replicate k true)) ++ acc))) := by
  intro k; induction k with
  | zero =>
    intro acc
    rw [Nat.zero_add, List.replicate_zero, bitEncode_list_nil, List.map_nil, List.nil_append]
    refine pStepIter_succ MT 0 _ _ ?_
    simp [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro acc
    have hst : TM2.step (padProg MT)
        (mkPCfg MT (some (.inl .emitT)) (.inl none)
          { uStk := List.replicate (k + 1) true }
          (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
            (empMT MT) MT.tm.k₀ acc)) =
      some (mkPCfg MT (some (.inl .emitT)) (.inl none)
        { uStk := List.replicate k true }
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₀
          (MT.inputAlphabet.invFun true :: MT.inputAlphabet.invFun true ::
            MT.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, mkPStk_inl, update_mkPStk_inl,
        mkPStk_inr, update_mkPStk_inr, PPreStks.get, PPreStks.set, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
        Function.update_self, Function.update_idem]
    rw [pStepIter_succ MT (k + 1) _ _ hst, ih]
    have hrep : bitEncode (List.replicate (k + 1) true) =
        bitEncode (List.replicate k true) ++ [true, true, false] := by
      rw [List.replicate_succ', bitEncode_list_append]; rfl
    rw [hrep, List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.cons_append, List.cons_append, List.nil_append]

private def padExp : ℕ :=
  4 * MT.time.natDegree + MT.time.eval 1 + 6

private lemma pad_exists_steps (x : List Bool) :
    ∃ t ≤ 2 ^ (padExp MT * (bitEncode x).length + padExp MT),
      pStepIter MT t
        (initList (padTM MT) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (padTM MT)
        (List.map (Equiv.refl Bool).invFun
          [T (List.replicate (x.foldr (fun b acc => 2 * acc + cond b 1 0) 1) true)])) := by
  set idxX := x.foldr (fun b acc => 2 * acc + cond b 1 0) 1
  set N := (bitEncode x).length
  have hN : N = 3 * x.length := bitEncode_list_len x
  have hinit : initList (padTM MT) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      mkPCfg MT (some (.inl .decodeX)) (.inl none) { inp := bitEncode x } (empMT MT) := by
    dsimp only [initList, mkPCfg, padTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkPStk, PPreStks.get]
    · simp [mkPStk, empMT]
  have s1 := run_decodeX MT x []
  simp only [List.append_nil] at s1
  obtain ⟨tB, htB, s2⟩ := run_buildOuter MT x.reverse 1
  simp only [List.length_reverse, idx_eq_foldl_reverse, List.replicate_one] at htB s2
  have s3 := run_emitT MT idxX []
  simp only [List.append_nil] at s3
  have hempK0 : (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
      (empMT MT) MT.tm.k₀ []) = empMT MT := by
    funext k; dsimp only [Function.update, empMT]; split_ifs with h
    · subst h; rfl
    · rfl
  rw [hempK0] at s3
  have hmt := MT.outputsFun (List.replicate idxX true)
  have hmt_init :
      mkPCfg MT (some (.inr MT.tm.main)) (.inr MT.tm.initialState) {}
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₀
          (List.map MT.inputAlphabet.invFun (bitEncode (List.replicate idxX true)))) =
      liftMTCfg MT
        (initList MT.tm (List.map MT.inputAlphabet.invFun (bitEncode (List.replicate idxX true)))) := by
    dsimp only [liftMTCfg, initList, mkPCfg]
    congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkPStk, Function.update, empMT]; split_ifs with h
      · subst h; rfl
      · rfl
  have hmt_halt :
      liftMTCfg MT
        (haltList MT.tm (List.map MT.outputAlphabet.invFun (bitEncode (T (List.replicate idxX true))))) =
      mkPCfg MT (some (.inl .afterMT)) (.inl none) {}
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₁ [MT.outputAlphabet.invFun (T (List.replicate idxX true))]) := by
    dsimp only [liftMTCfg, haltList, mkPCfg, bitEncode_bool, List.map_cons, List.map_nil]
    congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkPStk, Function.update, empMT]; split_ifs with h
      · subst h; rfl
      · rfl
  have s4 := run_MT_iter MT hmt.steps _ _ hmt.evals_in_steps
  dsimp only [bitEncode] at hmt_init hmt_halt
  rw [← hmt_init, hmt_halt] at s4
  have hAfter : TM2.step (padProg MT)
      (mkPCfg MT (some (.inl .afterMT)) (.inl none) {}
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₁ [MT.outputAlphabet.invFun (T (List.replicate idxX true))])) =
    some (haltList (padTM MT)
      (List.map (Equiv.refl Bool).invFun [T (List.replicate idxX true)])) := by
    have hinv := MT.outputAlphabet.right_inv (T (List.replicate idxX true))
    simp only [TM2.step, padProg, TM2.stepAux, mkPCfg, pOpt, mkPStk_inr,
      Function.update_self, List.head?_cons, Option.map_some, update_mkPStk_inr,
      List.tail_cons, Option.getD_some, hinv, mkPStk_inl, update_mkPStk_inl,
      PPreStks.get, PPreStks.set, haltList, padTM, List.map_cons, List.map_nil]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkPStk]
      by_cases h : j = MT.tm.k₁
      · subst h; simp [Function.update]
      · simp [Function.update, h, empMT]
  have s5 : pStepIter MT 1 _ = some _ := pStepIter_succ MT 0 _ _ hAfter
  have cAll := pStepIter_trans MT
    (pStepIter_trans MT (pStepIter_trans MT s1 s2) s3)
    (pStepIter_trans MT s4 s5)
  rw [← hinit] at cAll
  refine ⟨_, ?_, cAll⟩
  -- Exponential time bound: total steps ≤ 2 ^ (padExp MT * N + padExp MT)
  have hidx_lt : idxX < 2 ^ (x.length + 1) := idx_lt_two_pow_succ x
  have hidx_pow : idxX ≤ 2 * 2 ^ x.length := by
    rw [pow_succ'] at hidx_lt; omega
  have hx_pow : x.length ≤ 2 ^ x.length := Nat.lt_two_pow_self.le
  have h1_pow : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  set d := MT.time.natDegree
  set E1 := MT.time.eval 1
  have hmt_le : hmt.steps ≤ 2 ^ (d * x.length + 3 * d + E1) := by
    have h0 := hmt.steps_le_m
    have hlen : (bitEncode (List.replicate idxX true)).length ≤ 2 ^ (x.length + 3) := by
      have hl := bitEncode_list_len (List.replicate idxX true)
      simp only [List.length_replicate] at hl
      have h8 : 2 ^ (x.length + 3) = 8 * 2 ^ x.length := by
        rw [pow_add]; ring
      omega
    dsimp only [bitEncode] at hlen ⊢
    have h1 := h0.trans (eval_mono_nat MT.time hlen)
    have h2 := h1.trans (poly_eval_le_eval_one_mul_pow MT.time (Nat.one_le_two_pow))
    have h3 : E1 ≤ 2 ^ E1 := Nat.lt_two_pow_self.le
    have h4 : E1 * (2 ^ (x.length + 3)) ^ d ≤ 2 ^ E1 * (2 ^ (x.length + 3)) ^ d :=
      Nat.mul_le_mul_right _ h3
    have h5 : 2 ^ E1 * (2 ^ (x.length + 3)) ^ d = 2 ^ (d * x.length + 3 * d + E1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    exact h2.trans (h4.trans (le_of_eq h5))
  have hoverhead : (x.length + 1) + tB + (idxX + 1) + 1 ≤ 2 ^ (x.length + 4) := by
    have h16 : 2 ^ (x.length + 4) = 16 * 2 ^ x.length := by rw [pow_add]; ring
    omega
  set M := padExp MT * N + padExp MT
  have hM1 : x.length + 4 + 1 ≤ M := by
    dsimp only [M, padExp]; rw [hN]; nlinarith
  have hM2 : d * x.length + 3 * d + E1 + 1 ≤ M := by
    dsimp only [M, padExp, d, E1]; rw [hN]; nlinarith
  have hA : 2 ^ (x.length + 4) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : 2 ^ (d * x.length + 3 * d + E1) ≤ 2 ^ (M - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2M : 2 ^ (M - 1) + 2 ^ (M - 1) = 2 ^ M := by
    have hMpos : 1 ≤ M := by omega
    conv_rhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    omega
  omega

private noncomputable def padComputable :
    TM2ComputableInTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun x : List Bool =>
        T (List.replicate (x.foldr (fun b acc => 2 * acc + cond b 1 0) 1) true)) where
  tm := padTM MT
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := fun n => 2 ^ (padExp MT * n + padExp MT)
  outputsFun x :=
    { steps := (pad_exists_steps MT x).choose
      evals_in_steps := (pad_exists_steps MT x).choose_spec.2
      steps_le_m := (pad_exists_steps MT x).choose_spec.1 }

end PadMachine

end OMA.PneNPR16H3R1H4R1H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1.H2 := by
  intro T ⟨MT⟩
  exact ⟨OMA.PneNPR16H3R1H4R1H3R1H2.padExp MT,
    OMA.PneNPR16H3R1H4R1H3R1H2.padComputable MT,
    fun _ => le_refl _⟩
