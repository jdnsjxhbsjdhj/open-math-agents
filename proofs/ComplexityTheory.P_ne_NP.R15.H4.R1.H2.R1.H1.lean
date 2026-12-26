import OMAReductions.R_ComplexityTheory_P_ne_NP_R15_H4_R1_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R15.H4.R1.H2.R1.H1`

We prove that for every polynomial-time decision problem `D : List Bool → Bool`, the Turing
reduction `gaFromGNI D` (parsing `n` in unary and an `n × n` adjacency matrix `A`, checking
`2 ≤ n`, `|A| = n²`, looplessness, and symmetry, then querying
`!D (encUnary n ++ A.set (u * n + u) true ++ A.set (v * n + v) true)` over all `0 ≤ v < u < n`)
is computable in polynomial time (`IsPolyTime`).

Because `n² = |A| ≤ |x|`, both the symmetry check and the oracle loop execute at most `n² ≤ |x|`
iterations, and each oracle query has encoded length `≤ 2 * (bitEncode x).length`, yielding a
total polynomial time bound `80 * N² + 120 * N + 100 + N * Md.time.eval (2 * N)`.
-/

namespace OMA.PneNPR15H4R1H2R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private def gUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def gEncUnary (k : ℕ) : List Bool := List.replicate k true ++ [false]

private def gIsSimple (n : ℕ) (A : List Bool) : Bool :=
  (List.range n).all (fun i => !(A[i * n + i]?.getD false)) &&
  (List.range n).all (fun i => (List.range i).all fun j =>
    A[i * n + j]?.getD false == A[j * n + i]?.getD false)

private def gaFromGNI (D : DecisionProblem) (x : List Bool) : Bool :=
  match gUnary x with
  | none => false
  | some (n, A) =>
    if decide (2 ≤ n ∧ A.length = n * n) && gIsSimple n A then
      (List.range n).any fun u =>
        (List.range u).any fun v =>
          !D (gEncUnary n ++ A.set (u * n + u) true ++ A.set (v * n + v) true)
    else false

private lemma gUnary_nil : gUnary [] = none := rfl
private lemma gUnary_false (t : List Bool) : gUnary (false :: t) = some (0, t) := rfl
private lemma gUnary_true (t : List Bool) :
    gUnary (true :: t) = (gUnary t).map (fun p => (p.1 + 1, p.2)) := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma gUnary_len : ∀ bs k rest, gUnary bs = some (k, rest) → k + 1 + rest.length = bs.length := by
  intro bs; induction bs with
  | nil => intro k rest h; cases h
  | cons b r ih =>
    intro k rest h
    cases b with
    | false =>
      rw [gUnary_false] at h; cases h; simp only [List.length_cons]; omega
    | true =>
      rw [gUnary_true] at h
      cases hr : gUnary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hk := ih p.1 p.2 hr
        simp only [List.length_cons]; omega

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]; exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma replicate_true_append_cons (k : ℕ) (acc : List Bool) :
    List.replicate k true ++ (true :: acc) = List.replicate (k + 1) true ++ acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    rfl

private lemma set_append_cons_rev :
    ∀ (idx : ℕ) (xs acc1 acc2 : List Bool),
      idx < xs.length →
      (xs.take idx).reverse ++ acc1 = (xs.take idx).reverse ++ acc1 ∧
      ((xs.drop (idx + 1)).reverse ++ (true :: ((xs.take idx).reverse ++ acc1)) =
        (xs.set idx true).reverse ++ acc1) ∧
      ((xs.drop (idx + 1)).reverse ++ ((xs[idx]?.getD false) :: ((xs.take idx).reverse ++ acc2)) =
        xs.reverse ++ acc2) := by
  intro idx; induction idx with
  | zero =>
    intro xs acc1 acc2 hlt
    cases xs with
    | nil => simp at hlt
    | cons b t =>
      refine ⟨rfl, ?_, ?_⟩
      · simp [List.set]
      · simp
  | succ k ih =>
    intro xs acc1 acc2 hlt
    cases xs with
    | nil => simp at hlt
    | cons b t =>
      simp only [List.length_cons] at hlt
      obtain ⟨_, h1, h2⟩ := ih t (b :: acc1) (b :: acc2) (by omega)
      refine ⟨rfl, ?_, ?_⟩
      · simp only [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.set_cons_succ] at h1 ⊢
        exact h1
      · simp only [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.getElem?_cons_succ] at h2 ⊢
        exact h2

private inductive GPK
  | inp | nStk | uStk | vStk | cntStk | idxStk | tmp1 | tmp2 | bitStk | out
  deriving DecidableEq

private instance : Fintype GPK :=
  Fintype.ofEquiv (Fin 10)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .nStk | 2 => .uStk | 3 => .vStk | 4 => .cntStk
        | 5 => .idxStk | 6 => .tmp1 | 7 => .tmp2 | 8 => .bitStk | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .nStk => ⟨1, by decide⟩ | .uStk => ⟨2, by decide⟩
        | .vStk => ⟨3, by decide⟩ | .cntStk => ⟨4, by decide⟩ | .idxStk => ⟨5, by decide⟩
        | .tmp1 => ⟨6, by decide⟩ | .tmp2 => ⟨7, by decide⟩ | .bitStk => ⟨8, by decide⟩
        | .out => ⟨9, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure GPreStks where
  inp    : List Bool := []
  nStk   : List Bool := []
  uStk   : List Bool := []
  vStk   : List Bool := []
  cntStk : List Bool := []
  idxStk : List Bool := []
  tmp1   : List Bool := []
  tmp2   : List Bool := []
  bitStk : List Bool := []
  out    : List Bool := []

private def GPreStks.get (st : GPreStks) : GPK → List Bool
  | .inp => st.inp | .nStk => st.nStk | .uStk => st.uStk | .vStk => st.vStk
  | .cntStk => st.cntStk | .idxStk => st.idxStk | .tmp1 => st.tmp1 | .tmp2 => st.tmp2
  | .bitStk => st.bitStk | .out => st.out

private def GPreStks.set (st : GPreStks) (k : GPK) (v : List Bool) : GPreStks :=
  match k with
  | .inp => { st with inp := v } | .nStk => { st with nStk := v }
  | .uStk => { st with uStk := v } | .vStk => { st with vStk := v }
  | .cntStk => { st with cntStk := v } | .idxStk => { st with idxStk := v }
  | .tmp1 => { st with tmp1 := v } | .tmp2 => { st with tmp2 := v }
  | .bitStk => { st with bitStk := v } | .out => { st with out := v }

@[simp] private lemma GPreStks.get_set_self (st : GPreStks) (k : GPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma GPreStks.get_set_ne (st : GPreStks) {k₁ k₂ : GPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma GPreStks.set_set_self (st : GPreStks) (k : GPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private def GPreStks.totalLen (st : GPreStks) : ℕ :=
  st.inp.length + st.nStk.length + st.uStk.length + st.vStk.length +
  st.cntStk.length + st.idxStk.length + st.tmp1.length + st.tmp2.length + st.bitStk.length

private def gpkOfFin : Fin 9 → GPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .nStk | ⟨2, _⟩ => .uStk | ⟨3, _⟩ => .vStk
  | ⟨4, _⟩ => .cntStk | ⟨5, _⟩ => .idxStk | ⟨6, _⟩ => .tmp1 | ⟨7, _⟩ => .tmp2
  | ⟨8, _⟩ => .bitStk

private inductive MulRet
  | checkLen | diag | sym1 | sym2 | emitV | emitU
  deriving DecidableEq

private instance : Fintype MulRet :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i => match i.1 with
        | 0 => .checkLen | 1 => .diag | 2 => .sym1 | 3 => .sym2 | 4 => .emitV | _ => .emitU
      invFun := fun
        | .checkLen => 0 | .diag => 1 | .sym1 => 2 | .sym2 => 3 | .emitV => 4 | .emitU => 5
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun r => by cases r <;> rfl }

private inductive LookRet
  | diag | sym1 | sym2
  deriving DecidableEq

private instance : Fintype LookRet :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .diag | 1 => .sym1 | _ => .sym2
      invFun := fun | .diag => 0 | .sym1 => 1 | .sym2 => 2
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun r => by cases r <;> rfl }

private inductive DupOp
  | nToCnt | nToUSimple | uToCntIdxDiag | uToVSym | uToCntSym1 | vToIdxSym1
  | vToCntSym2 | uToIdxSym2 | nToUQuery | uToVQuery | vToCntIdxEmitV | uToCntIdxEmitU
  deriving DecidableEq

private instance : Fintype DupOp :=
  Fintype.ofEquiv (Fin 12)
    { toFun := fun i => match i.1 with
        | 0 => .nToCnt | 1 => .nToUSimple | 2 => .uToCntIdxDiag | 3 => .uToVSym
        | 4 => .uToCntSym1 | 5 => .vToIdxSym1 | 6 => .vToCntSym2 | 7 => .uToIdxSym2
        | 8 => .nToUQuery | 9 => .uToVQuery | 10 => .vToCntIdxEmitV | _ => .uToCntIdxEmitU
      invFun := fun
        | .nToCnt => 0 | .nToUSimple => 1 | .uToCntIdxDiag => 2 | .uToVSym => 3
        | .uToCntSym1 => 4 | .vToIdxSym1 => 5 | .vToCntSym2 => 6 | .uToIdxSym2 => 7
        | .nToUQuery => 8 | .uToVQuery => 9 | .vToCntIdxEmitV => 10 | .uToCntIdxEmitU => 11
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun o => by cases o <;> rfl }

private inductive GLab
  | decodeX | revX | parseN | checkGe2 | cmpALen | restALen
  | simpleOuter | afterDiag | symInner | afterSym2
  | queryOuter | queryInner | emitNMove | emitNRest | afterOracle
  | mulOuter (r : MulRet) | mulInner (r : MulRet) | mulRestN (r : MulRet)
  | lookupStep (r : LookRet) | lookupRest (r : LookRet)
  | dupMove (op : DupOp) | dupRest (op : DupOp)
  | setScan (isU : Bool) | setScanRest (isU : Bool) | setEmit (isU : Bool) | setRestA (isU : Bool)
  | drainAll (res : Bool) (idx : Fin 9)
  deriving DecidableEq

private def gLabEquiv :
    GLab ≃ (Fin 15 ⊕ (Fin 3 × MulRet)) ⊕
           ((Fin 2 × LookRet) ⊕ ((Fin 2 × DupOp) ⊕ ((Fin 4 × Bool) ⊕ (Bool × Fin 9)))) where
  toFun
    | .decodeX => .inl (.inl 0) | .revX => .inl (.inl 1) | .parseN => .inl (.inl 2)
    | .checkGe2 => .inl (.inl 3) | .cmpALen => .inl (.inl 4) | .restALen => .inl (.inl 5)
    | .simpleOuter => .inl (.inl 6) | .afterDiag => .inl (.inl 7) | .symInner => .inl (.inl 8)
    | .afterSym2 => .inl (.inl 9) | .queryOuter => .inl (.inl 10) | .queryInner => .inl (.inl 11)
    | .emitNMove => .inl (.inl 12) | .emitNRest => .inl (.inl 13) | .afterOracle => .inl (.inl 14)
    | .mulOuter r => .inl (.inr (0, r)) | .mulInner r => .inl (.inr (1, r))
    | .mulRestN r => .inl (.inr (2, r))
    | .lookupStep r => .inr (.inl (0, r)) | .lookupRest r => .inr (.inl (1, r))
    | .dupMove o => .inr (.inr (.inl (0, o))) | .dupRest o => .inr (.inr (.inl (1, o)))
    | .setScan b => .inr (.inr (.inr (.inl (0, b))))
    | .setScanRest b => .inr (.inr (.inr (.inl (1, b))))
    | .setEmit b => .inr (.inr (.inr (.inl (2, b))))
    | .setRestA b => .inr (.inr (.inr (.inl (3, b))))
    | .drainAll b i => .inr (.inr (.inr (.inr (b, i))))
  invFun
    | .inl (.inl i) => match i.1 with
      | 0 => .decodeX | 1 => .revX | 2 => .parseN | 3 => .checkGe2 | 4 => .cmpALen
      | 5 => .restALen | 6 => .simpleOuter | 7 => .afterDiag | 8 => .symInner
      | 9 => .afterSym2 | 10 => .queryOuter | 11 => .queryInner | 12 => .emitNMove
      | 13 => .emitNRest | _ => .afterOracle
    | .inl (.inr (i, r)) => match i.1 with | 0 => .mulOuter r | 1 => .mulInner r | _ => .mulRestN r
    | .inr (.inl (i, r)) => match i.1 with | 0 => .lookupStep r | _ => .lookupRest r
    | .inr (.inr (.inl (i, o))) => match i.1 with | 0 => .dupMove o | _ => .dupRest o
    | .inr (.inr (.inr (.inl (i, b)))) => match i.1 with
      | 0 => .setScan b | 1 => .setScanRest b | 2 => .setEmit b | _ => .setRestA b
    | .inr (.inr (.inr (.inr (b, i)))) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro ((i | ⟨i, r⟩) | (⟨i, r⟩ | (⟨i, o⟩ | (⟨i, b⟩ | ⟨b, i⟩))))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl

private instance : Fintype GLab := Fintype.ofEquiv _ gLabEquiv.symm
private instance : Inhabited GLab := ⟨.decodeX⟩

private def mulRetLab : MulRet → GLab
  | .checkLen => .cmpALen
  | .diag => .lookupStep .diag
  | .sym1 => .lookupStep .sym1
  | .sym2 => .lookupStep .sym2
  | .emitV => .setScan false
  | .emitU => .setScan true

private def lookRetLab : LookRet → GLab
  | .diag => .afterDiag
  | .sym1 => .dupMove .vToCntSym2
  | .sym2 => .afterSym2

private def dupSrc : DupOp → GPK
  | .nToCnt | .nToUSimple | .nToUQuery => .nStk
  | .uToCntIdxDiag | .uToVSym | .uToCntSym1 | .uToIdxSym2 | .uToVQuery | .uToCntIdxEmitU => .uStk
  | .vToIdxSym1 | .vToCntSym2 | .vToCntIdxEmitV => .vStk

private def dupDst1 : DupOp → GPK
  | .nToCnt | .uToCntIdxDiag | .uToCntSym1 | .vToCntSym2 | .vToCntIdxEmitV | .uToCntIdxEmitU => .cntStk
  | .nToUSimple | .nToUQuery => .uStk
  | .uToVSym | .uToVQuery => .vStk
  | .vToIdxSym1 | .uToIdxSym2 => .idxStk

private def dupDst2 : DupOp → Option GPK
  | .uToCntIdxDiag | .vToCntIdxEmitV | .uToCntIdxEmitU => some .idxStk
  | _ => none

private def dupNext : DupOp → GLab
  | .nToCnt => .mulOuter .checkLen
  | .nToUSimple => .simpleOuter
  | .uToCntIdxDiag => .mulOuter .diag
  | .uToVSym => .symInner
  | .uToCntSym1 => .dupMove .vToIdxSym1
  | .vToIdxSym1 => .mulOuter .sym1
  | .vToCntSym2 => .dupMove .uToIdxSym2
  | .uToIdxSym2 => .mulOuter .sym2
  | .nToUQuery => .queryOuter
  | .uToVQuery => .queryInner
  | .vToCntIdxEmitV => .mulOuter .emitV
  | .uToCntIdxEmitU => .mulOuter .emitU

section GAOracleMachine

variable {D : DecisionProblem}
variable (Md : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode D)

local instance : DecidableEq Md.tm.K := Md.tm.kDecidableEq
local instance : Fintype Md.tm.K := Md.tm.kFin
local instance : Fintype Md.tm.Λ := Md.tm.ΛFin
local instance : Fintype Md.tm.σ := Md.tm.σFin
local instance : Fintype (Md.tm.Γ Md.tm.k₀) := Md.tm.Γk₀Fin

private abbrev GK := GPK ⊕ Md.tm.K
private abbrev GΓ : GK Md → Type
  | .inl _ => Bool
  | .inr k => Md.tm.Γ k
private abbrev GΛ := GLab ⊕ Md.tm.Λ
private abbrev Gσ := Option Bool ⊕ Md.tm.σ

private def gOpt : Gσ Md → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMdStmt :
    TM2.Stmt Md.tm.Γ Md.tm.Λ Md.tm.σ → TM2.Stmt (GΓ Md) (GΛ Md) (Gσ Md)
  | .push k f q =>
      .push (.inr k)
        (fun v => match v with | .inr s => f s | _ => f Md.tm.initialState)
        (liftMdStmt q)
  | .peek k f q =>
      .peek (.inr k)
        (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMdStmt q)
  | .pop k f q =>
      .pop (.inr k)
        (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMdStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v)
        (liftMdStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMdStmt q₁) (liftMdStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr Md.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .afterOracle)

open Turing.TM2.Stmt in
private noncomputable def emitBitMd (b : Bool) (q : TM2.Stmt (GΓ Md) (GΛ Md) (Gσ Md)) :
    TM2.Stmt (GΓ Md) (GΛ Md) (Gσ Md) :=
  push (.inr Md.tm.k₀) (fun _ => Md.inputAlphabet.invFun false) <|
  push (.inr Md.tm.k₀) (fun _ => Md.inputAlphabet.invFun b) <|
  push (.inr Md.tm.k₀) (fun _ => Md.inputAlphabet.invFun true) <| q

open Turing.TM2.Stmt in
private noncomputable def gaProg : GΛ Md → TM2.Stmt (GΓ Md) (GΛ Md) (Gσ Md)
  | .inr l => liftMdStmt Md (Md.tm.m l)
  -- Phase 0: decode `bitEncode x` onto `inp = x`
  | .inl .decodeX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (gOpt Md v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeX)
      (load (fun _ => .inl none) (goto fun _ => .inl .revX))
  | .inl .revX =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .inp) (fun v => (gOpt Md v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revX))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseN))
  -- Phase 1: parse `n`, verify `2 ≤ n` and `|A| = n * n`
  | .inl .parseN =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (branch (fun v => (gOpt Md v).getD false)
        (push (.inl .nStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseN))
        (load (fun _ => .inl none) (goto fun _ => .inl .checkGe2)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  | .inl .checkGe2 =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (peek (.inl .nStk) (fun _ o => .inl o) <|
       branch (fun v => (gOpt Md v).isSome)
         (push (.inl .nStk) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .nToCnt)))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  | .inl .cmpALen =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       branch (fun v => (gOpt Md v).isSome)
         (push (.inl .tmp1) (fun v => (gOpt Md v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl .cmpALen))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩))))
      (peek (.inl .inp) (fun _ o => .inl o) <|
       branch (fun v => (gOpt Md v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
         (load (fun _ => .inl none) (goto fun _ => .inl .restALen)))
  | .inl .restALen =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .inp) (fun v => (gOpt Md v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restALen))
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .nToUSimple)))
  -- Phase 2: verify `gIsSimple n A` (loopless + symmetric)
  | .inl .simpleOuter =>
    pop (.inl .uStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .uToCntIdxDiag)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .nToUQuery)))
  | .inl .afterDiag =>
    pop (.inl .bitStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).getD false)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .uToVSym)))
  | .inl .symInner =>
    pop (.inl .vStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .uToCntSym1)))
      (load (fun _ => .inl none) (goto fun _ => .inl .simpleOuter))
  | .inl .afterSym2 =>
    pop (.inl .bitStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).getD false)
      (pop (.inl .bitStk) (fun _ o => .inl o) <|
       branch (fun v => (gOpt Md v).getD false)
         (load (fun _ => .inl none) (goto fun _ => .inl .symInner))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩))))
      (pop (.inl .bitStk) (fun _ o => .inl o) <|
       branch (fun v => (gOpt Md v).getD false)
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
         (load (fun _ => .inl none) (goto fun _ => .inl .symInner)))
  -- Phase 3: oracle query loop over `0 ≤ v < u < n`
  | .inl .queryOuter =>
    pop (.inl .uStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .uToVQuery)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  | .inl .queryInner =>
    pop (.inl .vStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .vToCntIdxEmitV)))
      (load (fun _ => .inl none) (goto fun _ => .inl .queryOuter))
  | .inl .emitNMove =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .tmp2) (fun _ => true) <|
       emitBitMd Md true (load (fun _ => .inl none) (goto fun _ => .inl .emitNMove)))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitNRest))
  | .inl .emitNRest =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitNRest))
      (load (fun _ => .inr Md.tm.initialState) (goto fun _ => .inr Md.tm.main))
  | .inl .afterOracle =>
    pop (.inr Md.tm.k₁) (fun _ o => .inl (o.map Md.outputAlphabet.toFun)) <|
    branch (fun v => (gOpt Md v).getD true)
      (load (fun _ => .inl none) (goto fun _ => .inl .queryInner))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true ⟨0, by decide⟩)))
  -- Subroutine: `mulAdd` (`idxStk := cntStk * nStk + idxStk`)
  | .inl (.mulOuter r) =>
    pop (.inl .cntStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.mulInner r)))
      (load (fun _ => .inl none) (goto fun _ => .inl (mulRetLab r)))
  | .inl (.mulInner r) =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .idxStk) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.mulInner r)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.mulRestN r)))
  | .inl (.mulRestN r) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.mulRestN r)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.mulOuter r)))
  -- Subroutine: `lookupA` (`bitStk := A[idx]?.getD false :: bitStk`)
  | .inl (.lookupStep r) =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       branch (fun v => (gOpt Md v).isSome)
         (push (.inl .tmp1) (fun v => (gOpt Md v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.lookupStep r)))
         (load (fun _ => .inl none) (goto fun _ => .inl (.lookupStep r))))
      (peek (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .bitStk) (fun v => (gOpt Md v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.lookupRest r)))
  | .inl (.lookupRest r) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .inp) (fun v => (gOpt Md v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.lookupRest r)))
      (load (fun _ => .inl none) (goto fun _ => .inl (lookRetLab r)))
  -- Subroutine: `dup` (preserve `dupSrc op` via `tmp2`, push onto `dupDst1 op` and optional `dupDst2 op`)
  | .inl (.dupMove op) =>
    pop (.inl (dupSrc op)) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl (dupDst1 op)) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       match dupDst2 op with
       | some d2 => push (.inl d2) (fun _ => true) <|
                    load (fun _ => .inl none) (goto fun _ => .inl (.dupMove op))
       | none => load (fun _ => .inl none) (goto fun _ => .inl (.dupMove op)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.dupRest op)))
  | .inl (.dupRest op) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl (dupSrc op)) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.dupRest op)))
      (load (fun _ => .inl none) (goto fun _ => .inl (dupNext op)))
  -- Subroutine: `emitSetDiag` (emit `bitEncode (A.set idx true)` onto `Md.tm.k₀` while restoring `inp = A`)
  | .inl (.setScan isU) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .tmp2) (fun v => (gOpt Md v).getD false) <|
       pop (.inl .idxStk) (fun v o => match o with | some _ => v | none => .inl none) <|
       branch (fun v => (gOpt Md v).isSome)
         (push (.inl .tmp1) (fun v => (gOpt Md v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.setScan isU)))
         (push (.inl .tmp1) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.setScanRest isU))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.setEmit isU)))
  | .inl (.setScanRest isU) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .tmp2) (fun v => (gOpt Md v).getD false) <|
       push (.inl .tmp1) (fun v => (gOpt Md v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.setScanRest isU)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.setEmit isU)))
  | .inl (.setEmit isU) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inr Md.tm.k₀) (fun _ => Md.inputAlphabet.invFun false) <|
       push (.inr Md.tm.k₀) (fun v => Md.inputAlphabet.invFun ((gOpt Md v).getD false)) <|
       push (.inr Md.tm.k₀) (fun _ => Md.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.setEmit isU)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.setRestA isU)))
  | .inl (.setRestA isU) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (push (.inl .inp) (fun v => (gOpt Md v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.setRestA isU)))
      (if isU then
        emitBitMd Md false (load (fun _ => .inl none) (goto fun _ => .inl .emitNMove))
      else
        load (fun _ => .inl none) (goto fun _ => .inl (.dupMove .uToCntIdxEmitU)))
  -- Phase 4: drain all 9 working stacks and halt with `res`
  | .inl (.drainAll res idx) =>
    pop (.inl (gpkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (gOpt Md v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 8 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => .inl none) halt)

private noncomputable abbrev gaTM : FinTM2 where
  K := GK Md
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := GΓ Md
  Λ := GΛ Md
  main := .inl .decodeX
  σ := Gσ Md
  initialState := .inl none
  m := gaProg Md

private abbrev GCfg := TM2.Cfg (GΓ Md) (GΛ Md) (Gσ Md)

private def mkGStk (st : GPreStks) (sd : ∀ k : Md.tm.K, List (Md.tm.Γ k)) :
    ∀ k : GK Md, List (GΓ Md k)
  | .inl k => st.get k
  | .inr k => sd k

private def empMd : ∀ k : Md.tm.K, List (Md.tm.Γ k) := fun _ => []

private def mdK0Stk (l : List (Md.tm.Γ Md.tm.k₀)) : ∀ k : Md.tm.K, List (Md.tm.Γ k) :=
  @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) Md.tm.kDecidableEq (empMd Md) Md.tm.k₀ l

private def mdK1Stk (l : List (Md.tm.Γ Md.tm.k₁)) : ∀ k : Md.tm.K, List (Md.tm.Γ k) :=
  @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) Md.tm.kDecidableEq (empMd Md) Md.tm.k₁ l

private def mkGCfg (l : Option (GΛ Md)) (v : Gσ Md) (st : GPreStks)
    (sd : ∀ k : Md.tm.K, List (Md.tm.Γ k)) : GCfg Md :=
  ⟨l, v, mkGStk Md st sd⟩

@[simp] private lemma mkGStk_inl (st : GPreStks) (sd) (k : GPK) :
    mkGStk Md st sd (.inl k) = st.get k := rfl

@[simp] private lemma mkGStk_inr (st : GPreStks) (sd) (k : Md.tm.K) :
    mkGStk Md st sd (.inr k) = sd k := rfl

@[simp] private lemma update_mkGStk_inl (st : GPreStks) (sd) (k : GPK) (val : List Bool) :
    Function.update (mkGStk Md st sd) (.inl k) val = mkGStk Md (st.set k val) sd := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkGStk_inr (st : GPreStks) (sd) (k : Md.tm.K) (val : List (Md.tm.Γ k)) :
    Function.update (mkGStk Md st sd) (.inr k) val =
    mkGStk Md st (@Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) Md.tm.kDecidableEq sd k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

@[simp] private lemma mdK0Stk_nil : mdK0Stk Md [] = empMd Md := by
  funext k; dsimp only [mdK0Stk, Function.update, empMd]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mdK1Stk_nil : mdK1Stk Md [] = empMd Md := by
  funext k; dsimp only [mdK1Stk, Function.update, empMd]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mdK0Stk_self (l : List (Md.tm.Γ Md.tm.k₀)) : mdK0Stk Md l Md.tm.k₀ = l := by
  dsimp only [mdK0Stk]; exact Function.update_self _ _ _

@[simp] private lemma mdK1Stk_self (l : List (Md.tm.Γ Md.tm.k₁)) : mdK1Stk Md l Md.tm.k₁ = l := by
  dsimp only [mdK1Stk]; exact Function.update_self _ _ _

@[simp] private lemma update_mdK0Stk (l₁ l₂ : List (Md.tm.Γ Md.tm.k₀)) :
    @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) Md.tm.kDecidableEq
      (mdK0Stk Md l₁) Md.tm.k₀ l₂ = mdK0Stk Md l₂ := by
  funext k; dsimp only [mdK0Stk, Function.update]; split_ifs <;> rfl

@[simp] private lemma update_mdK1Stk (l₁ l₂ : List (Md.tm.Γ Md.tm.k₁)) :
    @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) Md.tm.kDecidableEq
      (mdK1Stk Md l₁) Md.tm.k₁ l₂ = mdK1Stk Md l₂ := by
  funext k; dsimp only [mdK1Stk, Function.update]; split_ifs <;> rfl

private noncomputable def gStepIter (t : ℕ) (cfg : GCfg Md) : Option (GCfg Md) :=
  (fun o => Option.bind o (TM2.step (gaProg Md)))^[t] (some cfg)

private lemma gStepIter_succ (t : ℕ) (cfg cfg' : GCfg Md)
    (h : TM2.step (gaProg Md) cfg = some cfg') :
    gStepIter Md (t + 1) cfg = gStepIter Md t cfg' := by
  unfold gStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma gStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : GCfg Md} {res : Option (GCfg Md)}
    (h1 : gStepIter Md t1 cfg = some cfg1) (h2 : gStepIter Md t2 cfg1 = res) :
    gStepIter Md (t1 + t2) cfg = res := by
  unfold gStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private def liftMdCfg (st : GPreStks) (cfg : Md.tm.Cfg) : GCfg Md :=
  match cfg.l with
  | some l => mkGCfg Md (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkGCfg Md (some (.inl .afterOracle)) (.inl none) st cfg.stk

private lemma stepAux_liftMdStmt (st : GPreStks)
    (s : TM2.Stmt Md.tm.Γ Md.tm.Λ Md.tm.σ)
    (v : Md.tm.σ) (S : ∀ k : Md.tm.K, List (Md.tm.Γ k)) :
    TM2.stepAux (liftMdStmt Md s) (.inr v) (mkGStk Md st S) =
    liftMdCfg Md st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMdStmt, TM2.stepAux, mkGStk_inr, update_mkGStk_inr]
    have hfun : @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) Md.tm.kDecidableEq S k (f v :: S k) =
        @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) (Classical.decEq Md.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMdStmt, TM2.stepAux, mkGStk_inr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMdStmt, TM2.stepAux, mkGStk_inr, update_mkGStk_inr]
    have hfun : @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) Md.tm.kDecidableEq S k (S k).tail =
        @Function.update Md.tm.K (fun k => List (Md.tm.Γ k)) (Classical.decEq Md.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMdStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMdStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMdStmt, TM2.stepAux, liftMdCfg, mkGCfg]
  | halt => simp [liftMdStmt, TM2.stepAux, liftMdCfg, mkGCfg]

private lemma run_Md_iter (st : GPreStks) :
    ∀ (t : ℕ) (cfg cfg' : Md.tm.Cfg),
      (fun o => Option.bind o Md.tm.step)^[t] (some cfg) = some cfg' →
      gStepIter Md t (liftMdCfg Md st cfg) = some (liftMdCfg Md st cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o Md.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : Md.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : Md.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (gaProg Md) (liftMdCfg Md st ⟨some l, v, S⟩) =
            some (liftMdCfg Md st cfg1) := by
          simp only [liftMdCfg, TM2.step, gaProg, mkGCfg]
          rw [stepAux_liftMdStmt]
          have hst' : some (TM2.stepAux (Md.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [gStepIter_succ Md t _ _ hstep]
        exact ih cfg1 cfg' h

-- Drain all 9 working stacks and halt with `res`
private lemma run_drainOne (res : Bool) (idx : Fin 9) (st : GPreStks) :
    ∀ l : List Bool,
      gStepIter Md l.length
        (mkGCfg Md (some (.inl (.drainAll res idx))) (.inl none)
          (st.set (gpkOfFin idx) l) (empMd Md)) =
      some (mkGCfg Md (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (gpkOfFin idx) []) (empMd Md)) := by
  intro l; induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.drainAll res idx))) (.inl none)
          (st.set (gpkOfFin idx) (b :: t)) (empMd Md)) =
      some (mkGCfg Md (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (gpkOfFin idx) t) (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt]
    rw [gStepIter_succ Md t.length _ _ hst]
    exact ih

private lemma step_drainNext (res : Bool) (idx : Fin 9) (h : idx.val < 8) (st : GPreStks) :
    TM2.step (gaProg Md)
      (mkGCfg Md (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (gpkOfFin idx) []) (empMd Md)) =
    some (mkGCfg Md (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (.inl none)
      (st.set (gpkOfFin idx) []) (empMd Md)) := by
  simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, h]

private lemma step_drainLast (res : Bool) (st : GPreStks) :
    TM2.step (gaProg Md)
      (mkGCfg Md (some (.inl (.drainAll res ⟨8, by decide⟩))) (.inl none)
        (st.set .bitStk []) (empMd Md)) =
    some (mkGCfg Md none (.inl none)
      ((st.set .bitStk []).set .out (res :: st.out)) (empMd Md)) := by
  simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, gpkOfFin, GPreStks.get, GPreStks.set]

private lemma haltList_ga (res : Bool) :
    mkGCfg Md none (.inl none) { out := [res] } (empMd Md) =
    haltList (gaTM Md) (List.map (Equiv.refl Bool).invFun (bitEncode res)) := by
  dsimp only [haltList, mkGCfg, gaTM]
  congr 1; funext j; rcases j with j | j
  · cases j <;> rfl
  · simp [mkGStk, empMd]

private lemma run_drainAll (res : Bool) (st : GPreStks) (hout : st.out = []) :
    gStepIter Md (st.totalLen + 9)
      (mkGCfg Md (some (.inl (.drainAll res ⟨0, by decide⟩))) (.inl none) st (empMd Md)) =
    some (haltList (gaTM Md) (List.map (Equiv.refl Bool).invFun (bitEncode res))) := by
  rcases st with ⟨inp, nStk, uStk, vStk, cntStk, idxStk, tmp1, tmp2, bitStk, out⟩
  simp only at hout; subst hout
  dsimp only [GPreStks.totalLen]
  have s0a := run_drainOne Md res ⟨0, by decide⟩
    { inp := [], nStk := nStk, uStk := uStk, vStk := vStk, cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] } inp
  have s0b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨0, by decide⟩ (by decide)
    { inp := [], nStk := nStk, uStk := uStk, vStk := vStk, cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] })
  have s1a := run_drainOne Md res ⟨1, by decide⟩
    { inp := [], nStk := [], uStk := uStk, vStk := vStk, cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] } nStk
  have s1b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨1, by decide⟩ (by decide)
    { inp := [], nStk := [], uStk := uStk, vStk := vStk, cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] })
  have s2a := run_drainOne Md res ⟨2, by decide⟩
    { inp := [], nStk := [], uStk := [], vStk := vStk, cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] } uStk
  have s2b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨2, by decide⟩ (by decide)
    { inp := [], nStk := [], uStk := [], vStk := vStk, cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] })
  have s3a := run_drainOne Md res ⟨3, by decide⟩
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] } vStk
  have s3b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨3, by decide⟩ (by decide)
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := cntStk,
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] })
  have s4a := run_drainOne Md res ⟨4, by decide⟩
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] } cntStk
  have s4b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨4, by decide⟩ (by decide)
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := idxStk, tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] })
  have s5a := run_drainOne Md res ⟨5, by decide⟩
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] } idxStk
  have s5b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨5, by decide⟩ (by decide)
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := tmp1, tmp2 := tmp2, bitStk := bitStk, out := [] })
  have s6a := run_drainOne Md res ⟨6, by decide⟩
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := [], tmp2 := tmp2, bitStk := bitStk, out := [] } tmp1
  have s6b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨6, by decide⟩ (by decide)
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := [], tmp2 := tmp2, bitStk := bitStk, out := [] })
  have s7a := run_drainOne Md res ⟨7, by decide⟩
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := [], tmp2 := [], bitStk := bitStk, out := [] } tmp2
  have s7b := gStepIter_succ Md 0 _ _ (step_drainNext Md res ⟨7, by decide⟩ (by decide)
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := [], tmp2 := [], bitStk := bitStk, out := [] })
  have s8a := run_drainOne Md res ⟨8, by decide⟩
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := [], tmp2 := [], bitStk := [], out := [] } bitStk
  have s8b := gStepIter_succ Md 0 _ _ (step_drainLast Md res
    { inp := [], nStk := [], uStk := [], vStk := [], cntStk := [],
      idxStk := [], tmp1 := [], tmp2 := [], bitStk := [], out := [] })
  dsimp only [gpkOfFin, GPreStks.set] at s0a s0b s1a s1b s2a s2b s3a s3b s4a s4b s5a s5b s6a s6b s7a s7b s8a s8b
  have c := gStepIter_trans Md (gStepIter_trans Md s0a s0b)
    (gStepIter_trans Md (gStepIter_trans Md s1a s1b)
      (gStepIter_trans Md (gStepIter_trans Md s2a s2b)
        (gStepIter_trans Md (gStepIter_trans Md s3a s3b)
          (gStepIter_trans Md (gStepIter_trans Md s4a s4b)
            (gStepIter_trans Md (gStepIter_trans Md s5a s5b)
              (gStepIter_trans Md (gStepIter_trans Md s6a s6b)
                (gStepIter_trans Md (gStepIter_trans Md s7a s7b)
                  (gStepIter_trans Md s8a s8b))))))))
  have hsum :
      inp.length + 1 + (nStk.length + 1 + (uStk.length + 1 + (vStk.length + 1 +
        (cntStk.length + 1 + (idxStk.length + 1 + (tmp1.length + 1 +
          (tmp2.length + 1 + (bitStk.length + 1)))))))) =
      inp.length + nStk.length + uStk.length + vStk.length + cntStk.length +
        idxStk.length + tmp1.length + tmp2.length + bitStk.length + 9 := by omega
  rw [hsum] at c
  exact c.trans (congrArg some (haltList_ga Md res))

-- Subroutine lemmas: `dup`, `mulAdd`, `lookupA`, `emitSetDiag`
private lemma run_dupRest (op : DupOp) (sd) (st : GPreStks) :
    ∀ (k a : ℕ),
      gStepIter Md (k + 1)
        (mkGCfg Md (some (.inl (.dupRest op))) (.inl none)
          ((st.set (dupSrc op) (List.replicate a true)).set .tmp2 (List.replicate k true)) sd) =
      some (mkGCfg Md (some (.inl (dupNext op))) (.inl none)
        ((st.set (dupSrc op) (List.replicate (k + a) true)).set .tmp2 []) sd) := by
  have hne : dupSrc op ≠ GPK.tmp2 := by cases op <;> decide
  intro k; induction k with
  | zero =>
    intro a
    simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt]
  | succ k ih =>
    intro a
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.dupRest op))) (.inl none)
          ((st.set (dupSrc op) (List.replicate a true)).set .tmp2 (List.replicate (k + 1) true)) sd) =
      some (mkGCfg Md (some (.inl (.dupRest op))) (.inl none)
        ((st.set (dupSrc op) (List.replicate (a + 1) true)).set .tmp2 (List.replicate k true)) sd) := by
      simp only [TM2.step, gaProg, TM2.stepAux, mkGCfg, mkGStk_inl, GPreStks.get_set_self,
        List.replicate_succ, List.head?_cons, List.tail_cons, gOpt, Option.isSome_some, cond_true,
        update_mkGStk_inl, GPreStks.set_set_self, GPreStks.get_set_ne _ hne.symm]
      congr 2; cases op <;> cases st <;> rfl
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_dup1 (op : DupOp) (hnone : dupDst2 op = none) (sd) (st : GPreStks) :
    ∀ (k a b : ℕ),
      gStepIter Md (k + 1)
        (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
          (((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) (List.replicate a true)).set
            .tmp2 (List.replicate b true)) sd) =
      some (mkGCfg Md (some (.inl (.dupRest op))) (.inl none)
        (((st.set (dupSrc op) []).set (dupDst1 op) (List.replicate (k + a) true)).set
          .tmp2 (List.replicate (k + b) true)) sd) := by
  have h1 : dupSrc op ≠ dupDst1 op := by cases op <;> decide
  have h2 : dupSrc op ≠ GPK.tmp2 := by cases op <;> decide
  have h3 : dupDst1 op ≠ GPK.tmp2 := by cases op <;> decide
  intro k; induction k with
  | zero =>
    intro a b
    simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get_set_ne _ h2.symm,
      GPreStks.get_set_ne _ h1.symm]
    cases op <;> cases st <;> rfl
  | succ k ih =>
    intro a b
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
          (((st.set (dupSrc op) (List.replicate (k + 1) true)).set (dupDst1 op) (List.replicate a true)).set
            .tmp2 (List.replicate b true)) sd) =
      some (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
        (((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) (List.replicate (a + 1) true)).set
          .tmp2 (List.replicate (b + 1) true)) sd) := by
      simp only [TM2.step, gaProg, hnone, TM2.stepAux, mkGCfg, mkGStk_inl,
        GPreStks.get_set_ne _ h2.symm, GPreStks.get_set_ne _ h1.symm, GPreStks.get_set_self,
        List.replicate_succ, List.head?_cons, List.tail_cons, gOpt, Option.isSome_some, cond_true,
        update_mkGStk_inl, GPreStks.get_set_ne _ h3.symm, GPreStks.get_set_ne _ h1,
        GPreStks.get_set_ne _ h2, GPreStks.get_set_ne _ h3]
      congr 2; cases op <;> cases st <;> rfl
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst,
      ih (a + 1) (b + 1), show k + (a + 1) = k + 1 + a by omega,
      show k + (b + 1) = k + 1 + b by omega]

private lemma run_dup2 (op : DupOp) (d2 : GPK) (hsome : dupDst2 op = some d2) (sd) (st : GPreStks) :
    ∀ (k a b c : ℕ),
      gStepIter Md (k + 1)
        (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
          ((((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) (List.replicate a true)).set
            d2 (List.replicate c true)).set .tmp2 (List.replicate b true)) sd) =
      some (mkGCfg Md (some (.inl (.dupRest op))) (.inl none)
        ((((st.set (dupSrc op) []).set (dupDst1 op) (List.replicate (k + a) true)).set
          d2 (List.replicate (k + c) true)).set .tmp2 (List.replicate (k + b) true)) sd) := by
  have h1 : dupSrc op ≠ dupDst1 op := by cases op <;> decide
  have h2 : dupSrc op ≠ GPK.tmp2 := by cases op <;> decide
  have h3 : dupDst1 op ≠ GPK.tmp2 := by cases op <;> decide
  have h4 : dupSrc op ≠ d2 := by cases op <;> simp [dupDst2] at hsome <;> subst hsome <;> decide
  have h5 : dupDst1 op ≠ d2 := by cases op <;> simp [dupDst2] at hsome <;> subst hsome <;> decide
  have h6 : d2 ≠ GPK.tmp2 := by cases op <;> simp [dupDst2] at hsome <;> subst hsome <;> decide
  intro k; induction k with
  | zero =>
    intro a b c
    simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get_set_ne _ h2.symm,
      GPreStks.get_set_ne _ h4.symm, GPreStks.get_set_ne _ h1.symm]
    cases op <;> simp [dupDst2] at hsome <;> subst hsome <;> cases st <;> rfl
  | succ k ih =>
    intro a b c
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
          ((((st.set (dupSrc op) (List.replicate (k + 1) true)).set (dupDst1 op) (List.replicate a true)).set
            d2 (List.replicate c true)).set .tmp2 (List.replicate b true)) sd) =
      some (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
        ((((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) (List.replicate (a + 1) true)).set
          d2 (List.replicate (c + 1) true)).set .tmp2 (List.replicate (b + 1) true)) sd) := by
      simp only [TM2.step, gaProg, hsome, TM2.stepAux, mkGCfg, mkGStk_inl,
        GPreStks.get_set_ne _ h2.symm, GPreStks.get_set_ne _ h4.symm,
        GPreStks.get_set_ne _ h1.symm, GPreStks.get_set_self,
        List.replicate_succ, List.head?_cons, List.tail_cons, gOpt, Option.isSome_some, cond_true,
        update_mkGStk_inl, GPreStks.get_set_ne _ h3.symm, GPreStks.get_set_ne _ h5.symm,
        GPreStks.get_set_ne _ h6.symm, GPreStks.get_set_ne _ h1, GPreStks.get_set_ne _ h2,
        GPreStks.get_set_ne _ h3, GPreStks.get_set_ne _ h4, GPreStks.get_set_ne _ h5]
      congr 2; cases op <;> simp [dupDst2] at hsome <;> subst hsome <;> cases st <;> rfl
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst,
      ih (a + 1) (b + 1) (c + 1), show k + (a + 1) = k + 1 + a by omega,
      show k + (b + 1) = k + 1 + b by omega, show k + (c + 1) = k + 1 + c by omega]

private lemma run_mulInner (r : MulRet) (sd) (st : GPreStks) :
    ∀ (k b c : ℕ),
      gStepIter Md (k + 1)
        (mkGCfg Md (some (.inl (.mulInner r))) (.inl none)
          { st with nStk := List.replicate k true, idxStk := List.replicate b true,
                    tmp2 := List.replicate c true } sd) =
      some (mkGCfg Md (some (.inl (.mulRestN r))) (.inl none)
        { st with nStk := [], idxStk := List.replicate (k + b) true,
                  tmp2 := List.replicate (k + c) true } sd) := by
  intro k; induction k with
  | zero =>
    intro b c
    simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro b c
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.mulInner r))) (.inl none)
          { st with nStk := List.replicate (k + 1) true, idxStk := List.replicate b true,
                    tmp2 := List.replicate c true } sd) =
      some (mkGCfg Md (some (.inl (.mulInner r))) (.inl none)
        { st with nStk := List.replicate k true, idxStk := List.replicate (b + 1) true,
                  tmp2 := List.replicate (c + 1) true } sd) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst,
      ih (b + 1) (c + 1), show k + (b + 1) = k + 1 + b by omega,
      show k + (c + 1) = k + 1 + c by omega]

private lemma run_mulRestN (r : MulRet) (sd) (st : GPreStks) :
    ∀ (k a : ℕ),
      gStepIter Md (k + 1)
        (mkGCfg Md (some (.inl (.mulRestN r))) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate k true } sd) =
      some (mkGCfg Md (some (.inl (.mulOuter r))) (.inl none)
        { st with nStk := List.replicate (k + a) true, tmp2 := [] } sd) := by
  intro k; induction k with
  | zero =>
    intro a
    simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.mulRestN r))) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate (k + 1) true } sd) =
      some (mkGCfg Md (some (.inl (.mulRestN r))) (.inl none)
        { st with nStk := List.replicate (a + 1) true, tmp2 := List.replicate k true } sd) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_mulAdd (r : MulRet) (sd) (st : GPreStks) (n : ℕ) :
    ∀ (a b : ℕ),
      gStepIter Md (a * (2 * n + 3) + 1)
        (mkGCfg Md (some (.inl (.mulOuter r))) (.inl none)
          { st with nStk := List.replicate n true, cntStk := List.replicate a true,
                    idxStk := List.replicate b true, tmp2 := [] } sd) =
      some (mkGCfg Md (some (.inl (mulRetLab r))) (.inl none)
        { st with nStk := List.replicate n true, cntStk := [],
                  idxStk := List.replicate (a * n + b) true, tmp2 := [] } sd) := by
  intro a; induction a with
  | zero =>
    intro b
    simp only [zero_mul, zero_add, List.replicate_zero]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.mulOuter r))) (.inl none)
          { st with nStk := List.replicate n true, cntStk := List.replicate (a + 1) true,
                    idxStk := List.replicate b true, tmp2 := [] } sd) =
      some (mkGCfg Md (some (.inl (.mulInner r))) (.inl none)
        { st with nStk := List.replicate n true, cntStk := List.replicate a true,
                  idxStk := List.replicate b true, tmp2 := [] } sd) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    have s0 : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hst
    have s1 := run_mulInner Md r sd { st with cntStk := List.replicate a true } n b 0
    simp only [add_zero, List.replicate_zero] at s1
    have s2 := run_mulRestN Md r sd
      { st with cntStk := List.replicate a true, idxStk := List.replicate (n + b) true } n 0
    simp only [add_zero, List.replicate_zero] at s2
    have s3 := ih (n + b)
    have c := gStepIter_trans Md (gStepIter_trans Md (gStepIter_trans Md s0 s1) s2) s3
    rw [show 1 + (n + 1) + (n + 1) + (a * (2 * n + 3) + 1) = (a + 1) * (2 * n + 3) + 1 by ring,
        show a * n + (n + b) = (a + 1) * n + b by ring] at c
    exact c

private lemma run_lookupStep (r : LookRet) (st : GPreStks) :
    ∀ (idx : ℕ) (w acc : List Bool),
      gStepIter Md (idx + 1)
        (mkGCfg Md (some (.inl (.lookupStep r))) (.inl none)
          { st with inp := w, idxStk := List.replicate idx true, tmp1 := acc } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.lookupRest r))) (.inl none)
        { st with inp := w.drop idx, idxStk := [],
                  bitStk := (w[idx]?.getD false) :: st.bitStk,
                  tmp1 := (w.take idx).reverse ++ acc } (empMd Md)) := by
  intro idx; induction idx with
  | zero =>
    intro w acc
    simp only [zero_add, List.replicate_zero, List.drop_zero, List.take_zero, List.reverse_nil,
      List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    cases w <;> simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro w acc
    cases w with
    | nil =>
      have hst : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl (.lookupStep r))) (.inl none)
            { st with inp := [], idxStk := List.replicate (k + 1) true, tmp1 := acc } (empMd Md)) =
        some (mkGCfg Md (some (.inl (.lookupStep r))) (.inl none)
          { st with inp := [], idxStk := List.replicate k true, tmp1 := acc } (empMd Md)) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst, ih [] acc]
      simp
    | cons b t =>
      have hst : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl (.lookupStep r))) (.inl none)
            { st with inp := b :: t, idxStk := List.replicate (k + 1) true, tmp1 := acc } (empMd Md)) =
        some (mkGCfg Md (some (.inl (.lookupStep r))) (.inl none)
          { st with inp := t, idxStk := List.replicate k true, tmp1 := b :: acc } (empMd Md)) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst, ih t (b :: acc)]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.getElem?_cons_succ]

private lemma run_lookupRest (r : LookRet) (st : GPreStks) :
    ∀ (ws acc : List Bool),
      gStepIter Md (ws.length + 1)
        (mkGCfg Md (some (.inl (.lookupRest r))) (.inl none)
          { st with inp := acc, tmp1 := ws } (empMd Md)) =
      some (mkGCfg Md (some (.inl (lookRetLab r))) (.inl none)
        { st with inp := ws.reverse ++ acc, tmp1 := [] } (empMd Md)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.lookupRest r))) (.inl none)
          { st with inp := acc, tmp1 := b :: t } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.lookupRest r))) (.inl none)
        { st with inp := b :: acc, tmp1 := t } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_lookupA (r : LookRet) (st : GPreStks) (idx : ℕ) (A : List Bool) :
    gStepIter Md (idx + 1 + ((A.take idx).length + 1))
      (mkGCfg Md (some (.inl (.lookupStep r))) (.inl none)
        { st with inp := A, idxStk := List.replicate idx true, tmp1 := [] } (empMd Md)) =
    some (mkGCfg Md (some (.inl (lookRetLab r))) (.inl none)
      { st with inp := A, idxStk := [],
                bitStk := (A[idx]?.getD false) :: st.bitStk, tmp1 := [] } (empMd Md)) := by
  have s1 := run_lookupStep Md r st idx A []
  simp only [List.append_nil] at s1
  have s2 := run_lookupRest Md r { st with idxStk := [], bitStk := (A[idx]?.getD false) :: st.bitStk }
    (A.take idx).reverse (A.drop idx)
  simp only [List.length_reverse, List.reverse_reverse, List.take_append_drop] at s2
  exact gStepIter_trans Md s1 s2

private lemma run_setScanRest (isU : Bool) (sd) (st : GPreStks) :
    ∀ (xs acc1 acc2 : List Bool),
      gStepIter Md (xs.length + 1)
        (mkGCfg Md (some (.inl (.setScanRest isU))) (.inl none)
          { st with inp := xs, tmp1 := acc1, tmp2 := acc2 } sd) =
      some (mkGCfg Md (some (.inl (.setEmit isU))) (.inl none)
        { st with inp := [], tmp1 := xs.reverse ++ acc1, tmp2 := xs.reverse ++ acc2 } sd) := by
  intro xs; induction xs with
  | nil =>
    intro acc1 acc2
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc1 acc2
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.setScanRest isU))) (.inl none)
          { st with inp := b :: t, tmp1 := acc1, tmp2 := acc2 } sd) =
      some (mkGCfg Md (some (.inl (.setScanRest isU))) (.inl none)
        { st with inp := t, tmp1 := b :: acc1, tmp2 := b :: acc2 } sd) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc1) (b :: acc2)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_setScan (isU : Bool) (sd) (st : GPreStks) :
    ∀ (idx : ℕ) (xs acc1 acc2 : List Bool),
      idx < xs.length →
      gStepIter Md (xs.length + 1)
        (mkGCfg Md (some (.inl (.setScan isU))) (.inl none)
          { st with inp := xs, idxStk := List.replicate idx true, tmp1 := acc1, tmp2 := acc2 } sd) =
      some (mkGCfg Md (some (.inl (.setEmit isU))) (.inl none)
        { st with inp := [], idxStk := [],
                  tmp1 := (xs.set idx true).reverse ++ acc1,
                  tmp2 := xs.reverse ++ acc2 } sd) := by
  intro idx; induction idx with
  | zero =>
    intro xs acc1 acc2 hlt
    cases xs with
    | nil => simp at hlt
    | cons b t =>
      have hst : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl (.setScan isU))) (.inl none)
            { st with inp := b :: t, idxStk := [], tmp1 := acc1, tmp2 := acc2 } sd) =
        some (mkGCfg Md (some (.inl (.setScanRest isU))) (.inl none)
          { st with inp := t, idxStk := [], tmp1 := true :: acc1, tmp2 := b :: acc2 } sd) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
      rw [List.length_cons, List.replicate_zero,
        gStepIter_succ Md (t.length + 1) _ _ hst,
        run_setScanRest Md isU sd { st with idxStk := [] } t (true :: acc1) (b :: acc2)]
      simp [List.set]
  | succ k ih =>
    intro xs acc1 acc2 hlt
    cases xs with
    | nil => simp at hlt
    | cons b t =>
      simp only [List.length_cons] at hlt
      have hst : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl (.setScan isU))) (.inl none)
            { st with inp := b :: t, idxStk := List.replicate (k + 1) true,
                      tmp1 := acc1, tmp2 := acc2 } sd) =
        some (mkGCfg Md (some (.inl (.setScan isU))) (.inl none)
          { st with inp := t, idxStk := List.replicate k true,
                    tmp1 := b :: acc1, tmp2 := b :: acc2 } sd) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
      rw [List.length_cons, gStepIter_succ Md (t.length + 1) _ _ hst,
        ih t (b :: acc1) (b :: acc2) (by omega)]
      simp only [List.set_cons_succ, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_setEmit (isU : Bool) (st : GPreStks) :
    ∀ (xs acc : List Bool),
      gStepIter Md (xs.length + 1)
        (mkGCfg Md (some (.inl (.setEmit isU))) (.inl none)
          { st with tmp1 := xs }
          (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkGCfg Md (some (.inl (.setRestA isU))) (.inl none)
        { st with tmp1 := [] }
        (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode (xs.reverse ++ acc))))) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.setEmit isU))) (.inl none)
          { st with tmp1 := b :: t }
          (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkGCfg Md (some (.inl (.setEmit isU))) (.inl none)
        { st with tmp1 := t }
        (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode (b :: acc))))) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        bitEncode_list_cons]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_setRestA_false (st : GPreStks) (sd) :
    ∀ (xs acc : List Bool),
      gStepIter Md (xs.length + 1)
        (mkGCfg Md (some (.inl (.setRestA false))) (.inl none)
          { st with inp := acc, tmp2 := xs } sd) =
      some (mkGCfg Md (some (.inl (.dupMove .uToCntIdxEmitU))) (.inl none)
        { st with inp := xs.reverse ++ acc, tmp2 := [] } sd) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.setRestA false))) (.inl none)
          { st with inp := acc, tmp2 := b :: t } sd) =
      some (mkGCfg Md (some (.inl (.setRestA false))) (.inl none)
        { st with inp := b :: acc, tmp2 := t } sd) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_setRestA_true (st : GPreStks) (accM : List Bool) :
    ∀ (xs acc : List Bool),
      gStepIter Md (xs.length + 1)
        (mkGCfg Md (some (.inl (.setRestA true))) (.inl none)
          { st with inp := acc, tmp2 := xs }
          (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode accM)))) =
      some (mkGCfg Md (some (.inl .emitNMove)) (.inl none)
        { st with inp := xs.reverse ++ acc, tmp2 := [] }
        (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode (false :: accM))))) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, emitBitMd, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      bitEncode_list_cons]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl (.setRestA true))) (.inl none)
          { st with inp := acc, tmp2 := b :: t }
          (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode accM)))) =
      some (mkGCfg Md (some (.inl (.setRestA true))) (.inl none)
        { st with inp := b :: acc, tmp2 := t }
        (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode accM)))) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitNMove (st : GPreStks) :
    ∀ (k c : ℕ) (accM : List Bool),
      gStepIter Md (k + 1)
        (mkGCfg Md (some (.inl .emitNMove)) (.inl none)
          { st with nStk := List.replicate k true, tmp2 := List.replicate c true }
          (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode accM)))) =
      some (mkGCfg Md (some (.inl .emitNRest)) (.inl none)
        { st with nStk := [], tmp2 := List.replicate (k + c) true }
        (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode (List.replicate k true ++ accM))))) := by
  intro k; induction k with
  | zero =>
    intro c accM
    simp only [zero_add, List.replicate_zero, List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro c accM
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .emitNMove)) (.inl none)
          { st with nStk := List.replicate (k + 1) true, tmp2 := List.replicate c true }
          (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode accM)))) =
      some (mkGCfg Md (some (.inl .emitNMove)) (.inl none)
        { st with nStk := List.replicate k true, tmp2 := List.replicate (c + 1) true }
        (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode (true :: accM))))) := by
      simp [TM2.step, gaProg, emitBitMd, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst,
      ih (c + 1) (true :: accM), show k + (c + 1) = k + 1 + c by omega,
      replicate_true_append_cons]

private lemma run_emitNRest (st : GPreStks) (sd) :
    ∀ (k a : ℕ),
      gStepIter Md (k + 1)
        (mkGCfg Md (some (.inl .emitNRest)) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate k true } sd) =
      some (mkGCfg Md (some (.inr Md.tm.main)) (.inr Md.tm.initialState)
        { st with nStk := List.replicate (k + a) true, tmp2 := [] } sd) := by
  intro k; induction k with
  | zero =>
    intro a
    simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .emitNRest)) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate (k + 1) true } sd) =
      some (mkGCfg Md (some (.inl .emitNRest)) (.inl none)
        { st with nStk := List.replicate (a + 1) true, tmp2 := List.replicate k true } sd) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma GPreStks.set_comm (st : GPreStks) {k₁ k₂ : GPK} (h : k₁ ≠ k₂) (v₁ v₂ : List Bool) :
    (st.set k₁ v₁).set k₂ v₂ = (st.set k₂ v₂).set k₁ v₁ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | (cases st; rfl)

private lemma run_dup1_full (op : DupOp) (hnone : dupDst2 op = none) (sd) (st : GPreStks) (k : ℕ) :
    gStepIter Md (2 * k + 2)
      (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
        (((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) []).set .tmp2 []) sd) =
    some (mkGCfg Md (some (.inl (dupNext op))) (.inl none)
      (((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) (List.replicate k true)).set
        .tmp2 []) sd) := by
  have h1 : dupSrc op ≠ dupDst1 op := by cases op <;> decide
  have s1 := run_dup1 Md op hnone sd st k 0 0
  simp only [add_zero, List.replicate_zero] at s1
  have s2 := run_dupRest Md op sd (st.set (dupDst1 op) (List.replicate k true)) k 0
  simp only [add_zero, List.replicate_zero] at s2
  rw [GPreStks.set_comm st h1 [] (List.replicate k true)] at s1
  have c := gStepIter_trans Md s1 s2
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega,
    GPreStks.set_comm st h1.symm (List.replicate k true) (List.replicate k true)] at c
  exact c

private lemma run_dup2_full (op : DupOp) (d2 : GPK) (hsome : dupDst2 op = some d2) (sd)
    (st : GPreStks) (k : ℕ) :
    gStepIter Md (2 * k + 2)
      (mkGCfg Md (some (.inl (.dupMove op))) (.inl none)
        ((((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) []).set d2 []).set
          .tmp2 []) sd) =
    some (mkGCfg Md (some (.inl (dupNext op))) (.inl none)
      ((((st.set (dupSrc op) (List.replicate k true)).set (dupDst1 op) (List.replicate k true)).set
        d2 (List.replicate k true)).set .tmp2 []) sd) := by
  have h1 : dupSrc op ≠ dupDst1 op := by cases op <;> decide
  have h4 : dupSrc op ≠ d2 := by cases op <;> simp [dupDst2] at hsome <;> subst hsome <;> decide
  have s1 := run_dup2 Md op d2 hsome sd st k 0 0 0
  simp only [add_zero, List.replicate_zero] at s1
  have s2 := run_dupRest Md op sd
    ((st.set (dupDst1 op) (List.replicate k true)).set d2 (List.replicate k true)) k 0
  simp only [add_zero, List.replicate_zero] at s2
  have hcomm : ∀ v : List Bool,
      ((st.set (dupSrc op) v).set (dupDst1 op) (List.replicate k true)).set d2
        (List.replicate k true) =
      ((st.set (dupDst1 op) (List.replicate k true)).set d2 (List.replicate k true)).set
        (dupSrc op) v := by
    intro v
    rw [GPreStks.set_comm st h1, GPreStks.set_comm (st.set (dupDst1 op) (List.replicate k true)) h4]
  rw [hcomm []] at s1
  have c := gStepIter_trans Md s1 s2
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, ← hcomm (List.replicate k true)] at c
  exact c

private lemma run_decodeX :
    ∀ (x acc : List Bool),
      gStepIter Md (x.length + 1)
        (mkGCfg Md (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode x, tmp1 := acc } (empMd Md)) =
      some (mkGCfg Md (some (.inl .revX)) (.inl none)
        { tmp1 := x.reverse ++ acc } (empMd Md)) := by
  intro x; induction x with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      bitEncode_list_nil]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode (b :: t), tmp1 := acc } (empMd Md)) =
      some (mkGCfg Md (some (.inl .decodeX)) (.inl none)
        { inp := bitEncode t, tmp1 := b :: acc } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        bitEncode_list_cons]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revX :
    ∀ (xs acc : List Bool),
      gStepIter Md (xs.length + 1)
        (mkGCfg Md (some (.inl .revX)) (.inl none)
          { inp := acc, tmp1 := xs } (empMd Md)) =
      some (mkGCfg Md (some (.inl .parseN)) (.inl none)
        { inp := xs.reverse ++ acc } (empMd Md)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .revX)) (.inl none)
          { inp := acc, tmp1 := b :: t } (empMd Md)) =
      some (mkGCfg Md (some (.inl .revX)) (.inl none)
        { inp := b :: acc, tmp1 := t } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseN :
    ∀ (bs : List Bool) (a : ℕ),
      match gUnary bs with
      | none =>
        ∃ t st', t ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ bs.length + a ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .parseN)) (.inl none)
              { inp := bs, nStk := List.replicate a true } (empMd Md)) =
          some (mkGCfg Md (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMd Md))
      | some (n, rest) =>
        gStepIter Md (n + 1)
          (mkGCfg Md (some (.inl .parseN)) (.inl none)
            { inp := bs, nStk := List.replicate a true } (empMd Md)) =
        some (mkGCfg Md (some (.inl .checkGe2)) (.inl none)
          { inp := rest, nStk := List.replicate (n + a) true } (empMd Md)) := by
  intro bs; induction bs with
  | nil =>
    intro a
    rw [gUnary_nil]; dsimp only
    refine ⟨1, { nStk := List.replicate a true }, le_rfl, rfl, ?_, ?_⟩
    · simp [GPreStks.totalLen]
    · refine gStepIter_succ Md 0 _ _ ?_
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro a
    cases b with
    | false =>
      rw [gUnary_false]; dsimp only
      simp only [zero_add]
      refine gStepIter_succ Md 0 _ _ ?_
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    | true =>
      have hst : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl .parseN)) (.inl none)
            { inp := true :: t, nStk := List.replicate a true } (empMd Md)) =
        some (mkGCfg Md (some (.inl .parseN)) (.inl none)
          { inp := t, nStk := List.replicate (a + 1) true } (empMd Md)) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      rw [gUnary_true]
      cases hu : gUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout, htot, hrun⟩
        refine ⟨t1 + 1, st', by simp; omega, hout, by simp; omega, ?_⟩
        rw [gStepIter_succ Md t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨n, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        rw [gStepIter_succ Md (n + 1) _ _ hst, show n + 1 + a = n + (a + 1) by omega]
        exact hrec

private lemma run_checkGe2 (A : List Bool) (n : ℕ) :
    if 2 ≤ n then
      gStepIter Md 1
        (mkGCfg Md (some (.inl .checkGe2)) (.inl none)
          { inp := A, nStk := List.replicate n true } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.dupMove .nToCnt))) (.inl none)
        { inp := A, nStk := List.replicate n true } (empMd Md))
    else
      ∃ st', st'.out = [] ∧ st'.totalLen ≤ A.length ∧
        gStepIter Md 1
          (mkGCfg Md (some (.inl .checkGe2)) (.inl none)
            { inp := A, nStk := List.replicate n true } (empMd Md)) =
        some (mkGCfg Md (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMd Md)) := by
  cases n with
  | zero =>
    rw [if_neg (by omega)]
    refine ⟨{ inp := A }, rfl, by simp [GPreStks.totalLen], gStepIter_succ Md 0 _ _ ?_⟩
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k =>
    cases k with
    | zero =>
      rw [if_neg (by omega)]
      refine ⟨{ inp := A }, rfl, by simp [GPreStks.totalLen], gStepIter_succ Md 0 _ _ ?_⟩
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    | succ m =>
      rw [if_pos (by omega)]
      refine gStepIter_succ Md 0 _ _ ?_
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]

private lemma run_cmpALen (n : ℕ) :
    ∀ (m : ℕ) (A acc : List Bool),
      if A.length = m then
        gStepIter Md (m + 1)
          (mkGCfg Md (some (.inl .cmpALen)) (.inl none)
            { inp := A, nStk := List.replicate n true, idxStk := List.replicate m true,
              tmp1 := acc } (empMd Md)) =
        some (mkGCfg Md (some (.inl .restALen)) (.inl none)
          { inp := [], nStk := List.replicate n true, tmp1 := A.reverse ++ acc } (empMd Md))
      else
        ∃ t st', t ≤ m + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ A.length + n + m + acc.length ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .cmpALen)) (.inl none)
              { inp := A, nStk := List.replicate n true, idxStk := List.replicate m true,
                tmp1 := acc } (empMd Md)) =
          some (mkGCfg Md (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMd Md)) := by
  intro m; induction m with
  | zero =>
    intro A acc
    cases A with
    | nil =>
      simp only [List.length_nil, ite_true, zero_add, List.replicate_zero, List.reverse_nil,
        List.nil_append]
      refine gStepIter_succ Md 0 _ _ ?_
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    | cons b t =>
      rw [if_neg (by simp)]
      refine ⟨1, { inp := b :: t, nStk := List.replicate n true, tmp1 := acc }, le_rfl, rfl, ?_, ?_⟩
      · simp [GPreStks.totalLen]
      · refine gStepIter_succ Md 0 _ _ ?_
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro A acc
    cases A with
    | nil =>
      rw [if_neg (by simp)]
      refine ⟨1, { nStk := List.replicate n true, idxStk := List.replicate k true, tmp1 := acc },
        by omega, rfl, ?_, ?_⟩
      · simp [GPreStks.totalLen]
      · refine gStepIter_succ Md 0 _ _ ?_
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
    | cons b t =>
      have hst : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl .cmpALen)) (.inl none)
            { inp := b :: t, nStk := List.replicate n true, idxStk := List.replicate (k + 1) true,
              tmp1 := acc } (empMd Md)) =
        some (mkGCfg Md (some (.inl .cmpALen)) (.inl none)
          { inp := t, nStk := List.replicate n true, idxStk := List.replicate k true,
            tmp1 := b :: acc } (empMd Md)) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
      have hrec := ih t (b :: acc)
      by_cases hlen : t.length = k
      · rw [if_pos hlen] at hrec
        rw [if_pos (by simp [hlen])]
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ Md (k + 1) _ _ hst, hrec]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [if_neg hlen] at hrec
        rw [if_neg (by simp [hlen])]
        rcases hrec with ⟨t1, st', ht1, hout, htot, hrun⟩
        refine ⟨t1 + 1, st', by omega, hout, ?_, ?_⟩
        · simp only [List.length_cons] at htot ⊢; omega
        · rw [gStepIter_succ Md t1 _ _ hst]; exact hrun

private lemma run_restALen (n : ℕ) :
    ∀ (ws acc : List Bool),
      gStepIter Md (ws.length + 1)
        (mkGCfg Md (some (.inl .restALen)) (.inl none)
          { inp := acc, nStk := List.replicate n true, tmp1 := ws } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.dupMove .nToUSimple))) (.inl none)
        { inp := ws.reverse ++ acc, nStk := List.replicate n true } (empMd Md)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ Md 0 _ _ ?_
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .restALen)) (.inl none)
          { inp := acc, nStk := List.replicate n true, tmp1 := b :: t } (empMd Md)) =
      some (mkGCfg Md (some (.inl .restALen)) (.inl none)
        { inp := b :: acc, nStk := List.replicate n true, tmp1 := t } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ Md (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma all_range_succ {P : ℕ → Bool} (k : ℕ) :
    (List.range (k + 1)).all P = ((List.range k).all P && P k) := by
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

private lemma any_range_succ {P : ℕ → Bool} (k : ℕ) :
    (List.range (k + 1)).any P = ((List.range k).any P || P k) := by
  rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private lemma gIsSimple_eq_all (n : ℕ) (A : List Bool) :
    gIsSimple n A =
      (List.range n).all fun i =>
        !(A[i * n + i]?.getD false) &&
        (List.range i).all fun j => A[i * n + j]?.getD false == A[j * n + i]?.getD false := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [gIsSimple]
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 i hi, h2 i hi⟩
  · intro h
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩

private lemma run_symInner (n : ℕ) (A : List Bool) (hAlen : A.length = n * n) (i : ℕ) (hi : i < n) :
    ∀ v : ℕ, v ≤ i →
      if (List.range v).all (fun j => A[i * n + j]?.getD false == A[j * n + i]?.getD false) then
        ∃ t, t ≤ v * (8 * n * n + 16 * n + 18) + 1 ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .symInner)) (.inl none)
              { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
                vStk := List.replicate v true } (empMd Md)) =
          some (mkGCfg Md (some (.inl .simpleOuter)) (.inl none)
            { inp := A, nStk := List.replicate n true, uStk := List.replicate i true } (empMd Md))
      else
        ∃ t st', t ≤ v * (8 * n * n + 16 * n + 18) + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ A.length + 3 * n ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .symInner)) (.inl none)
              { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
                vStk := List.replicate v true } (empMd Md)) =
          some (mkGCfg Md (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMd Md)) := by
  intro v; induction v with
  | zero =>
    intro _
    simp only [List.range_zero, List.all_nil, ite_true, zero_mul, zero_add, List.replicate_zero]
    refine ⟨1, le_rfl, gStepIter_succ Md 0 _ _ ?_⟩
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ v ih =>
    intro hv
    have hstep0 : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .symInner)) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
            vStk := List.replicate (v + 1) true } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.dupMove .uToCntSym1))) (.inl none)
        { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
          vStk := List.replicate v true } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    have s0 : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstep0
    have s1 := run_dup1_full Md .uToCntSym1 rfl (empMd Md)
      { inp := A, nStk := List.replicate n true, vStk := List.replicate v true } i
    dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s1
    have s2 := run_dup1_full Md .vToIdxSym1 rfl (empMd Md)
      { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
        cntStk := List.replicate i true } v
    dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s2
    have s3 := run_mulAdd Md .sym1 (empMd Md)
      { inp := A, uStk := List.replicate i true, vStk := List.replicate v true } n i v
    dsimp only [mulRetLab] at s3
    have s4 := run_lookupA Md .sym1
      { nStk := List.replicate n true, uStk := List.replicate i true,
        vStk := List.replicate v true } (i * n + v) A
    dsimp only [lookRetLab] at s4
    set b1 := A[i * n + v]?.getD false
    have s5 := run_dup1_full Md .vToCntSym2 rfl (empMd Md)
      { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
        bitStk := [b1] } v
    dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s5
    have s6 := run_dup1_full Md .uToIdxSym2 rfl (empMd Md)
      { inp := A, nStk := List.replicate n true, vStk := List.replicate v true,
        cntStk := List.replicate v true, bitStk := [b1] } i
    dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s6
    have s7 := run_mulAdd Md .sym2 (empMd Md)
      { inp := A, uStk := List.replicate i true, vStk := List.replicate v true,
        bitStk := [b1] } n v i
    dsimp only [mulRetLab] at s7
    have s8 := run_lookupA Md .sym2
      { nStk := List.replicate n true, uStk := List.replicate i true,
        vStk := List.replicate v true, bitStk := [b1] } (v * n + i) A
    dsimp only [lookRetLab] at s8
    set b2 := A[v * n + i]?.getD false
    have cPair := gStepIter_trans Md s0
      (gStepIter_trans Md s1 (gStepIter_trans Md s2 (gStepIter_trans Md s3
        (gStepIter_trans Md s4 (gStepIter_trans Md s5 (gStepIter_trans Md s6
          (gStepIter_trans Md s7 s8)))))))
    have htake1 : (A.take (i * n + v)).length ≤ A.length := by simp
    have htake2 : (A.take (v * n + i)).length ≤ A.length := by simp
    have hin : i * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have hvn : v * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have hi2n : i * (2 * n + 3) ≤ 2 * (n * n) + 3 * n := by
      calc i * (2 * n + 3) ≤ n * (2 * n + 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (n * n) + 3 * n := by ring
    have hv2n : v * (2 * n + 3) ≤ 2 * (n * n) + 3 * n := by
      calc v * (2 * n + 3) ≤ n * (2 * n + 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (n * n) + 3 * n := by ring
    have hmul_step : (v + 1) * (8 * n * n + 16 * n + 18) =
        (8 * (n * n) + 16 * n + 18) + v * (8 * n * n + 16 * n + 18) := by ring
    rw [all_range_succ]
    by_cases heq : b1 = b2
    · have hstep9 : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl .afterSym2)) (.inl none)
            { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
              vStk := List.replicate v true, bitStk := [b2, b1] } (empMd Md)) =
        some (mkGCfg Md (some (.inl .symInner)) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
            vStk := List.replicate v true } (empMd Md)) := by
        rw [← heq]; cases b1 <;>
          simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
      have s9 : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstep9
      have cOne := gStepIter_trans Md cPair s9
      have hbeq : (b1 == b2) = true := by simp [heq]
      rw [show (A[i * n + v]?.getD false == A[v * n + i]?.getD false) = true from hbeq,
        Bool.and_true]
      have hrec := ih (by omega)
      by_cases hall : (List.range v).all (fun j => A[i * n + j]?.getD false == A[j * n + i]?.getD false) = true
      · rw [if_pos hall] at hrec ⊢
        rcases hrec with ⟨t2, ht2, hrun2⟩
        refine ⟨_, ?_, gStepIter_trans Md cOne hrun2⟩
        omega
      · rw [if_neg hall] at hrec ⊢
        rcases hrec with ⟨t2, st', ht2, hout, htot, hrun2⟩
        refine ⟨_, st', ?_, hout, htot, gStepIter_trans Md cOne hrun2⟩
        omega
    · have hstep9 : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl .afterSym2)) (.inl none)
            { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
              vStk := List.replicate v true, bitStk := [b2, b1] } (empMd Md)) =
        some (mkGCfg Md (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
            vStk := List.replicate v true } (empMd Md)) := by
        cases hb1 : b1 <;> cases hb2 : b2 <;>
          first | exact absurd (hb1.trans hb2.symm) heq
                | simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
      have s9 : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstep9
      have hbeq : (b1 == b2) = false := by
        cases hb1 : b1 <;> cases hb2 : b2 <;> first | exact absurd (hb1.trans hb2.symm) heq | rfl
      rw [show (A[i * n + v]?.getD false == A[v * n + i]?.getD false) = false from hbeq,
        Bool.and_false, if_neg (by decide)]
      refine ⟨_, { inp := A, nStk := List.replicate n true, uStk := List.replicate i true,
                   vStk := List.replicate v true },
        ?_, rfl, ?_, gStepIter_trans Md cPair s9⟩
      · omega
      · simp [GPreStks.totalLen]; omega

private lemma run_simpleOuter (n : ℕ) (A : List Bool) (hAlen : A.length = n * n) :
    ∀ u : ℕ, u ≤ n →
      if (List.range u).all (fun i =>
          !(A[i * n + i]?.getD false) &&
          (List.range i).all fun j => A[i * n + j]?.getD false == A[j * n + i]?.getD false) then
        ∃ t, t ≤ u * (n * (8 * n * n + 16 * n + 18) + 4 * n * n + 10 * n + 12) + 1 ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .simpleOuter)) (.inl none)
              { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) =
          some (mkGCfg Md (some (.inl (.dupMove .nToUQuery))) (.inl none)
            { inp := A, nStk := List.replicate n true } (empMd Md))
      else
        ∃ t st', t ≤ u * (n * (8 * n * n + 16 * n + 18) + 4 * n * n + 10 * n + 12) + 1 ∧
          st'.out = [] ∧ st'.totalLen ≤ A.length + 3 * n ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .simpleOuter)) (.inl none)
              { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) =
          some (mkGCfg Md (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMd Md)) := by
  intro u; induction u with
  | zero =>
    intro _
    simp only [List.range_zero, List.all_nil, ite_true, zero_mul, zero_add, List.replicate_zero]
    refine ⟨1, le_rfl, gStepIter_succ Md 0 _ _ ?_⟩
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ u ih =>
    intro hu
    have hstep0 : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .simpleOuter)) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate (u + 1) true } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.dupMove .uToCntIdxDiag))) (.inl none)
        { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    have s0 : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstep0
    have s1 := run_dup2_full Md .uToCntIdxDiag .idxStk rfl (empMd Md)
      { inp := A, nStk := List.replicate n true } u
    dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s1
    have s2 := run_mulAdd Md .diag (empMd Md)
      { inp := A, uStk := List.replicate u true } n u u
    dsimp only [mulRetLab] at s2
    have s3 := run_lookupA Md .diag
      { nStk := List.replicate n true, uStk := List.replicate u true } (u * n + u) A
    dsimp only [lookRetLab] at s3
    have cDiag := gStepIter_trans Md s0 (gStepIter_trans Md s1 (gStepIter_trans Md s2 s3))
    have htakeD : (A.take (u * n + u)).length ≤ A.length := by simp
    have hun : u * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have hu2n : u * (2 * n + 3) ≤ 2 * (n * n) + 3 * n := by
      calc u * (2 * n + 3) ≤ n * (2 * n + 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (n * n) + 3 * n := by ring
    have hmul_row : (u + 1) * (n * (8 * n * n + 16 * n + 18) + 4 * n * n + 10 * n + 12) =
        (n * (8 * n * n + 16 * n + 18) + 4 * (n * n) + 10 * n + 12) +
        u * (n * (8 * n * n + 16 * n + 18) + 4 * n * n + 10 * n + 12) := by ring
    have hu_inner : u * (8 * n * n + 16 * n + 18) ≤ n * (8 * n * n + 16 * n + 18) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [all_range_succ]
    cases hd : A[u * n + u]?.getD false with
    | true =>
      rw [hd] at cDiag
      have hstepD : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl .afterDiag)) (.inl none)
            { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
              bitStk := [true] } (empMd Md)) =
        some (mkGCfg Md (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
      have sD : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstepD
      simp only [Bool.not_true, Bool.false_and, Bool.and_false]
      refine ⟨_, { inp := A, nStk := List.replicate n true, uStk := List.replicate u true },
        ?_, rfl, ?_, gStepIter_trans Md cDiag sD⟩
      · omega
      · simp [GPreStks.totalLen]; omega
    | false =>
      rw [hd] at cDiag
      have hstepD : TM2.step (gaProg Md)
          (mkGCfg Md (some (.inl .afterDiag)) (.inl none)
            { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
              bitStk := [false] } (empMd Md)) =
        some (mkGCfg Md (some (.inl (.dupMove .uToVSym))) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) := by
        simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
      have sD : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstepD
      have s4 := run_dup1_full Md .uToVSym rfl (empMd Md)
        { inp := A, nStk := List.replicate n true } u
      dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s4
      have cPre := gStepIter_trans Md cDiag (gStepIter_trans Md sD s4)
      simp only [Bool.not_false, Bool.true_and]
      have hsym := run_symInner Md n A hAlen u (by omega) u le_rfl
      by_cases hs : (List.range u).all (fun j => A[u * n + j]?.getD false == A[j * n + u]?.getD false) = true
      · rw [if_pos hs] at hsym
        rw [hs, Bool.and_true]
        rcases hsym with ⟨ts, hts, hrunS⟩
        have hrec := ih (by omega)
        by_cases hall : (List.range u).all (fun i =>
            !(A[i * n + i]?.getD false) &&
            (List.range i).all fun j => A[i * n + j]?.getD false == A[j * n + i]?.getD false) = true
        · rw [if_pos hall] at hrec ⊢
          rcases hrec with ⟨tr, htr, hrunR⟩
          refine ⟨_, ?_, gStepIter_trans Md (gStepIter_trans Md cPre hrunS) hrunR⟩
          omega
        · rw [if_neg hall] at hrec ⊢
          rcases hrec with ⟨tr, st', htr, hout, htot, hrunR⟩
          refine ⟨_, st', ?_, hout, htot, gStepIter_trans Md (gStepIter_trans Md cPre hrunS) hrunR⟩
          omega
      · rw [if_neg hs] at hsym
        have hs' : (List.range u).all (fun j => A[u * n + j]?.getD false == A[j * n + u]?.getD false) = false :=
          Bool.eq_false_iff.mpr hs
        rw [hs', Bool.and_false, if_neg (by decide)]
        rcases hsym with ⟨ts, st', hts, hout, htot, hrunS⟩
        refine ⟨_, st', ?_, hout, htot, gStepIter_trans Md cPre hrunS⟩
        omega

private lemma run_oneQuery (n N : ℕ) (A : List Bool) (hAlen : A.length = n * n)
    (hQbound : 3 * (n + 1 + 2 * (n * n)) ≤ 2 * N)
    (u v : ℕ) (hu : u < n) (hv : v < n) :
    let q := gEncUnary n ++ A.set (u * n + u) true ++ A.set (v * n + v) true
    ∃ t, t ≤ 10 * n * n + 12 * n + 16 + Md.time.eval (2 * N) ∧
      gStepIter Md t
        (mkGCfg Md (some (.inl (.dupMove .vToCntIdxEmitV))) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
            vStk := List.replicate v true } (empMd Md)) =
      some (if D q then
        mkGCfg Md (some (.inl .queryInner)) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
            vStk := List.replicate v true } (empMd Md)
      else
        mkGCfg Md (some (.inl (.drainAll true ⟨0, by decide⟩))) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
            vStk := List.replicate v true } (empMd Md)) := by
  intro q
  have hv_lt : v * n + v < A.length := by
    have h1 : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
    have h2 : (v + 1) * n = v * n + n := by ring
    omega
  have hu_lt : u * n + u < A.length := by
    have h1 : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
    have h2 : (u + 1) * n = u * n + n := by ring
    omega
  set st0 : GPreStks :=
    { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
      vStk := List.replicate v true }
  have s1 := run_dup2_full Md .vToCntIdxEmitV .idxStk rfl (empMd Md)
    { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } v
  dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s1
  have s2 := run_mulAdd Md .emitV (empMd Md)
    { inp := A, uStk := List.replicate u true, vStk := List.replicate v true } n v v
  dsimp only [mulRetLab] at s2
  have s3 := run_setScan Md false (empMd Md)
    { nStk := List.replicate n true, uStk := List.replicate u true,
      vStk := List.replicate v true } (v * n + v) A [] [] hv_lt
  simp only [List.append_nil] at s3
  have s4 := run_setEmit Md false
    { nStk := List.replicate n true, uStk := List.replicate u true,
      vStk := List.replicate v true, tmp2 := A.reverse } (A.set (v * n + v) true).reverse []
  simp only [List.length_reverse, List.length_set, List.reverse_reverse, List.append_nil,
    bitEncode_list_nil, List.map_nil, mdK0Stk_nil] at s4
  set Av := A.set (v * n + v) true
  have s5 := run_setRestA_false Md
    { nStk := List.replicate n true, uStk := List.replicate u true,
      vStk := List.replicate v true }
    (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode Av))) A.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s5
  have s6 := run_dup2_full Md .uToCntIdxEmitU .idxStk rfl
    (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode Av)))
    { inp := A, nStk := List.replicate n true, vStk := List.replicate v true } u
  dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s6
  have s7 := run_mulAdd Md .emitU
    (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode Av)))
    { inp := A, uStk := List.replicate u true, vStk := List.replicate v true } n u u
  dsimp only [mulRetLab] at s7
  have s8 := run_setScan Md true
    (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode Av)))
    { nStk := List.replicate n true, uStk := List.replicate u true,
      vStk := List.replicate v true } (u * n + u) A [] [] hu_lt
  simp only [List.append_nil] at s8
  have s9 := run_setEmit Md true
    { nStk := List.replicate n true, uStk := List.replicate u true,
      vStk := List.replicate v true, tmp2 := A.reverse } (A.set (u * n + u) true).reverse Av
  simp only [List.length_reverse, List.length_set, List.reverse_reverse] at s9
  set Au := A.set (u * n + u) true
  have s10 := run_setRestA_true Md
    { nStk := List.replicate n true, uStk := List.replicate u true,
      vStk := List.replicate v true } (Au ++ Av) A.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s10
  have s11 := run_emitNMove Md
    { inp := A, uStk := List.replicate u true, vStk := List.replicate v true } n 0 (false :: (Au ++ Av))
  simp only [add_zero, List.replicate_zero] at s11
  have hq_eq : List.replicate n true ++ (false :: (Au ++ Av)) = q := by
    simp only [q, gEncUnary, Au, Av, List.append_assoc, List.cons_append, List.nil_append]
  rw [hq_eq] at s11
  have s12 := run_emitNRest Md
    { inp := A, uStk := List.replicate u true, vStk := List.replicate v true }
    (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode q))) n 0
  simp only [add_zero, List.replicate_zero] at s12
  -- Execute lifted `Md.tm` on `q`
  let hmd := Md.outputsFun q
  have hq_len : (bitEncode q).length ≤ 2 * N := by
    rw [bitEncode_list_len]
    have hql : q.length = n + 1 + 2 * (n * n) := by
      dsimp only [q, gEncUnary]
      simp only [List.length_append, List.length_replicate, List.length_singleton,
        List.length_set, hAlen]
      omega
    omega
  have hmd_steps : hmd.steps ≤ Md.time.eval (2 * N) :=
    hmd.steps_le_m.trans (eval_mono_nat Md.time hq_len)
  have hmd_init : mkGCfg Md (some (.inr Md.tm.main)) (.inr Md.tm.initialState) st0
      (mdK0Stk Md (List.map Md.inputAlphabet.invFun (bitEncode q))) =
      liftMdCfg Md st0 (initList Md.tm (List.map Md.inputAlphabet.invFun (bitEncode q))) := by
    dsimp only [liftMdCfg, initList, mkGCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkGStk, mdK0Stk, Function.update, empMd]; split_ifs with h
      · subst h; rfl
      · rfl
  have hmd_halt : liftMdCfg Md st0
      (haltList Md.tm (List.map Md.outputAlphabet.invFun (bitEncode (D q)))) =
      mkGCfg Md (some (.inl .afterOracle)) (.inl none) st0
        (mdK1Stk Md [Md.outputAlphabet.invFun (D q)]) := by
    dsimp only [liftMdCfg, haltList, mkGCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkGStk, mdK1Stk, Function.update, empMd]; split_ifs with h
      · subst h; rfl
      · rfl
  have sMd := run_Md_iter Md st0 hmd.steps _ _ hmd.evals_in_steps
  dsimp only [bitEncode] at hmd_init hmd_halt
  rw [← hmd_init, hmd_halt] at sMd
  have hstepAfter : TM2.step (gaProg Md)
      (mkGCfg Md (some (.inl .afterOracle)) (.inl none) st0
        (mdK1Stk Md [Md.outputAlphabet.invFun (D q)])) =
      some (if D q then
        mkGCfg Md (some (.inl .queryInner)) (.inl none) st0 (empMd Md)
      else
        mkGCfg Md (some (.inl (.drainAll true ⟨0, by decide⟩))) (.inl none) st0 (empMd Md)) := by
    cases hDq : D q <;>
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt]
  have sAfter : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstepAfter
  have cAll := gStepIter_trans Md s1
    (gStepIter_trans Md s2 (gStepIter_trans Md s3 (gStepIter_trans Md s4
      (gStepIter_trans Md s5 (gStepIter_trans Md s6 (gStepIter_trans Md s7
        (gStepIter_trans Md s8 (gStepIter_trans Md s9 (gStepIter_trans Md s10
          (gStepIter_trans Md s11 (gStepIter_trans Md s12
            (gStepIter_trans Md sMd sAfter))))))))))))
  have hv2n : v * (2 * n + 3) ≤ 2 * (n * n) + 3 * n := by
    calc v * (2 * n + 3) ≤ n * (2 * n + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (n * n) + 3 * n := by ring
  have hu2n : u * (2 * n + 3) ≤ 2 * (n * n) + 3 * n := by
    calc u * (2 * n + 3) ≤ n * (2 * n + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (n * n) + 3 * n := by ring
  have h10nn : 10 * n * n = 10 * (n * n) := by ring
  refine ⟨_, ?_, cAll⟩
  omega

private lemma run_queryInner (n N : ℕ) (A : List Bool) (hAlen : A.length = n * n)
    (hQbound : 3 * (n + 1 + 2 * (n * n)) ≤ 2 * N) (u : ℕ) (hu : u < n) :
    ∀ v : ℕ, v ≤ u →
      if (List.range v).any (fun j =>
          !D (gEncUnary n ++ A.set (u * n + u) true ++ A.set (j * n + j) true)) then
        ∃ t st', t ≤ v * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 1 ∧
          st'.out = [] ∧ st'.totalLen ≤ A.length + 3 * n ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .queryInner)) (.inl none)
              { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
                vStk := List.replicate v true } (empMd Md)) =
          some (mkGCfg Md (some (.inl (.drainAll true ⟨0, by decide⟩))) (.inl none) st' (empMd Md))
      else
        ∃ t, t ≤ v * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 1 ∧
          gStepIter Md t
            (mkGCfg Md (some (.inl .queryInner)) (.inl none)
              { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
                vStk := List.replicate v true } (empMd Md)) =
          some (mkGCfg Md (some (.inl .queryOuter)) (.inl none)
            { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) := by
  intro v; induction v with
  | zero =>
    intro _
    simp only [List.range_zero, List.any_nil, zero_mul, zero_add, List.replicate_zero]
    refine ⟨1, le_rfl, gStepIter_succ Md 0 _ _ ?_⟩
    simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ v ih =>
    intro hv
    have hstep0 : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .queryInner)) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
            vStk := List.replicate (v + 1) true } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.dupMove .vToCntIdxEmitV))) (.inl none)
        { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
          vStk := List.replicate v true } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    have s0 : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstep0
    obtain ⟨tq, htq, hrunQ⟩ := run_oneQuery Md n N A hAlen hQbound u v hu (by omega)
    have hmul_q : (v + 1) * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) =
        (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) +
        v * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) := by ring
    rw [any_range_succ]
    cases hDq : D (gEncUnary n ++ A.set (u * n + u) true ++ A.set (v * n + v) true) with
    | false =>
      rw [hDq] at hrunQ; simp only [Bool.false_eq_true, ite_false] at hrunQ
      simp only [Bool.not_false, Bool.or_true, ite_true]
      refine ⟨_, { inp := A, nStk := List.replicate n true, uStk := List.replicate u true,
                   vStk := List.replicate v true },
        ?_, rfl, ?_, gStepIter_trans Md s0 hrunQ⟩
      · omega
      · simp [GPreStks.totalLen]; omega
    | true =>
      rw [hDq] at hrunQ; simp only [ite_true] at hrunQ
      simp only [Bool.not_true, Bool.or_false]
      have hrec := ih (by omega)
      by_cases hany : (List.range v).any (fun j =>
          !D (gEncUnary n ++ A.set (u * n + u) true ++ A.set (j * n + j) true)) = true
      · rw [if_pos hany] at hrec ⊢
        rcases hrec with ⟨tr, st', htr, hout, htot, hrunR⟩
        refine ⟨_, st', ?_, hout, htot, gStepIter_trans Md (gStepIter_trans Md s0 hrunQ) hrunR⟩
        omega
      · rw [if_neg hany] at hrec ⊢
        rcases hrec with ⟨tr, htr, hrunR⟩
        refine ⟨_, ?_, gStepIter_trans Md (gStepIter_trans Md s0 hrunQ) hrunR⟩
        omega

private lemma run_queryOuter (n N : ℕ) (A : List Bool) (hAlen : A.length = n * n)
    (hQbound : 3 * (n + 1 + 2 * (n * n)) ≤ 2 * N) :
    ∀ u : ℕ, u ≤ n →
      let res := (List.range u).any fun i =>
        (List.range i).any fun j =>
          !D (gEncUnary n ++ A.set (i * n + i) true ++ A.set (j * n + j) true)
      ∃ t st', t ≤ u * (n * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 2 * n + 4) + 1 ∧
        st'.out = [] ∧ st'.totalLen ≤ A.length + 3 * n ∧
        gStepIter Md t
          (mkGCfg Md (some (.inl .queryOuter)) (.inl none)
            { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) =
        some (mkGCfg Md (some (.inl (.drainAll res ⟨0, by decide⟩))) (.inl none) st' (empMd Md)) := by
  intro u; induction u with
  | zero =>
    intro _
    simp only [List.range_zero, List.any_nil, zero_mul, zero_add, List.replicate_zero]
    refine ⟨1, { inp := A, nStk := List.replicate n true }, le_rfl, rfl, ?_, gStepIter_succ Md 0 _ _ ?_⟩
    · simp [GPreStks.totalLen]; omega
    · simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ u ih =>
    intro hu
    have hstep0 : TM2.step (gaProg Md)
        (mkGCfg Md (some (.inl .queryOuter)) (.inl none)
          { inp := A, nStk := List.replicate n true, uStk := List.replicate (u + 1) true } (empMd Md)) =
      some (mkGCfg Md (some (.inl (.dupMove .uToVQuery))) (.inl none)
        { inp := A, nStk := List.replicate n true, uStk := List.replicate u true } (empMd Md)) := by
      simp [TM2.step, gaProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    have s0 : gStepIter Md 1 _ = _ := gStepIter_succ Md 0 _ _ hstep0
    have s1 := run_dup1_full Md .uToVQuery rfl (empMd Md)
      { inp := A, nStk := List.replicate n true } u
    dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at s1
    have cPre := gStepIter_trans Md s0 s1
    have hinner := run_queryInner Md n N A hAlen hQbound u (by omega) u le_rfl
    have hu_in : u * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) ≤
        n * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul_out :
        (u + 1) * (n * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 2 * n + 4) =
        (n * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 2 * n + 4) +
        u * (n * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 2 * n + 4) := by ring
    dsimp only
    rw [any_range_succ]
    by_cases hiu : (List.range u).any (fun j =>
        !D (gEncUnary n ++ A.set (u * n + u) true ++ A.set (j * n + j) true)) = true
    · rw [if_pos hiu] at hinner
      rw [hiu, Bool.or_true]
      rcases hinner with ⟨ti, st', hti, hout, htot, hrunI⟩
      refine ⟨_, st', ?_, hout, htot, gStepIter_trans Md cPre hrunI⟩
      omega
    · rw [if_neg hiu] at hinner
      have hiu' : (List.range u).any (fun j =>
          !D (gEncUnary n ++ A.set (u * n + u) true ++ A.set (j * n + j) true)) = false :=
        Bool.eq_false_iff.mpr hiu
      rw [hiu', Bool.or_false]
      rcases hinner with ⟨ti, hti, hrunI⟩
      rcases ih (by omega) with ⟨tr, st', htr, hout, htot, hrunR⟩
      refine ⟨_, st', ?_, hout, htot, gStepIter_trans Md (gStepIter_trans Md cPre hrunI) hrunR⟩
      omega

private noncomputable def gaTimePoly : Polynomial ℕ :=
  Polynomial.C 60 * Polynomial.X ^ 2 + Polynomial.C 100 * Polynomial.X + Polynomial.C 100 +
  Polynomial.X * Md.time.comp (Polynomial.C 2 * Polynomial.X)

private lemma gaTimePoly_eval (N : ℕ) :
    (gaTimePoly Md).eval N =
    60 * N ^ 2 + 100 * N + 100 + N * Md.time.eval (2 * N) := by
  simp only [gaTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]

private lemma ga_exists_steps (x : List Bool) :
    ∃ t ≤ (gaTimePoly Md).eval (bitEncode x).length,
      gStepIter Md t
        (initList (gaTM Md) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (gaTM Md)
        (List.map (Equiv.refl Bool).invFun (bitEncode (gaFromGNI D x)))) := by
  set N := (bitEncode x).length
  have hN : N = 3 * x.length := bitEncode_list_len x
  have hx_le : x.length ≤ N := by omega
  have hPT : (gaTimePoly Md).eval N =
      60 * N ^ 2 + 100 * N + 100 + N * Md.time.eval (2 * N) :=
    gaTimePoly_eval Md N
  have hinit : initList (gaTM Md) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      mkGCfg Md (some (.inl .decodeX)) (.inl none) { inp := bitEncode x } (empMd Md) := by
    dsimp only [initList, mkGCfg, gaTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkGStk, GPreStks.get]
    · simp [mkGStk, empMd]
  let mkRes : Bool → Option (GCfg Md) := fun b =>
    some (haltList (gaTM Md) (List.map (Equiv.refl Bool).invFun (bitEncode b)))
  have s0a := run_decodeX Md x []
  simp only [List.append_nil] at s0a
  have s0b := run_revX Md x.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s0b
  have c0 := gStepIter_trans Md s0a s0b
  have hpn := run_parseN Md x 0
  simp only [add_zero, List.replicate_zero] at hpn
  cases huN : gUnary x with
  | none =>
    rw [huN] at hpn; dsimp only at hpn
    rcases hpn with ⟨tN, stF, htN, houtF, hlenF, hrunN⟩
    have sD := run_drainAll Md false stF houtF
    have cF := gStepIter_trans Md (gStepIter_trans Md c0 hrunN) sD
    rw [← hinit] at cF
    have hval : gaFromGNI D x = false := by simp [gaFromGNI, huN]
    refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
    rw [hPT]; linarith [Nat.zero_le (N ^ 2), Nat.zero_le (N * Md.time.eval (2 * N))]
  | some pN =>
    rcases pN with ⟨n, A⟩
    rw [huN] at hpn; dsimp only at hpn
    have hlN := gUnary_len x n A huN
    have c1 := gStepIter_trans Md c0 hpn
    have hge2 := run_checkGe2 Md A n
    by_cases hn2 : 2 ≤ n
    · rw [if_pos hn2] at hge2
      have c2 := gStepIter_trans Md c1 hge2
      have sNcnt := run_dup1_full Md .nToCnt rfl (empMd Md) { inp := A } n
      dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at sNcnt
      have sMul := run_mulAdd Md .checkLen (empMd Md) { inp := A } n n 0
      simp only [add_zero, List.replicate_zero, mulRetLab] at sMul
      have c3 := gStepIter_trans Md c2 (gStepIter_trans Md sNcnt sMul)
      have hcmp := run_cmpALen Md n (n * n) A []
      simp only [List.append_nil] at hcmp
      have hn_mul : n * (2 * n + 3) ≤ 2 * N ^ 2 + 3 * N := by
        calc n * (2 * n + 3) ≤ N * (2 * N + 3) := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 * N ^ 2 + 3 * N := by ring
      have hnn_le2 : n * n ≤ N ^ 2 := by
        calc n * n ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
          _ = N ^ 2 := by ring
      by_cases hAlen : A.length = n * n
      · rw [if_pos hAlen] at hcmp
        have hnn_le : n * n ≤ N := by omega
        have sRest := run_restALen Md n A.reverse []
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sRest
        have sN2U := run_dup1_full Md .nToUSimple rfl (empMd Md) { inp := A } n
        dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at sN2U
        have c4 := gStepIter_trans Md c3
          (gStepIter_trans Md hcmp (gStepIter_trans Md sRest sN2U))
        -- Phase 2: check `gIsSimple n A`
        have hSimp := run_simpleOuter Md n A hAlen n le_rfl
        have hSimp_quad :
            n * (n * (8 * n * n + 16 * n + 18) + 4 * n * n + 10 * n + 12) ≤
            28 * N ^ 2 + 40 * N := by
          have h1 : n * n * (n * n) ≤ N ^ 2 := by
            calc n * n * (n * n) ≤ N * N := Nat.mul_le_mul hnn_le hnn_le
              _ = N ^ 2 := by ring
          have h2 : n * (n * n) ≤ N ^ 2 := by
            calc n * (n * n) ≤ N * N := Nat.mul_le_mul (by omega) hnn_le
              _ = N ^ 2 := by ring
          have hexp :
              n * (n * (8 * n * n + 16 * n + 18) + 4 * n * n + 10 * n + 12) =
              8 * (n * n * (n * n)) + 20 * (n * (n * n)) + 28 * (n * n) + 12 * n := by ring
          omega
        by_cases hS : gIsSimple n A = true
        · have hS' := hS
          rw [gIsSimple_eq_all] at hS'
          rw [if_pos hS'] at hSimp
          rcases hSimp with ⟨tS, htS, hrunS⟩
          have sN2Uq := run_dup1_full Md .nToUQuery rfl (empMd Md) { inp := A } n
          dsimp only [dupSrc, dupDst1, dupNext, GPreStks.set] at sN2Uq
          have c5 := gStepIter_trans Md (gStepIter_trans Md c4 hrunS) sN2Uq
          -- Phase 3: oracle loop
          have hQbound : 3 * (n + 1 + 2 * (n * n)) ≤ 2 * N := by omega
          rcases run_queryOuter Md n N A hAlen hQbound n le_rfl with
            ⟨tQ, stF, htQ, houtF, hlenF, hrunQ⟩
          have sD := run_drainAll Md
            ((List.range n).any fun i =>
              (List.range i).any fun j =>
                !D (gEncUnary n ++ A.set (i * n + i) true ++ A.set (j * n + j) true))
            stF houtF
          have cF := gStepIter_trans Md (gStepIter_trans Md c5 hrunQ) sD
          rw [← hinit] at cF
          have hval : gaFromGNI D x =
              ((List.range n).any fun i =>
                (List.range i).any fun j =>
                  !D (gEncUnary n ++ A.set (i * n + i) true ++ A.set (j * n + j) true)) := by
            simp [gaFromGNI, huN, hn2, hAlen, hS]
          refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
          have hQ_quad :
              n * (n * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 2 * n + 4) ≤
              22 * N ^ 2 + 23 * N + N * Md.time.eval (2 * N) := by
            have h1 : n * n * (n * n) ≤ N ^ 2 := by
              calc n * n * (n * n) ≤ N * N := Nat.mul_le_mul hnn_le hnn_le
                _ = N ^ 2 := by ring
            have h2 : n * (n * n) ≤ N ^ 2 := by
              calc n * (n * n) ≤ N * N := Nat.mul_le_mul (by omega) hnn_le
                _ = N ^ 2 := by ring
            have h3 : (n * n) * Md.time.eval (2 * N) ≤ N * Md.time.eval (2 * N) :=
              Nat.mul_le_mul_right _ hnn_le
            have hexp :
                n * (n * (10 * n * n + 12 * n + 17 + Md.time.eval (2 * N)) + 2 * n + 4) =
                10 * (n * n * (n * n)) + 12 * (n * (n * n)) + 19 * (n * n) + 4 * n +
                  (n * n) * Md.time.eval (2 * N) := by ring
            omega
          rw [hPT]; linarith
        · have hS' : ¬ ((List.range n).all (fun i =>
              !(A[i * n + i]?.getD false) &&
              (List.range i).all fun j => A[i * n + j]?.getD false == A[j * n + i]?.getD false) = true) := by
            rw [← gIsSimple_eq_all]; exact hS
          rw [if_neg hS'] at hSimp
          rcases hSimp with ⟨tS, stF, htS, houtF, hlenF, hrunS⟩
          have sD := run_drainAll Md false stF houtF
          have cF := gStepIter_trans Md (gStepIter_trans Md c4 hrunS) sD
          rw [← hinit] at cF
          have hval : gaFromGNI D x = false := by
            have hSf : gIsSimple n A = false := Bool.eq_false_iff.mpr hS
            simp [gaFromGNI, huN, hSf]
          refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
          rw [hPT]; linarith [Nat.zero_le (N * Md.time.eval (2 * N))]
      · rw [if_neg hAlen] at hcmp
        rcases hcmp with ⟨tC, stF, htC, houtF, hlenF, hrunC⟩
        simp only [List.length_nil, add_zero] at hlenF
        have sD := run_drainAll Md false stF houtF
        have cF := gStepIter_trans Md (gStepIter_trans Md c3 hrunC) sD
        rw [← hinit] at cF
        have hval : gaFromGNI D x = false := by simp [gaFromGNI, huN, hAlen]
        refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
        rw [hPT]; linarith [Nat.zero_le (N * Md.time.eval (2 * N))]
    · rw [if_neg hn2] at hge2
      rcases hge2 with ⟨stF, houtF, hlenF, hrun2⟩
      have sD := run_drainAll Md false stF houtF
      have cF := gStepIter_trans Md (gStepIter_trans Md c1 hrun2) sD
      rw [← hinit] at cF
      have hval : gaFromGNI D x = false := by simp [gaFromGNI, huN, hn2]
      refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
      rw [hPT]; linarith [Nat.zero_le (N ^ 2), Nat.zero_le (N * Md.time.eval (2 * N))]

private noncomputable def gaComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (gaFromGNI D) where
  tm := gaTM Md
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := gaTimePoly Md
  outputsFun x :=
    { steps := (ga_exists_steps Md x).choose
      evals_in_steps := (ga_exists_steps Md x).choose_spec.2
      steps_le_m := (ga_exists_steps Md x).choose_spec.1 }

end GAOracleMachine

end OMA.PneNPR15H4R1H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R15_H4_R1_H2_R1.H1 := by
  intro D ⟨Md⟩
  exact ⟨OMA.PneNPR15H4R1H2R1H1.gaComputable Md⟩
