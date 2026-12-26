import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H2`

We prove that for every polynomial-time witness generator `g : List Bool → List Bool`, the
1-output NAND-circuit verifier `fun x => evalCSAT (x, g x)` is computable in polynomial time
(`IsPolyTime`).

On input `bitEncode x`:
1. Decode `x` onto `inp` while emitting `bitEncode x` onto `Mg.tm.k₀`, and execute lifted `Mg.tm`.
2. Decode `g x` from `Mg.tm.k₁` onto `wStk` (clearing all `Mg.tm` stacks back to empty).
3. Parse `n ≥ 1` via `unary x` and verify `(g x).length = n` (rejecting early with `false` if
   malformed, `n = 0`, or `(g x).length ≠ n`).
4. Parse `g` via `unary` and stream through all `g` NAND gates `(a, b)`, evaluating wire `a`,
   wire `b`, and appending `!(va && vb)` to `wStk` in place (`wStk.length ≤ |x|` at every step).
5. Parse the output wire index `o`, read `wStk[o]?.getD false`, drain all 7 working stacks,
   push the result bit onto `out`, and halt.
-/

namespace OMA.PneNPR18H4R2H2R1H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private def cUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def cGates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do
      let (a, bs) ← cUnary bs; let (b, bs) ← cUnary bs; let (gs, bs) ← prev bs
      some ((a, b) :: gs, bs))

private def cCirc1 (bs : List Bool) : Option ((List (ℕ × ℕ) × ℕ) × List Bool) := do
  let (g, bs) ← cUnary bs; let (gs, bs) ← cGates g bs; let (o, bs) ← cUnary bs
  some ((gs, o), bs)

private def nandStep (w : List Bool) (p : ℕ × ℕ) : List Bool :=
  w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]

private def evalCSAT (xw : List Bool × List Bool) : Bool :=
  match do let (n, bs) ← cUnary xw.1; let (c, _) ← cCirc1 bs; some (n, c) with
  | none => false
  | some (n, (gs, o)) =>
    if n = 0 then false
    else decide (xw.2.length = n) && (gs.foldl nandStep xw.2)[o]?.getD false

private lemma cUnary_nil : cUnary [] = none := rfl
private lemma cUnary_false (t : List Bool) : cUnary (false :: t) = some (0, t) := rfl
private lemma cUnary_true (t : List Bool) :
    cUnary (true :: t) = (cUnary t).map (fun p => (p.1 + 1, p.2)) := rfl
private lemma cGates_zero (bs : List Bool) : cGates 0 bs = some ([], bs) := rfl
private lemma cGates_succ (g : ℕ) (bs : List Bool) :
    cGates (g + 1) bs = (do let (a, bs1) ← cUnary bs; let (b, bs2) ← cUnary bs1
                            let (gs1, bs3) ← cGates g bs2; some ((a, b) :: gs1, bs3)) := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma cUnary_len : ∀ bs k rest, cUnary bs = some (k, rest) → k + 1 + rest.length = bs.length := by
  intro bs; induction bs with
  | nil => intro k rest h; cases h
  | cons b r ih =>
    intro k rest h
    cases b with
    | false =>
      change some (0, r) = some (k, rest) at h
      cases h; simp only [List.length_cons]; omega
    | true =>
      change (cUnary r).map (fun p => (p.1 + 1, p.2)) = some (k, rest) at h
      cases hr : cUnary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hk := ih p.1 p.2 hr
        simp only [List.length_cons]; omega

private lemma cGates_len : ∀ g bs gs rest, cGates g bs = some (gs, rest) →
    gs.length = g ∧ 2 * g + rest.length ≤ bs.length := by
  intro g; induction g with
  | zero =>
    intro bs gs rest h
    change some ([], bs) = some (gs, rest) at h
    cases h; simp
  | succ g ih =>
    intro bs gs rest h
    change (do let (a, bs1) ← cUnary bs; let (b, bs2) ← cUnary bs1; let (gs1, bs3) ← cGates g bs2
               some ((a, b) :: gs1, bs3)) = some (gs, rest) at h
    cases h1 : cUnary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : cUnary p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h3 : cGates g p2.2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rw [h3] at h; simp only [Option.bind_some] at h
          cases h
          have hl1 := cUnary_len bs p1.1 p1.2 h1
          have hl2 := cUnary_len p1.2 p2.1 p2.2 h2
          obtain ⟨hgl, hbl⟩ := ih p2.2 p3.1 p3.2 h3
          refine ⟨by simp [hgl], by omega⟩

private def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushCount q
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k0 : K) :
    ∀ (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k : K, List (Γ k)),
      ((TM2.stepAux s v S).stk k0).length ≤ (S k0).length + stmtPushCount s := by
  intro s; induction s with
  | push k g q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih v (Function.update S k (g v :: S k))
    have h2 : (Function.update S k (g v :: S k) k0).length ≤ (S k0).length + 1 := by
      dsimp only [Function.update]; split_ifs with h
      · subst h; simp
      · omega
    omega
  | peek k g q ih =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
  | pop k g q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih (g v (S k).head?) (Function.update S k (S k).tail)
    have h2 : (Function.update S k (S k).tail k0).length ≤ (S k0).length := by
      dsimp only [Function.update]; split_ifs with h
      · subst h; simp
      · exact le_refl _
    omega
  | load g q ih =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]
    cases g v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto g => intro v S; simp [TM2.stepAux, stmtPushCount]
  | halt => intro v S; simp [TM2.stepAux, stmtPushCount]

private def maxPush (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l => stmtPushCount (tm.m l))

private lemma iter_stk_len_le (tm : FinTM2) (k0 : tm.K) :
    ∀ (t : ℕ) (cfg cfg' : tm.Cfg),
      (fun o => Option.bind o tm.step)^[t] (some cfg) = some cfg' →
      (cfg'.stk k0).length ≤ (cfg.stk k0).length + t * maxPush tm := by
  let : DecidableEq tm.K := tm.kDecidableEq
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; simp
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have h1 : (cfg1.stk k0).length ≤ (S k0).length + stmtPushCount (tm.m l) := by
          have hst' : some (TM2.stepAux (tm.m l) v S) = some cfg1 := hst
          cases hst'
          exact stepAux_stk_len_le k0 (tm.m l) v S
        have hsup : stmtPushCount (tm.m l) ≤ maxPush tm :=
          Finset.le_sup (f := fun l => stmtPushCount (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
        have h2 := ih cfg1 cfg' h
        have hmul : (t + 1) * maxPush tm = maxPush tm + t * maxPush tm := by ring
        dsimp only
        omega

private inductive CPK
  | inp | wStk | nStk | gStk | idxStk | bitStk | tmp1 | out
  deriving DecidableEq

private instance : Fintype CPK :=
  Fintype.ofEquiv (Fin 8)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .wStk | 2 => .nStk | 3 => .gStk
        | 4 => .idxStk | 5 => .bitStk | 6 => .tmp1 | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .wStk => ⟨1, by decide⟩ | .nStk => ⟨2, by decide⟩
        | .gStk => ⟨3, by decide⟩ | .idxStk => ⟨4, by decide⟩ | .bitStk => ⟨5, by decide⟩
        | .tmp1 => ⟨6, by decide⟩ | .out => ⟨7, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure CPreStks where
  inp    : List Bool := []
  wStk   : List Bool := []
  nStk   : List Bool := []
  gStk   : List Bool := []
  idxStk : List Bool := []
  bitStk : List Bool := []
  tmp1   : List Bool := []
  out    : List Bool := []

private def CPreStks.get (st : CPreStks) : CPK → List Bool
  | .inp => st.inp | .wStk => st.wStk | .nStk => st.nStk | .gStk => st.gStk
  | .idxStk => st.idxStk | .bitStk => st.bitStk | .tmp1 => st.tmp1 | .out => st.out

private def CPreStks.set (st : CPreStks) (k : CPK) (v : List Bool) : CPreStks :=
  match k with
  | .inp => { st with inp := v } | .wStk => { st with wStk := v }
  | .nStk => { st with nStk := v } | .gStk => { st with gStk := v }
  | .idxStk => { st with idxStk := v } | .bitStk => { st with bitStk := v }
  | .tmp1 => { st with tmp1 := v } | .out => { st with out := v }

@[simp] private lemma CPreStks.get_set_self (st : CPreStks) (k : CPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma CPreStks.get_set_ne (st : CPreStks) {k₁ k₂ : CPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma CPreStks.set_set_self (st : CPreStks) (k : CPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private lemma CPreStks.set_get_self (st : CPreStks) (k : CPK) :
    st.set k (st.get k) = st := by cases k <;> cases st <;> rfl

private def CPreStks.totalLen (st : CPreStks) : ℕ :=
  st.inp.length + st.wStk.length + st.nStk.length + st.gStk.length +
  st.idxStk.length + st.bitStk.length + st.tmp1.length

private def cpkOfFin : Fin 7 → CPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .wStk | ⟨2, _⟩ => .nStk | ⟨3, _⟩ => .gStk
  | ⟨4, _⟩ => .idxStk | ⟨5, _⟩ => .bitStk | ⟨6, _⟩ => .tmp1

private inductive CLab
  | decodeX | revCopyX
  | decodeW | revW
  | parseN | cmpWLen | restW | parseG
  | evalGates | readA | lookupA | restWA | readB | lookupB | restWB | appendMove | appendRest
  | readO | lookupO
  | drainAll (res : Bool) (idx : Fin 7)
  deriving DecidableEq

private def cLabEquiv : CLab ≃ Fin 19 ⊕ (Bool × Fin 7) where
  toFun
    | .decodeX => .inl 0 | .revCopyX => .inl 1 | .decodeW => .inl 2 | .revW => .inl 3
    | .parseN => .inl 4 | .cmpWLen => .inl 5 | .restW => .inl 6 | .parseG => .inl 7
    | .evalGates => .inl 8 | .readA => .inl 9 | .lookupA => .inl 10 | .restWA => .inl 11
    | .readB => .inl 12 | .lookupB => .inl 13 | .restWB => .inl 14 | .appendMove => .inl 15
    | .appendRest => .inl 16 | .readO => .inl 17 | .lookupO => .inl 18
    | .drainAll b i => .inr (b, i)
  invFun
    | .inl i => match i.val with
      | 0 => .decodeX | 1 => .revCopyX | 2 => .decodeW | 3 => .revW
      | 4 => .parseN | 5 => .cmpWLen | 6 => .restW | 7 => .parseG
      | 8 => .evalGates | 9 => .readA | 10 => .lookupA | 11 => .restWA
      | 12 => .readB | 13 => .lookupB | 14 => .restWB | 15 => .appendMove
      | 16 => .appendRest | 17 => .readO | _ => .lookupO
    | .inr (b, i) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | ⟨b, i⟩)
    · fin_cases a <;> rfl
    · rfl

private instance : Fintype CLab := Fintype.ofEquiv _ cLabEquiv.symm
private instance : Inhabited CLab := ⟨.decodeX⟩

section CSatEvalMachine

variable {g : List Bool → List Bool}
variable (Mg : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode g)

local instance : DecidableEq Mg.tm.K := Mg.tm.kDecidableEq
local instance : Fintype Mg.tm.K := Mg.tm.kFin
local instance : Fintype Mg.tm.Λ := Mg.tm.ΛFin
local instance : Fintype Mg.tm.σ := Mg.tm.σFin
local instance : Fintype (Mg.tm.Γ Mg.tm.k₀) := Mg.tm.Γk₀Fin

private abbrev CK := CPK ⊕ Mg.tm.K
private abbrev CΓ : CK Mg → Type
  | .inl _ => Bool
  | .inr k => Mg.tm.Γ k
private abbrev CΛ := CLab ⊕ Mg.tm.Λ
private abbrev Cσ := Option Bool ⊕ Mg.tm.σ

private def cOpt : Cσ Mg → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMgStmt :
    TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ → TM2.Stmt (CΓ Mg) (CΛ Mg) (Cσ Mg)
  | .push k f q =>
      .push (.inr k)
        (fun v => match v with | .inr s => f s | _ => f Mg.tm.initialState)
        (liftMgStmt q)
  | .peek k f q =>
      .peek (.inr k)
        (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMgStmt q)
  | .pop k f q =>
      .pop (.inr k)
        (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMgStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v)
        (liftMgStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMgStmt q₁) (liftMgStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr Mg.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .decodeW)

open Turing.TM2.Stmt in
private noncomputable def csatProg : CΛ Mg → TM2.Stmt (CΓ Mg) (CΛ Mg) (Cσ Mg)
  | .inr l => liftMgStmt Mg (Mg.tm.m l)
  -- Phase 0: decode `x` and feed `bitEncode x` to `Mg.tm.k₀`
  | .inl .decodeX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (cOpt Mg v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeX)
      (load (fun _ => .inl none) (goto fun _ => .inl .revCopyX))
  | .inl .revCopyX =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (push (.inl .inp) (fun v => (cOpt Mg v).getD false) <|
       push (.inr Mg.tm.k₀) (fun _ => Mg.inputAlphabet.invFun false) <|
       push (.inr Mg.tm.k₀) (fun v => Mg.inputAlphabet.invFun ((cOpt Mg v).getD false)) <|
       push (.inr Mg.tm.k₀) (fun _ => Mg.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revCopyX))
      (load (fun _ => .inr Mg.tm.initialState) (goto fun _ => .inr Mg.tm.main))
  -- Phase 1: decode `bitEncode (g x)` from `Mg.tm.k₁` onto `wStk = g x`
  | .inl .decodeW =>
    pop (.inr Mg.tm.k₁) (fun _ o => .inl (o.map Mg.outputAlphabet.toFun)) <|
    branch (fun v => (cOpt Mg v).isSome)
      (pop (.inr Mg.tm.k₁) (fun _ o => .inl (o.map Mg.outputAlphabet.toFun)) <|
       push (.inl .tmp1) (fun v => (cOpt Mg v).getD false) <|
       pop (.inr Mg.tm.k₁) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeW)
      (load (fun _ => .inl none) (goto fun _ => .inl .revW))
  | .inl .revW =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (push (.inl .wStk) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revW))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseN))
  -- Phase 2: parse `n ≥ 1` and verify `wStk.length = n`
  | .inl .parseN =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (branch (fun v => (cOpt Mg v).getD false)
        (push (.inl .nStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseN))
        (peek (.inl .nStk) (fun _ o => .inl o) <|
         branch (fun v => (cOpt Mg v).isSome)
           (load (fun _ => .inl none) (goto fun _ => .inl .cmpWLen))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  | .inl .cmpWLen =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (pop (.inl .wStk) (fun _ o => .inl o) <|
       branch (fun v => (cOpt Mg v).isSome)
         (push (.inl .tmp1) (fun v => (cOpt Mg v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl .cmpWLen))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩))))
      (peek (.inl .wStk) (fun _ o => .inl o) <|
       branch (fun v => (cOpt Mg v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
         (load (fun _ => .inl none) (goto fun _ => .inl .restW)))
  | .inl .restW =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (push (.inl .wStk) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restW))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseG))
  -- Phase 3: parse gate count `g`
  | .inl .parseG =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (branch (fun v => (cOpt Mg v).getD false)
        (push (.inl .gStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseG))
        (load (fun _ => .inl none) (goto fun _ => .inl .evalGates)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  -- Phase 4: stream and evaluate all `g` NAND gates on `wStk`
  | .inl .evalGates =>
    pop (.inl .gStk) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .readA))
      (load (fun _ => .inl none) (goto fun _ => .inl .readO))
  | .inl .readA =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (branch (fun v => (cOpt Mg v).getD false)
        (push (.inl .idxStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .readA))
        (load (fun _ => .inl none) (goto fun _ => .inl .lookupA)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  | .inl .lookupA =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (pop (.inl .wStk) (fun _ o => .inl o) <|
       branch (fun v => (cOpt Mg v).isSome)
         (push (.inl .tmp1) (fun v => (cOpt Mg v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl .lookupA))
         (load (fun _ => .inl none) (goto fun _ => .inl .lookupA)))
      (peek (.inl .wStk) (fun _ o => .inl o) <|
       push (.inl .bitStk) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restWA))
  | .inl .restWA =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (push (.inl .wStk) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restWA))
      (load (fun _ => .inl none) (goto fun _ => .inl .readB))
  | .inl .readB =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (branch (fun v => (cOpt Mg v).getD false)
        (push (.inl .idxStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .readB))
        (load (fun _ => .inl none) (goto fun _ => .inl .lookupB)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  | .inl .lookupB =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (pop (.inl .wStk) (fun _ o => .inl o) <|
       branch (fun v => (cOpt Mg v).isSome)
         (push (.inl .tmp1) (fun v => (cOpt Mg v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl .lookupB))
         (load (fun _ => .inl none) (goto fun _ => .inl .lookupB)))
      (peek (.inl .wStk) (fun _ o => .inl o) <|
       push (.inl .bitStk) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restWB))
  | .inl .restWB =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (push (.inl .wStk) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restWB))
      (load (fun _ => .inl none) (goto fun _ => .inl .appendMove))
  | .inl .appendMove =>
    pop (.inl .wStk) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (push (.inl .tmp1) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .appendMove))
      (pop (.inl .bitStk) (fun _ o => .inl o) <|
       branch (fun v => (cOpt Mg v).getD false)
         (pop (.inl .bitStk) (fun _ o => .inl o) <|
          branch (fun v => (cOpt Mg v).getD false)
            (push (.inl .wStk) (fun _ => false) <|
             load (fun _ => .inl none) (goto fun _ => .inl .appendRest))
            (push (.inl .wStk) (fun _ => true) <|
             load (fun _ => .inl none) (goto fun _ => .inl .appendRest)))
         (pop (.inl .bitStk) (fun _ _ => .inl none) <|
          push (.inl .wStk) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl .appendRest)))
  | .inl .appendRest =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (push (.inl .wStk) (fun v => (cOpt Mg v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .appendRest))
      (load (fun _ => .inl none) (goto fun _ => .inl .evalGates))
  -- Phase 5: parse output wire index `o` and read `wStk[o]?.getD false`
  | .inl .readO =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (branch (fun v => (cOpt Mg v).getD false)
        (push (.inl .idxStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .readO))
        (load (fun _ => .inl none) (goto fun _ => .inl .lookupO)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩)))
  | .inl .lookupO =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (pop (.inl .wStk) (fun _ _ => .inl none) <|
       goto fun _ => .inl .lookupO)
      (peek (.inl .wStk) (fun _ o => .inl o) <|
       branch (fun v => (cOpt Mg v).getD false)
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true ⟨0, by decide⟩)))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false ⟨0, by decide⟩))))
  -- Phase 6: drain all 7 working stacks and halt with `res`
  | .inl (.drainAll res idx) =>
    pop (.inl (cpkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (cOpt Mg v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 6 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => .inl none) halt)

private noncomputable abbrev csatTM : FinTM2 where
  K := CK Mg
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := CΓ Mg
  Λ := CΛ Mg
  main := .inl .decodeX
  σ := Cσ Mg
  initialState := .inl none
  m := csatProg Mg

private abbrev CCfg := TM2.Cfg (CΓ Mg) (CΛ Mg) (Cσ Mg)

private def mkCStk (st : CPreStks) (sg : ∀ k : Mg.tm.K, List (Mg.tm.Γ k)) :
    ∀ k : CK Mg, List (CΓ Mg k)
  | .inl k => st.get k
  | .inr k => sg k

private def empMg : ∀ k : Mg.tm.K, List (Mg.tm.Γ k) := fun _ => []

private def mgK0Stk (l : List (Mg.tm.Γ Mg.tm.k₀)) : ∀ k : Mg.tm.K, List (Mg.tm.Γ k) :=
  @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq (empMg Mg) Mg.tm.k₀ l

private def mgK1Stk (l : List (Mg.tm.Γ Mg.tm.k₁)) : ∀ k : Mg.tm.K, List (Mg.tm.Γ k) :=
  @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq (empMg Mg) Mg.tm.k₁ l

private def mkCCfg (l : Option (CΛ Mg)) (v : Cσ Mg) (st : CPreStks)
    (sg : ∀ k : Mg.tm.K, List (Mg.tm.Γ k)) : CCfg Mg :=
  ⟨l, v, mkCStk Mg st sg⟩

@[simp] private lemma mkCStk_inl (st : CPreStks) (sg) (k : CPK) :
    mkCStk Mg st sg (.inl k) = st.get k := rfl

@[simp] private lemma mkCStk_inr (st : CPreStks) (sg) (k : Mg.tm.K) :
    mkCStk Mg st sg (.inr k) = sg k := rfl

@[simp] private lemma update_mkCStk_inl (st : CPreStks) (sg) (k : CPK) (val : List Bool) :
    Function.update (mkCStk Mg st sg) (.inl k) val = mkCStk Mg (st.set k val) sg := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkCStk_inr (st : CPreStks) (sg) (k : Mg.tm.K) (val : List (Mg.tm.Γ k)) :
    Function.update (mkCStk Mg st sg) (.inr k) val =
    mkCStk Mg st (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq sg k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

@[simp] private lemma mgK0Stk_nil : mgK0Stk Mg [] = empMg Mg := by
  funext k; dsimp only [mgK0Stk, Function.update, empMg]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mgK1Stk_nil : mgK1Stk Mg [] = empMg Mg := by
  funext k; dsimp only [mgK1Stk, Function.update, empMg]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mgK0Stk_self (l : List (Mg.tm.Γ Mg.tm.k₀)) : mgK0Stk Mg l Mg.tm.k₀ = l := by
  dsimp only [mgK0Stk]; exact Function.update_self _ _ _

@[simp] private lemma mgK1Stk_self (l : List (Mg.tm.Γ Mg.tm.k₁)) : mgK1Stk Mg l Mg.tm.k₁ = l := by
  dsimp only [mgK1Stk]; exact Function.update_self _ _ _

@[simp] private lemma update_mgK0Stk (l₁ l₂ : List (Mg.tm.Γ Mg.tm.k₀)) :
    @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
      (mgK0Stk Mg l₁) Mg.tm.k₀ l₂ = mgK0Stk Mg l₂ := by
  funext k; dsimp only [mgK0Stk, Function.update]; split_ifs <;> rfl

@[simp] private lemma update_mgK1Stk (l₁ l₂ : List (Mg.tm.Γ Mg.tm.k₁)) :
    @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
      (mgK1Stk Mg l₁) Mg.tm.k₁ l₂ = mgK1Stk Mg l₂ := by
  funext k; dsimp only [mgK1Stk, Function.update]; split_ifs <;> rfl

@[simp] private lemma update_empMg_nil (k : Mg.tm.K) :
    @Function.update Mg.tm.K (fun j => List (Mg.tm.Γ j)) Mg.tm.kDecidableEq
      (empMg Mg) k [] = empMg Mg := by
  funext j; dsimp only [Function.update, empMg]; split_ifs with h
  · subst h; rfl
  · rfl

private noncomputable def cStepIter (t : ℕ) (cfg : CCfg Mg) : Option (CCfg Mg) :=
  (fun o => Option.bind o (TM2.step (csatProg Mg)))^[t] (some cfg)

private lemma cStepIter_succ (t : ℕ) (cfg cfg' : CCfg Mg)
    (h : TM2.step (csatProg Mg) cfg = some cfg') :
    cStepIter Mg (t + 1) cfg = cStepIter Mg t cfg' := by
  unfold cStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma cStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : CCfg Mg} {res : Option (CCfg Mg)}
    (h1 : cStepIter Mg t1 cfg = some cfg1) (h2 : cStepIter Mg t2 cfg1 = res) :
    cStepIter Mg (t1 + t2) cfg = res := by
  unfold cStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private def liftMgCfg (st : CPreStks) (cfg : Mg.tm.Cfg) : CCfg Mg :=
  match cfg.l with
  | some l => mkCCfg Mg (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkCCfg Mg (some (.inl .decodeW)) (.inl none) st cfg.stk

private lemma stepAux_liftMgStmt (st : CPreStks)
    (s : TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ)
    (v : Mg.tm.σ) (S : ∀ k : Mg.tm.K, List (Mg.tm.Γ k)) :
    TM2.stepAux (liftMgStmt Mg s) (.inr v) (mkCStk Mg st S) =
    liftMgCfg Mg st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMgStmt, TM2.stepAux, mkCStk_inr, update_mkCStk_inr]
    have hfun : @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq S k (f v :: S k) =
        @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) (Classical.decEq Mg.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMgStmt, TM2.stepAux, mkCStk_inr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMgStmt, TM2.stepAux, mkCStk_inr, update_mkCStk_inr]
    have hfun : @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq S k (S k).tail =
        @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) (Classical.decEq Mg.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMgStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMgStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMgStmt, TM2.stepAux, liftMgCfg, mkCCfg]
  | halt => simp [liftMgStmt, TM2.stepAux, liftMgCfg, mkCCfg]

private lemma run_Mg_iter (st : CPreStks) :
    ∀ (t : ℕ) (cfg cfg' : Mg.tm.Cfg),
      (fun o => Option.bind o Mg.tm.step)^[t] (some cfg) = some cfg' →
      cStepIter Mg t (liftMgCfg Mg st cfg) = some (liftMgCfg Mg st cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o Mg.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : Mg.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : Mg.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (csatProg Mg) (liftMgCfg Mg st ⟨some l, v, S⟩) =
            some (liftMgCfg Mg st cfg1) := by
          simp only [liftMgCfg, TM2.step, csatProg, mkCCfg]
          rw [stepAux_liftMgStmt]
          have hst' : some (TM2.stepAux (Mg.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [cStepIter_succ Mg t _ _ hstep]
        exact ih cfg1 cfg' h


private lemma foldl_nandStep_len (gs : List (ℕ × ℕ)) :
    ∀ w : List Bool, (gs.foldl nandStep w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons p ps ih =>
    intro w
    simp only [List.foldl_cons, ih, nandStep, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma run_drainOne (res : Bool) (idx : Fin 7) (st : CPreStks) :
    ∀ l : List Bool,
      cStepIter Mg l.length
        (mkCCfg Mg (some (.inl (.drainAll res idx))) (.inl none)
          (st.set (cpkOfFin idx) l) (empMg Mg)) =
      some (mkCCfg Mg (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (cpkOfFin idx) []) (empMg Mg)) := by
  intro l; induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl (.drainAll res idx))) (.inl none)
          (st.set (cpkOfFin idx) (b :: t)) (empMg Mg)) =
      some (mkCCfg Mg (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (cpkOfFin idx) t) (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt]
    rw [cStepIter_succ Mg t.length _ _ hst]
    exact ih

private lemma step_drainNext (res : Bool) (idx : Fin 7) (h : idx.val < 6) (st : CPreStks) :
    TM2.step (csatProg Mg)
      (mkCCfg Mg (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (cpkOfFin idx) []) (empMg Mg)) =
    some (mkCCfg Mg (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (.inl none)
      (st.set (cpkOfFin idx) []) (empMg Mg)) := by
  simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, h]

private lemma step_drainLast (res : Bool) (st : CPreStks) :
    TM2.step (csatProg Mg)
      (mkCCfg Mg (some (.inl (.drainAll res ⟨6, by decide⟩))) (.inl none)
        (st.set .tmp1 []) (empMg Mg)) =
    some (mkCCfg Mg none (.inl none)
      ((st.set .tmp1 []).set .out (res :: st.out)) (empMg Mg)) := by
  simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, cpkOfFin, CPreStks.get, CPreStks.set]

private lemma haltList_csat (res : Bool) :
    mkCCfg Mg none (.inl none) { out := [res] } (empMg Mg) =
    haltList (csatTM Mg) (List.map (Equiv.refl Bool).invFun (bitEncode res)) := by
  dsimp only [haltList, mkCCfg, csatTM]
  congr 1; funext j; rcases j with j | j
  · cases j <;> rfl
  · simp [mkCStk, empMg]

private lemma run_drainAll (res : Bool) (st : CPreStks) (hout : st.out = []) :
    cStepIter Mg (st.totalLen + 7)
      (mkCCfg Mg (some (.inl (.drainAll res ⟨0, by decide⟩))) (.inl none) st (empMg Mg)) =
    some (haltList (csatTM Mg) (List.map (Equiv.refl Bool).invFun (bitEncode res))) := by
  rcases st with ⟨inp, wStk, nStk, gStk, idxStk, bitStk, tmp1, out⟩
  simp only at hout; subst hout
  dsimp only [CPreStks.totalLen]
  have s0a := run_drainOne Mg res ⟨0, by decide⟩
    { inp := [], wStk := wStk, nStk := nStk, gStk := gStk,
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] } inp
  have s0b := cStepIter_succ Mg 0 _ _ (step_drainNext Mg res ⟨0, by decide⟩ (by decide)
    { inp := [], wStk := wStk, nStk := nStk, gStk := gStk,
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] })
  have s1a := run_drainOne Mg res ⟨1, by decide⟩
    { inp := [], wStk := [], nStk := nStk, gStk := gStk,
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] } wStk
  have s1b := cStepIter_succ Mg 0 _ _ (step_drainNext Mg res ⟨1, by decide⟩ (by decide)
    { inp := [], wStk := [], nStk := nStk, gStk := gStk,
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] })
  have s2a := run_drainOne Mg res ⟨2, by decide⟩
    { inp := [], wStk := [], nStk := [], gStk := gStk,
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] } nStk
  have s2b := cStepIter_succ Mg 0 _ _ (step_drainNext Mg res ⟨2, by decide⟩ (by decide)
    { inp := [], wStk := [], nStk := [], gStk := gStk,
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] })
  have s3a := run_drainOne Mg res ⟨3, by decide⟩
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] } gStk
  have s3b := cStepIter_succ Mg 0 _ _ (step_drainNext Mg res ⟨3, by decide⟩ (by decide)
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := idxStk, bitStk := bitStk, tmp1 := tmp1, out := [] })
  have s4a := run_drainOne Mg res ⟨4, by decide⟩
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := [], bitStk := bitStk, tmp1 := tmp1, out := [] } idxStk
  have s4b := cStepIter_succ Mg 0 _ _ (step_drainNext Mg res ⟨4, by decide⟩ (by decide)
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := [], bitStk := bitStk, tmp1 := tmp1, out := [] })
  have s5a := run_drainOne Mg res ⟨5, by decide⟩
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := [], bitStk := [], tmp1 := tmp1, out := [] } bitStk
  have s5b := cStepIter_succ Mg 0 _ _ (step_drainNext Mg res ⟨5, by decide⟩ (by decide)
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := [], bitStk := [], tmp1 := tmp1, out := [] })
  have s6a := run_drainOne Mg res ⟨6, by decide⟩
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := [], bitStk := [], tmp1 := [], out := [] } tmp1
  have s6b := cStepIter_succ Mg 0 _ _ (step_drainLast Mg res
    { inp := [], wStk := [], nStk := [], gStk := [],
      idxStk := [], bitStk := [], tmp1 := [], out := [] })
  dsimp only [cpkOfFin, CPreStks.set] at s0a s0b s1a s1b s2a s2b s3a s3b s4a s4b s5a s5b s6a s6b
  have c := cStepIter_trans Mg (cStepIter_trans Mg s0a s0b)
    (cStepIter_trans Mg (cStepIter_trans Mg s1a s1b)
      (cStepIter_trans Mg (cStepIter_trans Mg s2a s2b)
        (cStepIter_trans Mg (cStepIter_trans Mg s3a s3b)
          (cStepIter_trans Mg (cStepIter_trans Mg s4a s4b)
            (cStepIter_trans Mg (cStepIter_trans Mg s5a s5b)
              (cStepIter_trans Mg s6a s6b))))))
  have hsum :
      inp.length + 1 + (wStk.length + 1 + (nStk.length + 1 +
        (gStk.length + 1 + (idxStk.length + 1 + (bitStk.length + 1 + (tmp1.length + 1)))))) =
      inp.length + wStk.length + nStk.length + gStk.length + idxStk.length + bitStk.length +
        tmp1.length + 7 := by omega
  rw [hsum] at c
  exact c.trans (congrArg some (haltList_csat Mg res))

private lemma run_decodeX :
    ∀ (x acc : List Bool),
      cStepIter Mg (x.length + 1)
        (mkCCfg Mg (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode x, tmp1 := acc } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .revCopyX)) (.inl none)
        { tmp1 := x.reverse ++ acc } (empMg Mg)) := by
  intro x; induction x with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      bitEncode_list_nil]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode (b :: t), tmp1 := acc } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .decodeX)) (.inl none)
        { inp := bitEncode t, tmp1 := b :: acc } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
        bitEncode_list_cons]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revCopyX :
    ∀ (xs acc : List Bool),
      cStepIter Mg (xs.length + 1)
        (mkCCfg Mg (some (.inl .revCopyX)) (.inl none)
          { inp := acc, tmp1 := xs }
          (mgK0Stk Mg (List.map Mg.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkCCfg Mg (some (.inr Mg.tm.main)) (.inr Mg.tm.initialState)
        { inp := xs.reverse ++ acc }
        (mgK0Stk Mg (List.map Mg.inputAlphabet.invFun (bitEncode (xs.reverse ++ acc))))) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .revCopyX)) (.inl none)
          { inp := acc, tmp1 := b :: t }
          (mgK0Stk Mg (List.map Mg.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkCCfg Mg (some (.inl .revCopyX)) (.inl none)
        { inp := b :: acc, tmp1 := t }
        (mgK0Stk Mg (List.map Mg.inputAlphabet.invFun (bitEncode (b :: acc))))) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
        bitEncode_list_cons]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_decodeW (inp : List Bool) :
    ∀ (w acc : List Bool),
      cStepIter Mg (w.length + 1)
        (mkCCfg Mg (some (.inl .decodeW)) (.inl none)
          { inp := inp, tmp1 := acc }
          (mgK1Stk Mg (List.map Mg.outputAlphabet.invFun (bitEncode w)))) =
      some (mkCCfg Mg (some (.inl .revW)) (.inl none)
        { inp := inp, tmp1 := w.reverse ++ acc } (empMg Mg)) := by
  intro w; induction w with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      bitEncode_list_nil]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set, empMg]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .decodeW)) (.inl none)
          { inp := inp, tmp1 := acc }
          (mgK1Stk Mg (List.map Mg.outputAlphabet.invFun (bitEncode (b :: t))))) =
      some (mkCCfg Mg (some (.inl .decodeW)) (.inl none)
        { inp := inp, tmp1 := b :: acc }
        (mgK1Stk Mg (List.map Mg.outputAlphabet.invFun (bitEncode t)))) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
        bitEncode_list_cons]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revW (inp : List Bool) :
    ∀ (ws acc : List Bool),
      cStepIter Mg (ws.length + 1)
        (mkCCfg Mg (some (.inl .revW)) (.inl none)
          { inp := inp, wStk := acc, tmp1 := ws } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .parseN)) (.inl none)
        { inp := inp, wStk := ws.reverse ++ acc } (empMg Mg)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .revW)) (.inl none)
          { inp := inp, wStk := acc, tmp1 := b :: t } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .revW)) (.inl none)
        { inp := inp, wStk := b :: acc, tmp1 := t } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseN (w : List Bool) :
    ∀ (bs : List Bool) (a : ℕ),
      match cUnary bs with
      | none =>
        ∃ t st', t ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ bs.length + w.length + a ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .parseN)) (.inl none)
              { inp := bs, wStk := w, nStk := List.replicate a true } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg))
      | some (n, rest) =>
        if n + a = 0 then
          ∃ t st', t ≤ 1 ∧ st'.out = [] ∧
            st'.totalLen ≤ rest.length + w.length ∧
            cStepIter Mg t
              (mkCCfg Mg (some (.inl .parseN)) (.inl none)
                { inp := bs, wStk := w, nStk := List.replicate a true } (empMg Mg)) =
            some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg))
        else
          cStepIter Mg (n + 1)
            (mkCCfg Mg (some (.inl .parseN)) (.inl none)
              { inp := bs, wStk := w, nStk := List.replicate a true } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl .cmpWLen)) (.inl none)
            { inp := rest, wStk := w, nStk := List.replicate (n + a) true } (empMg Mg)) := by
  intro bs; induction bs with
  | nil =>
    intro a
    rw [cUnary_nil]; dsimp only
    refine ⟨1, { wStk := w, nStk := List.replicate a true }, le_rfl, rfl, ?_, ?_⟩
    · simp [CPreStks.totalLen]
    · refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro a
    cases b with
    | false =>
      rw [cUnary_false]; dsimp only
      by_cases ha : 0 + a = 0
      · rw [if_pos ha]
        have ha0 : a = 0 := by omega
        subst ha0
        refine ⟨1, { inp := t, wStk := w }, le_rfl, rfl, ?_, ?_⟩
        · simp [CPreStks.totalLen]
        · refine cStepIter_succ Mg 0 _ _ ?_
          simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
      · rw [if_neg ha]
        have ha_pos : ∃ k, a = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rcases ha_pos with ⟨k, rfl⟩
        simp only [zero_add]
        refine cStepIter_succ Mg 0 _ _ ?_
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
    | true =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .parseN)) (.inl none)
            { inp := true :: t, wStk := w, nStk := List.replicate a true } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .parseN)) (.inl none)
          { inp := t, wStk := w, nStk := List.replicate (a + 1) true } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      rw [cUnary_true]
      cases hu : cUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout, hlen, hrun⟩
        refine ⟨t1 + 1, st', by simp; omega, hout, by simp; omega, ?_⟩
        rw [cStepIter_succ Mg t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨n, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        have hne1 : n + (a + 1) ≠ 0 := by omega
        have hne2 : n + 1 + a ≠ 0 := by omega
        rw [if_neg hne1] at hrec
        rw [if_neg hne2]
        rw [cStepIter_succ Mg (n + 1) _ _ hst]
        rw [show n + 1 + a = n + (a + 1) by omega]
        exact hrec

private lemma run_cmpWLen (inp : List Bool) :
    ∀ (n : ℕ) (w acc : List Bool),
      if w.length = n then
        cStepIter Mg (n + 1)
          (mkCCfg Mg (some (.inl .cmpWLen)) (.inl none)
            { inp := inp, wStk := w, nStk := List.replicate n true, tmp1 := acc } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .restW)) (.inl none)
          { inp := inp, tmp1 := w.reverse ++ acc } (empMg Mg))
      else
        ∃ t st', t ≤ n + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ inp.length + w.length + n + acc.length ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .cmpWLen)) (.inl none)
              { inp := inp, wStk := w, nStk := List.replicate n true, tmp1 := acc } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg)) := by
  intro n; induction n with
  | zero =>
    intro w acc
    cases w with
    | nil =>
      simp only [List.length_nil, ite_true, zero_add, List.replicate_zero, List.reverse_nil,
        List.nil_append]
      refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    | cons b t =>
      rw [if_neg (by simp)]
      refine ⟨1, { inp := inp, wStk := b :: t, tmp1 := acc }, le_rfl, rfl, ?_, ?_⟩
      · simp [CPreStks.totalLen]
      · refine cStepIter_succ Mg 0 _ _ ?_
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | succ k ih =>
    intro w acc
    cases w with
    | nil =>
      rw [if_neg (by simp)]
      refine ⟨1, { inp := inp, nStk := List.replicate k true, tmp1 := acc }, by omega, rfl, ?_, ?_⟩
      · simp [CPreStks.totalLen]
      · refine cStepIter_succ Mg 0 _ _ ?_
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
    | cons b t =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .cmpWLen)) (.inl none)
            { inp := inp, wStk := b :: t, nStk := List.replicate (k + 1) true, tmp1 := acc }
            (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .cmpWLen)) (.inl none)
          { inp := inp, wStk := t, nStk := List.replicate k true, tmp1 := b :: acc } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      have hrec := ih t (b :: acc)
      by_cases hlen : t.length = k
      · rw [if_pos hlen] at hrec
        rw [if_pos (by simp [hlen])]
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, cStepIter_succ Mg (k + 1) _ _ hst, hrec]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [if_neg hlen] at hrec
        rw [if_neg (by simp [hlen])]
        rcases hrec with ⟨t1, st', ht1, hout, htot, hrun⟩
        refine ⟨t1 + 1, st', by omega, hout, ?_, ?_⟩
        · simp only [List.length_cons] at htot ⊢; omega
        · rw [cStepIter_succ Mg t1 _ _ hst]; exact hrun

private lemma run_restW (inp : List Bool) :
    ∀ (ws acc : List Bool),
      cStepIter Mg (ws.length + 1)
        (mkCCfg Mg (some (.inl .restW)) (.inl none)
          { inp := inp, wStk := acc, tmp1 := ws } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .parseG)) (.inl none)
        { inp := inp, wStk := ws.reverse ++ acc } (empMg Mg)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .restW)) (.inl none)
          { inp := inp, wStk := acc, tmp1 := b :: t } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .restW)) (.inl none)
        { inp := inp, wStk := b :: acc, tmp1 := t } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseG (w : List Bool) :
    ∀ (bs : List Bool) (a : ℕ),
      match cUnary bs with
      | none =>
        ∃ t st', t ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ bs.length + w.length + a ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .parseG)) (.inl none)
              { inp := bs, wStk := w, gStk := List.replicate a true } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg))
      | some (g, rest) =>
        cStepIter Mg (g + 1)
          (mkCCfg Mg (some (.inl .parseG)) (.inl none)
            { inp := bs, wStk := w, gStk := List.replicate a true } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .evalGates)) (.inl none)
          { inp := rest, wStk := w, gStk := List.replicate (g + a) true } (empMg Mg)) := by
  intro bs; induction bs with
  | nil =>
    intro a
    rw [cUnary_nil]; dsimp only
    refine ⟨1, { wStk := w, gStk := List.replicate a true }, le_rfl, rfl, ?_, ?_⟩
    · simp [CPreStks.totalLen]
    · refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro a
    cases b with
    | false =>
      rw [cUnary_false]; dsimp only
      simp only [zero_add]
      refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    | true =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .parseG)) (.inl none)
            { inp := true :: t, wStk := w, gStk := List.replicate a true } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .parseG)) (.inl none)
          { inp := t, wStk := w, gStk := List.replicate (a + 1) true } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      rw [cUnary_true]
      cases hu : cUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout, hlen, hrun⟩
        refine ⟨t1 + 1, st', by simp; omega, hout, by simp; omega, ?_⟩
        rw [cStepIter_succ Mg t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨g, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        rw [cStepIter_succ Mg (g + 1) _ _ hst, show g + 1 + a = g + (a + 1) by omega]
        exact hrec

private lemma run_readA (w : List Bool) (g : ℕ) :
    ∀ (bs : List Bool) (acc : ℕ),
      match cUnary bs with
      | none =>
        ∃ t st', t ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ bs.length + w.length + g + acc ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .readA)) (.inl none)
              { inp := bs, wStk := w, gStk := List.replicate g true,
                idxStk := List.replicate acc true } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg))
      | some (a, rest) =>
        cStepIter Mg (a + 1)
          (mkCCfg Mg (some (.inl .readA)) (.inl none)
            { inp := bs, wStk := w, gStk := List.replicate g true,
              idxStk := List.replicate acc true } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .lookupA)) (.inl none)
          { inp := rest, wStk := w, gStk := List.replicate g true,
            idxStk := List.replicate (a + acc) true } (empMg Mg)) := by
  intro bs; induction bs with
  | nil =>
    intro acc
    rw [cUnary_nil]; dsimp only
    refine ⟨1, { wStk := w, gStk := List.replicate g true, idxStk := List.replicate acc true },
      le_rfl, rfl, ?_, ?_⟩
    · simp [CPreStks.totalLen]
    · refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    cases b with
    | false =>
      rw [cUnary_false]; dsimp only
      simp only [zero_add]
      refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    | true =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .readA)) (.inl none)
            { inp := true :: t, wStk := w, gStk := List.replicate g true,
              idxStk := List.replicate acc true } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .readA)) (.inl none)
          { inp := t, wStk := w, gStk := List.replicate g true,
            idxStk := List.replicate (acc + 1) true } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      have hrec := ih (acc + 1)
      rw [cUnary_true]
      cases hu : cUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout, hlen, hrun⟩
        refine ⟨t1 + 1, st', by simp; omega, hout, by simp; omega, ?_⟩
        rw [cStepIter_succ Mg t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨a, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        rw [cStepIter_succ Mg (a + 1) _ _ hst, show a + 1 + acc = a + (acc + 1) by omega]
        exact hrec

private lemma run_lookupA (inp : List Bool) (g : ℕ) :
    ∀ (idx : ℕ) (w acc : List Bool),
      cStepIter Mg (idx + 1)
        (mkCCfg Mg (some (.inl .lookupA)) (.inl none)
          { inp := inp, wStk := w, gStk := List.replicate g true,
            idxStk := List.replicate idx true, tmp1 := acc } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .restWA)) (.inl none)
        { inp := inp, wStk := w.drop idx, gStk := List.replicate g true,
          bitStk := [w[idx]?.getD false], tmp1 := (w.take idx).reverse ++ acc } (empMg Mg)) := by
  intro idx; induction idx with
  | zero =>
    intro w acc
    simp only [zero_add, List.replicate_zero, List.drop_zero, List.take_zero, List.reverse_nil,
      List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    cases w <;> simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | succ k ih =>
    intro w acc
    cases w with
    | nil =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .lookupA)) (.inl none)
            { inp := inp, wStk := [], gStk := List.replicate g true,
              idxStk := List.replicate (k + 1) true, tmp1 := acc } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .lookupA)) (.inl none)
          { inp := inp, wStk := [], gStk := List.replicate g true,
            idxStk := List.replicate k true, tmp1 := acc } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, cStepIter_succ Mg (k + 1) _ _ hst, ih [] acc]
      simp
    | cons b t =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .lookupA)) (.inl none)
            { inp := inp, wStk := b :: t, gStk := List.replicate g true,
              idxStk := List.replicate (k + 1) true, tmp1 := acc } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .lookupA)) (.inl none)
          { inp := inp, wStk := t, gStk := List.replicate g true,
            idxStk := List.replicate k true, tmp1 := b :: acc } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, cStepIter_succ Mg (k + 1) _ _ hst, ih t (b :: acc)]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.getElem?_cons_succ]

private lemma run_restWA (inp : List Bool) (g : ℕ) (va : Bool) :
    ∀ (ws acc : List Bool),
      cStepIter Mg (ws.length + 1)
        (mkCCfg Mg (some (.inl .restWA)) (.inl none)
          { inp := inp, wStk := acc, gStk := List.replicate g true,
            bitStk := [va], tmp1 := ws } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .readB)) (.inl none)
        { inp := inp, wStk := ws.reverse ++ acc, gStk := List.replicate g true,
          bitStk := [va] } (empMg Mg)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .restWA)) (.inl none)
          { inp := inp, wStk := acc, gStk := List.replicate g true,
            bitStk := [va], tmp1 := b :: t } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .restWA)) (.inl none)
        { inp := inp, wStk := b :: acc, gStk := List.replicate g true,
          bitStk := [va], tmp1 := t } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_readB (w : List Bool) (g : ℕ) (va : Bool) :
    ∀ (bs : List Bool) (acc : ℕ),
      match cUnary bs with
      | none =>
        ∃ t st', t ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ bs.length + w.length + g + acc + 1 ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .readB)) (.inl none)
              { inp := bs, wStk := w, gStk := List.replicate g true,
                idxStk := List.replicate acc true, bitStk := [va] } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg))
      | some (b, rest) =>
        cStepIter Mg (b + 1)
          (mkCCfg Mg (some (.inl .readB)) (.inl none)
            { inp := bs, wStk := w, gStk := List.replicate g true,
              idxStk := List.replicate acc true, bitStk := [va] } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .lookupB)) (.inl none)
          { inp := rest, wStk := w, gStk := List.replicate g true,
            idxStk := List.replicate (b + acc) true, bitStk := [va] } (empMg Mg)) := by
  intro bs; induction bs with
  | nil =>
    intro acc
    rw [cUnary_nil]; dsimp only
    refine ⟨1,
      { wStk := w, gStk := List.replicate g true, idxStk := List.replicate acc true,
        bitStk := [va] },
      le_rfl, rfl, ?_, ?_⟩
    · simp [CPreStks.totalLen]
    · refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    cases b with
    | false =>
      rw [cUnary_false]; dsimp only
      simp only [zero_add]
      refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    | true =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .readB)) (.inl none)
            { inp := true :: t, wStk := w, gStk := List.replicate g true,
              idxStk := List.replicate acc true, bitStk := [va] } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .readB)) (.inl none)
          { inp := t, wStk := w, gStk := List.replicate g true,
            idxStk := List.replicate (acc + 1) true, bitStk := [va] } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      have hrec := ih (acc + 1)
      rw [cUnary_true]
      cases hu : cUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout, hlen, hrun⟩
        refine ⟨t1 + 1, st', by simp; omega, hout, by simp; omega, ?_⟩
        rw [cStepIter_succ Mg t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨b', rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        rw [cStepIter_succ Mg (b' + 1) _ _ hst, show b' + 1 + acc = b' + (acc + 1) by omega]
        exact hrec

private lemma run_lookupB (inp : List Bool) (g : ℕ) (va : Bool) :
    ∀ (idx : ℕ) (w acc : List Bool),
      cStepIter Mg (idx + 1)
        (mkCCfg Mg (some (.inl .lookupB)) (.inl none)
          { inp := inp, wStk := w, gStk := List.replicate g true,
            idxStk := List.replicate idx true, bitStk := [va], tmp1 := acc } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .restWB)) (.inl none)
        { inp := inp, wStk := w.drop idx, gStk := List.replicate g true,
          bitStk := [w[idx]?.getD false, va], tmp1 := (w.take idx).reverse ++ acc } (empMg Mg)) := by
  intro idx; induction idx with
  | zero =>
    intro w acc
    simp only [zero_add, List.replicate_zero, List.drop_zero, List.take_zero, List.reverse_nil,
      List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    cases w <;> simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | succ k ih =>
    intro w acc
    cases w with
    | nil =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .lookupB)) (.inl none)
            { inp := inp, wStk := [], gStk := List.replicate g true,
              idxStk := List.replicate (k + 1) true, bitStk := [va], tmp1 := acc } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .lookupB)) (.inl none)
          { inp := inp, wStk := [], gStk := List.replicate g true,
            idxStk := List.replicate k true, bitStk := [va], tmp1 := acc } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, cStepIter_succ Mg (k + 1) _ _ hst, ih [] acc]
      simp
    | cons b t =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .lookupB)) (.inl none)
            { inp := inp, wStk := b :: t, gStk := List.replicate g true,
              idxStk := List.replicate (k + 1) true, bitStk := [va], tmp1 := acc } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .lookupB)) (.inl none)
          { inp := inp, wStk := t, gStk := List.replicate g true,
            idxStk := List.replicate k true, bitStk := [va], tmp1 := b :: acc } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, cStepIter_succ Mg (k + 1) _ _ hst, ih t (b :: acc)]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.getElem?_cons_succ]

private lemma run_restWB (inp : List Bool) (g : ℕ) (vb va : Bool) :
    ∀ (ws acc : List Bool),
      cStepIter Mg (ws.length + 1)
        (mkCCfg Mg (some (.inl .restWB)) (.inl none)
          { inp := inp, wStk := acc, gStk := List.replicate g true,
            bitStk := [vb, va], tmp1 := ws } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .appendMove)) (.inl none)
        { inp := inp, wStk := ws.reverse ++ acc, gStk := List.replicate g true,
          bitStk := [vb, va] } (empMg Mg)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .restWB)) (.inl none)
          { inp := inp, wStk := acc, gStk := List.replicate g true,
            bitStk := [vb, va], tmp1 := b :: t } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .restWB)) (.inl none)
        { inp := inp, wStk := b :: acc, gStk := List.replicate g true,
          bitStk := [vb, va], tmp1 := t } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_appendMove (inp : List Bool) (g : ℕ) (vb va : Bool) :
    ∀ (ws acc : List Bool),
      cStepIter Mg (ws.length + 1)
        (mkCCfg Mg (some (.inl .appendMove)) (.inl none)
          { inp := inp, wStk := ws, gStk := List.replicate g true,
            bitStk := [vb, va], tmp1 := acc } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .appendRest)) (.inl none)
        { inp := inp, wStk := [!(va && vb)], gStk := List.replicate g true,
          tmp1 := ws.reverse ++ acc } (empMg Mg)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    cases vb <;> cases va <;>
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .appendMove)) (.inl none)
          { inp := inp, wStk := b :: t, gStk := List.replicate g true,
            bitStk := [vb, va], tmp1 := acc } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .appendMove)) (.inl none)
        { inp := inp, wStk := t, gStk := List.replicate g true,
          bitStk := [vb, va], tmp1 := b :: acc } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_appendRest (inp : List Bool) (g : ℕ) :
    ∀ (ws acc : List Bool),
      cStepIter Mg (ws.length + 1)
        (mkCCfg Mg (some (.inl .appendRest)) (.inl none)
          { inp := inp, wStk := acc, gStk := List.replicate g true, tmp1 := ws } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .evalGates)) (.inl none)
        { inp := inp, wStk := ws.reverse ++ acc, gStk := List.replicate g true } (empMg Mg)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .appendRest)) (.inl none)
          { inp := inp, wStk := acc, gStk := List.replicate g true, tmp1 := b :: t } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .appendRest)) (.inl none)
        { inp := inp, wStk := b :: acc, gStk := List.replicate g true, tmp1 := t } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    rw [cStepIter_succ Mg (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_evalGates :
    ∀ (g : ℕ) (bs w : List Bool),
      match cGates g bs with
      | none =>
        ∃ t st', t ≤ 2 * bs.length + g * (4 * (w.length + g) + 6) + 2 ∧
          st'.out = [] ∧ st'.totalLen ≤ bs.length + w.length + g + 1 ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .evalGates)) (.inl none)
              { inp := bs, wStk := w, gStk := List.replicate g true } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg))
      | some (gs, rest) =>
        ∃ t, t ≤ 2 * bs.length + g * (4 * (w.length + g) + 6) + 1 ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .evalGates)) (.inl none)
              { inp := bs, wStk := w, gStk := List.replicate g true } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl .readO)) (.inl none)
            { inp := rest, wStk := gs.foldl nandStep w } (empMg Mg)) := by
  intro g; induction g with
  | zero =>
    intro bs w
    change ∃ t, t ≤ 2 * bs.length + 0 * (4 * (w.length + 0) + 6) + 1 ∧ _
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.foldl_nil]
    refine cStepIter_succ Mg 0 _ _ ?_
    simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | succ g ih =>
    intro bs w
    have hstep0 : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .evalGates)) (.inl none)
          { inp := bs, wStk := w, gStk := List.replicate (g + 1) true } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .readA)) (.inl none)
        { inp := bs, wStk := w, gStk := List.replicate g true } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
        List.replicate_succ]
    have s0 : cStepIter Mg 1
        (mkCCfg Mg (some (.inl .evalGates)) (.inl none)
          { inp := bs, wStk := w, gStk := List.replicate (g + 1) true } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .readA)) (.inl none)
        { inp := bs, wStk := w, gStk := List.replicate g true } (empMg Mg)) :=
      cStepIter_succ Mg 0 _ _ hstep0
    have hmul : (g + 1) * (4 * (w.length + (g + 1)) + 6) =
        (4 * (w.length + (g + 1)) + 6) + g * (4 * (w.length + (g + 1)) + 6) := by ring
    rw [cGates_succ]
    have hrA := run_readA Mg w g bs 0
    simp only [add_zero, List.replicate_zero] at hrA
    cases huA : cUnary bs with
    | none =>
      rw [huA] at hrA; dsimp only at hrA ⊢
      rcases hrA with ⟨tA, st', htA, hout, htot, hrunA⟩
      refine ⟨1 + tA, st', ?_, hout, by omega, cStepIter_trans Mg s0 hrunA⟩
      omega
    | some pA =>
      rcases pA with ⟨a, bs1⟩
      rw [huA] at hrA; simp only [Option.bind_eq_bind, Option.bind_some] at ⊢; dsimp only at hrA ⊢
      have hlA := cUnary_len bs a bs1 huA
      have slA := run_lookupA Mg bs1 g a w []
      simp only [List.append_nil] at slA
      set va := w[a]?.getD false
      have srWA := run_restWA Mg bs1 g va (w.take a).reverse (w.drop a)
      simp only [List.length_reverse, List.reverse_reverse, List.take_append_drop] at srWA
      have cA := cStepIter_trans Mg s0 (cStepIter_trans Mg hrA (cStepIter_trans Mg slA srWA))
      have htakeA : (w.take a).length ≤ w.length := by simp
      have hrB := run_readB Mg w g va bs1 0
      simp only [add_zero, List.replicate_zero] at hrB
      cases huB : cUnary bs1 with
      | none =>
        rw [huB] at hrB; simp only [Option.bind_none] at ⊢; dsimp only at hrB ⊢
        rcases hrB with ⟨tB, st', htB, hout, htot, hrunB⟩
        refine ⟨_, st', ?_, hout, by omega, cStepIter_trans Mg cA hrunB⟩
        omega
      | some pB =>
        rcases pB with ⟨b, bs2⟩
        rw [huB] at hrB; simp only [Option.bind_some] at ⊢; dsimp only at hrB ⊢
        have hlB := cUnary_len bs1 b bs2 huB
        have slB := run_lookupB Mg bs2 g va b w []
        simp only [List.append_nil] at slB
        set vb := w[b]?.getD false
        have srWB := run_restWB Mg bs2 g vb va (w.take b).reverse (w.drop b)
        simp only [List.length_reverse, List.reverse_reverse, List.take_append_drop] at srWB
        have htakeB : (w.take b).length ≤ w.length := by simp
        have sMove := run_appendMove Mg bs2 g vb va w []
        simp only [List.append_nil] at sMove
        have sRest := run_appendRest Mg bs2 g w.reverse [!(va && vb)]
        simp only [List.length_reverse, List.reverse_reverse] at sRest
        have cOne := cStepIter_trans Mg cA
          (cStepIter_trans Mg hrB (cStepIter_trans Mg slB
            (cStepIter_trans Mg srWB (cStepIter_trans Mg sMove sRest))))
        set w' := nandStep w (a, b)
        have hw'_len : w'.length = w.length + 1 := by
          dsimp only [w', nandStep]; simp
        have hrec := ih bs2 w'
        cases hGs : cGates g bs2 with
        | none =>
          rw [hGs] at hrec; simp only [Option.bind_none] at ⊢; dsimp only at hrec ⊢
          rcases hrec with ⟨t2, st', ht2, hout, htot, hrun2⟩
          rw [show w'.length + g = w.length + (g + 1) by omega] at ht2
          refine ⟨_, st', ?_, hout, by omega, cStepIter_trans Mg cOne hrun2⟩
          omega
        | some pG =>
          rcases pG with ⟨gs1, rest⟩
          rw [hGs] at hrec; simp only [Option.bind_some] at ⊢; dsimp only at hrec ⊢
          rcases hrec with ⟨t2, ht2, hrun2⟩
          rw [show w'.length + g = w.length + (g + 1) by omega] at ht2
          refine ⟨_, ?_, cStepIter_trans Mg cOne hrun2⟩
          omega

private lemma run_readO (w : List Bool) :
    ∀ (bs : List Bool) (acc : ℕ),
      match cUnary bs with
      | none =>
        ∃ t st', t ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ bs.length + w.length + acc ∧
          cStepIter Mg t
            (mkCCfg Mg (some (.inl .readO)) (.inl none)
              { inp := bs, wStk := w, idxStk := List.replicate acc true } (empMg Mg)) =
          some (mkCCfg Mg (some (.inl (.drainAll false ⟨0, by decide⟩))) (.inl none) st' (empMg Mg))
      | some (o, rest) =>
        cStepIter Mg (o + 1)
          (mkCCfg Mg (some (.inl .readO)) (.inl none)
            { inp := bs, wStk := w, idxStk := List.replicate acc true } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .lookupO)) (.inl none)
          { inp := rest, wStk := w, idxStk := List.replicate (o + acc) true } (empMg Mg)) := by
  intro bs; induction bs with
  | nil =>
    intro acc
    rw [cUnary_nil]; dsimp only
    refine ⟨1, { wStk := w, idxStk := List.replicate acc true }, le_rfl, rfl, ?_, ?_⟩
    · simp [CPreStks.totalLen]
    · refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | cons b t ih =>
    intro acc
    cases b with
    | false =>
      rw [cUnary_false]; dsimp only
      simp only [zero_add]
      refine cStepIter_succ Mg 0 _ _ ?_
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    | true =>
      have hst : TM2.step (csatProg Mg)
          (mkCCfg Mg (some (.inl .readO)) (.inl none)
            { inp := true :: t, wStk := w, idxStk := List.replicate acc true } (empMg Mg)) =
        some (mkCCfg Mg (some (.inl .readO)) (.inl none)
          { inp := t, wStk := w, idxStk := List.replicate (acc + 1) true } (empMg Mg)) := by
        simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
          List.replicate_succ]
      have hrec := ih (acc + 1)
      rw [cUnary_true]
      cases hu : cUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout, hlen, hrun⟩
        refine ⟨t1 + 1, st', by simp; omega, hout, by simp; omega, ?_⟩
        rw [cStepIter_succ Mg t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨o, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        rw [cStepIter_succ Mg (o + 1) _ _ hst, show o + 1 + acc = o + (acc + 1) by omega]
        exact hrec

private lemma run_lookupO (inp : List Bool) :
    ∀ (idx : ℕ) (w : List Bool),
      cStepIter Mg (idx + 1)
        (mkCCfg Mg (some (.inl .lookupO)) (.inl none)
          { inp := inp, wStk := w, idxStk := List.replicate idx true } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl (.drainAll (w[idx]?.getD false) ⟨0, by decide⟩))) (.inl none)
        { inp := inp, wStk := w.drop idx } (empMg Mg)) := by
  intro idx; induction idx with
  | zero =>
    intro w
    simp only [zero_add, List.replicate_zero, List.drop_zero]
    refine cStepIter_succ Mg 0 _ _ ?_
    cases w with
    | nil => simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
    | cons b t =>
      cases b <;> simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set]
  | succ k ih =>
    intro w
    have hst : TM2.step (csatProg Mg)
        (mkCCfg Mg (some (.inl .lookupO)) (.inl none)
          { inp := inp, wStk := w, idxStk := List.replicate (k + 1) true } (empMg Mg)) =
      some (mkCCfg Mg (some (.inl .lookupO)) (.inl none)
        { inp := inp, wStk := w.tail, idxStk := List.replicate k true } (empMg Mg)) := by
      simp [TM2.step, csatProg, TM2.stepAux, mkCCfg, cOpt, CPreStks.get, CPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, cStepIter_succ Mg (k + 1) _ _ hst, ih w.tail]
    cases w <;> simp

private noncomputable def csatTimePoly : Polynomial ℕ :=
  Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 30 * Polynomial.X + Polynomial.C 40 +
  Polynomial.C (maxPush Mg.tm + 1) * Mg.time

private lemma csatTimePoly_eval (N : ℕ) :
    (csatTimePoly Mg).eval N =
    6 * N ^ 2 + 30 * N + 40 + (maxPush Mg.tm + 1) * Mg.time.eval N := by
  simp only [csatTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma csat_exists_steps (x : List Bool) :
    ∃ t ≤ (csatTimePoly Mg).eval (bitEncode x).length,
      cStepIter Mg t
        (initList (csatTM Mg) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (csatTM Mg)
        (List.map (Equiv.refl Bool).invFun (bitEncode (evalCSAT (x, g x))))) := by
  set N := (bitEncode x).length
  have hN : N = 3 * x.length := bitEncode_list_len x
  have hx_le : x.length ≤ N := by omega
  have hx2 : x.length ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hx_le 2
  have hPT : (csatTimePoly Mg).eval N =
      6 * N ^ 2 + 30 * N + 40 + (maxPush Mg.tm + 1) * Mg.time.eval N :=
    csatTimePoly_eval Mg N
  have hinit : initList (csatTM Mg) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      mkCCfg Mg (some (.inl .decodeX)) (.inl none) { inp := bitEncode x } (empMg Mg) := by
    dsimp only [initList, mkCCfg, csatTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkCStk, CPreStks.get]
    · simp [mkCStk, empMg]
  -- Phase 0: decode `x` and feed `bitEncode x` to `Mg.tm.k₀`
  have s0a := run_decodeX Mg x []
  simp only [List.append_nil] at s0a
  have s0b := run_revCopyX Mg x.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, bitEncode_list_nil,
    List.map_nil, mgK0Stk_nil] at s0b
  -- Run lifted `Mg.tm`
  let hmg := Mg.outputsFun x
  have hmg_steps : hmg.steps ≤ Mg.time.eval N := hmg.steps_le_m
  have hmg_init : mkCCfg Mg (some (.inr Mg.tm.main)) (.inr Mg.tm.initialState) { inp := x }
      (mgK0Stk Mg (List.map Mg.inputAlphabet.invFun (bitEncode x))) =
      liftMgCfg Mg { inp := x }
        (initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode x))) := by
    dsimp only [liftMgCfg, initList, mkCCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkCStk, mgK0Stk, Function.update, empMg]; split_ifs with h
      · subst h; rfl
      · rfl
  have hmg_halt : liftMgCfg Mg { inp := x }
      (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g x)))) =
      mkCCfg Mg (some (.inl .decodeW)) (.inl none) { inp := x }
        (mgK1Stk Mg (List.map Mg.outputAlphabet.invFun (bitEncode (g x)))) := by
    dsimp only [liftMgCfg, haltList, mkCCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkCStk, mgK1Stk, Function.update, empMg]; split_ifs with h
      · subst h; rfl
      · rfl
  have sMg := run_Mg_iter Mg { inp := x } hmg.steps _ _ hmg.evals_in_steps
  dsimp only [bitEncode] at hmg_init hmg_halt
  rw [← hmg_init, hmg_halt] at sMg
  -- Bound `(g x).length` via `iter_stk_len_le`
  have hstk_le := iter_stk_len_le Mg.tm Mg.tm.k₁ hmg.steps _ _ hmg.evals_in_steps
  have hinit_k1_all : ∀ k : Mg.tm.K,
      ((initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode x))).stk k).length ≤ N := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp [N]
    · simp
  have hinit_k1_le := hinit_k1_all Mg.tm.k₁
  have hhalt_k1 :
      ((haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g x)))).stk Mg.tm.k₁).length =
      3 * (g x).length := by
    simp [haltList, bitEncode_list_len]
  dsimp only [bitEncode] at hinit_k1_le hhalt_k1
  have hmul_steps : hmg.steps * maxPush Mg.tm ≤ Mg.time.eval N * maxPush Mg.tm :=
    Nat.mul_le_mul_right (maxPush Mg.tm) hmg_steps
  have hW3_le : 3 * (g x).length ≤ N + maxPush Mg.tm * Mg.time.eval N := by
    have : Mg.time.eval N * maxPush Mg.tm = maxPush Mg.tm * Mg.time.eval N := by ring
    omega
  have hPT_expand : (maxPush Mg.tm + 1) * Mg.time.eval N =
      maxPush Mg.tm * Mg.time.eval N + Mg.time.eval N := by ring
  -- Phase 1: decode `g x` onto `wStk`
  have s1a := run_decodeW Mg x (g x) []
  simp only [List.append_nil] at s1a
  have s1b := run_revW Mg x (g x).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s1b
  have cPre := cStepIter_trans Mg (cStepIter_trans Mg s0a s0b)
    (cStepIter_trans Mg sMg (cStepIter_trans Mg s1a s1b))
  let mkRes : Bool → Option (CCfg Mg) := fun b =>
    some (haltList (csatTM Mg) (List.map (Equiv.refl Bool).invFun (bitEncode b)))
  -- Phase 2: parse `n ≥ 1`
  have hpn := run_parseN Mg (g x) x 0
  simp only [add_zero, List.replicate_zero] at hpn
  cases huN : cUnary x with
  | none =>
    rw [huN] at hpn; dsimp only at hpn
    rcases hpn with ⟨tN, stF, htN, houtF, hlenF, hrunN⟩
    have sD := run_drainAll Mg false stF houtF
    have cF := cStepIter_trans Mg (cStepIter_trans Mg cPre hrunN) sD
    rw [← hinit] at cF
    have heval : evalCSAT (x, g x) = false := by simp [evalCSAT, huN]
    refine ⟨_, ?_, cF.trans (congrArg mkRes heval.symm)⟩
    rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
  | some pN =>
    rcases pN with ⟨n, bs1⟩
    rw [huN] at hpn; dsimp only at hpn
    have hlN := cUnary_len x n bs1 huN
    by_cases hn0 : n = 0
    · rw [if_pos hn0] at hpn
      rcases hpn with ⟨tN, stF, htN, houtF, hlenF, hrunN⟩
      have sD := run_drainAll Mg false stF houtF
      have cF := cStepIter_trans Mg (cStepIter_trans Mg cPre hrunN) sD
      rw [← hinit] at cF
      have heval : evalCSAT (x, g x) = false := by
        dsimp only [evalCSAT]; rw [huN]; simp only [Option.bind_eq_bind, Option.bind_some]
        cases cCirc1 bs1 with
        | none => rfl
        | some c => rcases c with ⟨⟨gs, o⟩, rest⟩; simp [hn0]
      refine ⟨_, ?_, cF.trans (congrArg mkRes heval.symm)⟩
      rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
    · rw [if_neg hn0] at hpn
      have c1 := cStepIter_trans Mg cPre hpn
      -- Phase 2b: check `(g x).length = n`
      have hcmp := run_cmpWLen Mg bs1 n (g x) []
      simp only [List.append_nil] at hcmp
      by_cases hlen : (g x).length = n
      · rw [if_pos hlen] at hcmp
        have srW := run_restW Mg bs1 (g x).reverse []
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at srW
        have c2 := cStepIter_trans Mg c1 (cStepIter_trans Mg hcmp srW)
        -- Phase 3: parse gate count `g`
        have hpg := run_parseG Mg (g x) bs1 0
        simp only [add_zero, List.replicate_zero] at hpg
        cases huG : cUnary bs1 with
        | none =>
          rw [huG] at hpg; dsimp only at hpg
          rcases hpg with ⟨tG, stF, htG, houtF, hlenF, hrunG⟩
          have sD := run_drainAll Mg false stF houtF
          have cF := cStepIter_trans Mg (cStepIter_trans Mg c2 hrunG) sD
          rw [← hinit] at cF
          have heval : evalCSAT (x, g x) = false := by
            simp [evalCSAT, cCirc1, huN, huG]
          refine ⟨_, ?_, cF.trans (congrArg mkRes heval.symm)⟩
          rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
        | some pG =>
          rcases pG with ⟨ng, bs2⟩
          rw [huG] at hpg; dsimp only at hpg
          have hlG := cUnary_len bs1 ng bs2 huG
          have c3 := cStepIter_trans Mg c2 hpg
          -- Phase 4: evaluate `ng` NAND gates
          have hEv := run_evalGates Mg ng bs2 (g x)
          have hng_quad : ng * (4 * ((g x).length + ng) + 6) ≤ 4 * N ^ 2 + 6 * N := by
            calc ng * (4 * ((g x).length + ng) + 6)
                ≤ N * (4 * N + 6) := Nat.mul_le_mul (by omega) (by omega)
              _ = 4 * N ^ 2 + 6 * N := by ring
          cases hGs : cGates ng bs2 with
          | none =>
            rw [hGs] at hEv; dsimp only at hEv
            rcases hEv with ⟨tE, stF, htE, houtF, hlenF, hrunE⟩
            have sD := run_drainAll Mg false stF houtF
            have cF := cStepIter_trans Mg (cStepIter_trans Mg c3 hrunE) sD
            rw [← hinit] at cF
            have heval : evalCSAT (x, g x) = false := by
              simp [evalCSAT, cCirc1, huN, huG, hGs]
            refine ⟨_, ?_, cF.trans (congrArg mkRes heval.symm)⟩
            rw [hPT]; linarith
          | some pGs =>
            rcases pGs with ⟨gs, bs3⟩
            rw [hGs] at hEv; dsimp only at hEv
            rcases hEv with ⟨tE, htE, hrunE⟩
            obtain ⟨hgs_len, hgs_bs⟩ := cGates_len ng bs2 gs bs3 hGs
            set wEnd := gs.foldl nandStep (g x)
            have hwEnd_len : wEnd.length = n + ng := by
              dsimp only [wEnd]; rw [foldl_nandStep_len, hlen, hgs_len]
            have c4 := cStepIter_trans Mg c3 hrunE
            -- Phase 5: parse output wire index `o`
            have hpo := run_readO Mg wEnd bs3 0
            simp only [add_zero, List.replicate_zero] at hpo
            cases huO : cUnary bs3 with
            | none =>
              rw [huO] at hpo; dsimp only at hpo
              rcases hpo with ⟨tO, stF, htO, houtF, hlenF, hrunO⟩
              have sD := run_drainAll Mg false stF houtF
              have cF := cStepIter_trans Mg (cStepIter_trans Mg c4 hrunO) sD
              rw [← hinit] at cF
              have heval : evalCSAT (x, g x) = false := by
                simp [evalCSAT, cCirc1, huN, huG, hGs, huO]
              refine ⟨_, ?_, cF.trans (congrArg mkRes heval.symm)⟩
              rw [hPT]; linarith
            | some pO =>
              rcases pO with ⟨o, bs4⟩
              rw [huO] at hpo; dsimp only at hpo
              have hlO := cUnary_len bs3 o bs4 huO
              have slO := run_lookupO Mg bs4 o wEnd
              set stEnd : CPreStks := { inp := bs4, wStk := wEnd.drop o }
              have hEnd_len : stEnd.totalLen ≤ bs4.length + wEnd.length := by
                dsimp only [stEnd, CPreStks.totalLen]
                simp only [List.length_nil, List.length_drop]; omega
              have sD := run_drainAll Mg (wEnd[o]?.getD false) stEnd rfl
              have cF := cStepIter_trans Mg c4
                (cStepIter_trans Mg hpo (cStepIter_trans Mg slO sD))
              rw [← hinit] at cF
              have heval : evalCSAT (x, g x) = wEnd[o]?.getD false := by
                simp [evalCSAT, cCirc1, huN, huG, hGs, huO, hn0, hlen, wEnd]
              refine ⟨_, ?_, cF.trans (congrArg mkRes heval.symm)⟩
              rw [hPT]; linarith
      · rw [if_neg hlen] at hcmp
        rcases hcmp with ⟨tC, stF, htC, houtF, hlenF, hrunC⟩
        have sD := run_drainAll Mg false stF houtF
        have cF := cStepIter_trans Mg (cStepIter_trans Mg c1 hrunC) sD
        rw [← hinit] at cF
        have heval : evalCSAT (x, g x) = false := by
          dsimp only [evalCSAT]; rw [huN]; simp only [Option.bind_eq_bind, Option.bind_some]
          cases cCirc1 bs1 with
          | none => rfl
          | some c => rcases c with ⟨⟨gs, o⟩, rest⟩; simp [hn0, hlen]
        refine ⟨_, ?_, cF.trans (congrArg mkRes heval.symm)⟩
        simp only [List.length_nil, add_zero] at hlenF
        rw [hPT]; linarith [Nat.zero_le (N ^ 2)]

private noncomputable def csatComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun x => evalCSAT (x, g x)) where
  tm := csatTM Mg
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := csatTimePoly Mg
  outputsFun x :=
    { steps := (csat_exists_steps Mg x).choose
      evals_in_steps := (csat_exists_steps Mg x).choose_spec.2
      steps_le_m := (csat_exists_steps Mg x).choose_spec.1 }

end CSatEvalMachine

end OMA.PneNPR18H4R2H2R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1.H2 := by
  intro g ⟨Mg⟩
  exact ⟨OMA.PneNPR18H4R2H2R1H2.csatComputable Mg⟩
