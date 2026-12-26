import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1.R1.H2
-- Credit: @Zac0dev

/-
# Projection and advice-erasure closure for polynomial-time TM2 machines

Proves the three elementary closure properties of `ComplexityTheory.IsPolyTime` required by
`ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1.R1.H2`:
1. Given a poly-time TM2 machine computing `x ↦ bit x :: f x`, popping the 3-bit encoding
   `true :: bit x :: false` of the leading element from the output stack computes `f` in poly time.
2. Given the same machine, copying the second output bit (`bit x`) to a fresh `Bool` output stack
   and draining the original output stack (whose length is bounded linearly in the runtime by the
   maximum number of pushes per statement) computes `bit` in poly time.
3. Given a poly-time TM2 machine computing `D : List Bool → Bool`, un-delimiting `p.1`, draining
   `p.2`, pouring `p.1` into the inner machine's input stack, and running the inner machine
   computes `p ↦ D p.1` in poly time.
-/

namespace OMA.Proof_P_ne_NP_R1_H2_R3_H1_R1_H1_R1_H2

open ComplexityTheory BitstringEncoding Computability Turing StateTransition

private lemma bitEncode_bool_eq (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_list_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := by
  change ((((b :: t).map bitEncode).map delimit).flatten) =
    true :: b :: false :: (((t.map bitEncode).map delimit).flatten)
  rfl

private lemma bitEncode_prod_eq {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private def evalsToInTime_one {σ : Type*} {f : σ → Option σ} {a b : σ}
    (hstep : f a = some b) : EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, hstep⟩, le_rfl⟩

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) :=
  EvalsToInTime.trans f 1 m a b c (evalsToInTime_one hstep) hrest

/- Part 1: Tail projection (`IsPolyTime (fun x => bit x :: f x) → IsPolyTime f`) -/

section TailTM

variable {f : List Bool → List Bool} {bit : List Bool → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := List Bool)).encode
  (BitstringEncoding.toEncoding (α := List Bool)).encode
  (fun x => bit x :: f x))

private def tailLiftStmt :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt M.tm.Γ (Option M.tm.Λ) M.tm.σ
  | TM2.Stmt.push k g q => TM2.Stmt.push k g (tailLiftStmt q)
  | TM2.Stmt.peek k g q => TM2.Stmt.peek k g (tailLiftStmt q)
  | TM2.Stmt.pop k g q => TM2.Stmt.pop k g (tailLiftStmt q)
  | TM2.Stmt.load g q => TM2.Stmt.load g (tailLiftStmt q)
  | TM2.Stmt.branch g q₁ q₂ => TM2.Stmt.branch g (tailLiftStmt q₁) (tailLiftStmt q₂)
  | TM2.Stmt.goto g => TM2.Stmt.goto (fun v => some (g v))
  | TM2.Stmt.halt => TM2.Stmt.goto (fun _ => none)

private def tailProg : Option M.tm.Λ → TM2.Stmt M.tm.Γ (Option M.tm.Λ) M.tm.σ
  | some l => tailLiftStmt M (M.tm.m l)
  | none =>
      TM2.Stmt.pop M.tm.k₁ (fun v _ => v) <|
      TM2.Stmt.pop M.tm.k₁ (fun v _ => v) <|
      TM2.Stmt.pop M.tm.k₁ (fun v _ => v) <|
      TM2.Stmt.halt

private def tailTM : FinTM2 :=
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  letI : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  { K := M.tm.K
    k₀ := M.tm.k₀
    k₁ := M.tm.k₁
    Γ := M.tm.Γ
    Λ := Option M.tm.Λ
    main := some M.tm.main
    σ := M.tm.σ
    initialState := M.tm.initialState
    m := tailProg M }

private def tailLiftCfg (c : M.tm.Cfg) : (tailTM M).Cfg where
  l := some c.l
  var := c.var
  stk := c.stk

private lemma stepAux_tailLiftStmt (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (tailLiftStmt M q) v S = tailLiftCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih =>
    dsimp only [tailLiftStmt, TM2.stepAux]
    exact ih v (Function.update S k (g v :: S k))
  | peek k g q ih =>
    dsimp only [tailLiftStmt, TM2.stepAux]
    exact ih (g v (S k).head?) S
  | pop k g q ih =>
    dsimp only [tailLiftStmt, TM2.stepAux]
    exact ih (g v (S k).head?) (Function.update S k (S k).tail)
  | load g q ih =>
    dsimp only [tailLiftStmt, TM2.stepAux]
    exact ih (g v) S
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [tailLiftStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => rfl
  | halt => rfl

private lemma step_tailLiftCfg {c c' : M.tm.Cfg} (h : M.tm.step c = some c') :
    (tailTM M).step (tailLiftCfg M c) = some (tailLiftCfg M c') := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [TM2.step] at h
    | some lbl =>
      change some (TM2.stepAux (M.tm.m lbl) v S) = some c' at h
      have hc' : c' = TM2.stepAux (M.tm.m lbl) v S := (Option.some.inj h).symm
      subst hc'
      change some (TM2.stepAux (tailLiftStmt M (M.tm.m lbl)) v S) =
        some (tailLiftCfg M (TM2.stepAux (M.tm.m lbl) v S))
      exact congrArg some (stepAux_tailLiftStmt M (M.tm.m lbl) v S)

private lemma iterate_step_tailLiftCfg :
    ∀ (n : ℕ) (c c' : M.tm.Cfg),
      (flip bind M.tm.step)^[n] (some c) = some c' →
      (flip bind (tailTM M).step)^[n] (some (tailLiftCfg M c)) = some (tailLiftCfg M c')
  | 0, c, c', h => by
    have hc : c = c' := Option.some.inj h
    subst hc
    rfl
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hmid : (flip bind M.tm.step)^[n] (some c) with
    | none =>
      rw [hmid] at h
      cases h
    | some cmid =>
      rw [hmid] at h
      have hstep : M.tm.step cmid = some c' := h
      rw [iterate_step_tailLiftCfg n c cmid hmid]
      exact step_tailLiftCfg M hstep

private lemma tail_pop3_step (a b c : M.tm.Γ M.tm.k₁) (rest : List (M.tm.Γ M.tm.k₁)) :
    (tailTM M).step (tailLiftCfg M (haltList M.tm (a :: b :: c :: rest))) =
      some (haltList (tailTM M) rest) := by
  change some (TM2.stepAux (tailProg M none) M.tm.initialState
    (haltList M.tm (a :: b :: c :: rest)).stk) = some (haltList (tailTM M) rest)
  have hstk : (haltList M.tm (a :: b :: c :: rest)).stk M.tm.k₁ = a :: b :: c :: rest := by
    simp [haltList]
  dsimp only [tailProg, TM2.stepAux]
  rw [hstk]
  simp only [List.tail_cons, Function.update_idem, Function.update_self]
  congr 1
  dsimp only [haltList, tailTM]
  congr 1
  funext k
  by_cases hk : k = M.tm.k₁
  · subst hk
    simp [Function.update]
    rfl
  · simp [Function.update, hk]

private noncomputable def tailComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := List Bool)).encode f where
  tm := tailTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := M.time + Polynomial.C 1
  outputsFun x := by
    let sIn := (bitEncode x).map M.inputAlphabet.invFun
    have hM := M.outputsFun x
    have hrun : EvalsToInTime (tailTM M).step
        (initList (tailTM M) sIn)
        (some (tailLiftCfg M (haltList M.tm
          ((bitEncode (bit x :: f x)).map M.outputAlphabet.invFun))))
        (M.time.eval (bitEncode x).length) :=
      { steps := hM.steps
        evals_in_steps := by
          have hev := hM.evals_in_steps
          have hinit : initList (tailTM M) sIn = tailLiftCfg M (initList M.tm sIn) := rfl
          rw [hinit]
          exact iterate_step_tailLiftCfg M hM.steps _ _ hev
        steps_le_m := hM.steps_le_m }
    have hout : (bitEncode (bit x :: f x)).map M.outputAlphabet.invFun =
        M.outputAlphabet.invFun true ::
        M.outputAlphabet.invFun (bit x) ::
        M.outputAlphabet.invFun false ::
        (bitEncode (f x)).map M.outputAlphabet.invFun := by
      rw [bitEncode_list_bool_cons]
      rfl
    have hpop : EvalsToInTime (tailTM M).step
        (tailLiftCfg M (haltList M.tm
          ((bitEncode (bit x :: f x)).map M.outputAlphabet.invFun)))
        (some (haltList (tailTM M) ((bitEncode (f x)).map M.outputAlphabet.invFun)))
        1 := by
      rw [hout]
      exact evalsToInTime_one (tail_pop3_step M _ _ _ _)
    have htot := EvalsToInTime.trans _ _ _ _ _ _ hrun hpop
    refine { steps := htot.steps, evals_in_steps := htot.evals_in_steps, steps_le_m := ?_ }
    have hle := htot.steps_le_m
    change htot.steps ≤ (M.time + Polynomial.C 1).eval (bitEncode x).length
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    omega

end TailTM

/- Part 2: Head bit projection (`IsPolyTime (fun x => bit x :: f x) → IsPolyTime bit`) -/

section BitTM

variable {f : List Bool → List Bool} {bit : List Bool → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := List Bool)).encode
  (BitstringEncoding.toEncoding (α := List Bool)).encode
  (fun x => bit x :: f x))

private def stmtPushBound : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → ℕ
  | TM2.Stmt.push _ _ q => 1 + stmtPushBound q
  | TM2.Stmt.peek _ _ q => stmtPushBound q
  | TM2.Stmt.pop _ _ q => stmtPushBound q
  | TM2.Stmt.load _ q => stmtPushBound q
  | TM2.Stmt.branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | TM2.Stmt.goto _ => 0
  | TM2.Stmt.halt => 0

private lemma stepAux_stk_len_le (k : M.tm.K) :
    ∀ (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (S : ∀ j, List (M.tm.Γ j)),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound M q
  | TM2.Stmt.push k' g q, v, S => by
    dsimp only [TM2.stepAux, stmtPushBound]
    have ih := stepAux_stk_len_le k q v (Function.update S k' (g v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at ih
      omega
    · simp only [Function.update_of_ne hk] at ih
      omega
  | TM2.Stmt.peek k' g q, v, S => by
    dsimp only [TM2.stepAux, stmtPushBound]
    exact stepAux_stk_len_le k q (g v (S k').head?) S
  | TM2.Stmt.pop k' g q, v, S => by
    dsimp only [TM2.stepAux, stmtPushBound]
    have ih := stepAux_stk_len_le k q (g v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at ih
      omega
    · simp only [Function.update_of_ne hk] at ih
      exact ih
  | TM2.Stmt.load g q, v, S => by
    dsimp only [TM2.stepAux, stmtPushBound]
    exact stepAux_stk_len_le k q (g v) S
  | TM2.Stmt.branch g q₁ q₂, v, S => by
    dsimp only [TM2.stepAux, stmtPushBound]
    cases g v
    · dsimp only [cond]
      have ih := stepAux_stk_len_le k q₂ v S
      have hm : stmtPushBound M q₂ ≤ max (stmtPushBound M q₁) (stmtPushBound M q₂) := le_max_right _ _
      omega
    · dsimp only [cond]
      have ih := stepAux_stk_len_le k q₁ v S
      have hm : stmtPushBound M q₁ ≤ max (stmtPushBound M q₁) (stmtPushBound M q₂) := le_max_left _ _
      omega
  | TM2.Stmt.goto _, _, _ => by simp [TM2.stepAux, stmtPushBound]
  | TM2.Stmt.halt, _, _ => by simp [TM2.stepAux, stmtPushBound]

private noncomputable def maxPush : ℕ :=
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  Finset.univ.sup (fun l => stmtPushBound M (M.tm.m l))

private lemma step_stk_len_le (k : M.tm.K) {c c' : M.tm.Cfg} (h : M.tm.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + maxPush M := by
  let _ : Fintype M.tm.Λ := M.tm.ΛFin
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [TM2.step] at h
    | some lbl =>
      change some (TM2.stepAux (M.tm.m lbl) v S) = some c' at h
      have hc' : c' = TM2.stepAux (M.tm.m lbl) v S := (Option.some.inj h).symm
      subst hc'
      have h1 := stepAux_stk_len_le M k (M.tm.m lbl) v S
      have h2 : stmtPushBound M (M.tm.m lbl) ≤ maxPush M :=
        Finset.le_sup (f := fun l => stmtPushBound M (M.tm.m l)) (Finset.mem_univ lbl)
      dsimp only
      omega

private lemma iterate_step_stk_len_le (k : M.tm.K) :
    ∀ (n : ℕ) (c c' : M.tm.Cfg),
      (flip bind M.tm.step)^[n] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + maxPush M * n
  | 0, c, c', h => by
    have hc : c = c' := Option.some.inj h
    subst hc
    simp
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply'] at h
    cases hmid : (flip bind M.tm.step)^[n] (some c) with
    | none =>
      rw [hmid] at h
      cases h
    | some cmid =>
      rw [hmid] at h
      have h1 := iterate_step_stk_len_le k n c cmid hmid
      have h2 := step_stk_len_le M k h
      have hmul : maxPush M * (n + 1) = maxPush M * n + maxPush M := by ring
      omega

private abbrev BK (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (fun x => bit x :: f x)) : Type :=
  Option M.tm.K

private abbrev BΓ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (fun x => bit x :: f x)) : BK M → Type
  | none => Bool
  | some k => M.tm.Γ k

private abbrev BΛ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (fun x => bit x :: f x)) : Type :=
  Sum (Fin 2) M.tm.Λ

private abbrev Bσ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (fun x => bit x :: f x)) : Type :=
  Option Bool × M.tm.σ

private def bitLiftStmt :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (BΓ M) (BΛ M) (Bσ M)
  | TM2.Stmt.push k g q =>
      TM2.Stmt.push (some k) (fun v => g v.2) (bitLiftStmt q)
  | TM2.Stmt.peek k g q =>
      TM2.Stmt.peek (some k) (fun v o => (v.1, g v.2 o)) (bitLiftStmt q)
  | TM2.Stmt.pop k g q =>
      TM2.Stmt.pop (some k) (fun v o => (v.1, g v.2 o)) (bitLiftStmt q)
  | TM2.Stmt.load g q =>
      TM2.Stmt.load (fun v => (v.1, g v.2)) (bitLiftStmt q)
  | TM2.Stmt.branch g q₁ q₂ =>
      TM2.Stmt.branch (fun v => g v.2) (bitLiftStmt q₁) (bitLiftStmt q₂)
  | TM2.Stmt.goto g =>
      TM2.Stmt.goto (fun v => Sum.inr (g v.2))
  | TM2.Stmt.halt =>
      TM2.Stmt.goto (fun _ => Sum.inl 0)

private def bitProg : BΛ M → TM2.Stmt (BΓ M) (BΛ M) (Bσ M)
  | Sum.inr l => bitLiftStmt M (M.tm.m l)
  | Sum.inl 0 =>
      TM2.Stmt.pop (some M.tm.k₁) (fun v _ => v) <|
      TM2.Stmt.pop (some M.tm.k₁) (fun v o => (o.map M.outputAlphabet.toFun, v.2)) <|
      TM2.Stmt.push none (fun v => v.1.getD false) <|
      TM2.Stmt.load (fun v => (none, v.2)) <|
      TM2.Stmt.goto (fun _ => Sum.inl 1)
  | Sum.inl 1 =>
      TM2.Stmt.pop (some M.tm.k₁) (fun v o => (o.map M.outputAlphabet.toFun, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.load (fun v => (none, v.2)) <| TM2.Stmt.goto (fun _ => Sum.inl 1))
        (TM2.Stmt.load (fun v => (none, v.2)) <| TM2.Stmt.halt)

private def bitTM : FinTM2 :=
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  letI : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  { K := BK M
    k₀ := some M.tm.k₀
    k₁ := none
    Γ := BΓ M
    Λ := BΛ M
    main := Sum.inr M.tm.main
    σ := Bσ M
    initialState := (none, M.tm.initialState)
    Γk₀Fin := M.tm.Γk₀Fin
    m := bitProg M }

private def bitLiftStk (S : ∀ k, List (M.tm.Γ k)) : ∀ k' : BK M, List (BΓ M k')
  | none => []
  | some k => S k

private def bitLiftCfg (c : M.tm.Cfg) : (bitTM M).Cfg where
  l := match c.l with
       | some lbl => some (Sum.inr lbl)
       | none => some (Sum.inl 0)
  var := (none, c.var)
  stk := bitLiftStk M c.stk

private lemma update_bitLiftStk (S : ∀ k, List (M.tm.Γ k)) (k : M.tm.K) (xs : List (M.tm.Γ k)) :
    Function.update (bitLiftStk M S) (some k) xs =
      bitLiftStk M (Function.update S k xs) := by
  funext k'
  cases k' with
  | none => rfl
  | some j =>
    by_cases hj : j = k
    · subst hj
      simp [Function.update, bitLiftStk]
    · have hne : (some j : BK M) ≠ some k := fun h => hj (Option.some.inj h)
      simp only [Function.update, bitLiftStk, dif_neg hne, dif_neg hj]

private lemma stepAux_bitLiftStmt (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (bitLiftStmt M q) (none, v) (bitLiftStk M S) =
      bitLiftCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih =>
    dsimp only [bitLiftStmt, TM2.stepAux, bitLiftStk]
    rw [update_bitLiftStk]
    exact ih v (Function.update S k (g v :: S k))
  | peek k g q ih =>
    dsimp only [bitLiftStmt, TM2.stepAux, bitLiftStk]
    exact ih (g v (S k).head?) S
  | pop k g q ih =>
    dsimp only [bitLiftStmt, TM2.stepAux, bitLiftStk]
    rw [update_bitLiftStk]
    exact ih (g v (S k).head?) (Function.update S k (S k).tail)
  | load g q ih =>
    dsimp only [bitLiftStmt, TM2.stepAux]
    exact ih (g v) S
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [bitLiftStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => rfl
  | halt => rfl

private lemma step_bitLiftCfg {c c' : M.tm.Cfg} (h : M.tm.step c = some c') :
    (bitTM M).step (bitLiftCfg M c) = some (bitLiftCfg M c') := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [TM2.step] at h
    | some lbl =>
      change some (TM2.stepAux (M.tm.m lbl) v S) = some c' at h
      have hc' : c' = TM2.stepAux (M.tm.m lbl) v S := (Option.some.inj h).symm
      subst hc'
      change some (TM2.stepAux (bitLiftStmt M (M.tm.m lbl)) (none, v) (bitLiftStk M S)) =
        some (bitLiftCfg M (TM2.stepAux (M.tm.m lbl) v S))
      exact congrArg some (stepAux_bitLiftStmt M (M.tm.m lbl) v S)

private lemma iterate_step_bitLiftCfg :
    ∀ (n : ℕ) (c c' : M.tm.Cfg),
      (flip bind M.tm.step)^[n] (some c) = some c' →
      (flip bind (bitTM M).step)^[n] (some (bitLiftCfg M c)) = some (bitLiftCfg M c')
  | 0, c, c', h => by
    have hc : c = c' := Option.some.inj h
    subst hc
    rfl
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hmid : (flip bind M.tm.step)^[n] (some c) with
    | none =>
      rw [hmid] at h
      cases h
    | some cmid =>
      rw [hmid] at h
      rw [iterate_step_bitLiftCfg n c cmid hmid]
      exact step_bitLiftCfg M h

private def drainStk (b : Bool) (rem : List (M.tm.Γ M.tm.k₁)) : ∀ k' : BK M, List (BΓ M k')
  | none => [b]
  | some k => if h : k = M.tm.k₁ then by rw [h]; exact rem else []

private def drainCfg (lbl : Option (BΛ M)) (b : Bool) (rem : List (M.tm.Γ M.tm.k₁)) :
    (bitTM M).Cfg where
  l := lbl
  var := (none, M.tm.initialState)
  stk := drainStk M b rem

private lemma update_drainStk_k1 (b : Bool) (rem rem' : List (M.tm.Γ M.tm.k₁)) :
    Function.update (drainStk M b rem) (some M.tm.k₁) rem' = drainStk M b rem' := by
  funext k'
  cases k' with
  | none => rfl
  | some k =>
    by_cases hk : k = M.tm.k₁
    · subst hk
      change (if h : (some M.tm.k₁ : BK M) = some M.tm.k₁ then _ else _) =
        (if h : M.tm.k₁ = M.tm.k₁ then _ else _)
      rw [dif_pos rfl, dif_pos rfl]
      rfl
    · have hne : (some k : BK M) ≠ some M.tm.k₁ := fun h => hk (Option.some.inj h)
      simp only [Function.update, drainStk, dif_neg hne, dif_neg hk]

private lemma drainStk_k1 (b : Bool) (rem : List (M.tm.Γ M.tm.k₁)) :
    drainStk M b rem (some M.tm.k₁) = rem := by
  change (if h : M.tm.k₁ = M.tm.k₁ then _ else _) = rem
  rw [dif_pos rfl]
  rfl

private lemma bit_extract_step (a : M.tm.Γ M.tm.k₁) (b : Bool) (rem : List (M.tm.Γ M.tm.k₁)) :
    (bitTM M).step
      (bitLiftCfg M (haltList M.tm (a :: M.outputAlphabet.invFun b :: rem))) =
      some (drainCfg M (some (Sum.inl 1)) b rem) := by
  change some (TM2.stepAux (bitProg M (Sum.inl 0)) (none, M.tm.initialState)
    (bitLiftStk M (haltList M.tm (a :: M.outputAlphabet.invFun b :: rem)).stk)) =
    some (drainCfg M (some (Sum.inl 1)) b rem)
  have hstk : bitLiftStk M (haltList M.tm (a :: M.outputAlphabet.invFun b :: rem)).stk (some M.tm.k₁) =
      a :: M.outputAlphabet.invFun b :: rem := by
    simp [bitLiftStk, haltList]
  dsimp only [bitProg, TM2.stepAux]
  rw [hstk]
  simp only [List.tail_cons, Function.update_self, List.head?_cons, Option.map_some,
    Option.getD_some, Function.update_idem]
  have hnone : Function.update (bitLiftStk M (haltList M.tm (a :: M.outputAlphabet.invFun b :: rem)).stk)
      (some M.tm.k₁) rem none = [] := by
    simp [Function.update, bitLiftStk]
  rw [hnone]
  congr 1
  dsimp only [drainCfg]
  congr 1
  funext k'
  cases k' with
  | none =>
    simp [Function.update, drainStk]
  | some k =>
    by_cases hk : k = M.tm.k₁
    · subst hk
      change (if h : (some M.tm.k₁ : BK M) = none then _ else _) = _
      rw [dif_neg (by simp)]
      simp [Function.update, drainStk]
    · have hne1 : (some k : BK M) ≠ none := by simp
      have hne2 : (some k : BK M) ≠ some M.tm.k₁ := fun h => hk (Option.some.inj h)
      simp only [Function.update, dif_neg hne1, dif_neg hne2, bitLiftStk, haltList, drainStk,
        dif_neg hk]

private def bit_drain_evals (b : Bool) (rem : List (M.tm.Γ M.tm.k₁)) :
    EvalsToInTime (bitTM M).step
      (drainCfg M (some (Sum.inl 1)) b rem)
      (some (drainCfg M none b []))
      (rem.length + 1) := by
  induction rem with
  | nil =>
    have hstep : (bitTM M).step (drainCfg M (some (Sum.inl 1)) b []) =
        some (drainCfg M none b []) := by
      change some (TM2.stepAux (bitProg M (Sum.inl 1)) (none, M.tm.initialState)
        (drainStk M b [])) = some (drainCfg M none b [])
      dsimp only [bitProg, TM2.stepAux]
      rw [drainStk_k1, update_drainStk_k1]
      rfl
    exact evalsToInTime_one hstep
  | cons x xs ih =>
    have hstep : (bitTM M).step (drainCfg M (some (Sum.inl 1)) b (x :: xs)) =
        some (drainCfg M (some (Sum.inl 1)) b xs) := by
      change some (TM2.stepAux (bitProg M (Sum.inl 1)) (none, M.tm.initialState)
        (drainStk M b (x :: xs))) = some (drainCfg M (some (Sum.inl 1)) b xs)
      dsimp only [bitProg, TM2.stepAux]
      rw [drainStk_k1, update_drainStk_k1]
      rfl
    exact evalsToInTime_step hstep ih

private lemma drainCfg_halt (b : Bool) :
    drainCfg M none b [] = haltList (bitTM M) [b] := by
  dsimp only [drainCfg, haltList, bitTM]
  congr 1
  funext k'
  cases k' with
  | none => rfl
  | some k =>
    by_cases hk : k = M.tm.k₁
    · subst hk
      change (if h : M.tm.k₁ = M.tm.k₁ then _ else _) = (if h : (some M.tm.k₁ : BK M) = none then _ else _)
      rw [dif_pos rfl, dif_neg (by simp)]
      rfl
    · simp only [drainStk, dif_neg hk]
      change [] = (if h : (some k : BK M) = none then _ else _)
      rw [dif_neg (by simp)]

private lemma initList_bitTM_eq (sIn : List (M.tm.Γ M.tm.k₀)) :
    initList (bitTM M) sIn = bitLiftCfg M (initList M.tm sIn) := by
  dsimp only [initList, bitLiftCfg, bitTM]
  congr 1
  funext k'
  cases k' with
  | none => rfl
  | some k =>
    by_cases hk : k = M.tm.k₀
    · subst hk
      change (if h : (some M.tm.k₀ : BK M) = some M.tm.k₀ then _ else _) =
        (if h : M.tm.k₀ = M.tm.k₀ then _ else _)
      rw [dif_pos rfl, dif_pos rfl]
    · have hne : (some k : BK M) ≠ some M.tm.k₀ := fun h => hk (Option.some.inj h)
      simp only [bitLiftStk, dif_neg hne, dif_neg hk]

private noncomputable def bitPoly : Polynomial ℕ :=
  (Polynomial.C (1 + maxPush M)) * M.time + Polynomial.X + Polynomial.C 2

private noncomputable def bitComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode bit where
  tm := bitTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := Equiv.refl Bool
  time := bitPoly M
  outputsFun x := by
    let sIn := (bitEncode x).map M.inputAlphabet.invFun
    have hM := M.outputsFun x
    let rem : List (M.tm.Γ M.tm.k₁) :=
      M.outputAlphabet.invFun false :: (bitEncode (f x)).map M.outputAlphabet.invFun
    have hout : (bitEncode (bit x :: f x)).map M.outputAlphabet.invFun =
        M.outputAlphabet.invFun true :: M.outputAlphabet.invFun (bit x) :: rem := by
      rw [bitEncode_list_bool_cons]
      rfl
    have hrun : EvalsToInTime (bitTM M).step
        (initList (bitTM M) sIn)
        (some (bitLiftCfg M (haltList M.tm
          (M.outputAlphabet.invFun true :: M.outputAlphabet.invFun (bit x) :: rem))))
        (M.time.eval (bitEncode x).length) :=
      { steps := hM.steps
        evals_in_steps := by
          have hev : (flip bind M.tm.step)^[hM.steps] (some (initList M.tm sIn)) =
              some (haltList M.tm ((bitEncode (bit x :: f x)).map M.outputAlphabet.invFun)) :=
            hM.evals_in_steps
          rw [hout] at hev
          rw [initList_bitTM_eq]
          exact iterate_step_bitLiftCfg M hM.steps _ _ hev
        steps_le_m := hM.steps_le_m }
    have hext : EvalsToInTime (bitTM M).step
        (bitLiftCfg M (haltList M.tm
          (M.outputAlphabet.invFun true :: M.outputAlphabet.invFun (bit x) :: rem)))
        (some (drainCfg M (some (Sum.inl 1)) (bit x) rem))
        1 :=
      evalsToInTime_one (bit_extract_step M _ (bit x) rem)
    have hdrain := bit_drain_evals M (bit x) rem
    rw [drainCfg_halt] at hdrain
    have h12 := EvalsToInTime.trans _ _ _ _ _ _ hrun hext
    have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 hdrain
    refine { steps := h123.steps, evals_in_steps := h123.evals_in_steps, steps_le_m := ?_ }
    have hevM : (flip bind M.tm.step)^[hM.steps] (some (initList M.tm sIn)) =
        some (haltList M.tm ((bitEncode (bit x :: f x)).map M.outputAlphabet.invFun)) :=
      hM.evals_in_steps
    have hlen_bound := iterate_step_stk_len_le M M.tm.k₁ hM.steps _ _ hevM
    have hinit_len : ((initList M.tm sIn).stk M.tm.k₁).length ≤ (bitEncode x).length := by
      have hgen : ∀ (k : M.tm.K), ((initList M.tm sIn).stk k).length ≤ (bitEncode x).length := by
        intro k
        dsimp only [initList]
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [sIn]
        · simp [hk]
      exact hgen M.tm.k₁
    have hout_len : ((haltList M.tm
        ((bitEncode (bit x :: f x)).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
        rem.length + 2 := by
      rw [hout]
      simp [haltList]
    rw [hout_len] at hlen_bound
    have hsteps_m : hM.steps ≤ M.time.eval (bitEncode x).length := hM.steps_le_m
    have hmul_le : maxPush M * hM.steps ≤ maxPush M * M.time.eval (bitEncode x).length :=
      Nat.mul_le_mul_left _ hsteps_m
    have hrem_le : rem.length ≤ (bitEncode x).length + maxPush M * M.time.eval (bitEncode x).length := by
      omega
    have htot_le := h123.steps_le_m
    have hpoly_eval : (bitPoly M).eval (bitEncode x).length =
        (1 + maxPush M) * M.time.eval (bitEncode x).length + (bitEncode x).length + 2 := by
      simp [bitPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    change h123.steps ≤ (bitPoly M).eval (bitEncode x).length
    rw [hpoly_eval]
    have hdist : (1 + maxPush M) * M.time.eval (bitEncode x).length =
        M.time.eval (bitEncode x).length + maxPush M * M.time.eval (bitEncode x).length := by ring
    omega

end BitTM

/- Part 3: Advice erasure (`IsPolyTime D → IsPolyTime (fun p : List Bool × List Bool => D p.1)`) -/

section FstTM

variable {D : List Bool → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := List Bool)).encode
  (BitstringEncoding.toEncoding (α := Bool)).encode D)

private abbrev FK (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode D) : Type :=
  Sum (Fin 2) M.tm.K

private abbrev FΓ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode D) : FK M → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.tm.Γ k

private abbrev FΛ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode D) : Type :=
  Sum (Fin 3) M.tm.Λ

private abbrev Fσ (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode D) : Type :=
  Option Bool × M.tm.σ

private def fstLiftStmt :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (FΓ M) (FΛ M) (Fσ M)
  | TM2.Stmt.push k g q =>
      TM2.Stmt.push (Sum.inr k) (fun v => g v.2) (fstLiftStmt q)
  | TM2.Stmt.peek k g q =>
      TM2.Stmt.peek (Sum.inr k) (fun v o => (v.1, g v.2 o)) (fstLiftStmt q)
  | TM2.Stmt.pop k g q =>
      TM2.Stmt.pop (Sum.inr k) (fun v o => (v.1, g v.2 o)) (fstLiftStmt q)
  | TM2.Stmt.load g q =>
      TM2.Stmt.load (fun v => (v.1, g v.2)) (fstLiftStmt q)
  | TM2.Stmt.branch g q₁ q₂ =>
      TM2.Stmt.branch (fun v => g v.2) (fstLiftStmt q₁) (fstLiftStmt q₂)
  | TM2.Stmt.goto g =>
      TM2.Stmt.goto (fun v => Sum.inr (g v.2))
  | TM2.Stmt.halt =>
      TM2.Stmt.halt

private def fstProg : FΛ M → TM2.Stmt (FΓ M) (FΛ M) (Fσ M)
  | Sum.inl 0 =>
      TM2.Stmt.pop (Sum.inl (0 : Fin 2)) (fun v o => (o, v.2)) <|
        TM2.Stmt.branch (fun v => v.1.getD false)
          (TM2.Stmt.pop (Sum.inl (0 : Fin 2)) (fun v o => (o, v.2)) <|
            TM2.Stmt.push (Sum.inl (1 : Fin 2)) (fun v => v.1.getD false) <|
            TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto (fun _ => Sum.inl 0))
          (TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto (fun _ => Sum.inl 1))
  | Sum.inl 1 =>
      TM2.Stmt.pop (Sum.inl (0 : Fin 2)) (fun v o => (o, v.2)) <|
        TM2.Stmt.branch (fun v => v.1.isSome)
          (TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto (fun _ => Sum.inl 1))
          (TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto (fun _ => Sum.inl 2))
  | Sum.inl 2 =>
      TM2.Stmt.pop (Sum.inl (1 : Fin 2)) (fun v o => (o, v.2)) <|
        TM2.Stmt.branch (fun v => v.1.isSome)
          (TM2.Stmt.push (Sum.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun (v.1.getD false)) <|
            TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto (fun _ => Sum.inl 2))
          (TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto (fun _ => Sum.inr M.tm.main))
  | Sum.inr l => fstLiftStmt M (M.tm.m l)

private def fstTM : FinTM2 :=
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  { K := FK M
    k₀ := Sum.inl (0 : Fin 2)
    k₁ := Sum.inr M.tm.k₁
    Γ := FΓ M
    Λ := FΛ M
    main := Sum.inl (0 : Fin 3)
    σ := Fσ M
    initialState := (none, M.tm.initialState)
    m := fstProg M }

private def fStk (s0 s1 : List Bool) (sIn : List (M.tm.Γ M.tm.k₀)) :
    ∀ k : FK M, List (FΓ M k)
  | Sum.inl 0 => s0
  | Sum.inl 1 => s1
  | Sum.inr k =>
      if h : k = M.tm.k₀ then by rw [h]; exact sIn else []

private def fCfg (lbl : Option (FΛ M)) (s0 s1 : List Bool)
    (sIn : List (M.tm.Γ M.tm.k₀)) : (fstTM M).Cfg where
  l := lbl
  var := (none, M.tm.initialState)
  stk := fStk M s0 s1 sIn

private lemma initList_fstTM_eq (s : List Bool) :
    initList (fstTM M) s = fCfg M (some (Sum.inl 0)) s [] [] := by
  dsimp only [initList, fCfg]
  congr 1
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · dsimp only [fStk, fstTM]
    by_cases hk : k = M.tm.k₀
    · subst hk; rw [dif_pos (rfl : M.tm.k₀ = M.tm.k₀)]; rfl
    · simp only [dif_neg hk]; rfl

private lemma update_fStk_s0 (s0 s1 s0' : List Bool) (sIn : List (M.tm.Γ M.tm.k₀)) :
    Function.update (fStk M s0 s1 sIn) (Sum.inl (0 : Fin 2)) s0' =
      fStk M s0' s1 sIn := by
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · rfl

private lemma update_fStk_s1 (s0 s1 s1' : List Bool) (sIn : List (M.tm.Γ M.tm.k₀)) :
    Function.update (fStk M s0 s1 sIn) (Sum.inl (1 : Fin 2)) s1' =
      fStk M s0 s1' sIn := by
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · rfl

private lemma update_fStk_sIn (s0 s1 : List Bool) (sIn sIn' : List (M.tm.Γ M.tm.k₀)) :
    Function.update (fStk M s0 s1 sIn) (Sum.inr M.tm.k₀) sIn' =
      fStk M s0 s1 sIn' := by
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · by_cases hk : k = M.tm.k₀
    · subst hk
      change (if h : (Sum.inr M.tm.k₀ : FK M) = Sum.inr M.tm.k₀ then _ else _) =
        (if h : M.tm.k₀ = M.tm.k₀ then _ else _)
      rw [dif_pos rfl, dif_pos rfl]
      rfl
    · have hne : (Sum.inr k : FK M) ≠ Sum.inr M.tm.k₀ := fun h => hk (Sum.inr.inj h)
      simp only [Function.update, fStk, dif_neg hne, dif_neg hk]

private lemma fStk_sIn (s0 s1 : List Bool) (sIn : List (M.tm.Γ M.tm.k₀)) :
    fStk M s0 s1 sIn (Sum.inr M.tm.k₀) = sIn := by
  change (if h : M.tm.k₀ = M.tm.k₀ then _ else _) = sIn
  rw [dif_pos rfl]
  rfl

private def fst_phase1_evals (l rest acc : List Bool) :
    EvalsToInTime (fstTM M).step
      (fCfg M (some (Sum.inl 0)) (delimit l ++ rest) acc [])
      (some (fCfg M (some (Sum.inl 1)) rest (l.reverse ++ acc) []))
      (l.length + 1) := by
  induction l generalizing acc with
  | nil =>
    have hstep : (fstTM M).step (fCfg M (some (Sum.inl 0)) (delimit [] ++ rest) acc []) =
        some (fCfg M (some (Sum.inl 1)) rest ([].reverse ++ acc) []) := by
      change some (TM2.stepAux (fstProg M (Sum.inl 0)) (none, M.tm.initialState)
        (fStk M (false :: rest) acc [])) = some (fCfg M (some (Sum.inl 1)) rest acc [])
      dsimp [fstProg, TM2.stepAux, fStk]
      rw [update_fStk_s0]
      rfl
    exact evalsToInTime_one hstep
  | cons b t ih =>
    have hstep : (fstTM M).step
        (fCfg M (some (Sum.inl 0)) (delimit (b :: t) ++ rest) acc []) =
        some (fCfg M (some (Sum.inl 0)) (delimit t ++ rest) (b :: acc) []) := by
      change some (TM2.stepAux (fstProg M (Sum.inl 0)) (none, M.tm.initialState)
        (fStk M (true :: b :: (delimit t ++ rest)) acc [])) =
        some (fCfg M (some (Sum.inl 0)) (delimit t ++ rest) (b :: acc) [])
      dsimp [fstProg, TM2.stepAux, fStk]
      rw [update_fStk_s0]
      dsimp [TM2.stepAux, fStk]
      rw [update_fStk_s0]
      dsimp [TM2.stepAux, fStk]
      rw [update_fStk_s1]
      rfl
    have hrest := ih (b :: acc)
    have hacc : t.reverse ++ (b :: acc) = (b :: t).reverse ++ acc := by
      rw [List.reverse_cons]
      simp [List.append_assoc]
    rw [hacc] at hrest
    exact evalsToInTime_step hstep hrest

private def fst_phase2_evals (rest s1 : List Bool) :
    EvalsToInTime (fstTM M).step
      (fCfg M (some (Sum.inl 1)) rest s1 [])
      (some (fCfg M (some (Sum.inl 2)) [] s1 []))
      (rest.length + 1) := by
  induction rest with
  | nil =>
    have hstep : (fstTM M).step (fCfg M (some (Sum.inl 1)) [] s1 []) =
        some (fCfg M (some (Sum.inl 2)) [] s1 []) := by
      change some (TM2.stepAux (fstProg M (Sum.inl 1)) (none, M.tm.initialState)
        (fStk M [] s1 [])) = some (fCfg M (some (Sum.inl 2)) [] s1 [])
      dsimp [fstProg, TM2.stepAux, fStk]
      rw [update_fStk_s0]
      rfl
    exact evalsToInTime_one hstep
  | cons b t ih =>
    have hstep : (fstTM M).step (fCfg M (some (Sum.inl 1)) (b :: t) s1 []) =
        some (fCfg M (some (Sum.inl 1)) t s1 []) := by
      change some (TM2.stepAux (fstProg M (Sum.inl 1)) (none, M.tm.initialState)
        (fStk M (b :: t) s1 [])) = some (fCfg M (some (Sum.inl 1)) t s1 [])
      dsimp [fstProg, TM2.stepAux, fStk]
      rw [update_fStk_s0]
      rfl
    exact evalsToInTime_step hstep ih

private def fst_phase3_evals (r : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (fstTM M).step
      (fCfg M (some (Sum.inl 2)) [] r acc)
      (some (fCfg M (some (Sum.inr M.tm.main)) [] []
        (r.reverse.map M.inputAlphabet.invFun ++ acc)))
      (r.length + 1) := by
  induction r generalizing acc with
  | nil =>
    have hstep : (fstTM M).step (fCfg M (some (Sum.inl 2)) [] [] acc) =
        some (fCfg M (some (Sum.inr M.tm.main)) [] []
          (([].reverse).map M.inputAlphabet.invFun ++ acc)) := by
      change some (TM2.stepAux (fstProg M (Sum.inl 2)) (none, M.tm.initialState)
        (fStk M [] [] acc)) = some (fCfg M (some (Sum.inr M.tm.main)) [] [] acc)
      dsimp [fstProg, TM2.stepAux, fStk]
      rw [update_fStk_s1]
      rfl
    exact evalsToInTime_one hstep
  | cons b t ih =>
    have hstep : (fstTM M).step (fCfg M (some (Sum.inl 2)) [] (b :: t) acc) =
        some (fCfg M (some (Sum.inl 2)) [] t (M.inputAlphabet.invFun b :: acc)) := by
      change some (TM2.stepAux (fstProg M (Sum.inl 2)) (none, M.tm.initialState)
        (fStk M [] (b :: t) acc)) =
        some (fCfg M (some (Sum.inl 2)) [] t (M.inputAlphabet.invFun b :: acc))
      dsimp [fstProg, TM2.stepAux, fStk]
      rw [update_fStk_s1, fStk_sIn, update_fStk_sIn]
      rfl
    have hrest := ih (M.inputAlphabet.invFun b :: acc)
    have hacc : t.reverse.map M.inputAlphabet.invFun ++ (M.inputAlphabet.invFun b :: acc) =
        (b :: t).reverse.map M.inputAlphabet.invFun ++ acc := by
      rw [List.reverse_cons, List.map_append]
      simp [List.append_assoc]
    rw [hacc] at hrest
    exact evalsToInTime_step hstep hrest

private def fstLiftStk (S : ∀ k, List (M.tm.Γ k)) : ∀ k' : FK M, List (FΓ M k')
  | Sum.inl _ => []
  | Sum.inr k => S k

private def fstLiftCfg (c : M.tm.Cfg) : (fstTM M).Cfg where
  l := c.l.map Sum.inr
  var := (none, c.var)
  stk := fstLiftStk M c.stk

private lemma update_fstLiftStk (S : ∀ k, List (M.tm.Γ k)) (k : M.tm.K) (xs : List (M.tm.Γ k)) :
    Function.update (fstLiftStk M S) (Sum.inr k) xs =
      fstLiftStk M (Function.update S k xs) := by
  funext k'
  rcases k' with i | j
  · rfl
  · by_cases hj : j = k
    · subst hj
      change (if h : (Sum.inr j : FK M) = Sum.inr j then _ else _) =
        (if h : j = j then _ else _)
      rw [dif_pos rfl, dif_pos rfl]
    · have hne : (Sum.inr j : FK M) ≠ Sum.inr k := fun h => hj (Sum.inr.inj h)
      simp only [Function.update, fstLiftStk, dif_neg hne, dif_neg hj]

private lemma stepAux_fstLiftStmt (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (fstLiftStmt M q) (none, v) (fstLiftStk M S) =
      fstLiftCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih =>
    dsimp only [fstLiftStmt, TM2.stepAux, fstLiftStk]
    rw [update_fstLiftStk]
    exact ih v (Function.update S k (g v :: S k))
  | peek k g q ih =>
    dsimp only [fstLiftStmt, TM2.stepAux, fstLiftStk]
    exact ih (g v (S k).head?) S
  | pop k g q ih =>
    dsimp only [fstLiftStmt, TM2.stepAux, fstLiftStk]
    rw [update_fstLiftStk]
    exact ih (g v (S k).head?) (Function.update S k (S k).tail)
  | load g q ih =>
    dsimp only [fstLiftStmt, TM2.stepAux]
    exact ih (g v) S
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [fstLiftStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => rfl
  | halt => rfl

private lemma step_fstLiftCfg (c : M.tm.Cfg) :
    (fstTM M).step (fstLiftCfg M c) = (M.tm.step c).map (fstLiftCfg M) := by
  cases c with
  | mk l v S =>
    cases l with
    | none => rfl
    | some lbl =>
      change some (TM2.stepAux (fstLiftStmt M (M.tm.m lbl)) (none, v) (fstLiftStk M S)) =
        some (fstLiftCfg M (TM2.stepAux (M.tm.m lbl) v S))
      exact congrArg some (stepAux_fstLiftStmt M (M.tm.m lbl) v S)

private lemma iterate_step_fstLiftCfg (n : ℕ) (c : M.tm.Cfg) :
    (flip bind (fstTM M).step)^[n] (some (fstLiftCfg M c)) =
      ((flip bind M.tm.step)^[n] (some c)).map (fstLiftCfg M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (flip bind M.tm.step)^[n] (some c) with
    | none => rfl
    | some c' => exact step_fstLiftCfg M c'

private lemma fCfg_eq_fstLiftCfg_init (sIn : List (M.tm.Γ M.tm.k₀)) :
    fCfg M (some (Sum.inr M.tm.main)) [] [] sIn = fstLiftCfg M (initList M.tm sIn) := by
  dsimp only [fCfg, fstLiftCfg, initList]
  congr 1
  funext k
  rcases k with i | k
  · fin_cases i <;> rfl
  · rfl

private lemma fstLiftCfg_halt (sOut : List (M.tm.Γ M.tm.k₁)) :
    fstLiftCfg M (haltList M.tm sOut) = haltList (fstTM M) sOut := by
  dsimp only [fstLiftCfg, haltList, fstTM]
  congr 1
  funext k
  rcases k with i | k
  · rfl
  · by_cases hk : k = M.tm.k₁
    · subst hk
      simp only [fstLiftStk]
    · have hne : (Sum.inr k : FK M) ≠ Sum.inr M.tm.k₁ := fun h => hk (Sum.inr.inj h)
      simp only [fstLiftStk, dif_neg hk, dif_neg hne]

private noncomputable def fstPoly : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 2 + M.time

private noncomputable def fstComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun p : List Bool × List Bool => D p.1) where
  tm := fstTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := M.outputAlphabet
  time := fstPoly M
  outputsFun p := by
    let inp : List (M.tm.Γ M.tm.k₀) := (bitEncode p.1).map M.inputAlphabet.invFun
    have h1 := fst_phase1_evals M (bitEncode p.1) (bitEncode p.2) []
    simp only [List.append_nil] at h1
    have h2 := fst_phase2_evals M (bitEncode p.2) (bitEncode p.1).reverse
    have h3 := fst_phase3_evals M (bitEncode p.1).reverse []
    simp only [List.reverse_reverse, List.append_nil] at h3
    rw [fCfg_eq_fstLiftCfg_init M inp] at h3
    have hM := M.outputsFun p.1
    have h4 : EvalsToInTime (fstTM M).step
        (fstLiftCfg M (initList M.tm inp))
        (some (haltList (fstTM M) ((bitEncode (D p.1)).map M.outputAlphabet.invFun)))
        (M.time.eval (bitEncode p.1).length) :=
      { steps := hM.steps
        evals_in_steps := by
          rw [iterate_step_fstLiftCfg M hM.steps (initList M.tm inp)]
          have hev := hM.evals_in_steps
          change (flip bind M.tm.step)^[hM.steps] (some (initList M.tm inp)) =
            some (haltList M.tm ((bitEncode (D p.1)).map M.outputAlphabet.invFun)) at hev
          rw [hev, Option.map_some, fstLiftCfg_halt]
          rfl
        steps_le_m := hM.steps_le_m }
    have h12 := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 h3
    have h1234 := EvalsToInTime.trans _ _ _ _ _ _ h123 h4
    refine { steps := h1234.steps, evals_in_steps := ?_, steps_le_m := ?_ }
    · have hev := h1234.evals_in_steps
      have hmap : List.map (Equiv.refl Bool).invFun (bitEncode p) = bitEncode p := List.map_id _
      have hinit : initList (fstTM M) (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          fCfg M (some (Sum.inl 0)) (delimit (bitEncode p.1) ++ bitEncode p.2) [] [] :=
        (congrArg (initList (fstTM M)) hmap).trans (initList_fstTM_eq M (bitEncode p))
      change (flip bind (fstTM M).step)^[h1234.steps]
          (some (initList (fstTM M) (List.map (Equiv.refl Bool).invFun (bitEncode p)))) =
        some (haltList (fstTM M) ((bitEncode (D p.1)).map M.outputAlphabet.invFun))
      rw [hinit]
      exact hev
    · have hlen_p : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
        have hp_eq : bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 := rfl
        rw [hp_eq, List.length_append, length_delimit]
      have hpoly_le : M.time.eval (bitEncode p.1).length ≤ M.time.eval (bitEncode p).length :=
        poly_eval_mono M.time (by omega)
      have hfst_eval : (fstPoly M).eval (bitEncode p).length =
          (bitEncode p).length + 2 + M.time.eval (bitEncode p).length := by
        simp [fstPoly, Polynomial.eval_add, Polynomial.eval_X]
      have hsteps_le := h1234.steps_le_m
      simp only [List.length_reverse] at hsteps_le
      change h1234.steps ≤ (fstPoly M).eval (bitEncode p).length
      rw [hfst_eval]
      omega

end FstTM

theorem main : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1.H2 := by
  refine ⟨?_, ?_⟩
  · intro f bit hcomp
    rcases hcomp with ⟨M⟩
    exact ⟨⟨tailComputable M⟩, ⟨bitComputable M⟩⟩
  · intro D hD
    rcases hD with ⟨M⟩
    exact ⟨fstComputable M⟩

end OMA.Proof_P_ne_NP_R1_H2_R3_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1.H2 :=
  OMA.Proof_P_ne_NP_R1_H2_R3_H1_R1_H1_R1_H2.main
