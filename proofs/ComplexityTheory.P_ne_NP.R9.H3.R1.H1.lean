import OMAReductions.R_ComplexityTheory_P_ne_NP_R9_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R9.H3.R1.H1`

We prove that for every polynomial-time decider `M : List Bool → Bool`, the function
`fun zy : List Bool × List Bool => !M zy.1` is computable in polynomial time (`IsPolyTime`).

Given a `TM2ComputableInPolyTime` machine `MM` computing `M`, we construct a `FinTM2` with three
working stacks (`inp`, `tmp`, `out`) plus `MM.tm`'s stacks:
1. `readZ`: parses `delimit (bitEncode z)` off `inp`, pushing `(bitEncode z).reverse` onto `tmp`
   and leaving `bitEncode y` on `inp`.
2. `drainY`: empties `bitEncode y` from `inp`.
3. `emitZ`: pops `tmp` and pushes `MM.inputAlphabet.invFun b` onto `MM.tm.k₀`, reconstructing
   `initList MM.tm (List.map MM.inputAlphabet.invFun (bitEncode z))`, then jumps to `MM.tm.main`.
4. Lifted `MM.tm`: runs `MM.tm` unchanged on its own stacks and redirects `TM2.Stmt.halt` to `afterM`.
5. `afterM`: pops the single output symbol from `MM.tm.k₁`, decodes via `MM.outputAlphabet`,
   pushes its negation `!(M z)` onto `out`, and halts.

Total steps on `(z, y)` with `N = (bitEncode (z, y)).length`:
`≤ N + MM.time.eval N + 4`.
-/

namespace OMA.PneNPR9H3R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private lemma eval_mono_nat (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma bitEncode_pair (z y : List Bool) :
    bitEncode (z, y) = delimit (bitEncode z) ++ bitEncode y := rfl

private lemma bitEncode_pair_len (z y : List Bool) :
    (bitEncode (z, y)).length = 2 * (bitEncode z).length + 1 + (bitEncode y).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private inductive PNPreK
  | inp | tmp | out
  deriving DecidableEq

private instance : Fintype PNPreK :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .inp | 1 => .tmp | _ => .out
      invFun := fun | .inp => ⟨0, by decide⟩ | .tmp => ⟨1, by decide⟩ | .out => ⟨2, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive PNLab
  | readZ | drainY | emitZ | afterM
  deriving DecidableEq, Inhabited

private instance : Fintype PNLab :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with | 0 => .readZ | 1 => .drainY | 2 => .emitZ | _ => .afterM
      invFun := fun
        | .readZ => ⟨0, by decide⟩ | .drainY => ⟨1, by decide⟩
        | .emitZ => ⟨2, by decide⟩ | .afterM => ⟨3, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section ProjNegMachine

variable {M : List Bool → Bool}
variable (MM : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode M)

local instance : DecidableEq MM.tm.K := MM.tm.kDecidableEq
local instance : Fintype MM.tm.K := MM.tm.kFin
local instance : Fintype MM.tm.Λ := MM.tm.ΛFin
local instance : Fintype MM.tm.σ := MM.tm.σFin
local instance : Fintype (MM.tm.Γ MM.tm.k₀) := MM.tm.Γk₀Fin

private abbrev PNK := Sum PNPreK MM.tm.K
private abbrev PNΛ := Sum PNLab MM.tm.Λ
private abbrev PNσ := Sum (Option Bool) MM.tm.σ

private abbrev PNΓ : PNK MM → Type
  | .inl _ => Bool
  | .inr k => MM.tm.Γ k

private def pOpt : PNσ MM → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMStmt : TM2.Stmt MM.tm.Γ MM.tm.Λ MM.tm.σ → TM2.Stmt (PNΓ MM) (PNΛ MM) (PNσ MM)
  | .push k f q => .push (.inr k)
      (fun v => match v with | .inr s => f s | .inl _ => f MM.tm.initialState)
      (liftMStmt q)
  | .peek k f q => .peek (.inr k)
      (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
      (liftMStmt q)
  | .pop k f q => .pop (.inr k)
      (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
      (liftMStmt q)
  | .load f q => .load
      (fun v => match v with | .inr s => .inr (f s) | _ => v)
      (liftMStmt q)
  | .branch f q₁ q₂ => .branch
      (fun v => match v with | .inr s => f s | _ => false)
      (liftMStmt q₁) (liftMStmt q₂)
  | .goto f => .goto
      (fun v => match v with | .inr s => .inr (f s) | _ => .inr MM.tm.main)
  | .halt => .load (fun _ => .inl none) (.goto (fun _ => .inl .afterM))

private def pnProg : PNΛ MM → TM2.Stmt (PNΓ MM) (PNΛ MM) (PNσ MM)
  | .inr l => liftMStmt MM (MM.tm.m l)
  | .inl .readZ =>
      .peek (.inl .inp) (fun _ o => .inl o)
        (.branch (fun v => (pOpt MM v).getD false)
          (.pop (.inl .inp) (fun v _ => v)
            (.pop (.inl .inp) (fun _ o => .inl o)
              (.push (.inl .tmp) (fun v => (pOpt MM v).getD false)
                (.load (fun _ => .inl none) (.goto (fun _ => .inl .readZ))))))
          (.pop (.inl .inp) (fun _ _ => .inl none)
            (.goto (fun _ => .inl .drainY))))
  | .inl .drainY =>
      .pop (.inl .inp) (fun _ o => .inl o)
        (.branch (fun v => (pOpt MM v).isSome)
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainY)))
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .emitZ))))
  | .inl .emitZ =>
      .pop (.inl .tmp) (fun _ o => .inl o)
        (.branch (fun v => (pOpt MM v).isSome)
          (.push (.inr MM.tm.k₀) (fun v => MM.inputAlphabet.invFun ((pOpt MM v).getD false))
            (.load (fun _ => .inl none) (.goto (fun _ => .inl .emitZ))))
          (.load (fun _ => .inr MM.tm.initialState) (.goto (fun _ => .inr MM.tm.main))))
  | .inl .afterM =>
      .pop (.inr MM.tm.k₁) (fun _ o => .inl (o.map MM.outputAlphabet.toFun))
        (.push (.inl .out) (fun v => !((pOpt MM v).getD false))
          (.load (fun _ => .inl none) .halt))

private def projNegTM : FinTM2 where
  K := PNK MM
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := PNΓ MM
  Λ := PNΛ MM
  main := .inl .readZ
  σ := PNσ MM
  initialState := .inl none
  m := pnProg MM

private abbrev PNCfg := TM2.Cfg (PNΓ MM) (PNΛ MM) (PNσ MM)

private def pnStepIter (t : ℕ) (c : PNCfg MM) : Option (PNCfg MM) :=
  (fun o => Option.bind o (TM2.step (pnProg MM)))^[t] (some c)

private lemma pnStepIter_succ (t : ℕ) (c₁ c₂ : PNCfg MM)
    (h : TM2.step (pnProg MM) c₁ = some c₂) :
    pnStepIter MM (t + 1) c₁ = pnStepIter MM t c₂ := by
  unfold pnStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma pnStepIter_trans {t₁ t₂ : ℕ} {c₁ c₂ : PNCfg MM} {res : Option (PNCfg MM)}
    (h₁ : pnStepIter MM t₁ c₁ = some c₂) (h₂ : pnStepIter MM t₂ c₂ = res) :
    pnStepIter MM (t₁ + t₂) c₁ = res := by
  unfold pnStepIter at h₁ h₂ ⊢
  rw [add_comm, Function.iterate_add_apply, h₁, h₂]

private def empM : ∀ k : MM.tm.K, List (MM.tm.Γ k) := fun _ => []

private def mkPNStk (inp tmp out : List Bool)
    (ms : ∀ k : MM.tm.K, List (MM.tm.Γ k)) : ∀ k : PNK MM, List (PNΓ MM k)
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr k => ms k

private def mkPNCfg (l : Option (PNΛ MM)) (v : PNσ MM) (inp tmp out : List Bool)
    (ms : ∀ k : MM.tm.K, List (MM.tm.Γ k)) : PNCfg MM :=
  ⟨l, v, mkPNStk MM inp tmp out ms⟩

private lemma mkPNStk_inl_inp (inp tmp out ms) : mkPNStk MM inp tmp out ms (.inl .inp) = inp := rfl
private lemma mkPNStk_inl_tmp (inp tmp out ms) : mkPNStk MM inp tmp out ms (.inl .tmp) = tmp := rfl
private lemma mkPNStk_inl_out (inp tmp out ms) : mkPNStk MM inp tmp out ms (.inl .out) = out := rfl
private lemma mkPNStk_inr (inp tmp out ms k) : mkPNStk MM inp tmp out ms (.inr k) = ms k := rfl

private lemma update_mkPNStk_inp (inp tmp out ms l) :
    Function.update (mkPNStk MM inp tmp out ms) (.inl .inp) l = mkPNStk MM l tmp out ms := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPNStk]
  · simp [Function.update, mkPNStk]

private lemma update_mkPNStk_tmp (inp tmp out ms l) :
    Function.update (mkPNStk MM inp tmp out ms) (.inl .tmp) l = mkPNStk MM inp l out ms := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPNStk]
  · simp [Function.update, mkPNStk]

private lemma update_mkPNStk_out (inp tmp out ms l) :
    Function.update (mkPNStk MM inp tmp out ms) (.inl .out) l = mkPNStk MM inp tmp l ms := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPNStk]
  · simp [Function.update, mkPNStk]

private lemma update_mkPNStk_inr (inp tmp out ms) (k : MM.tm.K) (l : List (MM.tm.Γ k)) :
    Function.update (mkPNStk MM inp tmp out ms) (.inr k) l =
    mkPNStk MM inp tmp out (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq ms k l) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPNStk]
  · by_cases h : j = k
    · subst h; simp [Function.update, mkPNStk]
    · simp [Function.update, h, mkPNStk]

private def liftMCfg (c : TM2.Cfg MM.tm.Γ MM.tm.Λ MM.tm.σ) : PNCfg MM :=
  match c.l with
  | some l => mkPNCfg MM (some (.inr l)) (.inr c.var) [] [] [] c.stk
  | none => mkPNCfg MM (some (.inl .afterM)) (.inl none) [] [] [] c.stk

private lemma liftMStmt_stepAux (q : TM2.Stmt MM.tm.Γ MM.tm.Λ MM.tm.σ) :
    ∀ (s : MM.tm.σ) (ms : ∀ k : MM.tm.K, List (MM.tm.Γ k)),
      TM2.stepAux (liftMStmt MM q) (.inr s) (mkPNStk MM [] [] [] ms) =
      liftMCfg MM (TM2.stepAux q s ms) := by
  induction q with
  | push k f q ih =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, mkPNStk_inr, update_mkPNStk_inr]
    have hfun : @Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq ms k (f s :: ms k) =
        @Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) (Classical.decEq MM.tm.K) ms k (f s :: ms k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih s _
  | peek k f q ih =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, mkPNStk_inr]
    exact ih _ ms
  | pop k f q ih =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, mkPNStk_inr, update_mkPNStk_inr]
    have hfun : @Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq ms k (ms k).tail =
        @Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) (Classical.decEq MM.tm.K) ms k (ms k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih _ _
  | load f q ih =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux]
    exact ih (f s) ms
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux]
    cases f s
    · exact ih₂ s ms
    · exact ih₁ s ms
  | goto f =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, liftMCfg, mkPNCfg]
  | halt =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, liftMCfg, mkPNCfg]

private lemma run_M_iter :
    ∀ (t : ℕ) (c₁ c₂ : MM.tm.Cfg),
      (fun o => Option.bind o MM.tm.step)^[t] (some c₁) = some c₂ →
      pnStepIter MM t (liftMCfg MM c₁) = some (liftMCfg MM c₂) := by
  intro t
  induction t with
  | zero =>
    intro c₁ c₂ h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o MM.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩
    cases l with
    | none =>
      have : MM.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : MM.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cm =>
        rw [hst] at h
        have hstep : TM2.step (pnProg MM) (liftMCfg MM ⟨some l, v, S⟩) =
            some (liftMCfg MM cm) := by
          simp only [liftMCfg, TM2.step, pnProg, mkPNCfg]
          rw [liftMStmt_stepAux]
          have hst' : some (TM2.stepAux (MM.tm.m l) v S) = some cm := hst
          cases hst'; rfl
        rw [pnStepIter_succ MM t _ _ hstep]
        exact ih cm c₂ h

private lemma run_readZ :
    ∀ (u rest acc : List Bool),
      pnStepIter MM (u.length + 1)
        (mkPNCfg MM (some (.inl .readZ)) (.inl none) (delimit u ++ rest) acc [] (empM MM)) =
      some (mkPNCfg MM (some (.inl .drainY)) (.inl none) rest (u.reverse ++ acc) [] (empM MM)) := by
  intro u
  induction u with
  | nil =>
    intro rest acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pnStepIter_succ MM 0 _ _ ?_
    simp [TM2.step, pnProg, TM2.stepAux, mkPNCfg, pOpt, delimit,
      mkPNStk_inl_inp, update_mkPNStk_inp]
  | cons b t ih =>
    intro rest acc
    rw [List.length_cons]
    have hst : TM2.step (pnProg MM)
        (mkPNCfg MM (some (.inl .readZ)) (.inl none) (delimit (b :: t) ++ rest) acc [] (empM MM)) =
      some (mkPNCfg MM (some (.inl .readZ)) (.inl none) (delimit t ++ rest) (b :: acc) [] (empM MM)) := by
      simp [TM2.step, pnProg, TM2.stepAux, mkPNCfg, pOpt, delimit,
        mkPNStk_inl_inp, mkPNStk_inl_tmp, update_mkPNStk_inp, update_mkPNStk_tmp]
    rw [pnStepIter_succ MM (t.length + 1) _ _ hst, ih rest (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_drainY :
    ∀ (y tmp : List Bool),
      pnStepIter MM (y.length + 1)
        (mkPNCfg MM (some (.inl .drainY)) (.inl none) y tmp [] (empM MM)) =
      some (mkPNCfg MM (some (.inl .emitZ)) (.inl none) [] tmp [] (empM MM)) := by
  intro y
  induction y with
  | nil =>
    intro tmp
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine pnStepIter_succ MM 0 _ _ ?_
    simp [TM2.step, pnProg, TM2.stepAux, mkPNCfg, pOpt, mkPNStk_inl_inp, update_mkPNStk_inp]
  | cons b t ih =>
    intro tmp
    rw [List.length_cons]
    have hst : TM2.step (pnProg MM)
        (mkPNCfg MM (some (.inl .drainY)) (.inl none) (b :: t) tmp [] (empM MM)) =
      some (mkPNCfg MM (some (.inl .drainY)) (.inl none) t tmp [] (empM MM)) := by
      simp [TM2.step, pnProg, TM2.stepAux, mkPNCfg, pOpt, mkPNStk_inl_inp, update_mkPNStk_inp]
    rw [pnStepIter_succ MM (t.length + 1) _ _ hst]
    exact ih tmp

private lemma run_emitZ :
    ∀ (l : List Bool) (acc : List (MM.tm.Γ MM.tm.k₀)),
      pnStepIter MM (l.length + 1)
        (mkPNCfg MM (some (.inl .emitZ)) (.inl none) [] l []
          (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
            (empM MM) MM.tm.k₀ acc)) =
      some (mkPNCfg MM (some (.inr MM.tm.main)) (.inr MM.tm.initialState) [] [] []
        (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
          (empM MM) MM.tm.k₀ (l.reverse.map MM.inputAlphabet.invFun ++ acc))) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.map_nil, List.nil_append]
    refine pnStepIter_succ MM 0 _ _ ?_
    simp [TM2.step, pnProg, TM2.stepAux, mkPNCfg, pOpt, mkPNStk_inl_tmp, update_mkPNStk_tmp]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pnProg MM)
        (mkPNCfg MM (some (.inl .emitZ)) (.inl none) [] (b :: t) []
          (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
            (empM MM) MM.tm.k₀ acc)) =
      some (mkPNCfg MM (some (.inl .emitZ)) (.inl none) [] t []
        (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
          (empM MM) MM.tm.k₀ (MM.inputAlphabet.invFun b :: acc))) := by
      simp only [TM2.step, pnProg, TM2.stepAux, mkPNCfg, pOpt, mkPNStk_inl_tmp,
        update_mkPNStk_tmp, mkPNStk_inr, update_mkPNStk_inr, List.head?_cons,
        List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkPNStk]
        by_cases h : j = MM.tm.k₀
        · subst h; simp [Function.update]
        · simp [Function.update, h]
    rw [pnStepIter_succ MM (t.length + 1) _ _ hst, ih (MM.inputAlphabet.invFun b :: acc)]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append]

private noncomputable def projNegTimePoly : Polynomial ℕ :=
  Polynomial.X + MM.time + Polynomial.C 4

private lemma projNeg_exists_steps (zy : List Bool × List Bool) :
    ∃ t ≤ (projNegTimePoly MM).eval (bitEncode zy).length,
      pnStepIter MM t (initList (projNegTM MM) (List.map (Equiv.refl Bool).invFun (bitEncode zy))) =
      some (haltList (projNegTM MM) (List.map (Equiv.refl Bool).invFun [!(M zy.1)])) := by
  rcases zy with ⟨z, y⟩
  have hinit : initList (projNegTM MM) (List.map (Equiv.refl Bool).invFun (bitEncode (z, y))) =
      mkPNCfg MM (some (.inl .readZ)) (.inl none) (delimit (bitEncode z) ++ bitEncode y) [] [] (empM MM) := by
    dsimp only [initList, mkPNCfg, projNegTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkPNStk, bitEncode_pair]
    · simp [mkPNStk, empM]
  have s1 := run_readZ MM (bitEncode z) (bitEncode y) []
  simp only [List.append_nil] at s1
  have s2 := run_drainY MM (bitEncode y) (bitEncode z).reverse
  have s3 := run_emitZ MM (bitEncode z).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s3
  have hemp : (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
      (empM MM) MM.tm.k₀ []) = empM MM := by
    funext k; dsimp only [Function.update, empM]; split_ifs with h
    · subst h; rfl
    · rfl
  rw [hemp] at s3
  have hm := MM.outputsFun z
  have hm_init :
      mkPNCfg MM (some (.inr MM.tm.main)) (.inr MM.tm.initialState) [] [] []
        (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
          (empM MM) MM.tm.k₀ (List.map MM.inputAlphabet.invFun (bitEncode z))) =
      liftMCfg MM (initList MM.tm (List.map MM.inputAlphabet.invFun (bitEncode z))) := by
    dsimp only [liftMCfg, initList, mkPNCfg]
    congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkPNStk, Function.update, empM]; split_ifs with h
      · subst h; rfl
      · rfl
  have hm_halt :
      liftMCfg MM (haltList MM.tm (List.map MM.outputAlphabet.invFun (bitEncode (M z)))) =
      mkPNCfg MM (some (.inl .afterM)) (.inl none) [] [] []
        (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
          (empM MM) MM.tm.k₁ [MM.outputAlphabet.invFun (M z)]) := by
    dsimp only [liftMCfg, haltList, mkPNCfg, bitEncode_bool, List.map_cons, List.map_nil]
    congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkPNStk, Function.update, empM]; split_ifs with h
      · subst h; rfl
      · rfl
  have s4 := run_M_iter MM hm.steps _ _ hm.evals_in_steps
  dsimp only [bitEncode] at hm_init hm_halt
  rw [← hm_init, hm_halt] at s4
  have hafter : TM2.step (pnProg MM)
      (mkPNCfg MM (some (.inl .afterM)) (.inl none) [] [] []
        (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
          (empM MM) MM.tm.k₁ [MM.outputAlphabet.invFun (M z)])) =
    some (haltList (projNegTM MM) (List.map (Equiv.refl Bool).invFun [!(M z)])) := by
    simp only [TM2.step, pnProg, TM2.stepAux, mkPNCfg, pOpt, mkPNStk_inr,
      Function.update_self, List.head?_cons, Option.map_some, update_mkPNStk_inr,
      List.tail_cons, Option.getD_some, MM.outputAlphabet.right_inv (M z),
      mkPNStk_inl_out, update_mkPNStk_out, haltList, projNegTM, List.map_cons, List.map_nil]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkPNStk]
      by_cases h : j = MM.tm.k₁
      · subst h; simp [Function.update]
      · simp [Function.update, h, empM]
  have s5 : pnStepIter MM 1 _ =
      some (haltList (projNegTM MM) (List.map (Equiv.refl Bool).invFun [!(M z)])) :=
    pnStepIter_succ MM 0 _ _ hafter
  have c1 := pnStepIter_trans MM s1 s2
  have c2 := pnStepIter_trans MM c1 s3
  have c3 := pnStepIter_trans MM c2 s4
  have c4 := pnStepIter_trans MM c3 s5
  rw [← hinit] at c4
  refine ⟨_, ?_, c4⟩
  have hlen := bitEncode_pair_len z y
  have hml : hm.steps ≤ MM.time.eval (bitEncode (z, y)).length := by
    have h0 := hm.steps_le_m
    dsimp only [bitEncode] at hlen ⊢
    exact h0.trans (eval_mono_nat MM.time (by omega))
  simp only [projNegTimePoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private noncomputable def projNegComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun zy : List Bool × List Bool => !M zy.1) where
  tm := projNegTM MM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := projNegTimePoly MM
  outputsFun zy :=
    { steps := (projNeg_exists_steps MM zy).choose
      evals_in_steps := (projNeg_exists_steps MM zy).choose_spec.2
      steps_le_m := (projNeg_exists_steps MM zy).choose_spec.1 }

end ProjNegMachine

end OMA.PneNPR9H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1.H1 := by
  intro M ⟨MM⟩
  exact ⟨OMA.PneNPR9H3R1H1.projNegComputable MM⟩
