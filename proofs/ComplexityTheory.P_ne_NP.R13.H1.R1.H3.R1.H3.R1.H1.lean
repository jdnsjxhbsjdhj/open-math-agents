import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H1`

We prove that for every polynomial-time decider `M : List Bool → Bool`, the pair function
`fun zy : List Bool × List Bool => match undelimit zy.1 with | none => false | some (x, _) => M x`
is computable in polynomial time (`IsPolyTime`).

We build a `FinTM2` with three working stacks (`inp`, `tmp`, `out`) plus `MM.tm`'s stacks:
1. `decodeZ`, `drainY`, `revZ`: decode `bitEncode (z, y)` to `inp = z`, `tmp = []`.
2. `parseX`: scan `undelimit z`, pushing `x.reverse` onto `tmp` (or jumping to `drainFailInp`
   and outputting `false` if `undelimit z = none`).
3. `drainRest`, `emitX`: drain the tail of `z`, emit `bitEncode x` onto `MM.tm.k₀`, and jump to
   `MM.tm.main`.
4. Lifted `MM.tm` + `afterM`: run `MM.tm`, read its output from `MM.tm.k₁`, push `M x` onto `out`,
   and halt.

Total steps on `(z, y)` with `N = (bitEncode (z, y)).length`: `≤ 2 * N + MM.time.eval N + 15`.
-/

namespace OMA.PneNPR13H1R1H3R1H3R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1 (eval_mono_nat undelimit_length_le)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma bitEncode_pair (z y : List Bool) :
    bitEncode (z, y) = delimit (bitEncode z) ++ bitEncode y := rfl

private lemma bitEncode_pair_len (z y : List Bool) :
    (bitEncode (z, y)).length = 6 * z.length + 1 + 3 * y.length := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_list_len, bitEncode_list_len]
  omega

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
    true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private inductive ULPreK
  | inp | tmp | out
  deriving DecidableEq

private instance : Fintype ULPreK :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .inp | 1 => .tmp | _ => .out
      invFun := fun | .inp => ⟨0, by decide⟩ | .tmp => ⟨1, by decide⟩ | .out => ⟨2, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive ULLab
  | decodeZ | drainY | revZ | parseX
  | drainFailInp | drainFailTmp | drainRest | emitX | afterM
  deriving DecidableEq, Inhabited

private instance : Fintype ULLab :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun i => match i.1 with
        | 0 => .decodeZ | 1 => .drainY | 2 => .revZ | 3 => .parseX
        | 4 => .drainFailInp | 5 => .drainFailTmp | 6 => .drainRest
        | 7 => .emitX | _ => .afterM
      invFun := fun
        | .decodeZ => ⟨0, by decide⟩ | .drainY => ⟨1, by decide⟩
        | .revZ => ⟨2, by decide⟩ | .parseX => ⟨3, by decide⟩
        | .drainFailInp => ⟨4, by decide⟩ | .drainFailTmp => ⟨5, by decide⟩
        | .drainRest => ⟨6, by decide⟩ | .emitX => ⟨7, by decide⟩
        | .afterM => ⟨8, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section UndelimitLiftMachine

variable {M : List Bool → Bool}
variable (MM : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode M)

local instance : DecidableEq MM.tm.K := MM.tm.kDecidableEq
local instance : Fintype MM.tm.K := MM.tm.kFin
local instance : Fintype MM.tm.Λ := MM.tm.ΛFin
local instance : Fintype MM.tm.σ := MM.tm.σFin
local instance : Fintype (MM.tm.Γ MM.tm.k₀) := MM.tm.Γk₀Fin

private abbrev ULK := Sum ULPreK MM.tm.K
private abbrev ULΛ := Sum ULLab MM.tm.Λ
private abbrev ULσ := Sum (Option Bool) MM.tm.σ

private abbrev ULΓ : ULK MM → Type
  | .inl _ => Bool
  | .inr k => MM.tm.Γ k

private def uOpt : ULσ MM → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMStmt : TM2.Stmt MM.tm.Γ MM.tm.Λ MM.tm.σ → TM2.Stmt (ULΓ MM) (ULΛ MM) (ULσ MM)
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

private def ulProg : ULΛ MM → TM2.Stmt (ULΓ MM) (ULΛ MM) (ULσ MM)
  | .inr l => liftMStmt MM (MM.tm.m l)
  | .inl .decodeZ =>
      .peek (.inl .inp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).getD false)
          (.pop (.inl .inp) (fun v _ => v)
            (.pop (.inl .inp) (fun v _ => v)
              (.pop (.inl .inp) (fun v _ => v)
                (.pop (.inl .inp) (fun _ o => .inl o)
                  (.push (.inl .tmp) (fun v => (uOpt MM v).getD false)
                    (.pop (.inl .inp) (fun v _ => v)
                      (.pop (.inl .inp) (fun _ _ => .inl none)
                        (.goto (fun _ => .inl .decodeZ)))))))))
          (.pop (.inl .inp) (fun _ _ => .inl none)
            (.goto (fun _ => .inl .drainY))))
  | .inl .drainY =>
      .pop (.inl .inp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).isSome)
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainY)))
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .revZ))))
  | .inl .revZ =>
      .pop (.inl .tmp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).isSome)
          (.push (.inl .inp) (fun v => (uOpt MM v).getD false)
            (.load (fun _ => .inl none) (.goto (fun _ => .inl .revZ))))
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .parseX))))
  | .inl .parseX =>
      .pop (.inl .inp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).isSome)
          (.branch (fun v => (uOpt MM v).getD false)
            (.pop (.inl .inp) (fun _ o => .inl o)
              (.branch (fun v => (uOpt MM v).isSome)
                (.push (.inl .tmp) (fun v => (uOpt MM v).getD false)
                  (.load (fun _ => .inl none) (.goto (fun _ => .inl .parseX))))
                (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainFailInp)))))
            (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainRest))))
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainFailInp))))
  | .inl .drainFailInp =>
      .pop (.inl .inp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).isSome)
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainFailInp)))
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainFailTmp))))
  | .inl .drainFailTmp =>
      .pop (.inl .tmp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).isSome)
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainFailTmp)))
          (.push (.inl .out) (fun _ => false)
            (.load (fun _ => .inl none) .halt)))
  | .inl .drainRest =>
      .pop (.inl .inp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).isSome)
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .drainRest)))
          (.load (fun _ => .inl none) (.goto (fun _ => .inl .emitX))))
  | .inl .emitX =>
      .pop (.inl .tmp) (fun _ o => .inl o)
        (.branch (fun v => (uOpt MM v).isSome)
          (.push (.inr MM.tm.k₀) (fun _ => MM.inputAlphabet.invFun false)
            (.push (.inr MM.tm.k₀) (fun v => MM.inputAlphabet.invFun ((uOpt MM v).getD false))
              (.push (.inr MM.tm.k₀) (fun _ => MM.inputAlphabet.invFun true)
                (.load (fun _ => .inl none) (.goto (fun _ => .inl .emitX))))))
          (.load (fun _ => .inr MM.tm.initialState) (.goto (fun _ => .inr MM.tm.main))))
  | .inl .afterM =>
      .pop (.inr MM.tm.k₁) (fun _ o => .inl (o.map MM.outputAlphabet.toFun))
        (.push (.inl .out) (fun v => (uOpt MM v).getD false)
          (.load (fun _ => .inl none) .halt))

private def ulTM : FinTM2 where
  K := ULK MM
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := ULΓ MM
  Λ := ULΛ MM
  main := .inl .decodeZ
  σ := ULσ MM
  initialState := .inl none
  m := ulProg MM

private abbrev ULCfg := TM2.Cfg (ULΓ MM) (ULΛ MM) (ULσ MM)

private def ulStepIter (t : ℕ) (c : ULCfg MM) : Option (ULCfg MM) :=
  (fun o => Option.bind o (TM2.step (ulProg MM)))^[t] (some c)

private lemma ulStepIter_succ (t : ℕ) (c₁ c₂ : ULCfg MM)
    (h : TM2.step (ulProg MM) c₁ = some c₂) :
    ulStepIter MM (t + 1) c₁ = ulStepIter MM t c₂ := by
  unfold ulStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma ulStepIter_trans {t₁ t₂ : ℕ} {c₁ c₂ : ULCfg MM} {res : Option (ULCfg MM)}
    (h₁ : ulStepIter MM t₁ c₁ = some c₂) (h₂ : ulStepIter MM t₂ c₂ = res) :
    ulStepIter MM (t₁ + t₂) c₁ = res := by
  unfold ulStepIter at h₁ h₂ ⊢
  rw [add_comm, Function.iterate_add_apply, h₁, h₂]

private def empM : ∀ k : MM.tm.K, List (MM.tm.Γ k) := fun _ => []

private def mkULStk (inp tmp out : List Bool)
    (ms : ∀ k : MM.tm.K, List (MM.tm.Γ k)) : ∀ k : ULK MM, List (ULΓ MM k)
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr k => ms k

private def mkULCfg (l : Option (ULΛ MM)) (v : ULσ MM) (inp tmp out : List Bool)
    (ms : ∀ k : MM.tm.K, List (MM.tm.Γ k)) : ULCfg MM :=
  ⟨l, v, mkULStk MM inp tmp out ms⟩

private lemma mkULStk_inp (inp tmp out ms) : mkULStk MM inp tmp out ms (.inl .inp) = inp := rfl
private lemma mkULStk_tmp (inp tmp out ms) : mkULStk MM inp tmp out ms (.inl .tmp) = tmp := rfl
private lemma mkULStk_out (inp tmp out ms) : mkULStk MM inp tmp out ms (.inl .out) = out := rfl
private lemma mkULStk_inr (inp tmp out ms k) : mkULStk MM inp tmp out ms (.inr k) = ms k := rfl

private lemma update_mkULStk_inp (inp tmp out ms l) :
    Function.update (mkULStk MM inp tmp out ms) (.inl .inp) l = mkULStk MM l tmp out ms := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkULStk]
  · simp [Function.update, mkULStk]

private lemma update_mkULStk_tmp (inp tmp out ms l) :
    Function.update (mkULStk MM inp tmp out ms) (.inl .tmp) l = mkULStk MM inp l out ms := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkULStk]
  · simp [Function.update, mkULStk]

private lemma update_mkULStk_out (inp tmp out ms l) :
    Function.update (mkULStk MM inp tmp out ms) (.inl .out) l = mkULStk MM inp tmp l ms := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkULStk]
  · simp [Function.update, mkULStk]

private lemma update_mkULStk_inr (inp tmp out ms) (k : MM.tm.K) (l : List (MM.tm.Γ k)) :
    Function.update (mkULStk MM inp tmp out ms) (.inr k) l =
    mkULStk MM inp tmp out (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq ms k l) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkULStk]
  · by_cases h : j = k
    · subst h; simp [Function.update, mkULStk]
    · simp [Function.update, h, mkULStk]

private def liftMCfg (c : TM2.Cfg MM.tm.Γ MM.tm.Λ MM.tm.σ) : ULCfg MM :=
  match c.l with
  | some l => mkULCfg MM (some (.inr l)) (.inr c.var) [] [] [] c.stk
  | none => mkULCfg MM (some (.inl .afterM)) (.inl none) [] [] [] c.stk

private lemma liftMStmt_stepAux (q : TM2.Stmt MM.tm.Γ MM.tm.Λ MM.tm.σ) :
    ∀ (s : MM.tm.σ) (ms : ∀ k : MM.tm.K, List (MM.tm.Γ k)),
      TM2.stepAux (liftMStmt MM q) (.inr s) (mkULStk MM [] [] [] ms) =
      liftMCfg MM (TM2.stepAux q s ms) := by
  induction q with
  | push k f q ih =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, mkULStk_inr, update_mkULStk_inr]
    have hfun : @Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq ms k (f s :: ms k) =
        @Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) (Classical.decEq MM.tm.K) ms k (f s :: ms k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih s _
  | peek k f q ih =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, mkULStk_inr]
    exact ih _ ms
  | pop k f q ih =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, mkULStk_inr, update_mkULStk_inr]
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
    simp only [liftMStmt, TM2.stepAux, liftMCfg, mkULCfg]
  | halt =>
    intro s ms
    simp only [liftMStmt, TM2.stepAux, liftMCfg, mkULCfg]

private lemma run_M_iter :
    ∀ (t : ℕ) (c₁ c₂ : MM.tm.Cfg),
      (fun o => Option.bind o MM.tm.step)^[t] (some c₁) = some c₂ →
      ulStepIter MM t (liftMCfg MM c₁) = some (liftMCfg MM c₂) := by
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
        have hstep : TM2.step (ulProg MM) (liftMCfg MM ⟨some l, v, S⟩) =
            some (liftMCfg MM cm) := by
          simp only [liftMCfg, TM2.step, ulProg, mkULCfg]
          rw [liftMStmt_stepAux]
          have hst' : some (TM2.stepAux (MM.tm.m l) v S) = some cm := hst
          cases hst'; rfl
        rw [ulStepIter_succ MM t _ _ hstep]
        exact ih cm c₂ h

private lemma run_decodeZ :
    ∀ (z y acc : List Bool),
      ulStepIter MM (z.length + 1)
        (mkULCfg MM (some (.inl .decodeZ)) (.inl none)
          (delimit (bitEncode z) ++ bitEncode y) acc [] (empM MM)) =
      some (mkULCfg MM (some (.inl .drainY)) (.inl none)
        (bitEncode y) (z.reverse ++ acc) [] (empM MM)) := by
  intro z
  induction z with
  | nil =>
    intro y acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine ulStepIter_succ MM 0 _ _ ?_
    simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, delimit_bitEncode_nil,
      mkULStk_inp, update_mkULStk_inp]
  | cons b t ih =>
    intro y acc
    rw [List.length_cons]
    have hst : TM2.step (ulProg MM)
        (mkULCfg MM (some (.inl .decodeZ)) (.inl none)
          (delimit (bitEncode (b :: t)) ++ bitEncode y) acc [] (empM MM)) =
      some (mkULCfg MM (some (.inl .decodeZ)) (.inl none)
        (delimit (bitEncode t) ++ bitEncode y) (b :: acc) [] (empM MM)) := by
      simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, delimit_bitEncode_cons,
        mkULStk_inp, mkULStk_tmp, update_mkULStk_inp, update_mkULStk_tmp]
    rw [ulStepIter_succ MM (t.length + 1) _ _ hst, ih y (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_drainInp (lab nextLab : ULLab)
    (hstep_nil : ∀ tmp, TM2.step (ulProg MM)
        (mkULCfg MM (some (.inl lab)) (.inl none) [] tmp [] (empM MM)) =
      some (mkULCfg MM (some (.inl nextLab)) (.inl none) [] tmp [] (empM MM)))
    (hstep_cons : ∀ b t tmp, TM2.step (ulProg MM)
        (mkULCfg MM (some (.inl lab)) (.inl none) (b :: t) tmp [] (empM MM)) =
      some (mkULCfg MM (some (.inl lab)) (.inl none) t tmp [] (empM MM))) :
    ∀ (l tmp : List Bool),
      ulStepIter MM (l.length + 1)
        (mkULCfg MM (some (.inl lab)) (.inl none) l tmp [] (empM MM)) =
      some (mkULCfg MM (some (.inl nextLab)) (.inl none) [] tmp [] (empM MM)) := by
  intro l
  induction l with
  | nil =>
    intro tmp
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    exact ulStepIter_succ MM 0 _ _ (hstep_nil tmp)
  | cons b t ih =>
    intro tmp
    rw [List.length_cons, ulStepIter_succ MM (t.length + 1) _ _ (hstep_cons b t tmp)]
    exact ih tmp

private lemma run_revZ :
    ∀ (l acc : List Bool),
      ulStepIter MM (l.length + 1)
        (mkULCfg MM (some (.inl .revZ)) (.inl none) acc l [] (empM MM)) =
      some (mkULCfg MM (some (.inl .parseX)) (.inl none) (l.reverse ++ acc) [] [] (empM MM)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine ulStepIter_succ MM 0 _ _ ?_
    simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_tmp, update_mkULStk_tmp]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (ulProg MM)
        (mkULCfg MM (some (.inl .revZ)) (.inl none) acc (b :: t) [] (empM MM)) =
      some (mkULCfg MM (some (.inl .revZ)) (.inl none) (b :: acc) t [] (empM MM)) := by
      simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt,
        mkULStk_inp, mkULStk_tmp, update_mkULStk_inp, update_mkULStk_tmp]
    rw [ulStepIter_succ MM (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_drainFailTmp :
    ∀ (l : List Bool),
      ulStepIter MM (l.length + 1)
        (mkULCfg MM (some (.inl .drainFailTmp)) (.inl none) [] l [] (empM MM)) =
      some (haltList (ulTM MM) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro l
  induction l with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine ulStepIter_succ MM 0 _ _ ?_
    simp only [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_tmp, List.head?_nil,
      update_mkULStk_tmp, List.tail_nil, Option.isSome_none, cond_false, mkULStk_out,
      update_mkULStk_out, haltList, ulTM, List.map_cons, List.map_nil]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · rfl
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (ulProg MM)
        (mkULCfg MM (some (.inl .drainFailTmp)) (.inl none) [] (b :: t) [] (empM MM)) =
      some (mkULCfg MM (some (.inl .drainFailTmp)) (.inl none) [] t [] (empM MM)) := by
      simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_tmp, update_mkULStk_tmp]
    rw [ulStepIter_succ MM (t.length + 1) _ _ hst]
    exact ih

private lemma run_parseX :
    ∀ (z acc : List Bool),
      match undelimit z with
      | none =>
        ∃ t ≤ z.length + 1, ∃ (z' acc' : List Bool),
          z'.length + acc'.length ≤ z.length + acc.length ∧
          ulStepIter MM t
            (mkULCfg MM (some (.inl .parseX)) (.inl none) z acc [] (empM MM)) =
          some (mkULCfg MM (some (.inl .drainFailInp)) (.inl none) z' acc' [] (empM MM))
      | some (x, rest) =>
        ulStepIter MM (x.length + 1)
          (mkULCfg MM (some (.inl .parseX)) (.inl none) z acc [] (empM MM)) =
        some (mkULCfg MM (some (.inl .drainRest)) (.inl none) rest (x.reverse ++ acc) [] (empM MM)) := by
  have haux : ∀ (n : ℕ) (z acc : List Bool), z.length ≤ n →
      match undelimit z with
      | none =>
        ∃ t ≤ z.length + 1, ∃ (z' acc' : List Bool),
          z'.length + acc'.length ≤ z.length + acc.length ∧
          ulStepIter MM t
            (mkULCfg MM (some (.inl .parseX)) (.inl none) z acc [] (empM MM)) =
          some (mkULCfg MM (some (.inl .drainFailInp)) (.inl none) z' acc' [] (empM MM))
      | some (x, rest) =>
        ulStepIter MM (x.length + 1)
          (mkULCfg MM (some (.inl .parseX)) (.inl none) z acc [] (empM MM)) =
        some (mkULCfg MM (some (.inl .drainRest)) (.inl none) rest (x.reverse ++ acc) [] (empM MM)) := by
    intro n
    induction n with
    | zero =>
      intro z acc hz
      cases z with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, by simp, [], acc, by simp, ?_⟩
        refine ulStepIter_succ MM 0 _ _ ?_
        simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp]
      | cons _ _ => simp at hz
    | succ n ih =>
      intro z acc hz
      cases z with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, by simp, [], acc, by simp, ?_⟩
        refine ulStepIter_succ MM 0 _ _ ?_
        simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp]
      | cons b r =>
        cases b with
        | false =>
          dsimp only [undelimit]
          rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
          refine ulStepIter_succ MM 0 _ _ ?_
          simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp]
        | true =>
          cases r with
          | nil =>
            dsimp only [undelimit]
            refine ⟨1, by simp, [], acc, by simp, ?_⟩
            refine ulStepIter_succ MM 0 _ _ ?_
            simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp]
          | cons c rest =>
            have hst : TM2.step (ulProg MM)
                (mkULCfg MM (some (.inl .parseX)) (.inl none) (true :: c :: rest) acc [] (empM MM)) =
              some (mkULCfg MM (some (.inl .parseX)) (.inl none) rest (c :: acc) [] (empM MM)) := by
              simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt,
                mkULStk_inp, mkULStk_tmp, update_mkULStk_inp, update_mkULStk_tmp]
            have hrec := ih rest (c :: acc) (by simp at hz; omega)
            have hu : undelimit (true :: c :: rest) =
                (undelimit rest).map (fun p => (c :: p.1, p.2)) := rfl
            rw [hu]
            cases hr : undelimit rest with
            | none =>
              rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
              rcases hrec with ⟨t, ht, z', acc', hlen, hrun⟩
              refine ⟨t + 1, by simp; omega, z', acc', by simp at hlen ⊢; omega, ?_⟩
              rw [ulStepIter_succ MM t _ _ hst]
              exact hrun
            | some p =>
              rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
              rw [List.length_cons, ulStepIter_succ MM (p.1.length + 1) _ _ hst, hrec]
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact fun z acc => haux z.length z acc (le_refl _)

private lemma run_emitX :
    ∀ (l : List Bool) (acc : List (MM.tm.Γ MM.tm.k₀)),
      ulStepIter MM (l.length + 1)
        (mkULCfg MM (some (.inl .emitX)) (.inl none) [] l []
          (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
            (empM MM) MM.tm.k₀ acc)) =
      some (mkULCfg MM (some (.inr MM.tm.main)) (.inr MM.tm.initialState) [] [] []
        (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
          (empM MM) MM.tm.k₀ (List.map MM.inputAlphabet.invFun (bitEncode l.reverse) ++ acc))) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, bitEncode_list_nil,
      List.map_nil, List.nil_append]
    refine ulStepIter_succ MM 0 _ _ ?_
    simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_tmp, update_mkULStk_tmp]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (ulProg MM)
        (mkULCfg MM (some (.inl .emitX)) (.inl none) [] (b :: t) []
          (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
            (empM MM) MM.tm.k₀ acc)) =
      some (mkULCfg MM (some (.inl .emitX)) (.inl none) [] t []
        (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
          (empM MM) MM.tm.k₀
          (MM.inputAlphabet.invFun true :: MM.inputAlphabet.invFun b ::
            MM.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_tmp, update_mkULStk_tmp,
        mkULStk_inr, update_mkULStk_inr, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkULStk]
        by_cases h : j = MM.tm.k₀
        · subst h; simp [Function.update]
        · simp [Function.update, h]
    rw [ulStepIter_succ MM (t.length + 1) _ _ hst,
      ih (MM.inputAlphabet.invFun true :: MM.inputAlphabet.invFun b ::
        MM.inputAlphabet.invFun false :: acc)]
    have hbe : ∀ a b' : List Bool, bitEncode (a ++ b') = bitEncode a ++ bitEncode b' := by
      intro a b'; induction a with
      | nil => rfl
      | cons x xs ihx => simp only [List.cons_append, bitEncode_list_cons, ihx]
    simp only [List.reverse_cons, hbe, bitEncode_list_cons, bitEncode_list_nil,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]

private noncomputable def ulTimePoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + MM.time + Polynomial.C 15

private lemma ul_exists_steps (zy : List Bool × List Bool) :
    ∃ t ≤ (ulTimePoly MM).eval (bitEncode zy).length,
      ulStepIter MM t (initList (ulTM MM) (List.map (Equiv.refl Bool).invFun (bitEncode zy))) =
      some (haltList (ulTM MM) (List.map (Equiv.refl Bool).invFun
        [match undelimit zy.1 with | none => false | some (x, _) => M x])) := by
  rcases zy with ⟨z, y⟩
  have hN := bitEncode_pair_len z y
  have hinit : initList (ulTM MM) (List.map (Equiv.refl Bool).invFun (bitEncode (z, y))) =
      mkULCfg MM (some (.inl .decodeZ)) (.inl none)
        (delimit (bitEncode z) ++ bitEncode y) [] [] (empM MM) := by
    dsimp only [initList, mkULCfg, ulTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkULStk, bitEncode_pair]
    · simp [mkULStk, empM]
  have s1 := run_decodeZ MM z y []
  simp only [List.append_nil] at s1
  have s2 := run_drainInp MM .drainY .revZ
    (fun tmp => by simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp])
    (fun b t tmp => by simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp])
    (bitEncode y) z.reverse
  have s3 := run_revZ MM z.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s3
  have c1 := ulStepIter_trans MM s1 s2
  have c2 := ulStepIter_trans MM c1 s3
  have hpx := run_parseX MM z []
  simp only [List.length_nil, add_zero, List.append_nil] at hpx
  cases hu : undelimit z with
  | none =>
    rw [hu] at hpx; dsimp only at hpx ⊢
    rcases hpx with ⟨tp, htp, z', acc', hlen', hrunP⟩
    have s4 := run_drainInp MM .drainFailInp .drainFailTmp
      (fun tmp => by simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp])
      (fun b t tmp => by simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp])
      z' acc'
    have s5 := run_drainFailTmp MM acc'
    have c3 := ulStepIter_trans MM c2 hrunP
    have c4 := ulStepIter_trans MM c3 s4
    have c5 := ulStepIter_trans MM c4 s5
    rw [← hinit] at c5
    refine ⟨_, ?_, c5⟩
    have hly := bitEncode_list_len y
    simp only [ulTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  | some pair =>
    rcases pair with ⟨x, rest⟩
    rw [hu] at hpx; dsimp only at hpx ⊢
    have hlenX := undelimit_length_le z x rest hu
    have s4 := run_drainInp MM .drainRest .emitX
      (fun tmp => by simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp])
      (fun b t tmp => by simp [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inp, update_mkULStk_inp])
      rest x.reverse
    have s5 := run_emitX MM x.reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s5
    have hemp : (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
        (empM MM) MM.tm.k₀ []) = empM MM := by
      funext k; dsimp only [Function.update, empM]; split_ifs with h
      · subst h; rfl
      · rfl
    rw [hemp] at s5
    have hm := MM.outputsFun x
    have hm_init :
        mkULCfg MM (some (.inr MM.tm.main)) (.inr MM.tm.initialState) [] [] []
          (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
            (empM MM) MM.tm.k₀ (List.map MM.inputAlphabet.invFun (bitEncode x))) =
        liftMCfg MM (initList MM.tm (List.map MM.inputAlphabet.invFun (bitEncode x))) := by
      dsimp only [liftMCfg, initList, mkULCfg]
      congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkULStk, Function.update, empM]; split_ifs with h
        · subst h; rfl
        · rfl
    have hm_halt :
        liftMCfg MM (haltList MM.tm (List.map MM.outputAlphabet.invFun (bitEncode (M x)))) =
        mkULCfg MM (some (.inl .afterM)) (.inl none) [] [] []
          (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
            (empM MM) MM.tm.k₁ [MM.outputAlphabet.invFun (M x)]) := by
      dsimp only [liftMCfg, haltList, mkULCfg, bitEncode_bool, List.map_cons, List.map_nil]
      congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkULStk, Function.update, empM]; split_ifs with h
        · subst h; rfl
        · rfl
    have s6 := run_M_iter MM hm.steps _ _ hm.evals_in_steps
    dsimp only [bitEncode] at hm_init hm_halt
    rw [← hm_init, hm_halt] at s6
    have hafter : TM2.step (ulProg MM)
        (mkULCfg MM (some (.inl .afterM)) (.inl none) [] [] []
          (@Function.update MM.tm.K (fun k => List (MM.tm.Γ k)) MM.tm.kDecidableEq
            (empM MM) MM.tm.k₁ [MM.outputAlphabet.invFun (M x)])) =
      some (haltList (ulTM MM) (List.map (Equiv.refl Bool).invFun [M x])) := by
      simp only [TM2.step, ulProg, TM2.stepAux, mkULCfg, uOpt, mkULStk_inr,
        Function.update_self, List.head?_cons, Option.map_some, update_mkULStk_inr,
        List.tail_cons, Option.getD_some, MM.outputAlphabet.right_inv (M x),
        mkULStk_out, update_mkULStk_out, haltList, ulTM, List.map_cons, List.map_nil]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkULStk]
        by_cases h : j = MM.tm.k₁
        · subst h; simp [Function.update]
        · simp [Function.update, h, empM]
    have s7 : ulStepIter MM 1 _ =
        some (haltList (ulTM MM) (List.map (Equiv.refl Bool).invFun [M x])) :=
      ulStepIter_succ MM 0 _ _ hafter
    have c3 := ulStepIter_trans MM c2 hpx
    have c4 := ulStepIter_trans MM c3 s4
    have c5 := ulStepIter_trans MM c4 s5
    have c6 := ulStepIter_trans MM c5 s6
    have c7 := ulStepIter_trans MM c6 s7
    rw [← hinit] at c7
    refine ⟨_, ?_, c7⟩
    have hly := bitEncode_list_len y
    have hlx := bitEncode_list_len x
    have hml : hm.steps ≤ MM.time.eval (bitEncode (z, y)).length := by
      have h0 := hm.steps_le_m
      dsimp only [bitEncode] at hlx hN ⊢
      exact h0.trans (eval_mono_nat MM.time (by omega))
    simp only [ulTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

private noncomputable def ulComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun zy : List Bool × List Bool =>
        match undelimit zy.1 with
        | none => false
        | some (x, _) => M x) where
  tm := ulTM MM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := ulTimePoly MM
  outputsFun zy :=
    { steps := (ul_exists_steps MM zy).choose
      evals_in_steps := (ul_exists_steps MM zy).choose_spec.2
      steps_le_m := (ul_exists_steps MM zy).choose_spec.1 }

end UndelimitLiftMachine

end OMA.PneNPR13H1R1H3R1H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1.H1 := by
  intro M ⟨MM⟩
  exact ⟨OMA.PneNPR13H1R1H3R1H3R1H1.ulComputable MM⟩
