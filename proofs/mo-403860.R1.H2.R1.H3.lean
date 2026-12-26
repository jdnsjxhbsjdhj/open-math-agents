import OMAReductions.R_mo_403860_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of OMA.R_mo_403860_R1_H2_R1.H3: closure of TM2ComputableInPolyTime under
1-bit tagged conditional composition.
-/

open Turing StateTransition

namespace OMA.P_mo_403860_R1_H2_R1_H3

noncomputable section

section Helpers

lemma cfg_ext {K : Type} {Γ : K → Type} {Λ σ : Type} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : c₁.stk = c₂.stk) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hl; cases hv; cases hs; rfl

def stmtPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushBound q + 1
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushBound]
    cases f v
    · simp only [Bool.cond_false]
      have h := ih₂ v S
      have hm : stmtPushBound q₂ ≤ max (stmtPushBound q₁) (stmtPushBound q₂) := le_max_right _ _
      omega
    · simp only [Bool.cond_true]
      have h := ih₁ v S
      have hm : stmtPushBound q₁ ≤ max (stmtPushBound q₁) (stmtPushBound q₂) := le_max_left _ _
      omega
  | goto f =>
    simp [TM2.stepAux, stmtPushBound]
  | halt =>
    simp [TM2.stepAux, stmtPushBound]

def tmPushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushBound (tm.m l))

lemma step_stk_length_le (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmPushBound tm := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      have h1 := stepAux_stk_length_le (tm.m l) v S k
      have h2 : stmtPushBound (tm.m l) ≤ tmPushBound tm := by
        let := tm.ΛFin
        exact Finset.le_sup (f := fun l : tm.Λ => stmtPushBound (tm.m l)) (Finset.mem_univ l)
      dsimp only
      omega

lemma iterate_step_stk_length_le (tm : FinTM2) (t : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmPushBound tm * t := by
  induction t generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h
    cases ht : (flip bind tm.step)^[t] (some c) with
    | none =>
      rw [ht] at h
      dsimp only [flip, bind, Option.bind] at h
      cases h
    | some cm =>
      rw [ht] at h
      dsimp only [flip, bind, Option.bind] at h
      have h1 := ih cm ht
      have h2 := step_stk_length_le tm cm c' h k
      have hm : tmPushBound tm * (t + 1) = tmPushBound tm * t + tmPushBound tm := by ring
      omega

lemma initList_stk_length_le (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  let := tm.kDecidableEq
  simp only [initList]
  split_ifs with hk
  · subst hk; simp
  · simp

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h e)

inductive GlueLabel
  | head
  | revFalse
  | moveFalse
  | revTrue
  | moveTrue
  deriving DecidableEq

instance : Fintype GlueLabel where
  elems := {.head, .revFalse, .moveFalse, .revTrue, .moveTrue}
  complete x := by cases x <;> simp

end Helpers

section DispatchMachine

variable {norm step : List Bool → List Bool}

abbrev DK (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) : Type :=
  h1.tm.K ⊕ h2.tm.K ⊕ Unit

abbrev DΓ (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) :
    DK h1 h2 → Type
  | .inl k => h1.tm.Γ k
  | .inr (.inl k) => h2.tm.Γ k
  | .inr (.inr ()) => Bool

abbrev DΛ (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) : Type :=
  h1.tm.Λ ⊕ h2.tm.Λ ⊕ GlueLabel

abbrev Dσ (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) : Type :=
  h1.tm.σ × h2.tm.σ × Option Bool

def liftStmt1 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) :
    TM2.Stmt h1.tm.Γ h1.tm.Λ h1.tm.σ → TM2.Stmt (DΓ h1 h2) (DΛ h1 h2) (Dσ h1 h2)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftStmt1 h1 h2 q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt1 h1 h2 q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt1 h1 h2 q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt1 h1 h2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt1 h1 h2 q₁) (liftStmt1 h1 h2 q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr .head))

def liftStmt2 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) :
    TM2.Stmt h2.tm.Γ h2.tm.Λ h2.tm.σ → TM2.Stmt (DΓ h1 h2) (DΛ h1 h2) (Dσ h1 h2)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (liftStmt2 h1 h2 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt2 h1 h2 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt2 h1 h2 q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt2 h1 h2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt2 h1 h2 q₁) (liftStmt2 h1 h2 q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

def prog (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) :
    DΛ h1 h2 → TM2.Stmt (DΓ h1 h2) (DΛ h1 h2) (Dσ h1 h2)
  | .inl l => liftStmt1 h1 h2 (h1.tm.m l)
  | .inr (.inl l) => liftStmt2 h1 h2 (h2.tm.m l)
  | .inr (.inr .head) =>
      .pop (.inl h1.tm.k₁) (fun s o => (s.1, s.2.1, o.map h1.outputAlphabet))
        (.branch (fun s => s.2.2.isNone)
          (.load (fun s => (s.1, s.2.1, none)) .halt)
          (.branch (fun s => s.2.2.getD false)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .revTrue))))
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .revFalse))))))
  | .inr (.inr .revFalse) =>
      .pop (.inl h1.tm.k₁) (fun s o => (s.1, s.2.1, o.map h1.outputAlphabet))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr ())) (fun s => s.2.2.getD false)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .revFalse)))))
          (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .moveFalse)))))
  | .inr (.inr .moveFalse) =>
      .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl h2.tm.k₁)) (fun s => h2.outputAlphabet.invFun (s.2.2.getD false))
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .moveFalse)))))
          (.load (fun s => (s.1, s.2.1, none)) .halt))
  | .inr (.inr .revTrue) =>
      .pop (.inl h1.tm.k₁) (fun s o => (s.1, s.2.1, o.map h1.outputAlphabet))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr ())) (fun s => s.2.2.getD false)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .revTrue)))))
          (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .moveTrue)))))
  | .inr (.inr .moveTrue) =>
      .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl h2.tm.k₀)) (fun s => h2.inputAlphabet.invFun (s.2.2.getD false))
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inr .moveTrue)))))
          (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .inr (.inl h2.tm.main)))))

abbrev dispatchTM (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step) :
    FinTM2 where
  K := DK h1 h2
  kDecidableEq :=
    letI := h1.tm.kDecidableEq
    letI := h2.tm.kDecidableEq
    inferInstance
  kFin :=
    letI := h1.tm.kFin
    letI := h2.tm.kFin
    inferInstance
  k₀ := .inl h1.tm.k₀
  k₁ := .inr (.inl h2.tm.k₁)
  Γ := DΓ h1 h2
  Λ := DΛ h1 h2
  main := .inl h1.tm.main
  ΛFin :=
    letI := h1.tm.ΛFin
    letI := h2.tm.ΛFin
    inferInstance
  σ := Dσ h1 h2
  initialState := (h1.tm.initialState, h2.tm.initialState, none)
  σFin :=
    letI := h1.tm.σFin
    letI := h2.tm.σFin
    inferInstance
  Γk₀Fin := h1.tm.Γk₀Fin
  m := prog h1 h2

def embedStk1 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (S1 : ∀ k, List (h1.tm.Γ k)) : ∀ k, List (DΓ h1 h2 k)
  | .inl k => S1 k
  | .inr (.inl _) => []
  | .inr (.inr ()) => []

def embedStk2 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (S2 : ∀ k, List (h2.tm.Γ k)) : ∀ k, List (DΓ h1 h2 k)
  | .inl _ => []
  | .inr (.inl k) => S2 k
  | .inr (.inr ()) => []

def embedCfg1 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (c : h1.tm.Cfg) : (dispatchTM h1 h2).Cfg where
  l := match c.l with
       | some l => some (.inl l)
       | none => some (.inr (.inr .head))
  var := (c.var, h2.tm.initialState, none)
  stk := embedStk1 h1 h2 c.stk

def embedCfg2 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (c : h2.tm.Cfg) : (dispatchTM h1 h2).Cfg where
  l := c.l.map (fun l => .inr (.inl l))
  var := (h1.tm.initialState, c.var, none)
  stk := embedStk2 h1 h2 c.stk

lemma update_embedStk1 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (S1 : ∀ k, List (h1.tm.Γ k)) (k : h1.tm.K) (val : List (h1.tm.Γ k)) :
    letI := (dispatchTM h1 h2).kDecidableEq
    letI := h1.tm.kDecidableEq
    Function.update (embedStk1 h1 h2 S1) (.inl k) val = embedStk1 h1 h2 (Function.update S1 k val) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  funext k'
  cases k' with
  | inl k1 =>
    by_cases hk : k1 = k
    · subst hk; simp [embedStk1]
    · simp [embedStk1, Function.update_of_ne hk,
        Function.update_of_ne (show (Sum.inl k1 : DK h1 h2) ≠ Sum.inl k by intro h; exact hk (Sum.inl.inj h))]
  | inr k2 =>
    cases k2 <;> simp [embedStk1]

lemma update_embedStk2 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (S2 : ∀ k, List (h2.tm.Γ k)) (k : h2.tm.K) (val : List (h2.tm.Γ k)) :
    letI := (dispatchTM h1 h2).kDecidableEq
    letI := h2.tm.kDecidableEq
    Function.update (embedStk2 h1 h2 S2) (.inr (.inl k)) val = embedStk2 h1 h2 (Function.update S2 k val) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  funext k'
  cases k' with
  | inl k1 => simp [embedStk2]
  | inr k2 =>
    cases k2 with
    | inl k2' =>
      by_cases hk : k2' = k
      · subst hk; simp [embedStk2]
      · simp [embedStk2, Function.update_of_ne hk,
          Function.update_of_ne (show (Sum.inr (Sum.inl k2') : DK h1 h2) ≠ Sum.inr (Sum.inl k) by intro h; exact hk (Sum.inl.inj (Sum.inr.inj h)))]
    | inr u => cases u; simp [embedStk2]

lemma stepAux_liftStmt1 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (q : TM2.Stmt h1.tm.Γ h1.tm.Λ h1.tm.σ) (v : h1.tm.σ) (S1 : ∀ k, List (h1.tm.Γ k)) :
    letI := (dispatchTM h1 h2).kDecidableEq
    letI := h1.tm.kDecidableEq
    TM2.stepAux (liftStmt1 h1 h2 q) (v, h2.tm.initialState, none) (embedStk1 h1 h2 S1) =
      embedCfg1 h1 h2 (TM2.stepAux q v S1) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  induction q generalizing v S1 with
  | push k f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    change TM2.stepAux (liftStmt1 h1 h2 q) (v, h2.tm.initialState, none)
      (Function.update (embedStk1 h1 h2 S1) (.inl k) (f v :: S1 k)) = _
    rw [update_embedStk1 h1 h2 S1 k (f v :: S1 k)]
    exact ih v (Function.update S1 k (f v :: S1 k))
  | peek k f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (f v (S1 k).head?) S1
  | pop k f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    change TM2.stepAux (liftStmt1 h1 h2 q) (f v (S1 k).head?, h2.tm.initialState, none)
      (Function.update (embedStk1 h1 h2 S1) (.inl k) (S1 k).tail) = _
    rw [update_embedStk1 h1 h2 S1 k (S1 k).tail]
    exact ih (f v (S1 k).head?) (Function.update S1 k (S1 k).tail)
  | load f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (f v) S1
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases f v <;> simp [ih₁, ih₂] <;> rfl
  | goto f =>
    simp [liftStmt1, TM2.stepAux, embedCfg1]
  | halt =>
    simp [liftStmt1, TM2.stepAux, embedCfg1]

lemma stepAux_liftStmt2 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (q : TM2.Stmt h2.tm.Γ h2.tm.Λ h2.tm.σ) (v : h2.tm.σ) (S2 : ∀ k, List (h2.tm.Γ k)) :
    letI := (dispatchTM h1 h2).kDecidableEq
    letI := h2.tm.kDecidableEq
    TM2.stepAux (liftStmt2 h1 h2 q) (h1.tm.initialState, v, none) (embedStk2 h1 h2 S2) =
      embedCfg2 h1 h2 (TM2.stepAux q v S2) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  induction q generalizing v S2 with
  | push k f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    change TM2.stepAux (liftStmt2 h1 h2 q) (h1.tm.initialState, v, none)
      (Function.update (embedStk2 h1 h2 S2) (.inr (.inl k)) (f v :: S2 k)) = _
    rw [update_embedStk2 h1 h2 S2 k (f v :: S2 k)]
    exact ih v (Function.update S2 k (f v :: S2 k))
  | peek k f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (f v (S2 k).head?) S2
  | pop k f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    change TM2.stepAux (liftStmt2 h1 h2 q) (h1.tm.initialState, f v (S2 k).head?, none)
      (Function.update (embedStk2 h1 h2 S2) (.inr (.inl k)) (S2 k).tail) = _
    rw [update_embedStk2 h1 h2 S2 k (S2 k).tail]
    exact ih (f v (S2 k).head?) (Function.update S2 k (S2 k).tail)
  | load f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (f v) S2
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases f v <;> simp [ih₁, ih₂] <;> rfl
  | goto f =>
    simp [liftStmt2, TM2.stepAux, embedCfg2]
  | halt =>
    simp [liftStmt2, TM2.stepAux, embedCfg2]

lemma sim1_iterate (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (t : ℕ) (c c' : h1.tm.Cfg)
    (h : (flip bind h1.tm.step)^[t] (some c) = some c') :
    (flip bind (dispatchTM h1 h2).step)^[t] (some (embedCfg1 h1 h2 c)) =
      some (embedCfg1 h1 h2 c') := by
  induction t generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases ht : (flip bind h1.tm.step)^[t] (some c) with
    | none =>
      rw [ht] at h
      dsimp only [flip, bind, Option.bind] at h
      cases h
    | some cm =>
      rw [ht] at h
      dsimp only [flip, bind, Option.bind] at h
      rw [ih cm ht]
      dsimp only [flip, bind, Option.bind]
      cases cm with
      | mk l v S =>
        cases l with
        | none => simp [FinTM2.step, TM2.step] at h
        | some l =>
          simp only [FinTM2.step, TM2.step] at h
          cases h
          change some (TM2.stepAux (liftStmt1 h1 h2 (h1.tm.m l)) (v, h2.tm.initialState, none) (embedStk1 h1 h2 S)) = _
          rw [stepAux_liftStmt1 h1 h2 (h1.tm.m l) v S]
          rfl

lemma sim2_iterate (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (t : ℕ) (c c' : h2.tm.Cfg)
    (h : (flip bind h2.tm.step)^[t] (some c) = some c') :
    (flip bind (dispatchTM h1 h2).step)^[t] (some (embedCfg2 h1 h2 c)) =
      some (embedCfg2 h1 h2 c') := by
  induction t generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases ht : (flip bind h2.tm.step)^[t] (some c) with
    | none =>
      rw [ht] at h
      dsimp only [flip, bind, Option.bind] at h
      cases h
    | some cm =>
      rw [ht] at h
      dsimp only [flip, bind, Option.bind] at h
      rw [ih cm ht]
      dsimp only [flip, bind, Option.bind]
      cases cm with
      | mk l v S =>
        cases l with
        | none => simp [FinTM2.step, TM2.step] at h
        | some l =>
          simp only [FinTM2.step, TM2.step] at h
          cases h
          change some (TM2.stepAux (liftStmt2 h1 h2 (h2.tm.m l)) (h1.tm.initialState, v, none) (embedStk2 h1 h2 S)) = _
          rw [stepAux_liftStmt2 h1 h2 (h2.tm.m l) v S]
          rfl

def glueStk (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s1 : List (h1.tm.Γ h1.tm.k₁)) (saux : List Bool)
    (k2 : h2.tm.K) (s2 : List (h2.tm.Γ k2)) : ∀ k, List (DΓ h1 h2 k) :=
  letI := h1.tm.kDecidableEq
  letI := h2.tm.kDecidableEq
  fun k =>
    match k with
    | .inl k' => if hk : k' = h1.tm.k₁ then by rw [hk]; exact s1 else []
    | .inr (.inl k') => if hk : k' = k2 then by rw [hk]; exact s2 else []
    | .inr (.inr ()) => saux

def glueCfg (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (lbl : Option (DΛ h1 h2)) (s1 : List (h1.tm.Γ h1.tm.k₁)) (saux : List Bool)
    (k2 : h2.tm.K) (s2 : List (h2.tm.Γ k2)) : (dispatchTM h1 h2).Cfg where
  l := lbl
  var := (h1.tm.initialState, h2.tm.initialState, none)
  stk := glueStk h1 h2 s1 saux k2 s2

lemma glueStk_inl_k1 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s1 : List (h1.tm.Γ h1.tm.k₁)) (saux : List Bool)
    (k2 : h2.tm.K) (s2 : List (h2.tm.Γ k2)) :
    glueStk h1 h2 s1 saux k2 s2 (.inl h1.tm.k₁) = s1 := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  simp [glueStk]

lemma glueStk_aux (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s1 : List (h1.tm.Γ h1.tm.k₁)) (saux : List Bool)
    (k2 : h2.tm.K) (s2 : List (h2.tm.Γ k2)) :
    glueStk h1 h2 s1 saux k2 s2 (.inr (.inr ())) = saux := rfl

lemma glueStk_inr_inl (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s1 : List (h1.tm.Γ h1.tm.k₁)) (saux : List Bool)
    (k2 : h2.tm.K) (s2 : List (h2.tm.Γ k2)) :
    glueStk h1 h2 s1 saux k2 s2 (.inr (.inl k2)) = s2 := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  simp [glueStk]

lemma update_glueStk_inl (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s1 s1' : List (h1.tm.Γ h1.tm.k₁)) (saux : List Bool)
    (k2 : h2.tm.K) (s2 : List (h2.tm.Γ k2)) :
    letI := (dispatchTM h1 h2).kDecidableEq
    Function.update (glueStk h1 h2 s1 saux k2 s2) (.inl h1.tm.k₁) s1' =
      glueStk h1 h2 s1' saux k2 s2 := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  funext k
  cases k with
  | inl k' =>
    by_cases hk : k' = h1.tm.k₁
    · subst hk; simp [glueStk]
    · simp [glueStk, hk]
  | inr k' => cases k' <;> simp [glueStk]

lemma update_glueStk_aux (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s1 : List (h1.tm.Γ h1.tm.k₁)) (saux saux' : List Bool)
    (k2 : h2.tm.K) (s2 : List (h2.tm.Γ k2)) :
    letI := (dispatchTM h1 h2).kDecidableEq
    Function.update (glueStk h1 h2 s1 saux k2 s2) (.inr (.inr ())) saux' =
      glueStk h1 h2 s1 saux' k2 s2 := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  funext k
  cases k with
  | inl k' => simp [glueStk]
  | inr k' =>
    cases k' with
    | inl k'' => simp [glueStk]
    | inr u => cases u; simp [glueStk]

lemma update_glueStk_inr_inl (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s1 : List (h1.tm.Γ h1.tm.k₁)) (saux : List Bool)
    (k2 : h2.tm.K) (s2 s2' : List (h2.tm.Γ k2)) :
    letI := (dispatchTM h1 h2).kDecidableEq
    Function.update (glueStk h1 h2 s1 saux k2 s2) (.inr (.inl k2)) s2' =
      glueStk h1 h2 s1 saux k2 s2' := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  funext k
  cases k with
  | inl k' => simp [glueStk]
  | inr k' =>
    cases k' with
    | inl k'' =>
      by_cases hk : k'' = k2
      · subst hk; simp [glueStk]
      · simp [glueStk, hk]
    | inr u => cases u; simp [glueStk]

lemma revFalse_loop (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (xs acc : List Bool) :
    (flip bind (dispatchTM h1 h2).step)^[xs.length + 1]
      (some (glueCfg h1 h2 (some (.inr (.inr .revFalse))) (xs.map h1.outputAlphabet.invFun) acc h2.tm.k₁ [])) =
    some (glueCfg h1 h2 (some (.inr (.inr .moveFalse))) [] (xs.reverse ++ acc) h2.tm.k₁ []) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    dsimp only [flip, bind, Option.bind]
    simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux,
      glueStk_inl_k1, List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none,
      Bool.cond_false, List.tail_nil, update_glueStk_inl, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        flip bind (dispatchTM h1 h2).step
          (some (glueCfg h1 h2 (some (.inr (.inr .revFalse))) ((b :: tl).map h1.outputAlphabet.invFun) acc h2.tm.k₁ [])) =
        some (glueCfg h1 h2 (some (.inr (.inr .revFalse))) (tl.map h1.outputAlphabet.invFun) (b :: acc) h2.tm.k₁ []) := by
      have hr : h1.outputAlphabet (h1.outputAlphabet.invFun b) = b :=
        h1.outputAlphabet.right_inv b
      dsimp only [flip, bind, Option.bind]
      simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux, glueStk_inl_k1, List.map_cons,
        List.head?_cons, Option.map_some, hr, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, update_glueStk_inl, glueStk_aux,
        update_glueStk_aux]
      rfl
    rw [hstep]
    have hih := ih (b :: acc)
    simpa [List.reverse_cons, List.append_assoc] using hih

lemma moveFalse_loop (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (ys acc : List Bool) :
    (flip bind (dispatchTM h1 h2).step)^[ys.length + 1]
      (some (glueCfg h1 h2 (some (.inr (.inr .moveFalse))) [] ys h2.tm.k₁ (acc.map h2.outputAlphabet.invFun))) =
    some (glueCfg h1 h2 none [] [] h2.tm.k₁ ((ys.reverse ++ acc).map h2.outputAlphabet.invFun)) := by
  induction ys generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    dsimp only [flip, bind, Option.bind]
    simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux,
      glueStk_aux, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
      update_glueStk_aux, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        flip bind (dispatchTM h1 h2).step
          (some (glueCfg h1 h2 (some (.inr (.inr .moveFalse))) [] (b :: tl) h2.tm.k₁ (acc.map h2.outputAlphabet.invFun))) =
        some (glueCfg h1 h2 (some (.inr (.inr .moveFalse))) [] tl h2.tm.k₁ ((b :: acc).map h2.outputAlphabet.invFun)) := by
      dsimp only [flip, bind, Option.bind]
      simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux, glueStk_aux, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, List.map_cons,
        update_glueStk_aux, glueStk_inr_inl, update_glueStk_inr_inl]
      rfl
    rw [hstep]
    have hih := ih (b :: acc)
    simpa [List.reverse_cons, List.append_assoc] using hih

lemma revTrue_loop (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (xs acc : List Bool) :
    (flip bind (dispatchTM h1 h2).step)^[xs.length + 1]
      (some (glueCfg h1 h2 (some (.inr (.inr .revTrue))) (xs.map h1.outputAlphabet.invFun) acc h2.tm.k₀ [])) =
    some (glueCfg h1 h2 (some (.inr (.inr .moveTrue))) [] (xs.reverse ++ acc) h2.tm.k₀ []) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    dsimp only [flip, bind, Option.bind]
    simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux,
      glueStk_inl_k1, List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none,
      Bool.cond_false, List.tail_nil, update_glueStk_inl, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        flip bind (dispatchTM h1 h2).step
          (some (glueCfg h1 h2 (some (.inr (.inr .revTrue))) ((b :: tl).map h1.outputAlphabet.invFun) acc h2.tm.k₀ [])) =
        some (glueCfg h1 h2 (some (.inr (.inr .revTrue))) (tl.map h1.outputAlphabet.invFun) (b :: acc) h2.tm.k₀ []) := by
      have hr : h1.outputAlphabet (h1.outputAlphabet.invFun b) = b :=
        h1.outputAlphabet.right_inv b
      dsimp only [flip, bind, Option.bind]
      simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux, glueStk_inl_k1, List.map_cons,
        List.head?_cons, Option.map_some, hr, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, update_glueStk_inl, glueStk_aux,
        update_glueStk_aux]
      rfl
    rw [hstep]
    have hih := ih (b :: acc)
    simpa [List.reverse_cons, List.append_assoc] using hih

lemma moveTrue_loop (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (ys acc : List Bool) :
    (flip bind (dispatchTM h1 h2).step)^[ys.length + 1]
      (some (glueCfg h1 h2 (some (.inr (.inr .moveTrue))) [] ys h2.tm.k₀ (acc.map h2.inputAlphabet.invFun))) =
    some (glueCfg h1 h2 (some (.inr (.inl h2.tm.main))) [] [] h2.tm.k₀ ((ys.reverse ++ acc).map h2.inputAlphabet.invFun)) := by
  induction ys generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    dsimp only [flip, bind, Option.bind]
    simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux,
      glueStk_aux, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
      update_glueStk_aux, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        flip bind (dispatchTM h1 h2).step
          (some (glueCfg h1 h2 (some (.inr (.inr .moveTrue))) [] (b :: tl) h2.tm.k₀ (acc.map h2.inputAlphabet.invFun))) =
        some (glueCfg h1 h2 (some (.inr (.inr .moveTrue))) [] tl h2.tm.k₀ ((b :: acc).map h2.inputAlphabet.invFun)) := by
      dsimp only [flip, bind, Option.bind]
      simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux, glueStk_aux, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, List.map_cons,
        update_glueStk_aux, glueStk_inr_inl, update_glueStk_inr_inl]
      rfl
    rw [hstep]
    have hih := ih (b :: acc)
    simpa [List.reverse_cons, List.append_assoc] using hih

lemma embedCfg1_init (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (s : List Bool) :
    embedCfg1 h1 h2 (initList h1.tm (s.map h1.inputAlphabet.invFun)) =
      initList (dispatchTM h1 h2) (s.map h1.inputAlphabet.invFun) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  refine cfg_ext (by simp [embedCfg1, initList]) rfl ?_
  funext k
  cases k with
  | inl k1 =>
    by_cases hk : k1 = h1.tm.k₀
    · subst hk; simp [embedCfg1, embedStk1, initList]
    · simp [embedCfg1, embedStk1, initList, hk,
        show (Sum.inl k1 : DK h1 h2) ≠ Sum.inl h1.tm.k₀ by intro he; exact hk (Sum.inl.inj he)]
  | inr k2 => cases k2 <;> simp [embedCfg1, embedStk1, initList]

lemma embedCfg1_halt (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (out : List Bool) (k2 : h2.tm.K) :
    embedCfg1 h1 h2 (haltList h1.tm (out.map h1.outputAlphabet.invFun)) =
      glueCfg h1 h2 (some (.inr (.inr .head))) (out.map h1.outputAlphabet.invFun) [] k2 [] := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  refine cfg_ext (by simp [embedCfg1, haltList, glueCfg]) rfl ?_
  funext k
  cases k with
  | inl k1 =>
    by_cases hk : k1 = h1.tm.k₁
    · subst hk; simp [embedCfg1, embedStk1, haltList, glueCfg, glueStk]
    · simp [embedCfg1, embedStk1, haltList, glueCfg, glueStk, hk]
  | inr k2' =>
    cases k2' with
    | inl k2'' =>
      by_cases hk : k2'' = k2
      · subst hk; simp [embedCfg1, embedStk1, glueCfg, glueStk]
      · simp [embedCfg1, embedStk1, glueCfg, glueStk, hk]
    | inr u => cases u; rfl

lemma glueCfg_halt (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (out : List Bool) :
    glueCfg h1 h2 none [] [] h2.tm.k₁ (out.map h2.outputAlphabet.invFun) =
      haltList (dispatchTM h1 h2) (out.map h2.outputAlphabet.invFun) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  refine cfg_ext rfl rfl ?_
  funext k
  cases k with
  | inl k1 =>
    by_cases hk : k1 = h1.tm.k₁
    · subst hk; simp [haltList, glueCfg, glueStk]
    · simp [haltList, glueCfg, glueStk, hk]
  | inr k2 =>
    cases k2 with
    | inl k2' =>
      by_cases hk : k2' = h2.tm.k₁
      · subst hk; simp [haltList, glueCfg, glueStk]
      · simp [haltList, glueCfg, glueStk, hk,
          show (Sum.inr (Sum.inl k2') : DK h1 h2) ≠ Sum.inr (Sum.inl h2.tm.k₁) by intro he; exact hk (Sum.inl.inj (Sum.inr.inj he))]
    | inr u => cases u; simp [haltList, glueCfg, glueStk]

lemma glueCfg_init2 (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (inp : List Bool) :
    glueCfg h1 h2 (some (.inr (.inl h2.tm.main))) [] [] h2.tm.k₀ (inp.map h2.inputAlphabet.invFun) =
      embedCfg2 h1 h2 (initList h2.tm (inp.map h2.inputAlphabet.invFun)) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  refine cfg_ext (by simp [embedCfg2, initList, glueCfg]) rfl ?_
  funext k
  cases k with
  | inl k1 =>
    by_cases hk : k1 = h1.tm.k₁
    · subst hk; simp [embedCfg2, embedStk2, glueCfg, glueStk]
    · simp [embedCfg2, embedStk2, glueCfg, glueStk, hk]
  | inr k2 =>
    cases k2 with
    | inl k2' =>
      by_cases hk : k2' = h2.tm.k₀
      · subst hk; simp [embedCfg2, embedStk2, initList, glueCfg, glueStk]
      · simp [embedCfg2, embedStk2, initList, glueCfg, glueStk, hk]
    | inr u => cases u; rfl

lemma embedCfg2_halt (h1 : TM2ComputableInPolyTime id id norm) (h2 : TM2ComputableInPolyTime id id step)
    (out : List Bool) :
    embedCfg2 h1 h2 (haltList h2.tm (out.map h2.outputAlphabet.invFun)) =
      haltList (dispatchTM h1 h2) (out.map h2.outputAlphabet.invFun) := by
  let := h1.tm.kDecidableEq
  let := h2.tm.kDecidableEq
  refine cfg_ext (by simp [embedCfg2, haltList]) rfl ?_
  funext k
  cases k with
  | inl k1 => simp [embedCfg2, embedStk2, haltList]
  | inr k2 =>
    cases k2 with
    | inl k2' =>
      by_cases hk : k2' = h2.tm.k₁
      · subst hk; simp [embedCfg2, embedStk2, haltList]
      · simp [embedCfg2, embedStk2, haltList, hk,
          show (Sum.inr (Sum.inl k2') : DK h1 h2) ≠ Sum.inr (Sum.inl h2.tm.k₁) by intro he; exact hk (Sum.inl.inj (Sum.inr.inj he))]
    | inr u => cases u; simp [embedCfg2, embedStk2, haltList]

noncomputable def dispatchPoly (h1 : TM2ComputableInPolyTime id id norm)
    (h2 : TM2ComputableInPolyTime id id step) : Polynomial ℕ :=
  let B : Polynomial ℕ := Polynomial.X + Polynomial.C (tmPushBound h1.tm) * h1.time
  h1.time + Polynomial.C 3 + Polynomial.C 2 * B + h2.time.comp B

noncomputable def dispatchComputable (h1 : TM2ComputableInPolyTime id id norm)
    (h2 : TM2ComputableInPolyTime id id step) :
    TM2ComputableInPolyTime id id
      (fun s : List Bool =>
        match norm s with
        | false :: rest => rest
        | true :: rest => step rest
        | [] => []) where
  tm := dispatchTM h1 h2
  inputAlphabet := h1.inputAlphabet
  outputAlphabet := h2.outputAlphabet
  time := dispatchPoly h1 h2
  outputsFun s := by
    have hout1 := h1.outputsFun s
    let t1 : ℕ := hout1.steps
    have ht1_eval : (flip bind h1.tm.step)^[t1] (some (initList h1.tm (s.map h1.inputAlphabet.invFun))) =
        some (haltList h1.tm ((norm s).map h1.outputAlphabet.invFun)) := hout1.evals_in_steps
    have ht1_le : t1 ≤ h1.time.eval s.length := hout1.steps_le_m
    have hsim1 := sim1_iterate h1 h2 t1
      (initList h1.tm (s.map h1.inputAlphabet.invFun))
      (haltList h1.tm ((norm s).map h1.outputAlphabet.invFun))
      ht1_eval
    rw [embedCfg1_init h1 h2 s] at hsim1
    have hlen_norm : (norm s).length ≤ s.length + tmPushBound h1.tm * h1.time.eval s.length := by
      have hstk := iterate_step_stk_length_le h1.tm t1
        (initList h1.tm (s.map h1.inputAlphabet.invFun))
        (haltList h1.tm ((norm s).map h1.outputAlphabet.invFun))
        ht1_eval h1.tm.k₁
      have hinit_le : ((initList h1.tm (s.map h1.inputAlphabet.invFun)).stk h1.tm.k₁).length ≤ s.length := by
        simpa using initList_stk_length_le h1.tm (s.map h1.inputAlphabet.invFun) h1.tm.k₁
      have hhalt_eq : ((haltList h1.tm ((norm s).map h1.outputAlphabet.invFun)).stk h1.tm.k₁).length = (norm s).length := by
        let := h1.tm.kDecidableEq
        simp [haltList]
      rw [hhalt_eq] at hstk
      have hmul : tmPushBound h1.tm * t1 ≤ tmPushBound h1.tm * h1.time.eval s.length :=
        Nat.mul_le_mul_left _ ht1_le
      omega
    have hB_eval :
        (Polynomial.X + Polynomial.C (tmPushBound h1.tm) * h1.time).eval s.length =
          s.length + tmPushBound h1.tm * h1.time.eval s.length := by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    have hpoly_eval :
        (dispatchPoly h1 h2).eval s.length =
          h1.time.eval s.length + 3 + 2 * (s.length + tmPushBound h1.tm * h1.time.eval s.length) +
            h2.time.eval (s.length + tmPushBound h1.tm * h1.time.eval s.length) := by
      simp only [dispatchPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, hB_eval]
    cases hns : norm s with
    | nil =>
      rw [hns] at hsim1
      rw [embedCfg1_halt h1 h2 [] h2.tm.k₁] at hsim1
      have hstep0 :
          flip bind (dispatchTM h1 h2).step
            (some (glueCfg h1 h2 (some (.inr (.inr .head))) ([].map h1.outputAlphabet.invFun) [] h2.tm.k₁ [])) =
          some (haltList (dispatchTM h1 h2) ([].map h2.outputAlphabet.invFun)) := by
        dsimp only [flip, bind, Option.bind]
        simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux,
          glueStk_inl_k1, List.map_nil, List.head?_nil, Option.map_none, Option.isNone_none,
          Bool.cond_true, List.tail_nil, update_glueStk_inl]
        have hh := glueCfg_halt h1 h2 []
        simp only [List.map_nil] at hh
        exact congrArg some hh
      refine ⟨⟨1 + t1, ?_⟩, ?_⟩
      · change (flip bind (dispatchTM h1 h2).step)^[1 + t1]
            (some (initList (dispatchTM h1 h2) (s.map h1.inputAlphabet.invFun))) =
          some (haltList (dispatchTM h1 h2) ([].map h2.outputAlphabet.invFun))
        rw [Function.iterate_add_apply (m := 1), hsim1, Function.iterate_one]
        exact hstep0
      · dsimp only [id]
        rw [hpoly_eval]
        omega
    | cons b rest =>
      cases b with
      | false =>
        rw [hns] at hsim1 hlen_norm
        rw [embedCfg1_halt h1 h2 (false :: rest) h2.tm.k₁] at hsim1
        have hstep0 :
            flip bind (dispatchTM h1 h2).step
              (some (glueCfg h1 h2 (some (.inr (.inr .head))) ((false :: rest).map h1.outputAlphabet.invFun) [] h2.tm.k₁ [])) =
            some (glueCfg h1 h2 (some (.inr (.inr .revFalse))) (rest.map h1.outputAlphabet.invFun) [] h2.tm.k₁ []) := by
          have hr : h1.outputAlphabet (h1.outputAlphabet.invFun false) = false :=
            h1.outputAlphabet.right_inv false
          dsimp only [flip, bind, Option.bind]
          simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux,
            glueStk_inl_k1, List.map_cons, List.head?_cons, Option.map_some, hr,
            Option.isNone_some, Option.getD_some, Bool.cond_false, List.tail_cons, update_glueStk_inl]
          rfl
        have hrev := revFalse_loop h1 h2 rest []
        simp only [List.append_nil] at hrev
        have hmov := moveFalse_loop h1 h2 rest.reverse []
        simp only [List.reverse_reverse, List.append_nil, List.map_nil, List.length_reverse] at hmov
        rw [glueCfg_halt h1 h2 rest] at hmov
        refine ⟨⟨(rest.length + 1) + ((rest.length + 1) + (1 + t1)), ?_⟩, ?_⟩
        · change (flip bind (dispatchTM h1 h2).step)^[(rest.length + 1) + ((rest.length + 1) + (1 + t1))]
              (some (initList (dispatchTM h1 h2) (s.map h1.inputAlphabet.invFun))) =
            some (haltList (dispatchTM h1 h2) (rest.map h2.outputAlphabet.invFun))
          rw [Function.iterate_add_apply (m := rest.length + 1),
              Function.iterate_add_apply (m := rest.length + 1),
              Function.iterate_add_apply (m := 1),
              hsim1, Function.iterate_one, hstep0, hrev]
          exact hmov
        · dsimp only [id]
          rw [hpoly_eval]
          simp only [List.length_cons] at hlen_norm
          omega
      | true =>
        rw [hns] at hsim1 hlen_norm
        rw [embedCfg1_halt h1 h2 (true :: rest) h2.tm.k₀] at hsim1
        have hstep0 :
            flip bind (dispatchTM h1 h2).step
              (some (glueCfg h1 h2 (some (.inr (.inr .head))) ((true :: rest).map h1.outputAlphabet.invFun) [] h2.tm.k₀ [])) =
            some (glueCfg h1 h2 (some (.inr (.inr .revTrue))) (rest.map h1.outputAlphabet.invFun) [] h2.tm.k₀ []) := by
          have hr : h1.outputAlphabet (h1.outputAlphabet.invFun true) = true :=
            h1.outputAlphabet.right_inv true
          dsimp only [flip, bind, Option.bind]
          simp only [FinTM2.step, TM2.step, prog, glueCfg, TM2.stepAux,
            glueStk_inl_k1, List.map_cons, List.head?_cons, Option.map_some, hr,
            Option.isNone_some, Option.getD_some, Bool.cond_false, Bool.cond_true, List.tail_cons,
            update_glueStk_inl]
          rfl
        have hrev := revTrue_loop h1 h2 rest []
        simp only [List.append_nil] at hrev
        have hmov := moveTrue_loop h1 h2 rest.reverse []
        simp only [List.reverse_reverse, List.append_nil, List.map_nil, List.length_reverse] at hmov
        rw [glueCfg_init2 h1 h2 rest] at hmov
        have hout2 := h2.outputsFun rest
        let t2 : ℕ := hout2.steps
        have hsim2 := sim2_iterate h1 h2 t2
          (initList h2.tm (rest.map h2.inputAlphabet.invFun))
          (haltList h2.tm ((step rest).map h2.outputAlphabet.invFun))
          hout2.evals_in_steps
        rw [embedCfg2_halt h1 h2 (step rest)] at hsim2
        refine ⟨⟨t2 + ((rest.length + 1) + ((rest.length + 1) + (1 + t1))), ?_⟩, ?_⟩
        · change (flip bind (dispatchTM h1 h2).step)^[t2 + ((rest.length + 1) + ((rest.length + 1) + (1 + t1)))]
              (some (initList (dispatchTM h1 h2) (s.map h1.inputAlphabet.invFun))) =
            some (haltList (dispatchTM h1 h2) ((step rest).map h2.outputAlphabet.invFun))
          rw [Function.iterate_add_apply (m := t2),
              Function.iterate_add_apply (m := rest.length + 1),
              Function.iterate_add_apply (m := rest.length + 1),
              Function.iterate_add_apply (m := 1),
              hsim1, Function.iterate_one, hstep0, hrev, hmov]
          exact hsim2
        · dsimp only [id]
          rw [hpoly_eval]
          simp only [List.length_cons] at hlen_norm
          have hrest_le : rest.length ≤ s.length + tmPushBound h1.tm * h1.time.eval s.length := by omega
          have h2le : t2 ≤ h2.time.eval (s.length + tmPushBound h1.tm * h1.time.eval s.length) :=
            le_trans hout2.steps_le_m (poly_eval_mono h2.time hrest_le)
          omega

end DispatchMachine

end

end OMA.P_mo_403860_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1.H3 := by
  rintro norm step ⟨h1⟩ ⟨h2⟩
  exact ⟨OMA.P_mo_403860_R1_H2_R1_H3.dispatchComputable h1 h2⟩
