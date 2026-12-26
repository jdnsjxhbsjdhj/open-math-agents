import OMAReductions.R_mo_361935_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Polynomial-Time Composition Closure for `Turing.TM2ComputableInPolyTime` on `List Glyph`

Proves `OMA.R_mo_361935_R1_H2_R1.H3`: if `f` and `g` on `List Glyph` are both in `TuringInFP`,
then `g ∘ f` is in `TuringInFP`.

Construction: combine the two `FinTM2` machines `M1` and `M2` onto disjoint stacks
`M1.K ⊕ M2.K ⊕ Unit`, run `M1` with `halt` redirected to a two-pass stack transfer through
the `Unit` scratch stack (reversing `M1.k₁` onto `scratch` and then reversing `scratch` onto
`M2.k₀` in original order), and then execute `M2`. Output length of `M1` is bounded by
`n + C * p1(n)` where `C` is the maximum number of pushes in any single `M1` statement,
giving an explicit polynomial time bound `p1 + 2*(X + C*p1) + 2 + p2.comp (X + C*p1)`.
-/

open OMA.S_mo_361935 Turing StateTransition

namespace OMA.P_mo_361935_R1_H2_R1_H3

private def stmtMaxPush {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPush q
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q1 q2 => max (stmtMaxPush q1) (stmtMaxPush q2)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPush]
      have h := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h
        omega
      · simp only [Function.update_of_ne hk] at h
        omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPush] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPush]
      have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h
        omega
      · simp only [Function.update_of_ne hk] at h
        exact h
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPush] using ih (f v) S
  | branch f q1 q2 ih1 ih2 =>
      simp only [TM2.stepAux, stmtMaxPush]
      cases f v
      · simp only [Bool.cond_false]
        exact le_trans (ih2 v S) (Nat.add_le_add_left (le_max_right _ _) _)
      · simp only [Bool.cond_true]
        exact le_trans (ih1 v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
      simp [TM2.stepAux, stmtMaxPush]
  | halt =>
      simp [TM2.stepAux, stmtMaxPush]

private def maxPush (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup (fun l : M.Λ => stmtMaxPush (M.m l))

private lemma step_stk_length_le (M : FinTM2) (c c' : M.Cfg) (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush M := by
  cases c with
  | mk l v S =>
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
          simp only [FinTM2.step, TM2.step] at h
          cases h
          letI := M.ΛFin
          have hsup : stmtMaxPush (M.m l) ≤ maxPush M :=
            Finset.le_sup (f := fun x : M.Λ => stmtMaxPush (M.m x)) (Finset.mem_univ l)
          exact le_trans (stepAux_stk_length_le (M.m l) v S k) (Nat.add_le_add_left hsup _)

private lemma iterate_succ_some {α : Type*} (step : α → Option α) (n : ℕ) (a : α) :
    (flip bind step)^[n + 1] (some a) = (flip bind step)^[n] (step a) := by
  rw [Function.iterate_succ_apply]
  rfl

private lemma iterate_one_some {α : Type*} (step : α → Option α) (a : α) :
    (flip bind step)^[1] (some a) = step a := rfl

private lemma iterate_none {α : Type*} (step : α → Option α) (m : ℕ) :
    (flip bind step)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_stk_length_le (M : FinTM2) (n : ℕ) (c c' : M.Cfg)
    (h : (flip bind M.step)^[n] (some c) = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush M * n := by
  induction n generalizing c with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h
      simp
  | succ n ih =>
      rw [iterate_succ_some] at h
      cases hs : M.step c with
      | none =>
          rw [hs, iterate_none] at h
          cases h
      | some c1 =>
          rw [hs] at h
          have h1 := step_stk_length_le M c c1 hs k
          have h2 := ih c1 h
          calc (c'.stk k).length ≤ (c1.stk k).length + maxPush M * n := h2
            _ ≤ ((c.stk k).length + maxPush M) + maxPush M * n := Nat.add_le_add_right h1 _
            _ = (c.stk k).length + maxPush M * (n + 1) := by ring

private def compΓ (M1 M2 : FinTM2) : M1.K ⊕ M2.K ⊕ Unit → Type
  | Sum.inl k => M1.Γ k
  | Sum.inr (Sum.inl k) => M2.Γ k
  | Sum.inr (Sum.inr ()) => Glyph

private def mkStk (M1 M2 : FinTM2)
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (scr : List Glyph) :
    ∀ k : M1.K ⊕ M2.K ⊕ Unit, List (compΓ M1 M2 k)
  | Sum.inl k => S1 k
  | Sum.inr (Sum.inl k) => S2 k
  | Sum.inr (Sum.inr ()) => scr

private lemma update_mkStk_inl (M1 M2 : FinTM2)
    {dec : DecidableEq (M1.K ⊕ M2.K ⊕ Unit)}
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (scr : List Glyph)
    (k : M1.K) (v : List (M1.Γ k)) :
    @Function.update _ _ dec (mkStk M1 M2 S1 S2 scr) (Sum.inl k) v =
      mkStk M1 M2 (@Function.update _ _ M1.kDecidableEq S1 k v) S2 scr := by
  funext x
  simp only [Function.update]
  cases x with
  | inl k' =>
      dsimp only [mkStk, Function.update]
      cases dec (Sum.inl k') (Sum.inl k) with
      | isTrue h =>
          have hk := Sum.inl.inj h
          subst hk
          cases M1.kDecidableEq k' k' with
          | isTrue _ => rfl
          | isFalse hn => exact absurd rfl hn
      | isFalse h =>
          cases M1.kDecidableEq k' k with
          | isTrue heq => exact absurd (congrArg Sum.inl heq) h
          | isFalse _ => rfl
  | inr y =>
      cases y with
      | inl k' =>
          dsimp only [mkStk]
          cases dec (Sum.inr (Sum.inl k')) (Sum.inl k) with
          | isTrue h => cases h
          | isFalse _ => rfl
      | inr u =>
          cases u
          dsimp only [mkStk]
          cases dec (Sum.inr (Sum.inr ())) (Sum.inl k) with
          | isTrue h => cases h
          | isFalse _ => rfl

private lemma update_mkStk_inr_inl (M1 M2 : FinTM2)
    {dec : DecidableEq (M1.K ⊕ M2.K ⊕ Unit)}
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (scr : List Glyph)
    (k : M2.K) (v : List (M2.Γ k)) :
    @Function.update _ _ dec (mkStk M1 M2 S1 S2 scr) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (@Function.update _ _ M2.kDecidableEq S2 k v) scr := by
  funext x
  simp only [Function.update]
  cases x with
  | inl k' =>
      dsimp only [mkStk]
      cases dec (Sum.inl k') (Sum.inr (Sum.inl k)) with
      | isTrue h => cases h
      | isFalse _ => rfl
  | inr y =>
      cases y with
      | inl k' =>
          dsimp only [mkStk, Function.update]
          cases dec (Sum.inr (Sum.inl k')) (Sum.inr (Sum.inl k)) with
          | isTrue h =>
              have hk := Sum.inl.inj (Sum.inr.inj h)
              subst hk
              cases M2.kDecidableEq k' k' with
              | isTrue _ => rfl
              | isFalse hn => exact absurd rfl hn
          | isFalse h =>
              cases M2.kDecidableEq k' k with
              | isTrue heq => exact absurd (congrArg (fun z => (Sum.inr (Sum.inl z) : M1.K ⊕ M2.K ⊕ Unit)) heq) h
              | isFalse _ => rfl
      | inr u =>
          cases u
          dsimp only [mkStk]
          cases dec (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl k)) with
          | isTrue h => cases h
          | isFalse _ => rfl

private lemma update_mkStk_scr (M1 M2 : FinTM2)
    {dec : DecidableEq (M1.K ⊕ M2.K ⊕ Unit)}
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (scr v : List Glyph) :
    @Function.update _ _ dec (mkStk M1 M2 S1 S2 scr) (Sum.inr (Sum.inr ())) v =
      mkStk M1 M2 S1 S2 v := by
  funext x
  simp only [Function.update]
  cases x with
  | inl k' =>
      dsimp only [mkStk]
      cases dec (Sum.inl k') (Sum.inr (Sum.inr ())) with
      | isTrue h => cases h
      | isFalse _ => rfl
  | inr y =>
      cases y with
      | inl k' =>
          dsimp only [mkStk]
          cases dec (Sum.inr (Sum.inl k')) (Sum.inr (Sum.inr ())) with
          | isTrue h => cases h
          | isFalse _ => rfl
      | inr u =>
          cases u
          dsimp only [mkStk]
          cases dec (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) with
          | isTrue _ => rfl
          | isFalse hn => exact absurd rfl hn

private def liftStmt1 (M1 M2 : FinTM2) :
    TM2.Stmt M1.Γ M1.Λ M1.σ →
      TM2.Stmt (compΓ M1 M2) (M1.Λ ⊕ M2.Λ ⊕ Fin 2) (M1.σ × M2.σ × Option Glyph)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftStmt1 M1 M2 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2.1, v.2.2)) (liftStmt1 M1 M2 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2.1, v.2.2)) (liftStmt1 M1 M2 q)
  | .load f q => .load (fun v => (f v.1, v.2.1, v.2.2)) (liftStmt1 M1 M2 q)
  | .branch f q1 q2 => .branch (fun v => f v.1) (liftStmt1 M1 M2 q1) (liftStmt1 M1 M2 q2)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr 0))

private def liftStmt2 (M1 M2 : FinTM2) :
    TM2.Stmt M2.Γ M2.Λ M2.σ →
      TM2.Stmt (compΓ M1 M2) (M1.Λ ⊕ M2.Λ ⊕ Fin 2) (M1.σ × M2.σ × Option Glyph)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftStmt2 M1 M2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmt2 M1 M2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmt2 M1 M2 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftStmt2 M1 M2 q)
  | .branch f q1 q2 => .branch (fun v => f v.2.1) (liftStmt2 M1 M2 q1) (liftStmt2 M1 M2 q2)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

private def glyphFintype : Fintype Glyph :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with | 0 => .zero | 1 => .one | 2 => .coordSep | _ => .wordSep
      invFun := fun g => match g with | .zero => 0 | .one => 1 | .coordSep => 2 | .wordSep => 3
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun g => by cases g <;> rfl }

private def compTM (M1 M2 : FinTM2)
    (e1out : M1.Γ M1.k₁ ≃ Glyph) (e2in : M2.Γ M2.k₀ ≃ Glyph) : FinTM2 where
  K := M1.K ⊕ M2.K ⊕ Unit
  kDecidableEq :=
    letI := M1.kDecidableEq
    letI := M2.kDecidableEq
    inferInstance
  kFin :=
    letI := M1.kFin
    letI := M2.kFin
    inferInstance
  k₀ := Sum.inl M1.k₀
  k₁ := Sum.inr (Sum.inl M2.k₁)
  Γ := compΓ M1 M2
  Λ := M1.Λ ⊕ M2.Λ ⊕ Fin 2
  main := Sum.inl M1.main
  ΛFin :=
    letI := M1.ΛFin
    letI := M2.ΛFin
    inferInstance
  σ := M1.σ × M2.σ × Option Glyph
  initialState := (M1.initialState, M2.initialState, none)
  σFin :=
    letI := M1.σFin
    letI := M2.σFin
    letI := glyphFintype
    inferInstance
  Γk₀Fin := M1.Γk₀Fin
  m l :=
    match l with
    | Sum.inl l1 => liftStmt1 M1 M2 (M1.m l1)
    | Sum.inr (Sum.inl l2) => liftStmt2 M1 M2 (M2.m l2)
    | Sum.inr (Sum.inr 0) =>
        .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1out))
          (.branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD Glyph.zero)
              (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr 0)))))
            (.goto (fun _ => Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inr 1) =>
        .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o))
          (.branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2in.invFun (v.2.2.getD Glyph.zero))
              (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr 1)))))
            (.goto (fun _ => Sum.inr (Sum.inl M2.main))))

private lemma stepAux_liftStmt1 (M1 M2 : FinTM2)
    {dec : DecidableEq (M1.K ⊕ M2.K ⊕ Unit)}
    (q : TM2.Stmt M1.Γ M1.Λ M1.σ)
    (v1 : M1.σ) (v2 : M2.σ) (og : Option Glyph)
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (scr : List Glyph) :
    @TM2.stepAux _ _ _ _ dec (liftStmt1 M1 M2 q) (v1, v2, og) (mkStk M1 M2 S1 S2 scr) =
      let res := @TM2.stepAux _ _ _ _ M1.kDecidableEq q v1 S1
      ⟨match res.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inr 0)),
       (res.var, v2, og),
       mkStk M1 M2 res.stk S2 scr⟩ := by
  induction q generalizing v1 S1 with
  | push k f q ih =>
      simp only [liftStmt1, TM2.stepAux, mkStk]
      exact (congrArg (@TM2.stepAux _ _ _ _ dec (liftStmt1 M1 M2 q) (v1, v2, og))
        (update_mkStk_inl M1 M2 (dec := dec) S1 S2 scr k (f v1 :: S1 k))).trans
        (ih v1 (@Function.update _ _ M1.kDecidableEq S1 k (f v1 :: S1 k)))
  | peek k f q ih =>
      simp only [liftStmt1, TM2.stepAux, mkStk]
      exact ih (f v1 (S1 k).head?) S1
  | pop k f q ih =>
      simp only [liftStmt1, TM2.stepAux, mkStk]
      exact (congrArg (@TM2.stepAux _ _ _ _ dec (liftStmt1 M1 M2 q) (f v1 (S1 k).head?, v2, og))
        (update_mkStk_inl M1 M2 (dec := dec) S1 S2 scr k (S1 k).tail)).trans
        (ih (f v1 (S1 k).head?) (@Function.update _ _ M1.kDecidableEq S1 k (S1 k).tail))
  | load f q ih =>
      simp only [liftStmt1, TM2.stepAux]
      exact ih (f v1) S1
  | branch f q1 q2 ih1 ih2 =>
      simp only [liftStmt1, TM2.stepAux]
      cases f v1
      · simp only [Bool.cond_false]; exact ih2 v1 S1
      · simp only [Bool.cond_true]; exact ih1 v1 S1
  | goto f =>
      simp [liftStmt1, TM2.stepAux]
  | halt =>
      simp [liftStmt1, TM2.stepAux]

private lemma stepAux_liftStmt2 (M1 M2 : FinTM2)
    {dec : DecidableEq (M1.K ⊕ M2.K ⊕ Unit)}
    (q : TM2.Stmt M2.Γ M2.Λ M2.σ)
    (v1 : M1.σ) (v2 : M2.σ) (og : Option Glyph)
    (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (scr : List Glyph) :
    @TM2.stepAux _ _ _ _ dec (liftStmt2 M1 M2 q) (v1, v2, og) (mkStk M1 M2 S1 S2 scr) =
      let res := @TM2.stepAux _ _ _ _ M2.kDecidableEq q v2 S2
      ⟨res.l.map (fun l => Sum.inr (Sum.inl l)),
       (v1, res.var, og),
       mkStk M1 M2 S1 res.stk scr⟩ := by
  induction q generalizing v2 S2 with
  | push k f q ih =>
      simp only [liftStmt2, TM2.stepAux, mkStk]
      exact (congrArg (@TM2.stepAux _ _ _ _ dec (liftStmt2 M1 M2 q) (v1, v2, og))
        (update_mkStk_inr_inl M1 M2 (dec := dec) S1 S2 scr k (f v2 :: S2 k))).trans
        (ih v2 (@Function.update _ _ M2.kDecidableEq S2 k (f v2 :: S2 k)))
  | peek k f q ih =>
      simp only [liftStmt2, TM2.stepAux, mkStk]
      exact ih (f v2 (S2 k).head?) S2
  | pop k f q ih =>
      simp only [liftStmt2, TM2.stepAux, mkStk]
      exact (congrArg (@TM2.stepAux _ _ _ _ dec (liftStmt2 M1 M2 q) (v1, f v2 (S2 k).head?, og))
        (update_mkStk_inr_inl M1 M2 (dec := dec) S1 S2 scr k (S2 k).tail)).trans
        (ih (f v2 (S2 k).head?) (@Function.update _ _ M2.kDecidableEq S2 k (S2 k).tail))
  | load f q ih =>
      simp only [liftStmt2, TM2.stepAux]
      exact ih (f v2) S2
  | branch f q1 q2 ih1 ih2 =>
      simp only [liftStmt2, TM2.stepAux]
      cases f v2
      · simp only [Bool.cond_false]; exact ih2 v2 S2
      · simp only [Bool.cond_true]; exact ih1 v2 S2
  | goto f =>
      simp [liftStmt2, TM2.stepAux]
  | halt =>
      simp [liftStmt2, TM2.stepAux]

private lemma sim1_steps (M1 M2 : FinTM2)
    (e1out : M1.Γ M1.k₁ ≃ Glyph) (e2in : M2.Γ M2.k₀ ≃ Glyph)
    (n : ℕ) (c1 c1' : M1.Cfg)
    (S2 : ∀ k, List (M2.Γ k)) (scr : List Glyph)
    (h : (flip bind M1.step)^[n] (some c1) = some c1') :
    let M := compTM M1 M2 e1out e2in
    let emb : M1.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inr 0)),
       (c.var, M2.initialState, none),
       mkStk M1 M2 c.stk S2 scr⟩
    (flip bind M.step)^[n] (some (emb c1)) = some (emb c1') := by
  intro M emb
  induction n generalizing c1 with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
      exact congrArg emb h
  | succ n ih =>
      rw [iterate_succ_some] at h ⊢
      cases hc1 : M1.step c1 with
      | none =>
          rw [hc1, iterate_none] at h
          cases h
      | some cMid =>
          rw [hc1] at h
          cases c1 with
          | mk l1 v1 S1 =>
              cases l1 with
              | none => simp [FinTM2.step, TM2.step] at hc1
              | some l1 =>
                  simp only [FinTM2.step, TM2.step] at hc1
                  cases hc1
                  have hstepM : M.step (emb ⟨some l1, v1, S1⟩) =
                      some (emb (TM2.stepAux (M1.m l1) v1 S1)) := by
                    simp only [emb, M, compTM, FinTM2.step, TM2.step]
                    exact congrArg some (stepAux_liftStmt1 M1 M2 (M1.m l1) v1 M2.initialState none S1 S2 scr)
                  rw [hstepM]
                  exact ih _ h

private lemma sim2_steps (M1 M2 : FinTM2)
    (e1out : M1.Γ M1.k₁ ≃ Glyph) (e2in : M2.Γ M2.k₀ ≃ Glyph)
    (n : ℕ) (c2 c2' : M2.Cfg)
    (S1 : ∀ k, List (M1.Γ k)) (scr : List Glyph)
    (h : (flip bind M2.step)^[n] (some c2) = some c2') :
    let M := compTM M1 M2 e1out e2in
    let emb : M2.Cfg → M.Cfg := fun c =>
      ⟨c.l.map (fun l => Sum.inr (Sum.inl l)),
       (M1.initialState, c.var, none),
       mkStk M1 M2 S1 c.stk scr⟩
    (flip bind M.step)^[n] (some (emb c2)) = some (emb c2') := by
  intro M emb
  induction n generalizing c2 with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
      exact congrArg emb h
  | succ n ih =>
      rw [iterate_succ_some] at h ⊢
      cases hc2 : M2.step c2 with
      | none =>
          rw [hc2, iterate_none] at h
          cases h
      | some cMid =>
          rw [hc2] at h
          cases c2 with
          | mk l2 v2 S2 =>
              cases l2 with
              | none => simp [FinTM2.step, TM2.step] at hc2
              | some l2 =>
                  simp only [FinTM2.step, TM2.step] at hc2
                  cases hc2
                  have hstepM : M.step (emb ⟨some l2, v2, S2⟩) =
                      some (emb (TM2.stepAux (M2.m l2) v2 S2)) := by
                    simp only [emb, M, compTM, FinTM2.step, TM2.step]
                    exact congrArg some (stepAux_liftStmt2 M1 M2 (M2.m l2) M1.initialState v2 none S1 S2 scr)
                  rw [hstepM]
                  exact ih _ h

private lemma rev1_steps (M1 M2 : FinTM2)
    (e1out : M1.Γ M1.k₁ ≃ Glyph) (e2in : M2.Γ M2.k₀ ≃ Glyph)
    (xs : List (M1.Γ M1.k₁)) (acc : List Glyph) :
    letI := M1.kDecidableEq
    let M := compTM M1 M2 e1out e2in
    let mkC : List (M1.Γ M1.k₁) → List Glyph → Option (M1.Λ ⊕ M2.Λ ⊕ Fin 2) → M.Cfg :=
      fun s scr lbl =>
        ⟨lbl, (M1.initialState, M2.initialState, none),
         mkStk M1 M2 (fun k => if h : k = M1.k₁ then h ▸ s else []) (fun _ => []) scr⟩
    (flip bind M.step)^[xs.length + 1] (some (mkC xs acc (some (Sum.inr (Sum.inr 0))))) =
      some (mkC [] (xs.reverse.map e1out ++ acc) (some (Sum.inr (Sum.inr 1)))) := by
  letI := M1.kDecidableEq
  letI := M2.kDecidableEq
  intro M mkC
  induction xs generalizing acc with
  | nil =>
      rw [List.length_nil, Nat.zero_add, iterate_one_some]
      simp only [mkC, M, FinTM2.step, compTM, compΓ, TM2.step, TM2.stepAux, mkStk,
        ↓reduceDIte, List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
        List.tail_nil, List.reverse_nil, List.map_nil, List.nil_append]
      congr 2
      funext k
      simp only [Function.update]
      cases M.decidableEqK k (Sum.inl M1.k₁) with
      | isTrue h => subst h; simp [mkStk]
      | isFalse _ => rfl
  | cons x xs ih =>
      rw [List.length_cons, Nat.succ_add, iterate_succ_some]
      have hstep : M.step (mkC (x :: xs) acc (some (Sum.inr (Sum.inr 0)))) =
          some (mkC xs (e1out x :: acc) (some (Sum.inr (Sum.inr 0)))) := by
        simp only [mkC, M, FinTM2.step, compTM, compΓ, TM2.step, TM2.stepAux, mkStk,
          ↓reduceDIte, List.head?_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
          Option.getD_some, List.tail_cons]
        congr 2
        funext k
        simp only [Function.update]
        cases M.decidableEqK k (Sum.inr (Sum.inr ())) with
        | isTrue h1 =>
            subst h1
            dsimp only [mkStk]
            cases M.decidableEqK (Sum.inr (Sum.inr ())) (Sum.inl M1.k₁) with
            | isTrue h2 => cases h2
            | isFalse _ => rfl
        | isFalse h1 =>
            cases M.decidableEqK k (Sum.inl M1.k₁) with
            | isTrue h2 => subst h2; simp [mkStk]
            | isFalse h2 =>
                cases k with
                | inl k1 =>
                    have hk : k1 ≠ M1.k₁ := fun heq => h2 (by rw [heq])
                    simp [mkStk, dif_neg hk]
                | inr y =>
                    cases y with
                    | inl _ => rfl
                    | inr u => cases u; exact absurd rfl h1
      rw [hstep, ih (e1out x :: acc)]
      simp [List.reverse_cons, List.append_assoc]

private lemma rev2_steps (M1 M2 : FinTM2)
    (e1out : M1.Γ M1.k₁ ≃ Glyph) (e2in : M2.Γ M2.k₀ ≃ Glyph)
    (xs : List Glyph) (acc : List (M2.Γ M2.k₀)) :
    letI := M2.kDecidableEq
    let M := compTM M1 M2 e1out e2in
    let mkC : List (M2.Γ M2.k₀) → List Glyph → Option (M1.Λ ⊕ M2.Λ ⊕ Fin 2) → M.Cfg :=
      fun s2 scr lbl =>
        ⟨lbl, (M1.initialState, M2.initialState, none),
         mkStk M1 M2 (fun _ => []) (fun k => if h : k = M2.k₀ then h ▸ s2 else []) scr⟩
    (flip bind M.step)^[xs.length + 1] (some (mkC acc xs (some (Sum.inr (Sum.inr 1))))) =
      some (mkC (xs.reverse.map e2in.invFun ++ acc) [] (some (Sum.inr (Sum.inl M2.main)))) := by
  letI := M1.kDecidableEq
  letI := M2.kDecidableEq
  intro M mkC
  induction xs generalizing acc with
  | nil =>
      rw [List.length_nil, Nat.zero_add, iterate_one_some]
      simp only [mkC, M, FinTM2.step, compTM, compΓ, TM2.step, TM2.stepAux, mkStk,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
        List.map_nil, List.nil_append]
      congr 2
      funext k
      simp only [Function.update]
      cases M.decidableEqK k (Sum.inr (Sum.inr ())) with
      | isTrue h => subst h; rfl
      | isFalse _ => rfl
  | cons x xs ih =>
      rw [List.length_cons, Nat.succ_add, iterate_succ_some]
      have hstep : M.step (mkC acc (x :: xs) (some (Sum.inr (Sum.inr 1)))) =
          some (mkC (e2in.invFun x :: acc) xs (some (Sum.inr (Sum.inr 1)))) := by
        simp only [mkC, M, FinTM2.step, compTM, compΓ, TM2.step, TM2.stepAux, mkStk,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
        congr 2
        funext k
        simp only [Function.update]
        cases M.decidableEqK k (Sum.inr (Sum.inl M2.k₀)) with
        | isTrue h1 =>
            subst h1
            dsimp only [mkStk]
            cases M.decidableEqK (Sum.inr (Sum.inl M2.k₀)) (Sum.inr (Sum.inr ())) with
            | isTrue h2 => cases h2
            | isFalse _ => simp
        | isFalse h1 =>
            cases M.decidableEqK k (Sum.inr (Sum.inr ())) with
            | isTrue h2 => subst h2; rfl
            | isFalse h2 =>
                cases k with
                | inl _ => rfl
                | inr y =>
                    cases y with
                    | inl k2 =>
                        have hk : k2 ≠ M2.k₀ := fun heq => h1 (by rw [heq])
                        simp [mkStk, dif_neg hk]
                    | inr u => cases u; exact absurd rfl h2
      rw [hstep, ih (e2in.invFun x :: acc)]
      simp [List.reverse_cons, List.append_assoc]

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma initList_compTM (M1 M2 : FinTM2)
    (e1out : M1.Γ M1.k₁ ≃ Glyph) (e2in : M2.Γ M2.k₀ ≃ Glyph)
    (s : List (M1.Γ M1.k₀)) :
    initList (compTM M1 M2 e1out e2in) s =
      ⟨some (Sum.inl M1.main), (M1.initialState, M2.initialState, none),
       mkStk M1 M2 (initList M1 s).stk (fun _ => []) []⟩ := by
  simp only [initList]
  congr 1
  funext k
  cases hM : (compTM M1 M2 e1out e2in).kDecidableEq k (compTM M1 M2 e1out e2in).k₀ with
  | isTrue h =>
      subst h
      dsimp only [compTM, mkStk]
      cases h1 : M1.kDecidableEq M1.k₀ M1.k₀ with
      | isTrue _ => rfl
      | isFalse hn => exact absurd rfl hn
  | isFalse h =>
      cases k with
      | inl k1 =>
          dsimp only [compTM, mkStk] at h ⊢
          cases h1 : M1.kDecidableEq k1 M1.k₀ with
          | isTrue heq => exact absurd (congrArg Sum.inl heq) h
          | isFalse _ => rfl
      | inr y =>
          cases y with
          | inl k2 => rfl
          | inr u => cases u; rfl

private lemma haltList_compTM (M1 M2 : FinTM2)
    (e1out : M1.Γ M1.k₁ ≃ Glyph) (e2in : M2.Γ M2.k₀ ≃ Glyph)
    (s : List (M2.Γ M2.k₁)) :
    (⟨Option.map (fun l => Sum.inr (Sum.inl l)) none,
      (M1.initialState, M2.initialState, none),
      mkStk M1 M2 (fun _ => []) (haltList M2 s).stk []⟩ : (compTM M1 M2 e1out e2in).Cfg) =
      haltList (compTM M1 M2 e1out e2in) s := by
  simp only [haltList, Option.map_none]
  congr 1
  funext k
  cases hM : (compTM M1 M2 e1out e2in).kDecidableEq k (compTM M1 M2 e1out e2in).k₁ with
  | isTrue h =>
      subst h
      dsimp only [compTM, mkStk]
      cases h2 : M2.kDecidableEq M2.k₁ M2.k₁ with
      | isTrue _ => rfl
      | isFalse hn => exact absurd rfl hn
  | isFalse h =>
      cases k with
      | inl k1 => rfl
      | inr y =>
          cases y with
          | inl k2 =>
              dsimp only [compTM, mkStk] at h ⊢
              cases h2 : M2.kDecidableEq k2 M2.k₁ with
              | isTrue heq => exact absurd (congrArg (fun x => (Sum.inr (Sum.inl x) : M1.K ⊕ M2.K ⊕ Unit)) heq) h
              | isFalse _ => rfl
          | inr u => cases u; rfl

private theorem main_comp : OMA.R_mo_361935_R1_H2_R1.H3 := by
  intro f g ⟨hf⟩ ⟨hg⟩
  let M1 := hf.tm
  let M2 := hg.tm
  let e1in := hf.inputAlphabet
  let e1out := hf.outputAlphabet
  let e2in := hg.inputAlphabet
  let e2out := hg.outputAlphabet
  let M := compTM M1 M2 e1out e2in
  let C : ℕ := maxPush M1
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.C C * hf.time
  let T : Polynomial ℕ := hf.time + Polynomial.C 2 * Q + Polynomial.C 2 + hg.time.comp Q
  refine ⟨⟨⟨M, e1in, e2out⟩, T, ?_⟩⟩
  intro a
  have h1 := hf.outputsFun a
  have h2 := hg.outputsFun (f a)
  letI := M1.kDecidableEq
  letI := M2.kDecidableEq
  -- Phase 1: simulate M1
  have hinit1 :
      initList M (List.map e1in.invFun a) =
        ⟨some (Sum.inl M1.main), (M1.initialState, M2.initialState, none),
         mkStk M1 M2 (initList M1 (List.map e1in.invFun a)).stk (fun _ => []) []⟩ :=
    initList_compTM M1 M2 e1out e2in (List.map e1in.invFun a)
  have hPhase1 :
      (flip bind M.step)^[h1.steps] (some (initList M (List.map e1in.invFun a))) =
        some ⟨some (Sum.inr (Sum.inr 0)), (M1.initialState, M2.initialState, none),
              mkStk M1 M2 (fun k => if h : k = M1.k₁ then h ▸ List.map e1out.invFun (f a) else [])
                (fun _ => []) []⟩ := by
    rw [hinit1]
    have hs1 := sim1_steps M1 M2 e1out e2in h1.steps
      (initList M1 (List.map e1in.invFun a)) (haltList M1 (List.map e1out.invFun (f a)))
      (fun _ => []) [] h1.evals_in_steps
    have hstk1 : (haltList M1 (List.map e1out.invFun (f a))).stk =
        fun k => if h : k = M1.k₁ then h ▸ List.map e1out.invFun (f a) else [] := by
      funext k
      simp only [haltList]
      by_cases h : k = M1.k₁
      · subst h; simp only [dif_pos rfl]; rfl
      · simp only [dif_neg h]
    dsimp only [initList, haltList] at hs1 ⊢
    rw [← hstk1]
    exact hs1
  -- Phase 2: rev1
  have hPhase2 :
      (flip bind M.step)^[(f a).length + 1]
        (some ⟨some (Sum.inr (Sum.inr 0)), (M1.initialState, M2.initialState, none),
              mkStk M1 M2 (fun k => if h : k = M1.k₁ then h ▸ List.map e1out.invFun (f a) else [])
                (fun _ => []) []⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)), (M1.initialState, M2.initialState, none),
              mkStk M1 M2 (fun _ => []) (fun _ => []) (f a).reverse⟩ := by
    have hr1 := rev1_steps M1 M2 e1out e2in (List.map e1out.invFun (f a)) []
    simp only [List.length_map, List.append_nil] at hr1
    have hcomp : List.map (⇑e1out) (List.map e1out.invFun (f a)).reverse = (f a).reverse := by
      rw [← List.map_reverse, List.map_map]
      simp [e1out]
    have hnil1 : (fun k => if h : k = M1.k₁ then h ▸ ([] : List (M1.Γ M1.k₁)) else []) = fun _ => [] := by
      funext k
      by_cases h : k = M1.k₁
      · subst h; simp
      · simp [dif_neg h]
    rw [hcomp, hnil1] at hr1
    exact hr1
  -- Phase 3: rev2
  have hPhase3 :
      (flip bind M.step)^[(f a).length + 1]
        (some ⟨some (Sum.inr (Sum.inr 1)), (M1.initialState, M2.initialState, none),
              mkStk M1 M2 (fun _ => []) (fun _ => []) (f a).reverse⟩) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (M1.initialState, M2.initialState, none),
              mkStk M1 M2 (fun _ => []) (initList M2 (List.map e2in.invFun (f a))).stk []⟩ := by
    have hr2 := rev2_steps M1 M2 e1out e2in (f a).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hr2
    have hnil2 : (fun k => if h : k = M2.k₀ then h ▸ ([] : List (M2.Γ M2.k₀)) else []) = fun _ => [] := by
      funext k
      by_cases h : k = M2.k₀
      · subst h; simp
      · simp [dif_neg h]
    have hinit2 : (fun k => if h : k = M2.k₀ then h ▸ List.map e2in.invFun (f a) else []) =
        (initList M2 (List.map e2in.invFun (f a))).stk := by
      funext k
      by_cases h : k = M2.k₀
      · subst h; simp [initList]
      · simp [initList, dif_neg h]
    rw [hnil2, hinit2] at hr2
    exact hr2
  -- Phase 4: simulate M2
  have hPhase4 :
      (flip bind M.step)^[h2.steps]
        (some ⟨some (Sum.inr (Sum.inl M2.main)), (M1.initialState, M2.initialState, none),
              mkStk M1 M2 (fun _ => []) (initList M2 (List.map e2in.invFun (f a))).stk []⟩) =
        some (haltList M (List.map e2out.invFun (g (f a)))) := by
    have hs2 := sim2_steps M1 M2 e1out e2in h2.steps
      (initList M2 (List.map e2in.invFun (f a))) (haltList M2 (List.map e2out.invFun (g (f a))))
      (fun _ => []) [] h2.evals_in_steps
    have hhalt := haltList_compTM M1 M2 e1out e2in (List.map e2out.invFun (g (f a)))
    exact hs2.trans (congrArg some hhalt)
  -- Output length bound on f a
  have hlen_fa : (f a).length ≤ Q.eval a.length := by
    have hlen := iterate_stk_length_le M1 h1.steps
      (initList M1 (List.map e1in.invFun a)) (haltList M1 (List.map e1out.invFun (f a)))
      h1.evals_in_steps M1.k₁
    have hhalt_len : ((haltList M1 (List.map e1out.invFun (f a))).stk M1.k₁).length = (f a).length := by
      simp [haltList]
    have hinit_le : ((initList M1 (List.map e1in.invFun a)).stk M1.k₁).length ≤ a.length := by
      have hgen : ∀ (k k0 : M1.K) (s : List (M1.Γ k0)),
          (@dite (List (M1.Γ k)) (k = k0) (M1.kDecidableEq k k0) (fun h => by rw [h]; exact s) (fun _ => [])).length ≤
            s.length := by
        intro k k0 s
        by_cases h : k = k0
        · subst h; simp
        · simp [dif_neg h]
      simpa [initList] using hgen M1.k₁ M1.k₀ (List.map e1in.invFun a)
    have hsteps_le : maxPush M1 * h1.steps ≤ C * hf.time.eval a.length :=
      Nat.mul_le_mul_left C h1.steps_le_m
    simp only [Q, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  refine ⟨⟨h2.steps + (((f a).length + 1) + (((f a).length + 1) + h1.steps)), ?_⟩, ?_⟩
  · change (flip bind M.step)^[h2.steps + (((f a).length + 1) + (((f a).length + 1) + h1.steps))]
        (some (initList M (List.map e1in.invFun a))) =
      some (haltList M (List.map e2out.invFun (g (f a))))
    rw [Function.iterate_add_apply _ h2.steps]
    rw [Function.iterate_add_apply _ ((f a).length + 1)]
    rw [Function.iterate_add_apply _ ((f a).length + 1)]
    rw [hPhase1, hPhase2, hPhase3, hPhase4]
  · have h2le : h2.steps ≤ hg.time.eval (Q.eval a.length) :=
      le_trans h2.steps_le_m (poly_eval_mono hg.time hlen_fa)
    have h1le : h1.steps ≤ hf.time.eval a.length := h1.steps_le_m
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    omega

end OMA.P_mo_361935_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_361935_R1_H2_R1.H3 :=
  OMA.P_mo_361935_R1_H2_R1_H3.main_comp
