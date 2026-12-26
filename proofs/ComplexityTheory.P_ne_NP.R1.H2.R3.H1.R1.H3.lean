-- Credit: @GusEllerm (machine), adapted to one call
import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1

section
open BitstringEncoding Turing Turing.TM2 StateTransition Polynomial

namespace PneNP_R1_H2_R3_H1_R1_H3

private lemma w_fold (l r : List Bool) :
    l.reverse.foldl (fun a b => true :: b :: a) (false :: r) = delimit l ++ r := by
  induction l <;> simp_all [delimit]

private def w_one {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

variable (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool)

private abbrev liftΓ : Unit ⊕ tm.K → Type
  | .inl _ => Bool
  | .inr k => tm.Γ k

@[simp] private def liftStk (S : ∀ k, List (tm.Γ k)) (s : List Bool) : ∀ k, List (liftΓ tm k)
  | .inl _ => s
  | .inr k => S k

@[simp] private lemma w_updr [DecidableEq (Unit ⊕ tm.K)] (S : ∀ k, List (tm.Γ k)) (s : List Bool)
    (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (liftStk tm S s) (.inr k) l = liftStk tm (Function.update S k l) s := by
  funext x
  rcases x with _ | x
  · simp
  by_cases h : x = k
  · subst h; simp
  · simp [h]

@[simp] private lemma w_updl [DecidableEq (Unit ⊕ tm.K)] (S : ∀ k, List (tm.Γ k)) (s s' : List Bool) :
    Function.update (liftStk tm S s) (.inl ()) s' = liftStk tm S s' := by
  funext x
  rcases x with ⟨⟩ | x <;> simp

@[simp] private lemma w_ik0 (l : List (tm.Γ tm.k₀)) : (initList tm l).stk tm.k₀ = l := by
  simp [initList]

@[simp] private lemma w_iup (l l' : List (tm.Γ tm.k₀)) :
    Function.update (initList tm l).stk tm.k₀ l' = (initList tm l').stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [initList, h]

private def liftStmt : Stmt tm.Γ tm.Λ tm.σ → Stmt (liftΓ tm) (Fin 2 ⊕ tm.Λ) (tm.σ × Option Bool)
  | .push k f q => .push (.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto fun v => .inr (f v.1)
  | .halt => .halt

@[simp] private abbrev wrapTM : FinTM2 where
  K := Unit ⊕ tm.K
  kFin := @instFintypeSum _ _ _ tm.kFin
  k₀ := .inr tm.k₀
  k₁ := .inr tm.k₁
  Γ := liftΓ tm
  Λ := Fin 2 ⊕ tm.Λ
  main := .inl 0
  ΛFin := @instFintypeSum _ _ _ tm.ΛFin
  σ := tm.σ × Option Bool
  initialState := (tm.initialState, none)
  σFin := @instFintypeProd _ _ tm.σFin _
  Γk₀Fin := tm.Γk₀Fin
  m
    | .inl 0 =>
        .pop (.inr tm.k₀) (fun v o => (v.1, o.map e₀)) <|
        .branch (fun v => v.2.isSome)
          (.push (.inl ()) (fun v => v.2.getD false) <| .load (fun v => (v.1, none)) <|
            .goto fun _ => .inl 0)
          (.push (.inr tm.k₀) (fun _ => e₀.symm false) <| .push (.inr tm.k₀) (fun _ => e₀.symm false) <|
            .push (.inr tm.k₀) (fun _ => e₀.symm true) <| .push (.inr tm.k₀) (fun _ => e₀.symm false) <|
            .goto fun _ => .inl 1)
    | .inl _ =>
        .pop (.inl ()) (fun v o => (v.1, o)) <|
        .branch (fun v => v.2.isSome)
          (.push (.inr tm.k₀) (fun v => e₀.symm (v.2.getD false)) <|
            .push (.inr tm.k₀) (fun _ => e₀.symm true) <| .load (fun v => (v.1, none)) <|
            .goto fun _ => .inl 1)
          (.goto fun _ => .inr tm.main)
    | .inr l => liftStmt tm (tm.m l)

private def liftCfg (c : tm.Cfg) : (wrapTM tm e₀).Cfg :=
  ⟨c.l.map Sum.inr, (c.var, none), liftStk tm c.stk []⟩

@[simp] private def mkCfg (lbl : Fin 2 ⊕ tm.Λ) (inp s : List Bool) : (wrapTM tm e₀).Cfg :=
  ⟨some lbl, (tm.initialState, none), liftStk tm (initList tm (inp.map e₀.symm)).stk s⟩

private lemma w_sa (q : Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    stepAux (liftStmt tm q) (v, none) (liftStk tm S []) = liftCfg tm e₀ (stepAux q v S) := by
  induction q generalizing v S <;> (try cases h : ‹tm.σ → Bool› v) <;> simp [liftStmt, liftCfg, *]

private lemma w_semi :
    Function.Semiconj (Option.map (liftCfg tm e₀)) (flip bind tm.step)
      (flip bind (wrapTM tm e₀).step) := by
  rintro (_ | ⟨_ | l, v, S⟩)
  · rfl
  · rfl
  exact congrArg some (w_sa tm e₀ _ v S).symm

private def w_sim {c c' : tm.Cfg} {m} (h : EvalsToInTime tm.step c (some c') m) :
    EvalsToInTime (wrapTM tm e₀).step (liftCfg tm e₀ c) (some (liftCfg tm e₀ c')) m :=
  ⟨⟨_, ((w_semi tm e₀).iterate_right _ (some c)).symm.trans (congrArg (Option.map _) h.1.2)⟩, h.2⟩

private lemma w_init (l : List Bool) :
    initList (wrapTM tm e₀) (l.map e₀.symm) = mkCfg tm e₀ (.inl 0) l [] := by
  unfold initList mkCfg
  congr 1
  funext k
  rcases k with _ | k
  · rfl
  dsimp only [liftStk, wrapTM]
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [initList, h]

private lemma w_fin (L : List (tm.Γ tm.k₁)) :
    liftCfg tm e₀ (haltList tm L) = haltList (wrapTM tm e₀) L := by
  unfold haltList liftCfg
  congr 1
  funext k
  rcases k with _ | k
  · rfl
  dsimp only [liftStk, wrapTM]
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

private def w_ev0 (inp s : List Bool) :
    EvalsToInTime (wrapTM tm e₀).step (mkCfg tm e₀ (.inl 0) inp s)
      (some (mkCfg tm e₀ (.inl 1) [false, true, false, false] (inp.reverseAux s)))
      (inp.length + 1) := by
  induction inp generalizing s with
  | nil => exact w_one (by simp; rfl)
  | cons b inp ih => exact (w_one (by simp; rfl)).trans _ _ _ _ _ _ (ih (b :: s))

private def w_ev1 (s inp : List Bool) :
    EvalsToInTime (wrapTM tm e₀).step (mkCfg tm e₀ (.inl 1) inp s)
      (some (mkCfg tm e₀ (.inr tm.main) (s.foldl (fun a b => true :: b :: a) inp) []))
      (s.length + 1) := by
  induction s generalizing inp with
  | nil => exact w_one (by simp; rfl)
  | cons b s ih => exact (w_one (by simp; rfl)).trans _ _ _ _ _ _ (ih (true :: b :: inp))

private lemma w_run (p : ℕ[X]) (l : List Bool) {L : List (tm.Γ tm.k₁)}
    (h : EvalsToInTime tm.step (initList tm ((delimit l ++ [true, false, false]).map e₀.symm))
      (some (haltList tm L)) (p.eval (delimit l ++ [true, false, false]).length)) :
    Nonempty (EvalsToInTime (wrapTM tm e₀).step (initList (wrapTM tm e₀) (l.map e₀.symm))
      (some (haltList (wrapTM tm e₀) L)) ((p.comp (2 * X + 1 + 3) + 2 * X + 2).eval l.length)) := by
  have h1 := w_ev1 tm e₀ l.reverse [false, true, false, false]
  rw [w_fold] at h1
  have := ((w_ev0 tm e₀ l []).trans _ _ _ _ _ _ h1).trans _ _ _ _ _ _ (w_sim tm e₀ h)
  rw [← w_init, w_fin] at this
  exact ⟨⟨this.1, this.2.trans (by simp; omega)⟩⟩

end PneNP_R1_H2_R3_H1_R1_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1.H3 := by
  rintro A ⟨⟨⟨tm, e₀, e₁⟩, p, h⟩⟩
  exact ⟨⟨⟨PneNP_R1_H2_R3_H1_R1_H3.wrapTM tm e₀, e₀, e₁⟩, _,
    fun x => (PneNP_R1_H2_R3_H1_R1_H3.w_run tm e₀ p _ (h (x, [false]))).some⟩⟩

end
