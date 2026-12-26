import OMAReductions.R_mo_361935_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_361935

namespace OMA.P_mo_361935_R1_H2_R1_H4

private def isNotWordSep : Glyph → Bool :=
  fun g => match g with | Glyph.wordSep => false | _ => true

private def glyphEquivFin4 : Glyph ≃ Fin 4 where
  toFun
    | .zero => 0
    | .one => 1
    | .coordSep => 2
    | .wordSep => 3
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .one
    | ⟨2, _⟩ => .coordSep
    | ⟨3, _⟩ => .wordSep
  left_inv g := by cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance fintypeGlyph : Fintype Glyph :=
  Fintype.ofEquiv (Fin 4) glyphEquivFin4.symm

private inductive WrapK (K : Type) where
  | main
  | pref
  | tmp
  | inner (k : K)

private instance decEqWrapK {K : Type} [DecidableEq K] : DecidableEq (WrapK K)
  | .main, .main => isTrue rfl
  | .pref, .pref => isTrue rfl
  | .tmp, .tmp => isTrue rfl
  | .inner a, .inner b =>
      match decEq a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (fun heq => h (WrapK.inner.inj heq))
  | .main, .pref | .main, .tmp | .main, .inner _
  | .pref, .main | .pref, .tmp | .pref, .inner _
  | .tmp, .main | .tmp, .pref | .tmp, .inner _
  | .inner _, .main | .inner _, .pref | .inner _, .tmp =>
      isFalse (fun h => by cases h)

private def wrapKEquiv (K : Type) : WrapK K ≃ Fin 3 ⊕ K where
  toFun
    | .main => Sum.inl 0
    | .pref => Sum.inl 1
    | .tmp => Sum.inl 2
    | .inner k => Sum.inr k
  invFun
    | Sum.inl ⟨0, _⟩ => .main
    | Sum.inl ⟨1, _⟩ => .pref
    | Sum.inl ⟨2, _⟩ => .tmp
    | Sum.inr k => .inner k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | k
    · fin_cases i <;> rfl
    · rfl

private instance fintypeWrapK (K : Type) [Fintype K] : Fintype (WrapK K) :=
  Fintype.ofEquiv (Fin 3 ⊕ K) (wrapKEquiv K).symm

private inductive WrapΛ (Λ : Type) where
  | split
  | revSuff
  | loadInner
  | revOut
  | copyOut
  | copyPref
  | run (l : Λ)

private def wrapΛEquiv (Λ : Type) : WrapΛ Λ ≃ Fin 6 ⊕ Λ where
  toFun
    | .split => Sum.inl 0
    | .revSuff => Sum.inl 1
    | .loadInner => Sum.inl 2
    | .revOut => Sum.inl 3
    | .copyOut => Sum.inl 4
    | .copyPref => Sum.inl 5
    | .run l => Sum.inr l
  invFun
    | Sum.inl ⟨0, _⟩ => .split
    | Sum.inl ⟨1, _⟩ => .revSuff
    | Sum.inl ⟨2, _⟩ => .loadInner
    | Sum.inl ⟨3, _⟩ => .revOut
    | Sum.inl ⟨4, _⟩ => .copyOut
    | Sum.inl ⟨5, _⟩ => .copyPref
    | Sum.inr l => .run l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | l
    · fin_cases i <;> rfl
    · rfl

private instance fintypeWrapΛ (Λ : Type) [Fintype Λ] : Fintype (WrapΛ Λ) :=
  Fintype.ofEquiv (Fin 6 ⊕ Λ) (wrapΛEquiv Λ).symm

private abbrev WrapΓ (M : Turing.FinTM2) : WrapK M.K → Type
  | .main => Glyph
  | .pref => Glyph
  | .tmp => Glyph
  | .inner k => M.Γ k

private def mkStk (M : Turing.FinTM2) (m p t : List Glyph)
    (inner : ∀ k : M.K, List (M.Γ k)) : ∀ k : WrapK M.K, List (WrapΓ M k)
  | .main => m
  | .pref => p
  | .tmp => t
  | .inner k => inner k

private lemma update_mkStk_main (M : Turing.FinTM2)
    (m p t m' : List Glyph) (inner : ∀ k : M.K, List (M.Γ k)) :
    Function.update (mkStk M m p t inner) .main m' = mkStk M m' p t inner := by
  funext k
  cases k <;> (simp [Function.update, mkStk]; try rfl)

private lemma update_mkStk_pref (M : Turing.FinTM2)
    (m p t p' : List Glyph) (inner : ∀ k : M.K, List (M.Γ k)) :
    Function.update (mkStk M m p t inner) .pref p' = mkStk M m p' t inner := by
  funext k
  cases k <;> (simp [Function.update, mkStk]; try rfl)

private lemma update_mkStk_tmp (M : Turing.FinTM2)
    (m p t t' : List Glyph) (inner : ∀ k : M.K, List (M.Γ k)) :
    Function.update (mkStk M m p t inner) .tmp t' = mkStk M m p t' inner := by
  funext k
  cases k <;> (simp [Function.update, mkStk]; try rfl)

private lemma update_mkStk_inner (M : Turing.FinTM2)
    (m p t : List Glyph) (inner : ∀ k : M.K, List (M.Γ k)) (k : M.K) (v : List (M.Γ k)) :
    Function.update (mkStk M m p t inner) (.inner k) v =
      mkStk M m p t (Function.update inner k v) := by
  funext k'
  cases k' with
  | main => simp [Function.update, mkStk]
  | pref => simp [Function.update, mkStk]
  | tmp => simp [Function.update, mkStk]
  | inner k'' =>
      by_cases h : k'' = k
      · subst h
        simp [Function.update, mkStk]
      · simp [Function.update, mkStk, h]

private lemma update_empty_eq_empty {K : Type} {Γ : K → Type} [DecidableEq K] (k : K) :
    Function.update (fun k' : K => ([] : List (Γ k'))) k [] = fun _ => [] := by
  funext k'
  by_cases h : k' = k
  · subst h
    simp [Function.update]
  · simp [Function.update, h]

private def liftStmt (M : Turing.FinTM2) :
    Turing.TM2.Stmt M.Γ M.Λ M.σ →
      Turing.TM2.Stmt (WrapΓ M) (WrapΛ M.Λ) (M.σ × Option Glyph)
  | .push k f q => .push (.inner k) (fun s => f s.1) (liftStmt M q)
  | .peek k f q => .peek (.inner k) (fun s o => (f s.1 o, s.2)) (liftStmt M q)
  | .pop k f q => .pop (.inner k) (fun s o => (f s.1 o, s.2)) (liftStmt M q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt M q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt M q₁) (liftStmt M q₂)
  | .goto f => .goto (fun s => .run (f s.1))
  | .halt => .goto (fun _ => .revOut)

private def wrapProg (M : Turing.FinTM2)
    (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph) :
    WrapΛ M.Λ → Turing.TM2.Stmt (WrapΓ M) (WrapΛ M.Λ) (M.σ × Option Glyph)
  | .split =>
      .pop .main (fun s o => (s.1, o)) <|
        .branch (fun s => match s.2 with
            | none => true
            | some Glyph.wordSep => true
            | some _ => false)
          (.load (fun s => (s.1, none)) <| .goto (fun _ => .revSuff))
          (.push .pref (fun s => s.2.getD Glyph.zero) <|
            .load (fun s => (s.1, none)) <| .goto (fun _ => .split))
  | .revSuff =>
      .pop .main (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isNone)
          (.goto (fun _ => .loadInner))
          (.push .tmp (fun s => s.2.getD Glyph.zero) <|
            .load (fun s => (s.1, none)) <| .goto (fun _ => .revSuff))
  | .loadInner =>
      .pop .tmp (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isNone)
          (.goto (fun _ => .run M.main))
          (.push (.inner M.k₀) (fun s => e₀.invFun (s.2.getD Glyph.zero)) <|
            .load (fun s => (s.1, none)) <| .goto (fun _ => .loadInner))
  | .run l => liftStmt M (M.m l)
  | .revOut =>
      .pop (.inner M.k₁) (fun s o => (s.1, o.map e₁)) <|
        .branch (fun s => s.2.isNone)
          (.goto (fun _ => .copyOut))
          (.push .tmp (fun s => s.2.getD Glyph.zero) <|
            .load (fun s => (s.1, none)) <| .goto (fun _ => .revOut))
  | .copyOut =>
      .pop .tmp (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isNone)
          (.push .main (fun _ => Glyph.wordSep) <| .goto (fun _ => .copyPref))
          (.push .main (fun s => s.2.getD Glyph.zero) <|
            .load (fun s => (s.1, none)) <| .goto (fun _ => .copyOut))
  | .copyPref =>
      .pop .pref (fun s o => (s.1, o)) <|
        .branch (fun s => s.2.isNone)
          .halt
          (.push .main (fun s => s.2.getD Glyph.zero) <|
            .load (fun s => (s.1, none)) <| .goto (fun _ => .copyPref))

private def wrapTM (M : Turing.FinTM2)
    (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph) : Turing.FinTM2 where
  K := WrapK M.K
  kDecidableEq := @decEqWrapK M.K M.kDecidableEq
  kFin := @fintypeWrapK M.K M.kFin
  k₀ := .main
  k₁ := .main
  Γ := WrapΓ M
  Λ := WrapΛ M.Λ
  main := .split
  ΛFin := @fintypeWrapΛ M.Λ M.ΛFin
  σ := M.σ × Option Glyph
  initialState := (M.initialState, none)
  σFin := @instFintypeProd M.σ (Option Glyph) M.σFin (@instFintypeOption Glyph fintypeGlyph)
  Γk₀Fin := fintypeGlyph
  m := wrapProg M e₀ e₁

private def embedCfg (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (m p t : List Glyph) (g : Option Glyph) (c : M.Cfg) : (wrapTM M e₀ e₁).Cfg where
  l := match c.l with
    | some l => some (.run l)
    | none => some .revOut
  var := (c.var, g)
  stk := mkStk M m p t c.stk

private lemma stepAux_liftStmt (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (q : Turing.TM2.Stmt M.Γ M.Λ M.σ)
    (v : M.σ) (g : Option Glyph) (m p t : List Glyph) (inner : ∀ k : M.K, List (M.Γ k)) :
    Turing.TM2.stepAux (liftStmt M q) (v, g) (mkStk M m p t inner) =
      embedCfg M e₀ e₁ m p t g (Turing.TM2.stepAux q v inner) := by
  induction q generalizing v inner with
  | push k f q ih =>
      simp only [liftStmt, Turing.TM2.stepAux, mkStk]
      rw [update_mkStk_inner]
      exact ih v (Function.update inner k (f v :: inner k))
  | peek k f q ih =>
      simp only [liftStmt, Turing.TM2.stepAux, mkStk]
      exact ih (f v (inner k).head?) inner
  | pop k f q ih =>
      simp only [liftStmt, Turing.TM2.stepAux, mkStk]
      rw [update_mkStk_inner]
      exact ih (f v (inner k).head?) (Function.update inner k (inner k).tail)
  | load f q ih =>
      simp only [liftStmt, Turing.TM2.stepAux]
      exact ih (f v) inner
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [liftStmt, Turing.TM2.stepAux]
      cases f v
      · exact ih₂ v inner
      · exact ih₁ v inner
  | goto f =>
      rfl
  | halt =>
      rfl

private lemma step_embedCfg (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (m p t : List Glyph) (g : Option Glyph) (c c' : M.Cfg)
    (h : M.step c = some c') :
    (wrapTM M e₀ e₁).step (embedCfg M e₀ e₁ m p t g c) =
      some (embedCfg M e₀ e₁ m p t g c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at h
  | some l =>
      simp only [Turing.FinTM2.step, Turing.TM2.step] at h
      cases h
      change some (Turing.TM2.stepAux (liftStmt M (M.m l)) (v, g) (mkStk M m p t S)) = _
      exact congrArg some (stepAux_liftStmt M e₀ e₁ (M.m l) v g m p t S)

private lemma iterate_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih

private lemma iterate_sim {α β : Type*} (f₁ : α → Option α) (f₂ : β → Option β) (emb : α → β)
    (hsim : ∀ a a', f₁ a = some a' → f₂ (emb a) = some (emb a'))
    (n : ℕ) (a b : α)
    (h : (flip bind f₁)^[n] (some a) = some b) :
    (flip bind f₂)^[n] (some (emb a)) = some (emb b) := by
  induction n generalizing a with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
      exact congrArg emb h
  | succ n ih =>
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind f₁)^[n] (f₁ a) = some b at h
      change (flip bind f₂)^[n] (f₂ (emb a)) = some (emb b)
      cases hfa : f₁ a with
      | none =>
          rw [hfa, iterate_bind_none] at h
          cases h
      | some a' =>
          rw [hfa] at h
          rw [hsim a a' hfa]
          exact ih a' h

private lemma iterate_bind_step {α : Type*} (f : α → Option α) {a b : α} {c : Option α} {n : ℕ}
    (h1 : f a = some b) (h2 : (flip bind f)^[n] (some b) = c) :
    (flip bind f)^[n + 1] (some a) = c := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = c
  rw [h1]
  exact h2

private lemma iterate_bind_add {α : Type*} (f : α → Option α) {a b : α} {c : Option α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b) (h2 : (flip bind f)^[n] (some b) = c) :
    (flip bind f)^[n + m] (some a) = c := by
  rw [Function.iterate_add_apply, h1, h2]

private lemma phase1_split (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (u p : List Glyph) :
    (flip bind (wrapTM M e₀ e₁).step)^[(u.takeWhile isNotWordSep).length + 1]
      (some ⟨some .split, (M.initialState, none), mkStk M u p [] (fun _ => [])⟩) =
    some ⟨some .revSuff, (M.initialState, none),
      mkStk M ((u.dropWhile isNotWordSep).drop 1)
        ((u.takeWhile isNotWordSep).reverse ++ p) [] (fun _ => [])⟩ := by
  induction u generalizing p with
  | nil =>
      apply iterate_bind_step _ _ rfl
      change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .split) (M.initialState, none)
        (mkStk M [] p [] (fun _ => []))) = _
      simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        update_mkStk_main, Bool.cond_true, List.takeWhile_nil, List.dropWhile_nil, List.drop_nil,
        List.reverse_nil, List.nil_append]
      rfl
  | cons g rest ih =>
      cases g with
      | wordSep =>
          apply iterate_bind_step _ _ rfl
          change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .split) (M.initialState, none)
            (mkStk M (Glyph.wordSep :: rest) p [] (fun _ => []))) = _
          simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
            update_mkStk_main, Bool.cond_true, List.takeWhile_cons, List.dropWhile_cons,
            isNotWordSep, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
            List.reverse_nil, List.nil_append]
          rfl
      | zero =>
          have hstep :
              (wrapTM M e₀ e₁).step
                ⟨some .split, (M.initialState, none), mkStk M (Glyph.zero :: rest) p [] (fun _ => [])⟩ =
              some ⟨some .split, (M.initialState, none), mkStk M rest (Glyph.zero :: p) [] (fun _ => [])⟩ := by
            change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .split) (M.initialState, none)
              (mkStk M (Glyph.zero :: rest) p [] (fun _ => []))) = _
            simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
              update_mkStk_main, Bool.cond_false, Option.getD_some, update_mkStk_pref]
            rfl
          have hrest := ih (Glyph.zero :: p)
          simp only [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, ↓reduceIte,
            List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact iterate_bind_step _ hstep hrest
      | one =>
          have hstep :
              (wrapTM M e₀ e₁).step
                ⟨some .split, (M.initialState, none), mkStk M (Glyph.one :: rest) p [] (fun _ => [])⟩ =
              some ⟨some .split, (M.initialState, none), mkStk M rest (Glyph.one :: p) [] (fun _ => [])⟩ := by
            change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .split) (M.initialState, none)
              (mkStk M (Glyph.one :: rest) p [] (fun _ => []))) = _
            simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
              update_mkStk_main, Bool.cond_false, Option.getD_some, update_mkStk_pref]
            rfl
          have hrest := ih (Glyph.one :: p)
          simp only [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, ↓reduceIte,
            List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact iterate_bind_step _ hstep hrest
      | coordSep =>
          have hstep :
              (wrapTM M e₀ e₁).step
                ⟨some .split, (M.initialState, none), mkStk M (Glyph.coordSep :: rest) p [] (fun _ => [])⟩ =
              some ⟨some .split, (M.initialState, none), mkStk M rest (Glyph.coordSep :: p) [] (fun _ => [])⟩ := by
            change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .split) (M.initialState, none)
              (mkStk M (Glyph.coordSep :: rest) p [] (fun _ => []))) = _
            simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
              update_mkStk_main, Bool.cond_false, Option.getD_some, update_mkStk_pref]
            rfl
          have hrest := ih (Glyph.coordSep :: p)
          simp only [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, ↓reduceIte,
            List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact iterate_bind_step _ hstep hrest

private lemma phase2a_revSuff (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (b p t : List Glyph) :
    (flip bind (wrapTM M e₀ e₁).step)^[b.length + 1]
      (some ⟨some .revSuff, (M.initialState, none), mkStk M b p t (fun _ => [])⟩) =
    some ⟨some .loadInner, (M.initialState, none),
      mkStk M [] p (b.reverse ++ t) (fun _ => [])⟩ := by
  induction b generalizing t with
  | nil =>
      apply iterate_bind_step _ _ rfl
      change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .revSuff) (M.initialState, none)
        (mkStk M [] p t (fun _ => []))) = _
      simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        update_mkStk_main, Option.isNone_none, Bool.cond_true, List.reverse_nil, List.nil_append]
      rfl
  | cons g rest ih =>
      have hstep :
          (wrapTM M e₀ e₁).step
            ⟨some .revSuff, (M.initialState, none), mkStk M (g :: rest) p t (fun _ => [])⟩ =
          some ⟨some .revSuff, (M.initialState, none), mkStk M rest p (g :: t) (fun _ => [])⟩ := by
        change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .revSuff) (M.initialState, none)
          (mkStk M (g :: rest) p t (fun _ => []))) = _
        simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
          update_mkStk_main, Option.isNone_some, Bool.cond_false, Option.getD_some,
          update_mkStk_tmp]
        rfl
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact iterate_bind_step _ hstep (ih (g :: t))

private lemma phase2b_loadInner (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (t p : List Glyph) (acc : List (M.Γ M.k₀)) :
    (flip bind (wrapTM M e₀ e₁).step)^[t.length + 1]
      (some ⟨some .loadInner, (M.initialState, none),
        mkStk M [] p t (Function.update (fun _ => []) M.k₀ acc)⟩) =
    some ⟨some (.run M.main), (M.initialState, none),
      mkStk M [] p [] (Function.update (fun _ => []) M.k₀ ((t.reverse.map e₀.invFun) ++ acc))⟩ := by
  induction t generalizing acc with
  | nil =>
      apply iterate_bind_step _ _ rfl
      change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .loadInner) (M.initialState, none)
        (mkStk M [] p [] (Function.update (fun _ => []) M.k₀ acc))) = _
      simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        update_mkStk_tmp, Option.isNone_none, Bool.cond_true, List.reverse_nil, List.map_nil,
        List.nil_append]
      rfl
  | cons g rest ih =>
      have hstep :
          (wrapTM M e₀ e₁).step
            ⟨some .loadInner, (M.initialState, none),
              mkStk M [] p (g :: rest) (Function.update (fun _ => []) M.k₀ acc)⟩ =
          some ⟨some .loadInner, (M.initialState, none),
            mkStk M [] p rest (Function.update (fun _ => []) M.k₀ (e₀.invFun g :: acc))⟩ := by
        change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .loadInner) (M.initialState, none)
          (mkStk M [] p (g :: rest) (Function.update (fun _ => []) M.k₀ acc))) = _
        simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
          update_mkStk_tmp, Option.isNone_some, Bool.cond_false, Option.getD_some,
          update_mkStk_inner, Function.update_self, Function.update_idem]
        rfl
      simp only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      exact iterate_bind_step _ hstep (ih (e₀.invFun g :: acc))

private lemma phase4_revOut (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (xs : List (M.Γ M.k₁)) (p t : List Glyph) :
    (flip bind (wrapTM M e₀ e₁).step)^[xs.length + 1]
      (some ⟨some .revOut, (M.initialState, none),
        mkStk M [] p t (Function.update (fun _ => []) M.k₁ xs)⟩) =
    some ⟨some .copyOut, (M.initialState, none),
      mkStk M [] p ((xs.map e₁).reverse ++ t) (fun _ => [])⟩ := by
  induction xs generalizing t with
  | nil =>
      apply iterate_bind_step _ _ rfl
      change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .revOut) (M.initialState, none)
        (mkStk M [] p t (Function.update (fun _ => []) M.k₁ []))) = _
      simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_nil,
        List.tail_nil, Option.map_none, update_mkStk_inner,
        update_empty_eq_empty, Option.isNone_none, Bool.cond_true, List.map_nil, List.reverse_nil,
        List.nil_append]
      rfl
  | cons x rest ih =>
      have hstep :
          (wrapTM M e₀ e₁).step
            ⟨some .revOut, (M.initialState, none),
              mkStk M [] p t (Function.update (fun _ => []) M.k₁ (x :: rest))⟩ =
          some ⟨some .revOut, (M.initialState, none),
            mkStk M [] p (e₁ x :: t) (Function.update (fun _ => []) M.k₁ rest)⟩ := by
        change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .revOut) (M.initialState, none)
          (mkStk M [] p t (Function.update (fun _ => []) M.k₁ (x :: rest)))) = _
        simp only [wrapProg, Turing.TM2.stepAux, mkStk, Function.update_self, List.head?_cons,
          List.tail_cons, Option.map_some, update_mkStk_inner, Function.update_idem,
          Option.isNone_some, Bool.cond_false, Option.getD_some, update_mkStk_tmp]
        rfl
      simp only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact iterate_bind_step _ hstep (ih (e₁ x :: t))

private lemma phase5_copyOut (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (t m p : List Glyph) :
    (flip bind (wrapTM M e₀ e₁).step)^[t.length + 1]
      (some ⟨some .copyOut, (M.initialState, none), mkStk M m p t (fun _ => [])⟩) =
    some ⟨some .copyPref, (M.initialState, none),
      mkStk M (Glyph.wordSep :: (t.reverse ++ m)) p [] (fun _ => [])⟩ := by
  induction t generalizing m with
  | nil =>
      apply iterate_bind_step _ _ rfl
      change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .copyOut) (M.initialState, none)
        (mkStk M m p [] (fun _ => []))) = _
      simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        update_mkStk_tmp, Option.isNone_none, Bool.cond_true, update_mkStk_main, List.reverse_nil,
        List.nil_append]
      rfl
  | cons g rest ih =>
      have hstep :
          (wrapTM M e₀ e₁).step
            ⟨some .copyOut, (M.initialState, none), mkStk M m p (g :: rest) (fun _ => [])⟩ =
          some ⟨some .copyOut, (M.initialState, none), mkStk M (g :: m) p rest (fun _ => [])⟩ := by
        change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .copyOut) (M.initialState, none)
          (mkStk M m p (g :: rest) (fun _ => []))) = _
        simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
          update_mkStk_tmp, Option.isNone_some, Bool.cond_false, Option.getD_some,
          update_mkStk_main]
        rfl
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact iterate_bind_step _ hstep (ih (g :: m))

private lemma phase6_copyPref (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (p m : List Glyph) :
    (flip bind (wrapTM M e₀ e₁).step)^[p.length + 1]
      (some ⟨some .copyPref, (M.initialState, none), mkStk M m p [] (fun _ => [])⟩) =
    some ⟨none, (M.initialState, none), mkStk M (p.reverse ++ m) [] [] (fun _ => [])⟩ := by
  induction p generalizing m with
  | nil =>
      apply iterate_bind_step _ _ rfl
      change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .copyPref) (M.initialState, none)
        (mkStk M m [] [] (fun _ => []))) = _
      simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
        update_mkStk_pref, Option.isNone_none, Bool.cond_true, List.reverse_nil, List.nil_append]
      rfl
  | cons g rest ih =>
      have hstep :
          (wrapTM M e₀ e₁).step
            ⟨some .copyPref, (M.initialState, none), mkStk M m (g :: rest) [] (fun _ => [])⟩ =
          some ⟨some .copyPref, (M.initialState, none), mkStk M (g :: m) rest [] (fun _ => [])⟩ := by
        change some (Turing.TM2.stepAux (wrapProg M e₀ e₁ .copyPref) (M.initialState, none)
          (mkStk M m (g :: rest) [] (fun _ => []))) = _
        simp only [wrapProg, Turing.TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
          update_mkStk_pref, Option.isNone_some, Bool.cond_false, Option.getD_some,
          update_mkStk_main]
        rfl
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact iterate_bind_step _ hstep (ih (g :: m))

private def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k : K, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [Turing.TM2.stepAux, stmtPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
        by_cases hk : k = k'
        · subst hk
          simp [Function.update]
        · simp [Function.update, hk]
      omega
  | peek k' f q ih =>
      simp only [Turing.TM2.stepAux, stmtPushes]
      exact ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [Turing.TM2.stepAux, stmtPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
        by_cases hk : k = k'
        · subst hk
          simp [Function.update]
        · simp [Function.update, hk]
      omega
  | load f q ih =>
      simp only [Turing.TM2.stepAux, stmtPushes]
      exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [Turing.TM2.stepAux, stmtPushes]
      cases f v
      · simp only [Bool.cond_false]
        have h2 := ih₂ v S
        have hm : stmtPushes q₂ ≤ max (stmtPushes q₁) (stmtPushes q₂) := le_max_right _ _
        omega
      · simp only [Bool.cond_true]
        have h1 := ih₁ v S
        have hm : stmtPushes q₁ ≤ max (stmtPushes q₁) (stmtPushes q₂) := le_max_left _ _
        omega
  | goto f =>
      simp [Turing.TM2.stepAux, stmtPushes]
  | halt =>
      simp [Turing.TM2.stepAux, stmtPushes]

private def maxPushes (M : Turing.FinTM2) : ℕ :=
  letI : Fintype M.Λ := M.ΛFin
  Finset.univ.sup (fun l : M.Λ => stmtPushes (M.m l))

private lemma step_stk_length_le (M : Turing.FinTM2) {c c' : M.Cfg}
    (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPushes M := by
  let _ : Fintype M.Λ := M.ΛFin
  rcases c with ⟨l, v, S⟩
  cases l with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at h
  | some l =>
      simp only [Turing.FinTM2.step, Turing.TM2.step] at h
      cases h
      dsimp only
      have h1 := stepAux_stk_length_le (M.m l) v S k
      have h2 : stmtPushes (M.m l) ≤ maxPushes M :=
        Finset.le_sup (f := fun l : M.Λ => stmtPushes (M.m l)) (Finset.mem_univ l)
      omega

private lemma iterate_stk_length_le (M : Turing.FinTM2) (n : ℕ) (c₀ c₁ : M.Cfg)
    (h : (flip bind M.step)^[n] (some c₀) = some c₁) (k : M.K) :
    (c₁.stk k).length ≤ (c₀.stk k).length + n * maxPushes M := by
  induction n generalizing c₀ with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply] at h
      change (flip bind M.step)^[n] (M.step c₀) = some c₁ at h
      cases hst : M.step c₀ with
      | none =>
          rw [hst, iterate_bind_none] at h
          cases h
      | some c' =>
          rw [hst] at h
          have h1 := step_stk_length_le M hst k
          have h2 := ih c' h
          have hmul : (n + 1) * maxPushes M = n * maxPushes M + maxPushes M := by ring
          omega

private lemma poly_eval_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    P.eval m ≤ P.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma initList_stk_eq_update (M : Turing.FinTM2) (s : List (M.Γ M.k₀)) :
    (Turing.initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [Turing.initList, Function.update]
  · simp [Turing.initList, Function.update, h]

private lemma haltList_stk_eq_update (M : Turing.FinTM2) (s : List (M.Γ M.k₁)) :
    (Turing.haltList M s).stk = Function.update (fun _ => []) M.k₁ s := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [Turing.haltList, Function.update]
  · simp [Turing.haltList, Function.update, h]

private lemma initList_stk_length_le (M : Turing.FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) :
    ((Turing.initList M s).stk k).length ≤ s.length := by
  rw [initList_stk_eq_update]
  by_cases hk : k = M.k₀
  · subst hk
    simp [Function.update]
  · simp [Function.update, hk]

private lemma wrapTM_initList (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (u : List Glyph) :
    Turing.initList (wrapTM M e₀ e₁) u =
      ⟨some .split, (M.initialState, none), mkStk M u [] [] (fun _ => [])⟩ := by
  simp only [Turing.initList, wrapTM]
  congr 1
  funext k
  cases k <;> rfl

private lemma wrapTM_haltList (M : Turing.FinTM2) (e₀ : M.Γ M.k₀ ≃ Glyph) (e₁ : M.Γ M.k₁ ≃ Glyph)
    (u : List Glyph) :
    Turing.haltList (wrapTM M e₀ e₁) u =
      ⟨none, (M.initialState, none), mkStk M u [] [] (fun _ => [])⟩ := by
  simp only [Turing.haltList, wrapTM]
  congr 1
  funext k
  cases k <;> rfl

private lemma length_takeWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.takeWhile_cons]
      cases p a
      · simp
      · simp
        omega

private lemma length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.dropWhile_cons]
      cases p a
      · simp
      · simp
        omega

private noncomputable def wrapPolyTime (f : List Glyph → List Glyph)
    (hf : Turing.TM2ComputableInPolyTime (fun w : List Glyph => w) (fun w : List Glyph => w) f) :
    Turing.TM2ComputableInPolyTime (fun w : List Glyph => w) (fun w : List Glyph => w)
      (fun u : List Glyph =>
        u.takeWhile isNotWordSep ++ Glyph.wordSep :: f ((u.dropWhile isNotWordSep).drop 1)) := by
  let M := hf.tm
  let e₀ := hf.inputAlphabet
  let e₁ := hf.outputAlphabet
  let W := wrapTM M e₀ e₁
  let C := maxPushes M
  let P : Polynomial ℕ :=
    Polynomial.C (2 * C + 1) * hf.time + Polynomial.C 6 * Polynomial.X + Polynomial.C 6
  refine
    { tm := W
      inputAlphabet := Equiv.refl Glyph
      outputAlphabet := Equiv.refl Glyph
      time := P
      outputsFun := fun u => ?_ }
  set a : List Glyph := u.takeWhile isNotWordSep
  set b : List Glyph := (u.dropWhile isNotWordSep).drop 1
  have h1 :
      (flip bind W.step)^[a.length + 1] (some (Turing.initList W u)) =
        some ⟨some .revSuff, (M.initialState, none), mkStk M b a.reverse [] (fun _ => [])⟩ := by
    rw [wrapTM_initList]
    simpa [a, b, W] using phase1_split M e₀ e₁ u []
  have h2a :
      (flip bind W.step)^[b.length + 1]
        (some ⟨some .revSuff, (M.initialState, none), mkStk M b a.reverse [] (fun _ => [])⟩) =
        some ⟨some .loadInner, (M.initialState, none), mkStk M [] a.reverse b.reverse (fun _ => [])⟩ := by
    simpa [W] using phase2a_revSuff M e₀ e₁ b a.reverse []
  have h2b :
      (flip bind W.step)^[b.length + 1]
        (some ⟨some .loadInner, (M.initialState, none), mkStk M [] a.reverse b.reverse (fun _ => [])⟩) =
        some (embedCfg M e₀ e₁ [] a.reverse [] none (Turing.initList M (b.map e₀.invFun))) := by
    have hraw := phase2b_loadInner M e₀ e₁ b.reverse a.reverse []
    rw [update_empty_eq_empty] at hraw
    dsimp only [embedCfg]
    rw [initList_stk_eq_update]
    simpa [W, Turing.initList] using hraw
  have hM := hf.outputsFun b
  have h3 :
      (flip bind W.step)^[hM.steps]
        (some (embedCfg M e₀ e₁ [] a.reverse [] none (Turing.initList M (b.map e₀.invFun)))) =
        some (embedCfg M e₀ e₁ [] a.reverse [] none (Turing.haltList M ((f b).map e₁.invFun))) := by
    exact iterate_sim M.step W.step (embedCfg M e₀ e₁ [] a.reverse [] none)
      (fun c c' hc => step_embedCfg M e₀ e₁ [] a.reverse [] none c c' hc)
      hM.steps _ _ hM.evals_in_steps
  have h4 :
      (flip bind W.step)^[(f b).length + 1]
        (some (embedCfg M e₀ e₁ [] a.reverse [] none (Turing.haltList M ((f b).map e₁.invFun)))) =
        some ⟨some .copyOut, (M.initialState, none), mkStk M [] a.reverse (f b).reverse (fun _ => [])⟩ := by
    have hraw := phase4_revOut M e₀ e₁ ((f b).map e₁.invFun) a.reverse []
    have hmap : ((f b).map e₁.invFun).map e₁ = f b := by
      rw [List.map_map]
      have hcomp : (e₁ : M.Γ M.k₁ → Glyph) ∘ e₁.invFun = id := by
        funext x
        exact e₁.apply_symm_apply x
      rw [hcomp, List.map_id]
    dsimp only [embedCfg]
    rw [haltList_stk_eq_update]
    simpa [W, Turing.haltList, hmap] using hraw
  have h5 :
      (flip bind W.step)^[(f b).length + 1]
        (some ⟨some .copyOut, (M.initialState, none), mkStk M [] a.reverse (f b).reverse (fun _ => [])⟩) =
        some ⟨some .copyPref, (M.initialState, none), mkStk M (Glyph.wordSep :: f b) a.reverse [] (fun _ => [])⟩ := by
    simpa [W] using phase5_copyOut M e₀ e₁ (f b).reverse [] a.reverse
  have h6 :
      (flip bind W.step)^[a.length + 1]
        (some ⟨some .copyPref, (M.initialState, none), mkStk M (Glyph.wordSep :: f b) a.reverse [] (fun _ => [])⟩) =
        some (Turing.haltList W (a ++ Glyph.wordSep :: f b)) := by
    rw [wrapTM_haltList]
    simpa [W] using phase6_copyPref M e₀ e₁ a.reverse (Glyph.wordSep :: f b)
  have h12a := iterate_bind_add W.step h1 h2a
  have h12b := iterate_bind_add W.step h12a h2b
  have h13 := iterate_bind_add W.step h12b h3
  have h14 := iterate_bind_add W.step h13 h4
  have h15 := iterate_bind_add W.step h14 h5
  have h16 := iterate_bind_add W.step h15 h6
  have ha_le : a.length ≤ u.length := length_takeWhile_le isNotWordSep u
  have hb_le : b.length ≤ u.length := by
    have hdw := length_dropWhile_le isNotWordSep u
    have hdrop : ((u.dropWhile isNotWordSep).drop 1).length ≤ (u.dropWhile isNotWordSep).length := by
      simp
    exact le_trans hdrop hdw
  have hsteps_le : hM.steps ≤ hf.time.eval u.length :=
    le_trans hM.steps_le_m (poly_eval_mono hf.time hb_le)
  have hfb_len : (f b).length ≤ b.length + hM.steps * C := by
    have hstk : ((Turing.haltList M ((f b).map e₁.invFun)).stk M.k₁).length ≤
        ((Turing.initList M (b.map e₀.invFun)).stk M.k₁).length + hM.steps * C :=
      iterate_stk_length_le M hM.steps _ _ hM.evals_in_steps M.k₁
    have hhalt_len : ((Turing.haltList M ((f b).map e₁.invFun)).stk M.k₁).length = (f b).length := by
      rw [haltList_stk_eq_update]
      simp
    have hinit_len : ((Turing.initList M (b.map e₀.invFun)).stk M.k₁).length ≤ b.length := by
      simpa using initList_stk_length_le M (b.map e₀.invFun) M.k₁
    omega
  have hmul_le : hM.steps * C ≤ hf.time.eval u.length * C :=
    Nat.mul_le_mul_right C hsteps_le
  have hP_eval : P.eval u.length = (2 * C + 1) * hf.time.eval u.length + 6 * u.length + 6 := by
    simp [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  refine
    { steps := (a.length + 1) + ((f b).length + 1 + ((f b).length + 1 +
        (hM.steps + (b.length + 1 + (b.length + 1 + (a.length + 1))))))
      evals_in_steps :=
        (congrArg (fun x => (flip bind W.step)^[a.length + 1 + ((f b).length + 1 + ((f b).length + 1 +
            (hM.steps + (b.length + 1 + (b.length + 1 + (a.length + 1))))))]
          (some (Turing.initList W x))) (List.map_id u)).trans
          (h16.trans (congrArg (fun y => some (Turing.haltList W y))
            (List.map_id (a ++ Glyph.wordSep :: f b)).symm))
      steps_le_m := by
        rw [hP_eval]
        have hC : (2 * C + 1) * hf.time.eval u.length =
            2 * (hf.time.eval u.length * C) + hf.time.eval u.length := by ring
        omega }

theorem prove_H4 : OMA.R_mo_361935_R1_H2_R1.H4 := by
  intro f ⟨hf⟩
  exact ⟨wrapPolyTime f hf⟩

end OMA.P_mo_361935_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_361935_R1_H2_R1.H4 :=
  OMA.P_mo_361935_R1_H2_R1_H4.prove_H4
