import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @longvvy

/-! Polynomial-time unary-padding closure for `ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.H1.R1.H2`. -/

namespace OMA_P_ne_NP_R1_H2_R1_H2_R3_H1_R1_H2

open ComplexityTheory Computability StateTransition Turing BitstringEncoding

/- ### Section 1: Polynomial-time composition for `BitstringEncoding` -/

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_tmMaxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def tmOutputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

private lemma output_length_le_tmOutputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (tmOutputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  simp only [tmOutputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x; cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedLeft, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]
      cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedRight, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]
      cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₁ v₁' S₁ S₁' h
      simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₂ v₂' S₂ S₂' h
      simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

private instance (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
    Fintype (CompStack K₁ K₂) :=
  Fintype.ofEquiv (Unit ⊕ (K₁ ⊕ K₂))
    { toFun := fun
        | .inl () => .scratch
        | .inr (.inl k) => .left k
        | .inr (.inr k) => .right k
      invFun := fun
        | .scratch => .inl ()
        | .left k => .inr (.inl k)
        | .right k => .inr (.inr k)
      left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (CompLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Fin 3 ⊕ (Λ₁ ⊕ Λ₂))
    { toFun := fun
        | .inl 0 => .rev1
        | .inl 1 => .rev2
        | .inl 2 => .done
        | .inr (.inl l) => .left l
        | .inr (.inr l) => .right l
      invFun := fun
        | .rev1 => .inl 0
        | .rev2 => .inl 1
        | .done => .inl 2
        | .left l => .inr (.inl l)
        | .right l => .inr (.inr l)
      left_inv := fun x => by
        rcases x with i | (l | l)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private theorem isPolyTime_comp_bool {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  rcases hf with ⟨h1⟩
  rcases hg with ⟨h2⟩
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  have : Fintype (M₂.Γ M₂.k₀) := M₂.Γk₀Fin
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkCompStk_left]
          congr 1; funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]
          congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]
          congr 1; funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * tmOutputPoly h1 + Polynomial.C 3 + h2.time.comp (tmOutputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (bitEncode a).length
      let y := bitEncode (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (bitEncode a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (bitEncode a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (bitEncode (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (bitEncode a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (tmOutputPoly h1).eval n := output_length_le_tmOutputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (tmOutputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

/- ### Section 2: Linear-time `FinTM2` for `p ↦ (p.2, List.replicate p.2.length true)` -/

private inductive PadStack
  | inp | revOut | cnt | out
  deriving DecidableEq

private inductive PadLabel
  | skip | readBlock | emitUnary | flush
  deriving DecidableEq

private instance : Fintype PadStack :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | 0 => .inp | 1 => .revOut | 2 => .cnt | 3 => .out
      invFun := fun | .inp => 0 | .revOut => 1 | .cnt => 2 | .out => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private instance : Fintype PadLabel :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | 0 => .skip | 1 => .readBlock | 2 => .emitUnary | 3 => .flush
      invFun := fun | .skip => 0 | .readBlock => 1 | .emitUnary => 2 | .flush => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private def padTM : FinTM2 where
  K := PadStack
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := PadLabel
  main := .skip
  σ := Option Bool
  initialState := none
  m
    | .skip =>
        .pop .inp (fun _ o => o)
          (.branch (fun o => o.getD false)
            (.pop .inp (fun _ _ => none) (.goto fun _ => .skip))
            (.load (fun _ => none) (.goto fun _ => .readBlock)))
    | .readBlock =>
        .pop .inp (fun _ o => o)
          (.branch (fun o => o.isSome)
            (.pop .inp (fun _ o => o)
              (.pop .inp (fun s _ => s)
                (.push .revOut (fun _ => true)
                  (.push .revOut (fun _ => true)
                    (.push .revOut (fun _ => true)
                      (.push .revOut (fun s => s.getD false)
                        (.push .revOut (fun _ => true)
                          (.push .revOut (fun _ => false)
                            (.push .cnt (fun _ => true)
                              (.load (fun _ => none) (.goto fun _ => .readBlock)))))))))))
            (.push .revOut (fun _ => false)
              (.load (fun _ => none) (.goto fun _ => .emitUnary))))
    | .emitUnary =>
        .pop .cnt (fun _ o => o)
          (.branch (fun o => o.isSome)
            (.push .revOut (fun _ => true)
              (.push .revOut (fun _ => true)
                (.push .revOut (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => .emitUnary)))))
            (.load (fun _ => none) (.goto fun _ => .flush)))
    | .flush =>
        .pop .revOut (fun _ o => o)
          (.branch (fun o => o.isSome)
            (.push .out (fun s => s.getD false)
              (.load (fun _ => none) (.goto fun _ => .flush)))
            (.load (fun _ => none) .halt))

private def mkPadStk (sInp sRev sCnt sOut : List Bool) : ∀ k : PadStack, List (padTM.Γ k)
  | .inp => sInp
  | .revOut => sRev
  | .cnt => sCnt
  | .out => sOut

private lemma update_mkPadStk_inp (a a' b c d : List Bool) :
    Function.update (mkPadStk a b c d) .inp a' = mkPadStk a' b c d := by
  funext k; cases k <;> rfl

private lemma update_mkPadStk_revOut (a b b' c d : List Bool) :
    Function.update (mkPadStk a b c d) .revOut b' = mkPadStk a b' c d := by
  funext k; cases k <;> rfl

private lemma update_mkPadStk_cnt (a b c c' d : List Bool) :
    Function.update (mkPadStk a b c d) .cnt c' = mkPadStk a b c' d := by
  funext k; cases k <;> rfl

private lemma update_mkPadStk_out (a b c d d' : List Bool) :
    Function.update (mkPadStk a b c d) .out d' = mkPadStk a b c d' := by
  funext k; cases k <;> rfl

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma length_bitEncode_listBool (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
      rw [bitEncode_listBool_cons]
      simp only [List.length_cons, ih]
      omega

private def padTM_skip (l rest : List Bool) :
    EvalsToInTime padTM.step
      ⟨some .skip, none, mkPadStk (delimit l ++ rest) [] [] []⟩
      (some ⟨some .readBlock, none, mkPadStk rest [] [] []⟩)
      (l.length + 1) := by
  induction l with
  | nil =>
      have hstep : padTM.step ⟨some .skip, none, mkPadStk (delimit [] ++ rest) [] [] []⟩ =
          some ⟨some .readBlock, none, mkPadStk rest [] [] []⟩ := by
        change some (TM2.stepAux (padTM.m .skip) none (mkPadStk (false :: rest) [] [] [])) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons]
        congr 1; congr 1
        exact update_mkPadStk_inp _ _ _ _ _
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons b t ih =>
      have hstep : padTM.step ⟨some .skip, none, mkPadStk (delimit (b :: t) ++ rest) [] [] []⟩ =
          some ⟨some .skip, none, mkPadStk (delimit t ++ rest) [] [] []⟩ := by
        change some (TM2.stepAux (padTM.m .skip) none
          (mkPadStk (true :: b :: (delimit t ++ rest)) [] [] [])) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons]
        erw [update_mkPadStk_inp, update_mkPadStk_inp]
        rfl
      exact evalsToInTime_step hstep ih

private def padTM_readBlock (x : List Bool) :
    ∀ (acc cs : List Bool),
      EvalsToInTime padTM.step
        ⟨some .readBlock, none, mkPadStk (bitEncode x) acc cs []⟩
        (some ⟨some .emitUnary, none,
          mkPadStk [] ((delimit (bitEncode x)).reverse ++ acc)
            (List.replicate x.length true ++ cs) []⟩)
        (x.length + 1) := by
  induction x with
  | nil =>
      intro acc cs
      have hstep : padTM.step ⟨some .readBlock, none, mkPadStk (bitEncode ([] : List Bool)) acc cs []⟩ =
          some ⟨some .emitUnary, none,
            mkPadStk [] ((delimit (bitEncode ([] : List Bool))).reverse ++ acc)
              (List.replicate 0 true ++ cs) []⟩ := by
        change some (TM2.stepAux (padTM.m .readBlock) none (mkPadStk [] acc cs [])) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_nil, Option.isSome_none, cond_false,
          List.tail_nil]
        erw [update_mkPadStk_inp, update_mkPadStk_revOut]
        rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons b t ih =>
      intro acc cs
      have hstep : padTM.step ⟨some .readBlock, none, mkPadStk (bitEncode (b :: t)) acc cs []⟩ =
          some ⟨some .readBlock, none,
            mkPadStk (bitEncode t) (false :: true :: b :: true :: true :: true :: acc)
              (true :: cs) []⟩ := by
        rw [bitEncode_listBool_cons]
        change some (TM2.stepAux (padTM.m .readBlock) none
          (mkPadStk (true :: b :: false :: bitEncode t) acc cs [])) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_cons, Option.isSome_some, cond_true,
          List.tail_cons]
        erw [update_mkPadStk_inp]
        simp only [mkPadStk, List.head?_cons, List.tail_cons, Option.getD_some]
        erw [update_mkPadStk_inp]
        simp only [mkPadStk, List.tail_cons]
        erw [update_mkPadStk_inp]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_cnt]
        rfl
      have hrest := ih (false :: true :: b :: true :: true :: true :: acc) (true :: cs)
      have hrev_eq :
          (delimit (bitEncode t)).reverse ++ (false :: true :: b :: true :: true :: true :: acc) =
            (delimit (bitEncode (b :: t))).reverse ++ acc := by
        rw [bitEncode_listBool_cons]
        simp [delimit, List.append_assoc]
      have hcnt_eq : List.replicate t.length true ++ (true :: cs) =
          List.replicate (b :: t).length true ++ cs := by
        rw [List.length_cons, List.replicate_succ', List.append_assoc]
        rfl
      rw [hrev_eq, hcnt_eq] at hrest
      exact evalsToInTime_step hstep hrest

private def padTM_emitUnary (k : ℕ) :
    ∀ (acc : List Bool),
      EvalsToInTime padTM.step
        ⟨some .emitUnary, none, mkPadStk [] acc (List.replicate k true) []⟩
        (some ⟨some .flush, none,
          mkPadStk [] ((bitEncode (List.replicate k true)).reverse ++ acc) [] []⟩)
        (k + 1) := by
  induction k with
  | zero =>
      intro acc
      have hstep : padTM.step ⟨some .emitUnary, none, mkPadStk [] acc [] []⟩ =
          some ⟨some .flush, none, mkPadStk [] acc [] []⟩ := by
        change some (TM2.stepAux (padTM.m .emitUnary) none (mkPadStk [] acc [] [])) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_nil, Option.isSome_none, cond_false,
          List.tail_nil]
        erw [update_mkPadStk_cnt]
        rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | succ k ih =>
      intro acc
      have hstep : padTM.step ⟨some .emitUnary, none, mkPadStk [] acc (List.replicate (k + 1) true) []⟩ =
          some ⟨some .emitUnary, none,
            mkPadStk [] (false :: true :: true :: acc) (List.replicate k true) []⟩ := by
        rw [List.replicate_succ]
        change some (TM2.stepAux (padTM.m .emitUnary) none
          (mkPadStk [] acc (true :: List.replicate k true) [])) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_cons, Option.isSome_some, cond_true,
          List.tail_cons]
        erw [update_mkPadStk_cnt]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_revOut]
        rfl
      have hrest := ih (false :: true :: true :: acc)
      have hrev_eq :
          (bitEncode (List.replicate k true)).reverse ++ (false :: true :: true :: acc) =
            (bitEncode (List.replicate (k + 1) true)).reverse ++ acc := by
        rw [List.replicate_succ, bitEncode_listBool_cons]
        simp [List.append_assoc]
      rw [hrev_eq] at hrest
      exact evalsToInTime_step hstep hrest

private def padTM_flush (ys : List Bool) :
    ∀ (acc : List Bool),
      EvalsToInTime padTM.step
        ⟨some .flush, none, mkPadStk [] ys [] acc⟩
        (some ⟨none, none, mkPadStk [] [] [] (ys.reverse ++ acc)⟩)
        (ys.length + 1) := by
  induction ys with
  | nil =>
      intro acc
      have hstep : padTM.step ⟨some .flush, none, mkPadStk [] [] [] acc⟩ =
          some ⟨none, none, mkPadStk [] [] [] acc⟩ := by
        change some (TM2.stepAux (padTM.m .flush) none (mkPadStk [] [] [] acc)) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_nil, Option.isSome_none, cond_false,
          List.tail_nil]
        erw [update_mkPadStk_revOut]
        rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons b t ih =>
      intro acc
      have hstep : padTM.step ⟨some .flush, none, mkPadStk [] (b :: t) [] acc⟩ =
          some ⟨some .flush, none, mkPadStk [] t [] (b :: acc)⟩ := by
        change some (TM2.stepAux (padTM.m .flush) none (mkPadStk [] (b :: t) [] acc)) = _
        simp only [padTM, TM2.stepAux, mkPadStk, List.head?_cons, Option.isSome_some, cond_true,
          List.tail_cons, Option.getD_some]
        erw [update_mkPadStk_revOut]
        simp only [mkPadStk]
        erw [update_mkPadStk_out]
        rfl
      have hrest := ih (b :: acc)
      have hrev_eq : t.reverse ++ b :: acc = (b :: t).reverse ++ acc := by simp
      rw [hrev_eq] at hrest
      exact evalsToInTime_step hstep hrest

private def padUnary (p : (List Bool × List Bool) × List Bool) : List Bool × List Bool :=
  (p.2, List.replicate p.2.length true)

private theorem isPolyTime_padUnary : IsPolyTime padUnary := by
  refine ⟨{
    tm := padTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 5 * Polynomial.X + Polynomial.C 5
    outputsFun := fun p => by
      change EvalsToInTime padTM.step
        (initList padTM (List.map (Equiv.refl Bool).invFun (bitEncode p)))
        (some (haltList padTM (List.map (Equiv.refl Bool).invFun (bitEncode (padUnary p)))))
        ((Polynomial.C 5 * Polynomial.X + Polynomial.C 5).eval (bitEncode p).length)
      have hinit : initList padTM (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some .skip, none, mkPadStk (delimit (bitEncode p.1) ++ bitEncode p.2) [] [] []⟩ := by
        unfold initList
        congr 1; funext k; cases k <;> simp [padTM, mkPadStk, bitEncode, BitstringEncoding.toEncoding] <;> rfl
      have hhalt : haltList padTM (List.map (Equiv.refl Bool).invFun (bitEncode (padUnary p))) =
          ⟨none, none, mkPadStk [] [] []
            (delimit (bitEncode p.2) ++ bitEncode (List.replicate p.2.length true))⟩ := by
        unfold haltList
        congr 1; funext k; cases k <;> simp [padTM, mkPadStk, padUnary, bitEncode, BitstringEncoding.toEncoding] <;> rfl
      rw [hinit, hhalt]
      have hp1 := padTM_skip (bitEncode p.1) (bitEncode p.2)
      have hp2 := padTM_readBlock p.2 [] []
      simp only [List.append_nil] at hp2
      have hp3 := padTM_emitUnary p.2.length (delimit (bitEncode p.2)).reverse
      set outBits : List Bool := delimit (bitEncode p.2) ++ bitEncode (List.replicate p.2.length true)
      have hrev_out :
          (bitEncode (List.replicate p.2.length true)).reverse ++ (delimit (bitEncode p.2)).reverse =
            outBits.reverse := by
        simp [outBits, List.reverse_append]
      rw [hrev_out] at hp3
      have hp4 := padTM_flush outBits.reverse []
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
      have hchain := ((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans _ _ _ _ _ _ hp4
      have hbound :
          outBits.length + 1 + (p.2.length + 1 + (p.2.length + 1 + ((bitEncode p.1).length + 1))) ≤
            (Polynomial.C 5 * Polynomial.X + Polynomial.C 5).eval (bitEncode p).length := by
        have hin_len : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + 3 * p.2.length := by
          change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
          rw [List.length_append, length_delimit, length_bitEncode_listBool]
        have hout_len : outBits.length = 9 * p.2.length + 1 := by
          dsimp only [outBits]
          rw [List.length_append, length_delimit, length_bitEncode_listBool,
            length_bitEncode_listBool, List.length_replicate]
          omega
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hin_len, hout_len]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end OMA_P_ne_NP_R1_H2_R1_H2_R3_H1_R1_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro I hI
  exact OMA_P_ne_NP_R1_H2_R1_H2_R3_H1_R1_H2.isPolyTime_comp_bool
    OMA_P_ne_NP_R1_H2_R1_H2_R3_H1_R1_H2.isPolyTime_padUnary hI
