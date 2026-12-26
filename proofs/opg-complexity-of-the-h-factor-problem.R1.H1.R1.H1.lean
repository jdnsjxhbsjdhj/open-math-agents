import OMAReductions.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1
import Mathlib

open Computability StateTransition Turing

namespace Turing

section CompHelpers

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]
        have := ih₂ v S
        omega
      · simp only [cond_true]
        have := ih₁ v S
        omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

def FinTM2.maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma FinTM2.stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tm.maxPushes := by
  unfold FinTM2.maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma FinTM2.iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tm.maxPushes
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      simp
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
          have hmax := tm.stmtMaxPushes_le_maxPushes l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tm.maxPushes := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tm.maxPushes :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tm.maxPushes + steps * tm.maxPushes :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tm.maxPushes := by
                rw [Nat.succ_mul]; omega

lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

lemma TM2ComputableInPolyTime.output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (Polynomial.X + h.time * Polynomial.C h.tm.maxPushes).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := FinTM2.iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by
    simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    have h1 := initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
    simpa using h1
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * h.tm.maxPushes ≤ h.time.eval (eα a).length * h.tm.maxPushes :=
    Nat.mul_le_mul_right _ hsteps
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  omega

inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

def embedLeft {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

def embedRight {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

def mkCompStk {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ βΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

lemma update_mkCompStk_left {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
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

lemma update_mkCompStk_right {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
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

lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

lemma stepAux_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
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

lemma stepAux_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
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

lemma iterate_step_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l)) :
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
      simp only [Function.iterate_zero_apply] at h
      cases h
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
          some (TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l))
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
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₁' rs S₁' h

lemma iterate_step_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l)) :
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
      simp only [Function.iterate_zero_apply] at h
      cases h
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
          some (TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l))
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
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

abbrev fintypeCompStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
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

abbrev fintypeCompLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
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

set_option maxHeartbeats 1800000 in
theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (b0 : βΓ)
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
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
  have : Fintype βΓ := Fintype.ofEquiv (M₂.Γ M₂.k₀) h2.inputAlphabet
  have : Fintype (CompStack M₁.K M₂.K) := fintypeCompStack M₁.K M₂.K
  have : Fintype (CompLabel M₁.Λ M₂.Λ) := fintypeCompLabel M₁.Λ M₂.Λ
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ βΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option βΓ × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD b0)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD b0))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List βΓ),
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
          congr 1
          congr 1
          erw [update_mkCompStk_left]
          congr 1
          funext k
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
          congr 1
          congr 1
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
  have hrev2 : ∀ (xs acc : List βΓ),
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
          congr 1
          congr 1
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
          congr 1
          congr 1
          erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let P : Polynomial ℕ := Polynomial.X + h1.time * Polynomial.C h1.tm.maxPushes
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * P + Polynomial.C 3 + h2.time.comp P
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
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
          (y.length + 1) := by
        simpa using hrev1 y []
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
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ P.eval n := h1.output_length_le_outputPoly a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp P).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end CompHelpers

end Turing

open OMA.S_opg_complexity_of_the_h_factor_problem

namespace TripartiteBase

abbrev A := Computability.Γ'
abbrev Word := List A
abbrev header := OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat

inductive ReprBits : ℕ → List Bool → Prop
  | zero : ReprBits 0 []
  | digit {n : ℕ} {bs : List Bool} (b : Bool) (tail : ReprBits n bs)
      (hp : 0 < n + n + b.toNat) : ReprBits (n + n + b.toNat) (b :: bs)

lemma repr_pos (p : PosNum) : ReprBits (p : ℕ) (Computability.encodePosNum p) := by
  induction p with
  | one => exact ReprBits.digit true .zero (by decide)
  | bit0 p ih => exact ReprBits.digit false ih (by simp)
  | bit1 p ih => exact ReprBits.digit true ih (by simp)

lemma repr_nat (n : ℕ) : ReprBits n (Computability.encodeNat n) := by
  have h (p : Num) : ReprBits (p : ℕ) (Computability.encodeNum p) := by
    cases p with
    | zero => exact .zero
    | pos p => exact repr_pos p
  have g := h (n : Num)
  rw [Num.to_of_nat] at g
  exact g

lemma ReprBits.len {n : ℕ} {bs : List Bool} (h : ReprBits n bs) : bs.length ≤ n := by
  induction h with
  | zero => exact le_rfl
  | digit b _ hp ih => rw [List.length_cons]; omega

lemma ReprBits.unique {m n : ℕ} {bs : List Bool} (hm : ReprBits m bs) (hn : ReprBits n bs) :
    m = n := by
  induction hm generalizing n with
  | zero =>
      cases hn
      rfl
  | digit b _ _ ih =>
      cases hn with
      | digit _ tail' _ =>
          rw [ih tail']

lemma encodeNat_injective : Function.Injective Computability.encodeNat := by
  intro m n h
  exact (repr_nat m).unique (h ▸ repr_nat n)

/-! ### Section 1: Graph construction and specification -/

abbrev Occ (φ : CNF) := Σ c : Fin φ.length, Fin (φ.get c).length

def occLit (φ : CNF) (i : Occ φ) : ℕ × Bool := (φ.get i.1).get i.2

def occList (φ : CNF) : List (Occ φ) :=
  (List.finRange φ.length).flatMap fun c =>
    (List.finRange (φ.get c).length).map fun k => ⟨c, k⟩

lemma occList_nodup (φ : CNF) : (occList φ).Nodup := by
  unfold occList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro c _
    exact (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl)
  · exact (List.nodup_finRange _).imp fun {c₁ c₂} hne x hx₁ hx₂ => by
      simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨k₁, rfl⟩
      rcases hx₂ with ⟨k₂, heq⟩
      exact hne (congrArg Sigma.fst heq).symm

lemma mem_occList (φ : CNF) (i : Occ φ) : i ∈ occList φ := by
  unfold occList
  rw [List.mem_flatMap]
  refine ⟨i.1, List.mem_finRange _, ?_⟩
  rw [List.mem_map]
  exact ⟨i.2, List.mem_finRange _, rfl⟩

lemma occList_map_lit (φ : CNF) : (occList φ).map (occLit φ) = φ.flatten := by
  unfold occList occLit
  rw [List.map_flatMap]
  have h1 : ∀ c : Fin φ.length,
      ((List.finRange (φ.get c).length).map fun k : Fin (φ.get c).length =>
        (φ.get c).get k) = φ.get c := fun c => List.map_get_finRange (φ.get c)
  simp only [List.map_map, Function.comp_def, h1]
  rw [List.flatMap_def, List.map_get_finRange]

lemma occList_length (φ : CNF) : (occList φ).length = φ.flatten.length := by
  simpa using congrArg List.length (occList_map_lit φ)

noncomputable def occEquiv (φ : CNF) : Fin (occList φ).length ≃ Occ φ :=
  Equiv.ofBijective (fun i => (occList φ).get i)
    ⟨fun _ _ h => ((occList_nodup φ).get_inj_iff).mp h,
     fun x => List.mem_iff_get.mp (mem_occList φ x)⟩

def nextOcc (φ : CNF) (i : Occ φ) : Occ φ :=
  ((occList φ).filter fun j => (occLit φ j).1 == (occLit φ i).1).formPerm i

inductive Vertex (M K : ℕ)
  | lv : Fin M → Vertex M K
  | lk : Fin K → Vertex M K
  | lf : Fin M → Vertex M K
  | rv : Fin M → Vertex M K
  | rk : Fin K → Vertex M K
  | rf : Fin M → Vertex M K
  | uf : Fin M → Vertex M K
  | ut : Fin M → Vertex M K
  | uk : Fin K → Vertex M K
  deriving DecidableEq

def vertexToFin {M K : ℕ} : Vertex M K → Fin (6 * M + 3 * K)
  | .lv i => ⟨i.1, by omega⟩
  | .lk c => ⟨M + c.1, by omega⟩
  | .lf i => ⟨M + K + i.1, by omega⟩
  | .rv i => ⟨2 * M + K + i.1, by omega⟩
  | .rk c => ⟨3 * M + K + c.1, by omega⟩
  | .rf i => ⟨3 * M + 2 * K + i.1, by omega⟩
  | .uf i => ⟨4 * M + 2 * K + i.1, by omega⟩
  | .ut i => ⟨5 * M + 2 * K + i.1, by omega⟩
  | .uk c => ⟨6 * M + 2 * K + c.1, by omega⟩

def finToVertex {M K : ℕ} (u : Fin (6 * M + 3 * K)) : Vertex M K :=
  if h1 : u.1 < M then .lv ⟨u.1, h1⟩
  else if h2 : u.1 < M + K then .lk ⟨u.1 - M, by omega⟩
  else if h3 : u.1 < 2 * M + K then .lf ⟨u.1 - (M + K), by omega⟩
  else if h4 : u.1 < 3 * M + K then .rv ⟨u.1 - (2 * M + K), by omega⟩
  else if h5 : u.1 < 3 * M + 2 * K then .rk ⟨u.1 - (3 * M + K), by omega⟩
  else if h6 : u.1 < 4 * M + 2 * K then .rf ⟨u.1 - (3 * M + 2 * K), by omega⟩
  else if h7 : u.1 < 5 * M + 2 * K then .uf ⟨u.1 - (4 * M + 2 * K), by omega⟩
  else if h8 : u.1 < 6 * M + 2 * K then .ut ⟨u.1 - (5 * M + 2 * K), by omega⟩
  else .uk ⟨u.1 - (6 * M + 2 * K), by omega⟩

def vertexEquiv (M K : ℕ) : Vertex M K ≃ Fin (6 * M + 3 * K) where
  toFun := vertexToFin
  invFun := finToVertex
  left_inv v := by
    cases v with
    | lv i => simp [vertexToFin, finToVertex, i.2]
    | lk c => simp [vertexToFin, finToVertex, show ¬ M + c.1 < M by omega, show M + c.1 < M + K by omega]
    | lf i =>
        simp [vertexToFin, finToVertex, show ¬ M + K + i.1 < M by omega,
          show ¬ M + K + i.1 < M + K by omega, show M + K + i.1 < 2 * M + K by omega]
    | rv i =>
        simp [vertexToFin, finToVertex, show ¬ 2 * M + K + i.1 < M by omega,
          show ¬ 2 * M + K + i.1 < M + K by omega, show ¬ 2 * M + K + i.1 < 2 * M + K by omega,
          show 2 * M + K + i.1 < 3 * M + K by omega]
    | rk c =>
        simp [vertexToFin, finToVertex, show ¬ 3 * M + K + c.1 < M by omega,
          show ¬ 3 * M + K + c.1 < M + K by omega, show ¬ 3 * M + K + c.1 < 2 * M + K by omega,
          show ¬ 3 * M + K + c.1 < 3 * M + K by omega, show 3 * M + K + c.1 < 3 * M + 2 * K by omega]
    | rf i =>
        simp [vertexToFin, finToVertex, show ¬ 3 * M + 2 * K + i.1 < M by omega,
          show ¬ 3 * M + 2 * K + i.1 < M + K by omega, show ¬ 3 * M + 2 * K + i.1 < 2 * M + K by omega,
          show ¬ 3 * M + 2 * K + i.1 < 3 * M + K by omega, show ¬ 3 * M + 2 * K + i.1 < 3 * M + 2 * K by omega,
          show 3 * M + 2 * K + i.1 < 4 * M + 2 * K by omega]
    | uf i =>
        simp [vertexToFin, finToVertex, show ¬ 4 * M + 2 * K + i.1 < M by omega,
          show ¬ 4 * M + 2 * K + i.1 < M + K by omega, show ¬ 4 * M + 2 * K + i.1 < 2 * M + K by omega,
          show ¬ 4 * M + 2 * K + i.1 < 3 * M + K by omega, show ¬ 4 * M + 2 * K + i.1 < 3 * M + 2 * K by omega,
          show ¬ 4 * M + 2 * K + i.1 < 4 * M + 2 * K by omega, show 4 * M + 2 * K + i.1 < 5 * M + 2 * K by omega]
    | ut i =>
        simp [vertexToFin, finToVertex, show ¬ 5 * M + 2 * K + i.1 < M by omega,
          show ¬ 5 * M + 2 * K + i.1 < M + K by omega, show ¬ 5 * M + 2 * K + i.1 < 2 * M + K by omega,
          show ¬ 5 * M + 2 * K + i.1 < 3 * M + K by omega, show ¬ 5 * M + 2 * K + i.1 < 3 * M + 2 * K by omega,
          show ¬ 5 * M + 2 * K + i.1 < 4 * M + 2 * K by omega, show ¬ 5 * M + 2 * K + i.1 < 5 * M + 2 * K by omega,
          show 5 * M + 2 * K + i.1 < 6 * M + 2 * K by omega]
    | uk c =>
        simp [vertexToFin, finToVertex, show ¬ 6 * M + 2 * K + c.1 < M by omega,
          show ¬ 6 * M + 2 * K + c.1 < M + K by omega, show ¬ 6 * M + 2 * K + c.1 < 2 * M + K by omega,
          show ¬ 6 * M + 2 * K + c.1 < 3 * M + K by omega, show ¬ 6 * M + 2 * K + c.1 < 3 * M + 2 * K by omega,
          show ¬ 6 * M + 2 * K + c.1 < 4 * M + 2 * K by omega, show ¬ 6 * M + 2 * K + c.1 < 5 * M + 2 * K by omega,
          show ¬ 6 * M + 2 * K + c.1 < 6 * M + 2 * K by omega]
  right_inv u := by
    unfold finToVertex
    split_ifs <;> (ext; dsimp [vertexToFin]; try omega)

noncomputable def rawAdj (φ : CNF) :
    Vertex (occList φ).length φ.length → Vertex (occList φ).length φ.length → Bool
  | .lv _, .rv _ => true
  | .lv i, .uf j => decide (i = j)
  | .lv i, .ut j => decide (i = j)
  | .lk c, .rk d => decide (c = d)
  | .lk c, .uf j => decide ((occEquiv φ j).1 = c ∧ (occLit φ (occEquiv φ j)).2 = false)
  | .lk c, .ut j => decide ((occEquiv φ j).1 = c ∧ (occLit φ (occEquiv φ j)).2 = true)
  | .lf i, .rf j => decide (i = j)
  | .lf _, .uf _ => true
  | .lf _, .ut _ => true
  | .lf _, .uk _ => true
  | .rv _, .lv _ => true
  | .rv j, .uf i => decide (occEquiv φ j = nextOcc φ (occEquiv φ i))
  | .rv j, .ut i => decide (j = i)
  | .rk c, .lk d => decide (c = d)
  | .rk _, .uf _ => true
  | .rk _, .ut _ => true
  | .rk _, .uk _ => true
  | .rf i, .lf j => decide (i = j)
  | .rf _, .uf _ => true
  | .rf _, .ut _ => true
  | .rf _, .uk _ => true
  | .uf i, .lv j => decide (j = i)
  | .uf i, .lk c => decide ((occEquiv φ i).1 = c ∧ (occLit φ (occEquiv φ i)).2 = false)
  | .uf _, .lf _ => true
  | .uf i, .rv j => decide (occEquiv φ j = nextOcc φ (occEquiv φ i))
  | .uf _, .rk _ => true
  | .uf _, .rf _ => true
  | .ut i, .lv j => decide (j = i)
  | .ut i, .lk c => decide ((occEquiv φ i).1 = c ∧ (occLit φ (occEquiv φ i)).2 = true)
  | .ut _, .lf _ => true
  | .ut i, .rv j => decide (j = i)
  | .ut _, .rk _ => true
  | .ut _, .rf _ => true
  | .uk _, .lf _ => true
  | .uk _, .rk _ => true
  | .uk _, .rf _ => true
  | _, _ => false

lemma rawAdj_symm (φ : CNF) (u v : Vertex (occList φ).length φ.length) :
    rawAdj φ u v = rawAdj φ v u := by
  cases u <;> cases v <;> simp only [rawAdj] <;>
    first | rfl | (exact decide_eq_decide.mpr eq_comm)

lemma rawAdj_loopless (φ : CNF) (u : Vertex (occList φ).length φ.length) :
    ¬ rawAdj φ u u = true := by
  cases u <;> simp [rawAdj]

noncomputable def buildGraph (φ : CNF) : GraphInput where
  order := 6 * (occList φ).length + 3 * φ.length
  adjacency u v := rawAdj φ ((vertexEquiv _ _).symm u) ((vertexEquiv _ _).symm v)
  symmetric _ _ := rawAdj_symm φ _ _
  loopless _ := rawAdj_loopless φ _

noncomputable def partToVertex (φ : CNF) :
    (((Occ φ ⊕ Fin φ.length) ⊕ Occ φ) ⊕ ((Occ φ ⊕ Fin φ.length) ⊕ Occ φ) ⊕
      ((Occ φ × Bool) ⊕ Fin φ.length)) ≃ Vertex (occList φ).length φ.length where
  toFun := fun
    | .inl (.inl (.inl i)) => .lv ((occEquiv φ).symm i)
    | .inl (.inl (.inr c)) => .lk c
    | .inl (.inr i) => .lf ((occEquiv φ).symm i)
    | .inr (.inl (.inl (.inl i))) => .rv ((occEquiv φ).symm i)
    | .inr (.inl (.inl (.inr c))) => .rk c
    | .inr (.inl (.inr i)) => .rf ((occEquiv φ).symm i)
    | .inr (.inr (.inl (i, false))) => .uf ((occEquiv φ).symm i)
    | .inr (.inr (.inl (i, true))) => .ut ((occEquiv φ).symm i)
    | .inr (.inr (.inr c)) => .uk c
  invFun := fun
    | .lv i => .inl (.inl (.inl (occEquiv φ i)))
    | .lk c => .inl (.inl (.inr c))
    | .lf i => .inl (.inr (occEquiv φ i))
    | .rv i => .inr (.inl (.inl (.inl (occEquiv φ i))))
    | .rk c => .inr (.inl (.inl (.inr c)))
    | .rf i => .inr (.inl (.inr (occEquiv φ i)))
    | .uf i => .inr (.inr (.inl (occEquiv φ i, false)))
    | .ut i => .inr (.inr (.inl (occEquiv φ i, true)))
    | .uk c => .inr (.inr (.inr c))
  left_inv := fun x => by
    rcases x with ((i | c) | i) | (((i | c) | i) | (⟨i, b⟩ | c))
    · simp
    · rfl
    · simp
    · simp
    · rfl
    · simp
    · cases b <;> simp
    · rfl
  right_inv := fun v => by cases v <;> simp

noncomputable def partEquiv (φ : CNF) :
    let C := Fin φ.length
    let I := Occ φ
    let B := (I ⊕ C) ⊕ I
    let T := (I × Bool) ⊕ C
    (B ⊕ B ⊕ T) ≃ Fin (buildGraph φ).order :=
  (partToVertex φ).trans (vertexEquiv _ _)

lemma buildGraph_spec (φ : CNF) :
    let C := Fin φ.length
    let I := Σ c : C, Fin (φ.get c).length
    let lit := fun i : I => (φ.get i.1).get i.2
    let B := (I ⊕ C) ⊕ I
    let T := (I × Bool) ⊕ C
    let V := fun i : I => (Sum.inl (.inl i) : B)
    let K := fun c : C => (Sum.inl (.inr c) : B)
    let F := fun i : I => (Sum.inr i : B)
    ∃ (xs : List I) (e : (B ⊕ B ⊕ T) ≃ Fin (buildGraph φ).order),
      let s := fun i => (xs.filter fun j => (lit j).1 == (lit i).1).formPerm i
      let L := fun i : B => e (.inl i)
      let R := fun i : B => e (.inr (.inl i))
      let U := fun t : T => e (.inr (.inr t))
      let A := (buildGraph φ).graph.Adj
      xs.Nodup ∧ (∀ i, i ∈ xs) ∧
      (∀ i j, ¬ A (L i) (L j)) ∧ (∀ i j, ¬ A (R i) (R j)) ∧
      (∀ t u, ¬ A (U t) (U u)) ∧
      (∀ i j, A (L (V i)) (R j) ↔ ∃ z, j = V z) ∧
      (∀ i t, A (L (V i)) (U t) ↔ ∃ b, t = .inl (i, b)) ∧
      (∀ j t, A (R (V j)) (U t) ↔
        ∃ i b, t = .inl (i, b) ∧ j = if b then i else s i) ∧
      (∀ c j, A (L (K c)) (R j) ↔ j = K c) ∧
      (∀ c t, A (L (K c)) (U t) ↔ ∃ i : I, i.1 = c ∧ t = .inl (i, (lit i).2)) ∧
      (∀ c t, A (R (K c)) (U t)) ∧
      (∀ i j, A (L (F i)) (R j) ↔ j = F i) ∧
      (∀ i t, A (L (F i)) (U t)) ∧ (∀ i t, A (R (F i)) (U t)) := by
  refine ⟨occList φ, partEquiv φ, occList_nodup φ, mem_occList φ, ?_⟩
  have hadj : ∀ x y, (buildGraph φ).graph.Adj (partEquiv φ x) (partEquiv φ y) ↔
      rawAdj φ (partToVertex φ x) (partToVertex φ y) = true := by
    intro x y
    change rawAdj φ ((vertexEquiv _ _).symm (vertexEquiv _ _ (partToVertex φ x)))
      ((vertexEquiv _ _).symm (vertexEquiv _ _ (partToVertex φ y))) = true ↔ _
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ((i | c) | i) ((j | d) | j) <;> (rw [hadj]; simp [partToVertex, rawAdj])
  · rintro ((i | c) | i) ((j | d) | j) <;> (rw [hadj]; simp [partToVertex, rawAdj])
  · rintro (⟨i, a⟩ | c) (⟨j, b⟩ | d)
    · cases a <;> cases b <;> (rw [hadj]; simp [partToVertex, rawAdj])
    · cases a <;> (rw [hadj]; simp [partToVertex, rawAdj])
    · cases b <;> (rw [hadj]; simp [partToVertex, rawAdj])
    · rw [hadj]; simp [partToVertex, rawAdj]
  · rintro i ((j | d) | j) <;> (rw [hadj]; simp [partToVertex, rawAdj])
  · rintro i (⟨j, b⟩ | c)
    · cases b <;> (rw [hadj]; simp [partToVertex, rawAdj]; exact eq_comm)
    · rw [hadj]; simp [partToVertex, rawAdj]
  · rintro j (⟨i, b⟩ | c)
    · cases b
      · rw [hadj]; dsimp only [partToVertex, rawAdj]
        simp only [Equiv.coe_fn_mk]
        have hi : (occEquiv φ) ((occEquiv φ).symm i) = i := (occEquiv φ).apply_symm_apply i
        have hj : (occEquiv φ) ((occEquiv φ).symm j) = j := (occEquiv φ).apply_symm_apply j
        rw [hi, hj, decide_eq_true_eq]
        simp [nextOcc, occLit]
        exact Iff.rfl
      · rw [hadj]; simp [partToVertex, rawAdj]
    · rw [hadj]; simp [partToVertex, rawAdj]
  · rintro c ((j | d) | j) <;> (rw [hadj]; simp [partToVertex, rawAdj]; try exact eq_comm)
  · rintro c (⟨i, b⟩ | d)
    · cases b
      · rw [hadj]; dsimp only [partToVertex, rawAdj]
        simp only [Equiv.coe_fn_mk]
        have hi : (occEquiv φ) ((occEquiv φ).symm i) = i := (occEquiv φ).apply_symm_apply i
        rw [hi, decide_eq_true_eq]
        simp only [occLit]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨i, h1, by simp [List.get_eq_getElem] at h2 ⊢; exact h2⟩
        · rintro ⟨k, hk, h2⟩
          obtain ⟨rfl, hb⟩ := Prod.mk.inj (Sum.inl.inj h2)
          exact ⟨hk, hb.symm⟩
      · rw [hadj]; dsimp only [partToVertex, rawAdj]
        simp only [Equiv.coe_fn_mk]
        have hi : (occEquiv φ) ((occEquiv φ).symm i) = i := (occEquiv φ).apply_symm_apply i
        rw [hi, decide_eq_true_eq]
        simp only [occLit]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨i, h1, by simp [List.get_eq_getElem] at h2 ⊢; exact h2⟩
        · rintro ⟨k, hk, h2⟩
          obtain ⟨rfl, hb⟩ := Prod.mk.inj (Sum.inl.inj h2)
          exact ⟨hk, hb.symm⟩
    · rw [hadj]; simp [partToVertex, rawAdj]
  · rintro c (⟨i, b⟩ | d)
    · cases b <;> (rw [hadj]; simp [partToVertex, rawAdj])
    · rw [hadj]; simp [partToVertex, rawAdj]
  · rintro i ((j | d) | j) <;> (rw [hadj]; simp [partToVertex, rawAdj]; try exact eq_comm)
  · rintro i (⟨j, b⟩ | c)
    · cases b <;> (rw [hadj]; simp [partToVertex, rawAdj])
    · rw [hadj]; simp [partToVertex, rawAdj]
  · rintro i (⟨j, b⟩ | c)
    · cases b <;> (rw [hadj]; simp [partToVertex, rawAdj])
    · rw [hadj]; simp [partToVertex, rawAdj]

/-! ### Section 1b: Pure combinatorial characterization of `S`, `S^T`, and `encodeGraph (buildGraph φ)` -/

def keepFirst {α : Type} [DecidableEq α] (target : α) : List α → Bool → List Bool
  | [], _ => []
  | x :: xs, found =>
      if !found && x = target then true :: keepFirst target xs true
      else false :: keepFirst target xs found

def rowS {α : Type} [DecidableEq α] (left : List α) (v : α) (right : List α) : List Bool :=
  let fR := decide (v ∈ right)
  let fL := decide (v ∈ left)
  keepFirst v left fR ++ [!(fR || fL)] ++ keepFirst v right false

def rowsAux {α : Type} [DecidableEq α] : List α → List α → List (List Bool)
  | _, [] => []
  | leftRev, v :: right =>
      rowS leftRev.reverse v right :: rowsAux (v :: leftRev) right

def matSOf {α : Type} [DecidableEq α] (vs : List α) : List (List Bool) :=
  rowsAux [] vs

lemma keepFirst_length {α : Type} [DecidableEq α] (target : α) (xs : List α) (f : Bool) :
    (keepFirst target xs f).length = xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
      unfold keepFirst
      split_ifs <;> simp [ih]

lemma keepFirst_true {α : Type} [DecidableEq α] (target : α) (xs : List α) :
    keepFirst target xs true = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [keepFirst, ih, List.replicate_succ]

lemma keepFirst_getElem_false {α : Type} [DecidableEq α] (target : α) (xs : List α)
    (k : ℕ) (hk : k < xs.length) :
    (keepFirst target xs false)[k]'(by rw [keepFirst_length]; exact hk) =
      decide (xs[k] = target ∧ ∀ j (hj : j < k), xs[j]'(Nat.lt_trans hj hk) ≠ target) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero =>
          by_cases hx : x = target
          · simp [keepFirst, hx]
          · simp [keepFirst, hx]
      | succ k =>
          by_cases hx : x = target
          · simp only [keepFirst, Bool.not_false, Bool.true_and, hx, decide_true, ↓reduceIte,
              List.getElem_cons_succ, keepFirst_true, List.getElem_replicate]
            symm
            rw [decide_eq_false_iff_not]
            rintro ⟨_, h⟩
            exact h 0 (Nat.zero_lt_succ k) rfl
          · simp only [keepFirst, Bool.not_false, Bool.true_and, hx, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
            rw [ih k (by simpa using hk)]
            congr 1
            refine propext ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj => ?_⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 (j + 1) (Nat.succ_lt_succ hj)⟩⟩
            cases j with
            | zero => exact hx
            | succ j => exact h2 j (Nat.lt_of_succ_lt_succ hj)

lemma rowS_length {α : Type} [DecidableEq α] (left : List α) (v : α) (right : List α) :
    (rowS left v right).length = left.length + 1 + right.length := by
  simp [rowS, keepFirst_length]; omega

lemma rowsAux_length {α : Type} [DecidableEq α] (leftRev right : List α) :
    (rowsAux leftRev right).length = right.length := by
  induction right generalizing leftRev with
  | nil => rfl
  | cons v right ih => simp [rowsAux, ih]

lemma rowsAux_getElem {α : Type} [DecidableEq α] (leftRev right : List α)
    (i : ℕ) (hi : i < right.length) :
    (rowsAux leftRev right)[i]'(by rw [rowsAux_length]; exact hi) =
      rowS (leftRev.reverse ++ right.take i) right[i] (right.drop (i + 1)) := by
  induction right generalizing leftRev i with
  | nil => simp at hi
  | cons v right ih =>
      cases i with
      | zero => simp [rowsAux]
      | succ i =>
          simp only [rowsAux, List.getElem_cons_succ]
          rw [ih (v :: leftRev) i (by simpa using hi)]
          simp [List.append_assoc]

lemma matSOf_length {α : Type} [DecidableEq α] (vs : List α) :
    (matSOf vs).length = vs.length := rowsAux_length [] vs

lemma matSOf_getElem {α : Type} [DecidableEq α] (vs : List α) (i : ℕ) (hi : i < vs.length) :
    (matSOf vs)[i]'(by rw [matSOf_length]; exact hi) =
      rowS (vs.take i) vs[i] (vs.drop (i + 1)) := by
  simpa [matSOf] using rowsAux_getElem [] vs i hi

lemma keepFirst_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (target : α) (xs : List α) (f : Bool) :
    keepFirst (g target) (xs.map g) f = keepFirst target xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, keepFirst, hg.eq_iff]
      split_ifs <;> simp [ih]

lemma rowS_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (left : List α) (v : α) (right : List α) :
    rowS (left.map g) (g v) (right.map g) = rowS left v right := by
  simp only [rowS, List.mem_map_of_injective hg, keepFirst_map_inj g hg]

lemma matSOf_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (vs : List α) :
    matSOf (vs.map g) = matSOf vs := by
  apply List.ext_getElem
  · simp [matSOf_length]
  · intro i hi₁ hi₂
    rw [matSOf_length] at hi₁ hi₂
    rw [matSOf_getElem _ _ hi₁, matSOf_getElem _ _ hi₂]
    rw [← List.map_take, ← List.map_drop, List.getElem_map]
    exact rowS_map_inj g hg _ _ _

lemma formPerm_finRange_filter {α : Type} [DecidableEq α] (vs : List α)
    (i j : Fin vs.length) :
    let ys := (List.finRange vs.length).filter fun k => vs[k.1] == vs[i.1]
    (rowS (vs.take i.1) vs[i.1] (vs.drop (i.1 + 1)))[j.1]'(by
      rw [rowS_length, List.length_take_of_le (Nat.le_of_lt i.2), List.length_drop]; omega) =
      decide (j = ys.formPerm i) := by
  intro ys
  have hi_le : i.1 ≤ vs.length := Nat.le_of_lt i.2
  have htake : (vs.take i.1).length = i.1 := List.length_take_of_le hi_le
  have hdrop : (vs.drop (i.1 + 1)).length = vs.length - (i.1 + 1) := List.length_drop
  have hnd : ys.Nodup := (List.nodup_finRange _).filter _
  have hi_mem : i ∈ ys := by simp [ys]
  have hys_sorted : ys.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hys_strict : ∀ {a b : ℕ} (ha : a < ys.length) (hb : b < ys.length),
      a < b → ys[a] < ys[b] := fun ha hb hab =>
    List.pairwise_iff_getElem.mp hys_sorted _ _ ha hb hab
  obtain ⟨p, hp, hpi⟩ := List.mem_iff_getElem.mp hi_mem
  have hperm : ys.formPerm i = ys[(p + 1) % ys.length]'(Nat.mod_lt _ (by omega)) := by
    have h1 := List.formPerm_apply_getElem ys hnd p hp
    rwa [hpi] at h1
  rw [hperm]
  have hmem_iff : ∀ k : Fin vs.length, k ∈ ys ↔ vs[k.1] = vs[i.1] := by
    intro k; simp [ys]
  have hhasR : (vs[i.1] ∈ vs.drop (i.1 + 1)) ↔ p + 1 < ys.length := by
    constructor
    · intro h
      rw [List.mem_iff_getElem] at h
      obtain ⟨r, hr, hvr⟩ := h
      rw [hdrop] at hr
      rw [List.getElem_drop] at hvr
      let k : Fin vs.length := ⟨i.1 + 1 + r, by omega⟩
      have hk_mem : k ∈ ys := (hmem_iff k).mpr hvr
      obtain ⟨q, hq, hqk⟩ := List.mem_iff_getElem.mp hk_mem
      have hlt : ys[p] < ys[q] := by
        rw [hpi, hqk]
        show i.1 < i.1 + 1 + r
        omega
      by_contra hge
      have hqp : q ≤ p := by omega
      rcases eq_or_lt_of_le hqp with rfl | hql
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hys_strict hq hp hql)
    · intro hp1
      have hgt : ys[p] < ys[p + 1] := hys_strict hp hp1 (Nat.lt_succ_self p)
      rw [hpi] at hgt
      have hv : vs[(ys[p + 1]).1] = vs[i.1] := (hmem_iff _).mp (List.getElem_mem hp1)
      rw [List.mem_iff_getElem]
      refine ⟨(ys[p + 1]).1 - (i.1 + 1), by rw [hdrop]; omega, ?_⟩
      rw [List.getElem_drop]
      convert hv using 2
      omega
  have hhasL : (vs[i.1] ∈ vs.take i.1) ↔ 0 < p := by
    constructor
    · intro h
      rw [List.mem_iff_getElem] at h
      obtain ⟨r, hr, hvr⟩ := h
      rw [htake] at hr
      rw [List.getElem_take] at hvr
      let k : Fin vs.length := ⟨r, by omega⟩
      have hk_mem : k ∈ ys := (hmem_iff k).mpr hvr
      obtain ⟨q, hq, hqk⟩ := List.mem_iff_getElem.mp hk_mem
      have hlt : ys[q] < ys[p] := by
        rw [hpi, hqk]
        show r < i.1
        omega
      by_contra h0
      have hp0 : p = 0 := by omega
      subst hp0
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hys_strict hp hq hqpos)
    · intro hp0
      have hlt : ys[0] < ys[p] := hys_strict (by omega) hp hp0
      rw [hpi] at hlt
      have hv : vs[(ys[0]).1] = vs[i.1] := (hmem_iff _).mp (List.getElem_mem (by omega))
      rw [List.mem_iff_getElem]
      refine ⟨(ys[0]).1, by rw [htake]; omega, ?_⟩
      rw [List.getElem_take]
      exact hv
  by_cases hp1 : p + 1 < ys.length
  · have hmod : (p + 1) % ys.length = p + 1 := Nat.mod_eq_of_lt hp1
    simp only [hmod]
    have hR : decide (vs[i.1] ∈ vs.drop (i.1 + 1)) = true := decide_eq_true (hhasR.mpr hp1)
    have hgt : i.1 < (ys[p + 1]).1 := by
      have := hys_strict hp hp1 (Nat.lt_succ_self p)
      rwa [hpi] at this
    unfold rowS
    simp only [hR, Bool.true_or, Bool.not_true, keepFirst_true]
    by_cases hj : j.1 < i.1
    · rw [List.getElem_append_left (by simp [htake]; omega)]
      rw [List.getElem_append_left (by simp [htake]; omega)]
      rw [List.getElem_replicate]
      symm; rw [decide_eq_false_iff_not]; intro he; subst he; omega
    · by_cases hjeq : j.1 = i.1
      · rw [List.getElem_append_left (by simp [htake]; omega)]
        rw [List.getElem_append_right (by simp [htake]; omega)]
        have hidx : j.1 - (vs.take i.1).length = 0 := by rw [htake]; omega
        simp only [List.length_replicate, hidx, List.getElem_singleton]
        symm; rw [decide_eq_false_iff_not]; intro he; subst he; omega
      · rw [List.getElem_append_right (by simp [htake]; omega)]
        simp only [List.length_append, List.length_replicate, List.length_singleton, htake]
        rw [keepFirst_getElem_false _ _ _ (by rw [hdrop]; omega)]
        congr 1
        refine propext ⟨?_, ?_⟩
        · rintro ⟨hv, hmin⟩
          rw [List.getElem_drop] at hv
          have hv' : vs[j.1] = vs[i.1] := by convert hv using 2; omega
          have hj_mem : j ∈ ys := (hmem_iff j).mpr hv'
          obtain ⟨q, hq, hqj⟩ := List.mem_iff_getElem.mp hj_mem
          have hqgt : p < q := by
            by_contra hle
            have hqp : q ≤ p := by omega
            rcases eq_or_lt_of_le hqp with rfl | hql
            · rw [hpi] at hqj; omega
            · have := hys_strict hq hp hql; rw [hpi, hqj] at this; omega
          have hqeq : q = p + 1 := by
            by_contra hne
            have hp1q : p + 1 < q := by omega
            have hlt1 := hys_strict hp1 hq hp1q
            rw [hqj] at hlt1
            have hbad := hmin ((ys[p + 1]).1 - (i.1 + 1)) (by omega)
            rw [List.getElem_drop] at hbad
            have hv1 : vs[(ys[p + 1]).1] = vs[i.1] := (hmem_iff _).mp (List.getElem_mem hp1)
            exact hbad (by convert hv1 using 2; omega)
          subst hqeq; exact hqj.symm
        · intro he; subst he
          refine ⟨?_, ?_⟩
          · rw [List.getElem_drop]
            have hv1 : vs[(ys[p + 1]).1] = vs[i.1] := (hmem_iff _).mp (List.getElem_mem hp1)
            convert hv1 using 2; omega
          · intro r hr hvr
            rw [List.getElem_drop] at hvr
            let k : Fin vs.length := ⟨i.1 + 1 + r, by omega⟩
            have hk_mem : k ∈ ys := (hmem_iff k).mpr hvr
            obtain ⟨q, hq, hqk⟩ := List.mem_iff_getElem.mp hk_mem
            have h1 : ys[p] < ys[q] := by rw [hpi, hqk]; show i.1 < i.1 + 1 + r; omega
            have h2 : ys[q] < ys[p + 1] := by rw [hqk]; show i.1 + 1 + r < (ys[p + 1]).1; omega
            have hlt1 : p < q := by
              by_contra hle
              rcases eq_or_lt_of_le (show q ≤ p by omega) with rfl | hql
              · exact lt_irrefl _ h1
              · exact lt_asymm h1 (hys_strict hq hp hql)
            have hlt2 : q < p + 1 := by
              by_contra hle
              rcases eq_or_lt_of_le (show p + 1 ≤ q by omega) with rfl | hql
              · exact lt_irrefl _ h2
              · exact lt_asymm h2 (hys_strict hp1 hq hql)
            omega
  · have hmod : (p + 1) % ys.length = 0 := by
      have : p + 1 = ys.length := by omega
      rw [this, Nat.mod_self]
    simp only [hmod]
    have hR : decide (vs[i.1] ∈ vs.drop (i.1 + 1)) = false := decide_eq_false (mt hhasR.mp hp1)
    by_cases hp0 : 0 < p
    · have hL : decide (vs[i.1] ∈ vs.take i.1) = true := decide_eq_true (hhasL.mpr hp0)
      have hlt0 : (ys[0]).1 < i.1 := by
        have := hys_strict (by omega) hp hp0
        rwa [hpi] at this
      unfold rowS
      simp only [hR, hL, Bool.false_or, Bool.not_true]
      by_cases hj : j.1 < i.1
      · rw [List.getElem_append_left (by rw [List.length_append, keepFirst_length, htake, List.length_singleton]; omega)]
        rw [List.getElem_append_left (by rw [keepFirst_length, htake]; omega)]
        rw [keepFirst_getElem_false _ _ _ (by rw [htake]; exact hj)]
        congr 1
        refine propext ⟨?_, ?_⟩
        · rintro ⟨hv, hmin⟩
          rw [List.getElem_take] at hv
          have hj_mem : j ∈ ys := (hmem_iff j).mpr hv
          obtain ⟨q, hq, hqj⟩ := List.mem_iff_getElem.mp hj_mem
          have hq0 : q = 0 := by
            by_contra hne
            have hlt : ys[0] < ys[q] := hys_strict (by omega) hq (by omega)
            rw [hqj] at hlt
            have hbad := hmin (ys[0]).1 hlt
            rw [List.getElem_take] at hbad
            exact hbad ((hmem_iff _).mp (List.getElem_mem (by omega)))
          subst hq0; exact hqj.symm
        · intro he; subst he
          refine ⟨by rw [List.getElem_take]; exact (hmem_iff _).mp (List.getElem_mem (by omega)), ?_⟩
          intro r hr hvr
          rw [List.getElem_take] at hvr
          let k : Fin vs.length := ⟨r, by omega⟩
          have hk_mem : k ∈ ys := (hmem_iff k).mpr hvr
          obtain ⟨q, hq, hqk⟩ := List.mem_iff_getElem.mp hk_mem
          have hlt : ys[q] < ys[0] := by rw [hqk]; exact hr
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hys_strict (by omega) hq hqpos)
      · by_cases hjeq : j.1 = i.1
        · rw [List.getElem_append_left (by rw [List.length_append, keepFirst_length, htake, List.length_singleton]; omega)]
          rw [List.getElem_append_right (by rw [keepFirst_length, htake]; omega)]
          have hidx : j.1 - (keepFirst vs[i.1] (vs.take i.1) false).length = 0 := by
            rw [keepFirst_length, htake]; omega
          simp only [hidx, List.getElem_singleton]
          symm; rw [decide_eq_false_iff_not]; intro he; subst he; omega
        · rw [List.getElem_append_right (by rw [List.length_append, keepFirst_length, htake, List.length_singleton]; omega)]
          rw [keepFirst_getElem_false _ _ _ (by rw [List.length_append, keepFirst_length, htake, List.length_singleton, hdrop]; omega)]
          have hno : ¬ (vs.drop (i.1 + 1))[j.1 - ((keepFirst vs[i.1] (vs.take i.1) false).length + 1)]'(by
              rw [keepFirst_length, htake, hdrop]; omega) = vs[i.1] := by
            intro h
            have hmem : vs[i.1] ∈ vs.drop (i.1 + 1) := h ▸ List.getElem_mem _
            exact hp1 (hhasR.mp hmem)
          simp only [List.length_append, List.length_singleton, hno, false_and, decide_false]
          symm; rw [decide_eq_false_iff_not]; intro he; subst he; omega
    · have hpzero : p = 0 := by omega
      subst hpzero
      have hL : decide (vs[i.1] ∈ vs.take i.1) = false := decide_eq_false (mt hhasL.mp hp0)
      unfold rowS
      simp only [hR, hL, Bool.false_or, Bool.not_false]
      rw [hpi]
      by_cases hj : j.1 < i.1
      · rw [List.getElem_append_left (by rw [List.length_append, keepFirst_length, htake, List.length_singleton]; omega)]
        rw [List.getElem_append_left (by rw [keepFirst_length, htake]; omega)]
        rw [keepFirst_getElem_false _ _ _ (by rw [htake]; exact hj)]
        have hno : ¬ (vs.take i.1)[j.1]'(by rw [htake]; omega) = vs[i.1] := by
          intro h
          have hmem : vs[i.1] ∈ vs.take i.1 := h ▸ List.getElem_mem _
          exact hp0 (hhasL.mp hmem)
        simp only [hno, false_and, decide_false]
        symm; rw [decide_eq_false_iff_not]; intro he; subst he; omega
      · by_cases hjeq : j.1 = i.1
        · rw [List.getElem_append_left (by rw [List.length_append, keepFirst_length, htake, List.length_singleton]; omega)]
          rw [List.getElem_append_right (by rw [keepFirst_length, htake]; omega)]
          have hidx : j.1 - (keepFirst vs[i.1] (vs.take i.1) false).length = 0 := by
            rw [keepFirst_length, htake]; omega
          simp only [hidx, List.getElem_singleton]
          symm; exact decide_eq_true (Fin.ext hjeq)
        · rw [List.getElem_append_right (by rw [List.length_append, keepFirst_length, htake, List.length_singleton]; omega)]
          rw [keepFirst_getElem_false _ _ _ (by rw [List.length_append, keepFirst_length, htake, List.length_singleton, hdrop]; omega)]
          have hno : ¬ (vs.drop (i.1 + 1))[j.1 - ((keepFirst vs[i.1] (vs.take i.1) false).length + 1)]'(by
              rw [keepFirst_length, htake, hdrop]; omega) = vs[i.1] := by
            intro h
            have hmem : vs[i.1] ∈ vs.drop (i.1 + 1) := h ▸ List.getElem_mem _
            exact hp1 (hhasR.mp hmem)
          simp only [List.length_append, List.length_singleton, hno, false_and, decide_false]
          symm; rw [decide_eq_false_iff_not]; intro he; subst he; omega

lemma formPerm_map_equiv {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (l : List α) (x : α) :
    (l.map e).formPerm (e x) = e (l.formPerm x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
          simp only [List.map_cons, List.formPerm_cons_cons, Equiv.Perm.mul_apply]
          rw [← List.map_cons, ih]
          by_cases h1 : (b :: l).formPerm x = a
          · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : (b :: l).formPerm x = b
            · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (e.injective.ne h1) (e.injective.ne h2)]

lemma matSOf_cnf_row (φ : CNF) (i : Fin (occList φ).length) :
    let vs := φ.flatten.map fun lit => Computability.encodeNat lit.1
    (matSOf vs)[i.1]'(by rw [matSOf_length, List.length_map, ← occList_length]; exact i.2) =
      List.ofFn fun j : Fin (occList φ).length =>
        decide (occEquiv φ j = nextOcc φ (occEquiv φ i)) := by
  intro vs
  have hlen : vs.length = (occList φ).length := by rw [List.length_map, occList_length]
  let vsNat : List ℕ := φ.flatten.map Prod.fst
  have hmap : matSOf vs = matSOf vsNat := by
    have hvs : vs = vsNat.map Computability.encodeNat := by
      dsimp only [vs, vsNat]
      rw [List.map_map]
      rfl
    rw [hvs]
    exact matSOf_map_inj Computability.encodeNat encodeNat_injective vsNat
  have hlenN : vsNat.length = (occList φ).length := by rw [List.length_map, occList_length]
  have hgetN : ∀ k : Fin (occList φ).length,
      vsNat[k.1]'(by omega) = (occLit φ (occEquiv φ k)).1 := by
    intro k
    have hml := occList_map_lit φ
    have h1 : (φ.flatten)[k.1]'(by rw [← occList_length]; exact k.2) =
        occLit φ (occEquiv φ k) := by
      have h2 := congrArg (fun l => l[k.1]?) hml
      simp only [List.getElem?_map, List.getElem?_eq_getElem k.2,
        List.getElem?_eq_getElem (show k.1 < φ.flatten.length by rw [← occList_length]; exact k.2),
        Option.map_some, Option.some.injEq] at h2
      exact h2.symm
    simp only [vsNat, List.getElem_map, h1]
  have hrow : (matSOf vs)[i.1]'(by rw [matSOf_length, hlen]; exact i.2) =
      rowS (vsNat.take i.1) (vsNat[i.1]'(by omega)) (vsNat.drop (i.1 + 1)) := by
    have h1 : (matSOf vs)[i.1]'(by rw [matSOf_length, hlen]; exact i.2) =
        (matSOf vsNat)[i.1]'(by rw [matSOf_length, hlenN]; exact i.2) := by
      simp only [hmap]
    rw [h1]
    exact matSOf_getElem vsNat i.1 (by omega)
  rw [hrow]
  apply List.ext_getElem
  · rw [rowS_length, List.length_take_of_le (by omega), List.length_drop, List.length_ofFn]
    omega
  · intro j hj₁ hj₂
    rw [List.length_ofFn] at hj₂
    simp only [List.getElem_ofFn]
    let i' : Fin vsNat.length := ⟨i.1, by omega⟩
    let j' : Fin vsNat.length := ⟨j, by omega⟩
    have hff := formPerm_finRange_filter vsNat i' j'
    dsimp only at hff
    rw [hff]
    congr 1
    let ys := (List.finRange (occList φ).length).filter fun k =>
      (occLit φ (occEquiv φ k)).1 == (occLit φ (occEquiv φ i)).1
    have hcast : ∀ (e : Fin vsNat.length ≃ Fin (occList φ).length),
        (∀ x : Fin vsNat.length, (e x).1 = x.1) →
        ((List.finRange vsNat.length).filter fun k => vsNat[k.1] == vsNat[i'.1]).map e = ys := by
      intro e he
      have hfr : (List.finRange vsNat.length).map e = List.finRange (occList φ).length := by
        apply List.ext_getElem
        · simp [hlenN]
        · intro k hk₁ hk₂
          rw [List.length_map, List.length_finRange] at hk₁
          simp only [List.getElem_map, List.getElem_finRange]
          ext; simpa using he ⟨k, hk₁⟩
      unfold ys
      rw [← hfr, List.filter_map]
      congr 1
      congr 1
      funext k
      have hk := hgetN (e k)
      have hi := hgetN i
      have hke : (e k).1 = k.1 := he k
      simp only [Function.comp_def, ← hi, ← hk, hke, i']
    let eCast : Fin vsNat.length ≃ Fin (occList φ).length := finCongr hlenN
    have hys_eq : ((List.finRange vsNat.length).filter fun k => vsNat[k.1] == vsNat[i'.1]).map eCast = ys :=
      hcast eCast (fun _ => rfl)
    have hys_occ : ys.map (occEquiv φ) =
        (occList φ).filter fun x => (occLit φ x).1 == (occLit φ (occEquiv φ i)).1 := by
      have hmap_fr : (List.finRange (occList φ).length).map (occEquiv φ) = occList φ := by
        apply List.ext_getElem <;> simp [occEquiv]
      calc ys.map (occEquiv φ)
          = ((List.finRange (occList φ).length).map (occEquiv φ)).filter
              (fun x => (occLit φ x).1 == (occLit φ (occEquiv φ i)).1) := by
                rw [List.filter_map]; rfl
        _ = (occList φ).filter fun x => (occLit φ x).1 == (occLit φ (occEquiv φ i)).1 := by
              rw [hmap_fr]
    have hperm1 := formPerm_map_equiv eCast
      ((List.finRange vsNat.length).filter fun k => vsNat[k.1] == vsNat[i'.1]) i'
    rw [hys_eq] at hperm1
    have hperm2 := formPerm_map_equiv (occEquiv φ) ys i
    rw [hys_occ] at hperm2
    apply propext
    have hej : eCast j' = ⟨j, hj₂⟩ := rfl
    have hei : eCast i' = i := rfl
    rw [← (eCast.trans (occEquiv φ)).injective.eq_iff]
    dsimp only [Equiv.trans_apply]
    rw [hej, ← hperm1, hei, ← hperm2]
    rfl

lemma matSOf_cnf_rev_flat (φ : CNF) :
    let vs := φ.flatten.map fun lit => Computability.encodeNat lit.1
    (matSOf (vs.reverse.map List.reverse)).flatten.reverse =
      (List.ofFn fun j : Fin (occList φ).length =>
        List.ofFn fun i : Fin (occList φ).length =>
          decide (occEquiv φ j = nextOcc φ (occEquiv φ i))).flatten := by
  intro vs
  have hmapRev : matSOf (vs.reverse.map List.reverse) = matSOf vs.reverse :=
    matSOf_map_inj List.reverse List.reverse_injective vs.reverse
  rw [hmapRev]
  let vsNat : List ℕ := φ.flatten.map Prod.fst
  have hmapN : matSOf vs.reverse = matSOf vsNat.reverse := by
    have hvs : vs.reverse = vsNat.reverse.map Computability.encodeNat := by
      rw [List.map_reverse]
      dsimp only [vs, vsNat]
      rw [List.map_map]
      rfl
    rw [hvs]
    exact matSOf_map_inj Computability.encodeNat encodeNat_injective vsNat.reverse
  rw [hmapN]
  have hlenN : vsNat.length = (occList φ).length := by
    rw [List.length_map, occList_length]
  have hM : (matSOf vsNat.reverse).length = (occList φ).length := by
    rw [matSOf_length, List.length_reverse, hlenN]
  have hrowLen : ∀ r ∈ matSOf vsNat.reverse, r.length = (occList φ).length := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [matSOf_getElem _ k (by rw [matSOf_length] at hk; exact hk), rowS_length,
      List.length_take_of_le (by rw [matSOf_length] at hk; omega), List.length_drop,
      List.length_reverse, hlenN]
    rw [matSOf_length, List.length_reverse, hlenN] at hk
    omega
  have hflatLen : ∀ (L : List (List Bool)) (n : ℕ),
      (∀ r ∈ L, r.length = n) → L.flatten.length = L.length * n := by
    intro L n hL
    induction L with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatten_cons, List.length_append, hL x (by simp),
          ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
        omega
  have hflatGet : ∀ (L : List (List Bool)) (n : ℕ) (hL : ∀ r ∈ L, r.length = n)
      (r c : ℕ) (hr : r < L.length) (hc : c < n),
      L.flatten[r * n + c]'(by rw [hflatLen L n hL]; nlinarith) =
        L[r][c]'(by rw [hL _ (List.getElem_mem hr)]; exact hc) := by
    intro L n hL
    induction L with
    | nil => intro r c hr; simp at hr
    | cons x xs ih =>
        intro r c hr hc
        have hx : x.length = n := hL x (by simp)
        cases r with
        | zero =>
            simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons]
            rw [List.getElem_append_left (by omega)]
            rfl
        | succ r =>
            simp only [List.flatten_cons, Nat.succ_mul]
            rw [List.getElem_append_right (by omega)]
            have hidx : r * n + n + c - x.length = r * n + c := by omega
            simp only [hidx]
            exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) r c (by simpa using hr) hc
  let M := (occList φ).length
  have hlen_flat : (matSOf vsNat.reverse).flatten.length = M * M := by
    rw [hflatLen _ M hrowLen, hM]
  have hRHSlen : ((List.ofFn fun j : Fin M =>
      List.ofFn fun i : Fin M => decide (occEquiv φ j = nextOcc φ (occEquiv φ i))).flatten).length =
      M * M := by
    rw [hflatLen _ M (by simp), List.length_ofFn]
  apply List.ext_getElem
  · rw [List.length_reverse, hlen_flat, hRHSlen]
  · intro idx h1 h2
    rw [hRHSlen] at h2
    have hMpos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · simp [h0] at h2
      · exact hpos
    let j := idx / M
    let i := idx % M
    have hj : j < M := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h2)
    have hi : i < M := Nat.mod_lt idx hMpos
    have hidx_eq : idx = j * M + i := (Nat.div_add_mod' idx M).symm
    have hR : (List.ofFn fun j : Fin M =>
        List.ofFn fun i : Fin M => decide (occEquiv φ j = nextOcc φ (occEquiv φ i))).flatten[idx] =
        decide (occEquiv φ ⟨j, hj⟩ = nextOcc φ (occEquiv φ ⟨i, hi⟩)) := by
      have hstep := hflatGet (List.ofFn fun j : Fin M =>
        List.ofFn fun i : Fin M => decide (occEquiv φ j = nextOcc φ (occEquiv φ i)))
        M (by simp) j i (by simp [hj]) hi
      simp only [List.getElem_ofFn] at hstep
      convert hstep using 2
    rw [hR, List.getElem_reverse]
    have hrev_idx : (matSOf vsNat.reverse).flatten.length - 1 - idx =
        (M - 1 - j) * M + (M - 1 - i) := by
      rw [hlen_flat]
      have h1' : (M - 1 - j) * M + j * M = (M - 1) * M := by
        rw [← Nat.add_mul, show M - 1 - j + j = M - 1 by omega]
      have h2' : (M - 1) * M + M = M * M := by
        calc (M - 1) * M + M = (M - 1 + 1) * M := by rw [Nat.add_one_mul]
          _ = M * M := by rw [Nat.sub_add_cancel hMpos]
      omega
    have hMj : M - 1 - j < M := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hMpos Nat.one_pos)
    have hMi : M - 1 - i < M := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hMpos Nat.one_pos)
    have hL : (matSOf vsNat.reverse).flatten[(matSOf vsNat.reverse).flatten.length - 1 - idx]'(by
          rw [hlen_flat]; omega) =
        ((matSOf vsNat.reverse)[M - 1 - j]'(by rw [hM]; exact hMj))[M - 1 - i]'(by
          rw [hrowLen _ (List.getElem_mem (by rw [hM]; exact hMj))]; exact hMi) := by
      convert hflatGet (matSOf vsNat.reverse) M hrowLen (M - 1 - j) (M - 1 - i)
        (by rw [hM]; exact hMj) hMi using 2
    rw [hL]
    have hrowR : (matSOf vsNat.reverse)[M - 1 - j]'(by rw [hM]; exact hMj) =
        rowS (vsNat.reverse.take (M - 1 - j))
          (vsNat.reverse[M - 1 - j]'(by rw [List.length_reverse, hlenN]; exact hMj))
          (vsNat.reverse.drop (M - 1 - j + 1)) :=
      matSOf_getElem vsNat.reverse (M - 1 - j) (by rw [List.length_reverse, hlenN]; exact hMj)
    simp only [hrowR]
    let jR : Fin vsNat.reverse.length := ⟨M - 1 - j, by rw [List.length_reverse, hlenN]; omega⟩
    let iR : Fin vsNat.reverse.length := ⟨M - 1 - i, by rw [List.length_reverse, hlenN]; omega⟩
    have hff := formPerm_finRange_filter vsNat.reverse jR iR
    dsimp only at hff
    rw [hff]
    congr 1
    have hlenR : vsNat.reverse.length = M := by rw [List.length_reverse, hlenN]
    let revEquiv : Fin M ≃ Fin vsNat.reverse.length :=
      { toFun := fun k => ⟨M - 1 - k.1, by rw [hlenR]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hMpos Nat.one_pos)⟩
        invFun := fun k => ⟨M - 1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hMpos Nat.one_pos)⟩
        left_inv := fun k => by ext; dsimp; have := k.2; omega
        right_inv := fun k => by ext; dsimp; have hk : k.1 < M := hlenR ▸ k.2; omega }
    have hgetN : ∀ k : Fin M, vsNat[k.1]'(by omega) = (occLit φ (occEquiv φ k)).1 := by
      intro k
      have hml := occList_map_lit φ
      have h1' : (φ.flatten)[k.1]'(by rw [← occList_length]; exact k.2) =
          occLit φ (occEquiv φ k) := by
        have h2' := congrArg (fun l => l[k.1]?) hml
        simp only [List.getElem?_map, List.getElem?_eq_getElem k.2,
          List.getElem?_eq_getElem (show k.1 < φ.flatten.length by rw [← occList_length]; exact k.2),
          Option.map_some, Option.some.injEq] at h2'
        exact h2'.symm
      simp only [vsNat, List.getElem_map, h1']
    let ysOcc := (occList φ).filter fun x =>
      (occLit φ x).1 == (occLit φ (occEquiv φ ⟨j, hj⟩)).1
    let ysR := (List.finRange vsNat.reverse.length).filter fun k =>
      vsNat.reverse[k.1] == vsNat.reverse[jR.1]
    have hysR_map : ysR.map (occEquiv φ ∘ revEquiv.symm) = ysOcc.reverse := by
      have hmap_fr : (List.finRange vsNat.reverse.length).map (occEquiv φ ∘ revEquiv.symm) =
          (occList φ).reverse := by
        apply List.ext_getElem
        · simp [hlenN, M]
        · intro k hk₁ hk₂
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_reverse,
            Function.comp_def, revEquiv, occEquiv]
          rfl
      rw [← List.filter_reverse, ← hmap_fr, List.filter_map]
      congr 1
      unfold ysR
      congr 1
      funext k
      have hvk : vsNat.reverse[k.1] = (occLit φ (occEquiv φ (revEquiv.symm k))).1 := by
        rw [List.getElem_reverse]
        convert hgetN (revEquiv.symm k) using 2
        simp [revEquiv, hlenN, M]
      have hvj : vsNat.reverse[jR.1] = (occLit φ (occEquiv φ ⟨j, hj⟩)).1 := by
        rw [List.getElem_reverse]
        convert hgetN ⟨j, hj⟩ using 2
        simp [jR, hlenN, M]; omega
      simp [Function.comp_def, hvk, hvj]
    have hpermR := formPerm_map_equiv (revEquiv.symm.trans (occEquiv φ)) ysR jR
    have hmap_eq : ysR.map (revEquiv.symm.trans (occEquiv φ)) = ysOcc.reverse := hysR_map
    rw [hmap_eq, List.formPerm_reverse] at hpermR
    have heq_j : (revEquiv.symm.trans (occEquiv φ)) jR = occEquiv φ ⟨j, hj⟩ := by
      dsimp only [Equiv.trans_apply, revEquiv, jR]
      congr 1; ext; dsimp; omega
    have heq_i : (revEquiv.symm.trans (occEquiv φ)) iR = occEquiv φ ⟨i, hi⟩ := by
      dsimp only [Equiv.trans_apply, revEquiv, iR]
      congr 1; ext; dsimp; omega
    rw [heq_j] at hpermR
    have hiff1 : (iR = ysR.formPerm jR) ↔
        (occEquiv φ ⟨i, hi⟩ = ysOcc.formPerm⁻¹ (occEquiv φ ⟨j, hj⟩)) := by
      rw [← (revEquiv.symm.trans (occEquiv φ)).injective.eq_iff, heq_i, hpermR]
    apply propext
    rw [hiff1, Equiv.Perm.eq_inv_iff_eq]
    by_cases hvar : (occLit φ (occEquiv φ ⟨i, hi⟩)).1 = (occLit φ (occEquiv φ ⟨j, hj⟩)).1
    · have hys_eq : ysOcc =
          (occList φ).filter fun x => (occLit φ x).1 == (occLit φ (occEquiv φ ⟨i, hi⟩)).1 := by
        simp [ysOcc, hvar]
      rw [hys_eq]
      exact eq_comm
    · constructor
      · intro h
        have hmem_j : occEquiv φ ⟨j, hj⟩ ∈ ysOcc := by simp [ysOcc, mem_occList]
        have hnot : occEquiv φ ⟨i, hi⟩ ∉ ysOcc := by simp [ysOcc, hvar]
        have hfix : ysOcc.formPerm (occEquiv φ ⟨i, hi⟩) = occEquiv φ ⟨i, hi⟩ :=
          List.formPerm_apply_of_notMem hnot
        rw [hfix] at h
        exact absurd (h ▸ hmem_j) hnot
      · intro h
        have hmem_i : occEquiv φ ⟨i, hi⟩ ∈
            ((occList φ).filter fun x => (occLit φ x).1 == (occLit φ (occEquiv φ ⟨i, hi⟩)).1) := by
          simp [mem_occList]
        have hmem_next : nextOcc φ (occEquiv φ ⟨i, hi⟩) ∈
            ((occList φ).filter fun x => (occLit φ x).1 == (occLit φ (occEquiv φ ⟨i, hi⟩)).1) :=
          List.formPerm_apply_mem_of_mem hmem_i
        rw [← h] at hmem_next
        simp only [List.mem_filter, beq_iff_eq] at hmem_next
        exact absurd hmem_next.2.symm hvar

/-! ### Section 1c: Intermediate data types and `encodeGraph (buildGraph φ)` decomposition -/

structure Parsed where
  pols : List (List Bool)
  vars : List (List Bool)

def parseCNF (φ : CNF) : Parsed where
  pols := φ.map fun c => c.map Prod.snd
  vars := φ.flatten.map fun lit => Computability.encodeNat lit.1

def encodePols (pols : List (List Bool)) : Word :=
  pols.flatMap fun c => c.map .bit ++ [.comma]

def encodeVars (vars : List (List Bool)) : Word :=
  vars.flatMap fun v => v.map .bit ++ [.comma]

def encodeParsed (p : Parsed) : Word :=
  encodePols p.pols ++ [.ket] ++ encodeVars p.vars

structure WithS where
  pols : List (List Bool)
  flatS : List Bool
  flatST : List Bool

def computeWithS (p : Parsed) : WithS where
  pols := p.pols
  flatS := (matSOf p.vars).flatten
  flatST := (matSOf (p.vars.reverse.map List.reverse)).flatten.reverse

def encodeWithS (w : WithS) : Word :=
  encodePols w.pols ++ [.ket] ++ w.flatS.map .bit ++ [.ket] ++ w.flatST.map .bit

def fillW (n : ℕ) (b : Bool) : Word := List.replicate n (.bit b)

def idRowW (idx len : ℕ) : Word :=
  fillW idx false ++ [.bit true] ++ fillW (len - 1 - idx) false

def clausePolW (pols : List (List Bool)) (c : ℕ) (b : Bool) : Word :=
  (pols.take c).flatten.map (fun _ => .bit false) ++
    (match pols[c]? with
     | some cl => cl.map (fun p => .bit (p == b))
     | none => []) ++
    (pols.drop (c + 1)).flatten.map (fun _ => .bit false)

def occClauseW (K c : ℕ) (p target : Bool) : Word :=
  if p == target then idRowW c K else fillW K false

lemma ofFn_vertex {α : Type*} {M K : ℕ} (g : Vertex M K → α) :
    List.ofFn (fun u : Fin (6 * M + 3 * K) => g ((vertexEquiv M K).symm u)) =
      List.ofFn (fun i : Fin M => g (.lv i)) ++
      List.ofFn (fun c : Fin K => g (.lk c)) ++
      List.ofFn (fun i : Fin M => g (.lf i)) ++
      List.ofFn (fun i : Fin M => g (.rv i)) ++
      List.ofFn (fun c : Fin K => g (.rk c)) ++
      List.ofFn (fun i : Fin M => g (.rf i)) ++
      List.ofFn (fun i : Fin M => g (.uf i)) ++
      List.ofFn (fun i : Fin M => g (.ut i)) ++
      List.ofFn (fun c : Fin K => g (.uk c)) := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, vertexEquiv, Equiv.coe_fn_symm_mk, finToVertex]
    split_ifs with c1 c2 c3 c4 c5 c6 c7 c8
    · iterate 8 rw [List.getElem_append_left (by simp; omega)]
      simp
    · iterate 7 rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    · iterate 6 rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    · iterate 5 rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; congr 1; ext; dsimp; omega
    · iterate 4 rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; congr 1; ext; dsimp; omega
    · iterate 3 rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; congr 1; ext; dsimp; omega
    · iterate 2 rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; congr 1; ext; dsimp; omega
    · rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; congr 1; ext; dsimp; omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; congr 1; ext; dsimp; omega

lemma ofFn_idRow {n : ℕ} (i : Fin n) :
    List.ofFn (fun j : Fin n => Γ'.bit (decide (i = j))) = idRowW i.1 n := by
  apply List.ext_getElem
  · simp [idRowW, fillW]; omega
  · intro j h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, idRowW, fillW]
    by_cases hlt : j < i.1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      have : i ≠ ⟨j, h1⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [this]
    · by_cases heq : j = i.1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, show j - i.1 = 0 by omega, List.getElem_singleton]
        have : i = ⟨j, h1⟩ := Fin.ext heq.symm
        simp [this]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        have : i ≠ ⟨j, h1⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [this]

lemma ofFn_idRow_symm {n : ℕ} (i : Fin n) :
    List.ofFn (fun j : Fin n => Γ'.bit (decide (j = i))) = idRowW i.1 n := by
  convert ofFn_idRow i using 2
  funext j; simp [eq_comm]

lemma ofFn_const {n : ℕ} (b : Bool) :
    List.ofFn (fun _ : Fin n => Γ'.bit b) = fillW n b := by
  simp [fillW]

lemma ofFn_clausePol (φ : CNF) (c : Fin φ.length) (b : Bool) :
    List.ofFn (fun j : Fin (occList φ).length =>
      Γ'.bit (decide ((occEquiv φ j).1 = c ∧ (occLit φ (occEquiv φ j)).2 = b))) =
      clausePolW (φ.map fun cl => cl.map Prod.snd) c.1 b := by
  have hmap : List.ofFn (fun j : Fin (occList φ).length =>
      Γ'.bit (decide ((occEquiv φ j).1 = c ∧ (occLit φ (occEquiv φ j)).2 = b))) =
      (occList φ).map fun x => Γ'.bit (decide (x.1 = c ∧ (occLit φ x).2 = b)) := by
    apply List.ext_getElem <;> simp [occEquiv]
  rw [hmap]
  unfold occList
  rw [List.map_flatMap]
  have htk : ((List.finRange φ.length).take c.1).length = c.1 := by
    rw [List.length_take_of_le (by rw [List.length_finRange]; exact Nat.le_of_lt c.2)]
  have hfin : List.finRange φ.length =
      (List.finRange φ.length).take c.1 ++ [c] ++ (List.finRange φ.length).drop (c.1 + 1) := by
    apply List.ext_getElem
    · simp [htk]; omega
    · intro k h1 h2
      simp only [List.length_finRange] at h1
      simp only [List.getElem_finRange]
      by_cases hlt : k < c.1
      · rw [List.getElem_append_left (by simp [htk]; omega), List.getElem_append_left (by simp [htk]; omega),
          List.getElem_take, List.getElem_finRange]
      · by_cases heq : k = c.1
        · rw [List.getElem_append_left (by simp [htk]; omega), List.getElem_append_right (by simp [htk]; omega)]
          simp only [htk, show k - c.1 = 0 by omega, List.getElem_singleton]
          exact Fin.ext heq
        · rw [List.getElem_append_right (by simp [htk]; omega), List.getElem_drop, List.getElem_finRange]
          simp only [List.length_append, htk, List.length_singleton]
          ext; dsimp; omega
  rw [hfin, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  unfold clausePolW
  have hmid :
      (List.map (fun x => Γ'.bit (decide (x.1 = c ∧ (occLit φ x).2 = b)))
        (List.map (fun k => (⟨c, k⟩ : Occ φ)) (List.finRange (φ.get c).length))) =
      (match (φ.map fun cl => cl.map Prod.snd)[c.1]? with
       | some cl => cl.map (fun p => .bit (p == b))
       | none => []) := by
    have hget : (φ.map fun cl => cl.map Prod.snd)[c.1]? = some ((φ.get c).map Prod.snd) := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp
    rw [hget]
    simp only [List.map_map, Function.comp_def]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.length_map, List.length_finRange] at h₁
      simp only [List.getElem_map, List.getElem_finRange, occLit, List.get_eq_getElem,
        Fin.val_cast, true_and]
      cases (φ[c.1])[i].2 <;> cases b <;> rfl
  have hpre :
      ((List.finRange φ.length).take c.1).flatMap (fun d =>
        List.map (fun x => Γ'.bit (decide (x.1 = c ∧ (occLit φ x).2 = b)))
          (List.map (fun k => (⟨d, k⟩ : Occ φ)) (List.finRange (φ.get d).length))) =
      ((φ.map fun cl => cl.map Prod.snd).take c.1).flatten.map (fun _ => Γ'.bit false) := by
    have hstep : ∀ d ∈ (List.finRange φ.length).take c.1,
        List.map (fun x => Γ'.bit (decide (x.1 = c ∧ (occLit φ x).2 = b)))
          (List.map (fun k => (⟨d, k⟩ : Occ φ)) (List.finRange (φ.get d).length)) =
        ((φ.get d).map Prod.snd).map (fun _ => Γ'.bit false) := by
      intro d hd
      obtain ⟨k, hk, hdk⟩ := List.mem_iff_getElem.mp hd
      rw [htk] at hk
      rw [List.getElem_take, List.getElem_finRange] at hdk
      have hne : d ≠ c := fun h => by rw [← hdk] at h; have := congrArg Fin.val h; dsimp at this; omega
      apply List.ext_getElem <;> simp [hne]
    rw [List.flatMap_congr hstep, List.map_flatten, ← List.flatMap_def]
    have htake : (φ.map fun cl => cl.map Prod.snd).take c.1 =
        ((List.finRange φ.length).take c.1).map (fun d => (φ.get d).map Prod.snd) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_take, List.getElem_map, List.getElem_finRange]
        rfl
    rw [htake, List.flatMap_map]
  have hpost :
      ((List.finRange φ.length).drop (c.1 + 1)).flatMap (fun d =>
        List.map (fun x => Γ'.bit (decide (x.1 = c ∧ (occLit φ x).2 = b)))
          (List.map (fun k => (⟨d, k⟩ : Occ φ)) (List.finRange (φ.get d).length))) =
      ((φ.map fun cl => cl.map Prod.snd).drop (c.1 + 1)).flatten.map (fun _ => Γ'.bit false) := by
    have hstep : ∀ d ∈ (List.finRange φ.length).drop (c.1 + 1),
        List.map (fun x => Γ'.bit (decide (x.1 = c ∧ (occLit φ x).2 = b)))
          (List.map (fun k => (⟨d, k⟩ : Occ φ)) (List.finRange (φ.get d).length)) =
        ((φ.get d).map Prod.snd).map (fun _ => Γ'.bit false) := by
      intro d hd
      obtain ⟨k, hk, hdk⟩ := List.mem_iff_getElem.mp hd
      rw [List.length_drop, List.length_finRange] at hk
      rw [List.getElem_drop, List.getElem_finRange] at hdk
      have hne : d ≠ c := fun h => by rw [← hdk] at h; have := congrArg Fin.val h; dsimp at this; omega
      apply List.ext_getElem <;> simp [hne]
    rw [List.flatMap_congr hstep, List.map_flatten, ← List.flatMap_def]
    have hdrop : (φ.map fun cl => cl.map Prod.snd).drop (c.1 + 1) =
        ((List.finRange φ.length).drop (c.1 + 1)).map (fun d => (φ.get d).map Prod.snd) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_drop, List.getElem_map, List.getElem_finRange]
        rfl
    rw [hdrop, List.flatMap_map]
  rw [hpre, hmid, hpost]

/-! ### Section 2: Stage 1 (`ParseStage`) — `encodeCNF φ ↦ encodeParsed (parseCNF φ)` -/

namespace ParseStage

inductive Tape
  | input | out | digits | x | y | clauses | lits | pols | vars
  deriving DecidableEq

instance : Fintype Tape where
  elems := {.input, .out, .digits, .x, .y, .clauses, .lits, .pols, .vars}
  complete := by intro k; cases k <;> simp

inductive PC
  | scan (outer : Bool)
  | test (outer : Bool)
  | twice (outer : Bool)
  | restore (outer : Bool)
  | pour (outer : Bool)
  | nextClause
  | nextLit
  | copyVar
  | copyPol
  | revVars
  | revPols
  | done
  deriving Fintype

abbrev Instr := TM2.Stmt (fun _ : Tape => A) PC (Option A)
abbrev Config := TM2.Cfg (fun _ : Tape => A) PC (Option A)

def go (l : PC) : Instr := .load (fun _ => none) (.goto fun _ => l)
def put (t : Tape) (s : A) (q : Instr) : Instr := .push t (fun _ => s) q

def takeOne (t : Tape) (yes no : Instr) : Instr :=
  .pop t (fun _ b => b) (.branch Option.isSome yes no)

def more (t : Tape) (yes no : Instr) : Instr :=
  .peek t (fun _ b => b) (.branch Option.isSome yes no)

def dispatch : PC → Instr
  | .scan outer => .pop .input (fun _ b => b)
      (.branch (fun b => b == some .comma) (go (.test outer))
        (.push .digits (fun s => s.getD .blank) (go (.scan outer))))
  | .test outer => more .digits (go (.twice outer)) (go (.pour outer))
  | .twice outer => takeOne .x (put .y .blank (put .y .blank (go (.twice outer))))
      (.pop .digits (fun _ b => b) (.branch (fun b => b == some (.bit true))
        (put .x .blank (go (.restore outer))) (go (.restore outer))))
  | .restore outer => takeOne .y (put .x .blank (go (.restore outer))) (go (.test outer))
  | .pour outer => takeOne .x
      (put (if outer then .clauses else .lits) .blank (go (.pour outer)))
      (go (if outer then .nextClause else .nextLit))
  | .nextClause => takeOne .clauses (go (.scan false)) (go .revVars)
  | .nextLit => takeOne .lits (go .copyVar) (put .pols .comma (go .nextClause))
  | .copyVar => .pop .input (fun _ b => b)
      (.push .vars (fun s => s.getD .blank)
        (.branch (fun b => b == some .comma) (go .copyPol) (go .copyVar)))
  | .copyPol => .pop .input (fun _ b => b)
      (.push .pols (fun s => s.getD .blank) (go .nextLit))
  | .revVars => takeOne .vars (.push .out (fun s => s.getD .blank) (go .revVars))
      (put .out .ket (go .revPols))
  | .revPols => takeOne .pols (.push .out (fun s => s.getD .blank) (go .revPols)) (go .done)
  | .done => .halt

def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ _ := A
  Λ := PC
  main := .scan true
  σ := Option A
  initialState := none
  m := dispatch

def unary : ℕ → Word
  | 0 => []
  | n + 1 => .blank :: unary n

def storeOf (i o d : Word) (x y c l : ℕ) (p v : Word) : Tape → Word
  | .input => i
  | .out => o
  | .digits => d
  | .x => unary x
  | .y => unary y
  | .clauses => unary c
  | .lits => unary l
  | .pols => p
  | .vars => v

def atPC (pc : PC) (i o d : Word) (x y c l : ℕ) (p v : Word) : Config :=
  ⟨some pc, none, storeOf i o d x y c l p v⟩

def Runs (c c' : Config) (t : ℕ) : Prop :=
  ∃ n ≤ t, (flip bind (TM2.step dispatch))^[n] (some c) = some c'

lemma Runs.refl (c : Config) : Runs c c 0 := ⟨0, le_rfl, rfl⟩

lemma Runs.trans {c c' c'' : Config} {t t' : ℕ} (h : Runs c c' t) (g : Runs c' c'' t') :
    Runs c c'' (t + t') := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, hm, hg⟩ := g
  exact ⟨m + n, by omega, by rw [Function.iterate_add_apply, he, hg]⟩

lemma Runs.mono {c c' : Config} {t t' : ℕ} (h : Runs c c' t) (le : t ≤ t') : Runs c c' t' := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans le, he⟩

lemma oneStep {pc : PC} {i o d : Word} {x y c l : ℕ} {p v : Word} {c' : Config}
    (hl : (TM2.stepAux (dispatch pc) none (storeOf i o d x y c l p v)).l = c'.l)
    (hv : (TM2.stepAux (dispatch pc) none (storeOf i o d x y c l p v)).var = c'.var)
    (hs : ∀ k, (TM2.stepAux (dispatch pc) none (storeOf i o d x y c l p v)).stk k = c'.stk k) :
    Runs (atPC pc i o d x y c l p v) c' 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux (dispatch pc) none (storeOf i o d x y c l p v)) = some c'
  have h : ∀ a b : Config, a.l = b.l → a.var = b.var → a.stk = b.stk → a = b := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
  exact congrArg some (h _ _ hl hv (funext hs))

lemma scan (outer : Bool) (bs : List Bool) (i d : Word) (c l : ℕ) (p v : Word) :
    Runs (atPC (.scan outer) (bs.map Γ'.bit ++ .comma :: i) [] d 0 0 c l p v)
      (atPC (.test outer) i [] ((bs.map Γ'.bit).reverse ++ d) 0 0 c l p v) (bs.length + 1) := by
  induction bs generalizing d with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons b bs ih =>
      have h : Runs (atPC (.scan outer) ((b :: bs).map Γ'.bit ++ .comma :: i) [] d 0 0 c l p v)
          (atPC (.scan outer) (bs.map Γ'.bit ++ .comma :: i) [] (.bit b :: d) 0 0 c l p v) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa [Nat.add_comm 1] using h.trans (ih (.bit b :: d))

lemma restore (outer : Bool) (i d : Word) (x y c l : ℕ) (p v : Word) :
    Runs (atPC (.restore outer) i [] d x y c l p v)
      (atPC (.test outer) i [] d (x + y) 0 c l p v) (y + 1) := by
  induction y generalizing x with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ y ih =>
      have h : Runs (atPC (.restore outer) i [] d x (y + 1) c l p v)
          (atPC (.restore outer) i [] d (x + 1) y c l p v) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (x + 1))

lemma twice (outer : Bool) (i d : Word) (b : Bool) (x y c l : ℕ) (p v : Word) :
    Runs (atPC (.twice outer) i [] (.bit b :: d) x y c l p v)
      (atPC (.restore outer) i [] d b.toNat (y + x + x) c l p v) (x + 1) := by
  induction x generalizing y with
  | zero => cases b <;> apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.twice outer) i [] (.bit b :: d) (x + 1) y c l p v)
          (atPC (.twice outer) i [] (.bit b :: d) x (y + 2) c l p v) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      have he := h.trans (ih (y + 2))
      rw [show y + 2 + x + x = y + (x + 1) + (x + 1) by omega, Nat.add_comm 1] at he
      exact he

lemma decode (outer : Bool) {n : ℕ} {bs : List Bool} (hb : ReprBits n bs)
    (i d : Word) (c l : ℕ) (p v : Word) :
    Runs (atPC (.test outer) i [] ((bs.map Γ'.bit).reverse ++ d) 0 0 c l p v)
      (atPC (.test outer) i [] d n 0 c l p v) (6 * n) := by
  induction hb generalizing d with
  | zero => exact Runs.refl _
  | @digit n bs b _ hp ih =>
      have h : Runs (atPC (.test outer) i [] (.bit b :: d) n 0 c l p v)
          (atPC (.twice outer) i [] (.bit b :: d) n 0 c l p v) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      have he := (((ih (.bit b :: d)).trans h).trans (twice outer i d b n 0 c l p v)).trans
        (restore outer i d b.toNat (0 + n + n) c l p v)
      rw [show b.toNat + (0 + n + n) = n + n + b.toNat by omega] at he
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact he.mono (by omega)

lemma pourOuter (i : Word) (x c : ℕ) (p v : Word) :
    Runs (atPC (.pour true) i [] [] x 0 c 0 p v)
      (atPC .nextClause i [] [] 0 0 (c + x) 0 p v) (x + 1) := by
  induction x generalizing c with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.pour true) i [] [] (x + 1) 0 c 0 p v)
          (atPC (.pour true) i [] [] x 0 (c + 1) 0 p v) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (c + 1))

lemma pourInner (i : Word) (x c l : ℕ) (p v : Word) :
    Runs (atPC (.pour false) i [] [] x 0 c l p v)
      (atPC .nextLit i [] [] 0 0 c (l + x) p v) (x + 1) := by
  induction x generalizing l with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.pour false) i [] [] (x + 1) 0 c l p v)
          (atPC (.pour false) i [] [] x 0 c (l + 1) p v) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (l + 1))

lemma readHeaderOuter (n : ℕ) (i : Word) (p v : Word) :
    Runs (atPC (.scan true) (header n ++ i) [] [] 0 0 0 0 p v)
      (atPC .nextClause i [] [] 0 0 n 0 p v) (8 * n + 3) := by
  have hb := repr_nat n
  have h1 := (scan true (Computability.encodeNat n) i [] 0 0 p v).trans
    (decode true hb i [] 0 0 p v)
  have h2 : Runs (atPC (.test true) i [] [] n 0 0 0 p v)
      (atPC (.pour true) i [] [] n 0 0 0 p v) 1 := by
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  have h3 := pourOuter i n 0 p v
  rw [Nat.zero_add] at h3
  have := hb.len
  unfold header OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat
  rw [List.append_assoc]
  exact ((h1.trans h2).trans h3).mono (by omega)

lemma readHeaderInner (n : ℕ) (i : Word) (c : ℕ) (p v : Word) :
    Runs (atPC (.scan false) (header n ++ i) [] [] 0 0 c 0 p v)
      (atPC .nextLit i [] [] 0 0 c n p v) (8 * n + 3) := by
  have hb := repr_nat n
  have h1 := (scan false (Computability.encodeNat n) i [] c 0 p v).trans
    (decode false hb i [] c 0 p v)
  have h2 : Runs (atPC (.test false) i [] [] n 0 c 0 p v)
      (atPC (.pour false) i [] [] n 0 c 0 p v) 1 := by
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  have h3 := pourInner i n c 0 p v
  rw [Nat.zero_add] at h3
  have := hb.len
  unfold header OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat
  rw [List.append_assoc]
  exact ((h1.trans h2).trans h3).mono (by omega)

lemma copyVarBits (bs : List Bool) (i : Word) (c l : ℕ) (p v : Word) :
    Runs (atPC .copyVar (bs.map Γ'.bit ++ .comma :: i) [] [] 0 0 c l p v)
      (atPC .copyPol i [] [] 0 0 c l p (.comma :: ((bs.map Γ'.bit).reverse ++ v))) (bs.length + 1) := by
  induction bs generalizing v with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons b bs ih =>
      have h : Runs (atPC .copyVar ((b :: bs).map Γ'.bit ++ .comma :: i) [] [] 0 0 c l p v)
          (atPC .copyVar (bs.map Γ'.bit ++ .comma :: i) [] [] 0 0 c l p (.bit b :: v)) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa [Nat.add_comm 1, List.append_assoc] using h.trans (ih (.bit b :: v))

lemma copyLit (lit : ℕ × Bool) (i : Word) (c l : ℕ) (p v : Word) :
    Runs (atPC .nextLit ((header lit.1 ++ [Γ'.bit lit.2]) ++ i) [] [] 0 0 c (l + 1) p v)
      (atPC .nextLit i [] [] 0 0 c l (.bit lit.2 :: p) ((header lit.1).reverse ++ v))
      ((header lit.1 ++ [Γ'.bit lit.2]).length + 2) := by
  have h1 : Runs (atPC .nextLit ((header lit.1 ++ [Γ'.bit lit.2]) ++ i) [] [] 0 0 c (l + 1) p v)
      (atPC .copyVar ((header lit.1 ++ [Γ'.bit lit.2]) ++ i) [] [] 0 0 c l p v) 1 := by
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  have h2 := copyVarBits (Computability.encodeNat lit.1) (.bit lit.2 :: i) c l p v
  have h3 : Runs (atPC .copyPol (.bit lit.2 :: i) [] [] 0 0 c l p
        (.comma :: ((Computability.encodeNat lit.1).map Γ'.bit).reverse ++ v))
      (atPC .nextLit i [] [] 0 0 c l (.bit lit.2 :: p)
        (.comma :: ((Computability.encodeNat lit.1).map Γ'.bit).reverse ++ v)) 1 := by
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  have hrew : (header lit.1 ++ [Γ'.bit lit.2]) ++ i =
      (Computability.encodeNat lit.1).map Γ'.bit ++ .comma :: (.bit lit.2 :: i) := by
    simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat, List.append_assoc]
  have hrev : (header lit.1).reverse ++ v =
      .comma :: ((Computability.encodeNat lit.1).map Γ'.bit).reverse ++ v := by
    simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat, List.reverse_append]
  rw [hrew] at h1 ⊢
  rw [hrev]
  have hlen : (header lit.1 ++ [Γ'.bit lit.2]).length = (Computability.encodeNat lit.1).length + 2 := by
    simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]
  exact ((h1.trans h2).trans h3).mono (by omega)

lemma copyClauseLits (cl : List (ℕ × Bool)) (i : Word) (c : ℕ) (p v : Word) :
    let enc := cl.flatMap fun lit => header lit.1 ++ [Γ'.bit lit.2]
    Runs (atPC .nextLit (enc ++ i) [] [] 0 0 c cl.length p v)
      (atPC .nextClause i [] [] 0 0 c 0
        (.comma :: ((cl.map fun lit => Γ'.bit lit.2).reverse ++ p))
        ((encodeVars (cl.map fun lit => Computability.encodeNat lit.1)).reverse ++ v))
      (2 * enc.length + 1) := by
  induction cl generalizing p v with
  | nil =>
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons lit cl ih =>
      dsimp only
      rw [List.flatMap_cons, List.append_assoc, List.length_cons]
      have h1 := copyLit lit (cl.flatMap (fun lit => header lit.1 ++ [Γ'.bit lit.2]) ++ i) c cl.length p v
      have h2 := ih (.bit lit.2 :: p) ((header lit.1).reverse ++ v)
      have hcomb := h1.trans h2
      have hpol : .comma :: ((cl.map fun l => Γ'.bit l.2).reverse ++ (.bit lit.2 :: p)) =
          .comma :: (((lit :: cl).map fun l => Γ'.bit l.2).reverse ++ p) := by
        simp [List.append_assoc]
      have hvar : (encodeVars (cl.map fun l => Computability.encodeNat l.1)).reverse ++
            ((header lit.1).reverse ++ v) =
          (encodeVars ((lit :: cl).map fun l => Computability.encodeNat l.1)).reverse ++ v := by
        simp only [List.map_cons, encodeVars, List.flatMap_cons, List.reverse_append,
          List.append_assoc, header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]
      rw [hpol, hvar] at hcomb
      have hlit_len : 2 ≤ (header lit.1 ++ [Γ'.bit lit.2]).length := by
        simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]
      have happ_len : (header lit.1 ++ [Γ'.bit lit.2] ++
            cl.flatMap fun lit => header lit.1 ++ [Γ'.bit lit.2]).length =
          (header lit.1 ++ [Γ'.bit lit.2]).length +
            (cl.flatMap fun lit => header lit.1 ++ [Γ'.bit lit.2]).length := by
        rw [List.length_append]
      exact hcomb.mono (by rw [happ_len]; omega)

lemma copyClauses (φ : CNF) (i : Word) (p v : Word) :
    let enc := φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl
    Runs (atPC .nextClause (enc ++ i) [] [] 0 0 φ.length 0 p v)
      (atPC .revVars i [] [] 0 0 0 0
        ((encodePols (parseCNF φ).pols).reverse ++ p)
        ((encodeVars (parseCNF φ).vars).reverse ++ v))
      (10 * enc.length + 1) := by
  induction φ generalizing p v with
  | nil =>
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons cl φ ih =>
      dsimp only
      rw [List.flatMap_cons, List.append_assoc, List.length_cons]
      have h1 : Runs (atPC .nextClause
            (encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl ++
              (φ.flatMap (fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl) ++ i))
            [] [] 0 0 (φ.length + 1) 0 p v)
          (atPC (.scan false)
            (header cl.length ++ (cl.flatMap (fun lit => header lit.1 ++ [.bit lit.2]) ++
              (φ.flatMap (fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl) ++ i)))
            [] [] 0 0 φ.length 0 p v) 1 := by
        unfold encodeList
        rw [List.append_assoc]
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      have h2 := readHeaderInner cl.length
        (cl.flatMap (fun lit => header lit.1 ++ [.bit lit.2]) ++
          (φ.flatMap (fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl) ++ i))
        φ.length p v
      have h3 := copyClauseLits cl
        (φ.flatMap (fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl) ++ i)
        φ.length p v
      have h4 := ih
        (.comma :: ((cl.map fun l => Γ'.bit l.2).reverse ++ p))
        ((encodeVars (cl.map fun l => Computability.encodeNat l.1)).reverse ++ v)
      have hcomb := ((h1.trans h2).trans h3).trans h4
      have hpol : (encodePols (parseCNF φ).pols).reverse ++
            (.comma :: ((cl.map fun l => Γ'.bit l.2).reverse ++ p)) =
          (encodePols (parseCNF (cl :: φ)).pols).reverse ++ p := by
        simp [parseCNF, encodePols, List.reverse_append, List.append_assoc, List.map_map,
          Function.comp_def]
      have hvar : (encodeVars (parseCNF φ).vars).reverse ++
            ((encodeVars (cl.map fun l => Computability.encodeNat l.1)).reverse ++ v) =
          (encodeVars (parseCNF (cl :: φ)).vars).reverse ++ v := by
        simp [parseCNF, encodeVars, List.flatMap_append, List.reverse_append, List.append_assoc]
      rw [hpol, hvar] at hcomb
      have hcl_len : cl.length ≤ (cl.flatMap fun lit => header lit.1 ++ [.bit lit.2]).length := by
        clear h1 h2 h3 h4 hcomb hpol hvar ih
        induction cl with
        | nil => simp
        | cons x xs ihx =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append]
            have : 1 ≤ (header x.1 ++ [Γ'.bit x.2]).length := by
              simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]
            omega
      have henc_cl : (encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl).length =
          (header cl.length).length + (cl.flatMap fun lit => header lit.1 ++ [.bit lit.2]).length := by
        simp [encodeList]
      have hhd_ge : 1 ≤ (header cl.length).length := by
        simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]
      exact hcomb.mono (by rw [List.length_append, henc_cl]; omega)

lemma revVars (o v p : Word) :
    Runs (atPC .revVars [] o [] 0 0 0 0 p v)
      (atPC .revPols [] (.ket :: (v.reverse ++ o)) [] 0 0 0 0 p []) (v.length + 1) := by
  induction v generalizing o with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons a v ih =>
      have h : Runs (atPC .revVars [] o [] 0 0 0 0 p (a :: v))
          (atPC .revVars [] (a :: o) [] 0 0 0 0 p v) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (a :: o))

lemma revPols (o p : Word) :
    Runs (atPC .revPols [] o [] 0 0 0 0 p [])
      (atPC .done [] (p.reverse ++ o) [] 0 0 0 0 [] []) (p.length + 1) := by
  induction p generalizing o with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons a p ih =>
      have h : Runs (atPC .revPols [] o [] 0 0 0 0 (a :: p) [])
          (atPC .revPols [] (a :: o) [] 0 0 0 0 p []) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (a :: o))

lemma halt (o : Word) :
    Runs (atPC .done [] o [] 0 0 0 0 [] []) (haltList machine o) 1 := by
  apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)

lemma initEq (i : Word) :
    initList machine i = atPC (.scan true) i [] [] 0 0 0 0 [] [] := by
  unfold initList atPC
  congr 1; funext k; cases k <;> rfl

lemma cnf_lengths (φ : CNF) :
    φ.length ≤ (encodeCNF φ).length ∧
    (encodePols (parseCNF φ).pols).length ≤ (encodeCNF φ).length ∧
    (encodeVars (parseCNF φ).vars).length ≤ (encodeCNF φ).length := by
  have hcl : ∀ (c : List (ℕ × Bool)),
      (c.map Prod.snd).length + 1 ≤ (encodeList (fun lit => header lit.1 ++ [.bit lit.2]) c).length ∧
      (encodeVars (c.map fun lit => Computability.encodeNat lit.1)).length ≤
        (encodeList (fun lit => header lit.1 ++ [.bit lit.2]) c).length := by
    intro c
    have hflat : (c.map Prod.snd).length ≤ (c.flatMap fun lit => header lit.1 ++ [.bit lit.2]).length ∧
        (encodeVars (c.map fun lit => Computability.encodeNat lit.1)).length ≤
          (c.flatMap fun lit => header lit.1 ++ [.bit lit.2]).length := by
      induction c with
      | nil => simp [encodeVars]
      | cons lit c ih =>
          simp only [List.map_cons, List.length_cons, List.flatMap_cons, List.length_append,
            encodeVars, List.length_map, List.length_nil] at ih ⊢
          have h1 : (header lit.1).length = (Computability.encodeNat lit.1).length + 1 := by
            simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]
          omega
    have hhd : 1 ≤ (header c.length).length := by
      simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]
    simp only [encodeList, List.length_append]
    change _ ∧ _
    have hhd' : 1 ≤ (OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat c.length).length := hhd
    omega
  have hall : φ.length ≤ (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl).length ∧
      (encodePols (parseCNF φ).pols).length ≤
        (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl).length ∧
      (encodeVars (parseCNF φ).vars).length ≤
        (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl).length := by
    induction φ with
    | nil => simp [parseCNF, encodePols, encodeVars]
    | cons cl φ ih =>
        have h1 := hcl cl
        simp only [List.length_cons, List.flatMap_cons, List.length_append, parseCNF, encodePols,
          encodeVars, List.map_cons, List.flatten_cons, List.map_append, List.flatMap_append,
          List.length_map, List.length_nil] at ih h1 ⊢
        omega
  have hcnf : (encodeCNF φ).length =
      (header φ.length).length +
        (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl).length := by
    simp [encodeCNF, encodeList, header]
  omega

theorem poly : Nonempty (TM2ComputableInPolyTime encodeCNF encodeParsed parseCNF) := by
  let T : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C 10
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl A
    outputAlphabet := Equiv.refl A
    time := T
    outputsFun := fun φ => ?_ }⟩
  have h1 := readHeaderOuter φ.length
    (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl) [] []
  have h2 := copyClauses φ [] [] []
  dsimp only at h2
  rw [List.append_nil, List.append_nil, List.append_nil] at h2
  have h3 := revVars [] (encodeVars (parseCNF φ).vars).reverse (encodePols (parseCNF φ).pols).reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
  have h4 := revPols (.ket :: encodeVars (parseCNF φ).vars) (encodePols (parseCNF φ).pols).reverse
  rw [List.reverse_reverse, List.length_reverse] at h4
  have hparsed : encodePols (parseCNF φ).pols ++ Γ'.ket :: encodeVars (parseCNF φ).vars =
      encodeParsed (parseCNF φ) := by simp [encodeParsed]
  rw [hparsed] at h4
  have h5 := halt (encodeParsed (parseCNF φ))
  have hrun := (((h1.trans h2).trans h3).trans h4).trans h5
  rw [← initEq] at hrun
  have hcnf_eq : header φ.length ++
      (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl) =
      encodeCNF φ := rfl
  rw [hcnf_eq] at hrun
  have ⟨hK, hP, hV⟩ := cnf_lengths φ
  have hfl : (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl).length ≤
      (encodeCNF φ).length := by
    simp [encodeCNF, encodeList, header]
  have htime : 8 * φ.length + 3 +
      (10 * (φ.flatMap fun cl => encodeList (fun lit => header lit.1 ++ [.bit lit.2]) cl).length + 1) +
      ((encodeVars (parseCNF φ).vars).length + 1) +
      ((encodePols (parseCNF φ).pols).length + 1) + 1 ≤ T.eval (encodeCNF φ).length := by
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hout : Nonempty (TM2OutputsInTime machine (encodeCNF φ)
      (some (encodeParsed (parseCNF φ))) (T.eval (encodeCNF φ).length)) := by
    obtain ⟨k, hk, he⟩ := hrun.mono htime
    exact ⟨⟨⟨k, he⟩, hk⟩⟩
  let Spec (i o : Word) := TM2OutputsInTime machine i (some o) (T.eval (encodeCNF φ).length)
  change Spec ((encodeCNF φ).map id) ((encodeParsed (parseCNF φ)).map id)
  rw [List.map_id, List.map_id]
  exact Classical.choice hout

end ParseStage

/-! ### Section 3: Stage 2 (`PermStage`) — `encodeParsed p ↦ encodeWithS (computeWithS p)` -/

namespace PermStage

inductive Tape
  | input | out | acc | l | ltmp | v | vtmp | r | rtmp | rowR | buf
  deriving DecidableEq

instance : Fintype Tape where
  elems := {.input, .out, .acc, .l, .ltmp, .v, .vtmp, .r, .rtmp, .rowR, .buf}
  complete := by intro k; cases k <;> simp

inductive PC
  | copyPols | loadR1 | loadR2
  | nextVar (pass : Bool)
  | popV1 (pass : Bool) | popV2 (pass : Bool)
  | scanR (pass : Bool) (found : Bool)
  | cmpStep (pass : Bool) (srcIsR : Bool) (found : Bool)
  | skipSrc (pass : Bool) (srcIsR : Bool) (found : Bool)
  | restoreV (pass : Bool) (srcIsR : Bool) (found : Bool) (matched : Bool)
  | restoreR (pass : Bool) (found : Bool)
  | revL (pass : Bool) (found : Bool)
  | scanL (pass : Bool) (found : Bool)
  | revRowR (pass : Bool) | flushRowR (pass : Bool) | pushVtoL (pass : Bool)
  | pass1Buf1 | pass1Buf2 | prepRev1 | prepRev2 | prepRev3
  | pass2CleanL | pass2Buf | turn | done
  deriving Fintype

abbrev State := Option A × Option A
abbrev Instr := TM2.Stmt (fun _ : Tape => A) PC State
abbrev Config := TM2.Cfg (fun _ : Tape => A) PC State

def go (l : PC) : Instr := .load (fun _ => (none, none)) (.goto fun _ => l)
def put (k : Tape) (s : A) (q : Instr) : Instr := .push k (fun _ => s) q

def takeOne (k : Tape) (yes no : Instr) : Instr :=
  .pop k (fun _ b => (b, none)) (.branch (fun s => s.1.isSome) yes no)

def more (k : Tape) (yes no : Instr) : Instr :=
  .peek k (fun _ b => (b, none)) (.branch (fun s => s.1.isSome) yes no)

def dispatch : PC → Instr
  | .copyPols => .pop .input (fun _ b => (b, none))
      (.push .acc (fun s => s.1.getD .blank)
        (.branch (fun s => s.1 == some .ket) (go .loadR1) (go .copyPols)))
  | .loadR1 => takeOne .input (.push .rtmp (fun s => s.1.getD .blank) (go .loadR1)) (go .loadR2)
  | .loadR2 => takeOne .rtmp (.push .r (fun s => s.1.getD .blank) (go .loadR2))
      (go (.nextVar false))
  | .nextVar pass => more .r (go (.popV1 pass))
      (go (if pass then .pass2CleanL else .pass1Buf1))
  | .popV1 pass => .pop .r (fun _ b => (b, none))
      (.push .vtmp (fun s => s.1.getD .blank)
        (.branch (fun s => s.1 == some .comma) (go (.popV2 pass)) (go (.popV1 pass))))
  | .popV2 pass => takeOne .vtmp (.push .v (fun s => s.1.getD .blank) (go (.popV2 pass)))
      (go (.scanR pass false))
  | .scanR pass found => more .r (go (.cmpStep pass true found)) (go (.restoreR pass found))
  | .cmpStep pass srcIsR found =>
      let src : Tape := if srcIsR then .r else .ltmp
      let dst : Tape := if srcIsR then .rtmp else .l
      .pop src (fun _ a => (a, none))
        (.push dst (fun s => s.1.getD .blank)
          (.pop .v (fun s b => (s.1, b))
            (.push .vtmp (fun s => s.2.getD .blank)
              (.branch (fun s => s.1 == s.2)
                (.branch (fun s => s.1 == some .comma)
                  (go (.restoreV pass srcIsR found true))
                  (go (.cmpStep pass srcIsR found)))
                (.branch (fun s => s.1 == some .comma)
                  (go (.restoreV pass srcIsR found false))
                  (go (.skipSrc pass srcIsR found)))))))
  | .skipSrc pass srcIsR found =>
      let src : Tape := if srcIsR then .r else .ltmp
      let dst : Tape := if srcIsR then .rtmp else .l
      .pop src (fun _ a => (a, none))
        (.push dst (fun s => s.1.getD .blank)
          (.branch (fun s => s.1 == some .comma)
            (go (.restoreV pass srcIsR found false))
            (go (.skipSrc pass srcIsR found))))
  | .restoreV pass srcIsR found matched =>
      takeOne .vtmp (.push .v (fun s => s.1.getD .blank) (go (.restoreV pass srcIsR found matched)))
        (if srcIsR then
          if !found && matched then put .rowR (.bit true) (go (.scanR pass true))
          else put .rowR (.bit false) (go (.scanR pass found))
         else
          if !found && matched then put .buf (.bit true) (go (.scanL pass true))
          else put .buf (.bit false) (go (.scanL pass found)))
  | .restoreR pass found =>
      takeOne .rtmp (.push .r (fun s => s.1.getD .blank) (go (.restoreR pass found)))
        (go (.revL pass found))
  | .revL pass found =>
      takeOne .l (.push .ltmp (fun s => s.1.getD .blank) (go (.revL pass found)))
        (go (.scanL pass found))
  | .scanL pass found =>
      more .ltmp (go (.cmpStep pass false found))
        (put .buf (.bit (!found)) (go (.revRowR pass)))
  | .revRowR pass =>
      takeOne .rowR (.push .rtmp (fun s => s.1.getD .blank) (go (.revRowR pass)))
        (go (.flushRowR pass))
  | .flushRowR pass =>
      takeOne .rtmp (.push .buf (fun s => s.1.getD .blank) (go (.flushRowR pass)))
        (go (.pushVtoL pass))
  | .pushVtoL pass =>
      takeOne .v (.push .l (fun s => s.1.getD .blank) (go (.pushVtoL pass)))
        (go (.nextVar pass))
  | .pass1Buf1 =>
      takeOne .buf (.push .rtmp (fun s => s.1.getD .blank) (go .pass1Buf1)) (go .pass1Buf2)
  | .pass1Buf2 =>
      takeOne .rtmp (.push .acc (fun s => s.1.getD .blank) (go .pass1Buf2))
        (put .acc .ket (go .prepRev1))
  | .prepRev1 => takeOne .l (go .prepRev2) (go (.nextVar true))
  | .prepRev2 =>
      takeOne .l (.push .rtmp (fun s => s.1.getD .blank) (go .prepRev2))
        (put .r .comma (go .prepRev3))
  | .prepRev3 =>
      takeOne .rtmp (.push .r (fun s => s.1.getD .blank) (go .prepRev3))
        (go (.nextVar true))
  | .pass2CleanL => takeOne .l (go .pass2CleanL) (go .pass2Buf)
  | .pass2Buf =>
      takeOne .buf (.push .acc (fun s => s.1.getD .blank) (go .pass2Buf)) (go .turn)
  | .turn => takeOne .acc (.push .out (fun s => s.1.getD .blank) (go .turn)) (go .done)
  | .done => .halt

def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ _ := A
  Λ := PC
  main := .copyPols
  σ := State
  initialState := (none, none)
  m := dispatch

def storeOf (i o a l lt v vt r rt rr b : Word) : Tape → Word
  | .input => i
  | .out => o
  | .acc => a
  | .l => l
  | .ltmp => lt
  | .v => v
  | .vtmp => vt
  | .r => r
  | .rtmp => rt
  | .rowR => rr
  | .buf => b

def atPC (pc : PC) (i o a l lt v vt r rt rr b : Word) : Config :=
  ⟨some pc, (none, none), storeOf i o a l lt v vt r rt rr b⟩

def Runs (c c' : Config) (t : ℕ) : Prop :=
  ∃ n ≤ t, (flip bind (TM2.step dispatch))^[n] (some c) = some c'

lemma Runs.refl (c : Config) : Runs c c 0 := ⟨0, le_rfl, rfl⟩

lemma Runs.trans {c c' c'' : Config} {t t' : ℕ} (h : Runs c c' t) (g : Runs c' c'' t') :
    Runs c c'' (t + t') := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, hm, hg⟩ := g
  exact ⟨m + n, by omega, by rw [Function.iterate_add_apply, he, hg]⟩

lemma Runs.mono {c c' : Config} {t t' : ℕ} (h : Runs c c' t) (le : t ≤ t') : Runs c c' t' := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans le, he⟩

lemma oneStep {pc : PC} {i o a l lt v vt r rt rr b : Word} {c' : Config}
    (hl : (TM2.stepAux (dispatch pc) (none, none) (storeOf i o a l lt v vt r rt rr b)).l = c'.l)
    (hv : (TM2.stepAux (dispatch pc) (none, none) (storeOf i o a l lt v vt r rt rr b)).var = c'.var)
    (hs : ∀ k, (TM2.stepAux (dispatch pc) (none, none)
        (storeOf i o a l lt v vt r rt rr b)).stk k = c'.stk k) :
    Runs (atPC pc i o a l lt v vt r rt rr b) c' 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux (dispatch pc) (none, none) (storeOf i o a l lt v vt r rt rr b)) = some c'
  have h : ∀ x y : Config, x.l = y.l → x.var = y.var → x.stk = y.stk → x = y := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
  exact congrArg some (h _ _ hl hv (funext hs))

lemma copyPols_aux (pols : List (List Bool)) (i a : Word) :
    Runs (atPC .copyPols (encodePols pols ++ .ket :: i) [] a [] [] [] [] [] [] [] [])
      (atPC .loadR1 i [] (.ket :: ((encodePols pols).reverse ++ a)) [] [] [] [] [] [] [] [])
      ((encodePols pols).length + 1) := by
  have hnoKet : ∀ w : Word, (∀ x ∈ w, x ≠ .ket) →
      Runs (atPC .copyPols (w ++ .ket :: i) [] a [] [] [] [] [] [] [] [])
        (atPC .loadR1 i [] (.ket :: (w.reverse ++ a)) [] [] [] [] [] [] [] [])
        (w.length + 1) := by
    intro w
    induction w generalizing a with
    | nil =>
        intro _
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    | cons x w ih =>
        intro hx
        have hne : x ≠ .ket := hx x (by simp)
        have h1 : Runs (atPC .copyPols ((x :: w) ++ .ket :: i) [] a [] [] [] [] [] [] [] [])
            (atPC .copyPols (w ++ .ket :: i) [] (x :: a) [] [] [] [] [] [] [] []) 1 := by
          cases x with
          | ket => exact absurd rfl hne
          | blank => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
          | bit b => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
          | bra => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
          | comma => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
        simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append] using h1.trans (ih (x :: a) (fun y hy => hx y (List.mem_cons_of_mem _ hy)))
  apply hnoKet
  intro x hx
  simp only [encodePols, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨c, _, ⟨b, _, rfl⟩ | rfl⟩ <;> simp

lemma loadR1 (i rt a : Word) :
    Runs (atPC .loadR1 i [] a [] [] [] [] [] rt [] [])
      (atPC .loadR2 [] [] a [] [] [] [] [] (i.reverse ++ rt) [] []) (i.length + 1) := by
  induction i generalizing rt with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x i ih =>
      have h : Runs (atPC .loadR1 (x :: i) [] a [] [] [] [] [] rt [] [])
          (atPC .loadR1 i [] a [] [] [] [] [] (x :: rt) [] []) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: rt))

lemma loadR2 (rt r a : Word) :
    Runs (atPC .loadR2 [] [] a [] [] [] [] r rt [] [])
      (atPC (.nextVar false) [] [] a [] [] [] [] (rt.reverse ++ r) [] [] []) (rt.length + 1) := by
  induction rt generalizing r with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x rt ih =>
      have h : Runs (atPC .loadR2 [] [] a [] [] [] [] r (x :: rt) [] [])
          (atPC .loadR2 [] [] a [] [] [] [] (x :: r) rt [] []) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: r))

lemma popV1 (pass : Bool) (v : List Bool) (a l vt r b : Word) :
    Runs (atPC (.popV1 pass) [] [] a l [] [] vt (v.map Γ'.bit ++ .comma :: r) [] [] b)
      (atPC (.popV2 pass) [] [] a l [] [] (.comma :: ((v.map Γ'.bit).reverse ++ vt)) r [] [] b)
      (v.length + 1) := by
  induction v generalizing vt with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x v ih =>
      have h : Runs (atPC (.popV1 pass) [] [] a l [] [] vt ((x :: v).map Γ'.bit ++ .comma :: r) [] [] b)
          (atPC (.popV1 pass) [] [] a l [] [] (.bit x :: vt) (v.map Γ'.bit ++ .comma :: r) [] [] b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit x :: vt))

lemma popV2 (pass : Bool) (a l v vt r b : Word) :
    Runs (atPC (.popV2 pass) [] [] a l [] v vt r [] [] b)
      (atPC (.scanR pass false) [] [] a l [] (vt.reverse ++ v) [] r [] [] b) (vt.length + 1) := by
  induction vt generalizing v with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x vt ih =>
      have h : Runs (atPC (.popV2 pass) [] [] a l [] v (x :: vt) r [] [] b)
          (atPC (.popV2 pass) [] [] a l [] (x :: v) vt r [] [] b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: v))

lemma skipSrcR (pass found : Bool) (u : List Bool) (a l v vt r rt rr b : Word) :
    Runs (atPC (.skipSrc pass true found) [] [] a l [] v vt (u.map Γ'.bit ++ .comma :: r) rt rr b)
      (atPC (.restoreV pass true found false) [] [] a l [] v vt r
        (.comma :: ((u.map Γ'.bit).reverse ++ rt)) rr b) (u.length + 1) := by
  induction u generalizing rt with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x u ih =>
      have h : Runs (atPC (.skipSrc pass true found) [] [] a l [] v vt
            ((x :: u).map Γ'.bit ++ .comma :: r) rt rr b)
          (atPC (.skipSrc pass true found) [] [] a l [] v vt
            (u.map Γ'.bit ++ .comma :: r) (.bit x :: rt) rr b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit x :: rt))

lemma skipSrcL (pass found : Bool) (u : List Bool) (a l lt v vt r rr b : Word) :
    Runs (atPC (.skipSrc pass false found) [] [] a l (u.map Γ'.bit ++ .comma :: lt) v vt r [] rr b)
      (atPC (.restoreV pass false found false) [] [] a
        (.comma :: ((u.map Γ'.bit).reverse ++ l)) lt v vt r [] rr b) (u.length + 1) := by
  induction u generalizing l with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x u ih =>
      have h : Runs (atPC (.skipSrc pass false found) [] [] a l
            ((x :: u).map Γ'.bit ++ .comma :: lt) v vt r [] rr b)
          (atPC (.skipSrc pass false found) [] [] a (.bit x :: l)
            (u.map Γ'.bit ++ .comma :: lt) v vt r [] rr b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit x :: l))

lemma restoreVR (pass found matched : Bool) (a l v vt r rt rr b : Word) :
    Runs (atPC (.restoreV pass true found matched) [] [] a l [] v vt r rt rr b)
      (atPC (.scanR pass (if !found && matched then true else found)) [] [] a l []
        (vt.reverse ++ v) [] r rt
        (.bit (!found && matched) :: rr) b) (vt.length + 1) := by
  induction vt generalizing v with
  | nil =>
      cases found <;> cases matched <;>
        (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
  | cons x vt ih =>
      have h : Runs (atPC (.restoreV pass true found matched) [] [] a l [] v (x :: vt) r rt rr b)
          (atPC (.restoreV pass true found matched) [] [] a l [] (x :: v) vt r rt rr b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: v))

lemma restoreVL (pass found matched : Bool) (a l lt v vt r rr b : Word) :
    Runs (atPC (.restoreV pass false found matched) [] [] a l lt v vt r [] rr b)
      (atPC (.scanL pass (if !found && matched then true else found)) [] [] a l lt
        (vt.reverse ++ v) [] r [] rr
        (.bit (!found && matched) :: b)) (vt.length + 1) := by
  induction vt generalizing v with
  | nil =>
      cases found <;> cases matched <;>
        (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
  | cons x vt ih =>
      have h : Runs (atPC (.restoreV pass false found matched) [] [] a l lt v (x :: vt) r [] rr b)
          (atPC (.restoreV pass false found matched) [] [] a l lt (x :: v) vt r [] rr b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: v))

lemma cmpAuxR (pass found : Bool) (u v : List Bool) (a l vt r rt rr b : Word) :
    ∃ v' vt', vt'.reverse ++ v' = vt.reverse ++ (v.map Γ'.bit ++ [.comma]) ∧
      vt'.length ≤ vt.length + v.length + 1 ∧
      Runs (atPC (.cmpStep pass true found) [] [] a l [] (v.map Γ'.bit ++ [.comma]) vt
            (u.map Γ'.bit ++ .comma :: r) rt rr b)
        (atPC (.restoreV pass true found (decide (u = v))) [] [] a l [] v' vt' r
          (.comma :: ((u.map Γ'.bit).reverse ++ rt)) rr b) (u.length + 1) := by
  induction u generalizing v vt rt with
  | nil =>
      cases v with
      | nil =>
          refine ⟨[], .comma :: vt, by simp, by simp, ?_⟩
          apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      | cons bv v =>
          refine ⟨v.map Γ'.bit ++ [.comma], .bit bv :: vt, by simp, by simp, ?_⟩
          apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons bu u ih =>
      cases v with
      | nil =>
          refine ⟨[], .comma :: vt, by simp, by simp, ?_⟩
          have h1 : Runs (atPC (.cmpStep pass true found) [] [] a l [] [.comma] vt
                ((bu :: u).map Γ'.bit ++ .comma :: r) rt rr b)
              (atPC (.skipSrc pass true found) [] [] a l [] [] (.comma :: vt)
                (u.map Γ'.bit ++ .comma :: r) (.bit bu :: rt) rr b) 1 := by
            apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
          have h2 := skipSrcR pass found u a l [] (.comma :: vt) r (.bit bu :: rt) rr b
          simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.map_nil, List.nil_append,
            List.reverse_cons, List.append_assoc, List.singleton_append, reduceCtorEq,
            decide_false] using h1.trans h2
      | cons bv v =>
          by_cases heq : bu = bv
          · subst heq
            have h1 : Runs (atPC (.cmpStep pass true found) [] [] a l []
                  ((bu :: v).map Γ'.bit ++ [.comma]) vt ((bu :: u).map Γ'.bit ++ .comma :: r) rt rr b)
                (atPC (.cmpStep pass true found) [] [] a l []
                  (v.map Γ'.bit ++ [.comma]) (.bit bu :: vt) (u.map Γ'.bit ++ .comma :: r)
                  (.bit bu :: rt) rr b) 1 := by
              cases bu <;> (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
            obtain ⟨v', vt', hinv, hlen, h2⟩ := ih v (.bit bu :: vt) (.bit bu :: rt)
            refine ⟨v', vt', ?_, by simp at hlen ⊢; omega, ?_⟩
            · simpa [List.append_assoc] using hinv
            · simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
                List.append_assoc, List.singleton_append, List.cons.injEq, true_and] using h1.trans h2
          · refine ⟨v.map Γ'.bit ++ [.comma], .bit bv :: vt, by simp, by simp, ?_⟩
            have h1 : Runs (atPC (.cmpStep pass true found) [] [] a l []
                  ((bv :: v).map Γ'.bit ++ [.comma]) vt ((bu :: u).map Γ'.bit ++ .comma :: r) rt rr b)
                (atPC (.skipSrc pass true found) [] [] a l []
                  (v.map Γ'.bit ++ [.comma]) (.bit bv :: vt) (u.map Γ'.bit ++ .comma :: r)
                  (.bit bu :: rt) rr b) 1 := by
              cases bu <;> cases bv <;> first | exact absurd rfl heq |
                (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
            have h2 := skipSrcR pass found u a l (v.map Γ'.bit ++ [.comma]) (.bit bv :: vt)
              r (.bit bu :: rt) rr b
            have hne : decide (bu :: u = bv :: v) = false := decide_eq_false (fun h => heq (List.cons.inj h).1)
            rw [hne]
            simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
              List.append_assoc, List.singleton_append] using h1.trans h2

lemma cmpAuxL (pass found : Bool) (u v : List Bool) (a l lt vt r rr b : Word) :
    ∃ v' vt', vt'.reverse ++ v' = vt.reverse ++ (v.map Γ'.bit ++ [.comma]) ∧
      vt'.length ≤ vt.length + v.length + 1 ∧
      Runs (atPC (.cmpStep pass false found) [] [] a l (u.map Γ'.bit ++ .comma :: lt)
            (v.map Γ'.bit ++ [.comma]) vt r [] rr b)
        (atPC (.restoreV pass false found (decide (u = v))) [] [] a
          (.comma :: ((u.map Γ'.bit).reverse ++ l)) lt v' vt' r [] rr b) (u.length + 1) := by
  induction u generalizing v vt l with
  | nil =>
      cases v with
      | nil =>
          refine ⟨[], .comma :: vt, by simp, by simp, ?_⟩
          apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      | cons bv v =>
          refine ⟨v.map Γ'.bit ++ [.comma], .bit bv :: vt, by simp, by simp, ?_⟩
          apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons bu u ih =>
      cases v with
      | nil =>
          refine ⟨[], .comma :: vt, by simp, by simp, ?_⟩
          have h1 : Runs (atPC (.cmpStep pass false found) [] [] a l
                ((bu :: u).map Γ'.bit ++ .comma :: lt) [.comma] vt r [] rr b)
              (atPC (.skipSrc pass false found) [] [] a (.bit bu :: l)
                (u.map Γ'.bit ++ .comma :: lt) [] (.comma :: vt) r [] rr b) 1 := by
            apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
          have h2 := skipSrcL pass found u a (.bit bu :: l) lt [] (.comma :: vt) r rr b
          simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.map_nil, List.nil_append,
            List.reverse_cons, List.append_assoc, List.singleton_append, reduceCtorEq,
            decide_false] using h1.trans h2
      | cons bv v =>
          by_cases heq : bu = bv
          · subst heq
            have h1 : Runs (atPC (.cmpStep pass false found) [] [] a l
                  ((bu :: u).map Γ'.bit ++ .comma :: lt) ((bu :: v).map Γ'.bit ++ [.comma]) vt r [] rr b)
                (atPC (.cmpStep pass false found) [] [] a (.bit bu :: l)
                  (u.map Γ'.bit ++ .comma :: lt) (v.map Γ'.bit ++ [.comma]) (.bit bu :: vt) r [] rr b) 1 := by
              cases bu <;> (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
            obtain ⟨v', vt', hinv, hlen, h2⟩ := ih v (.bit bu :: l) (.bit bu :: vt)
            refine ⟨v', vt', ?_, by simp at hlen ⊢; omega, ?_⟩
            · simpa [List.append_assoc] using hinv
            · simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
                List.append_assoc, List.singleton_append, List.cons.injEq, true_and] using h1.trans h2
          · refine ⟨v.map Γ'.bit ++ [.comma], .bit bv :: vt, by simp, by simp, ?_⟩
            have h1 : Runs (atPC (.cmpStep pass false found) [] [] a l
                  ((bu :: u).map Γ'.bit ++ .comma :: lt) ((bv :: v).map Γ'.bit ++ [.comma]) vt r [] rr b)
                (atPC (.skipSrc pass false found) [] [] a (.bit bu :: l)
                  (u.map Γ'.bit ++ .comma :: lt) (v.map Γ'.bit ++ [.comma]) (.bit bv :: vt) r [] rr b) 1 := by
              cases bu <;> cases bv <;> first | exact absurd rfl heq |
                (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
            have h2 := skipSrcL pass found u a (.bit bu :: l) lt (v.map Γ'.bit ++ [.comma])
              (.bit bv :: vt) r rr b
            have hne : decide (bu :: u = bv :: v) = false := decide_eq_false (fun h => heq (List.cons.inj h).1)
            rw [hne]
            simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
              List.append_assoc, List.singleton_append] using h1.trans h2

lemma scanR (pass found : Bool) (v : List Bool) (us : List (List Bool)) (a l rt rr b : Word) :
    Runs (atPC (.scanR pass found) [] [] a l [] (v.map Γ'.bit ++ [.comma]) [] (encodeVars us) rt rr b)
      (atPC (.restoreR pass (found || decide (v ∈ us))) [] [] a l [] (v.map Γ'.bit ++ [.comma]) []
        [] ((encodeVars us).reverse ++ rt) (((keepFirst v us found).map Γ'.bit).reverse ++ rr) b)
      ((encodeVars us).length + us.length * (v.length + 3) + 1) := by
  induction us generalizing found rt rr with
  | nil =>
      simp only [encodeVars, List.flatMap_nil, List.not_mem_nil, decide_false, Bool.or_false,
        List.reverse_nil, List.nil_append, keepFirst, List.map_nil, List.length_nil, Nat.zero_mul,
        Nat.zero_add]
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons u us ih =>
      have hne : encodeVars (u :: us) = u.map Γ'.bit ++ .comma :: encodeVars us := by
        simp [encodeVars, List.append_assoc]
      have hstep : Runs (atPC (.scanR pass found) [] [] a l [] (v.map Γ'.bit ++ [.comma]) []
            (encodeVars (u :: us)) rt rr b)
          (atPC (.cmpStep pass true found) [] [] a l [] (v.map Γ'.bit ++ [.comma]) []
            (u.map Γ'.bit ++ .comma :: encodeVars us) rt rr b) 1 := by
        rw [hne]
        cases u <;> (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
      obtain ⟨v', vt', hinv, hlen, hcmp⟩ := cmpAuxR pass found u v a l [] (encodeVars us) rt rr b
      rw [List.reverse_nil, List.nil_append] at hinv
      rw [List.length_nil, Nat.zero_add] at hlen
      have hrest := restoreVR pass found (decide (u = v)) a l v' vt' (encodeVars us)
        (.comma :: ((u.map Γ'.bit).reverse ++ rt)) rr b
      rw [hinv] at hrest
      let nextF := if !found && decide (u = v) then true else found
      have hih := ih nextF (.comma :: ((u.map Γ'.bit).reverse ++ rt))
        (.bit (!found && decide (u = v)) :: rr)
      have hflag : (nextF || decide (v ∈ us)) = (found || decide (v ∈ u :: us)) := by
        cases found <;> by_cases huv : u = v <;> simp [nextF, huv, eq_comm]
        exact fun h => absurd h.symm huv
      have hkf : ((keepFirst v us nextF).map Γ'.bit).reverse ++ (.bit (!found && decide (u = v)) :: rr) =
          ((keepFirst v (u :: us) found).map Γ'.bit).reverse ++ rr := by
        cases found <;> by_cases huv : u = v <;> simp [nextF, keepFirst, huv, List.append_assoc]
      have hrt : (encodeVars us).reverse ++ (.comma :: ((u.map Γ'.bit).reverse ++ rt)) =
          (encodeVars (u :: us)).reverse ++ rt := by
        rw [hne]; simp [List.reverse_append, List.append_assoc]
      have hcomb := ((hstep.trans hcmp).trans hrest).trans hih
      rw [hflag, hkf, hrt] at hcomb
      have hlen_enc : (encodeVars (u :: us)).length = u.length + 1 + (encodeVars us).length := by
        rw [hne]; simp; omega
      exact hcomb.mono (by rw [hlen_enc, List.length_cons, Nat.succ_mul]; omega)

lemma restoreR (pass found : Bool) (a l v r rt rr b : Word) :
    Runs (atPC (.restoreR pass found) [] [] a l [] v [] r rt rr b)
      (atPC (.revL pass found) [] [] a l [] v [] (rt.reverse ++ r) [] rr b) (rt.length + 1) := by
  induction rt generalizing r with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x rt ih =>
      have h : Runs (atPC (.restoreR pass found) [] [] a l [] v [] r (x :: rt) rr b)
          (atPC (.restoreR pass found) [] [] a l [] v [] (x :: r) rt rr b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: r))

lemma revL (pass found : Bool) (a l lt v r rr b : Word) :
    Runs (atPC (.revL pass found) [] [] a l lt v [] r [] rr b)
      (atPC (.scanL pass found) [] [] a [] (l.reverse ++ lt) v [] r [] rr b) (l.length + 1) := by
  induction l generalizing lt with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x l ih =>
      have h : Runs (atPC (.revL pass found) [] [] a (x :: l) lt v [] r [] rr b)
          (atPC (.revL pass found) [] [] a l (x :: lt) v [] r [] rr b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: lt))

lemma scanL (pass found : Bool) (v : List Bool) (us : List (List Bool)) (a l r rr b : Word) :
    Runs (atPC (.scanL pass found) [] [] a l (encodeVars us) (v.map Γ'.bit ++ [.comma]) [] r [] rr b)
      (atPC (.revRowR pass) [] [] a ((encodeVars us).reverse ++ l) [] (v.map Γ'.bit ++ [.comma]) [] r [] rr
        (.bit (!(found || decide (v ∈ us))) :: (((keepFirst v us found).map Γ'.bit).reverse ++ b)))
      ((encodeVars us).length + us.length * (v.length + 3) + 1) := by
  induction us generalizing found l b with
  | nil =>
      simp only [encodeVars, List.flatMap_nil, List.not_mem_nil, decide_false, Bool.or_false,
        List.reverse_nil, List.nil_append, keepFirst, List.map_nil, List.length_nil, Nat.zero_mul,
        Nat.zero_add]
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons u us ih =>
      have hne : encodeVars (u :: us) = u.map Γ'.bit ++ .comma :: encodeVars us := by
        simp [encodeVars, List.append_assoc]
      have hstep : Runs (atPC (.scanL pass found) [] [] a l (encodeVars (u :: us))
            (v.map Γ'.bit ++ [.comma]) [] r [] rr b)
          (atPC (.cmpStep pass false found) [] [] a l (u.map Γ'.bit ++ .comma :: encodeVars us)
            (v.map Γ'.bit ++ [.comma]) [] r [] rr b) 1 := by
        rw [hne]
        cases u <;> (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
      obtain ⟨v', vt', hinv, hlen, hcmp⟩ := cmpAuxL pass found u v a l (encodeVars us) [] r rr b
      rw [List.reverse_nil, List.nil_append] at hinv
      rw [List.length_nil, Nat.zero_add] at hlen
      have hrest := restoreVL pass found (decide (u = v)) a (.comma :: ((u.map Γ'.bit).reverse ++ l))
        (encodeVars us) v' vt' r rr b
      rw [hinv] at hrest
      let nextF := if !found && decide (u = v) then true else found
      have hih := ih nextF (.comma :: ((u.map Γ'.bit).reverse ++ l))
        (.bit (!found && decide (u = v)) :: b)
      have hflag : (nextF || decide (v ∈ us)) = (found || decide (v ∈ u :: us)) := by
        cases found <;> by_cases huv : u = v <;> simp [nextF, huv, eq_comm]
        exact fun h => absurd h.symm huv
      have hkf : ((keepFirst v us nextF).map Γ'.bit).reverse ++ (.bit (!found && decide (u = v)) :: b) =
          ((keepFirst v (u :: us) found).map Γ'.bit).reverse ++ b := by
        cases found <;> by_cases huv : u = v <;> simp [nextF, keepFirst, huv, List.append_assoc]
      have hl : (encodeVars us).reverse ++ (.comma :: ((u.map Γ'.bit).reverse ++ l)) =
          (encodeVars (u :: us)).reverse ++ l := by
        rw [hne]; simp [List.reverse_append, List.append_assoc]
      have hcomb := ((hstep.trans hcmp).trans hrest).trans hih
      rw [hflag, hkf, hl] at hcomb
      have hlen_enc : (encodeVars (u :: us)).length = u.length + 1 + (encodeVars us).length := by
        rw [hne]; simp; omega
      exact hcomb.mono (by rw [hlen_enc, List.length_cons, Nat.succ_mul]; omega)

lemma revRowR (pass : Bool) (a l v r rt rr b : Word) :
    Runs (atPC (.revRowR pass) [] [] a l [] v [] r rt rr b)
      (atPC (.flushRowR pass) [] [] a l [] v [] r (rr.reverse ++ rt) [] b) (rr.length + 1) := by
  induction rr generalizing rt with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x rr ih =>
      have h : Runs (atPC (.revRowR pass) [] [] a l [] v [] r rt (x :: rr) b)
          (atPC (.revRowR pass) [] [] a l [] v [] r (x :: rt) rr b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: rt))

lemma flushRowR (pass : Bool) (a l v r rt b : Word) :
    Runs (atPC (.flushRowR pass) [] [] a l [] v [] r rt [] b)
      (atPC (.pushVtoL pass) [] [] a l [] v [] r [] [] (rt.reverse ++ b)) (rt.length + 1) := by
  induction rt generalizing b with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x rt ih =>
      have h : Runs (atPC (.flushRowR pass) [] [] a l [] v [] r (x :: rt) [] b)
          (atPC (.flushRowR pass) [] [] a l [] v [] r rt [] (x :: b)) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: b))

lemma pushVtoL (pass : Bool) (a l v r b : Word) :
    Runs (atPC (.pushVtoL pass) [] [] a l [] v [] r [] [] b)
      (atPC (.nextVar pass) [] [] a (v.reverse ++ l) [] [] [] r [] [] b) (v.length + 1) := by
  induction v generalizing l with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x v ih =>
      have h : Runs (atPC (.pushVtoL pass) [] [] a l [] (x :: v) [] r [] [] b)
          (atPC (.pushVtoL pass) [] [] a (x :: l) [] v [] r [] [] b) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: l))

lemma encodeVars_len_ge (vs : List (List Bool)) : vs.length ≤ (encodeVars vs).length := by
  induction vs with
  | nil => simp [encodeVars]
  | cons v vs ih => simp [encodeVars] at ih ⊢; omega

lemma computeLoop (pass : Bool) (leftRev right : List (List Bool)) (a b : Word) :
    let W := (encodeVars (leftRev.reverse ++ right)).length
    Runs (atPC (.nextVar pass) [] [] a (encodeVars leftRev.reverse).reverse [] [] []
          (encodeVars right) [] [] b)
      (atPC (if pass then .pass2CleanL else .pass1Buf1) [] [] a
        (encodeVars (leftRev.reverse ++ right)).reverse [] [] [] [] [] []
        (((rowsAux leftRev right).flatten.map Γ'.bit).reverse ++ b))
      (right.length * (W * W + 10 * W + 20) + 1) := by
  induction right generalizing leftRev b with
  | nil =>
      simp only [encodeVars, List.flatMap_nil, List.append_nil, rowsAux, List.flatten_nil,
        List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
      cases pass <;> (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
  | cons v right ih =>
      dsimp only
      let W := (encodeVars (leftRev.reverse ++ v :: right)).length
      have hne : encodeVars (v :: right) = v.map Γ'.bit ++ .comma :: encodeVars right := by
        simp [encodeVars, List.append_assoc]
      have h1 : Runs (atPC (.nextVar pass) [] [] a (encodeVars leftRev.reverse).reverse [] [] []
            (encodeVars (v :: right)) [] [] b)
          (atPC (.popV1 pass) [] [] a (encodeVars leftRev.reverse).reverse [] [] []
            (v.map Γ'.bit ++ .comma :: encodeVars right) [] [] b) 1 := by
        rw [hne]
        cases v <;> (apply oneStep <;> first | rfl | (intro k; cases k <;> rfl))
      have h2 := popV1 pass v a (encodeVars leftRev.reverse).reverse [] (encodeVars right) b
      rw [List.append_nil] at h2
      have h3 := popV2 pass a (encodeVars leftRev.reverse).reverse []
        (.comma :: (v.map Γ'.bit).reverse) (encodeVars right) b
      rw [List.reverse_cons, List.reverse_reverse, List.append_nil] at h3
      have h4 := scanR pass false v right a (encodeVars leftRev.reverse).reverse [] [] b
      simp only [Bool.false_or, List.append_nil] at h4
      have h5 := restoreR pass (decide (v ∈ right)) a (encodeVars leftRev.reverse).reverse
        (v.map Γ'.bit ++ [.comma]) [] (encodeVars right).reverse
        ((keepFirst v right false).map Γ'.bit).reverse b
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
      have h6 := revL pass (decide (v ∈ right)) a (encodeVars leftRev.reverse).reverse []
        (v.map Γ'.bit ++ [.comma]) (encodeVars right)
        ((keepFirst v right false).map Γ'.bit).reverse b
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h6
      have h7 := scanL pass (decide (v ∈ right)) v leftRev.reverse a [] (encodeVars right)
        ((keepFirst v right false).map Γ'.bit).reverse b
      rw [List.append_nil] at h7
      have h8 := revRowR pass a (encodeVars leftRev.reverse).reverse (v.map Γ'.bit ++ [.comma])
        (encodeVars right) [] ((keepFirst v right false).map Γ'.bit).reverse
        (.bit (!(decide (v ∈ right) || decide (v ∈ leftRev.reverse))) ::
          (((keepFirst v leftRev.reverse (decide (v ∈ right))).map Γ'.bit).reverse ++ b))
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h8
      have h9 := flushRowR pass a (encodeVars leftRev.reverse).reverse (v.map Γ'.bit ++ [.comma])
        (encodeVars right) ((keepFirst v right false).map Γ'.bit)
        (.bit (!(decide (v ∈ right) || decide (v ∈ leftRev.reverse))) ::
          (((keepFirst v leftRev.reverse (decide (v ∈ right))).map Γ'.bit).reverse ++ b))
      have h10 := pushVtoL pass a (encodeVars leftRev.reverse).reverse (v.map Γ'.bit ++ [.comma])
        (encodeVars right)
        (((keepFirst v right false).map Γ'.bit).reverse ++
          (.bit (!(decide (v ∈ right) || decide (v ∈ leftRev.reverse))) ::
            (((keepFirst v leftRev.reverse (decide (v ∈ right))).map Γ'.bit).reverse ++ b)))
      have hbuf : ((keepFirst v right false).map Γ'.bit).reverse ++
            (.bit (!(decide (v ∈ right) || decide (v ∈ leftRev.reverse))) ::
              (((keepFirst v leftRev.reverse (decide (v ∈ right))).map Γ'.bit).reverse ++ b)) =
          ((rowS leftRev.reverse v right).map Γ'.bit).reverse ++ b := by
        simp only [rowS, List.map_append, List.map_cons, List.reverse_append,
          List.reverse_cons, List.nil_append, List.cons_append, List.append_assoc]
        congr!
      have hlNext : (v.map Γ'.bit ++ [Γ'.comma]).reverse ++ (encodeVars leftRev.reverse).reverse =
          (encodeVars (v :: leftRev).reverse).reverse := by
        simp [encodeVars, List.flatMap_append, List.reverse_append]
      rw [hbuf] at h9
      rw [hbuf, hlNext] at h10
      have hih := ih (v :: leftRev) (((rowS leftRev.reverse v right).map Γ'.bit).reverse ++ b)
      dsimp only at hih
      have hsplit : (v :: leftRev).reverse ++ right = leftRev.reverse ++ v :: right := by simp
      rw [hsplit] at hih
      have hW_def : (encodeVars (leftRev.reverse ++ v :: right)).length = W := rfl
      rw [hW_def] at hih
      have hcomb := (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans hih
      have hrows : ((rowsAux (v :: leftRev) right).flatten.map Γ'.bit).reverse ++
            (((rowS leftRev.reverse v right).map Γ'.bit).reverse ++ b) =
          ((rowsAux leftRev (v :: right)).flatten.map Γ'.bit).reverse ++ b := by
        simp [rowsAux, List.reverse_append, List.append_assoc]
      rw [hrows] at hcomb
      have hW_eq : W = (encodeVars leftRev.reverse).length + (v.length + 1) + (encodeVars right).length := by
        simp [W, encodeVars, List.flatMap_append]; omega
      have hL_le : leftRev.reverse.length ≤ (encodeVars leftRev.reverse).length := encodeVars_len_ge _
      have hR_le : right.length ≤ (encodeVars right).length := encodeVars_len_ge _
      have hkf_len : ((keepFirst v right false).map Γ'.bit).length = right.length := by
        rw [List.length_map, keepFirst_length]
      have hvt_len : (Γ'.comma :: (v.map Γ'.bit).reverse).length = v.length + 1 := by simp
      have hvl_len : (v.map Γ'.bit ++ [Γ'.comma]).length = v.length + 1 := by simp
      have hLrev_len : leftRev.reverse.length = leftRev.length := List.length_reverse
      rw [hkf_len, hvt_len, hvl_len] at hcomb
      apply hcomb.mono
      have hmul1 : right.length * (v.length + 3) + leftRev.reverse.length * (v.length + 3) ≤ W * W + 3 * W := by
        have h1' : right.length + leftRev.reverse.length ≤ W := by omega
        have h2' : v.length ≤ W := by omega
        calc right.length * (v.length + 3) + leftRev.reverse.length * (v.length + 3)
            = (right.length + leftRev.reverse.length) * (v.length + 3) := (Nat.add_mul _ _ _).symm
          _ ≤ W * (W + 3) := Nat.mul_le_mul h1' (by omega)
          _ = W * W + 3 * W := by ring
      have hsucc : (right.length + 1) * (W * W + 10 * W + 20) =
          right.length * (W * W + 10 * W + 20) + (W * W + 10 * W + 20) := by
        rw [Nat.add_mul, Nat.one_mul]
      change _ ≤ (right.length + 1) * (W * W + 10 * W + 20) + 1
      omega

lemma encodeVars_rev (vs : List (List Bool)) (hne : vs ≠ []) :
    ∃ u : Word, encodeVars vs = u ++ [.comma] ∧
      encodeVars (vs.reverse.map List.reverse) = u.reverse ++ [.comma] := by
  induction vs with
  | nil => exact absurd rfl hne
  | cons v vs ih =>
      cases vs with
      | nil =>
          refine ⟨v.map Γ'.bit, by simp [encodeVars], ?_⟩
          simp [encodeVars, List.map_reverse]
      | cons w ws =>
          obtain ⟨u', h1, h2⟩ := ih (List.cons_ne_nil w ws)
          refine ⟨v.map Γ'.bit ++ [.comma] ++ u', ?_, ?_⟩
          · simp only [encodeVars, List.flatMap_cons] at h1 ⊢
            rw [h1]; simp [List.append_assoc]
          · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
              encodeVars, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil] at h2 ⊢
            rw [h2, List.reverse_append, List.reverse_append, List.reverse_singleton,
              List.map_reverse]
            simp [List.append_assoc]

lemma encodeVars_rev_length (vs : List (List Bool)) :
    (encodeVars (vs.reverse.map List.reverse)).length = (encodeVars vs).length := by
  by_cases h : vs = []
  · subst h; rfl
  · obtain ⟨u, h1, h2⟩ := encodeVars_rev vs h
    rw [h1, h2]; simp

lemma pass1Buf1 (a l rt buf : Word) :
    Runs (atPC .pass1Buf1 [] [] a l [] [] [] [] rt [] buf)
      (atPC .pass1Buf2 [] [] a l [] [] [] [] (buf.reverse ++ rt) [] []) (buf.length + 1) := by
  induction buf generalizing rt with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x buf ih =>
      have h : Runs (atPC .pass1Buf1 [] [] a l [] [] [] [] rt [] (x :: buf))
          (atPC .pass1Buf1 [] [] a l [] [] [] [] (x :: rt) [] buf) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: rt))

lemma pass1Buf2 (a l rt : Word) :
    Runs (atPC .pass1Buf2 [] [] a l [] [] [] [] rt [] [])
      (atPC .prepRev1 [] [] (.ket :: (rt.reverse ++ a)) l [] [] [] [] [] [] []) (rt.length + 1) := by
  induction rt generalizing a with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x rt ih =>
      have h : Runs (atPC .pass1Buf2 [] [] a l [] [] [] [] (x :: rt) [] [])
          (atPC .pass1Buf2 [] [] (x :: a) l [] [] [] [] rt [] []) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: a))

lemma prepRev2 (a l rt : Word) :
    Runs (atPC .prepRev2 [] [] a l [] [] [] [] rt [] [])
      (atPC .prepRev3 [] [] a [] [] [] [] [.comma] (l.reverse ++ rt) [] []) (l.length + 1) := by
  induction l generalizing rt with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x l ih =>
      have h : Runs (atPC .prepRev2 [] [] a (x :: l) [] [] [] [] rt [] [])
          (atPC .prepRev2 [] [] a l [] [] [] [] (x :: rt) [] []) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: rt))

lemma prepRev3 (a r rt : Word) :
    Runs (atPC .prepRev3 [] [] a [] [] [] [] r rt [] [])
      (atPC (.nextVar true) [] [] a [] [] [] [] (rt.reverse ++ r) [] [] []) (rt.length + 1) := by
  induction rt generalizing r with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x rt ih =>
      have h : Runs (atPC .prepRev3 [] [] a [] [] [] [] r (x :: rt) [] [])
          (atPC .prepRev3 [] [] a [] [] [] [] (x :: r) rt [] []) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: r))

lemma prepRev (a : Word) (vs : List (List Bool)) :
    Runs (atPC .prepRev1 [] [] a (encodeVars vs).reverse [] [] [] [] [] [] [])
      (atPC (.nextVar true) [] [] a [] [] [] [] (encodeVars (vs.reverse.map List.reverse)) [] [] [])
      (2 * (encodeVars vs).length + 3) := by
  by_cases h : vs = []
  · subst h
    simp only [encodeVars, List.flatMap_nil, List.reverse_nil, List.map_nil]
    have h1 := oneStep (pc := .prepRev1) (i := []) (o := []) (a := a) (l := []) (lt := [])
      (v := []) (vt := []) (r := []) (rt := []) (rr := []) (b := [])
      (c' := atPC (.nextVar true) [] [] a [] [] [] [] [] [] [] []) rfl rfl
      (fun k => by cases k <;> rfl)
    exact h1.mono (by simp)
  · obtain ⟨u, h1, h2⟩ := encodeVars_rev vs h
    rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append, h2]
    have hstep : Runs (atPC .prepRev1 [] [] a (.comma :: u.reverse) [] [] [] [] [] [] [])
        (atPC .prepRev2 [] [] a u.reverse [] [] [] [] [] [] []) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    have h2' := prepRev2 a u.reverse []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h2'
    have h3' := prepRev3 a [.comma] u
    exact ((hstep.trans h2').trans h3').mono (by simp; omega)

lemma pass2CleanL (a l buf : Word) :
    Runs (atPC .pass2CleanL [] [] a l [] [] [] [] [] [] buf)
      (atPC .pass2Buf [] [] a [] [] [] [] [] [] [] buf) (l.length + 1) := by
  induction l with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x l ih =>
      have h : Runs (atPC .pass2CleanL [] [] a (x :: l) [] [] [] [] [] [] buf)
          (atPC .pass2CleanL [] [] a l [] [] [] [] [] [] buf) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons] using h.trans ih

lemma pass2Buf (a buf : Word) :
    Runs (atPC .pass2Buf [] [] a [] [] [] [] [] [] [] buf)
      (atPC .turn [] [] (buf.reverse ++ a) [] [] [] [] [] [] [] []) (buf.length + 1) := by
  induction buf generalizing a with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x buf ih =>
      have h : Runs (atPC .pass2Buf [] [] a [] [] [] [] [] [] [] (x :: buf))
          (atPC .pass2Buf [] [] (x :: a) [] [] [] [] [] [] [] buf) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: a))

lemma turn (o a : Word) :
    Runs (atPC .turn [] o a [] [] [] [] [] [] [] [])
      (atPC .done [] (a.reverse ++ o) [] [] [] [] [] [] [] [] []) (a.length + 1) := by
  induction a generalizing o with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x a ih =>
      have h : Runs (atPC .turn [] o (x :: a) [] [] [] [] [] [] [] [])
          (atPC .turn [] (x :: o) a [] [] [] [] [] [] [] []) 1 := by
        apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: o))

lemma halt (o : Word) :
    Runs (atPC .done [] o [] [] [] [] [] [] [] [] []) (haltList machine o) 1 := by
  apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)

lemma initEq (i : Word) :
    initList machine i = atPC .copyPols i [] [] [] [] [] [] [] [] [] [] := by
  unfold initList atPC
  congr 1; funext k; cases k <;> rfl

lemma matSOf_flatten_length {α : Type} [DecidableEq α] (vs : List α) :
    (matSOf vs).flatten.length = vs.length * vs.length := by
  have hrow : ∀ r ∈ matSOf vs, r.length = vs.length := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [matSOf_length] at hk
    rw [matSOf_getElem vs k hk, rowS_length, List.length_take_of_le (Nat.le_of_lt hk),
      List.length_drop]
    omega
  have hflat : ∀ (L : List (List Bool)) (n : ℕ),
      (∀ r ∈ L, r.length = n) → L.flatten.length = L.length * n := by
    intro L n hL
    induction L with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatten_cons, List.length_append, hL x (by simp),
          ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
        omega
  rw [hflat _ vs.length hrow, matSOf_length]

theorem poly : Nonempty (TM2ComputableInPolyTime encodeParsed encodeWithS computeWithS) := by
  let T : Polynomial ℕ :=
    Polynomial.C 4 * (Polynomial.X * Polynomial.X * Polynomial.X) +
      Polynomial.C 50 * (Polynomial.X * Polynomial.X) +
      Polynomial.C 80 * Polynomial.X + Polynomial.C 40
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl A
    outputAlphabet := Equiv.refl A
    time := T
    outputsFun := fun p => ?_ }⟩
  let L := (encodeParsed p).length
  let P := (encodePols p.pols).length
  let W := (encodeVars p.vars).length
  have hPW : L = P + 1 + W := by simp [L, P, W, encodeParsed]; omega
  have hnilV : encodeVars [] = [] := rfl
  have h1 := copyPols_aux p.pols (encodeVars p.vars) []
  rw [List.append_nil] at h1
  have h2 := loadR1 (encodeVars p.vars) [] (.ket :: (encodePols p.pols).reverse)
  rw [List.append_nil] at h2
  have h3 := loadR2 (encodeVars p.vars).reverse [] (.ket :: (encodePols p.pols).reverse)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
  have h4 := computeLoop false [] p.vars (.ket :: (encodePols p.pols).reverse) []
  dsimp only at h4
  rw [List.reverse_nil, List.nil_append, hnilV, List.reverse_nil, List.append_nil] at h4
  have h5 := pass1Buf1 (.ket :: (encodePols p.pols).reverse) (encodeVars p.vars).reverse []
    ((matSOf p.vars).flatten.map Γ'.bit).reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
  have h6 := pass1Buf2 (.ket :: (encodePols p.pols).reverse) (encodeVars p.vars).reverse
    ((matSOf p.vars).flatten.map Γ'.bit)
  have h7 := prepRev (.ket :: (((matSOf p.vars).flatten.map Γ'.bit).reverse ++
      (.ket :: (encodePols p.pols).reverse))) p.vars
  have h8 := computeLoop true [] (p.vars.reverse.map List.reverse)
    (.ket :: (((matSOf p.vars).flatten.map Γ'.bit).reverse ++
      (.ket :: (encodePols p.pols).reverse))) []
  dsimp only at h8
  rw [List.reverse_nil, List.nil_append, hnilV, List.reverse_nil, List.append_nil] at h8
  have h9 := pass2CleanL
    (.ket :: (((matSOf p.vars).flatten.map Γ'.bit).reverse ++
      (.ket :: (encodePols p.pols).reverse)))
    (encodeVars (p.vars.reverse.map List.reverse)).reverse
    ((matSOf (p.vars.reverse.map List.reverse)).flatten.map Γ'.bit).reverse
  have h10 := pass2Buf
    (.ket :: (((matSOf p.vars).flatten.map Γ'.bit).reverse ++
      (.ket :: (encodePols p.pols).reverse)))
    ((matSOf (p.vars.reverse.map List.reverse)).flatten.map Γ'.bit).reverse
  have hacc_eq : (((matSOf (p.vars.reverse.map List.reverse)).flatten.map Γ'.bit).reverse).reverse ++
        (.ket :: (((matSOf p.vars).flatten.map Γ'.bit).reverse ++
          (.ket :: (encodePols p.pols).reverse))) =
      (encodeWithS (computeWithS p)).reverse := by
    simp [encodeWithS, computeWithS, List.reverse_append, List.map_reverse, List.append_assoc]
  rw [hacc_eq] at h10
  have h11 := turn [] (encodeWithS (computeWithS p)).reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h11
  have h12 := halt (encodeWithS (computeWithS p))
  have hrun := ((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12
  rw [show encodePols p.pols ++ .ket :: encodeVars p.vars = encodeParsed p by simp [encodeParsed],
    ← initEq] at hrun
  have hM_le : p.vars.length ≤ W := encodeVars_len_ge p.vars
  have hWrev : (encodeVars (p.vars.reverse.map List.reverse)).length = W :=
    encodeVars_rev_length p.vars
  have hSlen : ((matSOf p.vars).flatten.map Γ'.bit).length = p.vars.length * p.vars.length := by
    rw [List.length_map, matSOf_flatten_length]
  have hSTlen : ((matSOf (p.vars.reverse.map List.reverse)).flatten.map Γ'.bit).length =
      p.vars.length * p.vars.length := by
    rw [List.length_map, matSOf_flatten_length, List.length_map, List.length_reverse]
  have hOutLen : (encodeWithS (computeWithS p)).length =
      P + 1 + p.vars.length * p.vars.length + 1 + p.vars.length * p.vars.length := by
    unfold encodeWithS computeWithS
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_reverse,
      matSOf_flatten_length, List.length_map]
    omega
  have hMM_le : p.vars.length * p.vars.length ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
  have hMWW_le : p.vars.length * (W * W + 10 * W + 20) ≤ L * (L * L + 10 * L + 20) := by
    have h1' : p.vars.length ≤ L := by omega
    have h2' : W ≤ L := by omega
    have h3' : W * W ≤ L * L := Nat.mul_le_mul h2' h2'
    exact Nat.mul_le_mul h1' (by omega)
  have hbound :
      P + 1 + (W + 1) + (W + 1) +
      (p.vars.length * (W * W + 10 * W + 20) + 1) +
      (((matSOf p.vars).flatten.map Γ'.bit).length + 1) +
      (((matSOf p.vars).flatten.map Γ'.bit).length + 1) +
      (2 * W + 3) +
      ((p.vars.reverse.map List.reverse).length *
        ((encodeVars (p.vars.reverse.map List.reverse)).length *
          (encodeVars (p.vars.reverse.map List.reverse)).length +
          10 * (encodeVars (p.vars.reverse.map List.reverse)).length + 20) + 1) +
      ((encodeVars (p.vars.reverse.map List.reverse)).reverse.length + 1) +
      (((matSOf (p.vars.reverse.map List.reverse)).flatten.map Γ'.bit).reverse.length + 1) +
      ((encodeWithS (computeWithS p)).length + 1) + 1 ≤ T.eval L := by
    rw [hSlen, List.length_map, List.length_reverse, List.length_reverse, List.length_reverse,
      hWrev, hSTlen, hOutLen]
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h4' : 2 * (L * (L * L + 10 * L + 20)) = 2 * (L * L * L) + 20 * (L * L) + 40 * L := by ring
    omega
  have hout : Nonempty (TM2OutputsInTime machine (encodeParsed p)
      (some (encodeWithS (computeWithS p))) (T.eval L)) := by
    obtain ⟨k, hk, he⟩ := hrun.mono hbound
    exact ⟨⟨⟨k, he⟩, hk⟩⟩
  let Spec (i o : Word) := TM2OutputsInTime machine i (some o) (T.eval (encodeParsed p).length)
  change Spec ((encodeParsed p).map id) ((encodeWithS (computeWithS p)).map id)
  rw [List.map_id, List.map_id]
  exact Classical.choice hout

end PermStage

/-! ### Section 4: Stage 3 (`EmitStage`) — `encodeWithS (computeWithS (parseCNF φ)) ↦ encodeGraph (buildGraph φ)` -/

namespace EmitStage

inductive Tape
  | input | out | acc | pols | polsTmp | sTape | m | k | n | x | iB | iA | cB | cA
  deriving DecidableEq

instance : Fintype Tape where
  elems := {.input, .out, .acc, .pols, .polsTmp, .sTape, .m, .k, .n, .x, .iB, .iA, .cB, .cA}
  complete := by intro t; cases t <;> simp

inductive CellKind
  | constM (b : Bool)
  | constK (b : Bool)
  | idM
  | idK
  | copyST
  | copyS
  | clausePol (b : Bool)

def cellKind (blk col : Fin 9) (pol : Bool) : CellKind :=
  match blk.1, col.1 with
  | 0, 0 => .constM false
  | 0, 1 => .constK false
  | 0, 2 => .constM false
  | 0, 3 => .constM true
  | 0, 4 => .constK false
  | 0, 5 => .constM false
  | 0, 6 => .idM
  | 0, 7 => .idM
  | 0, 8 => .constK false
  | 1, 0 => .constM false
  | 1, 1 => .constK false
  | 1, 2 => .constM false
  | 1, 3 => .constM false
  | 1, 4 => .idK
  | 1, 5 => .constM false
  | 1, 6 => .clausePol false
  | 1, 7 => .clausePol true
  | 1, 8 => .constK false
  | 2, 0 => .constM false
  | 2, 1 => .constK false
  | 2, 2 => .constM false
  | 2, 3 => .constM false
  | 2, 4 => .constK false
  | 2, 5 => .idM
  | 2, 6 => .constM true
  | 2, 7 => .constM true
  | 2, 8 => .constK true
  | 3, 0 => .constM true
  | 3, 1 => .constK false
  | 3, 2 => .constM false
  | 3, 3 => .constM false
  | 3, 4 => .constK false
  | 3, 5 => .constM false
  | 3, 6 => .copyST
  | 3, 7 => .idM
  | 3, 8 => .constK false
  | 4, 0 => .constM false
  | 4, 1 => .idK
  | 4, 2 => .constM false
  | 4, 3 => .constM false
  | 4, 4 => .constK false
  | 4, 5 => .constM false
  | 4, 6 => .constM true
  | 4, 7 => .constM true
  | 4, 8 => .constK true
  | 5, 0 => .constM false
  | 5, 1 => .constK false
  | 5, 2 => .idM
  | 5, 3 => .constM false
  | 5, 4 => .constK false
  | 5, 5 => .constM false
  | 5, 6 => .constM true
  | 5, 7 => .constM true
  | 5, 8 => .constK true
  | 6, 0 => .idM
  | 6, 1 => if !pol then .idK else .constK false
  | 6, 2 => .constM true
  | 6, 3 => .copyS
  | 6, 4 => .constK true
  | 6, 5 => .constM true
  | 6, 6 => .constM false
  | 6, 7 => .constM false
  | 6, 8 => .constK false
  | 7, 0 => .idM
  | 7, 1 => if pol then .idK else .constK false
  | 7, 2 => .constM true
  | 7, 3 => .idM
  | 7, 4 => .constK true
  | 7, 5 => .constM true
  | 7, 6 => .constM false
  | 7, 7 => .constM false
  | 7, 8 => .constK false
  | _, 0 => .constM false
  | _, 1 => .constK false
  | _, 2 => .constM true
  | _, 3 => .constM false
  | _, 4 => .constK true
  | _, 5 => .constM true
  | _, 6 => .constM false
  | _, 7 => .constM false
  | _, _ => .constK false

inductive PC
  | scanPols | revPols | loadS1 | loadS2 | binary | pairs | unhalf
  | startBlock (blk : Fin 9)
  | prepM (blk : Fin 9) | restM (blk : Fin 9)
  | prepK (blk : Fin 9) | restK (blk : Fin 9)
  | mRow (blk : Fin 9) | kRow (blk : Fin 9) | pRow (blk : Fin 9)
  | finPols (blk : Fin 9) | finIB (blk : Fin 9) | finCB (blk : Fin 9)
  | emitCell (blk col : Fin 9) (pol : Bool)
  | constLoop (isM b : Bool) (blk col : Fin 9) (pol : Bool)
  | constRest (isM : Bool) (blk col : Fin 9) (pol : Bool)
  | idPre (isM : Bool) (blk col : Fin 9) (pol : Bool)
  | idRestPre (isM : Bool) (blk col : Fin 9) (pol : Bool)
  | idPost (isM : Bool) (blk col : Fin 9) (pol : Bool)
  | idRestPost (isM : Bool) (blk col : Fin 9) (pol : Bool)
  | copyLoop (isS : Bool) (blk col : Fin 9) (pol : Bool)
  | cpPre (b : Bool) (blk col : Fin 9) (pol : Bool)
  | cpCur (b : Bool) (blk col : Fin 9) (pol : Bool)
  | cpPost (blk col : Fin 9) (pol : Bool)
  | cpRestCB (blk col : Fin 9) (pol : Bool)
  | cpRestPols (blk col : Fin 9) (pol : Bool)
  | cleanPols | cleanM | cleanK | turn | done

instance : Fintype PC :=
  Fintype.ofEquiv
    (Fin 12 ⊕ (Fin 11 × Fin 9) ⊕ (Fin 4 × Fin 9 × Fin 9 × Bool) ⊕
      (Fin 8 × Bool × Fin 9 × Fin 9 × Bool) ⊕ (Bool × Bool × Fin 9 × Fin 9 × Bool))
    { toFun := fun
        | .inl 0 => .scanPols | .inl 1 => .revPols | .inl 2 => .loadS1 | .inl 3 => .loadS2
        | .inl 4 => .binary | .inl 5 => .pairs | .inl 6 => .unhalf | .inl 7 => .cleanPols
        | .inl 8 => .cleanM | .inl 9 => .cleanK | .inl 10 => .turn | .inl 11 => .done
        | .inr (.inl (0, b)) => .startBlock b | .inr (.inl (1, b)) => .prepM b
        | .inr (.inl (2, b)) => .restM b | .inr (.inl (3, b)) => .prepK b
        | .inr (.inl (4, b)) => .restK b | .inr (.inl (5, b)) => .mRow b
        | .inr (.inl (6, b)) => .kRow b | .inr (.inl (7, b)) => .pRow b
        | .inr (.inl (8, b)) => .finPols b | .inr (.inl (9, b)) => .finIB b
        | .inr (.inl (10, b)) => .finCB b
        | .inr (.inr (.inl (0, b, c, p))) => .emitCell b c p
        | .inr (.inr (.inl (1, b, c, p))) => .cpPost b c p
        | .inr (.inr (.inl (2, b, c, p))) => .cpRestCB b c p
        | .inr (.inr (.inl (3, b, c, p))) => .cpRestPols b c p
        | .inr (.inr (.inr (.inl (0, f, b, c, p)))) => .constRest f b c p
        | .inr (.inr (.inr (.inl (1, f, b, c, p)))) => .idPre f b c p
        | .inr (.inr (.inr (.inl (2, f, b, c, p)))) => .idRestPre f b c p
        | .inr (.inr (.inr (.inl (3, f, b, c, p)))) => .idPost f b c p
        | .inr (.inr (.inr (.inl (4, f, b, c, p)))) => .idRestPost f b c p
        | .inr (.inr (.inr (.inl (5, f, b, c, p)))) => .copyLoop f b c p
        | .inr (.inr (.inr (.inl (6, f, b, c, p)))) => .cpPre f b c p
        | .inr (.inr (.inr (.inl (7, f, b, c, p)))) => .cpCur f b c p
        | .inr (.inr (.inr (.inr (f, g, b, c, p)))) => .constLoop f g b c p
      invFun := fun
        | .scanPols => .inl 0 | .revPols => .inl 1 | .loadS1 => .inl 2 | .loadS2 => .inl 3
        | .binary => .inl 4 | .pairs => .inl 5 | .unhalf => .inl 6 | .cleanPols => .inl 7
        | .cleanM => .inl 8 | .cleanK => .inl 9 | .turn => .inl 10 | .done => .inl 11
        | .startBlock b => .inr (.inl (0, b)) | .prepM b => .inr (.inl (1, b))
        | .restM b => .inr (.inl (2, b)) | .prepK b => .inr (.inl (3, b))
        | .restK b => .inr (.inl (4, b)) | .mRow b => .inr (.inl (5, b))
        | .kRow b => .inr (.inl (6, b)) | .pRow b => .inr (.inl (7, b))
        | .finPols b => .inr (.inl (8, b)) | .finIB b => .inr (.inl (9, b))
        | .finCB b => .inr (.inl (10, b))
        | .emitCell b c p => .inr (.inr (.inl (0, b, c, p)))
        | .cpPost b c p => .inr (.inr (.inl (1, b, c, p)))
        | .cpRestCB b c p => .inr (.inr (.inl (2, b, c, p)))
        | .cpRestPols b c p => .inr (.inr (.inl (3, b, c, p)))
        | .constRest f b c p => .inr (.inr (.inr (.inl (0, f, b, c, p))))
        | .idPre f b c p => .inr (.inr (.inr (.inl (1, f, b, c, p))))
        | .idRestPre f b c p => .inr (.inr (.inr (.inl (2, f, b, c, p))))
        | .idPost f b c p => .inr (.inr (.inr (.inl (3, f, b, c, p))))
        | .idRestPost f b c p => .inr (.inr (.inr (.inl (4, f, b, c, p))))
        | .copyLoop f b c p => .inr (.inr (.inr (.inl (5, f, b, c, p))))
        | .cpPre f b c p => .inr (.inr (.inr (.inl (6, f, b, c, p))))
        | .cpCur f b c p => .inr (.inr (.inr (.inl (7, f, b, c, p))))
        | .constLoop f g b c p => .inr (.inr (.inr (.inr (f, g, b, c, p))))
      left_inv := fun x => by
        rcases x with i | ⟨i, b⟩ | ⟨i, b, c, p⟩ | ⟨i, f, b, c, p⟩ | ⟨f, g, b, c, p⟩
        · fin_cases i <;> rfl
        · fin_cases i <;> rfl
        · fin_cases i <;> rfl
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

abbrev Instr := TM2.Stmt (fun _ : Tape => A) PC (Option A)
abbrev Config := TM2.Cfg (fun _ : Tape => A) PC (Option A)

def go (l : PC) : Instr := .load (fun _ => none) (.goto fun _ => l)
def put (t : Tape) (s : A) (q : Instr) : Instr := .push t (fun _ => s) q

def takeOne (t : Tape) (yes no : Instr) : Instr :=
  .pop t (fun _ b => b) (.branch Option.isSome yes no)

def more (t : Tape) (yes no : Instr) : Instr :=
  .peek t (fun _ b => b) (.branch Option.isSome yes no)

def isMBlock (blk : Fin 9) : Bool := blk.1 == 0 || blk.1 == 2 || blk.1 == 3 || blk.1 == 5
def isPBlock (blk : Fin 9) : Bool := blk.1 == 6 || blk.1 == 7

def afterCell (blk col : Fin 9) (pol : Bool) : Instr :=
  if h : col.1 < 8 then go (.emitCell blk ⟨col.1 + 1, by omega⟩ pol)
  else if isMBlock blk then put .iB .blank (go (.mRow blk))
  else if isPBlock blk then put .iB .blank (put .cA .blank (go (.pRow blk)))
  else put .cB .blank (go (.kRow blk))

def nextBlockInstr (blk : Fin 9) : Instr :=
  if h : blk.1 < 8 then go (.startBlock ⟨blk.1 + 1, by omega⟩)
  else go .cleanPols

def dispatch : PC → Instr
  | .scanPols => .pop .input (fun _ b => b)
      (.branch (fun b => b == some .ket) (go .revPols)
        (.push .polsTmp (fun s => s.getD .blank)
          (.branch (fun b => b == some .comma)
            (put .k .blank (put .n .blank (put .n .blank (put .n .blank (go .scanPols)))))
            (put .m .blank (put .n .blank (put .n .blank (put .n .blank
              (put .n .blank (put .n .blank (put .n .blank (go .scanPols)))))))))))
  | .revPols => takeOne .polsTmp (.push .pols (fun s => s.getD .blank) (go .revPols)) (go .loadS1)
  | .loadS1 => .pop .input (fun _ b => b)
      (.branch (fun b => b == some .ket) (go .loadS2)
        (.push .polsTmp (fun s => s.getD .blank) (go .loadS1)))
  | .loadS2 => takeOne .polsTmp (.push .sTape (fun s => s.getD .blank) (go .loadS2)) (go .binary)
  | .binary => more .n (go .pairs) (put .acc .comma (go (.startBlock 0)))
  | .pairs => takeOne .n
      (takeOne .n (put .x .blank (go .pairs)) (put .acc (.bit true) (go .unhalf)))
      (put .acc (.bit false) (go .unhalf))
  | .unhalf => takeOne .x (put .n .blank (go .unhalf)) (go .binary)
  | .startBlock blk =>
      if isMBlock blk || isPBlock blk then go (.prepM blk) else go (.prepK blk)
  | .prepM blk => takeOne .m (put .x .blank (put .iA .blank (go (.prepM blk)))) (go (.restM blk))
  | .restM blk => takeOne .x (put .m .blank (go (.restM blk)))
      (if isPBlock blk then go (.prepK blk) else go (.mRow blk))
  | .prepK blk => takeOne .k (put .x .blank (put .cA .blank (go (.prepK blk)))) (go (.restK blk))
  | .restK blk => takeOne .x (put .k .blank (go (.restK blk)))
      (if isPBlock blk then go (.pRow blk) else go (.kRow blk))
  | .mRow blk => takeOne .iA (go (.emitCell blk 0 false)) (go (.finPols blk))
  | .kRow blk => takeOne .cA (go (.emitCell blk 0 false)) (go (.finPols blk))
  | .pRow blk => .pop .pols (fun _ b => b)
      (.branch Option.isSome
        (.push .polsTmp (fun s => s.getD .blank)
          (.branch (fun b => b == some .comma)
            (.pop .cA (fun s _ => s) (put .cB .blank (go (.pRow blk))))
            (.pop .iA (fun s _ => s) (.pop .cA (fun s _ => s)
              (.branch (fun b => b == some (.bit true))
                (go (.emitCell blk 0 true)) (go (.emitCell blk 0 false)))))))
        (go (.finPols blk)))
  | .finPols blk => takeOne .polsTmp (.push .pols (fun s => s.getD .blank) (go (.finPols blk)))
      (go (.finIB blk))
  | .finIB blk => takeOne .iB (go (.finIB blk)) (go (.finCB blk))
  | .finCB blk => takeOne .cB (go (.finCB blk)) (nextBlockInstr blk)
  | .emitCell blk col pol =>
      match cellKind blk col pol with
      | .constM b => go (.constLoop true b blk col pol)
      | .constK b => go (.constLoop false b blk col pol)
      | .idM => go (.idPre true blk col pol)
      | .idK => go (.idPre false blk col pol)
      | .copyST => go (.copyLoop false blk col pol)
      | .copyS => go (.copyLoop true blk col pol)
      | .clausePol b => go (.cpPre b blk col pol)
  | .constLoop isM b blk col pol =>
      takeOne (if isM then .m else .k)
        (put .x .blank (put .acc (.bit b) (go (.constLoop isM b blk col pol))))
        (go (.constRest isM blk col pol))
  | .constRest isM blk col pol =>
      takeOne .x (put (if isM then .m else .k) .blank (go (.constRest isM blk col pol)))
        (afterCell blk col pol)
  | .idPre isM blk col pol =>
      takeOne (if isM then .iB else .cB)
        (put .x .blank (put .acc (.bit false) (go (.idPre isM blk col pol))))
        (put .acc (.bit true) (go (.idRestPre isM blk col pol)))
  | .idRestPre isM blk col pol =>
      takeOne .x (put (if isM then .iB else .cB) .blank (go (.idRestPre isM blk col pol)))
        (go (.idPost isM blk col pol))
  | .idPost isM blk col pol =>
      takeOne (if isM then .iA else .cA)
        (put .x .blank (put .acc (.bit false) (go (.idPost isM blk col pol))))
        (go (.idRestPost isM blk col pol))
  | .idRestPost isM blk col pol =>
      takeOne .x (put (if isM then .iA else .cA) .blank (go (.idRestPost isM blk col pol)))
        (afterCell blk col pol)
  | .copyLoop isS blk col pol =>
      takeOne .m
        (put .x .blank (.pop (if isS then .sTape else .input) (fun _ b => b)
          (.push .acc (fun s => s.getD .blank) (go (.copyLoop isS blk col pol)))))
        (go (.constRest true blk col pol))
  | .cpPre b blk col pol =>
      more .cB
        (.pop .pols (fun _ s => s)
          (.push .polsTmp (fun s => s.getD .blank)
            (.branch (fun s => s == some .comma)
              (.pop .cB (fun s _ => s) (put .x .blank (go (.cpPre b blk col pol))))
              (put .acc (.bit false) (go (.cpPre b blk col pol))))))
        (go (.cpCur b blk col pol))
  | .cpCur b blk col pol =>
      .pop .pols (fun _ s => s)
        (.push .polsTmp (fun s => s.getD .blank)
          (.branch (fun s => s == some .comma)
            (go (.cpPost blk col pol))
            (.branch (fun s => s == some (.bit b))
              (put .acc (.bit true) (go (.cpCur b blk col pol)))
              (put .acc (.bit false) (go (.cpCur b blk col pol))))))
  | .cpPost blk col pol =>
      .pop .pols (fun _ s => s)
        (.branch Option.isSome
          (.push .polsTmp (fun s => s.getD .blank)
            (.branch (fun s => s == some .comma)
              (go (.cpPost blk col pol))
              (put .acc (.bit false) (go (.cpPost blk col pol)))))
          (go (.cpRestCB blk col pol)))
  | .cpRestCB blk col pol =>
      takeOne .x (put .cB .blank (go (.cpRestCB blk col pol))) (go (.cpRestPols blk col pol))
  | .cpRestPols blk col pol =>
      takeOne .polsTmp (.push .pols (fun s => s.getD .blank) (go (.cpRestPols blk col pol)))
        (afterCell blk col pol)
  | .cleanPols => takeOne .pols (go .cleanPols) (go .cleanM)
  | .cleanM => takeOne .m (go .cleanM) (go .cleanK)
  | .cleanK => takeOne .k (go .cleanK) (go .turn)
  | .turn => takeOne .acc (.push .out (fun s => s.getD .blank) (go .turn)) (go .done)
  | .done => .halt

def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ _ := A
  Λ := PC
  main := .scanPols
  σ := Option A
  initialState := none
  m := dispatch

def unary : ℕ → Word
  | 0 => []
  | n + 1 => .blank :: unary n

def storeOf (i o a p pt s : Word) (m k n x iB iA cB cA : ℕ) : Tape → Word
  | .input => i
  | .out => o
  | .acc => a
  | .pols => p
  | .polsTmp => pt
  | .sTape => s
  | .m => unary m
  | .k => unary k
  | .n => unary n
  | .x => unary x
  | .iB => unary iB
  | .iA => unary iA
  | .cB => unary cB
  | .cA => unary cA

def atPC (pc : PC) (i o a p pt s : Word) (m k n x iB iA cB cA : ℕ) : Config :=
  ⟨some pc, none, storeOf i o a p pt s m k n x iB iA cB cA⟩

def Runs (c c' : Config) (t : ℕ) : Prop :=
  ∃ n ≤ t, (flip bind (TM2.step dispatch))^[n] (some c) = some c'

lemma Runs.refl (c : Config) : Runs c c 0 := ⟨0, le_rfl, rfl⟩

lemma Runs.trans {c c' c'' : Config} {t t' : ℕ} (h : Runs c c' t) (g : Runs c' c'' t') :
    Runs c c'' (t + t') := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, hm, hg⟩ := g
  exact ⟨m + n, by omega, by rw [Function.iterate_add_apply, he, hg]⟩

lemma Runs.mono {c c' : Config} {t t' : ℕ} (h : Runs c c' t) (le : t ≤ t') : Runs c c' t' := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans le, he⟩

lemma oneStep {pc : PC} {i o a p pt s : Word} {m k n x iB iA cB cA : ℕ} {c' : Config}
    (hl : (TM2.stepAux (dispatch pc) none (storeOf i o a p pt s m k n x iB iA cB cA)).l = c'.l)
    (hv : (TM2.stepAux (dispatch pc) none (storeOf i o a p pt s m k n x iB iA cB cA)).var = c'.var)
    (hs : ∀ t, (TM2.stepAux (dispatch pc) none (storeOf i o a p pt s m k n x iB iA cB cA)).stk t =
      c'.stk t) :
    Runs (atPC pc i o a p pt s m k n x iB iA cB cA) c' 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux (dispatch pc) none (storeOf i o a p pt s m k n x iB iA cB cA)) = some c'
  have h : ∀ u v : Config, u.l = v.l → u.var = v.var → u.stk = v.stk → u = v := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
  exact congrArg some (h _ _ hl hv (funext hs))

/-! #### Setup lemmas -/

lemma scanPols_clause (cl : List Bool) (i pt : Word) (m k n : ℕ) :
    Runs (atPC .scanPols (cl.map Γ'.bit ++ .comma :: i) [] [] [] pt [] m k n 0 0 0 0 0)
      (atPC .scanPols i [] [] [] (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) []
        (m + cl.length) (k + 1) (n + 6 * cl.length + 3) 0 0 0 0 0) (cl.length + 1) := by
  induction cl generalizing pt m n with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons b cl ih =>
      have h : Runs (atPC .scanPols ((b :: cl).map Γ'.bit ++ .comma :: i) [] [] [] pt [] m k n 0 0 0 0 0)
          (atPC .scanPols (cl.map Γ'.bit ++ .comma :: i) [] [] [] (.bit b :: pt) []
            (m + 1) k (n + 6) 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      have g := h.trans (ih (.bit b :: pt) (m + 1) (n + 6))
      rw [show m + 1 + cl.length = m + (b :: cl).length by simp; omega,
        show n + 6 + 6 * cl.length + 3 = n + 6 * (b :: cl).length + 3 by simp; omega] at g
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using g

lemma scanPols_all (pols : List (List Bool)) (i pt : Word) (m k n : ℕ) :
    Runs (atPC .scanPols (encodePols pols ++ .ket :: i) [] [] [] pt [] m k n 0 0 0 0 0)
      (atPC .revPols i [] [] [] ((encodePols pols).reverse ++ pt) []
        (m + pols.flatten.length) (k + pols.length)
        (n + 6 * pols.flatten.length + 3 * pols.length) 0 0 0 0 0)
      ((encodePols pols).length + 1) := by
  induction pols generalizing pt m k n with
  | nil =>
      simp only [encodePols, List.flatMap_nil, List.nil_append, List.reverse_nil,
        List.flatten_nil, List.length_nil, Nat.add_zero, Nat.mul_zero]
      apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons cl pols ih =>
      have hne : encodePols (cl :: pols) ++ .ket :: i =
          cl.map Γ'.bit ++ .comma :: (encodePols pols ++ .ket :: i) := by
        simp [encodePols, List.append_assoc]
      have h1 := scanPols_clause cl (encodePols pols ++ .ket :: i) pt m k n
      have h2 := ih (.comma :: ((cl.map Γ'.bit).reverse ++ pt))
        (m + cl.length) (k + 1) (n + 6 * cl.length + 3)
      have g := h1.trans h2
      have hpt : (encodePols pols).reverse ++ (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) =
          (encodePols (cl :: pols)).reverse ++ pt := by
        simp [encodePols, List.reverse_append, List.append_assoc]
      have hlen : (encodePols (cl :: pols)).length = cl.length + 1 + (encodePols pols).length := by
        simp [encodePols]; omega
      rw [hpt,
        show m + cl.length + pols.flatten.length = m + (cl :: pols).flatten.length by simp; omega,
        show k + 1 + pols.length = k + (cl :: pols).length by simp; omega,
        show n + 6 * cl.length + 3 + 6 * pols.flatten.length + 3 * pols.length =
          n + 6 * (cl :: pols).flatten.length + 3 * (cl :: pols).length by simp; omega] at g
      rw [hne]
      exact g.mono (by rw [hlen]; omega)

lemma revPols (i p pt : Word) (m k n : ℕ) :
    Runs (atPC .revPols i [] [] p pt [] m k n 0 0 0 0 0)
      (atPC .loadS1 i [] [] (pt.reverse ++ p) [] [] m k n 0 0 0 0 0) (pt.length + 1) := by
  induction pt generalizing p with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons x pt ih =>
      have h : Runs (atPC .revPols i [] [] p (x :: pt) [] m k n 0 0 0 0 0)
          (atPC .revPols i [] [] (x :: p) pt [] m k n 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: p))

lemma loadS1 (bs : List Bool) (i p pt : Word) (m k n : ℕ) :
    Runs (atPC .loadS1 (bs.map Γ'.bit ++ .ket :: i) [] [] p pt [] m k n 0 0 0 0 0)
      (atPC .loadS2 i [] [] p ((bs.map Γ'.bit).reverse ++ pt) [] m k n 0 0 0 0 0) (bs.length + 1) := by
  induction bs generalizing pt with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons b bs ih =>
      have h : Runs (atPC .loadS1 ((b :: bs).map Γ'.bit ++ .ket :: i) [] [] p pt [] m k n 0 0 0 0 0)
          (atPC .loadS1 (bs.map Γ'.bit ++ .ket :: i) [] [] p (.bit b :: pt) [] m k n 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit b :: pt))

lemma loadS2 (i p pt s : Word) (m k n : ℕ) :
    Runs (atPC .loadS2 i [] [] p pt s m k n 0 0 0 0 0)
      (atPC .binary i [] [] p [] (pt.reverse ++ s) m k n 0 0 0 0 0) (pt.length + 1) := by
  induction pt generalizing s with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons x pt ih =>
      have h : Runs (atPC .loadS2 i [] [] p (x :: pt) s m k n 0 0 0 0 0)
          (atPC .loadS2 i [] [] p pt (x :: s) m k n 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (x :: s))

lemma unhalf (i a p s : Word) (m k n x : ℕ) :
    Runs (atPC .unhalf i [] a p [] s m k n x 0 0 0 0)
      (atPC .binary i [] a p [] s m k (n + x) 0 0 0 0 0) (x + 1) := by
  induction x generalizing n with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ x ih =>
      have h : Runs (atPC .unhalf i [] a p [] s m k n (x + 1) 0 0 0 0)
          (atPC .unhalf i [] a p [] s m k (n + 1) x 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (n + 1))

lemma pairs (i a p s : Word) (m k n x : ℕ) (b : Bool) :
    Runs (atPC .pairs i [] a p [] s m k (n + n + b.toNat) x 0 0 0 0)
      (atPC .unhalf i [] (.bit b :: a) p [] s m k 0 (x + n) 0 0 0 0) (n + 1) := by
  induction n generalizing x with
  | zero => cases b <;> (apply oneStep <;> first | rfl | (intro t; cases t <;> rfl))
  | succ n ih =>
      rw [show n + 1 + (n + 1) + b.toNat = n + n + b.toNat + 2 by omega]
      have h : Runs (atPC .pairs i [] a p [] s m k (n + n + b.toNat + 2) x 0 0 0 0)
          (atPC .pairs i [] a p [] s m k (n + n + b.toNat) (x + 1) 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (x + 1))

lemma binary_aux {n : ℕ} {bs : List Bool} (hb : ReprBits n bs) (i a p s : Word) (m k : ℕ) :
    Runs (atPC .binary i [] a p [] s m k n 0 0 0 0 0)
      (atPC (.startBlock 0) i [] (.comma :: ((bs.map Γ'.bit).reverse ++ a)) p [] s m k 0 0 0 0 0 0)
      (6 * n + 1) := by
  induction hb generalizing a with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | @digit n bs b _ hp ih =>
      have h0 : Runs (atPC .binary i [] a p [] s m k (n + n + b.toNat) 0 0 0 0 0)
          (atPC .pairs i [] a p [] s m k (n + n + b.toNat) 0 0 0 0 0) 1 := by
        cases hn : n + n + b.toNat with
        | zero => omega
        | succ _ => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      have h1 := (h0.trans (pairs i a p s m k n 0 b))
      rw [Nat.zero_add] at h1
      have h2 := h1.trans (unhalf i (.bit b :: a) p s m k 0 n)
      rw [Nat.zero_add] at h2
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact (h2.trans (ih (.bit b :: a))).mono (by omega)

/-! #### Cell primitive lemmas -/

lemma constRest_M (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.constRest true blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none (storeOf i [] a p pt s (m + x) k 0 0 iB iA cB cA))
      (x + 1) := by
  induction x generalizing m with
  | zero =>
      rw [Nat.add_zero]
      refine ⟨1, le_rfl, congrArg some ?_⟩
      change TM2.stepAux (afterCell blk col pol) none
        (Function.update (storeOf i [] a p pt s m k 0 0 iB iA cB cA) .x []) = _
      congr 1; funext t; cases t <;> rfl
  | succ x ih =>
      have h : Runs (atPC (.constRest true blk col pol) i [] a p pt s m k 0 (x + 1) iB iA cB cA)
          (atPC (.constRest true blk col pol) i [] a p pt s (m + 1) k 0 x iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (m + 1))

lemma constRest_K (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.constRest false blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none (storeOf i [] a p pt s m (k + x) 0 0 iB iA cB cA))
      (x + 1) := by
  induction x generalizing k with
  | zero =>
      rw [Nat.add_zero]
      refine ⟨1, le_rfl, congrArg some ?_⟩
      change TM2.stepAux (afterCell blk col pol) none
        (Function.update (storeOf i [] a p pt s m k 0 0 iB iA cB cA) .x []) = _
      congr 1; funext t; cases t <;> rfl
  | succ x ih =>
      have h : Runs (atPC (.constRest false blk col pol) i [] a p pt s m k 0 (x + 1) iB iA cB cA)
          (atPC (.constRest false blk col pol) i [] a p pt s m (k + 1) 0 x iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (k + 1))

lemma constLoop_M (b : Bool) (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.constLoop true b blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.constRest true blk col pol) i [] (fillW m b ++ a) p pt s 0 k 0 (x + m) iB iA cB cA)
      (m + 1) := by
  induction m generalizing a x with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ m ih =>
      have h : Runs (atPC (.constLoop true b blk col pol) i [] a p pt s (m + 1) k 0 x iB iA cB cA)
          (atPC (.constLoop true b blk col pol) i [] (.bit b :: a) p pt s m k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, fillW, List.replicate_succ',
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit b :: a) (x + 1))

lemma constLoop_K (b : Bool) (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.constLoop false b blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.constRest false blk col pol) i [] (fillW k b ++ a) p pt s m 0 0 (x + k) iB iA cB cA)
      (k + 1) := by
  induction k generalizing a x with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ k ih =>
      have h : Runs (atPC (.constLoop false b blk col pol) i [] a p pt s m (k + 1) 0 x iB iA cB cA)
          (atPC (.constLoop false b blk col pol) i [] (.bit b :: a) p pt s m k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, fillW, List.replicate_succ',
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit b :: a) (x + 1))

lemma runConstM (b : Bool) (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k iB iA cB cA : ℕ) :
    Runs (atPC (.constLoop true b blk col pol) i [] a p pt s m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] ((fillW m b).reverse ++ a) p pt s m k 0 0 iB iA cB cA))
      (2 * m + 2) := by
  have h1 := constLoop_M b blk col pol i a p pt s m k 0 iB iA cB cA
  rw [Nat.zero_add] at h1
  have h2 := constRest_M blk col pol i (fillW m b ++ a) p pt s 0 k m iB iA cB cA
  rw [Nat.zero_add] at h2
  have hrev : (fillW m b).reverse = fillW m b := List.reverse_replicate
  rw [hrev]
  exact (h1.trans h2).mono (by omega)

lemma runConstK (b : Bool) (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k iB iA cB cA : ℕ) :
    Runs (atPC (.constLoop false b blk col pol) i [] a p pt s m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] ((fillW k b).reverse ++ a) p pt s m k 0 0 iB iA cB cA))
      (2 * k + 2) := by
  have h1 := constLoop_K b blk col pol i a p pt s m k 0 iB iA cB cA
  rw [Nat.zero_add] at h1
  have h2 := constRest_K blk col pol i (fillW k b ++ a) p pt s m 0 k iB iA cB cA
  rw [Nat.zero_add] at h2
  have hrev : (fillW k b).reverse = fillW k b := List.reverse_replicate
  rw [hrev]
  exact (h1.trans h2).mono (by omega)

lemma idPre_M (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idPre true blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.idRestPre true blk col pol) i [] (.bit true :: (fillW iB false ++ a))
        p pt s m k 0 (x + iB) 0 iA cB cA) (iB + 1) := by
  induction iB generalizing a x with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ iB ih =>
      have h : Runs (atPC (.idPre true blk col pol) i [] a p pt s m k 0 x (iB + 1) iA cB cA)
          (atPC (.idPre true blk col pol) i [] (.bit false :: a) p pt s m k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, fillW, List.replicate_succ',
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit false :: a) (x + 1))

lemma idRestPre_M (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idRestPre true blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.idPost true blk col pol) i [] a p pt s m k 0 0 (iB + x) iA cB cA) (x + 1) := by
  induction x generalizing iB with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.idRestPre true blk col pol) i [] a p pt s m k 0 (x + 1) iB iA cB cA)
          (atPC (.idRestPre true blk col pol) i [] a p pt s m k 0 x (iB + 1) iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (iB + 1))

lemma idPost_M (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idPost true blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.idRestPost true blk col pol) i [] (fillW iA false ++ a)
        p pt s m k 0 (x + iA) iB 0 cB cA) (iA + 1) := by
  induction iA generalizing a x with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ iA ih =>
      have h : Runs (atPC (.idPost true blk col pol) i [] a p pt s m k 0 x iB (iA + 1) cB cA)
          (atPC (.idPost true blk col pol) i [] (.bit false :: a) p pt s m k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, fillW, List.replicate_succ',
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit false :: a) (x + 1))

lemma idRestPost_M (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idRestPost true blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none (storeOf i [] a p pt s m k 0 0 iB (iA + x) cB cA))
      (x + 1) := by
  induction x generalizing iA with
  | zero =>
      rw [Nat.add_zero]
      refine ⟨1, le_rfl, congrArg some ?_⟩
      change TM2.stepAux (afterCell blk col pol) none
        (Function.update (storeOf i [] a p pt s m k 0 0 iB iA cB cA) .x []) = _
      congr 1; funext t; cases t <;> rfl
  | succ x ih =>
      have h : Runs (atPC (.idRestPost true blk col pol) i [] a p pt s m k 0 (x + 1) iB iA cB cA)
          (atPC (.idRestPost true blk col pol) i [] a p pt s m k 0 x iB (iA + 1) cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (iA + 1))

lemma runIdM (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k iB iA cB cA : ℕ)
    (hsum : iB + 1 + iA = m) :
    Runs (atPC (.idPre true blk col pol) i [] a p pt s m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] ((idRowW iB m).reverse ++ a) p pt s m k 0 0 iB iA cB cA))
      (2 * m + 4) := by
  have h1 := idPre_M blk col pol i a p pt s m k 0 iB iA cB cA
  rw [Nat.zero_add] at h1
  have h2 := idRestPre_M blk col pol i (.bit true :: (fillW iB false ++ a)) p pt s m k iB 0 iA cB cA
  rw [Nat.zero_add] at h2
  have h3 := idPost_M blk col pol i (.bit true :: (fillW iB false ++ a)) p pt s m k 0 iB iA cB cA
  rw [Nat.zero_add] at h3
  have h4 := idRestPost_M blk col pol i (fillW iA false ++ .bit true :: (fillW iB false ++ a))
    p pt s m k iA iB 0 cB cA
  rw [Nat.zero_add] at h4
  have hrev : fillW iA false ++ .bit true :: (fillW iB false ++ a) = (idRowW iB m).reverse ++ a := by
    unfold idRowW
    rw [show m - 1 - iB = iA by omega]
    simp [fillW, List.reverse_append, List.append_assoc]
  have hall := ((h1.trans h2).trans h3).trans h4
  rw [hrev] at hall
  exact hall.mono (by omega)

lemma idPre_K (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idPre false blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.idRestPre false blk col pol) i [] (.bit true :: (fillW cB false ++ a))
        p pt s m k 0 (x + cB) iB iA 0 cA) (cB + 1) := by
  induction cB generalizing a x with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ cB ih =>
      have h : Runs (atPC (.idPre false blk col pol) i [] a p pt s m k 0 x iB iA (cB + 1) cA)
          (atPC (.idPre false blk col pol) i [] (.bit false :: a) p pt s m k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, fillW, List.replicate_succ',
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit false :: a) (x + 1))

lemma idRestPre_K (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idRestPre false blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.idPost false blk col pol) i [] a p pt s m k 0 0 iB iA (cB + x) cA) (x + 1) := by
  induction x generalizing cB with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.idRestPre false blk col pol) i [] a p pt s m k 0 (x + 1) iB iA cB cA)
          (atPC (.idRestPre false blk col pol) i [] a p pt s m k 0 x iB iA (cB + 1) cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (cB + 1))

lemma idPost_K (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idPost false blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (atPC (.idRestPost false blk col pol) i [] (fillW cA false ++ a)
        p pt s m k 0 (x + cA) iB iA cB 0) (cA + 1) := by
  induction cA generalizing a x with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ cA ih =>
      have h : Runs (atPC (.idPost false blk col pol) i [] a p pt s m k 0 x iB iA cB (cA + 1))
          (atPC (.idPost false blk col pol) i [] (.bit false :: a) p pt s m k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, fillW, List.replicate_succ',
        List.append_assoc, List.singleton_append] using h.trans (ih (.bit false :: a) (x + 1))

lemma idRestPost_K (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.idRestPost false blk col pol) i [] a p pt s m k 0 x iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none (storeOf i [] a p pt s m k 0 0 iB iA cB (cA + x)))
      (x + 1) := by
  induction x generalizing cA with
  | zero =>
      rw [Nat.add_zero]
      refine ⟨1, le_rfl, congrArg some ?_⟩
      change TM2.stepAux (afterCell blk col pol) none
        (Function.update (storeOf i [] a p pt s m k 0 0 iB iA cB cA) .x []) = _
      congr 1; funext t; cases t <;> rfl
  | succ x ih =>
      have h : Runs (atPC (.idRestPost false blk col pol) i [] a p pt s m k 0 (x + 1) iB iA cB cA)
          (atPC (.idRestPost false blk col pol) i [] a p pt s m k 0 x iB iA cB (cA + 1)) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (cA + 1))

lemma runIdK (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k iB iA cB cA : ℕ)
    (hsum : cB + 1 + cA = k) :
    Runs (atPC (.idPre false blk col pol) i [] a p pt s m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] ((idRowW cB k).reverse ++ a) p pt s m k 0 0 iB iA cB cA))
      (2 * k + 4) := by
  have h1 := idPre_K blk col pol i a p pt s m k 0 iB iA cB cA
  rw [Nat.zero_add] at h1
  have h2 := idRestPre_K blk col pol i (.bit true :: (fillW cB false ++ a)) p pt s m k cB iB iA 0 cA
  rw [Nat.zero_add] at h2
  have h3 := idPost_K blk col pol i (.bit true :: (fillW cB false ++ a)) p pt s m k 0 iB iA cB cA
  rw [Nat.zero_add] at h3
  have h4 := idRestPost_K blk col pol i (fillW cA false ++ .bit true :: (fillW cB false ++ a))
    p pt s m k cA iB iA cB 0
  rw [Nat.zero_add] at h4
  have hrev : fillW cA false ++ .bit true :: (fillW cB false ++ a) = (idRowW cB k).reverse ++ a := by
    unfold idRowW
    rw [show k - 1 - cB = cA by omega]
    simp [fillW, List.reverse_append, List.append_assoc]
  have hall := ((h1.trans h2).trans h3).trans h4
  rw [hrev] at hall
  exact hall.mono (by omega)

lemma copyLoop_ST (blk col : Fin 9) (pol : Bool) (row i a p pt s : Word) (k x iB iA cB cA : ℕ) :
    Runs (atPC (.copyLoop false blk col pol) (row ++ i) [] a p pt s row.length k 0 x iB iA cB cA)
      (atPC (.constRest true blk col pol) i [] (row.reverse ++ a) p pt s 0 k 0 (x + row.length) iB iA cB cA)
      (row.length + 1) := by
  induction row generalizing a x with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons ch row ih =>
      have h : Runs (atPC (.copyLoop false blk col pol) ((ch :: row) ++ i) [] a p pt s (row.length + 1) k 0 x iB iA cB cA)
          (atPC (.copyLoop false blk col pol) (row ++ i) [] (ch :: a) p pt s row.length k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using h.trans (ih (ch :: a) (x + 1))

lemma runCopyST (blk col : Fin 9) (pol : Bool) (row i a p pt s : Word) (m k iB iA cB cA : ℕ)
    (hlen : row.length = m) :
    Runs (atPC (.copyLoop false blk col pol) (row ++ i) [] a p pt s m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] (row.reverse ++ a) p pt s m k 0 0 iB iA cB cA))
      (2 * m + 2) := by
  rw [← hlen]
  have h1 := copyLoop_ST blk col pol row i a p pt s k 0 iB iA cB cA
  rw [Nat.zero_add] at h1
  have h2 := constRest_M blk col pol i (row.reverse ++ a) p pt s 0 k row.length iB iA cB cA
  rw [Nat.zero_add] at h2
  exact (h1.trans h2).mono (by omega)

lemma copyLoop_S (blk col : Fin 9) (pol : Bool) (row i a p pt s : Word) (k x iB iA cB cA : ℕ) :
    Runs (atPC (.copyLoop true blk col pol) i [] a p pt (row ++ s) row.length k 0 x iB iA cB cA)
      (atPC (.constRest true blk col pol) i [] (row.reverse ++ a) p pt s 0 k 0 (x + row.length) iB iA cB cA)
      (row.length + 1) := by
  induction row generalizing a x with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons ch row ih =>
      have h : Runs (atPC (.copyLoop true blk col pol) i [] a p pt ((ch :: row) ++ s) (row.length + 1) k 0 x iB iA cB cA)
          (atPC (.copyLoop true blk col pol) i [] (ch :: a) p pt (row ++ s) row.length k 0 (x + 1) iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using h.trans (ih (ch :: a) (x + 1))

lemma runCopyS (blk col : Fin 9) (pol : Bool) (row i a p pt s : Word) (m k iB iA cB cA : ℕ)
    (hlen : row.length = m) :
    Runs (atPC (.copyLoop true blk col pol) i [] a p pt (row ++ s) m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] (row.reverse ++ a) p pt s m k 0 0 iB iA cB cA))
      (2 * m + 2) := by
  rw [← hlen]
  have h1 := copyLoop_S blk col pol row i a p pt s k 0 iB iA cB cA
  rw [Nat.zero_add] at h1
  have h2 := constRest_M blk col pol i (row.reverse ++ a) p pt s 0 k row.length iB iA cB cA
  rw [Nat.zero_add] at h2
  exact (h1.trans h2).mono (by omega)

lemma cpPre_clause (b : Bool) (blk col : Fin 9) (pol : Bool) (cl : List Bool) (i a p pt s : Word)
    (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.cpPre b blk col pol) i [] a (cl.map Γ'.bit ++ .comma :: p) pt s m k 0 x iB iA (cB + 1) cA)
      (atPC (.cpPre b blk col pol) i [] (fillW cl.length false ++ a) p
        (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) s m k 0 (x + 1) iB iA cB cA) (cl.length + 1) := by
  induction cl generalizing a pt with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons bit cl ih =>
      have h : Runs (atPC (.cpPre b blk col pol) i [] a ((bit :: cl).map Γ'.bit ++ .comma :: p) pt s m k 0 x iB iA (cB + 1) cA)
          (atPC (.cpPre b blk col pol) i [] (.bit false :: a) (cl.map Γ'.bit ++ .comma :: p)
            (.bit bit :: pt) s m k 0 x iB iA (cB + 1) cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        fillW, List.replicate_succ', List.append_assoc, List.singleton_append] using
        h.trans (ih (.bit false :: a) (.bit bit :: pt))

lemma cpPre_all (b : Bool) (blk col : Fin 9) (pol : Bool) (pre : List (List Bool)) (i a p pt s : Word)
    (m k x iB iA cA : ℕ) :
    Runs (atPC (.cpPre b blk col pol) i [] a (encodePols pre ++ p) pt s m k 0 x iB iA pre.length cA)
      (atPC (.cpCur b blk col pol) i [] (fillW pre.flatten.length false ++ a) p
        ((encodePols pre).reverse ++ pt) s m k 0 (x + pre.length) iB iA 0 cA)
      ((encodePols pre).length + 1) := by
  induction pre generalizing a pt x with
  | nil =>
      simp only [encodePols, List.flatMap_nil, List.nil_append, List.reverse_nil,
        List.flatten_nil, List.length_nil, fillW, List.replicate_zero, Nat.add_zero]
      apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons cl pre ih =>
      have hne : encodePols (cl :: pre) ++ p = cl.map Γ'.bit ++ .comma :: (encodePols pre ++ p) := by
        simp [encodePols, List.append_assoc]
      have h1 := cpPre_clause b blk col pol cl i a (encodePols pre ++ p) pt s m k x iB iA pre.length cA
      have h2 := ih (fillW cl.length false ++ a) (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) (x + 1)
      have g := h1.trans h2
      have hfill : fillW pre.flatten.length false ++ (fillW cl.length false ++ a) =
          fillW (cl :: pre).flatten.length false ++ a := by
        unfold fillW
        rw [← List.append_assoc, ← List.replicate_add, List.flatten_cons, List.length_append,
          Nat.add_comm]
      have hpt : (encodePols pre).reverse ++ (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) =
          (encodePols (cl :: pre)).reverse ++ pt := by
        simp [encodePols, List.reverse_append, List.append_assoc]
      have hlen : (encodePols (cl :: pre)).length = cl.length + 1 + (encodePols pre).length := by
        simp [encodePols]; omega
      rw [hfill, hpt, show x + 1 + pre.length = x + (cl :: pre).length by simp; omega] at g
      rw [← hne] at g
      exact g.mono (by rw [hlen]; omega)

lemma cpCur_clause (b : Bool) (blk col : Fin 9) (pol : Bool) (cl : List Bool) (i a p pt s : Word)
    (m k x iB iA cA : ℕ) :
    Runs (atPC (.cpCur b blk col pol) i [] a (cl.map Γ'.bit ++ .comma :: p) pt s m k 0 x iB iA 0 cA)
      (atPC (.cpPost blk col pol) i [] ((cl.map fun q => Γ'.bit (q == b)).reverse ++ a) p
        (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) s m k 0 x iB iA 0 cA) (cl.length + 1) := by
  induction cl generalizing a pt with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons bit cl ih =>
      have h : Runs (atPC (.cpCur b blk col pol) i [] a ((bit :: cl).map Γ'.bit ++ .comma :: p) pt s m k 0 x iB iA 0 cA)
          (atPC (.cpCur b blk col pol) i [] (.bit (bit == b) :: a) (cl.map Γ'.bit ++ .comma :: p)
            (.bit bit :: pt) s m k 0 x iB iA 0 cA) 1 := by
        cases bit <;> cases b <;> (apply oneStep <;> first | rfl | (intro t; cases t <;> rfl))
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using
        h.trans (ih (.bit (bit == b) :: a) (.bit bit :: pt))

lemma cpPost_clause (blk col : Fin 9) (pol : Bool) (cl : List Bool) (i a p pt s : Word)
    (m k x iB iA cA : ℕ) :
    Runs (atPC (.cpPost blk col pol) i [] a (cl.map Γ'.bit ++ .comma :: p) pt s m k 0 x iB iA 0 cA)
      (atPC (.cpPost blk col pol) i [] (fillW cl.length false ++ a) p
        (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) s m k 0 x iB iA 0 cA) (cl.length + 1) := by
  induction cl generalizing a pt with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons bit cl ih =>
      have h : Runs (atPC (.cpPost blk col pol) i [] a ((bit :: cl).map Γ'.bit ++ .comma :: p) pt s m k 0 x iB iA 0 cA)
          (atPC (.cpPost blk col pol) i [] (.bit false :: a) (cl.map Γ'.bit ++ .comma :: p)
            (.bit bit :: pt) s m k 0 x iB iA 0 cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.map_cons, List.reverse_cons,
        fillW, List.replicate_succ', List.append_assoc, List.singleton_append] using
        h.trans (ih (.bit false :: a) (.bit bit :: pt))

lemma cpPost_all (blk col : Fin 9) (pol : Bool) (post : List (List Bool)) (i a pt s : Word)
    (m k x iB iA cA : ℕ) :
    Runs (atPC (.cpPost blk col pol) i [] a (encodePols post) pt s m k 0 x iB iA 0 cA)
      (atPC (.cpRestCB blk col pol) i [] (fillW post.flatten.length false ++ a) []
        ((encodePols post).reverse ++ pt) s m k 0 x iB iA 0 cA) ((encodePols post).length + 1) := by
  induction post generalizing a pt with
  | nil =>
      simp only [encodePols, List.flatMap_nil, List.reverse_nil, List.nil_append,
        List.flatten_nil, List.length_nil, fillW, List.replicate_zero]
      apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons cl post ih =>
      have hne : encodePols (cl :: post) = cl.map Γ'.bit ++ .comma :: encodePols post := by
        simp [encodePols, List.append_assoc]
      have h1 := cpPost_clause blk col pol cl i a (encodePols post) pt s m k x iB iA cA
      have h2 := ih (fillW cl.length false ++ a) (.comma :: ((cl.map Γ'.bit).reverse ++ pt))
      have g := h1.trans h2
      have hfill : fillW post.flatten.length false ++ (fillW cl.length false ++ a) =
          fillW (cl :: post).flatten.length false ++ a := by
        unfold fillW
        rw [← List.append_assoc, ← List.replicate_add, List.flatten_cons, List.length_append,
          Nat.add_comm]
      have hpt : (encodePols post).reverse ++ (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) =
          (encodePols (cl :: post)).reverse ++ pt := by
        simp [encodePols, List.reverse_append, List.append_assoc]
      have hlen : (encodePols (cl :: post)).length = cl.length + 1 + (encodePols post).length := by
        simp [encodePols]; omega
      rw [hfill, hpt, ← hne] at g
      exact g.mono (by rw [hlen]; omega)

lemma cpRestCB (blk col : Fin 9) (pol : Bool) (i a pt s : Word) (m k x iB iA cB cA : ℕ) :
    Runs (atPC (.cpRestCB blk col pol) i [] a [] pt s m k 0 x iB iA cB cA)
      (atPC (.cpRestPols blk col pol) i [] a [] pt s m k 0 0 iB iA (cB + x) cA) (x + 1) := by
  induction x generalizing cB with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.cpRestCB blk col pol) i [] a [] pt s m k 0 (x + 1) iB iA cB cA)
          (atPC (.cpRestCB blk col pol) i [] a [] pt s m k 0 x iB iA (cB + 1) cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (cB + 1))

lemma cpRestPols (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k iB iA cB cA : ℕ) :
    Runs (atPC (.cpRestPols blk col pol) i [] a p pt s m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] a (pt.reverse ++ p) [] s m k 0 0 iB iA cB cA)) (pt.length + 1) := by
  induction pt generalizing p with
  | nil =>
      rw [List.reverse_nil, List.nil_append]
      refine ⟨1, le_rfl, congrArg some ?_⟩
      change TM2.stepAux (afterCell blk col pol) none
        (Function.update (storeOf i [] a p [] s m k 0 0 iB iA cB cA) .polsTmp []) = _
      congr 1; funext t; cases t <;> rfl
  | cons ch pt ih =>
      have h : Runs (atPC (.cpRestPols blk col pol) i [] a p (ch :: pt) s m k 0 0 iB iA cB cA)
          (atPC (.cpRestPols blk col pol) i [] a (ch :: p) pt s m k 0 0 iB iA cB cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (ch :: p))

lemma runClausePol (b : Bool) (blk col : Fin 9) (pol : Bool) (pols : List (List Bool))
    (i a s : Word) (m k iB iA cB cA : ℕ) (hc : cB < pols.length) :
    Runs (atPC (.cpPre b blk col pol) i [] a (encodePols pols) [] s m k 0 0 iB iA cB cA)
      (TM2.stepAux (afterCell blk col pol) none
        (storeOf i [] ((clausePolW pols cB b).reverse ++ a) (encodePols pols) [] s m k 0 0 iB iA cB cA))
      (3 * (encodePols pols).length + 6) := by
  let pre := pols.take cB
  let cl := pols[cB]
  let post := pols.drop (cB + 1)
  have hsplit : pols = pre ++ cl :: post := by
    simp only [pre, cl, post]
    rw [← List.drop_eq_getElem_cons hc, List.take_append_drop]
  have hpreLen : pre.length = cB := List.length_take_of_le (Nat.le_of_lt hc)
  have hencSplit : encodePols pols =
      encodePols pre ++ (cl.map Γ'.bit ++ .comma :: encodePols post) := by
    conv_lhs => rw [hsplit]
    simp [encodePols, List.flatMap_append, List.append_assoc]
  have h1 := cpPre_all b blk col pol pre i a (cl.map Γ'.bit ++ .comma :: encodePols post) [] s m k 0 iB iA cA
  rw [hpreLen, List.append_nil, Nat.zero_add] at h1
  have h2 := cpCur_clause b blk col pol cl i (fillW pre.flatten.length false ++ a)
    (encodePols post) (encodePols pre).reverse s m k cB iB iA cA
  have h3 := cpPost_all blk col pol post i
    ((cl.map fun q => Γ'.bit (q == b)).reverse ++ (fillW pre.flatten.length false ++ a))
    (.comma :: ((cl.map Γ'.bit).reverse ++ (encodePols pre).reverse)) s m k cB iB iA cA
  have hpt : (encodePols post).reverse ++ (.comma :: ((cl.map Γ'.bit).reverse ++ (encodePols pre).reverse)) =
      (encodePols pols).reverse := by
    rw [hencSplit]; simp [List.reverse_append, List.append_assoc]
  have hacc : fillW post.flatten.length false ++
        ((cl.map fun q => Γ'.bit (q == b)).reverse ++ (fillW pre.flatten.length false ++ a)) =
      (clausePolW pols cB b).reverse ++ a := by
    unfold clausePolW
    rw [List.getElem?_eq_getElem hc]
    have hmf : ∀ (L : List Bool), L.map (fun _ => Γ'.bit false) = fillW L.length false := by
      intro L; induction L with | nil => rfl | cons _ _ ihL => simp [fillW, ihL, List.replicate_succ]
    simp only [hmf, List.reverse_append, fillW, List.reverse_replicate, List.append_assoc]
    rfl
  rw [hpt, hacc] at h3
  have h4 := cpRestCB blk col pol i ((clausePolW pols cB b).reverse ++ a) (encodePols pols).reverse s m k cB iB iA 0 cA
  rw [Nat.zero_add] at h4
  have h5 := cpRestPols blk col pol i ((clausePolW pols cB b).reverse ++ a) [] (encodePols pols).reverse s m k iB iA cB cA
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
  have hcomb := (((h1.trans h2).trans h3).trans h4).trans h5
  rw [← hencSplit] at hcomb
  have hlenEq : (encodePols pols).length = (encodePols pre).length + (cl.length + 1) + (encodePols post).length := by
    rw [hencSplit]; simp; omega
  have hcB_le : cB ≤ (encodePols pre).length := by
    rw [← hpreLen]
    clear h1 h2 h3 h4 h5 hcomb hlenEq hencSplit hsplit hpt hacc
    induction pre with
    | nil => simp [encodePols]
    | cons _ _ ihp => simp [encodePols] at ihp ⊢; omega
  exact hcomb.mono (by omega)

/-! #### Block setup & cleanup helpers -/

lemma prepM (blk : Fin 9) (i a p s : Word) (m k x iA : ℕ) :
    Runs (atPC (.prepM blk) i [] a p [] s m k 0 x 0 iA 0 0)
      (atPC (.restM blk) i [] a p [] s 0 k 0 (x + m) 0 (iA + m) 0 0) (m + 1) := by
  induction m generalizing x iA with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ m ih =>
      have h : Runs (atPC (.prepM blk) i [] a p [] s (m + 1) k 0 x 0 iA 0 0)
          (atPC (.prepM blk) i [] a p [] s m k 0 (x + 1) 0 (iA + 1) 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (x + 1) (iA + 1))

lemma restM (blk : Fin 9) (i a p s : Word) (m k x iA : ℕ) :
    Runs (atPC (.restM blk) i [] a p [] s m k 0 x 0 iA 0 0)
      (atPC (if isPBlock blk then .prepK blk else .mRow blk) i [] a p [] s (m + x) k 0 0 0 iA 0 0)
      (x + 1) := by
  induction x generalizing m with
  | zero =>
      cases h : isPBlock blk <;> (
        refine ⟨1, le_rfl, congrArg some ?_⟩
        change TM2.stepAux (takeOne .x _ (if isPBlock blk then go (.prepK blk) else go (.mRow blk))) _ _ = _
        rw [h]
        apply congrArg (TM2.Cfg.mk (some _) none)
        funext t; cases t <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.restM blk) i [] a p [] s m k 0 (x + 1) 0 iA 0 0)
          (atPC (.restM blk) i [] a p [] s (m + 1) k 0 x 0 iA 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (m + 1))

lemma prepK (blk : Fin 9) (i a p s : Word) (m k x iA cA : ℕ) :
    Runs (atPC (.prepK blk) i [] a p [] s m k 0 x 0 iA 0 cA)
      (atPC (.restK blk) i [] a p [] s m 0 0 (x + k) 0 iA 0 (cA + k)) (k + 1) := by
  induction k generalizing x cA with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ k ih =>
      have h : Runs (atPC (.prepK blk) i [] a p [] s m (k + 1) 0 x 0 iA 0 cA)
          (atPC (.prepK blk) i [] a p [] s m k 0 (x + 1) 0 iA 0 (cA + 1)) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (x + 1) (cA + 1))

lemma restK (blk : Fin 9) (i a p s : Word) (m k x iA cA : ℕ) :
    Runs (atPC (.restK blk) i [] a p [] s m k 0 x 0 iA 0 cA)
      (atPC (if isPBlock blk then .pRow blk else .kRow blk) i [] a p [] s m (k + x) 0 0 0 iA 0 cA)
      (x + 1) := by
  induction x generalizing k with
  | zero =>
      cases h : isPBlock blk <;> (
        refine ⟨1, le_rfl, congrArg some ?_⟩
        change TM2.stepAux (takeOne .x _ (if isPBlock blk then go (.pRow blk) else go (.kRow blk))) _ _ = _
        rw [h]
        apply congrArg (TM2.Cfg.mk (some _) none)
        funext t; cases t <;> rfl)
  | succ x ih =>
      have h : Runs (atPC (.restK blk) i [] a p [] s m k 0 (x + 1) 0 iA 0 cA)
          (atPC (.restK blk) i [] a p [] s m (k + 1) 0 x 0 iA 0 cA) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (k + 1))

lemma finPols (blk : Fin 9) (i a p pt s : Word) (m k iB cB : ℕ) :
    Runs (atPC (.finPols blk) i [] a p pt s m k 0 0 iB 0 cB 0)
      (atPC (.finIB blk) i [] a (pt.reverse ++ p) [] s m k 0 0 iB 0 cB 0) (pt.length + 1) := by
  induction pt generalizing p with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons ch pt ih =>
      have h : Runs (atPC (.finPols blk) i [] a p (ch :: pt) s m k 0 0 iB 0 cB 0)
          (atPC (.finPols blk) i [] a (ch :: p) pt s m k 0 0 iB 0 cB 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (ch :: p))

lemma finIB (blk : Fin 9) (i a p s : Word) (m k iB cB : ℕ) :
    Runs (atPC (.finIB blk) i [] a p [] s m k 0 0 iB 0 cB 0)
      (atPC (.finCB blk) i [] a p [] s m k 0 0 0 0 cB 0) (iB + 1) := by
  induction iB with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ iB ih =>
      have h : Runs (atPC (.finIB blk) i [] a p [] s m k 0 0 (iB + 1) 0 cB 0)
          (atPC (.finIB blk) i [] a p [] s m k 0 0 iB 0 cB 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1] using h.trans ih

lemma finCB (blk : Fin 9) (i a p s : Word) (m k cB : ℕ) :
    Runs (atPC (.finCB blk) i [] a p [] s m k 0 0 0 0 cB 0)
      (TM2.stepAux (nextBlockInstr blk) none (storeOf i [] a p [] s m k 0 0 0 0 0 0)) (cB + 1) := by
  induction cB with
  | zero =>
      refine ⟨1, le_rfl, congrArg some ?_⟩
      change TM2.stepAux (nextBlockInstr blk) none
        (Function.update (storeOf i [] a p [] s m k 0 0 0 0 0 0) .cB []) = _
      congr 1; funext t; cases t <;> rfl
  | succ cB ih =>
      have h : Runs (atPC (.finCB blk) i [] a p [] s m k 0 0 0 0 (cB + 1) 0)
          (atPC (.finCB blk) i [] a p [] s m k 0 0 0 0 cB 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1] using h.trans ih

lemma cleanPols (a p : Word) (m k : ℕ) :
    Runs (atPC .cleanPols [] [] a p [] [] m k 0 0 0 0 0 0)
      (atPC .cleanM [] [] a [] [] [] m k 0 0 0 0 0 0) (p.length + 1) := by
  induction p with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons ch p ih =>
      have h : Runs (atPC .cleanPols [] [] a (ch :: p) [] [] m k 0 0 0 0 0 0)
          (atPC .cleanPols [] [] a p [] [] m k 0 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons] using h.trans ih

lemma cleanM (a : Word) (m k : ℕ) :
    Runs (atPC .cleanM [] [] a [] [] [] m k 0 0 0 0 0 0)
      (atPC .cleanK [] [] a [] [] [] 0 k 0 0 0 0 0 0) (m + 1) := by
  induction m with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ m ih =>
      have h : Runs (atPC .cleanM [] [] a [] [] [] (m + 1) k 0 0 0 0 0 0)
          (atPC .cleanM [] [] a [] [] [] m k 0 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1] using h.trans ih

lemma cleanK (a : Word) (k : ℕ) :
    Runs (atPC .cleanK [] [] a [] [] [] 0 k 0 0 0 0 0 0)
      (atPC .turn [] [] a [] [] [] 0 0 0 0 0 0 0 0) (k + 1) := by
  induction k with
  | zero => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | succ k ih =>
      have h : Runs (atPC .cleanK [] [] a [] [] [] 0 (k + 1) 0 0 0 0 0 0)
          (atPC .cleanK [] [] a [] [] [] 0 k 0 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1] using h.trans ih

lemma turn (o a : Word) :
    Runs (atPC .turn [] o a [] [] [] 0 0 0 0 0 0 0 0)
      (atPC .done [] (a.reverse ++ o) [] [] [] [] 0 0 0 0 0 0 0 0) (a.length + 1) := by
  induction a generalizing o with
  | nil => apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  | cons ch a ih =>
      have h : Runs (atPC .turn [] o (ch :: a) [] [] [] 0 0 0 0 0 0 0 0)
          (atPC .turn [] (ch :: o) a [] [] [] 0 0 0 0 0 0 0 0) 1 := by
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
      simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h.trans (ih (ch :: o))

lemma halt (o : Word) :
    Runs (atPC .done [] o [] [] [] [] 0 0 0 0 0 0 0 0) (haltList machine o) 1 := by
  apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)

lemma initEq (i : Word) :
    initList machine i = atPC .scanPols i [] [] [] [] [] 0 0 0 0 0 0 0 0 := by
  unfold initList atPC
  congr 1; funext t; cases t <;> rfl

/-! #### 9-Block row definitions and per-block execution lemmas -/

def row0W (M K i : ℕ) : Word :=
  fillW M false ++ fillW K false ++ fillW M false ++
  fillW M true ++ fillW K false ++ fillW M false ++
  idRowW i M ++ idRowW i M ++ fillW K false

def row1W (M K : ℕ) (pols : List (List Bool)) (c : ℕ) : Word :=
  fillW M false ++ fillW K false ++ fillW M false ++
  fillW M false ++ idRowW c K ++ fillW M false ++
  clausePolW pols c false ++ clausePolW pols c true ++ fillW K false

def row2W (M K i : ℕ) : Word :=
  fillW M false ++ fillW K false ++ fillW M false ++
  fillW M false ++ fillW K false ++ idRowW i M ++
  fillW M true ++ fillW M true ++ fillW K true

def row3W (M K i : ℕ) (rowST : Word) : Word :=
  fillW M true ++ fillW K false ++ fillW M false ++
  fillW M false ++ fillW K false ++ fillW M false ++
  rowST ++ idRowW i M ++ fillW K false

def row4W (M K c : ℕ) : Word :=
  fillW M false ++ idRowW c K ++ fillW M false ++
  fillW M false ++ fillW K false ++ fillW M false ++
  fillW M true ++ fillW M true ++ fillW K true

def row5W (M K i : ℕ) : Word :=
  fillW M false ++ fillW K false ++ idRowW i M ++
  fillW M false ++ fillW K false ++ fillW M false ++
  fillW M true ++ fillW M true ++ fillW K true

def row6W (M K i c : ℕ) (pol : Bool) (rowS : Word) : Word :=
  idRowW i M ++ occClauseW K c pol false ++ fillW M true ++
  rowS ++ fillW K true ++ fillW M true ++
  fillW M false ++ fillW M false ++ fillW K false

def row7W (M K i c : ℕ) (pol : Bool) : Word :=
  idRowW i M ++ occClauseW K c pol true ++ fillW M true ++
  idRowW i M ++ fillW K true ++ fillW M true ++
  fillW M false ++ fillW M false ++ fillW K false

def row8W (M K : ℕ) : Word :=
  fillW M false ++ fillW K false ++ fillW M true ++
  fillW M false ++ fillW K true ++ fillW M true ++
  fillW M false ++ fillW M false ++ fillW K false

lemma emitCellStep (blk col : Fin 9) (pol : Bool) (i a p pt s : Word) (m k iB iA cB cA : ℕ)
    (target : PC) (hmatch : dispatch (.emitCell blk col pol) = go target) :
    Runs (atPC (.emitCell blk col pol) i [] a p pt s m k 0 0 iB iA cB cA)
      (atPC target i [] a p pt s m k 0 0 iB iA cB cA) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux (dispatch (.emitCell blk col pol)) none _) = _
  rw [hmatch]
  rfl

lemma runRow0 (i a p s : Word) (M K iB iA : ℕ) (hsum : iB + 1 + iA = M) :
    Runs (atPC (.emitCell 0 0 false) i [] a p [] s M K 0 0 iB iA 0 0)
      (atPC (.mRow 0) i [] ((row0W M K iB).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0)
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 0 0 false i a p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 0 0 false i a p [] s M K iB iA 0 0)
  have h := h.trans ((emitCellStep 0 1 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 0 1 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 0 2 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 0 2 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 0 3 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM true 0 3 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 0 4 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 0 4 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 0 5 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 0 5 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 0 6 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runIdM 0 6 false i _ p [] s M K iB iA 0 0 hsum))
  have h := h.trans ((emitCellStep 0 7 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runIdM 0 7 false i _ p [] s M K iB iA 0 0 hsum))
  have hall := h.trans ((emitCellStep 0 8 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 0 8 false i _ p [] s M K iB iA 0 0))
  have hfin : TM2.stepAux (afterCell 0 8 false) none
      (storeOf i [] ((fillW K false).reverse ++ ((idRowW iB M).reverse ++
        ((idRowW iB M).reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M true).reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ a))))))))) p [] s M K 0 0 iB iA 0 0) =
      atPC (.mRow 0) i [] ((row0W M K iB).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0 := by
    change TM2.Cfg.mk (some (PC.mRow 0)) none _ = TM2.Cfg.mk (some (PC.mRow 0)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row0W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow1 (pols : List (List Bool)) (i a s : Word) (M K cB cA : ℕ)
    (hsum : cB + 1 + cA = K) (hK : pols.length = K) :
    Runs (atPC (.emitCell 1 0 false) i [] a (encodePols pols) [] s M K 0 0 0 0 cB cA)
      (atPC (.kRow 1) i [] ((row1W M K pols cB).reverse ++ a) (encodePols pols) [] s M K 0 0 0 0 (cB + 1) cA)
      (8 * M + 6 * K + 6 * (encodePols pols).length + 46) := by
  have hc : cB < pols.length := by omega
  have h := (emitCellStep 1 0 false i a (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 1 0 false i a (encodePols pols) [] s M K 0 0 cB cA)
  have h := h.trans ((emitCellStep 1 1 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runConstK false 1 1 false i _ (encodePols pols) [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 1 2 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 1 2 false i _ (encodePols pols) [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 1 3 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 1 3 false i _ (encodePols pols) [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 1 4 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runIdK 1 4 false i _ (encodePols pols) [] s M K 0 0 cB cA hsum))
  have h := h.trans ((emitCellStep 1 5 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 1 5 false i _ (encodePols pols) [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 1 6 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runClausePol false 1 6 false pols i _ s M K 0 0 cB cA hc))
  have h := h.trans ((emitCellStep 1 7 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runClausePol true 1 7 false pols i _ s M K 0 0 cB cA hc))
  have hall := h.trans ((emitCellStep 1 8 false i _ (encodePols pols) [] s M K 0 0 cB cA _ rfl).trans
    (runConstK false 1 8 false i _ (encodePols pols) [] s M K 0 0 cB cA))
  have hfin : TM2.stepAux (afterCell 1 8 false) none
      (storeOf i [] ((fillW K false).reverse ++ ((clausePolW pols cB true).reverse ++
        ((clausePolW pols cB false).reverse ++ ((fillW M false).reverse ++ ((idRowW cB K).reverse ++
        ((fillW M false).reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ a))))))))) (encodePols pols) [] s M K 0 0 0 0 cB cA) =
      atPC (.kRow 1) i [] ((row1W M K pols cB).reverse ++ a) (encodePols pols) [] s M K 0 0 0 0 (cB + 1) cA := by
    change TM2.Cfg.mk (some (PC.kRow 1)) none _ = TM2.Cfg.mk (some (PC.kRow 1)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row1W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow2 (i a p s : Word) (M K iB iA : ℕ) (hsum : iB + 1 + iA = M) :
    Runs (atPC (.emitCell 2 0 false) i [] a p [] s M K 0 0 iB iA 0 0)
      (atPC (.mRow 2) i [] ((row2W M K iB).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0)
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 2 0 false i a p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 2 0 false i a p [] s M K iB iA 0 0)
  have h := h.trans ((emitCellStep 2 1 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 2 1 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 2 2 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 2 2 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 2 3 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 2 3 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 2 4 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 2 4 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 2 5 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runIdM 2 5 false i _ p [] s M K iB iA 0 0 hsum))
  have h := h.trans ((emitCellStep 2 6 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM true 2 6 false i _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 2 7 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM true 2 7 false i _ p [] s M K iB iA 0 0))
  have hall := h.trans ((emitCellStep 2 8 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK true 2 8 false i _ p [] s M K iB iA 0 0))
  have hfin : TM2.stepAux (afterCell 2 8 false) none
      (storeOf i [] ((fillW K true).reverse ++ ((fillW M true).reverse ++
        ((fillW M true).reverse ++ ((idRowW iB M).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ a))))))))) p [] s M K 0 0 iB iA 0 0) =
      atPC (.mRow 2) i [] ((row2W M K iB).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0 := by
    change TM2.Cfg.mk (some (PC.mRow 2)) none _ = TM2.Cfg.mk (some (PC.mRow 2)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row2W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow3 (rowST i a p s : Word) (M K iB iA : ℕ) (hsum : iB + 1 + iA = M) (hlen : rowST.length = M) :
    Runs (atPC (.emitCell 3 0 false) (rowST ++ i) [] a p [] s M K 0 0 iB iA 0 0)
      (atPC (.mRow 3) i [] ((row3W M K iB rowST).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0)
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 3 0 false (rowST ++ i) a p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM true 3 0 false (rowST ++ i) a p [] s M K iB iA 0 0)
  have h := h.trans ((emitCellStep 3 1 false (rowST ++ i) _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 3 1 false (rowST ++ i) _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 3 2 false (rowST ++ i) _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 3 2 false (rowST ++ i) _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 3 3 false (rowST ++ i) _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 3 3 false (rowST ++ i) _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 3 4 false (rowST ++ i) _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 3 4 false (rowST ++ i) _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 3 5 false (rowST ++ i) _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 3 5 false (rowST ++ i) _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 3 6 false (rowST ++ i) _ p [] s M K iB iA 0 0 _ rfl).trans
    (runCopyST 3 6 false rowST i _ p [] s M K iB iA 0 0 hlen))
  have h := h.trans ((emitCellStep 3 7 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runIdM 3 7 false i _ p [] s M K iB iA 0 0 hsum))
  have hall := h.trans ((emitCellStep 3 8 false i _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 3 8 false i _ p [] s M K iB iA 0 0))
  have hfin : TM2.stepAux (afterCell 3 8 false) none
      (storeOf i [] ((fillW K false).reverse ++ ((idRowW iB M).reverse ++
        (rowST.reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M true).reverse ++ a))))))))) p [] s M K 0 0 iB iA 0 0) =
      atPC (.mRow 3) i [] ((row3W M K iB rowST).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0 := by
    change TM2.Cfg.mk (some (PC.mRow 3)) none _ = TM2.Cfg.mk (some (PC.mRow 3)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row3W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow4 (a p s : Word) (M K cB cA : ℕ) (hsum : cB + 1 + cA = K) :
    Runs (atPC (.emitCell 4 0 false) [] [] a p [] s M K 0 0 0 0 cB cA)
      (atPC (.kRow 4) [] [] ((row4W M K cB).reverse ++ a) p [] s M K 0 0 0 0 (cB + 1) cA)
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 4 0 false [] a p [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 4 0 false [] a p [] s M K 0 0 cB cA)
  have h := h.trans ((emitCellStep 4 1 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runIdK 4 1 false [] _ p [] s M K 0 0 cB cA hsum))
  have h := h.trans ((emitCellStep 4 2 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 4 2 false [] _ p [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 4 3 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 4 3 false [] _ p [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 4 4 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runConstK false 4 4 false [] _ p [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 4 5 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runConstM false 4 5 false [] _ p [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 4 6 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runConstM true 4 6 false [] _ p [] s M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 4 7 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runConstM true 4 7 false [] _ p [] s M K 0 0 cB cA))
  have hall := h.trans ((emitCellStep 4 8 false [] _ p [] s M K 0 0 cB cA _ rfl).trans
    (runConstK true 4 8 false [] _ p [] s M K 0 0 cB cA))
  have hfin : TM2.stepAux (afterCell 4 8 false) none
      (storeOf [] [] ((fillW K true).reverse ++ ((fillW M true).reverse ++
        ((fillW M true).reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ ((fillW M false).reverse ++ ((idRowW cB K).reverse ++
        ((fillW M false).reverse ++ a))))))))) p [] s M K 0 0 0 0 cB cA) =
      atPC (.kRow 4) [] [] ((row4W M K cB).reverse ++ a) p [] s M K 0 0 0 0 (cB + 1) cA := by
    change TM2.Cfg.mk (some (PC.kRow 4)) none _ = TM2.Cfg.mk (some (PC.kRow 4)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row4W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow5 (a p s : Word) (M K iB iA : ℕ) (hsum : iB + 1 + iA = M) :
    Runs (atPC (.emitCell 5 0 false) [] [] a p [] s M K 0 0 iB iA 0 0)
      (atPC (.mRow 5) [] [] ((row5W M K iB).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0)
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 5 0 false [] a p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 5 0 false [] a p [] s M K iB iA 0 0)
  have h := h.trans ((emitCellStep 5 1 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 5 1 false [] _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 5 2 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runIdM 5 2 false [] _ p [] s M K iB iA 0 0 hsum))
  have h := h.trans ((emitCellStep 5 3 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 5 3 false [] _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 5 4 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK false 5 4 false [] _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 5 5 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM false 5 5 false [] _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 5 6 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM true 5 6 false [] _ p [] s M K iB iA 0 0))
  have h := h.trans ((emitCellStep 5 7 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstM true 5 7 false [] _ p [] s M K iB iA 0 0))
  have hall := h.trans ((emitCellStep 5 8 false [] _ p [] s M K iB iA 0 0 _ rfl).trans
    (runConstK true 5 8 false [] _ p [] s M K iB iA 0 0))
  have hfin : TM2.stepAux (afterCell 5 8 false) none
      (storeOf [] [] ((fillW K true).reverse ++ ((fillW M true).reverse ++
        ((fillW M true).reverse ++ ((fillW M false).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ ((idRowW iB M).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ a))))))))) p [] s M K 0 0 iB iA 0 0) =
      atPC (.mRow 5) [] [] ((row5W M K iB).reverse ++ a) p [] s M K 0 0 (iB + 1) iA 0 0 := by
    change TM2.Cfg.mk (some (PC.mRow 5)) none _ = TM2.Cfg.mk (some (PC.mRow 5)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row5W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow6 (pol : Bool) (rowS a p pt s : Word) (M K iB iA cB cA : ℕ)
    (hsumM : iB + 1 + iA = M) (hsumK : cB + 1 + cA = K) (hlen : rowS.length = M) :
    Runs (atPC (.emitCell 6 0 pol) [] [] a p pt (rowS ++ s) M K 0 0 iB iA cB cA)
      (atPC (.pRow 6) [] [] ((row6W M K iB cB pol rowS).reverse ++ a) p pt s M K 0 0 (iB + 1) iA cB (cA + 1))
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 6 0 pol [] a p pt (rowS ++ s) M K iB iA cB cA _ rfl).trans
    (runIdM 6 0 pol [] a p pt (rowS ++ s) M K iB iA cB cA hsumM)
  have c1 : Runs (atPC (.emitCell 6 1 pol) [] [] ((idRowW iB M).reverse ++ a) p pt (rowS ++ s) M K 0 0 iB iA cB cA)
      (atPC (.emitCell 6 2 pol) [] [] ((occClauseW K cB pol false).reverse ++ ((idRowW iB M).reverse ++ a))
        p pt (rowS ++ s) M K 0 0 iB iA cB cA) (2 * K + 5) := by
    cases pol with
    | false =>
        have h' := (emitCellStep 6 1 false [] ((idRowW iB M).reverse ++ a) p pt (rowS ++ s) M K iB iA cB cA _ rfl).trans
          (runIdK 6 1 false [] ((idRowW iB M).reverse ++ a) p pt (rowS ++ s) M K iB iA cB cA hsumK)
        exact h'.mono (by omega)
    | true =>
        have h' := (emitCellStep 6 1 true [] ((idRowW iB M).reverse ++ a) p pt (rowS ++ s) M K iB iA cB cA _ rfl).trans
          (runConstK false 6 1 true [] ((idRowW iB M).reverse ++ a) p pt (rowS ++ s) M K iB iA cB cA)
        exact h'.mono (by omega)
  have h := h.trans c1
  have h := h.trans ((emitCellStep 6 2 pol [] _ p pt (rowS ++ s) M K iB iA cB cA _ rfl).trans
    (runConstM true 6 2 pol [] _ p pt (rowS ++ s) M K iB iA cB cA))
  have h := h.trans ((emitCellStep 6 3 pol [] _ p pt (rowS ++ s) M K iB iA cB cA _ rfl).trans
    (runCopyS 6 3 pol rowS [] _ p pt s M K iB iA cB cA hlen))
  have h := h.trans ((emitCellStep 6 4 pol [] _ p pt s M K iB iA cB cA _ rfl).trans
    (runConstK true 6 4 pol [] _ p pt s M K iB iA cB cA))
  have h := h.trans ((emitCellStep 6 5 pol [] _ p pt s M K iB iA cB cA _ rfl).trans
    (runConstM true 6 5 pol [] _ p pt s M K iB iA cB cA))
  have h := h.trans ((emitCellStep 6 6 pol [] _ p pt s M K iB iA cB cA _ rfl).trans
    (runConstM false 6 6 pol [] _ p pt s M K iB iA cB cA))
  have h := h.trans ((emitCellStep 6 7 pol [] _ p pt s M K iB iA cB cA _ rfl).trans
    (runConstM false 6 7 pol [] _ p pt s M K iB iA cB cA))
  have hall := h.trans ((emitCellStep 6 8 pol [] _ p pt s M K iB iA cB cA _ rfl).trans
    (runConstK false 6 8 pol [] _ p pt s M K iB iA cB cA))
  have hfin : TM2.stepAux (afterCell 6 8 pol) none
      (storeOf [] [] ((fillW K false).reverse ++ ((fillW M false).reverse ++
        ((fillW M false).reverse ++ ((fillW M true).reverse ++ ((fillW K true).reverse ++
        (rowS.reverse ++ ((fillW M true).reverse ++ ((occClauseW K cB pol false).reverse ++
        ((idRowW iB M).reverse ++ a))))))))) p pt s M K 0 0 iB iA cB cA) =
      atPC (.pRow 6) [] [] ((row6W M K iB cB pol rowS).reverse ++ a) p pt s M K 0 0 (iB + 1) iA cB (cA + 1) := by
    change TM2.Cfg.mk (some (PC.pRow 6)) none _ = TM2.Cfg.mk (some (PC.pRow 6)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row6W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow7 (pol : Bool) (a p pt : Word) (M K iB iA cB cA : ℕ)
    (hsumM : iB + 1 + iA = M) (hsumK : cB + 1 + cA = K) :
    Runs (atPC (.emitCell 7 0 pol) [] [] a p pt [] M K 0 0 iB iA cB cA)
      (atPC (.pRow 7) [] [] ((row7W M K iB cB pol).reverse ++ a) p pt [] M K 0 0 (iB + 1) iA cB (cA + 1))
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 7 0 pol [] a p pt [] M K iB iA cB cA _ rfl).trans
    (runIdM 7 0 pol [] a p pt [] M K iB iA cB cA hsumM)
  have c1 : Runs (atPC (.emitCell 7 1 pol) [] [] ((idRowW iB M).reverse ++ a) p pt [] M K 0 0 iB iA cB cA)
      (atPC (.emitCell 7 2 pol) [] [] ((occClauseW K cB pol true).reverse ++ ((idRowW iB M).reverse ++ a))
        p pt [] M K 0 0 iB iA cB cA) (2 * K + 5) := by
    cases pol with
    | true =>
        have h' := (emitCellStep 7 1 true [] ((idRowW iB M).reverse ++ a) p pt [] M K iB iA cB cA _ rfl).trans
          (runIdK 7 1 true [] ((idRowW iB M).reverse ++ a) p pt [] M K iB iA cB cA hsumK)
        exact h'.mono (by omega)
    | false =>
        have h' := (emitCellStep 7 1 false [] ((idRowW iB M).reverse ++ a) p pt [] M K iB iA cB cA _ rfl).trans
          (runConstK false 7 1 false [] ((idRowW iB M).reverse ++ a) p pt [] M K iB iA cB cA)
        exact h'.mono (by omega)
  have h := h.trans c1
  have h := h.trans ((emitCellStep 7 2 pol [] _ p pt [] M K iB iA cB cA _ rfl).trans
    (runConstM true 7 2 pol [] _ p pt [] M K iB iA cB cA))
  have h := h.trans ((emitCellStep 7 3 pol [] _ p pt [] M K iB iA cB cA _ rfl).trans
    (runIdM 7 3 pol [] _ p pt [] M K iB iA cB cA hsumM))
  have h := h.trans ((emitCellStep 7 4 pol [] _ p pt [] M K iB iA cB cA _ rfl).trans
    (runConstK true 7 4 pol [] _ p pt [] M K iB iA cB cA))
  have h := h.trans ((emitCellStep 7 5 pol [] _ p pt [] M K iB iA cB cA _ rfl).trans
    (runConstM true 7 5 pol [] _ p pt [] M K iB iA cB cA))
  have h := h.trans ((emitCellStep 7 6 pol [] _ p pt [] M K iB iA cB cA _ rfl).trans
    (runConstM false 7 6 pol [] _ p pt [] M K iB iA cB cA))
  have h := h.trans ((emitCellStep 7 7 pol [] _ p pt [] M K iB iA cB cA _ rfl).trans
    (runConstM false 7 7 pol [] _ p pt [] M K iB iA cB cA))
  have hall := h.trans ((emitCellStep 7 8 pol [] _ p pt [] M K iB iA cB cA _ rfl).trans
    (runConstK false 7 8 pol [] _ p pt [] M K iB iA cB cA))
  have hfin : TM2.stepAux (afterCell 7 8 pol) none
      (storeOf [] [] ((fillW K false).reverse ++ ((fillW M false).reverse ++
        ((fillW M false).reverse ++ ((fillW M true).reverse ++ ((fillW K true).reverse ++
        ((idRowW iB M).reverse ++ ((fillW M true).reverse ++ ((occClauseW K cB pol true).reverse ++
        ((idRowW iB M).reverse ++ a))))))))) p pt [] M K 0 0 iB iA cB cA) =
      atPC (.pRow 7) [] [] ((row7W M K iB cB pol).reverse ++ a) p pt [] M K 0 0 (iB + 1) iA cB (cA + 1) := by
    change TM2.Cfg.mk (some (PC.pRow 7)) none _ = TM2.Cfg.mk (some (PC.pRow 7)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row7W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

lemma runRow8 (a p : Word) (M K cB cA : ℕ) :
    Runs (atPC (.emitCell 8 0 false) [] [] a p [] [] M K 0 0 0 0 cB cA)
      (atPC (.kRow 8) [] [] ((row8W M K).reverse ++ a) p [] [] M K 0 0 0 0 (cB + 1) cA)
      (12 * M + 6 * K + 36) := by
  have h := (emitCellStep 8 0 false [] a p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstM false 8 0 false [] a p [] [] M K 0 0 cB cA)
  have h := h.trans ((emitCellStep 8 1 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstK false 8 1 false [] _ p [] [] M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 8 2 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstM true 8 2 false [] _ p [] [] M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 8 3 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstM false 8 3 false [] _ p [] [] M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 8 4 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstK true 8 4 false [] _ p [] [] M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 8 5 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstM true 8 5 false [] _ p [] [] M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 8 6 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstM false 8 6 false [] _ p [] [] M K 0 0 cB cA))
  have h := h.trans ((emitCellStep 8 7 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstM false 8 7 false [] _ p [] [] M K 0 0 cB cA))
  have hall := h.trans ((emitCellStep 8 8 false [] _ p [] [] M K 0 0 cB cA _ rfl).trans
    (runConstK false 8 8 false [] _ p [] [] M K 0 0 cB cA))
  have hfin : TM2.stepAux (afterCell 8 8 false) none
      (storeOf [] [] ((fillW K false).reverse ++ ((fillW M false).reverse ++
        ((fillW M false).reverse ++ ((fillW M true).reverse ++ ((fillW K true).reverse ++
        ((fillW M false).reverse ++ ((fillW M true).reverse ++ ((fillW K false).reverse ++
        ((fillW M false).reverse ++ a))))))))) p [] [] M K 0 0 0 0 cB cA) =
      atPC (.kRow 8) [] [] ((row8W M K).reverse ++ a) p [] [] M K 0 0 0 0 (cB + 1) cA := by
    change TM2.Cfg.mk (some (PC.kRow 8)) none _ = TM2.Cfg.mk (some (PC.kRow 8)) none _
    congr 1
    funext t; cases t <;> simp [storeOf, Function.update, unary, row8W, List.reverse_append, List.append_assoc]
  rw [hfin] at hall
  exact hall.mono (by omega)

/-! #### Block-level loop lemmas for all 9 blocks -/

lemma runBlockM (blk : Fin 9) (hM : isMBlock blk = true) (hP : isPBlock blk = false)
    (rowFn : ℕ → Word) (i a p s : Word) (M K : ℕ)
    (hstep : ∀ iB iA a', iB + 1 + iA = M →
      Runs (atPC (.emitCell blk 0 false) i [] a' p [] s M K 0 0 iB iA 0 0)
        (atPC (.mRow blk) i [] ((rowFn iB).reverse ++ a') p [] s M K 0 0 (iB + 1) iA 0 0)
        (12 * M + 6 * K + 36)) :
    Runs (atPC (.startBlock blk) i [] a p [] s M K 0 0 0 0 0 0)
      (TM2.stepAux (nextBlockInstr blk) none
        (storeOf i [] (((List.ofFn fun u : Fin M => rowFn u.1).flatten).reverse ++ a)
          p [] s M K 0 0 0 0 0 0))
      (M * (12 * M + 6 * K + 37) + 3 * M + 7) := by
  have hs0 : Runs (atPC (.startBlock blk) i [] a p [] s M K 0 0 0 0 0 0)
      (atPC (.prepM blk) i [] a p [] s M K 0 0 0 0 0 0) 1 := by
    refine ⟨1, le_rfl, ?_⟩
    change some (TM2.stepAux (if isMBlock blk || isPBlock blk then go (.prepM blk) else go (.prepK blk)) _ _) = _
    rw [hM]; rfl
  have hs1 := prepM blk i a p s M K 0 0
  rw [Nat.zero_add] at hs1
  have hs2 := restM blk i a p s 0 K M M
  rw [Nat.zero_add, hP] at hs2
  simp only [Bool.false_eq_true, ↓reduceIte] at hs2
  have hloop : ∀ (rem iB : ℕ) (a' : Word), iB + rem = M →
      Runs (atPC (.mRow blk) i [] a' p [] s M K 0 0 iB rem 0 0)
        (atPC (.finPols blk) i [] (((List.range rem).map (fun r => rowFn (iB + r))).flatten.reverse ++ a')
          p [] s M K 0 0 M 0 0 0)
        (rem * (12 * M + 6 * K + 37) + 1) := by
    intro rem
    induction rem with
    | zero =>
        intro iB a' hsum
        rw [show iB = M by omega]
        simp only [List.range_zero, List.map_nil, List.flatten_nil, List.reverse_nil,
          List.nil_append, Nat.zero_mul, Nat.zero_add]
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
    | succ rem ih =>
        intro iB a' hsum
        have ht1 : Runs (atPC (.mRow blk) i [] a' p [] s M K 0 0 iB (rem + 1) 0 0)
            (atPC (.emitCell blk 0 false) i [] a' p [] s M K 0 0 iB rem 0 0) 1 := by
          apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
        have ht2 := hstep iB rem a' (by omega)
        have ht3 := ih (iB + 1) ((rowFn iB).reverse ++ a') (by omega)
        have g := (ht1.trans ht2).trans ht3
        have hrg : ((List.range rem).map (fun r => rowFn (iB + 1 + r))).flatten.reverse ++
              ((rowFn iB).reverse ++ a') =
            ((List.range (rem + 1)).map (fun r => rowFn (iB + r))).flatten.reverse ++ a' := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons,
            List.reverse_append, List.append_assoc]
          congr 2; congr 1; congr 1
          funext r; dsimp; congr 1; omega
        rw [hrg] at g
        exact g.mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hL := hloop M 0 a (Nat.zero_add M)
  have hofFn : (List.range M).map (fun r => rowFn (0 + r)) = List.ofFn (fun u : Fin M => rowFn u.1) := by
    apply List.ext_getElem <;> simp
  rw [hofFn] at hL
  have hf1 := finPols blk i (((List.ofFn fun u : Fin M => rowFn u.1).flatten).reverse ++ a) p [] s M K M 0
  rw [List.reverse_nil, List.nil_append, List.length_nil] at hf1
  have hf2 := finIB blk i (((List.ofFn fun u : Fin M => rowFn u.1).flatten).reverse ++ a) p s M K M 0
  have hf3 := finCB blk i (((List.ofFn fun u : Fin M => rowFn u.1).flatten).reverse ++ a) p s M K 0
  exact (((((hs0.trans hs1).trans hs2).trans hL).trans hf1).trans hf2).trans hf3 |>.mono (by omega)

lemma runBlock3 (rowsST : List Word) (a p s : Word) (M K : ℕ)
    (hlen : rowsST.length = M) (hrow : ∀ r ∈ rowsST, r.length = M) :
    Runs (atPC (.startBlock 3) rowsST.flatten [] a p [] s M K 0 0 0 0 0 0)
      (atPC (.startBlock 4) [] []
        (((List.ofFn fun u : Fin M => row3W M K u.1 (rowsST[u.1]'(by omega))).flatten).reverse ++ a)
        p [] s M K 0 0 0 0 0 0)
      (M * (12 * M + 6 * K + 37) + 3 * M + 7) := by
  have hs0 : Runs (atPC (.startBlock 3) rowsST.flatten [] a p [] s M K 0 0 0 0 0 0)
      (atPC (.prepM 3) rowsST.flatten [] a p [] s M K 0 0 0 0 0 0) 1 := by
    apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  have hs1 := prepM 3 rowsST.flatten a p s M K 0 0
  rw [Nat.zero_add] at hs1
  have hs2 := restM 3 rowsST.flatten a p s 0 K M M
  rw [Nat.zero_add] at hs2
  have hloop : ∀ (rs : List Word) (iB : ℕ) (a' : Word), iB + rs.length = M →
      (∀ r ∈ rs, r.length = M) →
      Runs (atPC (.mRow 3) rs.flatten [] a' p [] s M K 0 0 iB rs.length 0 0)
        (atPC (.finPols 3) [] []
          ((((rs.zipIdx iB).map fun u => row3W M K u.2 u.1).flatten).reverse ++ a')
          p [] s M K 0 0 M 0 0 0)
        (rs.length * (12 * M + 6 * K + 37) + 1) := by
    intro rs
    induction rs with
    | nil =>
        intro iB a' hsum _
        rw [List.length_nil] at hsum ⊢
        rw [show iB = M by omega]
        simp only [List.flatten_nil, List.zipIdx_nil, List.map_nil, List.reverse_nil,
          List.nil_append, Nat.zero_mul, Nat.zero_add]
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
    | cons r rs ih =>
        intro iB a' hsum hr
        rw [List.flatten_cons, List.length_cons]
        have ht1 : Runs (atPC (.mRow 3) (r ++ rs.flatten) [] a' p [] s M K 0 0 iB (rs.length + 1) 0 0)
            (atPC (.emitCell 3 0 false) (r ++ rs.flatten) [] a' p [] s M K 0 0 iB rs.length 0 0) 1 := by
          apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
        have ht2 := runRow3 r rs.flatten a' p s M K iB rs.length (by simp at hsum; omega) (hr r (by simp))
        have ht3 := ih (iB + 1) ((row3W M K iB r).reverse ++ a') (by simp at hsum; omega)
          (fun x hx => hr x (List.mem_cons_of_mem _ hx))
        have g := (ht1.trans ht2).trans ht3
        have hcat : (((rs.zipIdx (iB + 1)).map fun u => row3W M K u.2 u.1).flatten).reverse ++
              ((row3W M K iB r).reverse ++ a') =
            ((((r :: rs).zipIdx iB).map fun u => row3W M K u.2 u.1).flatten).reverse ++ a' := by
          simp [List.zipIdx_cons, List.reverse_append, List.append_assoc]
        rw [hcat] at g
        exact g.mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hL := hloop rowsST 0 a (by omega) hrow
  rw [hlen] at hL
  have hrew : ((rowsST.zipIdx 0).map fun u => row3W M K u.2 u.1) =
      List.ofFn fun u : Fin M => row3W M K u.1 (rowsST[u.1]'(by omega)) := by
    apply List.ext_getElem <;> simp [hlen]
  rw [hrew] at hL
  have h := (((hs0.trans hs1).trans hs2).trans hL)
  have h := h.trans (finPols 3 [] _ p [] s M K M 0)
  rw [List.reverse_nil, List.nil_append, List.length_nil] at h
  have h := h.trans (finIB 3 [] _ p s M K M 0)
  have h := h.trans (finCB 3 [] _ p s M K 0)
  exact h.mono (by omega)

lemma runBlockK (blk : Fin 9) (hM : isMBlock blk = false) (hP : isPBlock blk = false)
    (rowFn : ℕ → Word) (i a p s : Word) (M K C : ℕ)
    (hstep : ∀ cB cA a', cB + 1 + cA = K →
      Runs (atPC (.emitCell blk 0 false) i [] a' p [] s M K 0 0 0 0 cB cA)
        (atPC (.kRow blk) i [] ((rowFn cB).reverse ++ a') p [] s M K 0 0 0 0 (cB + 1) cA) C) :
    Runs (atPC (.startBlock blk) i [] a p [] s M K 0 0 0 0 0 0)
      (TM2.stepAux (nextBlockInstr blk) none
        (storeOf i [] (((List.ofFn fun u : Fin K => rowFn u.1).flatten).reverse ++ a)
          p [] s M K 0 0 0 0 0 0))
      (K * (C + 1) + 3 * K + 7) := by
  have hs0 : Runs (atPC (.startBlock blk) i [] a p [] s M K 0 0 0 0 0 0)
      (atPC (.prepK blk) i [] a p [] s M K 0 0 0 0 0 0) 1 := by
    refine ⟨1, le_rfl, ?_⟩
    change some (TM2.stepAux (if isMBlock blk || isPBlock blk then go (.prepM blk) else go (.prepK blk)) _ _) = _
    rw [hM, hP]; rfl
  have hs1 := prepK blk i a p s M K 0 0 0
  rw [Nat.zero_add] at hs1
  have hs2 := restK blk i a p s M 0 K 0 K
  rw [Nat.zero_add, hP] at hs2
  simp only [Bool.false_eq_true, ↓reduceIte] at hs2
  have hloop : ∀ (rem cB : ℕ) (a' : Word), cB + rem = K →
      Runs (atPC (.kRow blk) i [] a' p [] s M K 0 0 0 0 cB rem)
        (atPC (.finPols blk) i [] (((List.range rem).map (fun r => rowFn (cB + r))).flatten.reverse ++ a')
          p [] s M K 0 0 0 0 K 0)
        (rem * (C + 1) + 1) := by
    intro rem
    induction rem with
    | zero =>
        intro cB a' hsum
        rw [show cB = K by omega]
        simp only [List.range_zero, List.map_nil, List.flatten_nil, List.reverse_nil,
          List.nil_append, Nat.zero_mul, Nat.zero_add]
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
    | succ rem ih =>
        intro cB a' hsum
        have ht1 : Runs (atPC (.kRow blk) i [] a' p [] s M K 0 0 0 0 cB (rem + 1))
            (atPC (.emitCell blk 0 false) i [] a' p [] s M K 0 0 0 0 cB rem) 1 := by
          apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
        have ht2 := hstep cB rem a' (by omega)
        have ht3 := ih (cB + 1) ((rowFn cB).reverse ++ a') (by omega)
        have g := (ht1.trans ht2).trans ht3
        have hrg : ((List.range rem).map (fun r => rowFn (cB + 1 + r))).flatten.reverse ++
              ((rowFn cB).reverse ++ a') =
            ((List.range (rem + 1)).map (fun r => rowFn (cB + r))).flatten.reverse ++ a' := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons,
            List.reverse_append, List.append_assoc]
          congr 2; congr 1; congr 1
          funext r; dsimp; congr 1; omega
        rw [hrg] at g
        exact g.mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hL := hloop K 0 a (Nat.zero_add K)
  have hofFn : (List.range K).map (fun r => rowFn (0 + r)) = List.ofFn (fun u : Fin K => rowFn u.1) := by
    apply List.ext_getElem <;> simp
  rw [hofFn] at hL
  have h := (((hs0.trans hs1).trans hs2).trans hL)
  have h := h.trans (finPols blk i _ p [] s M K 0 K)
  rw [List.reverse_nil, List.nil_append, List.length_nil] at h
  have h := h.trans (finIB blk i _ p s M K 0 K)
  have h := h.trans (finCB blk i _ p s M K K)
  exact h.mono (by omega)

def clauseIndexed (c : ℕ) : ℕ → List Bool → List (ℕ × ℕ × Bool)
  | _, [] => []
  | i, p :: ps => (i, c, p) :: clauseIndexed c (i + 1) ps

def polsIndexed : ℕ → ℕ → List (List Bool) → List (ℕ × ℕ × Bool)
  | _, _, [] => []
  | c, i, cl :: cls => clauseIndexed c i cl ++ polsIndexed (c + 1) (i + cl.length) cls

lemma clauseIndexed_length (c i : ℕ) (cl : List Bool) :
    (clauseIndexed c i cl).length = cl.length := by
  induction cl generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [clauseIndexed, ih]

lemma polsIndexed_length (c i : ℕ) (pols : List (List Bool)) :
    (polsIndexed c i pols).length = pols.flatten.length := by
  induction pols generalizing c i with
  | nil => rfl
  | cons cl pols ih => simp [polsIndexed, clauseIndexed_length, ih]

lemma runBlock6 (pols : List (List Bool)) (rowsS : List Word) (a : Word) (M K : ℕ)
    (hM : pols.flatten.length = M) (hK : pols.length = K)
    (hSlen : rowsS.length = M) (hSrow : ∀ r ∈ rowsS, r.length = M) :
    Runs (atPC (.startBlock 6) [] [] a (encodePols pols) [] rowsS.flatten M K 0 0 0 0 0 0)
      (atPC (.startBlock 7) [] []
        ((((polsIndexed 0 0 pols).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rowsS).flatten).reverse ++ a)
        (encodePols pols) [] [] M K 0 0 0 0 0 0)
      (M * (12 * M + 6 * K + 37) + 4 * M + 5 * K + 10) := by
  have hs0 : Runs (atPC (.startBlock 6) [] [] a (encodePols pols) [] rowsS.flatten M K 0 0 0 0 0 0)
      (atPC (.prepM 6) [] [] a (encodePols pols) [] rowsS.flatten M K 0 0 0 0 0 0) 1 := by
    apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  have hs1 := prepM 6 [] a (encodePols pols) rowsS.flatten M K 0 0
  rw [Nat.zero_add] at hs1
  have hs2 := restM 6 [] a (encodePols pols) rowsS.flatten 0 K M M
  rw [Nat.zero_add] at hs2
  have hs3 := prepK 6 [] a (encodePols pols) rowsS.flatten M K 0 M 0
  rw [Nat.zero_add] at hs3
  have hs4 := restK 6 [] a (encodePols pols) rowsS.flatten M 0 K M K
  rw [Nat.zero_add] at hs4
  have hcl : ∀ (cl : List Bool) (rs : List Word) (pRest pt sRest a' : Word) (iB iA cB cA : ℕ),
      rs.length = cl.length → (∀ r ∈ rs, r.length = M) →
      iB + cl.length + iA = M → cB + 1 + cA = K →
      Runs (atPC (.pRow 6) [] [] a' (cl.map Γ'.bit ++ .comma :: pRest) pt (rs.flatten ++ sRest)
            M K 0 0 iB (cl.length + iA) cB (cA + 1))
        (atPC (.pRow 6) [] []
          ((((clauseIndexed cB iB cl).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rs).flatten).reverse ++ a')
          pRest (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) sRest
          M K 0 0 (iB + cl.length) iA (cB + 1) cA)
        (cl.length * (12 * M + 6 * K + 37) + 1) := by
    intro cl
    induction cl with
    | nil =>
        intro rs pRest pt sRest a' iB iA cB cA hrs _ _ _
        cases rs with
        | cons _ _ => simp at hrs
        | nil =>
            simp only [List.map_nil, List.nil_append, List.flatten_nil, List.length_nil,
              Nat.zero_add, Nat.add_zero, clauseIndexed, List.zipWith_nil_left,
              List.reverse_nil, Nat.zero_mul]
            apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
    | cons bit cl ih =>
        intro rs pRest pt sRest a' iB iA cB cA hrs hrow hsumM hsumK
        cases rs with
        | nil => simp at hrs
        | cons r rs =>
            simp only [List.length_cons, Nat.succ.injEq] at hrs
            rw [List.flatten_cons, List.append_assoc, List.length_cons,
              show cl.length + 1 + iA = cl.length + iA + 1 by omega]
            have ht1 : Runs (atPC (.pRow 6) [] [] a' ((bit :: cl).map Γ'.bit ++ .comma :: pRest) pt
                  (r ++ (rs.flatten ++ sRest)) M K 0 0 iB (cl.length + iA + 1) cB (cA + 1))
                (atPC (.emitCell 6 0 bit) [] [] a' (cl.map Γ'.bit ++ .comma :: pRest) (.bit bit :: pt)
                  (r ++ (rs.flatten ++ sRest)) M K 0 0 iB (cl.length + iA) cB cA) 1 := by
              cases bit <;> (apply oneStep <;> first | rfl | (intro t; cases t <;> rfl))
            have ht2 := runRow6 bit r a' (cl.map Γ'.bit ++ .comma :: pRest) (.bit bit :: pt)
              (rs.flatten ++ sRest) M K iB (cl.length + iA) cB cA
              (by simp at hsumM; omega) hsumK (hrow r (by simp))
            have ht3 := ih rs pRest (.bit bit :: pt) sRest
              ((row6W M K iB cB bit r).reverse ++ a') (iB + 1) iA cB cA
              hrs (fun x hx => hrow x (List.mem_cons_of_mem _ hx))
              (by simp at hsumM; omega) hsumK
            have g := (ht1.trans ht2).trans ht3
            have hzip : ((clauseIndexed cB (iB + 1) cl).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rs).flatten.reverse ++
                  ((row6W M K iB cB bit r).reverse ++ a') =
                ((clauseIndexed cB iB (bit :: cl)).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) (r :: rs)).flatten.reverse ++ a' := by
              simp [clauseIndexed, List.reverse_append, List.append_assoc]
            rw [hzip, show iB + 1 + cl.length = iB + (cl.length + 1) by omega] at g
            simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
              g.mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hcls : ∀ (ps : List (List Bool)) (rs : List Word) (pt a' : Word) (iB cB : ℕ),
      rs.length = ps.flatten.length → (∀ r ∈ rs, r.length = M) →
      iB + ps.flatten.length = M → cB + ps.length = K →
      Runs (atPC (.pRow 6) [] [] a' (encodePols ps) pt rs.flatten M K 0 0 iB ps.flatten.length cB ps.length)
        (atPC (.finPols 6) [] []
          ((((polsIndexed cB iB ps).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rs).flatten).reverse ++ a')
          [] ((encodePols ps).reverse ++ pt) [] M K 0 0 M 0 K 0)
        (ps.flatten.length * (12 * M + 6 * K + 37) + ps.length + 1) := by
    intro ps
    induction ps with
    | nil =>
        intro rs pt a' iB cB hrs _ hsumM hsumK
        cases rs with
        | cons _ _ => simp at hrs
        | nil =>
            simp only [encodePols, List.flatMap_nil, List.flatten_nil, List.length_nil,
              List.reverse_nil, List.nil_append, polsIndexed, List.zipWith_nil_left,
              Nat.zero_mul, Nat.zero_add] at hsumM hsumK ⊢
            rw [show iB = M by omega, show cB = K by omega]
            apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
    | cons cl ps ih =>
        intro rs pt a' iB cB hrs hrow hsumM hsumK
        let rs1 := rs.take cl.length
        let rs2 := rs.drop cl.length
        have hrs_split : rs = rs1 ++ rs2 := (List.take_append_drop cl.length rs).symm
        have hrs1_len : rs1.length = cl.length :=
          List.length_take_of_le (by simp at hrs; omega)
        have hrs2_len : rs2.length = ps.flatten.length := by
          simp only [rs2, List.length_drop, hrs, List.flatten_cons, List.length_append]; omega
        have hrs1_row : ∀ r ∈ rs1, r.length = M := fun r hr => hrow r (List.mem_of_mem_take hr)
        have hrs2_row : ∀ r ∈ rs2, r.length = M := fun r hr => hrow r (List.mem_of_mem_drop hr)
        have hne : encodePols (cl :: ps) = cl.map Γ'.bit ++ .comma :: encodePols ps := by
          simp [encodePols, List.append_assoc]
        have hfl : rs.flatten = rs1.flatten ++ rs2.flatten := by
          conv_lhs => rw [hrs_split]
          exact List.flatten_append
        have hsumM' : iB + (cl.length + ps.flatten.length) = M := by
          rwa [List.flatten_cons, List.length_append] at hsumM
        have hsumK' : cB + (ps.length + 1) = K := by
          rwa [List.length_cons] at hsumK
        have h1 := hcl cl rs1 (encodePols ps) pt rs2.flatten a' iB ps.flatten.length cB ps.length
          hrs1_len hrs1_row (by omega) (by omega)
        have h2 := ih rs2 (.comma :: ((cl.map Γ'.bit).reverse ++ pt))
          ((((clauseIndexed cB iB cl).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rs1).flatten).reverse ++ a')
          (iB + cl.length) (cB + 1) hrs2_len hrs2_row (by omega) (by omega)
        have g := h1.trans h2
        have hzip :
            ((polsIndexed (cB + 1) (iB + cl.length) ps).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rs2).flatten.reverse ++
              (((clauseIndexed cB iB cl).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rs1).flatten.reverse ++ a') =
            ((polsIndexed cB iB (cl :: ps)).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rs).flatten.reverse ++ a' := by
          conv_rhs => rw [hrs_split]
          simp only [polsIndexed]
          rw [List.zipWith_append (by rw [clauseIndexed_length, hrs1_len]), List.flatten_append,
            List.reverse_append, List.append_assoc]
        have hpt : (encodePols ps).reverse ++ (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) =
            (encodePols (cl :: ps)).reverse ++ pt := by
          rw [hne]; simp [List.reverse_append, List.append_assoc]
        rw [hzip, hpt, ← hne, ← hfl] at g
        rw [List.flatten_cons, List.length_append, List.length_cons]
        apply g.mono; rw [Nat.add_mul]; omega
  have hL := hcls pols rowsS [] a 0 0 (by omega) hSrow (by omega) (by omega)
  rw [hM, hK, List.append_nil] at hL
  have h := (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hL)
  have h := h.trans (finPols 6 [] _ [] (encodePols pols).reverse [] M K M K)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  have h := h.trans (finIB 6 [] _ (encodePols pols) [] M K M K)
  have h := h.trans (finCB 6 [] _ (encodePols pols) [] M K K)
  have hencLen : (encodePols pols).length = M + K := by
    rw [← hM, ← hK]
    clear hs0 hs1 hs2 hs3 hs4 hcl hcls hL h
    induction pols with
    | nil => simp [encodePols]
    | cons cl ps ih => simp [encodePols] at ih ⊢; omega
  exact h.mono (by rw [hencLen]; omega)

lemma runBlock7 (pols : List (List Bool)) (a : Word) (M K : ℕ)
    (hM : pols.flatten.length = M) (hK : pols.length = K) :
    Runs (atPC (.startBlock 7) [] [] a (encodePols pols) [] [] M K 0 0 0 0 0 0)
      (atPC (.startBlock 8) [] []
        ((((polsIndexed 0 0 pols).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten).reverse ++ a)
        (encodePols pols) [] [] M K 0 0 0 0 0 0)
      (M * (12 * M + 6 * K + 37) + 4 * M + 5 * K + 10) := by
  have hs0 : Runs (atPC (.startBlock 7) [] [] a (encodePols pols) [] [] M K 0 0 0 0 0 0)
      (atPC (.prepM 7) [] [] a (encodePols pols) [] [] M K 0 0 0 0 0 0) 1 := by
    apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
  have hs1 := prepM 7 [] a (encodePols pols) [] M K 0 0
  rw [Nat.zero_add] at hs1
  have hs2 := restM 7 [] a (encodePols pols) [] 0 K M M
  rw [Nat.zero_add] at hs2
  have hs3 := prepK 7 [] a (encodePols pols) [] M K 0 M 0
  rw [Nat.zero_add] at hs3
  have hs4 := restK 7 [] a (encodePols pols) [] M 0 K M K
  rw [Nat.zero_add] at hs4
  have hcl : ∀ (cl : List Bool) (pRest pt a' : Word) (iB iA cB cA : ℕ),
      iB + cl.length + iA = M → cB + 1 + cA = K →
      Runs (atPC (.pRow 7) [] [] a' (cl.map Γ'.bit ++ .comma :: pRest) pt []
            M K 0 0 iB (cl.length + iA) cB (cA + 1))
        (atPC (.pRow 7) [] []
          ((((clauseIndexed cB iB cl).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten).reverse ++ a')
          pRest (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) []
          M K 0 0 (iB + cl.length) iA (cB + 1) cA)
        (cl.length * (12 * M + 6 * K + 37) + 1) := by
    intro cl
    induction cl with
    | nil =>
        intro pRest pt a' iB iA cB cA _ _
        simp only [List.map_nil, List.nil_append, List.length_nil, Nat.zero_add, Nat.add_zero,
          clauseIndexed, List.flatten_nil, List.reverse_nil, Nat.zero_mul]
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
    | cons bit cl ih =>
        intro pRest pt a' iB iA cB cA hsumM hsumK
        rw [List.length_cons, show cl.length + 1 + iA = cl.length + iA + 1 by omega]
        have ht1 : Runs (atPC (.pRow 7) [] [] a' ((bit :: cl).map Γ'.bit ++ .comma :: pRest) pt []
              M K 0 0 iB (cl.length + iA + 1) cB (cA + 1))
            (atPC (.emitCell 7 0 bit) [] [] a' (cl.map Γ'.bit ++ .comma :: pRest) (.bit bit :: pt) []
              M K 0 0 iB (cl.length + iA) cB cA) 1 := by
          cases bit <;> (apply oneStep <;> first | rfl | (intro t; cases t <;> rfl))
        have ht2 := runRow7 bit a' (cl.map Γ'.bit ++ .comma :: pRest) (.bit bit :: pt)
          M K iB (cl.length + iA) cB cA (by simp at hsumM; omega) hsumK
        have ht3 := ih pRest (.bit bit :: pt) ((row7W M K iB cB bit).reverse ++ a')
          (iB + 1) iA cB cA (by simp at hsumM; omega) hsumK
        have g := (ht1.trans ht2).trans ht3
        have hmap : ((clauseIndexed cB (iB + 1) cl).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten.reverse ++
              ((row7W M K iB cB bit).reverse ++ a') =
            ((clauseIndexed cB iB (bit :: cl)).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten.reverse ++ a' := by
          simp [clauseIndexed, List.reverse_append, List.append_assoc]
        rw [hmap, show iB + 1 + cl.length = iB + (cl.length + 1) by omega] at g
        simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
          g.mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hcls : ∀ (ps : List (List Bool)) (pt a' : Word) (iB cB : ℕ),
      iB + ps.flatten.length = M → cB + ps.length = K →
      Runs (atPC (.pRow 7) [] [] a' (encodePols ps) pt [] M K 0 0 iB ps.flatten.length cB ps.length)
        (atPC (.finPols 7) [] []
          ((((polsIndexed cB iB ps).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten).reverse ++ a')
          [] ((encodePols ps).reverse ++ pt) [] M K 0 0 M 0 K 0)
        (ps.flatten.length * (12 * M + 6 * K + 37) + ps.length + 1) := by
    intro ps
    induction ps with
    | nil =>
        intro pt a' iB cB hsumM hsumK
        simp only [encodePols, List.flatMap_nil, List.flatten_nil, List.length_nil,
          List.reverse_nil, List.nil_append, polsIndexed, List.map_nil,
          Nat.zero_mul, Nat.zero_add] at hsumM hsumK ⊢
        rw [show iB = M by omega, show cB = K by omega]
        apply oneStep <;> first | rfl | (intro t; cases t <;> rfl)
    | cons cl ps ih =>
        intro pt a' iB cB hsumM hsumK
        have hne : encodePols (cl :: ps) = cl.map Γ'.bit ++ .comma :: encodePols ps := by
          simp [encodePols, List.append_assoc]
        have hsumM' : iB + (cl.length + ps.flatten.length) = M := by
          rwa [List.flatten_cons, List.length_append] at hsumM
        have hsumK' : cB + (ps.length + 1) = K := by
          rwa [List.length_cons] at hsumK
        have h1 := hcl cl (encodePols ps) pt a' iB ps.flatten.length cB ps.length
          (by omega) (by omega)
        have h2 := ih (.comma :: ((cl.map Γ'.bit).reverse ++ pt))
          ((((clauseIndexed cB iB cl).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten).reverse ++ a')
          (iB + cl.length) (cB + 1) (by omega) (by omega)
        have g := h1.trans h2
        have hmap :
            ((polsIndexed (cB + 1) (iB + cl.length) ps).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten.reverse ++
              (((clauseIndexed cB iB cl).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten.reverse ++ a') =
            ((polsIndexed cB iB (cl :: ps)).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten.reverse ++ a' := by
          simp [polsIndexed, List.reverse_append, List.append_assoc]
        have hpt : (encodePols ps).reverse ++ (.comma :: ((cl.map Γ'.bit).reverse ++ pt)) =
            (encodePols (cl :: ps)).reverse ++ pt := by
          rw [hne]; simp [List.reverse_append, List.append_assoc]
        rw [hmap, hpt, ← hne] at g
        rw [List.flatten_cons, List.length_append, List.length_cons]
        apply g.mono; rw [Nat.add_mul]; omega
  have hL := hcls pols [] a 0 0 (by omega) (by omega)
  rw [hM, hK, List.append_nil] at hL
  have h := (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hL)
  have h := h.trans (finPols 7 [] _ [] (encodePols pols).reverse [] M K M K)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  have h := h.trans (finIB 7 [] _ (encodePols pols) [] M K M K)
  have h := h.trans (finCB 7 [] _ (encodePols pols) [] M K K)
  have hencLen : (encodePols pols).length = M + K := by
    rw [← hM, ← hK]
    clear hs0 hs1 hs2 hs3 hs4 hcl hcls hL h
    induction pols with
    | nil => simp [encodePols]
    | cons cl ps ih => simp [encodePols] at ih ⊢; omega
  exact h.mono (by rw [hencLen]; omega)

/-! #### Bridging `polsIndexed` and the 9 blocks to `encodeGraph (buildGraph φ)` -/

lemma polsIndexed_eq (φ : CNF) :
    polsIndexed 0 0 (parseCNF φ).pols =
      List.ofFn fun i : Fin (occList φ).length =>
        (i.1, (occEquiv φ i).1.1, (occLit φ (occEquiv φ i)).2) := by
  have haux : ∀ (ψ : CNF) (c₀ i₀ : ℕ),
      polsIndexed c₀ i₀ (ψ.map fun cl => cl.map Prod.snd) =
        (List.finRange ψ.length).flatMap (fun c =>
          (List.finRange (ψ.get c).length).map fun k =>
            (i₀ + ((ψ.take c.1).map List.length).sum + k.1, c₀ + c.1, ((ψ.get c).get k).2)) := by
    intro ψ
    induction ψ with
    | nil => intro c₀ i₀; simp [polsIndexed]
    | cons cl ψ ih =>
        intro c₀ i₀
        simp only [List.map_cons, polsIndexed, List.length_cons, List.finRange_succ,
          List.flatMap_cons, List.flatMap_map]
        congr 1
        · have hcl : ∀ (l : List (ℕ × Bool)) (base : ℕ),
              clauseIndexed c₀ base (l.map Prod.snd) =
                (List.finRange l.length).map fun k => (base + k.1, c₀, (l.get k).2) := by
            intro l
            induction l with
            | nil => intro base; simp [clauseIndexed]
            | cons x l ihl =>
                intro base
                simp only [List.map_cons, clauseIndexed, List.length_cons, List.finRange_succ,
                  List.map_map, Function.comp_def, Fin.val_zero, Nat.add_zero, Fin.val_succ,
                  List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
                congr 1
                rw [ihl (base + 1)]
                congr 1; funext k; dsimp [List.get_eq_getElem]; congr 1; omega
          have h0' := hcl cl i₀
          simp only [List.get_eq_getElem] at h0' ⊢
          simp only [Fin.val_zero, List.getElem_cons_zero, List.take_zero, List.map_nil,
            List.sum_nil, Nat.add_zero]
          exact h0'
        · rw [List.length_map, ih (c₀ + 1) (i₀ + cl.length)]
          congr 1; funext c
          congr 1; funext k
          simp only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
            List.map_cons, List.sum_cons, Fin.val_succ, Prod.mk.injEq]
          exact ⟨by omega, by omega, trivial⟩
  have h0 := haux φ 0 0
  have h1 : (List.finRange φ.length).flatMap (fun c =>
      (List.finRange (φ.get c).length).map fun k =>
        (0 + ((φ.take c.1).map List.length).sum + k.1, 0 + c.1, ((φ.get c).get k).2)) =
      List.ofFn fun i : Fin (occList φ).length =>
        (i.1, (occEquiv φ i).1.1, (occLit φ (occEquiv φ i)).2) := by
    have hidx : ∀ (ψ : CNF) (k : ℕ) (hk : k < (occList ψ).length),
        let o := (occList ψ)[k]
        ((ψ.take o.1.1).map List.length).sum + o.2.1 = k := by
      intro ψ
      induction ψ with
      | nil => intro k hk; simp [occList] at hk
      | cons cl ψ ih =>
          intro k hk
          have hocc : occList (cl :: ψ) =
              (List.finRange cl.length).map (fun j => (⟨0, j⟩ : Occ (cl :: ψ))) ++
              (occList ψ).map (fun x => (⟨x.1.succ, x.2⟩ : Occ (cl :: ψ))) := by
            unfold occList
            simp only [List.length_cons, List.finRange_succ, List.flatMap_cons,
              List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
            rfl
          by_cases hlt : k < cl.length
          · have hget : (occList (cl :: ψ))[k] = ⟨0, ⟨k, hlt⟩⟩ := by
              simp only [hocc]
              rw [List.getElem_append_left (by simp [hlt])]
              simp
            dsimp only
            rw [hget]
            simp
          · have hge : cl.length ≤ k := by omega
            have hk' : k - cl.length < (occList ψ).length := by
              rw [occList_length] at hk ⊢
              rw [List.flatten_cons, List.length_append] at hk
              omega
            have hget : (occList (cl :: ψ))[k] =
                ⟨((occList ψ)[k - cl.length]).1.succ, ((occList ψ)[k - cl.length]).2⟩ := by
              simp only [hocc]
              rw [List.getElem_append_right (by simp [hge])]
              simp [List.length_map, List.length_finRange]
            dsimp only
            rw [hget]
            simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
            have := ih (k - cl.length) hk'
            dsimp only at this
            omega
    have hmap : (List.finRange φ.length).flatMap (fun c =>
        (List.finRange (φ.get c).length).map fun k =>
          (0 + ((φ.take c.1).map List.length).sum + k.1, 0 + c.1, ((φ.get c).get k).2)) =
        (occList φ).map fun o =>
          (((φ.take o.1.1).map List.length).sum + o.2.1, o.1.1, (occLit φ o).2) := by
      unfold occList occLit
      rw [List.map_flatMap]
      congr 1; funext c
      rw [List.map_map]
      congr 1; funext k
      simp
    rw [hmap]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map] at hk1
      simp only [List.getElem_map, List.getElem_ofFn, occEquiv, Equiv.ofBijective_apply,
        List.get_eq_getElem]
      have := hidx φ k hk1
      dsimp only at this
      rw [this]
  exact h0.trans h1

lemma encodeGraph_buildGraph (φ : CNF) :
    let M := (occList φ).length
    let K := φ.length
    let pols := (parseCNF φ).pols
    let vs := (parseCNF φ).vars
    let rowsS : List Word := (matSOf vs).map (List.map Γ'.bit)
    let rowsST : List Word :=
      List.ofFn fun j : Fin M =>
        List.ofFn fun i : Fin M => Γ'.bit (decide (occEquiv φ j = nextOcc φ (occEquiv φ i)))
    encodeGraph (buildGraph φ) =
      header (6 * M + 3 * K) ++
      (List.ofFn fun i : Fin M => row0W M K i.1).flatten ++
      (List.ofFn fun c : Fin K => row1W M K pols c.1).flatten ++
      (List.ofFn fun i : Fin M => row2W M K i.1).flatten ++
      (List.ofFn fun j : Fin M => row3W M K j.1 (rowsST[j.1]'(by rw [List.length_ofFn]; exact j.2))).flatten ++
      (List.ofFn fun c : Fin K => row4W M K c.1).flatten ++
      (List.ofFn fun i : Fin M => row5W M K i.1).flatten ++
      ((polsIndexed 0 0 pols).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rowsS).flatten ++
      ((polsIndexed 0 0 pols).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten ++
      (List.ofFn fun _ : Fin K => row8W M K).flatten := by
  intro M K pols vs rowsS rowsST
  unfold encodeGraph buildGraph
  dsimp only
  change header (6 * M + 3 * K) ++
      (List.ofFn fun u : Fin (6 * M + 3 * K) =>
        (fun x : Vertex M K => List.ofFn fun v : Fin (6 * M + 3 * K) =>
          Γ'.bit (rawAdj φ x ((vertexEquiv M K).symm v))) ((vertexEquiv M K).symm u)).flatten = _
  rw [ofFn_vertex (fun x : Vertex M K => List.ofFn fun v : Fin (6 * M + 3 * K) =>
    Γ'.bit (rawAdj φ x ((vertexEquiv M K).symm v)))]
  simp only [List.flatten_append, List.append_assoc]
  have hcol : ∀ x : Vertex M K,
      (List.ofFn fun v : Fin (6 * M + 3 * K) => Γ'.bit (rawAdj φ x ((vertexEquiv M K).symm v))) =
        List.ofFn (fun j : Fin M => Γ'.bit (rawAdj φ x (.lv j))) ++
        List.ofFn (fun d : Fin K => Γ'.bit (rawAdj φ x (.lk d))) ++
        List.ofFn (fun j : Fin M => Γ'.bit (rawAdj φ x (.lf j))) ++
        List.ofFn (fun j : Fin M => Γ'.bit (rawAdj φ x (.rv j))) ++
        List.ofFn (fun d : Fin K => Γ'.bit (rawAdj φ x (.rk d))) ++
        List.ofFn (fun j : Fin M => Γ'.bit (rawAdj φ x (.rf j))) ++
        List.ofFn (fun j : Fin M => Γ'.bit (rawAdj φ x (.uf j))) ++
        List.ofFn (fun j : Fin M => Γ'.bit (rawAdj φ x (.ut j))) ++
        List.ofFn (fun d : Fin K => Γ'.bit (rawAdj φ x (.uk d))) := fun x =>
    ofFn_vertex (fun y => Γ'.bit (rawAdj φ x y))
  simp only [hcol]
  refine congrArg₂ (· ++ ·) rfl ?_
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    simp only [rawAdj, row0W, ofFn_const, ofFn_idRow, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun c => ?_))
    simp only [rawAdj, row1W, ofFn_const, ofFn_idRow, pols, parseCNF, List.append_assoc]
    change _ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (List.ofFn (fun j : Fin (occList φ).length => _) ++
      (List.ofFn (fun j : Fin (occList φ).length => _) ++ _))))))) = _
    rw [ofFn_clausePol φ c false, ofFn_clausePol φ c true]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    simp only [rawAdj, row2W, ofFn_const, ofFn_idRow, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
    simp only [rawAdj, row3W, ofFn_const, ofFn_idRow, rowsST, List.getElem_ofFn, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun c => ?_))
    simp only [rawAdj, row4W, ofFn_const, ofFn_idRow, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    simp only [rawAdj, row5W, ofFn_const, ofFn_idRow, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [polsIndexed_eq φ]
    refine congrArg List.flatten ?_
    have hvs_len : vs.length = M := by
      dsimp only [vs, parseCNF]
      rw [List.length_map, ← occList_length]
    apply List.ext_getElem
    · simp [rowsS, matSOf_length, hvs_len, M]
    · intro i h1 h2
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn, List.getElem_zipWith]
      have hvs_lt : i < (matSOf vs).length := by
        rw [matSOf_length, hvs_len]; exact h1
      have hrowS : (matSOf vs)[i]'hvs_lt =
          List.ofFn fun j : Fin M => decide (occEquiv φ j = nextOcc φ (occEquiv φ ⟨i, h1⟩)) :=
        matSOf_cnf_row φ ⟨i, h1⟩
      have hmapS : rowsS[i]'(by simp [rowsS, hvs_lt]) =
          List.ofFn fun j : Fin M => Γ'.bit (decide (occEquiv φ j = nextOcc φ (occEquiv φ ⟨i, h1⟩))) := by
        simp only [rowsS, List.getElem_map, hrowS, List.map_ofFn]; rfl
      have hoccF : List.ofFn (fun d : Fin K => Γ'.bit (decide ((occEquiv φ ⟨i, h1⟩).1 = d ∧
            (occLit φ (occEquiv φ ⟨i, h1⟩)).2 = false))) =
          occClauseW K (occEquiv φ ⟨i, h1⟩).1.1 (occLit φ (occEquiv φ ⟨i, h1⟩)).2 false := by
        cases hp : (occLit φ (occEquiv φ ⟨i, h1⟩)).2
        · simp [occClauseW, ofFn_idRow]
        · simp [occClauseW, fillW]
      simp only [rawAdj, row6W, ofFn_const, ofFn_idRow_symm, hmapS, hoccF, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [polsIndexed_eq φ]
    refine congrArg List.flatten ?_
    apply List.ext_getElem
    · simp [M]
    · intro i h1 h2
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn, List.getElem_map]
      have hoccT : List.ofFn (fun d : Fin K => Γ'.bit (decide ((occEquiv φ ⟨i, h1⟩).1 = d ∧
            (occLit φ (occEquiv φ ⟨i, h1⟩)).2 = true))) =
          occClauseW K (occEquiv φ ⟨i, h1⟩).1.1 (occLit φ (occEquiv φ ⟨i, h1⟩)).2 true := by
        cases hp : (occLit φ (occEquiv φ ⟨i, h1⟩)).2
        · simp [occClauseW, fillW]
        · simp [occClauseW, ofFn_idRow]
      simp only [rawAdj, row7W, ofFn_const, ofFn_idRow_symm, hoccT, List.append_assoc]
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun c => ?_))
    simp only [rawAdj, row8W, ofFn_const, List.append_assoc]

theorem poly :
    Nonempty (TM2ComputableInPolyTime (fun φ => encodeWithS (computeWithS (parseCNF φ)))
      encodeGraph buildGraph) := by
  let T : Polynomial ℕ :=
    Polynomial.C 500 * (Polynomial.X * Polynomial.X) +
      Polynomial.C 1000 * Polynomial.X + Polynomial.C 300
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl A
    outputAlphabet := Equiv.refl A
    time := T
    outputsFun := fun φ => ?_ }⟩
  let M := (occList φ).length
  let K := φ.length
  let N := 6 * M + 3 * K
  let pols := (parseCNF φ).pols
  let vs := (parseCNF φ).vars
  let w := computeWithS (parseCNF φ)
  let L := (encodeWithS w).length
  have hK : pols.length = K := by simp [pols, parseCNF, K]
  have hM : pols.flatten.length = M := by
    have h1 : pols.flatten = φ.flatten.map Prod.snd := by
      simp [pols, parseCNF, List.map_flatten]
    rw [h1, List.length_map]
    exact (occList_length φ).symm
  let rowsS : List Word := (matSOf vs).map (List.map Γ'.bit)
  let rowsST : List Word :=
    List.ofFn fun j : Fin M =>
      List.ofFn fun i : Fin M => Γ'.bit (decide (occEquiv φ j = nextOcc φ (occEquiv φ i)))
  have hSflat : rowsS.flatten = w.flatS.map Γ'.bit := by
    simp [rowsS, w, computeWithS, vs, List.map_flatten]
  have hSTflat : rowsST.flatten = w.flatST.map Γ'.bit := by
    have hrev := matSOf_cnf_rev_flat φ
    have hmap : rowsST.flatten =
        ((List.ofFn fun j : Fin M =>
          List.ofFn fun i : Fin M => decide (occEquiv φ j = nextOcc φ (occEquiv φ i))).flatten).map Γ'.bit := by
      simp [rowsST, List.map_flatten, List.map_ofFn, Function.comp_def]
    rw [hmap, ← hrev]
    rfl
  have hvsLen : vs.length = M := by
    dsimp only [vs, parseCNF]
    rw [List.length_map]
    exact (occList_length φ).symm
  have hSlen : rowsS.length = M := by
    dsimp only [rowsS]
    rw [List.length_map, matSOf_length, hvsLen]
  have hSrow : ∀ r ∈ rowsS, r.length = M := by
    intro r hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrow
    rw [matSOf_length] at hidx
    rw [List.length_map, matSOf_getElem vs idx hidx, rowS_length,
      List.length_take_of_le (Nat.le_of_lt hidx), List.length_drop]
    omega
  have hSTlen : rowsST.length = M := List.length_ofFn
  have hSTrow : ∀ r ∈ rowsST, r.length = M := by simp [rowsST]
  -- Setup phase
  have hs1 := scanPols_all pols (w.flatS.map Γ'.bit ++ .ket :: w.flatST.map Γ'.bit) [] 0 0 0
  simp only [List.append_nil, Nat.zero_add, hM, hK] at hs1
  have hs2 := revPols (w.flatS.map Γ'.bit ++ .ket :: w.flatST.map Γ'.bit) [] (encodePols pols).reverse M K N
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hs2
  have hs3 := loadS1 w.flatS (w.flatST.map Γ'.bit) (encodePols pols) [] M K N
  rw [List.append_nil] at hs3
  have hs4 := loadS2 (w.flatST.map Γ'.bit) (encodePols pols) (w.flatS.map Γ'.bit).reverse [] M K N
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hs4
  have hs4 : Runs (atPC .loadS2 (w.flatST.map Γ'.bit) [] [] (encodePols pols) (w.flatS.map Γ'.bit).reverse [] M K N 0 0 0 0 0)
      (atPC .binary rowsST.flatten [] [] (encodePols pols) [] rowsS.flatten M K N 0 0 0 0 0)
      ((w.flatS.map Γ'.bit).length + 1) := by
    rwa [hSflat, hSTflat]
  have hs5 := binary_aux (repr_nat N) rowsST.flatten [] (encodePols pols) rowsS.flatten M K
  rw [List.append_nil] at hs5
  have hhdr : .comma :: ((Computability.encodeNat N).map Γ'.bit).reverse = (header N).reverse := by
    simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat, List.reverse_append]
  rw [hhdr] at hs5
  -- 9 Blocks
  have hchainBlocks := runBlockM 0 rfl rfl (row0W M K) rowsST.flatten (header N).reverse (encodePols pols) rowsS.flatten M K
    (fun iB iA a' h => runRow0 rowsST.flatten a' (encodePols pols) rowsS.flatten M K iB iA h)
  have hchainBlocks := hchainBlocks.trans (runBlockK 1 rfl rfl (row1W M K pols) rowsST.flatten _ (encodePols pols) rowsS.flatten M K
    (8 * M + 6 * K + 6 * (encodePols pols).length + 46)
    (fun cB cA a' h => runRow1 pols rowsST.flatten a' rowsS.flatten M K cB cA h hK))
  have hchainBlocks := hchainBlocks.trans (runBlockM 2 rfl rfl (row2W M K) rowsST.flatten _ (encodePols pols) rowsS.flatten M K
    (fun iB iA a' h => runRow2 rowsST.flatten a' (encodePols pols) rowsS.flatten M K iB iA h))
  have hchainBlocks := hchainBlocks.trans (runBlock3 rowsST _ (encodePols pols) rowsS.flatten M K hSTlen hSTrow)
  have hchainBlocks := hchainBlocks.trans (runBlockK 4 rfl rfl (row4W M K) [] _ (encodePols pols) rowsS.flatten M K
    (12 * M + 6 * K + 36)
    (fun cB cA a' h => runRow4 a' (encodePols pols) rowsS.flatten M K cB cA h))
  have hchainBlocks := hchainBlocks.trans (runBlockM 5 rfl rfl (row5W M K) [] _ (encodePols pols) rowsS.flatten M K
    (fun iB iA a' h => runRow5 a' (encodePols pols) rowsS.flatten M K iB iA h))
  have hchainBlocks := hchainBlocks.trans (runBlock6 pols rowsS _ M K hM hK hSlen hSrow)
  have hchainBlocks := hchainBlocks.trans (runBlock7 pols _ M K hM hK)
  have hchainBlocks := hchainBlocks.trans (runBlockK 8 rfl rfl (fun _ => row8W M K) [] _ (encodePols pols) [] M K
    (12 * M + 6 * K + 36)
    (fun cB cA a' _ => runRow8 a' (encodePols pols) M K cB cA))
  -- Assemble acc = (encodeGraph (buildGraph φ)).reverse
  have haccEq :
      ((List.ofFn fun _ : Fin K => row8W M K).flatten).reverse ++
      ((((polsIndexed 0 0 pols).map fun t => row7W M K t.1 t.2.1 t.2.2).flatten).reverse ++
      ((((polsIndexed 0 0 pols).zipWith (fun t r => row6W M K t.1 t.2.1 t.2.2 r) rowsS).flatten).reverse ++
      (((List.ofFn fun i : Fin M => row5W M K i.1).flatten).reverse ++
      (((List.ofFn fun c : Fin K => row4W M K c.1).flatten).reverse ++
      (((List.ofFn fun j : Fin M => row3W M K j.1 (rowsST[j.1]'(by omega))).flatten).reverse ++
      (((List.ofFn fun i : Fin M => row2W M K i.1).flatten).reverse ++
      (((List.ofFn fun c : Fin K => row1W M K pols c.1).flatten).reverse ++
      (((List.ofFn fun i : Fin M => row0W M K i.1).flatten).reverse ++
      (header N).reverse)))))))) = (encodeGraph (buildGraph φ)).reverse := by
    rw [encodeGraph_buildGraph φ]
    simp only [List.reverse_append, List.append_assoc]
    rfl
  change Runs _ (atPC .cleanPols [] [] _ (encodePols pols) [] [] M K 0 0 0 0 0 0) _ at hchainBlocks
  rw [haccEq] at hchainBlocks
  -- Cleanup & halt
  have hc1 := cleanPols (encodeGraph (buildGraph φ)).reverse (encodePols pols) M K
  have hc2 := cleanM (encodeGraph (buildGraph φ)).reverse M K
  have hc3 := cleanK (encodeGraph (buildGraph φ)).reverse K
  have hc4 := turn [] (encodeGraph (buildGraph φ)).reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hc4
  have hc5 := halt (encodeGraph (buildGraph φ))
  have hfull := (((((((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hchainBlocks).trans hc1).trans hc2).trans hc3).trans hc4).trans hc5
  rw [show encodePols pols ++ .ket :: (w.flatS.map Γ'.bit ++ .ket :: w.flatST.map Γ'.bit) = encodeWithS w by
        simp [encodeWithS, w, computeWithS, pols], ← initEq] at hfull
  -- Time bound
  have hpolsLen : (encodePols pols).length = M + K := by
    rw [← hM, ← hK]
    clear hs1 hs2 hs3 hs4 hs5 hchainBlocks hfull hc1 hc2 hc3 hc4 hc5
    induction pols with
    | nil => simp [encodePols]
    | cons cl ps ih => simp [encodePols] at ih ⊢; omega
  have hP_le : M + K ≤ L := by
    have : (encodePols pols).length ≤ L := by
      simp [L, encodeWithS, w, computeWithS, pols]
    omega
  have hSlen_le : w.flatS.length ≤ L := by
    have : (w.flatS.map Γ'.bit).length ≤ L := by simp [L, encodeWithS]; omega
    rwa [List.length_map] at this
  have hG_len : (encodeGraph (buildGraph φ)).length ≤ N + 1 + N * N := by
    unfold encodeGraph
    have hsq : ∀ (rows : List Word) (n : ℕ), (∀ r ∈ rows, r.length = n) → rows.flatten.length = rows.length * n := by
      intro rows n hr
      induction rows with
      | nil => simp
      | cons r rs ih =>
          rw [List.flatten_cons, List.length_append, hr r (by simp),
            ih (fun y hy => hr y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
          omega
    rw [List.length_append, hsq _ (buildGraph φ).order (by simp), List.length_ofFn]
    have hhd := (repr_nat N).len
    change (header N).length + N * N ≤ N + 1 + N * N
    simp only [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat,
      List.length_append, List.length_map, List.length_singleton]
    omega
  have hM_le : M ≤ L := by omega
  have hK_le : K ≤ L := by omega
  have hN_le : N ≤ 6 * L := by omega
  have hMM : M * M ≤ L * L := Nat.mul_le_mul hM_le hM_le
  have hMK : M * K ≤ L * L := Nat.mul_le_mul hM_le hK_le
  have hKK : K * K ≤ L * L := Nat.mul_le_mul hK_le hK_le
  have hNN : N * N ≤ 36 * (L * L) := by
    calc N * N ≤ (6 * L) * (6 * L) := Nat.mul_le_mul hN_le hN_le
      _ = 36 * (L * L) := by ring
  have hout : Nonempty (TM2OutputsInTime machine (encodeWithS w)
      (some (encodeGraph (buildGraph φ))) (T.eval L)) := by
    obtain ⟨k, hk, he⟩ := hfull.mono (t' := T.eval L) (by
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hpolsLen, List.length_map]
      have h1 : M * (12 * M + 6 * K + 37) = 12 * (M * M) + 6 * (M * K) + 37 * M := by ring
      have h2 : K * (8 * M + 6 * K + 6 * (M + K) + 46 + 1) = 14 * (M * K) + 12 * (K * K) + 47 * K := by ring
      have h3 : K * (12 * M + 6 * K + 36 + 1) = 12 * (M * K) + 6 * (K * K) + 37 * K := by ring
      omega)
    exact ⟨⟨⟨k, he⟩, hk⟩⟩
  let Spec (i o : Word) := TM2OutputsInTime machine i (some o) (T.eval (encodeWithS w).length)
  change Spec ((encodeWithS w).map id) ((encodeGraph (buildGraph φ)).map id)
  rw [List.map_id, List.map_id]
  exact Classical.choice hout

end EmitStage

theorem buildGraph_poly :
    Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph buildGraph) := by
  obtain ⟨h1⟩ := ParseStage.poly
  obtain ⟨h2⟩ := PermStage.poly
  obtain ⟨h3⟩ := EmitStage.poly
  let h1' : TM2ComputableInPolyTime encodeCNF (fun φ => encodeParsed (parseCNF φ)) id :=
    { tm := h1.tm
      inputAlphabet := h1.inputAlphabet
      outputAlphabet := h1.outputAlphabet
      time := h1.time
      outputsFun := h1.outputsFun }
  let h2' : TM2ComputableInPolyTime (fun φ => encodeParsed (parseCNF φ))
      (fun φ => encodeWithS (computeWithS (parseCNF φ))) id :=
    { tm := h2.tm
      inputAlphabet := h2.inputAlphabet
      outputAlphabet := h2.outputAlphabet
      time := h2.time
      outputsFun := fun φ => h2.outputsFun (parseCNF φ) }
  obtain ⟨h12⟩ := TM2ComputableInPolyTime.comp Γ'.blank h1' h2'
  exact TM2ComputableInPolyTime.comp Γ'.blank h12 h3

end TripartiteBase

theorem OMA.solution : OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1.H1 := by
  exact ⟨TripartiteBase.buildGraph, TripartiteBase.buildGraph_poly, TripartiteBase.buildGraph_spec⟩
