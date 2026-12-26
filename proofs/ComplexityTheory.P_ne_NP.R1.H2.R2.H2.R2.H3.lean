import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @Zauberio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean (Apache-2.0, @NotoriousPyro)

-- Credit: @mcmorrod-web

/-!
Proof of `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H3`: given polynomial-time functions
`D : List Bool → Bool` and `pin : List Bool × List Bool → List Bool`, iterating
`w ↦ w ++ [!(D (pin (x, w ++ [false])))]` for `x.length + 1` steps starting from `[]`
is polynomial-time computable in `x`.

We reuse the `FinTM2` subroutine-embedding, composition (`tmComp`), encoding-bridge, and bounded
bit-accumulation loop machinery (`bitLoop`, `raw_bitLoop_fun`). We compose `pin` and `D` (with
output negation via `Equiv.boolNot`) into a raw polynomial-time predicate `stepBit`, then invoke
`raw_bitLoop_fun` on `pairBits x (x ++ [false])` so the loop runs for `x.length + 1` iterations
while preserving `x` and `w`. Because `w.length ≤ x.length + 1` throughout, every call runs on an
input of length bounded by a fixed polynomial in `x.length`, yielding a single polynomial step bound.
-/

namespace OMA.P_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H3

open BitstringEncoding ComplexityTheory Computability StateTransition Turing

section Helpers

/-- Monotonicity of polynomial evaluation over `ℕ`. -/
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Advancing a single deterministic step inside `EvalsToInTime`. -/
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

/-- Weakening the time bound in `EvalsToInTime`. -/
def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

/-- Iterating `flip bind f` on `none` always stays `none`. -/
lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

end Helpers

section OutputLengthBound

/-- Maximum number of `push` instructions executed along any branch of a `TM2.Stmt`. -/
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

/-- Uniform per-step push bound of a `FinTM2` across all finitely many labels `tm.Λ`. -/
def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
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
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

/-- Explicit polynomial bounding the encoded output length of a `TM2ComputableInPolyTime`. -/
noncomputable def tmOutputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

/-- Every polynomial-time `FinTM2` produces output of length at most `(tmOutputPoly h).eval |eα a|`. -/
lemma tmOutputLengthLe
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (tmOutputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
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
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hsteps
  simp only [tmOutputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

end OutputLengthBound

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

/-- Combine host stacks `S_H` and callee stacks `S_M` on the sum stack index `K_H ⊕ M.K`. -/
def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (Function.update S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]

/-- Embed a statement of callee `M : FinTM2` into a host machine with stack index `K_H ⊕ M.K`,
label type `Λ_H ⊕ M.Λ`, and state type `σ_H × M.σ`, redirecting `M`'s `halt` to `Sum.inl (retLabel v_H)`. -/
def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (Function.update S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f =>
      simp [embedStmt, TM2.stepAux]
  | halt =>
      simp [embedStmt, TM2.stepAux]

/-- **Universal Subroutine Frame Theorem:**
If callee `M` evaluates from `⟨some l, v_M, S_M⟩` to a halting configuration `⟨none, v_M', S_M'⟩`
in `steps` steps, then any host machine agreeing with `embedStmt retLabel (M.m ·)` on `Sum.inr`
evaluates from `⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩` to
`⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩` in the exact same number of steps,
leaving `S_H` and `v_H` completely unchanged. -/
lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

/-- Bundled `EvalsToInTime` form of the Universal Subroutine Frame Theorem. -/
def evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k))
    {l : M.Λ} {v_M v_M' : M.σ} {S_M S_M' : ∀ k : M.K, List (M.Γ k)} {t : ℕ}
    (h : EvalsToInTime M.step ⟨some l, v_M, S_M⟩ (some ⟨none, v_M', S_M'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_step_embed retLabel m_host hm v_H S_H h.steps l v_M v_M' S_M S_M' h.evals_in_steps
  steps_le_m := h.steps_le_m

end SubroutineEmbedding

section Composition

/-- Stack index type for sequentially composing `M₁` and `M₂` with one reversal scratch stack. -/
inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

/-- Label type for sequentially composing `M₁` and `M₂`. -/
inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

/-- Named alphabet family for `CompStack M₁.K M₂.K`. -/
private def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

/-- Embed `M₁` into the `left` side of `CompStack`/`CompLabel`. -/
private def embedLeft {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

/-- Embed `M₂` into the `right` side of `CompStack`/`CompLabel`. -/
private def embedRight {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ βΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma update_mkCompStk_right {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma stepAux_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma iterate_step_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma iterate_step_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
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

private def fintypeCompStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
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

private def fintypeCompLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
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

/-- **Composition of Polynomial-Time Multi-Stack Turing Machines**
(discharging Mathlib's `proof_wanted tmComp`):
if `f` is computable in polynomial time under `(eα, eβ)` and `g` is computable in polynomial time
under `(eβ, eγ)`, then `g ∘ f` is computable in polynomial time under `(eα, eγ)`. -/
theorem tmComp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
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
  by_cases hβ : Nonempty βΓ
  · obtain ⟨b0⟩ := hβ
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
    let T : Polynomial ℕ :=
      h1.time + Polynomial.C 2 * tmOutputPoly h1 + Polynomial.C 3 + h2.time.comp (tmOutputPoly h1)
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
        have hylen : y.length ≤ (tmOutputPoly h1).eval n := tmOutputLengthLe h1 a
        have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (tmOutputPoly h1)).eval n := by
          rw [Polynomial.eval_comp]
          exact poly_eval_mono h2.time hylen
        have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
            h1.time.eval n))) ≤ T.eval n := by
          simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          omega
        exact evalsToInTime_mono hchain hbound }⟩
  · have hempty : ∀ b : β, eβ b = [] := fun b => by
      cases h : eβ b with
      | nil => rfl
      | cons x _ => exact absurd ⟨x⟩ hβ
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
          | .rev1 => .goto fun _ => .right M₂.main
          | .rev2 => .halt
          | .done => .halt }
    let T : Polynomial ℕ := h1.time + Polynomial.C (h2.time.eval 0 + 2)
    refine ⟨{
      tm := tm
      inputAlphabet := h1.inputAlphabet
      outputAlphabet := h2.outputAlphabet
      time := T
      outputsFun := fun a => by
        have hy : eβ (f a) = [] := hempty (f a)
        have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
            ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
                (fun _ => [])⟩ := by
          unfold initList; congr 1; funext k; cases k with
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
          unfold haltList; congr 1; funext k; cases k with
          | scratch => simp [tm, mkCompStk]; rfl
          | left k₁ => simp [tm, mkCompStk]; rfl
          | right k₂ =>
              by_cases hk : k₂ = M₂.k₁
              · subst hk; simp [tm, mkCompStk]; rfl
              · simp [tm, mkCompStk, hk]; rfl
        have hnil1 : (haltList M₁ (List.map h1.outputAlphabet.invFun (eβ (f a)))).stk = fun _ => [] := by
          funext k; unfold haltList; rw [hy]; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have hnil2 : (initList M₂ (List.map h2.inputAlphabet.invFun (eβ (f a)))).stk = fun _ => [] := by
          funext k; unfold initList; rw [hy]; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have hp1_raw := h1.outputsFun a
        have hp1 : EvalsToInTime tm.step
            (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
            (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩)
            (h1.time.eval (eα a).length) := by
          rw [hinit_eq, ← hnil1]
          exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
            M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
        have hp2 : EvalsToInTime tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩
            (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩) 1 :=
          evalsToInTime_step rfl (EvalsToInTime.refl _ _)
        have hp3_raw := h2.outputsFun (f a)
        have hp3 : EvalsToInTime tm.step
            ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩
            (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => [])
                (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
            (h2.time.eval 0) := by
          rw [← hnil2]
          have hst : hp3_raw.steps ≤ h2.time.eval 0 := by simpa [hy] using hp3_raw.steps_le_m
          exact ⟨⟨hp3_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp3_raw.steps
            M₂.main M₂.initialState M₂.initialState _ _ hp3_raw.evals_in_steps⟩, hst⟩
        have hp4 : EvalsToInTime tm.step
            ⟨some .done, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => [])
                (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
            (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))) 1 := by
          rw [hhalt_eq]
          exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
        have hchain := ((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans _ _ _ _ _ _ hp4
        have hbound : 1 + (h2.time.eval 0 + (1 + h1.time.eval (eα a).length)) ≤
            T.eval (eα a).length := by
          simp only [T, Polynomial.eval_add, Polynomial.eval_C]; omega
        exact evalsToInTime_mono hchain hbound }⟩

end Composition

/-- Prefix-free double-bit encoding of a bitstring: each bit `b` becomes `[true, b]`. -/
def encodeChunk (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, b]

/-- Concrete injective linear-length pairing of two bitstrings:
`pairBits x y = encodeChunk x ++ [false, false] ++ y`. -/
def pairBits (x y : List Bool) : List Bool :=
  encodeChunk x ++ [false, false] ++ y

/-- Total left inverse of `pairBits`. -/
def unpairBits : List Bool → List Bool × List Bool
  | true :: b :: rest =>
      let p := unpairBits rest
      (b :: p.1, p.2)
  | false :: false :: rest => ([], rest)
  | rest => ([], rest)

theorem encodeChunk_length (l : List Bool) : (encodeChunk l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp [encodeChunk] at ih ⊢
    omega

theorem pairBits_length (x y : List Bool) :
    (pairBits x y).length = 2 * x.length + 2 + y.length := by
  simp [pairBits, encodeChunk_length]
  omega

@[simp]
theorem unpairBits_pairBits (x y : List Bool) : unpairBits (pairBits x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    change unpairBits (true :: b :: pairBits bs y) = (b :: bs, y)
    simp [unpairBits, ih]

theorem pairBits_injective {x₁ y₁ x₂ y₂ : List Bool}
    (h : pairBits x₁ y₁ = pairBits x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have := congrArg unpairBits h
  simpa using this

theorem unpairBits_fst_length_le (z : List Bool) : (unpairBits z).1.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_fst_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest => simp [unpairBits]
  | false :: true :: rest => simp [unpairBits]

theorem unpairBits_snd_length_le (z : List Bool) : (unpairBits z).2.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_snd_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest =>
      simp only [unpairBits, List.length_cons]
      omega
  | false :: true :: rest => simp [unpairBits]

/-- Adaptive polynomial-time bit-accumulation loop: starting from `[]`, perform `steps` iterations,
each time appending the single bit `stepBit (pairBits u acc)` to `acc`. -/
def bitLoop (stepBit : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, u =>
      let acc := bitLoop stepBit k u
      acc ++ [stepBit (pairBits u acc)]

theorem bitLoop_length (stepBit : List Bool → Bool) (steps : ℕ) (u : List Bool) :
    (bitLoop stepBit steps u).length = steps := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    simp [bitLoop, ih]


section BoolStackMacros

private abbrev BoolState := Option Bool × Option Bool

private def evalsTrans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

private lemma update_mkStk_inl {K_H : Type} [DecidableEq K_H] {Γ_H : K_H → Type} {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Function.update (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Function.update S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]
  | inr k' => simp [mkStk, Function.update]

/-- Standard `TM2.Stmt` for draining stack `src`, jumping to `next` (or halting if `none`). -/
private def stmtDrain {K Λ : Type} (src : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.load (fun _ => (none, none)) (.goto fun _ => self))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` reversing stack `src` onto stack `dst`. -/
private def stmtRevMove {K Λ : Type} (src dst : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst (fun v => v.1.getD false)
        (.load (fun _ => (none, none)) (.goto fun _ => self)))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` copying stack `src` (in reverse) onto both `dst1` and `dst2`. -/
private def stmtCopyRev {K Λ : Type} (src dst1 dst2 : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst1 (fun v => v.1.getD false)
        (.push dst2 (fun v => v.1.getD false)
          (.load (fun _ => (none, none)) (.goto fun _ => self))))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` unpairing `unpairBits (S src)` into `dst1` (reversed) and `src` (second component). -/
private def stmtUnpair {K Λ : Type} (src dst1 : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  let exitStmt : TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
    .load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)
  .pop src (fun _ o1 => (o1, none))
    (.branch (fun v => v.1 == some true)
      (.pop src (fun v o2 => (v.1, o2))
        (.branch (fun v => v.2.isSome)
          (.push dst1 (fun v => v.2.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => self)))
          (.push src (fun _ => true) exitStmt)))
      (.branch (fun v => v.1 == some false)
        (.pop src (fun v o2 => (v.1, o2))
          (.branch (fun v => v.2 == some false)
            exitStmt
            (.branch (fun v => v.2 == some true)
              (.push src (fun _ => true) (.push src (fun _ => false) exitStmt))
              (.push src (fun _ => false) exitStmt))))
        exitStmt))

/-- Standard `TM2.Stmt` encoding `srcRev` (reversed) via `encodeChunk` onto `dst`. -/
private def stmtEncodeChunkRev {K Λ : Type} (srcRev dst : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop srcRev (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst (fun v => v.1.getD false)
        (.push dst (fun _ => true)
          (.load (fun _ => (none, none)) (.goto fun _ => self))))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

private lemma stepAux_exit {K Λ : Type} [DecidableEq K] (next : Option Λ)
    (v : BoolState) (S : K → List Bool) :
    TM2.stepAux
      (match next with | some l => .goto (fun _ => l) | none => .halt :
        TM2.Stmt (fun _ : K => Bool) Λ BoolState) v S =
      ⟨next, v, S⟩ := by
  cases next <;> rfl

private def evalsToInTime_drain {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src : K) (self : Λ) (next : Option Λ)
    (hm : m self = stmtDrain src self next) :
    ∀ (xs : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update S src xs⟩
        (some ⟨next, (none, none), Function.update S src []⟩)
        (xs.length + 1)
  | [], S =>
      have hstep : TM2.step m ⟨some self, (none, none), Function.update S src []⟩ =
          some ⟨next, (none, none), Function.update S src []⟩ := by
        simp only [TM2.step, hm, stmtDrain, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, S =>
      have hstep : TM2.step m ⟨some self, (none, none), Function.update S src (b :: xs)⟩ =
          some ⟨some self, (none, none), Function.update S src xs⟩ := by
        simp only [TM2.step, hm, stmtDrain, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Function.update_idem]
      evalsToInTime_step hstep (evalsToInTime_drain m src self next hm xs S)

private def evalsToInTime_revMove {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst : K) (hne : src ≠ dst) (self : Λ) (next : Option Λ)
    (hm : m self = stmtRevMove src dst self next) :
    ∀ (xs acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst acc) src xs⟩
        (some ⟨next, (none, none), Function.update (Function.update S dst (xs.reverse ++ acc)) src []⟩)
        (xs.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) src []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst acc) src []⟩ := by
        simp only [TM2.step, hm, stmtRevMove, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) src (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst (b :: acc)) src xs⟩ := by
        simp only [TM2.step, hm, stmtRevMove, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        rw [Function.update_comm hne, Function.update_idem]
      have hrest := evalsToInTime_revMove m src dst hne self next hm xs (b :: acc) S
      have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_copyRev {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst1 dst2 : K) (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (self : Λ) (next : Option Λ)
    (hm : m self = stmtCopyRev src dst1 dst2 self next) :
    ∀ (xs acc1 acc2 : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none),
          Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src xs⟩
        (some ⟨next, (none, none),
          Function.update (Function.update (Function.update S dst2 (xs.reverse ++ acc2))
            dst1 (xs.reverse ++ acc1)) src []⟩)
        (xs.length + 1)
  | [], acc1, acc2, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src []⟩ =
          some ⟨next, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src []⟩ := by
        simp only [TM2.step, hm, stmtCopyRev, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc1, acc2, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 (b :: acc2))
              dst1 (b :: acc1)) src xs⟩ := by
        simp only [TM2.step, hm, stmtCopyRev, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
          Function.update_of_ne h12.symm]
        congr 1; congr 1
        funext k
        by_cases hk : k = src
        · subst hk; simp [h1, h2]
        · by_cases hk1 : k = dst1
          · subst hk1; simp [h1.symm, h12]
          · by_cases hk2 : k = dst2
            · subst hk2; simp [h2.symm, h12.symm]
            · simp [hk, hk1, hk2]
      have hrest := evalsToInTime_copyRev m src dst1 dst2 h1 h2 h12 self next hm xs (b :: acc1) (b :: acc2) S
      have hrev1 : xs.reverse ++ b :: acc1 = (b :: xs).reverse ++ acc1 := by simp
      have hrev2 : xs.reverse ++ b :: acc2 = (b :: xs).reverse ++ acc2 := by simp
      rw [hrev1, hrev2] at hrest
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_unpair {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst1 : K) (hne : src ≠ dst1) (self : Λ) (next : Option Λ)
    (hm : m self = stmtUnpair src dst1 self next) :
    ∀ (z acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src z⟩
        (some ⟨next, (none, none),
          Function.update (Function.update S dst1 ((unpairBits z).1.reverse ++ acc))
            src (unpairBits z).2⟩)
        ((unpairBits z).1.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src []⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_nil, List.tail_nil, Function.update_idem]
        simp only [show ((none : Option Bool) == some true) = false from rfl,
          show ((none : Option Bool) == some false) = false from rfl, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | [true], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src [true]⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src [true]⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
          Function.update_idem, Option.isSome_none, beq_self_eq_true, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | [false], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src [false]⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src [false]⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl,
          show ((none : Option Bool) == some false) = false from rfl,
          show ((none : Option Bool) == some true) = false from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | false :: false :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: false :: rest)⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src rest⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | false :: true :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: true :: rest)⟩ =
          some ⟨next, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: true :: rest)⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl,
          show ((some true : Option Bool) == some false) = false from rfl,
          show ((some true : Option Bool) == some true) = true from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | true :: b :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (true :: b :: rest)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst1 (b :: acc)) src rest⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, beq_self_eq_true, Option.isSome_some,
          Option.getD_some, cond_true, Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        rw [Function.update_comm hne, Function.update_idem]
      have hrest := evalsToInTime_unpair m src dst1 hne self next hm rest (b :: acc) S
      have hrev : (unpairBits rest).1.reverse ++ b :: acc =
          (unpairBits (true :: b :: rest)).1.reverse ++ acc := by
        simp [unpairBits]
      have hlen : (unpairBits (true :: b :: rest)).1.length + 1 =
          ((unpairBits rest).1.length + 1) + 1 := by
        simp [unpairBits]
      rw [hrev] at hrest
      rw [hlen]
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_encodeChunkRev {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (srcRev dst : K) (hne : srcRev ≠ dst) (self : Λ) (next : Option Λ)
    (hm : m self = stmtEncodeChunkRev srcRev dst self next) :
    ∀ (xs acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst acc) srcRev xs⟩
        (some ⟨next, (none, none),
          Function.update (Function.update S dst (encodeChunk xs.reverse ++ acc)) srcRev []⟩)
        (xs.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) srcRev []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst acc) srcRev []⟩ := by
        simp only [TM2.step, hm, stmtEncodeChunkRev, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa [encodeChunk] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst acc) srcRev (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst (true :: b :: acc)) srcRev xs⟩ := by
        simp only [TM2.step, hm, stmtEncodeChunkRev, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        funext k
        by_cases hk : k = srcRev
        · subst hk; simp [hne]
        · by_cases hkd : k = dst
          · subst hkd; simp [hne.symm]
          · simp [hk, hkd]
      have hrest := evalsToInTime_encodeChunkRev m srcRev dst hne self next hm xs (true :: b :: acc) S
      have henc : encodeChunk xs.reverse ++ true :: b :: acc =
          encodeChunk (b :: xs).reverse ++ acc := by
        simp [encodeChunk, List.flatMap_append]
      rw [henc] at hrest
      exact evalsToInTime_step hstep hrest

end BoolStackMacros

section EncodingBridges

/-- Raw polynomial-time computable function on `List Bool`. -/
def IsRawPolyFun (f : List Bool → List Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id f)

/-- Raw polynomial-time decidable language on `List Bool`. -/
def IsRawPolyLang (L : List Bool → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b => [b]) L)

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_listBool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [bitEncode_listBool_cons]
      simp only [List.length_cons]
      omega

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

/-- `TM2ComputableInPolyTime` expanding raw `l : List Bool` to `bitEncode l`. -/
private noncomputable def rawToBitTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool) bitEncode id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 1 (fun _ => true)
                  (.push 1 (fun v => v.1.getD false)
                    (.push 1 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hexp : ∀ (l acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 l⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 ((bitEncode l).reverse ++ acc)) 0 []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [bitEncode_listBool_nil, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (b :: l)⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (false :: b :: true :: acc)) 0 l⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: b :: true :: acc) S
        have heq : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
    outputsFun := fun l => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun l) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 l⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 (bitEncode l)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hexp l [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 (bitEncode l).reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 (bitEncode l).reverse := by
        funext k; fin_cases k <;> simp
      rw [hmid] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl (bitEncode l).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [bitEncode_listBool_length, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }

/-- `TM2ComputableInPolyTime` decoding `bitEncode l` back to raw `l : List Bool`. -/
private noncomputable def bitToRawTM :
    TM2ComputableInPolyTime bitEncode (id : List Bool → List Bool) id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun _ o => (o, none))
                  (.pop 0 (fun v _ => v)
                    (.push 1 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hdec : ∀ (l acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode l)⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 (l.reverse ++ acc)) 0 []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode ([] : List Bool))⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil,
            Function.update_self, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_idem]
          rfl
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode (b :: l))⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (b :: acc)) 0 (bitEncode l)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_cons,
            Function.update_self, List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (b :: acc) S
        have heq : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun l => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0 (bitEncode l)⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun l) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 l) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hdec l [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 l.reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 l.reverse := by
        funext k; fin_cases k <;> simp
      rw [hmid] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl l.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [bitEncode_listBool_length, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      omega }

/-- `IsPolyTime` on `List Bool → List Bool` is equivalent to `IsRawPolyFun`. -/
theorem isPolyTime_iff_isRawPolyFun (f : List Bool → List Bool) :
    IsPolyTime f ↔ IsRawPolyFun f := by
  constructor
  · rintro ⟨hf⟩
    obtain ⟨h1⟩ := tmComp rawToBitTM hf
    obtain ⟨h2⟩ := tmComp h1 bitToRawTM
    exact ⟨h2⟩
  · rintro ⟨hf⟩
    obtain ⟨h1⟩ := tmComp bitToRawTM hf
    obtain ⟨h2⟩ := tmComp h1 rawToBitTM
    exact ⟨h2⟩

/-- `IsPolyTime` on `List Bool → Bool` is equivalent to `IsRawPolyLang`. -/
theorem isPolyTime_iff_isRawPolyLang (L : List Bool → Bool) :
    IsPolyTime L ↔ IsRawPolyLang L := by
  constructor
  · rintro ⟨hL⟩
    exact tmComp rawToBitTM hL
  · rintro ⟨hL⟩
    exact tmComp bitToRawTM hL


/-- Transcoder from raw `z : List Bool` to `bitEncode (unpairBits z)`. -/
private noncomputable def pairBitsToPairProdTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool × List Bool → List Bool) unpairBits := by
  let tm : FinTM2 :=
    { K := Fin 5
      k₀ := 0
      k₁ := 4
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 =>
            .pop 2 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.push 3 (fun _ => true)
                      (.push 3 (fun v => v.1.getD false)
                        (.push 3 (fun _ => true)
                          (.push 3 (fun _ => false)
                            (.load (fun _ => (none, none)) (.goto fun _ => 2))))))))
                (.push 3 (fun _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 3 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun v => v.1.getD false)
                    (.push 3 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 3)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 4)))
        | 4 => stmtRevMove 3 4 4 none }
  have hencX : ∀ (x acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 x⟩
        (some ⟨some 3, (none, none),
          Function.update (Function.update S 3 ((delimit (bitEncode x)).reverse ++ acc)) 2 []⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 []⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update S 3 (false :: acc)) 2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [delimit_bitEncode_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 (b :: x)⟩ =
            some ⟨some 2, (none, none),
              Function.update (Function.update S 3
                (false :: true :: b :: true :: true :: true :: acc)) 2 x⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: true :: b :: true :: true :: true :: acc) S
        have heq : (delimit (bitEncode x)).reverse ++
              false :: true :: b :: true :: true :: true :: acc =
            (delimit (bitEncode (b :: x))).reverse ++ acc := by
          rw [delimit_bitEncode_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hencY : ∀ (y acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 y⟩
        (some ⟨some 4, (none, none),
          Function.update (Function.update S 3 ((bitEncode y).reverse ++ acc)) 0 []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ =
            some ⟨some 4, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [bitEncode_listBool_nil, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 (b :: y)⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update S 3 (false :: b :: true :: acc)) 0 y⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: b :: true :: acc) S
        have heq : (bitEncode y).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: y)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 13 * Polynomial.X + Polynomial.C 6
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (unpairBits z))) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 4 (bitEncode (x, y))) 3 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm, x, y]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl x.reverse []
        (Function.update (fun _ => []) 0 y)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 2 x) 1 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 3 []) 2 x := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := hencX x [] (Function.update (fun _ => []) 0 y)
      simp only [List.append_nil] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y)
            3 (delimit (bitEncode x)).reverse) 2 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 (delimit (bitEncode x)).reverse) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hp4 := hencY y (delimit (bitEncode x)).reverse (fun _ => [])
      have hm4 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 ((bitEncode y).reverse ++ (delimit (bitEncode x)).reverse)) 0 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 4 [])
            3 (bitEncode (x, y)).reverse := by
        funext k; fin_cases k <;> simp [bitEncode, toEncoding]
      rw [hm4] at hp4
      have hp5 := evalsToInTime_revMove tm.m 3 4 (by decide) 4 none rfl
        (bitEncode (x, y)).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hblen : (bitEncode (x, y)).length = 6 * x.length + 1 + 3 * y.length := by
        change (delimit (bitEncode x) ++ bitEncode y).length = _
        rw [List.length_append, length_delimit, bitEncode_listBool_length, bitEncode_listBool_length]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq, hblen]
      dsimp only [x, y] at hx hy ⊢
      omega }


private theorem isRawPolyFun_prod_to_pairBits {f : List Bool × List Bool → List Bool}
    (hf : IsPolyTime f) : IsRawPolyFun (f ∘ unpairBits) := by
  obtain ⟨mf⟩ := hf
  obtain ⟨h1⟩ := tmComp pairBitsToPairProdTM mf
  obtain ⟨h2⟩ := tmComp h1 bitToRawTM
  exact ⟨h2⟩

end EncodingBridges

section SubroutineCombinators

private lemma initList_stk_eq_update (M : FinTM2) (l : List (M.Γ M.k₀)) :
    (initList M l).stk = Function.update (fun _ => []) M.k₀ l := by
  funext k
  unfold initList
  dsimp only
  by_cases hk : k = M.k₀
  · subst hk; simp
  · simp [hk]

private lemma haltList_stk_eq_update (M : FinTM2) (l : List (M.Γ M.k₁)) :
    (haltList M l).stk = Function.update (fun _ => []) M.k₁ l := by
  funext k
  unfold haltList
  dsimp only
  by_cases hk : k = M.k₁
  · subst hk; simp
  · simp [hk]

/-- Lift a single-label pure-Bool loop (`Λ = Unit`, halting on exit) into the host half of
`(K_H ⊕ M.K, Λ_H ⊕ M.Λ, BoolState × M.σ)`, mapping loop back to `Sum.inl self` and `.halt` to `ret`. -/
private def embedHostLoop {K_H Λ_H : Type} {M : FinTM2} (self : Λ_H) (ret : Option Λ_H) :
    TM2.Stmt (fun _ : K_H => Bool) Unit BoolState →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ)
  | .push k f q => .push (.inl k) (fun s => f s.1) (embedHostLoop self ret q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (embedHostLoop self ret q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (embedHostLoop self ret q)
  | .load f q => .load (fun s => (f s.1, s.2)) (embedHostLoop self ret q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (embedHostLoop self ret q₁) (embedHostLoop self ret q₂)
  | .goto _ => .goto (fun _ => .inl self)
  | .halt => match ret with | some l => .goto (fun _ => .inl l) | none => .halt

private lemma stepAux_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (v_H : BoolState) (v_M : M.σ)
    (S_H : K_H → List Bool) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_H S_H
    TM2.stepAux (embedHostLoop (M := M) self ret q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨r.l.elim (ret.map Sum.inl) (fun _ => some (.inl self)), (r.var, v_M), mkStk r.stk S_M⟩ := by
  induction q generalizing v_H S_H with
  | push k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      erw [update_mkStk_inl]
      exact ih v_H (Function.update S_H k (f v_H :: S_H k))
  | peek k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      exact ih (f v_H (S_H k).head?) S_H
  | pop k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      erw [update_mkStk_inl]
      exact ih (f v_H (S_H k).head?) (Function.update S_H k (S_H k).tail)
  | load f q ih =>
      simp only [embedHostLoop, TM2.stepAux]
      exact ih (f v_H) S_H
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedHostLoop, TM2.stepAux]
      cases f v_H
      · exact ih₂ v_H S_H
      · exact ih₁ v_H S_H
  | goto _ =>
      simp [embedHostLoop, TM2.stepAux]
  | halt =>
      cases ret <;> simp [embedHostLoop, TM2.stepAux]

private lemma iterate_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q_pure : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (m_host : Λ_H ⊕ M.Λ →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ))
    (hm : m_host (.inl self) = embedHostLoop (M := M) self ret q_pure)
    (v_M : M.σ) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ (steps : ℕ) (v_H v_H' : BoolState) (S_H S_H' : K_H → List Bool),
      (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps] (some ⟨some (), v_H, S_H⟩) =
        some ⟨none, v_H', S_H'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨ret.map Sum.inl, (v_H', v_M), mkStk S_H' S_M⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro v_H v_H' S_H S_H' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro v_H v_H' S_H S_H' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps]
        (TM2.step (fun _ : Unit => q_pure) ⟨some (), v_H, S_H⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hPstep : TM2.step (fun _ : Unit => q_pure) ⟨some (), v_H, S_H⟩ =
          some (TM2.stepAux q_pure v_H S_H) := rfl
      have hHstep : TM2.step m_host ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedHostLoop (M := M) self ret q_pure) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hPstep] at h
      rw [hHstep, stepAux_embedHostLoop]
      rcases hr : TM2.stepAux q_pure v_H S_H with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps']
                (TM2.step (fun _ : Unit => q_pure) ⟨none, rv, rs⟩) = _ at h
              have hnone : TM2.step (fun _ : Unit => q_pure) ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some u =>
          cases u
          exact ih rv v_H' rs S_H' h

private def evalsToInTime_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q_pure : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (m_host : Λ_H ⊕ M.Λ →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ))
    (hm : m_host (.inl self) = embedHostLoop (M := M) self ret q_pure)
    (v_M : M.σ) (S_M : ∀ k : M.K, List (M.Γ k))
    {v_H v_H' : BoolState} {S_H S_H' : K_H → List Bool} {t : ℕ}
    (h : EvalsToInTime (TM2.step (fun _ : Unit => q_pure))
      ⟨some (), v_H, S_H⟩ (some ⟨none, v_H', S_H'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨ret.map Sum.inl, (v_H', v_M), mkStk S_H' S_M⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_embedHostLoop self ret q_pure m_host hm v_M S_M h.steps v_H v_H' S_H S_H' h.evals_in_steps
  steps_le_m := h.steps_le_m

/-- **Combinator 1 (`raw_onSnd_fun`):**
If `f : List Bool → List Bool` is raw polynomial-time computable, then so is
`fun z => pairBits (unpairBits z).1 (f (unpairBits z).2)`. -/
theorem raw_onSnd_fun {f : List Bool → List Bool} (hf : IsRawPolyFun f) :
    IsRawPolyFun (fun z => pairBits (unpairBits z).1 (f (unpairBits z).2)) := by
  obtain ⟨h⟩ := hf
  let M : FinTM2 := h.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  -- Host stacks: 0 = inp, 1 = xRev, 2 = scr, 3 = out.
  -- Host labels: 0 = unpair, 1 = revToScr, 2 = loadM, 3 = afterM, 4 = revMOut, 5 = prepPair, 6 = encX.
  let tm : FinTM2 :=
    { K := Fin 4 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 3
      Γ := Sum.elim (fun _ : Fin 4 => Bool) M.Γ
      Λ := Fin 7 ⊕ M.Λ
      main := .inl 0
      σ := BoolState × M.σ
      initialState := ((none, none), M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr lm => embedStmt (Γ_H := fun _ : Fin 4 => Bool) (fun _ => (3 : Fin 7)) (M.m lm)
        | .inl 0 => embedHostLoop (M := M) 0 (some 1) (stmtUnpair 0 1 () none)
        | .inl 1 => embedHostLoop (M := M) 1 (some 2) (stmtRevMove 0 2 () none)
        | .inl 2 =>
            .pop (Sum.inl 2) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inr M.main)))
        | .inl 3 =>
            .pop (Sum.inr M.k₁) (fun s o => ((o.map h.outputAlphabet, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 2) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 => embedHostLoop (M := M) 4 (some 5) (stmtRevMove 2 3 () none)
        | .inl 5 =>
            .push (Sum.inl 3) (fun _ => false)
              (.push (Sum.inl 3) (fun _ => false)
                (.goto fun _ => .inl 6))
        | .inl 6 => embedHostLoop (M := M) 6 none (stmtEncodeChunkRev 1 3 () none) }
  have hload : ∀ (xs acc : List Bool) (S_H : Fin 4 → List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 xs)
            (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 [])
            (Function.update (fun _ => []) M.k₀ ((xs.reverse ++ acc).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 [])
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 [])
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_nil, Option.isSome_none, cond_false,
            List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          simp only [Function.update_idem]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 (b :: xs))
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 xs)
                (Function.update (fun _ => []) M.k₀ ((b :: acc).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_cons, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inr]
          simp only [Function.update_idem, mkStk, Function.update_self, List.map_cons]
        have hrest := ih (b :: acc) S_H
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hunload : ∀ (xs acc : List Bool) (S_H : Fin 4 → List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 acc)
            (Function.update (fun _ => []) M.k₁ (xs.map h.outputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc)
                (Function.update (fun _ => []) M.k₁ ([].map h.outputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [List.map_nil, Function.update_self, List.head?_nil, Option.map_none,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inr]
          simp only [Function.update_eq_self]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc)
                (Function.update (fun _ => []) M.k₁ ((b :: xs).map h.outputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 (b :: acc))
                (Function.update (fun _ => []) M.k₁ (xs.map h.outputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [List.map_cons, Function.update_self, List.head?_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl]
          simp [Function.update_idem, mkStk]
        have hrest := ih (b :: acc) S_H
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 7 + h.time + Polynomial.C 2 * tmOutputPoly h
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (Sum.inl 0), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 1 []) 0 z) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits x (f y))) =
          ⟨none, ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (pairBits x (f y))) 1 [])
              (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      -- Phase 1: unpair z -> xRev = x.reverse, inp = y
      have hp1 := evalsToInTime_embedHostLoop (M := M) (0 : Fin 7) (some 1)
        (stmtUnpair 0 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_unpair (fun _ : Unit => stmtUnpair 0 1 () none) 0 1 (by decide) () none rfl
          z [] (fun _ => []))
      simp only [List.append_nil, Option.map_some] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 []) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      -- Phase 2: revMove inp -> scr (scr = y.reverse)
      have hp2 := evalsToInTime_embedHostLoop (M := M) (1 : Fin 7) (some 2)
        (stmtRevMove 0 2 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 0 2 () none) 0 2 (by decide) () none rfl
          y [] (Function.update (fun _ => []) 1 x.reverse))
      simp only [List.append_nil, Option.map_some] at hp2
      have hm2 : mkStk (Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 y.reverse) 0 [])
            (fun _ => [] : ∀ k : M.K, List (M.Γ k)) =
          mkStk (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 y.reverse)
            (Function.update (fun _ => []) M.k₀ ([].map h.inputAlphabet.invFun)) := by
        congr 1
        · funext k; fin_cases k <;> simp
        · simp
      rw [hm2] at hp2
      -- Phase 3: loadM scr -> M.k₀
      have hp3 := hload y.reverse [] (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hm3 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 [] =
          Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      -- Phase 4: run embedded M
      have hMraw := h.outputsFun y
      have hp4 := evalsToInTime_embed (Γ_H := fun _ : Fin 4 => Bool) (M := M)
        (fun _ => (3 : Fin 7)) tm.m (fun _ => rfl) (none, none)
        (Function.update (fun _ => []) 1 x.reverse) hMraw
      change EvalsToInTime tm.step
        ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (Function.update (fun _ => []) 1 x.reverse)
            (initList M (List.map h.inputAlphabet.invFun y)).stk⟩
        (some ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (Function.update (fun _ => []) 1 x.reverse)
            (haltList M (List.map h.outputAlphabet.invFun (f y))).stk⟩)
        (h.time.eval y.length) at hp4
      rw [initList_stk_eq_update] at hp4
      have hm4 : mkStk (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse)
            (haltList M (List.map h.outputAlphabet.invFun (f y))).stk =
          mkStk (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 [])
            (Function.update (fun _ => []) M.k₁ ((f y).map h.outputAlphabet.invFun)) := by
        congr 1
        · funext k; fin_cases k <;> simp
        · exact haltList_stk_eq_update M _
      rw [hm4] at hp4
      -- Phase 5: unload M.k₁ -> scr (scr = (f y).reverse)
      have hp5 := hunload (f y) [] (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.append_nil] at hp5
      have hm5 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 (f y).reverse =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 3 []) 2 (f y).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm5] at hp5
      -- Phase 6: revMove scr -> out (out = f y)
      have hp6 := evalsToInTime_embedHostLoop (M := M) (4 : Fin 7) (some 5)
        (stmtRevMove 2 3 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 2 3 () none) 2 3 (by decide) () none rfl
          (f y).reverse [] (Function.update (fun _ => []) 1 x.reverse))
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Option.map_some] at hp6
      have hm6 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 3 (f y)) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 (f y)) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm6] at hp6
      -- Phase 7: prepPair (push false, false onto out)
      have hstep7 : tm.step
          ⟨some (Sum.inl 5), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (f y)) 1 x.reverse) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 6), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (false :: false :: f y)) 1 x.reverse) (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
        dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
        congr 1; congr 1
        erw [update_mkStk_inl, update_mkStk_inl]
        congr 1
        funext k; fin_cases k <;> simp [mkStk]
      have hp7 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hstep7 (EvalsToInTime.refl _ _)
      -- Phase 8: encodeChunkRev xRev -> out (out = pairBits x (f y))
      have hp8 := evalsToInTime_embedHostLoop (M := M) (6 : Fin 7) none
        (stmtEncodeChunkRev 1 3 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_encodeChunkRev (fun _ : Unit => stmtEncodeChunkRev 1 3 () none)
          1 3 (by decide) () none rfl x.reverse (false :: false :: f y) (fun _ => []))
      simp only [List.reverse_reverse, List.length_reverse, Option.map_none] at hp8
      have hpair_eq : encodeChunk x ++ false :: false :: f y = pairBits x (f y) := by
        simp [pairBits, List.append_assoc]
      rw [hpair_eq] at hp8
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
        (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hty : h.time.eval y.length ≤ h.time.eval z.length := poly_eval_mono h.time hy
      have hfy : (f y).length ≤ (tmOutputPoly h).eval z.length :=
        le_trans (tmOutputLengthLe h y) (poly_eval_mono (tmOutputPoly h) hy)
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq]
      dsimp only [x, y] at hx hy hty hfy ⊢
      omega }⟩

/-- **Combinator 2 (`raw_bitLoop_fun`):**
If `stepBit : List Bool → Bool` is a raw polynomial-time predicate, then
`fun z => bitLoop stepBit (unpairBits z).2.length (unpairBits z).1`
is a raw polynomial-time function. -/
theorem raw_bitLoop_fun {stepBit : List Bool → Bool} (hStep : IsRawPolyLang stepBit) :
    IsRawPolyFun (fun z => bitLoop stepBit (unpairBits z).2.length (unpairBits z).1) := by
  obtain ⟨h⟩ := hStep
  let M : FinTM2 := h.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  -- Host stacks (Fin 6): 0 = inp/rem, 1 = uRev, 2 = uTmp, 3 = accRev, 4 = scr, 5 = out.
  -- Host labels (Fin 10):
  --   0 = unpair (0 -> 1, goto 1)
  --   1 = loopCheck (pop 0: some -> 2, none -> 8)
  --   2 = copyAccToM (pop 3 -> push 4 and push M.k₀; empty -> 3)
  --   3 = restoreAcc (pop 4 -> push 3; empty -> push false, false to M.k₀, goto 4)
  --   4 = copyUToM (pop 1 -> push 2 and push b, true to M.k₀; empty -> 5)
  --   5 = restoreU (pop 2 -> push 1; empty -> goto .inr M.main)
  --   6 = afterM (pop M.k₁ -> push b to 3, goto 1)
  --   7 = unused? No, 8 labels total (Fin 9): 7 = drainU (1 -> none, goto 8), 8 = revAcc (3 -> 5, halt)
  let tm : FinTM2 :=
    { K := Fin 6 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 5
      Γ := Sum.elim (fun _ : Fin 6 => Bool) M.Γ
      Λ := Fin 9 ⊕ M.Λ
      main := .inl 0
      σ := BoolState × M.σ
      initialState := ((none, none), M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr lm => embedStmt (Γ_H := fun _ : Fin 6 => Bool) (fun _ => (6 : Fin 9)) (M.m lm)
        | .inl 0 => embedHostLoop (M := M) 0 (some 1) (stmtUnpair 0 1 () none)
        | .inl 1 =>
            .pop (Sum.inl 0) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 7)))
        | .inl 2 =>
            .pop (Sum.inl 3) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 4) (fun s => s.1.1.getD false)
                  (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                    (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2))))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
        | .inl 3 =>
            .pop (Sum.inl 4) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 3) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
                (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun false)
                  (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun false)
                    (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))))
        | .inl 4 =>
            .pop (Sum.inl 1) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 2) (fun s => s.1.1.getD false)
                  (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                    (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun true)
                      (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 5)))
        | .inl 5 =>
            .pop (Sum.inl 2) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 1) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 5)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inr M.main)))
        | .inl 6 =>
            .pop (Sum.inr M.k₁) (fun s o => ((o.map h.outputAlphabet, none), s.2))
              (.push (Sum.inl 3) (fun s => s.1.1.getD false)
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 1)))
        | .inl 7 => embedHostLoop (M := M) 7 (some 8) (stmtDrain 1 () none)
        | .inl 8 => embedHostLoop (M := M) 8 none (stmtRevMove 3 5 () none) }
  let mkH (s0 s1 s2 s3 s4 s5 : List Bool) : Fin 6 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5
  have hcopyAcc : ∀ (xs accM : List Bool) (rem uRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] xs accM [])
            (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] [] (xs.reverse ++ accM) [])
            (Function.update (fun _ => []) M.k₀ ((xs.reverse ++ accM).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro accM rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] [] accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] [] accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro accM rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] (b :: xs) accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] xs (b :: accM) [])
                (Function.update (fun _ => []) M.k₀ ((b :: accM).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp [mkStk]
          · simp [mkStk, Function.update_idem, List.map_cons]
        have hrest := ih (b :: accM) rem uRev
        have hrev : xs.reverse ++ b :: accM = (b :: xs).reverse ++ accM := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestAcc : ∀ (xs accR mL : List Bool) (rem uRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] accR xs [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] (xs.reverse ++ accR) [] [])
            (Function.update (fun _ => []) M.k₀ ((false :: false :: mL).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro accR mL rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR [] [])
                (Function.update (fun _ => []) M.k₀ ((false :: false :: mL).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inr, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp
          · simp [mkStk, Function.update_idem, List.map_cons]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro accR mL rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR (b :: xs) [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] (b :: accR) xs [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp [mkStk]
        have hrest := ih (b :: accR) mL rem uRev
        have hrev : xs.reverse ++ b :: accR = (b :: xs).reverse ++ accR := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyU : ∀ (xs tmp mL : List Bool) (rem accR : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (mkH rem xs tmp accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 5), ((none, none), M.initialState),
          mkStk (mkH rem [] (xs.reverse ++ tmp) accR [] [])
            (Function.update (fun _ => []) M.k₀ ((encodeChunk xs.reverse ++ mL).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro tmp mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem [] tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem [] tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append, show encodeChunk [] = [] from rfl, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro tmp mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem (b :: xs) tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem xs (b :: tmp) accR [] [])
                (Function.update (fun _ => []) M.k₀ ((true :: b :: mL).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl, update_mkStk_inr, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp [mkStk]
          · simp [mkStk, Function.update_idem, List.map_cons]
        have hrest := ih (b :: tmp) (true :: b :: mL) rem accR
        have hrev : xs.reverse ++ b :: tmp = (b :: xs).reverse ++ tmp := by simp
        have henc : encodeChunk xs.reverse ++ true :: b :: mL =
            encodeChunk (b :: xs).reverse ++ mL := by
          simp [encodeChunk, List.flatMap_append]
        rw [hrev, henc] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestU : ∀ (xs uR mL : List Bool) (rem accR : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 5), ((none, none), M.initialState),
          mkStk (mkH rem uR xs accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (mkH rem (xs.reverse ++ uR) [] accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro uR mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem uR [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
              mkStk (mkH rem uR [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro uR mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem uR (b :: xs) accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem (b :: uR) xs accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp [mkStk]
        have hrest := ih (b :: uR) mL rem accR
        have hrev : xs.reverse ++ b :: uR = (b :: xs).reverse ++ uR := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  -- One full loop iteration advancing `bitLoop stepBit k u` to `bitLoop stepBit (k + 1) u`:
  have honeIter : ∀ (b : Bool) (rem u : List Bool) (k : ℕ),
      let acc := bitLoop stepBit k u
      EvalsToInTime tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH (b :: rem) u.reverse [] acc.reverse [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit (k + 1) u).reverse [] []) (fun _ => [])⟩)
        (2 * k + 2 * u.length + 6 + h.time.eval (2 * u.length + 2 + k)) := by
    intro b rem u k acc
    -- Step 1: pop b from rem, go to 2
    have hs1 : tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH (b :: rem) u.reverse [] acc.reverse [] []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] acc.reverse [] [])
            (Function.update (fun _ => []) M.k₀ ([].map h.inputAlphabet.invFun))⟩ := by
      change some (TM2.stepAux (tm.m (Sum.inl 1)) _ _) = _
      dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
      simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
      congr 1; congr 1
      erw [update_mkStk_inl]
      congr 1
      · funext j; fin_cases j <;> simp
      · simp
    have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs1 (EvalsToInTime.refl _ _)
    -- Step 2: copyAccToM
    have hp2 := hcopyAcc acc.reverse [] rem u.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
    -- Step 3: restoreAcc + push false, false
    have hp3 := hrestAcc acc [] acc rem u.reverse
    simp only [List.append_nil] at hp3
    -- Step 4: copyUToM
    have hp4 := hcopyU u.reverse [] (false :: false :: acc) rem acc.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
    have hpairEq : encodeChunk u ++ false :: false :: acc = pairBits u acc := by
      simp [pairBits, List.append_assoc]
    rw [hpairEq] at hp4
    -- Step 5: restoreU -> .inr M.main
    have hp5 := hrestU u [] (pairBits u acc) rem acc.reverse
    simp only [List.append_nil] at hp5
    -- Step 6: run M on pairBits u acc
    have hMraw := h.outputsFun (pairBits u acc)
    have hp6 := evalsToInTime_embed (Γ_H := fun _ : Fin 6 => Bool) (M := M)
      (fun _ => (6 : Fin 9)) tm.m (fun _ => rfl) (none, none)
      (mkH rem u.reverse [] acc.reverse [] []) hMraw
    change EvalsToInTime tm.step
      ⟨some (Sum.inr M.main), ((none, none), M.initialState),
        mkStk (mkH rem u.reverse [] acc.reverse [] [])
          (initList M (List.map h.inputAlphabet.invFun (pairBits u acc))).stk⟩
      (some ⟨some (Sum.inl 6), ((none, none), M.initialState),
        mkStk (mkH rem u.reverse [] acc.reverse [] [])
          (haltList M (List.map h.outputAlphabet.invFun [stepBit (pairBits u acc)])).stk⟩)
      (h.time.eval (pairBits u acc).length) at hp6
    rw [initList_stk_eq_update, haltList_stk_eq_update] at hp6
    -- Step 7: afterM pops M.k₁ and pushes onto accRev
    have hs7 : tm.step
        ⟨some (Sum.inl 6), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] acc.reverse [] [])
            (Function.update (fun _ => []) M.k₁
              (List.map h.outputAlphabet.invFun [stepBit (pairBits u acc)]))⟩ =
        some ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit (k + 1) u).reverse [] [])
            (fun _ => [])⟩ := by
      change some (TM2.stepAux (tm.m (Sum.inl 6)) _ _) = _
      dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
      simp only [List.map_cons, List.map_nil, Function.update_self, List.head?_cons,
        Option.map_some, Option.getD_some, List.tail_cons]
      congr 1; congr 1
      erw [update_mkStk_inr, update_mkStk_inl]
      congr 1
      · funext j; fin_cases j <;> simp [mkStk, bitLoop, acc]
      · simp [Function.update_idem]
    have hp7 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs7 (EvalsToInTime.refl _ _)
    have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
      (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7
    refine evalsToInTime_mono hchain ?_
    have haccLen : acc.length = k := bitLoop_length stepBit k u
    have hpairLen : (pairBits u acc).length = 2 * u.length + 2 + k := by
      rw [pairBits_length, haccLen]
    simp only [haccLen, hpairLen]
    omega
  -- Inductive loop over `rem` with uniform per-iteration bound `B`:
  have hloop : ∀ (rem u : List Bool) (k N : ℕ),
      k + rem.length ≤ N →
      EvalsToInTime tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl 7), ((none, none), M.initialState),
          mkStk (mkH [] u.reverse [] (bitLoop stepBit (k + rem.length) u).reverse [] []) (fun _ => [])⟩)
        (rem.length * (2 * N + 2 * u.length + 6 + h.time.eval (2 * u.length + 2 + N)) + 1) := by
    intro rem
    induction rem with
    | nil =>
        intro u k N _
        have hs : tm.step
            ⟨some (Sum.inl 1), ((none, none), M.initialState),
              mkStk (mkH [] u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl 7), ((none, none), M.initialState),
              mkStk (mkH [] u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext j; fin_cases j <;> simp
        rw [List.length_nil, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rem ih =>
        intro u k N hle
        have hstep := honeIter b rem u k
        have hrest := ih u (k + 1) N (by simp at hle; omega)
        have hchain := evalsTrans hstep hrest
        have hkEq : k + 1 + rem.length = k + (b :: rem).length := by simp; omega
        rw [hkEq] at hchain
        refine evalsToInTime_mono hchain ?_
        have hkLe : k ≤ N := by simp at hle; omega
        have htm : h.time.eval (2 * u.length + 2 + k) ≤ h.time.eval (2 * u.length + 2 + N) :=
          poly_eval_mono h.time (by omega)
        rw [List.length_cons, Nat.add_mul, one_mul]
        omega
  let timeSub : Polynomial ℕ := h.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
  let T : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 6 + timeSub) +
      Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun z => by
      let u := (unpairBits z).1
      let rem := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (Sum.inl 0), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 1 []) 0 z) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitLoop stepBit rem.length u)) =
          ⟨none, ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 5 (bitLoop stepBit rem.length u)) 3 [])
              (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      -- Phase 1: unpair z -> uRev = u.reverse, inp = rem
      have hp1 := evalsToInTime_embedHostLoop (M := M) (0 : Fin 9) (some 1)
        (stmtUnpair 0 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_unpair (fun _ : Unit => stmtUnpair 0 1 () none) 0 1 (by decide) () none rfl
          z [] (fun _ => []))
      simp only [List.append_nil, Option.map_some] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 1 u.reverse) 0 rem =
          mkH rem u.reverse [] (bitLoop stepBit 0 u).reverse [] [] := by
        funext k; fin_cases k <;> simp [mkH, bitLoop]
      rw [hm1] at hp1
      -- Phase 2: run loop
      have hp2 := hloop rem u 0 rem.length (by omega)
      simp only [Nat.zero_add] at hp2
      have hm2 : mkH [] u.reverse [] (bitLoop stepBit rem.length u).reverse [] [] =
          Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 3
            (bitLoop stepBit rem.length u).reverse) 1 u.reverse := by
        funext k; fin_cases k <;> simp [mkH]
      rw [hm2] at hp2
      -- Phase 3: drain uRev
      have hp3 := evalsToInTime_embedHostLoop (M := M) (7 : Fin 9) (some 8)
        (stmtDrain 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_drain (fun _ : Unit => stmtDrain 1 () none) 1 () none rfl
          u.reverse (Function.update (fun _ => []) 3 (bitLoop stepBit rem.length u).reverse))
      simp only [List.length_reverse, Option.map_some] at hp3
      have hm3 : Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 3
            (bitLoop stepBit rem.length u).reverse) 1 [] =
          Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 5 []) 3
            (bitLoop stepBit rem.length u).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      -- Phase 4: revMove accRev -> out
      have hp4 := evalsToInTime_embedHostLoop (M := M) (8 : Fin 9) none
        (stmtRevMove 3 5 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 3 5 () none) 3 5 (by decide) () none rfl
          (bitLoop stepBit rem.length u).reverse [] (fun _ => []))
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Option.map_none] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hu : u.length ≤ z.length := unpairBits_fst_length_le z
      have hrem : rem.length ≤ z.length := unpairBits_snd_length_le z
      have hbl : (bitLoop stepBit rem.length u).length = rem.length :=
        bitLoop_length stepBit rem.length u
      have htSub : h.time.eval (2 * u.length + 2 + rem.length) ≤ timeSub.eval z.length := by
        dsimp only [timeSub]
        rw [Polynomial.eval_comp]
        have hlin : (Polynomial.C 3 * Polynomial.X + Polynomial.C 2).eval z.length =
            3 * z.length + 2 := by
          simp [Polynomial.eval_add, Polynomial.eval_mul]
        rw [hlin]
        exact poly_eval_mono h.time (by omega)
      have hmul : rem.length * (2 * rem.length + 2 * u.length + 6 +
            h.time.eval (2 * u.length + 2 + rem.length)) ≤
          z.length * (4 * z.length + 6 + timeSub.eval z.length) := by
        refine Nat.mul_le_mul hrem ?_
        omega
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq, hbl]
      dsimp only [u, rem] at hu hrem hmul ⊢
      omega }⟩

end SubroutineCombinators

theorem isRawPolyFun_id : IsRawPolyFun id :=
  ⟨Turing.idComputableInPolyTime (id : List Bool → List Bool)⟩

theorem isRawPolyFun_comp {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) : IsRawPolyFun (f ∘ g) := by
  obtain ⟨mf⟩ := hf; obtain ⟨mg⟩ := hg
  exact tmComp mg mf

theorem isRawPolyLang_comp {L : List Bool → Bool} {f : List Bool → List Bool}
    (hL : IsRawPolyLang L) (hf : IsRawPolyFun f) : IsRawPolyLang (L ∘ f) := by
  obtain ⟨mL⟩ := hL; obtain ⟨mf⟩ := hf
  exact tmComp mf mL

theorem isRawPolyLang_to_fun {L : List Bool → Bool} (hL : IsRawPolyLang L) :
    IsRawPolyFun (fun x => [L x]) := by
  obtain ⟨m⟩ := hL
  exact ⟨{
    tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    time := m.time
    outputsFun := m.outputsFun }⟩

theorem isRawPolyLang_const (b : Bool) : IsRawPolyLang (fun _ => b) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtDrain () 0 (some 1)
        | 1 => .push () (fun _ => b) .halt }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨some 0, (none, none), Function.update (fun _ => []) () x⟩ := by
        unfold initList; congr 1; funext k; cases k; simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [b]) =
          ⟨none, (none, none), Function.update (fun _ => []) () [b]⟩ := rfl
      have hp1 := evalsToInTime_drain tm.m () 0 (some 1) rfl x (fun _ => [])
      have hs2 : tm.step ⟨some 1, (none, none), Function.update (fun _ => []) () []⟩ =
          some ⟨none, (none, none), Function.update (fun _ => []) () [b]⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self, Function.update_idem]
        rfl
      have hp2 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs2 (EvalsToInTime.refl _ _)
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp [Polynomial.eval_add] }⟩

theorem isRawPolyFun_fst_unpair : IsRawPolyFun (fun z => (unpairBits z).1) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtDrain 0 1 (some 2)
        | 2 => stmtRevMove 1 2 2 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 x) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := evalsToInTime_drain tm.m 0 1 (some 2) rfl y (Function.update (fun _ => []) 1 x.reverse)
      have hm2 : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 x.reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 2 (by decide) 2 none rfl x.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hchain := evalsTrans (evalsTrans hp1 hp2) hp3
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- Second projection of `unpairBits` is raw polynomial-time. -/
theorem isRawPolyFun_snd_unpair : IsRawPolyFun (fun z => (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtDrain 1 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun y) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 0 y) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 0 y) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_drain tm.m 1 1 none rfl x.reverse (Function.update (fun _ => []) 0 y)
      simp only [List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x] at hx ⊢
      omega }⟩

/-- Diagonal pairing `fun z => pairBits z z` is raw polynomial-time. -/
theorem isRawPolyFun_dup : IsRawPolyFun (fun z => pairBits z z) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtCopyRev 0 1 2 0 (some 1)
        | 1 => stmtRevMove 2 3 1 (some 2)
        | 2 => .push 3 (fun _ => false) (.push 3 (fun _ => false) (.goto fun _ => 3))
        | 3 => stmtEncodeChunkRev 1 3 3 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none),
            Function.update (Function.update (Function.update (fun _ => []) 2 []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits z z)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 3 (pairBits z z)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_copyRev tm.m 0 1 2 (by decide) (by decide) (by decide) 0 (some 1) rfl
        z [] [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 z.reverse) 1 z.reverse) 0 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 z.reverse) 3 []) 2 z.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 2 3 (by decide) 1 (some 2) rfl z.reverse []
        (Function.update (fun _ => []) 1 z.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 z.reverse) 3 z) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 z) 1 z.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hs3 : tm.step
          ⟨some 2, (none, none),
            Function.update (Function.update (fun _ => []) 3 z) 1 z.reverse⟩ =
          some ⟨some 3, (none, none),
            Function.update (Function.update (fun _ => []) 3 (false :: false :: z)) 1 z.reverse⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        congr 1; congr 1
        funext k; fin_cases k <;> simp
      have hp3 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs3 (EvalsToInTime.refl _ _)
      have hp4 := evalsToInTime_encodeChunkRev tm.m 1 3 (by decide) 3 none rfl z.reverse
        (false :: false :: z) (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp4
      have hpair : encodeChunk z ++ false :: false :: z = pairBits z z := by
        simp [pairBits, List.append_assoc]
      rw [hpair] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }⟩

/-- Swapping `pairBits` components is raw polynomial-time. -/
theorem isRawPolyFun_swap : IsRawPolyFun (fun z => pairBits (unpairBits z).2 (unpairBits z).1) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 0 2 1 (some 2)
        | 2 => stmtRevMove 1 3 2 (some 3)
        | 3 => .push 3 (fun _ => false) (.push 3 (fun _ => false) (.goto fun _ => 4))
        | 4 => stmtEncodeChunkRev 2 3 4 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits y x)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 3 (pairBits y x)) 2 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 x.reverse) 2 []) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 0 2 (by decide) 1 (some 2) rfl y []
        (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.append_nil] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 x.reverse) 2 y.reverse) 0 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 y.reverse) 3 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 3 (by decide) 2 (some 3) rfl x.reverse []
        (Function.update (fun _ => []) 2 y.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 y.reverse) 3 x) 1 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 x) 2 y.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hs4 : tm.step
          ⟨some 3, (none, none),
            Function.update (Function.update (fun _ => []) 3 x) 2 y.reverse⟩ =
          some ⟨some 4, (none, none),
            Function.update (Function.update (fun _ => []) 3 (false :: false :: x)) 2 y.reverse⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        congr 1; congr 1
        funext k; fin_cases k <;> simp
      have hp4 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs4 (EvalsToInTime.refl _ _)
      have hp5 := evalsToInTime_encodeChunkRev tm.m 2 3 (by decide) 4 none rfl y.reverse
        (false :: false :: x) (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp5
      have hpair : encodeChunk y ++ false :: false :: x = pairBits y x := by
        simp [pairBits, List.append_assoc]
      rw [hpair] at hp5
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- **Cartesian pairing combinator:** `pairBits (f z) (g z)` is raw polynomial-time whenever `f, g` are. -/
theorem isRawPolyFun_pair {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => pairBits (f z) (g z)) := by
  have h1 : IsRawPolyFun ((fun p => pairBits (unpairBits p).1 (g (unpairBits p).2)) ∘
      (fun z => pairBits z z)) :=
    isRawPolyFun_comp (raw_onSnd_fun hg) isRawPolyFun_dup
  have h2 := isRawPolyFun_comp isRawPolyFun_swap h1
  have h3 := isRawPolyFun_comp (raw_onSnd_fun hf) h2
  have h4 := isRawPolyFun_comp isRawPolyFun_swap h3
  have hEq :
      ((fun p => pairBits (unpairBits p).2 (unpairBits p).1) ∘
        ((fun p => pairBits (unpairBits p).1 (f (unpairBits p).2)) ∘
          ((fun p => pairBits (unpairBits p).2 (unpairBits p).1) ∘
            ((fun p => pairBits (unpairBits p).1 (g (unpairBits p).2)) ∘
              (fun z => pairBits z z))))) =
      fun z => pairBits (f z) (g z) := by
    funext z; simp
  rwa [hEq] at h4

/-- Unpairing and appending `(unpairBits z).1 ++ (unpairBits z).2` is raw polynomial-time. -/
theorem isRawPolyFun_append_unpair : IsRawPolyFun (fun z => (unpairBits z).1 ++ (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 0 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (x ++ y)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 0 (x ++ y)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 0 y) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 0 (by decide) 1 none rfl x.reverse y (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x] at hx ⊢
      omega }⟩

theorem isRawPolyFun_append {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => f z ++ g z) := by
  have h := isRawPolyFun_comp isRawPolyFun_append_unpair (isRawPolyFun_pair hf hg)
  have hEq : ((fun z => (unpairBits z).1 ++ (unpairBits z).2) ∘ (fun z => pairBits (f z) (g z))) =
      fun z => f z ++ g z := by
    funext z; simp
  rwa [hEq] at h

private theorem isRawPolyFun_congr {f g : List Bool → List Bool} (hf : IsRawPolyFun f)
    (h : ∀ x, f x = g x) : IsRawPolyFun g := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem isRawPolyLang_congr {L₁ L₂ : List Bool → Bool} (h₁ : IsRawPolyLang L₁)
    (h : ∀ x, L₁ x = L₂ x) : IsRawPolyLang L₂ := by
  rwa [show L₂ = L₁ from funext fun x => (h x).symm]

private theorem isRawPolyLang_not {L : List Bool → Bool} (hL : IsRawPolyLang L) :
    IsRawPolyLang (fun x => !(L x)) := by
  obtain ⟨m⟩ := hL
  refine ⟨{
    tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet.trans Equiv.boolNot
    time := m.time
    outputsFun := fun x => by
      simpa [Equiv.trans_apply, Equiv.boolNot] using m.outputsFun x }⟩

private lemma bitLoop_eq_iterate (D : List Bool → Bool) (pin : List Bool × List Bool → List Bool)
    (x : List Bool) (k : ℕ) :
    bitLoop (fun s => !(D (pin ((unpairBits s).1, (unpairBits s).2 ++ [false])))) k x =
      (fun w : List Bool => w ++ [!(D (pin (x, w ++ [false])))])^[k] [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [bitLoop, unpairBits_pairBits, ih]

private theorem proof_H3 : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H3 := by
  intro D pin hD hpin
  let stepBit : List Bool → Bool :=
    fun s => !(D (pin ((unpairBits s).1, (unpairBits s).2 ++ [false])))
  have hD_raw : IsRawPolyLang D := (isPolyTime_iff_isRawPolyLang D).mp hD
  have hpin_raw : IsRawPolyFun (pin ∘ unpairBits) := isRawPolyFun_prod_to_pairBits hpin
  have harg : IsRawPolyFun (fun s => pairBits (unpairBits s).1 ((unpairBits s).2 ++ [false])) :=
    isRawPolyFun_pair isRawPolyFun_fst_unpair
      (isRawPolyFun_append isRawPolyFun_snd_unpair
        (isRawPolyLang_to_fun (isRawPolyLang_const false)))
  have hDpin : IsRawPolyLang (fun s => D (pin ((unpairBits s).1, (unpairBits s).2 ++ [false]))) :=
    isRawPolyLang_congr (isRawPolyLang_comp hD_raw (isRawPolyFun_comp hpin_raw harg))
      (fun s => by simp)
  have hstepBit : IsRawPolyLang stepBit := isRawPolyLang_not hDpin
  have hpairX : IsRawPolyFun (fun x => pairBits x (x ++ [false])) :=
    isRawPolyFun_pair isRawPolyFun_id
      (isRawPolyFun_append isRawPolyFun_id
        (isRawPolyLang_to_fun (isRawPolyLang_const false)))
  have htarget_raw : IsRawPolyFun (fun x : List Bool =>
      let step := fun w : List Bool => w ++ [!(D (pin (x, w ++ [false])))]
      step^[x.length + 1] []) :=
    isRawPolyFun_congr (isRawPolyFun_comp (raw_bitLoop_fun hstepBit) hpairX)
      (fun x => by
        simp only [Function.comp_apply, unpairBits_pairBits, List.length_append,
          List.length_singleton]
        exact bitLoop_eq_iterate D pin x (x.length + 1))
  exact (isPolyTime_iff_isRawPolyFun _).mpr htarget_raw

end OMA.P_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H3 :=
  OMA.P_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H3.proof_H3
