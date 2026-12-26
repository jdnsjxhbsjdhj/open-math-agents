import OMAReductions.R_ComplexityTheory_P_ne_NP_R13
import Mathlib

-- Credit: @Zauberio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean (Apache-2.0, @NotoriousPyro)

-- Credit: @bigdegenenergy
-- The sequential-composition machine `seqComp` (sections `StackBound` and `SeqMachine`) is copied
-- unchanged from the merged proof `proofs/ComplexityTheory.P_ne_NP.R9.H2.lean` (credit @longvvy).

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H3`

Mapping the accepted inputs of a polynomial-time decider to `[]` and the rejected inputs to
`[true]` is polynomial-time.

A polynomial-time decider `D` is composed (`seqComp`) with a one-step machine `cTM a b` that pops
the single output bit `c` of `D` and pushes `bitEncode (if c then a else b)`.
-/

namespace OMA.P_ComplexityTheory_P_ne_NP_R13_H3

open Computability Turing ComplexityTheory BitstringEncoding StateTransition Function Finset

local instance instFinTM2KDec (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instFinTM2KFin (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instFinTM2ΛFin (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instFinTM2σFin (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instFinTM2Γk₀Fin (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

section StackBound

/-- Maximum number of `push` operations executed in one evaluation of a `TM2.Stmt`. -/
private def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

private def totalStkLen (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ℕ :=
  ∑ k : tm.K, (S k).length

private lemma totalStkLen_update_cons (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (x : tm.Γ k) :
    totalStkLen tm (update S k (x :: S k)) = totalStkLen tm S + 1 := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (x :: S k) j).length) =
      update (fun j => (S j).length) k ((S k).length + 1) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  omega

private lemma totalStkLen_update_tail (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K) :
    totalStkLen tm (update S k (S k).tail) ≤ totalStkLen tm S := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (S k).tail j).length) =
      update (fun j => (S j).length) k (S k).tail.length := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have htail : (S k).tail.length ≤ (S k).length := by
    cases S k <;> simp
  omega

private lemma totalStkLen_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    totalStkLen tm (TM2.stepAux q v S).stk ≤ totalStkLen tm S + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih v (update S k (f v :: S k))
    rw [totalStkLen_update_cons] at h1
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (update S k (S k).tail)
    have h2 := totalStkLen_update_tail tm S k
    omega
  | load f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · simp only [Bool.cond_false]
      have h := ih2 v S
      omega
    · simp only [Bool.cond_true]
      have h := ih1 v S
      omega
  | goto f =>
    simp [TM2.stepAux, pushCount]
  | halt =>
    simp [TM2.stepAux, pushCount]

/-- Uniform per-step stack growth bound of a `FinTM2`. -/
private def maxPush (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => pushCount (tm.m l))

private lemma totalStkLen_iter (tm : FinTM2) (t : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[t] (some c) = some c') :
    totalStkLen tm c'.stk ≤ totalStkLen tm c.stk + maxPush tm * t := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have hstep : flip bind tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (tm.m lbl) v S) := rfl
      rw [hstep] at h
      have hrec := ih (TM2.stepAux (tm.m lbl) v S) h
      have h1 := totalStkLen_stepAux tm (tm.m lbl) v S
      have h2 : pushCount (tm.m lbl) ≤ maxPush tm :=
        Finset.le_sup (f := fun l : tm.Λ => pushCount (tm.m l)) (Finset.mem_univ lbl)
      have hmul : maxPush tm * (t + 1) = maxPush tm + maxPush tm * t := by ring
      dsimp only
      omega

private lemma totalStkLen_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    totalStkLen tm (initList tm s).stk = s.length := by
  unfold totalStkLen initList
  rw [Finset.sum_eq_single tm.k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₀) h

private lemma totalStkLen_haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    totalStkLen tm (haltList tm s).stk = s.length := by
  unfold totalStkLen haltList
  rw [Finset.sum_eq_single tm.k₁]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₁) h

private lemma output_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁))
    (m : ℕ) (h : TM2OutputsInTime tm l (some l') m) :
    l'.length ≤ l.length + maxPush tm * m := by
  have hiter := totalStkLen_iter tm h.steps (initList tm l) (haltList tm l') h.evals_in_steps
  rw [totalStkLen_initList, totalStkLen_haltList] at hiter
  have hle : maxPush tm * h.steps ≤ maxPush tm * m := Nat.mul_le_mul_left _ h.steps_le_m
  omega

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

end StackBound

section SeqMachine

variable {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Bool} {ec : γ → List γΓ}
variable {A : α → β} {B : β → γ}

/-- Stack index type for the sequential composition of `M₁` and `M₂`:
`none` is a `Bool` scratch stack; `some (inl k)` are `M₁`'s stacks; `some (inr k)` are `M₂`'s stacks. -/
private abbrev SeqK (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  Option (M₁.tm.K ⊕ M₂.tm.K)

private abbrev seqΓ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    SeqK M₁ M₂ → Type
  | none => Bool
  | some (Sum.inl k) => M₁.tm.Γ k
  | some (Sum.inr k) => M₂.tm.Γ k

/-- Label type: `inl l` runs `M₁`, `inr (inl l)` runs `M₂`, `inr (inr 0/1)` are the two transfer loops. -/
private abbrev SeqΛ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.Λ ⊕ M₂.tm.Λ ⊕ Fin 2

/-- State type: `(M₁.σ, M₂.σ, transfer buffer)`. -/
private abbrev Seqσ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.σ × M₂.tm.σ × Option Bool

/-- Lift a statement of `M₁` into the composed machine, redirecting `halt` to `transfer1`. -/
private def liftStmt₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (liftStmt₁ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt₁ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt₁ M₁ M₂ q₁) (liftStmt₁ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr 0))

/-- Lift a statement of `M₂` into the composed machine, keeping `halt` as `halt`. -/
private def liftStmt₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q₁) (liftStmt₂ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

/-- Transfer loop 1: pop from `M₁`'s output stack, decode via `M₁.outputAlphabet`, push to scratch `none`. -/
private def transfer1Stmt (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop (some (Sum.inl M₁.tm.k₁)) (fun s o => (s.1, s.2.1, o.map M₁.outputAlphabet))
    (.branch (fun s => s.2.2.isSome)
      (.push none (fun s => s.2.2.getD false)
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 0)))))
      (.goto (fun _ => Sum.inr (Sum.inr 1))))

/-- Transfer loop 2: pop from scratch `none`, encode via `M₂.inputAlphabet.symm`, push to `M₂`'s input stack. -/
private def transfer2Stmt (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop none (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (some (Sum.inr M₂.tm.k₀)) (fun s => M₂.inputAlphabet.symm (s.2.2.getD false))
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 1)))))
      (.goto (fun _ => Sum.inr (Sum.inl M₂.tm.main))))

/-- The sequentially composed `FinTM2`. -/
private def seqTM (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) : FinTM2 where
  K := SeqK M₁ M₂
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := some (Sum.inl M₁.tm.k₀)
  k₁ := some (Sum.inr M₂.tm.k₁)
  Γ := seqΓ M₁ M₂
  Λ := SeqΛ M₁ M₂
  main := Sum.inl M₁.tm.main
  ΛFin := inferInstance
  σ := Seqσ M₁ M₂
  initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
  σFin := inferInstance
  Γk₀Fin := M₁.tm.Γk₀Fin
  m := fun l =>
    match l with
    | Sum.inl l₁ => liftStmt₁ M₁ M₂ (M₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftStmt₂ M₁ M₂ (M₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) => transfer1Stmt M₁ M₂
    | Sum.inr (Sum.inr 1) => transfer2Stmt M₁ M₂

/-- Assemble a stack function for `seqTM` from a scratch stack, `M₁` stacks, and `M₂` stacks. -/
private def mkStk (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B)
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    ∀ k : SeqK M₁ M₂, List (seqΓ M₁ M₂ k)
  | none => sc
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

private lemma mkStk_update₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₁.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inl k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inl k)) val =
      mkStk M₁ M₂ sc (update S₁ k val) S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · by_cases h : j₁ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  · simp [Function.update, mkStk]

private lemma mkStk_update₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₂.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inr k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inr k)) val =
      mkStk M₁ M₂ sc S₁ (update S₂ k val) := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · by_cases h : j₂ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

private lemma mkStk_update_sc (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (val : List (seqΓ M₁ M₂ none)) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) none val =
      mkStk M₁ M₂ val S₁ S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂) <;> simp [Function.update, mkStk]

/-- Lift a configuration of `M₁` into Phase 1 of `seqTM` (with `none` redirected to `transfer1`). -/
private def liftCfg₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₁.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := match c.l with
       | some l₁ => some (Sum.inl l₁)
       | none => some (Sum.inr (Sum.inr 0))
  var := (c.var, M₂.tm.initialState, none)
  stk := mkStk M₁ M₂ [] c.stk (fun _ => [])

/-- Lift a configuration of `M₂` into Phase 3 of `seqTM`. -/
private def liftCfg₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₂.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := c.l.map (fun l₂ => Sum.inr (Sum.inl l₂))
  var := (M₁.tm.initialState, c.var, none)
  stk := mkStk M₁ M₂ [] (fun _ => []) c.stk

private lemma stepAux_liftStmt₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ) (v : M₁.tm.σ) (S : ∀ k, List (M₁.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₁ M₁ M₂ q) (v, M₂.tm.initialState, none) (mkStk M₁ M₂ [] S (fun _ => [])) =
      liftCfg₁ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₁, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma phase1_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₁ M₁ M₂ c)) = some (liftCfg₁ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₁ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₁.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₁.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₁.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₁.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₁ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₁ M₁ M₂ (TM2.stepAux (M₁.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₁ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₁.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₁.tm.m lbl) v S) h

private lemma stepAux_liftStmt₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ) (v : M₂.tm.σ) (S : ∀ k, List (M₂.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₂ M₁ M₂ q) (M₁.tm.initialState, v, none) (mkStk M₁ M₂ [] (fun _ => []) S) =
      liftCfg₂ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₂, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma phase3_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₂ M₁ M₂ c)) = some (liftCfg₂ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₂ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₂.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₂.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₂.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₂.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₂ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₂ M₁ M₂ (TM2.stepAux (M₂.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₂ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₂.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₂.tm.m lbl) v S) h

/-- Single-stack helper for `M₁`'s output stack. -/
private def singleStk₁ (M₁ : TM2ComputableInPolyTime ea eb A) (L : List (M₁.tm.Γ M₁.tm.k₁)) :
    ∀ k, List (M₁.tm.Γ k) :=
  fun k =>
    @dite (List (M₁.tm.Γ k)) (k = M₁.tm.k₁) (M₁.tm.kDecidableEq k M₁.tm.k₁)
      (fun h => by rw [h]; exact L) (fun _ => [])

/-- Single-stack helper for `M₂`'s input stack. -/
private def singleStk₂ (M₂ : TM2ComputableInPolyTime eb ec B) (L : List (M₂.tm.Γ M₂.tm.k₀)) :
    ∀ k, List (M₂.tm.Γ k) :=
  fun k =>
    @dite (List (M₂.tm.Γ k)) (k = M₂.tm.k₀) (M₂.tm.kDecidableEq k M₂.tm.k₀)
      (fun h => by rw [h]; exact L) (fun _ => [])

private lemma singleStk₁_update (M₁ : TM2ComputableInPolyTime ea eb A)
    (L L' : List (M₁.tm.Γ M₁.tm.k₁)) :
    update (singleStk₁ M₁ L) M₁.tm.k₁ L' = singleStk₁ M₁ L' := by
  funext k
  by_cases h : k = M₁.tm.k₁
  · subst h; simp [Function.update, singleStk₁]
  · simp [Function.update, singleStk₁, h]

private lemma singleStk₂_update (M₂ : TM2ComputableInPolyTime eb ec B)
    (L L' : List (M₂.tm.Γ M₂.tm.k₀)) :
    update (singleStk₂ M₂ L) M₂.tm.k₀ L' = singleStk₂ M₂ L' := by
  funext k
  by_cases h : k = M₂.tm.k₀
  · subst h; simp [Function.update, singleStk₂]
  · simp [Function.update, singleStk₂, h]

private lemma singleStk₁_nil (M₁ : TM2ComputableInPolyTime ea eb A) :
    singleStk₁ M₁ [] = fun _ => [] := by
  funext k
  unfold singleStk₁
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleStk₂_nil (M₂ : TM2ComputableInPolyTime eb ec B) :
    singleStk₂ M₂ [] = fun _ => [] := by
  funext k
  unfold singleStk₂
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleStk₁_self (M₁ : TM2ComputableInPolyTime ea eb A)
    (L : List (M₁.tm.Γ M₁.tm.k₁)) : singleStk₁ M₁ L M₁.tm.k₁ = L := by
  simp [singleStk₁]

private lemma singleStk₂_self (M₂ : TM2ComputableInPolyTime eb ec B)
    (L : List (M₂.tm.Γ M₂.tm.k₀)) : singleStk₂ M₂ L M₂.tm.k₀ = L := by
  simp [singleStk₂]

/-- Phase 2a (`transfer1`): pops `L` from `M₁`'s output stack and pushes `L.reverse` onto scratch `none`. -/
private lemma transfer1_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List Bool) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 0)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ acc (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
    some ⟨some (Sum.inr (Sum.inr 1)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ (L.reverse ++ acc) (fun _ => []) (fun _ => [])⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (fun _ => []) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
        Bool.cond_false]
      rw [mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₁_update, singleStk₁_nil]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: acc) (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm))
          (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [Equiv.apply_symm_apply, mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq),
        singleStk₁_update, mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

/-- Phase 2b (`transfer2`): pops `L` from scratch `none` and pushes `L.reverse` onto `M₂`'s input stack. -/
private lemma transfer2_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List Bool) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 1)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
    some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ [] (fun _ => [])
        (singleStk₂ M₂ ((L.reverse ++ acc).map M₂.inputAlphabet.symm))⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ ((b :: acc).map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      dsimp only [mkStk]
      rw [singleStk₂_self, mkStk_update₂ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₂_update]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

private lemma initList_seqTM (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₀)) :
    initList (seqTM M₁ M₂) s = liftCfg₁ M₁ M₂ (initList M₁.tm s) := by
  unfold initList liftCfg₁
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · by_cases hk : k₁ = M₁.tm.k₀
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]
  · simp [mkStk, seqTM]

private lemma haltList_seqTM (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₁)) :
    liftCfg₂ M₁ M₂ (haltList M₂.tm s) = haltList (seqTM M₁ M₂) s := by
  unfold haltList liftCfg₂
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · simp [mkStk, seqTM]
  · by_cases hk : k₂ = M₂.tm.k₁
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]

/-- Full sequential composition of two polynomial-time `FinTM2` computations (intermediate alphabet `Bool`). -/
noncomputable def seqComp
    (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2ComputableInPolyTime ea ec (B ∘ A) :=
  let C : ℕ := maxPush M₁.tm
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.C C * M₁.time
  { tm := seqTM M₁ M₂
    inputAlphabet := M₁.inputAlphabet
    outputAlphabet := M₂.outputAlphabet
    time := M₁.time + Polynomial.C 2 * Q + Polynomial.C 2 + M₂.time.comp Q
    outputsFun := fun a =>
      let h₁ := M₁.outputsFun a
      let h₂ := M₂.outputsFun (A a)
      let out₁ : List Bool := eb (A a)
      let e1 : EvalsTo (seqTM M₁ M₂).step
          (initList (seqTM M₁ M₂) (List.map M₁.inputAlphabet.symm (ea a)))
          (some ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) :=
        ⟨h₁.steps, by
          rw [initList_seqTM M₁ M₂ (List.map M₁.inputAlphabet.symm (ea a))]
          exact phase1_iter M₁ M₂ h₁.steps
            (initList M₁.tm (List.map M₁.inputAlphabet.symm (ea a)))
            (haltList M₁.tm (List.map M₁.outputAlphabet.symm out₁)) h₁.evals_in_steps⟩
      let e2 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩
          (some ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List Bool).map M₂.inputAlphabet.symm))⟩) :=
        ⟨out₁.length + 1, by
          have hp := transfer1_iter M₁ M₂ out₁ []
          simpa [singleStk₂_nil] using hp⟩
      let e3 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List Bool).map M₂.inputAlphabet.symm))⟩
          (some (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))) :=
        ⟨out₁.length + 1, by
          have hp := transfer2_iter M₁ M₂ out₁.reverse []
          rw [List.length_reverse] at hp
          have hgoal :
              (⟨some (Sum.inr (Sum.inl M₂.tm.main)),
                (M₁.tm.initialState, M₂.tm.initialState, none),
                mkStk M₁ M₂ [] (fun _ => [])
                  (singleStk₂ M₂ ((out₁.reverse.reverse ++ []).map M₂.inputAlphabet.symm))⟩ :
                (seqTM M₁ M₂).Cfg) =
              liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)) := by
            simp only [List.reverse_reverse, List.append_nil]
            rfl
          exact hp.trans (congrArg some hgoal)⟩
      let e4 : EvalsTo (seqTM M₁ M₂).step
          (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))
          (some (haltList (seqTM M₁ M₂) (List.map M₂.outputAlphabet.symm (ec (B (A a)))))) :=
        ⟨h₂.steps, by
          have hp := phase3_iter M₁ M₂ h₂.steps
            (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁))
            (haltList M₂.tm (List.map M₂.outputAlphabet.symm (ec (B (A a))))) h₂.evals_in_steps
          exact hp.trans
            (congrArg some (haltList_seqTM M₁ M₂ (List.map M₂.outputAlphabet.symm (ec (B (A a))))))⟩
      let e12 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e1 e2
      let e123 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e12 e3
      let eAll := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e123 e4
      { toEvalsTo := eAll
        steps_le_m := by
          have hsteps : eAll.steps = h₂.steps + ((out₁.length + 1) + ((out₁.length + 1) + h₁.steps)) :=
            rfl
          rw [hsteps]
          have hout_len : out₁.length ≤ Q.eval (ea a).length := by
            have hbd := output_len_le M₁.tm
              (List.map M₁.inputAlphabet.symm (ea a))
              (List.map M₁.outputAlphabet.symm out₁)
              (M₁.time.eval (ea a).length) h₁
            simp only [List.length_map] at hbd
            simpa [Q, C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C] using hbd
          have h1le : h₁.steps ≤ M₁.time.eval (ea a).length := h₁.steps_le_m
          have h2le : h₂.steps ≤ M₂.time.eval (Q.eval (ea a).length) :=
            le_trans h₂.steps_le_m (poly_eval_mono M₂.time hout_len)
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp]
          omega } }

end SeqMachine

section ConstOut

abbrev CG : Bool → Type := fun _ => Bool

def pushes : List Bool → TM2.Stmt CG Unit (Option Bool) → TM2.Stmt CG Unit (Option Bool)
  | [], s => s
  | c :: cs, s => pushes cs (.push true (fun _ => c) s)

def cprog (a b : List Bool) : Unit → TM2.Stmt CG Unit (Option Bool)
  | () => .pop false (fun _ o => o)
      (.branch (fun v => v.getD false)
        (pushes (bitEncode a) (.load (fun _ => none) .halt))
        (pushes (bitEncode b) (.load (fun _ => none) .halt)))

def cmachine (a b : List Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := CG
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := cprog a b

theorem stepAux_pushes (l : List Bool) (s : TM2.Stmt CG Unit (Option Bool)) (v : Option Bool)
    (S : ∀ k, List (CG k)) :
    TM2.stepAux (pushes l s) v S = TM2.stepAux s v (Function.update S true (l ++ S true)) := by
  induction l generalizing s with
  | nil =>
    simp only [pushes, List.nil_append, Function.update_eq_self]
  | cons c cs ih =>
    simp only [pushes]
    rw [ih]
    simp only [TM2.stepAux, Function.update_self, Function.update_idem, List.cons_append]

def gfun (a b : List Bool) (c : Bool) : List Bool := if c then a else b

theorem cstep (a b : List Bool) (c : Bool) :
    TM2.step (cprog a b) (initList (cmachine a b) [c]) =
      some (haltList (cmachine a b) (bitEncode (gfun a b c))) := by
  change some (TM2.stepAux (cprog a b ()) none (initList (cmachine a b) [c]).stk) = _
  have hk0 : (initList (cmachine a b) [c]).stk false = [c] := rfl
  simp only [cprog, TM2.stepAux, hk0, List.head?_cons, List.tail_cons]
  cases c
  · simp only [Option.getD_some, cond_false, stepAux_pushes, TM2.stepAux, gfun, Bool.false_eq_true,
      if_false]
    simp only [haltList, initList]
    refine congrArg (fun S => some (TM2.Cfg.mk (Γ := CG) (Λ := Unit) (σ := Option Bool) none none S)) ?_
    funext k
    cases k
    · rfl
    · exact List.append_nil _
  · simp only [Option.getD_some, cond_true, stepAux_pushes, TM2.stepAux, gfun, if_true]
    simp only [haltList, initList]
    refine congrArg (fun S => some (TM2.Cfg.mk (Γ := CG) (Λ := Unit) (σ := Option Bool) none none S)) ?_
    funext k
    cases k
    · rfl
    · exact List.append_nil _

noncomputable def cTM (a b : List Bool) :
    TM2ComputableInPolyTime (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool)
      (gfun a b) where
  tm := cmachine a b
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun c => by
    refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [Function.iterate_one]
      change TM2.step (cprog a b) (initList (cmachine a b) (List.map (Equiv.refl Bool).invFun [c])) =
        some (haltList (cmachine a b) (List.map (Equiv.refl Bool).invFun (bitEncode (gfun a b c))))
      exact (cstep a b c).trans (congrArg (fun l : List Bool => some (haltList (cmachine a b) l))
        (List.map_id (bitEncode (gfun a b c))).symm)
    · simp

end ConstOut

end OMA.P_ComplexityTheory_P_ne_NP_R13_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13.H3 := by
  intro D hD
  obtain ⟨M⟩ := hD
  have hcomp : ComplexityTheory.IsPolyTime
      (OMA.P_ComplexityTheory_P_ne_NP_R13_H3.gfun [] [true] ∘ D) :=
    ⟨OMA.P_ComplexityTheory_P_ne_NP_R13_H3.seqComp M
      (OMA.P_ComplexityTheory_P_ne_NP_R13_H3.cTM [] [true])⟩
  have hfun : OMA.P_ComplexityTheory_P_ne_NP_R13_H3.gfun [] [true] ∘ D =
      fun x : List Bool => if D x = true then ([] : List Bool) else [true] := by
    funext x
    simp [OMA.P_ComplexityTheory_P_ne_NP_R13_H3.gfun]
  rwa [hfun] at hcomp
