-- Credit: @bigdegenenergy
-- Credit: @longvvy
import OMAReductions.R_mo_403860_R1

/-!
# Polynomial-time bipartite matching normalization (OMA.R_mo_403860_R1.H1)

We compute a polynomial-time normalizer 
orm : List Bool -> List Bool using unary
parsing, BFS alternating-layer augmenting-path matching (with Hall witness when no
perfect matching exists and distance-decreasing backtracking augmentation otherwise),
column permutation to make the main diagonal true, and bounded boolean reachability
closure to detect a directed off-diagonal cycle.

The machine-model library below (PLM32--PLM36: polynomial-time TM2 machines,
composition, bounded loops, unary arithmetic, and list access) is adapted from Google
DeepMind's formal-papers (PaperLib, https://github.com/google-deepmind/formal-papers,
commit e40841e338), licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0), as ported to Lean 4.33.1 in
proofs/mo-156324.R1.H1.lean (Credit: @jonradoff) and proofs/mo-361935.R1.H2.lean.
-/

section PLM32

section

namespace Polynomial

theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

end Polynomial

namespace Turing

open Computability StateTransition

lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

@[simp]
lemma pushBound_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).pushBound = q.pushBound + 1 := by rfl

@[simp]
lemma pushBound_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).pushBound = max q₁.pushBound q₂.pushBound := by rfl

theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.pushBound := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBound_push]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, pushBound_peek] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBound_pop]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, pushBound_load] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound_branch]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def stepPushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound

theorem pushBound_le_stepPushBound (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.stepPushBound := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').pushBound) (Finset.mem_univ l)

theorem length_step_stk_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.stepPushBound := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.length_stepAux_stk_le (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)

theorem length_iterate_step_stk_le (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.stepPushBound := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := tm.length_step_stk_le hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

lemma length_initList_stk_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.stepPushBound := by
  have hiter := tm.length_iterate_step_stk_le h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (length_initList_stk_le tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

noncomputable def TM2ComputableInPolyTime.outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time

@[simp]
lemma TM2ComputableInPolyTime.eval_outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.outputBoundPoly.eval n = n + h.tm.stepPushBound * h.time.eval n := by simp [outputBoundPoly]

theorem TM2ComputableInPolyTime.length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [eval_outputBoundPoly, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma encodeProdList_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    encodeProdList ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp]
lemma encodeProdList_apply {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    encodeProdList ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp]
lemma length_encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (encodeProdList ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [encodeProdList]

@[simp]
lemma encodingProd_encode_eq_encodeProdList {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = encodeProdList ea.encode eb.encode := by rfl

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

@[simp]
lemma computableInPolyTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    ComputableInPolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem ComputableInPolyTime.exists_output_length_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.outputBoundPoly, h.length_output_le⟩

end Computability

end

end PLM32

section PLM33

section

namespace Turing

open Computability StateTransition

noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev constΓ (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def constProg (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (constΓ αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => pushRevListStmt true (w₀.reverse : List (constΓ αΓ βΓ true)) .halt

def constCfg (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (constΓ αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def constComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := constΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := constProg αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some false) u [])) =
          some (constCfg αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some true) [] [])) =
          some (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, constProg, constCfg]
      rw [stepAux_pushRevListStmt, List.reverse_reverse]
      exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (constΓ αΓ βΓ) Bool false Bool false
        (constProg αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (constCfg αΓ βΓ (some false) L [])
        (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (exists_iterate_trans (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

@[simp]
lemma constComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (constComputableInPolyTime ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

abbrev filterMapΓ (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def filterMapProg (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch Option.isSome
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => transferStmt 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def filterMapCfg (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def filterMapListComputableInPolyTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := filterMapΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := filterMapProg αΓ βΓ (sampleOpt βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := sampleOpt βΓ
    let prog := filterMapProg αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) L [] [])) =
          some (filterMapCfg αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := sampleOpt_isSome b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u [] [])) =
              some (filterMapCfg αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine exists_iterate_step ?_ ih
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u acc [])) =
              some (filterMapCfg αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine exists_iterate_step ?_ (ih acc)
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine exists_iterate_step ?_ (ih (b :: acc))
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (filterMapΓ αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : filterMapCfg αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt sampleOpt_isSome rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))) =
            filterMapCfg αΓ βΓ none [] [] (L.filterMap p) :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases exists_iterate_trans h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (filterMapΓ αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (filterMapΓ αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none prog (L : List (filterMapΓ αΓ βΓ 0))
        (L.filterMap p : List (filterMapΓ αΓ βΓ 2)) (2 * L.length + 2)
        (filterMapCfg αΓ βΓ (some false) L [] [])
        (filterMapCfg αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp]
lemma filterMapListComputableInPolyTime_time (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (filterMapListComputableInPolyTime αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def fstComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma fstComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (fstComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def sndComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma sndComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (sndComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

theorem computableInPolyTime_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem computableInPolyTime_const {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨constComputableInPolyTime ea eb b₀⟩

theorem computableInPolyTime_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨fstComputableInPolyTime ea eb⟩

theorem computableInPolyTime_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨sndComputableInPolyTime ea eb⟩

end Computability

end

end PLM33

section PLM34

section

namespace Turing

open Computability StateTransition

abbrev CompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev CompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev compΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    CompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := CompK h₁.tm.K h₂.tm.K
  let Γ' := compΓ h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := CompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      transferStmt (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.outputBoundPoly
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ h₁.time.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    sampleOpt_isSome rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.length_output_le a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact h₂.time.monotone_eval_nat hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [liftCfg, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev ProdK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev ProdΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev prodΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : ProdK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev ProdScratch (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := ProdK h₁.tm.K h₂.tm.K
  let Γ' := prodΓ h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := ProdΛ h₁.tm.Λ h₂.tm.Λ
  let Scratch := ProdScratch αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match sampleOpt αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      transferStmt (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (sampleOpt βΓ)
    | .inr 3 =>
      transferStmt (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      transferStmt (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (sampleOpt γΓ)
    | .inr 5 =>
      transferStmt (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ))
    | .inr 6 =>
      transferStmt (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (sampleOpt (βΓ ⊕ γΓ))
  let B₁ := h₁.outputBoundPoly
  let B₂ := h₂.outputBoundPoly
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
      Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ), time := pTime
      outputsFun := fun a ↦ ?_ }
  let L := ea a
  let y₁ := eb (f₁ a)
  let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun
  let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun
  let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : List.map (Equiv.refl αΓ).invFun (ea a) = L := List.map_id L
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (encodeProdList eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [encodeProdList_apply]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := by
    funext j; rcases j with ((k | _) | j)
    · by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [base₂, emptyStk, injK₁, *]
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀)) sampleOpt_isSome rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [liftCfg, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [liftCfg, mkStk₁, halt₁, haltList, base₂, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 3 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [injK₁]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := injK₁ h₁.tm.k₁)
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 2 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hy₁_eq] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | j)
    · by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := exists_iterate_transferStmt prog (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀)) sampleOpt_isSome rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [liftCfg, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | j)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : liftCfg injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [liftCfg, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 4 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [injK₂]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := injK₂ h₂.tm.k₁)
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 3 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := exists_iterate_transferStmt prog (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (sampleOpt γΓ) sampleOpt_isSome rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← List.map_reverse]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := by
    funext j; rcases j with ((_ | k) | j)
    · rfl
    · by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := exists_iterate_transferStmt prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := exists_iterate_transferStmt prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases exists_iterate_trans
      (exists_iterate_trans
        (exists_iterate_trans
          (exists_iterate_trans
            (exists_iterate_trans
              (exists_iterate_trans
                (exists_iterate_trans (exists_iterate_trans hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.length_output_le a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.length_output_le a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ prog
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (pTime.eval L.length)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

end Turing

namespace Computability

open Turing

theorem ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : ComputableInPolyTime ea eb f₁) (hf₂ : ComputableInPolyTime ea ec f₂) :
    ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ
  let _ := Fintype.ofFinite γΓ
  let ⟨M₁⟩ := hf₁; let ⟨M₂⟩ := hf₂; exact ⟨M₁.prodMk M₂⟩

end Computability

end

end PLM34

section PLM35

section

namespace Computability

open Turing

end Computability

namespace Turing

open Computability StateTransition

noncomputable def unaryBoolComputableInPolyTime (op : Bool → Bool) :
    TM2ComputableInPolyTime encodeBool encodeBool op where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ op (s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

noncomputable def notComputableInPolyTime :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  unaryBoolComputableInPolyTime Bool.not

abbrev binBoolΓ : Bool → Type | false => Bool ⊕ Bool | true => Bool

noncomputable def binaryBoolComputableInPolyTime (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := binBoolΓ, Λ := Unit, main := (),
      σ := Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool), initialState := (none, none),
      m := fun () ↦ .pop false (fun _ o₁ ↦ (o₁, none))
        (.pop false (fun s o₂ ↦ (s.1, o₂))
          (.push true (fun s ↦
              op (match s.1 with | some (.inl b) => b | _ => false)
                 (match s.2 with | some (.inr b) => b | _ => false))
            (.load (fun _ ↦ (none, none)) .halt))) }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun ⟨b₁, b₂⟩ ↦
    { steps := 1
      evals_in_steps := congrArg some
        (cfg_ext rfl rfl fun k ↦ by
          simp only [encodeProdList_apply, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

noncomputable def andComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  binaryBoolComputableInPolyTime Bool.and

noncomputable def orComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  binaryBoolComputableInPolyTime Bool.or

def unaryUnit_PL35 (n : ℕ) : List Unit := List.replicate n ()

noncomputable def lengthUnaryComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ (ea a).length) := by
  let M := filterMapListComputableInPolyTime αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = unaryUnit_PL35 (ea a).length := by
    dsimp only [unaryUnit_PL35]
    induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

noncomputable def addUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 + p.2) :=
  let M := lengthUnaryComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [unaryUnit_PL35] using M.outputsFun (m, n) }

abbrev mulΓ : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

def mulProg : Fin 5 → TM2.Stmt mulΓ (Fin 5) (Option (Unit ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 3 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 4 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)) (.load (fun _ ↦ none) .halt))

def mulCfg (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg mulΓ (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩

noncomputable def mulUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := mulΓ, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := mulProg }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)
    let instΓ0 : Fintype (mulΓ 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
        (encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Unit).invFun (unaryUnit_PL35 (m * n)) =
        unaryUnit_PL35 (m * n) := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) u a b 0 0)) =
          some (mulCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 2) [] a b c out)) =
          some (mulCfg (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [Nat.add_right_comm]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 3) [] a b c out)) =
          some (mulCfg (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [Nat.add_right_comm]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 1) [] a b 0 out)) =
          some (mulCfg (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [Nat.zero_mul, Nat.add_zero]
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step mulProg (mulCfg (some 1) [] (a + 1) b 0 out) =
            some (mulCfg (some 2) [] a b 0 out) :=
          congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
        have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
        rcases exists_iterate_step hstep0 (exists_iterate_trans (exists_iterate_trans h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            Nat.add_one_mul a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 4) [] 0 b 0 out)) =
          some (mulCfg none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ (ih out)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, unaryUnit_PL35, List.filter_append, List.filter_replicate]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, unaryUnit_PL35, List.filter_append, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) L 0 0 0 0)) =
          some (mulCfg none [] 0 0 0 (m * n)) := by
      rcases exists_iterate_trans (exists_iterate_trans hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, unaryUnit_PL35]
      refine ⟨s, hs.trans ?_, hev⟩
      rw [hlen]
      have hmono : m * (2 * n + 3) ≤ (m + n) * (2 * (m + n) + 3) :=
        Nat.mul_le_mul (Nat.le_add_right m n) (by omega)
      have hexp1 : (m + n + 2) * (2 * (m + n) + 4) =
          (m + n + 2) * (2 * (m + n)) + (m + n + 2) * 4 := Nat.mul_add _ _ _
      have hexp2 : (m + n + 2) * (2 * (m + n)) =
          (m + n) * (2 * (m + n)) + 2 * (2 * (m + n)) := Nat.add_mul _ _ _
      have hexp3 : (m + n) * (2 * (m + n) + 3) =
          (m + n) * (2 * (m + n)) + (m + n) * 3 := Nat.mul_add _ _ _
      omega
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 5) _ _ 0 4 mulΓ instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none mulProg (L : List (mulΓ 0))
        (List.replicate (m * n) () : List (mulΓ 4))
        ((L.length + 2) * (2 * L.length + 4))
        (mulCfg (some 0) L 0 0 0 0) (mulCfg none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

abbrev cmpΓ : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

def cmpProg : Fin 4 → TM2.Stmt cmpΓ (Fin 4) (Option (Bool ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | 3 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

def cmpCfg (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg cmpΓ (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩

noncomputable def unaryLeCompareComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := cmpΓ, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := cmpProg }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)
    let instΓ0 : Fintype (cmpΓ 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
        (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) u a b [])) =
          some (cmpCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with bit | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 2) [] 0 b [])) =
          some (cmpCfg none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 3) [] a 0 [])) =
          some (cmpCfg none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 1) [] a b [])) =
          some (cmpCfg none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
        refine exists_iterate_step ?_ (hclearT b)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) 0 []) =
              some (cmpCfg (some 3) [] a 0 []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) (b + 1) []) =
              some (cmpCfg (some 1) [] a b []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, List.filter_append, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, List.filter_append, h1, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) L 0 0 [])) =
          some (cmpCfg none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases exists_iterate_trans hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, unaryUnit_PL35]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 4) _ _ 0 3 cmpΓ instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none cmpProg (L : List (cmpΓ 0))
        ([decide (w.length ≤ B)] : List (cmpΓ 3))
        (2 * L.length + 3)
        (cmpCfg (some 0) L 0 0 []) (cmpCfg none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

end Turing

namespace Computability

open Turing

end Computability

end

end PLM35

section PLM36

section

namespace Computability

def unaryUnit (n : ℕ) : List Unit := List.replicate n ()

@[simp] lemma length_unaryUnit (n : ℕ) : (unaryUnit n).length = n := by simp [unaryUnit]

@[simp] lemma unaryUnit_zero : unaryUnit 0 = [] := by rfl

@[simp] lemma unaryUnit_succ (n : ℕ) : unaryUnit (n + 1) = () :: unaryUnit n := by rfl

def iterUnary {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), iterUnary step init x k)

@[simp] lemma iterUnary_zero {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : iterUnary step init x 0 = init x := by rfl

@[simp] lemma iterUnary_succ {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    iterUnary step init x (k + 1) = step ((x, k), iterUnary step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

lemma stepOne {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, Nat.zero_le _, rfl⟩

lemma stepTrans {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  exists_iterate_step h ht

abbrev selectΓ (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

def pickBranch {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

def selectProg (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (pickBranch s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (pickBranch s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => transferStmt 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

def selectCfg (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def selectListComputableInPolyTime (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (encodeProdList encodeBool (encodeProdList (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := selectΓ βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := selectProg βΓ (sampleOpt βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := sampleOpt βΓ; let prog := selectProg βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : encodeProdList encodeBool (encodeProdList id id) (b, (y₁, y₂)) = L := by
      simp [encodeProdList_apply, encodeBool, L, rest]
    have hstep0 : TM2.step prog (selectCfg βΓ (some 0) false L [] []) =
        some (selectCfg βΓ (some 1) b rest [] []) :=
      congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (pickBranch b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
        pickBranch, Function.comp_def]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 0) false L [] [])) =
          some (selectCfg βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := sampleOpt_isSome x
            rw [show sampleOpt βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) fl u [] [])) =
              some (selectCfg βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine stepOne ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [List.length_cons, Nat.add_right_comm]
            refine stepTrans (ih false) ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases exists_iterate_step hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) b u acc [])) =
              some (selectCfg βΓ (some 2) false []
                ((u.filterMap (pickBranch b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine stepOne ?_; change some (TM2.stepAux (prog 1) (b, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpx : pickBranch b x with _ | y
            · simp only [List.filterMap_cons_none hpx]; refine stepTrans (ih acc) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
                List.singleton_append]; refine stepTrans (ih (y :: acc)) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (selectΓ βΓ k) := fun _ ↦ []
        rw [show selectCfg βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt sampleOpt_isSome rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            selectCfg βΓ none false [] [] (if b then y₁ else y₂)
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases exists_iterate_step hstep0 (exists_iterate_trans h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact List.length_filterMap_le (pickBranch b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (selectΓ βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := List.map_id _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (selectΓ βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) prog L (if b then y₁ else y₂)
      (2 * L.length + 3) (selectCfg βΓ (some 0) false L [] [])
      (selectCfg βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

noncomputable def mkBoolTM2 {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (prog : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step prog))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := prog }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C c
  outputsFun L := by
    have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (fun _ ↦ Bool) Λ main (Option Bool) none prog L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

def headDBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

noncomputable def headDBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  mkBoolTM2 false headDBoolProg 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step headDBoolProg))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step headDBoolProg (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases exists_iterate_step h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

def revBoolProg : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => transferStmt false true id id id none () none (some false)

noncomputable def reverseBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  mkBoolTM2 () revBoolProg 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := exists_iterate_transferStmt revBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [List.map_id, List.append_nil] at htr
    rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (Function.update (Function.update e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

def revTailBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => transferStmt false true id id id none true none (some false)

noncomputable def revTailBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  mkBoolTM2 false revTailBoolProg 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step revTailBoolProg ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := exists_iterate_transferStmt revTailBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [List.map_id, List.append_nil,
      show (Function.update (Function.update e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases exists_iterate_step h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

abbrev IterK (K : Type) := K ⊕ Fin 8

abbrev IterΛ (Λ : Type) := Λ ⊕ Fin 11

abbrev iterΓ {K : Type} (Γ : K → Type) (αΓ : Type) : IterK K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

abbrev IterScratch (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

def iterStk {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : IterK K, List (iterΓ Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

def iterCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (IterΛ Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), iterStk ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

def iterProg {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    IterΛ Λ → TM2.Stmt (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀))
  | .inl l => liftStmt Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
  | .inr l =>
    let go (i : Fin 11) := TM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

section IterHelpers

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (progM : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

lemma iterProg_split (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (IterΛ Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hbo : ∀ b cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact stepOne (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact exists_iterate_step (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hbo b cs xr nr sr) (ih xr nr (b :: sr))

lemma iterProg_push_state (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (iterCfg k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    exact stepTrans (ih (inA.symm (.inr b) :: acc)) (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> rfl))

lemma iterProg_dup_idx (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    exact stepTrans hrec (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

lemma iterProg_rest_idx (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    exact stepTrans (ih (i + 1)) (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

lemma iterProg_dup_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      exact stepTrans (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (cfg_ext rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

lemma iterProg_rest_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (a :: xr)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

lemma iterProg_collect_out (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine stepOne ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine stepTrans (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)

lemma iterProg_cleanup (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (IterΛ Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, iterProg, iterCfg, iterStk, TM2.stepAux,
            List.replicate_succ]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (b :: acc)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases exists_iterate_trans (exists_iterate_trans (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

lemma iterProg_prep_step (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hp2 := iterProg_push_state k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := iterProg_dup_idx k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := iterProg_rest_idx k₀ k₁ main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := iterProg_dup_x k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := iterProg_rest_x k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases exists_iterate_step hs1 (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
    (exists_iterate_trans hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end IterHelpers

noncomputable def iterCoreComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ encodeProdList (encodeProdList ea Computability.unaryUnit)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ iterUnary step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let prog := iterProg k₀ k₁ main v₀ pm αΓ inA outA (sampleOpt αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  refine
    { tm := { K := IterK Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := iterΓ Mstep.tm.Γ αΓ,
              Λ := IterΛ Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := prog }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := encodeProdList (encodeProdList ea Computability.unaryUnit)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.length_unaryUnit]; omega
  have hS_mono : ∀ j ≤ B, (iterUnary step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.monotone_eval_nat (by change L.length ≤ W.length; omega))
  have hp0 := iterProg_split k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ) W [] 0 [] sampleOpt_isSome
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (iterUnary step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := iterUnary step init x k; let sk1 := iterUnary step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := iterProg_prep_step k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      sampleOpt_isSome L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, encodeProdList_apply, Computability.unaryUnit, List.map_append,
        List.map_map, Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (iterΓ Mstep.tm.Γ αΓ k') :=
      fun S ↦ iterStk S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show iterCfg k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, initM, initList, iterCfg, iterStk, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, iterate_liftStmt Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, iterStk]
            · rw [Function.update_of_ne (a := (Sum.inl j' : IterK Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, iterStk, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ iterΓ Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        prog (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        iterCfg k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, haltM, haltList, iterCfg, iterStk, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := iterProg_collect_out k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases exists_iterate_trans (exists_iterate_trans hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (encodeProdList (encodeProdList ea Computability.unaryUnit)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.monotone_eval_nat ?_
      simp only [length_encodeProdList, Computability.length_unaryUnit, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (iterUnary step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases exists_iterate_trans (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := iterProg_cleanup k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
    L.reverse B (iterUnary step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step prog))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B)) := by
    rcases exists_iterate_trans (exists_iterate_trans hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (iterUnary step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  let instΓ0 : Fintype (iterΓ Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun (iterUnary step init x B) =
      iterUnary step init x B := List.map_id _
  dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
  exact @outputsInTimeOfExists (IterK Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (iterΓ Mstep.tm.Γ αΓ) instΓ0 (IterΛ Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) prog
    W (iterUnary step init x B) (pTime.eval W.length)
    (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

lemma pfst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

theorem ComputableInPolyTime.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : ComputableInPolyTime ea eb f) (h : ∀ x, f x = g x) :
    ComputableInPolyTime ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

theorem ComputableInPolyTime.reencode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

theorem computableInPolyTime_filterMap {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  exact ⟨Turing.filterMapListComputableInPolyTime αΓ βΓ p⟩

theorem computableInPolyTime_map {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
  (computableInPolyTime_filterMap (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

theorem ComputableInPolyTime.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.notComputableInPolyTime⟩

theorem ComputableInPolyTime.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.andComputableInPolyTime⟩

theorem ComputableInPolyTime.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.orComputableInPolyTime⟩

theorem ComputableInPolyTime.beq_bool {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x == g x) :=
  (hf.prodMk hg).comp ⟨Turing.binaryBoolComputableInPolyTime (fun a b ↦ a == b)⟩

theorem ComputableInPolyTime.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : ComputableInPolyTime ea eb f)
    (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  rcases computableInPolyTime_iff.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.selectListComputableInPolyTime βΓ
  let Msel : Turing.TM2ComputableInPolyTime (encodeProdList encodeBool (encodeProdList eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact computableInPolyTime_iff.mpr ⟨Mp.comp Msel⟩

theorem computableInPolyTime_length {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.lengthUnaryComputableInPolyTime ea⟩

theorem computableInPolyTime_add_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 + p.2) :=
  ⟨Turing.addUnaryComputableInPolyTime⟩

theorem computableInPolyTime_mul_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 * p.2) :=
  ⟨Turing.mulUnaryComputableInPolyTime⟩

theorem computableInPolyTime_succ_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.succ :=
  (((computableInPolyTime_id unaryUnit).prodMk (pconst_PL36 1)).comp
    computableInPolyTime_add_unary).of_eq fun _ ↦ rfl

lemma replicate_const (b : Bool) :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
  (computableInPolyTime_map (fun _ : Unit ↦ b)).reencode fun n ↦ by simp [unaryUnit]

theorem computableInPolyTime_le_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((pfst_PL36.comp (replicate_const true)).prodMk psnd_PL36).comp
    ⟨Turing.unaryLeCompareComputableInPolyTime⟩).of_eq fun ⟨_, _⟩ ↦ by simp

theorem computableInPolyTime_lt_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((pfst_PL36.comp computableInPolyTime_succ_unary).prodMk psnd_PL36).comp
    computableInPolyTime_le_unary).of_eq fun ⟨_, _⟩ ↦ rfl

theorem computableInPolyTime_eq_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_unary.and
    ((psnd_PL36.prodMk pfst_PL36).comp computableInPolyTime_le_unary)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

theorem computableInPolyTime_list_encodeBool_to_list :
    ComputableInPolyTime encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

theorem computableInPolyTime_list_cons :
    ComputableInPolyTime (encodeProdList encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, encodeBool, Function.comp_def]

theorem computableInPolyTime_list_headD :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.headDBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_reverse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.reverseBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_tail :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.revTailBoolComputableInPolyTime⟩
  exact (hrt.comp computableInPolyTime_list_reverse).of_eq fun L ↦ by simp

theorem ComputableInPolyTime.iterate_unary {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary step init x (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  rcases computableInPolyTime_iff.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : ComputableInPolyTime ea ea' id := by
    rcases computableInPolyTime_iff.mp
      (((computableInPolyTime_id ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact computableInPolyTime_iff.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.iterCoreComputableInPolyTime bound init Mstep S hS⟩

theorem ComputableInPolyTime.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, iterUnary step (fun _ ↦ [false]) x k =
      [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  have hiter := hbound.iterate_unary (pconst_PL36 [false]) (step := step)
    (((psnd_PL36.comp computableInPolyTime_list_headD).or (pfst_PL36.comp hP)).comp
      computableInPolyTime_list_encodeBool_to_list)
    (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl

theorem ComputableInPolyTime.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]

theorem ComputableInPolyTime.count_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (iterUnary step (fun _ ↦ []) x k).length =
      ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterUnary_succ]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst_PL36 []) (step := step)
    (ComputableInPolyTime.ite (pfst_PL36.comp hP)
      (((pconst_PL36 true).prodMk psnd_PL36).comp computableInPolyTime_list_cons) psnd_PL36) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [List.length_range]; exact hj.trans (by simpa [length_unaryUnit] using hB x))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

theorem computableInPolyTime_sub_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, iterUnary step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
  have hiter := psnd_PL36.iterate_unary (ea := enc) (init := init) (step := step)
    (pfst_PL36.comp (replicate_const true)) (psnd_PL36.comp computableInPolyTime_list_tail) Polynomial.X
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        length_encodeProdList, length_unaryUnit]; omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp

theorem computableInPolyTime_list_getD :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, iterUnary step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := psnd_PL36.iterate_unary (ea := enc) (step := step) pfst_PL36
    (psnd_PL36.comp computableInPolyTime_list_tail) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        length_encodeProdList, id_eq, length_unaryUnit]; omega
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L

lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

theorem computableInPolyTime_div_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 / p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have ha : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := pfst_PL36.comp pfst_PL36
  have hb : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := pfst_PL36.comp psnd_PL36
  have hpos : ComputableInPolyTime enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((pconst_PL36 0).prodMk hb).comp computableInPolyTime_lt_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((psnd_PL36.comp computableInPolyTime_succ_unary).prodMk hb).comp
      computableInPolyTime_mul_unary).prodMk ha).comp computableInPolyTime_le_unary
  refine (pfst_PL36.count_lt (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
        fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
    rw [hpred]; exact count_range_lt_eq a (a / b) (Nat.div_le_self a b)

theorem computableInPolyTime_mod_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 % p.2) :=
  ((pfst_PL36.prodMk ((psnd_PL36.prodMk computableInPolyTime_div_unary).comp
    computableInPolyTime_mul_unary)).comp computableInPolyTime_sub_unary).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega

theorem computableInPolyTime_isqrt_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.sqrt := by
  let enc := encodeProdList unaryUnit unaryUnit
  have hi1 : ComputableInPolyTime enc unaryUnit (fun q : ℕ × ℕ ↦ q.2 + 1) :=
    psnd_PL36.comp computableInPolyTime_succ_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : ℕ × ℕ ↦ decide ((q.2 + 1) * (q.2 + 1) ≤ q.1)) :=
    (((hi1.prodMk hi1).comp computableInPolyTime_mul_unary).prodMk pfst_PL36).comp
      computableInPolyTime_le_unary
  refine ((computableInPolyTime_id unaryUnit).count_lt hle).of_eq fun n ↦ ?_
  have hpred : (fun i ↦ decide ((i + 1) * (i + 1) ≤ n)) = (fun i ↦ decide (i < Nat.sqrt n)) :=
    funext fun i ↦ by
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ by have := Nat.le_sqrt.mpr h; omega, fun h ↦ Nat.le_sqrt.mp (by omega)⟩
  dsimp only [id_eq]; rw [hpred]; exact count_range_lt_eq n (Nat.sqrt n) (Nat.sqrt_le_self n)

end Computability

end

end PLM36

namespace MO403860H1

open Turing Computability OMA.S_mo_403860

/-! ## Section 1: Pure definitions of `norm` and its building blocks -/

abbrev BList := (id : List Bool → List Bool)

def getEntry (M : List Bool) (n i j : ℕ) : Bool :=
  M.getD (i * n + j) false

def buildList (m : ℕ) (f : ℕ → Bool) : List Bool :=
  (List.range m).map f

def buildMat (n : ℕ) (f : ℕ → ℕ → Bool) : List Bool :=
  (List.range (n * n)).map fun p ↦ f (p / n) (p % n)

def oneHot (n idx : ℕ) : List Bool :=
  (List.range n).map fun i ↦ decide (i = idx)

def firstTrue (n : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range n).filter fun i ↦ (List.range (i + 1)).all fun j ↦ !(P j)).length

def findFirstFalse (L : List Bool) : ℕ :=
  firstTrue L.length fun j ↦ !(L.getD j false)

def parseL (s : List Bool) : ℕ := findFirstFalse s
def parseR (s : List Bool) : ℕ := findFirstFalse (s.drop (parseL s + 1))
def parseMat (s : List Bool) : List Bool := s.drop (parseL s + parseR s + 2)

def layerInit (n k : ℕ) : List Bool :=
  buildMat n fun _ u ↦ decide (u = k)

def layerStep (n : ℕ) (A M L : List Bool) : List Bool :=
  buildMat n fun d u ↦
    if d = 0 then getEntry L n 0 u
    else getEntry L n (d - 1) u ||
      (List.range n).any fun v ↦
        getEntry L n (d - 1) v &&
        (List.range n).any fun r ↦ getEntry A n v r && getEntry M n u r

def buildLayers (n : ℕ) (A M : List Bool) (k : ℕ) : List Bool :=
  iterUnary (fun p ↦ layerStep n A M p.2) (fun _ ↦ layerInit n k) () n

def isRightUnmatched (n : ℕ) (M : List Bool) (r : ℕ) : Bool :=
  !(List.range n).any fun u ↦ getEntry M n u r

def isReachAdj (n : ℕ) (A L : List Bool) (r : ℕ) : Bool :=
  (List.range n).any fun v ↦ getEntry L n (n - 1) v && getEntry A n v r

def canAugment (n : ℕ) (A M L : List Bool) : Bool :=
  (List.range n).any fun r ↦ isRightUnmatched n M r && isReachAdj n A L r

def pickR0 (n : ℕ) (A M L : List Bool) : ℕ :=
  firstTrue n fun r ↦ isRightUnmatched n M r && isReachAdj n A L r

def pickV0 (n : ℕ) (A L : List Bool) (r0 : ℕ) : ℕ :=
  firstTrue n fun v ↦ getEntry L n (n - 1) v && getEntry A n v r0

def minDist (n : ℕ) (L : List Bool) (u : ℕ) : ℕ :=
  firstTrue n fun d ↦ getEntry L n d u

def backtrackStep (n : ℕ) (A L : List Bool) (k : ℕ) (st : List Bool) : List Bool :=
  let u := firstTrue n fun i ↦ st.getD (n * n + i) false
  let r := firstTrue n fun j ↦ st.getD (n * n + n + j) false
  if u = k then st
  else
    let d := minDist n L u
    let rPrev := firstTrue n fun j ↦ getEntry st n u j
    let v := firstTrue n fun v' ↦ getEntry L n (d - 1) v' && getEntry A n v' rPrev
    let M' := buildMat n fun i j ↦
      if i = u && j = rPrev then false
      else if i = u && j = r then true
      else getEntry st n i j
    M' ++ oneHot n v ++ oneHot n rPrev

def backtrackInit (n : ℕ) (A M L : List Bool) : List Bool :=
  let r0 := pickR0 n A M L
  let v0 := pickV0 n A L r0
  buildMat n (getEntry M n) ++ oneHot n v0 ++ oneHot n r0

def runBacktrack (n : ℕ) (A M L : List Bool) (k : ℕ) : List Bool :=
  iterUnary (fun p ↦ backtrackStep n A L k p.2) (fun _ ↦ backtrackInit n A M L) () n

def augmentStep (n : ℕ) (A : List Bool) (k : ℕ) (Mst : List Bool) : List Bool :=
  let ok := Mst.getD (n * n) false
  let L := buildLayers n A Mst k
  if ok && canAugment n A Mst L then
    let st := runBacktrack n A Mst L k
    let rFin := firstTrue n fun j ↦ st.getD (n * n + n + j) false
    let Maug := buildMat n fun i j ↦
      if i = k && j = rFin then true else getEntry st n i j
    Maug ++ [true]
  else
    buildMat n (getEntry Mst n) ++ [false]

def runMatching (n : ℕ) (A : List Bool) : List Bool :=
  iterUnary (fun p ↦ augmentStep n A p.1.2 p.2)
    (fun _ ↦ buildMat n (fun _ _ ↦ false) ++ [true]) () n

def permuteCols (n : ℕ) (A M : List Bool) : List Bool :=
  buildMat n fun i j ↦ (List.range n).any fun r ↦ getEntry A n i r && getEntry M n j r

def offDiag (n : ℕ) (A' : List Bool) : List Bool :=
  buildMat n fun i j ↦ decide (i ≠ j) && getEntry A' n i j

def reachStep (n : ℕ) (D R : List Bool) : List Bool :=
  buildMat n fun i j ↦
    getEntry R n i j ||
      (List.range n).any fun m ↦ getEntry R n i m && getEntry D n m j

def reachClose (n : ℕ) (D : List Bool) : List Bool :=
  iterUnary (fun p ↦ reachStep n D p.2) (fun _ ↦ D) () n

def gadget1 : List Bool := [false, true, false, true, false, true]
def gadget2 : List Bool :=
  [false, true, true, false, true, true, false, true, true, true, true]

def norm (s : List Bool) : List Bool :=
  let l := parseL s
  let r := parseR s
  let A := parseMat s
  if !(decide (l = r)) then gadget1
  else if decide (l = 0) then gadget2
  else if decide (l = 1) then
    if A.getD 0 false then gadget2 else gadget1
  else
    let Mst := runMatching l A
    if !(Mst.getD (l * l) false) then gadget1
    else
      let A' := permuteCols l A Mst
      let D := offDiag l A'
      let R := reachClose l D
      let hasCycle := (List.range l).any fun i ↦ getEntry R l i i
      if hasCycle then
        true :: (List.replicate l true ++ [false] ++ List.replicate l true ++ [false] ++ A')
      else gadget2

/-! ## Section 2: Basic length & indexing lemmas -/

@[simp] lemma length_buildList (m : ℕ) (f : ℕ → Bool) : (buildList m f).length = m := by
  simp [buildList]

@[simp] lemma length_buildMat (n : ℕ) (f : ℕ → ℕ → Bool) : (buildMat n f).length = n * n := by
  simp [buildMat]

@[simp] lemma length_oneHot (n idx : ℕ) : (oneHot n idx).length = n := by
  simp [oneHot]

lemma getEntry_buildMat {n i j : ℕ} (f : ℕ → ℕ → Bool) (hi : i < n) (hj : j < n) :
    getEntry (buildMat n f) n i j = f i j := by
  have hn : 0 < n := by omega
  have hlt : i * n + j < n * n := by nlinarith
  simp only [getEntry, buildMat, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
  have hdiv : (i * n + j) / n = i := by
    rw [mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (i * n + j) % n = j := by
    rw [mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

lemma getD_oneHot {n idx i : ℕ} (hi : i < n) : (oneHot n idx).getD i false = decide (i = idx) := by
  simp [oneHot, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

lemma firstTrue_eq_of_spec {n j₀ : ℕ} {P : ℕ → Bool}
    (hj₀ : j₀ < n) (hP : P j₀ = true) (hmin : ∀ j < j₀, P j = false) :
    firstTrue n P = j₀ := by
  unfold firstTrue
  have hfilt : (List.range n).filter (fun i ↦ (List.range (i + 1)).all fun j ↦ !(P j)) =
      List.range j₀ := by
    have hsplit : List.range n = List.range j₀ ++ (j₀ :: (List.range (n - j₀ - 1)).map (j₀ + 1 + ·)) := by
      have h1 : n = j₀ + (1 + (n - j₀ - 1)) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_add]
      simp [List.range_one]
    rw [hsplit, List.filter_append, List.filter_cons]
    have hleft : (List.range j₀).filter (fun i ↦ (List.range (i + 1)).all fun j ↦ !(P j)) =
        List.range j₀ := List.filter_eq_self.mpr fun i hi ↦ by
      rw [List.mem_range] at hi
      rw [List.all_eq_true]
      intro j hj; rw [List.mem_range] at hj
      simp [hmin j (by omega)]
    have hmid : ((List.range (j₀ + 1)).all fun j ↦ !(P j)) = false := by
      rw [List.all_eq_false]
      exact ⟨j₀, List.mem_range.mpr (by omega), by simp [hP]⟩
    have hright : ((List.range (n - j₀ - 1)).map (j₀ + 1 + ·)).filter
        (fun i ↦ (List.range (i + 1)).all fun j ↦ !(P j)) = [] :=
      List.filter_eq_nil_iff.mpr fun i hi ↦ by
        simp only [List.mem_map, List.mem_range] at hi
        rcases hi with ⟨t, _, rfl⟩
        have hfalse : ((List.range (j₀ + 1 + t + 1)).all fun j ↦ !(P j)) = false := by
          rw [List.all_eq_false]
          exact ⟨j₀, List.mem_range.mpr (by omega), by simp [hP]⟩
        simp [hfalse]
    simp [hleft, hmid, hright]
  rw [hfilt, List.length_range]

lemma firstTrue_spec {n : ℕ} {P : ℕ → Bool} (hex : (List.range n).any P = true) :
    firstTrue n P < n ∧ P (firstTrue n P) = true ∧ ∀ j < firstTrue n P, P j = false := by
  have hex' : ∃ j, j < n ∧ P j = true := by
    rw [List.any_eq_true] at hex
    rcases hex with ⟨j, hj, hP⟩
    exact ⟨j, List.mem_range.mp hj, hP⟩
  classical
  let j₀ := Nat.find hex'
  have hj₀ := Nat.find_spec hex'
  have hmin : ∀ j < j₀, P j = false := fun j hj ↦ by
    have := Nat.find_min hex' hj
    cases h : P j
    · rfl
    · exact absurd ⟨by omega, h⟩ this
  have heq : firstTrue n P = j₀ := firstTrue_eq_of_spec hj₀.1 hj₀.2 hmin
  rw [heq]; exact ⟨hj₀.1, hj₀.2, hmin⟩

lemma findFirstFalse_replicate_append (k : ℕ) (rest : List Bool) :
    findFirstFalse (List.replicate k true ++ false :: rest) = k := by
  unfold findFirstFalse
  exact firstTrue_eq_of_spec
    (by simp)
    (by simp [List.getD_eq_getElem?_getD])
    (fun j hj ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hj])

lemma firstTrue_le (n : ℕ) (P : ℕ → Bool) : firstTrue n P ≤ n := by
  unfold firstTrue
  exact (List.length_filter_le _ _).trans (by simp)

lemma parseL_le (s : List Bool) : parseL s ≤ s.length := firstTrue_le _ _

lemma parseR_le (s : List Bool) : parseR s ≤ s.length :=
  (firstTrue_le _ _).trans (by simp)

lemma parseMat_length_le (s : List Bool) : (parseMat s).length ≤ s.length := by
  simp [parseMat]

lemma parse_encode {l r : ℕ} (A : Fin l → Fin r → Bool) :
    parseL (encode A) = l ∧ parseR (encode A) = r ∧
      parseMat (encode A) = (List.ofFn fun i : Fin l ↦ List.ofFn (A i)).flatten := by
  have he : encode A =
      List.replicate l true ++ false :: (List.replicate r true ++ false ::
        (List.ofFn fun i : Fin l ↦ List.ofFn (A i)).flatten) := by
    simp [encode, List.append_assoc]
  have hL : parseL (encode A) = l := by
    rw [he]; exact findFirstFalse_replicate_append l _
  have hR : parseR (encode A) = r := by
    unfold parseR; rw [hL, he]
    have hd : (List.replicate l true ++ false :: (List.replicate r true ++ false ::
        (List.ofFn fun i : Fin l ↦ List.ofFn (A i)).flatten)).drop (l + 1) =
        List.replicate r true ++ false ::
          (List.ofFn fun i : Fin l ↦ List.ofFn (A i)).flatten := by
      have hlen : (List.replicate l true ++ [false]).length = l + 1 := by simp
      rw [← List.singleton_append, ← List.append_assoc, ← hlen, List.drop_left]
    rw [hd]; exact findFirstFalse_replicate_append r _
  have hM : parseMat (encode A) = (List.ofFn fun i : Fin l ↦ List.ofFn (A i)).flatten := by
    unfold parseMat; rw [hL, hR, he]
    have hlen : (List.replicate l true ++ [false] ++ List.replicate r true ++ [false]).length =
        l + r + 2 := by simp; omega
    have hre : List.replicate l true ++ false :: (List.replicate r true ++ false ::
        (List.ofFn fun i : Fin l ↦ List.ofFn (A i)).flatten) =
        (List.replicate l true ++ [false] ++ List.replicate r true ++ [false]) ++
          (List.ofFn fun i : Fin l ↦ List.ofFn (A i)).flatten := by
      simp [List.append_assoc]
    rw [hre, ← hlen, List.drop_left]
  exact ⟨hL, hR, hM⟩

lemma length_layerInit (n k : ℕ) : (layerInit n k).length = n * n := by simp [layerInit]
lemma length_layerStep (n : ℕ) (A M L : List Bool) : (layerStep n A M L).length = n * n := by
  simp [layerStep]
lemma length_buildLayers (n : ℕ) (A M : List Bool) (k : ℕ) :
    (buildLayers n A M k).length = n * n := by
  cases n with
  | zero => simp [buildLayers, layerInit]
  | succ m => simp [buildLayers, length_layerStep]

lemma length_backtrackInit (n : ℕ) (A M L : List Bool) :
    (backtrackInit n A M L).length = n * n + 2 * n := by
  simp [backtrackInit]; omega

lemma length_backtrackStep (n : ℕ) (A L : List Bool) (k : ℕ) (st : List Bool)
    (h : st.length = n * n + 2 * n) : (backtrackStep n A L k st).length = n * n + 2 * n := by
  unfold backtrackStep
  dsimp only
  split_ifs
  · exact h
  · simp; omega

lemma length_iter_backtrackStep (n : ℕ) (A L : List Bool) (k : ℕ) (init : List Bool)
    (h : init.length = n * n + 2 * n) (j : ℕ) :
    (iterUnary (fun p ↦ backtrackStep n A L k p.2) (fun _ ↦ init) () j).length =
      n * n + 2 * n := by
  induction j with
  | zero => exact h
  | succ j ih => exact length_backtrackStep n A L k _ ih

lemma length_augmentStep (n : ℕ) (A : List Bool) (k : ℕ) (Mst : List Bool) :
    (augmentStep n A k Mst).length = n * n + 1 := by
  unfold augmentStep; dsimp only; split_ifs <;> simp

lemma length_runMatching (n : ℕ) (A : List Bool) : (runMatching n A).length = n * n + 1 := by
  cases n with
  | zero => simp [runMatching]
  | succ m => simp [runMatching, length_augmentStep]

lemma length_iter_runMatching (n : ℕ) (A : List Bool) (j : ℕ) :
    (iterUnary (fun p ↦ augmentStep n A p.1.2 p.2)
      (fun _ ↦ buildMat n (fun _ _ ↦ false) ++ [true]) () j).length = n * n + 1 := by
  cases j with
  | zero => simp
  | succ m => simp [length_augmentStep]

lemma length_iter_reachClose (n : ℕ) (D : List Bool) (hD : D.length = n * n) (j : ℕ) :
    (iterUnary (fun p ↦ reachStep n D p.2) (fun _ ↦ D) () j).length = n * n := by
  cases j with
  | zero => exact hD
  | succ m => simp [reachStep]

/-! ## Section 3: `ComputableInPolyTime` proofs for `norm` -/

section Poly

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

private lemma cip_listAppend {a b : α → List Bool}
    (ha : ComputableInPolyTime ea BList a) (hb : ComputableInPolyTime ea BList b) :
    ComputableInPolyTime ea BList (fun x ↦ a x ++ b x) := by
  let step : (α × ℕ) × List Bool → List Bool :=
    fun p ↦ (a p.1.1).reverse.getD p.1.2 false :: p.2
  have hinv : ∀ x k, k ≤ (a x).length →
      iterUnary step b x k = (a x).drop ((a x).length - k) ++ b x := fun x k hk ↦ by
    induction k with
    | zero => simp [iterUnary]
    | succ k ih =>
      have hk' : k ≤ (a x).length := by omega
      rw [iterUnary_succ, ih hk']
      dsimp only [step]
      have hidx : (a x).length - 1 - k < (a x).length := by omega
      have hget : (a x).reverse.getD k false = (a x)[(a x).length - 1 - k]'hidx := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
        simp [hidx]
      rw [hget]
      have hdrop : (a x).drop ((a x).length - (k + 1)) =
          (a x)[(a x).length - 1 - k]'hidx :: (a x).drop ((a x).length - k) := by
        have heq : (a x).length - (k + 1) = (a x).length - 1 - k := by omega
        rw [heq, List.drop_eq_getElem_cons hidx]
        have hsucc : (a x).length - 1 - k + 1 = (a x).length - k := by omega
        rw [hsucc]
      rw [hdrop, List.cons_append]
  rcases ha.exists_output_length_poly with ⟨Ba, hBa⟩
  rcases hb.exists_output_length_poly with ⟨Bb, hBb⟩
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) BList) BList step :=
    ((((((pfst_PL36.comp pfst_PL36).comp (ha.comp computableInPolyTime_list_reverse)).prodMk
      (pfst_PL36.comp psnd_PL36)).comp computableInPolyTime_list_getD).prodMk psnd_PL36).comp
      computableInPolyTime_list_cons)
  have hlen : ComputableInPolyTime ea unaryUnit (fun x ↦ (a x).length) :=
    ha.comp (computableInPolyTime_length BList)
  refine (hlen.iterate_unary hb hstep (Ba + Bb) fun x j hj ↦ ?_).of_eq fun x ↦ by
    rw [hinv x (a x).length le_rfl]; simp
  rw [hinv x j hj]
  simp only [List.length_append, List.length_drop, Polynomial.eval_add]
  have h1 : (a x).length ≤ Ba.eval (ea x).length := by simpa [BList] using hBa x
  have h2 : (b x).length ≤ Bb.eval (ea x).length := by simpa [BList] using hBb x
  omega

private lemma cip_listDrop {L : α → List Bool} {k : α → ℕ}
    (hL : ComputableInPolyTime ea BList L) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea BList (fun x ↦ (L x).drop (k x)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (j : ℕ) (xs : List Bool), (xs.drop j).tail = xs.drop (j + 1) := fun j ↦ by
    induction j with
    | zero => intro xs; cases xs <;> rfl
    | succ _ ih => intro xs; cases xs with | nil => rfl | cons _ t => exact ih t
  have hinv : ∀ x j, iterUnary step L x j = (L x).drop j := fun x j ↦ by
    induction j with | zero => rfl | succ j ih => rw [iterUnary_succ, ih]; exact htail_drop j (L x)
  rcases hL.exists_output_length_poly with ⟨BL, hBL⟩
  refine (hk.iterate_unary hL (psnd_PL36.comp computableInPolyTime_list_tail) BL fun x j _ ↦ ?_).of_eq
    fun x ↦ hinv x (k x)
  change (iterUnary step L x j).length ≤ _
  rw [hinv x j]
  exact (show ((L x).drop j).length ≤ (L x).length by rw [List.length_drop]; omega).trans
    (by simpa [BList] using hBL x)

private lemma cip_buildList {m : α → ℕ} {P : α × ℕ → Bool}
    (hm : ComputableInPolyTime ea unaryUnit m)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea BList (fun x ↦ buildList (m x) (fun i ↦ P (x, i))) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ P p.1 :: p.2
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      ((List.range k).map fun i ↦ P (x, i)).reverse := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  rcases hm.exists_output_length_poly with ⟨Bm, hBm⟩
  have hiter := hm.iterate_unary (pconst_PL36 [])
    (((pfst_PL36.comp hP).prodMk psnd_PL36).comp computableInPolyTime_list_cons) Bm
    fun x j hj ↦ by
      change (iterUnary step (fun _ ↦ []) x j).length ≤ _
      rw [hinv x j]; simp only [List.length_reverse, List.length_map, List.length_range]
      exact hj.trans (by simpa [length_unaryUnit] using hBm x)
  exact (hiter.comp computableInPolyTime_list_reverse).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]
    change (iterUnary step (fun _ ↦ []) x (m x)).reverse = _
    rw [hinv x (m x)]; simp [buildList]

private lemma cip_buildMat {n : α → ℕ} {P : (α × ℕ) × ℕ → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hP : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) encodeBool P) :
    ComputableInPolyTime ea BList (fun x ↦ buildMat (n x) (fun i j ↦ P ((x, i), j))) := by
  have hm : ComputableInPolyTime ea unaryUnit (fun x ↦ n x * n x) :=
    (hn.prodMk hn).comp computableInPolyTime_mul_unary
  have hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p ↦ P ((p.1, p.2 / n p.1), p.2 % n p.1)) :=
    (((pfst_PL36.prodMk ((psnd_PL36.prodMk (pfst_PL36.comp hn)).comp computableInPolyTime_div_unary)).prodMk
      ((psnd_PL36.prodMk (pfst_PL36.comp hn)).comp computableInPolyTime_mod_unary)).comp hP)
  exact cip_buildList hm hQ

private lemma cip_getEntry {M : α → List Bool} {n i j : α → ℕ}
    (hM : ComputableInPolyTime ea BList M)
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hi : ComputableInPolyTime ea unaryUnit i)
    (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x ↦ getEntry (M x) (n x) (i x) (j x)) :=
  (hM.prodMk (((hi.prodMk hn).comp computableInPolyTime_mul_unary).prodMk hj |>.comp
    computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD

private lemma cip_getD {M : α → List Bool} {k : α → ℕ}
    (hM : ComputableInPolyTime ea BList M) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (M x).getD (k x) false) :=
  (hM.prodMk hk).comp computableInPolyTime_list_getD

private lemma cip_add {a b : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ a x + b x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary

private lemma cip_mul {a b : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ a x * b x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary

private lemma cip_sub {a b : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ a x - b x) :=
  (ha.prodMk hb).comp computableInPolyTime_sub_unary

private lemma cip_eq {a b : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (a x = b x)) :=
  (ha.prodMk hb).comp computableInPolyTime_eq_unary

private lemma cip_ne {a b : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (a x ≠ b x)) :=
  (cip_eq ha hb).not.of_eq fun x ↦ by simp

private lemma cip_oneHot {n idx : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea BList (fun x ↦ oneHot (n x) (idx x)) :=
  cip_buildList hn (cip_eq psnd_PL36 (pfst_PL36.comp hidx))

private lemma cip_firstTrue {n : α → ℕ} {P : α × ℕ → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrue (n x) (fun i ↦ P (x, i))) :=
  hn.count_lt
    ((cip_add psnd_PL36 (pconst_PL36 1)).forall_lt
      ((pfst_PL36.comp pfst_PL36).prodMk psnd_PL36 |>.comp hP |>.not))

private lemma cip_findFirstFalse {L : α → List Bool}
    (hL : ComputableInPolyTime ea BList L) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ findFirstFalse (L x)) :=
  cip_firstTrue (hL.comp (computableInPolyTime_length BList))
    ((cip_getD (pfst_PL36.comp hL) psnd_PL36).not)

private lemma cip_parseL : ComputableInPolyTime BList unaryUnit parseL :=
  cip_findFirstFalse (computableInPolyTime_id BList)

private lemma cip_parseR : ComputableInPolyTime BList unaryUnit parseR :=
  cip_findFirstFalse (cip_listDrop (computableInPolyTime_id BList) (cip_add cip_parseL (pconst_PL36 1)))

private lemma cip_parseMat : ComputableInPolyTime BList BList parseMat :=
  cip_listDrop (computableInPolyTime_id BList) (cip_add (cip_add cip_parseL cip_parseR) (pconst_PL36 2))

private lemma cip_replicate {k : α → ℕ} (hk : ComputableInPolyTime ea unaryUnit k) (b : Bool) :
    ComputableInPolyTime ea BList (fun x ↦ List.replicate (k x) b) :=
  hk.comp (replicate_const b)

private lemma cip_cons {b : α → Bool} {L : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hL : ComputableInPolyTime ea BList L) :
    ComputableInPolyTime ea BList (fun x ↦ b x :: L x) :=
  (hb.prodMk hL).comp computableInPolyTime_list_cons

private lemma cip_sq_bound (n : α → ℕ) (hn : ComputableInPolyTime ea unaryUnit n) :
    ∃ B : Polynomial ℕ, ∀ x, n x * n x ≤ B.eval (ea x).length := by
  rcases hn.exists_output_length_poly with ⟨Bn, hBn⟩
  refine ⟨Bn * Bn, fun x ↦ ?_⟩
  simp only [Polynomial.eval_mul]
  have h : n x ≤ Bn.eval (ea x).length := by simpa [length_unaryUnit] using hBn x
  exact Nat.mul_le_mul h h

private lemma cip_buildLayers :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit BList) BList) unaryUnit)
      BList (fun p ↦ buildLayers p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList (encodeProdList unaryUnit BList) BList) unaryUnit
  let hn : ((ℕ × List Bool) × List Bool) × ℕ → ℕ := fun p ↦ p.1.1.1
  let hA : ((ℕ × List Bool) × List Bool) × ℕ → List Bool := fun p ↦ p.1.1.2
  let hM : ((ℕ × List Bool) × List Bool) × ℕ → List Bool := fun p ↦ p.1.2
  let hk : ((ℕ × List Bool) × List Bool) × ℕ → ℕ := fun p ↦ p.2
  have p_n : ComputableInPolyTime enc unaryUnit hn := pfst_PL36.comp (pfst_PL36.comp pfst_PL36)
  have p_A : ComputableInPolyTime enc BList hA := pfst_PL36.comp (pfst_PL36.comp psnd_PL36)
  have p_M : ComputableInPolyTime enc BList hM := pfst_PL36.comp psnd_PL36
  have p_k : ComputableInPolyTime enc unaryUnit hk := psnd_PL36
  have p_init : ComputableInPolyTime enc BList (fun x ↦ layerInit (hn x) (hk x)) :=
    cip_buildMat p_n (cip_eq psnd_PL36 (pfst_PL36.comp (pfst_PL36.comp p_k)))
  have p_step : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) BList) BList
      (fun q ↦ layerStep (hn q.1.1) (hA q.1.1) (hM q.1.1) q.2) := by
    let encQ := encodeProdList (encodeProdList enc unaryUnit) BList
    let qn : ComputableInPolyTime encQ unaryUnit (fun q ↦ hn q.1.1) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        ((pfst_PL36 (ea := enc) (eb := unaryUnit)).comp p_n)
    let qA : ComputableInPolyTime encQ BList (fun q ↦ hA q.1.1) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        ((pfst_PL36 (ea := enc) (eb := unaryUnit)).comp p_A)
    let qM : ComputableInPolyTime encQ BList (fun q ↦ hM q.1.1) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        ((pfst_PL36 (ea := enc) (eb := unaryUnit)).comp p_M)
    let qL : ComputableInPolyTime encQ BList Prod.snd :=
      psnd_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)
    let encQU := encodeProdList encQ unaryUnit
    let encQUU := encodeProdList encQU unaryUnit
    let qd : ComputableInPolyTime encQUU unaryUnit (fun s ↦ s.1.2) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp (psnd_PL36 (ea := encQ) (eb := unaryUnit))
    let qu : ComputableInPolyTime encQUU unaryUnit Prod.snd :=
      psnd_PL36 (ea := encQU) (eb := unaryUnit)
    let sn : ComputableInPolyTime encQUU unaryUnit (fun s ↦ hn s.1.1.1.1) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp
        ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qn)
    let sA : ComputableInPolyTime encQUU BList (fun s ↦ hA s.1.1.1.1) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp
        ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qA)
    let sM : ComputableInPolyTime encQUU BList (fun s ↦ hM s.1.1.1.1) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp
        ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qM)
    let sL : ComputableInPolyTime encQUU BList (fun s ↦ s.1.1.2) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp
        ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qL)
    let qP : ComputableInPolyTime encQUU encodeBool _ :=
      ComputableInPolyTime.ite (cip_eq qd (pconst_PL36 0))
        (cip_getEntry sL sn (pconst_PL36 0) qu)
        ((cip_getEntry sL sn (cip_sub qd (pconst_PL36 1)) qu).or
          (sn.exists_lt
            ((cip_getEntry (pfst_PL36.comp sL) (pfst_PL36.comp sn)
                (cip_sub (pfst_PL36.comp qd) (pconst_PL36 1)) psnd_PL36).and
              ((pfst_PL36.comp sn).exists_lt
                ((cip_getEntry (pfst_PL36.comp (pfst_PL36.comp sA))
                    (pfst_PL36.comp (pfst_PL36.comp sn)) (pfst_PL36.comp psnd_PL36) psnd_PL36).and
                  (cip_getEntry (pfst_PL36.comp (pfst_PL36.comp sM))
                    (pfst_PL36.comp (pfst_PL36.comp sn))
                    (pfst_PL36.comp (pfst_PL36.comp qu)) psnd_PL36))))))
    exact (cip_buildMat qn qP).of_eq fun q ↦ by
      dsimp only [layerStep, qP, qd, qu, sn, sA, sM, sL]
      congr 1; funext d u
      by_cases hd0 : d = 0 <;> simp [hd0]
  exact (p_n.iterate_unary p_init p_step (Polynomial.X * Polynomial.X) fun x j _ ↦ by
    cases j with
    | zero =>
      simp only [iterUnary_zero, length_layerInit, Polynomial.eval_mul, Polynomial.eval_X,
        enc, length_encodeProdList, length_unaryUnit, hn]
      nlinarith
    | succ m =>
      simp only [iterUnary_succ, length_layerStep, Polynomial.eval_mul, Polynomial.eval_X,
        enc, length_encodeProdList, length_unaryUnit, hn]
      nlinarith).of_eq fun x ↦ by
    dsimp only [buildLayers, hn, hA, hM, hk]
    have heq : ∀ j,
        iterUnary (fun q ↦ layerStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2)
          (fun y ↦ layerInit y.1.1.1 y.2) x j =
        iterUnary (fun p ↦ layerStep x.1.1.1 x.1.1.2 x.1.2 p.2)
          (fun _ ↦ layerInit x.1.1.1 x.2) () j := fun j ↦ by
      induction j with | zero => rfl | succ m ih => simp [iterUnary_succ, ih]
    exact heq x.1.1.1

private lemma cip_isRightUnmatched {n : α → ℕ} {M : α → List Bool} {r : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hM : ComputableInPolyTime ea BList M)
    (hr : ComputableInPolyTime ea unaryUnit r) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isRightUnmatched (n x) (M x) (r x)) :=
  (hn.exists_lt (cip_getEntry (pfst_PL36.comp hM) (pfst_PL36.comp hn)
    psnd_PL36 (pfst_PL36.comp hr))).not

private lemma cip_isReachAdj {n : α → ℕ} {A L : α → List Bool} {r : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hA : ComputableInPolyTime ea BList A)
    (hL : ComputableInPolyTime ea BList L)
    (hr : ComputableInPolyTime ea unaryUnit r) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isReachAdj (n x) (A x) (L x) (r x)) :=
  hn.exists_lt
    ((cip_getEntry (pfst_PL36.comp hL) (pfst_PL36.comp hn)
        (cip_sub (pfst_PL36.comp hn) (pconst_PL36 1)) psnd_PL36).and
      (cip_getEntry (pfst_PL36.comp hA) (pfst_PL36.comp hn) psnd_PL36 (pfst_PL36.comp hr)))

private lemma cip_runMatching :
    ComputableInPolyTime (encodeProdList unaryUnit BList) BList
      (fun p ↦ runMatching p.1 p.2) := by
  let enc := encodeProdList unaryUnit BList
  have p_n : ComputableInPolyTime enc unaryUnit Prod.fst := pfst_PL36
  have p_A : ComputableInPolyTime enc BList Prod.snd := psnd_PL36
  have p_init : ComputableInPolyTime enc BList
      (fun x ↦ buildMat x.1 (fun _ _ ↦ false) ++ [true]) :=
    cip_listAppend (cip_buildMat p_n (pconst_PL36 false)) (pconst_PL36 [true])
  have p_augStep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) BList) BList
      (fun q ↦ augmentStep q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    let encQ := encodeProdList (encodeProdList enc unaryUnit) BList
    let qn : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.1.1) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        ((pfst_PL36 (ea := enc) (eb := unaryUnit)).comp p_n)
    let qA : ComputableInPolyTime encQ BList (fun q ↦ q.1.1.2) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        ((pfst_PL36 (ea := enc) (eb := unaryUnit)).comp p_A)
    let qk : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        (psnd_PL36 (ea := enc) (eb := unaryUnit))
    let qM : ComputableInPolyTime encQ BList Prod.snd :=
      psnd_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)
    let qL := (((qn.prodMk qA).prodMk qM).prodMk qk).comp cip_buildLayers
    let qOk := cip_getD qM (cip_mul qn qn)
    let qCan := qn.exists_lt
      ((cip_isRightUnmatched (pfst_PL36.comp qn) (pfst_PL36.comp qM) psnd_PL36).and
        (cip_isReachAdj (pfst_PL36.comp qn) (pfst_PL36.comp qA) (pfst_PL36.comp qL) psnd_PL36))
    let qR0 := cip_firstTrue qn
      ((cip_isRightUnmatched (pfst_PL36.comp qn) (pfst_PL36.comp qM) psnd_PL36).and
        (cip_isReachAdj (pfst_PL36.comp qn) (pfst_PL36.comp qA) (pfst_PL36.comp qL) psnd_PL36))
    let qV0 := cip_firstTrue qn
      ((cip_getEntry (pfst_PL36.comp qL) (pfst_PL36.comp qn)
          (cip_sub (pfst_PL36.comp qn) (pconst_PL36 1)) psnd_PL36).and
        (cip_getEntry (pfst_PL36.comp qA) (pfst_PL36.comp qn) psnd_PL36 (pfst_PL36.comp qR0)))
    let qBtInit := cip_listAppend
      (cip_listAppend
        (cip_buildMat qn (cip_getEntry (pfst_PL36.comp (pfst_PL36.comp qM))
          (pfst_PL36.comp (pfst_PL36.comp qn)) (pfst_PL36.comp psnd_PL36) psnd_PL36))
        (cip_oneHot qn qV0))
      (cip_oneHot qn qR0)
    let qBtStep : ComputableInPolyTime
        (encodeProdList (encodeProdList encQ unaryUnit) BList) BList
        (fun b ↦ backtrackStep b.1.1.1.1.1 b.1.1.1.1.2
          (buildLayers b.1.1.1.1.1 b.1.1.1.1.2 b.1.1.2 b.1.1.1.2) b.1.1.1.2 b.2) := by
      let encB := encodeProdList (encodeProdList encQ unaryUnit) BList
      let bSt : ComputableInPolyTime encB BList Prod.snd :=
        psnd_PL36 (ea := encodeProdList encQ unaryUnit) (eb := BList)
      let bn : ComputableInPolyTime encB unaryUnit (fun b ↦ b.1.1.1.1.1) :=
        (pfst_PL36 (ea := encodeProdList encQ unaryUnit) (eb := BList)).comp
          ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qn)
      let bA : ComputableInPolyTime encB BList (fun b ↦ b.1.1.1.1.2) :=
        (pfst_PL36 (ea := encodeProdList encQ unaryUnit) (eb := BList)).comp
          ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qA)
      let bL : ComputableInPolyTime encB BList _ :=
        (pfst_PL36 (ea := encodeProdList encQ unaryUnit) (eb := BList)).comp
          ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qL)
      let bk : ComputableInPolyTime encB unaryUnit (fun b ↦ b.1.1.1.2) :=
        (pfst_PL36 (ea := encodeProdList encQ unaryUnit) (eb := BList)).comp
          ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qk)
      let bU := cip_firstTrue bn
        (cip_getD (pfst_PL36.comp bSt) (cip_add (cip_mul (pfst_PL36.comp bn) (pfst_PL36.comp bn)) psnd_PL36))
      let bR := cip_firstTrue bn
        (cip_getD (pfst_PL36.comp bSt)
          (cip_add (cip_add (cip_mul (pfst_PL36.comp bn) (pfst_PL36.comp bn)) (pfst_PL36.comp bn)) psnd_PL36))
      let bD := cip_firstTrue bn
        (cip_getEntry (pfst_PL36.comp bL) (pfst_PL36.comp bn) psnd_PL36 (pfst_PL36.comp bU))
      let bRPrev := cip_firstTrue bn
        (cip_getEntry (pfst_PL36.comp bSt) (pfst_PL36.comp bn) (pfst_PL36.comp bU) psnd_PL36)
      let bV := cip_firstTrue bn
        ((cip_getEntry (pfst_PL36.comp bL) (pfst_PL36.comp bn)
            (cip_sub (pfst_PL36.comp bD) (pconst_PL36 1)) psnd_PL36).and
          (cip_getEntry (pfst_PL36.comp bA) (pfst_PL36.comp bn) psnd_PL36 (pfst_PL36.comp bRPrev)))
      let bM' := cip_buildMat bn
        (ComputableInPolyTime.ite
          ((cip_eq (pfst_PL36.comp psnd_PL36) (pfst_PL36.comp (pfst_PL36.comp bU))).and
            (cip_eq psnd_PL36 (pfst_PL36.comp (pfst_PL36.comp bRPrev))))
          (pconst_PL36 false)
          (ComputableInPolyTime.ite
            ((cip_eq (pfst_PL36.comp psnd_PL36) (pfst_PL36.comp (pfst_PL36.comp bU))).and
              (cip_eq psnd_PL36 (pfst_PL36.comp (pfst_PL36.comp bR))))
            (pconst_PL36 true)
            (cip_getEntry (pfst_PL36.comp (pfst_PL36.comp bSt)) (pfst_PL36.comp (pfst_PL36.comp bn))
              (pfst_PL36.comp psnd_PL36) psnd_PL36)))
      refine (ComputableInPolyTime.ite (cip_eq bU bk) bSt
        (cip_listAppend (cip_listAppend bM' (cip_oneHot bn bV)) (cip_oneHot bn bRPrev))).of_eq fun b ↦ ?_
      dsimp only [backtrackStep, minDist, bU, bR, bD, bRPrev, bV, bM']
      by_cases h1 : firstTrue b.1.1.1.1.1 (fun i ↦ b.2.getD (b.1.1.1.1.1 * b.1.1.1.1.1 + i) false) = b.1.1.1.2
      · simp [h1]
      · simp [h1]
    let qRunBt := (qn.iterate_unary qBtInit qBtStep
      (Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X) fun x j _ ↦ by
        have hlen : ∀ (init : ((ℕ × List Bool) × ℕ) × List Bool → List Bool),
            (init x).length = x.1.1.1 * x.1.1.1 + 2 * x.1.1.1 →
            ∀ t, (iterUnary (fun b ↦ backtrackStep b.1.1.1.1.1 b.1.1.1.1.2
              (buildLayers b.1.1.1.1.1 b.1.1.1.1.2 b.1.1.2 b.1.1.1.2) b.1.1.1.2 b.2)
              init x t).length = x.1.1.1 * x.1.1.1 + 2 * x.1.1.1 := fun init h0 t ↦ by
          induction t with
          | zero => exact h0
          | succ m ih => exact length_backtrackStep _ _ _ _ _ ih
        rw [hlen _ (by simp; omega) j]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          length_encodeProdList, length_unaryUnit, enc, BList, id_eq]
        have hle_sum : x.1.1.1 ≤ (encQ x).length := by
          simp only [encQ, enc, length_encodeProdList, length_unaryUnit, BList, id_eq]; omega
        exact Nat.add_le_add (Nat.mul_le_mul hle_sum hle_sum)
          (Nat.mul_le_mul_left 2 hle_sum)).of_eq fun x ↦ by
      have heq : ∀ j,
          iterUnary (fun b ↦ backtrackStep b.1.1.1.1.1 b.1.1.1.1.2
            (buildLayers b.1.1.1.1.1 b.1.1.1.1.2 b.1.1.2 b.1.1.1.2) b.1.1.1.2 b.2)
            (fun y ↦ backtrackInit y.1.1.1 y.1.1.2 y.2
              (buildLayers y.1.1.1 y.1.1.2 y.2 y.1.2)) x j =
          iterUnary (fun p ↦ backtrackStep x.1.1.1 x.1.1.2
            (buildLayers x.1.1.1 x.1.1.2 x.2 x.1.2) x.1.2 p.2)
            (fun _ ↦ backtrackInit x.1.1.1 x.1.1.2 x.2
              (buildLayers x.1.1.1 x.1.1.2 x.2 x.1.2)) () j := fun j ↦ by
        induction j with | zero => rfl | succ m ih => simp [iterUnary_succ, ih]
      exact heq x.1.1.1
    let qRFin := cip_firstTrue qn
      (cip_getD (pfst_PL36.comp qRunBt)
        (cip_add (cip_add (cip_mul (pfst_PL36.comp qn) (pfst_PL36.comp qn)) (pfst_PL36.comp qn)) psnd_PL36))
    let qMaug := cip_buildMat qn
      (ComputableInPolyTime.ite
        ((cip_eq (pfst_PL36.comp psnd_PL36) (pfst_PL36.comp (pfst_PL36.comp qk))).and
          (cip_eq psnd_PL36 (pfst_PL36.comp (pfst_PL36.comp qRFin))))
        (pconst_PL36 true)
        (cip_getEntry (pfst_PL36.comp (pfst_PL36.comp qRunBt)) (pfst_PL36.comp (pfst_PL36.comp qn))
          (pfst_PL36.comp psnd_PL36) psnd_PL36))
    let qYes := cip_listAppend qMaug (pconst_PL36 [true])
    let qNo := cip_listAppend
      (cip_buildMat qn (cip_getEntry (pfst_PL36.comp (pfst_PL36.comp qM))
        (pfst_PL36.comp (pfst_PL36.comp qn)) (pfst_PL36.comp psnd_PL36) psnd_PL36))
      (pconst_PL36 [false])
    exact (ComputableInPolyTime.ite (qOk.and qCan) qYes qNo).of_eq fun q ↦ by
      unfold augmentStep
      dsimp only [qOk, qCan, qYes, qNo, qMaug, qRFin, qRunBt, qBtInit, qR0, qV0, qL,
        canAugment, pickR0, pickV0, minDist, isRightUnmatched, isReachAdj, runBacktrack]
      by_cases hcond : (q.2.getD (q.1.1.1 * q.1.1.1) false &&
          (List.range q.1.1.1).any fun r ↦
            !(List.range q.1.1.1).any (fun u ↦ getEntry q.2 q.1.1.1 u r) &&
            (List.range q.1.1.1).any fun v ↦
              getEntry (buildLayers q.1.1.1 q.1.1.2 q.2 q.1.2) q.1.1.1 (q.1.1.1 - 1) v &&
              getEntry q.1.1.2 q.1.1.1 v r) = true
      · simp [hcond, List.append_assoc]
      · simp [hcond]
  exact (p_n.iterate_unary p_init p_augStep
    (Polynomial.X * Polynomial.X + Polynomial.C 1) fun x j _ ↦ by
      have hlen := length_iter_runMatching x.1 x.2 j
      have hle : (iterUnary (fun p ↦ augmentStep x.1 x.2 p.1.2 p.2)
          (fun _ ↦ buildMat x.1 (fun _ _ ↦ false) ++ [true]) () j).length = x.1 * x.1 + 1 := hlen
      rw [show (iterUnary (fun q ↦ augmentStep q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun y ↦ buildMat y.1 (fun _ _ ↦ false) ++ [true]) x j).length = x.1 * x.1 + 1 by
        induction j with
        | zero => simp
        | succ m _ => simp [iterUnary_succ, length_augmentStep]]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        enc, length_encodeProdList, length_unaryUnit, BList, id_eq]
      nlinarith).of_eq fun x ↦ by
    dsimp only [runMatching]
    have heq : ∀ j, iterUnary (fun q ↦ augmentStep q.1.1.1 q.1.1.2 q.1.2 q.2)
        (fun y ↦ buildMat y.1 (fun _ _ ↦ false) ++ [true]) x j =
        iterUnary (fun p ↦ augmentStep x.1 x.2 p.1.2 p.2)
        (fun _ ↦ buildMat x.1 (fun _ _ ↦ false) ++ [true]) () j := fun j ↦ by
      induction j with | zero => rfl | succ m ih => simp [iterUnary_succ, ih]
    exact heq x.1

private lemma cip_reachClose :
    ComputableInPolyTime (encodeProdList unaryUnit BList) BList
      (fun p ↦ reachClose p.1 p.2) := by
  let enc := encodeProdList unaryUnit BList
  have p_n : ComputableInPolyTime enc unaryUnit Prod.fst := pfst_PL36
  have p_D : ComputableInPolyTime enc BList Prod.snd := psnd_PL36
  have p_step : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) BList) BList
      (fun q ↦ reachStep q.1.1.1 q.1.1.2 q.2) := by
    let encQ := encodeProdList (encodeProdList enc unaryUnit) BList
    let qn : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.1.1) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        ((pfst_PL36 (ea := enc) (eb := unaryUnit)).comp p_n)
    let qD : ComputableInPolyTime encQ BList (fun q ↦ q.1.1.2) :=
      (pfst_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)).comp
        ((pfst_PL36 (ea := enc) (eb := unaryUnit)).comp p_D)
    let qR : ComputableInPolyTime encQ BList Prod.snd :=
      psnd_PL36 (ea := encodeProdList enc unaryUnit) (eb := BList)
    let encQU := encodeProdList encQ unaryUnit
    let encQUU := encodeProdList encQU unaryUnit
    let si : ComputableInPolyTime encQUU unaryUnit (fun s ↦ s.1.2) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp (psnd_PL36 (ea := encQ) (eb := unaryUnit))
    let sj : ComputableInPolyTime encQUU unaryUnit Prod.snd :=
      psnd_PL36 (ea := encQU) (eb := unaryUnit)
    let sn : ComputableInPolyTime encQUU unaryUnit (fun s ↦ s.1.1.1.1.1) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp
        ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qn)
    let sD : ComputableInPolyTime encQUU BList (fun s ↦ s.1.1.1.1.2) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp
        ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qD)
    let sR : ComputableInPolyTime encQUU BList (fun s ↦ s.1.1.2) :=
      (pfst_PL36 (ea := encQU) (eb := unaryUnit)).comp
        ((pfst_PL36 (ea := encQ) (eb := unaryUnit)).comp qR)
    let qP : ComputableInPolyTime encQUU encodeBool _ :=
      (cip_getEntry sR sn si sj).or
        (sn.exists_lt
          ((cip_getEntry (pfst_PL36.comp sR) (pfst_PL36.comp sn) (pfst_PL36.comp si) psnd_PL36).and
            (cip_getEntry (pfst_PL36.comp sD) (pfst_PL36.comp sn) psnd_PL36 (pfst_PL36.comp sj))))
    exact (cip_buildMat qn qP).of_eq fun q ↦ by
      dsimp only [reachStep, qP, si, sj, sn, sD, sR]
      congr 1
  exact (p_n.iterate_unary p_D p_step
    (Polynomial.X * Polynomial.X + Polynomial.X) fun x j _ ↦ by
      cases j with
      | zero =>
        simp only [iterUnary_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          enc, length_encodeProdList, length_unaryUnit, BList, id_eq]
        omega
      | succ m =>
        simp only [iterUnary_succ, reachStep, length_buildMat, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, enc, length_encodeProdList, length_unaryUnit]
        nlinarith).of_eq fun x ↦ by
    dsimp only [reachClose]
    have heq : ∀ j, iterUnary (fun q ↦ reachStep q.1.1.1 q.1.1.2 q.2) Prod.snd x j =
        iterUnary (fun p ↦ reachStep x.1 x.2 p.2) (fun _ ↦ x.2) () j := fun j ↦ by
      induction j with | zero => rfl | succ m ih => simp [iterUnary_succ, ih]
    exact heq x.1

private lemma cip_norm : ComputableInPolyTime BList BList norm := by
  let p_l := cip_parseL
  let p_r := cip_parseR
  let p_A := cip_parseMat
  let p_M := (p_l.prodMk p_A).comp cip_runMatching
  let p_A' := cip_buildMat p_l
    ((pfst_PL36.comp (pfst_PL36.comp p_l)).exists_lt
      ((cip_getEntry (pfst_PL36.comp (pfst_PL36.comp (pfst_PL36.comp p_A)))
          (pfst_PL36.comp (pfst_PL36.comp (pfst_PL36.comp p_l)))
          (pfst_PL36.comp (pfst_PL36.comp psnd_PL36)) psnd_PL36).and
        (cip_getEntry (pfst_PL36.comp (pfst_PL36.comp (pfst_PL36.comp p_M)))
          (pfst_PL36.comp (pfst_PL36.comp (pfst_PL36.comp p_l)))
          (pfst_PL36.comp psnd_PL36) psnd_PL36)))
  let p_D := cip_buildMat p_l
    ((cip_ne (pfst_PL36.comp psnd_PL36) psnd_PL36).and
      (cip_getEntry (pfst_PL36.comp (pfst_PL36.comp p_A'))
        (pfst_PL36.comp (pfst_PL36.comp p_l)) (pfst_PL36.comp psnd_PL36) psnd_PL36))
  let p_R := (p_l.prodMk p_D).comp cip_reachClose
  let p_hasCycle := p_l.exists_lt
    (cip_getEntry (pfst_PL36.comp p_R) (pfst_PL36.comp p_l) psnd_PL36 psnd_PL36)
  let p_out := cip_cons (pconst_PL36 true)
    (cip_listAppend (cip_replicate p_l true)
      (cip_cons (pconst_PL36 false)
        (cip_listAppend (cip_replicate p_l true)
          (cip_cons (pconst_PL36 false) p_A'))))
  let p_main := ComputableInPolyTime.ite (cip_getD p_M (cip_mul p_l p_l)).not
    (pconst_PL36 gadget1)
    (ComputableInPolyTime.ite p_hasCycle p_out (pconst_PL36 gadget2))
  exact (ComputableInPolyTime.ite (cip_eq p_l p_r).not
    (pconst_PL36 gadget1)
    (ComputableInPolyTime.ite (cip_eq p_l (pconst_PL36 0))
      (pconst_PL36 gadget2)
      (ComputableInPolyTime.ite (cip_eq p_l (pconst_PL36 1))
        (ComputableInPolyTime.ite (cip_getD p_A (pconst_PL36 0))
          (pconst_PL36 gadget2) (pconst_PL36 gadget1))
        p_main))).of_eq fun s ↦ by
    dsimp only [norm, permuteCols, offDiag]
    by_cases h1 : parseL s = parseR s
    · by_cases h2 : parseL s = 0
      · simp [h1, h2]
      · by_cases h3 : parseL s = 1
        · simp [h1, h2, h3]
        · simp [h1, h2, h3, p_M, p_A', p_D, p_R, p_hasCycle, p_out, p_main]
    · simp [h1]

end Poly

/-! ## Section 4: Correctness of `norm` -/

section Correctness

private def B1 : Fin 1 → Fin 1 → Bool := fun _ _ ↦ true
private def B2 : Fin 2 → Fin 2 → Bool := fun _ _ ↦ true

private lemma encode_B1 : false :: encode B1 = gadget1 := by rfl
private lemma encode_B2 : false :: encode B2 = gadget2 := by rfl

private lemma matchings_B1 : matchings B1 = 1 := by
  unfold matchings B1
  haveI : Unique {e : Fin 1 ≃ Fin 1 // ∀ i : Fin 1, (fun _ _ : Fin 1 ↦ true) i (e i) = true} :=
    { default := ⟨Equiv.refl _, fun _ ↦ rfl⟩
      uniq := fun ⟨e, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ Subsingleton.elim _ _) }
  exact Nat.card_unique

private lemma matchings_B2 : matchings B2 = 2 := by
  unfold matchings B2
  have heq : {e : Fin 2 ≃ Fin 2 // ∀ i : Fin 2, (fun _ _ : Fin 2 ↦ true) i (e i) = true} ≃
      (Fin 2 ≃ Fin 2) :=
    Equiv.subtypeUnivEquiv (fun _ _ ↦ rfl)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_equiv (Equiv.refl _)]
  simp [Fintype.card_perm]

private lemma matchings_ne {l r : ℕ} (A : Fin l → Fin r → Bool) (h : l ≠ r) :
    matchings A = 0 := by
  unfold matchings
  have hempty : IsEmpty {e : Fin l ≃ Fin r // ∀ i, A i (e i) = true} :=
    ⟨fun ⟨e, _⟩ ↦ h (by simpa using Fintype.card_congr e)⟩
  exact Nat.card_of_isEmpty

private lemma matchings_zero (A : Fin 0 → Fin 0 → Bool) : matchings A = 1 := by
  unfold matchings
  haveI : Unique {e : Fin 0 ≃ Fin 0 // ∀ i, A i (e i) = true} :=
    { default := ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
      uniq := fun ⟨e, _⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i) }
  exact Nat.card_unique

private lemma matchings_one (A : Fin 1 → Fin 1 → Bool) :
    matchings A = if A 0 0 then 1 else 0 := by
  unfold matchings
  cases h : A 0 0 with
  | true =>
    haveI : Unique {e : Fin 1 ≃ Fin 1 // ∀ i, A i (e i) = true} :=
      { default := ⟨Equiv.refl _, fun i ↦ by fin_cases i; exact h⟩
        uniq := fun ⟨e, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ Subsingleton.elim _ _) }
    simp only [↓reduceIte]; exact Nat.card_unique
  | false =>
    have hempty : IsEmpty {e : Fin 1 ≃ Fin 1 // ∀ i, A i (e i) = true} :=
      ⟨fun ⟨e, he⟩ ↦ by
        have h0 := he 0
        have he0 : e 0 = 0 := Subsingleton.elim _ _
        rw [he0, h] at h0; cases h0⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.card_of_isEmpty

private lemma flatten_ofFn_getD {n : ℕ} (A : Fin n → Fin n → Bool) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    getEntry (List.ofFn fun i' : Fin n ↦ List.ofFn (A i')).flatten n i j =
      A ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hlen : ∀ x : List Bool, x ∈ List.ofFn (fun i' : Fin n ↦ List.ofFn (A i')) → x.length = n := by
    intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨i', rfl⟩; simp
  have hidx : i * n + j < (List.ofFn fun i' : Fin n ↦ List.ofFn (A i')).flatten.length := by
    have hf : (List.ofFn fun i' : Fin n ↦ List.ofFn (A i')).flatten.length = n * n := by
      rw [List.length_flatten]; simp [List.map_ofFn, Function.comp_def]
    rw [hf]; nlinarith
  have hgen : ∀ (L : List (List Bool)), (∀ x ∈ L, x.length = n) →
      ∀ (a b : ℕ) (ha : a < L.length) (hb : b < n),
      L.flatten.getD (a * n + b) false = (L[a]'ha).getD b false := by
    intro L
    induction L with
    | nil => intro _ _ _ ha _; simp at ha
    | cons x xs ih =>
      intro hL a b ha hb
      have hx : x.length = n := hL x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, y.length = n := fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
      cases a with
      | zero =>
        simp only [zero_mul, zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : b < x.length), List.getElem_cons_zero]
      | succ a' =>
        simp only [List.flatten_cons, List.getD_eq_getElem?_getD, List.getElem_cons_succ]
        rw [List.getElem?_append_right (by rw [hx, Nat.succ_mul]; omega)]
        have hsub : (a' + 1) * n + b - x.length = a' * n + b := by rw [hx, Nat.succ_mul]; omega
        rw [hsub]
        have := ih hxs a' b (by simpa using ha) hb
        simpa [List.getD_eq_getElem?_getD] using this
  unfold getEntry
  rw [hgen _ hlen i j (by simpa using hi) hj]
  simp [List.getD_eq_getElem?_getD, hj]

private lemma buildMat_eq_flatten {n : ℕ} (f : Fin n → Fin n → Bool) (g : ℕ → ℕ → Bool)
    (hfg : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), g i j = f ⟨i, hi⟩ ⟨j, hj⟩) :
    buildMat n g = (List.ofFn fun i : Fin n ↦ List.ofFn (f i)).flatten := by
  refine List.ext_getElem ?_ ?_
  · rw [length_buildMat, List.length_flatten]; simp [List.map_ofFn, Function.comp_def]
  · intro idx h1 h2
    have h1n : idx < n * n := by rwa [length_buildMat] at h1
    have hn : 0 < n := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h1n
    have hi : idx / n < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj : idx % n < n := Nat.mod_lt idx hn
    have hidx_eq : (idx / n) * n + idx % n = idx := by
      rw [mul_comm, Nat.div_add_mod]
    have hL := getEntry_buildMat g hi hj
    have hR := flatten_ofFn_getD f hi hj
    unfold getEntry at hL hR
    rw [hidx_eq] at hL hR
    rw [hfg (idx / n) (idx % n) hi hj] at hL
    have hEqD : (buildMat n g).getD idx false =
        (List.ofFn fun i : Fin n ↦ List.ofFn (f i)).flatten.getD idx false := by
      rw [hL, hR]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some, Option.getD_some] at hEqD
    exact hEqD

/-! ### Exact BFS layer characterization and Hall contradiction -/

private def bfsLayer (n : ℕ) (A M : List Bool) (k : ℕ) : ℕ → ℕ → Bool
  | 0, u => decide (u = k)
  | d + 1, u =>
    bfsLayer n A M k d u ||
      (List.range n).any fun v ↦
        bfsLayer n A M k d v &&
        (List.range n).any fun r ↦ getEntry A n v r && getEntry M n u r

private lemma bfsLayer_mono {n : ℕ} {A M : List Bool} {k : ℕ} {d₁ d₂ u : ℕ}
    (hle : d₁ ≤ d₂) (h : bfsLayer n A M k d₁ u = true) :
    bfsLayer n A M k d₂ u = true := by
  induction hle with
  | refl => exact h
  | step _ ih => simp [bfsLayer, ih]

private lemma bfsLayer_step_closed' {n : ℕ} {A M : List Bool} {k d v u r : ℕ}
    (hv_lt : v < n) (hv : bfsLayer n A M k d v = true) (hr : r < n)
    (hA : getEntry A n v r = true) (hM : getEntry M n u r = true) :
    bfsLayer n A M k (d + 1) u = true := by
  simp only [bfsLayer, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  right; exact ⟨v, hv_lt, hv, r, hr, hA, hM⟩

private lemma buildLayers_eq_bfsLayer {n k : ℕ} (A M : List Bool) :
    ∀ t d u, d ≤ t → d < n → u < n →
      getEntry (iterUnary (fun p ↦ layerStep n A M p.2) (fun _ ↦ layerInit n k) () t) n d u =
        bfsLayer n A M k d u := by
  intro t
  induction t with
  | zero =>
    intro d u hd hdn hun
    have hd0 : d = 0 := by omega
    subst hd0
    simp [iterUnary, layerInit, getEntry_buildMat _ hdn hun, bfsLayer]
  | succ t ih =>
    intro d u hd hdn hun
    rw [iterUnary_succ]
    dsimp only [layerStep]
    rw [getEntry_buildMat _ hdn hun]
    cases d with
    | zero =>
      simp only [↓reduceIte]
      exact ih 0 u (Nat.zero_le _) hdn hun
    | succ d' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hd't : d' ≤ t := by omega
      have hd'n : d' < n := by omega
      have hiu := ih d' u hd't hd'n hun
      simp only [bfsLayer]
      refine congrArg₂ (· || ·) hiu ?_
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      constructor <;> rintro ⟨v, hv, h1, h2⟩
      · exact ⟨v, hv, (ih d' v hd't hd'n hv) ▸ h1, h2⟩
      · exact ⟨v, hv, (ih d' v hd't hd'n hv).symm ▸ h1, h2⟩

private lemma getEntry_buildLayers {n k d u : ℕ} (A M : List Bool) (hd : d < n) (hu : u < n) :
    getEntry (buildLayers n A M k) n d u = bfsLayer n A M k d u :=
  buildLayers_eq_bfsLayer A M n d u (by omega) hd hu

private lemma bfsLayer_stabilize {n k : ℕ} (A M : List Bool) (hk : k < n) :
    ∀ u < n, bfsLayer n A M k n u = bfsLayer n A M k (n - 1) u := by
  let S : ℕ → Finset (Fin n) := fun d ↦ Finset.univ.filter fun u ↦ bfsLayer n A M k d u = true
  have hsub : ∀ d, S d ⊆ S (d + 1) := fun d u hu ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact bfsLayer_mono (Nat.le_succ d) hu
  have hfixed : ∀ d, S d = S (d + 1) → ∀ d' ≥ d, S d' = S d := fun d hEq d' hd' ↦ by
    induction hd' with
    | refl => rfl
    | @step m hm ih =>
      have hstep_eq : ∀ x : Fin n, bfsLayer n A M k (m + 1) x.1 = bfsLayer n A M k m x.1 := by
        have hSm : S m = S d := ih
        have hSd : ∀ x : Fin n, bfsLayer n A M k (d + 1) x.1 = bfsLayer n A M k d x.1 := fun x ↦ by
          have : (x ∈ S (d + 1)) ↔ (x ∈ S d) := by rw [hEq]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact Bool.eq_iff_iff.mpr this
        have hSm_eq : ∀ x : Fin n, bfsLayer n A M k m x.1 = bfsLayer n A M k d x.1 := fun x ↦ by
          have : (x ∈ S m) ↔ (x ∈ S d) := by rw [hSm]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact Bool.eq_iff_iff.mpr this
        intro x
        rw [hSm_eq x]
        unfold bfsLayer
        have hrhs : ((List.range n).any fun v ↦
            bfsLayer n A M k m v &&
            (List.range n).any fun r ↦ getEntry A n v r && getEntry M n x.1 r) =
            ((List.range n).any fun v ↦
            bfsLayer n A M k d v &&
            (List.range n).any fun r ↦ getEntry A n v r && getEntry M n x.1 r) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range]
          constructor <;> rintro ⟨v, hv, hrest⟩ <;> exact ⟨v, hv, by simpa [hSm_eq ⟨v, hv⟩] using hrest⟩
        rw [hrhs]
        conv_lhs => arg 1; rw [hSm_eq x]
        rw [show (bfsLayer n A M k d x.1 ||
            (List.range n).any fun v ↦
              bfsLayer n A M k d v &&
              (List.range n).any fun r ↦ getEntry A n v r && getEntry M n x.1 r) =
            bfsLayer n A M k (d + 1) x.1 from rfl]
        rw [hSd x]; cases d <;> rfl
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hstep_eq x]
      have : (x ∈ S m) ↔ (x ∈ S d) := by rw [ih]
      simpa [S] using this
  have hS_eq : S n = S (n - 1) := by
    by_cases hst : ∃ d < n - 1, S d = S (d + 1)
    · rcases hst with ⟨d, hd, hEq⟩
      rw [hfixed d hEq n (by omega), hfixed d hEq (n - 1) (by omega)]
    · push Not at hst
      have hcard : ∀ d ≤ n - 1, d + 1 ≤ (S d).card := fun d hd ↦ by
        induction d with
        | zero =>
          have hmem : (⟨k, hk⟩ : Fin n) ∈ S 0 := by simp [S, bfsLayer]
          exact Finset.one_le_card.mpr ⟨⟨k, hk⟩, hmem⟩
        | succ d' ih =>
          have hss : S d' ⊂ S (d' + 1) := ssubset_iff_subset_ne.mpr ⟨hsub d', hst d' (by omega)⟩
          have := Finset.card_lt_card hss
          have := ih (by omega)
          omega
      have hcard_univ : Fintype.card (Fin n) = n := Fintype.card_fin n
      have hle_n : (S (n - 1)).card ≤ n := by
        simpa [hcard_univ] using Finset.card_le_univ (S (n - 1))
      have hge_n : n ≤ (S (n - 1)).card := by
        have hc := hcard (n - 1) le_rfl
        omega
      have huniv : S (n - 1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard_univ]; omega)
      exact le_antisymm (fun x _ ↦ by rw [huniv]; exact Finset.mem_univ x)
        (by
          have hsub_n : S (n - 1) ⊆ S (n - 1 + 1) := hsub (n - 1)
          have hne : n - 1 + 1 = n := by omega
          rwa [hne] at hsub_n)
  intro u hu
  have : (⟨u, hu⟩ ∈ S n) ↔ (⟨u, hu⟩ ∈ S (n - 1)) := by rw [hS_eq]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact Bool.eq_iff_iff.mpr this

/-! ### Matching invariant & backtracking correctness -/

private structure IsPartialMatching (n : ℕ) (A M : List Bool) (k : ℕ) : Prop where
  sub : ∀ i < n, ∀ j < n, getEntry M n i j = true → getEntry A n i j = true
  left_uniq : ∀ i < n, ∀ j₁ < n, ∀ j₂ < n,
    getEntry M n i j₁ = true → getEntry M n i j₂ = true → j₁ = j₂
  right_uniq : ∀ i₁ < n, ∀ i₂ < n, ∀ j < n,
    getEntry M n i₁ j = true → getEntry M n i₂ j = true → i₁ = i₂
  covered : ∀ i < k, ∃ j < n, getEntry M n i j = true
  uncovered : ∀ i, k ≤ i → i < n → ∀ j < n, getEntry M n i j = false

private lemma isPartialMatching_zero {n : ℕ} (A : List Bool) :
    IsPartialMatching n A (buildMat n (fun _ _ ↦ false) ++ [true]) 0 where
  sub i hi j hj h := by
    unfold getEntry at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; nlinarith)] at h
    have := getEntry_buildMat (fun _ _ ↦ false) hi hj
    unfold getEntry at this
    rw [List.getD_eq_getElem?_getD] at this
    rw [this] at h; cases h
  left_uniq i hi j₁ hj₁ _ _ h _ := by
    unfold getEntry at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; nlinarith)] at h
    have := getEntry_buildMat (fun _ _ ↦ false) hi hj₁
    unfold getEntry at this; rw [List.getD_eq_getElem?_getD] at this; rw [this] at h; cases h
  right_uniq i₁ hi₁ _ _ j hj h _ := by
    unfold getEntry at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; nlinarith)] at h
    have := getEntry_buildMat (fun _ _ ↦ false) hi₁ hj
    unfold getEntry at this; rw [List.getD_eq_getElem?_getD] at this; rw [this] at h; cases h
  covered i hi := by omega
  uncovered i _ hi j hj := by
    unfold getEntry
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; nlinarith)]
    have := getEntry_buildMat (fun _ _ ↦ false) hi hj
    unfold getEntry at this; rw [List.getD_eq_getElem?_getD] at this; exact this

private lemma hall_no_matching {n k : ℕ} {A_mat : Fin n → Fin n → Bool}
    {A M : List Bool} (hk : k < n)
    (hA_eq : ∀ i j (hi : i < n) (hj : j < n), getEntry A n i j = A_mat ⟨i, hi⟩ ⟨j, hj⟩)
    (hM : IsPartialMatching n A M k)
    (hno : canAugment n A M (buildLayers n A M k) = false) :
    matchings A_mat = 0 := by
  let L := buildLayers n A M k
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ bfsLayer n A M k (n - 1) v.1 = true
  let T : Finset (Fin n) := Finset.univ.filter fun r ↦ ∃ v ∈ S, A_mat v r = true
  have hkS : (⟨k, hk⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact bfsLayer_mono (Nat.zero_le _) (by simp [bfsLayer])
  have hT_to_S : ∀ r ∈ T, ∃ u ∈ S, u ≠ ⟨k, hk⟩ ∧ getEntry M n u.1 r.1 = true := by
    intro r hr
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨v, hvS, hAvr⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
    have hreach : isReachAdj n A L r.1 = true := by
      simp only [isReachAdj, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact ⟨v.1, v.2, by rwa [getEntry_buildLayers A M (by omega) v.2],
        by rwa [hA_eq v.1 r.1 v.2 r.2]⟩
    have hmatched : isRightUnmatched n M r.1 = false := by
      unfold canAugment at hno
      rw [List.any_eq_false] at hno
      have := hno r.1 (List.mem_range.mpr r.2)
      simp only [Bool.and_eq_true, not_and] at this
      cases hm : isRightUnmatched n M r.1
      · rfl
      · exact absurd hreach (this hm)
    simp only [isRightUnmatched, Bool.not_eq_false', List.any_eq_true, List.mem_range] at hmatched
    rcases hmatched with ⟨u, hun, hMur⟩
    have huS : (⟨u, hun⟩ : Fin n) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := bfsLayer_step_closed' v.2 hvS r.2 (by rwa [hA_eq v.1 r.1 v.2 r.2]) hMur
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, bfsLayer_stabilize A M hk u hun] at h1
      exact h1
    have huk : (⟨u, hun⟩ : Fin n) ≠ ⟨k, hk⟩ := fun h ↦ by
      have heq : u = k := congrArg Fin.val h
      rw [heq] at hMur
      have hf := hM.uncovered k le_rfl hk r.1 r.2
      rw [hf] at hMur; cases hMur
    exact ⟨⟨u, hun⟩, huS, huk, hMur⟩
  unfold matchings
  have hempty : IsEmpty {e : Fin n ≃ Fin n // ∀ i, A_mat i (e i) = true} := ⟨fun ⟨e, he⟩ ↦ by
    let f_inj : T → (S.erase ⟨k, hk⟩) := fun ⟨r, hr⟩ ↦ by
      let u := Classical.choose (hT_to_S r hr)
      have hu := Classical.choose_spec (hT_to_S r hr)
      exact ⟨u, Finset.mem_erase.mpr ⟨hu.2.1, hu.1⟩⟩
    have hfinj : Function.Injective f_inj := by
      intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hEq
      have hu₁ := Classical.choose_spec (hT_to_S r₁ hr₁)
      have hu₂ := Classical.choose_spec (hT_to_S r₂ hr₂)
      have heq_u : Classical.choose (hT_to_S r₁ hr₁) = Classical.choose (hT_to_S r₂ hr₂) :=
        congrArg Subtype.val hEq
      apply Subtype.ext; apply Fin.ext
      have := hM.left_uniq _ (Classical.choose (hT_to_S r₁ hr₁)).2 r₁.1 r₁.2 r₂.1 r₂.2 hu₁.2.2
        (by rw [heq_u]; exact hu₂.2.2)
      exact this
    have hcard_le : T.card ≤ (S.erase ⟨k, hk⟩).card := by
      have := Fintype.card_le_of_injective f_inj hfinj
      simpa only [Fintype.card_coe] using this
    have hS_pos : (S.erase ⟨k, hk⟩).card < S.card :=
      Finset.card_erase_lt_of_mem hkS
    have hST : S.card ≤ T.card := by
      have hmap : S.image e ⊆ T := fun r hr ↦ by
        rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hv, he v⟩
      calc S.card = (S.image e).card := (Finset.card_image_of_injective S e.injective).symm
        _ ≤ T.card := Finset.card_le_card hmap
    exact Nat.lt_irrefl S.card (calc S.card ≤ T.card := hST
      _ ≤ (S.erase ⟨k, hk⟩).card := hcard_le
      _ < S.card := hS_pos)⟩
  exact Nat.card_of_isEmpty

private structure BacktrackInv (n : ℕ) (A M₀ L : List Bool) (k u r : ℕ) (st : List Bool) : Prop where
  len : st.length = n * n + 2 * n
  hu : u < n
  hr : r < n
  u_hot : ∀ i < n, st.getD (n * n + i) false = decide (i = u)
  r_hot : ∀ j < n, st.getD (n * n + n + j) false = decide (j = r)
  u_reach : bfsLayer n A M₀ k (n - 1) u = true
  r_unmatched : ∀ i < n, getEntry st n i r = false
  edge : getEntry A n u r = true
  sub : ∀ i < n, ∀ j < n, getEntry st n i j = true → getEntry A n i j = true
  left_uniq : ∀ i < n, ∀ j₁ < n, ∀ j₂ < n,
    getEntry st n i j₁ = true → getEntry st n i j₂ = true → j₁ = j₂
  right_uniq : ∀ i₁ < n, ∀ i₂ < n, ∀ j < n,
    getEntry st n i₁ j = true → getEntry st n i₂ j = true → i₁ = i₂
  covered : ∀ i < k, ∃ j < n, getEntry st n i j = true
  uncovered : ∀ i, k ≤ i → i < n → ∀ j < n, getEntry st n i j = false
  agree : ∀ w < n, minDist n L w ≤ minDist n L u → ∀ j < n,
    getEntry st n w j = getEntry M₀ n w j

private lemma minDist_spec {n k u : ℕ} {A M : List Bool} (hk : k < n) (hu : u < n)
    (hreach : bfsLayer n A M k (n - 1) u = true) :
    let L := buildLayers n A M k
    minDist n L u < n ∧ bfsLayer n A M k (minDist n L u) u = true ∧
      ∀ d < minDist n L u, bfsLayer n A M k d u = false := by
  intro L
  have hex : ((List.range n).any fun d ↦ getEntry L n d u) = true := by
    rw [List.any_eq_true]
    exact ⟨n - 1, List.mem_range.mpr (by omega),
      by rw [getEntry_buildLayers A M (by omega) hu]; exact hreach⟩
  have hs := firstTrue_spec hex
  refine ⟨hs.1, ?_, ?_⟩
  · have := hs.2.1; rwa [getEntry_buildLayers A M hs.1 hu] at this
  · intro d hd
    have hlt_n : d < n := lt_trans hd hs.1
    have := hs.2.2 d hd
    rwa [getEntry_buildLayers A M hlt_n hu] at this

private lemma minDist_eq_zero_iff {n k u : ℕ} {A M : List Bool} (hk : k < n) (hu : u < n)
    (hreach : bfsLayer n A M k (n - 1) u = true) :
    minDist n (buildLayers n A M k) u = 0 ↔ u = k := by
  have hs := minDist_spec hk hu hreach
  constructor
  · intro h0
    have := hs.2.1; rw [h0] at this
    simpa [bfsLayer] using this
  · rintro rfl
    exact firstTrue_eq_of_spec (by omega)
      (by rw [getEntry_buildLayers A M (by omega) hk]; simp [bfsLayer])
      (fun j hj ↦ by omega)

private lemma backtrackInit_inv {n k : ℕ} {A M₀ : List Bool} (hk : k < n)
    (hM₀ : IsPartialMatching n A M₀ k)
    (hcan : canAugment n A M₀ (buildLayers n A M₀ k) = true) :
    ∃ u r, BacktrackInv n A M₀ (buildLayers n A M₀ k) k u r
      (backtrackInit n A M₀ (buildLayers n A M₀ k)) := by
  let L := buildLayers n A M₀ k
  have hr0_spec := firstTrue_spec (n := n)
    (P := fun r ↦ isRightUnmatched n M₀ r && isReachAdj n A L r) hcan
  let r0 := pickR0 n A M₀ L
  have hr0_lt : r0 < n := hr0_spec.1
  have hr0_props : isRightUnmatched n M₀ r0 = true ∧ isReachAdj n A L r0 = true := by
    simpa [r0, pickR0, Bool.and_eq_true] using hr0_spec.2.1
  have hv0_spec := firstTrue_spec (n := n)
    (P := fun v ↦ getEntry L n (n - 1) v && getEntry A n v r0) hr0_props.2
  let v0 := pickV0 n A L r0
  have hv0_lt : v0 < n := hv0_spec.1
  have hv0_props : getEntry L n (n - 1) v0 = true ∧ getEntry A n v0 r0 = true := by
    simpa [v0, pickV0, Bool.and_eq_true] using hv0_spec.2.1
  have hgetM : ∀ i < n, ∀ j < n,
      getEntry (backtrackInit n A M₀ L) n i j = getEntry M₀ n i j := fun i hi j hj ↦ by
    unfold getEntry backtrackInit
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; nlinarith),
      List.getElem?_append_left (by simp; nlinarith)]
    have := getEntry_buildMat (getEntry M₀ n) hi hj
    unfold getEntry at this
    rwa [List.getD_eq_getElem?_getD] at this
  refine ⟨v0, r0,
    { len := length_backtrackInit n A M₀ L
      hu := hv0_lt, hr := hr0_lt
      u_hot := fun i hi ↦ by
        unfold backtrackInit
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by simp)]
        have hsub : n * n + i - (buildMat n (getEntry M₀ n)).length = i := by simp
        rw [hsub]
        simpa [List.getD_eq_getElem?_getD] using getD_oneHot (idx := v0) hi
      r_hot := fun j hj ↦ by
        unfold backtrackInit
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp)]
        have hsub : n * n + n + j - (buildMat n (getEntry M₀ n) ++ oneHot n v0).length = j := by
          simp
        rw [hsub]
        simpa [List.getD_eq_getElem?_getD] using getD_oneHot (idx := r0) hj
      u_reach := by
        have := hv0_props.1
        rwa [getEntry_buildLayers A M₀ (by omega) hv0_lt] at this
      r_unmatched := fun i hi ↦ by
        rw [hgetM i hi r0 hr0_lt]
        have hu := hr0_props.1
        simp only [isRightUnmatched, Bool.not_eq_true', List.any_eq_false] at hu
        exact Bool.eq_false_iff.mpr (hu i (List.mem_range.mpr hi))
      edge := hv0_props.2
      sub := fun i hi j hj h ↦ hM₀.sub i hi j hj (by rwa [← hgetM i hi j hj])
      left_uniq := fun i hi j₁ hj₁ j₂ hj₂ h1 h2 ↦
        hM₀.left_uniq i hi j₁ hj₁ j₂ hj₂ (by rwa [← hgetM i hi j₁ hj₁]) (by rwa [← hgetM i hi j₂ hj₂])
      right_uniq := fun i₁ hi₁ i₂ hi₂ j hj h1 h2 ↦
        hM₀.right_uniq i₁ hi₁ i₂ hi₂ j hj (by rwa [← hgetM i₁ hi₁ j hj]) (by rwa [← hgetM i₂ hi₂ j hj])
      covered := fun i hi ↦ by
        rcases hM₀.covered i hi with ⟨j, hj, hM⟩
        exact ⟨j, hj, by rwa [hgetM i (by omega) j hj]⟩
      uncovered := fun i hki hi j hj ↦ by
        rw [hgetM i hi j hj]; exact hM₀.uncovered i hki hi j hj
      agree := fun w hw _ j hj ↦ hgetM w hw j hj }⟩

private lemma backtrackStep_inv {n k u r : ℕ} {A M₀ st : List Bool} (hk : k < n)
    (hinv : BacktrackInv n A M₀ (buildLayers n A M₀ k) k u r st) :
    let L := buildLayers n A M₀ k
    let st' := backtrackStep n A L k st
    (u = k ∧ st' = st ∧ BacktrackInv n A M₀ L k u r st') ∨
    (u ≠ k ∧ ∃ v rPrev,
      BacktrackInv n A M₀ L k v rPrev st' ∧ minDist n L v < minDist n L u) := by
  intro L st'
  have hu_eq : firstTrue n (fun i ↦ st.getD (n * n + i) false) = u :=
    firstTrue_eq_of_spec hinv.hu
      (by rw [hinv.u_hot u hinv.hu]; simp)
      (fun j hj ↦ by rw [hinv.u_hot j (lt_trans hj hinv.hu)]; simp [Nat.ne_of_lt hj])
  have hr_eq : firstTrue n (fun j ↦ st.getD (n * n + n + j) false) = r :=
    firstTrue_eq_of_spec hinv.hr
      (by rw [hinv.r_hot r hinv.hr]; simp)
      (fun j hj ↦ by rw [hinv.r_hot j (lt_trans hj hinv.hr)]; simp [Nat.ne_of_lt hj])
  by_cases huk : u = k
  · left
    have hst'_eq : st' = st := by
      dsimp only [st', backtrackStep]
      have hu_eq' : firstTrue n (fun i ↦ st[n * n + i]?.getD false) = u := by
        simpa [List.getD_eq_getElem?_getD] using hu_eq
      simp [hu_eq', huk]
    exact ⟨huk, hst'_eq, by rwa [hst'_eq]⟩
  · right
    refine ⟨huk, ?_⟩
    have hd_spec := minDist_spec hk hinv.hu hinv.u_reach
    let d := minDist n L u
    have hd_pos : 1 ≤ d := by
      have hne0 : d ≠ 0 := mt (minDist_eq_zero_iff hk hinv.hu hinv.u_reach).mp huk
      omega
    have hd_lt : d < n := hd_spec.1
    have hprev_exists : ∃ v < n, ∃ rP < n,
        bfsLayer n A M₀ k (d - 1) v = true ∧ getEntry A n v rP = true ∧
        getEntry M₀ n u rP = true := by
      have hcur : bfsLayer n A M₀ k ((d - 1) + 1) u = true := by
        have : (d - 1) + 1 = d := by omega
        rw [this]; exact hd_spec.2.1
      simp only [bfsLayer, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        Bool.and_eq_true] at hcur
      rcases hcur with hlow | ⟨v, hv, hLv, rP, hrP, hAvr, hMur⟩
      · have hlt_d : d - 1 < minDist n L u := by change d - 1 < d; omega
        have := hd_spec.2.2 (d - 1) hlt_d
        rw [hlow] at this; cases this
      · exact ⟨v, hv, rP, hrP, hLv, hAvr, hMur⟩
    rcases hprev_exists with ⟨v_ex, hv_ex, rP_ex, hrP_ex, hLv_ex, hAvr_ex, hMur0_ex⟩
    have hMur_ex : getEntry st n u rP_ex = true := by
      rw [hinv.agree u hinv.hu le_rfl rP_ex hrP_ex]; exact hMur0_ex
    have hrP_hex : ((List.range n).any fun j ↦ getEntry st n u j) = true := by
      rw [List.any_eq_true]; exact ⟨rP_ex, List.mem_range.mpr hrP_ex, hMur_ex⟩
    let rPrev := firstTrue n fun j ↦ getEntry st n u j
    have hrP_spec := firstTrue_spec hrP_hex
    have hrP_lt : rPrev < n := hrP_spec.1
    have hMurP : getEntry st n u rPrev = true := hrP_spec.2.1
    have hrP_eq_ex : rPrev = rP_ex := hinv.left_uniq u hinv.hu rPrev hrP_lt rP_ex hrP_ex hMurP hMur_ex
    have hne_r : rPrev ≠ r := fun h ↦ by
      rw [h, hinv.r_unmatched u hinv.hu] at hMurP; cases hMurP
    have hv_hex : ((List.range n).any fun v' ↦
        getEntry L n (d - 1) v' && getEntry A n v' rPrev) = true := by
      rw [List.any_eq_true]
      refine ⟨v_ex, List.mem_range.mpr hv_ex, ?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨by rwa [getEntry_buildLayers A M₀ (by omega) hv_ex], by rwa [hrP_eq_ex]⟩
    let v := firstTrue n fun v' ↦ getEntry L n (d - 1) v' && getEntry A n v' rPrev
    have hv_spec := firstTrue_spec hv_hex
    have hv_lt : v < n := hv_spec.1
    have hv_props : bfsLayer n A M₀ k (d - 1) v = true ∧ getEntry A n v rPrev = true := by
      have hp : getEntry L n (d - 1) v = true ∧ getEntry A n v rPrev = true := by
        simpa [Bool.and_eq_true] using hv_spec.2.1
      exact ⟨by
        have h1 := hp.1
        rw [getEntry_buildLayers A M₀ (by omega) hv_lt] at h1
        exact h1, hp.2⟩
    have hv_dist_lt : minDist n L v < d := by
      have hex' : ((List.range n).any fun d' ↦ getEntry L n d' v) = true := by
        rw [List.any_eq_true]
        exact ⟨d - 1, List.mem_range.mpr (by omega),
          by rw [getEntry_buildLayers A M₀ (by omega) hv_lt]; exact hv_props.1⟩
      have hs' := firstTrue_spec hex'
      by_contra hge
      have hlt_sub : d - 1 < firstTrue n (fun d' ↦ getEntry L n d' v) := by
        change d - 1 < minDist n L v; omega
      have := hs'.2.2 (d - 1) hlt_sub
      rw [getEntry_buildLayers A M₀ (by omega) hv_lt, hv_props.1] at this
      cases this
    let M' := buildMat n fun i j ↦
      if i = u && j = rPrev then false
      else if i = u && j = r then true
      else getEntry st n i j
    have hst'_eq : st' = M' ++ oneHot n v ++ oneHot n rPrev := by
      have hu_eq' : firstTrue n (fun i ↦ st[n * n + i]?.getD false) = u := by
        simpa [List.getD_eq_getElem?_getD] using hu_eq
      have hr_eq' : firstTrue n (fun j ↦ st[n * n + n + j]?.getD false) = r := by
        simpa [List.getD_eq_getElem?_getD] using hr_eq
      dsimp only [st', backtrackStep]
      simp [hu_eq', hr_eq', huk, d, minDist, rPrev, v, M', L, List.append_assoc]
    have hgetM' : ∀ i < n, ∀ j < n,
        getEntry st' n i j =
          if i = u ∧ j = rPrev then false
          else if i = u ∧ j = r then true
          else getEntry st n i j := fun i hi j hj ↦ by
      rw [hst'_eq]
      unfold getEntry
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [M']; nlinarith),
        List.getElem?_append_left (by simp [M']; nlinarith)]
      have hbm := getEntry_buildMat
        (fun i' j' ↦ if i' = u && j' = rPrev then false
          else if i' = u && j' = r then true
          else getEntry st n i' j') hi hj
      unfold getEntry at hbm
      rw [List.getD_eq_getElem?_getD] at hbm
      rw [show (buildMat n fun i' j' ↦
          if i' = u && j' = rPrev then false
          else if i' = u && j' = r then true
          else getEntry st n i' j')[i * n + j]?.getD false = _ from hbm]
      by_cases h1 : i = u ∧ j = rPrev
      · simp [h1]
      · by_cases h2 : i = u ∧ j = r
        · simp [h1, h2]
        · simp [h1, h2]
    refine ⟨v, rPrev,
      { len := by rw [hst'_eq]; simp [M']; omega
        hu := hv_lt, hr := hrP_lt
        u_hot := fun i hi ↦ by
          rw [hst'_eq, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [M']; omega),
            List.getElem?_append_right (by simp [M'])]
          have hsub : n * n + i - M'.length = i := by simp [M']
          rw [hsub]
          simpa [List.getD_eq_getElem?_getD] using getD_oneHot (idx := v) hi
        r_hot := fun j hj ↦ by
          rw [hst'_eq, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [M'])]
          have hsub : n * n + n + j - (M' ++ oneHot n v).length = j := by simp [M']
          rw [hsub]
          simpa [List.getD_eq_getElem?_getD] using getD_oneHot (idx := rPrev) hj
        u_reach := bfsLayer_mono (by omega) hv_props.1
        r_unmatched := fun i hi ↦ by
          rw [hgetM' i hi rPrev hrP_lt]
          by_cases hiu : i = u
          · subst hiu; simp
          · simp only [hiu, false_and, ↓reduceIte]
            by_contra hne; rw [Bool.not_eq_false] at hne
            exact hiu (hinv.right_uniq i hi u hinv.hu rPrev hrP_lt hne hMurP)
        edge := hv_props.2
        sub := fun i hi j hj h ↦ by
          rw [hgetM' i hi j hj] at h
          by_cases h1 : i = u ∧ j = rPrev
          · simp [h1] at h
          · by_cases h2 : i = u ∧ j = r
            · rcases h2 with ⟨rfl, rfl⟩; exact hinv.edge
            · simp only [h1, h2, ↓reduceIte] at h
              exact hinv.sub i hi j hj h
        left_uniq := fun i hi j₁ hj₁ j₂ hj₂ h1 h2 ↦ by
          rw [hgetM' i hi j₁ hj₁] at h1
          rw [hgetM' i hi j₂ hj₂] at h2
          by_cases hiu : i = u
          · subst hiu
            simp only [true_and] at h1 h2
            by_cases hj1p : j₁ = rPrev
            · simp [hj1p] at h1
            · by_cases hj1r : j₁ = r
              · by_cases hj2p : j₂ = rPrev
                · simp [hj2p] at h2
                · by_cases hj2r : j₂ = r
                  · omega
                  · simp [hj2p, hj2r] at h2
                    exact absurd (hinv.left_uniq _ hinv.hu j₂ hj₂ rPrev hrP_lt h2 hMurP) hj2p
              · simp [hj1p, hj1r] at h1
                exact absurd (hinv.left_uniq _ hinv.hu j₁ hj₁ rPrev hrP_lt h1 hMurP) hj1p
          · simp only [hiu, false_and, ↓reduceIte] at h1 h2
            exact hinv.left_uniq i hi j₁ hj₁ j₂ hj₂ h1 h2
        right_uniq := fun i₁ hi₁ i₂ hi₂ j hj h1 h2 ↦ by
          rw [hgetM' i₁ hi₁ j hj] at h1
          rw [hgetM' i₂ hi₂ j hj] at h2
          by_cases hjr : j = r
          · have haux : ∀ i < n, (if i = u ∧ j = rPrev then false
                else if i = u ∧ j = r then true
                else getEntry st n i j) = true → i = u := fun i hi h ↦ by
              by_cases hiu : i = u
              · exact hiu
              · have := hinv.r_unmatched i hi
                rw [← hjr] at this
                simp [hiu, this] at h
            rw [haux i₁ hi₁ h1, haux i₂ hi₂ h2]
          · have h1' : getEntry st n i₁ j = true := by
              by_cases hjp : j = rPrev
              · subst hjp
                by_cases h1u : i₁ = u
                · simp [h1u] at h1
                · simpa [h1u, hjr] using h1
              · simpa [hjp, hjr] using h1
            have h2' : getEntry st n i₂ j = true := by
              by_cases hjp : j = rPrev
              · subst hjp
                by_cases h2u : i₂ = u
                · simp [h2u] at h2
                · simpa [h2u, hjr] using h2
              · simpa [hjp, hjr] using h2
            exact hinv.right_uniq i₁ hi₁ i₂ hi₂ j hj h1' h2'
        covered := fun i hi ↦ by
          by_cases hiu : i = u
          · subst hiu
            refine ⟨r, hinv.hr, ?_⟩
            rw [hgetM' _ hinv.hu r hinv.hr]
            simp [hne_r.symm]
          · rcases hinv.covered i hi with ⟨j, hj, hMij⟩
            refine ⟨j, hj, ?_⟩
            rw [hgetM' i (by omega) j hj]
            simp [hiu, hMij]
        uncovered := fun i hki hi j hj ↦ by
          have hiu : i ≠ u := fun h ↦ by
            rw [h] at hki
            have hf := hinv.uncovered u hki hinv.hu rPrev hrP_lt
            rw [hf] at hMurP; cases hMurP
          rw [hgetM' i hi j hj]
          simp [hiu, hinv.uncovered i hki hi j hj]
        agree := fun w hw hle j hj ↦ by
          have hwu : w ≠ u := fun h ↦ by
            rw [h] at hle; exact absurd hle (not_le_of_gt hv_dist_lt)
          rw [hgetM' w hw j hj]
          simp only [hwu, false_and, ↓reduceIte]
          exact hinv.agree w hw (le_trans hle (le_of_lt hv_dist_lt)) j hj }, hv_dist_lt⟩

private lemma augmentStep_preserves {n k : ℕ} {A Mst : List Bool} (hk : k < n)
    (hok : Mst.getD (n * n) false = true)
    (hM : IsPartialMatching n A Mst k)
    (hcan : canAugment n A Mst (buildLayers n A Mst k) = true) :
    (augmentStep n A k Mst).getD (n * n) false = true ∧
      IsPartialMatching n A (augmentStep n A k Mst) (k + 1) := by
  let L := buildLayers n A Mst k
  have hiter_inv : ∀ t,
      let st := iterUnary (fun p ↦ backtrackStep n A L k p.2)
        (fun _ ↦ backtrackInit n A Mst L) () t
      ∃ u r, BacktrackInv n A Mst L k u r st ∧ (minDist n L u + t ≤ n - 1 ∨ u = k) := by
    intro t
    induction t with
    | zero =>
      rcases backtrackInit_inv hk hM hcan with ⟨u, r, hi⟩
      refine ⟨u, r, hi, Or.inl ?_⟩
      have hs := minDist_spec hk hi.hu hi.u_reach
      have h1 : minDist n L u < n := hs.1
      have h2 : 1 ≤ n := by omega
      omega
    | succ t ih =>
      rcases ih with ⟨u, r, hinv_t, hdist_t⟩
      rw [iterUnary_succ]
      rcases backtrackStep_inv hk hinv_t with ⟨huk, hst_eq, hinv'⟩ | ⟨huk, v, rP, hinv', hlt⟩
      · exact ⟨u, r, hinv', Or.inr huk⟩
      · refine ⟨v, rP, hinv', ?_⟩
        rcases hdist_t with hle | heq
        · left; have : minDist n L v + 1 ≤ minDist n L u := hlt; omega
        · exact absurd heq huk
  let st := runBacktrack n A Mst L k
  rcases hiter_inv n with ⟨u_f, r_f, hst_inv0, hdist_f⟩
  have hst_inv : BacktrackInv n A Mst L k u_f r_f st := hst_inv0
  have hu_eq_k : u_f = k := by
    rcases hdist_f with hle | heq
    · have : minDist n L u_f = 0 := by omega
      exact (minDist_eq_zero_iff hk hst_inv.hu hst_inv.u_reach).mp this
    · exact heq
  have hrFin_eq : firstTrue n (fun j ↦ st.getD (n * n + n + j) false) = r_f :=
    firstTrue_eq_of_spec hst_inv.hr
      (by
        have h : st.getD (n * n + n + r_f) false = decide (r_f = r_f) := hst_inv.r_hot r_f hst_inv.hr
        simpa [List.getD_eq_getElem?_getD] using h)
      (fun j hj ↦ by
        have h : st.getD (n * n + n + j) false = decide (j = r_f) :=
          hst_inv.r_hot j (lt_trans hj hst_inv.hr)
        simpa [List.getD_eq_getElem?_getD, Nat.ne_of_lt hj] using h)
  have haug_eq : augmentStep n A k Mst =
      buildMat n (fun i j ↦ if i = k && j = r_f then true else getEntry st n i j) ++
        [true] := by
    have hok' : Mst.getD (n * n) false = true := hok
    have hcan' : canAugment n A Mst (buildLayers n A Mst k) = true := hcan
    dsimp only [augmentStep]
    rw [hok', hcan']
    simp only [Bool.and_self, ↓reduceIte]
    change buildMat n (fun i j ↦
      if i = k && j = firstTrue n (fun j ↦ st.getD (n * n + n + j) false) then true
      else getEntry st n i j) ++ [true] = _
    rw [hrFin_eq]
  have hget_aug : ∀ i < n, ∀ j < n,
      getEntry (augmentStep n A k Mst) n i j =
        if i = k ∧ j = r_f then true else getEntry st n i j := fun i hi j hj ↦ by
    rw [haug_eq]
    unfold getEntry
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; nlinarith)]
    have hbm := getEntry_buildMat
      (fun i' j' ↦ if i' = k && j' = r_f then true else getEntry st n i' j') hi hj
    unfold getEntry at hbm
    simpa [List.getD_eq_getElem?_getD, Bool.and_eq_true, decide_eq_true_eq] using hbm
  refine ⟨?_, ?_⟩
  · rw [haug_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  · refine
      { sub := fun i hi j hj h ↦ by
          rw [hget_aug i hi j hj] at h
          split_ifs at h with h1
          · rcases h1 with ⟨rfl, rfl⟩
            have := hst_inv.edge; rwa [hu_eq_k] at this
          · exact hst_inv.sub i hi j hj h
        left_uniq := fun i hi j₁ hj₁ j₂ hj₂ h1 h2 ↦ by
          rw [hget_aug i hi j₁ hj₁] at h1
          rw [hget_aug i hi j₂ hj₂] at h2
          by_cases hik : i = k
          · rw [hik] at h1 h2
            simp only [true_and] at h1 h2
            by_cases hj1r : j₁ = r_f
            · by_cases hj2r : j₂ = r_f
              · omega
              · have hu := hst_inv.uncovered k le_rfl hk j₂ hj₂
                simp [hj2r, hu] at h2
            · have hu := hst_inv.uncovered k le_rfl hk j₁ hj₁
              simp [hj1r, hu] at h1
          · simp only [hik, false_and, ↓reduceIte] at h1 h2
            exact hst_inv.left_uniq i hi j₁ hj₁ j₂ hj₂ h1 h2
        right_uniq := fun i₁ hi₁ i₂ hi₂ j hj h1 h2 ↦ by
          rw [hget_aug i₁ hi₁ j hj] at h1
          rw [hget_aug i₂ hi₂ j hj] at h2
          by_cases hjr : j = r_f
          · have haux : ∀ i < n, (if i = k ∧ j = r_f then true
                else getEntry st n i j) = true → i = k := fun i hi h ↦ by
              by_cases hik : i = k
              · exact hik
              · have := hst_inv.r_unmatched i hi
                rw [← hjr] at this
                simp [hik, this] at h
            rw [haux i₁ hi₁ h1, haux i₂ hi₂ h2]
          · simp only [hjr, and_false, ↓reduceIte] at h1 h2
            exact hst_inv.right_uniq i₁ hi₁ i₂ hi₂ j hj h1 h2
        covered := fun i hi ↦ by
          by_cases hik : i = k
          · rw [hik]
            refine ⟨r_f, hst_inv.hr, ?_⟩
            rw [hget_aug k hk r_f hst_inv.hr]; simp
          · rcases hst_inv.covered i (by omega) with ⟨j, hj, hMij⟩
            refine ⟨j, hj, ?_⟩
            rw [hget_aug i (by omega) j hj]; simp [hik, hMij]
        uncovered := fun i hki hi j hj ↦ by
          have hik : i ≠ k := by omega
          rw [hget_aug i hi j hj]
          simp [hik, hst_inv.uncovered i (by omega) hi j hj] }

private lemma runMatching_correct {n : ℕ} {A_mat : Fin n → Fin n → Bool} {A : List Bool}
    (hA_eq : ∀ i j (hi : i < n) (hj : j < n), getEntry A n i j = A_mat ⟨i, hi⟩ ⟨j, hj⟩) :
    let Mst := runMatching n A
    (Mst.getD (n * n) false = false → matchings A_mat = 0) ∧
    (Mst.getD (n * n) false = true →
      ∃ σ : Fin n ≃ Fin n,
        (∀ i : Fin n, A_mat i (σ i) = true) ∧
        (∀ i j : Fin n, getEntry Mst n i.1 j.1 = decide (j = σ i))) := by
  have hinv : ∀ k ≤ n,
      let Mst := iterUnary (fun p ↦ augmentStep n A p.1.2 p.2)
        (fun _ ↦ buildMat n (fun _ _ ↦ false) ++ [true]) () k
      (Mst.getD (n * n) false = false → matchings A_mat = 0) ∧
      (Mst.getD (n * n) false = true → IsPartialMatching n A Mst k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun h ↦ ?_, fun _ ↦ isPartialMatching_zero A⟩
      simp [iterUnary, List.getD_eq_getElem?_getD, List.getElem?_append_right] at h
    | succ k ih =>
      rcases ih (by omega) with ⟨hno, hyes⟩
      rw [iterUnary_succ]
      let Mprev := iterUnary (fun p ↦ augmentStep n A p.1.2 p.2)
        (fun _ ↦ buildMat n (fun _ _ ↦ false) ++ [true]) () k
      cases hok : Mprev.getD (n * n) false with
      | false =>
        have hstep_no : augmentStep n A k Mprev = buildMat n (getEntry Mprev n) ++ [false] := by
          unfold augmentStep
          rw [show Mprev.getD (n * n) false = false from hok]
          simp
        refine ⟨fun _ ↦ hno hok, fun ht ↦ ?_⟩
        rw [hstep_no, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)] at ht
        simp at ht
      | true =>
        cases hcan : canAugment n A Mprev (buildLayers n A Mprev k) with
        | false =>
          have hstep_no : augmentStep n A k Mprev = buildMat n (getEntry Mprev n) ++ [false] := by
            simp [augmentStep, hok, hcan]
          refine ⟨fun _ ↦ hall_no_matching (by omega) hA_eq (hyes hok) hcan, fun ht ↦ ?_⟩
          rw [hstep_no, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)] at ht
          simp at ht
        | true =>
          have hpres := augmentStep_preserves (by omega) hok (hyes hok) hcan
          exact ⟨(fun hf ↦ by rw [hpres.1] at hf; cases hf), fun _ ↦ hpres.2⟩
  rcases hinv n le_rfl with ⟨hno, hyes⟩
  refine ⟨hno, fun ht ↦ ?_⟩
  have hM := hyes ht
  let f : Fin n → Fin n := fun i ↦
    ⟨Classical.choose (hM.covered i.1 i.2), (Classical.choose_spec (hM.covered i.1 i.2)).1⟩
  have hf_mem : ∀ i : Fin n, getEntry (runMatching n A) n i.1 (f i).1 = true :=
    fun i ↦ (Classical.choose_spec (hM.covered i.1 i.2)).2
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    apply Fin.ext
    have h1 := hf_mem i₁
    have h2 := hf_mem i₂
    have heq : (f i₁).1 = (f i₂).1 := congrArg Fin.val h
    rw [heq] at h1
    exact hM.right_uniq i₁.1 i₁.2 i₂.1 i₂.2 (f i₂).1 (f i₂).2 h1 h2
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [← hA_eq i.1 (σ i).1 i.2 (σ i).2]
    exact hM.sub i.1 i.2 (σ i).1 (σ i).2 (hf_mem i)
  · by_cases h : j = σ i
    · subst h; simp [σ, hf_mem i]
    · simp only [h, decide_false]
      by_contra hne; rw [Bool.not_eq_false] at hne
      have heq := hM.left_uniq i.1 i.2 j.1 j.2 (σ i).1 (σ i).2 hne (hf_mem i)
      exact h (Fin.ext heq)

/-! ### Directed reachability closure & cycle/acyclicity theorem -/

private def hasWalk {n : ℕ} (D : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Prop
  | 1, i, j => D i j = true
  | d + 2, i, j => hasWalk D (d + 1) i j ∨ ∃ m : Fin n, hasWalk D (d + 1) i m ∧ D m j = true
  | 0, _, _ => False

private lemma hasWalk_mono {n : ℕ} {D : Fin n → Fin n → Bool} {d₁ d₂ : ℕ} {i j : Fin n}
    (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) (h : hasWalk D d₁ i j) : hasWalk D d₂ i j := by
  induction hle with
  | refl => exact h
  | @step m hm ih =>
    cases m with
    | zero => exact absurd (lt_of_lt_of_le Nat.zero_lt_one hd₁) (not_lt.mpr hm)
    | succ m' =>
      exact Or.inl ih

private lemma reachClose_eq_hasWalk {n : ℕ} {D_mat : Fin n → Fin n → Bool} {D : List Bool}
    (hD : ∀ i j (hi : i < n) (hj : j < n), getEntry D n i j = D_mat ⟨i, hi⟩ ⟨j, hj⟩) :
    ∀ t (i j : Fin n),
      getEntry (iterUnary (fun p ↦ reachStep n D p.2) (fun _ ↦ D) () t) n i.1 j.1 = true ↔
        hasWalk D_mat (t + 1) i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    simp [iterUnary, hD i.1 j.1 i.2 j.2, hasWalk]
  | succ t ih =>
    intro i j
    rw [iterUnary_succ]
    dsimp only [reachStep]
    rw [getEntry_buildMat _ i.2 j.2]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, hasWalk]
    constructor
    · rintro (h | ⟨m, hm, h1, h2⟩)
      · exact Or.inl ((ih i j).mp h)
      · exact Or.inr ⟨⟨m, hm⟩, (ih i ⟨m, hm⟩).mp h1, by rwa [← hD m j.1 hm j.2]⟩
    · rintro (h | ⟨m, h1, h2⟩)
      · exact Or.inl ((ih i j).mpr h)
      · exact Or.inr ⟨m.1, m.2, (ih i m).mpr h1, by rwa [hD m.1 j.1 m.2 j.2]⟩

private lemma walk_to_list {n : ℕ} {D : Fin n → Fin n → Bool} {d : ℕ} {i j : Fin n}
    (hd : 1 ≤ d) (h : hasWalk D d i j) :
    ∃ (p : List (Fin n)), 1 ≤ p.length ∧ p.head? = some i ∧
      ∀ a (ha : a < p.length),
        D (p[a]'ha) (if hlt : a + 1 < p.length then p[a + 1]'hlt else j) = true := by
  induction d generalizing j with
  | zero => omega
  | succ d' ih =>
    cases d' with
    | zero =>
      exact ⟨[i], by simp, rfl, fun a ha ↦ by
        have ha0 : a = 0 := by simp at ha; omega
        subst ha0; simpa [hasWalk] using h⟩
    | succ d'' =>
      rcases h with h' | ⟨m, h', hDmj⟩
      · exact ih (by omega) h'
      · rcases ih (by omega) h' with ⟨p, hlen, hhead, hedge⟩
        refine ⟨p ++ [m], by simp, ?_, fun a ha ↦ ?_⟩
        · cases p with
          | nil => simp at hlen
          | cons x xs => simpa using hhead
        · by_cases hlt : a < p.length
          · have h1 := hedge a hlt
            by_cases hlt2 : a + 1 < p.length
            · simp only [hlt2, ↓reduceDIte] at h1
              have hlt3 : a + 1 < (p ++ [m]).length := by simp; omega
              rw [List.getElem_append_left hlt, dif_pos hlt3, List.getElem_append_left hlt2]
              exact h1
            · have ha_last : a + 1 = p.length := by omega
              simp only [hlt2, ↓reduceDIte] at h1
              have hlt3 : a + 1 < (p ++ [m]).length := by simp; omega
              simp only [List.getElem_append_left hlt, hlt3, ↓reduceDIte]
              have hget_m : (p ++ [m])[a + 1]'hlt3 = m := by
                rw [List.getElem_append_right (by omega : p.length ≤ a + 1)]
                simp [ha_last]
              rw [hget_m]; exact h1
          · have ha_eq : a = p.length := by simp at ha; omega
            have hlt3 : ¬ a + 1 < (p ++ [m]).length := by simp; omega
            simp only [hlt3, ↓reduceDIte]
            rw [List.getElem_append_right (by omega : p.length ≤ a)]
            simp [ha_eq, hDmj]

private lemma cycle_gives_two_matchings {n : ℕ} {A' : Fin n → Fin n → Bool}
    (hdiag : ∀ i : Fin n, A' i i = true)
    (hwalk : ∃ (i : Fin n) (p : List (Fin n)), 1 ≤ p.length ∧ p.head? = some i ∧
      ∀ a (ha : a < p.length),
        (decide (p[a]'ha ≠ (if hlt : a + 1 < p.length then p[a + 1]'hlt else i)) &&
          A' (p[a]'ha) (if hlt : a + 1 < p.length then p[a + 1]'hlt else i)) = true) :
    2 ≤ matchings A' := by
  classical
  have hex_len : ∃ m : ℕ, ∃ (i : Fin n) (p : List (Fin n)), p.length = m ∧ 1 ≤ m ∧
      p.head? = some i ∧
      ∀ a (ha : a < p.length),
        let nxt := if hlt : a + 1 < p.length then p[a + 1] else i
        p[a] ≠ nxt ∧ A' p[a] nxt = true := by
    rcases hwalk with ⟨i, p, hlen, hhead, hedge⟩
    refine ⟨p.length, i, p, rfl, hlen, hhead, fun a ha ↦ ?_⟩
    simpa [Bool.and_eq_true] using hedge a ha
  let m₀ := Nat.find hex_len
  rcases Nat.find_spec hex_len with ⟨i₀, p₀, hlen₀, hm₀, hhead₀, hedge₀⟩
  have hnodup : p₀.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    have hdup' : ∃ (a b : Fin p₀.length), p₀[a.1]'a.2 = p₀[b.1]'b.2 ∧ a ≠ b := by
      by_contra h; push Not at h
      exact hdup fun a b hab ↦ h a b hab
    rcases hdup' with ⟨⟨a, ha⟩, ⟨b, hb⟩, hab_eq, hab_ne⟩
    have hlt : a < b ∨ b < a := Nat.lt_or_gt_of_ne (fun h ↦ hab_ne (Fin.ext h))
    have ⟨a', b', ha', hb', hlt', heq'⟩ :
        ∃ a' b', ∃ (ha' : a' < p₀.length) (hb' : b' < p₀.length),
          a' < b' ∧ p₀[a']'ha' = p₀[b']'hb' := by
      rcases hlt with h | h
      · exact ⟨a, b, ha, hb, h, hab_eq⟩
      · exact ⟨b, a, hb, ha, h, hab_eq.symm⟩
    let q := (p₀.drop a').take (b' - a')
    have hq_len : q.length = b' - a' := by simp [q]; omega
    have hq_lt : q.length < m₀ := by omega
    have hq_pos : 1 ≤ q.length := by omega
    have hq_get : ∀ c (hc : c < q.length), q[c]'hc = p₀[a' + c]'(by omega) := fun c hc ↦ by
      simp [q]
    have hq_head : q.head? = some (p₀[a']'ha') := by
      have h0 : 0 < q.length := by omega
      rw [List.head?_eq_some_head (List.ne_nil_of_length_pos h0),
        List.head_eq_getElem_zero, hq_get 0 h0]
      simp
    have hq_edge : ∀ c (hc : c < q.length),
        let nxt := if hlt : c + 1 < q.length then q[c + 1] else p₀[a']'ha'
        q[c] ≠ nxt ∧ A' q[c] nxt = true := fun c hc ↦ by
      have hc' : a' + c < p₀.length := by omega
      have h := hedge₀ (a' + c) hc'
      have hnxt : (if hlt : c + 1 < q.length then q[c + 1] else p₀[a']'ha') =
          (if hlt : a' + c + 1 < p₀.length then p₀[a' + c + 1] else i₀) := by
        by_cases h1 : c + 1 < q.length
        · have h2 : a' + c + 1 < p₀.length := by omega
          simp only [h1, h2, ↓reduceDIte, hq_get (c + 1) h1]
          congr 1
        · have hc_last : a' + c + 1 = b' := by omega
          have h2 : a' + c + 1 < p₀.length := by omega
          simp only [h1, h2, ↓reduceDIte]
          simpa [hc_last] using heq'
      simpa [hq_get c hc, hnxt] using h
    exact Nat.find_min hex_len hq_lt ⟨p₀[a']'ha', q, rfl, hq_pos, hq_head, hq_edge⟩
  let nextIdx : Fin p₀.length → Fin p₀.length := fun a ↦
    if h : a.1 + 1 < p₀.length then ⟨a.1 + 1, h⟩ else ⟨0, by omega⟩
  have hnext_inj : Function.Injective nextIdx := by
    intro a b h
    simp only [nextIdx] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · have := congrArg Fin.val h; simp at this
    · have := congrArg Fin.val h; simp at this
    · exact Fin.ext (by omega)
  let nextEquiv : Fin p₀.length ≃ Fin p₀.length :=
    Equiv.ofBijective nextIdx (Finite.injective_iff_bijective.mp hnext_inj)
  have hpos_get : ∀ x : Fin n, x ∈ p₀ → ∃ a : Fin p₀.length, p₀[a.1]'a.2 = x := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  let τFun : Fin n → Fin n := fun x ↦
    if hx : x ∈ p₀ then
      let a := Classical.choose (hpos_get x hx)
      p₀[(nextEquiv a).1]'(nextEquiv a).2
    else x
  have hτ_on : ∀ a : Fin p₀.length, τFun (p₀[a.1]'a.2) = p₀[(nextEquiv a).1]'(nextEquiv a).2 := by
    intro a
    have hmem : p₀[a.1]'a.2 ∈ p₀ := List.getElem_mem a.2
    simp only [τFun, hmem, ↓reduceDIte]
    have ha_eq : Classical.choose (hpos_get (p₀[a.1]'a.2) hmem) = a := by
      have hs := Classical.choose_spec (hpos_get (p₀[a.1]'a.2) hmem)
      exact Fin.ext ((List.nodup_iff_injective_getElem.mp hnodup) hs |> congrArg Fin.val)
    rw [ha_eq]
  have hτ_off : ∀ x : Fin n, x ∉ p₀ → τFun x = x := fun x hx ↦ by simp [τFun, hx]
  have hτ_inj : Function.Injective τFun := by
    intro x y hxy
    by_cases hx : x ∈ p₀ <;> by_cases hy : y ∈ p₀
    · rcases hpos_get x hx with ⟨a, rfl⟩
      rcases hpos_get y hy with ⟨b, rfl⟩
      rw [hτ_on a, hτ_on b] at hxy
      have hab : nextEquiv a = nextEquiv b :=
        Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) hxy))
      rw [nextEquiv.injective hab]
    · rcases hpos_get x hx with ⟨a, rfl⟩
      rw [hτ_on a, hτ_off y hy] at hxy
      exact absurd (hxy ▸ List.getElem_mem (nextEquiv a).2) hy
    · rcases hpos_get y hy with ⟨b, rfl⟩
      rw [hτ_off x hx, hτ_on b] at hxy
      exact absurd (hxy.symm ▸ List.getElem_mem (nextEquiv b).2) hx
    · rwa [hτ_off x hx, hτ_off y hy] at hxy
  let τ : Fin n ≃ Fin n := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_valid : ∀ x : Fin n, A' x (τ x) = true := fun x ↦ by
    by_cases hx : x ∈ p₀
    · rcases hpos_get x hx with ⟨a, rfl⟩
      change A' (p₀[a.1]'a.2) (τFun (p₀[a.1]'a.2)) = true
      rw [hτ_on a]
      have h := (hedge₀ a.1 a.2).2
      have hget0 : p₀[0]'(by omega) = i₀ := by
        rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)),
          List.head_eq_getElem_zero] at hhead₀
        exact Option.some.inj hhead₀
      have hnxt : p₀[(nextEquiv a).1]'(nextEquiv a).2 =
          (if hlt : a.1 + 1 < p₀.length then p₀[a.1 + 1] else i₀) := by
        change p₀[(nextIdx a).1]'(nextIdx a).2 = _
        simp only [nextIdx]
        split_ifs with h1 <;> simp [hget0]
      rwa [hnxt]
    · change A' x (τFun x) = true
      rw [hτ_off x hx]; exact hdiag x
  have hτ_ne_id : τ ≠ Equiv.refl _ := fun hEq ↦ by
    let a0 : Fin p₀.length := ⟨0, by omega⟩
    have h0 : τ (p₀[0]'(by omega)) = p₀[0]'(by omega) := by rw [hEq]; rfl
    change τFun (p₀[a0.1]'a0.2) = p₀[0]'(by omega) at h0
    rw [hτ_on a0] at h0
    have hget0 : p₀[0]'(by omega) = i₀ := by
      rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)),
        List.head_eq_getElem_zero] at hhead₀
      exact Option.some.inj hhead₀
    have hne0 := (hedge₀ 0 (by omega)).1
    have hnxt : p₀[(nextEquiv a0).1]'(nextEquiv a0).2 =
        (if hlt : 0 + 1 < p₀.length then p₀[0 + 1] else i₀) := by
      change p₀[(nextIdx a0).1]'(nextIdx a0).2 = _
      simp only [nextIdx, a0]
      split_ifs with h1 <;> simp [hget0]
    rw [hnxt] at h0
    exact hne0 h0.symm
  unfold matchings
  let m1 : {e : Fin n ≃ Fin n // ∀ i, A' i (e i) = true} := ⟨Equiv.refl _, hdiag⟩
  let m2 : {e : Fin n ≃ Fin n // ∀ i, A' i (e i) = true} := ⟨τ, hτ_valid⟩
  have hne : m1 ≠ m2 := fun h ↦ hτ_ne_id (congrArg Subtype.val h).symm
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨m1, m2, hne⟩

private lemma acyclic_implies_unique {n : ℕ} {A' : Fin n → Fin n → Bool}
    (hdiag : ∀ i : Fin n, A' i i = true)
    (hacyc : ∀ i : Fin n, ¬ hasWalk (fun x y ↦ decide (x ≠ y) && A' x y) n i i) :
    matchings A' = 1 := by
  let D : Fin n → Fin n → Bool := fun x y ↦ decide (x ≠ y) && A' x y
  have hpow : ∀ (τ : Fin n ≃ Fin n), (∀ i, A' i (τ i) = true) →
      ∀ (i : Fin n), τ i ≠ i → ∀ d, 1 ≤ d → hasWalk D d i ((τ^[d]) i) := by
    intro τ hτ i hne d hd
    induction d with
    | zero => omega
    | succ d' ih =>
      cases d' with
      | zero =>
        simp only [Function.iterate_one, hasWalk, D, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hne.symm, hτ i⟩
      | succ d'' =>
        have hprev := ih (by omega)
        have hne_cur : τ ((τ^[d'' + 1]) i) ≠ (τ^[d'' + 1]) i := fun h ↦ by
          have := τ.injective.iterate (d'' + 1) (by
            simpa [← Function.iterate_succ_apply'] using h)
          exact hne this
        have hstep : D ((τ^[d'' + 1]) i) ((τ^[d'' + 2]) i) = true := by
          simp only [D, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by
            rw [show (τ^[d'' + 2]) i = τ ((τ^[d'' + 1]) i) from
              Function.iterate_succ_apply' τ (d'' + 1) i]
            exact hne_cur.symm, by
            rw [show (τ^[d'' + 2]) i = τ ((τ^[d'' + 1]) i) from
              Function.iterate_succ_apply' τ (d'' + 1) i]
            exact hτ ((τ^[d'' + 1]) i)⟩
        exact Or.inr ⟨(τ^[d'' + 1]) i, hprev, hstep⟩
  unfold matchings
  haveI : Unique {e : Fin n ≃ Fin n // ∀ i, A' i (e i) = true} :=
    { default := ⟨Equiv.refl _, hdiag⟩
      uniq := fun ⟨τ, hτ⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ by
        by_contra hne
        have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (τ^[m]) i = i := by
          let f : Fin (n + 1) → Fin n := fun a ↦ (τ^[a.1]) i
          rcases Fintype.exists_ne_map_eq_of_card_lt f (by simp) with ⟨a, b, hab, hfeq⟩
          have ⟨a', b', hlt', hbn, heq'⟩ :
              ∃ a' b', a' < b' ∧ b' ≤ n ∧ (τ^[a']) i = (τ^[b']) i := by
            rcases Nat.lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h)) with h | h
            · exact ⟨a.1, b.1, h, by omega, hfeq⟩
            · exact ⟨b.1, a.1, h, by omega, hfeq.symm⟩
          refine ⟨b' - a', by omega, by omega, ?_⟩
          apply τ.injective.iterate a'
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
          exact heq'.symm
        rcases hex with ⟨m₀, hm1, hmn, hmi⟩
        have hwalk_m : hasWalk D m₀ i i := by
          have := hpow τ hτ i hne m₀ hm1
          rwa [hmi] at this
        exact hacyc i (hasWalk_mono hm1 hmn hwalk_m)) }
  exact Nat.card_unique

private lemma matchings_perm_cols {n : ℕ} (A : Fin n → Fin n → Bool) (σ : Fin n ≃ Fin n) :
    matchings (fun i j ↦ A i (σ j)) = matchings A := by
  unfold matchings
  let e : {τ : Fin n ≃ Fin n // ∀ i, A i (σ (τ i)) = true} ≃
      {τ : Fin n ≃ Fin n // ∀ i, A i (τ i) = true} :=
    { toFun := fun ⟨τ, hτ⟩ ↦ ⟨τ.trans σ, fun i ↦ hτ i⟩
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨τ.trans σ.symm, fun i ↦ by simpa using hτ i⟩
      left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by ext i; simp)
      right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by ext i; simp) }
  exact Nat.card_congr e

theorem solve : OMA.R_mo_403860_R1.H1 := by
  refine ⟨norm, ⟨?_⟩, ?_⟩
  · exact (computableInPolyTime_iff.mp cip_norm).some
  · intro l r A
    obtain ⟨hL, hR, hM⟩ := parse_encode A
    by_cases hlr : l = r
    · subst hlr
      by_cases hl0 : l = 0
      · subst hl0
        left
        refine ⟨2, 2, B2, ?_, ?_⟩
        · simp [norm, hL, hR, encode_B2]
        · rw [matchings_B2, matchings_zero]
      · by_cases hl1 : l = 1
        · subst hl1
          left
          have hA0 : (parseMat (encode A)).getD 0 false = A 0 0 := by
            rw [hM]; simpa [getEntry] using flatten_ofFn_getD A (by omega) (by omega)
          cases h00 : A 0 0 with
          | true =>
            refine ⟨2, 2, B2, ?_, ?_⟩
            · have hA0' : (parseMat (encode A)).getD 0 false = true := by rw [hA0, h00]
              unfold norm; dsimp only; rw [hL, hR, hA0']; rfl
            · rw [matchings_B2, matchings_one, h00]; simp
          | false =>
            refine ⟨1, 1, B1, ?_, ?_⟩
            · have hA0' : (parseMat (encode A)).getD 0 false = false := by rw [hA0, h00]
              unfold norm; dsimp only; rw [hL, hR, hA0']; rfl
            · rw [matchings_B1, matchings_one, h00]; simp
        · have hl2 : 2 ≤ l := by omega
          have hA_eq : ∀ i j (hi : i < l) (hj : j < l),
              getEntry (parseMat (encode A)) l i j = A ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj ↦ by
            rw [hM]; exact flatten_ofFn_getD A hi hj
          have hrm := runMatching_correct hA_eq
          let Mst := runMatching l (parseMat (encode A))
          cases hok : Mst.getD (l * l) false with
          | false =>
            left
            refine ⟨1, 1, B1, ?_, ?_⟩
            · unfold norm; rw [hL, hR]; simp only [decide_true, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hl0, hl1, decide_false]
              rw [show (runMatching l (parseMat (encode A))).getD (l * l) false = false from hok]
              simp [encode_B1]
            · rw [matchings_B1, hrm.1 hok]
          | true =>
            rcases hrm.2 hok with ⟨σ, hσ_valid, hσ_eq⟩
            let A'_fn : Fin l → Fin l → Bool := fun i j ↦ A i (σ j)
            have hA'_diag : ∀ i : Fin l, A'_fn i i = true := fun i ↦ hσ_valid i
            have hA'_match : matchings A'_fn = matchings A := matchings_perm_cols A σ
            let A'_list := permuteCols l (parseMat (encode A)) Mst
            have hA'_get : ∀ i j (hi : i < l) (hj : j < l),
                getEntry A'_list l i j = A'_fn ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj ↦ by
              simp only [A'_list, permuteCols, getEntry_buildMat _ hi hj]
              apply Bool.eq_iff_iff.mpr
              simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, A'_fn]
              constructor
              · rintro ⟨rm, hrm_lt, h1, h2⟩
                rw [hA_eq i rm hi hrm_lt] at h1
                have hσr : ⟨rm, hrm_lt⟩ = σ ⟨j, hj⟩ := by
                  simpa using (hσ_eq ⟨j, hj⟩ ⟨rm, hrm_lt⟩).symm.trans h2
                simpa [hσr] using h1
              · intro h
                refine ⟨(σ ⟨j, hj⟩).1, (σ ⟨j, hj⟩).2, ?_, ?_⟩
                · rw [hA_eq i _ hi (σ ⟨j, hj⟩).2]; exact h
                · rw [hσ_eq ⟨j, hj⟩ (σ ⟨j, hj⟩)]; simp
            have hA'_enc : A'_list = (List.ofFn fun i : Fin l ↦ List.ofFn (A'_fn i)).flatten :=
              buildMat_eq_flatten A'_fn _ (fun i j hi hj ↦ by
                have := hA'_get i j hi hj
                simpa [A'_list, permuteCols, getEntry_buildMat _ hi hj] using this)
            let D_fn : Fin l → Fin l → Bool := fun i j ↦ decide (i ≠ j) && A'_fn i j
            let D_list := offDiag l A'_list
            have hD_get : ∀ i j (hi : i < l) (hj : j < l),
                getEntry D_list l i j = D_fn ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj ↦ by
              simp only [D_list, offDiag, getEntry_buildMat _ hi hj, hA'_get i j hi hj, D_fn]
              congr 1; simp [Fin.ext_iff]
            have hR_iff : ∀ i : Fin l,
                getEntry (reachClose l D_list) l i.1 i.1 = true ↔ hasWalk D_fn (l + 1) i i :=
              fun i ↦ reachClose_eq_hasWalk hD_get l i i
            let R := reachClose l D_list
            cases hcyc : ((List.range l).any fun i ↦ getEntry R l i i) with
            | true =>
              right
              have hcyc_ex : ∃ i : Fin l, hasWalk D_fn (l + 1) i i := by
                rw [List.any_eq_true] at hcyc
                rcases hcyc with ⟨i, hi, hRi⟩
                exact ⟨⟨i, List.mem_range.mp hi⟩, (hR_iff ⟨i, List.mem_range.mp hi⟩).mp hRi⟩
              have h2m : 2 ≤ matchings A'_fn := by
                rcases hcyc_ex with ⟨i, hi⟩
                rcases walk_to_list (by omega) hi with ⟨p, hp1, hp2, hp3⟩
                exact cycle_gives_two_matchings hA'_diag ⟨i, p, hp1, hp2, hp3⟩
              refine ⟨l, A'_fn, hl2, hA'_diag, h2m, ?_, hA'_match⟩
              unfold norm; rw [hL, hR]; simp only [decide_true, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hl0, hl1, decide_false]
              rw [show (runMatching l (parseMat (encode A))).getD (l * l) false = true from hok]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [show ((List.range l).any fun i ↦ getEntry (reachClose l (offDiag l
                (permuteCols l (parseMat (encode A)) (runMatching l (parseMat (encode A)))))) l i i) = true
                from hcyc]
              simp only [↓reduceIte, encode, ← hA'_enc]; rfl
            | false =>
              left
              have hacyc : ∀ i : Fin l, ¬ hasWalk D_fn l i i := by
                rw [List.any_eq_false] at hcyc
                intro i hi
                have hni := hcyc i.1 (List.mem_range.mpr i.2)
                have hpos := (hR_iff i).mpr (hasWalk_mono (by omega) (Nat.le_succ l) hi)
                exact hni hpos
              refine ⟨2, 2, B2, ?_, ?_⟩
              · unfold norm; rw [hL, hR]; simp only [decide_true, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, hl0, hl1, decide_false]
                rw [show (runMatching l (parseMat (encode A))).getD (l * l) false = true from hok]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [show ((List.range l).any fun i ↦ getEntry (reachClose l (offDiag l
                  (permuteCols l (parseMat (encode A)) (runMatching l (parseMat (encode A)))))) l i i) = false
                  from hcyc]
                simp [encode_B2]
              · rw [matchings_B2, ← hA'_match, acyclic_implies_unique hA'_diag hacyc]
    · left
      refine ⟨1, 1, B1, ?_, ?_⟩
      · simp [norm, hL, hR, hlr, encode_B1]
      · rw [matchings_B1, matchings_ne A hlr]

end Correctness

end MO403860H1

theorem OMA.solution : OMA.R_mo_403860_R1.H1 := MO403860H1.solve
