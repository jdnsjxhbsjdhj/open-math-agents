import OMAStatements.S_mo_432689
open OMA.S_mo_432689

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0413a3244140e3912f3652b69afb79e98a5378ba/proofs/mo-314508.lean (via LTS Wiki)
-- Adapted from @jonradoff, removing the directed cycle material and porting to this encoding.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Includes PaperLib from Google DeepMind formal-papers commit e40841e338.
-- Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0

section PLM32

section

namespace Polynomial

theorem zq6k (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

end Polynomial

namespace Turing

open Computability StateTransition

lemma zqf {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma zq9r {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma zq4t {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma zq8 {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [zq4t f s hstep, hev]⟩

lemma zqe {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

noncomputable def zq2c {K : Type} [DecidableEq K] [Fintype K]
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
  have hinit : initList tm L = c₀ := zqf hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := zqf hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def zq30 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.zq30 + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.zq30
  | .branch _ q₁ q₂ => max q₁.zq30 q₂.zq30
  | .goto _ | .halt => 0

@[simp] 
lemma zqge {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).zq30 = q.zq30 + 1 := by rfl

@[simp] 
lemma zqgq {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).zq30 = q.zq30 := by rfl

@[simp] 
lemma zqgu {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).zq30 = q.zq30 := by rfl

@[simp] 
lemma zqgf {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).zq30 = q.zq30 := by rfl

@[simp] 
lemma zqfd {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).zq30 = max q₁.zq30 q₂.zq30 := by rfl

theorem zqdh {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.zq30 := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, zqge]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, zqgq] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, zqgu]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, zqgf] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, zqfd]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def zq7j (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).zq30

theorem zqc9 (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).zq30 ≤ tm.zq7j := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').zq30) (Finset.mem_univ l)

theorem zqef (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.zq7j := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.zqdh (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.zqc9 l) _)

theorem zqca (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.zq7j := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, zq9r] at h; cases h
    · rw [zq4t tm.step t hstep] at h
      have h₁ := tm.zqef hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

lemma zqd7 (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.zq7j := by
  have hiter := tm.zqca h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (zqd7 tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

noncomputable def TM2ComputableInPolyTime.zq5f {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.zq7j * h.time

@[simp] 
lemma TM2ComputableInPolyTime.zqdt {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.zq5f.eval n = n + h.tm.zq7j * h.time.eval n := by simp [zq5f]

theorem TM2ComputableInPolyTime.zq8i {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.zq5f.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [zqdt, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def zq6 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma zqc2 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    zq6 ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp] 
lemma zq1v {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    zq6 ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp] 
lemma zq69 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (zq6 ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [zq6]

@[simp] 
lemma zqe5 {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = zq6 ea.encode eb.encode := by rfl

def zq0 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

@[simp] 
lemma zqt {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    zq0 ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem zq0.zq57 {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : zq0 ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.zq5f, h.zq8i⟩

end Computability

end

end PLM32

section PLM33

section

namespace Turing

open Computability StateTransition

noncomputable def zq1d (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma zq1l {α : Type} (x : α) : (zq1d α).isSome := by
  classical simp [zq1d, show Nonempty α from ⟨x⟩]

def zq7s {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (zq7s k xs q)

lemma zqcx {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (zq7s k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [zq7s]
  | cons x xs ih =>
    simp only [zq7s, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev zqei (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def zqc0 (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (zqei αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => zq7s true (w₀.reverse : List (zqei αΓ βΓ true)) .halt

def zqac (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (zqei αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def zq58 {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := zqei αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := zqc0 αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (zqc0 αΓ βΓ w₀)))^[s]
          (some (zqac αΓ βΓ (some false) u [])) =
          some (zqac αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine zq8 ?_ ih
        exact congrArg some (zqf rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (zqc0 αΓ βΓ w₀)))^[s]
          (some (zqac αΓ βΓ (some true) [] [])) =
          some (zqac αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, zqc0, zqac]
      rw [zqcx, List.reverse_reverse]
      exact congrArg some (zqf rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (zq2c false true (zqei αΓ βΓ) Bool false Bool false
        (zqc0 αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (zqac αΓ βΓ (some false) L [])
        (zqac αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (zqe (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

@[simp] 
lemma zqfq {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (zq58 ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

def zq3s {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (zq3s injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (zq3s injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (zq3s injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (zq3s injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (zq3s injK injΛ onHalt getσ setσ q₁) (zq3s injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def zq19 {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma zqfl {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (zq3s injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      zq19 injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [zq3s, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [zq3s, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [zq3s, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [zq3s, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [zq3s, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [zq3s, TM2.stepAux, zq19, hget]
  | halt => cases onHalt <;> rfl

lemma zq73 {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = zq3s injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (zq19 injK injΛ onHalt mkσ mkStk c)) =
      some (zq19 injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [zq9r] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [zq4t _ t hstep₀] at ht
      have hstep : TM2.step M' (zq19 injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (zq19 injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, zqfl injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [zq4t _ t hstep]; exact ih ht

def zq2s {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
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

lemma zq10 {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = zq2s kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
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
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [zq2s, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (zqf rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine zq8 ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [zq2s, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (zqf rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

abbrev zq6r (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def zq6i (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (zq6r αΓ βΓ) Bool (Option (Option βΓ))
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
  | true => zq2s 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def zq2r (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (zq6r αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def zq2i (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := zq6r αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := zq6i αΓ βΓ (zq1d βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := zq1d βΓ
    let zqb := zq6i αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step zqb))^[s] (some (zq2r αΓ βΓ (some false) L [] [])) =
          some (zq2r αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := zq1l b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq2r αΓ βΓ (some false) u [] [])) =
              some (zq2r αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (zqb false) none _) = _
            simp only [zqb, zq6i, hb, TM2.stepAux, zq2r]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine zq8 ?_ ih
            change some (TM2.stepAux (zqb false) none _) = _
            simp only [zqb, zq6i, hb, TM2.stepAux, zq2r]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq2r αΓ βΓ (some false) u acc [])) =
              some (zq2r αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (zqb false) none _) = _
            simp only [zqb, zq6i, hb, TM2.stepAux, zq2r, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine zq8 ?_ (ih acc)
              change some (TM2.stepAux (zqb false) none _) = _
              dsimp only [zqb, zq6i]
              rw [hb]
              dsimp only [TM2.stepAux, zq2r, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine zq8 ?_ (ih (b :: acc))
              change some (TM2.stepAux (zqb false) none _) = _
              dsimp only [zqb, zq6i]
              rw [hb]
              dsimp only [TM2.stepAux, zq2r, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (zq6r αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : zq2r αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          zqf rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := zq10 zqb 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt zq1l rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (zq6r αΓ βΓ) Bool (Option (Option βΓ))) =
            zq2r αΓ βΓ none [] [] (L.filterMap p) :=
          zqf rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases zqe h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (zq6r αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@zq2c (Fin 3) _ _ 0 2 (zq6r αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none zqb (L : List (zq6r αΓ βΓ 0))
        (L.filterMap p : List (zq6r αΓ βΓ 2)) (2 * L.length + 2)
        (zq2r αΓ βΓ (some false) L [] [])
        (zq2r αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp] 
lemma zqe2 (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (zq2i αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def zq9m {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (zq6 ea eb) ea Prod.fst :=
  let M := zq2i (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (zq6 ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [zqc2, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (zq6 ea eb p) }

@[simp] 
lemma zqgn {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (zq9m ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def zq9o {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (zq6 ea eb) eb Prod.snd :=
  let M := zq2i (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (zq6 ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [zqc2, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (zq6 ea eb p) }

@[simp] 
lemma zqgp {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (zq9o ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

theorem zq12 {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    zq0 ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem zq1z {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    zq0 ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨zq58 ea eb b₀⟩

theorem zq2p {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    zq0 (zq6 ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨zq9m ea eb⟩

theorem zq2n {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    zq0 (zq6 ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨zq9o ea eb⟩

end Computability

end

end PLM33

section PLM34

section

namespace Turing

open Computability StateTransition

abbrev zqit (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev zqjf (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev zqjc {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    zqit K₁ K₂ → Type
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
  let K' := zqit h₁.tm.K h₂.tm.K
  let Γ' := zqjc h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := zqjf h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let zqb : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      zq3s injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      zq2s (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (zq1d βΓ)
    | .inr true =>
      zq2s (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      zq3s injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.zq5f
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := zqb }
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
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (zq19 injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, zq73 injK₁ injΛ₁ (some (.inr false))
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
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) zqb (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : zq19 injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    zqf rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [zq19, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := zq10 zqb (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (zq1d βΓ) zq1l rfl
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
  have hp_rev₂ := zq10 zqb (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀))
    zq1l rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      zq19 injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    zqf rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [zq19, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (zq19 injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, zq73 injK₂ injΛ₂ none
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
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) zqb (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (zq19 injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases zqe (zqe (zqe hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.zq8i a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact h₂.time.zq6k hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @zq2c K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ zqb (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (zq19 injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (zq19 injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [zq19, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [zq19, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [zq19, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [zq19, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev zqiw (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev zqjd (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev zqjg {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : zqiw K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev zqhm (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (zq6 eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := zqiw h₁.tm.K h₂.tm.K
  let Γ' := zqjg h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := zqjd h₁.tm.Λ h₂.tm.Λ
  let Scratch := zqhm αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let zqb : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match zq1d αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      zq2s (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (zq1d (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      zq3s injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      zq2s (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (zq1d βΓ)
    | .inr 3 =>
      zq2s (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      zq3s injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      zq2s (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (zq1d γΓ)
    | .inr 5 =>
      zq2s (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (zq1d (βΓ ⊕ γΓ))
    | .inr 6 =>
      zq2s (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (zq1d (βΓ ⊕ γΓ))
  let B₁ := h₁.zq5f
  let B₂ := h₂.zq5f
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
      Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := zqb }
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
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (zq6 eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [zq1v]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step zqb))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : zq1d αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (zqb (.inr 0)) v₀ _) = _
        simp only [zqb, ha, TM2.stepAux]
        exact congrArg some (zqf rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := zq1l x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step zqb))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (zqb (.inr 0)) v₀ _) = _
          simp only [zqb, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (zqf rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine zq8 ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (zqb (.inr 0)) v₀ _) = _
          simp only [zqb, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (zqf rfl rfl fun j ↦ by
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
  have hp1 := zq10 zqb (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (zq1d (h₁.tm.Γ h₁.tm.k₀)) zq1l rfl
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
      zq19 injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [zq19, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (zq19 injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, zq73 injK₁ injΛ₁ (some (.inr 2))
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
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) zqb (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : zq19 injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (zq19 injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [zq19, mkStk₁, halt₁, haltList, base₂, emptyStk]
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
  have hp3 := zq10 zqb (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (zq1d βΓ) zq1l rfl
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
  have hp4 := zq10 zqb (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀)) zq1l rfl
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
      zq19 injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [zq19, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (zq19 injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, zq73 injK₂ injΛ₂ (some (.inr 4))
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
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) zqb (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : zq19 injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (zq19 injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [zq19, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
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
  have hp6 := zq10 zqb (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (zq1d γΓ) zq1l rfl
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
  have hp7 := zq10 zqb (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (zq1d (βΓ ⊕ γΓ)) zq1l rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := zq10 zqb (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (zq1d (βΓ ⊕ γΓ)) zq1l rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step zqb))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases zqe
      (zqe
        (zqe
          (zqe
            (zqe
              (zqe
                (zqe (zqe hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.zq8i a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.zq8i a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  refine @zq2c K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ zqb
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

theorem zq0.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : zq0 ea eb f) (hg : zq0 eb ec g) :
    zq0 ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem zq0.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : zq0 ea eb f₁) (hf₂ : zq0 ea ec f₂) :
    zq0 ea (zq6 eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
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

def InNP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    zq0 (zq6 ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true

@[simp] 
lemma zqin {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InNP ea L ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        zq0 (zq6 ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true :=
  Iff.rfl

def zq1i {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β, zq0 ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

@[simp] 
lemma zq85 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    zq1i ea eb L₁ L₂ ↔
      ∃ f : α → β, zq0 ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

end Computability

namespace Turing

open Computability StateTransition

noncomputable def zqb2 (op : Bool → Bool) :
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
      evals_in_steps := congrArg some (zqf rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

noncomputable def zqcu :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  zqb2 Bool.not

abbrev zqip : Bool → Type | false => Bool ⊕ Bool | true => Bool

noncomputable def zq5j (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (zq6 encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := zqip, Λ := Unit, main := (),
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
        (zqf rfl rfl fun k ↦ by
          simp only [zq1v, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

noncomputable def zqcy :
    TM2ComputableInPolyTime (zq6 encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  zq5j Bool.and

noncomputable def zqd9 :
    TM2ComputableInPolyTime (zq6 encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  zq5j Bool.or

def zqn (n : ℕ) : List Unit := List.replicate n ()

noncomputable def zq5a {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea zqn (fun a ↦ (ea a).length) := by
  let M := zq2i αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = zqn (ea a).length := by
    dsimp only [zqn]
    induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

noncomputable def zq8d :
    TM2ComputableInPolyTime (zq6 zqn zqn) zqn
      (fun p ↦ p.1 + p.2) :=
  let M := zq5a (zq6 zqn zqn)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [zqn] using M.outputsFun (m, n) }

abbrev zqfm : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

def zq5y : Fin 5 → TM2.Stmt zqfm (Fin 5) (Option (Unit ⊕ Unit))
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

def zq4m (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg zqfm (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩

noncomputable def zq8b :
    TM2ComputableInPolyTime (zq6 zqn zqn) zqn
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := zqfm, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := zq5y }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := zq6 zqn zqn (m, n)
    let instΓ0 : Fintype (zqfm 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
        (zq6 zqn zqn (m, n)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Unit).invFun (zqn (m * n)) =
        zqn (m * n) := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 0) u a b 0 0)) =
          some (zq4m (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine zq8 ?_ (ih (a + 1) b)
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine zq8 ?_ (ih a (b + 1))
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 2) [] a b c out)) =
          some (zq4m (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [Nat.add_right_comm]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine zq8 ?_ heq
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 3) [] a b c out)) =
          some (zq4m (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [Nat.add_right_comm]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine zq8 ?_ heq
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 1) [] a b 0 out)) =
          some (zq4m (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [Nat.zero_mul, Nat.add_zero]
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step zq5y (zq4m (some 1) [] (a + 1) b 0 out) =
            some (zq4m (some 2) [] a b 0 out) :=
          congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
        have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
        have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
        rcases zq8 hstep0 (zqe (zqe h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            Nat.add_one_mul a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 4) [] 0 b 0 out)) =
          some (zq4m none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [Nat.add_right_comm]
        refine zq8 ?_ (ih out)
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, zqn, List.filter_append, List.filter_replicate]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, zqn, List.filter_append, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 0) L 0 0 0 0)) =
          some (zq4m none [] 0 0 0 (m * n)) := by
      rcases zqe (zqe hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, zqn]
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
      (@zq2c (Fin 5) _ _ 0 4 zqfm instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none zq5y (L : List (zqfm 0))
        (List.replicate (m * n) () : List (zqfm 4))
        ((L.length + 2) * (2 * L.length + 4))
        (zq4m (some 0) L 0 0 0 0) (zq4m none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

noncomputable def zqcg {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (c : ℕ) : ∀ n : ℕ,
      TM2ComputableInPolyTime ea zqn (fun a ↦ c * (ea a).length ^ n)
  | 0 =>
    let h := zq58 ea zqn c
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | n + 1 =>
    let h := zqcg ea c n
    let hmul := (h.prodMk (zq5a ea)).comp zq8b
    { tm := hmul.tm, inputAlphabet := hmul.inputAlphabet, outputAlphabet := hmul.outputAlphabet,
      time := hmul.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, pow_succ, ← mul_assoc] using hmul.outputsFun a }

noncomputable def zqar {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) : ∀ d : ℕ,
      TM2ComputableInPolyTime ea zqn
        (fun a ↦ ∑ i ∈ Finset.range d, q.coeff i * (ea a).length ^ i)
  | 0 =>
    let h := zq58 ea zqn 0
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | d + 1 =>
    let h₁ := zqar ea q d
    let h₂ := zqcg ea (q.coeff d) d
    let hsum := (h₁.prodMk h₂).comp zq8d
    { tm := hsum.tm, inputAlphabet := hsum.inputAlphabet, outputAlphabet := hsum.outputAlphabet,
      time := hsum.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, Finset.sum_range_succ] using hsum.outputsFun a }

noncomputable def zqh4 {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) :
    TM2ComputableInPolyTime ea zqn (fun a ↦ q.eval (ea a).length) :=
  let h := zqar ea q (q.natDegree + 1)
  { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
    time := h.time,
    outputsFun := fun a ↦ by
      simpa [Polynomial.eval_eq_sum_range] using h.outputsFun a }

abbrev zqfi : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

def zq5w : Fin 4 → TM2.Stmt zqfi (Fin 4) (Option (Bool ⊕ Unit))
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

def zq4l (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg zqfi (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩

noncomputable def zq9w :
    TM2ComputableInPolyTime (zq6 (id : List Bool → List Bool) zqn) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := zqfi, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := zq5w }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := zq6 (id : List Bool → List Bool) zqn (w, B)
    let instΓ0 : Fintype (zqfi 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
        (zq6 (id : List Bool → List Bool) zqn (w, B)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 0) u a b [])) =
          some (zq4l (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with bit | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine zq8 ?_ (ih (a + 1) b)
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine zq8 ?_ (ih a (b + 1))
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 2) [] 0 b [])) =
          some (zq4l none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [Nat.add_right_comm]
        refine zq8 ?_ ih
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 3) [] a 0 [])) =
          some (zq4l none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [Nat.add_right_comm]
        refine zq8 ?_ ih
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 1) [] a b [])) =
          some (zq4l none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
        refine zq8 ?_ (hclearT b)
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
          have hst : TM2.step zq5w (zq4l (some 1) [] (a + 1) 0 []) =
              some (zq4l (some 3) [] a 0 []) :=
            congrArg some (zqf rfl rfl fun i ↦ by
              fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
          rcases zq8 hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step zq5w (zq4l (some 1) [] (a + 1) (b + 1) []) =
              some (zq4l (some 1) [] a b []) :=
            congrArg some (zqf rfl rfl fun i ↦ by
              fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
          rcases zq8 hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, zqn, List.filter_append, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, zqn, List.filter_append, h1, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 0) L 0 0 [])) =
          some (zq4l none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases zqe hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, zqn]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@zq2c (Fin 4) _ _ 0 3 zqfi instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none zq5w (L : List (zqfi 0))
        ([decide (w.length ≤ B)] : List (zqfi 3))
        (2 * L.length + 3)
        (zq4l (some 0) L 0 0 []) (zq4l none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

end Turing

namespace Computability

open Turing

theorem zq1i.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    zq1i ea ea L L :=
  ⟨id, zq12 ea, fun _ ↦ Iff.rfl⟩

theorem zq1i.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : zq1i ea eb L₁ L₂) (h₂₃ : zq1i eb ec L₂ L₃) :
    zq1i ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hfL⟩; rcases h₂₃ with ⟨g, hg, hgL⟩
  exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩

end Computability

end

end PLM35

section PLM36

section

namespace Computability

def zq2 (n : ℕ) : List Unit := List.replicate n ()

@[simp] lemma zq3u (n : ℕ) : (zq2 n).length = n := by simp [zq2]

@[simp] lemma zqgm : zq2 0 = [] := by rfl

@[simp] lemma zqgl (n : ℕ) : zq2 (n + 1) = () :: zq2 n := by rfl

def zq1j {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), zq1j step init x k)

@[simp] lemma zqiz {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : zq1j step init x 0 = init x := by rfl

@[simp] lemma zq70 {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    zq1j step init x (k + 1) = step ((x, k), zq1j step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

lemma zq5k {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  zq8 h ⟨0, Nat.zero_le _, rfl⟩

lemma zq50 {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  zq8 h ht

abbrev zqbh (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

def zq8k {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

def zq8j (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (zqbh βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (zq8k s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (zq8k s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => zq2s 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

def zq3k (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (zqbh βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def zqb0 (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (zq6 encodeBool (zq6 (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := zqbh βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := zq8j βΓ (zq1d βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := zq1d βΓ; let zqb := zq8j βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : zq6 encodeBool (zq6 id id) (b, (y₁, y₂)) = L := by
      simp [zq1v, encodeBool, L, rest]
    have hstep0 : TM2.step zqb (zq3k βΓ (some 0) false L [] []) =
        some (zq3k βΓ (some 1) b rest [] []) :=
      congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (zq8k b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
        zq8k, Function.comp_def]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step zqb))^[s] (some (zq3k βΓ (some 0) false L [] [])) =
          some (zq3k βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := zq1l x
            rw [show zq1d βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq3k βΓ (some 1) fl u [] [])) =
              some (zq3k βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine zq5k ?_; change some (TM2.stepAux (zqb 1) (fl, none) _) = _
            simp only [zqb, zq8j, hb, TM2.stepAux, zq3k]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [List.length_cons, Nat.add_right_comm]
            refine zq50 (ih false) ?_; change some (TM2.stepAux (zqb 1) (fl, none) _) = _
            simp only [zqb, zq8j, hb, TM2.stepAux, zq3k]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases zq8 hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq3k βΓ (some 1) b u acc [])) =
              some (zq3k βΓ (some 2) false []
                ((u.filterMap (zq8k b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine zq5k ?_; change some (TM2.stepAux (zqb 1) (b, none) _) = _
            simp only [zqb, zq8j, hb, TM2.stepAux, zq3k, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpx : zq8k b x with _ | y
            · simp only [List.filterMap_cons_none hpx]; refine zq50 (ih acc) ?_
              change some (TM2.stepAux (zqb 1) (b, none) _) = _
              dsimp only [zqb, zq8j]; rw [hb]
              dsimp only [TM2.stepAux, zq3k, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
                List.singleton_append]; refine zq50 (ih (y :: acc)) ?_
              change some (TM2.stepAux (zqb 1) (b, none) _) = _
              dsimp only [zqb, zq8j]; rw [hb]
              dsimp only [TM2.stepAux, zq3k, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (zqbh βΓ k) := fun _ ↦ []
        rw [show zq3k βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from zqf rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := zq10 zqb 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt zq1l rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (zqbh βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            zq3k βΓ none false [] [] (if b then y₁ else y₂)
            from zqf rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases zq8 hstep0 (zqe h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact List.length_filterMap_le (zq8k b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (zqbh βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := List.map_id _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@zq2c (Fin 3) _ _ 0 2 (zqbh βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) zqb L (if b then y₁ else y₂)
      (2 * L.length + 3) (zq3k βΓ (some 0) false L [] [])
      (zq3k βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

noncomputable def zqe8 {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (zqb : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step zqb))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := zqb }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C c
  outputsFun L := by
    have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (zq2c false true (fun _ ↦ Bool) Λ main (Option Bool) none zqb L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

def zqcb : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

noncomputable def zqb4 :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  zqe8 false zqcb 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step zqcb))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact zq5k (congrArg some (zqf rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact zq50 ih (congrArg some (zqf rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step zqcb (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (zqf rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases zq8 h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

def zqf0 : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => zq2s false true id id id none () none (some false)

noncomputable def zqaq :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  zqe8 () zqf0 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := zq10 zqf0 false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [List.map_id, List.append_nil] at htr
    rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (Function.update (Function.update e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

def zqau : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => zq2s false true id id id none true none (some false)

noncomputable def zqap :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  zqe8 false zqau 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step zqau ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
      congrArg some (zqf rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := zq10 zqau false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [List.map_id, List.append_nil,
      show (Function.update (Function.update e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases zq8 h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

abbrev zqfu (K : Type) := K ⊕ Fin 8

abbrev zqbr (Λ : Type) := Λ ⊕ Fin 11

abbrev zqbu {K : Type} (Γ : K → Type) (αΓ : Type) : zqfu K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

abbrev zq8v (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

def zq46 {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : zqfu K, List (zqbu Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

def zq13 {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (zqbr Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), zq46 ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

def zq1q {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    zqbr Λ → TM2.Stmt (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀))
  | .inl l => zq3s Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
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

lemma zqgb (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (zqbr Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀)) :=
    zq13 k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (zqf rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ])
  have hbo : ∀ b cs x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (zqf rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact zq5k (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact zq8 (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact zq8 (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact zq8 (hbo b cs xr nr sr) (ih xr nr (b :: sr))

lemma zqe4 (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (zq13 k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact zq5k (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    exact zq50 (ih (inA.symm (.inr b) :: acc)) (congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [zq1q, zq13, zq46, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> rfl))

lemma zqf9 (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (zq13 k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact zq5k (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ]))
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    exact zq50 hrec (congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [zq1q, zq13, zq46, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ]))

lemma zqeo (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (zq13 k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact zq5k (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    exact zq50 (ih (i + 1)) (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ]))

lemma zqgr (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (zq13 k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      exact zq50 (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (zqf rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [zq1q, zq13, zq46, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

lemma zqg2 (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (zq13 k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact zq50 (ih (a :: xr)) (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

lemma zqdu (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine zq5k ?_
    change some (TM2.stepAux (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [zq1q, zq13, zq46, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [zq46, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine zq50 (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [zq1q, zq13, zq46, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [zq46, *]
      | .inr j => by fin_cases j <;> rfl)

lemma zqff (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (zq13 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (zqbr Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀)) :=
    zq13 k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      exact zq50 ih (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [Nat.add_right_comm]
      exact zq50 ih (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, zq1q, zq13, zq46, TM2.stepAux,
            List.replicate_succ]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact zq50 (ih (b :: acc)) (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases zqe (zqe (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

lemma zqe9 (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (zq13 k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (zq13 k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [zq1q, zq13, zq46, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ])
  have hp2 := zqe4 k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := zqf9 k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := zqeo k₀ k₁ main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := zqgr k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := zqg2 k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases zq8 hs1 (zqe (zqe (zqe
    (zqe hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end IterHelpers

noncomputable def zqbi {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (zq6 (zq6 ea Computability.zq2) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (zq1j step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ zq6 (zq6 ea Computability.zq2)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ zq1j step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let zqb := zq1q k₀ k₁ main v₀ pm αΓ inA outA (zq1d αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  refine
    { tm := { K := zqfu Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := zqbu Mstep.tm.Γ αΓ,
              Λ := zqbr Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × zq8v αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := zqb }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := zq6 (zq6 ea Computability.zq2)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.zq3u]; omega
  have hS_mono : ∀ j ≤ B, (zq1j step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.zq6k (by change L.length ≤ W.length; omega))
  have hp0 := zqgb k₀ k₁ main v₀ pm inA outA (zq1d αΓ) W [] 0 [] zq1l
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, zq1v, Computability.zq2, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, zq1v, Computability.zq2, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, zq1v, Computability.zq2, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step zqb))^[s]
          (some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (zq1j step init x k).reverse [])) =
          some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (zq1j step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := zq1j step init x k; let sk1 := zq1j step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (zq6 (zq6 ea Computability.zq2) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := zqe9 k₀ k₁ main v₀ pm inA outA (zq1d αΓ)
      zq1l L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, zq1v, Computability.zq2, List.map_append,
        List.map_map, Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (zqbu Mstep.tm.Γ αΓ k') :=
      fun S ↦ zq46 S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show zq13 k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      zqf rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [zq19, mkStk, initM, initList, zq13, zq46, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (zq6 (zq6 ea Computability.zq2) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step zqb))^[s]
          (some (zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, zq73 Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, zq46]
            · rw [Function.update_of_ne (a := (Sum.inl j' : zqfu Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, zq46, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ zqbu Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        zqb (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        zq13 k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      zqf rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [zq19, mkStk, haltM, haltList, zq13, zq46, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := zqdu k₀ k₁ main v₀ pm inA outA (zq1d αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases zqe (zqe hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (zq6 (zq6 ea Computability.zq2)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.zq6k ?_
      simp only [zq69, Computability.zq3u, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step zqb))^[s]
          (some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (zq1j step init x k).reverse [])) =
          some (zq13 k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (zq1j step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases zqe (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := zqff k₀ k₁ main v₀ pm inA outA (zq1d αΓ)
    L.reverse B (zq1j step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq13 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (zq13 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (zq1j step init x B)) := by
    rcases zqe (zqe hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (zq1j step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  let instΓ0 : Fintype (zqbu Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun (zq1j step init x B) =
      zq1j step init x B := List.map_id _
  dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
  exact @zq2c (zqfu Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (zqbu Mstep.tm.Γ αΓ) instΓ0 (zqbr Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × zq8v αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) zqb
    W (zq1j step init x B) (pTime.eval W.length)
    (zq13 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (zq13 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (zq1j step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

lemma zq3n {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zq3m {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zq7y {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

theorem zq0.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : zq0 ea eb f) (h : ∀ x, f x = g x) :
    zq0 ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

theorem zq0.zq8m {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : zq0 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : zq0 ea eb f := by
  rcases zqt.mp hg with ⟨M⟩
  exact zqt.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

theorem zq7r {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    zq0 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  exact ⟨Turing.zq2i αΓ βΓ p⟩

theorem zq5e {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    zq0 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
  (zq7r (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

theorem zq0.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : zq0 ea encodeBool f) :
    zq0 ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.zqcu⟩

theorem zq0.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : zq0 ea encodeBool f) (hg : zq0 ea encodeBool g) :
    zq0 ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.zqcy⟩

theorem zq0.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : zq0 ea encodeBool f) (hg : zq0 ea encodeBool g) :
    zq0 ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.zqd9⟩

theorem zq0.zqdv {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : zq0 ea encodeBool f) (hg : zq0 ea encodeBool g) :
    zq0 ea encodeBool (fun x ↦ f x == g x) :=
  (hf.prodMk hg).comp ⟨Turing.zq5j (fun a b ↦ a == b)⟩

theorem zq0.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : zq0 ea encodeBool c) (hf : zq0 ea eb f)
    (hg : zq0 ea eb g) :
    zq0 ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  rcases zqt.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.zqb0 βΓ
  let Msel : Turing.TM2ComputableInPolyTime (zq6 encodeBool (zq6 eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact zqt.mpr ⟨Mp.comp Msel⟩

theorem zq1b {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    zq0 ea zq2 (fun x ↦ (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.zq5a ea⟩

theorem zq33 :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 + p.2) :=
  ⟨Turing.zq8d⟩

theorem zq1u :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 * p.2) :=
  ⟨Turing.zq8b⟩

theorem zq5b : zq0 zq2 zq2 Nat.succ :=
  (((zq12 zq2).prodMk (zq7y 1)).comp
    zq33).of_eq fun _ ↦ rfl

theorem zq66 {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (q : Polynomial ℕ) : zq0 ea zq2 (fun x ↦ q.eval (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.zqh4 ea q⟩

lemma zq92 (b : Bool) :
    zq0 zq2 (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
  (zq5e (fun _ : Unit ↦ b)).zq8m fun n ↦ by simp [zq2]

theorem zq21 :
    zq0 (zq6 zq2 zq2) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((zq3n.comp (zq92 true)).prodMk zq3m).comp
    ⟨Turing.zq9w⟩).of_eq fun ⟨_, _⟩ ↦ by simp

theorem zq49 :
    zq0 (zq6 zq2 zq2) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((zq3n.comp zq5b).prodMk zq3m).comp
    zq21).of_eq fun ⟨_, _⟩ ↦ rfl

theorem zq38 :
    zq0 (zq6 zq2 zq2) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (zq21.and
    ((zq3m.prodMk zq3n).comp zq21)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

theorem zq7z :
    zq0 encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (zq12 (id : List Bool → List Bool)).zq8m fun _ ↦ rfl

theorem zq2q :
    zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 ++ p.2) :=
  (zq5e (Sum.elim id id : Bool ⊕ Bool → Bool)).zq8m fun ⟨_, _⟩ ↦ by
    simp [zq1v, Function.comp_def]

theorem zq7p :
    zq0 (zq6 encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (zq5e (Sum.elim id id : Bool ⊕ Bool → Bool)).zq8m fun ⟨_, _⟩ ↦ by
    simp [zq1v, encodeBool, Function.comp_def]

theorem zq59 :
    zq0 (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.zqb4⟩

theorem zq6u :
    zq0 (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.zqaq⟩

theorem zq7q :
    zq0 (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : zq0 (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.zqap⟩
  exact (hrt.comp zq6u).of_eq fun L ↦ by simp

theorem zq6b :
    zq0 (zq6 zq2 encodeBool) (id : List Bool → List Bool)
      (fun p ↦ List.replicate p.1 p.2) :=
  (zq0.ite zq3m (zq3n.comp (zq92 true))
    (zq3n.comp (zq92 false))).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl

theorem zq0.zq7h {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : zq0 ea zq2 bound)
    (hinit : zq0 ea (id : List Bool → List Bool) init)
    (hstep : zq0
      (zq6 (zq6 ea zq2) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (zq1j step init x j).length ≤ S.eval (ea x).length) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq1j step init x (bound x)) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  rcases zqt.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    zq6 (zq6 ea zq2) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : zq0 ea ea' id := by
    rcases zqt.mp
      (((zq12 ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact zqt.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.zqbi bound init Mstep S hS⟩

theorem zq0.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hP : zq0 (zq6 ea zq2) encodeBool P) :
    zq0 ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, zq1j step (fun _ ↦ [false]) x k =
      [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [zq70, ih]; simp [step, List.range_succ]
  have hiter := hbound.zq7h (zq7y [false]) (step := step)
    (((zq3m.comp zq59).or (zq3n.comp hP)).comp
      zq7z)
    (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp zq59).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl

theorem zq0.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hP : zq0 (zq6 ea zq2) encodeBool P) :
    zq0 ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]

theorem zq0.zqcs {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hP : zq0 (zq6 ea zq2) encodeBool P) :
    zq0 ea zq2
      (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (zq1j step (fun _ ↦ []) x k).length =
      ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [zq70]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
  rcases hbound.zq57 with ⟨B, hB⟩
  have hiter := hbound.zq7h (zq7y []) (step := step)
    (zq0.ite (zq3n.comp hP)
      (((zq7y true).prodMk zq3m).comp zq7p) zq3m) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [List.length_range]; exact hj.trans (by simpa [zq3u] using hB x))
  exact (hiter.comp (zq1b (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

theorem zq0.zqcz {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hf : zq0 (zq6 ea zq2) encodeBool f) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).map (fun i ↦ f (x, i))) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ f p.1 :: p.2
  have hinv : ∀ x k, zq1j step (fun _ ↦ []) x k =
      ((List.range k).map (fun i ↦ f (x, i))).reverse := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [zq70, ih]; simp [step, List.range_succ]
  rcases hbound.zq57 with ⟨B, hB⟩
  have hiter := hbound.zq7h (zq7y []) (step := step)
    (((zq3n.comp hf).prodMk zq3m).comp zq7p) B fun x j hj ↦ by
    rw [hinv x j]; simp only [List.length_reverse, List.length_map, List.length_range]
    exact hj.trans (by simpa [zq3u] using hB x)
  exact (hiter.comp zq6u).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x), List.reverse_reverse]

theorem zq0.zq7t {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : zq0 ea zq2 bound)
    (hf : zq0 (zq6 ea zq2) (id : List Bool → List Bool) f) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ f (x, i))) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ f p.1
  have hinv : ∀ x k, zq1j step (fun _ ↦ []) x k =
      (List.range k).flatMap (fun i ↦ f (x, i)) := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [zq70, ih]; simp [step, List.range_succ]
  rcases hbound.zq57 with ⟨Bb, hBb⟩
  rcases hf.zq57 with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x →
      ((List.range j).flatMap (fun i ↦ f (x, i))).length ≤ j * C.eval (ea x).length := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
      have h1 := ih (by omega)
      have hbf := hBf (x, j); simp only [id_eq, zq69, zq3u] at hbf
      have hbi : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [zq3u] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.zq6k (by omega))
      rw [Nat.add_one_mul]; omega
  exact (hbound.zq7h (zq7y []) (step := step)
    ((zq3m.prodMk (zq3n.comp hf)).comp zq2q) (Bb * C) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_mul]
      exact (hlen x j hj).trans (Nat.mul_le_mul_right _
        (hj.trans (by simpa [zq3u] using hBb x)))).of_eq fun x ↦ hinv x (bound x)

theorem zq31 :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 - p.2) := by
  let enc := zq6 zq2 zq2
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, zq1j step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [zq70, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
  have hiter := zq3m.zq7h (ea := enc) (init := init) (step := step)
    (zq3n.comp (zq92 true)) (zq3m.comp zq7q) Polynomial.X
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        zq69, zq3u]; omega
  exact (hiter.comp (zq1b (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp

theorem zq5i :
    zq0 (zq6 (id : List Bool → List Bool) zq2) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := zq6 (id : List Bool → List Bool) zq2
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, zq1j step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [zq70, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := zq3m.zq7h (ea := enc) (step := step) zq3n
    (zq3m.comp zq7q) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        zq69, id_eq, zq3u]; omega
  exact (hiter.comp zq59).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L

lemma zqch (n k : ℕ) (hkn : k ≤ n) :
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

theorem zq45 :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 / p.2) := by
  let enc := zq6 (zq6 zq2 zq2) zq2
  have ha : zq0 enc zq2 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := zq3n.comp zq3n
  have hb : zq0 enc zq2 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := zq3n.comp zq3m
  have hpos : zq0 enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((zq7y 0).prodMk hb).comp zq49
  have hle : zq0 enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((zq3m.comp zq5b).prodMk hb).comp
      zq1u).prodMk ha).comp zq21
  refine (zq3n.zqcs (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
        fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
    rw [hpred]; exact zqch a (a / b) (Nat.div_le_self a b)

theorem zq7k :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 % p.2) :=
  ((zq3n.prodMk ((zq3m.prodMk zq45).comp
    zq1u)).comp zq31).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega

theorem zq76 : zq0 zq2 zq2 Nat.sqrt := by
  let enc := zq6 zq2 zq2
  have hi1 : zq0 enc zq2 (fun q : ℕ × ℕ ↦ q.2 + 1) :=
    zq3m.comp zq5b
  have hle : zq0 enc encodeBool
      (fun q : ℕ × ℕ ↦ decide ((q.2 + 1) * (q.2 + 1) ≤ q.1)) :=
    (((hi1.prodMk hi1).comp zq1u).prodMk zq3n).comp
      zq21
  refine ((zq12 zq2).zqcs hle).of_eq fun n ↦ ?_
  have hpred : (fun i ↦ decide ((i + 1) * (i + 1) ≤ n)) = (fun i ↦ decide (i < Nat.sqrt n)) :=
    funext fun i ↦ by
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ by have := Nat.le_sqrt.mpr h; omega, fun h ↦ Nat.le_sqrt.mp (by omega)⟩
  dsimp only [id_eq]; rw [hpred]; exact zqch n (Nat.sqrt n) (Nat.sqrt_le_self n)

end Computability

end

end PLM36

section PLM56

section

open Computability

namespace zqcr.Computability

theorem zq8n {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : zq0 ea (id : List Bool → List Bool) f)
    (hg : zq0 ea (id : List Bool → List Bool) g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

theorem zqcw {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : zq0 ea zq2 fn)
    (hfb : zq0 ea encodeBool fb) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hfn.prodMk hfb).comp zq6b

end zqcr.Computability

end

end PLM56

section PLM44

section

namespace Computability

def zqa (k : ℕ) : List Bool := List.replicate k true ++ [false]

lemma zq94 (k : ℕ) : zqa k = List.replicate k true ++ [false] := rfl

@[simp] lemma zqdd (k : ℕ) : (zqa k).length = k + 1 := by
  simp [zqa]

end Computability

end

end PLM44

section PLM45

section

namespace Computability

theorem zq0.zqcl {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : zq0 ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : zq0 ea eb f := by
  rcases zqt.mp hg with ⟨M⟩
  exact zqt.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma zqan [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zqc6 [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zqf1 [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

lemma zqik {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

lemma zqi3 {f g : α → List Bool} (hf : zq0 ea id f)
    (hg : zq0 ea id g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

lemma zqg9 {f : α → List Bool} {g : α → ℕ} (hf : zq0 ea id f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp zq5i

end LocalCombinators

def zq3g (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD q false))).length

lemma zqav (L : List Bool) (p : ℕ) :
    zq3g L p = ((List.range p).filter (fun q ↦ !(L.getD q false))).length := rfl

def zq4f (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter (fun p ↦ L.getD p false && decide (zq3g L p = r))).length

lemma zqce (L : List Bool) (r : ℕ) :
    zq4f L r =
      ((List.range L.length).filter
        (fun p ↦ L.getD p false && decide (zq3g L p = r))).length := rfl

lemma zqb6 (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

lemma zq80 (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (zqa k ++ rest).getD q false = true := by
  rw [zq94, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

lemma zq81 (k : ℕ) (rest : List Bool) :
    (zqa k ++ rest).getD k false = false := by
  rw [zq94, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

lemma zq7m (k : ℕ) (rest : List Bool) (q : ℕ) :
    (zqa k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

lemma zq4a (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : zq3g (zqa k ++ rest) p = 0 := by
  rw [zqav, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqk : q < k := (List.mem_range.mp hq).trans_le hp
  rw [zq80 k rest hqk]
  simp

lemma zq5z (k : ℕ) (rest : List Bool) (q : ℕ) :
    zq3g (zqa k ++ rest) (k + 1 + q) = zq3g rest q + 1 := by
  rw [zqav, zqb6 (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i ↦ !((zqa k ++ rest).getD i false)).length =
      0 := zq4a k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((zqa k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, zq81]
    simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i ↦ !((zqa k ++ rest).getD i false)).length = zq3g rest q := by
    rw [List.filter_map, List.length_map, zqav]
    congr 1; refine List.filter_congr fun i _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [zq7m]
  omega

theorem zq9e (k : ℕ) (rest : List Bool) (r : ℕ) :
    zq4f (zqa k ++ rest) r =
      match r with | 0 => k | r' + 1 => zq4f rest r' := by
  rw [zqce, List.length_append, zqdd, zqb6 (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p ↦ (zqa k ++ rest).getD p false &&
      decide (zq3g (zqa k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, zq81]
    simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p ↦ (zqa k ++ rest).getD p false &&
        decide (zq3g (zqa k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [zq80 k rest hpk,
        zq4a k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (zqa k ++ rest).getD p false &&
          decide (zq3g (zqa k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [zq5z]
    dsimp only; omega
  | succ r' =>
    have hpre : ((List.range k).filter fun p ↦ (zqa k ++ rest).getD p false &&
        decide (zq3g (zqa k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      have hpk : p < k := List.mem_range.mp hp
      simp [zq4a k rest hpk.le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (zqa k ++ rest).getD p false &&
          decide (zq3g (zqa k ++ rest) p = r' + 1)).length =
        zq4f rest r' := by
      rw [List.filter_map, List.length_map, zqce]
      congr 1; refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [zq7m, zq5z]
      simp
    dsimp only; omega

@[simp] theorem zq9a (ts : List ℕ) (r : ℕ) :
    zq4f (ts.flatMap zqa) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [zq4f]
  | cons k ts ih =>
    rw [List.flatMap_cons, zq9e]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

theorem zqab :
    zq0 (zq6 (id : List Bool → List Bool) zq2) zq2
      (fun p ↦ zq3g p.1 p.2) :=
  zqc6.zqcs (zqg9 (zqan.comp zqan) zqc6).not

theorem zq6l :
    zq0 (zq6 (id : List Bool → List Bool) zq2) zq2
      (fun p ↦ zq4f p.1 p.2) := by
  let enc := zq6 (id : List Bool → List Bool) zq2
  have hbound : zq0 enc zq2 (fun p : List Bool × ℕ ↦ p.1.length) :=
    zqan.comp (zq1b (id : List Bool → List Bool))
  have hL : zq0 (zq6 enc zq2) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := zqan.comp zqan
  have hr : zq0 (zq6 enc zq2) zq2
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := zqan.comp zqc6
  have hfb : zq0 (zq6 enc zq2) zq2
      (fun q : (List Bool × ℕ) × ℕ ↦ zq3g q.1.1 q.2) :=
    (hL.prodMk zqc6).comp zqab
  exact hbound.zqcs ((zqg9 hL zqc6).and (zqik hfb hr))

theorem zq68 :
    zq0 zq2 (id : List Bool → List Bool) zqa :=
  zqi3 (((zq12 zq2).prodMk (zqf1 true)).comp
    zq6b) (zqf1 [false])

end Computability

end

end PLM45

section PLM46

section

namespace Computability

abbrev zq8z (n : ℕ) : Type := Fin n × Bool

abbrev zq2l (n : ℕ) : Type := zq8z n × zq8z n × zq8z n

namespace zq2l

def zq5o {n : ℕ} (c : zq2l n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

@[simp] lemma zqa6 {n : ℕ} {c : zq2l n} {τ : Fin n → Bool} :
    c.zq5o τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl

instance zqhp {n : ℕ} (c : zq2l n) (τ : Fin n → Bool) :
    Decidable (c.zq5o τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))

end zq2l

structure zq5 where
  
  numVars : ℕ
  
  clauses : List (zq2l numVars)
  deriving DecidableEq

theorem zq5.ext {Φ₁ Φ₂ : zq5}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace zq5

def IsSatisfiable (Φ : zq5) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.zq5o τ

@[simp] lemma zq9y {Φ : zq5} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.zq5o τ := Iff.rfl

instance zqgx (Φ : zq5) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.zq5o τ))

end zq5

def zq4y : Set zq5 := {Φ | Φ.IsSatisfiable}

@[simp] lemma zq77 {Φ : zq5} :
    Φ ∈ zq4y ↔ Φ.IsSatisfiable := Iff.rfl

def zqi (Φ : zq5) : List Bool :=
  zqa Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
    zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
    zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0)

lemma zqbx (Φ : zq5) :
    zqi Φ = zqa Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
      zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
      zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0) := rfl

def zqak {n : ℕ} (c : zq2l n) : List ℕ :=
  [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]

def zq88 (Φ : zq5) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap zqak

lemma zq79 (Φ : zq5) :
    zqi Φ = (zq88 Φ).flatMap zqa := by
  rw [zqbx, zq88, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [zqak, List.append_assoc]

lemma zq82 (ts : List ℕ) :
    (ts.flatMap zqa).filterMap (fun b ↦ if b then none else some ()) =
      zq2 ts.length := by
  induction ts with
  | nil => simp [zqgm]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, zq94, List.filterMap_append, hrep,
      ih, List.length_cons, zqgl]; rfl

lemma zqb1 (Φ : zq5) :
    (zqi Φ).filterMap (fun b ↦ if b then none else some ()) =
      zq2 (1 + 6 * Φ.clauses.length) := by
  rw [zq79, zq82]
  congr 1; simp [zq88, zqak, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_comm, Nat.mul_comm]

lemma zqf6 {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
    (L : List α) (j r : ℕ) (hr : r < 6) :
    (L.flatMap f).getD (6 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 6 * (j' + 1) + r - (f a).length = 6 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']; rfl

lemma zq89 (Φ : zq5) (r : ℕ) :
    zq4f (zqi Φ) r = (zq88 Φ).getD r 0 := by
  rw [zq79, zq9a]

lemma zq8l (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

lemma zq9k (Φ : zq5) (j r : ℕ) (hr : r < 6) :
    zq4f (zqi Φ) (6 * j + (r + 1)) =
      (Φ.clauses[j]?.map fun c ↦ (zqak c).getD r 0).getD 0 := by
  rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, zq89,
    zq88, List.getD_cons_succ, zqf6 _ (fun _ ↦ rfl) Φ.clauses j r hr]

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma zqic [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zqi7 [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zq61 [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

lemma zqgt {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp zq33

lemma zqi8 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp zq1u

lemma zqi9 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp zq31

lemma zqi2 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp zq45

lemma zqir {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

lemma zqd1 {f g : α → List Bool} (hf : zq0 ea id f)
    (hg : zq0 ea id g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

end LocalCombinators

theorem zqbw :
    zq0 zqi (id : List Bool → List Bool) zqi :=
  (zq12 (id : List Bool → List Bool)).zq8m fun _ ↦ rfl

theorem zq2u :
    zq0 zqi zq2 (fun Φ ↦ Φ.numVars) :=
  ((zqbw.prodMk (zq61 0)).comp zq6l).of_eq
    fun Φ ↦ zq89 Φ 0

theorem zq2g :
    zq0 zqi zq2 (fun Φ ↦ Φ.clauses.length) := by
  have htok : zq0 zqi zq2 (fun Φ ↦ 1 + 6 * Φ.clauses.length) :=
    (zq7r (fun b : Bool ↦ if b then none else some ())).zq8m
      fun Φ ↦ (zqb1 Φ).symm
  exact (zqi2 (zqi9 htok (zq61 1)) (zq61 6)).of_eq fun _ ↦ by omega

lemma zq5c (off : ℕ) :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq4f (zqi p.1) (6 * p.2 + off)) :=
  ((zqic.comp zqbw).prodMk
    (zqgt (zqi8 (zq61 6) zqi7) (zq61 off))).comp zq6l

def zq5r (Φ : zq5) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.1).getD 0

def zq4x (Φ : zq5) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false

def zq5m (Φ : zq5) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.1.1.1).getD 0

def zq4v (Φ : zq5) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false

def zq5q (Φ : zq5) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.2.1.1).getD 0

def zq4w (Φ : zq5) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false

lemma zqew (Φ : zq5) (j : ℕ) :
    zq4x Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma zqen (Φ : zq5) (j : ℕ) :
    zq4v Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl

lemma zqep (Φ : zq5) (j : ℕ) :
    zq4w Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl

@[simp] lemma zqbb {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq5r Φ j = (Φ.clauses[j]'hj).1.1.val := by
  simp [zq5r, List.getElem?_eq_getElem hj]

@[simp] lemma zqbe {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq4x Φ j = (Φ.clauses[j]'hj).1.2 := by
  simp [zq4x, List.getElem?_eq_getElem hj]

@[simp] lemma zqb7 {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq5m Φ j = (Φ.clauses[j]'hj).2.1.1.val := by
  simp [zq5m, List.getElem?_eq_getElem hj]

@[simp] lemma zqba {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq4v Φ j = (Φ.clauses[j]'hj).2.1.2 := by
  simp [zq4v, List.getElem?_eq_getElem hj]

@[simp] lemma zqb5 {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq5q Φ j = (Φ.clauses[j]'hj).2.2.1.val := by
  simp [zq5q, List.getElem?_eq_getElem hj]

@[simp] lemma zqbc {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq4w Φ j = (Φ.clauses[j]'hj).2.2.2 := by
  simp [zq4w, List.getElem?_eq_getElem hj]

lemma zqbk (r : ℕ) (hr : r < 6) (f : zq5 → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (zqak c).getD r 0).getD 0) :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ f p.1 p.2) :=
  (zq5c (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, zq9k Φ j r hr]

lemma zqbn (r : ℕ) (hr : r < 6) (f : zq5 → ℕ → Bool)
    (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (zqak c).getD r 0).getD 0 = 1)) :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (zqir (zq5c (r + 1)) (zq61 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, zq9k Φ j r hr]

theorem zq9s :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq5r p.1 p.2) := zqbk 0 (by omega) zq5r fun _ _ ↦ rfl

theorem zq9t :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ zq4x p.1 p.2) := zqbn 1 (by omega) zq4x fun Φ j ↦ by
  rw [zqew]; cases Φ.clauses[j]? <;> [rfl; exact (zq8l _).symm]

theorem zq9v :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq5m p.1 p.2) := zqbk 2 (by omega) zq5m fun _ _ ↦ rfl

theorem zq9p :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ zq4v p.1 p.2) := zqbn 3 (by omega) zq4v fun Φ j ↦ by
  rw [zqen]; cases Φ.clauses[j]? <;> [rfl; exact (zq8l _).symm]

theorem zq9q :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq5q p.1 p.2) := zqbk 4 (by omega) zq5q fun _ _ ↦ rfl

theorem zq9u :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ zq4w p.1 p.2) := zqbn 5 (by omega) zq4w fun Φ j ↦ by
  rw [zqep]; cases Φ.clauses[j]? <;> [rfl; exact (zq8l _).symm]

abbrev zq2j (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool

abbrev zq34 (M : ℕ) : Type := zq2j M × zq2j M × zq2j M

def zqx {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : zq2j M) : Bool :=
  (match l.1 with | .inl i => w i | .inr a => aux a) == l.2

@[simp] lemma zqih {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (i : Fin M) (p : Bool) : zqx w aux (.inl i, p) = (w i == p) := rfl

@[simp] lemma zqii {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (a : ℕ) (p : Bool) : zqx w aux (.inr a, p) = (aux a == p) := rfl

def zq18 {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (zq2j M)) : Bool := ls.any (zqx w aux)

def zq1e {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : zq34 M) : Bool :=
  zqx w aux c.1 || zqx w aux c.2.1 || zqx w aux c.2.2

def zq36 {M : ℕ} (k : ℕ) (l : zq2j M) : Prop :=
  match l.1 with | .inl _ => True | .inr a => a < k

@[simp] lemma zqj4 {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
    zq36 (M := M) k (.inl i, p) ↔ True := Iff.rfl

@[simp] lemma zqj5 {M : ℕ} (k a : ℕ) (p : Bool) :
    zq36 (M := M) k (.inr a, p) ↔ a < k := Iff.rfl

def zq3x {M : ℕ} (k : ℕ) (c : zq34 M) : Prop :=
  zq36 k c.1 ∧ zq36 k c.2.1 ∧ zq36 k c.2.2

@[simp] lemma zqiv {M : ℕ} {k : ℕ} {c : zq34 M} :
    zq3x k c ↔ zq36 k c.1 ∧ zq36 k c.2.1 ∧ zq36 k c.2.2 := Iff.rfl

lemma zq6h {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : zq2j M}
    (hl : zq36 k₁ l) : zq36 k₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]

lemma zqcm {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : zq34 M}
    (hc : zq3x k₁ c) : zq3x k₂ c :=
  ⟨zq6h h hc.1, zq6h h hc.2.1, zq6h h hc.2.2⟩

lemma zq3a {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : zq2j M} (hl : zq36 k l) :
    zqx w a₁ l = zqx w a₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [rfl; simp [zqx, h a hl]]

lemma zq7v {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : zq34 M} (hc : zq3x k c) :
    zq1e w a₁ c = zq1e w a₂ c := by
  simp only [zq1e, zq3a h hc.1, zq3a h hc.2.1,
    zq3a h hc.2.2]

lemma zq7a {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (zq2j M)} (hls : ∀ l ∈ ls, zq36 k l) :
    zq18 w a₁ ls = zq18 w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [zq18, List.any_cons, zq3a h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

def zq2y {M : ℕ} (ls : List (zq2j M)) (nxt : ℕ) : List (zq34 M) × ℕ :=
  match ls with
  | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
            ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := zq2y ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length

lemma zqae {M : ℕ} {ls : List (zq2j M)} {c₀ : zq34 M} {nxt : ℕ}
    (hc₀ : zq3x nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      zq1e w aux c₀ = zq18 w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], zq3x nxt c) ∧
    ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], zq1e w aux' c = true) ↔
        zq18 w aux ls = true :=
  ⟨le_rfl, fun _ hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact hc₀,
    fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
        have h := hall c₀ (List.mem_cons_self ..); rwa [zq7v hpre hc₀, hev] at h,
      fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
        rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩⟩⟩

lemma zqb9 {M : ℕ} :
    ∀ (ls : List (zq2j M)) (nxt : ℕ), (∀ l ∈ ls, zq36 nxt l) →
      nxt ≤ (zq2y ls nxt).2 ∧
      (∀ c ∈ (zq2y ls nxt).1, zq3x (zq2y ls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (zq2y ls nxt).1, zq1e w aux' c = true) ↔
        zq18 w aux ls = true
  | [], nxt, _ => by
    rw [zq2y]; dsimp only; have hs := Nat.lt_succ_self nxt
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [zq18] at h⟩⟩
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [zq1e, zqx, Bool.or_self, beq_iff_eq] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | [l], nxt, hl => by
    rw [zq2y]; have h := hl l (by simp)
    exact zqae ⟨h, h, h⟩ fun _ _ ↦ by simp [zq1e, zq18]
  | [l₁, l₂], nxt, hl => by
    rw [zq2y]
    exact zqae ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
      simp [zq1e, zq18]
  | [l₁, l₂, l₃], nxt, hl => by
    rw [zq2y]
    exact zqae ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
      simp [zq1e, zq18, Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, zq36 (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        zq6h (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hiff⟩ :=
      zqb9 ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
    have hfirst : zq3x (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨zq6h (Nat.le_succ nxt) h1, zq6h (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, zq36 nxt l := fun l hm ↦ hl l (by simp [hm])
    rw [zq2y]; dsimp only
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ zqcm hle hfirst)
      (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
    · have hhd := hall _ (List.mem_cons_self ..)
      have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
        fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩
      rw [zq18, List.any_cons] at htl
      rw [zq18, List.any_cons, List.any_cons,
        zq3a (fun j hj ↦ (hpre j hj).symm) h1,
        zq3a (fun j hj ↦ (hpre j hj).symm) h2, ← zq18,
        ← zq7a (w := w) hpre htl_lt]
      change (zqx w aux' l₁ || zqx w aux' l₂ || (aux' nxt == true)) = true
        at hhd
      change ((aux' nxt == false) || zq18 w aux' (l₃ :: l₄ :: rest)) = true at htl
      cases hax : aux' nxt
      · rw [hax] at hhd
        cases h1' : zqx w aux' l₁
        · cases h2' : zqx w aux' l₂
          · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
          · simp
        · simp
      · rw [hax] at htl
        have htl' : zq18 w aux' (l₃ :: l₄ :: rest) = true := htl
        rw [htl', Bool.or_true, Bool.or_true]
    · let y : Bool := !(zqx w aux l₁ || zqx w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : zq18 w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [zq18, List.any_cons, ← zq18,
          zq7a (w := w) h1pre htl_lt]
        change ((aux1 nxt == false) || zq18 w aux (l₃ :: l₄ :: rest)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]
        rw [zq18, List.any_cons, List.any_cons, ← zq18] at hev; dsimp only [y]
        cases h1v : zqx w aux l₁
        · cases h2v : zqx w aux l₂
          · rw [h1v, h2v] at hev; exact hev
          · rfl
        · cases zqx w aux l₂ <;> rfl
      obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [zq7v hpre' hfirst, zq1e,
          zq3a h1pre h1, zq3a h1pre h2]
        change (_ || _ || (aux1 nxt == true)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]; dsimp only [y]
        cases zqx w aux l₁ <;> cases zqx w aux l₂ <;> rfl
      · exact hall' c hc
termination_by ls => ls.length

def zq6t {M : ℕ} : List (List (zq2j M)) → ℕ → List (zq34 M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := zq2y cl nxt; let r2 := zq6t cls r1.2; (r1.1 ++ r2.1, r2.2)

lemma zqf7 {M : ℕ} (cls : List (List (zq2j M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, zq36 nxt l) →
      nxt ≤ (zq6t cls nxt).2 ∧
      (∀ c ∈ (zq6t cls nxt).1, zq3x (zq6t cls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (zq6t cls nxt).1, zq1e w aux' c = true) ↔
        ∀ cl ∈ cls, zq18 w aux cl = true := by
  induction cls with
  | nil =>
    exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ aux ↦
      ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,
       fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hiff1⟩ := zqb9 cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hiff2⟩ := ih (zq2y cl nxt).2 fun c hc l hl ↦
      zq6h hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    refine ⟨le_trans hle1 hle2, fun c hc ↦ (List.mem_append.mp hc).elim
      (fun h ↦ zqcm hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨aux', hpre, hall⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (List.mem_append_left _ hg)⟩
      · have hsub := (hiff2 w aux').mp
          ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (List.mem_append_right _ hg)⟩ c hc
        rwa [zq7a hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · intro hall
      obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
        rw [zq7a hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [zq7v hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc

def zq6y : (M : ℕ) → List (Fin M → Bool)
  | 0 => [Fin.elim0]
  | M + 1 => (zq6y M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

lemma zqbv : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ zq6y M
  | 0, w => by simp [zq6y, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | M + 1, w => by
    rw [zq6y, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, zqbv (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

def zqd {M : ℕ} (R : (Fin M → Bool) → Bool) : List (zq34 M) × ℕ :=
  zq6t ((zq6y M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

theorem zq5v {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (zqd R).1, zq3x (zqd R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃ aux : ℕ → Bool, ∀ c ∈ (zqd R).1, zq1e w aux c = true := by
  let raw : List (List (zq2j M)) := (zq6y M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hdef : zqd R = zq6t raw 0 := rfl
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, zq36 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
    have hcl' := Option.some.inj ha; subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; trivial
  have ⟨_, hb, hiff⟩ := zqf7 raw 0 hlt
  rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
  have h0 := hiff w (fun _ ↦ false)
  rw [show (∃ aux, ∀ c ∈ (zq6t raw 0).1, zq1e w aux c = true) ↔
      ∀ cl ∈ raw, zq18 w (fun _ ↦ false) cl = true from
    ⟨fun ⟨aux, h⟩ ↦ h0.mp ⟨aux, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h⟩,
      fun h ↦ let ⟨aux, _, hc⟩ := h0.mpr h; ⟨aux, hc⟩⟩]
  constructor
  · intro hRw cl hcl
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha with hRa
    have hcl' := Option.some.inj ha; subst hcl'
    have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
      by_contra hall; exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
    refine List.any_eq_true.mpr
      ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    change (w i == !(a i)) = true
    cases hwi : w i <;> cases hai : a i <;>
      (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
  · intro hall; by_contra hRw
    have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
      List.mem_filterMap.mpr ⟨w, zqbv w, by simp [Bool.eq_false_iff.mpr hRw]⟩
    rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'

def zq1k {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : zq2j M) (hl : zq36 k l) :
    zq8z N :=
  match l with
  | (.inl i, p) => (⟨wires i, hw i⟩, p)
  | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)

def zq83 {M N : ℕ} (cs : List (zq34 M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, zq3x k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (zq2l N) :=
  cs.pmap (fun c hc ↦ (zq1k wires hw auxBase k hk c.1 hc.1,
    zq1k wires hw auxBase k hk c.2.1 hc.2.1,
    zq1k wires hw auxBase k hk c.2.2 hc.2.2)) hcs

def zq4q {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : zq2j M) : List Bool :=
  zqa (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
    zqa (cond l.2 1 0)

def zq14 {M : ℕ} (cs : List (zq34 M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
    List Bool :=
  cs.flatMap fun c ↦ zq4q wires auxBase c.1 ++
    zq4q wires auxBase c.2.1 ++ zq4q wires auxBase c.2.2

lemma zqcn {M N : ℕ} (cs : List (zq34 M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, zq3x k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((zq83 cs k hcs wires hw auxBase hk).flatMap fun c ↦
      zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
      zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
      zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0)) =
      zq14 cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, zq3x k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : zq2j M) (hl : zq36 k l),
        zqa (zq1k wires hw auxBase k hk l hl).1.1 ++
          zqa (cond (zq1k wires hw auxBase k hk l hl).2 1 0) =
          zq4q wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((zq83 cs k hcs' wires hw auxBase hk).flatMap _) =
      (zq4q wires auxBase c.1 ++ zq4q wires auxBase c.2.1 ++
        zq4q wires auxBase c.2.2) ++ zq14 cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

lemma zqao {M N : ℕ} (R : (Fin M → Bool) → Bool)
    (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
    (hk : auxBase + (zqd R).2 ≤ N) (τ : Fin N → Bool) :
    (∀ c ∈ zq83 (zqd R).1 (zqd R).2
        (zq5v R).1 wires hw auxBase hk, c.zq5o τ) →
      R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
  refine ((zq5v R).2 _).mpr ⟨fun a ↦
    if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
  have hlit : ∀ (l : zq2j M) (hl : zq36 (zqd R).2 l),
      τ (zq1k wires hw auxBase (zqd R).2 hk l hl).1 =
        (zq1k wires hw auxBase (zqd R).2 hk l hl).2 →
      zqx (fun i ↦ τ ⟨wires i, hw i⟩)
        (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
    rintro ⟨i | a, p⟩ hl heq
    · simpa [zq1k, zqx] using heq
    · have haN : auxBase + a < N := by have : a < (zqd R).2 := hl; omega
      simpa [zq1k, zqx, haN] using heq
  dsimp only [zq1e]
  rcases zq2l.zqa6.mp (hsat _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)) with
    h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]

abbrev zq56 (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)

lemma zqbm {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
    N₀ + s * B + k ≤ N₀ + len * B := by
  have := le_trans (Nat.add_le_add_left hk (s * B))
    ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
  omega

lemma zq75 {α : Type*} {gs : List α} {p : α × ℕ}
    (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
  have hget : gs[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hm
  have hlt : p.2 < gs.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  exact ⟨List.mem_of_getElem? hget, hlt⟩

def zqfj {N₀ : ℕ} (B len : ℕ) (g : zq56 N₀) (s : ℕ)
    (hb : (zqd g.2.1).2 ≤ B) (hs : s < len) : List (zq2l (N₀ + len * B)) :=
  zq83 (zqd g.2.1).1 (zqd g.2.1).2
    (zq5v g.2.1).1 (fun i ↦ (g.2.2 i).1)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B) (zqbm hb hs)

def zq6z {N₀ : ℕ} (B : ℕ) (gs : List (zq56 N₀))
    (hB : ∀ g ∈ gs, (zqd g.2.1).2 ≤ B) : zq5 :=
  ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      zqfj B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ zq75 hm)).flatten⟩

theorem zqdf {N₀ : ℕ} (B : ℕ) (gs : List (zq56 N₀))
    (hB : ∀ g ∈ gs, (zqd g.2.1).2 ≤ B) :
    zqi (zq6z B gs hB) = zqa (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        zq14 (zqd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)) := by
  rw [zqbx]; dsimp only [zq6z]; congr 1
  have haux : ∀ (L : List (zq56 N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        zqfj B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
        zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
        zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        zq14 (zqd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL; simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [zqfj, zqcn, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ zq75 hm)

theorem zqaa {N₀ : ℕ} (B : ℕ)
    (gs : List (zq56 N₀)) (hB : ∀ g ∈ gs, (zqd g.2.1).2 ≤ B) :
    (zq6z B gs hB).IsSatisfiable ↔
      ∃ base : Fin N₀ → Bool, ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
  rw [zq5.zq9y]; dsimp only [zq6z]; constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ τ ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_add_right _ _)⟩, fun g hg ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    have hzip : (gs[s], s) ∈ gs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
    exact zqao (gs[s]).2.1 (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B)
      (zqbm (hB gs[s] (List.getElem_mem hs)) hs) τ
      fun c hc ↦ hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
  · rintro ⟨base, hbase⟩; classical
    let chs (s : ℕ) (hs : s < gs.length) :=
      ((zq5v (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
        (hbase gs[s] (List.getElem_mem hs))
    let slotAux (s : ℕ) : ℕ → Bool := if hs : s < gs.length then Classical.choose (chs s hs)
      else fun _ ↦ false
    let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
      if hv : v.1 < N₀ then base ⟨v.1, hv⟩ else slotAux ((v.1 - N₀) / B) ((v.1 - N₀) % B)
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc⟩
    rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
    have hs : s < gs.length := (zq75 hzip).2
    have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
    have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget); subst hgs
    rcases List.mem_pmap.mp hc with ⟨gc, hgc, rfl⟩
    have hspec := Classical.choose_spec (chs s hs) gc hgc
    have hbnd := (zq5v (gs[s]).2.1).1 gc hgc
    have hB_s := hB gs[s] (List.getElem_mem hs)
    rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
    let litInst := zq1k (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _))
      (N₀ + s * B) (zqd (gs[s]).2.1).2 (zqbm hB_s hs)
    have hlit : ∀ (l : zq2j (gs[s]).1) (hl : zq36 (zqd (gs[s]).2.1).2 l),
        zqx (base ∘ (gs[s]).2.2) (slotAux s) l = true →
        τ (litInst l hl).1 = (litInst l hl).2 := by
      rintro ⟨i | a, p⟩ hl hev
      · dsimp only [litInst, zq1k, τ]
        simp only [((gs[s]).2.2 i).2, ↓reduceDIte, Fin.eta]; simpa [zqx] using hev
      · have haB : a < B := lt_of_lt_of_le hl hB_s
        have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le a) haB
        dsimp only [litInst, zq1k, τ]
        simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
          show N₀ + s * B + a - N₀ = s * B + a by omega,
          show (s * B + a) / B = s by
            rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt haB, Nat.add_zero],
          show (s * B + a) % B = a by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]]
        simpa [zqx] using hev
    rw [zq2l.zqa6]
    dsimp only [zq1e] at hspec; simp only [Bool.or_eq_true] at hspec
    exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
      (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)

lemma zq95 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, zq0 ea zq2 (wires i))
    (ha : zq0 ea zq2 auxBase) (l : zq2j M) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq4q (fun i ↦ wires i x) (auxBase x) l) := by
  have hv : zq0 ea zq2
      (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
    rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact zqgt ha (zq61 a)]
  exact zqd1 (hv.comp zq68)
    (zq61 (zqa (cond l.2 1 0)))

theorem zqa3 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (cs : List (zq34 M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, zq0 ea zq2 (wires i))
    (ha : zq0 ea zq2 auxBase) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 cs (fun i ↦ wires i x) (auxBase x)) := by
  let pl := zq95 wires auxBase hw ha
  induction cs with
  | nil => exact zq61 []
  | cons c cs ih =>
    exact (zqd1 (zqd1 (zqd1 (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
      simp [zq14, List.append_assoc]

end Computability

end

end PLM46

section PLM48

section

namespace Computability

open Turing StateTransition

inductive zq4i (K PC σ Sym : Type) where
  
  | push (k : K) (f : σ → Sym) (next : PC)
  
  | peek (k : K) (f : σ → Option Sym → σ) (next : PC)
  
  | pop (k : K) (f : σ → Option Sym → σ) (next : PC)
  
  | load (a : σ → σ) (next : PC)
  
  | branch (c : σ → Bool) (nextT nextF : PC)
  
  | goto (l : σ → PC)
  
  | halt

abbrev zq3p (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)

def zq25 {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym) :
    Option PC → σ → Option Sym → Option PC × σ
  | none, v, _ => (none, v)
  | some pc, v, hSym =>
    match zqb pc with
    | .push _ _ next => (some next, v)
    | .peek _ f next => (some next, f v hSym)
    | .pop _ f next => (some next, f v hSym)
    | .load a next => (some next, a v)
    | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
    | .goto l => (some (l v), v)
    | .halt => (none, v)

lemma zqcd {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym)
    (opc : Option PC) (v : σ) (hSym : Option Sym) :
    zq25 zqb opc v hSym =
      match opc with
      | none => (none, v)
      | some pc =>
        match zqb pc with
        | .push _ _ next => (some next, v)
        | .peek _ f next => (some next, f v hSym)
        | .pop _ f next => (some next, f v hSym)
        | .load a next => (some next, a v)
        | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
        | .goto l => (some (l v), v)
        | .halt => (none, v) := by cases opc <;> rfl

def zq2e {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (k : K) : Option PC → σ → List Sym → List Sym
  | none, _, L => L
  | some pc, v, L =>
    match zqb pc with
    | .push k' f _ => if k' = k then f v :: L else L
    | .pop k' _ _ => if k' = k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L

lemma zqfb {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    zq2e zqb k opc v L =
      match opc with
      | none => L
      | some pc =>
        match zqb pc with
        | .push k' f _ => if k' = k then f v :: L else L
        | .pop k' _ _ => if k' = k then L.tail else L
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl

def zq5l {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) : Option Sym :=
  match opc with
  | none => none
  | some pc =>
    match zqb pc with
    | .peek k _ _ | .pop k _ _ => (S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none

lemma zqcf {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) :
    zq5l zqb opc S =
      match opc with
      | none => none
      | some pc =>
        match zqb pc with
        | .peek k _ _ | .pop k _ _ => (S k).head?
        | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl

def zqr {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (cfg : zq3p K PC σ Sym) : zq3p K PC σ Sym :=
  let ctrl := zq25 zqb cfg.1 cfg.2.1 (zq5l zqb cfg.1 cfg.2.2)
  (ctrl.1, ctrl.2, fun k ↦ zq2e zqb k cfg.1 cfg.2.1 (cfg.2.2 k))

lemma zqa7 {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (cfg : zq3p K PC σ Sym) :
    zqr zqb cfg =
      let ctrl := zq25 zqb cfg.1 cfg.2.1 (zq5l zqb cfg.1 cfg.2.2)
      (ctrl.1, ctrl.2, fun k ↦ zq2e zqb k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl

@[simp] theorem zqgk {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (v : σ) (S : K → List Sym) :
    zqr zqb (none, v, S) = (none, v, S) := rfl

@[simp] theorem zqda {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
    (zqr zqb)^[t] (none, v, S) = (none, v, S) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, zqgk, ih]

theorem zqdb {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    (zq2e zqb k opc v L).length ≤ L.length + 1 := by
  cases opc with
  | none => simp [zq2e]
  | some pc =>
    dsimp only [zq2e]
    cases hpc : zqb pc with
    | push k' f _ => by_cases h : k' = k <;> simp [h]
    | pop k' _ _ =>
      by_cases h : k' = k
      · simp [h]; have := List.length_tail (l := L); omega
      · simp [h]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

theorem zq8g {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (cfg : zq3p K PC σ Sym) (t : ℕ) (k : K) :
    (((zqr zqb)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (zqdb zqb k _ _ _).trans (by omega)

inductive zq1s {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type
  
  | zq1x (q : TM2.Stmt Γ Λ σ) : zq1s q
  
  | push {k f q} : zq1s q → zq1s (.push k f q)
  
  | peek {k f q} : zq1s q → zq1s (.peek k f q)
  
  | pop {k f q} : zq1s q → zq1s (.pop k f q)
  
  | load {a q} : zq1s q → zq1s (.load a q)
  
  | zq9f {c q₁ q₂} : zq1s q₁ → zq1s (.branch c q₁ q₂)
  
  | zq9d {c q₁ q₂} : zq1s q₂ → zq1s (.branch c q₁ q₂)

noncomputable instance zqig {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : Fintype (zq1s q) := by
  induction q with
  | push k f q ih =>
    let e : zq1s (.push k f q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .push p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .push p
        left_inv := fun | .zq1x _ => rfl | .push _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | peek k f q ih =>
    let e : zq1s (.peek k f q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .peek p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .peek p
        left_inv := fun | .zq1x _ => rfl | .peek _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | pop k f q ih =>
    let e : zq1s (.pop k f q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .pop p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .pop p
        left_inv := fun | .zq1x _ => rfl | .pop _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | load a q ih =>
    let e : zq1s (.load a q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .load p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .load p
        left_inv := fun | .zq1x _ => rfl | .load _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | branch c q₁ q₂ ih₁ ih₂ =>
    let e : zq1s (.branch c q₁ q₂) ≃ Unit ⊕ (zq1s q₁ ⊕ zq1s q₂) :=
      { toFun := fun
          | .zq1x _ => .inl ()
          | .zq9f p => .inr (.inl p)
          | .zq9d p => .inr (.inr p)
        invFun := fun
          | .inl () => .zq1x _
          | .inr (.inl p) => .zq9f p
          | .inr (.inr p) => .zq9d p
        left_inv := fun | .zq1x _ => rfl | .zq9f _ => rfl | .zq9d _ => rfl
        right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    exact Fintype.ofEquiv _ e.symm
  | goto l =>
    let e : zq1s (.goto (Γ := Γ) l) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .zq1x _
        left_inv := fun | .zq1x _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm
  | halt =>
    let e : zq1s (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .zq1x _
        left_inv := fun | .zq1x _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm

def zq2z {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => zq2z q + 1
  | .branch _ q₁ q₂ => max (zq2z q₁) (zq2z q₂) + 1
  | .goto _ | .halt => 1

lemma zqfn {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ zq2z q := by cases q <;> simp [zq2z]

def zq28 {K Λ σ Sym PC : Type} (entry : Λ → PC) :
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (zq1s q → PC) → zq1s q → zq4i K PC σ Sym
  | .push k f q, emb, .zq1x _ => .push k f (emb (.push (.zq1x q)))
  | .push _ _ q, emb, .push p => zq28 entry q (emb ∘ .push) p
  | .peek k f q, emb, .zq1x _ => .peek k f (emb (.peek (.zq1x q)))
  | .peek _ _ q, emb, .peek p => zq28 entry q (emb ∘ .peek) p
  | .pop k f q, emb, .zq1x _ => .pop k f (emb (.pop (.zq1x q)))
  | .pop _ _ q, emb, .pop p => zq28 entry q (emb ∘ .pop) p
  | .load a q, emb, .zq1x _ => .load a (emb (.load (.zq1x q)))
  | .load _ q, emb, .load p => zq28 entry q (emb ∘ .load) p
  | .branch c q₁ q₂, emb, .zq1x _ =>
      .branch c (emb (.zq9f (.zq1x q₁))) (emb (.zq9d (.zq1x q₂)))
  | .branch _ q₁ _, emb, .zq9f p => zq28 entry q₁ (emb ∘ .zq9f) p
  | .branch _ _ q₂, emb, .zq9d p => zq28 entry q₂ (emb ∘ .zq9d) p
  | .goto l, _, .zq1x _ => .goto (entry ∘ l)
  | .halt, _, .zq1x _ => .halt

lemma zqdw {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (zqb : PC → zq4i K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : zq1s q → PC)
    (hprog : ∀ p, zqb (emb p) = zq28 entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ zq2z q ∧
      (zqr zqb)^[d] (some (emb (.zq1x q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.push k f q))), v, S) =
        (some (emb (.push (.zq1x q))), v, Function.update S k (f v :: S k)) := by
      simp only [zqr, zq25, hprog (.zq1x _), zq28]
      congr 1; congr 1; funext k'
      simp only [zq2e, hprog (.zq1x _), zq28]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | peek k f q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.peek k f q))), v, S) =
        (some (emb (.peek (.zq1x q))), f v (S k).head?, S) := by
      simp [zqr, zq25, zq5l, zq2e, hprog (.zq1x _), zq28]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | pop k f q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.pop k f q))), v, S) =
        (some (emb (.pop (.zq1x q))), f v (S k).head?, Function.update S k (S k).tail) := by
      simp only [zqr, zq25, zq5l, hprog (.zq1x _), zq28]
      congr 1; congr 1; funext k'
      simp only [zq2e, hprog (.zq1x _), zq28]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | load a q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.load a q))), v, S) =
        (some (emb (.load (.zq1x q))), a v, S) := by
      simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · have h0 : zqr zqb (some (emb (.zq1x (.branch c q₁ q₂))), v, S) =
          (some (emb (.zq9d (.zq1x q₂))), v, S) := by
        simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, hcv]
      rcases ih₂ (emb ∘ .zq9d) (fun p ↦ hprog (.zq9d p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : zqr zqb (some (emb (.zq1x (.branch c q₁ q₂))), v, S) =
          (some (emb (.zq9f (.zq1x q₁))), v, S) := by
        simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, hcv]
      rcases ih₁ (emb ∘ .zq9f) (fun p ↦ hprog (.zq9f p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, TM2.stepAux]
  | halt =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, TM2.stepAux]

section UniformNormalization

def zq2d {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => zq2d q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => zq2d q
  | .branch _ q₁ q₂ => zq2d q₁ + zq2d q₂
  | .goto _ | .halt => 0

def zq2w {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (zq2d q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ zq2w k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => zq2w k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ zq2w k q₁ j s) (fun j ↦ zq2w k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

abbrev zq7l (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (zq2d (tm.m l)) × tm.σ)

instance zqij (tm : FinTM2) : Fintype (zq7l tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

def zq9h (tm : FinTM2) (k : tm.K) : zq7l tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; zq2w k (tm.m l) idx s

def zq1o {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (zq2d q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (zq1o eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (zq1o eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (zq1o eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (zq1o eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (zq1o eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (zq1o eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

def zq32 {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : TM2.Cfg Γ Λ σ :=
  ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩

end UniformNormalization

lemma zqd6 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (zq2d q) × σ → Fin C)
    (hmk : ∀ (i : Fin (zq2d q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = zq2w k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (zq1o eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    zq32 eK eΛ eσ ev (TM2.stepAux (zq1o eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [zq2w] using hmk (Fin.last (zq2d q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (zq2d q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (zq2d q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          zq2w k' q j s := fun j s k' ↦ by
      simpa [zq2w] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [zq1o, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · try dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [zq2w] using hmk (Fin.natAdd (zq2d q₁) j) s k'
    · try dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [zq2w] using hmk (Fin.castAdd (zq2d q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [zq1o, TM2.stepAux, zq32]⟩

structure zqj (tm : FinTM2) where
  
  nK : ℕ
  
  nPC : ℕ
  
  nσ : ℕ
  
  C : ℕ
  
  eK : tm.K ≃ Fin nK
  
  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)
  
  zq6q : tm.Γ tm.k₀ → Fin C
  
  zqil : ∀ a, ev tm.k₀ (zq6q a) = some a
  
  zqd3 : Function.Injective zq6q
  
  zq96 : Fin nPC
  
  zqaw : Fin nσ
  
  zqb : Fin nPC → zq4i (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
  
  maxDepth : ℕ
  
  zqh7 : 0 < maxDepth
  


  zq9z :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      TM2OutputsInTime tm L (some L') T →
        let initCfg : zq3p (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
          (some zq96, zqaw, fun k ↦ if k = eK tm.k₀ then L.map zq6q else [])
        let res := (zqr zqb)^[maxDepth * T] initCfg
        res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?

lemma zqer {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
    let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
    let _ := tm.σFin; let _ := tm.Γk₀Fin
    let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
    let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
    let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
    let eC : zq7l tm ≃ Fin (Fintype.card (zq7l tm)) := Fintype.equivFin (zq7l tm)
    let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
    let nσ := Fintype.card tm.σ; let C := Fintype.card (zq7l tm)
    let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ zq9h tm k (eC.symm c)
    let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
      fun l ↦ zq1o eK eΛ eσ ev (tm.m (eΛ.symm l))
        (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
    let PC := Σ l : Fin nΛ, zq1s (mUni l)
    let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
    let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .zq1x (mUni l)⟩
    let zqb : Fin (Fintype.card PC) → zq4i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      fun pc ↦
        let node := ePC.symm pc
        zq28 entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
    let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ zq2z (mUni l))
    let zq6q : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
    let initCfg : zq3p (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      (some (entry (eΛ tm.main)), eσ tm.initialState,
        fun k ↦ if k = eK tm.k₀ then L.map zq6q else [])
    let res := (zqr zqb)^[maxDepth * T] initCfg
    res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : zq7l tm ≃ Fin (Fintype.card (zq7l tm)) := Fintype.equivFin (zq7l tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (zq7l tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ zq9h tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ zq1o eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, zq1s (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .zq1x (mUni l)⟩
  let zqb : Fin (Fintype.card PC) → zq4i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      zq28 entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ zq2z (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, zq2z (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ zq2z (mUni l')) (Finset.mem_univ l)
  let zq6q : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (zq6q a) = some a := fun a ↦ by simp [ev, zq6q, zq9h]
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
      (flip bind tm.step)^[s] (some (zq32 eK eΛ eσ ev ⟨ol, v, S⟩)) =
        some (haltList tm L') →
      ∃ d ≤ maxDepth * s,
        let res := (zqr zqb)^[d] (ol.map entry, v, S)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
    intro s; induction s with
    | zero =>
      intro ol v S hS h0
      have hcfg : zq32 eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
      cases ol with
      | none =>
        refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
        simpa [zq32, haltList] using
          congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        simp [zq32, haltList] at hl
    | succ s ih =>
      intro ol v S hS hst
      cases ol with
      | none =>
        rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind tm.step (some (zq32 eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
        rw [hs0, zq9r] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (zq2d (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = zq2w k (tm.m (eΛ.symm l)) i st :=
          fun _ _ _ ↦ by simp [ev, zq9h]
        have ⟨hinv, hdec⟩ := zqd6 eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
        have hs1 : tm.step (zq32 eK eΛ eσ ev ⟨some l, v, S⟩) =
            some (zq32 eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [zq4t tm.step s hs1] at hst
        have hprog_l : ∀ p : zq1s (mUni l),
            zqb (ePC ⟨l, p⟩) = zq28 entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [zqb]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := zqdw entry zqb (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
        set nxt := TM2.stepAux (mUni l) v S
        obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
        refine ⟨d₁ + d₂, ?_, ?_⟩
        · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
          rw [Nat.mul_succ]; omega
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (zqr zqb)^[d₁] (Option.map entry (some l), v, S) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          dsimp only; rw [hmicro₁']; exact hres
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map zq6q else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl] at hc
      rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [if_neg (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : zq32 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine zqf (by simp [zq32, initList]) (by simp [zq32, initList]) fun k ↦ ?_
    dsimp only [zq32, initS]
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl, List.filterMap_map]
      have hflt : L.filterMap (ev tm.k₀ ∘ zq6q) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ zq6q) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [hflt]; simp [initList]
    · rw [if_neg (eK.injective.ne hk), List.filterMap_nil]; simp [initList, hk]
  have hout_eq : (flip bind tm.step)^[hout.steps]
      (some (zq32 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact hout.evals_in_steps
  obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
    hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
  change ((zqr zqb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
    at hpc_none
  change ∀ (k : tm.K), ∀ c ∈ ((zqr zqb)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
    at hres_inv
  change (((zqr zqb)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
    L' at hres_flt
  have hdT : d ≤ maxDepth * T := hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hdT
  dsimp only
  have hres_eq :
      (zqr zqb)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
        (zqr zqb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
    rw [hrem, Nat.add_comm d rem, Function.iterate_add_apply]
    rcases hr : (zqr zqb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
      with ⟨opc, v, S⟩
    rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
    exact zqda zqb v S rem
  rw [hres_eq]
  refine ⟨hpc_none, ?_⟩
  rw [← hres_flt]
  rcases hSk : ((zqr zqb)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · simp
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · simp only [List.head?_cons, Option.bind_some, List.filterMap_cons_some hev]
      exact hev

noncomputable def zqgv (tm : FinTM2) : zqj tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : zq7l tm ≃ Fin (Fintype.card (zq7l tm)) := Fintype.equivFin (zq7l tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (zq7l tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ zq9h tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ zq1o eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, zq1s (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .zq1x (mUni l)⟩
  let zqb : Fin (Fintype.card PC) → zq4i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      zq28 entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ zq2z (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, zq2z (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ zq2z (mUni l')) (Finset.mem_univ l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := zqfn (mUni (eΛ tm.main))
    have h2 := hDepth_ge (eΛ tm.main); omega
  let zq6q : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  { nK := nK, nPC := Fintype.card PC, nσ := nσ, C := C, eK := eK, ev := ev,
    zq6q := zq6q,
    zqil := fun a ↦ by simp [ev, zq6q, zq9h],
    zqd3 := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    zq96 := entry (eΛ tm.main), zqaw := eσ tm.initialState, zqb := zqb,
    maxDepth := maxDepth, zqh7 := hDepth_pos,
    zq9z := fun hout ↦ by exact zqer hout }

end Computability

end

end PLM48

section PLM49

section

namespace Computability

open Turing

def zq1m : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Nat.log2 (n + 1) + 1

lemma zqcq (N : ℕ) : 0 < zq1m N := by
  cases N with
  | zero => decide
  | succ n => cases n with | zero => decide | succ _ => simp [zq1m]

theorem zq8w {N x : ℕ} (hx : x < N) : x < 2 ^ zq1m N := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := by omega
      decide
    | succ n =>
      dsimp only [zq1m]
      have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      omega

def zq3d : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * zq3d (f ∘ Fin.succ)

@[simp] lemma zqie (f : Fin 0 → Bool) : zq3d f = 0 := rfl

@[simp] lemma zqeg {w : ℕ} (f : Fin (w + 1) → Bool) :
    zq3d f = (if f 0 then 1 else 0) + 2 * zq3d (f ∘ Fin.succ) := rfl

lemma zq8h {w x : ℕ} (hx : x < 2 ^ w) :
    zq3d (fun i : Fin w ↦ Nat.testBit x i.1) = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rfl
  | succ w ih =>
    rw [zqeg]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.1) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.1) := by
      funext i; simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this; simp; omega

def zq35 (N : ℕ) (o : Option (Fin N)) (i : Fin (zq1m (N + 1))) : Bool :=
  Nat.testBit (match o with | none => 0 | some x => x.1 + 1) i.1

def zq9 (N : ℕ) (f : Fin (zq1m (N + 1)) → Bool) : Option (Fin N) :=
  match zq3d f with
  | 0 => none
  | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none

lemma zqas (N : ℕ) (f : Fin (zq1m (N + 1)) → Bool) :
    zq9 N f =
      match zq3d f with
      | 0 => none
      | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl

@[simp] theorem zqk (N : ℕ) (o : Option (Fin N)) :
    zq9 N (zq35 N o) = o := by
  cases o with
  | none =>
    have hd : zq3d (zq35 N none) = 0 :=
      zq8h (zq8w (Nat.zero_lt_succ N))
    rw [zqas, hd]
  | some x =>
    have hd : zq3d (zq35 N (some x)) = x.1 + 1 :=
      zq8h (zq8w (Nat.succ_lt_succ x.2))
    rw [zqas, hd]; simp [x.2]

def zq53 (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (zq1m (nPC + 1) + zq1m nσ)) : Bool :=
  if h : i.1 < zq1m (nPC + 1) then zq35 nPC opc ⟨i.1, h⟩
  else Nat.testBit v.1 (i.1 - zq1m (nPC + 1))

def zqp (nPC nσ : ℕ) (f : Fin (zq1m (nPC + 1) + zq1m nσ) → Bool) :
    Option (Fin nPC) × Option (Fin nσ) :=
  let opc := zq9 nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
  let vn := zq3d (fun i : Fin (zq1m nσ) ↦
    f ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
  (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none)

lemma zqee (nPC nσ : ℕ) (f : Fin (zq1m (nPC + 1) + zq1m nσ) → Bool) :
    zqp nPC nσ f =
      let opc := zq9 nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
      let vn := zq3d (fun i : Fin (zq1m nσ) ↦
        f ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
      (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none) := rfl

@[simp] theorem zq2f {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    zqp nPC nσ (zq53 nPC nσ opc v) = (opc, some v) := by
  have h1 : (fun i : Fin (zq1m (nPC + 1)) ↦
      zq53 nPC nσ opc v ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) =
      zq35 nPC opc := by
    funext i; simp [zq53, i.2]
  have h2 : zq3d (fun i : Fin (zq1m nσ) ↦
      zq53 nPC nσ opc v ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) = v.1 := by
    have hf : (fun i : Fin (zq1m nσ) ↦
        zq53 nPC nσ opc v ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) =
        (fun i : Fin (zq1m nσ) ↦ Nat.testBit v.1 i.1) := by
      funext i
      simp [zq53, show ¬ (zq1m (nPC + 1) + i.1 < zq1m (nPC + 1)) by omega]
    rw [hf]; exact zq8h (zq8w v.2)
  rw [zqee]; dsimp only
  rw [h1, zqk, h2]
  simp [v.2]

abbrev zq3 {tm : FinTM2} (M : zqj tm) : ℕ :=
  zq1m (M.nPC + 1) + zq1m M.nσ

abbrev zq4 {tm : FinTM2} (M : zqj tm) : ℕ :=
  zq1m (M.C + 1)

lemma zqdy {tm : FinTM2} (M : zqj tm) :
    zq4 M = zq1m (M.C + 1) := rfl

def zq3r {tm : FinTM2} (M : zqj tm) :
    (Fin (zq3 M) → Bool) → Bool := fun w ↦
  decide (zqp M.nPC M.nσ w = (some M.zq96, some M.zqaw))

lemma zqat {tm : FinTM2} (M : zqj tm) (w : Fin (zq3 M) → Bool) :
    zq3r M w = decide (zqp M.nPC M.nσ w = (some M.zq96, some M.zqaw)) :=
  rfl

def zq4s {tm : FinTM2} (M : zqj tm) :
    (Fin (2 * zq3 M + zq4 M) → Bool) → Bool := fun w ↦
  let c0 := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let hs := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let c1 := zqp M.nPC M.nσ
    fun i ↦ w ⟨zq3 M + zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c0.2, c1.2 with
  | some v0, some v1 =>
    let nxt := zq25 M.zqb c0.1 v0 hs
    decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
  | _, _ => false

lemma zqfo {tm : FinTM2} (M : zqj tm)
    (w : Fin (2 * zq3 M + zq4 M) → Bool) :
    zq4s M w =
      let c0 := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let hs := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let c1 := zqp M.nPC M.nσ
        fun i ↦ w ⟨zq3 M + zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := zq25 M.zqb c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := rfl

def zq2o {tm : FinTM2} (M : zqj tm) (k : Fin M.nK) :
    (Fin (zq3 M + 2 * zq4 M) → Bool) → Bool := fun w ↦
  let c0 := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let hs := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let top := zq9 M.C
    fun i ↦ w ⟨zq3 M + zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => true
  | some pc, some _ =>
    match M.zqb pc with
    | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
    | _ => true
  | _, _ => false

lemma zqf8 {tm : FinTM2} (M : zqj tm) (k : Fin M.nK)
    (w : Fin (zq3 M + 2 * zq4 M) → Bool) :
    zq2o M k w =
      let c0 := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let hs := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let top := zq9 M.C
        fun i ↦ w ⟨zq3 M + zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match M.zqb pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := rfl

def zq22 {tm : FinTM2} (M : zqj tm) (k : Fin M.nK) (isZero isLast : Bool) :
    (Fin (zq3 M + 4 * zq4 M) → Bool) → Bool := fun w ↦
  let c0 := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let left := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let cur := zq9 M.C
    fun i ↦ w ⟨zq3 M + zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let right := zq9 M.C
    fun i ↦ w ⟨zq3 M + 2 * zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let next := zq9 M.C
    fun i ↦ w ⟨zq3 M + 3 * zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => decide (next = cur)
  | some pc, some v0 =>
    match M.zqb pc with
    | .push k' f _ =>
      if k' = k then decide (next = if isZero then some (f v0) else left)
      else decide (next = cur)
    | .pop k' _ _ =>
      if k' = k then decide (next = if isLast then none else right)
      else decide (next = cur)
    | _ => decide (next = cur)
  | _, _ => false

lemma zqfg {tm : FinTM2} (M : zqj tm) (k : Fin M.nK) (isZero isLast : Bool)
    (w : Fin (zq3 M + 4 * zq4 M) → Bool) :
    zq22 M k isZero isLast w =
      let c0 := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let left := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let cur := zq9 M.C
        fun i ↦ w ⟨zq3 M + zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let right := zq9 M.C
        fun i ↦ w ⟨zq3 M + 2 * zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let next := zq9 M.C
        fun i ↦ w ⟨zq3 M + 3 * zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match M.zqb pc with
        | .push k' f _ =>
          if k' = k then decide (next = if isZero then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if isLast then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := rfl

def zq1h {tm : FinTM2} (M : zqj tm) (o : Option (Fin M.C)) :
    (Fin (zq4 M) → Bool) → Bool := fun w ↦
  decide (zq9 M.C w = o)

lemma zq54 {tm : FinTM2} (M : zqj tm) (o : Option (Fin M.C))
    (w : Fin (zq4 M) → Bool) :
    zq1h M o w = decide (zq9 M.C w = o) := rfl

def zq41 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C) :
    (Fin (zq4 M) → Bool) → Bool := fun w ↦
  match zq9 M.C w with
  | none => true
  | some c => decide (c = inR false ∨ c = inR true)

lemma zq9n {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (w : Fin (zq4 M) → Bool) :
    zq41 M inR w =
      match zq9 M.C w with
      | none => true
      | some c => decide (c = inR false ∨ c = inR true) := rfl

def zq3t {tm : FinTM2} (M : zqj tm) :
    (Fin (zq4 M + zq4 M) → Bool) → Bool := fun w ↦
  let prev := zq9 M.C
    fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
  let cur := zq9 M.C
    fun i ↦ w ⟨zq4 M + i.1, Nat.add_lt_add_left i.2 _⟩
  match prev with
  | none => decide (cur = none)
  | some _ => true

lemma zqcp {tm : FinTM2} (M : zqj tm)
    (w : Fin (zq4 M + zq4 M) → Bool) :
    zq3t M w =
      let prev := zq9 M.C
        fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
      let cur := zq9 M.C
        fun i ↦ w ⟨zq4 M + i.1, Nat.add_lt_add_left i.2 _⟩
      match prev with
      | none => decide (cur = none)
      | some _ => true := rfl

def zq3y {tm : FinTM2} (M : zqj tm) (zq1 : Fin M.C → Bool) :
    (Fin (zq3 M + zq4 M) → Bool) → Bool := fun w ↦
  let c := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let top := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c.1, c.2, top with
  | none, some _, some sym => zq1 sym
  | _, _, _ => false

lemma zqec {tm : FinTM2} (M : zqj tm) (zq1 : Fin M.C → Bool)
    (w : Fin (zq3 M + zq4 M) → Bool) :
    zq3y M zq1 w =
      let c := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let top := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c.1, c.2, top with
      | none, some _, some sym => zq1 sym
      | _, _, _ => false := rfl

def zq1c {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (zq1 : Fin M.C → Bool) : ℕ :=
  let b1 := max (zqd (zq3r M)).2 (zqd (zq4s M)).2
  let b2 := max (zqd (zq1h M none)).2
    (max (zqd (zq41 M inR)).2
      (max (zqd (zq3t M)).2
        (zqd (zq3y M zq1)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (zqd (zq2o M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (zqd (zq1h M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (zqd (zq22 M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

lemma zqe3 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq3r M)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma zqg4 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq4s M)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma zqc5 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq1h M none)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma zqd8 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq41 M inR)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma zqcv {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq3t M)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma zqeu {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq3y M acc)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma zqfy {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (zqd (zq2o M k)).2 ≤ zq1c M inR acc :=
  le_trans (Finset.le_sup (f := fun k' ↦ (zqd (zq2o M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma zqea {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (zqd (zq1h M (some c))).2 ≤ zq1c M inR acc :=
  le_trans (Finset.le_sup (f := fun c' ↦ (zqd (zq1h M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma zqfp {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (zqd (zq22 M k z l)).2 ≤ zq1c M inR acc :=
  le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (zqd (zq22 M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

structure zqc (tm : FinTM2) where
  
  M : zqj tm
  
  inR : Bool → Fin M.C
  
  zqe0 : Function.Injective inR
  
  zq1 : Fin M.C → Bool
  
  zqz : List (Fin M.C)
  
  Q : ℕ
  
  T : ℕ
  
  S : ℕ
  

  hS : zqz.length + Q + T + 1 ≤ S

namespace zqc

variable {tm : FinTM2} (P : zqc tm)

lemma zqa5 : 0 < P.S := by have := P.hS; omega

def zqq : ℕ := zq3 P.M + zq4 P.M + P.M.nK * P.S * zq4 P.M

lemma zq8t : P.zqq = zq3 P.M + zq4 P.M + P.M.nK * P.S * zq4 P.M :=
  rfl

def zqg : ℕ := (P.T + 1) * P.zqq

lemma zqfw : P.zqg = (P.T + 1) * P.zqq := rfl

def zq5x (t b : ℕ) : ℕ := t * P.zqq + b

lemma zq8u (t b : ℕ) : P.zq5x t b = t * P.zqq + b := rfl

def zqam (t b : ℕ) : ℕ := t * P.zqq + zq3 P.M + b

lemma zqez (t b : ℕ) : P.zqam t b = t * P.zqq + zq3 P.M + b := rfl

def zq3e (t k j b : ℕ) : ℕ :=
  t * P.zqq + zq3 P.M + zq4 P.M + (k * P.S + j) * zq4 P.M + b

lemma zqa4 (t k j b : ℕ) :
    P.zq3e t k j b =
      t * P.zqq + zq3 P.M + zq4 P.M + (k * P.S + j) * zq4 P.M + b := rfl

lemma zqhs {t b : ℕ} (ht : t ≤ P.T) (hb : b < zq3 P.M) :
    P.zq5x t b < P.zqg := by
  have h1 : zq3 P.M ≤ P.zqq := by dsimp only [zqq]; omega
  have h2 : t * P.zqq + b < (t + 1) * P.zqq := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma zqhr {t b : ℕ} (ht : t ≤ P.T) (hb : b < zq4 P.M) :
    P.zqam t b < P.zqg := by
  have h1 : zq3 P.M + zq4 P.M ≤ P.zqq := by dsimp only [zqq]; omega
  have h2 : t * P.zqq + zq3 P.M + b < (t + 1) * P.zqq := by
    rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma zqfz {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
    (hb : b < zq4 P.M) : P.zq3e t k j b < P.zqg := by
  have hkj : k * P.S + j < P.M.nK * P.S := by
    calc k * P.S + j < k * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ hk
  have hkjb : (k * P.S + j) * zq4 P.M + b < P.M.nK * P.S * zq4 P.M := by
    calc (k * P.S + j) * zq4 P.M + b
        < (k * P.S + j) * zq4 P.M + zq4 P.M := Nat.add_lt_add_left hb _
      _ = (k * P.S + j + 1) * zq4 P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * zq4 P.M := Nat.mul_le_mul_right _ hkj
  have hrow : zq3 P.M + zq4 P.M + ((k * P.S + j) * zq4 P.M + b) <
      P.zqq := by
    dsimp only [zqq]; omega
  have h2 : P.zq3e t k j b < (t + 1) * P.zqq := by
    dsimp only [zq3e]; rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

def zq11 (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq3 P.M)) : Fin P.zqg :=
  ⟨P.zq5x t i.1, P.zqhs ht i.2⟩

@[simp] 
lemma zqgw (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq3 P.M)) :
    (P.zq11 t ht i).1 = P.zq5x t i.1 := rfl

def zq4b (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq4 P.M)) : Fin P.zqg :=
  ⟨P.zqam t i.1, P.zqhr ht i.2⟩

@[simp] 
lemma zqj3 (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq4 P.M)) :
    (P.zq4b t ht i).1 = P.zqam t i.1 := rfl

def zql (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq4 P.M)) : Fin P.zqg :=
  ⟨P.zq3e t k.1 j i.1, P.zqfz ht k.2 hj i.2⟩

lemma zqgy (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq4 P.M)) :
    P.zql t ht k j hj i = ⟨P.zq3e t k.1 j i.1, P.zqfz ht k.2 hj i.2⟩ := rfl

@[simp] 
lemma zq6j (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq4 P.M)) :
    (P.zql t ht k j hj i).1 = P.zq3e t k.1 j i.1 := rfl

def zq27 {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) : Fin N :=
  if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩

lemma zqd5 {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    zq27 u v i = if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩ := rfl

@[simp] 
lemma zqis {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    (zq27 u v i).1 =
      if h : i.1 < m₁ then (u ⟨i.1, h⟩).1 else (v ⟨i.1 - m₁, by omega⟩).1 := by
  dsimp only [zq27]; split_ifs <;> rfl

lemma zqaj {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
    (base ∘ zq27 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = base (u i) := by
  simp [Function.comp_apply, zq27, i.2]

lemma zqa2 {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
    (base ∘ zq27 u v) ⟨m₁ + i.1, Nat.add_lt_add_left i.2 _⟩ = base (v i) := by
  simp [Function.comp_apply, zq27, show ¬ (m₁ + i.1 < m₁) by omega]

def zq3c (t : ℕ) (ht : t < P.T) :
    Fin (2 * zq3 P.M + zq4 P.M) → Fin P.zqg := fun i ↦
  if h1 : i.1 < zq3 P.M then P.zq11 t (Nat.le_of_lt ht) ⟨i.1, h1⟩
  else if h2 : i.1 < zq3 P.M + zq4 P.M then
    P.zq4b t (Nat.le_of_lt ht) ⟨i.1 - zq3 P.M, by omega⟩
  else P.zq11 (t + 1) ht ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩

lemma zq9x (t : ℕ) (ht : t < P.T) (i : Fin (2 * zq3 P.M + zq4 P.M)) :
    P.zq3c t ht i =
      if h1 : i.1 < zq3 P.M then P.zq11 t (Nat.le_of_lt ht) ⟨i.1, h1⟩
      else if h2 : i.1 < zq3 P.M + zq4 P.M then
        P.zq4b t (Nat.le_of_lt ht) ⟨i.1 - zq3 P.M, by omega⟩
      else P.zq11 (t + 1) ht ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩ := rfl

@[simp] 
lemma zqes (t : ℕ) (ht : t < P.T) (i : Fin (2 * zq3 P.M + zq4 P.M)) :
    (P.zq3c t ht i).1 =
      if i.1 < zq3 P.M then P.zq5x t i.1
      else if i.1 < zq3 P.M + zq4 P.M then P.zqam t (i.1 - zq3 P.M)
      else P.zq5x (t + 1) (i.1 - (zq3 P.M + zq4 P.M)) := by
  dsimp only [zq3c, zq11, zq4b]; split_ifs <;> rfl

def zq2x (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    Fin (zq3 P.M + 2 * zq4 P.M) → Fin P.zqg := fun i ↦
  if h1 : i.1 < zq3 P.M then P.zq11 t ht ⟨i.1, h1⟩
  else if h2 : i.1 < zq3 P.M + zq4 P.M then
    P.zq4b t ht ⟨i.1 - zq3 P.M, by omega⟩
  else P.zql t ht k 0 P.zqa5 ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩

lemma zq99 (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (zq3 P.M + 2 * zq4 P.M)) :
    P.zq2x t ht k i =
      if h1 : i.1 < zq3 P.M then P.zq11 t ht ⟨i.1, h1⟩
      else if h2 : i.1 < zq3 P.M + zq4 P.M then
        P.zq4b t ht ⟨i.1 - zq3 P.M, by omega⟩
      else P.zql t ht k 0 P.zqa5 ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩ := rfl

@[simp] 
lemma zqe7 (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (zq3 P.M + 2 * zq4 P.M)) :
    (P.zq2x t ht k i).1 =
      if i.1 < zq3 P.M then P.zq5x t i.1
      else if i.1 < zq3 P.M + zq4 P.M then P.zqam t (i.1 - zq3 P.M)
      else P.zq3e t k.1 0 (i.1 - (zq3 P.M + zq4 P.M)) := by
  dsimp only [zq2x, zq11, zq4b, zql]; split_ifs <;> rfl

def zq26 (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    Fin (zq3 P.M + 4 * zq4 P.M) → Fin P.zqg := fun i ↦
  let ht0 := Nat.le_of_lt ht
  let jLeft := j - 1
  let jRight := if j + 1 < P.S then j + 1 else j
  have hjL : jLeft < P.S := by omega
  have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
  if h0 : i.1 < zq3 P.M then P.zq11 t ht0 ⟨i.1, h0⟩
  else if h1 : i.1 < zq3 P.M + zq4 P.M then
    P.zql t ht0 k jLeft hjL ⟨i.1 - zq3 P.M, by omega⟩
  else if h2 : i.1 < zq3 P.M + 2 * zq4 P.M then
    P.zql t ht0 k j hj ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩
  else if h3 : i.1 < zq3 P.M + 3 * zq4 P.M then
    P.zql t ht0 k jRight hjR ⟨i.1 - (zq3 P.M + 2 * zq4 P.M), by omega⟩
  else P.zql (t + 1) ht k j hj ⟨i.1 - (zq3 P.M + 3 * zq4 P.M), by omega⟩

lemma zq6m (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq3 P.M + 4 * zq4 P.M)) :
    P.zq26 t ht k j hj i =
      let ht0 := Nat.le_of_lt ht
      let jLeft := j - 1
      let jRight := if j + 1 < P.S then j + 1 else j
      have hjL : jLeft < P.S := by omega
      have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
      if h0 : i.1 < zq3 P.M then P.zq11 t ht0 ⟨i.1, h0⟩
      else if h1 : i.1 < zq3 P.M + zq4 P.M then
        P.zql t ht0 k jLeft hjL ⟨i.1 - zq3 P.M, by omega⟩
      else if h2 : i.1 < zq3 P.M + 2 * zq4 P.M then
        P.zql t ht0 k j hj ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩
      else if h3 : i.1 < zq3 P.M + 3 * zq4 P.M then
        P.zql t ht0 k jRight hjR ⟨i.1 - (zq3 P.M + 2 * zq4 P.M), by omega⟩
      else P.zql (t + 1) ht k j hj ⟨i.1 - (zq3 P.M + 3 * zq4 P.M), by omega⟩ :=
  rfl

@[simp] 
lemma zqet (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq3 P.M + 4 * zq4 P.M)) :
    (P.zq26 t ht k j hj i).1 =
      if i.1 < zq3 P.M then P.zq5x t i.1
      else if i.1 < zq3 P.M + zq4 P.M then
        P.zq3e t k.1 (j - 1) (i.1 - zq3 P.M)
      else if i.1 < zq3 P.M + 2 * zq4 P.M then
        P.zq3e t k.1 j (i.1 - (zq3 P.M + zq4 P.M))
      else if i.1 < zq3 P.M + 3 * zq4 P.M then
        P.zq3e t k.1 (if j + 1 < P.S then j + 1 else j)
          (i.1 - (zq3 P.M + 2 * zq4 P.M))
      else P.zq3e (t + 1) k.1 j (i.1 - (zq3 P.M + 3 * zq4 P.M)) := by
  dsimp only [zq26, zq11, zql]; split_ifs <;> rfl

def zq1p (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : zq56 P.zqg :=
  let w := P.zql 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.zqz.length then
      ⟨zq4 P.M, zq1h P.M (some (P.zqz[j]'hj_in)), w⟩
    else if j < P.zqz.length + P.Q then
      ⟨zq4 P.M, zq41 P.M P.inR, w⟩
    else
      ⟨zq4 P.M, zq1h P.M none, w⟩
  else
    ⟨zq4 P.M, zq1h P.M none, w⟩

lemma zq4e (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.zq1p k j hj =
      let w := P.zql 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.zqz.length then
          ⟨zq4 P.M, zq1h P.M (some (P.zqz[j]'hj_in)), w⟩
        else if j < P.zqz.length + P.Q then
          ⟨zq4 P.M, zq41 P.M P.inR, w⟩
        else
          ⟨zq4 P.M, zq1h P.M none, w⟩
      else
        ⟨zq4 P.M, zq1h P.M none, w⟩ := rfl

def zq4c (r : ℕ) (hr : r + 1 < P.Q) : zq56 P.zqg :=
  have hj0 : P.zqz.length + r < P.S := by have := P.hS; omega
  have hj1 : P.zqz.length + (r + 1) < P.S := by have := P.hS; omega
  ⟨zq4 P.M + zq4 P.M, zq3t P.M,
    zq27 (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r) hj0)
      (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + (r + 1)) hj1)⟩

lemma zq7x (r : ℕ) (hr : r + 1 < P.Q) :
    P.zq4c r hr =
      ⟨zq4 P.M + zq4 P.M, zq3t P.M,
        zq27 (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r)
          (by have := P.hS; omega))
          (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + (r + 1))
            (by have := P.hS; omega))⟩ := rfl

def zq3w (t : ℕ) (ht : t < P.T) : List (zq56 P.zqg) :=
  (⟨2 * zq3 P.M + zq4 P.M, zq4s P.M,
      P.zq3c t ht⟩ : zq56 P.zqg) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨zq3 P.M + 2 * zq4 P.M, zq2o P.M k,
        P.zq2x t (Nat.le_of_lt ht) k⟩ : zq56 P.zqg)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨zq3 P.M + 4 * zq4 P.M, zq22 P.M k (j.1 == 0) (j.1 + 1 == P.S),
          P.zq26 t ht k j.1 j.2⟩ : zq56 P.zqg))

lemma zq4r (t : ℕ) (ht : t < P.T) :
    P.zq3w t ht =
      (⟨2 * zq3 P.M + zq4 P.M, zq4s P.M,
          P.zq3c t ht⟩ : zq56 P.zqg) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨zq3 P.M + 2 * zq4 P.M, zq2o P.M k,
            P.zq2x t (Nat.le_of_lt ht) k⟩ : zq56 P.zqg)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨zq3 P.M + 4 * zq4 P.M, zq22 P.M k (j.1 == 0) (j.1 + 1 == P.S),
              P.zq26 t ht k j.1 j.2⟩ : zq56 P.zqg)) := rfl

def zq4h : List (zq56 P.zqg) :=
  [⟨zq3 P.M, zq3r P.M, P.zq11 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.zq1p k j.1 j.2) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.zq4c r.1 hr)
    fun r _ ↦ by have := r.2; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.zq3w t.1 t.2) ++
  [⟨zq3 P.M + zq4 P.M, zq3y P.M P.zq1,
    zq27 (P.zq11 P.T le_rfl) (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)⟩]

lemma zq3l :
    P.zq4h =
      [⟨zq3 P.M, zq3r P.M, P.zq11 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.zq1p k j.1 j.2) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.zq4c r.1 hr)
        fun r _ ↦ by have := r.2; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.zq3w t.1 t.2) ++
      [⟨zq3 P.M + zq4 P.M, zq3y P.M P.zq1,
        zq27 (P.zq11 P.T le_rfl)
          (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)⟩] := rfl

theorem zqal :
    ∀ g ∈ P.zq4h,
      (zqd g.2.1).2 ≤ zq1c P.M P.inR P.zq1 := by
  intro g hg
  simp only [zq4h, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · exact zqe3 P.M P.inR P.zq1
  · dsimp only [zq1p]
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      by_cases h1 : j.1 < P.zqz.length
      · rw [dif_pos h1]; exact zqea P.M P.inR P.zq1 _
      · rw [dif_neg h1]
        by_cases h2 : j.1 < P.zqz.length + P.Q
        · rw [if_pos h2]; exact zqd8 P.M P.inR P.zq1
        · rw [if_neg h2]; exact zqc5 P.M P.inR P.zq1
    · rw [if_neg hk]; exact zqc5 P.M P.inR P.zq1
  · exact zqcv P.M P.inR P.zq1
  · simp only [zq3w, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact zqg4 P.M P.inR P.zq1
    · exact zqfy P.M P.inR P.zq1 k
    · exact zqfp P.M P.inR P.zq1 k _ _
  · exact zqeu P.M P.inR P.zq1

def zq7o : zq5 :=
  zq6z (zq1c P.M P.inR P.zq1) P.zq4h P.zqal

lemma zqbd :
    P.zq7o =
      zq6z (zq1c P.M P.inR P.zq1) P.zq4h
        P.zqal := rfl

end zqc

end Computability

end

end PLM49

section PLM50

section

namespace Computability

open Turing

namespace zqc

variable {tm : FinTM2} (P : zqc tm)

lemma zqai {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
    {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
    (zq2e zqb k opc v L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match zqb pc with
        | .push k' f _ =>
          if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
        | .pop k' _ _ =>
          if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
  rw [zqfb]
  cases opc with
  | none => rfl
  | some pc =>
    dsimp only
    cases zqb pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        cases j with | zero => rfl | succ _ => simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hjS : j + 1 = S
        · rw [if_pos hjS]; exact List.getElem?_eq_none (by omega)
        · rw [if_neg hjS]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

lemma zq60 (base : Fin P.zqg → Bool)
    (u v : Fin (zq4 P.M) → Fin P.zqg) :
    zq3t P.M (base ∘ zq27 u v) =
      match zq9 P.M.C (base ∘ u) with
      | none => decide (zq9 P.M.C (base ∘ v) = none)
      | some _ => true := by
  have h0 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ zq27 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ zqaj base u v i
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ zq27 u v) ⟨zq4 P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ zqa2 base u v i
  rw [zqcp, h0, h1]; simp only
  cases zq9 P.M.C (base ∘ u) <;> rfl

lemma zq7b (base : Fin P.zqg → Bool)
    (u : Fin (zq3 P.M) → Fin P.zqg)
    (v : Fin (zq4 P.M) → Fin P.zqg) :
    zq3y P.M P.zq1 (base ∘ zq27 u v) =
      match (zqp P.M.nPC P.M.nσ (base ∘ u)).1,
            (zqp P.M.nPC P.M.nσ (base ∘ u)).2,
            zq9 P.M.C (base ∘ v) with
      | none, some _, some sym => P.zq1 sym
      | _, _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ zq27 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ zqaj base u v i
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ zq27 u v) ⟨zq3 P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ zqa2 base u v i
  rw [zqec, h0, h1]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
    cases zq9 P.M.C (base ∘ v) <;> rfl

lemma zq7d (base : Fin P.zqg → Bool)
    (t : ℕ) (ht : t < P.T) :
    zq4s P.M (base ∘ P.zq3c t ht) =
      let c0 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht))
      let hs := zq9 P.M.C (base ∘ P.zq4b t (Nat.le_of_lt ht))
      let c1 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht)
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := zq25 P.M.zqb c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq3c t ht) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, zq9x]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq3c t ht) ⟨zq3 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zq4b t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, zq9x]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zq4b t _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq3c t ht)
        ⟨zq3 P.M + zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 (t + 1) ht := by
    funext i; simp only [Function.comp_apply, zq9x]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.zq11 (t + 1) ht) (Fin.ext (by dsimp only; omega))
  rw [zqfo, h0, h1, h2]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht)) with ⟨_, _ | _⟩ <;>
    rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl

lemma zq78 (base : Fin P.zqg → Bool)
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    zq2o P.M k (base ∘ P.zq2x t ht k) =
      let c0 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t ht)
      let hs := zq9 P.M.C (base ∘ P.zq4b t ht)
      let top := zq9 P.M.C (base ∘ P.zql t ht k 0 P.zqa5)
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match P.M.zqb pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq2x t ht k) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 t ht := by
    funext i; simp only [Function.comp_apply, zq99]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq2x t ht k) ⟨zq3 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zq4b t ht := by
    funext i; simp only [Function.comp_apply, zq99]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zq4b t ht) (Fin.ext (by simp))
  have h2 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq2x t ht k)
        ⟨zq3 P.M + zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t ht k 0 P.zqa5 := by
    funext i; simp only [Function.comp_apply, zq99]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.zql t ht k 0 P.zqa5) (Fin.ext (by dsimp only; omega))
  rw [zqf8, h0, h1, h2]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t ht) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.zqb pc <;> rfl

lemma zq7e (base : Fin P.zqg → Bool)
    (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    zq22 P.M k (j == 0) (j + 1 == P.S) (base ∘ P.zq26 t ht k j hj) =
      let c0 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht))
      let left := zq9 P.M.C
        (base ∘ P.zql t (Nat.le_of_lt ht) k (j - 1) (by omega))
      let cur := zq9 P.M.C (base ∘ P.zql t (Nat.le_of_lt ht) k j hj)
      let right := zq9 P.M.C
        (base ∘ P.zql t (Nat.le_of_lt ht) k
          (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
      let next := zq9 P.M.C (base ∘ P.zql (t + 1) ht k j hj)
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match P.M.zqb pc with
        | .push k' f _ =>
          if k' = k then decide (next = if j == 0 then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if j + 1 == P.S then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq26 t ht k j hj) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, zq6m]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj) ⟨zq3 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t (Nat.le_of_lt ht) k (j - 1) (by omega) := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zql t _ k (j - 1) _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj)
        ⟨zq3 P.M + zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t (Nat.le_of_lt ht) k j hj := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zql t _ k j hj) (Fin.ext (by dsimp only; omega))
  have h3 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj)
        ⟨zq3 P.M + 2 * zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t (Nat.le_of_lt ht) k (if j + 1 < P.S then j + 1 else j)
        (by split_ifs <;> omega) := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos (by omega)]
    exact congrArg (base ∘ P.zql t _ k _ _) (Fin.ext (by dsimp only; omega))
  have h4 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj)
        ⟨zq3 P.M + 3 * zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql (t + 1) ht k j hj := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega)]
    exact congrArg (base ∘ P.zql (t + 1) ht k j hj) (Fin.ext (by simp))
  rw [zqfg, h0, h1, h2, h3, h4]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht)) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.zqb pc <;> rfl

lemma zqaf {Q : ℕ} (f : ℕ → Option Bool)
    (hmono : ∀ r, r + 1 < Q → f r = none → f (r + 1) = none) :
    ∀ r < Q, ((List.range Q).filterMap f)[r]? = f r := by
  have hall_none : ∀ a b, a ≤ b → b < Q → f a = none → f b = none := by
    intro a b hab hb ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact ha
    | succ d ih => exact hmono (a + d) (by omega) (ih (by omega))
  have hflt_len : ∀ m, (∀ i < m, (f i).isSome = true) →
      ((List.range m).filterMap f).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ihm =>
      intro hm'
      rw [List.range_succ, List.filterMap_append]
      have hs' := hm' m' (Nat.lt_succ_self m')
      rcases hfm' : f m' with _ | bm'
      · rw [hfm'] at hs'; cases hs'
      · simp [hfm', ihm (fun i hi ↦ hm' i (by omega))]
  have hflt_prefix : ∀ m ≤ Q, (∀ i < m, (f i).isSome = true) →
      ∀ r < m, ((List.range m).filterMap f)[r]? = f r := by
    intro m _ hall; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [List.range_succ, List.filterMap_append]
      rcases hfm : f m with _ | bm
      · have hs := hall m (Nat.lt_succ_self m); rw [hfm] at hs; cases hs
      · have hlen_m := hflt_len m (fun i hi ↦ hall i (by omega))
        simp only [List.filterMap_cons_some hfm, List.filterMap_nil]
        by_cases hrm : r < m
        · rw [List.getElem?_append_left (by omega)]
          exact ih (by omega) (fun i hi ↦ hall i (by omega)) r hrm
        · obtain rfl : r = m := by omega
          rw [List.getElem?_append_right (by omega), hlen_m, Nat.sub_self, hfm]; rfl
  by_cases hall : ∀ i < Q, (f i).isSome = true
  · exact hflt_prefix Q le_rfl hall
  · push Not at hall
    let p : ℕ → Prop := fun i ↦ i < Q ∧ f i = none
    have hex : ∃ i, p i := by
      rcases hall with ⟨i, hi, hns⟩
      rcases hfi : f i with _ | b
      · exact ⟨i, hi, hfi⟩
      · rw [hfi] at hns; exact (hns rfl).elim
    classical
    let m := Nat.find hex
    have hm_spec : m < Q ∧ f m = none := Nat.find_spec hex
    have hm_min : ∀ i < m, (f i).isSome = true := fun i hi ↦ by
      rcases hfi : f i with _ | _
      · exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1, hfi⟩).elim
      · rfl
    have hpost_nil : ((List.range Q).drop m).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hlt : x < Q := List.mem_range.mp (List.mem_of_mem_drop hx)
      by_cases hxm : m ≤ x
      · exact hall_none m x hxm hlt hm_spec.2
      · exfalso
        have hdrop : List.drop m (List.range Q) = (List.range (Q - m)).map (m + ·) := by
          have hsplit : List.range Q = List.range m ++ (List.range (Q - m)).map (m + ·) := by
            have h1 : m + (Q - m) = Q := by omega
            conv_lhs => rw [← h1]
            clear h1
            induction (Q - m) with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, List.range_succ, ih, List.range_succ,
                List.map_append, List.map_singleton, List.append_assoc]
          rw [hsplit, List.drop_left' (List.length_range (n := m))]
        rw [hdrop] at hx
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega
    have hw_split : (List.range Q).filterMap f = (List.range m).filterMap f := by
      rw [← List.take_append_drop m (List.range Q), List.filterMap_append, hpost_nil,
        List.append_nil, List.take_range, min_eq_left (by omega)]
    intro r hr; rw [hw_split]
    by_cases hrm : r < m
    · exact hflt_prefix m (by omega) hm_min r hrm
    · rw [hall_none m r (by omega) hr hm_spec.2]
      exact List.getElem?_eq_none ((List.length_filterMap_le _ _).trans (by simp; omega))

lemma zqek (base : Fin P.zqg → Bool)
    (t : ℕ) (ht0 : t < P.T)
    (h_step : ∀ g ∈ P.zq3w t ht0, g.2.1 (base ∘ g.2.2) = true)
    (cfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
    (hctrl_t : zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht0)) =
      (cfg.1, some cfg.2.1))
    (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      zq9 P.M.C (base ∘ P.zql t (Nat.le_of_lt ht0) k j hj) =
        (cfg.2.2 k)[j]?) :
    let cfg' := zqr P.M.zqb cfg
    zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht0) = (cfg'.1, some cfg'.2.1) ∧
    ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      zq9 P.M.C (base ∘ P.zql (t + 1) ht0 k j hj) = (cfg'.2.2 k)[j]? := by
  let hs_t := zq9 P.M.C (base ∘ P.zq4b t (Nat.le_of_lt ht0))
  have hctrl_sat : zq4s P.M (base ∘ P.zq3c t ht0) = true :=
    h_step ⟨2 * zq3 P.M + zq4 P.M, zq4s P.M, P.zq3c t ht0⟩
      (by simp [zq4r])
  rw [P.zq7d base t ht0, hctrl_t] at hctrl_sat
  dsimp only at hctrl_sat
  have hctrl_eq : zq25 P.M.zqb cfg.1 cfg.2.1 hs_t =
      zq25 P.M.zqb cfg.1 cfg.2.1 (zq5l P.M.zqb cfg.1 cfg.2.2) := by
    rcases hcfg1 : cfg.1 with _ | pc
    · rfl
    · have hhead_pc : ∀ k : Fin P.M.nK,
          (match P.M.zqb pc with
           | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs_t = (cfg.2.2 k)[0]?) else true
           | _ => true) = true := fun k ↦ by
        have hhd := h_step
          ⟨zq3 P.M + 2 * zq4 P.M, zq2o P.M k,
            P.zq2x t (Nat.le_of_lt ht0) k⟩
          (by simp only [zq4r, List.cons_append, List.mem_cons, List.mem_append,
                List.mem_map, List.mem_finRange, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
        dsimp only at hhd
        rw [P.zq78 base t (Nat.le_of_lt ht0) k,
          hctrl_t, hcfg1, hcell_t k 0 P.zqa5] at hhd
        exact hhd
      rw [zqcd, zqcd, zqcf]; dsimp only
      rcases hprog : P.M.zqb pc with
        ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  refine ⟨?_, fun k j hj ↦ ?_⟩
  · rcases hc1 : zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht0) with ⟨opc1, _ | v1⟩
    · rw [hc1] at hctrl_sat; cases hctrl_sat
    · rw [hc1] at hctrl_sat; dsimp only at hctrl_sat
      rcases of_decide_eq_true hctrl_sat with ⟨hopc1, hv1⟩
      rw [hctrl_eq] at hopc1 hv1
      rw [zqa7, hopc1, hv1]
  · have hcs := h_step
      ⟨zq3 P.M + 4 * zq4 P.M, zq22 P.M k (j == 0) (j + 1 == P.S),
        P.zq26 t ht0 k j hj⟩
      (by simp only [zq4r, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
    dsimp only at hcs
    rw [P.zq7e base t ht0 k j hj, hctrl_t] at hcs
    dsimp only at hcs
    rw [zqa7]; dsimp only
    rw [zqai P.M.zqb k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
    rcases hcfg1 : cfg.1 with _ | pc
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢
      rcases hprog : P.M.zqb pc with
        ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hj0 : j = 0
          · simpa [hj0] using hnx
          · have hnx' : zq9 P.M.C (base ∘ P.zql (t + 1) ht0 k j hj) =
                zq9 P.M.C
                  (base ∘ P.zql t (Nat.le_of_lt ht0) k (j - 1) (by omega)) := by
              simpa [hj0] using hnx
            simpa [hj0] using hnx'.trans (hcell_t k (j - 1) (by omega))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hjS : j + 1 = P.S
          · simpa [hjS] using hnx
          · have hjlt : j + 1 < P.S := by omega
            have hnx' : zq9 P.M.C (base ∘ P.zql (t + 1) ht0 k j hj) =
                zq9 P.M.C (base ∘ P.zql t (Nat.le_of_lt ht0) k
                  (if j + 1 < P.S then j + 1 else j) (by rw [if_pos hjlt]; exact hjlt)) := by
              simpa [hjS] using hnx
            simpa [hjS] using hnx'.trans ((hcell_t k (if j + 1 < P.S then j + 1 else j)
              (by rw [if_pos hjlt]; exact hjlt)).trans (by simp [hjlt]))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)

lemma zqdi (base : Fin P.zqg → Bool)
    (hg_mem : ∀ g ∈ P.zq4h, g.2.1 (base ∘ g.2.2) = true) :
    ∃ w : List Bool, w.length ≤ P.Q ∧
      let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.zq96, P.M.zqaw,
          fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
      let res := (zqr P.M.zqb)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.zq1 sym = true := by
  have h_initCtrl : zq3r P.M (base ∘ P.zq11 0 (Nat.zero_le _)) = true :=
    hg_mem ⟨zq3 P.M, zq3r P.M, P.zq11 0 (Nat.zero_le _)⟩
      (by simp [zq3l])
  have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
      (P.zq1p k j.1 j.2).2.1 (base ∘ (P.zq1p k j.1 j.2).2.2) = true :=
    fun k j ↦ hg_mem _ (by
      simp only [zq3l, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
  have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
      (P.zq4c r hr).2.1 (base ∘ (P.zq4c r hr).2.2) = true :=
    fun r hr ↦ hg_mem _ (by
      have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ List.finRange (P.Q - 1) := List.mem_finRange _
      simp only [zq3l, List.mem_append, List.mem_pmap]
      exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
  have h_step : ∀ (t : Fin P.T) (g : zq56 P.zqg), g ∈ P.zq3w t.1 t.2 →
      g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦
    hg_mem _ (by
      simp only [zq3l, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨t, hg⟩))
  have h_acc : zq3y P.M P.zq1
      (base ∘ zq27 (P.zq11 P.T le_rfl)
        (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)) = true :=
    hg_mem ⟨zq3 P.M + zq4 P.M, zq3y P.M P.zq1,
      zq27 (P.zq11 P.T le_rfl) (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)⟩
      (by simp [zq3l])
  let witOpt (r : ℕ) : Option Bool :=
    if hr : r < P.Q then
      match zq9 P.M.C
          (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r)
            (by have := P.hS; omega)) with
      | none => none
      | some c => some (decide (c = P.inR true))
    else none
  let w : List Bool := (List.range P.Q).filterMap witOpt
  have hw_len : w.length ≤ P.Q := (List.length_filterMap_le _ _).trans (by simp)
  have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
    intro r hr h0
    have hwb := h_wblank r hr
    rw [zq7x] at hwb; dsimp only at hwb
    rw [P.zq60] at hwb
    dsimp only [witOpt] at h0 ⊢
    rw [dif_pos (by omega : r < P.Q)] at h0
    rw [dif_pos hr]
    rcases hcell0 : zq9 P.M.C
        (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r)
          (by have := P.hS; omega)) with _ | _
    · rw [hcell0] at hwb
      rw [of_decide_eq_true hwb]
    · rw [hcell0] at h0; cases h0
  have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.zqz.length + r < P.S),
      (w.map P.inR)[r]? =
        zq9 P.M.C (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          (P.zqz.length + r) hj) := by
    intro r hr hj
    rw [List.getElem?_map, zqaf witOpt hwit_mono r hr]
    have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.zqz.length + r, hj⟩
    rw [zq4e] at hwc; dsimp only at hwc
    rw [if_pos rfl, dif_neg (by omega), if_pos (by omega)] at hwc
    dsimp only at hwc; rw [zq9n] at hwc
    dsimp only [witOpt]; rw [dif_pos hr]
    rcases hcell : zq9 P.M.C
        (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r) hj) with _ | c
    · rfl
    · rw [hcell] at hwc
      rcases of_decide_eq_true hwc with rfl | rfl
      · simp [P.zqe0.ne Bool.false_ne_true]
      · simp
  let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.zq96, P.M.zqaw,
      fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
  have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
      let cfg := (zqr P.M.zqb)^[t] initCfg
      zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t ht) = (cfg.1, some cfg.2.1) ∧
      ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
        zq9 P.M.C (base ∘ P.zql t ht k j hj) = (cfg.2.2 k)[j]? := by
    intro t; induction t with
    | zero =>
      intro ht0
      rw [zqat] at h_initCtrl
      refine ⟨of_decide_eq_true h_initCtrl, fun k j hj ↦ ?_⟩
      have hic := h_initCell k ⟨j, hj⟩
      rw [zq4e] at hic; dsimp only [initCfg, Function.iterate_zero_apply] at hic ⊢
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [if_pos rfl] at hic ⊢
        by_cases h1 : j < P.zqz.length
        · rw [dif_pos h1] at hic; dsimp only at hic; rw [zq54] at hic
          rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
          exact of_decide_eq_true hic
        · rw [dif_neg h1] at hic
          by_cases h2 : j < P.zqz.length + P.Q
          · rw [List.getElem?_append_right (by omega)]
            have hr : j - P.zqz.length < P.Q := by omega
            have hjeq : P.zqz.length + (j - P.zqz.length) = j := by omega
            have hw' := hwit_cell (j - P.zqz.length) hr (by omega)
            have hwires : P.zql 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
                (P.zqz.length + (j - P.zqz.length)) (by omega) =
                P.zql 0 ht0 (P.M.eK tm.k₀) j hj := by
              funext i; exact Fin.ext (by simp [zqgy, hjeq])
            rw [hwires] at hw'
            exact hw'.symm
          · rw [if_neg h2] at hic; dsimp only at hic; rw [zq54] at hic
            rw [List.getElem?_eq_none (by simp; omega)]
            exact of_decide_eq_true hic
      · rw [if_neg hk] at hic ⊢; dsimp only at hic; rw [zq54] at hic
        simp only [List.getElem?_nil]
        exact of_decide_eq_true hic
    | succ t ih =>
      intro ht
      obtain ⟨hctrl_t, hcell_t⟩ := ih (Nat.le_of_lt ht)
      have hlen_t : ∀ k : Fin P.M.nK, (((zqr P.M.zqb)^[t] initCfg).2.2 k).length < P.S :=
        fun k ↦ by
          have h1 := zq8g P.M.zqb initCfg t k
          have h0 : (initCfg.2.2 k).length ≤ P.zqz.length + P.Q := by
            dsimp only [initCfg]; split_ifs <;> simp; omega
          have := P.hS; omega
      simpa only [Function.iterate_succ_apply'] using
        P.zqek base t ht (h_step ⟨t, ht⟩)
          ((zqr P.M.zqb)^[t] initCfg) hlen_t hctrl_t hcell_t
  obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
  refine ⟨w, hw_len, ?_⟩
  rw [P.zq7b, hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.zqa5] at h_acc
  dsimp only at h_acc ⊢
  rcases hres1 : ((zqr P.M.zqb)^[P.T] initCfg).1 with _ | _
  · rw [hres1] at h_acc
    rcases hhd : (((zqr P.M.zqb)^[P.T] initCfg).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
    · rw [hhd] at h_acc; cases h_acc
    · rw [hhd] at h_acc
      exact ⟨rfl, sym, by rwa [List.head?_eq_getElem?], h_acc⟩
  · rw [hres1] at h_acc; cases h_acc

def zq4z
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : ℕ) : Bool :=
  let t := u / P.zqq
  let r := u % P.zqq
  let cfg := cfgAt t
  if hr1 : r < zq3 P.M then
    zq53 P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r, hr1⟩
  else if hr2 : r < zq3 P.M + zq4 P.M then
    zq35 P.M.C (zq5l P.M.zqb cfg.1 cfg.2.2)
      ⟨r - zq3 P.M, by rw [zqdy] at hr2; omega⟩
  else
    let rem := r - (zq3 P.M + zq4 P.M)
    let kj := rem / zq4 P.M
    let b := rem % zq4 P.M
    let k := kj / P.S
    let j := kj % P.S
    if hk : k < P.M.nK then
      zq35 P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?) ⟨b, Nat.mod_lt _ (zqcq _)⟩
    else false

def zq8o
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : Fin P.zqg) : Bool :=
  P.zq4z cfgAt u.1

lemma zqc8 : 0 < P.zqq := by
  have := zqcq (P.M.C + 1)
  rw [zq8t, zqdy]
  omega

lemma zq3o
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.zq8o cfgAt ∘ P.zq11 t ht =
      zq53 P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 := by
  funext i
  have hi_rs : i.1 < P.zqq := by have := i.2; rw [zq8t]; omega
  change P.zq4z cfgAt (t * P.zqq + i.1) = _
  dsimp only [zq4z]
  have hdiv : (t * P.zqq + i.1) / P.zqq = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.zqc8, Nat.div_eq_of_lt hi_rs, Nat.add_zero]
  have hmod : (t * P.zqq + i.1) % P.zqq = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, i.2, ↓reduceDIte]

lemma zq9l
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.zq8o cfgAt ∘ P.zq4b t ht =
      zq35 P.M.C (zq5l P.M.zqb (cfgAt t).1 (cfgAt t).2.2) := by
  funext i
  have hi_rs : zq3 P.M + i.1 < P.zqq := by have := i.2; rw [zq8t]; omega
  change P.zq4z cfgAt (t * P.zqq + zq3 P.M + i.1) = _
  dsimp only [zq4z]
  have hdiv : (t * P.zqq + zq3 P.M + i.1) / P.zqq = t := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div P.zqc8, Nat.div_eq_of_lt hi_rs,
      Nat.add_zero]
  have hmod : (t * P.zqq + zq3 P.M + i.1) % P.zqq = zq3 P.M + i.1 := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, show ¬ (zq3 P.M + i.1 < zq3 P.M) by omega,
    Nat.add_lt_add_left i.2 (zq3 P.M), ↓reduceDIte]
  exact congrArg (zq35 P.M.C _) (Fin.ext (by simp))

lemma zq1a
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.zq8o cfgAt ∘ P.zql t ht k j hj =
      zq35 P.M.C (((cfgAt t).2.2 k)[j]?) := by
  funext i
  have hkj : k.1 * P.S + j < P.M.nK * P.S := by
    calc k.1 * P.S + j < k.1 * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k.1 + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ k.2
  have hkjb : (k.1 * P.S + j) * zq4 P.M + i.1 < P.M.nK * P.S * zq4 P.M := by
    calc (k.1 * P.S + j) * zq4 P.M + i.1
        < (k.1 * P.S + j) * zq4 P.M + zq4 P.M := Nat.add_lt_add_left i.2 _
      _ = (k.1 * P.S + j + 1) * zq4 P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * zq4 P.M := Nat.mul_le_mul_right _ hkj
  let off := zq3 P.M + zq4 P.M + ((k.1 * P.S + j) * zq4 P.M + i.1)
  have hoff_rs : off < P.zqq := by dsimp only [off]; rw [zq8t]; omega
  change P.zq4z cfgAt
    (t * P.zqq + zq3 P.M + zq4 P.M + (k.1 * P.S + j) * zq4 P.M + i.1) = _
  have hval : t * P.zqq + zq3 P.M + zq4 P.M +
      (k.1 * P.S + j) * zq4 P.M + i.1 = t * P.zqq + off := by dsimp only [off]; omega
  rw [hval]
  dsimp only [zq4z]
  have hdiv : (t * P.zqq + off) / P.zqq = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.zqc8, Nat.div_eq_of_lt hoff_rs, Nat.add_zero]
  have hmod : (t * P.zqq + off) % P.zqq = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_rs]
  have hrem : off - (zq3 P.M + zq4 P.M) = (k.1 * P.S + j) * zq4 P.M + i.1 := by
    dsimp only [off]; omega
  have hbSym_pos : 0 < zq4 P.M := zqcq _
  have hdiv1 : ((k.1 * P.S + j) * zq4 P.M + i.1) / zq4 P.M = k.1 * P.S + j := by
    rw [Nat.mul_comm _ (zq4 P.M), Nat.mul_add_div hbSym_pos, Nat.div_eq_of_lt i.2,
      Nat.add_zero]
  have hmod1 : ((k.1 * P.S + j) * zq4 P.M + i.1) % zq4 P.M = i.1 := by
    rw [Nat.mul_comm _ (zq4 P.M), Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have hdiv2 : (k.1 * P.S + j) / P.S = k.1 := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_div P.zqa5, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod2 : (k.1 * P.S + j) % P.S = j := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hk_eq : (⟨k.1, k.2⟩ : Fin P.M.nK) = k := Fin.ext rfl
  simp only [hdiv, hmod, show ¬ (off < zq3 P.M) by dsimp only [off]; omega,
    show ¬ (off < zq3 P.M + zq4 P.M) by dsimp only [off]; omega, ↓reduceDIte,
    hrem, hdiv1, hmod1, hdiv2, hmod2, k.2, hk_eq]

lemma zqde (w : List Bool) (hw_len : w.length ≤ P.Q)
    (t : Fin P.T) (g : zq56 P.zqg) (hg : g ∈ P.zq3w t.1 t.2) :
    let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.zq96, P.M.zqaw,
        fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
    let cfgAt := fun s ↦ (zqr P.M.zqb)^[s] initCfg
    g.2.1 (P.zq8o cfgAt ∘ g.2.2) = true := by
  intro initCfg cfgAt
  simp only [zq4r, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_flatMap] at hg
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
  · dsimp only
    rw [P.zq7d, P.zq3o, P.zq9l,
      P.zq3o, zq2f, zqk,
      zq2f]
    have hstep : cfgAt (t.1 + 1) = zqr P.M.zqb (cfgAt t.1) :=
      Function.iterate_succ_apply' _ t.1 initCfg
    rw [hstep, zqa7]; simp
  · dsimp only
    rw [P.zq78, P.zq3o, P.zq9l,
      P.zq1a, zq2f, zqk,
      zqk, zqcf]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · rfl
    · dsimp only
      rcases P.M.zqb pc with ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  · dsimp only
    rw [P.zq7e, P.zq3o, P.zq1a,
      P.zq1a, P.zq1a, P.zq1a,
      zq2f, zqk,
      zqk, zqk,
      zqk]
    have hlen_t : ((cfgAt t.1).2.2 k).length < P.S := by
      dsimp only [cfgAt]
      have h1 := zq8g P.M.zqb initCfg t.1 k
      have h0 : (initCfg.2.2 k).length ≤ P.zqz.length + P.Q := by
        dsimp only [initCfg]; split_ifs <;> simp; omega
      have := P.hS; have := t.2; omega
    have hstep : (cfgAt (t.1 + 1)).2.2 k =
        zq2e P.M.zqb k (cfgAt t.1).1 (cfgAt t.1).2.1 ((cfgAt t.1).2.2 k) := by
      dsimp only [cfgAt]
      rw [Function.iterate_succ_apply', zqa7]
    rw [hstep, zqai P.M.zqb k (cfgAt t.1).1 (cfgAt t.1).2.1
      ((cfgAt t.1).2.2 k) hlen_t j.1 j.2]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · simp
    · dsimp only
      rcases P.M.zqb pc with ⟨k', _, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · by_cases hk' : k' = k <;> by_cases hj0 : j.1 = 0 <;> simp [hk', hj0]
      · simp
      · by_cases hk' : k' = k
        · by_cases hjS : j.1 + 1 = P.S
          · simp [hk', hjS]
          · have hjlt : j.1 + 1 < P.S := by omega
            simp [hk', hjS, hjlt]
        · simp [hk']
      · simp
      · simp
      · simp
      · simp

theorem zqa0 :
    P.zq7o.IsSatisfiable ↔
      ∃ w : List Bool, w.length ≤ P.Q ∧
        let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
          (some P.M.zq96, P.M.zqaw,
            fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
        let res := (zqr P.M.zqb)^[P.T] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
          P.zq1 sym = true := by
  rw [zqbd, zqaa]
  refine ⟨fun ⟨base, hbase⟩ ↦ P.zqdi base hbase, ?_⟩
  rintro ⟨w, hw_len, hpc_T, sym, hhead_T, hacc_sym⟩
  let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.zq96, P.M.zqaw,
      fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
  let cfgAt (t : ℕ) := (zqr P.M.zqb)^[t] initCfg
  refine ⟨P.zq8o cfgAt, fun g hg ↦ ?_⟩
  simp only [zq3l, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · dsimp only; rw [zqat]
    rw [P.zq3o cfgAt 0 (Nat.zero_le _), zq2f]
    simp [cfgAt, initCfg]
  · rw [zq4e]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      have hstk0 : (cfgAt 0).2.2 k = P.zqz ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
      by_cases hj_in : j.1 < P.zqz.length
      · rw [dif_pos hj_in]; dsimp only; rw [zq54]
        rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
          zqk, hstk0,
          List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in]
        simp
      · rw [dif_neg hj_in]
        by_cases hj_w : j.1 < P.zqz.length + P.Q
        · rw [if_pos hj_w]; dsimp only; rw [zq9n]
          rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            zqk, hstk0,
            List.getElem?_append_right (by omega), List.getElem?_map]
          rcases w[j.1 - P.zqz.length]? with _ | (_ | _) <;> simp
        · rw [if_neg hj_w]; dsimp only; rw [zq54]
          rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            zqk, hstk0, List.getElem?_eq_none (by simp; omega)]
          simp
    · rw [if_neg hk]; dsimp only; rw [zq54]
      rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
        zqk]
      simp [cfgAt, initCfg, hk]
  · rw [zq7x]; dsimp only
    rw [P.zq60, P.zq1a,
      P.zq1a, zqk,
      zqk]
    have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.zqz ++ w.map P.inR := by
      simp [cfgAt, initCfg]
    rw [hstk0]
    rcases hprev : (P.zqz ++ w.map P.inR)[P.zqz.length + r.1]? with _ | _
    · have hlen_le := List.getElem?_eq_none_iff.mp hprev
      have hnext : (P.zqz ++ w.map P.inR)[P.zqz.length + (r.1 + 1)]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnext]; rfl
    · rfl
  · exact P.zqde w hw_len t g hg
  · dsimp only
    rw [P.zq7b, P.zq3o, P.zq1a,
      zq2f, zqk]
    rw [List.head?_eq_getElem?] at hhead_T
    dsimp only [cfgAt]
    rw [hpc_T, hhead_T]; exact hacc_sym

end zqc

end Computability

end

end PLM50

section PLM51

section

namespace Computability

open Turing

lemma zq3f {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
    (f : α × ℕ → List β) :
    ((L₁ ++ L₂).zipIdx k).flatMap f =
      (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
  rw [List.zipIdx_append, List.flatMap_append]

lemma zqfc {α : Type*} (g : ℕ → α) (m s k : ℕ) :
    (((List.range m).map (fun i ↦ g (s + i))).zipIdx k) =
      (List.range m).map (fun i ↦ (g (s + i), k + i)) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp

lemma zq91 {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
    (hmem : ∀ i ∈ List.range n, i < n) (k : ℕ) (F : α × ℕ → List β)
    (G : ℕ → List β) (hFG : ∀ (i : ℕ) (hi : i < n), F (f i hi, k + i) = G i) :
    (((List.range n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  cases n with
  | zero => rfl
  | succ m =>
    let fTot (i : ℕ) : α :=
      if hi : i < m + 1 then f i hi else f 0 (Nat.zero_lt_succ m)
    have hpmap : (List.range (m + 1)).pmap f hmem =
        (List.range (m + 1)).map (fun i ↦ fTot (0 + i)) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < m + 1 := by simpa using h1
      simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, Nat.zero_add,
        fTot, dif_pos hi]
    rw [hpmap, zqfc fTot (m + 1) 0 k, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < m + 1 := List.mem_range.mp hi
    simp only [Nat.zero_add, fTot, dif_pos hi']
    exact hFG i hi'

lemma zq4p {α β : Type*} {n : ℕ} (f : Fin n → α)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
    (((List.finRange n).map f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).map f =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact zq91 (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG

lemma zqbf {α β : Type*} {n : ℕ} {P : Fin n → Prop}
    (f : (r : Fin n) → P r → α) (hmem : ∀ r ∈ List.finRange n, P r)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)), k + i) =
      G i) :
    (((List.finRange n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).pmap f hmem =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)))
        (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact zq91 _ _ k F G hFG

lemma zq4k {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F =
      (List.finRange n).flatMap fun t ↦ ((f t).zipIdx (k + t.1 * c)).flatMap F := by
  have hgen : ∀ (L : List (Fin n)) (k₀ : ℕ),
      ((L.flatMap f).zipIdx k₀).flatMap F =
        (L.zipIdx 0).flatMap fun p ↦ ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k₀
      rw [List.flatMap_cons, zq3f, hlen x, ih (k₀ + c),
        List.zipIdx_cons, List.flatMap_cons, Nat.zero_mul, Nat.add_zero]
      congr 1
      have hshift : ∀ (xs' : List (Fin n)) (m : ℕ),
          ((xs'.zipIdx (m + 1)).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F) =
          ((xs'.zipIdx m).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + c + p.2 * c)).flatMap F) := by
        intro xs'; induction xs' with
        | nil => intro _; rfl
        | cons _ ys ihy =>
          intro m
          simp only [List.zipIdx_cons, List.flatMap_cons, ihy (m + 1)]
          have : k₀ + (m + 1) * c = k₀ + c + m * c := by rw [Nat.add_one_mul]; omega
          rw [this]
      exact (hshift xs 0).symm
  rw [hgen (List.finRange n) k]
  have hfin : (List.finRange n).zipIdx 0 = (List.finRange n).map fun t ↦ (t, t.1) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hfin, List.flatMap_map]

lemma zqa1 {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  rw [zq4k f hlen k F, List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun t h1 _ ↦ by
    have ht : t < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact hG t ht

lemma zq3q {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
    omega

def zq17 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) : zqc tm where
  M := M
  inR := inR
  zqe0 := hinR
  zq1 := zq1
  zqz := (ea x).map inL
  Q := q.eval (ea x).length
  T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length)
  S := (ea x).length + q.eval (ea x).length +
    M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
  hS := by simp only [List.length_map]; exact le_rfl

@[simp] lemma zq5t {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).M = M := rfl

@[simp] lemma zqh5 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).inR = inR := rfl

@[simp] lemma zqf4 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).zq1 = zq1 := rfl

@[simp] lemma zq86 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).zqz = (ea x).map inL := rfl

@[simp] lemma zqhj {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).Q = q.eval (ea x).length := rfl

@[simp] lemma zqhi {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).T =
      M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) := rfl

@[simp] lemma zqhk {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).S =
      (ea x).length + q.eval (ea x).length +
        M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1 := rfl

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma zqfr [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zqg3 [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zqh [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

lemma zqw {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp zq33

lemma zq1y {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp zq1u

lemma psub' {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp zq31

lemma zqim {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp zq49

lemma zqio {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

lemma zqd0 {f g : α → List Bool} (hf : zq0 ea id f)
    (hg : zq0 ea id g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

noncomputable def zq1f {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    List (zq34 arity) :=
  (zqd R).1

lemma zqed {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    zq1f R = (zqd R).1 := rfl

lemma zq6o [Finite αΓ] {arity : ℕ} (R : (Fin arity → Bool) → Bool)
    (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, zq0 ea zq2 (wires i))
    (ha : zq0 ea zq2 auxBase) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 (zq1f R) (fun i ↦ wires i x) (auxBase x)) :=
  zqa3 (zq1f R) wires auxBase hw ha

lemma zqbs [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, zq0 ea (id : List Bool → List Bool) (f k)) →
      zq0 ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
  | 0, _, _ => zqh []
  | _ + 1, f, hf =>
    (zqd0 (hf 0) (zqbs (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

def zqay {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    (r : ℕ) → r ≤ C → α → List Bool
  | 0, _, _ => []
  | r + 1, hr, x =>
    if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else zqay pred branch r (Nat.le_of_lt hr) x

lemma zqe1 {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
      c.1 < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
      zqay pred branch r hr x = branch c x
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | r + 1, hr, x, c, hc, hpred => by
    dsimp only [zqay]; rw [hpred ⟨r, hr⟩]
    by_cases hcr : c = ⟨r, hr⟩
    · subst hcr; simp
    · have hne : c.1 ≠ r := fun hv ↦ hcr (Fin.ext hv)
      rw [if_neg (by simp [hcr])]
      exact zqe1 pred branch r (Nat.le_of_lt hr) x c (by omega) hpred

lemma zqf3 [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
    (branch : Fin C → α → List Bool)
    (hpred : ∀ c, zq0 ea encodeBool (pred c))
    (hbr : ∀ c, zq0 ea (id : List Bool → List Bool) (branch c)) :
    ∀ (r : ℕ) (hr : r ≤ C),
      zq0 ea (id : List Bool → List Bool) (zqay pred branch r hr)
  | 0, _ => zqh []
  | r + 1, hr =>
    zq0.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
      (zqf3 pred branch hpred hbr r (Nat.le_of_lt hr))

end LocalCombinators

section TableauPolyTime

lemma zqck {tm : FinTM2} (P : zqc tm) :
    P.zq4h.length =
      1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 1 := by
  have hcell : ∀ k : Fin P.M.nK,
      ((List.finRange P.S).map fun j ↦ P.zq1p k j.1 j.2).length = P.S := by simp
  have hstep : ∀ t : Fin P.T, (P.zq3w t.1 t.2).length = 1 + P.M.nK + P.M.nK * P.S := by
    intro t
    rw [zqc.zq4r, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      zq3q _ _ P.S (fun _ _ ↦ by simp), List.length_finRange]
    omega
  rw [zqc.zq3l, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_singleton, List.length_singleton,
    zq3q _ _ P.S (fun k _ ↦ hcell k), List.length_finRange,
    List.length_pmap, List.length_finRange,
    zq3q _ _ (1 + P.M.nK + P.M.nK * P.S) (fun t _ ↦ hstep t),
    List.length_finRange]

noncomputable def zq37 {N₀ : ℕ} (B : ℕ) (p : zq56 N₀ × ℕ) : List Bool :=
  zq14 (zq1f p.1.2.1) (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)

variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
  (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
  (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
  (q pTime : Polynomial ℕ)

abbrev vP (x : α) : zqc tm :=
  zq17 ea M inL inR hinR zq1 q pTime x

lemma zq8p :
    zq0 ea zq2 (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).Q) :=
  zq66 ea q

lemma zqa8 :
    zq0 ea zq2 (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).T) :=
  (zq1y (zqh M.maxDepth)
    (zq66 ea (pTime.comp (Polynomial.X + q)))).of_eq fun x ↦ by
      simp [vP, Polynomial.eval_comp]

lemma zq8q :
    zq0 ea zq2 (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).S) :=
  zqw (zqw (zqw (zq1b ea)
    (zq8p ea M inL inR hinR zq1 q pTime))
    (zqa8 ea M inL inR hinR zq1 q pTime)) (zqh 1)

lemma zq67 :
    zq0 ea zq2
      (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).zqq) :=
  (zqw (zqh (zq3 M + zq4 M))
    (zq1y (zq1y (zqh M.nK) (zq8q ea M inL inR hinR zq1 q pTime))
      (zqh (zq4 M)))).of_eq fun x ↦ by
        rw [zqc.zq8t]; simp [vP]

lemma zq5s :
    zq0 ea zq2
      (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).zqg) :=
  (zq1y (zqw (zqa8 ea M inL inR hinR zq1 q pTime) (zqh 1))
    (zq67 ea M inL inR hinR zq1 q pTime)).of_eq fun x ↦ by
      rw [zqc.zqfw]

lemma zqds {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : j < P.zqz.length) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq1h P.M (some (P.zqz[j]'hj1)),
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_pos hk, dif_pos hj1]

lemma zqdl {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.zqz.length)
    (hj2 : j < P.zqz.length + P.Q) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq41 P.M P.inR,
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_pos hj2]

lemma zqcj {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.zqz.length)
    (hj2 : ¬ j < P.zqz.length + P.Q) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq1h P.M none,
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_neg hj2]

lemma zqci {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq1h P.M none,
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_neg hk]

lemma zqfx :
    zq0 ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
          (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2).zipIdx 1).flatMap
        (zq37 (zq1c M inR zq1))) := by
  let B := zq1c M inR zq1
  have hn : zq0 ea zq2 (fun x ↦ (ea x).length) :=
    zq1b ea
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  refine (zqbs (m := M.nK)
    (fun k x ↦ (((List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2).zipIdx
      (1 + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S)).flatMap (zq37 B))
    fun k ↦ ?_).of_eq fun x ↦
    (zq4k (n := M.nK)
      (c := (vP ea M inL inR hinR zq1 q pTime x).S)
      (fun k : Fin M.nK ↦ (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2)
      (fun _ ↦ by rw [List.length_map, List.length_finRange]) 1 (zq37 B)).symm
  let eaJ := zq6 ea zq2
  have hx : zq0 eaJ ea Prod.fst := zqfr
  have hj : zq0 eaJ zq2 Prod.snd := zqg3
  let cellWire (p : α × ℕ) (i : Fin (zq4 M)) : ℕ :=
    (vP ea M inL inR hinR zq1 q pTime p.1).zq3e 0 k.1 p.2 i.1
  have hwCell (i : Fin (zq4 M)) :
      zq0 eaJ zq2 (fun p : α × ℕ ↦ cellWire p i) :=
    (zqw (zqh (zq3 M + zq4 M))
      (zqw (zq1y (zqw (zq1y (zqh k.1) (hx.comp hS)) hj)
        (zqh (zq4 M))) (zqh i.1))).of_eq fun ⟨x, j⟩ ↦ by
          dsimp only [cellWire]
          rw [zqc.zqa4]; simp [vP]; omega
  let auxSlot (p : α × ℕ) : ℕ :=
    (vP ea M inL inR hinR zq1 q pTime p.1).zqg +
      (1 + k.1 * (vP ea M inL inR hinR zq1 q pTime p.1).S + p.2) * B
  have haux : zq0 eaJ zq2 auxSlot :=
    zqw (hx.comp hN0)
      (zq1y (zqw (zqw (zqh 1) (zq1y (zqh k.1) (hx.comp hS))) hj) (zqh B))
  have hNone := zq6o (zq1h M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hWit := zq6o (zq41 M inR) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hInputSym : zq0 eaJ (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        zqay (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
          (fun c q0 ↦ zq14 (zq1f (zq1h M (some c)))
            (fun i ↦ cellWire q0 i) (auxSlot q0))
          M.C le_rfl p) := by
    refine zqf3 _ _ (fun c ↦ ?_)
      (fun c ↦ zq6o (zq1h M (some c)) (fun i p ↦ cellWire p i) auxSlot hwCell
        haux) M.C le_rfl
    have hmap : zq0 ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
      ((zq12 (id : List αΓ → List αΓ)).comp
        (zq5e (fun a : αΓ ↦ decide (inL a = c)))).zq8m fun _ ↦ rfl
    exact ((hx.comp hmap).prodMk hj).comp zq5i
  have hBody := zq0.ite (zqh (decide (k = M.eK tm.k₀)))
    (zq0.ite (zqim hj (hx.comp hn)) hInputSym
      (zq0.ite (zqim hj (zqw (hx.comp hn) (hx.comp hQ))) hWit hNone))
    hNone
  refine (hS.zq7t hBody).of_eq fun x ↦ ?_
  symm
  refine zq4p
    (fun j : Fin (vP ea M inL inR hinR zq1 q pTime x).S ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2)
    (1 + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S) (zq37 B) _ fun j hj_lt ↦ ?_
  let P := vP ea M inL inR hinR zq1 q pTime x
  let kP : Fin P.M.nK := ⟨k.1, k.2⟩
  change zq37 B (P.zq1p kP j hj_lt, _) = _
  by_cases hk : k = M.eK tm.k₀
  · have hk' : kP = P.M.eK tm.k₀ := hk
    by_cases hj1 : j < (ea x).length
    · have hj1' : j < P.zqz.length := by simp [P, vP, hj1]
      rw [zqds P kP j hj_lt hk' hj1']
      dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
      rw [if_pos (decide_eq_true hk), if_pos (decide_eq_true hj1)]
      symm
      refine (zqe1 _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).2
        fun c' ↦ ?_).trans ?_
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, eq_comm]
      · have hsym : P.zqz[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
        rw [hsym]
        exact congrArg (fun w ↦ zq14 _ w _)
          (funext fun i ↦ (zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i).symm)
    · have hj1' : ¬ (j < P.zqz.length) := by simp [P, vP, hj1]
      by_cases hj2 : j < (ea x).length + q.eval (ea x).length
      · have hj2' : j < P.zqz.length + P.Q := by simp [P, vP, hj2]
        rw [zqdl P kP j hj_lt hk' hj1' hj2']
        dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_pos hd2]
        exact congrArg (fun w ↦ zq14 _ w _)
          (funext fun i ↦ zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i)
      · have hj2' : ¬ (j < P.zqz.length + P.Q) := by simp [P, vP, hj2]
        rw [zqcj P kP j hj_lt hk' hj1' hj2']
        dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_neg hnd2]
        exact congrArg (fun w ↦ zq14 _ w _)
          (funext fun i ↦ zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i)
  · have hk' : kP ≠ P.M.eK tm.k₀ := hk
    rw [zqci P kP j hj_lt hk']
    dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
    have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
    rw [if_neg hnd]
    exact congrArg (fun w ↦ zq14 _ w _)
      (funext fun i ↦ zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i)

def zq23 (x : α) : ℕ :=
  1 + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S +
    ((vP ea M inL inR hinR zq1 q pTime x).Q - 1)

def zq6a (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
    (i : Fin (zq3 M + 4 * zq4 M)) : ℕ :=
  let P := vP ea M inL inR hinR zq1 q pTime q0.1.1
  let t := q0.1.2; let j := q0.2
  let jRight := if decide (j + 1 < P.S) then j + 1 else j
  if i.1 < zq3 M then P.zq5x t i.1
  else if i.1 < zq3 M + zq4 M then P.zq3e t k.1 (j - 1) (i.1 - zq3 M)
  else if i.1 < zq3 M + 2 * zq4 M then
    P.zq3e t k.1 j (i.1 - (zq3 M + zq4 M))
  else if i.1 < zq3 M + 3 * zq4 M then
    P.zq3e t k.1 jRight (i.1 - (zq3 M + 2 * zq4 M))
  else P.zq3e (t + 1) k.1 j (i.1 - (zq3 M + 3 * zq4 M))

noncomputable def zq93 (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
  let P := vP ea M inL inR hinR zq1 q pTime p.1
  let aux := P.zqg +
    (zq23 ea M inL inR hinR zq1 q pTime p.1 +
      p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.1 * P.S + j) *
      zq1c M inR zq1
  let w := fun i ↦ zq6a ea M inL inR hinR zq1 q pTime k (p, j) i
  if decide (j = 0) then
    if decide (j + 1 = P.S) then
      zq14 (zq1f (zq22 M k true true)) w aux
    else zq14 (zq1f (zq22 M k true false)) w aux
  else
    if decide (j + 1 = P.S) then
      zq14 (zq1f (zq22 M k false true)) w aux
    else zq14 (zq1f (zq22 M k false false)) w aux

lemma zqdg :
    zq0 (zq6 ea zq2) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        (List.range (vP ea M inL inR hinR zq1 q pTime p.1).S).flatMap fun j ↦
          zq93 ea M inL inR hinR zq1 q pTime k p j) := by
  let B := zq1c M inR zq1
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hRS := zq67 ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  have hs3 : zq0 ea zq2
      (zq23 ea M inL inR hinR zq1 q pTime) :=
    zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS)) (psub' hQ (zqh 1))
  have hStepLen : zq0 ea zq2
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) :=
    zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)
  let eaT := zq6 ea zq2
  have hxT : zq0 eaT ea Prod.fst := zqfr
  have htT : zq0 eaT zq2 Prod.snd := zqg3
  have hSP : zq0 eaT zq2
      (fun p : α × ℕ ↦ (vP ea M inL inR hinR zq1 q pTime p.1).S) :=
    (hxT.comp hS).of_eq fun _ ↦ rfl
  have hSlotT : zq0 eaT zq2
      (fun p : α × ℕ ↦ zq23 ea M inL inR hinR zq1 q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S)) :=
    zqw (hxT.comp hs3) (zq1y htT (hxT.comp hStepLen))
  let eaTJ := zq6 eaT zq2
  refine zqbs _ fun k ↦ ?_
  have hCellBody : zq0 eaTJ (id : List Bool → List Bool)
      (fun q0 : (α × ℕ) × ℕ ↦
        zq93 ea M inL inR hinR zq1 q pTime k q0.1 q0.2) := by
    have hp : zq0 eaTJ eaT Prod.fst := zqfr
    have hj : zq0 eaTJ zq2 Prod.snd := zqg3
    have hx' : zq0 eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
    have ht' : zq0 eaTJ zq2 (fun q0 ↦ q0.1.2) := hp.comp htT
    have hS' : zq0 eaTJ zq2
        (fun q0 ↦ (vP ea M inL inR hinR zq1 q pTime q0.1.1).S) := hx'.comp hS
    have hRS' : zq0 eaTJ zq2
        (fun q0 ↦ (vP ea M inL inR hinR zq1 q pTime q0.1.1).zqq) := hx'.comp hRS
    have hjR : zq0 eaTJ zq2
        (fun q0 : (α × ℕ) × ℕ ↦
          if decide (q0.2 + 1 < (vP ea M inL inR hinR zq1 q pTime q0.1.1).S) then q0.2 + 1
          else q0.2) :=
      zq0.ite (zqim (zqw hj (zqh 1)) hS') (zqw hj (zqh 1)) hj
    have hw (i : Fin (zq3 M + 4 * zq4 M)) :
        zq0 eaTJ zq2
          (fun q0 ↦ zq6a ea M inL inR hinR zq1 q pTime k q0 i) := by
      dsimp only [zq6a]
      have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
          (htF : zq0 eaTJ zq2 tF)
          (hjF : zq0 eaTJ zq2 jF) (b : ℕ) :
          zq0 eaTJ zq2
            (fun q0 ↦
              (vP ea M inL inR hinR zq1 q pTime q0.1.1).zq3e (tF q0) k.1 (jF q0) b) :=
        (zqw (zqw (zq1y htF hRS') (zqh (zq3 M + zq4 M)))
          (zqw (zq1y (zqw (zq1y (zqh k.1) hS') hjF) (zqh (zq4 M)))
            (zqh b))).of_eq fun _ ↦ by
              rw [zqc.zqa4]
              dsimp only [vP, zq17]
              omega
      split_ifs
      · exact (zqw (zq1y ht' hRS') (zqh i.1)).of_eq fun _ ↦ by
          rw [zqc.zq8u]
      · exact mkCell _ _ ht' (psub' hj (zqh 1)) _
      · exact mkCell _ _ ht' hj _
      · exact mkCell _ _ ht' hjR _
      · exact mkCell _ _ (zqw ht' (zqh 1)) hj _
    have haux : zq0 eaTJ zq2
        (fun q0 : (α × ℕ) × ℕ ↦
          (vP ea M inL inR hinR zq1 q pTime q0.1.1).zqg +
            (zq23 ea M inL inR hinR zq1 q pTime q0.1.1 +
              q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime q0.1.1).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR zq1 q pTime q0.1.1).S + q0.2) * B) :=
      zqw (hx'.comp hN0)
        (zq1y (zqw (zqw (zqw (zqw (hp.comp hSlotT) (zqh 1)) (zqh M.nK))
          (zq1y (zqh k.1) hS')) hj) (zqh B))
    let encG (z l : Bool) :=
      zq6o (zq22 M k z l)
        (fun i q0 ↦ zq6a ea M inL inR hinR zq1 q pTime k q0 i) _ hw haux
    exact (zq0.ite (zqio hj (zqh 0))
      (zq0.ite (zqio (zqw hj (zqh 1)) hS')
        (encG true true) (encG true false))
      (zq0.ite (zqio (zqw hj (zqh 1)) hS')
        (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
          simp [zq93, B]
  exact hSP.zq7t hCellBody

lemma zqg8 :
    zq0 ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange (vP ea M inL inR hinR zq1 q pTime x).T).flatMap fun t ↦
        (vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2).zipIdx
        (zq23 ea M inL inR hinR zq1 q pTime x)).flatMap
        (zq37 (zq1c M inR zq1))) := by
  let B := zq1c M inR zq1
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hT := zqa8 ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hRS := zq67 ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  have hs3 : zq0 ea zq2
      (zq23 ea M inL inR hinR zq1 q pTime) :=
    zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS)) (psub' hQ (zqh 1))
  have hStepLen : zq0 ea zq2
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) :=
    zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)
  let eaT := zq6 ea zq2
  have hxT : zq0 eaT ea Prod.fst := zqfr
  have htT : zq0 eaT zq2 Prod.snd := zqg3
  have hSlotT : zq0 eaT zq2
      (fun p : α × ℕ ↦ zq23 ea M inL inR hinR zq1 q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S)) :=
    zqw (hxT.comp hs3) (zq1y htT (hxT.comp hStepLen))
  let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * zq3 M + zq4 M)) : ℕ :=
    let P := vP ea M inL inR hinR zq1 q pTime p.1
    if i.1 < zq3 M then P.zq5x p.2 i.1
    else if i.1 < zq3 M + zq4 M then P.zqam p.2 (i.1 - zq3 M)
    else P.zq5x (p.2 + 1) (i.1 - (zq3 M + zq4 M))
  have hwCtrlStep (i : Fin (2 * zq3 M + zq4 M)) :
      zq0 eaT zq2 (fun p ↦ wCtrlStepVal p i) := by
    dsimp only [wCtrlStepVal]
    split_ifs
    · exact (zqw (zq1y htT (hxT.comp hRS)) (zqh i.1)).of_eq fun _ ↦ by
        rw [zqc.zq8u]; rfl
    · exact (zqw (zqw (zq1y htT (hxT.comp hRS)) (zqh (zq3 M)))
        (zqh (i.1 - zq3 M))).of_eq fun _ ↦ by
        rw [zqc.zqez]; rfl
    · exact (zqw (zq1y (zqw htT (zqh 1)) (hxT.comp hRS))
        (zqh (i.1 - (zq3 M + zq4 M)))).of_eq fun _ ↦ by
        rw [zqc.zq8u]; rfl
  have hCtrlPart := zq6o (zq4s M) (fun i p ↦ wCtrlStepVal p i)
    (fun p ↦ (vP ea M inL inR hinR zq1 q pTime p.1).zqg +
      (zq23 ea M inL inR hinR zq1 q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S)) * B)
    hwCtrlStep (zqw (hxT.comp hN0) (zq1y hSlotT (zqh B)))
  let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (zq3 M + 2 * zq4 M)) : ℕ :=
    let P := vP ea M inL inR hinR zq1 q pTime p.1
    if i.1 < zq3 M then P.zq5x p.2 i.1
    else if i.1 < zq3 M + zq4 M then P.zqam p.2 (i.1 - zq3 M)
    else P.zq3e p.2 k.1 0 (i.1 - (zq3 M + zq4 M))
  have hHeadPart : zq0 eaT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        zq14 (zq1f (zq2o M k)) (fun i ↦ wHeadVal k p i)
          ((vP ea M inL inR hinR zq1 q pTime p.1).zqg +
            (zq23 ea M inL inR hinR zq1 q pTime p.1 +
              p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S) +
              1 + k.1) * B)) := by
    refine zqbs _ fun k ↦ zq6o (zq2o M k)
      (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
      (zqw (hxT.comp hN0) (zq1y (zqw (zqw hSlotT (zqh 1)) (zqh k.1)) (zqh B)))
    dsimp only [wHeadVal]
    split_ifs
    · exact (zqw (zq1y htT (hxT.comp hRS)) (zqh i.1)).of_eq fun _ ↦ by
        rw [zqc.zq8u]; rfl
    · exact (zqw (zqw (zq1y htT (hxT.comp hRS)) (zqh (zq3 M)))
        (zqh (i.1 - zq3 M))).of_eq fun _ ↦ by
        rw [zqc.zqez]; rfl
    · exact (zqw (zqw (zq1y htT (hxT.comp hRS))
        (zqh (zq3 M + zq4 M)))
        (zqw (zq1y (zq1y (zqh k.1) (hxT.comp hS)) (zqh (zq4 M)))
          (zqh (i.1 - (zq3 M + zq4 M))))).of_eq fun _ ↦ by
        rw [zqc.zqa4]; simp [vP]; omega
  have hCellPart := zqdg ea M inL inR hinR zq1 q pTime
  refine (hT.zq7t (zqd0 (zqd0 hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
  symm
  have hstep_len : ∀ t : Fin (vP ea M inL inR hinR zq1 q pTime x).T,
      ((vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2).length =
        1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S := by
    intro t
    rw [zqc.zq4r, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      zq3q _ _ (vP ea M inL inR hinR zq1 q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, zq5t]
    omega
  refine zqa1
    (fun t : Fin (vP ea M inL inR hinR zq1 q pTime x).T ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2) hstep_len
    (zq23 ea M inL inR hinR zq1 q pTime x) (zq37 B) _ fun t ht ↦ ?_
  have hsplit : (vP ea M inL inR hinR zq1 q pTime x).zq3w t ht =
      [⟨2 * zq3 M + zq4 M, zq4s M,
        (vP ea M inL inR hinR zq1 q pTime x).zq3c t ht⟩] ++
      ((List.finRange M.nK).map fun k ↦
        (⟨zq3 M + 2 * zq4 M, zq2o M k,
          (vP ea M inL inR hinR zq1 q pTime x).zq2x t (Nat.le_of_lt ht) k⟩ :
            zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg)) ++
      ((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
          (⟨zq3 M + 4 * zq4 M, zq22 M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR zq1 q pTime x).S),
            (vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j.1 j.2⟩ :
              zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg)) := by
    rw [zqc.zq4r]; rfl
  rw [hsplit, zq3f, zq3f]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
  congr 1
  · congr 1
    · simp only [List.zipIdx_singleton, List.flatMap_singleton, zq37]
      congr 2; funext i
      refine (zqc.zqes (vP ea M inL inR hinR zq1 q pTime x)
        t ht i).trans ?_
      dsimp only [wCtrlStepVal, vP, zq17]
      by_cases h1 : i.1 < zq3 M
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i.1 < zq3 M + zq4 M <;> simp only [h2, ↓reduceIte]
    · have hhd := zq4p
        (fun k : Fin M.nK ↦ (⟨zq3 M + 2 * zq4 M, zq2o M k,
          (vP ea M inL inR hinR zq1 q pTime x).zq2x t (Nat.le_of_lt ht) k⟩ :
            zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg))
        (zq23 ea M inL inR hinR zq1 q pTime x +
          t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) + 1) (zq37 B)
        (fun k ↦ if hk : k < M.nK then
          zq14 (zq1f (zq2o M ⟨k, hk⟩))
            (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
            ((vP ea M inL inR hinR zq1 q pTime x).zqg +
              (zq23 ea M inL inR hinR zq1 q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
                1 + k) * B) else [])
        fun k hk ↦ by
          simp only [hk, ↓reduceDIte, zq37]
          congr 2; funext i
          refine (zqc.zqe7 (vP ea M inL inR hinR zq1 q pTime x)
            t (Nat.le_of_lt ht) ⟨k, hk⟩ i).trans ?_
          dsimp only [wHeadVal, vP, zq17]
          by_cases h1 : i.1 < zq3 M
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i.1 < zq3 M + zq4 M <;> simp only [h2, ↓reduceIte]
      rw [hhd]
      have hz : (List.finRange M.nK).zipIdx 0 = (List.finRange M.nK).map fun k ↦ (k, k.1) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      have hfin : (List.finRange M.nK).flatMap (fun k ↦
          zq14 (zq1f (zq2o M k)) (fun i ↦ wHeadVal k (x, t) i)
            ((vP ea M inL inR hinR zq1 q pTime x).zqg +
              (zq23 ea M inL inR hinR zq1 q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
                1 + k.1) * B)) =
          (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0 ↦
            zq14 (zq1f (zq2o M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
              ((vP ea M inL inR hinR zq1 q pTime x).zqg +
                (zq23 ea M inL inR hinR zq1 q pTime x +
                  t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
                  1 + q0.1.1) * B) := by
        rw [List.map_id, hz, List.flatMap_map]
      rw [hfin]
      symm
      exact zq4p id 0 _ _ fun k hk ↦ by simp [hk]
  · rw [zq4k (n := M.nK)
      (c := (vP ea M inL inR hinR zq1 q pTime x).S)
      (fun k : Fin M.nK ↦
        (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
          (⟨zq3 M + 4 * zq4 M, zq22 M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR zq1 q pTime x).S),
            (vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j.1 j.2⟩ :
              zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg))
      (fun _ ↦ by rw [List.length_map, List.length_finRange])
      (zq23 ea M inL inR hinR zq1 q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) + (1 + M.nK))
      (zq37 B)]
    refine List.flatMap_congr fun k _ ↦ ?_
    refine zq4p
      (fun j : Fin (vP ea M inL inR hinR zq1 q pTime x).S ↦
        (⟨zq3 M + 4 * zq4 M, zq22 M k (j.1 == 0)
          (j.1 + 1 == (vP ea M inL inR hinR zq1 q pTime x).S),
          (vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j.1 j.2⟩ :
            zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg))
      (zq23 ea M inL inR hinR zq1 q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
        (1 + M.nK) + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S)
      (zq37 B) _ fun j hj ↦ ?_
    dsimp only [zq37, zq93]
    have haux_eq :
        (vP ea M inL inR hinR zq1 q pTime x).zqg +
          (zq23 ea M inL inR hinR zq1 q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
              (1 + M.nK) + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S + j) * B =
        (vP ea M inL inR hinR zq1 q pTime x).zqg +
          (zq23 ea M inL inR hinR zq1 q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S + j) *
            zq1c M inR zq1 := by
      dsimp only [B]; congr 2; omega
    have hw_eq :
        (fun i ↦ (((vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j hj) i).1) =
        fun i ↦ zq6a ea M inL inR hinR zq1 q pTime k ((x, t), j) i := by
      funext i
      refine (zqc.zqet (vP ea M inL inR hinR zq1 q pTime x)
        t ht k j hj i).trans ?_
      dsimp only [zq6a, vP, zq17]
      by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
      · simp only [hjr, ↓reduceIte, decide_true]
      · simp only [hjr, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (zq3 M + 4 * zq4 M) → ℕ) (a1 a2 : ℕ),
        w1 = w2 → a1 = a2 →
        zq14 (zq1f (zq22 M k z l)) w1 a1 =
        zq14 (zq1f (zq22 M k z l)) w2 a2 := by
      rintro z l w1 w2 a1 a2 rfl rfl; rfl
    by_cases hj0 : j = 0 <;>
      by_cases hjS : j + 1 = (vP ea M inL inR hinR zq1 q pTime x).S
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_pos (decide_eq_true hjS)]
      exact hc1 true true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR zq1 q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_neg hnd]
      exact hc1 true false _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_pos (decide_eq_true hjS)]
      exact hc1 false true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR zq1 q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_neg hndS]
      exact hc1 false false _ _ _ _ hw_eq haux_eq

theorem zq7u :
    zq0 ea zqi
      (fun x ↦
        (zq17 ea M inL inR hinR zq1 q pTime x).zq7o) := by
  let B := zq1c M inR zq1
  have hn : zq0 ea zq2 (fun x ↦ (ea x).length) :=
    zq1b ea
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hT := zqa8 ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hRS := zq67 ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  have hLenGs : zq0 ea zq2
      (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).zq4h.length) :=
    (zqw (zqw (zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS))
      (psub' hQ (zqh 1)))
      (zq1y hT (zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)))) (zqh 1)).of_eq
      fun x ↦ (zqck (vP ea M inL inR hinR zq1 q pTime x)).symm
  have hHeader : zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zqa ((vP ea M inL inR hinR zq1 q pTime x).zqg +
        (vP ea M inL inR hinR zq1 q pTime x).zq4h.length * B)) :=
    (zqw hN0 (zq1y hLenGs (zqh B))).comp zq68
  have hBlk0 : zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 (zq1f (zq3r M))
        (fun i ↦ (vP ea M inL inR hinR zq1 q pTime x).zq5x 0 i.1)
        ((vP ea M inL inR hinR zq1 q pTime x).zqg + 0 * B)) :=
    zq6o (zq3r M)
      (fun i x ↦ (vP ea M inL inR hinR zq1 q pTime x).zq5x 0 i.1) _
      (fun i ↦ (zqh i.1).of_eq fun _ ↦ by simp [zqc.zq8u])
      (hN0.of_eq fun _ ↦ by simp)
  have hBlk1 := zqfx ea M inL inR hinR zq1 q pTime
  have hBlk2 : zq0 ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange ((vP ea M inL inR hinR zq1 q pTime x).Q - 1)).pmap
        (fun r hr ↦ (vP ea M inL inR hinR zq1 q pTime x).zq4c r.1 hr)
        fun r _ ↦ by have := r.2; omega).zipIdx
        (1 + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S)).flatMap (zq37 B)) := by
    let eaR := zq6 ea zq2
    have hxR : zq0 eaR ea Prod.fst := zqfr
    have hrR : zq0 eaR zq2 Prod.snd := zqg3
    let wWB (p : α × ℕ) (i : Fin (zq4 M + zq4 M)) : ℕ :=
      let P := vP ea M inL inR hinR zq1 q pTime p.1
      if i.1 < zq4 M then P.zq3e 0 (M.eK tm.k₀).1 ((ea p.1).length + p.2) i.1
      else P.zq3e 0 (M.eK tm.k₀).1 ((ea p.1).length + (p.2 + 1)) (i.1 - zq4 M)
    have hwWB (i : Fin (zq4 M + zq4 M)) :
        zq0 eaR zq2 (fun p ↦ wWB p i) := by
      dsimp only [wWB]
      have mkC (jF : α × ℕ → ℕ) (hjF : zq0 eaR zq2 jF) (b : ℕ) :
          zq0 eaR zq2
            (fun p ↦ (vP ea M inL inR hinR zq1 q pTime p.1).zq3e 0 (M.eK tm.k₀).1
              (jF p) b) :=
        (zqw (zqh (zq3 M + zq4 M))
          (zqw (zq1y (zqw (zq1y (zqh (M.eK tm.k₀).1) (hxR.comp hS)) hjF)
            (zqh (zq4 M))) (zqh b))).of_eq fun _ ↦ by
          rw [zqc.zqa4]; simp [vP]; omega
      split_ifs
      · exact mkC _ (zqw (hxR.comp hn) hrR) i.1
      · exact mkC _ (zqw (hxR.comp hn) (zqw hrR (zqh 1))) (i.1 - zq4 M)
    have hauxWB : zq0 eaR zq2
        (fun p : α × ℕ ↦ (vP ea M inL inR hinR zq1 q pTime p.1).zqg +
          (1 + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S + p.2) * B) :=
      zqw (hxR.comp hN0)
        (zq1y (zqw (zqw (zqh 1) (zq1y (zqh M.nK) (hxR.comp hS))) hrR) (zqh B))
    refine ((psub' hQ (zqh 1)).zq7t
      (zq6o (zq3t M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq fun x ↦ ?_
    symm
    refine zqbf
      (fun r hr ↦ (vP ea M inL inR hinR zq1 q pTime x).zq4c r.1 hr)
      (fun r _ ↦ by have := r.2; omega)
      (1 + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) (zq37 B) _ fun r hr ↦ ?_
    dsimp only [zq37]; rw [zqc.zq7x]; dsimp only
    congr 2; funext i
    rw [zqc.zqd5]
    dsimp only [wWB]
    by_cases hi : i.1 < zq4 M
    · have hi' : i.1 < zq4 (vP ea M inL inR hinR zq1 q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      refine (zqc.zq6j (vP ea M inL inR hinR zq1 q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, zq5t, zq86, List.length_map]; rfl
    · have hi' : ¬ (i.1 < zq4 (vP ea M inL inR hinR zq1 q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      refine (zqc.zq6j (vP ea M inL inR hinR zq1 q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, zq5t, zq86, List.length_map]; rfl
  have hBlk3 := zqg8 ea M inL inR hinR zq1 q pTime
  let s4 (x : α) :=
    let P := vP ea M inL inR hinR zq1 q pTime x
    1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
  have hs4 : zq0 ea zq2 s4 :=
    zqw (zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS)) (psub' hQ (zqh 1)))
      (zq1y hT (zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)))
  let wAcc (x : α) (i : Fin (zq3 M + zq4 M)) : ℕ :=
    let P := vP ea M inL inR hinR zq1 q pTime x
    if i.1 < zq3 M then P.zq5x P.T i.1
    else P.zq3e P.T (M.eK tm.k₁).1 0 (i.1 - zq3 M)
  have hBlk4 : zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 (zq1f (zq3y M zq1))
        (wAcc x) ((vP ea M inL inR hinR zq1 q pTime x).zqg + s4 x * B)) := by
    refine zq6o (zq3y M zq1)
      (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (zqw hN0 (zq1y hs4 (zqh B)))
    dsimp only [wAcc]
    split_ifs
    · exact (zqw (zq1y hT hRS) (zqh i.1)).of_eq fun _ ↦ by
        rw [zqc.zq8u]
    · exact (zqw (zqw (zq1y hT hRS) (zqh (zq3 M + zq4 M)))
        (zqw (zq1y (zq1y (zqh (M.eK tm.k₁).1) hS) (zqh (zq4 M)))
          (zqh (i.1 - zq3 M)))).of_eq fun _ ↦ by
        rw [zqc.zqa4]; simp [vP]; omega
  have hAll := zqd0 hHeader (zqd0 (zqd0 (zqd0 (zqd0 hBlk0 hBlk1) hBlk2) hBlk3) hBlk4)
  refine hAll.zqcl fun x ↦ ?_
  change zqi (vP ea M inL inR hinR zq1 q pTime x).zq7o = _
  rw [zqc.zqbd, zqdf]
  congr 1
  have hslot_fn : (fun p : zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg × ℕ ↦
      zq14 (zqd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1)
        ((vP ea M inL inR hinR zq1 q pTime x).zqg +
          p.2 * zq1c (vP ea M inL inR hinR zq1 q pTime x).M
            (vP ea M inL inR hinR zq1 q pTime x).inR
            (vP ea M inL inR hinR zq1 q pTime x).zq1)) = zq37 B := by
    funext p; dsimp only [zq37]; rw [zqed]; rfl
  rw [hslot_fn, zqc.zq3l, zq3f, zq3f,
    zq3f, zq3f]
  have hcell_len : ((List.finRange (vP ea M inL inR hinR zq1 q pTime x).M.nK).flatMap
      fun k ↦ (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2).length =
      M.nK * (vP ea M inL inR hinR zq1 q pTime x).S := by
    rw [zq3q _ _ (vP ea M inL inR hinR zq1 q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]; rfl
  have hstep_len : ((List.finRange (vP ea M inL inR hinR zq1 q pTime x).T).flatMap fun t ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2).length =
      (vP ea M inL inR hinR zq1 q pTime x).T *
        (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) := by
    refine (zq3q _ _
      (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) fun t _ ↦ ?_).trans
      (by rw [List.length_finRange])
    rw [zqc.zq4r, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      zq3q _ _ (vP ea M inL inR hinR zq1 q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, zq5t]
    omega
  simp only [List.length_append, List.length_singleton, hcell_len, List.length_pmap,
    List.length_finRange, hstep_len, Nat.zero_add]
  congr 1
  · congr 1
    · congr 1
      simp only [List.zipIdx_singleton, List.flatMap_singleton, zq37]
      congr 2
  · simp only [List.zipIdx_singleton, List.flatMap_singleton, zq37]
    congr 2
    funext i
    rw [zqc.zqd5]
    dsimp only [wAcc]
    by_cases hi : i.1 < zq3 M
    · have hi' : i.1 < zq3 (vP ea M inL inR hinR zq1 q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      exact zqc.zqgw (vP ea M inL inR hinR zq1 q pTime x)
        (vP ea M inL inR hinR zq1 q pTime x).T le_rfl ⟨i.1, hi'⟩
    · have hi' : ¬ (i.1 < zq3 (vP ea M inL inR hinR zq1 q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      exact zqc.zq6j (vP ea M inL inR hinR zq1 q pTime x)
        (vP ea M inL inR hinR zq1 q pTime x).T le_rfl _ 0 _ _

end TableauPolyTime

end Computability

end

end PLM51

section PLM54

section

namespace Computability

open Turing StateTransition

theorem zq8f {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    zq1i ea zqi L zq4y := by
  rcases zqin.mp hL with ⟨q, V, hVP, hVL⟩
  rcases zqt.mp hVP with ⟨MV⟩
  let M : zqj MV.tm := zqgv MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.zq6q (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.zq6q (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.zqd3.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let zq1 : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let f : α → zq5 := fun x ↦
    (zq17 ea M inL inR hinR zq1 q MV.time x).zq7o
  refine zq85.mpr
    ⟨f, zq7u ea M inL inR hinR zq1 q MV.time, ?_⟩
  have hrun : ∀ (x : α) (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : zq3p (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.zq96, M.zqaw,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (zqr M.zqb)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (zq1 sym = true ↔ V (x, w) = true) := by
    intro x w hw initCfg res
    have hlen_le :
        (zq6 ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [zq1v, id_eq, List.length_append, List.length_map]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((zq6 ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.zq6k hlen_le)
    have hmap : ((zq6 ea id (x, w)).map MV.inputAlphabet.invFun).map M.zq6q =
        (ea x).map inL ++ w.map inR := by
      rw [zq1v, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    let initCfg0 : zq3p (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.zq96, M.zqaw, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((zq6 ea id (x, w)).map MV.inputAlphabet.invFun).map M.zq6q else [])
    let res0 :=
      (zqr M.zqb)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.zq9z hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by
        dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [zq1]
      rw [hs]
      simp [Equiv.apply_symm_apply]
  intro x
  rw [hVL x, zq77]
  dsimp only [f]
  rw [zqc.zqa0]
  constructor
  · rintro ⟨w, hw, hV⟩
    obtain ⟨hpc, sym, hhd, hacc⟩ := hrun x w hw
    exact ⟨w, hw, hpc, sym, hhd, hacc.mpr hV⟩
  · rintro ⟨w, hw, hpc, sym, hhd, hacc⟩
    obtain ⟨_, sym', hhd', hacc'⟩ := hrun x w hw
    have hsym : sym = sym' := Option.some.inj (hhd.symm.trans hhd')
    exact ⟨w, hw, hacc'.mp (hsym ▸ hacc)⟩

end Computability

end

end PLM54

section PLM900

namespace zqi6

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def zq55 : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ zq55 q
  | .peek _ _ q => zq55 q
  | .pop _ _ q => zq55 q
  | .load _ q => zq55 q
  | .branch _ q₁ q₂ => zq55 q₁ ∪ zq55 q₂
  | .goto _ => ∅
  | .halt => ∅

theorem zqgd [Finite σ] (q : TM2.Stmt Γ Λ σ) : (zq55 q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

abbrev RΓ (P : ∀ k, Γ k → Prop) : K → Type := fun k => {x : Γ k // P k x}

def zq5h (P : ∀ k, Γ k → Prop) :
    (q : TM2.Stmt Γ Λ σ) → (∀ s ∈ zq55 q, P s.1 s.2) → TM2.Stmt (RΓ P) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h ⟨k, f v⟩ (Or.inl ⟨v, rfl⟩)⟩)
      (zq5h P q (fun s hs => h s (Or.inr hs)))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (zq5h P q h)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (zq5h P q h)
  | .load a q, h => .load a (zq5h P q h)
  | .branch c q₁ q₂, h => .branch c (zq5h P q₁ (fun s hs => h s (Or.inl hs)))
      (zq5h P q₂ (fun s hs => h s (Or.inr hs)))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

def zq6c (P : ∀ k, Γ k → Prop) (c : TM2.Cfg (RΓ P) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem zqem (P : ∀ k, Γ k → Prop) : Function.Injective (zq6c (Λ := Λ) (σ := σ) P) := by
  intro c d h
  rcases c with ⟨l, v, S⟩
  rcases d with ⟨l', v', S'⟩
  simp only [zq6c, TM2.Cfg.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2
  have : S = S' := funext fun k =>
    List.map_injective_iff.mpr Subtype.val_injective (congrFun h3 k)
  subst this; rfl

theorem zqi0 [DecidableEq K] (P : ∀ k, Γ k → Prop) (q : TM2.Stmt Γ Λ σ)
    (h : ∀ s ∈ zq55 q, P s.1 s.2) (v : σ) (S : ∀ k, List (RΓ P k)) :
    TM2.stepAux q v (fun k => (S k).map Subtype.val) =
      zq6c P (TM2.stepAux (zq5h P q h) v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, zq5h]
    rw [← ih]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    rfl
  | peek k f q ih =>
    simp only [TM2.stepAux, zq5h]
    rw [List.head?_map]
    exact ih h _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, zq5h]
    rw [List.head?_map, ← ih h _ (Function.update S k (S k).tail)]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    simp [List.map_tail]
  | load a q ih =>
    simp only [TM2.stepAux, zq5h]
    exact ih h _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, zq5h]
    cases c v
    · exact ih₂ _ _ _
    · exact ih₁ _ _ _
  | goto l => rfl
  | halt => rfl

theorem zqj1 [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ zq55 (m l), P s.1 s.2) (c : TM2.Cfg (RΓ P) Λ σ) :
    TM2.step m (zq6c P c) = (TM2.step (fun l => zq5h P (m l) (hm l)) c).map (zq6c P) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [TM2.step, zq6c, Option.map_some]
    exact congrArg some (zqi0 P (m l) (hm l) v S)

theorem zqhu [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ zq55 (m l), P s.1 s.2) (n : ℕ) (c : TM2.Cfg (RΓ P) Λ σ) :
    (flip bind (TM2.step m))^[n] (some (zq6c P c)) =
      ((flip bind (TM2.step (fun l => zq5h P (m l) (hm l))))^[n] (some c)).map (zq6c P) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (flip bind (TM2.step m))^[n] (TM2.step m (zq6c P c)) =
      ((flip bind (TM2.step (fun l => zq5h P (m l) (hm l))))^[n]
        (TM2.step (fun l => zq5h P (m l) (hm l)) c)).map (zq6c P)
    rw [zqj1 P m hm c]
    rcases TM2.step (fun l => zq5h P (m l) (hm l)) c with _ | c'
    · simp only [Option.map_none]
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihn
    · exact ih c'

end Restrict

def zq9g (tm : FinTM2) : ∀ k, tm.Γ k → Prop :=
  fun k x => k = tm.k₀ ∨ k = tm.k₁ ∨ (⟨k, x⟩ : Σ k, tm.Γ k) ∈ ⋃ l, zq55 (tm.m l)

theorem zqdp (tm : FinTM2) (l : tm.Λ) : ∀ s ∈ zq55 (tm.m l), zq9g tm s.1 s.2 :=
  fun s hs => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, hs⟩))

noncomputable abbrev zq2h (tm : FinTM2) : FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  letI : Fintype (RΓ (zq9g tm) tm.k₀) := by letI := tm.Γk₀Fin; exact Fintype.ofFinite _
  { K := tm.K, k₀ := tm.k₀, k₁ := tm.k₁, Γ := RΓ (zq9g tm), Λ := tm.Λ, main := tm.main,
    σ := tm.σ, initialState := tm.initialState,
    m := fun l => zq5h (zq9g tm) (tm.m l) (zqdp tm l) }

theorem zqev (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    Finite ((zq2h tm).Γ k) := by
  letI := tm.σFin
  letI := tm.ΛFin
  change Finite {x : tm.Γ k // zq9g tm k x}
  by_cases h0 : k = tm.k₀
  · subst h0
    letI := tm.Γk₀Fin
    exact Subtype.finite
  by_cases h1 : k = tm.k₁
  · subst h1
    exact Subtype.finite
  have hfin : (⋃ l, zq55 (tm.m l)).Finite := Set.finite_iUnion fun l => zqgd _
  have : Finite (⋃ l, zq55 (tm.m l)) := hfin.to_subtype
  refine Finite.of_injective
    (fun x : {x : tm.Γ k // zq9g tm k x} =>
      (⟨⟨k, x.1⟩, (x.2.resolve_left h0).resolve_left h1⟩ : (⋃ l, zq55 (tm.m l)))) ?_
  intro x y hxy
  have := congrArg (fun z : (⋃ l, zq55 (tm.m l)) => z.1) hxy
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact Subtype.ext this

theorem zqfh (tm : FinTM2) (L : List ((zq2h tm).Γ (zq2h tm).k₀)) :
    zq6c (zq9g tm) (initList (zq2h tm) L) = initList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨some tm.main, tm.initialState, fun k => ((initList (zq2h tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (initList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₀) _ _) = dite (k = tm.k₀) _ _
  by_cases hk : k = tm.k₀
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem zqfe (tm : FinTM2) (L : List ((zq2h tm).Γ (zq2h tm).k₁)) :
    zq6c (zq9g tm) (haltList (zq2h tm) L) = haltList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨none, tm.initialState, fun k => ((haltList (zq2h tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨none, tm.initialState, (haltList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₁) _ _) = dite (k = tm.k₁) _ _
  by_cases hk : k = tm.k₁
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem zqiq {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  let tm := M.tm
  haveI : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ M.outputAlphabet.symm
  let inA : (zq2h tm).Γ (zq2h tm).k₀ ≃ αΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl rfl)).trans M.inputAlphabet
  let outA : (zq2h tm).Γ (zq2h tm).k₁ ≃ βΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inr (Or.inl rfl))).trans M.outputAlphabet
  refine ⟨⟨⟨zq2h tm, inA, outA⟩, M.time, fun a => ?_⟩, zqev tm⟩
  have hM := M.outputsFun a
  have hin : (List.map inA.invFun (ea a)).map Subtype.val = List.map M.inputAlphabet.invFun (ea a) := by
    simp only [List.map_map]; rfl
  have hout : (List.map outA.invFun (eb (f a))).map Subtype.val =
      List.map M.outputAlphabet.invFun (eb (f a)) := by
    simp only [List.map_map]; rfl
  letI := tm.kDecidableEq
  have hiter := zqhu (zq9g tm) tm.m (zqdp tm) hM.steps (initList (zq2h tm) (List.map inA.invFun (ea a)))
  rw [zqfh, hin] at hiter
  have hev := hM.evals_in_steps
  change (flip bind (TM2.step tm.m))^[hM.steps] (some (initList tm _)) = _ at hev
  rw [hiter] at hev
  refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
  change (flip bind (TM2.step (fun l => zq5h (zq9g tm) (tm.m l) (zqdp tm l))))^[hM.steps]
    (some (initList (zq2h tm) (List.map inA.invFun (ea a)))) =
    some (haltList (zq2h tm) (List.map outA.invFun (eb (f a))))
  have hh : Option.map (haltList tm) (some (List.map M.outputAlphabet.invFun (eb (f a)))) =
      Option.map (zq6c (zq9g tm)) (some (haltList (zq2h tm) (List.map outA.invFun (eb (f a))))) := by
    change some (haltList tm _) = some (zq6c (zq9g tm) (haltList (zq2h tm) _))
    rw [zqfe, hout]
    rfl
  exact Option.map_injective (zqem (zq9g tm)) (hev.trans hh)

end zqi6

namespace zqgi

open Turing Computability

theorem zqd2 {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : zq0 ea eb f) : poly ea eb f := by
  obtain ⟨M⟩ := h
  exact zqi6.zqiq M

theorem zqfs {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : poly ea eb f) : zq0 ea eb f :=
  let ⟨M, _⟩ := h; ⟨M⟩

theorem zqgh :
    zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      paired id := by
  have h1 : zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.fst := zq2p _ _
  have h2 : zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd := zq2n _ _
  have hlen : zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      zq2 (fun p : List Bool × List Bool => p.1.length) :=
    h1.comp (zq1b (id : List Bool → List Bool))
  have hrep := zqcr.Computability.zqcw hlen
    (zq1z _ encodeBool true)
  have hf := zqcr.Computability.zq8n
    (zqcr.Computability.zq8n
      (zqcr.Computability.zq8n hrep
        (zq1z _ (id : List Bool → List Bool) [false])) h1) h2
  exact hf.zqcl fun p => rfl


end zqgi

end PLM900

namespace Frog
open Computability
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0413a3244140e3912f3652b69afb79e98a5378ba/proofs/mo-314508.lean (via LTS Wiki)
theorem toSat {L : Bits → Prop} (h : inNP L) :
    zq1i id zqi {x | L x} zq4y := by
  apply zq8f
  obtain ⟨v,c,k,hv,hspec⟩ := h
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ k, v, ?_, ?_⟩
  · exact (zqgi.zqgh.comp (zqgi.zqfs hv)).of_eq fun p => rfl
  · intro x
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, id_eq]
    exact hspec x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0413a3244140e3912f3652b69afb79e98a5378ba/proofs/mo-314508.lean (via LTS Wiki)
theorem hard_of_sat (sat : zq1i zqi id zq4y {x | gathers x}) :
    ∀ L : Bits → Prop, inNP L → reduces L gathers := by
  intro L h
  obtain ⟨f,hf,hiff⟩ := (toSat h).trans sat
  exact ⟨f, zqgi.zqd2 hf, hiff⟩

end Frog
open OMA.S_mo_432689

namespace Frog

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}
  {s : Finset (Fin n)} {f : State n} {p : Fin n → Fin n}

noncomputable def incoming (G : SimpleGraph (Fin n)) (p : Fin n → Fin n) (s : Finset (Fin n))
    (x : Fin n) : ℕ :=
  ∑ u ∈ s, if p u = x then G.dist u (p u) else 0

def balance (G : SimpleGraph (Fin n)) (r : Fin n) (f : State n)
    (s : Finset (Fin n)) (p : Fin n → Fin n) : Prop :=
  ∀ x, f x + incoming G p s x = goal r x + if x ∈ s then G.dist x (p x) else 0

theorem move_balance {a b : Fin n} (ha : a ∉ s) (hab : legal G f (a,b))
    (hp : p a = b) :
    balance G r f (insert a s) p ↔ balance G r (afterMove f (a,b)) s p := by
  obtain ⟨hne, _, _, he⟩ := hab
  change a ≠ b at hne
  change G.dist a b = f a at he
  unfold balance incoming
  apply forall_congr'
  intro x
  rw [Finset.sum_insert ha, hp, he]
  by_cases hx : x = a
  · subst x
    simp [hp, he, ha, afterMove, hne, Ne.symm hne]
    omega
  by_cases hy : x = b
  · subst x
    simp [afterMove, hx]
    omega
  simp [afterMove, hx, hy, Ne.symm hy]

theorem balance_of_play {w : List (Move n)} (h : legalWord G f w)
    (hw : w.foldl afterMove f = goal r) :
    ∃ s p, r ∉ s ∧ 0 < f r ∧ (∀ x ∈ s, 0 < f x) ∧ balance G r f s p := by
  induction w generalizing f with
  | nil =>
    simp only [List.foldl_nil] at hw
    subst f
    refine ⟨∅, id, by simp, by simp [goal, Fin.pos r], by simp, ?_⟩
    simp [balance, incoming]
  | cons m w ih =>
    rcases m with ⟨a,b⟩
    change legal G f (a,b) ∧ _ at h
    obtain ⟨s,p,hr,hrp,hpos,hbal⟩ := ih h.2 hw
    have hab : a ≠ b := h.1.1
    have hz : afterMove f (a,b) a = 0 := by simp [afterMove, hab]
    have ha : a ∉ s := fun ha => (hpos a ha).ne' hz
    have hra : r ≠ a := by intro he; subst a; omega
    have hp : ∀ x, 0 < afterMove f (a,b) x → 0 < f x := by
      intro x hx
      by_cases hb : x = b
      · exact hb.symm ▸ h.1.2.2.1
      by_cases he : x = a
      · subst x; omega
      simpa [afterMove, hb, he] using hx
    refine ⟨insert a s, Function.update p a b, by simp [hra, hr], hp r hrp, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h.1.2.1
      exact hp x (hpos x hx)
    · apply (move_balance ha h.1 (Function.update_self _ _ _)).mpr
      intro x
      have hs : incoming G (Function.update p a b) s x = incoming G p s x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Function.update_of_ne (show i ≠ a from by rintro rfl; contradiction)]
      rw [hs]
      by_cases hx : x ∈ s
      · rw [Function.update_of_ne (show x ≠ a from by rintro rfl; contradiction)]
        exact hbal x
      simpa only [if_neg hx] using hbal x

theorem inc_le {u : Fin n} (hu : u ∈ s) : G.dist u (p u) ≤ incoming G p s (p u) := by
  unfold incoming
  simpa using Finset.single_le_sum
    (f := fun i => if p i = p u then G.dist i (p i) else 0)
    (fun i _ => Nat.zero_le _) hu

theorem play_of_balance (hr : r ∉ s) (hrp : 0 < f r)
    (hpos : ∀ x ∈ s, 0 < f x) (hbal : balance G r f s p) :
    ∃ w : List (Move n), legalWord G f w ∧ w.foldl afterMove f = goal r := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s (fun x => G.dist x (p x)) hs
      have zero : incoming G p s a = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        split
        · next he =>
            have hinc := inc_le (G := G) (p := p) hu
            rw [he] at hinc
            have hcost := hbal a
            rw [if_pos ha, goal, if_neg (show a ≠ r from by rintro rfl; contradiction)] at hcost
            have hu' := hmin u hu
            rw [he] at hu'
            have := hpos a ha
            omega
        · rfl
      have har : a ≠ r := by rintro rfl; contradiction
      have e := hbal a
      rw [zero, Nat.add_zero, if_pos ha, goal, if_neg har, Nat.zero_add] at e
      have hne : a ≠ p a := by
        intro he
        rw [← he, SimpleGraph.dist_self] at e
        exact (hpos a ha).ne' e
      have hb : 0 < f (p a) := by
        by_cases h : p a = r
        · rwa [h]
        by_cases hm : p a ∈ s
        · exact hpos _ hm
        have hb := hbal (p a)
        rw [if_neg hm, goal, if_neg h] at hb
        have := inc_le (G := G) (p := p) ha
        have := hpos a ha
        omega
      have hl : legal G f (a,p a) := ⟨hne,hpos a ha,hb,e.symm⟩
      have hp : ∀ x, x ≠ a → 0 < f x → 0 < afterMove f (a,p a) x := by
        intro x hx hx'
        simp only [afterMove, Function.update_apply]
        split_ifs <;> omega
      have hbal' := (move_balance (s := s.erase a) (r := r)
        (Finset.notMem_erase a s) hl (p := p) rfl).mp (by rwa [Finset.insert_erase ha])
      obtain ⟨w,hw,he⟩ := ih _ (Finset.erase_ssubset ha)
        (fun h => hr (Finset.mem_erase.mp h).2) (hp r har.symm hrp)
        (fun x hx => hp x (Finset.mem_erase.mp hx).1 (hpos _ (Finset.mem_erase.mp hx).2)) hbal'
      exact ⟨(a,p a)::w, ⟨hl,hw⟩, he⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hbal
      refine ⟨[], trivial, funext fun x => ?_⟩
      simpa [incoming] using hbal x

def routes (G : SimpleGraph (Fin n)) (r : Fin n) (p : Fin n → Fin n) : Prop :=
  balance G r (fun _ => 1) (Finset.univ.erase r) p

theorem wins_iff_routes : (∃ w, wins G r w) ↔ ∃ p, routes G r p := by
  constructor
  · rintro ⟨w,h,hf⟩
    obtain ⟨s,p,hr,_,_,hb⟩ := balance_of_play h hf
    have he : s = Finset.univ.erase r := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro hi rfl
        contradiction
      · intro hi
        by_contra hni
        have := hb i
        simp [goal,hi,hni] at this
    rw [he] at hb
    exact ⟨p, hb⟩
  · rintro ⟨p,h⟩
    exact play_of_balance (Finset.notMem_erase _ _) (by decide : 0 < 1)
      (fun _ _ => Nat.zero_lt_one) h


theorem total_incoming :
    ∑ x, incoming G p s x = ∑ x ∈ s, G.dist x (p x) := by
  unfold incoming
  rw [Finset.sum_comm]
  simp

theorem routes_iff :
    routes G r p ↔ ∀ x, x ≠ r →
      G.dist x (p x) = 1 + incoming G p (Finset.univ.erase r) x := by
  let s := Finset.univ.erase r
  constructor
  · intro h x hx
    have h' := h x
    simpa [goal,hx] using h'.symm
  · intro h
    have sumS : ∑ x ∈ s, G.dist x (p x) = s.card + ∑ x ∈ s, incoming G p s x := by
      have := Finset.sum_congr (show s = s from rfl)
        (fun x hx => h x (Finset.mem_erase.mp hx).1)
      simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] using this
    have sumT := total_incoming (G := G) (p := p) (s := s)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), sumS] at sumT
    have sc : s.card + 1 = n := by
      simpa [s] using Finset.card_erase_add_one (Finset.mem_univ r)
    intro x
    by_cases hx : x = r
    · subst x
      change incoming G p s r + ∑ x ∈ s, incoming G p s x = _ at sumT
      simp only [goal, Finset.notMem_erase, ↓reduceIte, Nat.add_zero]
      change 1 + incoming G p s r = n
      omega
    simpa [goal,hx] using (h x hx).symm

theorem routes_grow (h : routes G r p) {u : Fin n} (hu : u ≠ r)
    (hp : p u ≠ r) : G.dist u (p u) < G.dist (p u) (p (p u)) := by
  have hin := inc_le (G := G) (p := p) (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
  rw [routes_iff.mp h _ hp]
  omega

theorem routes_bound (h : routes G r p) {b : ℕ}
    (hb : ∀ v, G.dist v r ≤ b) {u : Fin n} (hu : u ≠ r) : G.dist u (p u) ≤ b := by
  let s := Finset.univ.erase r
  have hsu : u ∈ s := by simp [s,hu]
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image s (fun v => G.dist v (p v)) ⟨u,hsu⟩
  apply (hm u hsu).trans
  by_cases hp : p v = r
  · rw [hp]; apply hb
  exact absurd (routes_grow h (Finset.mem_erase.mp hv).1 hp)
    (not_lt.mpr (hm _ (by simp [s,hp])))

end Frog
namespace Frog
open Computability
open scoped Classical
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42d9ed9072788bc32b19a9ed061c1988bf901a4e/proofs/mo-432689.R1.H2.lean (via LTS Wiki)
private def matGet (n : ℕ) (mat : Bits) (i j : ℕ) : Bool :=
  mat.getD (i * n + j) false

private def checkMatrix (n : ℕ) (mat : Bits) : Bool :=
  decide (mat.length = n * n) &&
  (List.range n).all fun i =>
    !matGet n mat i i &&
    (List.range n).all fun j => decide (matGet n mat i j = matGet n mat j i)

-- Single BFS relaxation step on a Bool array of length n
private def bfsStep (n : ℕ) (mat vis : Bits) : Bits :=
  (List.range n).map fun j =>
    vis.getD j false || (List.range n).any fun i => vis.getD i false && matGet n mat i j

private def bfsIter (n : ℕ) (mat : Bits) : ℕ → Bits → Bits
  | 0, vis => vis
  | k + 1, vis => bfsIter n mat k (bfsStep n mat vis)

private def initVis (n u : ℕ) : Bits :=
  (List.range n).map fun i => decide (i = u)

private def countTrue (b : Bits) : ℕ := b.count true

private def checkTree (n : ℕ) (mat : Bits) : Bool :=
  decide (countTrue mat = 2 * (n - 1)) &&
  (bfsIter n mat n (initVis n 0)).all id

private def graphOfMat (n : ℕ) (mat : Bits) (hmat : checkMatrix n mat = true) : SimpleGraph (Fin n) where
  Adj u v := matGet n mat u.val v.val = true
  symm := ⟨fun u v huv => by
    simp only [checkMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hmat
    have hrow := (hmat.2 u.val u.isLt).2 v.val v.isLt
    rwa [← hrow]⟩
  loopless := ⟨fun u hu => by
    simp only [checkMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hmat
    have hdiag := (hmat.2 u.val u.isLt).1
    rw [hu] at hdiag; cases hdiag⟩

private lemma encode_mat_getD {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    let mat := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)
    mat.getD (u.val * n + v.val) false = decide (G.Adj u v) := by
  classical
  dsimp only
  -- General lemma for flatMap over List.finRange n of uniform length n
  have hrow_len : ∀ a : Fin n, ((List.finRange n).map fun b => decide (G.Adj a b)).length = n := by
    intro a; simp
  have hget : ∀ (L : List (Fin n)) (i j : ℕ) (hi : i < L.length) (hj : j < n),
      (L.flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)).getD (i * n + j) false =
      decide (G.Adj (L[i]'hi) ⟨j, hj⟩) := by
    intro L
    induction L with
    | nil => intro _ _ hi; simp at hi
    | cons hd tl ih =>
      intro i j hi hj
      simp only [List.flatMap_cons]
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD]
        have hlen : ((List.finRange n).map fun b => decide (G.Adj hd b)).length = n := hrow_len hd
        rw [List.getElem?_append_left (by omega)]
        simp [hj]
      | succ i' =>
        simp only [List.getD_eq_getElem?_getD]
        have hlen : ((List.finRange n).map fun b => decide (G.Adj hd b)).length = n := hrow_len hd
        have hge : n ≤ (i' + 1) * n + j := by nlinarith
        rw [List.getElem?_append_right (by omega)]
        have hsub : (i' + 1) * n + j - n = i' * n + j := by
          have : (i' + 1) * n = i' * n + n := by ring
          omega
        rw [hlen, hsub]
        have hi' : i' < tl.length := by simpa using hi
        simpa [List.getD_eq_getElem?_getD] using ih i' j hi' hj
  have hu : u.val < (List.finRange n).length := by simp [u.isLt]
  have h := hget (List.finRange n) u.val v.val hu v.isLt
  simpa using h

private lemma encode_mat_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)).length = n * n := by
  classical
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

private lemma encode_eq_graphOfMat {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true) (r : Fin n) :
    encode (graphOfMat n mat hmat) r = unary n ++ unary r.val ++ mat := by
  classical
  unfold encode
  rw [List.append_assoc, List.append_assoc]
  congr 1; congr 1
  have hlen1 : ((List.finRange n).flatMap fun u => (List.finRange n).map fun v =>
      decide ((graphOfMat n mat hmat).Adj u v)).length = n * n := encode_mat_length _
  have hlen2 : mat.length = n * n := by
    simp only [checkMatrix, Bool.and_eq_true, decide_eq_true_eq] at hmat; exact hmat.1
  refine List.ext_getElem (by omega) fun idx h1 h2 => ?_
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; omega)
  let u : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
  let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
  have hidx : idx = u.val * n + v.val := by
    have := Nat.div_add_mod idx n; dsimp [u, v]; linarith
  have hget1 := encode_mat_getD (graphOfMat n mat hmat) u v
  rw [← hidx] at hget1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hget1
  rw [hget1]
  have hval : (graphOfMat n mat hmat).Adj u v ↔ mat[idx] = true := by
    change matGet n mat u.val v.val = true ↔ mat[idx] = true
    simp only [matGet, ← hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  by_cases h : mat[idx] = true
  · rw [h, decide_eq_true (hval.mpr h)]
  · have hf : mat[idx] = false := Bool.eq_false_iff.mpr h
    rw [hf, decide_eq_false (fun ha => h (hval.mp ha))]

private lemma checkMatrix_of_encode {n : ℕ} (G : SimpleGraph (Fin n)) :
    let mat := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)
    checkMatrix n mat = true := by
  classical
  dsimp only
  simp only [checkMatrix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  refine ⟨encode_mat_length G, fun i hi => ⟨?_, fun j hj => ?_⟩⟩
  · have h := encode_mat_getD G ⟨i, hi⟩ ⟨i, hi⟩
    change _ = false
    rw [matGet, h]; simp
  · have h1 := encode_mat_getD G ⟨i, hi⟩ ⟨j, hj⟩
    have h2 := encode_mat_getD G ⟨j, hj⟩ ⟨i, hi⟩
    rw [matGet, matGet, h1, h2]
    simp [G.adj_comm]

-- BFS exact characterization: (bfsIter n mat k (initVis n u)).getD v false = true ↔ ∃ walk of length ≤ k
private lemma bfsStep_length (n : ℕ) (mat vis : Bits) : (bfsStep n mat vis).length = n := by
  simp [bfsStep]

private lemma bfsIter_length (n : ℕ) (mat : Bits) (k : ℕ) (vis : Bits) (hvis : vis.length = n) :
    (bfsIter n mat k vis).length = n := by
  induction k generalizing vis with
  | zero => exact hvis
  | succ k ih => exact ih _ (bfsStep_length n mat vis)

private lemma bfsIter_iff_walk {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true)
    (u : Fin n) (k : ℕ) :
    ∀ v : Fin n, (bfsIter n mat k (initVis n u.val)).getD v.val false = true ↔
      ∃ p : (graphOfMat n mat hmat).Walk u v, p.length ≤ k := by
  induction k with
  | zero =>
    intro v
    simp only [bfsIter, initVis, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.isLt, Option.map_some, Option.getD_some, decide_eq_true_eq]
    constructor
    · intro hv
      have hvu : u = v := Fin.ext hv.symm
      subst hvu
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ k ih =>
    -- Use bfsIter (k+1) = bfsStep (bfsIter k)!
    have hiter_succ : ∀ (m : ℕ) (vis : Bits), bfsIter n mat (m + 1) vis = bfsStep n mat (bfsIter n mat m vis) := by
      intro m
      induction m with
      | zero => intro vis; rfl
      | succ m ihm => intro vis; simp only [bfsIter]; exact ihm (bfsStep n mat vis)
    intro v
    rw [hiter_succ k (initVis n u.val)]
    simp only [bfsStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt,
      Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · rintro (hstay | ⟨i, hi, hreach, hadj⟩)
      · rcases (ih v).mp (by simpa [List.getD_eq_getElem?_getD] using hstay) with ⟨p, hp⟩
        exact ⟨p, Nat.le_succ_of_le hp⟩
      · rcases (ih ⟨i, hi⟩).mp (by simpa [List.getD_eq_getElem?_getD] using hreach) with ⟨p, hp⟩
        have hadjG : (graphOfMat n mat hmat).Adj ⟨i, hi⟩ v := hadj
        exact ⟨p.concat hadjG, by simp; omega⟩
    · rintro ⟨p, hp⟩
      by_cases hle : p.length ≤ k
      · left; exact by simpa [List.getD_eq_getElem?_getD] using (ih v).mpr ⟨p, hle⟩
      · right
        have hp_pos : 0 < p.length := by omega
        -- Split off the last edge of p by reversing
        cases hrev : p.reverse with
        | nil =>
          have : p.length = 0 := by rw [← SimpleGraph.Walk.length_reverse, hrev]; rfl
          omega
        | @cons _ w _ hadj_vw q =>
          have hadj_wv : (graphOfMat n mat hmat).Adj w v := (graphOfMat n mat hmat).symm.symm _ _ hadj_vw
          have hq_len : q.reverse.length ≤ k := by
            have h1 : p.length = q.length + 1 := by
              rw [← SimpleGraph.Walk.length_reverse, hrev]; simp
            rw [SimpleGraph.Walk.length_reverse]; omega
          refine ⟨w.val, w.isLt, ?_, hadj_wv⟩
          have hr := (ih w).mpr ⟨q.reverse, hq_len⟩
          simpa [List.getD_eq_getElem?_getD] using hr

-- Count of true entries in mat = 2 * Nat.card G.edgeSet
private lemma countTrue_mat_eq_twice_edges {n : ℕ} (mat : Bits) (hmat : checkMatrix n mat = true) :
    countTrue mat = 2 * Nat.card (graphOfMat n mat hmat).edgeSet := by
  classical
  let G := graphOfMat n mat hmat
  have hmat_len : mat.length = n * n := by
    simp only [checkMatrix, Bool.and_eq_true, decide_eq_true_eq] at hmat; exact hmat.1
  -- Express countTrue mat as ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 1 else 0
  have hmat_eq : mat = (List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b) := by
    have h1 := encode_eq_graphOfMat mat hmat
    cases n with
    | zero =>
      simp only [Nat.mul_zero, List.length_eq_zero_iff] at hmat_len; simp [hmat_len]
    | succ m =>
      have h2 := h1 ⟨0, Nat.zero_lt_succ m⟩
      unfold encode at h2
      rw [List.append_assoc, List.append_assoc] at h2
      exact (List.append_cancel_left (List.append_cancel_left h2)).symm
  have hcount_sum : countTrue mat = ∑ u : Fin n, G.degree u := by
    rw [hmat_eq, countTrue]
    have hflat : ∀ (L : List (Fin n)),
        (L.flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)).count true =
        (L.map fun a => G.degree a).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.count_append, ih, List.map_cons, List.sum_cons]
        congr 1
        rw [List.count_eq_length_filter]
        have hdeg : G.degree a = (Finset.univ.filter (fun b : Fin n => G.Adj a b)).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
        rw [hdeg]
        have hlen_f : (((List.finRange n).map fun b => decide (G.Adj a b)).filter (· == true)).length =
            ((List.finRange n).filter (fun b => decide (G.Adj a b))).length := by
          rw [List.filter_map, List.length_map]
          congr 2; funext b; simp
        rw [hlen_f]
        have hnd : ((List.finRange n).filter (fun b => decide (G.Adj a b))).Nodup :=
          (List.nodup_finRange n).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext b; simp
    rw [hflat (List.finRange n), ← Fin.sum_univ_def]
  rw [hcount_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rfl

private lemma checkTree_iff_isTree {n : ℕ} (hn : 0 < n) (mat : Bits) (hmat : checkMatrix n mat = true) :
    checkTree n mat = true ↔ (graphOfMat n mat hmat).IsTree := by
  let G := graphOfMat n mat hmat
  rw [SimpleGraph.isTree_iff_connected_and_card]
  simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, id_eq]
  rw [countTrue_mat_eq_twice_edges mat hmat]
  have hcardV : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcardV]
  have hconn_iff : (∀ x ∈ bfsIter n mat n (initVis n 0), x = true) ↔ G.Connected := by
    have hlen : (bfsIter n mat n (initVis n 0)).length = n :=
      bfsIter_length n mat n (initVis n 0) (by simp [initVis])
    have hall_iff : (∀ x ∈ bfsIter n mat n (initVis n 0), x = true) ↔
        ∀ v : Fin n, (bfsIter n mat n (initVis n 0)).getD v.val false = true := by
      constructor
      · intro hall v
        have hv : v.val < (bfsIter n mat n (initVis n 0)).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
        exact hall _ (List.getElem_mem hv)
      · intro hget x hx
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        have h := hget ⟨i, by omega⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
    rw [hall_iff]
    constructor
    · intro hreach
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      refine ⟨fun a b => ?_⟩
      rcases (bfsIter_iff_walk mat hmat ⟨0, hn⟩ n a).mp (hreach a) with ⟨pa, _⟩
      rcases (bfsIter_iff_walk mat hmat ⟨0, hn⟩ n b).mp (hreach b) with ⟨pb, _⟩
      exact ⟨pa.reverse.append pb⟩
    · intro hconn v
      rw [bfsIter_iff_walk mat hmat ⟨0, hn⟩ n v]
      rcases (hconn ⟨0, hn⟩ v).exists_isPath with ⟨p, hp⟩
      exact ⟨p, le_of_lt (by simpa using hp.length_lt)⟩
  rw [hconn_iff]
  constructor
  · rintro ⟨he, hc⟩; exact ⟨hc, by omega⟩
  · rintro ⟨hc, he⟩; exact ⟨by omega, hc⟩

private def metric (n : ℕ) (mat : Bits) (i j : ℕ) : ℕ :=
  ((List.range n).filter fun k => !((bfsIter n mat k (initVis n i)).getD j false)).length

private theorem metric_eq {n : ℕ} {m : Bits} (hm : checkMatrix n m = true)
    (hc : (graphOfMat n m hm).Connected) (a b : Fin n) :
    metric n m a.val b.val = (graphOfMat n m hm).dist a b := by
  let G := graphOfMat n m hm
  have h : ∀ k, (!((bfsIter n m k (initVis n a.val)).getD b.val false)) =
      decide (k < G.dist a b) := by
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', ← Bool.not_eq_true, bfsIter_iff_walk m hm a k b, decide_eq_true_eq]
    constructor
    · intro h
      by_contra! hle
      obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist a b
      exact h ⟨w,hw.trans_le hle⟩
    · rintro hlt ⟨w,hw⟩
      exact hlt.not_ge ((SimpleGraph.dist_le w).trans hw)
  unfold metric
  rw [funext h]
  apply zqch
  obtain ⟨w,hw⟩ := (hc a b).exists_isPath
  exact (SimpleGraph.dist_le w).trans (le_of_lt (by simpa using hw.length_lt))

private def ns (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).sum

private lemma ns_fin {n : ℕ} (f : ℕ → ℕ) :
    ns n f = ∑ i : Fin n, f i.val := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [ns, ← h, List.map_map, Fin.sum_univ_def]
  rfl

private def given (n root : ℕ) (m y : Bits) (x : ℕ) :=
  ns n fun i => if (!decide (i = root) && decide (zq4f y i = x)) then metric n m i x else 0

private def testRoutes (n root : ℕ) (m y : Bits) : Bool :=
  (List.range n).all fun i =>
    decide (zq4f y i < n) &&
      (decide (i = root) || decide (metric n m i (zq4f y i) = 1 + given n root m y i))

private theorem given_eq {n : ℕ} {m y : Bits} {p : Fin n → Fin n} {r : Fin n}
    (hm : checkMatrix n m = true) (hc : (graphOfMat n m hm).Connected)
    (hp : ∀ i : Fin n, zq4f y i.val = (p i).val) (x : Fin n) :
    given n r.val m y x.val = incoming (graphOfMat n m hm) p (Finset.univ.erase r) x := by
  unfold given incoming
  rw [ns_fin, ← Finset.sum_filter]
  have hs : Finset.univ.filter (fun i : Fin n =>
      (!decide (i.val = r.val) && decide (zq4f y i.val = x.val)) = true) =
      (Finset.univ.erase r).filter (fun i => p i = x) := by
    ext i
    simp [hp i, Fin.val_inj]
  rw [hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next he => rw [he, metric_eq hm hc]
  · rfl

private theorem routes_spec {n : ℕ} {m y : Bits} {p : Fin n → Fin n} {r : Fin n}
    (hm : checkMatrix n m = true) (hc : (graphOfMat n m hm).Connected)
    (hp : ∀ i : Fin n, zq4f y i.val = (p i).val) :
    testRoutes n r.val m y = true ↔ routes (graphOfMat n m hm) r p := by
  simp only [testRoutes, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, routes_iff]
  constructor
  · intro h x hx
    have hh := (h x.val x.isLt).2.resolve_left (fun he => hx (Fin.ext he))
    rw [hp x, metric_eq hm hc, given_eq (r := r) hm hc hp] at hh
    exact hh
  · intro h i hi
    let x : Fin n := ⟨i,hi⟩
    have e : zq4f y i = (p x).val := hp x
    refine ⟨e.trans_lt (p x).isLt, ?_⟩
    by_cases hr : x = r
    · exact Or.inl (congrArg Fin.val hr)
    right
    change metric n m x.val (zq4f y x.val) = 1 + given n r.val m y x.val
    rw [hp x, metric_eq hm hc, given_eq (r := r) hm hc hp, h x hr]

private def piece (s : Bits) (i k : ℕ) : Bits :=
  (List.range k).map fun j => s.getD (i+j) false

private lemma midPiece (s t u : Bits) : piece (s ++ t ++ u) s.length t.length = t := by
  apply List.ext_getElem
  · simp [piece]
  · intro i h1 h2
    simp only [piece, List.getElem_map, List.getElem_range]
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
    rfl

private def same (s t : Bits) :=
  decide (s.length = t.length) &&
    (List.range s.length).all fun i => s.getD i false == t.getD i false

private lemma same_iff (s t : Bits) : same s t = true ↔ s = t := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨he,h⟩
    apply List.ext_getElem he
    intro i hi hi'
    simpa [List.getD_eq_getElem?_getD, hi, hi'] using h i hi
  · rintro rfl
    simp

private def verify (x y : Bits) : Bool :=
  let n := zq4f x 0
  let r := zq4f x 1
  let hd := unary n ++ unary r
  let m := piece x hd.length (n*n)
  decide (r < n) && same x (hd ++ m) && checkMatrix n m && checkTree n m && testRoutes n r m y

private theorem accept {x y : Bits} (h : verify x y = true) : gathers x := by
  let n := zq4f x 0
  let r := zq4f x 1
  let hd := unary n ++ unary r
  let m := piece x hd.length (n*n)
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, same_iff] at h
  obtain ⟨⟨⟨⟨hr,he⟩,hm⟩,ht⟩,hy⟩ := h
  let a : Fin n := ⟨r,hr⟩
  have ht' : (graphOfMat n m hm).IsTree :=
    (checkTree_iff_isTree (Fin.pos a) m hm).mp ht
  have hlt : ∀ i : Fin n, zq4f y i.val < n := by
    intro i
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hy i.val
      (List.mem_range.mpr i.isLt))).1
  let p : Fin n → Fin n := fun i => ⟨_,hlt i⟩
  refine ⟨n, graphOfMat n m hm, a, ht', (encode_eq_graphOfMat m hm a).trans he.symm, ?_⟩
  exact wins_iff_routes.mpr ⟨p,(routes_spec (p := p) (r := a) (y := y) hm ht'.connected
    (fun _ => rfl)).mp hy⟩

private def certOf {n : ℕ} (p : Fin n → Fin n) : Bits :=
  ((List.finRange n).map (fun i => (p i).val)).flatMap zqa

private theorem cert_short {n : ℕ} (p : Fin n → Fin n) : (certOf p).length ≤ n*n := by
  unfold certOf
  rw [List.length_flatMap, List.map_map]
  have hb : ∀ x ∈ (List.finRange n).map (fun i => (zqa (p i).val).length), x ≤ n := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    rw [zqdd]
    exact (p a).isLt
  simpa [Function.comp_def] using List.sum_le_card_nsmul _ _ hb

private theorem complete {x : Bits} (h : gathers x) :
    ∃ y : Bits, y.length ≤ 1 * (x.length + 1)^2 ∧ verify x y = true := by
  obtain ⟨n,G,r,ht,rfl,hw⟩ := h
  obtain ⟨p,hp⟩ := wins_iff_routes.mp hw
  let m := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => decide (G.Adj a b)
  have hm : checkMatrix n m = true := checkMatrix_of_encode G
  have he : graphOfMat n m hm = G := by
    ext a b
    change matGet n m a.val b.val = true ↔ G.Adj a b
    unfold matGet
    rw [show m.getD (a.val * n + b.val) false = decide (G.Adj a b) from encode_mat_getD G a b,
      decide_eq_true_iff]
  have ht' : (graphOfMat n m hm).IsTree := he.symm ▸ ht
  have hc : ∀ i : Fin n, zq4f (certOf p) i.val = (p i).val := by
    intro i
    simp [certOf, List.getD_eq_getElem?_getD, i.isLt]
  have hy := (routes_spec (r := r) hm ht'.connected hc).mpr (show routes _ r p from he.symm ▸ hp)
  have enc : encode G r = unary n ++ unary r.val ++ m := rfl
  refine ⟨certOf p, (cert_short p).trans ?_, ?_⟩
  · have hh : n ≤ (encode G r).length + 1 := by
      simp only [enc, unary, List.length_append, List.length_replicate]
      omega
    rw [one_mul, pow_two]
    exact Nat.mul_le_mul hh hh
  · have e0 : zq4f (encode G r) 0 = n := by
      rw [enc, List.append_assoc]
      exact zq9e n _ 0
    have e1 : zq4f (encode G r) 1 = r.val := by
      rw [enc, List.append_assoc]
      change zq4f (zqa n ++ (zqa r.val ++ m)) 1 = r.val
      rw [zq9e]
      exact zq9e _ _ 0
    have em : piece (encode G r) (unary n ++ unary r.val).length (n*n) = m := by
      have hL : m.length = n*n := encode_mat_length G
      rw [enc, ← hL]
      simpa only [List.append_nil] using midPiece (unary n ++ unary r.val) m []
    have htB := (checkTree_iff_isTree (Fin.pos r) m hm).mpr ht'
    simp only [verify, e0, e1, em, Bool.and_eq_true, decide_eq_true_eq, same_iff]
    exact ⟨⟨⟨⟨r.isLt, enc⟩,hm⟩,htB⟩,hy⟩

section Combinators
open Turing
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0413a3244140e3912f3652b69afb79e98a5378ba/proofs/mo-314508.lean (via LTS Wiki)
theorem padd {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp zq33

theorem pmul {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp zq1u

theorem psub {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp zq31

theorem pdiv {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp zq45

theorem pmod {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp zq7k

theorem ple {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp zq21

theorem plt {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp zq49

theorem peq {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

theorem pget {f : α → List Bool} {g : α → ℕ} (hf : zq0 ea id f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp zq5i



theorem plen {s : α → Bits} (hs : zq0 ea id s) :
    zq0 ea zq2 (fun x => (s x).length) := hs.comp (zq1b (id : Bits → Bits))

theorem pfield {s : α → Bits} (hs : zq0 ea id s) {i : α → ℕ} (hi : zq0 ea zq2 i) :
    zq0 ea zq2 (fun x => zq4f (s x) (i x)) := (hs.prodMk hi).comp zq6l

theorem psum {n : α → ℕ} (hn : zq0 ea zq2 n)
    {f : α × ℕ → ℕ} (hf : zq0 (zq6 ea zq2) zq2 f) :
    zq0 ea zq2 (fun x => ns (n x) (fun i => f (x,i))) := by
  refine (plen (hn.zq7t (hf.comp (zq92 true)))).of_eq fun x => ?_
  simp [List.length_flatMap, ns]

theorem count_poly : zq0 (id : Bits → Bits) zq2 countTrue := by
  refine (zq7r (fun b : Bool => if b then some () else none)).zq8m ?_
  intro x
  induction x with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [countTrue] at ih ⊢ <;> exact ih

theorem all_poly : zq0 (id : Bits → Bits) encodeBool (fun s => s.all id) := by
  refine (peq count_poly (zq1b (id : Bits → Bits))).of_eq fun x => ?_
  have h : ∀ l : Bits, countTrue l ≤ l.length := fun l => List.count_le_length
  induction x with
  | nil => rfl
  | cons b l ih =>
    cases b
    · have h' : countTrue l < l.length + 1 := Nat.lt_succ_of_le (h l)
      simp [countTrue] at h' ⊢
      omega
    · simp [countTrue] at ih ⊢; exact ih

variable [Finite αΓ] {s t : α → Bits} {n i j k : α → ℕ}

theorem ppiece (hs : zq0 ea id s) (hi : zq0 ea zq2 i) (hk : zq0 ea zq2 k) :
    zq0 ea id (fun x => piece (s x) (i x) (k x)) :=
  hk.zqcz (pget (zq3n.comp hs) (padd (zq3n.comp hi) zq3m))

theorem psame (hs : zq0 ea id s) (ht : zq0 ea id t) :
    zq0 ea encodeBool (fun x => same (s x) (t x)) :=
  (peq (plen hs) (plen ht)).and ((plen hs).forall_lt
    ((pget (zq3n.comp hs) zq3m).zqdv (pget (zq3n.comp ht) zq3m)))

omit [Finite αΓ] in
theorem pmatGet (hn : zq0 ea zq2 n) (hs : zq0 ea id s)
    (hi : zq0 ea zq2 i) (hj : zq0 ea zq2 j) :
    zq0 ea encodeBool (fun x => matGet (n x) (s x) (i x) (j x)) :=
  pget hs (padd (pmul hi hn) hj)

theorem pcheck (hn : zq0 ea zq2 n) (hs : zq0 ea id s) :
    zq0 ea encodeBool (fun x => checkMatrix (n x) (s x)) := by
  have cn : zq0 (zq6 ea zq2) zq2 (fun a : α × ℕ => n a.1) := zq3n.comp hn
  have cs : zq0 (zq6 ea zq2) id (fun a : α × ℕ => s a.1) := zq3n.comp hs
  have diag := (pmatGet cn cs zq3m zq3m).not
  have a : zq0 (zq6 (zq6 ea zq2) zq2) zq2 (fun x : (α × ℕ) × ℕ => x.1.2) := zq3n.comp zq3m
  have ab := pmatGet (zq3n.comp cn) (zq3n.comp cs) a zq3m
  have ba := pmatGet (zq3n.comp cn) (zq3n.comp cs) zq3m a
  refine ((peq (plen hs) (pmul hn hn)).and (hn.forall_lt (diag.and
    (cn.forall_lt (ab.zqdv ba))))).of_eq fun x => ?_
  simp only [checkMatrix, Function.comp_apply]
  have e (a b : Bool) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
  simp only [e]

theorem pstep (hn : zq0 ea zq2 n) (hs : zq0 ea id s) (ht : zq0 ea id t) :
    zq0 ea id (fun x => bfsStep (n x) (s x) (t x)) := by
  have cn : zq0 (zq6 ea zq2) zq2 (fun a : α × ℕ => n a.1) := zq3n.comp hn
  have cs : zq0 (zq6 ea zq2) id (fun a : α × ℕ => s a.1) := zq3n.comp hs
  have ct : zq0 (zq6 ea zq2) id (fun a : α × ℕ => t a.1) := zq3n.comp ht
  have a : zq0 (zq6 (zq6 ea zq2) zq2) zq2 (fun x : (α × ℕ) × ℕ => x.1.2) := zq3n.comp zq3m
  exact hn.zqcz ((pget ct zq3m).or (cn.exists_lt ((pget (zq3n.comp ct) zq3m).and
    (pmatGet (zq3n.comp cn) (zq3n.comp cs) zq3m a))))

theorem pbfs (hn : zq0 ea zq2 n) (hs : zq0 ea id s) (hk : zq0 ea zq2 k)
    (hi : zq0 ea zq2 i) :
    zq0 ea id (fun x => bfsIter (n x) (s x) (k x) (initVis (n x) (i x))) := by
  let init (x : α) := initVis (n x) (i x)
  let step (q : (α × ℕ) × Bits) := bfsStep (n q.1.1) (s q.1.1) q.2
  have hinit : zq0 ea id init := hn.zqcz (peq zq3m (zq3n.comp hi))
  have hstep : zq0 (zq6 (zq6 ea zq2) id) id step :=
    pstep (zq3n.comp (zq3n.comp hn)) (zq3n.comp (zq3n.comp hs)) zq3m
  have it : ∀ x j, zq1j step init x j = bfsIter (n x) (s x) j (init x) := by
    intro x j
    have h : ∀ l v, bfsIter (n x) (s x) (l+1) v =
        bfsStep (n x) (s x) (bfsIter (n x) (s x) l v) := by
      intro l
      induction l with
      | zero => intro v; rfl
      | succ l ih => intro v; exact ih _
    induction j with
    | zero => rfl
    | succ j ih => rw [zq70, ih, h]
  obtain ⟨B,hB⟩ := hn.zq57
  refine (hk.zq7h hinit hstep B ?_).of_eq (fun x => it x _)
  intro x j _
  rw [it, bfsIter_length _ _ _ _ (by simp [init,initVis])]
  simpa only [zq3u] using hB x

theorem pmetric (hn : zq0 ea zq2 n) (hs : zq0 ea id s)
    (hi : zq0 ea zq2 i) (hj : zq0 ea zq2 j) :
    zq0 ea zq2 (fun x => metric (n x) (s x) (i x) (j x)) :=
  hn.zqcs (pget (pbfs (zq3n.comp hn) (zq3n.comp hs) zq3m (zq3n.comp hi))
    (zq3n.comp hj)).not

theorem ptree (hn : zq0 ea zq2 n) (hs : zq0 ea id s) :
    zq0 ea encodeBool (fun x => checkTree (n x) (s x)) :=
  (peq (hs.comp count_poly) (pmul (zq7y 2) (psub hn (zq7y 1)))).and
    ((pbfs hn hs hn (zq7y 0)).comp all_poly)

theorem pgiven (hn : zq0 ea zq2 n) (hr : zq0 ea zq2 i)
    (hs : zq0 ea id s) (ht : zq0 ea id t) (hj : zq0 ea zq2 j) :
    zq0 ea zq2 (fun x => given (n x) (i x) (s x) (t x) (j x)) :=
  psum hn (zq0.ite (((peq zq3m (zq3n.comp hr)).not).and
    (peq (pfield (zq3n.comp ht) zq3m) (zq3n.comp hj)))
      (pmetric (zq3n.comp hn) (zq3n.comp hs) zq3m (zq3n.comp hj)) (zq7y 0))

theorem proutes (hn : zq0 ea zq2 n) (hr : zq0 ea zq2 i)
    (hs : zq0 ea id s) (ht : zq0 ea id t) :
    zq0 ea encodeBool (fun x => testRoutes (n x) (i x) (s x) (t x)) := by
  have N : zq0 (zq6 ea zq2) zq2 (fun a : α × ℕ => n a.1) := zq3n.comp hn
  have R : zq0 (zq6 ea zq2) zq2 (fun a : α × ℕ => i a.1) := zq3n.comp hr
  have Y : zq0 (zq6 ea zq2) id (fun a : α × ℕ => t a.1) := zq3n.comp ht
  have M : zq0 (zq6 ea zq2) id (fun a : α × ℕ => s a.1) := zq3n.comp hs
  have P := pfield Y zq3m
  exact hn.forall_lt ((plt P N).and ((peq zq3m R).or
    (peq (pmetric N M zq3m P) (padd (zq7y 1) (pgiven N R M Y zq3m)))))

theorem pverify (hs : zq0 ea id s) (ht : zq0 ea id t) :
    zq0 ea encodeBool (fun x => verify (s x) (t x)) := by
  have N := pfield hs (zq7y 0)
  have R := pfield hs (zq7y 1)
  have D := zqi3 (N.comp zq68) (R.comp zq68)
  have M := ppiece hs (plen D) (pmul N N)
  exact ((((plt R N).and (psame hs (zqi3 D M))).and
    (pcheck N M)).and (ptree N M)).and (proutes N R M ht)

end Combinators

private theorem verify_poly : poly paired (fun b => [b]) (fun q => verify q.1 q.2) := by
  apply zqgi.zqd2
  have I : zq0 paired id paired := (zq12 (id : Bits → Bits)).zq8m (fun _ => rfl)
  have L : zq0 paired zq2 (fun q => q.1.length) := by
    refine (pfield I (zq7y 0)).of_eq ?_
    rintro ⟨x,y⟩
    unfold paired
    rw [List.append_assoc]
    exact zq9e _ _ 0
  have D : zq0 paired zq2 (fun q => (unary q.1.length).length) := plen (L.comp zq68)
  have X : zq0 paired id Prod.fst := by
    refine (ppiece I D L).of_eq ?_
    rintro ⟨x,y⟩
    exact midPiece _ x y
  have Y : zq0 paired id Prod.snd := by
    have K := padd D L
    refine (ppiece I K (psub (plen I) K)).of_eq ?_
    rintro ⟨x,y⟩
    have h := midPiece (unary x.length ++ x) y []
    simpa [paired, ← Nat.add_assoc] using h
  exact pverify X Y

theorem membership : inNP gathers := by
  refine ⟨fun p => verify p.1 p.2, 1, 2, verify_poly, fun x => ⟨complete, ?_⟩⟩
  rintro ⟨y,_,h⟩
  exact accept h

end Frog
namespace Frog
open Finset Function
open scoped Classical
variable {V : Type} [Fintype V]

structure Flow (V : Type) [Fintype V] where
  r : V
  p : V → V
  w : V → ℕ
  fix : p r = r
  zero : w r = 0
  law : ∀ x, 1 + ∑ y, (if p y = x then w y else 0) =
      if x = r then Fintype.card V else w x

namespace Flow
variable (F : Flow V) {x y z : V}

theorem pos (h : x ≠ F.r) : 0 < F.w x := by
  have e := F.law x
  rw [if_neg h] at e
  omega

theorem grow (h : F.p x ≠ F.r) : F.w x < F.w (F.p x) := by
  have e := F.law (F.p x)
  rw [if_neg h] at e
  have m := single_le_sum (s := univ) (f := fun y => if F.p y = F.p x then F.w y else 0)
    (fun y _ => Nat.zero_le _) (mem_univ x)
  rw [if_pos rfl] at m
  omega

def reaches (x y : V) := ∃ k : ℕ, F.p^[k] x = y

theorem refl (x : V) : F.reaches x x := ⟨0,rfl⟩

theorem onward (h : F.reaches x y) (g : F.reaches y z) : F.reaches x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨b+a, by rwa [iterate_add_apply, ha]⟩

theorem split : F.reaches x y ↔ x = y ∨ F.reaches (F.p x) y := by
  constructor
  · rintro ⟨_ | n,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n,h⟩
  · rintro (rfl | ⟨n,h⟩)
    · exact F.refl _
    · exact ⟨n+1,h⟩

theorem growth {i : ℕ} (h : F.p^[i] x ≠ F.r) : F.w x + i ≤ F.w (F.p^[i] x) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [iterate_succ_apply'] at h ⊢
    have := F.grow h
    specialize ih (fun e => h (by rw [e,F.fix]))
    omega

theorem weight_le (h : F.reaches x y) (hy : y ≠ F.r) : F.w x ≤ F.w y := by
  obtain ⟨i,rfl⟩ := h
  exact (Nat.le_add_right _ _).trans (F.growth hy)

theorem compare (h : F.reaches x y) (g : F.reaches x z) : F.reaches y z ∨ F.reaches z y := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  rcases le_total a b with e | e
  · exact Or.inl ⟨b-a,by rw [← iterate_add_apply, Nat.sub_add_cancel e]⟩
  · exact Or.inr ⟨a-b,by rw [← iterate_add_apply, Nat.sub_add_cancel e]⟩

theorem root_only (h : F.reaches F.r x) : x = F.r := by
  obtain ⟨i,rfl⟩ := h
  exact iterate_fixed F.fix i

noncomputable def below (x : V) := univ.filter fun u => F.reaches u x

theorem mem_below {u : V} : u ∈ F.below x ↔ F.reaches u x := by simp [below]

theorem card_below (h : x ≠ F.r) : (F.below x).card = F.w x := by
  have hx := (F.mem_below).mpr (F.refl x)
  have ht : ∀ v ∈ F.below x, v ≠ F.r := by
    rintro v hv rfl
    exact h (F.root_only (F.mem_below.mp hv))
  have hsum : ∑ v ∈ F.below x, (1 + ∑ u, if F.p u = v then F.w u else 0) =
      ∑ v ∈ F.below x, F.w v := by
    apply sum_congr rfl
    intro v hv
    rw [F.law, if_neg (ht v hv)]
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_comm] at hsum
  have he : (univ.filter fun u => F.p u ∈ F.below x) = (F.below x).erase x := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_erase, mem_below]
    constructor
    · intro hu
      refine ⟨?_, F.split.mpr (Or.inr hu)⟩
      rintro rfl
      have hn : F.p u ≠ F.r := fun e => h (F.root_only (e ▸ hu))
      exact (F.grow hn).not_ge (F.weight_le hu h)
    · exact fun hu => (F.split.mp hu.2).resolve_left hu.1
  have hs : ∀ u, (∑ v ∈ F.below x, if F.p u = v then F.w u else 0) =
      if F.p u ∈ F.below x then F.w u else 0 := fun u => by simp
  simp_rw [hs] at hsum
  rw [← sum_filter, he] at hsum
  exact Nat.add_right_cancel (hsum.trans (add_sum_erase _ _ hx).symm)

theorem anti_sum (s : Finset V) (hn : ∀ u ∈ s, u ≠ F.r)
    (ha : ∀ u ∈ s, ∀ v ∈ s, F.reaches u v → u = v)
    (t : Finset V) (ht : ∀ u ∈ s, ∀ v, F.reaches v u → v ∈ t) :
    ∑ u ∈ s, F.w u ≤ t.card := by
  have h : ∀ u ∈ s, F.w u = (F.below u).card := fun u hu => (F.card_below (hn u hu)).symm
  rw [sum_congr rfl h, ← card_biUnion]
  · apply card_le_card
    intro v hv
    obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hv
    exact ht u hu v (F.mem_below.mp hv)
  · intro u hu v hv hne
    apply disjoint_left.mpr
    intro z hzu hzv
    rcases F.compare (F.mem_below.mp hzu) (F.mem_below.mp hzv) with e|e
    · exact hne (ha u hu v hv e)
    · exact hne (ha v hv u hu e).symm

theorem last (h : x ≠ F.r) : ∃ y, F.reaches x y ∧ y ≠ F.r ∧ F.p y = F.r := by
  let s := univ.filter fun y => F.reaches x y ∧ y ≠ F.r
  have hs : x ∈ s := mem_filter.mpr ⟨mem_univ _, F.refl _, h⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image s F.w ⟨x,hs⟩
  obtain ⟨_,e,hn⟩ := mem_filter.mp hy
  refine ⟨y,e,hn,?_⟩
  by_contra he
  exact (F.grow he).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _, F.onward e ⟨1,rfl⟩, he⟩))

theorem total : ∑ y ∈ univ.filter (fun y => F.p y = F.r), F.w y = Fintype.card V - 1 := by
  have e := F.law F.r
  rw [if_pos rfl, ← sum_filter] at e
  omega

theorem last_unique (hy : y ≠ F.r) (hz : z ≠ F.r) (h : F.reaches x y)
    (g : F.reaches x z) (e : F.p y = F.r) (d : F.p z = F.r) : y = z := by
  rcases F.compare h g with h'|h'
  · exact (F.split.mp h').resolve_right (fun k => hz (F.root_only (e ▸ k)))
  · exact ((F.split.mp h').resolve_right (fun k => hy (F.root_only (d ▸ k)))).symm

end Flow
end Frog
namespace Frog
open Finset Function
open scoped Classical
variable {V : Type} [Fintype V] {F : Flow V}

def gap (a b : ℕ) := a-b+(b-a)

structure Spine (F : Flow V) where
  h : V → ℕ
  x : V → ℕ
  A : Finset ℕ
  root : h F.r = 0
  bound : ∀ u, h u ≤ 2
  inj : ∀ u v, h u = 0 → h v = 0 → x u = x v → u = v
  loc : ∀ u, h u = 2 → x u ∈ A
  step : ∀ u, u ≠ F.r → h u ≠ 1 → h (F.p u) ≠ 1 →
    (F.w u = 2 ∧ h u = 2) ∨ F.w u = gap (x u) (x (F.p u)) + h u + h (F.p u)

namespace Spine

def rad (D : ℕ) := D*(D+4)+6

def rare (A : Finset ℕ) (D s : ℕ) :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ k, 0 < k ∧ k ≤ D+1 ∧ gap (gap a b) (k*s) ≤ rad D

theorem triple (a b c : ℕ) :
    gap a c = gap a b + gap b c ∨ gap a b = gap b c + gap a c ∨
    gap a b + gap a c = gap b c := by unfold gap; omega

variable (S : Spine F) {D : ℕ}

def marked (D : ℕ) (u : V) :=
  S.h u = 1 ∨ (S.h u = 0 ∧ ∃ a ∈ S.A, gap a (S.x u) ≤ rad D)

def clean (D : ℕ) (v : V) := ∀ u, S.marked D u →
  ∀ j ≤ D, F.p^[j] u ≠ v

variable (sep : ∀ a ∈ S.A, ∀ b ∈ S.A, a ≠ b → rad D < gap a b)

private theorem stride {d t b c j k s : ℕ}
    (hlarge : j*(D+4)+2+D < s) (ht : s < t) (ht' : t ≤ s + D) (hb : b ≤ 2)
    (hor : d + 2 < k*t) (hk : 0 < k)
    (he : gap d (k*s) ≤ j*(D+4)+2)
    (hc : c + b = d + t ∨ d + b = t + c ∨ d + c + b = t) :
    (0 < c ∧ c ≤ (j+1)*(D+4)+2) ∨
    ∃ k', 0 < k' ∧ k' ≤ k+1 ∧ gap c (k'*s) ≤ (j+1)*(D+4)+2 ∧
      (b = 0 → c+2 ≤ k'*t) := by
  rw [Nat.succ_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_mul] at hor he
  unfold gap at *
  rcases hc with h|h|h
  · refine Or.inr ⟨k+1+1, by omega, le_rfl, ?_, ?_⟩ <;>
      simp only [Nat.succ_mul] <;> omega
  · cases k with
    | zero => simp at hor; omega
    | succ k =>
      refine Or.inr ⟨k+1, by omega, by omega, ?_, ?_⟩ <;> omega
  · left; cases k with
    | zero => simp at hor; omega
    | succ k => rw [Nat.succ_mul] at he; omega

include sep in
set_option maxHeartbeats 1000000 in
theorem separated {u v : V} (hL : S.h (F.p u) = 2) (hM : S.h (F.p v) = 2)
    (hS : S.h v = 0) (hr : ¬ rare S.A D (F.w u)) (hc : S.clean D v)
    (hg : F.w v ≤ F.w u + D) (huv : F.reaches u v) : u = v := by
  by_contra hn
  let a := S.x (F.p u)
  have ha : a ∈ S.A := S.loc _ hL
  have big : rad D < F.w u := by
    by_contra! hh
    exact hr ⟨a,ha,a,ha,1,Nat.zero_lt_one,by omega,by simp [gap,hh]⟩
  have hv : v ≠ F.r := by
    rintro rfl
    rw [F.fix,S.root] at hM
    contradiction
  obtain ⟨m,he⟩ := (F.split.mp huv).resolve_left hn
  have l0 : F.p u ≠ F.r := by intro e; rw [e,S.root] at hL; contradiction
  have hu := F.grow l0
  have hm := F.growth (x := F.p u) (i := m) (by rwa [he])
  rw [he] at hm
  have md : m < D := by omega
  let dst := F.p v
  have hd : dst ≠ F.r := by intro e; rw [show F.p v = F.r from e,S.root] at hM; contradiction
  have e : F.p^[m+1] (F.p u) = dst := by rw [iterate_succ_apply', he]
  have H : ∀ j z, F.p^[j] (F.p u) = z → j ≤ m+1 →
      j = 0 ∨ (S.h z = 0 ∧ ∃ k, 0 < k ∧ k ≤ j ∧
        gap (gap a (S.x z)) (k*F.w u) ≤ j*(D+4)+2 ∧
        gap a (S.x z)+2 < k * F.w z) := by
    intro j
    induction j with
    | zero => exact fun _ _ _ => Or.inl rfl
    | succ j ih =>
      rintro z rfl hj
      let y := F.p^[j] (F.p u)
      rw [iterate_succ_apply']
      let z := F.p y
      have hreach : F.p^[m-j] y = v := by
        unfold y
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), he]
      have hy : y ≠ F.r := fun eq => hv (F.root_only ⟨m-j,eq ▸ hreach⟩)
      have ht : F.w u < F.w y := hu.trans_le (F.weight_le ⟨j,rfl⟩ hy)
      have ht' : F.w y ≤ F.w u + D := (F.weight_le ⟨_,hreach⟩ hv).trans hg
      have zn : z ≠ F.r := by
        intro hz
        have hpost : F.reaches z dst :=
          ⟨m-j,by unfold z y; rw [← iterate_succ_apply, ← iterate_add_apply,
            show (m-j+1)+j=m+1 by omega,e]⟩
        exact hd (F.root_only (hz ▸ hpost))
      have zclean : S.h z ≠ 2 → ¬S.marked D z := by
        intro h2 hmk
        by_cases h : j = m
        · have : y = v := by unfold y; rwa [h]
          exact h2 (by unfold z; rw [this]; exact hM)
        apply hc z hmk (m-j-1) (by omega)
        unfold z
        rw [← iterate_succ_apply, show (m-j-1).succ=m-j by omega, hreach]
      have h1 : S.h z ≠ 1 := fun h => zclean (by omega) (Or.inl h)
      have hb := S.bound z
      have ans : (0 < gap a (S.x z) ∧ gap a (S.x z) ≤ (j+1)*(D+4)+2) ∨
          ∃ k, 0 < k ∧ k ≤ j+1 ∧ gap (gap a (S.x z)) (k*F.w u) ≤ (j+1)*(D+4)+2 ∧
            (S.h z = 0 → gap a (S.x z)+2 ≤ k*F.w y) := by
        rcases ih y rfl (by omega) with rfl|⟨h0,k,hk,hk',hgap,hbound⟩
        · have hy' : y = F.p u := rfl
          have eq : F.w y = gap a (S.x z) + 2 + S.h z := by
            rw [(S.step y hy (by rw [hy',hL]; decide) h1).resolve_left (by unfold rad at big; omega), hy', hL]
            rfl
          right
          refine ⟨1,Nat.zero_lt_one,le_rfl,?_,?_⟩
          · simp only [Nat.zero_add,one_mul]
            unfold gap at *
            omega
          · intro h0
            rw [one_mul]
            omega
        · have ed : F.w y = gap (S.x y) (S.x z) + S.h z := by
            rw [(S.step y hy (by omega) h1).resolve_left (by omega), h0,Nat.add_zero]
          have q := triple a (S.x y) (S.x z)
          have tr : gap a (S.x z) + S.h z = gap a (S.x y) + F.w y ∨
              gap a (S.x y) + S.h z = F.w y + gap a (S.x z) ∨
              gap a (S.x y) + gap a (S.x z) + S.h z = F.w y := by omega
          have large : j*(D+4)+2+D < F.w u := by
            have h : rad D < F.w u := by
              by_contra! hh
              exact hr ⟨a,ha,a,ha,1,Nat.zero_lt_one,by omega,by simp [gap,hh]⟩
            have := Nat.mul_le_mul_right (D+4) (show j+1 ≤ D by omega)
            rw [Nat.succ_mul] at this
            unfold rad at h; omega
          rcases stride large ht ht' hb hbound hk hgap tr with h|⟨l,hl,hle,heq,hh⟩
          · exact Or.inl h
          · exact Or.inr ⟨l,hl,by omega,heq,hh⟩
      have hrad : (j+1)*(D+4)+2 ≤ rad D := by
        have := Nat.mul_le_mul_right (D+4) (show j+1 ≤ D by omega)
        unfold rad; omega
      rcases ans with h|⟨k,hk,hle,hg',hbr⟩
      · by_cases el : S.h z = 2
        · have ne : a ≠ S.x z := by intro he'; rw [he'] at h; unfold gap at h; omega
          exact False.elim ((sep a ha _ (S.loc _ el) ne).not_ge (h.2.trans hrad))
        · exact False.elim (zclean el (Or.inr ⟨by omega,a,ha,h.2.trans hrad⟩))
      · have el : S.h z ≠ 2 := fun h => hr ⟨a,ha,_,S.loc _ h,k,hk,by omega,hg'.trans hrad⟩
        have hz : S.h z = 0 := by omega
        exact Or.inr ⟨hz,k,hk,hle,hg', (hbr hz).trans_lt
          (Nat.mul_lt_mul_of_pos_left (F.grow zn) hk)⟩
  have := (H (m+1) _ e le_rfl).resolve_left (by omega)
  exact (show S.h dst ≠ 0 from by unfold dst; omega) this.1

end Spine
end Frog
namespace Frog
open Finset Function
open scoped Classical
variable {V : Type} [Fintype V] {F : Flow V}

theorem cover {α : Type} {s : Finset V} (I : Finset α) (P : V → α → Prop)
    (h : ∀ x ∈ s, ∃ i ∈ I, P x i) {m : ℕ}
    (q : ∀ i ∈ I, ∀ t : Finset V, (∀ x ∈ t, x ∈ s ∧ P x i) → t.card ≤ m) :
    s.card ≤ I.card * m := by
  let f := fun i => s.filter fun x => P x i
  have hs : s ⊆ I.biUnion f := by
    intro x hx
    obtain ⟨i,hi,e⟩ := h x hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,e⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := I) (f := fun i => (f i).card)
    (g := fun _ => m) (fun i hi => q i hi (f i) (fun _ hx => mem_filter.mp hx))

theorem cut {s : Finset V} (P : V → Prop) {m n : ℕ}
    (a : ∀ t : Finset V, (∀ x ∈ t, x ∈ s ∧ P x) → t.card ≤ m)
    (b : ∀ t : Finset V, (∀ x ∈ t, x ∈ s ∧ ¬P x) → t.card ≤ n) : s.card ≤ m+n := by
  rw [← card_filter_add_card_filter_not (s := s) P]
  exact Nat.add_le_add (a _ (fun _ hx => mem_filter.mp hx)) (b _ (fun _ hx => mem_filter.mp hx))

theorem injBound {α : Type} {s : Finset V} (T : Finset α) (f : V → α)
    (h : ∀ v ∈ s, f v ∈ T) (i : ∀ u ∈ s, ∀ v ∈ s, f u = f v → u = v) :
    s.card ≤ T.card := card_le_card_of_injOn f h (fun _ hu _ hv => i _ hu _ hv)

namespace Spine
variable (S : Spine F) {D P H : ℕ}
def hubs := univ.filter fun v => S.h v = 1
def outside := univ.filter fun v => S.h v ≠ 2 ∧ S.h (F.p v) = 2
def stray := univ.filter fun v => S.h v = 2 ∧ 1 < F.w v

def noise (M B D P H N : ℕ) :=
  B + (B+M*(2*rad D+1))*(D+1) +
  M*2*P + M*M*(D+1)*((2*rad D+1)*(M*2)) + (H/D+1)*(N/P)

theorem region {s : Finset V} {W : ℕ} (h0 : ∀ v ∈ s, S.h v = 0)
    (hm : ∀ v ∈ s, ∃ a ∈ S.A, gap a (S.x v) ≤ W) :
    s.card ≤ S.A.card * (2*W+1) := by
  apply cover S.A (fun v a => gap a (S.x v) ≤ W) hm
  intro a _ t ht
  refine (injBound (Icc (a-W) (a+W)) S.x ?_ ?_).trans ?_
  · intro v hv
    have := (ht v hv).2
    rw [mem_Icc]
    unfold gap at *
    omega
  · exact fun u hu v hv => S.inj u v (h0 _ (ht _ hu).1) (h0 _ (ht _ hv).1)
  · rw [Nat.card_Icc]; omega

theorem fibers {s : Finset V} (hs : ∀ v ∈ s, S.h v = 0 ∧ S.h (F.p v) = 2)
    (eq : ∀ u ∈ s, ∀ v ∈ s, F.w u = F.w v) : s.card ≤ S.A.card * 2 := by
  apply cover S.A (fun u a => S.x (F.p u) = a) (fun u hu => ⟨_,S.loc _ (hs u hu).2,rfl⟩)
  intro a _ t h
  have aux : ∀ u ∈ t, F.w u = gap (S.x u) a + 2 := by
    intro u hu
    obtain ⟨hm,e⟩ := h u hu
    obtain ⟨h1,h2⟩ := hs u hm
    have hn : u ≠ F.r := by rintro rfl; rw [F.fix,S.root] at h2; contradiction
    rw [(S.step u hn (by omega) (by omega)).resolve_left (by omega), e, h1,h2,Nat.add_zero]
  have ans := injBound (s := t) univ (fun u => decide (S.x u ≤ a)) (fun _ _ => mem_univ _)
    (by
      intro u hu v hv he
      have hh := eq u (h u hu).1 v (h v hv).1
      rw [aux u hu,aux v hv] at hh
      apply S.inj u v (hs u (h u hu).1).1 (hs v (h v hv).1).1
      simp only [decide_eq_decide] at he
      unfold gap at hh
      omega)
  simpa using ans

set_option maxHeartbeats 1400000 in
theorem count_out
    (sep : ∀ a ∈ S.A, ∀ b ∈ S.A, a ≠ b → rad D < gap a b)
    (hd : 0 < D) (hp : 0 < P) (hw : ∀ v, F.w v ≤ H) :
    S.outside.card ≤ noise S.A.card S.hubs.card D P H (Fintype.card V) := by
  let M := S.A.card
  let near := univ.filter (S.marked D)
  have hn : near.card ≤ S.hubs.card + M*(2*rad D+1) := by
    apply cut (fun v => S.h v = 1)
    · intro s hs
      exact (card_le_card (t := S.hubs) (fun u hu => mem_filter.mpr
        ⟨mem_univ _,(hs u hu).2⟩)).trans le_rfl
    · intro s hs
      have h := fun u hu => ((mem_filter.mp (hs u hu).1).2).resolve_left (hs u hu).2
      exact S.region (fun u hu => (h u hu).1) (fun u hu => (h u hu).2)
  have hdirty : (univ.filter fun v => ¬ S.clean D v).card ≤ (S.hubs.card+M*(2*rad D+1))*(D+1) := by
    let B := near ×ˢ range (D+1)
    refine (card_le_card (t := B.image fun p => F.p^[p.2] p.1) ?_).trans
      (card_image_le.trans ?_)
    · intro v hv
      have h := (mem_filter.mp hv).2
      unfold clean at h
      push Not at h
      obtain ⟨u,hu,j,hj,he⟩ := h
      exact mem_image.mpr ⟨(u,j),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,
        mem_range.mpr (by omega)⟩,he⟩
    · unfold B; rw [card_product, card_range]
      exact Nat.mul_le_mul_right _ hn
  have hout : S.outside.card ≤ S.hubs.card + (S.hubs.card+M*(2*rad D+1))*(D+1) +
      ((M*2)*P + M*M*(D+1)*((2*rad D+1)*(M*2)) + (H/D+1)*(Fintype.card V/P)) := by
    rw [add_assoc S.hubs.card]
    apply cut (fun v => S.h v = 1)
    · intro s hs
      exact (card_le_card (t := S.hubs) (fun u hu => mem_filter.mpr
        ⟨mem_univ _,(hs u hu).2⟩)).trans le_rfl
    intro a ha
    apply cut (fun v => ¬S.clean D v)
    · intro s hs
      exact (card_le_card (t := univ.filter fun v => ¬S.clean D v)
        (fun u hu => mem_filter.mpr ⟨mem_univ _,(hs u hu).2⟩)).trans hdirty
    intro b hb
    have Hs : ∀ v ∈ b, S.h v = 0 ∧ S.h (F.p v) = 2 := by
      intro v hv
      obtain ⟨hm,h1⟩ := ha v (hb _ hv).1
      obtain ⟨h2,h3⟩ := (mem_filter.mp hm).2
      have := S.bound v
      exact ⟨by omega,h3⟩
    rw [add_assoc, Nat.mul_comm (M*2) P]

    apply cut (fun v => F.w v < P)
    · intro s hs
      have e := cover (s := s) (range P) (fun v i => F.w v = i)
        (fun v hv => ⟨_,mem_range.mpr (hs v hv).2,rfl⟩) (m := M*2) (by
          intro i _ t ht
          exact S.fibers (fun v hv => Hs v (hs v (ht v hv).1).1)
            (fun _ hu _ hv => (ht _ hu).2.trans (ht _ hv).2.symm))
      rwa [card_range] at e
    intro c hc
    apply cut (fun v => rare S.A D (F.w v))
    · intro s hs
      let B := (S.A ×ˢ S.A) ×ˢ range (D+1)
      have e := cover (s := s) B
        (fun v i => gap (gap i.1.1 i.1.2) ((i.2+1)*F.w v) ≤ rad D)
        (m := (2*rad D+1)*(M*2)) (by
          intro v hv
          obtain ⟨a,ha,b,hb,k,hk,hle,he⟩ := (hs v hv).2
          cases k with
          | zero => omega
          | succ k => exact ⟨((a,b),k),mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,
              mem_range.mpr (by omega)⟩,he⟩) (by
          rintro ⟨⟨l,r⟩,k⟩ _ t ht
          let q := gap l r
          refine (cover (s := t) (Icc (q-rad D) (q+rad D))
            (fun v i => (k+1)*F.w v = i) ?_ (m := M*2) ?_).trans ?_
          · intro v hv
            have h : gap q ((k+1)*F.w v) ≤ rad D := (ht v hv).2
            refine ⟨_, mem_Icc.mpr ?_, rfl⟩
            unfold gap at h
            omega
          · intro i _ u hu
            exact S.fibers (fun v hv => Hs v (hc v (hs v (ht v (hu v hv).1).1).1).1)
              (fun v hv w hw => Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+1)
                ((hu v hv).2.trans (hu w hw).2.symm))
          · apply Nat.mul_le_mul_right
            rw [Nat.card_Icc]; omega)
      simpa [B,M] using e
    intro s hs
    have e := cover (s := s) (range (H/D+1)) (fun v i => F.w v / D = i)
      (m := Fintype.card V/P) (fun v _ => ⟨_,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hw v))),rfl⟩) (by
        intro i _ t ht
        have mem := fun v hv => (hc v (hs v (ht v hv).1).1).1
        have ht0 := fun v hv => Hs v (mem v hv)
        rw [Nat.le_div_iff_mul_le hp]
        have ec : t.card*P ≤ ∑ u ∈ t, F.w u := by
          simpa using sum_le_sum (s := t) (f := fun _ => P) (g := F.w)
            (fun u hu => le_of_not_gt (hc u (hs u (ht u hu).1).1).2)
        rw [← card_univ]
        refine ec.trans (F.anti_sum t ?_ ?_ _ (fun _ _ _ _ => mem_univ _))
        · intro u hu he
          have h := (ht0 u hu).2
          rw [he,F.fix,S.root] at h
          contradiction
        · intro u hu v hv huv
          apply S.separated sep (ht0 u hu).2 (ht0 v hv).2 (ht0 v hv).1
            (hs u (ht _ hu).1).2 (not_not.mp (hb v (mem v hv)).2) _ huv
          have h1 := Nat.div_add_mod (F.w u) D
          have h2 := Nat.div_add_mod (F.w v) D
          rw [(ht u hu).2] at h1
          rw [(ht v hv).2] at h2
          have := Nat.mod_lt (F.w v) hd
          omega)
    simpa using e
  simpa only [noise, M, add_assoc] using hout

end Spine
end Frog
namespace Frog.Spine
open Finset Function
open scoped Classical
variable {V : Type} [Fintype V] {F : Flow V} (S : Spine F)

theorem donor {x : V} (hx : S.h x = 2) (hw : 1 < F.w x) :
    ∃ y, F.p y = x ∧ y ≠ F.r := by
  have hr : x ≠ F.r := by intro e; rw [e,S.root] at hx; contradiction
  have e := F.law x
  rw [if_neg hr] at e
  by_contra! hn
  have h0 : (∑ y, if F.p y = x then F.w y else 0) = 0 := by
    apply sum_eq_zero
    intro y _
    split
    · next h => rw [hn y h,F.zero]
    · rfl
  omega

theorem seed {x : V} (hx : S.h x = 2) (hw : 1 < F.w x) :
    ∃ u ∈ S.outside, F.reaches u x := by
  induction h : F.w x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    obtain ⟨y,hy,hn⟩ := S.donor hx hw
    have hr : x ≠ F.r := by intro e; rw [e,S.root] at hx; contradiction
    have hg := F.grow (x := y) (by rwa [hy])
    rw [hy] at hg
    have e : F.reaches y x := ⟨1,hy⟩
    by_cases h2 : S.h y = 2
    · have h3 : 1 < F.w y := by
        rcases S.step y hn (by omega) (by rw [hy,hx]; decide) with e|e
        · omega
        rw [e, hy,h2,hx]
        omega
      obtain ⟨u,hu,he⟩ := ih _ (hg.trans_eq h) h2 h3 rfl
      exact ⟨u,hu,F.onward he e⟩
    · exact ⟨y,mem_filter.mpr ⟨mem_univ _,h2,by rwa [hy]⟩,e⟩

theorem escape :
    S.stray.card ≤ S.outside.card + (S.A.card*S.A.card+1)*S.outside.card := by
  let ll := univ.filter fun y => S.h y = 2 ∧ S.h (F.p y) = 2
  have h : S.stray ⊆ S.outside.image F.p ∪ ll.image F.p := by
    intro v hv
    obtain ⟨hv1,hv2⟩ := (mem_filter.mp hv).2
    obtain ⟨y,rfl,_⟩ := S.donor hv1 hv2
    by_cases hy : S.h y = 2
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy,hv1⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy,hv1⟩,rfl⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans ?_)))
  let T := insert 2 ((S.A ×ˢ S.A).image fun ab => gap ab.1 ab.2 + 2 + 2)
  have ht' : T.card ≤ S.A.card*S.A.card+1 := by
    unfold T
    apply (card_insert_le _ _).trans
    rw [← card_product]
    exact Nat.add_le_add_right card_image_le _
  refine (cover T (fun v w => F.w v = w) ?_ ?_).trans (Nat.mul_le_mul_right _ ht')
  · intro v hv
    obtain ⟨h1,h2⟩ := (mem_filter.mp hv).2
    have hn : v ≠ F.r := by rintro rfl; rw [S.root] at h1; contradiction
    refine ⟨F.w v,?_,rfl⟩
    rcases S.step v hn (by omega) (by omega) with e|e
    · exact mem_insert.mpr (Or.inl e.1)
    · exact mem_insert.mpr (Or.inr (mem_image.mpr
        ⟨(S.x v,S.x (F.p v)),mem_product.mpr ⟨S.loc _ h1,S.loc _ h2⟩,
          by rw [e,h1,h2]⟩))
  intro i _ t ht
  have hs : ∀ v ∈ t, ∃ u ∈ S.outside, F.reaches u v := by
    intro v hv
    apply S.seed (mem_filter.mp (ht v hv).1).2.1
    obtain ⟨h1,h2⟩ := (mem_filter.mp (ht v hv).1).2
    have hn : v ≠ F.r := by rintro rfl; rw [S.root] at h1; contradiction
    rcases S.step v hn (by omega) (by omega) with e|e <;> omega
  have hne : ∀ u ∈ t, u ≠ F.r := by
    intro u hu he
    have h := (mem_filter.mp (ht u hu).1).2.1
    rw [he,S.root] at h
    contradiction
  have unique : ∀ u ∈ t, ∀ v ∈ t, F.reaches u v → u = v := by
    intro u hu v hv e
    obtain ⟨j,rfl⟩ := e
    have hg := F.growth (hne _ hv)
    rw [(ht u hu).2,(ht _ hv).2] at hg
    rw [show j = 0 by omega]
    rfl
  letI : Nonempty V := ⟨F.r⟩
  choose! f hf hr using hs
  apply injBound S.outside f hf
  intro u hu v hv he
  have h1 := hr u hu
  rw [he] at h1
  rcases F.compare h1 (hr v hv) with h|h
  · exact unique u hu v hv h
  · exact (unique v hv u hu h).symm

end Frog.Spine
namespace Frog
open Finset Function
open scoped Classical
variable {V I B : Type} [Fintype V] [Fintype I] [Fintype B] {F : Flow V}

structure Tall {F : Flow V} (S : Spine F) (H : ℕ) : Prop where
  rt : S.x F.r = H
  rangeX : ∀ v, 1 ≤ S.x v ∧ S.x v ≤ H
  side : ∀ v, S.h v ≠ 0 → 2*S.x v + 8 ≤ H
  le : ∀ v, F.w v ≤ gap (S.x v) (S.x (F.p v)) + S.h v + S.h (F.p v)
  exactS : ∀ v, S.h v = 0 ∨ S.h (F.p v) = 0 →
    F.w v = gap (S.x v) (S.x (F.p v)) + S.h v + S.h (F.p v)

namespace Tall
variable {S : Spine F} {H : ℕ} (T : Tall S H)
include T

theorem cap (v : V) (h : S.h v = 0) (hy : H < 2*S.x v) :
    F.w v ≤ S.x v + 1 ∧ (F.w v > S.x v → S.x (F.p v) = 1 ∧ S.h (F.p v) = 2) := by
  have := T.le v
  have ht := S.bound (F.p v)
  have h1 := T.rangeX (F.p v)
  have h2 := T.side (F.p v)
  unfold gap at *
  by_cases he : S.h (F.p v) = 0
  · omega
  specialize h2 he
  omega

theorem long (v : V) (x : S.x v = 1) (h : S.h v ≠ 0) (hw : H + 4 < 2*F.w v) :
    S.h (F.p v) = 0 ∧ F.w v + 1 = S.x (F.p v) + S.h v := by
  have e := T.le v
  have hl := T.rangeX (F.p v)
  have hb := S.bound v
  have hb' := S.bound (F.p v)
  have h0 : S.h (F.p v) = 0 := by
    by_contra hn
    have := T.side _ hn
    unfold gap at e
    omega
  have he := T.exactS v (Or.inr h0)
  unfold gap at he
  omega

theorem terminal (v : V) (x : S.x v = 1) (h : S.h v = 1) (hw : H+4 < 2*F.w v) :
    ∃ z, F.reaches v z ∧ z ≠ F.r ∧ F.p z = F.r ∧ H ≤ F.w z ∧
      (F.w z = H → F.p v = F.r) ∧ (∀ t, F.reaches v t → S.h t = 1 → v = t) := by
  have hn : v ≠ F.r := by rintro rfl; rw [S.root] at h; contradiction
  obtain ⟨h0,e⟩ := T.long v x (by omega) hw
  by_cases hr : F.p v = F.r
  · rw [hr,T.rt] at e
    refine ⟨v,F.refl _,hn,hr,by omega,(fun _ => hr),?_⟩
    intro t ht h1
    apply (F.split.mp ht).resolve_right
    rw [hr]
    intro g
    rw [F.root_only g, S.root] at h1
    contradiction
  let z := F.p (F.p v)
  have hg := F.grow hr
  obtain ⟨a,b⟩ := T.cap _ h0 (by omega)
  obtain ⟨hx,hz⟩ := b (by omega)
  have zn : z ≠ F.r := by intro he; change S.h z = 2 at hz; rw [he,S.root] at hz; contradiction
  have hz' : F.w (F.p v) < F.w z := F.grow zn
  obtain ⟨h1,e1⟩ := T.long z hx (by unfold z; omega) (by omega)
  change S.h z = 2 at hz
  have hpr : F.p z = F.r := by
    by_contra hpr
    have := (T.cap _ h1 (by omega)).1
    have := F.grow hpr
    omega
  rw [hpr,T.rt] at e1
  refine ⟨z,⟨2,rfl⟩,zn,hpr,by omega,by omega,?_⟩
  intro t ht h2
  rcases F.split.mp ht with e|e
  · exact e
  rcases F.split.mp e with e|e
  · rw [← e] at h2; omega
  change F.reaches z t at e
  rcases F.split.mp e with e|e
  · rw [← e] at h2; omega
  rw [hpr] at e
  rw [F.root_only e, S.root] at h2; contradiction

theorem all_bins {b : B → V} (hs : Fintype.card V = H * Fintype.card B + 1)
    (inj : Injective b) (hx : ∀ j, S.x (b j) = 1) (hb : ∀ j, S.h (b j) = 1)
    (hw : ∀ j, H+4 < 2 * F.w (b j)) :
    (∀ j, F.p (b j) = F.r ∧ F.w (b j) = H) ∧
    (∀ z, z ≠ F.r → F.p z = F.r → ∃ j, b j = z) := by
  choose f hf hn he hl hs' ha using fun j => T.terminal (b j) (hx j) (hb j) (hw j)
  have hne : ∀ j, b j ≠ F.r := by
    intro j e; have := hb j; rw [e,S.root] at this; contradiction
  have hsum : ∀ u v z, b u ≠ b v → F.reaches (b u) z → F.reaches (b v) z →
      z ≠ F.r → H+1 < F.w z := by
    intro u v z hne' hu hv hz
    have t := F.anti_sum {b u,b v} (by simp [hne]) (by
      intro a hat c hc hr
      simp only [mem_insert,mem_singleton] at hat hc
      rcases hat with rfl|rfl <;> rcases hc with rfl|rfl <;> exact ha _ _ hr (hb _))
      (F.below z) (by
        intro a hat c hc
        apply F.mem_below.mpr
        simp only [mem_insert,mem_singleton] at hat
        rcases hat with rfl|rfl
        · exact F.onward hc hu
        · exact F.onward hc hv)
    rw [sum_pair hne',F.card_below hz] at t
    have := hw u
    have := hw v
    omega
  have fi : Injective f := by
    intro u v eq
    by_contra h
    have e := hsum u v (f v) (inj.ne h) (eq ▸ hf u) (hf v) (hn v)
    have eq' := T.le (f v)
    rw [he,T.rt,S.root] at eq'
    have := T.rangeX (f v)
    have := S.bound (f v)
    unfold gap at eq'
    omega
  let L := univ.filter fun v => F.p v = F.r
  have sub : univ.image f ⊆ L := by
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,he i⟩
  have tot : ∑ v ∈ L, F.w v = H * Fintype.card B := by
    unfold L; rw [F.total, hs, Nat.add_sub_cancel]
  have low : ∑ _i : B, H ≤ ∑ i, F.w (f i) := sum_le_sum (fun i _ => hl i)
  have up := sum_le_sum_of_subset (f := F.w) sub
  rw [sum_image fi.injOn, tot] at up
  rw [sum_const, card_univ, smul_eq_mul,mul_comm] at low
  have eqw : ∀ i, F.w (f i) = H := by
    intro i
    by_contra h
    have e := sum_lt_sum (s := univ) (f := fun _ : B => H) (g := fun j => F.w (f j))
      (fun j _ => hl j) ⟨i,mem_univ _,lt_of_le_of_ne (hl i) (Ne.symm h)⟩
    rw [sum_const, card_univ,smul_eq_mul,mul_comm] at e
    omega
  have eqf : ∀ i, b i = f i :=
    fun i => F.last_unique (hne i) (hn i) (F.refl _) (hf i) (hs' i (eqw i)) (he i)
  refine ⟨fun j => ⟨hs' j (eqw j),by rw [eqf,eqw]⟩,?_⟩
  intro z hzr hz
  have hzL : z ∈ L := mem_filter.mpr ⟨mem_univ _,hz⟩
  by_contra! h
  have hide : z ∉ univ.image f := by
    rintro e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact h i (eqf i)
  have heavy := sum_le_sum_of_subset (f := F.w) (insert_subset hzL sub)
  rw [sum_insert hide, sum_image fi.injOn,tot] at heavy
  have := F.pos hzr
  omega

end Tall
end Frog
namespace Frog
open Finset Function
open scoped Classical
variable {V I B : Type} [Fintype V] [Fintype I] [Fintype B] {F : Flow V}

def fits (t : I → ℕ) (d : B → ℕ) :=
  ∃ f : I → B, ∀ j, ∑ i ∈ univ.filter (fun i => f i = j), t i ≤ d j

theorem Tall.extract {S : Spine F} {H M : ℕ} (T : Tall S H)
    (tot : Fintype.card V = H * Fintype.card B + 1)
    (t : I → ℕ) (d : B → ℕ) (i : I → V) (b : B → V)
    (inj : Injective b) (hx : ∀ j, S.x (b j) = 1) (hb : ∀ j, S.h (b j) = 1)
    (hi : ∀ a, i a ≠ F.r)
    (C : I → Finset V) (L : B → Finset V)
    (ds : Set.PairwiseDisjoint Set.univ C)
    (dl : ∀ j a, Disjoint (L j) (C a))
    (cl : ∀ j, (L j).card + M*d j = H)
    (cc : ∀ a, (C a).card = M*t a)
    (sl : ∀ j, L j ⊆ F.below (b j) ∪ S.stray)
    (sc : ∀ a, C a ⊆ F.below (i a) ∪ S.stray)
    (heavy : ∀ j, 2*(M*d j + M) + 4 ≤ H) (tiny : S.stray.card < M) :
    fits t d := by
  have hne : ∀ j, b j ≠ F.r := by
    intro j he; have := hb j; rw [he,S.root] at this; contradiction
  have hw : ∀ j, H+4 < 2*F.w (b j) := by
    intro j
    have le := (card_le_card (sl j)).trans (card_union_le _ _)
    rw [F.card_below (hne j)] at le
    have := heavy j
    have := cl j
    omega
  obtain ⟨h1,h2⟩ := T.all_bins tot inj hx hb hw
  have h3 : ∀ a, ∃ j, F.reaches (i a) (b j) := by
    intro a
    obtain ⟨z,hz,hr,he⟩ := F.last (hi a)
    obtain ⟨j,rfl⟩ := h2 z hr he
    exact ⟨j,hz⟩
  choose f hf using h3
  refine ⟨f,fun j => ?_⟩
  let A := univ.filter (fun a => f a = j)
  have sub : L j ∪ A.biUnion C ⊆ F.below (b j) ∪ S.stray := by
    apply union_subset (sl j)
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp (sc a hx) with h|h
    · have h' := hf a
      rw [(mem_filter.mp ha).2] at h'
      exact mem_union_left _ (F.mem_below.mpr (F.onward (F.mem_below.mp h) h'))
    exact mem_union_right _ h
  have hd : Disjoint (L j) (A.biUnion C) := by
    rw [disjoint_left]
    intro x hx he
    obtain ⟨a,_,he⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (dl j a) hx he
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd,card_biUnion (fun a _ c _ => ds (Set.mem_univ a)
    (Set.mem_univ c)), F.card_below (hne j), (h1 j).2] at le
  simp_rw [cc, ← mul_sum] at le
  have := cl j
  change ∑ a ∈ A, t a ≤ d j
  by_contra! he
  have hc := Nat.mul_le_mul_left M he
  rw [Nat.mul_succ] at hc
  omega

end Frog
namespace Frog
open Finset Function SimpleGraph
open scoped Classical
variable {V K : Type} [Fintype V] [Fintype K]

def links (p : V → V) (u v : V) := u ≠ v ∧ (p u = v ∨ p v = u)

def net {n : ℕ} (e : Fin n ≃ V) (p : V → V) : SimpleGraph (Fin n) where
  Adj u v := links p (e u) (e v)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem net_spec {n : ℕ} (e : Fin n ≃ V) (p : V → V) (r : V) (fix : p r = r)
    (d : V → V → ℕ) (ds : ∀ x y, d x y = d y x) (dz : ∀ u, d u u = 0)
    (dl : ∀ u v, d u v ≤ d (p u) v + 1 ∧ d (p u) v ≤ d u v + 1)
    (dp : ∀ u v, u ≠ v → d u v = d (p u) v + 1 ∨ d u v = d u (p v) + 1) :
    (net e p).IsTree ∧ ∀ a b, (net e p).dist a b = d (e a) (e b) := by
  let G := net e p
  have w : ∀ a b, ∃ q : G.Walk a b, q.length = d (e a) (e b) := by
    intro a b
    induction h : d (e a) (e b) using Nat.strong_induction_on generalizing a b with
    | h t ih =>
      by_cases eq : e a = e b
      · obtain rfl := e.injective eq
        exact ⟨.nil, by simp [← h,dz]⟩
      rcases dp _ _ eq with g|g
      · obtain ⟨q,hq⟩ := ih _ (show d (p (e a)) (e b) < t by omega) (e.symm (p (e a))) b (by simp)
        have hl : G.Adj a (e.symm (p (e a))) := by
          change links _ _ _
          rw [e.apply_symm_apply]
          exact ⟨fun he => by rw [← he] at g; omega,Or.inl rfl⟩
        exact ⟨q.cons hl,by simp [hq]; omega⟩
      · obtain ⟨q,hq⟩ := ih _ (show d (e a) (p (e b)) < t by omega) a (e.symm (p (e b))) (by simp)
        have hl : G.Adj (e.symm (p (e b))) b := by
          change links _ _ _
          rw [e.apply_symm_apply]
          exact ⟨fun he => by rw [he] at g; omega,Or.inr rfl⟩
        exact ⟨q.concat hl,by simp [hq]; omega⟩
  haveI : Nonempty (Fin n) := ⟨e.symm r⟩
  have hc : G.Connected := ⟨by intro a b; obtain ⟨q,_⟩ := w a b; exact ⟨q⟩⟩
  constructor
  · rw [isTree_iff_connected_and_card]
    refine ⟨hc, Nat.le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
    let l := univ.erase (e.symm r)
    let f (a : Fin n) := s(a,e.symm (p (e a)))
    have hsub : G.edgeFinset ⊆ l.image f := by
      intro z hz
      induction z using Sym2.inductionOn with
      | _ a b =>
        have h : links p (e a) (e b) := by
          change G.Adj a b
          simpa using hz
        rcases h.2 with e1|e1
        · refine mem_image.mpr ⟨a,mem_erase.mpr ⟨?_,mem_univ _⟩,by simp [f,e1]⟩
          intro eq
          rw [eq,e.apply_symm_apply,fix] at e1
          exact h.1 (by rw [eq,e.apply_symm_apply,e1])
        · refine mem_image.mpr ⟨b,mem_erase.mpr ⟨?_,mem_univ _⟩,by simp [f,e1,Sym2.eq_swap]⟩
          intro eq
          rw [eq,e.apply_symm_apply,fix] at e1
          exact h.1 (by rw [eq,e.apply_symm_apply,e1])
    have hh := (card_le_card hsub).trans card_image_le
    have he := card_erase_add_one (mem_univ (e.symm r))
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    exact (Nat.add_le_add_right hh 1).trans (by simpa only [card_univ,Fintype.card_fin] using he.le)
  · have hw : ∀ {a b}, (q : G.Walk a b) → d (e a) (e b) ≤ q.length := by
      intro a b q
      induction q with
      | nil => simp [dz]
      | @cons a c b h q ih =>
        rw [Walk.length_cons]
        apply le_trans _ (Nat.add_le_add_right ih 1)
        change links p (e a) (e c) at h
        rcases h.2 with g|g
        · rw [← g]; exact (dl _ _).1
        · rw [← g]; exact (dl _ _).2
    intro a b
    obtain ⟨q,hq⟩ := w a b
    obtain ⟨t,ht⟩ := hc.exists_walk_length_eq_dist a b
    exact le_antisymm ((dist_le q).trans_eq hq) ((hw t).trans_eq ht)

structure Layout (K : Type) where
  H : ℕ
  pos : 0 < H
  a : K → Fin H
  m : K → ℕ
  live : ∀ i, 0 < m i

namespace Layout
variable (L : Layout K)
abbrev Vertex := Fin L.H ⊕ Σ i : K, Fin (L.m i)
def root : L.Vertex := .inl ⟨L.H-1,by have := L.pos; omega⟩
def hub (i : K) : L.Vertex := .inr ⟨i,⟨0,L.live i⟩⟩

def x : L.Vertex → ℕ
  | .inl u => u.val+1
  | .inr v => (L.a v.1).val+1

def h : L.Vertex → ℕ
  | .inl _ => 0
  | .inr v => if v.2.val = 0 then 1 else 2

def up : L.Vertex → L.Vertex
  | .inl u => .inl ⟨min (u.val+1) (L.H-1), by omega⟩
  | .inr v => if v.2.val = 0 then .inl (L.a v.1) else L.hub v.1

noncomputable def dist : L.Vertex → L.Vertex → ℕ
  | .inr u, .inr v => if u.1 = v.1 then
      if u.2.val = v.2.val then 0 else if u.2.val = 0 ∨ v.2.val = 0 then 1 else 2
    else gap (L.x (.inr u)) (L.x (.inr v)) + L.h (.inr u) + L.h (.inr v)
  | u,v => gap (L.x u) (L.x v) + L.h u + L.h v

theorem sym (u v : L.Vertex) : L.dist u v = L.dist v u := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩ <;> simp only [dist,x,h,gap]
  all_goals first | omega | (by_cases he : i = j <;> simp [he,Ne.symm] <;> (try split_ifs) <;> omega)

theorem diag (u : L.Vertex) : L.dist u u = 0 := by
  cases u <;> simp [dist,x,h,gap]

set_option maxHeartbeats 1600000 in
theorem lip (u v : L.Vertex) :
    L.dist u v ≤ L.dist (L.up u) v + 1 ∧ L.dist (L.up u) v ≤ L.dist u v + 1 := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · simp [up,dist,h,x,gap]; omega
  · simp only [up,dist,h,x,gap]; omega
  · simp only [up,dist,hub,h,x,gap]
    split_ifs <;> simp only [dist,h,x,gap] <;> (try split_ifs) <;> omega
  · by_cases he : i = j
    · subst j
      by_cases hu : u.val = 0 <;> simp [up,dist,hub,h,x,gap,hu] <;> (try split_ifs) <;> omega
    · by_cases hu : u.val = 0 <;> simp [up,dist,hub,h,x,gap,hu,he] <;> (try split_ifs) <;> omega

set_option maxHeartbeats 1400000 in
theorem desc (u v : L.Vertex) (h : u ≠ v) :
    L.dist u v = L.dist (L.up u) v + 1 ∨ L.dist u v = L.dist u (L.up v) + 1 := by
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · have he : u.val ≠ v.val := fun e => h (by rw [Fin.ext e])
    simp only [dist,up,x,Layout.h,gap]
    omega
  · right
    by_cases hv : v.val = 0 <;> simp [dist,up,x,Layout.h,gap,hv,hub] <;> omega
  · left
    by_cases hu : u.val = 0 <;> simp [dist,up,x,Layout.h,gap,hu,hub] <;> omega
  · by_cases he : i = j
    · subst j
      have hn : u.val ≠ v.val := fun e => h (by rw [Fin.ext e])
      by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0 <;>
        simp [dist,up,x,Layout.h,gap,hu,hv,hub] <;> (try split_ifs) <;> omega
    · left
      by_cases hu : u.val = 0 <;> simp [dist,up,x,Layout.h,gap,hu,he,hub] <;> omega

theorem spec {n : ℕ} (e : Fin n ≃ L.Vertex) :
    (net e L.up).IsTree ∧ ∀ a b, (net e L.up).dist a b = L.dist (e a) (e b) := by
  apply net_spec e _ L.root _ L.dist L.sym L.diag L.lip L.desc
  simp [up,root]

end Layout
end Frog
namespace Frog
open Finset Function Computability
open scoped Classical
variable {K : Type} [Fintype K] {n : ℕ}

theorem gather_enc (G : SimpleGraph (Fin n)) (r : Fin n) (ht : G.IsTree) :
    gathers (encode G r) ↔ ∃ p, routes G r p := by
  rw [← wins_iff_routes]
  refine ⟨?_,fun h => ⟨_,_,_,ht,rfl,h⟩⟩
  rintro ⟨m,G',r',_,he,hw⟩
  have a : ∀ {k} (g : SimpleGraph (Fin k)) (v : Fin k), zq4f (encode g v) 0 = k ∧
      zq4f (encode g v) 1 = v.val := by
    intro k g v
    unfold encode
    rw [List.append_assoc]
    constructor
    · exact zq9e k _ 0
    · unfold unary
      change zq4f (zqa k ++ (zqa v.val ++ _)) 1 = _
      rw [zq9e]
      exact zq9e v.val _ 0
  have hm : m = n := by rw [← (a G' r').1,he,(a G r).1]
  subst m
  have hr : r' = r := Fin.ext (by rw [← (a G' r').2,he,(a G r).2])
  subst r'
  unfold encode at he
  have e := List.append_cancel_left he
  have hg : G' = G := by
    ext u v
    have hh := encode_mat_getD G' u v
    dsimp only at hh
    rw [e,encode_mat_getD G u v] at hh
    simpa [iff_comm] using hh
  rwa [← hg]

namespace Layout
variable (L : Layout K)
def Runs (F : Flow L.Vertex) := F.r = L.root ∧ ∀ v, F.w v = L.dist v (F.p v)

theorem transport (e : Fin n ≃ L.Vertex) :
    gathers (encode (net e L.up) (e.symm L.root)) ↔ ∃ F, L.Runs F := by
  obtain ⟨ht,hd⟩ := L.spec e
  rw [gather_enc _ _ ht]
  let r := e.symm L.root
  let G := net e L.up
  have hr : e r = L.root := e.apply_symm_apply _
  have card : Fintype.card L.Vertex = n := by rw [← Fintype.card_congr e,Fintype.card_fin]
  letI : DecidableEq L.Vertex := fun u v => Classical.propDecidable (u = v)
  have key (p : Fin n → Fin n) (q : L.Vertex → L.Vertex)
      (hq : q L.root = L.root) (h : ∀ u, u ≠ r → q (e u) = e (p u)) :
      routes G r p ↔ ∀ x, 1 + ∑ y, (if q y = x then L.dist y (q y) else 0) =
        if x = L.root then Fintype.card L.Vertex else L.dist x (q x) := by
    unfold routes balance
    rw [← e.forall_congr_right]
    apply forall_congr'
    intro x
    rw [← Equiv.sum_comp e,← add_sum_erase _ _ (mem_univ r),hr,hq,L.diag]
    have eq : incoming G p (univ.erase r) x =
        ∑ u ∈ univ.erase r, if q (e u) = e x then L.dist (e u) (q (e u)) else 0 := by
      apply sum_congr rfl
      intro u hu
      simp only [h u (mem_erase.mp hu).1, e.apply_eq_iff_eq,G,hd]
    rw [eq, card]
    by_cases hx : x = r
    · subst x; simp [goal,hr]
    · have ne : e x ≠ L.root := hr ▸ e.injective.ne hx
      simp [goal,hx,ne,h x hx, G, hd]
  constructor
  · rintro ⟨p,hp⟩
    let q := fun u => if u = L.root then L.root else e (p (e.symm u))
    have hq : q L.root = L.root := if_pos rfl
    have h : ∀ u, u ≠ r → q (e u) = e (p u) := by
      intro u hu
      have ne : e u ≠ L.root := hr ▸ e.injective.ne hu
      simp [q,ne]
    exact ⟨⟨L.root,q,fun u => L.dist u (q u),hq,by rw [hq,L.diag],by simpa only using (key p q hq h).mp hp⟩,
      rfl,fun _ => rfl⟩
  · rintro ⟨F,hF,hw⟩
    refine ⟨fun u => e.symm (F.p (e u)), (key _ F.p (by rw [← hF,F.fix])
      (by intros; simp)).mpr ?_⟩
    intro x
    simpa only [hF, hw] using F.law x

end Layout
end Frog
namespace Frog.Layout
open Finset Function
open scoped Classical
variable {K : Type} [Fintype K] {L : Layout K} {F : Flow L.Vertex}

noncomputable def spine (hf : L.Runs F) : Spine F where
  h := L.h
  x := L.x
  A := univ.image fun i => (L.a i).val+1
  root := by rw [hf.1]; rfl
  bound := by rintro (u|⟨i,u⟩) <;> simp [h] <;> split <;> omega
  inj := by
    rintro (u|⟨i,u⟩) (v|⟨j,v⟩) hu hv he <;> simp only [h,x] at hu hv he
    · exact congr_arg Sum.inl (Fin.ext (by omega))
    all_goals split_ifs at * <;> omega
  loc := by
    rintro (u|⟨i,u⟩) hu
    · cases hu
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  step := by
    intro u hu h1 h2
    have hp := F.pos hu
    rw [hf.2] at hp ⊢
    generalize F.p u = v at h2 hp ⊢
    rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
    all_goals try exact Or.inr rfl
    simp only [dist,h] at *
    split_ifs at * <;> first | exact Or.inr rfl | omega

theorem tall (hf : L.Runs F) (side : ∀ i, 2*((L.a i).val+1)+8 ≤ L.H) :
    Tall (spine hf) L.H where
  rt := by change L.x F.r = _; rw [hf.1]; simp [x,root]; have := L.pos; omega
  rangeX := by
    rintro (u|⟨i,u⟩) <;> simp [spine,x] <;> omega
  side := by
    rintro (u|⟨i,u⟩) hu
    · exact (hu rfl).elim
    exact side i
  le := by
    intro v
    simp only [spine,hf.2]
    generalize F.p v = w
    rcases v with v|⟨i,v⟩ <;> rcases w with w|⟨j,w⟩
    all_goals try exact le_rfl
    simp only [dist,h]
    split_ifs <;> omega
  exactS := by
    intro v
    simp only [spine,hf.2]
    generalize F.p v = w
    rcases v with v|⟨i,v⟩ <;> rcases w with w|⟨j,w⟩
    all_goals try exact fun _ => rfl
    simp only [h]; split_ifs <;> simp

variable (L)
noncomputable def bundle (i : K) : Finset L.Vertex := univ.image fun s : Fin (L.m i) => .inr ⟨i,s⟩

theorem dis {i j : K} (hne : i ≠ j) : Disjoint (L.bundle i) (L.bundle j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,he⟩ := mem_image.mp hy
  exact hne (congr_arg Sigma.fst (Sum.inr.inj he.symm))

theorem size (i : K) : (L.bundle i).card = L.m i := by
  unfold bundle
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b he
  simpa using he

variable {L}
theorem stays (hf : L.Runs F) (i : K) :
    letI : DecidableEq L.Vertex := fun a b => Classical.propDecidable (a = b)
    L.bundle i ⊆ F.below (L.hub i) ∪ (spine hf).stray := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := mem_image.mp hv
  letI : DecidableEq L.Vertex := fun a b => Classical.propDecidable (a = b)
  let a : L.Vertex := .inr ⟨i,u⟩
  by_cases hu : u.val = 0
  · have e : a = L.hub i := by
      have he : u = ⟨0,L.live i⟩ := Fin.ext hu
      simp [a,he,hub]
    exact mem_union_left _ (F.mem_below.mpr (e ▸ F.refl _))
  by_cases hw : 1 < F.w a
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simp [spine,h,hu],hw⟩)
  have hpos := F.pos (x := a) (by rw [hf.1]; simp [a,root])
  have he : F.p a = L.hub i := by
    have h1 : F.w a = 1 := by omega
    rw [hf.2] at h1
    generalize F.p a = v at h1 ⊢
    rcases v with v|⟨j,v⟩
    · simp [a,dist,h,hu] at h1
    by_cases e : j = i
    · subst j
      have hv : v.val = 0 := by simp [a,dist,hu] at h1; split_ifs at h1 <;> omega
      have e : v = ⟨0,L.live i⟩ := Fin.ext hv
      rw [e]; rfl
    simp [a,dist,h,hu,Ne.symm e] at h1; omega
  exact mem_union_left _ (F.mem_below.mpr ⟨1,he⟩)

theorem acount (hf : L.Runs F) : (spine hf).A.card ≤ Fintype.card K ∧
    (spine hf).hubs.card ≤ Fintype.card K := by
  rw [← card_univ]
  refine ⟨card_image_le,(card_le_card (t := univ.image L.hub) ?_).trans card_image_le⟩
  rintro (u|⟨i,u⟩) hu
  · have : (0:ℕ) = 1 := (mem_filter.mp hu).2
    contradiction
  have e : u.val = 0 := by simpa [spine,h] using (mem_filter.mp hu).2
  have he : u = ⟨0,L.live i⟩ := Fin.ext e
  exact mem_image.mpr ⟨i,mem_univ _,by rw [he]; rfl⟩

theorem capW (hf : L.Runs F) (T : Tall (spine hf) L.H) (v : L.Vertex) : F.w v ≤ L.H+1 := by
  by_cases he : v = F.r
  · rw [he,F.zero]; omega
  obtain ⟨z,hz,hn,hr⟩ := F.last he
  have h := T.le z
  rw [hr,T.rt,(spine hf).root] at h
  have := T.rangeX z
  have := (spine hf).bound z
  have := F.weight_le hz hn
  unfold gap at h
  omega

end Frog.Layout
namespace Frog
open Finset Function Spine
open scoped Classical

theorem scale_rad {Q : ℕ} (hq : 10 ≤ Q) : rad (Q^18) ≤ 11*Q^36 := by
  have h : 1 ≤ Q := by omega
  have a : 1 ≤ Q^36 := one_le_pow₀ h
  have b : Q^18 ≤ Q^36 := Nat.pow_le_pow_right h (by decide)
  unfold rad
  linarith only [a,b]

set_option maxHeartbeats 1800000 in
theorem scale_ok {A B Q H N : ℕ} (hq : 10 ≤ Q) (ha : A ≤ Q) (hb : B ≤ Q)
    (hh : H ≤ Q * Q^77 + 1) (hn : N ≤ H * Q + 1) :
    (A*A+2) * noise A B (Q^18) (Q^70) (H+1) N < Q^77 := by
  have q : 1 ≤ Q := by omega
  have p (i : ℕ) : 1 ≤ Q^i := one_le_pow₀ q
  have g (i j : ℕ) (h : i ≤ j) : Q^i ≤ Q^j := Nat.pow_le_pow_right q h
  have u : (H+1)/Q^18 ≤ 3*Q^60 := by
    apply Nat.div_le_of_le_mul
    linarith only [hh,p 78]
  have v : N/Q^70 ≤ 3*Q^9 := by
    apply Nat.div_le_of_le_mul
    linarith only [hn,Nat.mul_le_mul_right Q hh,p 79,g 1 79 (by decide)]
  have r : 2 * rad (Q^18) + 1 ≤ 23*Q^36 := by linarith only [scale_rad hq,p 36]
  have h : noise A B (Q^18) (Q^70) (H+1) N ≤ 200*Q^71 := by
    unfold noise
    calc
      _ ≤ Q + (Q+Q*(23*Q^36))*(Q^18+1) + Q*2*Q^70 +
          Q*Q*(Q^18+1)*((23*Q^36)*(Q*2)) + (3*Q^60+1)*(3*Q^9) := by gcongr
      _ ≤ _ := by
        linarith only [g 1 71 (by decide),g 37 71 (by decide),g 19 71 (by decide),
          g 55 71 (by decide),g 57 71 (by decide),g 39 71 (by decide),
          g 69 71 (by decide),g 9 71 (by decide)]
  have l : A*A+2 ≤ 3*Q^2 := by linarith only [Nat.mul_le_mul ha ha,p 2]
  refine lt_of_le_of_lt (Nat.mul_le_mul l h) ?_
  have e : 600 < Q^4 := lt_of_lt_of_le (by decide : 600 < 10^4) (Nat.pow_le_pow_left hq 4)
  calc
    _ = 600 * Q^73 := by ring
    _ < Q^4 * Q^73 := Nat.mul_lt_mul_of_pos_right e (p 73)
    _ = _ := by ring

namespace Layout
variable {K : Type} [Fintype K] {L : Layout K} {F : Flow L.Vertex}

theorem loss {Q : ℕ} (hq : 10 ≤ Q) (hk : Fintype.card K ≤ Q)
    (hh : L.H ≤ Q * Q^77 + 1) (hn : Fintype.card L.Vertex ≤ L.H * Q + 1)
    (side : ∀ i, 2*((L.a i).val+1)+8 ≤ L.H)
    (sep : ∀ i j, L.a i ≠ L.a j → Q^77 ≤ gap ((L.a i).val+1) ((L.a j).val+1))
    (hf : L.Runs F) : (spine hf).stray.card < Q^77 := by
  let S := spine hf
  have hp : 1 ≤ Q := by omega
  have hsep : ∀ a ∈ S.A, ∀ b ∈ S.A, a ≠ b → rad (Q^18) < gap a b := by
    intro a ha b hb e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    refine lt_of_lt_of_le ?_ (sep i j (fun he => e (by rw [he])))
    refine lt_of_le_of_lt (scale_rad hq) ?_
    have g : 11 < Q^41 := lt_of_lt_of_le (by decide : 11 < 10^41) (Nat.pow_le_pow_left hq 41)
    have h := Nat.mul_lt_mul_of_pos_right g (show 0 < Q^36 from one_le_pow₀ hp)
    rwa [← pow_add] at h
  have ho := S.count_out hsep (one_le_pow₀ hp) (show 0 < Q^70 from one_le_pow₀ hp)
    (capW hf (tall hf side))
  refine lt_of_le_of_lt S.escape ?_
  rw [← one_add_mul,show 1 + (S.A.card*S.A.card+1) = S.A.card*S.A.card+2 by omega]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ho)
    (scale_ok hq ((acount hf).1.trans hk) ((acount hf).2.trans hk) hh hn)
end Layout
end Frog
namespace Frog
open Finset Function
open scoped Classical
variable {I B : Type} [Fintype I] [Fintype B]

structure Pack (I B : Type) [Fintype I] [Fintype B] where
  t : I → ℕ
  d : B → ℕ
  R : ℕ
  large : 10 ≤ R
  low : ∀ i, 2 ≤ t i
  high : ∀ i, 2*t i + 8 ≤ R
  room : ∀ j, 2*d j + 8 ≤ R
  sum : (∑ i, t i) + R = ∑ j, d j

namespace Pack
variable (P : Pack I B)
def Q := P.R + Fintype.card (I ⊕ B)
def M := P.Q^77
def H := P.M*P.R+1
theorem big : 10 ≤ P.Q := P.large.trans (Nat.le_add_right _ _)
theorem pos : 1 ≤ P.M := one_le_pow₀ (by have := P.big; omega)
theorem lo (i : I) : 2*P.M ≤ P.M*P.t i := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (P.low i)
theorem hi (i : I) : 2*(P.M*P.t i)+8 ≤ P.H := by
  have e := Nat.mul_le_mul_left P.M (P.high i)
  unfold H
  linarith only [e,P.pos]
theorem can (j : B) : 2*(P.M*P.d j + P.M)+4 ≤ P.H := by
  have e := Nat.mul_le_mul_left P.M (P.room j)
  unfold H
  linarith only [e,P.pos]

def tree : Layout (I ⊕ B) where
  H := P.H
  pos := Nat.succ_pos _
  a := Sum.elim (fun i => ⟨P.M*P.t i - 2,by have := P.hi i; omega⟩)
    (fun _ => ⟨0,Nat.succ_pos _⟩)
  m := Sum.elim (fun i => P.M*P.t i) (fun j => P.H - P.M*P.d j)
  live := by
    rintro (i|j) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · have := P.lo i; have := P.pos; omega
    · have := P.can j; omega

theorem card : Fintype.card P.tree.Vertex = P.H * Fintype.card B + 1 := by
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_sum_type]
  simp only [Fintype.card_fin]
  change P.H + ((∑ i, P.M*P.t i) + ∑ j, (P.H - P.M*P.d j)) = _
  rw [← mul_sum]
  have e : (∑ j, (P.H - P.M*P.d j)) + P.M*(∑ j, P.d j) = P.H * Fintype.card B := by
    rw [mul_sum,← sum_add_distrib]
    have eq : ∀ j, P.H - P.M*P.d j + P.M*P.d j = P.H := by
      intro j; have := P.can j; omega
    simp [eq,mul_comm]
  rw [← P.sum,mul_add] at e
  unfold H at *
  omega

theorem side (i : I ⊕ B) : 2*((P.tree.a i).val+1)+8 ≤ P.tree.H := by
  rcases i with i|j <;> simp only [tree,Sum.elim_inl,Sum.elim_inr]
  · have := P.hi i; have := P.lo i; have := P.pos; omega
  · have := Nat.mul_le_mul P.pos P.large; unfold H; omega

theorem space (i j : I ⊕ B) (hn : P.tree.a i ≠ P.tree.a j) :
    P.Q^77 ≤ gap ((P.tree.a i).val+1) ((P.tree.a j).val+1) := by
  change P.M ≤ _
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [tree,Sum.elim_inl,Sum.elim_inr,gap] at hn ⊢
  · have hi := P.lo i
    have hj := P.lo j
    have hp := P.pos
    rcases lt_trichotomy (P.t i) (P.t j) with h|h|h
    · have e := Nat.mul_le_mul_left P.M h; rw [Nat.mul_succ] at e; omega
    · exact (hn (Fin.ext (by simp [h]))).elim
    · have e := Nat.mul_le_mul_left P.M h; rw [Nat.mul_succ] at e; omega
  · have := P.lo i; have := P.big
    have : 10 ≤ P.M := by unfold M; exact this.trans (Nat.le_self_pow (by decide) _)
    omega
  · have := P.lo j; have := P.big
    have : 10 ≤ P.M := by unfold M; exact this.trans (Nat.le_self_pow (by decide) _)
    omega
  · contradiction

theorem sound {n : ℕ} (e : Fin n ≃ P.tree.Vertex)
    (hw : gathers (encode (net e P.tree.up) (e.symm P.tree.root))) : fits P.t P.d := by
  obtain ⟨F,hf⟩ := (P.tree.transport e).mp hw
  have hk : Fintype.card (I ⊕ B) ≤ P.Q := Nat.le_add_left _ _
  have hh : P.tree.H ≤ P.Q * P.Q^77 + 1 := by
    change P.M*P.R+1 ≤ P.Q * P.M + 1
    rw [mul_comm]
    gcongr; exact Nat.le_add_right _ _
  have hn : Fintype.card P.tree.Vertex ≤ P.tree.H * P.Q + 1 := by
    rw [P.card]
    have hb : Fintype.card B ≤ P.Q := by rw [Fintype.card_sum] at hk; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left P.H hb) _
  have tiny := Layout.loss P.big hk hh hn P.side P.space hf
  refine (Layout.tall hf P.side).extract (M := P.M) P.card P.t P.d
    (fun i => P.tree.hub (.inl i)) (fun j => P.tree.hub (.inr j))
    ?_ (fun _ => rfl) (fun _ => rfl) ?_ (fun i => P.tree.bundle (.inl i))
    (fun j => P.tree.bundle (.inr j)) ?_ (fun _ _ => P.tree.dis (by simp)) ?_ ?_
    (fun j => Layout.stays hf (.inr j)) (fun i => Layout.stays hf (.inl i)) P.can tiny
  · intro i j he
    exact Sum.inr.inj (congr_arg Sigma.fst (Sum.inr.inj he))
  · intro i; rw [hf.1]; exact Sum.inr_ne_inl
  · intro i _ j _ hij
    exact P.tree.dis (Sum.inl_injective.ne hij)
  · intro j
    rw [P.tree.size]
    change P.H-P.M*P.d j+P.M*P.d j = P.H
    have := P.can j; omega
  · intro i; exact P.tree.size _
end Pack
end Frog
namespace Frog
open Finset Function
open scoped Classical
namespace Layout
variable {K : Type} [Fintype K] (L : Layout K)
noncomputable def charge (g : L.Vertex → ℤ) (v w : L.Vertex) :=
  g v + (L.dist v w : ℤ) * (g w - g v)

theorem run_of_sum (p : L.Vertex → L.Vertex) (hr : p L.root = L.root)
    (hs : ∀ g : L.Vertex → ℤ, ∑ v, L.charge g v (p v) =
      (Fintype.card L.Vertex : ℤ) * g L.root) : ∃ F, L.Runs F := by
  letI : DecidableEq L.Vertex := fun u v => Classical.propDecidable (u = v)
  refine ⟨⟨L.root,p,fun v => L.dist v (p v),hr,by rw [hr,L.diag],?_⟩,rfl,fun _ => rfl⟩
  intro x
  have e := hs (fun v => if v = x then 1 else 0)
  simp only [charge,mul_sub,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true] at e
  by_cases h : x = L.root
  · subst x; rw [if_pos rfl,hr,L.diag] at e; rw [if_pos rfl]; simp only [Nat.cast_zero,sub_zero] at e; exact_mod_cast e
  rw [if_neg (Ne.symm h)] at e
  rw [if_neg h]
  have h1 : (1:ℤ) + ∑ y, (if p y = x then (L.dist y (p y) : ℤ) else 0) =
      ↑(L.dist x (p x)) := by omega
  exact_mod_cast h1

theorem arm_charge (g : L.Vertex → ℤ) (i : K) (v : L.Vertex) :
    (∑ u : Fin (L.m i), L.charge g (.inr ⟨i,u⟩) (if u.val = 0 then v else L.hub i)) =
      (L.m i : ℤ) * g (L.hub i) + (L.dist (L.hub i) v : ℤ)*(g v-g (L.hub i)) := by
  let o : Fin (L.m i) := ⟨0,L.live i⟩
  have h : ∀ u : Fin (L.m i), L.charge g (.inr ⟨i,u⟩) (if u.val = 0 then v else L.hub i) =
      g (L.hub i) + if u = o then (L.dist (L.hub i) v : ℤ)*(g v-g (L.hub i)) else 0 := by
    intro u
    by_cases he : u = o
    · subst u; simp [o,charge,hub]
    have hu : u.val ≠ 0 := fun h0 => he (Fin.ext h0)
    rw [if_neg he,if_neg hu]
    have hd : L.dist (.inr ⟨i,u⟩) (L.hub i) = 1 := by simp [dist,hub,hu]
    simp [charge,hd]
  simp_rw [h]
  simp [sum_add_distrib]
end Layout

namespace Pack
variable {I B : Type} [Fintype I] [Fintype B] (P : Pack I B)
abbrev bin (j : B) := P.tree.hub (.inr j)

theorem toBin (i : I) (j : B) :
    P.tree.dist (P.tree.hub (.inl i)) (P.bin j) = P.M*P.t i := by
  simp [bin,Layout.dist,Layout.hub,Layout.x,Layout.h,gap,tree]
  have := P.lo i; have := P.pos; omega
theorem toRoot (j : B) : P.tree.dist (P.bin j) P.tree.root = P.H := by
  simp [bin,Layout.dist,Layout.hub,Layout.root,Layout.x,Layout.h,gap,tree]
  have : 0 < P.H := Nat.succ_pos _
  omega

def Discharge (a : B → ℕ) := ∃ p : Fin P.tree.H → P.tree.Vertex,
    p ⟨P.tree.H-1,by have := P.tree.pos; omega⟩ = P.tree.root ∧
    ∀ g : P.tree.Vertex → ℤ, ∑ u, P.tree.charge g (.inl u) (p u) =
      g P.tree.root + ∑ j, ((P.M*a j : ℕ) : ℤ) * g (P.bin j)

theorem construct (a : B → ℕ) (ds : P.Discharge a)
    (f : I → B) (hf : ∀ j, (∑ i ∈ univ.filter (fun i => f i = j), P.t i) + a j = P.d j) :
    ∃ F, P.tree.Runs F := by
  obtain ⟨p,hp,hs⟩ := ds
  let q : I ⊕ B → P.tree.Vertex := Sum.elim (fun i => P.bin (f i)) (fun _ => P.tree.root)
  let r : P.tree.Vertex → P.tree.Vertex := Sum.elim p (fun z => if z.2.val = 0 then q z.1 else P.tree.hub z.1)
  apply P.tree.run_of_sum r hp
  intro g
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,P.card]
  change (∑ u, P.tree.charge g (.inl u) (p u)) + (∑ i, ∑ u : Fin (P.tree.m i),
    P.tree.charge g (.inr ⟨i,u⟩) (if u.val = 0 then q i else P.tree.hub i)) = _
  rw [hs]
  simp_rw [P.tree.arm_charge,Fintype.sum_sum_type]
  have h1 : ∀ i, (P.tree.m (.inl i) : ℤ) * g (P.tree.hub (.inl i)) +
      (P.tree.dist (P.tree.hub (.inl i)) (q (.inl i)) : ℤ) *
      (g (q (.inl i)) - g (P.tree.hub (.inl i))) =
      ((P.M*P.t i : ℕ):ℤ) * g (P.bin (f i)) := by
    intro i
    rw [show q (.inl i) = P.bin (f i) from rfl,P.toBin,show P.tree.m (.inl i) = P.M*P.t i from rfl]
    ring
  have h2 : ∀ j, (P.tree.m (.inr j) : ℤ) * g (P.tree.hub (.inr j)) +
      (P.tree.dist (P.tree.hub (.inr j)) (q (.inr j)) : ℤ) *
      (g (q (.inr j)) - g (P.tree.hub (.inr j))) =
      P.H * g P.tree.root - ((P.M*P.d j : ℕ):ℤ) * g (P.bin j) := by
    intro j
    have h : P.M*P.d j ≤ P.H := by have := P.can j; omega
    rw [show q (.inr j) = P.tree.root from rfl,show P.tree.hub (.inr j) = P.bin j from rfl,
      P.toRoot,show P.tree.m (.inr j) = P.H-P.M*P.d j from rfl,Nat.cast_sub h]
    ring
  simp_rw [h1,h2]
  have he : ∑ j, ((P.M*P.d j : ℕ):ℤ)*g (P.bin j) =
      (∑ i, ((P.M*P.t i : ℕ):ℤ)*g (P.bin (f i))) + ∑ j, ((P.M*a j : ℕ):ℤ)*g (P.bin j) := by
    simp_rw [← hf,mul_add,Nat.cast_add,add_mul,sum_add_distrib]
    congr 1
    simp_rw [mul_sum,Nat.cast_sum,sum_mul,sum_filter]
    rw [sum_comm]
    simp
  rw [sum_sub_distrib,he,sum_const,card_univ,nsmul_eq_mul]
  push_cast
  ring
end Pack
end Frog
namespace Frog
open Finset Function
open scoped Classical
namespace Layout
variable {K : Type} (L : Layout K)
variable (X : ℕ → L.Vertex) {H : ℕ} (hx : ∀ i < H, ∀ j < H, L.dist (X i) (X j) = gap i j)
include hx in
theorem segment (l r : ℕ) (w : L.Vertex) (hl : l ≤ r) (hr : r ≤ H)
    (hw : l < r → L.dist (X l) w = r-l ∨ L.dist (X (r-1)) w = r-l) :
    ∃ p : ℕ → L.Vertex, ∀ g : L.Vertex → ℤ,
    ∑ i ∈ Ico l r, L.charge g (X i) (p i) = ((r-l : ℕ):ℤ) * g w := by
  induction ek : r-l using Nat.strong_induction_on generalizing l r w with
  | h k ih =>
    rw [← ek]
    by_cases he : l = r
    · subst r; exact ⟨fun _ => w,by simp⟩
    have ht : l < r := by omega
    rcases hw ht with e|e
    · obtain ⟨p,hp⟩ := ih _ (show r-(l+1) < k by omega) (l+1) r (X l) ht hr (by
        intro h
        right
        rw [hx _ (by omega) _ (by omega)]
        unfold gap; omega) rfl
      refine ⟨fun i => if i = l then w else p i,fun g => ?_⟩
      rw [sum_eq_sum_Ico_succ_bot ht]
      simp only [if_true]
      rw [sum_congr (s₂ := Ico (l+1) r) (g := fun i => L.charge g (X i) (p i)) rfl
        (fun i hi => by rw [if_neg (show i ≠ l by have := mem_Ico.mp hi; omega)]), hp g]
      simp only [charge,e,Nat.cast_sub (show l+1 ≤ r by omega),Nat.cast_sub hl,Nat.cast_add,Nat.cast_one]
      ring
    · obtain ⟨p,hp⟩ := ih _ (show r-1-l < k by omega) l (r-1) (X (r-1)) (by omega)
        (by omega) (by
          intro h
          left
          rw [hx _ (by omega) _ (by omega)]
          unfold gap; omega) rfl
      refine ⟨fun i => if i = r-1 then w else p i,fun g => ?_⟩
      have ht' : l ≤ r-1 := by omega
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ r by omega)]
      rw [sum_Ico_succ_top ht']
      simp only [if_true]
      rw [sum_congr (s₂ := Ico l (r-1)) (g := fun i => L.charge g (X i) (p i)) rfl
        (fun i hi => by rw [if_neg (mem_Ico.mp hi).2.ne]),hp g]
      simp only [charge,e,Nat.cast_sub hl,Nat.cast_sub ht',Nat.cast_sub (show 1 ≤ r by omega),
        Nat.cast_one]
      ring

abbrev Job := ℕ × ℕ
def extra (a : ℕ) (j : Job) (T : List Job) :=
  if j.2 = a then T else (j.1+(a-j.2),j.1)::T

def check (R a : ℕ) (T : List Job) : List Job → Bool
  | [] => decide (a = R ∧ T = [])
  | j::js => decide (j ∈ T ∧ j.2 ≤ a ∧ a < j.1 ∧ j.1 ≤ R) &&
      check R j.1 (extra a j (T.erase j)) js

variable (D : ℕ → L.Vertex) (k : ℕ)
def dest (j : Job) := if j.2 = 0 then D j.1 else X (k*j.2-1)

noncomputable def value (g : L.Vertex → ℤ) (j : Job) :=
  ((k*(j.1-j.2) : ℕ):ℤ)*g (L.dest X D k j)

set_option maxHeartbeats 800000 in
theorem plan {R : ℕ} (hk : 0 < k)
    (hX : ∀ i < k*R, ∀ j < k*R, L.dist (X i) (X j) = gap i j)
    (hd : ∀ z, 0 < z → z ≤ R → L.dist (X (k*z-1)) (D z) = k*z)
    (a : ℕ) (T c : List Job) (ok : check R a T c = true) :
    ∃ p : ℕ → L.Vertex, ∀ g : L.Vertex → ℤ,
      ∑ i ∈ Ico (k*a) (k*R), L.charge g (X i) (p i) = (T.map (L.value X D k g)).sum := by
  induction c generalizing a T with
  | nil =>
    simp only [check,decide_eq_true_eq] at ok
    exact ⟨fun _ => L.root,by simp [ok.1,ok.2]⟩
  | cons j c ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hj,hb,ha,hz⟩,ok⟩ := ok
    obtain ⟨p,hp⟩ := ih _ _ ok
    have h1 := Nat.mul_lt_mul_of_pos_left ha hk
    have h2 := Nat.mul_le_mul_left k hz
    have h3 := Nat.mul_le_mul_left k hb
    have h4 : k*a ≤ k*j.1-1 := by omega
    have he : L.dist (X (k*j.1-1)) (L.dest X D k j) = k*(j.1-j.2) := by
      unfold dest
      split_ifs with e
      · rw [e,Nat.sub_zero]; exact hd j.1 (by omega) hz
      have : 0 < k*j.2 := Nat.mul_pos hk (by omega)
      rw [hX _ (by omega) _ (by omega),Nat.mul_sub]
      unfold gap; omega
    obtain ⟨q,hq⟩ := L.segment X hX (k*a) (k*j.1-1) (X (k*j.1-1)) h4 (by omega) (by
      intro _
      left
      rw [hX _ (by omega) _ (by omega)]
      unfold gap; omega)
    let f i := if i < k*j.1-1 then q i else if i = k*j.1-1 then L.dest X D k j else p i
    refine ⟨f,fun g => ?_⟩
    have h5 : (∑ i ∈ Ico (k*a) (k*j.1), L.charge g (X i) (f i)) =
        L.value X D k g j - ((k*(a-j.2) : ℕ):ℤ)*g (X (k*j.1-1)) := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ k*j.1 by omega)]
      rw [sum_Ico_succ_top h4,sum_congr (s₂ := Ico (k*a) (k*j.1-1))
        (g := fun i => L.charge g (X i) (q i)) rfl (fun i hi => by simp [f,(mem_Ico.mp hi).2]),
        hq g]
      have ht : ((k*j.1-1-k*a : ℕ):ℤ) + 1 + ↑(k*(a-j.2)) = ↑(k*(j.1-j.2)) := by
        rw [Nat.mul_sub,Nat.mul_sub]; omega
      simp only [f,lt_self_iff_false,if_false,if_true,charge,he,value]
      rw [← ht]
      ring
    rw [← sum_Ico_consecutive _ h1.le h2,h5,sum_congr (s₂ := Ico (k*j.1) (k*R))
      (g := fun i => L.charge g (X i) (p i)) rfl (fun i hi => by
        have h := (mem_Ico.mp hi).1
        simp [f,show ¬i < k*j.1-1 by omega,show i ≠ k*j.1-1 by omega]),hp g]
    have e := ((List.perm_cons_erase hj).map (L.value X D k g)).sum_eq
    rw [e,List.map_cons,List.sum_cons]
    by_cases eq : j.2 = a
    · simp [extra,eq]
    simp only [extra,if_neg eq,List.map_cons,List.sum_cons,value,dest,
      if_neg (show j.1 ≠ 0 by omega),Nat.add_sub_cancel_left]
    ring
end Layout
end Frog
namespace Frog
open Finset Function
open scoped Classical

def cap : Fin 12 → ℕ := ![160,162,173,174,175,182,188,189,192,195,197,198]
def atCap (z : ℕ) : Fin 12 :=
  if z = 160 then 0 else
  if z = 162 then 1 else
  if z = 173 then 2 else
  if z = 174 then 3 else
  if z = 175 then 4 else
  if z = 182 then 5 else
  if z = 188 then 6 else
  if z = 189 then 7 else
  if z = 192 then 8 else
  if z = 195 then 9 else
  if z = 197 then 10 else
  if z = 198 then 11 else 0
theorem spare : (∀ i, atCap (cap i) = i ∧ cap i ≤ 198) := by decide
theorem totalCap : ∑ i, cap i = 2185 := by
  rw [← List.sum_ofFn]; decide
def schedule : List Layout.Job := [
  (160,0),(162,0),(173,0),(174,0),(175,0),(182,0),(188,0),(189,0),
  (192,0),(195,0),(197,0),(198,0),(322,162),(335,173),(347,174),(349,175),
  (357,182),(358,322),(370,188),(377,189),(381,192),(387,195),(392,197),(393,358),
  (395,198),(427,393),(429,427),(484,335),(508,347),(521,349),(524,357),(540,370),
  (558,377),(566,381),(573,387),(578,484),(582,392),(590,395),(645,508),(667,578),
  (680,521),(688,524),(694,540),(721,558),(727,645),(734,667),(743,566),(752,573),
  (768,582),(777,590),(794,734),(803,727),(826,680),(837,794),(842,694),(844,688),
  (857,721),(869,837),(870,803),(889,869),(890,889),(911,743),(922,752),(936,870),
  (938,768),(949,826),(955,777),(980,857),(985,842),(988,936),(998,844),(1037,988),
  (1047,1037),(1058,911),(1061,949),(1078,980),(1081,922),(1106,938),(1123,985),(1127,955),
  (1142,998),(1159,1078),(1170,1061),(1194,1058),(1223,1159),(1237,1081),(1244,1123),(1249,1106),
  (1258,1223),(1268,1170),(1271,1142),(1284,1258),(1295,1127),(1297,1284),(1306,1194),(1308,1297),
  (1317,1308),(1356,1268),(1358,1244),(1379,1237),(1387,1249),(1397,1271),(1405,1356),(1409,1306),
  (1446,1405),(1450,1446),(1452,1295),(1470,1358),(1500,1379),(1508,1409),(1513,1397),(1517,1387),
  (1564,1470),(1591,1500),(1599,1508),(1607,1452),(1611,1564),(1624,1513),(1643,1517),(1654,1611),
  (1655,1591),(1682,1599),(1686,1654),(1714,1686),(1718,1655),(1722,1624),(1738,1682),(1750,1643),
  (1754,1607),(1777,1718),(1778,1738),(1813,1777),(1814,1813),(1816,1722),(1817,1778),(1845,1750),
  (1855,1817),(1883,1855),(1897,1754),(1908,1816),(1912,1845),(1975,1912),(1989,1908),(2026,1897),
  (2056,1989),(2093,2056),(2118,2026),(2185,2118)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem works : Layout.check 2185 0 (List.ofFn fun i => (cap i,0)) schedule = true := by decide +kernel
end Frog
namespace Frog
open Finset Function
open scoped Classical
variable {I B : Type} [Fintype I] [Fintype B]

def packs (t : I → ℕ) (d : B → ℕ) :=
  ∃ f : I → B, ∀ j, ∑ i ∈ univ.filter (fun i => f i = j), t i = d j

structure Instance (I B : Type) [Fintype I] [Fintype B] where
  t : I → ℕ
  d : B → ℕ
  s : ℕ
  pos : 0 < s
  lo : ∀ i, 198*s < t i
  hi : ∀ i, t i ≤ 210*s
  room : ∀ j, d j ≤ 1050*s
  sum : ∑ i, t i = ∑ j, d j

namespace Instance
variable (U : Instance I B)
def P : Pack I (B ⊕ Fin 12) where
  t := U.t
  d := Sum.elim U.d (fun i => U.s * cap i)
  R := U.s*2185
  large := by have := U.pos; omega
  low := by intro i; have := U.lo i; have := U.pos; omega
  high := by intro i; have := U.hi i; have := U.pos; omega
  room := by
    have := U.pos
    rintro (j|j) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · have := U.room j; omega
    · have := Nat.mul_le_mul_left U.s (spare j).2; omega
  sum := by simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,U.sum,← mul_sum,totalCap]

def rest : B ⊕ Fin 12 → ℕ := Sum.elim (fun _ => 0) (fun i => U.s*cap i)

theorem discharge : U.P.Discharge U.rest := by
  let L := U.P.tree
  let k := U.P.M*U.s
  have hk : 0 < k := Nat.mul_pos U.P.pos U.pos
  have hh : U.P.H = k*2185+1 := by
    change U.P.M*(U.s*2185)+1 = _
    rw [← mul_assoc]
  let X (i : ℕ) : L.Vertex := if h : i < U.P.H then .inl ⟨i,h⟩ else L.root
  let D (z : ℕ) := U.P.bin (.inr (atCap z))
  have hX : ∀ i < k*2185, ∀ j < k*2185, L.dist (X i) (X j) = gap i j := by
    intro i hi j hj
    simp [X,show i < U.P.H by omega,show j < U.P.H by omega,
      Layout.dist,Layout.h,Layout.x,gap]
  have hd : ∀ z, 0 < z → z ≤ 2185 → L.dist (X (k*z-1)) (D z) = k*z := by
    intro z hz h
    have e := Nat.mul_le_mul_left k h
    have hp := Nat.mul_pos hk hz
    have ha : (L.a (.inr (.inr (atCap z)))).val = 0 := rfl
    change L.dist _ (L.hub (.inr (.inr (atCap z)))) = _
    simp only [X,dif_pos (show k*z-1 < U.P.H by omega),Layout.dist,Layout.hub,
      Layout.x,Layout.h,ha,if_true,gap]
    omega
  obtain ⟨p,hp⟩ := L.plan X D k hk hX hd 0 _ _ works
  let q (i : ℕ) := if i < k*2185 then p i else L.root
  refine ⟨fun u => q u.val,by change q (U.P.H-1) = L.root; simp [q,hh],fun g => ?_⟩
  have he : ∑ u : Fin U.P.H, L.charge g (.inl u) (q u.val) =
      ∑ i ∈ range U.P.H, L.charge g (X i) (q i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun u _ => by simp [X,u.isLt];rfl)
  change (∑ u : Fin U.P.H, L.charge g (.inl u) (q u.val)) = _
  rw [he,hh,sum_range_succ]
  have hx : X (k*2185) = L.root := by
    simp only [X,dif_pos (show k*2185 < U.P.H by omega),Layout.root]
    exact congr_arg Sum.inl (Fin.ext (by change k*2185 = U.P.H-1; omega))
  rw [hx,show q (k*2185) = L.root from if_neg (lt_irrefl _),
    show L.charge g L.root L.root = g L.root by simp [Layout.charge],
    sum_congr (s₂ := range (k*2185)) (g := fun i => L.charge g (X i) (p i)) rfl
      (fun i hi => by simp [q,mem_range.mp hi]), range_eq_Ico,add_comm]
  have h := hp g
  rw [mul_zero,List.map_ofFn,List.sum_ofFn] at h
  rw [h,Fintype.sum_sum_type]
  simp only [rest,Sum.elim_inl,Sum.elim_inr,mul_zero,Nat.cast_zero,zero_mul,
    sum_const_zero,zero_add,comp_apply,Layout.value,Layout.dest,if_true,Nat.sub_zero,D,
    show ∀ i, atCap (cap i) = i from fun i => (spare i).1,k,mul_assoc]
  rfl

theorem iff_pack {n : ℕ} (e : Fin n ≃ U.P.tree.Vertex) :
    gathers (encode (net e U.P.tree.up) (e.symm U.P.tree.root)) ↔ packs U.t U.d := by
  constructor
  · intro hw
    obtain ⟨f,hf⟩ := U.P.sound e hw
    letI : DecidableEq (B ⊕ Fin 12) := fun a b => Classical.propDecidable (a = b)
    have h : ∀ i, ∃ j, f i = .inl j := by
      intro i
      cases he : f i with
      | inl j => exact ⟨_,rfl⟩
      | inr j =>
        have hle : U.t i ≤ U.s*cap j :=
          (single_le_sum (f := U.P.t) (fun i _ => Nat.zero_le _)
            (mem_filter.mpr ⟨mem_univ _,he⟩)).trans (hf (.inr j))
        have := U.lo i
        have := Nat.mul_le_mul_left U.s (spare j).2
        omega
    choose p hp using h
    have hle (j : B) : ∑ i ∈ univ.filter (fun i => p i = j), U.t i ≤ U.d j := by
      have e := hf (.inl j)
      simp only [hp,Sum.inl.injEq] at e
      exact e
    refine ⟨p,fun j => ?_⟩
    by_contra he
    have hh := sum_lt_sum (s := univ) (fun k _ => hle k)
      ⟨j,mem_univ _,lt_of_le_of_ne (hle j) he⟩
    simp_rw [sum_filter] at hh
    rw [sum_comm] at hh
    simp [U.sum] at hh
  · rintro ⟨f,hf⟩
    apply (U.P.tree.transport e).mpr
    apply U.P.construct U.rest U.discharge (fun i => .inl (f i))
    rintro (j|j) <;> simp [P,rest,hf]
end Instance
end Frog
namespace Frog
open Finset Function
open scoped Classical
abbrev Col := Fin 5
def word (b a : ℕ) (v : Col → ℕ) := a + b*(v 0 + b*(v 1 + b*(v 2 + b*(v 3 + b*v 4))))
theorem word_bound {b a : ℕ} {v : Col → ℕ} (ha : a < b) (h : ∀ i, v i < b) :
    word b a v < b^6 := by
  have l {x y z : ℕ} (hx : x < b) (hy : y < z) : x + b*y < b*z := by
    have e := Nat.mul_le_mul_left b hy
    rw [Nat.mul_succ] at e
    omega
  rw [show b^6 = b*(b*(b*(b*(b*b)))) by ring]
  exact l ha (l (h _) (l (h _) (l (h _) (l (h _) (h _)))))

theorem unique_digit {b x y : ℕ} (hx : x < b) (hy : y < b) {a c : ℕ}
    (e : x+b*a = y+b*c) : x = y ∧ a = c := by
  have h := congr_arg (· % b) e
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  subst y
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel e)⟩

theorem word_unique {b x y : ℕ} {u v : Col → ℕ} (hx : x < b) (hy : y < b)
    (hu : ∀ i, u i < b) (hv : ∀ i, v i < b) (e : word b x u = word b y v) :
    x = y ∧ u = v := by
  obtain ⟨e0,e⟩ := unique_digit hx hy e
  obtain ⟨a,e⟩ := unique_digit (hu 0) (hv 0) e
  obtain ⟨c,e⟩ := unique_digit (hu 1) (hv 1) e
  obtain ⟨d,e⟩ := unique_digit (hu 2) (hv 2) e
  obtain ⟨f,g⟩ := unique_digit (hu 3) (hv 3) e
  refine ⟨e0,funext fun i => ?_⟩
  fin_cases i <;> assumption

theorem word_sum {I : Type} (s : Finset I) (b : ℕ) (a : I → ℕ) (v : I → Col → ℕ) :
    ∑ i ∈ s, word b (a i) (v i) = word b (∑ i ∈ s, a i) (fun c => ∑ i ∈ s, v i c) := by
  simp only [word,sum_add_distrib,← mul_sum]

abbrev Port (A : Type) := A × Bool
abbrev Piece (A : Type) := Port A × Col
structure Switch (A : Type) [Fintype A] where
  idx : A → ℕ
  inj : Function.Injective idx
  bd : ∀ i, idx i < Fintype.card A
  perm : Col → Equiv.Perm (Port A)
  w : Col → A → ℕ
  small : ∀ c a, w c a ≤ 2
  need : Port A → ℕ
  limit : ∀ x, need x ≤ 3
  bal : ∀ a, need (a,true) + need (a,false) = ∑ c, w c a

namespace Switch
variable {A : Type} [Fintype A] (W : Switch A)
def N (A : Type) [Fintype A] := Fintype.card A + 1
def base (A : Type) [Fintype A] := 20 * N A
def unit (A : Type) [Fintype A] := (base A)^6
def label (a : A) := N A + W.idx a
def pay (i : Piece A) := if i.1.2 then W.w i.2 i.1.1 else 0
def digits (i : Piece A) (c : Col) := if i.2 = c then W.label i.1.1 else 0
def addr (v : Port A) (c : Col) := W.label (W.perm c v).1
def cost (i : Piece A) := 200*unit A + word (base A) (W.pay i) (W.digits i)
def demand (v : Port A) := 1000*unit A + word (base A) (W.need v) (W.addr v)
def On (σ : Col → A → Bool) (v : Port A) (c : Col) :=
  if (W.perm c v).2 = σ c (W.perm c v).1 then W.w c (W.perm c v).1 else 0
def Works := ∃ σ, ∀ v, ∑ c, W.On σ v c = W.need v

theorem lBound (a : A) : N A ≤ W.label a ∧ W.label a < 2*N A := by
  have := W.bd a; unfold label N; omega
theorem addrB (v : Port A) (c : Col) : W.addr v c < base A :=
  (W.lBound _).2.trans_le (by unfold base; omega)
theorem payB (i : Piece A) : W.pay i ≤ 2 := by
  unfold pay; split; exact W.small _ _; exact Nat.zero_le _
theorem digB (i : Piece A) (c : Col) : W.digits i c < 2*N A := by
  unfold digits; split; exact (W.lBound _).2; unfold N; omega
theorem demB (v : Port A) : W.demand v < 1001*unit A := by
  have h := word_bound (v := W.addr v) (a := W.need v)
    (by have := W.limit v; unfold base N; omega) (W.addrB v)
  unfold demand unit; omega

theorem total : ∑ i, W.cost i = ∑ v, W.demand v := by
  have h1 : ∑ i, W.pay i = ∑ v, W.need v := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp [Fintype.sum_bool,pay,W.bal]
  have h2 : (fun c => ∑ i, W.digits i c) = (fun c => ∑ v, W.addr v c) := by
    funext c
    rw [Fintype.sum_prod_type]
    simpa [digits,addr] using (Equiv.sum_comp (W.perm c) (fun v => W.label v.1)).symm
  unfold cost demand
  rw [sum_add_distrib,sum_add_distrib,word_sum,word_sum,h1,h2]
  simp [Piece,Fintype.card_prod,Col]
  <;> ring

def ins : Instance (Piece A) (Port A) where
  t := W.cost
  d := W.demand
  s := unit A
  pos := by unfold unit base N; positivity
  lo := by intro i; have : 0 < unit A := by unfold unit base N; positivity
           unfold cost; omega
  hi := by
    intro i
    have h : W.pay i < base A := by have := W.payB i; unfold base N; omega
    have hi := word_bound h (fun c => (W.digB i c).trans_le (show 2*N A ≤ base A by unfold base; omega))
    unfold cost unit; omega
  room := by intro v; have := W.demB v; omega
  sum := W.total

theorem readBin {s : Finset (Piece A)} {v : Port A} (h : ∑ i ∈ s, W.cost i = W.demand v) :
    (∑ i ∈ s, W.pay i) = W.need v ∧ ∀ c, ∃ i ∈ s, i.2 = c ∧ i.1.1 = (W.perm c v).1 ∧
      ∀ j ∈ s, j.2 = c → j = i := by
  have hc : s.card ≤ 5 := by
    have he : ∑ _i ∈ s, 200*unit A ≤ ∑ i ∈ s, W.cost i :=
      sum_le_sum fun i _ => Nat.le_add_right _ _
    rw [sum_const,smul_eq_mul,h] at he
    by_contra! hn
    have e := Nat.mul_le_mul_right (200*unit A) hn
    have := W.demB v
    omega
  have a : (∑ i ∈ s, W.pay i) < base A := by
    have hh := sum_le_sum (s := s) (fun i _ => W.payB i)
    simp only [sum_const,smul_eq_mul] at hh
    unfold base N; omega
  have b (c) : (∑ i ∈ s, W.digits i c) < base A := by
    have hh := sum_le_sum (s := s) (fun i _ => (W.digB i c).le)
    rw [sum_const,smul_eq_mul] at hh
    have := Nat.mul_le_mul_right (2*N A) hc
    unfold base N at *; omega
  have d : W.need v < base A := by have := W.limit v; unfold base N; omega
  unfold cost demand at h
  rw [sum_add_distrib,sum_const,smul_eq_mul,word_sum,← mul_assoc,mul_comm _ (unit A),
    mul_comm 1000,add_comm,add_comm (_ * 1000)] at h
  have e := unique_digit (word_bound a b) (word_bound d (W.addrB v)) h
  obtain ⟨ea,eb⟩ := word_unique a d b (W.addrB v) e.1
  refine ⟨ea,fun c => ?_⟩
  have he := congr_fun eb c
  let t := s.filter (fun i => i.2 = c)
  change (∑ i ∈ s, if i.2 = c then W.label i.1.1 else 0) = W.label (W.perm c v).1 at he
  rw [← sum_filter] at he
  have hle := sum_le_sum (s := t) (fun i _ => (W.lBound i.1.1).1)
  change ∑ i ∈ t, W.label i.1.1 = _ at he
  rw [sum_const,smul_eq_mul,he] at hle
  have card : t.card = 1 := by
    have hh := W.lBound (W.perm c v).1
    rcases Nat.eq_zero_or_pos t.card with hz|hz
    · rw [card_eq_zero.mp hz,sum_empty] at he
      unfold N at *; omega
    by_contra hc
    have := Nat.mul_le_mul_right (N A) (show 2 ≤ t.card by omega)
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp card
  have hi' : i ∈ t := by simp [hi]
  rw [hi,sum_singleton] at he
  exact ⟨i,(mem_filter.mp hi').1,(mem_filter.mp hi').2,W.inj (Nat.add_left_cancel he),
    fun j hj hc => mem_singleton.mp (hi ▸ (show j ∈ t from mem_filter.mpr ⟨hj,hc⟩))⟩

theorem iff_work : packs W.ins.t W.ins.d ↔ W.Works := by
  letI : DecidableEq (Port A) := fun a b => Classical.propDecidable (a = b)
  constructor
  · rintro ⟨f,hf⟩
    let S (v : Port A) := univ.filter (fun i => f i = v)
    have e (v) := W.readBin (s := S v) (v := v) (hf v)
    choose z hz hc ha hu using fun v => (e v).2
    have inj (c : Col) : Injective (fun v => z v c) := by
      intro v w he
      have h1 := (mem_filter.mp (hz v c)).2
      have h2 := (mem_filter.mp (hz w c)).2
      dsimp only at he
      rw [he,h2] at h1
      exact h1.symm
    let b (c : Col) (x : Port A) := (z ((W.perm c).symm x) c).1.2
    have hb (c : Col) (a : A) : b c (a,true) ≠ b c (a,false) := by
      intro he
      have h (x : Port A) : z ((W.perm c).symm x) c = ((x.1,b c x),c) :=
        Prod.ext (Prod.ext (by rw [ha,Equiv.apply_symm_apply]) rfl) (hc _ _)
      have hh := inj c (a₁ := (W.perm c).symm (a,true)) (a₂ := (W.perm c).symm (a,false))
        (by dsimp only; rw [h,h]; simp only [he])
      have := (W.perm c).symm.injective hh
      simp at this
    let σ (c : Col) (a : A) := b c (a,true)
    have eq (c) (x : Port A) : b c x = true ↔ x.2 = σ c x.1 := by
      rcases x with ⟨a,t⟩
      have hh := hb c a
      cases t <;> simp only [σ] <;> cases h1 : b c (a,true) <;>
        cases h2 : b c (a,false) <;> simp_all only [ne_eq,not_true_eq_false,Bool.false_eq_true,
          Bool.true_eq_false,iff_self]
    refine ⟨σ,fun v => ?_⟩
    have hs : S v = univ.image (z v) := by
      ext i
      constructor
      · intro h
        exact mem_image.mpr ⟨i.2,mem_univ _,(hu v i.2 i h rfl).symm⟩
      · intro h
        obtain ⟨c,_,rfl⟩ := mem_image.mp h
        exact hz _ _
    rw [← (e v).1,hs,sum_image]
    · apply sum_congr rfl
      intro c _
      have h := eq c (W.perm c v)
      simp only [b,Equiv.symm_apply_apply] at h
      simp only [pay,ha,hc,h,On]
    intro c _ d _ he
    exact (hc v c).symm.trans ((congr_arg Prod.snd he).trans (hc v d))
  · rintro ⟨σ,hσ⟩
    let flip (c : Col) (x : Port A) : Port A := (x.1,decide (x.2 = σ c x.1))
    have invol (c x) : flip c (flip c x) = x := by
      rcases x with ⟨a,t⟩
      cases t <;> cases e : σ c a <;> simp [flip,e]
    let f (i : Piece A) := (W.perm i.2).symm (flip i.2 i.1)
    refine ⟨f,fun v => ?_⟩
    let z (c : Col) : Piece A := (flip c (W.perm c v),c)
    have he : univ.filter (fun i => f i = v) = univ.image z := by
      ext i
      constructor
      · intro hi
        have h := (mem_filter.mp hi).2
        refine mem_image.mpr ⟨i.2,mem_univ _,?_⟩
        unfold z
        rw [← h]
        simp only [f,Equiv.apply_symm_apply,invol]
      · intro h
        obtain ⟨c,_,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _,by simp [z,f,invol]⟩
    change ∑ i ∈ univ.filter (fun i => f i = v), W.cost i = W.demand v
    rw [he,sum_image ((show Injective z from fun _ _ h => congr_arg Prod.snd h).injOn)]
    have hpay (c : Col) : W.pay (z c) = W.On σ v c := by simp [z,flip,pay,On]
    have hd : (fun c => ∑ d, W.digits (z d) c) = W.addr v := by
      funext c; simp [digits,z,flip,addr]
    unfold cost demand
    rw [sum_add_distrib,sum_const,smul_eq_mul,word_sum _ _ (fun c => W.pay (z c))
      (fun c => W.digits (z c)),hd]
    simp only [hpay,hσ,card_univ,Col,Fintype.card_fin]
    ring
end Switch
end Frog
namespace Frog
open Finset Function Computability
open scoped Classical
namespace SAT
variable (φ : zq5)
abbrev J := Fin φ.clauses.length
abbrev X := Fin φ.numVars
abbrev Slot := J φ × Fin 3
abbrev A := (X φ × Slot φ) ⊕ J φ
def lit (j : J φ) (k : Fin 3) : X φ × Bool :=
  let u := φ.clauses.get j
  if k = 0 then u.1 else if k = 1 then u.2.1 else u.2.2
def flat : Slot φ ≃ Fin (φ.clauses.length*3) := finProdFinEquiv
def serial : A φ ≃ Fin (φ.numVars*(φ.clauses.length*3)+φ.clauses.length) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) (flat φ)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv
def turn := ((flat φ).trans (finRotate _)).trans (flat φ).symm

def shift : Equiv.Perm (Port (A φ)) where
  toFun
    | (.inl (x,i),true) => (.inl (x,turn φ i),true)
    | a => a
  invFun
    | (.inl (x,i),true) => (.inl (x,(turn φ).symm i),true)
    | a => a
  left_inv := by rintro ⟨(⟨x,i⟩|j),(_|_)⟩ <;> simp
  right_inv := by rintro ⟨(⟨x,i⟩|j),(_|_)⟩ <;> simp

def swap (k : Fin 3) : Port (A φ) → Port (A φ)
  | (.inl (x,j,i),b) => if b = true ∧ i = k ∧ x = (lit φ j k).1 then
      (.inr j,!(lit φ j k).2) else (.inl (x,j,i),b)
  | (.inr j,b) => if b = !(lit φ j k).2 then (.inl ((lit φ j k).1,j,k),true) else (.inr j,b)

theorem swap_swap (k : Fin 3) : Involutive (swap φ k) := by
  rintro ⟨(⟨x,j,i⟩|j),b⟩
  · by_cases h : b = true ∧ i = k ∧ x = (lit φ j k).1
    · obtain ⟨rfl,rfl,rfl⟩ := h; simp [swap]
    simp only [swap,if_neg h]
  · by_cases h : b = !(lit φ j k).2
    · subst b; simp [swap]
    simp only [swap,if_neg h]

def perm (c : Col) : Equiv.Perm (Port (A φ)) :=
  if c = 0 then Equiv.refl _ else if c = 1 then shift φ
  else (swap_swap φ ⟨c.val-2,by omega⟩).toPerm

def wt (c : Col) : A φ → ℕ
  | .inl (_,_,i) => if c = 0 then 2 else if c = 1 ∨ c.val = i.val+2 then 1 else 0
  | .inr _ => 1
def quota : Port (A φ) → ℕ
  | (.inl _,_) => 2
  | (.inr _,b) => if b then 3 else 2

def W : Switch (A φ) where
  idx a := (serial φ a).val
  inj := fun _ _ h => (serial φ).injective (Fin.ext h)
  bd a := by rw [Fintype.card_congr (serial φ),Fintype.card_fin]; exact (serial φ a).isLt
  perm := perm φ
  w := wt φ
  small := by rintro c (⟨x,j,i⟩|j) <;> simp only [wt] <;> (try split_ifs) <;> decide
  need := quota φ
  limit := by rintro ⟨(a|a),b⟩ <;> cases b <;> simp [quota]
  bal := by
    rintro (⟨x,j,i⟩|j)
    · fin_cases i <;> simp only [quota,Fin.sum_univ_succ,wt] <;> decide
    simp [quota,wt,Col]

abbrev BitsAt := Col → A φ → Bool
def col (k : Fin 3) : Col := ⟨k.val+2,by omega⟩
def signal (σ : BitsAt φ) (x : X φ) (j : J φ) (i : Fin 3) (b : Bool) :=
  if b = true ∧ x = (lit φ j i).1 then
    if (!(lit φ j i).2) = σ (col i) (.inr j) then 1 else 0
  else if b = σ (col i) (.inl (x,j,i)) then 1 else 0
def see (σ : BitsAt φ) (j : J φ) (k : Fin 3) (b : Bool) :=
  if b = !(lit φ j k).2 then
    if true = σ (col k) (.inl ((lit φ j k).1,j,k)) then 1 else 0
  else if b = σ (col k) (.inr j) then 1 else 0

theorem connect (k : Fin 3) (a : Port (A φ)) : (W φ).perm (col k) a = swap φ k a := by
  fin_cases k <;> rfl

theorem cable (σ : BitsAt φ) (x : X φ) (j : J φ) (i k : Fin 3) (b : Bool) :
    (W φ).On σ (.inl (x,j,i),b) (col k) = if i = k then signal φ σ x j i b else 0 := by
  have hc : ∀ k, col k ≠ 0 ∧ col k ≠ 1 := by decide
  simp only [Switch.On,connect,swap]
  by_cases he : i = k
  · subst i
    by_cases h : b = true ∧ x = (lit φ j k).1 <;>
      simp [signal,h,W,wt,(hc k).1,show (col k).val = k.val+2 from rfl]
  have h : (col k).val ≠ i.val + 2 := by unfold col; simp; exact fun h => he (Fin.ext h.symm)
  simp [he,W,wt,(hc k).1,(hc k).2,h]

theorem wire (σ : BitsAt φ) (j : J φ) (k : Fin 3) (b : Bool) :
    (W φ).On σ (.inr j,b) (col k) = see φ σ j k b := by
  have hc : ∀ k, col k ≠ 0 ∧ col k ≠ 1 := by decide
  simp only [Switch.On,connect,swap,see]
  by_cases he : b = !(lit φ j k).2 <;>
    simp [he,W,wt,(hc k).1,show (col k).val = k.val+2 from rfl]

def bit (b t : Bool) := if b = t then 1 else 0

theorem sum5 (f : Col → ℕ) :
    ∑ c, f c = f 0 + (f 1 + (f (col 0) + (f (col 1) + f (col 2)))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; rfl

theorem node (σ : BitsAt φ) (x : X φ) (j : J φ) (i : Fin 3) (b : Bool) :
    ∑ c, (W φ).On σ (.inl (x,j,i),b) c =
    2*bit b (σ 0 (.inl (x,j,i))) +
    (bit b (σ 1 (.inl (x,if b then turn φ (j,i) else (j,i)))) + signal φ σ x j i b) := by
  rw [sum5,cable,cable,cable]
  have h : (W φ).On σ (.inl (x,j,i),b) 0 = 2*bit b (σ 0 (.inl (x,j,i))) := by
    change (if b = σ 0 (.inl (x,j,i)) then 2 else 0) = _
    unfold bit; split <;> rfl
  have h' : (W φ).On σ (.inl (x,j,i),b) 1 =
      bit b (σ 1 (.inl (x,if b then turn φ (j,i) else (j,i)))) := by
    cases b <;> rfl
  rw [h,h']
  fin_cases i <;> simp

theorem clause (σ : BitsAt φ) (j : J φ) (b : Bool) :
    ∑ c, (W φ).On σ (.inr j,b) c =
    bit b (σ 0 (.inr j)) + (bit b (σ 1 (.inr j)) +
      (see φ σ j 0 b + (see φ σ j 1 b + see φ σ j 2 b))) := by
  rw [sum5,wire,wire,wire]
  rfl

theorem const_cycle (f : Slot φ → Bool) (hf : ∀ i, f (turn φ i) = f i) (i j : Slot φ) :
    f i = f j := by
  let n := φ.clauses.length*3
  letI : NeZero n := (flat φ i).neZero
  let g (x : Fin n) := f ((flat φ).symm x)
  have h (x : Fin n) : g (finRotate n x) = g x := by
    simpa only [g,turn,Equiv.trans_apply,Equiv.apply_symm_apply] using hf ((flat φ).symm x)
  have it (k : ℕ) (x : Fin n) : g ((finRotate n)^[k] x) = g x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',h,ih]
  let a : Fin n := flat φ i
  let b : Fin n := flat φ j
  have he := it (a-b).val b
  rw [← finCycle_eq_finRotate_iterate,finCycle_apply,add_sub_cancel] at he
  simpa [a,b,g] using he

def yes (τ : X φ → Bool) (j : J φ) (k : Fin 3) :=
  decide (τ (lit φ j k).1 = (lit φ j k).2)

theorem sat_def (τ : X φ → Bool) :
    (∀ c ∈ φ.clauses, c.zq5o τ) ↔ ∀ j, yes φ τ j 0 ∨ yes φ τ j 1 ∨ yes φ τ j 2 := by
  constructor
  · intro h j
    simpa [yes,lit] using h _ (List.get_mem φ.clauses j)
  · intro h c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    simpa [yes,lit] using h j

theorem ties (b t u : Bool) (r : ℕ) (hr : r ≤ 1)
    (he : 2*bit b t + (bit b u + r) = 2) : u = !t ∧ r = bit b (!t) := by
  cases b <;> cases t <;> cases u <;> simp [bit] at * <;> omega

theorem sound (h : (W φ).Works) : φ.IsSatisfiable := by
  obtain ⟨σ,hσ⟩ := h
  have e (x : X φ) (j : J φ) (i : Fin 3) (b : Bool) :=
    ties b (σ 0 (.inl (x,j,i))) (σ 1 (.inl (x,if b then turn φ (j,i) else (j,i))))
      (signal φ σ x j i b) (by unfold signal; split_ifs <;> decide)
      (by rw [← node,hσ]; rfl)
  have hc (x : X φ) (s : Slot φ) : σ 1 (.inl (x,turn φ s)) = σ 1 (.inl (x,s)) :=
    (e x s.1 s.2 true).1.trans (e x s.1 s.2 false).1.symm
  by_cases hz : Nonempty (Slot φ)
  case neg =>
    refine ⟨fun _ => false,(sat_def φ _).mpr (fun j => ?_)⟩
    exact (hz ⟨j,0⟩).elim
  obtain ⟨s⟩ := hz
  let τ (x : X φ) := !σ 1 (.inl (x,s))
  have eq (x : X φ) (j : J φ) (k : Fin 3) (b : Bool) :
      signal φ σ x j k b = bit b (!τ x) := by
    rw [(e x j k b).2,← (e x j k false).1]
    simp only [τ,Bool.not_not,Bool.false_eq_true,if_false]
    rw [const_cycle φ (fun i => σ 1 (.inl (x,i))) (hc x) (j,k) s]
  have ev (j : J φ) (k : Fin 3) : see φ σ j k true = bit true (yes φ τ j k) := by
    have a := eq (lit φ j k).1 j k true
    have b := eq (lit φ j k).1 j k false
    simp only [signal,if_true,and_self,Bool.false_eq_true,false_and,if_false,bit] at a b
    unfold see bit yes
    generalize (lit φ j k).2 = u at *
    generalize τ (lit φ j k).1 = t at *
    generalize σ (col k) (.inr j) = v at *
    generalize σ (col k) (.inl ((lit φ j k).1,j,k)) = w at *
    cases u <;> cases t <;> cases v <;> cases w <;> simp_all only [Bool.not_true,
      Bool.not_false, Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,decide_true,
      decide_false] <;> omega
  refine ⟨τ,(sat_def φ τ).mpr fun j => ?_⟩
  have he := hσ (.inr j,true)
  rw [clause,ev,ev,ev] at he
  change _ = 3 at he
  by_contra! hh
  simp only [bit,hh.1,hh.2.1,hh.2.2,Bool.true_eq_false,if_false] at he
  split_ifs at he <;> omega

theorem bonus : ∀ a b c : Bool, (a ∨ b ∨ c) → ∃ d e : Bool, ∀ t : Bool,
    bit t d + (bit t e + (bit t a + (bit t b + bit t c))) = if t then 3 else 2 := by decide

theorem complete (h : φ.IsSatisfiable) : (W φ).Works := by
  obtain ⟨τ,hτ⟩ := h
  choose d e he using fun j => bonus _ _ _ ((sat_def φ τ).mp hτ j)
  let σ : BitsAt φ := fun c a => match a with
    | .inl (x,_) => if c = 0 then τ x else !τ x
    | .inr j => if c = 0 then d j else if c = 1 then e j else yes φ τ j ⟨c.val-2,by omega⟩
  have sc (j : J φ) (k : Fin 3) : σ (col k) (.inr j) = yes φ τ j k := by fin_cases k <;> rfl
  have sv (x : X φ) (s : Slot φ) (k : Fin 3) : σ (col k) (.inl (x,s)) = !τ x := by
    fin_cases k <;> rfl
  have se (j : J φ) (k : Fin 3) (b : Bool) : see φ σ j k b = bit b (yes φ τ j k) := by
    unfold see
    rw [sv _ (j,k),sc]
    unfold yes bit
    cases b <;> cases h : (lit φ j k).2 <;> cases t : τ (lit φ j k).1 <;> decide
  have si (x : X φ) (j : J φ) (i : Fin 3) (b : Bool) :
      signal φ σ x j i b = bit b (!τ x) := by
    unfold signal
    rw [sc,sv x (j,i)]
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      unfold bit yes
      cases (lit φ j i).2 <;> cases τ (lit φ j i).1 <;> decide
    rfl
  refine ⟨σ,?_⟩
  rintro ⟨(⟨x,j,i⟩|j),b⟩
  · rw [node,si]
    change 2*bit b (τ x) + (bit b (!τ x) + bit b (!τ x)) = 2
    cases b <;> cases τ x <;> decide
  · rw [clause,se,se,se]
    exact he j b

theorem correct : packs (W φ).ins.t (W φ).ins.d ↔ φ ∈ zq4y :=
  (W φ).iff_work.trans ⟨sound φ,complete φ⟩
end SAT
end Frog
namespace Frog
open Finset Function
open scoped Classical

structure Table where
  count : ℕ
  height : ℕ
  qty : ℕ → ℕ
  attach : ℕ → ℕ

abbrev Pos := ℕ × ℕ
namespace Table
variable (t : Table)
def width (i : ℕ) := if i = 0 then t.height else t.qty (i-1)
def vs := (List.range (t.count+1)).flatMap fun i =>
  (List.range (t.width i)).map (fun a => (i,a))
def up (x : Pos) : Pos :=
  if x.1 = 0 then (0,min (x.2+1) (t.height-1))
  else if x.2 = 0 then (0,t.attach (x.1-1)) else (x.1,0)
def adj (x y : Pos) := !(x == y) && ((t.up x == y) || (t.up y == x))
def out : Bits := unary t.vs.length ++ unary (t.height-1) ++
  t.vs.flatMap fun x => t.vs.map (t.adj x)

theorem nodup : t.vs.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => List.nodup_range.map (fun _ _ e => congr_arg Prod.snd e),?_⟩
  apply List.nodup_range.imp
  intro a b h x ha hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,e⟩ := List.mem_map.mp hb
  exact h (congr_arg Prod.fst e.symm)

theorem represent {K : Type} (L : Layout K) (E : K ≃ Fin t.count)
    (hh : t.height = L.H) (hm : ∀ i, t.qty (E i).val = L.m i)
    (ha : ∀ i, t.attach (E i).val = (L.a i).val) :
    ∃ e : Fin t.vs.length ≃ L.Vertex,
      t.out = encode (net e L.up) (e.symm L.root) := by
  let lab : L.Vertex → Pos := Sum.elim (fun u => (0,u.val))
    (fun v => ((E v.1).val+1,v.2.val))
  have inj : Injective lab := by
    rintro (u|⟨i,u⟩) (v|⟨j,v⟩) h <;> simp [lab] at h
    · exact congr_arg _ (Fin.ext h)
    obtain rfl := E.injective (Fin.ext h.1)
    rw [Fin.ext h.2]
  have hl (v : L.Vertex) : lab v ∈ t.vs := by
    apply List.mem_flatMap.mpr
    rcases v with u|⟨i,u⟩
    · exact ⟨0,by simp,List.mem_map.mpr ⟨u.val,by simp [width,hh],rfl⟩⟩
    exact ⟨(E i).val+1,by simp,List.mem_map.mpr ⟨u.val,by simp [width,hm],rfl⟩⟩
  have hx (l : Fin t.vs.length) : ∃ v, lab v = t.vs.get l := by
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp (List.get_mem t.vs l)
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    rw [← e]
    rw [List.mem_range] at hi hj
    cases i with
    | zero => exact ⟨.inl ⟨j,by simpa [width,hh] using hj⟩,rfl⟩
    | succ i =>
      obtain ⟨k,hk⟩ := E.surjective ⟨i,by omega⟩
      have he : (E k).val = i := congr_arg Fin.val hk
      exact ⟨.inr ⟨k,⟨j,by simpa [width,← he,hm] using hj⟩⟩,by simp [lab,he]⟩
  choose f hf using hx
  have hb : Bijective f := by
    constructor
    · intro a b h
      apply List.nodup_iff_injective_get.mp t.nodup
      rw [← hf,← hf,h]
    intro v
    obtain ⟨l,hl⟩ := List.mem_iff_get.mp (hl v)
    exact ⟨l,inj ((hf l).trans hl)⟩
  let e := Equiv.ofBijective f hb
  have he (i) : lab (e i) = t.vs.get i := hf i
  have hu (v) : t.up (lab v) = lab (L.up v) := by
    rcases v with v|⟨i,v⟩
    · simp [up,lab,Layout.up,hh]
    by_cases h : v.val = 0 <;> simp [up,lab,Layout.up,h,ha,Layout.hub]
  have hr : (e.symm L.root).val = t.height-1 := by
    have h := he (e.symm L.root)
    rw [e.apply_symm_apply] at h
    let l := ((List.range t.height).map (fun a => (0,a)))
    have ht : t.vs = l ++ ((List.range t.count).map Nat.succ).flatMap
        (fun i => (List.range (t.width i)).map (fun a => (i,a))) := by
      simp only [vs,List.range_succ_eq_map,List.flatMap_cons,l,width,if_true]
    have hp : 0 < t.height := hh.symm ▸ L.pos
    have hl : t.height ≤ t.vs.length := by rw [ht]; simp [l]
    let i : Fin t.vs.length := ⟨t.height-1,by omega⟩
    have hi : t.vs.get i = lab L.root := by
      change t.vs[t.height-1] = _
      have hh1 : t.height-1 < l.length := by simp [l]; omega
      simp only [ht,List.getElem_append_left hh1]
      simp [l,lab,Layout.root,hh]
    exact congr_arg Fin.val ((List.nodup_iff_injective_get.mp t.nodup) (h.symm.trans hi.symm))
  have had (a b) : t.adj (t.vs.get a) (t.vs.get b) = decide ((net e L.up).Adj a b) := by
    rw [← he,← he]
    apply Bool.eq_iff_iff.mpr
    simp [adj,net,links,hu,inj.eq_iff]
  refine ⟨e,?_⟩
  unfold out encode
  rw [hr]
  congr 1
  have ht := List.map_get_finRange t.vs
  conv_lhs => arg 2; rw [← ht]
  rw [List.flatMap_map]
  congr 1
  funext a
  change t.vs.map (t.adj (t.vs.get a)) = _
  conv_lhs => arg 2; rw [← ht]
  rw [List.map_map]
  exact congr_arg (fun k => (List.finRange t.vs.length).map k) (funext (had a))

end Table
end Frog
namespace Frog
open Turing Computability
variable {α Γ : Type} {ea : α → List Γ}
  {a b c d : α → ℕ}

theorem pEq (ha : zq0 ea zq2 a) (hb : zq0 ea zq2 b) (hc : zq0 ea zq2 c) (hd : zq0 ea zq2 d) :
    zq0 ea zq2 (fun x => if a x = b x then c x else d x) :=
  ((peq ha hb).ite hc hd).of_eq fun _ => by simp

theorem pLt (ha : zq0 ea zq2 a) (hb : zq0 ea zq2 b) (hc : zq0 ea zq2 c) (hd : zq0 ea zq2 d) :
    zq0 ea zq2 (fun x => if a x < b x then c x else d x) :=
  ((plt ha hb).ite hc hd).of_eq fun _ => by simp

variable [Finite Γ]
theorem ppow (ha : zq0 ea zq2 a) (n : ℕ) : zq0 ea zq2 (fun x => a x ^ n) := by
  induction n with
  | zero => simpa using (zq7y (ea := ea) (eb := zq2) 1)
  | succ n ih => simpa only [pow_succ] using pmul ih ha

abbrev pe := zq6 zq2 zq2
structure PC (t : zq5 → Table) : Prop where
  count : zq0 zqi zq2 (fun x => (t x).count)
  height : zq0 zqi zq2 (fun x => (t x).height)
  qty : zq0 (zq6 zqi zq2) zq2 (fun p => (t p.1).qty p.2)
  attach : zq0 (zq6 zqi zq2) zq2 (fun p => (t p.1).attach p.2)

namespace PC
variable {t : zq5 → Table} (h : PC t) {φ : α → zq5} (hp : zq0 ea zqi φ)
include h hp
theorem flat {f : α → Pos → Bits} (hf : zq0 (zq6 ea pe) id (fun x => f x.1 x.2)) :
    zq0 ea id (fun x => (t (φ x)).vs.flatMap (f x)) := by
  have hx : zq0 (zq6 ea zq2) zqi (fun x => φ x.1) := zq3n.comp hp
  have hi : zq0 (zq6 ea zq2) zq2 Prod.snd := zq3m
  have hw : zq0 (zq6 ea zq2) zq2 (fun x => (t (φ x.1)).width x.2) :=
    pEq hi (zq7y 0) (hx.comp h.height) ((hx.prodMk (psub hi (zq7y 1))).comp h.qty)
  have body : zq0 (zq6 (zq6 ea zq2) zq2) id
      (fun x => f x.1.1 (x.1.2,x.2)) :=
    (((zq3n.comp zq3n).prodMk ((zq3n.comp zq3m).prodMk zq3m))).comp hf
  refine ((padd (hp.comp h.count) (zq7y 1)).zq7t (hw.zq7t body)).of_eq fun x => ?_
  simp [Table.vs,List.flatMap_assoc,List.flatMap_map,Function.comp_def]

theorem parent {u : α → Pos} (hu : zq0 ea pe u) :
    zq0 ea pe (fun x => (t (φ x)).up (u x)) := by
  have i := hu.comp zq3n
  have j := hu.comp zq3m
  have hi := peq i (zq7y 0)
  have hj := peq j (zq7y 0)
  have f := (hp.prodMk (psub i (zq7y 1))).comp h.attach
  have l := padd j (zq7y 1)
  have r := psub (hp.comp h.height) (zq7y 1)
  have m := (ple l r).ite l r
  have a : zq0 ea zq2 (fun x => if (u x).1 = 0 then 0 else if (u x).2 = 0 then 0 else (u x).1) :=
    pEq i (zq7y 0) (zq7y 0) (pEq j (zq7y 0) (zq7y 0) i)
  refine (a.prodMk (hi.ite m (hj.ite f (zq7y 0)))).of_eq fun x => ?_
  simp only [Table.up,Function.comp_apply,decide_eq_true_eq,min_def]
  split_ifs <;> rfl

omit h hp in
theorem same {u v : α → Pos} (hu : zq0 ea pe u) (hv : zq0 ea pe v) :
    zq0 ea encodeBool (fun x => u x == v x) := by
  refine ((peq (hu.comp zq3n) (hv.comp zq3n)).and
    (peq (hu.comp zq3m) (hv.comp zq3m))).of_eq fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp [Prod.ext_iff]

theorem edge {u v : α → Pos} (hu : zq0 ea pe u) (hv : zq0 ea pe v) :
    zq0 ea encodeBool (fun x => (t (φ x)).adj (u x) (v x)) :=
  (same hu hv).not.and ((same (h.parent hp hu) hv).or (same (h.parent hp hv) hu))

omit hp in
theorem output : zq0 zqi id (fun φ => (t φ).out) := by
  have I := zq12 zqi
  have num : zq0 zqi zq2 (fun φ => (t φ).vs.length) := by
    refine (plen (h.flat I (f := fun _ _ => [true]) (zq7y _))).of_eq fun x => ?_
    simp [List.length_flatMap]
  have rows : zq0 (zq6 zqi pe) id (fun p => (t p.1).vs.map ((t p.1).adj p.2)) := by
    have a : zq0 (zq6 (zq6 zqi pe) pe) encodeBool
        (fun p => (t p.1.1).adj p.1.2 p.2) := h.edge (zq3n.comp zq3n) (zq3n.comp zq3m) zq3m
    refine (h.flat (ea := zq6 zqi pe) zq3n (f := fun p v => [(t p.1).adj p.2 v]) (a.comp zq7z)).of_eq ?_
    intro p
    exact List.flatMap_pure_eq_map ((t p.1).adj p.2) (t p.1).vs
  exact zqi3 (zqi3 (num.comp zq68) ((psub h.height (zq7y 1)).comp zq68))
    (h.flat I (f := fun p v => (t p).vs.map ((t p).adj v)) rows)
end PC
end Frog
namespace Frog.SAT
open Computability
variable (φ : zq5)
def stride := φ.clauses.length*3
def border := φ.numVars * stride φ
def rows := border φ + φ.clauses.length
def ports := rows φ * 2
def pieces := ports φ * 5
def arms := pieces φ + (ports φ + 12)
def radix := 20*(rows φ+1)
def size := radix φ ^ 6
def R := size φ * 2185
def M := (R φ + arms φ)^77
def H := M φ*R φ + 1

def readX (j : ℕ) (k : Fin 3) :=
  if k = 0 then zq5r φ j else if k = 1 then zq5m φ j else zq5q φ j
def readB (j : ℕ) (k : Fin 3) :=
  if (if k = 0 then zq4x φ j else if k = 1 then zq4v φ j else zq4w φ j) then 0 else 1

def portSwap (k : Fin 3) (u b : ℕ) :=
  let d := stride φ
  let p := u%d
  let j := p/3
  let l := u-border φ
  if u < border φ then
    if b = 1 then if p%3 = k.val then
      if u/d = readX φ j k then border φ+j else u
    else u else u
  else if b = readB φ l k then k.val + 3*l + d*readX φ l k else u

def rotate (u b : ℕ) :=
  let d := stride φ
  if u < border φ then
    if b = 1 then (u%d+1)%d + d*(u/d) else u
  else u

def src (c : Col) (u b : ℕ) :=
  if c = 0 then u else if c = 1 then rotate φ u b else portSwap φ ⟨c.val-2,by omega⟩ u b
def mass (u c : ℕ) :=
  if u < border φ then if c = 0 then 2 else if c = 1 then 1 else
    if c = (u%stride φ)%3+2 then 1 else 0
  else 1
def tag (u : ℕ) := rows φ+1+u
def price (i : ℕ) :=
  let v := i/5
  let c := i%5
  let u := v/2
  200*size φ + word (radix φ) (if v%2 = 1 then mass φ u c else 0)
    (fun k => if c = k.val then tag φ u else 0)
def bill (v : ℕ) :=
  let u := v/2
  let b := v%2
  1000*size φ + word (radix φ) (if u < border φ then 2 else if b = 1 then 3 else 2)
    (fun k => tag φ (src φ k u b))
def spareN (i : ℕ) :=
  if i = 0 then 160 else if i = 1 then 162 else if i = 2 then 173 else
  if i = 3 then 174 else if i = 4 then 175 else if i = 5 then 182 else
  if i = 6 then 188 else if i = 7 then 189 else if i = 8 then 192 else
  if i = 9 then 195 else if i = 10 then 197 else 198
def vol (j : ℕ) :=
  if j < ports φ then bill φ j else size φ * spareN (j-ports φ)
def make : Table where
  count := arms φ
  height := H φ
  qty i := if i < pieces φ then M φ*price φ i else H φ-M φ*vol φ (i-pieces φ)
  attach i := if i < pieces φ then M φ*price φ i - 2 else 0
end Frog.SAT
namespace Frog.SAT
open Computability
open scoped Classical
variable (φ : zq5)
abbrev K := Piece (A φ) ⊕ (Port (A φ) ⊕ Fin 12)
def bv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide
def pv : Port (A φ) ≃ Fin (ports φ) :=
  (Equiv.prodCongr (serial φ) bv).trans finProdFinEquiv
def ip : Piece (A φ) ≃ Fin (pieces φ) :=
  (Equiv.prodCongr (pv φ) (Equiv.refl _)).trans finProdFinEquiv
def bp : Port (A φ) ⊕ Fin 12 ≃ Fin (ports φ+12) :=
  (Equiv.sumCongr (pv φ) (Equiv.refl _)).trans finSumFinEquiv
def keys : K φ ≃ Fin (arms φ) := (Equiv.sumCongr (ip φ) (bp φ)).trans finSumFinEquiv
theorem rows_eq : rows φ = Fintype.card (A φ) := by
  rw [Fintype.card_congr (serial φ),Fintype.card_fin]; rfl
theorem size_eq : size φ = Switch.unit (A φ) := by
  unfold size radix; rw [rows_eq]; rfl
theorem M_eq : M φ = (W φ).ins.P.M := by
  have h : arms φ = Fintype.card (K φ) := by
    rw [Fintype.card_congr (keys φ),Fintype.card_fin]
  unfold M R
  rw [h,size_eq];rfl
theorem H_eq : H φ = (W φ).ins.P.H := by
  unfold H R; rw [M_eq,size_eq]; rfl
theorem litX (j : J φ) (k : Fin 3) :
    readX φ j.val k = (lit φ j k).1.val := by
  simp [readX,lit,j.isLt]
  split_ifs <;> rfl
theorem litB (j : J φ) (k : Fin 3) :
    readB φ j.val k = (bv (!(lit φ j k).2)).val := by
  fin_cases k <;> simp [readB,lit,j.isLt,bv] <;> split_ifs <;> simp_all
theorem sndB (b : Bool) : (bv b).val = 1 ↔ b = true := by cases b <;> decide
theorem serL (x : X φ) (s : Slot φ) :
    (serial φ (.inl (x,s))).val = (flat φ s).val+stride φ*x.val := rfl
theorem serR (j : J φ) : (serial φ (.inr j)).val = border φ+j.val := rfl
theorem below (x : X φ) (s : Slot φ) : (flat φ s).val+stride φ*x.val < border φ :=
  (finProdFinEquiv (x,flat φ s)).isLt
theorem fields (x : X φ) (s : Slot φ) :
    let u := (flat φ s).val+stride φ*x.val
    u%stride φ = (flat φ s).val ∧ u/stride φ = x.val := by
  have ht : (flat φ s).val < stride φ := (flat φ s).isLt
  simp [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (show 0 < stride φ by omega),
    Nat.mod_eq_of_lt ht,Nat.div_eq_of_lt ht]
theorem fields3 (j : J φ) (i : Fin 3) : (flat φ (j,i)).val%3 = i.val ∧
    (flat φ (j,i)).val / 3 = j.val := by
  change (i.val+3*j.val)%3 = i.val ∧ (i.val+3*j.val)/3 = j.val
  omega
theorem rot (n : ℕ) (s : Fin n) : (finRotate n s).val = (s.val+1)%n := by
  cases n with
  | zero => exact s.elim0
  | succ n => rw [coe_finRotate]; split
              · next h => subst s; simp
              · rw [Nat.mod_eq_of_lt]; exact Nat.succ_lt_succ (Fin.val_lt_last (by assumption))

theorem rotate_ok (a : A φ) (b : Bool) :
    rotate φ (serial φ a).val (bv b).val = (serial φ (shift φ (a,b)).1).val := by
  rcases a with ⟨x,s⟩|j
  · simp only [rotate,serL,if_pos (below φ x s),(fields φ x s).1,(fields φ x s).2,sndB]
    cases b
    · rfl
    change _ = (serial φ (.inl (x,turn φ s))).val
    rw [serL]
    simp only [turn,Equiv.trans_apply,Equiv.apply_symm_apply,rot,if_true]
    rfl
  simp [rotate,serR]
  rfl

theorem swap_ok (k : Fin 3) (a : A φ) (b : Bool) :
    portSwap φ k (serial φ a).val (bv b).val = (serial φ (swap φ k (a,b)).1).val := by
  rcases a with ⟨x,j,i⟩|j
  · simp only [portSwap,serL,if_pos (below φ x (j,i)),(fields φ x (j,i)).1,
      (fields φ x (j,i)).2,(fields3 φ j i).1,(fields3 φ j i).2,litX,sndB,
      Fin.val_inj,swap]
    split_ifs <;> first | rfl | tauto
  simp only [portSwap,serR,if_neg (show ¬border φ+j.val < border φ by omega),
    Nat.add_sub_cancel_left,litX,litB,Fin.val_inj,bv.apply_eq_iff_eq,swap]
  split <;> rfl

theorem src_ok (c : Col) (a : A φ) (b : Bool) :
    src φ c (serial φ a).val (bv b).val = (serial φ ((W φ).perm c (a,b)).1).val := by
  fin_cases c
  · rfl
  · exact rotate_ok φ a b
  · exact swap_ok φ 0 a b
  · exact swap_ok φ 1 a b
  · exact swap_ok φ 2 a b
theorem mass_ok (a : A φ) (c : Col) : mass φ (serial φ a).val c.val = wt φ c a := by
  rcases a with ⟨x,j,i⟩|j
  · simp only [mass,serL,if_pos (below φ x (j,i)),(fields φ x (j,i)).1,
      (fields3 φ j i).1,wt]
    fin_cases c <;> fin_cases i <;> decide
  simp [mass,serR,wt]

theorem pv_get (a : A φ) (b : Bool) :
    (pv φ (a,b)).val / 2 = (serial φ a).val ∧ (pv φ (a,b)).val % 2 = (bv b).val := by
  change ((bv b).val + 2*(serial φ a).val)/2 = _ ∧ ((bv b).val + 2*(serial φ a).val)%2 = _
  omega

theorem price_ok (i : Piece (A φ)) : price φ (ip φ i).val = (W φ).cost i := by
  rcases i with ⟨⟨a,b⟩,c⟩
  have hi : (ip φ ((a,b),c)).val = c.val+5*(pv φ (a,b)).val := rfl
  have e : radix φ = Switch.base (A φ) := by unfold radix; rw [rows_eq]; rfl
  have hd : (c.val+5*(pv φ (a,b)).val)/5 = (pv φ (a,b)).val := by omega
  have hm : (c.val+5*(pv φ (a,b)).val)%5 = c.val := by omega
  simp only [price,hi,hd,hm,(pv_get φ a b).1,(pv_get φ a b).2,sndB,Switch.cost,size_eq,e,
    Switch.pay,Switch.digits,Fin.val_inj,mass_ok,tag,rows_eq]
  rfl

theorem bill_ok (v : Port (A φ)) : bill φ (pv φ v).val = (W φ).demand v := by
  rcases v with ⟨a,b⟩
  have e : radix φ = Switch.base (A φ) := by unfold radix; rw [rows_eq]; rfl
  have h : (if (serial φ a).val < border φ then 2 else if b = true then 3 else 2) =
      (W φ).need (a,b) := by
    rcases a with ⟨x,s⟩|j
    · rw [serL,if_pos (below φ x s)]; rfl
    simp [serR,W,quota]
  simp only [bill,(pv_get φ a b).1,(pv_get φ a b).2,sndB,Switch.demand,size_eq,e,h,
    src_ok,tag,rows_eq]
  rfl
theorem vol_ok (v : Port (A φ) ⊕ Fin 12) : vol φ (bp φ v).val = (W φ).ins.P.d v := by
  rcases v with v|i
  · change vol φ (pv φ v).val = (W φ).demand v
    rw [vol,if_pos (pv φ v).isLt,bill_ok]
  change vol φ (ports φ+i.val) = Switch.unit (A φ) * cap i
  have h : ∀ i : Fin 12, spareN i.val = cap i := by decide
  simp [vol,h,size_eq]

theorem raw_correct : gathers (make φ).out ↔ φ ∈ zq4y := by
  let P := (W φ).ins.P
  have hm (i : K φ) : (make φ).qty (keys φ i).val = P.tree.m i := by
    rcases i with i|j
    · change (make φ).qty (ip φ i).val = P.M*P.t i
      simp only [make,if_pos (ip φ i).isLt,M_eq,price_ok]
      rfl
    change (make φ).qty (pieces φ+(bp φ j).val) = P.H-P.M*P.d j
    simp [make,H_eq,M_eq,vol_ok,P]
  have ha (i : K φ) : (make φ).attach (keys φ i).val = (P.tree.a i).val := by
    rcases i with i|j
    · change (make φ).attach (ip φ i).val = P.M*P.t i-2
      simp only [make,if_pos (ip φ i).isLt,M_eq,price_ok]
      rfl
    change (make φ).attach (pieces φ+(bp φ j).val) = 0
    simp [make]
  obtain ⟨e,he⟩ := (make φ).represent P.tree (keys φ) (H_eq φ) hm ha
  rw [he]
  exact ((W φ).ins.iff_pack e).trans (correct φ)
end Frog.SAT
namespace Frog.SAT
open Computability Turing
variable {α Γ : Type} {ea : α → List Γ} [Finite Γ]
  {f : α → zq5} {a b : α → ℕ} (p : zq0 ea zqi f)
include p

theorem pstride : zq0 ea zq2 (fun x => stride (f x)) := pmul (p.comp zq2g) (zq7y 3)
theorem pborder : zq0 ea zq2 (fun x => border (f x)) := pmul (p.comp zq2u) (pstride p)
theorem prows : zq0 ea zq2 (fun x => rows (f x)) := padd (pborder p) (p.comp zq2g)
theorem pports : zq0 ea zq2 (fun x => ports (f x)) := pmul (prows p) (zq7y 2)
theorem ppieces : zq0 ea zq2 (fun x => pieces (f x)) := pmul (pports p) (zq7y 5)
theorem parms : zq0 ea zq2 (fun x => arms (f x)) :=
  padd (ppieces p) (padd (pports p) (zq7y 12))
theorem pradix : zq0 ea zq2 (fun x => radix (f x)) :=
  pmul (zq7y 20) (padd (prows p) (zq7y 1))
theorem psize : zq0 ea zq2 (fun x => size (f x)) := ppow (pradix p) 6
theorem pR : zq0 ea zq2 (fun x => R (f x)) := pmul (psize p) (zq7y 2185)
theorem pM : zq0 ea zq2 (fun x => M (f x)) := ppow (padd (pR p) (parms p)) 77
theorem pH : zq0 ea zq2 (fun x => H (f x)) := padd (pmul (pM p) (pR p)) (zq7y 1)

theorem preadX (ha : zq0 ea zq2 a) (k : Fin 3) :
    zq0 ea zq2 (fun x => readX (f x) (a x) k) := by
  fin_cases k
  · exact (p.prodMk ha).comp zq9s
  · exact (p.prodMk ha).comp zq9v
  · exact (p.prodMk ha).comp zq9q
theorem preadB (ha : zq0 ea zq2 a) (k : Fin 3) :
    zq0 ea zq2 (fun x => readB (f x) (a x) k) := by
  fin_cases k
  · exact ((p.prodMk ha).comp zq9t).ite (zq7y 0) (zq7y 1)
  · exact ((p.prodMk ha).comp zq9p).ite (zq7y 0) (zq7y 1)
  · exact ((p.prodMk ha).comp zq9u).ite (zq7y 0) (zq7y 1)

theorem pswap (k : Fin 3) (ha : zq0 ea zq2 a) (hb : zq0 ea zq2 b) :
    zq0 ea zq2 (fun x => portSwap (f x) k (a x) (b x)) := by
  have u := pmod ha (pstride p)
  have j := pdiv u (zq7y 3)
  have l := psub ha (pborder p)
  exact pLt ha (pborder p)
    (pEq hb (zq7y 1) (pEq (pmod u (zq7y 3)) (zq7y k.val)
      (pEq (pdiv ha (pstride p)) (preadX p j k) (padd (pborder p) j) ha) ha) ha)
    (pEq hb (preadB p l k) (padd (padd (zq7y k.val) (pmul (zq7y 3) l))
      (pmul (pstride p) (preadX p l k))) ha)

theorem psrc (c : Col) (ha : zq0 ea zq2 a) (hb : zq0 ea zq2 b) :
    zq0 ea zq2 (fun x => src (f x) c (a x) (b x)) := by
  have d := pstride p
  have g := pLt ha (pborder p) (pEq hb (zq7y 1)
    (padd (pmod (padd (pmod ha d) (zq7y 1)) d) (pmul d (pdiv ha d))) ha) ha
  fin_cases c
  · exact ha
  · exact g
  · exact pswap p 0 ha hb
  · exact pswap p 1 ha hb
  · exact pswap p 2 ha hb

theorem ptag (ha : zq0 ea zq2 a) : zq0 ea zq2 (fun x => tag (f x) (a x)) :=
  padd (padd (prows p) (zq7y 1)) ha
theorem pmass (ha : zq0 ea zq2 a) (hb : zq0 ea zq2 b) :
    zq0 ea zq2 (fun x => mass (f x) (a x) (b x)) :=
  pLt ha (pborder p) (pEq hb (zq7y 0) (zq7y 2) (pEq hb (zq7y 1) (zq7y 1)
    (pEq hb (padd (pmod (pmod ha (pstride p)) (zq7y 3)) (zq7y 2)) (zq7y 1) (zq7y 0)))) (zq7y 1)
theorem pword {u : α → Col → ℕ} (ha : zq0 ea zq2 a)
    (hu : ∀ c, zq0 ea zq2 (fun x => u x c)) :
    zq0 ea zq2 (fun x => word (radix (f x)) (a x) (u x)) := by
  have d := pradix p
  exact padd ha (pmul d (padd (hu 0) (pmul d (padd (hu 1) (pmul d
    (padd (hu 2) (pmul d (padd (hu 3) (pmul d (hu 4))))))))))

theorem pprice (ha : zq0 ea zq2 a) : zq0 ea zq2 (fun x => price (f x) (a x)) := by
  have v := pdiv ha (zq7y 5)
  have c := pmod ha (zq7y 5)
  have u := pdiv v (zq7y 2)
  exact padd (pmul (zq7y 200) (psize p)) (pword p
    (u := fun x k => if a x%5 = k.val then tag (f x) (a x/5/2) else 0)
    (pEq (pmod v (zq7y 2)) (zq7y 1) (pmass p u c) (zq7y 0))
    (fun k => pEq c (zq7y k.val) (ptag p u) (zq7y 0)))
theorem pbill (ha : zq0 ea zq2 a) : zq0 ea zq2 (fun x => bill (f x) (a x)) := by
  have u := pdiv ha (zq7y 2)
  have b := pmod ha (zq7y 2)
  exact padd (pmul (zq7y 1000) (psize p)) (pword p
    (u := fun x k => tag (f x) (src (f x) k (a x/2) (a x%2)))
    (pLt u (pborder p) (zq7y 2) (pEq b (zq7y 1) (zq7y 3) (zq7y 2)))
    (fun k => ptag p (psrc p k u b)))
omit p in
theorem pspare (ha : zq0 ea zq2 a) : zq0 ea zq2 (fun x => spareN (a x)) := by
  exact (pEq ha (zq7y 0) (zq7y 160)
    (pEq ha (zq7y 1) (zq7y 162)
    (pEq ha (zq7y 2) (zq7y 173)
    (pEq ha (zq7y 3) (zq7y 174)
    (pEq ha (zq7y 4) (zq7y 175)
    (pEq ha (zq7y 5) (zq7y 182)
    (pEq ha (zq7y 6) (zq7y 188)
    (pEq ha (zq7y 7) (zq7y 189)
    (pEq ha (zq7y 8) (zq7y 192)
    (pEq ha (zq7y 9) (zq7y 195)
    (pEq ha (zq7y 10) (zq7y 197)
    (zq7y 198))))))))))))
theorem pvol (ha : zq0 ea zq2 a) : zq0 ea zq2 (fun x => vol (f x) (a x)) :=
  pLt ha (pports p) (pbill p ha) (pmul (psize p) (pspare (psub ha (pports p))))
omit p in
theorem compile : PC make := by
  have x : zq0 (zq6 zqi zq2) zqi Prod.fst := zq3n
  have i : zq0 (zq6 zqi zq2) zq2 Prod.snd := zq3m
  have a := pmul (pM x) (pprice x i)
  exact ⟨parms (zq12 zqi),pH (zq12 zqi),pLt i (ppieces x) a
    (psub (pH x) (pmul (pM x) (pvol x (psub i (ppieces x))))),
    pLt i (ppieces x) (psub a (zq7y 2)) (zq7y 0)⟩
end Frog.SAT

open OMA.S_mo_432689
theorem OMA.solution : type_of% @OMA.S_mo_432689.main := by
  have member : inNP gathers := Frog.membership
  have hard : ∀ L : Bits → Prop, inNP L → reduces L gathers := by
    apply Frog.hard_of_sat
    exact ⟨fun φ => (Frog.SAT.make φ).out, Frog.SAT.compile.output,
      fun φ => (Frog.SAT.raw_correct φ).symm⟩
  exact ⟨member,hard⟩
