import OMAReductions.R_Constant14_c14_upper_bound_R2

-- Credit: @GusEllerm

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14

namespace OMA.P_Constant14_c14_upper_bound_R2_H1

-- ## Layer 1: Syntax helpers and Tarski semantics for `ℒₛₑₜ`

private lemma mem_atom_iff {α : Type*} {x a : α} : x ∈ Multiset.atom a ↔ x = a :=
  Multiset.mem_singleton

private lemma atom_eq_singleton {α : Type*} (a : α) : Multiset.atom a = {a} := rfl

private lemma rew_neg {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    (ω ▹ (∼φ)) = ∼(ω ▹ φ) :=
  (Semiformula.rew ω).map_neg' φ

private def evalTerm {V : Type*} {ξ : Type*} {n : ℕ}
    (b : Fin n → V) (e : ξ → V) : Semiterm ℒₛₑₜ ξ n → V
  | .bvar i => b i
  | .fvar x => e x
  | .func f _ => f.elim

private def evalForm {V : Type*} {ξ : Type*} (eqR memR : V → V → Prop) :
    {n : ℕ} → (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, .verum => True
  | _, _, _, .falsum => False
  | _, b, e, .rel .eq v => eqR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .rel .mem v => memR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .nrel .eq v => ¬ eqR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .nrel .mem v => ¬ memR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .and φ ψ => evalForm eqR memR b e φ ∧ evalForm eqR memR b e ψ
  | _, b, e, .or φ ψ => evalForm eqR memR b e φ ∨ evalForm eqR memR b e ψ
  | _, b, e, .all φ => ∀ x : V, evalForm eqR memR (x :> b) e φ
  | _, b, e, .exs φ => ∃ x : V, evalForm eqR memR (x :> b) e φ

private lemma evalForm_neg {V ξ : Type*} (eqR memR : V → V → Prop) :
    ∀ {n : ℕ} (b : Fin n → V) (e : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      evalForm eqR memR b e (∼φ) ↔ ¬ evalForm eqR memR b e φ
  | _, _, _, .verum => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .falsum => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .rel .eq _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .rel .mem _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .nrel .eq _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .nrel .mem _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, b, e, .and φ ψ => by
    change evalForm eqR memR b e (∼φ) ∨ evalForm eqR memR b e (∼ψ) ↔
      ¬ (evalForm eqR memR b e φ ∧ evalForm eqR memR b e ψ)
    rw [evalForm_neg eqR memR b e φ, evalForm_neg eqR memR b e ψ]
    tauto
  | _, b, e, .or φ ψ => by
    change evalForm eqR memR b e (∼φ) ∧ evalForm eqR memR b e (∼ψ) ↔
      ¬ (evalForm eqR memR b e φ ∨ evalForm eqR memR b e ψ)
    rw [evalForm_neg eqR memR b e φ, evalForm_neg eqR memR b e ψ]
    tauto
  | _, b, e, .all φ => by
    change (∃ x, evalForm eqR memR (x :> b) e (∼φ)) ↔ ¬ (∀ x, evalForm eqR memR (x :> b) e φ)
    simp only [evalForm_neg eqR memR _ e φ, not_forall]
  | _, b, e, .exs φ => by
    change (∀ x, evalForm eqR memR (x :> b) e (∼φ)) ↔ ¬ (∃ x, evalForm eqR memR (x :> b) e φ)
    simp only [evalForm_neg eqR memR _ e φ, not_exists]

private lemma evalForm_imply {V ξ : Type*} (eqR memR : V → V → Prop) {n : ℕ}
    (b : Fin n → V) (e : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalForm eqR memR b e (φ 🡒 ψ) ↔ (evalForm eqR memR b e φ → evalForm eqR memR b e ψ) := by
  change evalForm eqR memR b e (∼φ) ∨ evalForm eqR memR b e ψ ↔ _
  rw [evalForm_neg]
  tauto

private lemma evalForm_iff {V ξ : Type*} (eqR memR : V → V → Prop) {n : ℕ}
    (b : Fin n → V) (e : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalForm eqR memR b e (φ 🡘 ψ) ↔ (evalForm eqR memR b e φ ↔ evalForm eqR memR b e ψ) := by
  change evalForm eqR memR b e (φ 🡒 ψ) ∧ evalForm eqR memR b e (ψ 🡒 φ) ↔ _
  rw [evalForm_imply, evalForm_imply]
  tauto

private lemma evalTerm_bShift {V ξ : Type*} {n : ℕ} (x : V) (b : Fin n → V) (e : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    evalTerm (x :> b) e (Rew.bShift t) = evalTerm b e t := by
  cases t with
  | bvar i => rfl
  | fvar y => rfl
  | func f _ => exact f.elim

private lemma evalTerm_rew {V ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (b : Fin n₂ → V) (e : ξ₂ → V) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    evalTerm b e (ω t) =
      evalTerm (fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) t := by
  cases t with
  | bvar i => rfl
  | fvar y => rfl
  | func f _ => exact f.elim

private lemma evalForm_rewAux {V ξ₁ ξ₂ : Type*} (eqR memR : V → V → Prop) :
    ∀ {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (b : Fin n₂ → V) (e : ξ₂ → V)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      evalForm eqR memR b e (Semiformula.rewAux ω φ) ↔
        evalForm eqR memR (fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ
  | _, _, _, _, _, .verum => Iff.rfl
  | _, _, _, _, _, .falsum => Iff.rfl
  | _, _, ω, b, e, .rel .eq v => by
    change eqR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .rel .mem v => by
    change memR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .nrel .eq v => by
    change ¬ eqR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .nrel .mem v => by
    change ¬ memR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .and φ ψ => by
    change evalForm eqR memR b e (Semiformula.rewAux ω φ) ∧
      evalForm eqR memR b e (Semiformula.rewAux ω ψ) ↔ _
    rw [evalForm_rewAux eqR memR ω b e φ, evalForm_rewAux eqR memR ω b e ψ]
    rfl
  | _, _, ω, b, e, .or φ ψ => by
    change evalForm eqR memR b e (Semiformula.rewAux ω φ) ∨
      evalForm eqR memR b e (Semiformula.rewAux ω ψ) ↔ _
    rw [evalForm_rewAux eqR memR ω b e φ, evalForm_rewAux eqR memR ω b e ψ]
    rfl
  | _, _, ω, b, e, .all φ => by
    change (∀ x : V, evalForm eqR memR (x :> b) e (Semiformula.rewAux ω.q φ)) ↔
      (∀ x : V, evalForm eqR memR (x :> fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ)
    apply forall_congr'
    intro x
    rw [evalForm_rewAux eqR memR ω.q (x :> b) e φ]
    have hb : (fun i => evalTerm (x :> b) e (ω.q #i)) = (x :> fun i => evalTerm b e (ω #i)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact evalTerm_bShift x b e (ω #i)
    have he : (fun y => evalTerm (x :> b) e (ω.q &y)) = (fun y => evalTerm b e (ω &y)) := by
      funext y
      exact evalTerm_bShift x b e (ω &y)
    rw [hb, he]
  | _, _, ω, b, e, .exs φ => by
    change (∃ x : V, evalForm eqR memR (x :> b) e (Semiformula.rewAux ω.q φ)) ↔
      (∃ x : V, evalForm eqR memR (x :> fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ)
    apply exists_congr
    intro x
    rw [evalForm_rewAux eqR memR ω.q (x :> b) e φ]
    have hb : (fun i => evalTerm (x :> b) e (ω.q #i)) = (x :> fun i => evalTerm b e (ω #i)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact evalTerm_bShift x b e (ω #i)
    have he : (fun y => evalTerm (x :> b) e (ω.q &y)) = (fun y => evalTerm b e (ω &y)) := by
      funext y
      exact evalTerm_bShift x b e (ω &y)
    rw [hb, he]

private lemma evalForm_rew {V ξ₁ ξ₂ : Type*} (eqR memR : V → V → Prop) {n₁ n₂ : ℕ}
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (b : Fin n₂ → V) (e : ξ₂ → V) (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    evalForm eqR memR b e (ω ▹ φ) ↔
      evalForm eqR memR (fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ :=
  evalForm_rewAux eqR memR ω b e φ

private lemma evalForm_subst {V ξ : Type*} (eqR memR : V → V → Prop) {n₁ n₂ : ℕ}
    (b : Fin n₂ → V) (e : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n₁)
    (w : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂) :
    evalForm eqR memR b e (φ ⇜ w) ↔
      evalForm eqR memR (fun i => evalTerm b e (w i)) e φ :=
  evalForm_rew eqR memR (Rew.subst w) b e φ

private lemma evalForm_emb {V ξ : Type*} (eqR memR : V → V → Prop) {n : ℕ}
    (b : Fin n → V) (e : ξ → V) (φ : Semisentence ℒₛₑₜ n) :
    evalForm eqR memR b e (Rewriting.emb φ) ↔
      evalForm eqR memR b Empty.elim φ := by
  rw [evalForm_rew]
  have he : (fun y : Empty => evalTerm b e ((Rew.emb : Rew ℒₛₑₜ Empty n ξ n) &y)) = Empty.elim := by
    funext y; exact y.elim
  rw [he]
  rfl

-- ## Layer 2: Syntax manipulations and Henkin Completeness for `Derivation` on `ℒₛₑₜ`

private lemma double_neg {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), ∼(∼φ) = φ
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .nrel _ _ => rfl
  | _, .and φ ψ => congrArg₂ Semiformula.and (double_neg φ) (double_neg ψ)
  | _, .or φ ψ => congrArg₂ Semiformula.or (double_neg φ) (double_neg ψ)
  | _, .all φ => congrArg Semiformula.all (double_neg φ)
  | _, .exs φ => congrArg Semiformula.exs (double_neg φ)

private lemma rew_ext {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂}
    (hb : ∀ i, ω₁ #i = ω₂ #i) (hf : ∀ x, ω₁ &x = ω₂ &x) : ω₁ = ω₂ := by
  cases ω₁ with
  | mk f₁ hf₁ =>
    cases ω₂ with
    | mk f₂ hf₂ =>
      congr 1
      funext t
      cases t with
      | bvar i => exact hb i
      | fvar x => exact hf x
      | func f _ => exact f.elim

private lemma rew_q_comp {ξ₁ ξ₂ ξ₃ : Type*} {n₁ n₂ n₃ : ℕ}
    (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) :
    (ω₂.comp ω₁).q = ω₂.q.comp ω₁.q := by
  have hbShift : ∀ (t : Semiterm ℒₛₑₜ ξ₂ n₂), ω₂.q (Rew.bShift t) = Rew.bShift (ω₂ t) := by
    intro t
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact f.elim
  apply rew_ext
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Rew.bShift (ω₂ (ω₁ #i)) = ω₂.q (Rew.bShift (ω₁ #i))
      exact (hbShift (ω₁ #i)).symm
  · intro x
    change Rew.bShift (ω₂ (ω₁ &x)) = ω₂.q (Rew.bShift (ω₁ &x))
    exact (hbShift (ω₁ &x)).symm

private lemma rewAux_comp {ξ₁ ξ₂ ξ₃ : Type*} :
    ∀ {n₁ n₂ n₃ : ℕ} (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      Semiformula.rewAux (ω₂.comp ω₁) φ = Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ)
  | _, _, _, _, _, .verum => rfl
  | _, _, _, _, _, .falsum => rfl
  | _, _, _, _, _, .rel _ _ => rfl
  | _, _, _, _, _, .nrel _ _ => rfl
  | _, _, _, ω₂, ω₁, .and φ ψ => congrArg₂ Semiformula.and (rewAux_comp ω₂ ω₁ φ) (rewAux_comp ω₂ ω₁ ψ)
  | _, _, _, ω₂, ω₁, .or φ ψ => congrArg₂ Semiformula.or (rewAux_comp ω₂ ω₁ φ) (rewAux_comp ω₂ ω₁ ψ)
  | _, _, _, ω₂, ω₁, .all φ => by
    change Semiformula.all (Semiformula.rewAux (ω₂.comp ω₁).q φ) =
      Semiformula.all (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ))
    rw [rew_q_comp, rewAux_comp]
  | _, _, _, ω₂, ω₁, .exs φ => by
    change Semiformula.exs (Semiformula.rewAux (ω₂.comp ω₁).q φ) =
      Semiformula.exs (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ))
    rw [rew_q_comp, rewAux_comp]

private lemma rewAux_congr {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] :
    ∀ {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂} (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      (∀ i, ω₁ #i = ω₂ #i) → (∀ x ∈ φ.freeVariables, ω₁ &x = ω₂ &x) →
      Semiformula.rewAux ω₁ φ = Semiformula.rewAux ω₂ φ
  | _, _, _, _, .verum, _, _ => rfl
  | _, _, _, _, .falsum, _, _ => rfl
  | _, _, ω₁, ω₂, .rel r v, hb, hf => by
    change Semiformula.rel r (ω₁ ∘ v) = Semiformula.rel r (ω₂ ∘ v)
    congr 1
    funext i
    change ω₁ (v i) = ω₂ (v i)
    cases hvi : v i with
    | bvar j => exact hb j
    | fvar x =>
      apply hf x
      simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, by simp [hvi, Semiterm.freeVariables]⟩
    | func f _ => exact f.elim
  | _, _, ω₁, ω₂, .nrel r v, hb, hf => by
    change Semiformula.nrel r (ω₁ ∘ v) = Semiformula.nrel r (ω₂ ∘ v)
    congr 1
    funext i
    change ω₁ (v i) = ω₂ (v i)
    cases hvi : v i with
    | bvar j => exact hb j
    | fvar x =>
      apply hf x
      simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, by simp [hvi, Semiterm.freeVariables]⟩
    | func f _ => exact f.elim
  | _, _, _, _, .and φ ψ, hb, hf =>
    congrArg₂ Semiformula.and
      (rewAux_congr φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)))
      (rewAux_congr ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx)))
  | _, _, _, _, .or φ ψ, hb, hf =>
    congrArg₂ Semiformula.or
      (rewAux_congr φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)))
      (rewAux_congr ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx)))
  | _, _, ω₁, ω₂, .all φ, hb, hf => by
    change Semiformula.all (Semiformula.rewAux ω₁.q φ) = Semiformula.all (Semiformula.rewAux ω₂.q φ)
    congr 1
    apply rewAux_congr φ
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact congrArg Rew.bShift (hb i)
    · intro x hx
      exact congrArg Rew.bShift (hf x hx)
  | _, _, ω₁, ω₂, .exs φ, hb, hf => by
    change Semiformula.exs (Semiformula.rewAux ω₁.q φ) = Semiformula.exs (Semiformula.rewAux ω₂.q φ)
    congr 1
    apply rewAux_congr φ
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact congrArg Rew.bShift (hb i)
    · intro x hx
      exact congrArg Rew.bShift (hf x hx)

private lemma map_id_q (f : ℕ → ℕ) {n : ℕ} :
    (Rew.map (L := ℒₛₑₜ) (n₁ := n) id f).q = Rew.map id f := by
  apply rew_ext
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · intro x; rfl

private lemma rew_map_subst (f : ℕ → ℕ) (t : Semiterm ℒₛₑₜ ℕ 0) (φ : Semiproposition ℒₛₑₜ 1) :
    (Rew.map id f ▹ (φ/[t])) = ((Rew.map id f ▹ φ)/[Rew.map id f t]) := by
  change Semiformula.rewAux (Rew.map id f) (Semiformula.rewAux (Rew.subst ![t]) φ) =
    Semiformula.rewAux (Rew.subst ![Rew.map id f t]) (Semiformula.rewAux (Rew.map id f) φ)
  rw [← rewAux_comp, ← rewAux_comp]
  congr 1
  apply rew_ext
  · intro i
    fin_cases i
    rfl
  · intro x; rfl

private def fvarLift (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f k + 1

private lemma rew_map_shift (f : ℕ → ℕ) (φ : Proposition ℒₛₑₜ) :
    (Rew.map id (fvarLift f) ▹ (Rew.shift ▹ φ)) = (Rew.shift ▹ (Rew.map id f ▹ φ)) := by
  change Semiformula.rewAux (Rew.map id (fvarLift f)) (Semiformula.rewAux Rew.shift φ) =
    Semiformula.rewAux Rew.shift (Semiformula.rewAux (Rew.map id f) φ)
  rw [← rewAux_comp, ← rewAux_comp]
  congr 1
  apply rew_ext
  · intro i; exact i.elim0
  · intro x; rfl

private lemma rew_map_free (f : ℕ → ℕ) (φ : Semiproposition ℒₛₑₜ 1) :
    (Rew.map id (fvarLift f) ▹ φ.free) = (Rew.map id f ▹ φ).free := by
  change Semiformula.rewAux (Rew.map id (fvarLift f)) (Semiformula.rewAux Rew.free φ) =
    Semiformula.rewAux Rew.free (Semiformula.rewAux (Rew.map id f) φ)
  rw [← rewAux_comp, ← rewAux_comp]
  congr 1
  apply rew_ext
  · intro i
    fin_cases i
    rfl
  · intro x; rfl

private def derivationMapFvar (f : ℕ → ℕ) :
    {Γ : Sequent ℒₛₑₜ} → Derivation Γ → Derivation (Γ.map (Rew.map id f ▹ ·))
  | _, .identity r v => by
    refine Derivation.contraction (Derivation.identity r (Rew.map id f ∘ v)) ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
      Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    exact hx
  | _, .cut (φ := φ) d₁ d₂ => by
    have h₁ := derivationMapFvar f d₁
    have h₂ := derivationMapFvar f d₂
    rw [Multiset.map_add]
    refine Derivation.cut (φ := Rew.map id f ▹ φ) ?_ ?_
    · refine Derivation.contraction h₁ ?_
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
        Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx
    · refine Derivation.contraction h₂ ?_
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
        Multiset.mem_add, Multiset.mem_singleton, rew_neg] at hx ⊢
      exact hx
  | _, .contraction d hsub =>
    Derivation.contraction (derivationMapFvar f d) (Multiset.map_subset_map hsub)
  | _, .verum => by
    refine Derivation.contraction Derivation.verum ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
    exact hx
  | _, .or (Γ := Γ) (φ := φ) (ψ := ψ) d => by
    have h := derivationMapFvar f d
    have h' : Derivation (Γ.map (Rew.map id f ▹ ·) + ⦃Rew.map id f ▹ φ, Rew.map id f ▹ ψ⦄) := by
      refine Derivation.contraction h ?_
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
        Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      tauto
    refine Derivation.contraction (Derivation.or h') ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
      Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    exact hx
  | _, .and (Γ := Γ) (φ := φ) (ψ := ψ) d₁ d₂ => by
    have h₁ : Derivation (Γ.map (Rew.map id f ▹ ·) + ⦃Rew.map id f ▹ φ⦄) := by
      refine Derivation.contraction (derivationMapFvar f d₁) ?_
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
        Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx
    have h₂ : Derivation (Γ.map (Rew.map id f ▹ ·) + ⦃Rew.map id f ▹ ψ⦄) := by
      refine Derivation.contraction (derivationMapFvar f d₂) ?_
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
        Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx
    refine Derivation.contraction (Derivation.and h₁ h₂) ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
      Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    exact hx
  | _, .all (Γ := Γ) (φ := φ) d => by
    have h := derivationMapFvar (fvarLift f) d
    have hmap : (Rewriting.shifts Γ).map (Rew.map id (fvarLift f) ▹ ·) =
        Rewriting.shifts (Γ.map (Rew.map id f ▹ ·)) := by
      simp only [Rewriting.shifts, Multiset.map_map, Function.comp_def]
      exact Multiset.map_congr rfl fun γ _ => rew_map_shift f γ
    have h' : Derivation (Rewriting.shifts (Γ.map (Rew.map id f ▹ ·)) + ⦃(Rew.map id f ▹ φ).free⦄) := by
      refine Derivation.contraction h ?_
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton, hmap,
        rew_map_free, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx
    have hall := Derivation.all h'
    have hq : (Rew.map id f ▹ (∀¹ φ)) = ∀¹ (Rew.map id f ▹ φ) := by
      change ∀¹ (Semiformula.rewAux (Rew.map id f).q φ) = ∀¹ (Semiformula.rewAux (Rew.map id f) φ)
      rw [map_id_q]
    refine Derivation.contraction hall ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
      Multiset.mem_add, Multiset.mem_singleton, hq] at hx ⊢
    exact hx
  | _, .exs (Γ := Γ) (φ := φ) (t := t) d => by
    have h : Derivation (Γ.map (Rew.map id f ▹ ·) + ⦃(Rew.map id f ▹ φ)/[Rew.map id f t]⦄) := by
      refine Derivation.contraction (derivationMapFvar f d) ?_
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
        rew_map_subst, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx
    have hexs := Derivation.exs h
    have hq : (Rew.map id f ▹ (∃¹ φ)) = ∃¹ (Rew.map id f ▹ φ) := by
      change ∃¹ (Semiformula.rewAux (Rew.map id f).q φ) = ∃¹ (Semiformula.rewAux (Rew.map id f) φ)
      rw [map_id_q]
    refine Derivation.contraction hexs ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
      Multiset.mem_add, Multiset.mem_singleton, hq] at hx ⊢
    exact hx

/-- Eigenvariable generalization rule for `Derivation`. -/
private def derivationAllOfFresh {Γ : Sequent ℒₛₑₜ} {φ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hcΓ : ∀ γ ∈ Γ, c ∉ γ.freeVariables) (hcφ : c ∉ φ.freeVariables)
    (d : Derivation (Γ + ⦃φ/[&c]⦄)) :
    Derivation (Γ + ⦃∀¹ φ⦄) := by
  let f : ℕ → ℕ := fun k => if k = c then 0 else k + 1
  have h := derivationMapFvar f d
  have hΓ : Γ.map (Rew.map id f ▹ ·) = Γ⁺ := by
    simp only [Rewriting.shifts]
    apply Multiset.map_congr rfl
    intro γ hγ
    apply rewAux_congr γ (fun i => i.elim0)
    intro x hx
    have hxc : x ≠ c := fun h => hcΓ γ hγ (h ▸ hx)
    change &(if x = c then 0 else x + 1) = &(x + 1)
    simp [hxc]
  have hφ : (Rew.map id f ▹ (φ/[&c])) = φ.free := by
    change Semiformula.rewAux (Rew.map id f) (Semiformula.rewAux (Rew.subst ![&c]) φ) =
      Semiformula.rewAux Rew.free φ
    rw [← rewAux_comp]
    apply rewAux_congr φ
    · intro i
      fin_cases i
      change &(if c = c then 0 else c + 1) = &0
      simp
    · intro x hx
      have hxc : x ≠ c := fun h => hcφ (h ▸ hx)
      change &(if x = c then 0 else x + 1) = &(x + 1)
      simp [hxc]
  have h' : Derivation (Γ⁺ + ⦃φ.free⦄) := by
    refine Derivation.contraction h ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton, hΓ, hφ,
      Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    exact hx
  exact Derivation.all h'

private def complexity {ξ : Type*} : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → ℕ
  | _, .verum => 0
  | _, .falsum => 0
  | _, .rel _ _ => 0
  | _, .nrel _ _ => 0
  | _, .and φ ψ => complexity φ + complexity ψ + 1
  | _, .or φ ψ => complexity φ + complexity ψ + 1
  | _, .all φ => complexity φ + 1
  | _, .exs φ => complexity φ + 1

private lemma complexity_rewAux {ξ₁ ξ₂ : Type*} :
    ∀ {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      complexity (Semiformula.rewAux ω φ) = complexity φ
  | _, _, _, .verum => rfl
  | _, _, _, .falsum => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, _, .nrel _ _ => rfl
  | _, _, ω, .and φ ψ => by
    change complexity (Semiformula.rewAux ω φ) + complexity (Semiformula.rewAux ω ψ) + 1 = _
    rw [complexity_rewAux ω φ, complexity_rewAux ω ψ]
    rfl
  | _, _, ω, .or φ ψ => by
    change complexity (Semiformula.rewAux ω φ) + complexity (Semiformula.rewAux ω ψ) + 1 = _
    rw [complexity_rewAux ω φ, complexity_rewAux ω ψ]
    rfl
  | _, _, ω, .all φ => by
    change complexity (Semiformula.rewAux ω.q φ) + 1 = _
    rw [complexity_rewAux ω.q φ]
    rfl
  | _, _, ω, .exs φ => by
    change complexity (Semiformula.rewAux ω.q φ) + 1 = _
    rw [complexity_rewAux ω.q φ]
    rfl

private lemma complexity_neg {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), complexity (∼φ) = complexity φ
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .nrel _ _ => rfl
  | _, .and φ ψ => by
    change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
    rw [complexity_neg φ, complexity_neg ψ]
  | _, .or φ ψ => by
    change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
    rw [complexity_neg φ, complexity_neg ψ]
  | _, .all φ => by
    change complexity (∼φ) + 1 = complexity φ + 1
    rw [complexity_neg φ]
  | _, .exs φ => by
    change complexity (∼φ) + 1 = complexity φ + 1
    rw [complexity_neg φ]

private lemma derivation_em_aux :
    ∀ (k : ℕ) (φ : Proposition ℒₛₑₜ), complexity φ ≤ k → Nonempty (Derivation ⦃φ, ∼φ⦄)
  | _, .verum, _ => ⟨Derivation.contraction Derivation.verum (by
      intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)⟩
  | _, .falsum, _ => ⟨Derivation.contraction Derivation.verum (by
      intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      right; exact hx)⟩
  | _, .rel r v, _ => ⟨Derivation.identity r v⟩
  | _, .nrel r v, _ => ⟨Derivation.contraction (Derivation.identity r v) (by
      intro x hx
      simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      tauto)⟩
  | 0, .and φ ψ, h => by simp [complexity] at h
  | 0, .or φ ψ, h => by simp [complexity] at h
  | 0, .all φ, h => by simp [complexity] at h
  | 0, .exs φ, h => by simp [complexity] at h
  | k + 1, .and φ ψ, h => by
    simp only [complexity] at h
    obtain ⟨dφ⟩ := derivation_em_aux k φ (by omega)
    obtain ⟨dψ⟩ := derivation_em_aux k ψ (by omega)
    have d₁ : Derivation (⦃∼φ, ∼ψ⦄ + ⦃φ⦄) :=
      Derivation.contraction dφ (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    have d₂ : Derivation (⦃∼φ, ∼ψ⦄ + ⦃ψ⦄) :=
      Derivation.contraction dψ (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    have dand : Derivation (⦃∼φ, ∼ψ⦄ + ⦃φ ⋏ ψ⦄) := Derivation.and d₁ d₂
    have dor : Derivation (⦃φ ⋏ ψ⦄ + ⦃∼φ ⋎ ∼ψ⦄) :=
      Derivation.or (Derivation.contraction dand (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto))
    exact ⟨dor⟩
  | k + 1, .or φ ψ, h => by
    simp only [complexity] at h
    obtain ⟨dφ⟩ := derivation_em_aux k φ (by omega)
    obtain ⟨dψ⟩ := derivation_em_aux k ψ (by omega)
    have d₁ : Derivation (⦃φ, ψ⦄ + ⦃∼φ⦄) :=
      Derivation.contraction dφ (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    have d₂ : Derivation (⦃φ, ψ⦄ + ⦃∼ψ⦄) :=
      Derivation.contraction dψ (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    have d₁' : Derivation (⦃φ ⋎ ψ⦄ + ⦃∼φ⦄) :=
      Derivation.contraction (Derivation.or (Γ := ⦃∼φ⦄) (φ := φ) (ψ := ψ) (Derivation.contraction d₁ (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)))
        (by intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    have d₂' : Derivation (⦃φ ⋎ ψ⦄ + ⦃∼ψ⦄) :=
      Derivation.contraction (Derivation.or (Γ := ⦃∼ψ⦄) (φ := φ) (ψ := ψ) (Derivation.contraction d₂ (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)))
        (by intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    exact ⟨Derivation.and d₁' d₂'⟩
  | k + 1, .all φ, h => by
    simp only [complexity] at h
    obtain ⟨d⟩ := derivation_em_aux k φ.free (by
      change complexity (Semiformula.rewAux Rew.free φ) ≤ k
      rw [complexity_rewAux]; omega)
    have hsub : ((Rew.shift.q) ▹ (∼φ))/[&0] = ∼(φ.free) := by
      change (Rew.subst ![&0] ▹ (Rew.shift.q ▹ (∼φ))) = ∼(Rew.free ▹ φ)
      rw [rew_neg, rew_neg]
      congr 1
      change Semiformula.rewAux (Rew.subst ![&0]) (Semiformula.rewAux Rew.shift.q φ) =
        Semiformula.rewAux Rew.free φ
      rw [← rewAux_comp]
      congr 1
      apply rew_ext
      · intro i; fin_cases i; rfl
      · intro x; rfl
    have d1 : Derivation (⦃φ.free⦄ + ⦃((Rew.shift.q) ▹ (∼φ))/[&0]⦄) := by
      rw [hsub]
      exact Derivation.contraction d (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    have d2 : Derivation (⦃φ.free⦄ + ⦃∃¹ (Rew.shift.q ▹ (∼φ))⦄) := Derivation.exs d1
    have hsh : ⦃∃¹ (∼φ)⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ (∼φ))⦄ := by
      simp only [Rewriting.shifts, atom_eq_singleton, Multiset.map_singleton]
      exact congrArg (fun x => ({x} : Multiset _)) (Rewriting.app_exs Rew.shift (∼φ))
    have d3 : Derivation (⦃∃¹ (∼φ)⦄⁺ + ⦃φ.free⦄) := by
      rw [hsh]
      exact Derivation.contraction d2 (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    exact ⟨Derivation.contraction (Derivation.all d3) (by
      intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)⟩
  | k + 1, .exs φ, h => by
    simp only [complexity] at h
    obtain ⟨d⟩ := derivation_em_aux k (∼φ).free (by
      change complexity (Semiformula.rewAux Rew.free (∼φ)) ≤ k
      rw [complexity_rewAux, complexity_neg]; omega)
    have hsub : ((Rew.shift.q) ▹ φ)/[&0] = φ.free := by
      change Semiformula.rewAux (Rew.subst ![&0]) (Semiformula.rewAux Rew.shift.q φ) =
        Semiformula.rewAux Rew.free φ
      rw [← rewAux_comp]
      congr 1
      apply rew_ext
      · intro i; fin_cases i; rfl
      · intro x; rfl
    have hnegfree : ∼((∼φ).free) = φ.free := by
      change ∼(Rew.free ▹ (∼φ)) = Rew.free ▹ φ
      rw [rew_neg, double_neg]
    have d1 : Derivation (⦃(∼φ).free⦄ + ⦃((Rew.shift.q) ▹ φ)/[&0]⦄) := by
      rw [hsub, ← hnegfree]
      exact Derivation.contraction d (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    have d2 : Derivation (⦃(∼φ).free⦄ + ⦃∃¹ (Rew.shift.q ▹ φ)⦄) := Derivation.exs d1
    have hsh : ⦃∃¹ φ⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ φ)⦄ := by
      simp only [Rewriting.shifts, atom_eq_singleton, Multiset.map_singleton]
      exact congrArg (fun x => ({x} : Multiset _)) (Rewriting.app_exs Rew.shift φ)
    have d3 : Derivation (⦃∃¹ φ⦄⁺ + ⦃(∼φ).free⦄) := by
      rw [hsh]
      exact Derivation.contraction d2 (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    exact ⟨Derivation.contraction (Derivation.all d3) (by
      intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)⟩

private lemma derivation_em (φ : Proposition ℒₛₑₜ) : Nonempty (Derivation ⦃φ, ∼φ⦄) :=
  derivation_em_aux (complexity φ) φ le_rfl

-- Countability of `Proposition ℒₛₑₜ` via explicit injection into `ℕ`.
private def encTerm {n : ℕ} : Semiterm ℒₛₑₜ ℕ n → ℕ
  | .bvar i => Nat.pair 0 i.val
  | .fvar x => Nat.pair 1 x
  | .func f _ => f.elim

private lemma encTerm_injective {n : ℕ} : Function.Injective (encTerm (n := n)) := by
  intro t₁ t₂ h
  cases t₁ with
  | bvar i₁ =>
    cases t₂ with
    | bvar i₂ =>
      have := Nat.pair_eq_pair.mp h
      exact congrArg Semiterm.bvar (Fin.ext this.2)
    | fvar x₂ => simp [encTerm, Nat.pair_eq_pair] at h
    | func f _ => exact f.elim
  | fvar x₁ =>
    cases t₂ with
    | bvar i₂ => simp [encTerm, Nat.pair_eq_pair] at h
    | fvar x₂ =>
      have := Nat.pair_eq_pair.mp h
      exact congrArg Semiterm.fvar this.2
    | func f _ => exact f.elim
  | func f _ => exact f.elim

private def encForm : {n : ℕ} → Semiformula ℒₛₑₜ ℕ n → ℕ
  | _, .verum => Nat.pair 0 0
  | _, .falsum => Nat.pair 1 0
  | _, .rel .eq v => Nat.pair 2 (Nat.pair (encTerm (v 0)) (encTerm (v 1)))
  | _, .rel .mem v => Nat.pair 3 (Nat.pair (encTerm (v 0)) (encTerm (v 1)))
  | _, .nrel .eq v => Nat.pair 4 (Nat.pair (encTerm (v 0)) (encTerm (v 1)))
  | _, .nrel .mem v => Nat.pair 5 (Nat.pair (encTerm (v 0)) (encTerm (v 1)))
  | _, .and φ ψ => Nat.pair 6 (Nat.pair (encForm φ) (encForm ψ))
  | _, .or φ ψ => Nat.pair 7 (Nat.pair (encForm φ) (encForm ψ))
  | _, .all φ => Nat.pair 8 (encForm φ)
  | _, .exs φ => Nat.pair 9 (encForm φ)

private lemma encForm_injective : ∀ {n : ℕ}, Function.Injective (encForm (n := n)) := by
  intro n φ₁ φ₂ h
  induction φ₁ with
  | verum =>
    cases φ₂ with
    | verum => rfl
    | rel r _ | nrel r _ => cases r <;> simp [encForm, Nat.pair_eq_pair] at h
    | _ => simp [encForm, Nat.pair_eq_pair] at h
  | falsum =>
    cases φ₂ with
    | falsum => rfl
    | rel r _ | nrel r _ => cases r <;> simp [encForm, Nat.pair_eq_pair] at h
    | _ => simp [encForm, Nat.pair_eq_pair] at h
  | rel r₁ v₁ =>
    cases r₁ with
    | eq =>
      cases φ₂ with
      | rel r₂ v₂ =>
        cases r₂ with
        | eq =>
          simp only [encForm, Nat.pair_eq_pair, true_and] at h
          congr 1; funext i; fin_cases i
          · exact encTerm_injective h.1
          · exact encTerm_injective h.2
        | mem => simp [encForm, Nat.pair_eq_pair] at h
      | nrel r₂ _ => cases r₂ <;> simp [encForm, Nat.pair_eq_pair] at h
      | _ => simp [encForm, Nat.pair_eq_pair] at h
    | mem =>
      cases φ₂ with
      | rel r₂ v₂ =>
        cases r₂ with
        | eq => simp [encForm, Nat.pair_eq_pair] at h
        | mem =>
          simp only [encForm, Nat.pair_eq_pair, true_and] at h
          congr 1; funext i; fin_cases i
          · exact encTerm_injective h.1
          · exact encTerm_injective h.2
      | nrel r₂ _ => cases r₂ <;> simp [encForm, Nat.pair_eq_pair] at h
      | _ => simp [encForm, Nat.pair_eq_pair] at h
  | nrel r₁ v₁ =>
    cases r₁ with
    | eq =>
      cases φ₂ with
      | nrel r₂ v₂ =>
        cases r₂ with
        | eq =>
          simp only [encForm, Nat.pair_eq_pair, true_and] at h
          congr 1; funext i; fin_cases i
          · exact encTerm_injective h.1
          · exact encTerm_injective h.2
        | mem => simp [encForm, Nat.pair_eq_pair] at h
      | rel r₂ _ => cases r₂ <;> simp [encForm, Nat.pair_eq_pair] at h
      | _ => simp [encForm, Nat.pair_eq_pair] at h
    | mem =>
      cases φ₂ with
      | nrel r₂ v₂ =>
        cases r₂ with
        | eq => simp [encForm, Nat.pair_eq_pair] at h
        | mem =>
          simp only [encForm, Nat.pair_eq_pair, true_and] at h
          congr 1; funext i; fin_cases i
          · exact encTerm_injective h.1
          · exact encTerm_injective h.2
      | rel r₂ _ => cases r₂ <;> simp [encForm, Nat.pair_eq_pair] at h
      | _ => simp [encForm, Nat.pair_eq_pair] at h
  | and φ₁ ψ₁ ih₁ ih₂ =>
    cases φ₂ with
    | and φ₂ ψ₂ =>
      simp only [encForm, Nat.pair_eq_pair, true_and] at h
      exact congrArg₂ Semiformula.and (ih₁ h.1) (ih₂ h.2)
    | rel r _ | nrel r _ => cases r <;> simp [encForm, Nat.pair_eq_pair] at h
    | _ => simp [encForm, Nat.pair_eq_pair] at h
  | or φ₁ ψ₁ ih₁ ih₂ =>
    cases φ₂ with
    | or φ₂ ψ₂ =>
      simp only [encForm, Nat.pair_eq_pair, true_and] at h
      exact congrArg₂ Semiformula.or (ih₁ h.1) (ih₂ h.2)
    | rel r _ | nrel r _ => cases r <;> simp [encForm, Nat.pair_eq_pair] at h
    | _ => simp [encForm, Nat.pair_eq_pair] at h
  | all φ₁ ih =>
    cases φ₂ with
    | all φ₂ =>
      simp only [encForm, Nat.pair_eq_pair, true_and] at h
      exact congrArg Semiformula.all (ih h)
    | rel r _ | nrel r _ => cases r <;> simp [encForm, Nat.pair_eq_pair] at h
    | _ => simp [encForm, Nat.pair_eq_pair] at h
  | exs φ₁ ih =>
    cases φ₂ with
    | exs φ₂ =>
      simp only [encForm, Nat.pair_eq_pair, true_and] at h
      exact congrArg Semiformula.exs (ih h)
    | rel r _ | nrel r _ => cases r <;> simp [encForm, Nat.pair_eq_pair] at h
    | _ => simp [encForm, Nat.pair_eq_pair] at h

private instance : Countable (Proposition ℒₛₑₜ) :=
  Function.Injective.countable (encForm_injective (n := 0))

-- Consistency and Henkin completion.
private def Consistent (S : Set (Proposition ℒₛₑₜ)) : Prop :=
  ¬ ∃ (Γ : List (Proposition ℒₛₑₜ)),
      (∀ φ ∈ Γ, φ ∈ S) ∧ Nonempty (Derivation ((Γ : Multiset (Proposition ℒₛₑₜ)).map (∼·)))

private lemma consistent_mono {S₁ S₂ : Set (Proposition ℒₛₑₜ)} (h : S₁ ⊆ S₂)
    (hc : Consistent S₂) : Consistent S₁ := by
  unfold Consistent
  rintro ⟨Γ, hΓ, d⟩
  exact hc ⟨Γ, fun φ hφ => h (hΓ φ hφ), d⟩

private lemma derivation_of_inconsistent_insert {S : Set (Proposition ℒₛₑₜ)} {φ : Proposition ℒₛₑₜ}
    (h : ¬ Consistent (insert φ S)) :
    ∃ (Γ : List (Proposition ℒₛₑₜ)),
      (∀ ψ ∈ Γ, ψ ∈ S) ∧ Nonempty (Derivation (((Γ : Multiset _).map (∼·)) + ⦃∼φ⦄)) := by
  classical
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := not_not.mp h
  refine ⟨Δ.filter (fun ψ => decide (ψ ≠ φ)), ?_, ?_⟩
  · intro ψ hψ
    have ⟨hm, hne⟩ := List.mem_filter.mp hψ
    rcases Set.mem_insert_iff.mp (hΔ ψ hm) with rfl | hs
    · simp at hne
    · exact hs
  · refine ⟨Derivation.contraction d ?_⟩
    intro x hx
    obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hx
    have hψL : ψ ∈ Δ := hψ
    by_cases hEq : ψ = φ
    · subst hEq
      simp [atom_eq_singleton]
    · apply Multiset.mem_add.mpr
      left
      apply Multiset.mem_map.mpr
      refine ⟨ψ, ?_, rfl⟩
      exact Multiset.mem_coe.mpr (List.mem_filter.mpr ⟨hψL, by simp [hEq]⟩)

private lemma consistent_insert_or_neg {S : Set (Proposition ℒₛₑₜ)} (hc : Consistent S)
    (φ : Proposition ℒₛₑₜ) :
    Consistent (insert φ S) ∨ Consistent (insert (∼φ) S) := by
  by_contra h
  have h1 : ¬ Consistent (insert φ S) := fun hc1 => h (Or.inl hc1)
  have h2 : ¬ Consistent (insert (∼φ) S) := fun hc2 => h (Or.inr hc2)
  obtain ⟨Γ₁, hΓ₁, ⟨d₁⟩⟩ := derivation_of_inconsistent_insert h1
  obtain ⟨Γ₂, hΓ₂, ⟨d₂⟩⟩ := derivation_of_inconsistent_insert h2
  rw [double_neg] at d₂
  have dcut : Derivation (((Γ₂ : Multiset _).map (∼·)) + ((Γ₁ : Multiset _).map (∼·))) :=
    Derivation.cut (φ := φ) d₂ d₁
  refine hc ⟨Γ₂ ++ Γ₁, ?_, ?_⟩
  · intro ψ hψ
    rcases List.mem_append.mp hψ with h2' | h1'
    · exact hΓ₂ ψ h2'
    · exact hΓ₁ ψ h1'
  · exact ⟨by simpa [Multiset.coe_add, Multiset.map_add] using dcut⟩

private lemma freeVariables_neg {n : ℕ} (ψ : Semiformula ℒₛₑₜ ℕ n) :
    (∼ψ).freeVariables = ψ.freeVariables := by
  induction ψ with
  | verum => rfl
  | falsum => rfl
  | rel _ _ => rfl
  | nrel _ _ => rfl
  | and a b iha ihb =>
    change (∼a).freeVariables ∪ (∼b).freeVariables = a.freeVariables ∪ b.freeVariables
    rw [iha, ihb]
  | or a b iha ihb =>
    change (∼a).freeVariables ∪ (∼b).freeVariables = a.freeVariables ∪ b.freeVariables
    rw [iha, ihb]
  | all a iha => exact iha
  | exs a iha => exact iha

private lemma consistent_insert_witness {S : Set (Proposition ℒₛₑₜ)} {φ : Semiproposition ℒₛₑₜ 1}
    {c : ℕ} (hcS : ∀ ψ ∈ S, c ∉ ψ.freeVariables) (hcφ : c ∉ φ.freeVariables)
    (hcons : Consistent (insert (∃¹ φ) S)) :
    Consistent (insert (φ/[&c]) (insert (∃¹ φ) S)) := by
  unfold Consistent
  intro hinc
  have hcons' : ¬ Consistent (insert (φ/[&c]) (insert (∃¹ φ) S)) := fun h => h hinc
  obtain ⟨Γ, hΓ, ⟨d'⟩⟩ := derivation_of_inconsistent_insert hcons'
  have hnegsub : ∼(φ/[(&c : Semiterm ℒₛₑₜ ℕ 0)]) = (∼φ)/[(&c : Semiterm ℒₛₑₜ ℕ 0)] :=
    (rew_neg (Rew.subst ![(&c : Semiterm ℒₛₑₜ ℕ 0)]) φ).symm
  rw [hnegsub] at d'
  have hcΓ : ∀ γ ∈ (Γ : Multiset (Proposition ℒₛₑₜ)).map (∼·), c ∉ γ.freeVariables := by
    intro γ hγ
    obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hγ
    rw [freeVariables_neg]
    rcases Set.mem_insert_iff.mp (hΓ ψ hψ) with rfl | hs
    · exact hcφ
    · exact hcS ψ hs
  have hcnegφ : c ∉ (∼φ).freeVariables := by
    rw [freeVariables_neg]; exact hcφ
  have dall : Derivation (((Γ : Multiset _).map (∼·)) + ⦃∀¹ (∼φ)⦄) :=
    derivationAllOfFresh hcΓ hcnegφ d'
  refine hcons ⟨(∃¹ φ) :: Γ, ?_, ?_⟩
  · intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact Set.mem_insert _ _
    · exact hΓ ψ hmem
  · refine ⟨Derivation.contraction dall ?_⟩
    intro x hx
    simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx
    rcases hx with h1 | rfl
    · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp h1
      exact Multiset.mem_map.mpr ⟨ψ, Multiset.mem_coe.mpr (List.mem_cons_of_mem _ (Multiset.mem_coe.mp hψ)), rfl⟩
    · exact Multiset.mem_map.mpr ⟨∃¹ φ, Multiset.mem_coe.mpr (List.mem_cons_self ..), rfl⟩

private lemma fv_freeVariables_lt_fvSup {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private lemma fv_subst_lt (φ : Semiproposition ℒₛₑₜ 1) (c N : ℕ)
    (hφ : ∀ x ∈ φ.freeVariables, x < N) (hc : c < N) :
    ∀ x ∈ (φ/[&c] : Proposition ℒₛₑₜ).freeVariables, x < N := by
  have hterm : ∀ {m₁ m₂ : ℕ} (ω' : SyntacticRew ℒₛₑₜ m₁ m₂) (t : Semiterm ℒₛₑₜ ℕ m₁),
      (∀ i, ∀ x ∈ (ω' #i).freeVariables, x < N) →
      (∀ y ∈ t.freeVariables, ∀ x ∈ (ω' &y).freeVariables, x < N) →
      ∀ x ∈ (ω' t).freeVariables, x < N := by
    intro m₁ m₂ ω' t hb' hf' x hx
    cases t with
    | bvar i => exact hb' i x hx
    | fvar y => exact hf' y (by simp [Semiterm.freeVariables]) x hx
    | func f _ => exact f.elim
  have hfv_bShift : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m),
      (Rew.bShift t).freeVariables = t.freeVariables := by
    intro m t
    cases t with
    | bvar _ => rfl
    | fvar _ => rfl
    | func f _ => exact f.elim
  have aux : ∀ {m₁ m₂ : ℕ} (ψ : Semiproposition ℒₛₑₜ m₁) (ω' : SyntacticRew ℒₛₑₜ m₁ m₂),
      (∀ i, ∀ x ∈ (ω' #i).freeVariables, x < N) →
      (∀ y ∈ ψ.freeVariables, ∀ x ∈ (ω' &y).freeVariables, x < N) →
      ∀ x ∈ (Semiformula.rewAux ω' ψ).freeVariables, x < N := by
    intro m₁ m₂ ψ
    induction ψ generalizing m₂ with
    | verum => intro _ _ _ _ hx; simp [Semiformula.rewAux, Semiformula.freeVariables] at hx
    | falsum => intro _ _ _ _ hx; simp [Semiformula.rewAux, Semiformula.freeVariables] at hx
    | rel r v =>
      intro ω' hb' hf' x hx
      simp only [Semiformula.rewAux, Semiformula.freeVariables, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Function.comp_apply] at hx
      obtain ⟨i, hi⟩ := hx
      exact hterm ω' (v i) hb' (fun y hy => hf' y (by
        simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hy⟩)) x hi
    | nrel r v =>
      intro ω' hb' hf' x hx
      simp only [Semiformula.rewAux, Semiformula.freeVariables, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Function.comp_apply] at hx
      obtain ⟨i, hi⟩ := hx
      exact hterm ω' (v i) hb' (fun y hy => hf' y (by
        simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hy⟩)) x hi
    | and a b iha ihb =>
      intro ω' hb' hf' x hx
      change x ∈ (Semiformula.rewAux ω' a).freeVariables ∪ (Semiformula.rewAux ω' b).freeVariables at hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact iha ω' hb' (fun y hy => hf' y (Finset.mem_union_left _ hy)) x h1
      · exact ihb ω' hb' (fun y hy => hf' y (Finset.mem_union_right _ hy)) x h2
    | or a b iha ihb =>
      intro ω' hb' hf' x hx
      change x ∈ (Semiformula.rewAux ω' a).freeVariables ∪ (Semiformula.rewAux ω' b).freeVariables at hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact iha ω' hb' (fun y hy => hf' y (Finset.mem_union_left _ hy)) x h1
      · exact ihb ω' hb' (fun y hy => hf' y (Finset.mem_union_right _ hy)) x h2
    | all a iha =>
      intro ω' hb' hf' x hx
      apply iha ω'.q
      · intro i
        cases i using Fin.cases with
        | zero =>
          intro z hz
          change z ∈ (#0 : Semiterm ℒₛₑₜ ℕ (m₂ + 1)).freeVariables at hz
          exact (Finset.notMem_empty z hz).elim
        | succ i =>
          intro z hz
          change z ∈ (Rew.bShift (ω' #i)).freeVariables at hz
          rw [hfv_bShift] at hz
          exact hb' i z hz
      · intro y hy z hz
        change z ∈ (Rew.bShift (ω' &y)).freeVariables at hz
        rw [hfv_bShift] at hz
        exact hf' y hy z hz
      · exact hx
    | exs a iha =>
      intro ω' hb' hf' x hx
      apply iha ω'.q
      · intro i
        cases i using Fin.cases with
        | zero =>
          intro z hz
          change z ∈ (#0 : Semiterm ℒₛₑₜ ℕ (m₂ + 1)).freeVariables at hz
          exact (Finset.notMem_empty z hz).elim
        | succ i =>
          intro z hz
          change z ∈ (Rew.bShift (ω' #i)).freeVariables at hz
          rw [hfv_bShift] at hz
          exact hb' i z hz
      · intro y hy z hz
        change z ∈ (Rew.bShift (ω' &y)).freeVariables at hz
        rw [hfv_bShift] at hz
        exact hf' y hy z hz
      · exact hx
  apply aux φ (Rew.subst ![&c])
  · intro i x hx
    fin_cases i
    change x ∈ (&c : Semiterm ℒₛₑₜ ℕ 0).freeVariables at hx
    have : x = c := Finset.mem_singleton.mp hx
    subst this; exact hc
  · intro y hy x hx
    change x ∈ (&y : Semiterm ℒₛₑₜ ℕ 0).freeVariables at hx
    have : x = y := Finset.mem_singleton.mp hx
    subst this; exact hφ x hy

private lemma emb_freeVariables_empty {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (Rewriting.emb (ξ := ℕ) φ).freeVariables = ∅ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change x ∈ Finset.univ.biUnion (fun i => ((Rew.emb : Rew ℒₛₑₜ Empty _ ℕ _) (v i)).freeVariables) at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hv : v i with
    | bvar j =>
      rw [hv] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact f.elim
  | nrel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change x ∈ Finset.univ.biUnion (fun i => ((Rew.emb : Rew ℒₛₑₜ Empty _ ℕ _) (v i)).freeVariables) at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hv : v i with
    | bvar j =>
      rw [hv] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact f.elim
  | and a b iha ihb =>
    change (Rewriting.emb a).freeVariables ∪ (Rewriting.emb b).freeVariables = ∅
    rw [iha, ihb]; rfl
  | or a b iha ihb =>
    change (Rewriting.emb a).freeVariables ∪ (Rewriting.emb b).freeVariables = ∅
    rw [iha, ihb]; rfl
  | @all n' a iha =>
    change (Semiformula.rewAux (Rew.emb : Rew ℒₛₑₜ Empty n' ℕ n').q a).freeVariables = ∅
    have hq : (Rew.emb : Rew ℒₛₑₜ Empty n' ℕ n').q = (Rew.emb : Rew ℒₛₑₜ Empty (n' + 1) ℕ (n' + 1)) := by
      apply rew_ext
      · intro i; cases i using Fin.cases <;> rfl
      · intro y; exact y.elim
    rw [hq]
    exact iha
  | @exs n' a iha =>
    change (Semiformula.rewAux (Rew.emb : Rew ℒₛₑₜ Empty n' ℕ n').q a).freeVariables = ∅
    have hq : (Rew.emb : Rew ℒₛₑₜ Empty n' ℕ n').q = (Rew.emb : Rew ℒₛₑₜ Empty (n' + 1) ℕ (n' + 1)) := by
      apply rew_ext
      · intro i; cases i using Fin.cases <;> rfl
      · intro y; exact y.elim
    rw [hq]
    exact iha

private structure HenkinState where
  S : Set (Proposition ℒₛₑₜ)
  bound : ℕ
  hcons : Consistent S
  hbound : ∀ φ ∈ S, ∀ x ∈ φ.freeVariables, x < bound

private noncomputable def henkinStep (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ)
    (st : HenkinState) : HenkinState := by
  classical
  refine if h : Consistent (insert (enum k) st.S) then ?_ else st
  match hφ : enum k with
  | .exs ψ =>
    let c := max st.bound ψ.fvSup
    have hcS : ∀ χ ∈ st.S, c ∉ χ.freeVariables := fun χ hχ hmem =>
      Nat.lt_irrefl c (lt_of_lt_of_le (st.hbound χ hχ c hmem) (le_max_left _ _))
    have hcψ : c ∉ ψ.freeVariables := fun hmem =>
      Nat.lt_irrefl c (lt_of_lt_of_le (fv_freeVariables_lt_fvSup ψ hmem) (le_max_right _ _))
    have hex : Consistent (insert (∃¹ ψ) st.S) := by
      have hφ' : enum k = ∃¹ ψ := hφ
      rwa [← hφ']
    refine ⟨insert (ψ/[&c]) (insert (∃¹ ψ) st.S), c + 1, ?_, ?_⟩
    · exact consistent_insert_witness hcS hcψ hex
    · intro χ hχ x hx
      rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
      · exact fv_subst_lt ψ c (c + 1) (fun y hy =>
          lt_of_lt_of_le (fv_freeVariables_lt_fvSup ψ hy)
            ((le_max_right _ _).trans (Nat.le_succ _))) (Nat.lt_succ_self c) x hx
      · rcases Set.mem_insert_iff.mp hχ' with rfl | hχ''
        · exact lt_of_lt_of_le (fv_freeVariables_lt_fvSup ψ hx)
            ((le_max_right _ _).trans (Nat.le_succ _))
        · exact lt_of_lt_of_le (st.hbound χ hχ'' x hx)
            ((le_max_left _ _).trans (Nat.le_succ _))
  | .verum | .falsum | .rel _ _ | .nrel _ _ | .and _ _ | .or _ _ | .all _ =>
    refine ⟨insert (enum k) st.S, max st.bound (enum k).fvSup, h, ?_⟩
    intro χ hχ x hx
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact lt_of_lt_of_le (fv_freeVariables_lt_fvSup _ hx) (le_max_right _ _)
    · exact lt_of_lt_of_le (st.hbound χ hχ' x hx) (le_max_left _ _)

private lemma henkinStep_sub (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ) (st : HenkinState) :
    st.S ⊆ (henkinStep enum k st).S := by
  classical
  unfold henkinStep
  by_cases h : Consistent (insert (enum k) st.S)
  · rw [dif_pos h]
    split <;> intro x hx <;>
      first | exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx) | exact Set.mem_insert_of_mem _ hx
  · rw [dif_neg h]

private lemma henkinStep_mem_of_consistent (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ) (st : HenkinState)
    (h : Consistent (insert (enum k) st.S)) :
    enum k ∈ (henkinStep enum k st).S := by
  classical
  unfold henkinStep
  rw [dif_pos h]
  split
  · rename_i ψ heq
    dsimp only
    rw [heq]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  all_goals exact Set.mem_insert _ _

private lemma henkinStep_witness_of_exs (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ) (st : HenkinState)
    (ψ : Semiproposition ℒₛₑₜ 1) (hφ : enum k = ∃¹ ψ)
    (h : Consistent (insert (enum k) st.S)) :
    (ψ/[&(max st.bound ψ.fvSup)]) ∈ (henkinStep enum k st).S := by
  classical
  unfold henkinStep
  rw [dif_pos h]
  split
  · rename_i ψ' heq
    have hψ : ψ' = ψ := by
      have h1 : Semiformula.exs ψ' = Semiformula.exs ψ := heq.symm.trans hφ
      injection h1
    subst hψ
    exact Set.mem_insert _ _
  all_goals
    rename_i heq
    have := heq.symm.trans hφ
    cases this

private noncomputable def henkinChain (enum : ℕ → Proposition ℒₛₑₜ)
    (st0 : HenkinState) : ℕ → HenkinState
  | 0 => st0
  | k + 1 => henkinStep enum k (henkinChain enum st0 k)

private lemma henkinChain_mono (enum : ℕ → Proposition ℒₛₑₜ) (st0 : HenkinState) :
    ∀ {i j : ℕ}, i ≤ j → (henkinChain enum st0 i).S ⊆ (henkinChain enum st0 j).S := by
  intro i j hij
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (henkinStep_sub enum _ _)

private theorem exists_henkin_completion (T : SetTheory)
    (hcons : Consistent (Rewriting.emb '' T)) :
    ∃ M : Set (Proposition ℒₛₑₜ),
      (Rewriting.emb '' T ⊆ M) ∧
      Consistent M ∧
      (∀ φ, φ ∈ M ↔ ∼φ ∉ M) ∧
      (∀ φ ψ, (φ ⋏ ψ) ∈ M ↔ φ ∈ M ∧ ψ ∈ M) ∧
      (∀ φ ψ, (φ ⋎ ψ) ∈ M ↔ φ ∈ M ∨ ψ ∈ M) ∧
      (∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ M ↔ ∃ m : ℕ, (ψ/[&m]) ∈ M) ∧
      (∀ ψ : Semiproposition ℒₛₑₜ 1, (∀¹ ψ) ∈ M ↔ ∀ m : ℕ, (ψ/[&m]) ∈ M) := by
  classical
  have : Nonempty (Proposition ℒₛₑₜ) := ⟨⊤⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Proposition ℒₛₑₜ)
  let st0 : HenkinState := ⟨Rewriting.emb '' T, 0, hcons, by
    rintro _ ⟨σ, _, rfl⟩ x hx
    rw [emb_freeVariables_empty] at hx
    exact (Finset.notMem_empty x hx).elim⟩
  let C := henkinChain enum st0
  let M : Set (Proposition ℒₛₑₜ) := ⋃ k, (C k).S
  have hsub0 : Rewriting.emb '' T ⊆ M := Set.subset_iUnion (fun k => (C k).S) 0
  have hMcons : Consistent M := by
    unfold Consistent
    rintro ⟨Γ, hΓ, d⟩
    have hex : ∀ L : List (Proposition ℒₛₑₜ), (∀ φ ∈ L, φ ∈ M) → ∃ K, ∀ φ ∈ L, φ ∈ (C K).S := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, fun _ h => by simp at h⟩
      | cons a t ih =>
        intro hL
        obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (hL a (List.mem_cons_self ..))
        obtain ⟨k₂, hk₂⟩ := ih (fun φ hφ => hL φ (List.mem_cons_of_mem _ hφ))
        refine ⟨max k₁ k₂, fun φ hφ => ?_⟩
        rcases List.mem_cons.mp hφ with rfl | ht
        · exact henkinChain_mono enum st0 (le_max_left _ _) hk₁
        · exact henkinChain_mono enum st0 (le_max_right _ _) (hk₂ φ ht)
    obtain ⟨K, hK⟩ := hex Γ hΓ
    exact (C K).hcons ⟨Γ, hK, d⟩
  have hmax : ∀ φ, φ ∉ M → ¬ Consistent (insert φ M) := by
    intro φ hφ hinc
    obtain ⟨k, hk⟩ := henum φ
    have hcons_k : Consistent (insert (enum k) (C k).S) := by
      rw [hk]
      exact consistent_mono (Set.insert_subset_insert (Set.subset_iUnion (fun j => (C j).S) k)) hinc
    have hmem : φ ∈ (C (k + 1)).S := by
      rw [← hk]
      exact henkinStep_mem_of_consistent enum k (C k) hcons_k
    exact hφ (Set.mem_iUnion.mpr ⟨k + 1, hmem⟩)
  have hneg : ∀ φ, φ ∈ M ↔ ∼φ ∉ M := by
    intro φ
    constructor
    · intro h1 h2
      obtain ⟨d⟩ := derivation_em φ
      refine hMcons ⟨[φ, ∼φ], ?_, ?_⟩
      · intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl <;> assumption
      · refine ⟨Derivation.contraction d ?_⟩
        intro x hx
        simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with h | h
        · rw [h]; exact Multiset.mem_map.mpr ⟨∼φ, Multiset.mem_coe.mpr (by simp), double_neg φ⟩
        · rw [h]; exact Multiset.mem_map.mpr ⟨φ, Multiset.mem_coe.mpr (by simp), rfl⟩
    · intro hnot
      by_contra h1
      rcases consistent_insert_or_neg hMcons φ with hpos | hneg'
      · exact hmax φ h1 hpos
      · exact hmax (∼φ) hnot hneg'
  have hclosed : ∀ φ, (∃ Γ : List (Proposition ℒₛₑₜ),
      (∀ ψ ∈ Γ, ψ ∈ M) ∧ Nonempty (Derivation (((Γ : Multiset _).map (∼·)) + ⦃φ⦄))) → φ ∈ M := by
    intro φ ⟨Γ, hΓ, ⟨d⟩⟩
    rw [hneg]
    intro hnegφ
    refine hMcons ⟨(∼φ) :: Γ, ?_, ?_⟩
    · intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | ht
      · exact hnegφ
      · exact hΓ ψ ht
    · refine ⟨Derivation.contraction d ?_⟩
      intro x hx
      simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with h1 | h2
      · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp h1
        exact Multiset.mem_map.mpr ⟨ψ, Multiset.mem_coe.mpr (List.mem_cons_of_mem _ (Multiset.mem_coe.mp hψ)), rfl⟩
      · rw [h2]; exact Multiset.mem_map.mpr ⟨∼φ, Multiset.mem_coe.mpr (List.mem_cons_self ..), double_neg φ⟩
  have hand : ∀ φ ψ, (φ ⋏ ψ) ∈ M ↔ φ ∈ M ∧ ψ ∈ M := by
    intro φ ψ
    constructor
    · intro h
      constructor
      · apply hclosed φ
        obtain ⟨d⟩ := derivation_em φ
        refine ⟨[φ ⋏ ψ], by simp [h], ?_⟩
        have dor : Derivation (⦃φ⦄ + ⦃∼φ ⋎ ∼ψ⦄) :=
          Derivation.or (Γ := ⦃φ⦄) (φ := ∼φ) (ψ := ∼ψ) (Derivation.contraction d (by
            intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto))
        refine ⟨Derivation.contraction dor ?_⟩
        intro x hx
        simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; rfl
        · left; exact Multiset.mem_map.mpr ⟨φ ⋏ ψ, Multiset.mem_coe.mpr (by simp), rfl⟩
      · apply hclosed ψ
        obtain ⟨d⟩ := derivation_em ψ
        refine ⟨[φ ⋏ ψ], by simp [h], ?_⟩
        have dor : Derivation (⦃ψ⦄ + ⦃∼φ ⋎ ∼ψ⦄) :=
          Derivation.or (Γ := ⦃ψ⦄) (φ := ∼φ) (ψ := ∼ψ) (Derivation.contraction d (by
            intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto))
        refine ⟨Derivation.contraction dor ?_⟩
        intro x hx
        simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; rfl
        · left; exact Multiset.mem_map.mpr ⟨φ ⋏ ψ, Multiset.mem_coe.mpr (by simp), rfl⟩
    · rintro ⟨h1, h2⟩
      apply hclosed (φ ⋏ ψ)
      obtain ⟨d1⟩ := derivation_em φ
      obtain ⟨d2⟩ := derivation_em ψ
      refine ⟨[φ, ψ], by intro χ hχ; simp at hχ; rcases hχ with rfl | rfl <;> assumption, ?_⟩
      refine ⟨Derivation.and ?_ ?_⟩
      · exact Derivation.contraction d1 (by
          intro x hx
          simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; rfl
          · left; exact Multiset.mem_map.mpr ⟨φ, Multiset.mem_coe.mpr (by simp), rfl⟩)
      · exact Derivation.contraction d2 (by
          intro x hx
          simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · right; rfl
          · left; exact Multiset.mem_map.mpr ⟨ψ, Multiset.mem_coe.mpr (by simp), rfl⟩)
  have hor : ∀ φ ψ, (φ ⋎ ψ) ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
    intro φ ψ
    rw [hneg (φ ⋎ ψ)]
    change (∼φ ⋏ ∼ψ) ∉ M ↔ _
    rw [hand (∼φ) (∼ψ), hneg φ, hneg ψ]
    tauto
  have hexs : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ M ↔ ∃ m : ℕ, (ψ/[&m]) ∈ M := by
    intro ψ
    constructor
    · intro h
      obtain ⟨k, hk⟩ := henum (∃¹ ψ)
      have hcons_k : Consistent (insert (enum k) (C k).S) := by
        rw [hk]
        exact consistent_mono (Set.insert_subset h (Set.subset_iUnion (fun j => (C j).S) k)) hMcons
      exact ⟨max (C k).bound ψ.fvSup, Set.mem_iUnion.mpr ⟨k + 1,
        henkinStep_witness_of_exs enum k (C k) ψ hk hcons_k⟩⟩
    · rintro ⟨m, hm⟩
      apply hclosed (∃¹ ψ)
      obtain ⟨d⟩ := derivation_em (ψ/[&m])
      refine ⟨[ψ/[&m]], by simp [hm], ⟨Derivation.exs (t := &m) ?_⟩⟩
      exact Derivation.contraction d (by
        intro x hx
        simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; rfl
        · left; exact Multiset.mem_map.mpr ⟨ψ/[&m], Multiset.mem_coe.mpr (by simp), rfl⟩)
  have hall : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∀¹ ψ) ∈ M ↔ ∀ m : ℕ, (ψ/[&m]) ∈ M := by
    intro ψ
    rw [hneg (∀¹ ψ)]
    change (∃¹ (∼ψ)) ∉ M ↔ _
    rw [hexs (∼ψ)]
    simp only [not_exists]
    constructor <;> intro h m
    · rw [hneg]
      have h1 := h m
      have hsub : ((∼ψ)/[(&m : Semiterm ℒₛₑₜ ℕ 0)]) = ∼(ψ/[(&m : Semiterm ℒₛₑₜ ℕ 0)]) :=
        rew_neg (Rew.subst ![(&m : Semiterm ℒₛₑₜ ℕ 0)]) ψ
      rwa [hsub] at h1
    · have hsub : ((∼ψ)/[(&m : Semiterm ℒₛₑₜ ℕ 0)]) = ∼(ψ/[(&m : Semiterm ℒₛₑₜ ℕ 0)]) :=
        rew_neg (Rew.subst ![(&m : Semiterm ℒₛₑₜ ℕ 0)]) ψ
      rw [hsub]
      exact (hneg _).mp (h m)
  exact ⟨M, hsub0, hMcons, hneg, hand, hor, hexs, hall⟩

-- Truth lemma on `ℕ` for a Henkin set `M`.
private lemma evalForm_henkin_aux (M : Set (Proposition ℒₛₑₜ))
    (hcons : Consistent M)
    (hneg : ∀ φ, φ ∈ M ↔ ∼φ ∉ M)
    (hand : ∀ φ ψ, (φ ⋏ ψ) ∈ M ↔ φ ∈ M ∧ ψ ∈ M)
    (hor : ∀ φ ψ, (φ ⋎ ψ) ∈ M ↔ φ ∈ M ∨ ψ ∈ M)
    (hexs : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ M ↔ ∃ m : ℕ, (ψ/[&m]) ∈ M)
    (hall : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∀¹ ψ) ∈ M ↔ ∀ m : ℕ, (ψ/[&m]) ∈ M) :
    let eqR := fun i j : ℕ => (.rel .eq ![&i, &j] : Proposition ℒₛₑₜ) ∈ M
    let memR := fun i j : ℕ => (.rel .mem ![&i, &j] : Proposition ℒₛₑₜ) ∈ M
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (b : Fin n → ℕ) (e : ℕ → ℕ),
      evalForm eqR memR b e φ ↔
        (Rew.bind (fun i => &(b i)) (fun x => &(e x)) ▹ φ) ∈ M := by
  intro eqR memR n φ
  induction φ with
  | verum =>
    intro b e
    simp only [evalForm, true_iff]
    rw [hneg]
    intro hf
    change ⊥ ∈ M at hf
    refine hcons ⟨[⊥], by simp [hf], ⟨Derivation.contraction Derivation.verum ?_⟩⟩
    intro x hx
    simp only [atom_eq_singleton, Multiset.mem_singleton] at hx
    subst hx
    exact Multiset.mem_map.mpr ⟨⊥, Multiset.mem_coe.mpr (by simp), rfl⟩
  | falsum =>
    intro b e
    simp only [evalForm, false_iff]
    intro hf
    change ⊥ ∈ M at hf
    refine hcons ⟨[⊥], by simp [hf], ⟨Derivation.contraction Derivation.verum ?_⟩⟩
    intro x hx
    simp only [atom_eq_singleton, Multiset.mem_singleton] at hx
    subst hx
    exact Multiset.mem_map.mpr ⟨⊥, Multiset.mem_coe.mpr (by simp), rfl⟩
  | rel r v =>
    intro b e
    have hterm : ∀ t : Semiterm ℒₛₑₜ ℕ _,
        (Rew.bind (fun i => &(b i)) (fun x => &(e x)) : Rew ℒₛₑₜ ℕ _ ℕ 0) t = &(evalTerm b e t) := by
      intro t; cases t with | bvar _ => rfl | fvar _ => rfl | func f _ => exact f.elim
    cases r with
    | eq =>
      have hv : ((Rew.bind (fun i => &(b i)) (fun x => &(e x)) : Rew ℒₛₑₜ ℕ _ ℕ 0) ∘ v) =
          ![&(evalTerm b e (v 0)), &(evalTerm b e (v 1))] := by
        funext i; fin_cases i <;> exact hterm _
      change eqR _ _ ↔ Semiformula.rel Language.Set.Rel.eq (Rew.bind (fun i => &(b i)) (fun x => &(e x)) ∘ v) ∈ M
      rw [hv]
    | mem =>
      have hv : ((Rew.bind (fun i => &(b i)) (fun x => &(e x)) : Rew ℒₛₑₜ ℕ _ ℕ 0) ∘ v) =
          ![&(evalTerm b e (v 0)), &(evalTerm b e (v 1))] := by
        funext i; fin_cases i <;> exact hterm _
      change memR _ _ ↔ Semiformula.rel Language.Set.Rel.mem (Rew.bind (fun i => &(b i)) (fun x => &(e x)) ∘ v) ∈ M
      rw [hv]
  | nrel r v =>
    intro b e
    have hterm : ∀ t : Semiterm ℒₛₑₜ ℕ _,
        (Rew.bind (fun i => &(b i)) (fun x => &(e x)) : Rew ℒₛₑₜ ℕ _ ℕ 0) t = &(evalTerm b e t) := by
      intro t; cases t with | bvar _ => rfl | fvar _ => rfl | func f _ => exact f.elim
    cases r with
    | eq =>
      have hv : ((Rew.bind (fun i => &(b i)) (fun x => &(e x)) : Rew ℒₛₑₜ ℕ _ ℕ 0) ∘ v) =
          ![&(evalTerm b e (v 0)), &(evalTerm b e (v 1))] := by
        funext i; fin_cases i <;> exact hterm _
      change ¬ eqR _ _ ↔ Semiformula.nrel Language.Set.Rel.eq (Rew.bind (fun i => &(b i)) (fun x => &(e x)) ∘ v) ∈ M
      rw [hv, hneg]
      rfl
    | mem =>
      have hv : ((Rew.bind (fun i => &(b i)) (fun x => &(e x)) : Rew ℒₛₑₜ ℕ _ ℕ 0) ∘ v) =
          ![&(evalTerm b e (v 0)), &(evalTerm b e (v 1))] := by
        funext i; fin_cases i <;> exact hterm _
      change ¬ memR _ _ ↔ Semiformula.nrel Language.Set.Rel.mem (Rew.bind (fun i => &(b i)) (fun x => &(e x)) ∘ v) ∈ M
      rw [hv, hneg]
      rfl
  | and φ ψ ihφ ihψ =>
    intro b e
    change evalForm eqR memR b e φ ∧ evalForm eqR memR b e ψ ↔
      ((Rew.bind (fun i => &(b i)) (fun x => &(e x)) ▹ φ) ⋏
       (Rew.bind (fun i => &(b i)) (fun x => &(e x)) ▹ ψ)) ∈ M
    rw [hand, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    intro b e
    change evalForm eqR memR b e φ ∨ evalForm eqR memR b e ψ ↔
      ((Rew.bind (fun i => &(b i)) (fun x => &(e x)) ▹ φ) ⋎
       (Rew.bind (fun i => &(b i)) (fun x => &(e x)) ▹ ψ)) ∈ M
    rw [hor, ihφ, ihψ]
  | all φ ih =>
    intro b e
    change (∀ x : ℕ, evalForm eqR memR (x :> b) e φ) ↔
      (∀¹ ((Rew.bind (fun i => &(b i)) (fun x => &(e x))).q ▹ φ)) ∈ M
    rw [hall]
    apply forall_congr'
    intro m
    rw [ih (m :> b) e]
    have heq : ((((Rew.bind (fun i => &(b i)) (fun x => &(e x))).q ▹ φ)/[&m]) : Proposition ℒₛₑₜ) =
        (Rew.bind (fun i => &((m :> b) i)) (fun x => &(e x)) ▹ φ) := by
      change Semiformula.rewAux (Rew.subst ![&m])
          (Semiformula.rewAux (Rew.bind (fun i => &(b i)) (fun x => &(e x))).q φ) = _
      rw [← rewAux_comp]
      congr 1
      apply rew_ext
      · intro i; cases i using Fin.cases <;> rfl
      · intro x; rfl
    rw [heq]
  | exs φ ih =>
    intro b e
    change (∃ x : ℕ, evalForm eqR memR (x :> b) e φ) ↔
      (∃¹ ((Rew.bind (fun i => &(b i)) (fun x => &(e x))).q ▹ φ)) ∈ M
    rw [hexs]
    apply exists_congr
    intro m
    rw [ih (m :> b) e]
    have heq : ((((Rew.bind (fun i => &(b i)) (fun x => &(e x))).q ▹ φ)/[&m]) : Proposition ℒₛₑₜ) =
        (Rew.bind (fun i => &((m :> b) i)) (fun x => &(e x)) ▹ φ) := by
      change Semiformula.rewAux (Rew.subst ![&m])
          (Semiformula.rewAux (Rew.bind (fun i => &(b i)) (fun x => &(e x))).q φ) = _
      rw [← rewAux_comp]
      congr 1
      apply rew_ext
      · intro i; cases i using Fin.cases <;> rfl
      · intro x; rfl
    rw [heq]

-- Quotienting by `eqR` to get a normal model `(M, mem)`.
private lemma evalForm_quotient {V : Type*} (s : Setoid V) (memR : V → V → Prop)
    (hmem : ∀ a₁ a₂ b₁ b₂, s.r a₁ a₂ → s.r b₁ b₂ → (memR a₁ b₁ ↔ memR a₂ b₂))
    {ξ : Type*} {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) (b : Fin n → V) (e : ξ → V) :
    evalForm Eq (Quotient.lift₂ memR (fun a₁ b₁ a₂ b₂ ha hb => propext (hmem a₁ a₂ b₁ b₂ ha hb)))
      (fun i => Quotient.mk s (b i)) (fun x => Quotient.mk s (e x)) φ ↔
      evalForm s.r memR b e φ := by
  let memQ : Quotient s → Quotient s → Prop :=
    Quotient.lift₂ memR (fun a₁ b₁ a₂ b₂ ha hb => propext (hmem a₁ a₂ b₁ b₂ ha hb))
  change evalForm Eq memQ _ _ φ ↔ _
  induction φ with
  | verum => exact Iff.rfl
  | falsum => exact Iff.rfl
  | rel r v =>
    have ht : ∀ t : Semiterm ℒₛₑₜ ξ _,
        evalTerm (fun i => Quotient.mk s (b i)) (fun x => Quotient.mk s (e x)) t =
          Quotient.mk s (evalTerm b e t) := by
      intro t; cases t with | bvar _ => rfl | fvar _ => rfl | func f _ => exact f.elim
    cases r with
    | eq =>
      simp only [evalForm, ht]
      exact Quotient.eq (r := s)
    | mem =>
      simp only [evalForm, ht]
      rfl
  | nrel r v =>
    have ht : ∀ t : Semiterm ℒₛₑₜ ξ _,
        evalTerm (fun i => Quotient.mk s (b i)) (fun x => Quotient.mk s (e x)) t =
          Quotient.mk s (evalTerm b e t) := by
      intro t; cases t with | bvar _ => rfl | fvar _ => rfl | func f _ => exact f.elim
    cases r with
    | eq =>
      simp only [evalForm, ht]
      exact not_congr (Quotient.eq (r := s))
    | mem =>
      simp only [evalForm, ht]
      rfl
  | and φ ψ ihφ ihψ =>
    simp only [evalForm, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [evalForm, ihφ, ihψ]
  | all φ ih =>
    simp only [evalForm]
    constructor
    · intro h x
      have hx := h (Quotient.mk s x)
      refine (ih (x :> b)).mp ?_
      have hb : (fun i => Quotient.mk s ((x :> b) i)) =
          (Quotient.mk s x :> fun i => Quotient.mk s (b i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hb]; exact hx
    · intro h q
      induction q using Quotient.inductionOn with
      | h x =>
        have hx := (ih (x :> b)).mpr (h x)
        have hb : (fun i => Quotient.mk s ((x :> b) i)) =
            (Quotient.mk s x :> fun i => Quotient.mk s (b i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hb] at hx; exact hx
  | exs φ ih =>
    simp only [evalForm]
    constructor
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h x =>
        refine ⟨x, (ih (x :> b)).mp ?_⟩
        have hb : (fun i => Quotient.mk s ((x :> b) i)) =
            (Quotient.mk s x :> fun i => Quotient.mk s (b i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hb]; exact hq
    · rintro ⟨x, hx⟩
      refine ⟨Quotient.mk s x, ?_⟩
      have hx' := (ih (x :> b)).mpr hx
      have hb : (fun i => Quotient.mk s ((x :> b) i)) =
          (Quotient.mk s x :> fun i => Quotient.mk s (b i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hb] at hx'; exact hx'

/-- Normal semantics of a set-theory sentence in `(M, mem)`. -/
private def ModelsSentence (M : Type) (mem : M → M → Prop) (σ : SetTheorySentence) : Prop :=
  evalForm Eq mem Fin.elim0 Empty.elim σ

private def ModelsZFC (M : Type) (mem : M → M → Prop) : Prop :=
  ∀ σ ∈ 𝗭𝗙𝗖, ModelsSentence M mem σ

private theorem zfc_complete (σ : SetTheorySentence)
    (hsem : ∀ (M : Type) (mem : M → M → Prop), ModelsZFC M mem → ModelsSentence M mem σ) :
    Entailment.Provable 𝗭𝗙𝗖 σ := by
  by_contra hnot
  let T : SetTheory := insert (∼σ) 𝗭𝗙𝗖
  have hcons : Consistent (Rewriting.emb '' T) := by
    unfold Consistent
    rintro ⟨Γ, hΓ, ⟨d⟩⟩
    classical
    have hexL : ∃ L : List SetTheorySentence, (∀ τ ∈ L, τ ∈ T) ∧ Γ = L.map Rewriting.emb := by
      clear d
      induction Γ with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons a t ih =>
        obtain ⟨τ, hτ, rfl⟩ := hΓ a (List.mem_cons_self ..)
        obtain ⟨L, hL, hEq⟩ := ih (fun φ hφ => hΓ φ (List.mem_cons_of_mem _ hφ))
        exact ⟨τ :: L, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hτ
            · exact hL x hx',
          by simp [hEq]⟩
    obtain ⟨L, hL, rfl⟩ := hexL
    let A : Multiset SetTheorySentence := (L.filter (fun τ => decide (τ ≠ ∼σ)) : List SetTheorySentence)
    have hA : ∀ ψ ∈ A, ψ ∈ 𝗭𝗙𝗖 := by
      intro ψ hψ
      have hψL : ψ ∈ L.filter (fun τ => decide (τ ≠ ∼σ)) := hψ
      have ⟨hm, hne⟩ := List.mem_filter.mp hψL
      rcases Set.mem_insert_iff.mp (hL ψ hm) with rfl | hz
      · simp at hne
      · exact hz
    refine hnot ⟨⟨A, hA, ?_⟩⟩
    change Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb)
    refine Derivation.contraction d ?_
    intro x hx
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hx
    have hφL : φ ∈ L.map Rewriting.emb := hφ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hφL
    rw [← rew_neg Rew.emb τ]
    by_cases hEq : τ = ∼σ
    · subst hEq
      rw [double_neg]
      simp [atom_eq_singleton]
    · apply Multiset.mem_map.mpr
      refine ⟨∼τ, ?_, rfl⟩
      apply Multiset.mem_add.mpr
      right
      apply Multiset.mem_map.mpr
      refine ⟨τ, ?_, rfl⟩
      exact List.mem_filter.mpr ⟨hτ, by simp [hEq]⟩
  obtain ⟨H, hsub, hHcons, hneg, hand, hor, hexs, hall⟩ := exists_henkin_completion T hcons
  let eqR : ℕ → ℕ → Prop := fun i j => (.rel .eq ![&i, &j] : Proposition ℒₛₑₜ) ∈ H
  let memR : ℕ → ℕ → Prop := fun i j => (.rel .mem ![&i, &j] : Proposition ℒₛₑₜ) ∈ H
  have hT : ∀ τ ∈ T, evalForm eqR memR Fin.elim0 Empty.elim τ := by
    intro τ hτ
    have hmem : Rewriting.emb τ ∈ H := hsub ⟨τ, hτ, rfl⟩
    have htr := (evalForm_henkin_aux H hHcons hneg hand hor hexs hall
      (Rewriting.emb τ) Fin.elim0 id).mpr
    have hrew : (Rew.bind (fun i : Fin 0 => &(Fin.elim0 i : ℕ)) (fun x : ℕ => &(id x)) ▹ Rewriting.emb τ) =
        Rewriting.emb τ := by
      change Semiformula.rewAux (Rew.bind _ _) (Semiformula.rewAux Rew.emb τ) =
        Semiformula.rewAux Rew.emb τ
      rw [← rewAux_comp]
      congr 1
      apply rew_ext
      · intro i; exact i.elim0
      · intro y; exact y.elim
    have h1 := htr (hrew.symm ▸ hmem)
    exact (evalForm_emb eqR memR Fin.elim0 id τ).mp h1
  have hEQ : ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ, evalForm eqR memR Fin.elim0 Empty.elim φ :=
    fun φ hφ => hT φ (Set.mem_insert_of_mem _ (Or.inl (ZermeloFraenkel.axiom_of_equality φ hφ)))
  have hrefl : ∀ x, eqR x x := by
    have h := hEQ _ Theory.eqAxiom.refl
    intro x
    have hx := h x
    exact hx
  have hsymm : ∀ {x y}, eqR x y → eqR y x := by
    have h := hEQ _ Theory.eqAxiom.symm
    intro x y hxy
    have h' := h x y
    rw [evalForm_imply] at h'
    exact h' hxy
  have htrans : ∀ {x y z}, eqR x y → eqR y z → eqR x z := by
    have h := hEQ _ Theory.eqAxiom.trans
    intro x y z hxy hyz
    have h' := h x y z
    rw [evalForm_imply, evalForm_imply] at h'
    exact h' hxy hyz
  have hmem_ext : ∀ a₁ a₂ b₁ b₂, eqR a₁ a₂ → eqR b₁ b₂ → (memR a₁ b₁ ↔ memR a₂ b₂) := by
    have h := hEQ _ (Theory.eqAxiom.relExt Language.Set.Rel.mem)
    have hdir : ∀ a₁ a₂ b₁ b₂, eqR a₁ a₂ → eqR b₁ b₂ → memR a₁ b₁ → memR a₂ b₂ := by
      intro a₁ a₂ b₁ b₂ ha hb hm
      have h' := h b₂ a₂ b₁ a₁
      rw [evalForm_imply, evalForm_imply] at h'
      exact h' ⟨ha, hb, trivial⟩ hm
    intro a₁ a₂ b₁ b₂ ha hb
    exact ⟨hdir a₁ a₂ b₁ b₂ ha hb, hdir a₂ a₁ b₂ b₁ (hsymm ha) (hsymm hb)⟩
  let s : Setoid ℕ := ⟨eqR, ⟨hrefl, hsymm, htrans⟩⟩
  let M : Type := Quotient s
  let memQ : M → M → Prop :=
    Quotient.lift₂ memR (fun a₁ b₁ a₂ b₂ ha hb => propext (hmem_ext a₁ a₂ b₁ b₂ ha hb))
  have hlift : ∀ τ : SetTheorySentence,
      ModelsSentence M memQ τ ↔ evalForm eqR memR Fin.elim0 Empty.elim τ := by
    intro τ
    have hq := evalForm_quotient s memR hmem_ext τ Fin.elim0 Empty.elim
    have hb : (fun i : Fin 0 => Quotient.mk s (Fin.elim0 i)) = Fin.elim0 := by
      funext i; exact i.elim0
    have he : (fun x : Empty => Quotient.mk s (Empty.elim x)) = Empty.elim := by
      funext x; exact x.elim
    rw [hb, he] at hq
    exact hq
  have hZFC : ModelsZFC M memQ := fun τ hτ =>
    (hlift τ).mpr (hT τ (Set.mem_insert_of_mem _ hτ))
  have hσ : ModelsSentence M memQ σ := hsem M memQ hZFC
  have hnegσ : ModelsSentence M memQ (∼σ) := (hlift (∼σ)).mpr (hT (∼σ) (Set.mem_insert _ _))
  exact (evalForm_neg Eq memQ Fin.elim0 Empty.elim σ).mp hnegσ hσ

-- ## Layer 3: Formula-as-function semantics & ZFC model toolkit

private lemma evalForm_conj {M ξ : Type*} (mem : M → M → Prop) {m : ℕ}
    (b : Fin m → M) (e : ξ → M) :
    ∀ {n : ℕ} (v : Fin n → Semiformula ℒₛₑₜ ξ m),
      evalForm Eq mem b e (Matrix.conj v) ↔ ∀ i : Fin n, evalForm Eq mem b e (v i)
  | 0, _ => by
    simp only [Matrix.conj, evalForm, true_iff]
    intro i; exact i.elim0
  | n + 1, v => by
    change evalForm Eq mem b e (v 0) ∧ evalForm Eq mem b e (Matrix.conj (Matrix.vecTail v)) ↔ _
    rw [evalForm_conj mem b e (Matrix.vecTail v)]
    constructor
    · rintro ⟨h0, ht⟩ i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact ht j
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

private def vecAppend {M : Type*} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) : Fin (m + k) → M :=
  fun p => if h : p.val < k then v ⟨p.val, h⟩ else b ⟨p.val - k, by omega⟩

private lemma vecAppend_addCast {M : Type*} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) (i : Fin k) :
    vecAppend v b (i.addCast m) = v i := by
  simp only [vecAppend, Fin.addCast, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]

private lemma vecAppend_addNat {M : Type*} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) (j : Fin m) :
    vecAppend v b (j.addNat k) = b j := by
  have hlt : ¬ (j.val + k < k) := by omega
  simp only [vecAppend, Fin.val_addNat, hlt, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

private lemma vecCons_vecAppend {M : Type*} {m k : ℕ} (x : M) (w : Fin k → M) (b : Fin m → M) :
    (x :> vecAppend w b) = vecAppend (x :> w) b := by
  funext p
  cases p using Fin.cases with
  | zero => simp [vecAppend]
  | succ q =>
    simp only [Matrix.cons_val_succ, vecAppend, Fin.val_succ]
    by_cases hq : q.val < k
    · have hq' : q.val + 1 < k + 1 := by omega
      simp only [hq, hq', ↓reduceDIte]
      rfl
    · have hq' : ¬ (q.val + 1 < k + 1) := by omega
      simp only [hq, hq', ↓reduceDIte]
      have hsub : q.val - k = q.val + 1 - (k + 1) := by omega
      congr 1; exact Fin.ext hsub

private lemma evalForm_allItr {M ξ : Type*} (mem : M → M → Prop) {m : ℕ}
    (b : Fin m → M) (e : ξ → M) :
    ∀ {k : ℕ} (σ : Semiformula ℒₛₑₜ ξ (m + k)),
      evalForm Eq mem b e (∀¹^[k] σ) ↔ ∀ v : Fin k → M, evalForm Eq mem (vecAppend v b) e σ
  | 0, σ => by
    change evalForm Eq mem b e σ ↔ ∀ v : Fin 0 → M, evalForm Eq mem (vecAppend v b) e σ
    have h0 : ∀ v : Fin 0 → M, vecAppend v b = b := fun v => by
      funext p; simp [vecAppend]
    constructor
    · intro h v; rw [h0]; exact h
    · intro h; rw [← h0 Fin.elim0]; exact h Fin.elim0
  | k + 1, σ => by
    change evalForm Eq mem b e (∀¹^[k] (∀¹ σ)) ↔ _
    rw [evalForm_allItr mem b e (∀¹ σ)]
    constructor
    · intro h v
      have h1 := h (fun i => v i.succ) (v 0)
      rw [vecCons_vecAppend] at h1
      have hv : (v 0 :> fun i => v i.succ) = v := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hv] at h1
    · intro h w x
      rw [vecCons_vecAppend]
      exact h (x :> w)

private lemma evalForm_nestFormulae {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ n) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1)) :
    evalForm Eq mem b e (φ.nestFormulae Ψ) ↔
      ∀ v : Fin n → M, (∀ i, evalForm Eq mem (v i :> b) e (Ψ i)) → evalForm Eq mem v e φ := by
  unfold Semiformula.nestFormulae
  rw [evalForm_allItr]
  apply forall_congr'
  intro v
  rw [evalForm_imply, evalForm_conj, evalForm_subst]
  have hφ : (fun i => evalTerm (vecAppend v b) e #(i.addCast m)) = v := by
    funext i; exact vecAppend_addCast v b i
  rw [hφ]
  refine imp_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [evalForm_subst]
  have hψ : (fun k => evalTerm (vecAppend v b) e ((#(i.addCast m) :> fun j => #(j.addNat n)) k)) =
      (v i :> b) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addCast v b i
    | succ j => exact vecAppend_addNat v b j
  rw [hψ]

private lemma evalForm_nestFormulae_unique {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ n) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1))
    (a : Fin n → M) (ha : ∀ i x, evalForm Eq mem (x :> b) e (Ψ i) ↔ x = a i) :
    evalForm Eq mem b e (φ.nestFormulae Ψ) ↔ evalForm Eq mem a e φ := by
  rw [evalForm_nestFormulae]
  constructor
  · intro h
    exact h a (fun i => (ha i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext fun i => (ha i (v i)).mp (hv i)
    rwa [hva]

private lemma evalForm_nestFormulaeFunc {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (z : M) (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1)) :
    evalForm Eq mem (z :> b) e (φ.nestFormulaeFunc Ψ) ↔
      ∀ v : Fin n → M, (∀ i, evalForm Eq mem (v i :> b) e (Ψ i)) →
        evalForm Eq mem (z :> v) e φ := by
  unfold Semiformula.nestFormulaeFunc
  rw [evalForm_allItr]
  apply forall_congr'
  intro v
  rw [evalForm_imply, evalForm_conj, evalForm_subst]
  have hφ : (fun k => evalTerm (vecAppend v (z :> b)) e
      ((#((0 : Fin (m + 1)).addNat n) :> fun i => #(i.addCast m.succ)) k)) = (z :> v) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addNat v (z :> b) 0
    | succ i => exact vecAppend_addCast v (z :> b) i
  rw [hφ]
  refine imp_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [evalForm_subst]
  have hψ : (fun k => evalTerm (vecAppend v (z :> b)) e
      ((#(i.addCast m.succ) :> fun j => #(j.succ.addNat n)) k)) = (v i :> b) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addCast v (z :> b) i
    | succ j => exact vecAppend_addNat v (z :> b) j.succ
  rw [hψ]

private lemma evalForm_nestFormulaeFunc_unique {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (z : M) (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1))
    (a : Fin n → M) (ha : ∀ i x, evalForm Eq mem (x :> b) e (Ψ i) ↔ x = a i) :
    evalForm Eq mem (z :> b) e (φ.nestFormulaeFunc Ψ) ↔ evalForm Eq mem (z :> a) e φ := by
  rw [evalForm_nestFormulaeFunc]
  constructor
  · intro h
    exact h a (fun i => (ha i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext fun i => (ha i (v i)).mp (hv i)
    rwa [hva]

private lemma evalForm_allClosure {M ξ : Type*} (mem : M → M → Prop) (e : ξ → M) :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k),
      evalForm Eq mem Fin.elim0 e (∀¹* φ) ↔ ∀ v : Fin k → M, evalForm Eq mem v e φ
  | 0, φ => by
    change evalForm Eq mem Fin.elim0 e φ ↔ ∀ v : Fin 0 → M, evalForm Eq mem v e φ
    constructor
    · intro h v; have hv : v = Fin.elim0 := funext fun i => i.elim0; rw [hv]; exact h
    · intro h; exact h Fin.elim0
  | k + 1, φ => by
    change evalForm Eq mem Fin.elim0 e (∀¹* (∀¹ φ)) ↔ _
    rw [evalForm_allClosure mem e (∀¹ φ)]
    constructor
    · intro h v
      have h1 := h (fun i => v i.succ) (v 0)
      have hv : (v 0 :> fun i => v i.succ) = v := funext fun i => by
        cases i using Fin.cases <;> rfl
      rwa [hv] at h1
    · intro h w x; exact h (x :> w)

private lemma evalForm_congr_fv {M ξ : Type*} [DecidableEq ξ] (mem : M → M → Prop) :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) (b : Fin n → M) {e₁ e₂ : ξ → M},
      (∀ x ∈ φ.freeVariables, e₁ x = e₂ x) →
      (evalForm Eq mem b e₁ φ ↔ evalForm Eq mem b e₂ φ)
  | _, .verum, _, _, _, _ => Iff.rfl
  | _, .falsum, _, _, _, _ => Iff.rfl
  | _, .rel r v, b, e₁, e₂, he => by
    have ht : ∀ i, evalTerm b e₁ (v i) = evalTerm b e₂ (v i) := by
      intro i
      cases hvi : v i with
      | bvar _ => rfl
      | fvar x =>
        apply he x
        simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, by simp [hvi, Semiterm.freeVariables]⟩
      | func f _ => exact f.elim
    cases r <;> simp only [evalForm, ht]
  | _, .nrel r v, b, e₁, e₂, he => by
    have ht : ∀ i, evalTerm b e₁ (v i) = evalTerm b e₂ (v i) := by
      intro i
      cases hvi : v i with
      | bvar _ => rfl
      | fvar x =>
        apply he x
        simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, by simp [hvi, Semiterm.freeVariables]⟩
      | func f _ => exact f.elim
    cases r <;> simp only [evalForm, ht]
  | _, .and φ ψ, b, _, _, he => by
    simp only [evalForm]
    exact and_congr
      (evalForm_congr_fv mem φ b (fun x hx => he x (Finset.mem_union_left _ hx)))
      (evalForm_congr_fv mem ψ b (fun x hx => he x (Finset.mem_union_right _ hx)))
  | _, .or φ ψ, b, _, _, he => by
    simp only [evalForm]
    exact or_congr
      (evalForm_congr_fv mem φ b (fun x hx => he x (Finset.mem_union_left _ hx)))
      (evalForm_congr_fv mem ψ b (fun x hx => he x (Finset.mem_union_right _ hx)))
  | _, .all φ, b, _, _, he => by
    simp only [evalForm]
    exact forall_congr' fun x => evalForm_congr_fv mem φ (x :> b) he
  | _, .exs φ, b, _, _, he => by
    simp only [evalForm]
    exact exists_congr fun x => evalForm_congr_fv mem φ (x :> b) he

private lemma evalTerm_toEmpty {M : Type*} {n : ℕ} (b : Fin n → M) (e : ℕ → M) :
    ∀ (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅),
      evalTerm b Empty.elim (t.toEmpty h) = evalTerm b e t
  | .bvar _, _ => rfl
  | .fvar x, h => (Finset.notMem_empty x (h ▸ Finset.mem_singleton_self x)).elim
  | .func f _, _ => f.elim

private lemma evalForm_toEmpty {M : Type*} (mem : M → M → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (h : φ.freeVariables = ∅) (b : Fin n → M) (e : ℕ → M),
      evalForm Eq mem b Empty.elim (φ.toEmpty h) ↔ evalForm Eq mem b e φ
  | _, .verum, _, _, _ => Iff.rfl
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .rel r v, h, b, e => by
    cases r with
    | eq =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
    | mem =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
  | _, .nrel r v, h, b, e => by
    cases r with
    | eq =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
    | mem =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
  | _, .and φ ψ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact and_congr (evalForm_toEmpty mem φ _ b e) (evalForm_toEmpty mem ψ _ b e)
  | _, .or φ ψ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact or_congr (evalForm_toEmpty mem φ _ b e) (evalForm_toEmpty mem ψ _ b e)
  | _, .all φ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact forall_congr' fun x => evalForm_toEmpty mem φ h (x :> b) e
  | _, .exs φ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact exists_congr fun x => evalForm_toEmpty mem φ h (x :> b) e

private lemma fixitr_fvar_zero (m x : ℕ) :
    (Rew.fixitr (L := ℒₛₑₜ) 0 m) (&x : Semiterm ℒₛₑₜ ℕ 0) =
      if h : x < m then #(Fin.natAdd 0 ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr 0 m &x) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl

private lemma evalForm_of_univCl {M : Type*} (mem : M → M → Prop) (φ : Proposition ℒₛₑₜ)
    (h : evalForm Eq mem Fin.elim0 Empty.elim φ.univCl) (e : ℕ → M) :
    evalForm Eq mem Fin.elim0 e φ := by
  unfold Semiformula.univCl at h
  rw [evalForm_toEmpty mem φ.univCl' _ Fin.elim0 e] at h
  unfold Semiformula.univCl' at h
  rw [evalForm_allClosure] at h
  have hv := h (fun i : Fin (0 + φ.fvSup) => e i.val)
  rw [evalForm_rew] at hv
  have hb : (fun i : Fin 0 => evalTerm (fun j : Fin (0 + φ.fvSup) => e j.val) e (Rew.fixitr 0 φ.fvSup #i)) =
      Fin.elim0 := funext fun i => i.elim0
  rw [hb] at hv
  refine (evalForm_congr_fv mem φ Fin.elim0 ?_).mp hv
  intro x hx
  have hlt : x < φ.fvSup := fv_freeVariables_lt_fvSup φ hx
  rw [fixitr_fvar_zero, dif_pos hlt]
  simp [evalTerm]

-- Operator & bounded-quantifier & faf evaluation helpers.
private lemma evalForm_op_eq {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t u : Semiterm ℒₛₑₜ ξ n) :
    evalForm Eq mem b e (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      evalTerm b e t = evalTerm b e u := by
  unfold Semiformula.Operator.operator
  rw [evalForm_subst, evalForm_emb]
  rfl

private lemma evalForm_op_mem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t u : Semiterm ℒₛₑₜ ξ n) :
    evalForm Eq mem b e (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (evalTerm b e t) (evalTerm b e u) := by
  unfold Semiformula.Operator.operator
  rw [evalForm_subst, evalForm_emb]
  rfl

private lemma evalForm_ballMem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (Semiformula.ballMem t φ) ↔
      ∀ x : M, mem x (evalTerm b e t) → evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.ballMem
  change (∀ x : M, evalForm Eq mem (x :> b) e (_ 🡒 φ)) ↔ _
  apply forall_congr'; intro x
  rw [evalForm_imply, evalForm_op_mem, evalTerm_bShift]
  rfl

private lemma evalForm_bexsMem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (Semiformula.bexsMem t φ) ↔
      ∃ x : M, mem x (evalTerm b e t) ∧ evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.bexsMem
  change (∃ x : M, evalForm Eq mem (x :> b) e _ ∧ evalForm Eq mem (x :> b) e φ) ↔ _
  apply exists_congr; intro x
  rw [evalForm_op_mem, evalTerm_bShift]
  rfl

private lemma evalForm_existsUnique {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (∃¹! φ) ↔ ∃! x : M, evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.existsUnique
  change (∃ y : M, evalForm Eq mem (y :> b) e (φ ⇜ _) ∧
    ∀ z : M, evalForm Eq mem (z :> y :> b) e ((φ ⇜ _) 🡒 _)) ↔ _
  apply exists_congr; intro y
  rw [evalForm_subst]
  have hy : (fun i : Fin (n + 1) => evalTerm (y :> b) e ((#0 :> fun x => #(BinderNotation.finSuccItr x 1)) i)) =
      (y :> b) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hy]
  apply and_congr_right; intro _
  apply forall_congr'; intro z
  rw [evalForm_imply, evalForm_subst, evalForm_op_eq]
  have hz : (fun i : Fin (n + 1) => evalTerm (z :> y :> b) e ((#0 :> fun x => #(BinderNotation.finSuccItr x 2)) i)) =
      (z :> b) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hz]; rfl

private lemma evalForm_faf_eq {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 = #0”))) ↔ a₁ = a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 = #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 = #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_op_eq]
  rfl

private lemma evalForm_faf_ne {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ≠ #0”))) ↔ a₁ ≠ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ≠ #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ≠ #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_neg, evalForm_op_eq]
  rfl

private lemma evalForm_faf_mem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∈ #0”))) ↔ mem a₁ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∈ #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ∈ #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_op_mem]
  rfl

private lemma evalForm_faf_not_mem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∉ #0”))) ↔ ¬ mem a₁ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∉ #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ∉ #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_neg, evalForm_op_mem]
  rfl

private lemma evalForm_faf_ball {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ : Semiformula ℒₛₑₜ ξ (n + 1)) (φ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a : M) (ha : ∀ x, evalForm Eq mem (x :> b) e Ψ ↔ x = a) :
    evalForm Eq mem b e (∀¹ (Ψ 🡒 Semiformula.ballMem #0 φ)) ↔
      ∀ x : M, mem x a → evalForm Eq mem (x :> a :> b) e φ := by
  change (∀ v, evalForm Eq mem (v :> b) e (Ψ 🡒 Semiformula.ballMem #0 φ)) ↔ _
  simp only [evalForm_imply, ha, forall_eq, evalForm_ballMem]
  rfl

private lemma evalForm_faf_bexs {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ : Semiformula ℒₛₑₜ ξ (n + 1)) (φ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a : M) (ha : ∀ x, evalForm Eq mem (x :> b) e Ψ ↔ x = a) :
    evalForm Eq mem b e (∀¹ (Ψ 🡒 Semiformula.bexsMem #0 φ)) ↔
      ∃ x : M, mem x a ∧ evalForm Eq mem (x :> a :> b) e φ := by
  change (∀ v, evalForm Eq mem (v :> b) e (Ψ 🡒 Semiformula.bexsMem #0 φ)) ↔ _
  simp only [evalForm_imply, ha, forall_eq, evalForm_bexsMem]
  rfl

-- Unpacking ZFC axioms in an arbitrary normal model `(M, mem) ⊧ 𝗭𝗙𝗖`.
section ZFCModel

variable {M : Type} {mem : M → M → Prop}

private lemma zfc_ext (hZFC : ModelsZFC M mem) {x y : M}
    (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  have hax := hZFC Axiom.extentionality (Or.inl ZermeloFraenkel.axiom_of_extentionality)
  have hxy := hax x y
  rw [evalForm_iff] at hxy
  exact hxy.mpr fun z => (evalForm_iff Eq mem _ _ _ _).mpr (h z)

private lemma zfc_empty (hZFC : ModelsZFC M mem) : ∃ e : M, ∀ y, ¬ mem y e := by
  have hax := hZFC Axiom.empty (Or.inl ZermeloFraenkel.axiom_of_empty_set)
  exact hax

private lemma zfc_pairing (hZFC : ModelsZFC M mem) (x y : M) :
    ∃ z : M, ∀ w, mem w z ↔ w = x ∨ w = y := by
  have hax := hZFC Axiom.pairing (Or.inl ZermeloFraenkel.axiom_of_pairing)
  obtain ⟨z, hz⟩ := hax x y
  refine ⟨z, fun w => ?_⟩
  have hw := hz w
  rw [evalForm_iff] at hw
  exact hw

private lemma zfc_union (hZFC : ModelsZFC M mem) (x : M) :
    ∃ y : M, ∀ z, mem z y ↔ ∃ w, mem w x ∧ mem z w := by
  have hax := hZFC Axiom.union (Or.inl ZermeloFraenkel.axiom_of_union)
  obtain ⟨y, hy⟩ := hax x
  refine ⟨y, fun z => ?_⟩
  have hz := hy z
  rw [evalForm_iff, evalForm_op_mem, evalForm_bexsMem] at hz
  exact hz

private lemma zfc_power (hZFC : ModelsZFC M mem) (x : M) :
    ∃ y : M, ∀ z, mem z y ↔ ∀ w, mem w z → mem w x := by
  have hax := hZFC Axiom.power (Or.inl ZermeloFraenkel.axiom_of_power_set)
  obtain ⟨y, hy⟩ := hax x
  refine ⟨y, fun z => ?_⟩
  have hz := hy z
  rw [evalForm_iff, evalForm_op_mem, evalForm_subst] at hz
  unfold isSubsetOf at hz
  rw [evalForm_ballMem] at hz
  refine hz.trans ?_
  apply forall_congr'; intro w
  exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)

private lemma zfc_foundation (hZFC : ModelsZFC M mem) {x a : M} (ha : mem a x) :
    ∃ y : M, mem y x ∧ ∀ z, mem z x → ¬ mem z y := by
  have hax := hZFC Axiom.foundation (Or.inl ZermeloFraenkel.axiom_of_foundation)
  have hx := hax x
  rw [evalForm_imply, evalForm_bexsMem] at hx
  have hne : evalForm Eq mem ![x] Empty.elim (isNonempty ⇜ ![#0]) := by
    rw [evalForm_subst]
    exact ⟨a, ha⟩
  obtain ⟨y, hyx, hy⟩ := hx hne
  rw [evalForm_ballMem] at hy
  exact ⟨y, hyx, hy⟩

private lemma zfc_sep (hZFC : ModelsZFC M mem) (φ : SetTheorySemiproposition 1)
    (e : ℕ → M) (x : M) :
    ∃ y : M, ∀ z, mem z y ↔ mem z x ∧ evalForm Eq mem ![z] e φ := by
  have hax := hZFC (Axiom.separationSchema φ) (Or.inl (ZermeloFraenkel.axiom_of_separation φ))
  have hev := evalForm_of_univCl mem _ hax e
  obtain ⟨y, hy⟩ := hev x
  refine ⟨y, fun z => ?_⟩
  have hz := hy z
  rw [evalForm_iff] at hz
  refine hz.trans (and_congr_right fun _ => ?_)
  rw [evalForm_subst]
  have hb : (fun i : Fin 1 => evalTerm (z :> y :> x :> Fin.elim0) e ((#0 :> ![]) i)) = ![z] := by
    funext i; fin_cases i; rfl
  rw [hb]

private lemma zfc_infinity (hZFC : ModelsZFC M mem) :
    ∃ I : M, (∀ e, (∀ y, ¬ mem y e) → mem e I) ∧
      (∀ x, mem x I → ∀ x', (∀ z, mem z x' ↔ z = x ∨ mem z x) → mem x' I) := by
  have hax := hZFC Axiom.infinity (Or.inl ZermeloFraenkel.axiom_of_infinity)
  obtain ⟨I, h0, hs⟩ := hax
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have h1 := h0 e
    rw [evalForm_imply, evalForm_subst] at h1
    exact h1 he
  · rw [evalForm_ballMem] at hs
    intro x hx x' hx'
    have h2 := hs x hx x'
    rw [evalForm_imply, evalForm_subst] at h2
    apply h2
    intro z
    rw [evalForm_iff]
    exact hx' z

-- Canonical set constructors inside `(M, mem) ⊧ 𝗭𝗙𝗖`
private noncomputable def emptySet (hZFC : ModelsZFC M mem) : M :=
  (zfc_empty hZFC).choose

private lemma not_mem_emptySet (hZFC : ModelsZFC M mem) (y : M) : ¬ mem y (emptySet hZFC) :=
  (zfc_empty hZFC).choose_spec y

private lemma eq_emptySet_iff (hZFC : ModelsZFC M mem) (e : M) :
    (∀ y, ¬ mem y e) ↔ e = emptySet hZFC := by
  constructor
  · intro h; exact zfc_ext hZFC fun z => ⟨fun hz => (h z hz).elim, fun hz => (not_mem_emptySet hZFC z hz).elim⟩
  · rintro rfl; exact not_mem_emptySet hZFC

private noncomputable def doubletonSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  (zfc_pairing hZFC x y).choose

private lemma mem_doubletonSet (hZFC : ModelsZFC M mem) (x y z : M) :
    mem z (doubletonSet hZFC x y) ↔ z = x ∨ z = y :=
  (zfc_pairing hZFC x y).choose_spec z

private lemma eval_doubleton_dfn (hZFC : ModelsZFC M mem) (p x y : M) :
    evalForm Eq mem ![p, x, y] Empty.elim doubleton.dfn ↔ p = doubletonSet hZFC x y := by
  unfold doubleton.dfn
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff] at hz
    exact hz.trans (mem_doubletonSet hZFC x y z).symm
  · rintro rfl z
    rw [evalForm_iff]
    exact mem_doubletonSet hZFC x y z

private noncomputable def singletonSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  doubletonSet hZFC x x

private lemma mem_singletonSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (singletonSet hZFC x) ↔ z = x := by
  simp [singletonSet, mem_doubletonSet]

private lemma eval_singleton_dfn (hZFC : ModelsZFC M mem) (p x : M) :
    evalForm Eq mem ![p, x] Empty.elim singleton.dfn ↔ p = singletonSet hZFC x := by
  unfold singleton.dfn
  rw [evalForm_subst]
  have hb : (fun i : Fin 3 => evalTerm ![p, x] Empty.elim ((#0 :> #1 :> #1 :> ![]) i)) = ![p, x, x] := by
    funext i; fin_cases i <;> rfl
  rw [hb]
  exact eval_doubleton_dfn hZFC p x x

private noncomputable def sUnionSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  (zfc_union hZFC x).choose

private lemma mem_sUnionSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (sUnionSet hZFC x) ↔ ∃ w, mem w x ∧ mem z w :=
  (zfc_union hZFC x).choose_spec z

private lemma eval_sUnion_dfn (hZFC : ModelsZFC M mem) (u x : M) :
    evalForm Eq mem ![u, x] Empty.elim sUnion.dfn ↔ u = sUnionSet hZFC x := by
  unfold sUnion.dfn
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff, evalForm_op_mem, evalForm_bexsMem] at hz
    exact hz.trans (mem_sUnionSet hZFC x z).symm
  · rintro rfl z
    rw [evalForm_iff, evalForm_op_mem, evalForm_bexsMem]
    exact mem_sUnionSet hZFC x z

private noncomputable def unionSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  sUnionSet hZFC (doubletonSet hZFC x y)

private lemma mem_unionSet (hZFC : ModelsZFC M mem) (x y z : M) :
    mem z (unionSet hZFC x y) ↔ mem z x ∨ mem z y := by
  simp only [unionSet, mem_sUnionSet, mem_doubletonSet]
  constructor
  · rintro ⟨w, rfl | rfl, hzw⟩ <;> [exact Or.inl hzw; exact Or.inr hzw]
  · rintro (h | h)
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr rfl, h⟩

private lemma eval_union_dfn (hZFC : ModelsZFC M mem) (u x y : M) :
    evalForm Eq mem ![u, x, y] Empty.elim union.dfn ↔ u = unionSet hZFC x y := by
  unfold union.dfn
  change (∀ d, evalForm Eq mem (d :> ![u, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ d, evalForm Eq mem (fun i => evalTerm (d :> ![u, x, y]) Empty.elim ((#0 :> #2 :> #3 :> ![]) i))
      Empty.elim doubleton.dfn ↔ d = doubletonSet hZFC x y := fun d => by
    have hb : (fun i : Fin 3 => evalTerm (d :> ![u, x, y]) Empty.elim ((#0 :> #2 :> #3 :> ![]) i)) =
        ![d, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_doubleton_dfn hZFC d x y
  have h2 : ∀ d, evalForm Eq mem (fun i => evalTerm (d :> ![u, x, y]) Empty.elim ((#1 :> #0 :> ![]) i))
      Empty.elim sUnion.dfn ↔ u = sUnionSet hZFC d := fun d => by
    have hb : (fun i : Fin 2 => evalTerm (d :> ![u, x, y]) Empty.elim ((#1 :> #0 :> ![]) i)) =
        ![u, d] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC u d
  simp only [h1, h2, forall_eq]
  rfl

private noncomputable def insertSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  unionSet hZFC (singletonSet hZFC x) y

private lemma mem_insertSet (hZFC : ModelsZFC M mem) (x y z : M) :
    mem z (insertSet hZFC x y) ↔ z = x ∨ mem z y := by
  simp [insertSet, mem_unionSet, mem_singletonSet]

private lemma eval_insert_dfn (hZFC : ModelsZFC M mem) (u x y : M) :
    evalForm Eq mem ![u, x, y] Empty.elim insert.dfn ↔ u = insertSet hZFC x y := by
  unfold insert.dfn
  change (∀ s, evalForm Eq mem (s :> ![u, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ s, evalForm Eq mem (fun i => evalTerm (s :> ![u, x, y]) Empty.elim ((#0 :> #2 :> ![]) i))
      Empty.elim singleton.dfn ↔ s = singletonSet hZFC x := fun s => by
    have hb : (fun i : Fin 2 => evalTerm (s :> ![u, x, y]) Empty.elim ((#0 :> #2 :> ![]) i)) =
        ![s, x] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_singleton_dfn hZFC s x
  have h2 : ∀ s, evalForm Eq mem (fun i => evalTerm (s :> ![u, x, y]) Empty.elim ((#1 :> #0 :> #3 :> ![]) i))
      Empty.elim union.dfn ↔ u = unionSet hZFC s y := fun s => by
    have hb : (fun i : Fin 3 => evalTerm (s :> ![u, x, y]) Empty.elim ((#1 :> #0 :> #3 :> ![]) i)) =
        ![u, s, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_union_dfn hZFC u s y
  simp only [h1, h2, forall_eq]
  rfl

private lemma exists_sInterSet (hZFC : ModelsZFC M mem) (x : M) :
    ∃ u : M, ∀ z, mem z u ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := by
  let φ : SetTheorySemiproposition 1 := “z. ∀ y ∈ &0, z ∈ y”
  obtain ⟨u, hu⟩ := zfc_sep hZFC φ (fun _ => x) (sUnionSet hZFC x)
  refine ⟨u, fun z => (hu z).trans ?_⟩
  have hφ : evalForm Eq mem ![z] (fun _ => x) φ ↔ ∀ y, mem y x → mem z y := by
    dsimp only [φ]
    rw [evalForm_ballMem]
    apply forall_congr'; intro y
    exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)
  rw [hφ, mem_sUnionSet hZFC]
  constructor
  · rintro ⟨⟨w, hwx, _⟩, hall⟩
    exact ⟨⟨w, hwx⟩, hall⟩
  · rintro ⟨⟨w, hwx⟩, hall⟩
    exact ⟨⟨w, hwx, hall w hwx⟩, hall⟩

private noncomputable def sInterSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  (exists_sInterSet hZFC x).choose

private lemma mem_sInterSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (sInterSet hZFC x) ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y :=
  (exists_sInterSet hZFC x).choose_spec z

private lemma eval_sInter_dfn (hZFC : ModelsZFC M mem) (u x : M) :
    evalForm Eq mem ![u, x] Empty.elim sInter.dfn ↔ u = sInterSet hZFC x := by
  unfold sInter.dfn
  have hbody : ∀ z, evalForm Eq mem (z :> ![u, x]) Empty.elim
      (“!isNonempty #2 ∧ ∀ y ∈ #2, #1 ∈ y”) ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := by
    intro z
    change evalForm Eq mem (z :> ![u, x]) Empty.elim (isNonempty ⇜ ![#2]) ∧
      evalForm Eq mem (z :> ![u, x]) Empty.elim (Semiformula.ballMem #2 _) ↔ _
    rw [evalForm_subst, evalForm_ballMem]
    refine and_congr ?_ ?_
    · rfl
    · apply forall_congr'; intro y
      exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff, evalForm_op_mem] at hz
    have h1 : mem z u ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := hz.trans (hbody z)
    exact h1.trans (mem_sInterSet hZFC x z).symm
  · rintro rfl z
    rw [evalForm_iff, evalForm_op_mem]
    exact (mem_sInterSet hZFC x z).trans (hbody z).symm

private noncomputable def kpairSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  doubletonSet hZFC (singletonSet hZFC x) (doubletonSet hZFC x y)

private lemma kpairSet_inj (hZFC : ModelsZFC M mem) {x₁ y₁ x₂ y₂ : M}
    (h : kpairSet hZFC x₁ y₁ = kpairSet hZFC x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 : mem (singletonSet hZFC x₁) (kpairSet hZFC x₂ y₂) :=
    h ▸ (mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)
  have hx : x₁ = x₂ := by
    rcases (mem_doubletonSet hZFC _ _ _).mp h1 with hs | hd
    · have : mem x₁ (singletonSet hZFC x₂) := hs ▸ (mem_singletonSet hZFC x₁ x₁).mpr rfl
      exact (mem_singletonSet hZFC x₂ x₁).mp this
    · have : mem x₂ (singletonSet hZFC x₁) := hd.symm ▸ (mem_doubletonSet hZFC x₂ y₂ x₂).mpr (Or.inl rfl)
      exact ((mem_singletonSet hZFC x₁ x₂).mp this).symm
  subst hx
  refine ⟨rfl, ?_⟩
  have h2 : mem (doubletonSet hZFC x₁ y₁) (kpairSet hZFC x₁ y₂) :=
    h ▸ (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl)
  rcases (mem_doubletonSet hZFC _ _ _).mp h2 with hs | hd
  · have hy1 : y₁ = x₁ := (mem_singletonSet hZFC x₁ y₁).mp
      (hs ▸ (mem_doubletonSet hZFC x₁ y₁ y₁).mpr (Or.inr rfl))
    have h3 : mem (doubletonSet hZFC x₁ y₂) (kpairSet hZFC x₁ y₁) :=
      h.symm ▸ (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl)
    rcases (mem_doubletonSet hZFC _ _ _).mp h3 with hs' | hd'
    · have hy2 : y₂ = x₁ := (mem_singletonSet hZFC x₁ y₂).mp
        (hs' ▸ (mem_doubletonSet hZFC x₁ y₂ y₂).mpr (Or.inr rfl))
      rw [hy1, hy2]
    · have hy2 : y₂ = x₁ := by
        have := (mem_doubletonSet hZFC x₁ y₁ y₂).mp (hd' ▸ (mem_doubletonSet hZFC x₁ y₂ y₂).mpr (Or.inr rfl))
        rcases this with rfl | rfl <;> [rfl; exact hy1]
      rw [hy1, hy2]
  · have hy1 : y₁ = x₁ ∨ y₁ = y₂ :=
      (mem_doubletonSet hZFC x₁ y₂ y₁).mp (hd ▸ (mem_doubletonSet hZFC x₁ y₁ y₁).mpr (Or.inr rfl))
    have hy2 : y₂ = x₁ ∨ y₂ = y₁ :=
      (mem_doubletonSet hZFC x₁ y₁ y₂).mp (hd.symm ▸ (mem_doubletonSet hZFC x₁ y₂ y₂).mpr (Or.inr rfl))
    rcases hy1 with rfl | rfl
    · rcases hy2 with rfl | rfl <;> rfl
    · rfl

private lemma eval_kpair_dfn (hZFC : ModelsZFC M mem) (k x y : M) :
    evalForm Eq mem ![k, x, y] Empty.elim kpair.dfn ↔ k = kpairSet hZFC x y := by
  unfold kpair.dfn
  change (∀ x', evalForm Eq mem (x' :> ![k, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ x', evalForm Eq mem (fun i => evalTerm (x' :> ![k, x, y]) Empty.elim ((#0 :> #2 :> ![]) i))
      Empty.elim singleton.dfn ↔ x' = singletonSet hZFC x := fun x' => by
    have hb : (fun i : Fin 2 => evalTerm (x' :> ![k, x, y]) Empty.elim ((#0 :> #2 :> ![]) i)) =
        ![x', x] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_singleton_dfn hZFC x' x
  simp only [h1, forall_eq]
  change (∀ z, evalForm Eq mem (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h2 : ∀ z, evalForm Eq mem (fun i => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#0 :> #3 :> #4 :> ![]) i))
      Empty.elim doubleton.dfn ↔ z = doubletonSet hZFC x y := fun z => by
    have hb : (fun i : Fin 3 => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#0 :> #3 :> #4 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_doubleton_dfn hZFC z x y
  have h3 : ∀ z, evalForm Eq mem (fun i => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#2 :> #1 :> #0 :> ![]) i))
      Empty.elim doubleton.dfn ↔ k = doubletonSet hZFC (singletonSet hZFC x) z := fun z => by
    have hb : (fun i : Fin 3 => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#2 :> #1 :> #0 :> ![]) i)) =
        ![k, singletonSet hZFC x, z] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_doubleton_dfn hZFC k (singletonSet hZFC x) z
  simp only [h2, h3, forall_eq]
  rfl

private noncomputable def pi1Set (hZFC : ModelsZFC M mem) (x : M) : M :=
  sUnionSet hZFC (sInterSet hZFC x)

private lemma eval_pi1_dfn (hZFC : ModelsZFC M mem) (p₁ x : M) :
    evalForm Eq mem ![p₁, x] Empty.elim kpair.π₁.dfn ↔ p₁ = pi1Set hZFC x := by
  unfold kpair.π₁.dfn
  change (∀ i, evalForm Eq mem (i :> ![p₁, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> ![p₁, x]) Empty.elim ((#0 :> #2 :> ![]) j))
      Empty.elim sInter.dfn ↔ i = sInterSet hZFC x := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> ![p₁, x]) Empty.elim ((#0 :> #2 :> ![]) j)) =
        ![i, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sInter_dfn hZFC i x
  have h2 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> ![p₁, x]) Empty.elim ((#1 :> #0 :> ![]) j))
      Empty.elim sUnion.dfn ↔ p₁ = sUnionSet hZFC i := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> ![p₁, x]) Empty.elim ((#1 :> #0 :> ![]) j)) =
        ![p₁, i] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC p₁ i
  simp only [h1, h2, forall_eq]
  rfl

private lemma pi1Set_kpair (hZFC : ModelsZFC M mem) (x y : M) :
    pi1Set hZFC (kpairSet hZFC x y) = x := by
  have hint : sInterSet hZFC (kpairSet hZFC x y) = singletonSet hZFC x := by
    apply zfc_ext hZFC
    intro z
    rw [mem_sInterSet hZFC, mem_singletonSet hZFC]
    constructor
    · rintro ⟨_, hall⟩
      exact (mem_singletonSet hZFC x z).mp (hall _ ((mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)))
    · rintro hzx
      subst hzx
      refine ⟨⟨singletonSet hZFC z, (mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)⟩, ?_⟩
      intro w hw
      rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
      · exact (mem_singletonSet hZFC z z).mpr rfl
      · exact (mem_doubletonSet hZFC z y z).mpr (Or.inl rfl)
  apply zfc_ext hZFC
  intro z
  rw [pi1Set, hint, mem_sUnionSet hZFC]
  simp [mem_singletonSet hZFC]

private lemma exists_pi2Aux (hZFC : ModelsZFC M mem) (u i : M) :
    ∃ s : M, ∀ z, mem z s ↔ mem z u ∧ (mem z i → u = i) := by
  let φ : SetTheorySemiproposition 1 := “z. z ∈ &0 → &1 = &0”
  obtain ⟨s, hs⟩ := zfc_sep hZFC φ (fun k => if k = 0 then i else u) u
  refine ⟨s, fun z => (hs z).trans (and_congr_right fun _ => ?_)⟩
  dsimp only [φ]
  rw [evalForm_imply, evalForm_op_mem, evalForm_op_eq]
  rfl

private noncomputable def pi2Set (hZFC : ModelsZFC M mem) (x : M) : M :=
  sUnionSet hZFC (exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose

private lemma eval_pi2_dfn (hZFC : ModelsZFC M mem) (p₂ x : M) :
    evalForm Eq mem ![p₂, x] Empty.elim kpair.π₂.dfn ↔ p₂ = pi2Set hZFC x := by
  unfold kpair.π₂.dfn
  change (∀ u, evalForm Eq mem (u :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ u, evalForm Eq mem (fun j => evalTerm (u :> ![p₂, x]) Empty.elim ((#0 :> #2 :> ![]) j))
      Empty.elim sUnion.dfn ↔ u = sUnionSet hZFC x := fun u => by
    have hb : (fun j : Fin 2 => evalTerm (u :> ![p₂, x]) Empty.elim ((#0 :> #2 :> ![]) j)) =
        ![u, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC u x
  simp only [h1, forall_eq]
  change (∀ i, evalForm Eq mem (i :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h2 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#0 :> #3 :> ![]) j))
      Empty.elim sInter.dfn ↔ i = sInterSet hZFC x := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#0 :> #3 :> ![]) j)) =
        ![i, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sInter_dfn hZFC i x
  simp only [h2, forall_eq]
  change (∀ s, evalForm Eq mem (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have hs_uniq : ∀ s, evalForm Eq mem (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x])
      Empty.elim (“∀ z, z ∈ #1 ↔ z ∈ #3 ∧ (z ∈ #2 → #3 = #2)”) ↔
      s = (exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose := by
    intro s
    have hstep : ∀ z, evalForm Eq mem (z :> s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x])
        Empty.elim (“#0 ∈ #1 ↔ #0 ∈ #3 ∧ (#0 ∈ #2 → #3 = #2)”) ↔
        (mem z s ↔ mem z (sUnionSet hZFC x) ∧ (mem z (sInterSet hZFC x) → sUnionSet hZFC x = sInterSet hZFC x)) := by
      intro z
      rw [evalForm_iff, evalForm_op_mem]
      refine iff_congr Iff.rfl (and_congr (evalForm_op_mem mem _ _ _ _) ?_)
      rw [evalForm_imply, evalForm_op_mem, evalForm_op_eq]
      rfl
    change (∀ z, _) ↔ _
    simp only [hstep]
    constructor
    · intro hs
      apply zfc_ext hZFC
      intro z
      exact (hs z).trans ((exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose_spec z).symm
    · rintro rfl z
      exact (exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose_spec z
  have h3 : ∀ s, evalForm Eq mem (fun j => evalTerm (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#3 :> #0 :> ![]) j))
      Empty.elim sUnion.dfn ↔ p₂ = sUnionSet hZFC s := fun s => by
    have hb : (fun j : Fin 2 => evalTerm (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#3 :> #0 :> ![]) j)) =
        ![p₂, s] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC p₂ s
  simp only [hs_uniq, h3, forall_eq]
  rfl

private lemma pi2Set_kpair (hZFC : ModelsZFC M mem) (x y : M) :
    pi2Set hZFC (kpairSet hZFC x y) = y := by
  have hun : sUnionSet hZFC (kpairSet hZFC x y) = doubletonSet hZFC x y := by
    apply zfc_ext hZFC
    intro z
    rw [mem_sUnionSet hZFC, mem_doubletonSet hZFC]
    constructor
    · rintro ⟨w, hw, hzw⟩
      rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
      · exact Or.inl ((mem_singletonSet hZFC x z).mp hzw)
      · exact (mem_doubletonSet hZFC x y z).mp hzw
    · rintro (hzx | hzy)
      · subst hzx
        exact ⟨doubletonSet hZFC z y, (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl),
          (mem_doubletonSet hZFC z y z).mpr (Or.inl rfl)⟩
      · subst hzy
        exact ⟨doubletonSet hZFC x z, (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl),
          (mem_doubletonSet hZFC x z z).mpr (Or.inr rfl)⟩
  have hint : sInterSet hZFC (kpairSet hZFC x y) = singletonSet hZFC x := by
    apply zfc_ext hZFC
    intro z
    rw [mem_sInterSet hZFC, mem_singletonSet hZFC]
    constructor
    · rintro ⟨_, hall⟩
      exact (mem_singletonSet hZFC x z).mp (hall _ ((mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)))
    · rintro hzx
      subst hzx
      refine ⟨⟨singletonSet hZFC z, (mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)⟩, ?_⟩
      intro w hw
      rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
      · exact (mem_singletonSet hZFC z z).mpr rfl
      · exact (mem_doubletonSet hZFC z y z).mpr (Or.inl rfl)
  have hs : (exists_pi2Aux hZFC (sUnionSet hZFC (kpairSet hZFC x y))
      (sInterSet hZFC (kpairSet hZFC x y))).choose = singletonSet hZFC y := by
    apply zfc_ext hZFC
    intro z
    rw [(exists_pi2Aux hZFC _ _).choose_spec z, hun, hint, mem_doubletonSet hZFC, mem_singletonSet hZFC,
      mem_singletonSet hZFC]
    constructor
    · rintro ⟨hzx | hzy, himp⟩
      · subst hzx
        have hEq := himp rfl
        have hyx : mem y (singletonSet hZFC z) := hEq ▸ (mem_doubletonSet hZFC z y y).mpr (Or.inr rfl)
        exact ((mem_singletonSet hZFC z y).mp hyx).symm
      · exact hzy
    · rintro hzy
      subst hzy
      refine ⟨Or.inr rfl, fun hyx => ?_⟩
      subst hyx
      rfl
  apply zfc_ext hZFC
  intro z
  rw [pi2Set, hs, mem_sUnionSet hZFC]
  simp [mem_singletonSet hZFC]

private noncomputable def powerSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  (zfc_power hZFC x).choose

private lemma mem_powerSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (powerSet hZFC x) ↔ ∀ w, mem w z → mem w x :=
  (zfc_power hZFC x).choose_spec z

private lemma exists_prodSet (hZFC : ModelsZFC M mem) (X Y : M) :
    ∃ p : M, ∀ z, mem z p ↔ ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y := by
  let φ : SetTheorySemiproposition 1 :=
    “z. ∃ x ∈ &0, ∃ y ∈ &1, !(Rewriting.emb kpair.dfn) z x y”
  obtain ⟨p, hp⟩ := zfc_sep hZFC φ (fun k => if k = 0 then X else Y)
    (powerSet hZFC (powerSet hZFC (unionSet hZFC X Y)))
  refine ⟨p, fun z => (hp z).trans ?_⟩
  have hφ : evalForm Eq mem ![z] (fun k => if k = 0 then X else Y) φ ↔
      ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y := by
    dsimp only [φ]
    rw [evalForm_bexsMem]
    apply exists_congr; intro x
    apply and_congr_right; intro _
    rw [evalForm_bexsMem]
    apply exists_congr; intro y
    apply and_congr_right; intro _
    rw [evalForm_subst, evalForm_emb]
    have hb : (fun i : Fin 3 => evalTerm (y :> x :> ![z]) (fun k => if k = 0 then X else Y) ((#2 :> #1 :> #0 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_kpair_dfn hZFC z x y
  rw [hφ]
  constructor
  · exact And.right
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨?_, x, hx, y, hy, rfl⟩
    rw [mem_powerSet hZFC]
    intro w hw
    rw [mem_powerSet hZFC]
    intro a ha
    rw [mem_unionSet hZFC]
    rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
    · exact Or.inl (((mem_singletonSet hZFC x a).mp ha) ▸ hx)
    · rcases (mem_doubletonSet hZFC x y a).mp ha with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy

private noncomputable def prodSet (hZFC : ModelsZFC M mem) (X Y : M) : M :=
  (exists_prodSet hZFC X Y).choose

private lemma mem_prodSet (hZFC : ModelsZFC M mem) (X Y z : M) :
    mem z (prodSet hZFC X Y) ↔ ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y :=
  (exists_prodSet hZFC X Y).choose_spec z

private lemma eval_prod_dfn (hZFC : ModelsZFC M mem) (p X Y : M) :
    evalForm Eq mem ![p, X, Y] Empty.elim prod.dfn ↔ p = prodSet hZFC X Y := by
  unfold prod.dfn
  have hbody : ∀ z, evalForm Eq mem (z :> ![p, X, Y]) Empty.elim
      (“∃ x ∈ #2, ∃ y ∈ #4, !kpair.dfn #2 x y”) ↔
      ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y := by
    intro z
    rw [evalForm_bexsMem]
    apply exists_congr; intro x; apply and_congr_right; intro _
    rw [evalForm_bexsMem]
    apply exists_congr; intro y; apply and_congr_right; intro _
    rw [evalForm_subst]
    have hb : (fun i : Fin 3 => evalTerm (y :> x :> z :> ![p, X, Y]) Empty.elim ((#2 :> #1 :> #0 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_kpair_dfn hZFC z x y
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff, evalForm_op_mem] at hz
    exact (hz.trans (hbody z)).trans (mem_prodSet hZFC X Y z).symm
  · rintro rfl z
    rw [evalForm_iff, evalForm_op_mem]
    exact (mem_prodSet hZFC X Y z).trans (hbody z).symm

private noncomputable def succSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  insertSet hZFC x x

private lemma mem_succSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (succSet hZFC x) ↔ z = x ∨ mem z x :=
  mem_insertSet hZFC x x z

private lemma eval_succ_dfn (hZFC : ModelsZFC M mem) (y x : M) :
    evalForm Eq mem ![y, x] Empty.elim succ.dfn ↔ y = succSet hZFC x := by
  unfold succ.dfn isSucc
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff] at hz
    exact hz.trans (mem_succSet hZFC x z).symm
  · rintro rfl z
    rw [evalForm_iff]
    exact mem_succSet hZFC x z

private def IsInductiveModel (hZFC : ModelsZFC M mem) (I : M) : Prop :=
  mem (emptySet hZFC) I ∧ ∀ y, mem y I → mem (succSet hZFC y) I

private lemma eval_IsInductive_dfn (hZFC : ModelsZFC M mem) (I : M) :
    evalForm Eq mem ![I] Empty.elim IsInductive.dfn ↔ IsInductiveModel hZFC I := by
  unfold IsInductive.dfn IsInductiveModel
  change (∀ e, evalForm Eq mem (e :> ![I]) Empty.elim _) ∧
    evalForm Eq mem ![I] Empty.elim (Semiformula.ballMem #0 _) ↔ _
  rw [evalForm_ballMem]
  refine and_congr ?_ ?_
  · simp only [evalForm_imply, evalForm_subst, evalForm_op_mem]
    have h1 : ∀ e, evalForm Eq mem (fun i => evalTerm (e :> ![I]) Empty.elim ((#0 :> ![]) i))
        Empty.elim isEmpty ↔ e = emptySet hZFC := fun e => by
      have hb : (fun i : Fin 1 => evalTerm (e :> ![I]) Empty.elim ((#0 :> ![]) i)) = ![e] := by
        funext i; fin_cases i; rfl
      rw [hb]; exact eq_emptySet_iff hZFC e
    simp only [h1, forall_eq]; rfl
  · apply forall_congr'; intro y
    apply imp_congr Iff.rfl
    change (∀ y', evalForm Eq mem (y' :> y :> ![I]) Empty.elim _) ↔ _
    simp only [evalForm_imply, evalForm_subst, evalForm_op_mem]
    have h2 : ∀ y', evalForm Eq mem (fun i => evalTerm (y' :> y :> ![I]) Empty.elim ((#0 :> #1 :> ![]) i))
        Empty.elim succ.dfn ↔ y' = succSet hZFC y := fun y' => by
      have hb : (fun i : Fin 2 => evalTerm (y' :> y :> ![I]) Empty.elim ((#0 :> #1 :> ![]) i)) = ![y', y] := by
        funext i; fin_cases i <;> rfl
      rw [hb]; exact eval_succ_dfn hZFC y' y
    simp only [h2, forall_eq]; rfl

private lemma exists_ωSet (hZFC : ModelsZFC M mem) :
    ∃ ω : M, ∀ x, mem x ω ↔ ∀ I, IsInductiveModel hZFC I → mem x I := by
  obtain ⟨I₀, h0, hs⟩ := zfc_infinity hZFC
  have hI₀ : IsInductiveModel hZFC I₀ :=
    ⟨h0 (emptySet hZFC) (not_mem_emptySet hZFC),
     fun y hy => hs y hy (succSet hZFC y) (mem_succSet hZFC y)⟩
  let φ : SetTheorySemiproposition 1 := “x. ∀ I, !(Rewriting.emb IsInductive.dfn) I → x ∈ I”
  obtain ⟨ω, hω⟩ := zfc_sep hZFC φ (fun _ => I₀) I₀
  refine ⟨ω, fun x => (hω x).trans ?_⟩
  have hφ : evalForm Eq mem ![x] (fun _ => I₀) φ ↔ ∀ I, IsInductiveModel hZFC I → mem x I := by
    dsimp only [φ]
    change (∀ I, evalForm Eq mem (I :> ![x]) (fun _ => I₀) _) ↔ _
    apply forall_congr'; intro I
    rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
    have hb : (fun i : Fin 1 => evalTerm (I :> ![x]) (fun _ : ℕ => I₀) (((#0 : Semiterm ℒₛₑₜ ℕ 2) :> ![]) i)) = ![I] := by
      funext i; fin_cases i; rfl
    rw [hb]
    exact imp_congr (eval_IsInductive_dfn hZFC I) Iff.rfl
  rw [hφ]
  exact ⟨And.right, fun h => ⟨h I₀ hI₀, h⟩⟩

private noncomputable def ωSet (hZFC : ModelsZFC M mem) : M :=
  (exists_ωSet hZFC).choose

private lemma mem_ωSet (hZFC : ModelsZFC M mem) (x : M) :
    mem x (ωSet hZFC) ↔ ∀ I, IsInductiveModel hZFC I → mem x I :=
  (exists_ωSet hZFC).choose_spec x

private lemma eval_isω (hZFC : ModelsZFC M mem) (ω : M) :
    evalForm Eq mem ![ω] Empty.elim isω ↔ ω = ωSet hZFC := by
  unfold isω
  have hbody : ∀ x, evalForm Eq mem (x :> ![ω]) Empty.elim
      (“∀ I, !IsInductive.dfn I → #1 ∈ I”) ↔ ∀ I, IsInductiveModel hZFC I → mem x I := by
    intro x
    change (∀ I, evalForm Eq mem (I :> x :> ![ω]) Empty.elim _) ↔ _
    apply forall_congr'; intro I
    rw [evalForm_imply, evalForm_subst, evalForm_op_mem]
    have hb : (fun i : Fin 1 => evalTerm (I :> x :> ![ω]) Empty.elim ((#0 :> ![]) i)) = ![I] := by
      funext i; fin_cases i; rfl
    rw [hb]
    exact imp_congr (eval_IsInductive_dfn hZFC I) Iff.rfl
  constructor
  · intro h
    apply zfc_ext hZFC
    intro x
    have hx := h x
    rw [evalForm_iff, evalForm_op_mem] at hx
    exact (hx.trans (hbody x)).trans (mem_ωSet hZFC x).symm
  · rintro rfl x
    rw [evalForm_iff, evalForm_op_mem]
    exact (mem_ωSet hZFC x).trans (hbody x).symm

private lemma emptySet_mem_ω (hZFC : ModelsZFC M mem) : mem (emptySet hZFC) (ωSet hZFC) :=
  (mem_ωSet hZFC _).mpr fun _ hI => hI.1

private lemma succSet_mem_ω (hZFC : ModelsZFC M mem) {x : M} (hx : mem x (ωSet hZFC)) :
    mem (succSet hZFC x) (ωSet hZFC) :=
  (mem_ωSet hZFC _).mpr fun I hI => hI.2 x ((mem_ωSet hZFC x).mp hx I hI)

private lemma ω_ind (hZFC : ModelsZFC M mem) (φ : SetTheorySemiproposition 1) (e : ℕ → M)
    (h0 : evalForm Eq mem ![emptySet hZFC] e φ)
    (hs : ∀ t, mem t (ωSet hZFC) → evalForm Eq mem ![t] e φ →
      evalForm Eq mem ![succSet hZFC t] e φ) :
    ∀ t, mem t (ωSet hZFC) → evalForm Eq mem ![t] e φ := by
  obtain ⟨I, hI⟩ := zfc_sep hZFC φ e (ωSet hZFC)
  have hind : IsInductiveModel hZFC I := by
    refine ⟨(hI _).mpr ⟨emptySet_mem_ω hZFC, h0⟩, fun y hy => ?_⟩
    obtain ⟨hyω, hyφ⟩ := (hI y).mp hy
    exact (hI _).mpr ⟨succSet_mem_ω hZFC hyω, hs y hyω hyφ⟩
  intro t ht
  exact ((hI t).mp ((mem_ωSet hZFC t).mp ht I hind)).2

private lemma not_mem_two_cycle (hZFC : ModelsZFC M mem) {x y : M}
    (hxy : mem x y) (hyx : mem y x) : False := by
  obtain ⟨z, hz, hmin⟩ := zfc_foundation hZFC ((mem_doubletonSet hZFC x y x).mpr (Or.inl rfl))
  rcases (mem_doubletonSet hZFC x y z).mp hz with hzx | hzy
  · subst hzx
    exact hmin y ((mem_doubletonSet hZFC z y y).mpr (Or.inr rfl)) hyx
  · subst hzy
    exact hmin x ((mem_doubletonSet hZFC x z x).mpr (Or.inl rfl)) hxy

private lemma succSet_ne_emptySet (hZFC : ModelsZFC M mem) (x : M) :
    succSet hZFC x ≠ emptySet hZFC := fun h =>
  not_mem_emptySet hZFC x (h ▸ (mem_succSet hZFC x x).mpr (Or.inl rfl))

private lemma succSet_inj (hZFC : ModelsZFC M mem) {x y : M}
    (h : succSet hZFC x = succSet hZFC y) : x = y := by
  have hx : x = y ∨ mem x y := (mem_succSet hZFC y x).mp (h ▸ (mem_succSet hZFC x x).mpr (Or.inl rfl))
  have hy : y = x ∨ mem y x := (mem_succSet hZFC x y).mp (h.symm ▸ (mem_succSet hZFC y y).mpr (Or.inl rfl))
  rcases hx with rfl | hxy
  · rfl
  · rcases hy with rfl | hyx
    · rfl
    · exact (not_mem_two_cycle hZFC hxy hyx).elim

private lemma ω_zero_or_succ (hZFC : ModelsZFC M mem) {t : M} (ht : mem t (ωSet hZFC)) :
    t = emptySet hZFC ∨ ∃ u, mem u (ωSet hZFC) ∧ t = succSet hZFC u := by
  let φ : SetTheorySemiproposition 1 :=
    “t. t = &0 ∨ ∃ u ∈ &1, !(Rewriting.emb succ.dfn) t u”
  let e : ℕ → M := fun k => if k = 0 then emptySet hZFC else ωSet hZFC
  have hφ : ∀ x, evalForm Eq mem ![x] e φ ↔
      x = emptySet hZFC ∨ ∃ u, mem u (ωSet hZFC) ∧ x = succSet hZFC u := fun x => by
    dsimp only [φ]
    change evalForm Eq mem ![x] e _ ∨ evalForm Eq mem ![x] e (Semiformula.bexsMem _ _) ↔ _
    rw [evalForm_op_eq, evalForm_bexsMem]
    apply or_congr Iff.rfl
    apply exists_congr; intro u
    apply and_congr_right; intro _
    rw [evalForm_subst, evalForm_emb]
    have hb : (fun i : Fin 2 => evalTerm (u :> ![x]) e ((#1 :> #0 :> ![]) i)) = ![x, u] := by
      funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_succ_dfn hZFC x u
  refine (hφ t).mp (ω_ind hZFC φ e ?_ ?_ t ht)
  · exact (hφ _).mpr (Or.inl rfl)
  · intro s hs _
    exact (hφ _).mpr (Or.inr ⟨s, hs, rfl⟩)

-- Range, functionSet, and valueSet
private lemma exists_rangeSet (hZFC : ModelsZFC M mem) (R : M) :
    ∃ r : M, ∀ y, mem y r ↔ ∃ x, mem (kpairSet hZFC x y) R := by
  let φ : SetTheorySemiproposition 1 :=
    “y. ∃ x, ∃ p, !(Rewriting.emb kpair.dfn) p x y ∧ p ∈ &0”
  obtain ⟨r, hr⟩ := zfc_sep hZFC φ (fun _ => R) (sUnionSet hZFC (sUnionSet hZFC R))
  refine ⟨r, fun y => (hr y).trans ?_⟩
  have hφ : evalForm Eq mem ![y] (fun _ => R) φ ↔ ∃ x, mem (kpairSet hZFC x y) R := by
    dsimp only [φ]
    change (∃ x p, evalForm Eq mem (p :> x :> ![y]) (fun _ => R) _ ∧
      evalForm Eq mem (p :> x :> ![y]) (fun _ => R) _) ↔ _
    constructor
    · rintro ⟨x, p, hp, hpR⟩
      rw [evalForm_subst, evalForm_emb] at hp
      rw [evalForm_op_mem] at hpR
      have hb : (fun i : Fin 3 => evalTerm (p :> x :> ![y]) (fun _ : ℕ => R)
          (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
          ![p, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb] at hp
      exact ⟨x, (eval_kpair_dfn hZFC p x y).mp hp ▸ hpR⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, kpairSet hZFC x y, ?_, ?_⟩
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC x y :> x :> ![y]) (fun _ : ℕ => R)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
            ![kpairSet hZFC x y, x, y] := by funext i; fin_cases i <;> rfl
        rw [hb]; exact (eval_kpair_dfn hZFC _ x y).mpr rfl
      · rw [evalForm_op_mem]; exact hx
  rw [hφ]
  constructor
  · exact And.right
  · rintro ⟨x, hx⟩
    refine ⟨?_, x, hx⟩
    rw [mem_sUnionSet hZFC]
    refine ⟨doubletonSet hZFC x y, ?_, (mem_doubletonSet hZFC x y y).mpr (Or.inr rfl)⟩
    rw [mem_sUnionSet hZFC]
    exact ⟨kpairSet hZFC x y, hx, (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl)⟩

private noncomputable def rangeSet (hZFC : ModelsZFC M mem) (R : M) : M :=
  (exists_rangeSet hZFC R).choose

private lemma mem_rangeSet (hZFC : ModelsZFC M mem) (R y : M) :
    mem y (rangeSet hZFC R) ↔ ∃ x, mem (kpairSet hZFC x y) R :=
  (exists_rangeSet hZFC R).choose_spec y

private lemma eval_range_dfn (hZFC : ModelsZFC M mem) (r R : M) :
    evalForm Eq mem ![r, R] Empty.elim range.dfn ↔ r = rangeSet hZFC R := by
  unfold range.dfn
  have hiff : ∀ y, (evalForm Eq mem (y :> ![r, R]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       (∃¹ (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #1”, “#0 = #2”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”)))))) ↔
      (mem y r ↔ ∃ x, mem (kpairSet hZFC x y) R) := by
    intro y
    rw [evalForm_iff]
    refine iff_congr ?_ ?_
    · exact evalForm_faf_mem mem (y :> ![r, R]) Empty.elim _ _ y r
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · apply exists_congr; intro x
      exact evalForm_faf_mem mem (x :> y :> ![r, R]) Empty.elim _ _ (kpairSet hZFC x y) R
        (fun k => by
          rw [evalForm_nestFormulaeFunc_unique mem k (x :> y :> ![r, R]) Empty.elim kpair.dfn _ ![x, y]]
          · exact eval_kpair_dfn hZFC k x y
          · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
        (fun _ => evalForm_op_eq mem _ _ _ _)
  change (∀ y, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext hZFC
    intro y
    exact (h y).trans (mem_rangeSet hZFC R y).symm
  · rintro rfl y
    exact mem_rangeSet hZFC R y

private def IsFuncModel (hZFC : ModelsZFC M mem) (f X Y : M) : Prop :=
  (∀ p, mem p f → mem p (prodSet hZFC X Y)) ∧
  (∀ x, mem x X → ∃! y, mem (kpairSet hZFC x y) f)

private lemma exists_functionSet (hZFC : ModelsZFC M mem) (Y X : M) :
    ∃ F : M, ∀ f, mem f F ↔ IsFuncModel hZFC f X Y := by
  let φ : SetTheorySemiproposition 1 :=
    “f. ∀ x ∈ &0, ∃! y, ∃ p, !(Rewriting.emb kpair.dfn) p x y ∧ p ∈ f”
  obtain ⟨F, hF⟩ := zfc_sep hZFC φ (fun _ => X) (powerSet hZFC (prodSet hZFC X Y))
  refine ⟨F, fun f => (hF f).trans ?_⟩
  rw [mem_powerSet hZFC]
  apply and_congr_right; intro _
  dsimp only [φ]
  rw [evalForm_ballMem]
  apply forall_congr'; intro x
  apply imp_congr Iff.rfl
  rw [evalForm_existsUnique]
  apply existsUnique_congr
  intro y
  change (∃ p, evalForm Eq mem (p :> y :> x :> ![f]) (fun _ => X) _ ∧
    evalForm Eq mem (p :> y :> x :> ![f]) (fun _ => X) _) ↔ _
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [evalForm_subst, evalForm_emb] at hp
    rw [evalForm_op_mem] at hpf
    have hb : (fun i : Fin 3 => evalTerm (p :> y :> x :> ![f]) (fun _ : ℕ => X)
        (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> #2 :> #1 :> ![]) i)) =
        ![p, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb] at hp
    exact (eval_kpair_dfn hZFC p x y).mp hp ▸ hpf
  · intro hxy
    refine ⟨kpairSet hZFC x y, ?_, ?_⟩
    · rw [evalForm_subst, evalForm_emb]
      have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC x y :> y :> x :> ![f]) (fun _ : ℕ => X)
          (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> #2 :> #1 :> ![]) i)) =
          ![kpairSet hZFC x y, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb]; exact (eval_kpair_dfn hZFC _ x y).mpr rfl
    · rw [evalForm_op_mem]; exact hxy

private noncomputable def functionSet (hZFC : ModelsZFC M mem) (Y X : M) : M :=
  (exists_functionSet hZFC Y X).choose

private lemma mem_functionSet (hZFC : ModelsZFC M mem) (Y X f : M) :
    mem f (functionSet hZFC Y X) ↔ IsFuncModel hZFC f X Y :=
  (exists_functionSet hZFC Y X).choose_spec f

private lemma eval_function_dfn (hZFC : ModelsZFC M mem) (F Y X : M) :
    evalForm Eq mem ![F, Y, X] Empty.elim function.dfn ↔ F = functionSet hZFC Y X := by
  unfold function.dfn
  have hiff : ∀ f, evalForm Eq mem (f :> ![F, Y, X]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       (isSubsetOf.nestFormulae ![“#0 = #1”, prod.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #3”]] ⋏
        (∀¹ (“#0 = #4” 🡒 Semiformula.ballMem #0 (∃¹!
          (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #2”, “#0 = #1”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”)))))))) ↔
      (mem f F ↔ IsFuncModel hZFC f X Y) := by
    intro f
    rw [evalForm_iff]
    refine iff_congr ?_ (and_congr ?_ ?_)
    · exact evalForm_faf_mem mem (f :> ![F, Y, X]) Empty.elim _ _ f F
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · rw [evalForm_nestFormulae_unique mem (f :> ![F, Y, X]) Empty.elim isSubsetOf _ ![f, prodSet hZFC X Y]]
      · unfold isSubsetOf
        rw [evalForm_ballMem]
        apply forall_congr'; intro p
        exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)
      · intro i a; fin_cases i
        · exact evalForm_op_eq mem _ _ _ _
        · change evalForm Eq mem (a :> f :> ![F, Y, X]) Empty.elim
            (prod.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #3”]) ↔ a = prodSet hZFC X Y
          rw [evalForm_nestFormulaeFunc_unique mem a (f :> ![F, Y, X]) Empty.elim prod.dfn _ ![X, Y]]
          · exact eval_prod_dfn hZFC a X Y
          · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _
    · rw [evalForm_faf_ball mem (f :> ![F, Y, X]) Empty.elim _ _ X (fun _ => evalForm_op_eq mem _ _ _ _)]
      apply forall_congr'; intro x
      apply imp_congr Iff.rfl
      rw [evalForm_existsUnique]
      apply existsUnique_congr; intro y
      exact evalForm_faf_mem mem (y :> x :> X :> f :> ![F, Y, X]) Empty.elim _ _ (kpairSet hZFC x y) f
        (fun k => by
          rw [evalForm_nestFormulaeFunc_unique mem k (y :> x :> X :> f :> ![F, Y, X]) Empty.elim kpair.dfn _ ![x, y]]
          · exact eval_kpair_dfn hZFC k x y
          · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
        (fun _ => evalForm_op_eq mem _ _ _ _)
  change (∀ f, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext hZFC
    intro f
    exact (h f).trans (mem_functionSet hZFC Y X f).symm
  · rintro rfl f
    exact mem_functionSet hZFC Y X f

private lemma eval_IsFunction_dfn (hZFC : ModelsZFC M mem) (f : M) :
    evalForm Eq mem ![f] Empty.elim IsFunction.dfn ↔ ∃ X Y, IsFuncModel hZFC f X Y := by
  unfold IsFunction.dfn
  apply exists_congr; intro X
  apply exists_congr; intro Y
  refine (evalForm_faf_mem mem (Y :> X :> ![f]) Empty.elim _ _ f (functionSet hZFC Y X)
    (fun _ => evalForm_op_eq mem _ _ _ _) (fun F => by
      rw [evalForm_nestFormulaeFunc_unique mem F (f :> Y :> X :> ![f]) Empty.elim function.dfn _ ![Y, X]]
      · exact eval_function_dfn hZFC F Y X
      · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)).trans ?_
  exact mem_functionSet hZFC Y X f

private lemma exists_valueSet (hZFC : ModelsZFC M mem) (f x : M) :
    ∃ v : M, ∀ z, mem z v ↔
      mem z (sUnionSet hZFC (rangeSet hZFC f)) ∧ ∃ y, mem z y ∧ mem (kpairSet hZFC x y) f := by
  let φ : SetTheorySemiproposition 1 :=
    “z. ∃ y, z ∈ y ∧ ∃ p, !(Rewriting.emb kpair.dfn) p &0 y ∧ p ∈ &1”
  obtain ⟨v, hv⟩ := zfc_sep hZFC φ (fun k => if k = 0 then x else f)
    (sUnionSet hZFC (rangeSet hZFC f))
  refine ⟨v, fun z => (hv z).trans (and_congr_right fun _ => ?_)⟩
  dsimp only [φ]
  apply exists_congr; intro y
  refine and_congr (evalForm_op_mem mem _ _ _ _) ?_
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [evalForm_subst, evalForm_emb] at hp
    rw [evalForm_op_mem] at hpf
    have hb : (fun i : Fin 3 => evalTerm (p :> y :> ![z]) (fun k => if k = 0 then x else f) ((#0 :> &0 :> #1 :> ![]) i)) =
        ![p, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb] at hp
    exact (eval_kpair_dfn hZFC p x y).mp hp ▸ hpf
  · intro hxy
    refine ⟨kpairSet hZFC x y, ?_, ?_⟩
    · rw [evalForm_subst, evalForm_emb]
      have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC x y :> y :> ![z]) (fun k => if k = 0 then x else f) ((#0 :> &0 :> #1 :> ![]) i)) =
          ![kpairSet hZFC x y, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb]; exact (eval_kpair_dfn hZFC _ x y).mpr rfl
    · rw [evalForm_op_mem]; exact hxy

private noncomputable def valueSet (hZFC : ModelsZFC M mem) (f x : M) : M :=
  (exists_valueSet hZFC f x).choose

private lemma mem_valueSet (hZFC : ModelsZFC M mem) (f x z : M) :
    mem z (valueSet hZFC f x) ↔
      mem z (sUnionSet hZFC (rangeSet hZFC f)) ∧ ∃ y, mem z y ∧ mem (kpairSet hZFC x y) f :=
  (exists_valueSet hZFC f x).choose_spec z

private lemma valueSet_eq_of_unique (hZFC : ModelsZFC M mem) {f x y : M}
    (hxy : mem (kpairSet hZFC x y) f) (huniq : ∀ y', mem (kpairSet hZFC x y') f → y' = y) :
    valueSet hZFC f x = y := by
  apply zfc_ext hZFC
  intro z
  rw [mem_valueSet hZFC]
  constructor
  · rintro ⟨_, y', hzy', hxy'⟩
    rwa [huniq y' hxy'] at hzy'
  · intro hzy
    refine ⟨?_, y, hzy, hxy⟩
    rw [mem_sUnionSet hZFC]
    exact ⟨y, (mem_rangeSet hZFC f y).mpr ⟨x, hxy⟩, hzy⟩

private lemma valueSet_mem_codomain (hZFC : ModelsZFC M mem) {f X Y x : M}
    (hf : IsFuncModel hZFC f X Y) (hx : mem x X) :
    mem (valueSet hZFC f x) Y ∧ mem (kpairSet hZFC x (valueSet hZFC f x)) f := by
  obtain ⟨y, hy, huniq⟩ := hf.2 x hx
  have hv : valueSet hZFC f x = y := valueSet_eq_of_unique hZFC hy huniq
  rw [hv]
  obtain ⟨x', _, y', hy'Y, hEq⟩ := (mem_prodSet hZFC X Y _).mp (hf.1 _ hy)
  have ⟨_, hyEq⟩ := kpairSet_inj hZFC hEq
  exact ⟨hyEq ▸ hy'Y, hy⟩

private lemma eval_value_dfn (hZFC : ModelsZFC M mem) (v f x : M) :
    evalForm Eq mem ![v, f, x] Empty.elim value.dfn ↔ v = valueSet hZFC f x := by
  unfold value.dfn
  have hiff : ∀ z, evalForm Eq mem (z :> ![v, f, x]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       ((∀¹ (“#0 = #1” 🡒 ∀¹ ((sUnion.dfn.nestFormulaeFunc ![range.dfn.nestFormulaeFunc ![“#0 = #4”]]) 🡒 “#1 ∈ #0”))) ⋏
        (∃¹ ((∀¹ (“#0 = #2” 🡒 ∀¹ (“#0 = #2” 🡒 “#1 ∈ #0”))) ⋏
             (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #5”, “#0 = #1”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”))))))) ↔
      (mem z v ↔ mem z (sUnionSet hZFC (rangeSet hZFC f)) ∧ ∃ y, mem z y ∧ mem (kpairSet hZFC x y) f) := by
    intro z
    rw [evalForm_iff]
    refine iff_congr ?_ (and_congr ?_ ?_)
    · exact evalForm_faf_mem mem (z :> ![v, f, x]) Empty.elim _ _ z v
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · exact evalForm_faf_mem mem (z :> ![v, f, x]) Empty.elim _ _ z (sUnionSet hZFC (rangeSet hZFC f))
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun u => by
          rw [evalForm_nestFormulaeFunc_unique mem u (z :> z :> ![v, f, x]) Empty.elim sUnion.dfn _ ![rangeSet hZFC f]]
          · exact eval_sUnion_dfn hZFC u (rangeSet hZFC f)
          · intro i r; fin_cases i
            change evalForm Eq mem (r :> z :> z :> ![v, f, x]) Empty.elim
              (range.dfn.nestFormulaeFunc ![“#0 = #4”]) ↔ r = rangeSet hZFC f
            rw [evalForm_nestFormulaeFunc_unique mem r (z :> z :> ![v, f, x]) Empty.elim range.dfn _ ![f]]
            · exact eval_range_dfn hZFC r f
            · intro j b; fin_cases j; exact evalForm_op_eq mem _ _ _ _)
    · apply exists_congr; intro y
      refine and_congr ?_ ?_
      · exact evalForm_faf_mem mem (y :> z :> ![v, f, x]) Empty.elim _ _ z y
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
      · exact evalForm_faf_mem mem (y :> z :> ![v, f, x]) Empty.elim _ _ (kpairSet hZFC x y) f
          (fun k => by
            rw [evalForm_nestFormulaeFunc_unique mem k (y :> z :> ![v, f, x]) Empty.elim kpair.dfn _ ![x, y]]
            · exact eval_kpair_dfn hZFC k x y
            · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
          (fun _ => evalForm_op_eq mem _ _ _ _)
  change (∀ z, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    exact (h z).trans (mem_valueSet hZFC f x z).symm
  · rintro rfl z
    exact mem_valueSet hZFC f x z

-- Numerals in `(M, mem)`
private noncomputable def numeralSet (hZFC : ModelsZFC M mem) : ℕ → M
  | 0 => emptySet hZFC
  | k + 1 => succSet hZFC (numeralSet hZFC k)

private lemma eval_numeral (hZFC : ModelsZFC M mem) :
    ∀ (k : ℕ) (x : M), evalForm Eq mem ![x] Empty.elim (numeral k) ↔ x = numeralSet hZFC k
  | 0, x => eq_emptySet_iff hZFC x
  | k + 1, x => by
    unfold numeral
    rw [evalForm_nestFormulaeFunc_unique mem x ![] Empty.elim succ.dfn _ ![numeralSet hZFC k]]
    · exact eval_succ_dfn hZFC x (numeralSet hZFC k)
    · intro i a; fin_cases i
      exact eval_numeral hZFC k a

private lemma numeralSet_mem_ω (hZFC : ModelsZFC M mem) :
    ∀ k : ℕ, mem (numeralSet hZFC k) (ωSet hZFC)
  | 0 => emptySet_mem_ω hZFC
  | k + 1 => succSet_mem_ω hZFC (numeralSet_mem_ω hZFC k)

private lemma mem_numeralSet_iff (hZFC : ModelsZFC M mem) :
    ∀ (k : ℕ) (x : M), mem x (numeralSet hZFC k) ↔ ∃ j < k, x = numeralSet hZFC j
  | 0, x => by
    simp only [numeralSet, not_mem_emptySet, Nat.not_lt_zero, false_and, exists_false]
  | k + 1, x => by
    simp only [numeralSet, mem_succSet, mem_numeralSet_iff hZFC k]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl rfl

private lemma numeralSet_inj (hZFC : ModelsZFC M mem) :
    ∀ {j k : ℕ}, numeralSet hZFC j = numeralSet hZFC k → j = k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (succSet_ne_emptySet hZFC _ h.symm).elim
  | _ + 1, 0, h => (succSet_ne_emptySet hZFC _ h).elim
  | _ + 1, _ + 1, h => congrArg Nat.succ (numeralSet_inj hZFC (succSet_inj hZFC h))

-- ## Layer 4: Interpreting `Constant14` definitions inside `(M, mem) ⊧ 𝗭𝗙𝗖`

private noncomputable def integersSet (hZFC : ModelsZFC M mem) : M :=
  prodSet hZFC (numeralSet hZFC 2) (ωSet hZFC)

private lemma eval_integers (hZFC : ModelsZFC M mem) (Z : M) :
    evalForm Eq mem ![Z] Empty.elim integers ↔ Z = integersSet hZFC := by
  unfold integers
  exact evalForm_faf_eq mem ![Z] Empty.elim _ _ Z (integersSet hZFC)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun p => by
      rw [evalForm_nestFormulaeFunc_unique mem p (Z :> ![Z]) Empty.elim prod.dfn _
        ![numeralSet hZFC 2, ωSet hZFC]]
      · exact eval_prod_dfn hZFC p (numeralSet hZFC 2) (ωSet hZFC)
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            ((numeral 2).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC 2
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim (numeral 2) _ ![]]
          · exact eval_numeral hZFC 2 a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            (isω.nestFormulaeFunc ![]) ↔ a = ωSet hZFC
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim isω _ ![]]
          · exact eval_isω hZFC a
          · intro j; exact j.elim0)

private lemma mem_integersSet_iff (hZFC : ModelsZFC M mem) (z : M) :
    mem z (integersSet hZFC) ↔
      ∃ k, mem k (ωSet hZFC) ∧
        (z = kpairSet hZFC (numeralSet hZFC 0) k ∨ z = kpairSet hZFC (numeralSet hZFC 1) k) := by
  unfold integersSet
  rw [mem_prodSet hZFC]
  constructor
  · rintro ⟨s, hs, k, hk, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (mem_numeralSet_iff hZFC 2 s).mp hs
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact ⟨numeralSet hZFC 0, (mem_numeralSet_iff hZFC 2 _).mpr ⟨0, by omega, rfl⟩, k, hk, rfl⟩
    · exact ⟨numeralSet hZFC 1, (mem_numeralSet_iff hZFC 2 _).mpr ⟨1, by omega, rfl⟩, k, hk, rfl⟩

private noncomputable def integerZeroSet (hZFC : ModelsZFC M mem) : M :=
  kpairSet hZFC (numeralSet hZFC 0) (numeralSet hZFC 0)

private lemma integerZeroSet_mem (hZFC : ModelsZFC M mem) :
    mem (integerZeroSet hZFC) (integersSet hZFC) :=
  (mem_integersSet_iff hZFC _).mpr ⟨numeralSet hZFC 0, numeralSet_mem_ω hZFC 0, Or.inl rfl⟩

private lemma eval_integerZero (hZFC : ModelsZFC M mem) (z : M) :
    evalForm Eq mem ![z] Empty.elim integerZero ↔ z = integerZeroSet hZFC := by
  unfold integerZero
  exact evalForm_faf_eq mem ![z] Empty.elim _ _ z (integerZeroSet hZFC)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun k => by
      rw [evalForm_nestFormulaeFunc_unique mem k (z :> ![z]) Empty.elim kpair.dfn _
        ![numeralSet hZFC 0, numeralSet hZFC 0]]
      · exact eval_kpair_dfn hZFC k (numeralSet hZFC 0) (numeralSet hZFC 0)
      · intro i a; fin_cases i <;>
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            ((numeral 0).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC 0
          rw [evalForm_nestFormulaeFunc_unique mem a (z :> ![z]) Empty.elim (numeral 0) _ ![]]
          · exact eval_numeral hZFC 0 a
          · intro j; exact j.elim0)

private noncomputable def configSetVal (hZFC : ModelsZFC M mem) (n : ℕ) : M :=
  prodSet hZFC (numeralSet hZFC n)
    (prodSet hZFC (integersSet hZFC) (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)))

private lemma eval_configSet (hZFC : ModelsZFC M mem) (n : ℕ) (Z : M) :
    evalForm Eq mem ![Z] Empty.elim (configSet n) ↔ Z = configSetVal hZFC n := by
  unfold configSet
  exact evalForm_faf_eq mem ![Z] Empty.elim _ _ Z (configSetVal hZFC n)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun p => by
      rw [evalForm_nestFormulaeFunc_unique mem p (Z :> ![Z]) Empty.elim prod.dfn _
        ![numeralSet hZFC n,
          prodSet hZFC (integersSet hZFC) (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC))]]
      · exact eval_prod_dfn hZFC p _ _
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            ((numeral n).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC n
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim (numeral n) _ ![]]
          · exact eval_numeral hZFC n a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            (prod.dfn.nestFormulaeFunc ![integers.nestFormulaeFunc ![],
              function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]]) ↔ _
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim prod.dfn _
            ![integersSet hZFC, functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)]]
          · exact eval_prod_dfn hZFC a _ _
          · intro j b; fin_cases j
            · change evalForm Eq mem (b :> Z :> ![Z]) Empty.elim
                (integers.nestFormulaeFunc ![]) ↔ b = integersSet hZFC
              rw [evalForm_nestFormulaeFunc_unique mem b (Z :> ![Z]) Empty.elim integers _ ![]]
              · exact eval_integers hZFC b
              · intro l; exact l.elim0
            · change evalForm Eq mem (b :> Z :> ![Z]) Empty.elim
                (function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem b (Z :> ![Z]) Empty.elim function.dfn _
                ![numeralSet hZFC 2, integersSet hZFC]]
              · exact eval_function_dfn hZFC b _ _
              · intro l c; fin_cases l
                · change evalForm Eq mem (c :> Z :> ![Z]) Empty.elim
                    ((numeral 2).nestFormulaeFunc ![]) ↔ c = numeralSet hZFC 2
                  rw [evalForm_nestFormulaeFunc_unique mem c (Z :> ![Z]) Empty.elim (numeral 2) _ ![]]
                  · exact eval_numeral hZFC 2 c
                  · intro r; exact r.elim0
                · change evalForm Eq mem (c :> Z :> ![Z]) Empty.elim
                    (integers.nestFormulaeFunc ![]) ↔ c = integersSet hZFC
                  rw [evalForm_nestFormulaeFunc_unique mem c (Z :> ![Z]) Empty.elim integers _ ![]]
                  · exact eval_integers hZFC c
                  · intro r; exact r.elim0)

-- Integer successor and predecessor
private noncomputable def integerSuccSet (hZFC : ModelsZFC M mem) (z : M) : M := by
  classical
  exact if hz : mem z (integersSet hZFC) then
    if pi1Set hZFC z = numeralSet hZFC 0 then
      kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC (pi2Set hZFC z))
    else if h0 : pi2Set hZFC z = numeralSet hZFC 0 then
      integerZeroSet hZFC
    else
      if hu : ∃ u, mem u (ωSet hZFC) ∧ pi2Set hZFC z = succSet hZFC u then
        kpairSet hZFC (numeralSet hZFC 1) hu.choose
      else integerZeroSet hZFC
  else integerZeroSet hZFC

private lemma integerSuccSet_zero (hZFC : ModelsZFC M mem) {k : M} (hk : mem k (ωSet hZFC)) :
    integerSuccSet hZFC (kpairSet hZFC (numeralSet hZFC 0) k) =
      kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC k) := by
  classical
  have hz : mem (kpairSet hZFC (numeralSet hZFC 0) k) (integersSet hZFC) :=
    (mem_integersSet_iff hZFC _).mpr ⟨k, hk, Or.inl rfl⟩
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]

private lemma integerSuccSet_one_zero (hZFC : ModelsZFC M mem) :
    integerSuccSet hZFC (kpairSet hZFC (numeralSet hZFC 1) (numeralSet hZFC 0)) =
      integerZeroSet hZFC := by
  classical
  have hz : mem (kpairSet hZFC (numeralSet hZFC 1) (numeralSet hZFC 0)) (integersSet hZFC) :=
    (mem_integersSet_iff hZFC _).mpr ⟨numeralSet hZFC 0, numeralSet_mem_ω hZFC 0, Or.inr rfl⟩
  have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
    have := numeralSet_inj hZFC h; omega
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_neg h10, pi2Set_kpair, dif_pos rfl]

private lemma integerSuccSet_one_succ (hZFC : ModelsZFC M mem) {u : M} (hu : mem u (ωSet hZFC)) :
    integerSuccSet hZFC (kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC u)) =
      kpairSet hZFC (numeralSet hZFC 1) u := by
  classical
  have hz : mem (kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC u)) (integersSet hZFC) :=
    (mem_integersSet_iff hZFC _).mpr ⟨succSet hZFC u, succSet_mem_ω hZFC hu, Or.inr rfl⟩
  have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
    have := numeralSet_inj hZFC h; omega
  have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
  have hex : ∃ w, mem w (ωSet hZFC) ∧ pi2Set hZFC (kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC u)) =
      succSet hZFC w := ⟨u, hu, pi2Set_kpair hZFC _ _⟩
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_neg h10, dif_neg (by rw [pi2Set_kpair]; exact hs0), dif_pos hex]
  have hspec : succSet hZFC u = succSet hZFC hex.choose :=
    (pi2Set_kpair hZFC _ _).symm.trans hex.choose_spec.2
  rw [succSet_inj hZFC hspec.symm]

private lemma integerSuccSet_mem (hZFC : ModelsZFC M mem) (z : M) :
    mem (integerSuccSet hZFC z) (integersSet hZFC) := by
  by_cases hz : mem z (integersSet hZFC)
  · obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
    · rw [integerSuccSet_zero hZFC hk]
      exact (mem_integersSet_iff hZFC _).mpr ⟨succSet hZFC k, succSet_mem_ω hZFC hk, Or.inl rfl⟩
    · rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
      · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC]
        exact integerZeroSet_mem hZFC
      · rw [integerSuccSet_one_succ hZFC hu]
        exact (mem_integersSet_iff hZFC _).mpr ⟨u, hu, Or.inr rfl⟩
  · classical
    unfold integerSuccSet
    rw [dif_neg hz]
    exact integerZeroSet_mem hZFC

private lemma eval_integerSucc_dfn (hZFC : ModelsZFC M mem) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim integerSucc.dfn ↔ z' = integerSuccSet hZFC z := by
  unfold integerSucc.dfn
  -- Helper for evaluating subexpressions in `b = ![z', z]`
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (m : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral m).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC m := fun m {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral m) _ ![]]
    · exact eval_numeral hZFC m x
    · intro j; exact j.elim0
  have hiz : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integerZero.nestFormulaeFunc ![]) ↔
      x = integerZeroSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integerZero _ ![]]
    · exact eval_integerZero hZFC x
    · intro j; exact j.elim0
  have hω : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (isω.nestFormulaeFunc ![]) ↔
      x = ωSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim isω _ ![]]
    · exact eval_isω hZFC x
    · intro j; exact j.elim0
  have hpi1 : ∀ {k} (b : Fin k → M) (j : Fin k) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₁.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi1Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₁.dfn _ ![b j]]
    · exact eval_pi1_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  have hpi2 : ∀ {k} (b : Fin k → M) (j : Fin k) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi2Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₂.dfn _ ![b j]]
    · exact eval_pi2_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  -- Evaluate the two branches of `integerSucc.dfn`
  trans ((mem z (integersSet hZFC) ∧
      ((pi1Set hZFC z = numeralSet hZFC 0 ∧
        z' = kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC (pi2Set hZFC z))) ∨
       (pi1Set hZFC z = numeralSet hZFC 1 ∧
        ((pi2Set hZFC z = numeralSet hZFC 0 ∧ z' = integerZeroSet hZFC) ∨
         ∃ n, mem n (ωSet hZFC) ∧ pi2Set hZFC z = succSet hZFC n ∧
           z' = kpairSet hZFC (numeralSet hZFC 1) n)))) ∨
      (¬ mem z (integersSet hZFC) ∧ z' = integerZeroSet hZFC))
  · refine or_congr ?_ ?_
    · refine and_congr ?_ (or_congr (and_congr ?_ ?_) (and_congr ?_ (or_congr (and_congr ?_ ?_) ?_)))
      · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ (pi1Set hZFC z) (numeralSet hZFC 0)
          (fun x => hpi1 ![z', z] 1 x) (fun x => hnum 0 _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z'
          (kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC (pi2Set hZFC z)))
          (fun _ => evalForm_op_eq mem _ _ _ _)
          (fun k => by
            rw [evalForm_nestFormulaeFunc_unique mem k (z' :> ![z', z]) Empty.elim kpair.dfn _
              ![numeralSet hZFC 0, succSet hZFC (pi2Set hZFC z)]]
            · exact eval_kpair_dfn hZFC k _ _
            · intro i a; fin_cases i
              · exact hnum 0 (z' :> ![z', z]) a
              · change evalForm Eq mem (a :> z' :> ![z', z]) Empty.elim
                  (succ.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #3”]]) ↔ _
                rw [evalForm_nestFormulaeFunc_unique mem a (z' :> ![z', z]) Empty.elim succ.dfn _ ![pi2Set hZFC z]]
                · exact eval_succ_dfn hZFC a _
                · intro l c; fin_cases l; exact hpi2 (z' :> ![z', z]) 2 c)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ (pi1Set hZFC z) (numeralSet hZFC 1)
          (fun x => hpi1 ![z', z] 1 x) (fun x => hnum 1 _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ (pi2Set hZFC z) (numeralSet hZFC 0)
          (fun x => hpi2 ![z', z] 1 x) (fun x => hnum 0 _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hiz _ x)
      · rw [evalForm_faf_bexs mem ![z', z] Empty.elim _ _ (ωSet hZFC) (fun x => hω _ x)]
        apply exists_congr; intro n
        apply and_congr_right; intro _
        refine and_congr ?_ ?_
        · exact evalForm_faf_eq mem (n :> ωSet hZFC :> ![z', z]) Empty.elim _ _ (pi2Set hZFC z) (succSet hZFC n)
            (fun x => hpi2 (n :> ωSet hZFC :> ![z', z]) 3 x)
            (fun x => by
              rw [evalForm_nestFormulaeFunc_unique mem x (pi2Set hZFC z :> n :> ωSet hZFC :> ![z', z])
                Empty.elim succ.dfn _ ![n]]
              · exact eval_succ_dfn hZFC x n
              · intro l c; fin_cases l; exact evalForm_op_eq mem _ _ _ _)
        · exact evalForm_faf_eq mem (n :> ωSet hZFC :> ![z', z]) Empty.elim _ _ z'
            (kpairSet hZFC (numeralSet hZFC 1) n)
            (fun _ => evalForm_op_eq mem _ _ _ _)
            (fun k => by
              rw [evalForm_nestFormulaeFunc_unique mem k (z' :> n :> ωSet hZFC :> ![z', z]) Empty.elim kpair.dfn _
                ![numeralSet hZFC 1, n]]
              · exact eval_kpair_dfn hZFC k _ _
              · intro i a; fin_cases i
                · exact hnum 1 (z' :> n :> ωSet hZFC :> ![z', z]) a
                · exact evalForm_op_eq mem _ _ _ _)
    · refine and_congr ?_ ?_
      · exact evalForm_faf_not_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hiz _ x)
  · by_cases hz : mem z (integersSet hZFC)
    · simp only [hz, true_and, not_true_eq_false, false_and, or_false]
      obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
      · rw [pi1Set_kpair, pi2Set_kpair, integerSuccSet_zero hZFC hk]
        have h01 : numeralSet hZFC 0 ≠ numeralSet hZFC 1 := fun h => by
          have := numeralSet_inj hZFC h; omega
        simp [h01]
      · rw [pi1Set_kpair, pi2Set_kpair]
        have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
          have := numeralSet_inj hZFC h; omega
        simp only [h10, false_and, false_or, true_and]
        rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
        · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC]
          constructor
          · rintro (⟨_, h⟩ | ⟨n, _, h0, _⟩)
            · exact h
            · exact (succSet_ne_emptySet hZFC n h0.symm).elim
          · intro h; exact Or.inl ⟨rfl, h⟩
        · rw [integerSuccSet_one_succ hZFC hu]
          have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
          simp only [hs0, false_and, false_or]
          constructor
          · rintro ⟨n, _, hn, h⟩
            rw [← succSet_inj hZFC hn] at h
            exact h
          · intro h; exact ⟨u, hu, rfl, h⟩
    · classical
      simp only [hz, false_and, not_false_eq_true, true_and, false_or]
      unfold integerSuccSet
      rw [dif_neg hz]

private noncomputable def integerPredSet (hZFC : ModelsZFC M mem) (z : M) : M := by
  classical
  exact if hz : mem z (integersSet hZFC) then
    if pi1Set hZFC z = numeralSet hZFC 1 then
      kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC (pi2Set hZFC z))
    else if pi2Set hZFC z = numeralSet hZFC 0 then
      kpairSet hZFC (numeralSet hZFC 1) (numeralSet hZFC 0)
    else if hu : ∃ u, mem u (ωSet hZFC) ∧ pi2Set hZFC z = succSet hZFC u then
      kpairSet hZFC (numeralSet hZFC 0) hu.choose
    else integerZeroSet hZFC
  else integerZeroSet hZFC

private lemma integerPredSet_mem (hZFC : ModelsZFC M mem) (z : M) :
    mem (integerPredSet hZFC z) (integersSet hZFC) := by
  classical
  by_cases hz : mem z (integersSet hZFC)
  · obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
    · have h01 : numeralSet hZFC 0 ≠ numeralSet hZFC 1 := fun h => by
        have := numeralSet_inj hZFC h; omega
      unfold integerPredSet
      rw [dif_pos hz, pi1Set_kpair, if_neg h01, pi2Set_kpair]
      rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
      · have h0 : emptySet hZFC = numeralSet hZFC 0 := rfl
        rw [if_pos h0]
        exact (mem_integersSet_iff hZFC _).mpr ⟨numeralSet hZFC 0, numeralSet_mem_ω hZFC 0, Or.inr rfl⟩
      · have hex : ∃ w, mem w (ωSet hZFC) ∧ succSet hZFC u = succSet hZFC w := ⟨u, hu, rfl⟩
        have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
        rw [if_neg hs0, dif_pos hex]
        exact (mem_integersSet_iff hZFC _).mpr ⟨hex.choose, hex.choose_spec.1, Or.inl rfl⟩
    · unfold integerPredSet
      rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]
      exact (mem_integersSet_iff hZFC _).mpr ⟨succSet hZFC k, succSet_mem_ω hZFC hk, Or.inr rfl⟩
  · unfold integerPredSet
    rw [dif_neg hz]
    exact integerZeroSet_mem hZFC

private lemma integerSuccSet_integerPredSet (hZFC : ModelsZFC M mem) {z : M}
    (hz : mem z (integersSet hZFC)) :
    integerSuccSet hZFC (integerPredSet hZFC z) = z := by
  classical
  obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
  · have h01 : numeralSet hZFC 0 ≠ numeralSet hZFC 1 := fun h => by
      have := numeralSet_inj hZFC h; omega
    unfold integerPredSet
    rw [dif_pos hz, pi1Set_kpair, if_neg h01, pi2Set_kpair]
    rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
    · have h0 : emptySet hZFC = numeralSet hZFC 0 := rfl
      rw [if_pos h0]
      exact integerSuccSet_one_zero hZFC
    · have hex : ∃ w, mem w (ωSet hZFC) ∧ succSet hZFC u = succSet hZFC w := ⟨u, hu, rfl⟩
      have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
      rw [if_neg hs0, dif_pos hex]
      rw [integerSuccSet_zero hZFC hex.choose_spec.1, ← hex.choose_spec.2]
  · unfold integerPredSet
    rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]
    exact integerSuccSet_one_succ hZFC hk

private lemma integerSuccSet_inj (hZFC : ModelsZFC M mem) {a b : M}
    (ha : mem a (integersSet hZFC)) (hb : mem b (integersSet hZFC))
    (hab : integerSuccSet hZFC a = integerSuccSet hZFC b) : a = b := by
  have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
    have := numeralSet_inj hZFC h; omega
  obtain ⟨ka, hka, rfl | rfl⟩ := (mem_integersSet_iff hZFC a).mp ha <;>
  obtain ⟨kb, hkb, rfl | rfl⟩ := (mem_integersSet_iff hZFC b).mp hb
  · rw [integerSuccSet_zero hZFC hka, integerSuccSet_zero hZFC hkb] at hab
    rw [succSet_inj hZFC (kpairSet_inj hZFC hab).2]
  · rw [integerSuccSet_zero hZFC hka] at hab
    rcases ω_zero_or_succ hZFC hkb with rfl | ⟨u, hu, rfl⟩
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC] at hab
      exact (succSet_ne_emptySet hZFC ka (kpairSet_inj hZFC hab).2).elim
    · rw [integerSuccSet_one_succ hZFC hu] at hab
      exact (h10 (kpairSet_inj hZFC hab).1.symm).elim
  · rw [integerSuccSet_zero hZFC hkb] at hab
    rcases ω_zero_or_succ hZFC hka with rfl | ⟨u, hu, rfl⟩
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC] at hab
      exact (succSet_ne_emptySet hZFC kb (kpairSet_inj hZFC hab).2.symm).elim
    · rw [integerSuccSet_one_succ hZFC hu] at hab
      exact (h10 (kpairSet_inj hZFC hab).1).elim
  · rcases ω_zero_or_succ hZFC hka with rfl | ⟨ua, hua, rfl⟩ <;>
    rcases ω_zero_or_succ hZFC hkb with rfl | ⟨ub, hub, rfl⟩
    · rfl
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC,
        integerSuccSet_one_succ hZFC hub] at hab
      exact (h10 (kpairSet_inj hZFC hab).1.symm).elim
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC,
        integerSuccSet_one_succ hZFC hua] at hab
      exact (h10 (kpairSet_inj hZFC hab).1).elim
    · rw [integerSuccSet_one_succ hZFC hua, integerSuccSet_one_succ hZFC hub] at hab
      rw [(kpairSet_inj hZFC hab).2]

private lemma eval_integerPred_dfn (hZFC : ModelsZFC M mem) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim integerPred.dfn ↔ z' = integerPredSet hZFC z := by
  unfold integerPred.dfn
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hiz : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integerZero.nestFormulaeFunc ![]) ↔
      x = integerZeroSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integerZero _ ![]]
    · exact eval_integerZero hZFC x
    · intro j; exact j.elim0
  trans ((mem z (integersSet hZFC) ∧ mem z' (integersSet hZFC) ∧ z = integerSuccSet hZFC z') ∨
      (¬ mem z (integersSet hZFC) ∧ z' = integerZeroSet hZFC))
  · refine or_congr ?_ ?_
    · refine and_congr ?_ (and_congr ?_ ?_)
      · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z' (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · rw [evalForm_nestFormulae_unique mem ![z', z] Empty.elim integerSucc.dfn _ ![z, z']]
        · exact eval_integerSucc_dfn hZFC z z'
        · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _
    · refine and_congr ?_ ?_
      · exact evalForm_faf_not_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hiz _ x)
  · by_cases hz : mem z (integersSet hZFC)
    · simp only [hz, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨hz', heq⟩
        exact integerSuccSet_inj hZFC hz' (integerPredSet_mem hZFC z)
          (heq.symm.trans (integerSuccSet_integerPredSet hZFC hz).symm)
      · rintro rfl
        exact ⟨integerPredSet_mem hZFC z, (integerSuccSet_integerPredSet hZFC hz).symm⟩
    · classical
      simp only [hz, false_and, not_false_eq_true, true_and, false_or]
      unfold integerPredSet
      rw [dif_neg hz]

-- Finite sets and `instructionTable`
private lemma eval_setPair (hZFC : ModelsZFC M mem)
    {φ ψ : SetTheorySemisentence 1} {a b : M}
    (hφ : ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a)
    (hψ : ∀ x, evalForm Eq mem ![x] Empty.elim ψ ↔ x = b)
    (x : M) :
    evalForm Eq mem ![x] Empty.elim (setPair φ ψ) ↔ x = kpairSet hZFC a b := by
  unfold setPair
  rw [evalForm_nestFormulaeFunc_unique mem x ![] Empty.elim kpair.dfn _ ![a, b]]
  · exact eval_kpair_dfn hZFC x a b
  · intro i y; fin_cases i
    · exact hφ y
    · exact hψ y

private lemma eval_setTriple (hZFC : ModelsZFC M mem)
    {φ ψ χ : SetTheorySemisentence 1} {a b c : M}
    (hφ : ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a)
    (hψ : ∀ x, evalForm Eq mem ![x] Empty.elim ψ ↔ x = b)
    (hχ : ∀ x, evalForm Eq mem ![x] Empty.elim χ ↔ x = c)
    (x : M) :
    evalForm Eq mem ![x] Empty.elim (setTriple φ ψ χ) ↔
      x = kpairSet hZFC a (kpairSet hZFC b c) :=
  eval_setPair hZFC hφ (eval_setPair hZFC hψ hχ) x

private noncomputable def finiteSetVal (hZFC : ModelsZFC M mem) : List M → M
  | [] => emptySet hZFC
  | a :: l => insertSet hZFC a (finiteSetVal hZFC l)

private lemma mem_finiteSetVal (hZFC : ModelsZFC M mem) :
    ∀ (l : List M) (z : M), mem z (finiteSetVal hZFC l) ↔ z ∈ l
  | [], z => by simp [finiteSetVal, not_mem_emptySet hZFC]
  | a :: l, z => by
    simp only [finiteSetVal, mem_insertSet hZFC, List.mem_cons, mem_finiteSetVal hZFC l]

private lemma eval_finiteSet (hZFC : ModelsZFC M mem) :
    ∀ (L : List (SetTheorySemisentence 1)) (vals : List M),
      List.Forall₂ (fun φ a => ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a) L vals →
      ∀ x, evalForm Eq mem ![x] Empty.elim (finiteSet L) ↔ x = finiteSetVal hZFC vals
  | [], [], _, x => eq_emptySet_iff hZFC x
  | φ :: L, a :: vals, h, x => by
    cases h with
    | cons ha hL =>
      unfold finiteSet
      rw [evalForm_nestFormulaeFunc_unique mem x ![] Empty.elim insert.dfn _
        ![a, finiteSetVal hZFC vals]]
      · exact eval_insert_dfn hZFC x a (finiteSetVal hZFC vals)
      · intro i y; fin_cases i
        · exact ha y
        · exact eval_finiteSet hZFC L vals hL y

private noncomputable def transitionEntryVal (hZFC : ModelsZFC M mem)
    (q sym q' w d : ℕ) : M :=
  kpairSet hZFC (kpairSet hZFC (numeralSet hZFC q) (numeralSet hZFC sym))
    (kpairSet hZFC (numeralSet hZFC q')
      (kpairSet hZFC (numeralSet hZFC w) (numeralSet hZFC d)))

private lemma eval_transitionEntry (hZFC : ModelsZFC M mem) (q sym q' w d : ℕ) (x : M) :
    evalForm Eq mem ![x] Empty.elim (transitionEntry q sym q' w d) ↔
      x = transitionEntryVal hZFC q sym q' w d :=
  eval_setPair hZFC
    (eval_setPair hZFC (eval_numeral hZFC q) (eval_numeral hZFC sym))
    (eval_setTriple hZFC (eval_numeral hZFC q') (eval_numeral hZFC w) (eval_numeral hZFC d)) x

private noncomputable def transitionEntryVals (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : List M :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let out := transitionCode M_tm q sym
      transitionEntryVal hZFC q.val sym.val out.1 out.2.1 out.2.2).flatten ++
  List.ofFn fun sym : Fin 2 =>
    transitionEntryVal hZFC n sym.val n sym.val (directionCode none)

private noncomputable def instructionTableSet (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : M :=
  finiteSetVal hZFC (transitionEntryVals hZFC M_tm)

private lemma eval_instructionTable (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (x : M) :
    evalForm Eq mem ![x] Empty.elim (instructionTable M_tm) ↔
      x = instructionTableSet hZFC M_tm := by
  unfold instructionTable instructionTableSet
  apply eval_finiteSet hZFC
  unfold transitionEntries transitionEntryVals
  have hApp : ∀ {α β} {R : α → β → Prop} {l₁ l₂ r₁ r₂},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) :=
    fun h1 h2 => by induction h1 with | nil => exact h2 | cons ha _ ih => exact .cons ha ih
  have hFlat : ∀ {α β} {R : α → β → Prop} {ll₁ ll₂},
      List.Forall₂ (List.Forall₂ R) ll₁ ll₂ → List.Forall₂ R ll₁.flatten ll₂.flatten :=
    fun h => by induction h with | nil => exact .nil | cons ha _ ih => exact hApp ha ih
  apply hApp
  · apply hFlat
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i hi₁ hi₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj₁ hj₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact eval_transitionEntry hZFC _ _ _ _ _
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj₁ hj₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact eval_transitionEntry hZFC _ _ _ _ _

private lemma transitionCode_bounds {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n))
    (q : Fin n) (s : Fin 2) :
    (transitionCode M_tm q s).1 < n + 1 ∧
    (transitionCode M_tm q s).2.1 < 2 ∧
    (transitionCode M_tm q s).2.2 < 3 := by
  unfold transitionCode
  cases M_tm q s with
  | none => exact ⟨Nat.lt_succ_self n, s.isLt, by simp [directionCode]⟩
  | some p =>
    rcases p with ⟨q', ⟨sym, dir⟩⟩
    refine ⟨?_, sym.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some r => exact Nat.lt_succ_of_lt r.isLt
    · cases dir <;> simp [directionCode]

private lemma valueSet_instructionTable (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n))
    {q s : ℕ} (hq : q < n + 1) (hs : s < 2) :
    ∃ q' < n + 1, ∃ w < 2, ∃ d < 3,
      valueSet hZFC (instructionTableSet hZFC M_tm)
        (kpairSet hZFC (numeralSet hZFC q) (numeralSet hZFC s)) =
      kpairSet hZFC (numeralSet hZFC q')
        (kpairSet hZFC (numeralSet hZFC w) (numeralSet hZFC d)) := by
  have hmem_iff : ∀ k, mem k (instructionTableSet hZFC M_tm) ↔
      (∃ (q₁ : Fin n) (s₁ : Fin 2),
        let out := transitionCode M_tm q₁ s₁
        k = transitionEntryVal hZFC q₁.val s₁.val out.1 out.2.1 out.2.2) ∨
      (∃ s₁ : Fin 2, k = transitionEntryVal hZFC n s₁.val n s₁.val (directionCode none)) := by
    intro k
    unfold instructionTableSet transitionEntryVals
    rw [mem_finiteSetVal hZFC, List.mem_append, List.mem_flatten]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨l, hl, hkl⟩
        obtain ⟨q₁, rfl⟩ := List.mem_ofFn.mp hl
        obtain ⟨s₁, rfl⟩ := List.mem_ofFn.mp hkl
        exact ⟨q₁, s₁, rfl⟩
      · rintro ⟨q₁, s₁, rfl⟩
        exact ⟨_, List.mem_ofFn.mpr ⟨q₁, rfl⟩, List.mem_ofFn.mpr ⟨s₁, rfl⟩⟩
    · simp only [List.mem_ofFn, eq_comm]
  by_cases hqn : q < n
  · let qf : Fin n := ⟨q, hqn⟩
    let sf : Fin 2 := ⟨s, hs⟩
    let out := transitionCode M_tm qf sf
    obtain ⟨hq', hw, hd⟩ := transitionCode_bounds M_tm qf sf
    refine ⟨out.1, hq', out.2.1, hw, out.2.2, hd, ?_⟩
    apply valueSet_eq_of_unique hZFC
    · exact (hmem_iff _).mpr (Or.inl ⟨qf, sf, rfl⟩)
    · intro y' hy'
      rcases (hmem_iff _).mp hy' with ⟨q₁, s₁, heq⟩ | ⟨s₁, heq⟩
      · have ⟨hl, hr⟩ := kpairSet_inj hZFC heq
        have ⟨hq1, hs1⟩ := kpairSet_inj hZFC hl
        have hqeq : q₁ = qf := Fin.ext (numeralSet_inj hZFC hq1).symm
        have hseq : s₁ = sf := Fin.ext (numeralSet_inj hZFC hs1).symm
        subst hqeq; subst hseq
        exact hr
      · have ⟨hl, _⟩ := kpairSet_inj hZFC heq
        have ⟨hq1, _⟩ := kpairSet_inj hZFC hl
        have := numeralSet_inj hZFC hq1
        omega
  · have hqeq : q = n := by omega
    subst q
    let sf : Fin 2 := ⟨s, hs⟩
    refine ⟨n, Nat.lt_succ_self n, s, hs, directionCode none, by decide, ?_⟩
    apply valueSet_eq_of_unique hZFC
    · exact (hmem_iff _).mpr (Or.inr ⟨sf, rfl⟩)
    · intro y' hy'
      rcases (hmem_iff _).mp hy' with ⟨q₁, s₁, heq⟩ | ⟨s₁, heq⟩
      · have ⟨hl, _⟩ := kpairSet_inj hZFC heq
        have ⟨hq1, _⟩ := kpairSet_inj hZFC hl
        have := numeralSet_inj hZFC hq1
        omega
      · have ⟨hl, hr⟩ := kpairSet_inj hZFC heq
        have ⟨_, hs1⟩ := kpairSet_inj hZFC hl
        have hseq : s₁ = sf := Fin.ext (numeralSet_inj hZFC hs1).symm
        subst hseq
        exact hr

-- Empty tape, initial configuration, and tape update
private lemma exists_emptyTapeSet (hZFC : ModelsZFC M mem) :
    ∃ f : M, IsFuncModel hZFC f (integersSet hZFC) (numeralSet hZFC 2) ∧
      ∀ i, mem i (integersSet hZFC) → valueSet hZFC f i = numeralSet hZFC 0 := by
  let φ : SetTheorySemiproposition 1 :=
    “p. ∃ i ∈ &0, !(Rewriting.emb kpair.dfn) p i &1”
  let e : ℕ → M := fun k => if k = 0 then integersSet hZFC else numeralSet hZFC 0
  obtain ⟨f, hf⟩ := zfc_sep hZFC φ e (prodSet hZFC (integersSet hZFC) (numeralSet hZFC 2))
  have hmem : ∀ p, mem p f ↔ ∃ i, mem i (integersSet hZFC) ∧ p = kpairSet hZFC i (numeralSet hZFC 0) := by
    intro p
    refine (hf p).trans ?_
    have hφ : evalForm Eq mem ![p] e φ ↔
        ∃ i, mem i (integersSet hZFC) ∧ p = kpairSet hZFC i (numeralSet hZFC 0) := by
      dsimp only [φ]
      rw [evalForm_bexsMem]
      apply exists_congr; intro i
      apply and_congr_right; intro _
      rw [evalForm_subst, evalForm_emb]
      have hb : (fun j : Fin 3 => evalTerm (i :> ![p]) e
          (((#1 : Semiterm ℒₛₑₜ ℕ 2) :> #0 :> &1 :> ![]) j)) = ![p, i, numeralSet hZFC 0] := by
        funext j; fin_cases j <;> rfl
      rw [hb]
      exact eval_kpair_dfn hZFC p i (numeralSet hZFC 0)
    rw [hφ]
    constructor
    · exact And.right
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(mem_prodSet hZFC _ _ _).mpr ⟨i, hi, numeralSet hZFC 0,
        (mem_numeralSet_iff hZFC 2 _).mpr ⟨0, by omega, rfl⟩, rfl⟩, i, hi, rfl⟩
  have hfunc : IsFuncModel hZFC f (integersSet hZFC) (numeralSet hZFC 2) := by
    refine ⟨fun p hp => ((hf p).mp hp).1, fun i hi => ?_⟩
    refine ⟨numeralSet hZFC 0, (hmem _).mpr ⟨i, hi, rfl⟩, fun y hy => ?_⟩
    obtain ⟨j, _, heq⟩ := (hmem _).mp hy
    exact (kpairSet_inj hZFC heq).2
  refine ⟨f, hfunc, fun i hi => valueSet_eq_of_unique hZFC ((hmem _).mpr ⟨i, hi, rfl⟩) fun y hy => ?_⟩
  obtain ⟨j, _, heq⟩ := (hmem _).mp hy
  exact (kpairSet_inj hZFC heq).2

private noncomputable def emptyTapeSet (hZFC : ModelsZFC M mem) : M :=
  (exists_emptyTapeSet hZFC).choose

private lemma emptyTapeSet_spec (hZFC : ModelsZFC M mem) :
    IsFuncModel hZFC (emptyTapeSet hZFC) (integersSet hZFC) (numeralSet hZFC 2) ∧
      ∀ i, mem i (integersSet hZFC) → valueSet hZFC (emptyTapeSet hZFC) i = numeralSet hZFC 0 :=
  (exists_emptyTapeSet hZFC).choose_spec

private lemma func_ext (hZFC : ModelsZFC M mem) {X Y f g : M}
    (hf : IsFuncModel hZFC f X Y) (hg : IsFuncModel hZFC g X Y)
    (heq : ∀ x, mem x X → valueSet hZFC f x = valueSet hZFC g x) : f = g := by
  apply zfc_ext hZFC
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodSet hZFC X Y p).mp (hf.1 p hp)
    obtain ⟨y₀, hy₀, huniq⟩ := hf.2 x hx
    have hyv : valueSet hZFC f x = y := by
      rw [valueSet_eq_of_unique hZFC hy₀ huniq, huniq y hp]
    rw [heq x hx] at hyv
    rw [← hyv]
    exact (valueSet_mem_codomain hZFC hg hx).2
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodSet hZFC X Y p).mp (hg.1 p hp)
    obtain ⟨y₀, hy₀, huniq⟩ := hg.2 x hx
    have hyv : valueSet hZFC g x = y := by
      rw [valueSet_eq_of_unique hZFC hy₀ huniq, huniq y hp]
    rw [← heq x hx] at hyv
    rw [← hyv]
    exact (valueSet_mem_codomain hZFC hf hx).2

private lemma eval_emptyTape (hZFC : ModelsZFC M mem) (f : M) :
    evalForm Eq mem ![f] Empty.elim emptyTape ↔ f = emptyTapeSet hZFC := by
  unfold emptyTape
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (m : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral m).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC m := fun m {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral m) _ ![]]
    · exact eval_numeral hZFC m x
    · intro j; exact j.elim0
  trans (IsFuncModel hZFC f (integersSet hZFC) (numeralSet hZFC 2) ∧
      ∀ i, mem i (integersSet hZFC) → valueSet hZFC f i = numeralSet hZFC 0)
  · refine and_congr ?_ ?_
    · refine (evalForm_faf_mem mem ![f] Empty.elim _ _ f
        (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC))
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun F => by
          rw [evalForm_nestFormulaeFunc_unique mem F (f :> ![f]) Empty.elim function.dfn _
            ![numeralSet hZFC 2, integersSet hZFC]]
          · exact eval_function_dfn hZFC F _ _
          · intro j b; fin_cases j
            · exact hnum 2 (f :> ![f]) b
            · exact hZ (f :> ![f]) b)).trans (mem_functionSet hZFC _ _ f)
    · rw [evalForm_faf_ball mem ![f] Empty.elim _ _ (integersSet hZFC) (fun x => hZ _ x)]
      apply forall_congr'; intro i
      apply imp_congr Iff.rfl
      exact evalForm_faf_eq mem (i :> integersSet hZFC :> ![f]) Empty.elim _ _
        (valueSet hZFC f i) (numeralSet hZFC 0)
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v (i :> integersSet hZFC :> ![f]) Empty.elim value.dfn _ ![f, i]]
          · exact eval_value_dfn hZFC v f i
          · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
        (fun x => hnum 0 _ x)
  · constructor
    · rintro ⟨hf, hval⟩
      exact func_ext hZFC hf (emptyTapeSet_spec hZFC).1 fun i hi => by
        rw [hval i hi, (emptyTapeSet_spec hZFC).2 i hi]
    · rintro rfl
      exact emptyTapeSet_spec hZFC

private noncomputable def initialConfigSet (hZFC : ModelsZFC M mem) : M :=
  kpairSet hZFC (numeralSet hZFC 0) (kpairSet hZFC (integerZeroSet hZFC) (emptyTapeSet hZFC))

private lemma initialConfigSet_mem (hZFC : ModelsZFC M mem) (n : ℕ) [NeZero n] :
    mem (initialConfigSet hZFC) (configSetVal hZFC (n + 1)) := by
  unfold initialConfigSet configSetVal
  rw [mem_prodSet hZFC]
  refine ⟨numeralSet hZFC 0, (mem_numeralSet_iff hZFC (n + 1) _).mpr ⟨0, Nat.succ_pos n, rfl⟩,
    kpairSet hZFC (integerZeroSet hZFC) (emptyTapeSet hZFC), ?_, rfl⟩
  rw [mem_prodSet hZFC]
  exact ⟨integerZeroSet hZFC, integerZeroSet_mem hZFC, emptyTapeSet hZFC,
    (mem_functionSet hZFC _ _ _).mpr (emptyTapeSet_spec hZFC).1, rfl⟩

private lemma eval_initialConfig (hZFC : ModelsZFC M mem) (z : M) :
    evalForm Eq mem ![z] Empty.elim initialConfig ↔ z = initialConfigSet hZFC := by
  unfold initialConfig
  exact evalForm_faf_eq mem ![z] Empty.elim _ _ z (initialConfigSet hZFC)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun k => by
      rw [evalForm_nestFormulaeFunc_unique mem k (z :> ![z]) Empty.elim kpair.dfn _
        ![numeralSet hZFC 0, kpairSet hZFC (integerZeroSet hZFC) (emptyTapeSet hZFC)]]
      · exact eval_kpair_dfn hZFC k _ _
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            ((numeral 0).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC 0
          rw [evalForm_nestFormulaeFunc_unique mem a (z :> ![z]) Empty.elim (numeral 0) _ ![]]
          · exact eval_numeral hZFC 0 a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            (kpair.dfn.nestFormulaeFunc ![integerZero.nestFormulaeFunc ![], emptyTape.nestFormulaeFunc ![]]) ↔ _
          rw [evalForm_nestFormulaeFunc_unique mem a (z :> ![z]) Empty.elim kpair.dfn _
            ![integerZeroSet hZFC, emptyTapeSet hZFC]]
          · exact eval_kpair_dfn hZFC a _ _
          · intro j b; fin_cases j
            · change evalForm Eq mem (b :> z :> ![z]) Empty.elim
                (integerZero.nestFormulaeFunc ![]) ↔ b = integerZeroSet hZFC
              rw [evalForm_nestFormulaeFunc_unique mem b (z :> ![z]) Empty.elim integerZero _ ![]]
              · exact eval_integerZero hZFC b
              · intro l; exact l.elim0
            · change evalForm Eq mem (b :> z :> ![z]) Empty.elim
                (emptyTape.nestFormulaeFunc ![]) ↔ b = emptyTapeSet hZFC
              rw [evalForm_nestFormulaeFunc_unique mem b (z :> ![z]) Empty.elim emptyTape _ ![]]
              · exact eval_emptyTape hZFC b
              · intro l; exact l.elim0)

private lemma exists_tapeUpdate (hZFC : ModelsZFC M mem) {tape pos w : M}
    (htape : IsFuncModel hZFC tape (integersSet hZFC) (numeralSet hZFC 2))
    (hpos : mem pos (integersSet hZFC)) (hw : mem w (numeralSet hZFC 2)) :
    ∃ tape' : M, IsFuncModel hZFC tape' (integersSet hZFC) (numeralSet hZFC 2) ∧
      valueSet hZFC tape' pos = w ∧
      ∀ k, mem k (integersSet hZFC) → k ≠ pos → valueSet hZFC tape' k = valueSet hZFC tape k := by
  let φ : SetTheorySemiproposition 1 :=
    “p. (p ∈ &0 ∧ ¬ ∃ y, !(Rewriting.emb kpair.dfn) p &1 y) ∨ !(Rewriting.emb kpair.dfn) p &1 &2”
  let e : ℕ → M := fun k => if k = 0 then tape else if k = 1 then pos else w
  obtain ⟨tape', ht'⟩ := zfc_sep hZFC φ e (prodSet hZFC (integersSet hZFC) (numeralSet hZFC 2))
  have hmem : ∀ p, mem p tape' ↔
      (mem p tape ∧ ¬ ∃ y, p = kpairSet hZFC pos y) ∨ p = kpairSet hZFC pos w := by
    intro p
    refine (ht' p).trans ?_
    have hφ : evalForm Eq mem ![p] e φ ↔
        (mem p tape ∧ ¬ ∃ y, p = kpairSet hZFC pos y) ∨ p = kpairSet hZFC pos w := by
      dsimp only [φ]
      refine or_congr (and_congr (evalForm_op_mem mem _ _ _ _) ?_) ?_
      · rw [evalForm_neg]
        apply not_congr
        apply exists_congr; intro y
        rw [evalForm_subst, evalForm_emb]
        have hb : (fun j : Fin 3 => evalTerm (y :> ![p]) e
            (((#1 : Semiterm ℒₛₑₜ ℕ 2) :> &1 :> #0 :> ![]) j)) = ![p, pos, y] := by
          funext j; fin_cases j <;> rfl
        rw [hb]; exact eval_kpair_dfn hZFC p pos y
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun j : Fin 3 => evalTerm ![p] e
            (((#0 : Semiterm ℒₛₑₜ ℕ 1) :> &1 :> &2 :> ![]) j)) = ![p, pos, w] := by
          funext j; fin_cases j <;> rfl
        rw [hb]; exact eval_kpair_dfn hZFC p pos w
    rw [hφ]
    constructor
    · exact And.right
    · rintro (⟨hpt, hno⟩ | rfl)
      · exact ⟨htape.1 p hpt, Or.inl ⟨hpt, hno⟩⟩
      · exact ⟨(mem_prodSet hZFC _ _ _).mpr ⟨pos, hpos, w, hw, rfl⟩, Or.inr rfl⟩
  have hfunc : IsFuncModel hZFC tape' (integersSet hZFC) (numeralSet hZFC 2) := by
    refine ⟨fun p hp => ((ht' p).mp hp).1, fun k hk => ?_⟩
    by_cases hkp : k = pos
    · subst hkp
      refine ⟨w, (hmem _).mpr (Or.inr rfl), fun y hy => ?_⟩
      rcases (hmem _).mp hy with ⟨_, hno⟩ | heq
      · exact (hno ⟨y, rfl⟩).elim
      · exact (kpairSet_inj hZFC heq).2
    · obtain ⟨y, hy, huniq⟩ := htape.2 k hk
      refine ⟨y, (hmem _).mpr (Or.inl ⟨hy, fun ⟨y', heq⟩ => hkp (kpairSet_inj hZFC heq).1⟩), fun z hz => ?_⟩
      rcases (hmem _).mp hz with ⟨hzt, _⟩ | heq
      · exact huniq z hzt
      · exact (hkp (kpairSet_inj hZFC heq).1).elim
  refine ⟨tape', hfunc, ?_, ?_⟩
  · apply valueSet_eq_of_unique hZFC ((hmem _).mpr (Or.inr rfl))
    intro y hy
    rcases (hmem _).mp hy with ⟨_, hno⟩ | heq
    · exact (hno ⟨y, rfl⟩).elim
    · exact (kpairSet_inj hZFC heq).2
  · intro k hk hkp
    obtain ⟨y, hy, huniq⟩ := htape.2 k hk
    have hv1 : valueSet hZFC tape k = y := valueSet_eq_of_unique hZFC hy huniq
    rw [hv1]
    apply valueSet_eq_of_unique hZFC
      ((hmem _).mpr (Or.inl ⟨hy, fun ⟨y', heq⟩ => hkp (kpairSet_inj hZFC heq).1⟩))
    intro z hz
    rcases (hmem _).mp hz with ⟨hzt, _⟩ | heq
    · exact huniq z hzt
    · exact (hkp (kpairSet_inj hZFC heq).1).elim

private lemma eval_nextConfig (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) ↔
      mem z (configSetVal hZFC (n + 1)) ∧ mem z' (configSetVal hZFC (n + 1)) ∧
      let t := valueSet hZFC (instructionTableSet hZFC M_tm)
        (kpairSet hZFC (pi1Set hZFC z) (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z))))
      pi1Set hZFC z' = pi1Set hZFC t ∧
      ((pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 0 ∧
          pi1Set hZFC (pi2Set hZFC z') = integerPredSet hZFC (pi1Set hZFC (pi2Set hZFC z))) ∨
       (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 1 ∧
          pi1Set hZFC (pi2Set hZFC z') = pi1Set hZFC (pi2Set hZFC z)) ∨
       (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 2 ∧
          pi1Set hZFC (pi2Set hZFC z') = integerSuccSet hZFC (pi1Set hZFC (pi2Set hZFC z)))) ∧
      valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z)) = pi1Set hZFC (pi2Set hZFC t) ∧
      ∀ k, mem k (integersSet hZFC) → k ≠ pi1Set hZFC (pi2Set hZFC z) →
        valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) k = valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) k := by
  -- Helper lemmas for repeated nested faf terms in arbitrary context `b`
  have hC : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = configSetVal hZFC (n + 1) := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet hZFC (n + 1) x
    · intro j; exact j.elim0
  have hI : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((instructionTable M_tm).nestFormulaeFunc ![]) ↔
      x = instructionTableSet hZFC M_tm := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (instructionTable M_tm) _ ![]]
    · exact eval_instructionTable hZFC M_tm x
    · intro j; exact j.elim0
  have hZ : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (r : ℕ) {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral r).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC r := fun r {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral r) _ ![]]
    · exact eval_numeral hZFC r x
    · intro j; exact j.elim0
  have hpi1v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₁.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi1Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₁.dfn _ ![b j]]
    · exact eval_pi1_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  have hpi2v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi2Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₂.dfn _ ![b j]]
    · exact eval_pi2_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  have hpi12v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim
        (kpair.π₁.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]]) ↔
        x = pi1Set hZFC (pi2Set hZFC (b j)) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₁.dfn _ ![pi2Set hZFC (b j)]]
    · exact eval_pi1_dfn hZFC x _
    · intro l a; fin_cases l; exact hpi2v b j a
  have hpi22v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim
        (kpair.π₂.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]]) ↔
        x = pi2Set hZFC (pi2Set hZFC (b j)) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₂.dfn _ ![pi2Set hZFC (b j)]]
    · exact eval_pi2_dfn hZFC x _
    · intro l a; fin_cases l; exact hpi2v b j a
  unfold nextConfig
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z (configSetVal hZFC (n + 1))
      (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hC _ x)
  · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z' (configSetVal hZFC (n + 1))
      (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hC _ x)
  · -- Existential over `t`
    dsimp only
    let t0 := valueSet hZFC (instructionTableSet hZFC M_tm)
      (kpairSet hZFC (pi1Set hZFC z) (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z))))
    trans (∃ t, t = t0 ∧ pi1Set hZFC z' = pi1Set hZFC t ∧
        ((pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 0 ∧
            pi1Set hZFC (pi2Set hZFC z') = integerPredSet hZFC (pi1Set hZFC (pi2Set hZFC z))) ∨
         (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 1 ∧
            pi1Set hZFC (pi2Set hZFC z') = pi1Set hZFC (pi2Set hZFC z)) ∨
         (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 2 ∧
            pi1Set hZFC (pi2Set hZFC z') = integerSuccSet hZFC (pi1Set hZFC (pi2Set hZFC z)))) ∧
        valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z)) = pi1Set hZFC (pi2Set hZFC t) ∧
        ∀ k, mem k (integersSet hZFC) → k ≠ pi1Set hZFC (pi2Set hZFC z) →
          valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) k = valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) k)
    swap
    · simp only [exists_eq_left]; rfl
    apply exists_congr; intro t
    let b := t :> ![z', z]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · -- `t = t0`
      exact evalForm_faf_eq mem b Empty.elim _ _ t t0
        (fun _ => evalForm_op_eq mem _ _ _ _)
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v (t :> b) Empty.elim value.dfn _
            ![instructionTableSet hZFC M_tm,
              kpairSet hZFC (pi1Set hZFC z)
                (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z)))]]
          · exact eval_value_dfn hZFC v _ _
          · intro i a; fin_cases i
            · exact hI (t :> b) a
            · change evalForm Eq mem (a :> t :> b) Empty.elim
                (kpair.dfn.nestFormulaeFunc ![_, _]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a (t :> b) Empty.elim kpair.dfn _
                ![pi1Set hZFC z, valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z))]]
              · exact eval_kpair_dfn hZFC a _ _
              · intro j c; fin_cases j
                · exact hpi1v (t :> b) 3 c
                · change evalForm Eq mem (c :> t :> b) Empty.elim
                    (value.dfn.nestFormulaeFunc ![_, _]) ↔ _
                  rw [evalForm_nestFormulaeFunc_unique mem c (t :> b) Empty.elim value.dfn _
                    ![pi2Set hZFC (pi2Set hZFC z), pi1Set hZFC (pi2Set hZFC z)]]
                  · exact eval_value_dfn hZFC c _ _
                  · intro l d; fin_cases l
                    · exact hpi22v (t :> b) 3 d
                    · exact hpi12v (t :> b) 3 d)
    · -- `π₁ z' = π₁ t`
      exact evalForm_faf_eq mem b Empty.elim _ _ (pi1Set hZFC z') (pi1Set hZFC t)
        (fun x => hpi1v b 1 x) (fun x => hpi1v (pi1Set hZFC z' :> b) 1 x)
    · -- direction disjunction
      refine or_congr (and_congr ?_ ?_) (or_congr (and_congr ?_ ?_) (and_congr ?_ ?_))
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi2Set hZFC (pi2Set hZFC t)) (numeralSet hZFC 0)
          (fun x => hpi22v b 0 x) (fun x => hnum 0 _ x)
      · rw [evalForm_nestFormulae_unique mem b Empty.elim integerPred.dfn _
          ![pi1Set hZFC (pi2Set hZFC z'), pi1Set hZFC (pi2Set hZFC z)]]
        · exact eval_integerPred_dfn hZFC _ _
        · intro i a; fin_cases i
          · exact hpi12v b 1 a
          · exact hpi12v b 2 a
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi2Set hZFC (pi2Set hZFC t)) (numeralSet hZFC 1)
          (fun x => hpi22v b 0 x) (fun x => hnum 1 _ x)
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi1Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z))
          (fun x => hpi12v b 1 x) (fun x => hpi12v (pi1Set hZFC (pi2Set hZFC z') :> b) 3 x)
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi2Set hZFC (pi2Set hZFC t)) (numeralSet hZFC 2)
          (fun x => hpi22v b 0 x) (fun x => hnum 2 _ x)
      · rw [evalForm_nestFormulae_unique mem b Empty.elim integerSucc.dfn _
          ![pi1Set hZFC (pi2Set hZFC z'), pi1Set hZFC (pi2Set hZFC z)]]
        · exact eval_integerSucc_dfn hZFC _ _
        · intro i a; fin_cases i
          · exact hpi12v b 1 a
          · exact hpi12v b 2 a
    · -- tape at cursor
      exact evalForm_faf_eq mem b Empty.elim _ _
        (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z)))
        (pi1Set hZFC (pi2Set hZFC t))
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v b Empty.elim value.dfn _
            ![pi2Set hZFC (pi2Set hZFC z'), pi1Set hZFC (pi2Set hZFC z)]]
          · exact eval_value_dfn hZFC v _ _
          · intro i a; fin_cases i
            · exact hpi22v b 1 a
            · exact hpi12v b 2 a)
        (fun x => hpi12v (_ :> b) 1 x)
    · -- tape elsewhere
      rw [evalForm_faf_ball mem b Empty.elim _ _ (integersSet hZFC) (fun x => hZ b x)]
      apply forall_congr'; intro k
      apply imp_congr Iff.rfl
      rw [evalForm_imply]
      let b2 := k :> integersSet hZFC :> b
      refine imp_congr ?_ ?_
      · exact evalForm_faf_ne mem b2 Empty.elim _ _ k (pi1Set hZFC (pi2Set hZFC z))
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hpi12v (k :> b2) 5 x)
      · exact evalForm_faf_eq mem b2 Empty.elim _ _
          (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) k)
          (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) k)
          (fun v => by
            rw [evalForm_nestFormulaeFunc_unique mem v b2 Empty.elim value.dfn _
              ![pi2Set hZFC (pi2Set hZFC z'), k]]
            · exact eval_value_dfn hZFC v _ _
            · intro i a; fin_cases i
              · exact hpi22v b2 3 a
              · exact evalForm_op_eq mem _ _ _ _)
          (fun v => by
            rw [evalForm_nestFormulaeFunc_unique mem v (_ :> b2) Empty.elim value.dfn _
              ![pi2Set hZFC (pi2Set hZFC z), k]]
            · exact eval_value_dfn hZFC v _ _
            · intro i a; fin_cases i
              · exact hpi22v (_ :> b2) 5 a
              · exact evalForm_op_eq mem _ _ _ _)

private lemma nextConfig_existsUnique (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) {z : M}
    (hz : mem z (configSetVal hZFC (n + 1))) :
    ∃! z', mem z' (configSetVal hZFC (n + 1)) ∧
      evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
  obtain ⟨q, hq, rest, hrest, rfl⟩ := (mem_prodSet hZFC _ _ z).mp hz
  obtain ⟨pos, hpos, tape, htapeMem, rfl⟩ := (mem_prodSet hZFC _ _ rest).mp hrest
  have htape : IsFuncModel hZFC tape (integersSet hZFC) (numeralSet hZFC 2) :=
    (mem_functionSet hZFC _ _ tape).mp htapeMem
  obtain ⟨qn, hqn, rfl⟩ := (mem_numeralSet_iff hZFC (n + 1) q).mp hq
  have hsymMem : mem (valueSet hZFC tape pos) (numeralSet hZFC 2) :=
    (valueSet_mem_codomain hZFC htape hpos).1
  obtain ⟨sn, hsn, hsymEq⟩ := (mem_numeralSet_iff hZFC 2 _).mp hsymMem
  obtain ⟨q', hq', w, hw, d, hd, htVal⟩ := valueSet_instructionTable hZFC M_tm hqn hsn
  let pos' : M := if d = 0 then integerPredSet hZFC pos else if d = 1 then pos else integerSuccSet hZFC pos
  have hpos' : mem pos' (integersSet hZFC) := by
    dsimp only [pos']
    split_ifs
    · exact integerPredSet_mem hZFC pos
    · exact hpos
    · exact integerSuccSet_mem hZFC pos
  have hwMem : mem (numeralSet hZFC w) (numeralSet hZFC 2) :=
    (mem_numeralSet_iff hZFC 2 _).mpr ⟨w, hw, rfl⟩
  obtain ⟨tape', htape', ht'pos, ht'other⟩ := exists_tapeUpdate hZFC htape hpos hwMem
  let z0 := kpairSet hZFC (numeralSet hZFC q') (kpairSet hZFC pos' tape')
  have hz0Mem : mem z0 (configSetVal hZFC (n + 1)) := by
    refine (mem_prodSet hZFC _ _ _).mpr ⟨numeralSet hZFC q',
      (mem_numeralSet_iff hZFC (n + 1) _).mpr ⟨q', hq', rfl⟩, kpairSet hZFC pos' tape',
      (mem_prodSet hZFC _ _ _).mpr ⟨pos', hpos', tape',
        (mem_functionSet hZFC _ _ _).mpr htape', rfl⟩, rfl⟩
  have htEq : valueSet hZFC (instructionTableSet hZFC M_tm)
      (kpairSet hZFC (pi1Set hZFC (kpairSet hZFC (numeralSet hZFC qn) (kpairSet hZFC pos tape)))
        (valueSet hZFC (pi2Set hZFC (pi2Set hZFC (kpairSet hZFC (numeralSet hZFC qn) (kpairSet hZFC pos tape))))
          (pi1Set hZFC (pi2Set hZFC (kpairSet hZFC (numeralSet hZFC qn) (kpairSet hZFC pos tape)))))) =
      kpairSet hZFC (numeralSet hZFC q') (kpairSet hZFC (numeralSet hZFC w) (numeralSet hZFC d)) := by
    rw [pi1Set_kpair, pi2Set_kpair, pi1Set_kpair, pi2Set_kpair, hsymEq, htVal]
  refine ⟨z0, ⟨hz0Mem, (eval_nextConfig hZFC M_tm _ _).mpr ?_⟩, ?_⟩
  · refine ⟨hz, hz0Mem, ?_⟩
    dsimp only
    rw [htEq]
    simp only [z0, pi1Set_kpair, pi2Set_kpair]
    refine ⟨trivial, ?_, ht'pos, ht'other⟩
    have hd3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd3 with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro z' ⟨hz'Mem, hnc⟩
    have ⟨_, _, hq1, hdir, ht1, ht2⟩ := (eval_nextConfig hZFC M_tm _ _).mp hnc
    rw [htEq] at hq1 hdir ht1
    simp only [pi1Set_kpair, pi2Set_kpair] at hq1 hdir ht1 ht2
    obtain ⟨qz', _, rest', hrest', rfl⟩ := (mem_prodSet hZFC _ _ z').mp hz'Mem
    obtain ⟨posz', _, tapez', htapez'Mem, rfl⟩ := (mem_prodSet hZFC _ _ rest').mp hrest'
    simp only [pi1Set_kpair, pi2Set_kpair] at hq1 hdir ht1 ht2
    have htapez' : IsFuncModel hZFC tapez' (integersSet hZFC) (numeralSet hZFC 2) :=
      (mem_functionSet hZFC _ _ _).mp htapez'Mem
    have hposEq : posz' = pos' := by
      rcases hdir with ⟨hd0, hp⟩ | ⟨hd1, hp⟩ | ⟨hd2, hp⟩
      · have : d = 0 := numeralSet_inj hZFC hd0
        subst this; exact hp
      · have : d = 1 := numeralSet_inj hZFC hd1
        subst this; exact hp
      · have : d = 2 := numeralSet_inj hZFC hd2
        subst this; exact hp
    have htapeEq : tapez' = tape' := by
      apply func_ext hZFC htapez' htape'
      intro k hk
      by_cases hkp : k = pos
      · subst hkp; rw [ht1, ht'pos]
      · rw [ht2 k hk hkp, ht'other k hk hkp]
    rw [hq1, hposEq, htapeEq]

private lemma exists_nextStepSet (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    ∃ p : M, IsFuncModel hZFC p (configSetVal hZFC (n + 1)) (configSetVal hZFC (n + 1)) ∧
      ∀ e, mem e p ↔ ∃ z, mem z (configSetVal hZFC (n + 1)) ∧
        ∃ z', mem z' (configSetVal hZFC (n + 1)) ∧
          e = kpairSet hZFC z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
  let C := configSetVal hZFC (n + 1)
  let φ : SetTheorySemiproposition 1 :=
    “e. ∃ z ∈ &0, ∃ z' ∈ &0, !(Rewriting.emb kpair.dfn) e z z' ∧
      !(Rewriting.emb (nextConfig (n + 1) (instructionTable M_tm))) z' z”
  obtain ⟨p, hp⟩ := zfc_sep hZFC φ (fun _ => C) (prodSet hZFC C C)
  have hmem : ∀ e, mem e p ↔ ∃ z, mem z C ∧ ∃ z', mem z' C ∧
      e = kpairSet hZFC z z' ∧
      evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
    intro e
    refine (hp e).trans ?_
    have hφ : evalForm Eq mem ![e] (fun _ => C) φ ↔
        ∃ z, mem z C ∧ ∃ z', mem z' C ∧ e = kpairSet hZFC z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
      dsimp only [φ]
      rw [evalForm_bexsMem]
      apply exists_congr; intro z; apply and_congr_right; intro _
      rw [evalForm_bexsMem]
      apply exists_congr; intro z'; apply and_congr_right; intro _
      refine and_congr ?_ ?_
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 3 => evalTerm (z' :> z :> ![e]) (fun _ : ℕ => C)
            (((#2 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #0 :> ![]) i)) = ![e, z, z'] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact eval_kpair_dfn hZFC e z z'
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 2 => evalTerm (z' :> z :> ![e]) (fun _ : ℕ => C)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> ![]) i)) = ![z', z] := by
          funext i; fin_cases i <;> rfl
        rw [hb]
    rw [hφ]
    constructor
    · exact And.right
    · rintro ⟨z, hz, z', hz', rfl, hnc⟩
      exact ⟨(mem_prodSet hZFC C C _).mpr ⟨z, hz, z', hz', rfl⟩, z, hz, z', hz', rfl, hnc⟩
  refine ⟨p, ⟨fun e he => ((hp e).mp he).1, fun z hz => ?_⟩, hmem⟩
  obtain ⟨z', ⟨hz'C, hnc⟩, huniq⟩ := nextConfig_existsUnique hZFC M_tm hz
  refine ⟨z', (hmem _).mpr ⟨z, hz, z', hz'C, rfl, hnc⟩, fun y hy => ?_⟩
  obtain ⟨z₁, _, z'₁, hz'₁C, heq, hnc₁⟩ := (hmem _).mp hy
  have ⟨h1, h2⟩ := kpairSet_inj hZFC heq
  subst h1; subst h2
  exact huniq y ⟨hz'₁C, hnc₁⟩

private noncomputable def nextStepSet (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : M :=
  (exists_nextStepSet hZFC M_tm).choose

private lemma nextStepSet_isFunc (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    IsFuncModel hZFC (nextStepSet hZFC M_tm) (configSetVal hZFC (n + 1)) (configSetVal hZFC (n + 1)) :=
  (exists_nextStepSet hZFC M_tm).choose_spec.1

private lemma eval_nextStep (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (p : M) :
    evalForm Eq mem ![p] Empty.elim (nextStep (n + 1) (instructionTable M_tm)) ↔
      p = nextStepSet hZFC M_tm := by
  unfold nextStep
  have hC : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = configSetVal hZFC (n + 1) := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet hZFC (n + 1) x
    · intro j; exact j.elim0
  trans (∀ e, mem e p ↔ ∃ z, mem z (configSetVal hZFC (n + 1)) ∧
        ∃ z', mem z' (configSetVal hZFC (n + 1)) ∧
          e = kpairSet hZFC z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)))
  · apply forall_congr'; intro e
    rw [evalForm_iff]
    refine iff_congr ?_ ?_
    · exact evalForm_faf_mem mem (e :> ![p]) Empty.elim _ _ e p
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · rw [evalForm_faf_bexs mem (e :> ![p]) Empty.elim _ _ (configSetVal hZFC (n + 1)) (fun x => hC _ x)]
      apply exists_congr; intro z; apply and_congr_right; intro _
      rw [evalForm_faf_bexs mem (z :> configSetVal hZFC (n + 1) :> e :> ![p]) Empty.elim _ _
        (configSetVal hZFC (n + 1)) (fun x => hC _ x)]
      apply exists_congr; intro z'; apply and_congr_right; intro _
      let b := z' :> configSetVal hZFC (n + 1) :> z :> configSetVal hZFC (n + 1) :> e :> ![p]
      refine and_congr ?_ ?_
      · exact evalForm_faf_eq mem b Empty.elim _ _ e (kpairSet hZFC z z')
          (fun _ => evalForm_op_eq mem _ _ _ _)
          (fun k => by
            rw [evalForm_nestFormulaeFunc_unique mem k (e :> b) Empty.elim kpair.dfn _ ![z, z']]
            · exact eval_kpair_dfn hZFC k z z'
            · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
      · rw [evalForm_nestFormulae_unique mem b Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) _ ![z', z]]
        intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _
  · constructor
    · intro h
      apply zfc_ext hZFC
      intro e
      exact (h e).trans ((exists_nextStepSet hZFC M_tm).choose_spec.2 e).symm
    · rintro rfl e
      exact (exists_nextStepSet hZFC M_tm).choose_spec.2 e

-- ## Layer 5: ZF Recursion Theorem on `ω`, `orbit ↔ history`, and `OMA.solution`

private lemma zfc_orbit_iff_history (hZFC : ModelsZFC M mem) {C x₀ F : M}
    (hx₀ : mem x₀ C) (hF : IsFuncModel hZFC F C C) :
    ∃ O : M,
      (∀ z, mem z O ↔
        ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A) ∧
      (∀ h : M, mem h O ↔
        ∃ r : M, IsFuncModel hZFC r (ωSet hZFC) C ∧
          valueSet hZFC r (emptySet hZFC) = x₀ ∧
          (∀ t, mem t (ωSet hZFC) →
            valueSet hZFC r (succSet hZFC t) = valueSet hZFC F (valueSet hZFC r t)) ∧
          ∃ t, mem t (ωSet hZFC) ∧ valueSet hZFC r t = h) := by
  -- 1. Construct `O` by Separation on `C`
  let φO : SetTheorySemiproposition 1 :=
    “z. ∀ A, (&0 ∈ A ∧ ∀ y ∈ A, ∀ v, !(Rewriting.emb value.dfn) v &1 y → v ∈ A) → z ∈ A”
  let eO : ℕ → M := fun k => if k = 0 then x₀ else F
  obtain ⟨O, hO⟩ := zfc_sep hZFC φO eO C
  have hOspec : ∀ z, mem z O ↔
      ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A := by
    intro z
    have hφO : evalForm Eq mem ![z] eO φO ↔
        ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A := by
      dsimp only [φO]
      apply forall_congr'; intro A
      rw [evalForm_imply, evalForm_op_mem]
      refine imp_congr (and_congr (evalForm_op_mem mem _ _ _ _) ?_) Iff.rfl
      rw [evalForm_ballMem]
      apply forall_congr'; intro y; apply imp_congr Iff.rfl
      change (∀ v, evalForm Eq mem (v :> y :> A :> ![z]) eO _) ↔ _
      have hv : ∀ v, evalForm Eq mem (v :> y :> A :> ![z]) eO
          ((Rewriting.emb value.dfn ⇜ ![#0, &1, #1]) 🡒 “#0 ∈ #2”) ↔
          (v = valueSet hZFC F y → mem v A) := fun v => by
        rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
        have hb : (fun i : Fin 3 => evalTerm (v :> y :> A :> ![z]) eO
            (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> &1 :> #1 :> ![]) i)) = ![v, F, y] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact imp_congr (eval_value_dfn hZFC v F y) Iff.rfl
      simp only [hv, forall_eq]
    refine (hO z).trans ?_
    rw [hφO]
    exact ⟨And.right, fun h => ⟨h C ⟨hx₀, fun y hy => (valueSet_mem_codomain hZFC hF hy).1⟩, h⟩⟩
  -- 2. Construct the unique recursion function `r : ω → C` via Separation on `ω × C`
  let φr : SetTheorySemiproposition 1 :=
    “p. ∀ s, ((∃ q, !(Rewriting.emb kpair.dfn) q &0 &1 ∧ q ∈ s) ∧
        ∀ t ∈ &2, ∀ y ∈ &3, ∀ q, !(Rewriting.emb kpair.dfn) q t y → q ∈ s →
          ∀ t', !(Rewriting.emb succ.dfn) t' t →
            ∀ y', !(Rewriting.emb value.dfn) y' &4 y →
              ∀ q', !(Rewriting.emb kpair.dfn) q' t' y' → q' ∈ s) → p ∈ s”
  let er : ℕ → M := fun k =>
    if k = 0 then emptySet hZFC
    else if k = 1 then x₀
    else if k = 2 then ωSet hZFC
    else if k = 3 then C
    else F
  let Good (s : M) : Prop :=
    mem (kpairSet hZFC (emptySet hZFC) x₀) s ∧
    ∀ t, mem t (ωSet hZFC) → ∀ y, mem y C →
      mem (kpairSet hZFC t y) s → mem (kpairSet hZFC (succSet hZFC t) (valueSet hZFC F y)) s
  obtain ⟨r, hr⟩ := zfc_sep hZFC φr er (prodSet hZFC (ωSet hZFC) C)
  have hrSpec : ∀ p, mem p r ↔ mem p (prodSet hZFC (ωSet hZFC) C) ∧ ∀ s, Good s → mem p s := by
    intro p
    refine (hr p).trans (and_congr_right fun _ => ?_)
    dsimp only [φr]
    apply forall_congr'; intro s
    rw [evalForm_imply, evalForm_op_mem]
    refine imp_congr (and_congr ?_ ?_) Iff.rfl
    · constructor
      · rintro ⟨q, hq, hqs⟩
        rw [evalForm_subst, evalForm_emb] at hq
        rw [evalForm_op_mem] at hqs
        have hb : (fun i : Fin 3 => evalTerm (q :> s :> ![p]) er
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> &0 :> &1 :> ![]) i)) = ![q, emptySet hZFC, x₀] := by
          funext i; fin_cases i <;> rfl
        rw [hb] at hq
        exact (eval_kpair_dfn hZFC q _ _).mp hq ▸ hqs
      · intro h0s
        refine ⟨kpairSet hZFC (emptySet hZFC) x₀, ?_, ?_⟩
        · rw [evalForm_subst, evalForm_emb]
          have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC (emptySet hZFC) x₀ :> s :> ![p]) er
              (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> &0 :> &1 :> ![]) i)) =
              ![kpairSet hZFC (emptySet hZFC) x₀, emptySet hZFC, x₀] := by
            funext i; fin_cases i <;> rfl
          rw [hb]; exact (eval_kpair_dfn hZFC _ _ _).mpr rfl
        · rw [evalForm_op_mem]; exact h0s
    · rw [evalForm_ballMem]
      apply forall_congr'; intro t; apply imp_congr Iff.rfl
      rw [evalForm_ballMem]
      apply forall_congr'; intro y; apply imp_congr Iff.rfl
      trans (∀ q, q = kpairSet hZFC t y → mem q s →
          mem (kpairSet hZFC (succSet hZFC t) (valueSet hZFC F y)) s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro q
      rw [evalForm_imply, evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
      have hbk : (fun i : Fin 3 => evalTerm (q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 5) :> #2 :> #1 :> ![]) i)) = ![q, t, y] := by
        funext i; fin_cases i <;> rfl
      rw [hbk]
      refine imp_congr (eval_kpair_dfn hZFC q t y) (imp_congr Iff.rfl ?_)
      trans (∀ t', t' = succSet hZFC t → mem (kpairSet hZFC t' (valueSet hZFC F y)) s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro t'
      rw [evalForm_imply, evalForm_subst, evalForm_emb]
      have hbs : (fun i : Fin 2 => evalTerm (t' :> q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 6) :> #3 :> ![]) i)) = ![t', t] := by
        funext i; fin_cases i <;> rfl
      rw [hbs]
      refine imp_congr (eval_succ_dfn hZFC t' t) ?_
      trans (∀ y', y' = valueSet hZFC F y → mem (kpairSet hZFC t' y') s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro y'
      rw [evalForm_imply, evalForm_subst, evalForm_emb]
      have hbv : (fun i : Fin 3 => evalTerm (y' :> t' :> q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 7) :> &4 :> #3 :> ![]) i)) = ![y', F, y] := by
        funext i; fin_cases i <;> rfl
      rw [hbv]
      refine imp_congr (eval_value_dfn hZFC y' F y) ?_
      trans (∀ q', q' = kpairSet hZFC t' y' → mem q' s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro q'
      rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
      have hbq' : (fun i : Fin 3 => evalTerm (q' :> y' :> t' :> q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 8) :> #2 :> #1 :> ![]) i)) = ![q', t', y'] := by
        funext i; fin_cases i <;> rfl
      rw [hbq']; exact imp_congr (eval_kpair_dfn hZFC q' t' y') Iff.rfl
  have hrGood : Good r := by
    refine ⟨(hrSpec _).mpr ⟨(mem_prodSet hZFC _ _ _).mpr ⟨emptySet hZFC, emptySet_mem_ω hZFC, x₀, hx₀, rfl⟩,
        fun s hs => hs.1⟩, fun t ht y hy hty => (hrSpec _).mpr ⟨?_, fun s hs => ?_⟩⟩
    · exact (mem_prodSet hZFC _ _ _).mpr ⟨succSet hZFC t, succSet_mem_ω hZFC ht,
        valueSet hZFC F y, (valueSet_mem_codomain hZFC hF hy).1, rfl⟩
    · exact hs.2 t ht y hy (((hrSpec _).mp hty).2 s hs)
  have hdel : ∀ q : M, ∃ r' : M, ∀ p, mem p r' ↔ mem p r ∧ p ≠ q := by
    intro q
    let φd : SetTheorySemiproposition 1 := “p. p ≠ &0”
    obtain ⟨r', hr'⟩ := zfc_sep hZFC φd (fun _ => q) r
    refine ⟨r', fun p => (hr' p).trans (and_congr_right fun _ => ?_)⟩
    dsimp only [φd]
    rw [evalForm_neg, evalForm_op_eq]; rfl
  -- Prove `∀ t ∈ ω, ∃! y, mem (kpair t y) r` by induction on `ω`
  let φJ : SetTheorySemiproposition 1 :=
    “t. ∃! y, ∃ q, !(Rewriting.emb kpair.dfn) q t y ∧ q ∈ &0”
  have hφJ : ∀ t, evalForm Eq mem ![t] (fun _ => r) φJ ↔ ∃! y, mem (kpairSet hZFC t y) r := by
    intro t
    dsimp only [φJ]
    rw [evalForm_existsUnique]
    apply existsUnique_congr; intro y
    change (∃ q, evalForm Eq mem (q :> y :> ![t]) (fun _ => r) _ ∧
      evalForm Eq mem (q :> y :> ![t]) (fun _ => r) _) ↔ _
    constructor
    · rintro ⟨q, hq, hqr⟩
      rw [evalForm_subst, evalForm_emb] at hq
      rw [evalForm_op_mem] at hqr
      have hb : (fun i : Fin 3 => evalTerm (q :> y :> ![t]) (fun _ : ℕ => r)
          (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #2 :> #1 :> ![]) i)) = ![q, t, y] := by
        funext i; fin_cases i <;> rfl
      rw [hb] at hq
      exact (eval_kpair_dfn hZFC q t y).mp hq ▸ hqr
    · intro hy
      refine ⟨kpairSet hZFC t y, ?_, ?_⟩
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC t y :> y :> ![t]) (fun _ : ℕ => r)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #2 :> #1 :> ![]) i)) = ![kpairSet hZFC t y, t, y] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact (eval_kpair_dfn hZFC _ t y).mpr rfl
      · rw [evalForm_op_mem]; exact hy
  have hrUniq : ∀ t, mem t (ωSet hZFC) → ∃! y, mem (kpairSet hZFC t y) r := by
    intro t ht
    refine (hφJ t).mp (ω_ind hZFC φJ (fun _ => r) ?_ ?_ t ht)
    · rw [hφJ]
      refine ⟨x₀, hrGood.1, fun y hy => ?_⟩
      by_contra hne
      obtain ⟨r', hr'⟩ := hdel (kpairSet hZFC (emptySet hZFC) y)
      have hr'Good : Good r' := by
        refine ⟨(hr' _).mpr ⟨hrGood.1, fun heq => hne (kpairSet_inj hZFC heq).2.symm⟩,
          fun u hu w hw huw => (hr' _).mpr ⟨hrGood.2 u hu w hw ((hr' _).mp huw).1, fun heq =>
            succSet_ne_emptySet hZFC u (kpairSet_inj hZFC heq).1⟩⟩
      exact ((hr' _).mp (((hrSpec _).mp hy).2 r' hr'Good)).2 rfl
    · intro u hu ih
      rw [hφJ] at ih ⊢
      obtain ⟨y, hy, hyUniq⟩ := ih
      have hyC : mem y C := by
        obtain ⟨_, _, y', hy'C, heq⟩ := (mem_prodSet hZFC _ _ _).mp ((hrSpec _).mp hy).1
        exact (kpairSet_inj hZFC heq).2 ▸ hy'C
      refine ⟨valueSet hZFC F y, hrGood.2 u hu y hyC hy, fun z hz => ?_⟩
      by_contra hne
      obtain ⟨r', hr'⟩ := hdel (kpairSet hZFC (succSet hZFC u) z)
      have hr'Good : Good r' := by
        refine ⟨(hr' _).mpr ⟨hrGood.1, fun heq => succSet_ne_emptySet hZFC u (kpairSet_inj hZFC heq).1.symm⟩,
          fun v hv w hw hvw => (hr' _).mpr ⟨hrGood.2 v hv w hw ((hr' _).mp hvw).1, fun heq => ?_⟩⟩
        have ⟨hvu, hzw⟩ := kpairSet_inj hZFC heq
        have hveq : v = u := succSet_inj hZFC hvu
        subst hveq
        have hweq : w = y := hyUniq w ((hr' _).mp hvw).1
        subst hweq
        exact hne hzw.symm
      exact ((hr' _).mp (((hrSpec _).mp hz).2 r' hr'Good)).2 rfl
  have hrFunc : IsFuncModel hZFC r (ωSet hZFC) C :=
    ⟨fun p hp => ((hrSpec p).mp hp).1, hrUniq⟩
  have hr0 : valueSet hZFC r (emptySet hZFC) = x₀ :=
    valueSet_eq_of_unique hZFC hrGood.1 fun y hy => by
      obtain ⟨y₀, hy₀, huniq⟩ := hrUniq (emptySet hZFC) (emptySet_mem_ω hZFC)
      rw [huniq y hy, ← huniq x₀ hrGood.1]
  have hrStep : ∀ t, mem t (ωSet hZFC) →
      valueSet hZFC r (succSet hZFC t) = valueSet hZFC F (valueSet hZFC r t) := by
    intro t ht
    have ⟨hrtC, hrtMem⟩ := valueSet_mem_codomain hZFC hrFunc ht
    have hsuccMem := hrGood.2 t ht (valueSet hZFC r t) hrtC hrtMem
    apply valueSet_eq_of_unique hZFC hsuccMem
    intro y hy
    obtain ⟨y₀, _, huniq⟩ := hrUniq (succSet hZFC t) (succSet_mem_ω hZFC ht)
    rw [huniq y hy, ← huniq _ hsuccMem]
  -- 3. Prove `mem h O ↔ ∃ r' ... ∧ ∃ t ∈ ω, r'(t) = h`
  refine ⟨O, hOspec, fun h => ⟨?_, ?_⟩⟩
  · intro hhO
    -- `R = range(r) ∩ C` is closed under `F` and contains `x₀`
    let φR : SetTheorySemiproposition 1 :=
      “y. ∃ t ∈ &0, ∃ q, !(Rewriting.emb kpair.dfn) q t y ∧ q ∈ &1”
    obtain ⟨R, hR⟩ := zfc_sep hZFC φR (fun k => if k = 0 then ωSet hZFC else r) C
    have hRmem : ∀ y, mem y R ↔ mem y C ∧ ∃ t, mem t (ωSet hZFC) ∧ valueSet hZFC r t = y := by
      intro y
      refine (hR y).trans (and_congr_right fun _ => ?_)
      dsimp only [φR]
      rw [evalForm_bexsMem]
      apply exists_congr; intro t; apply and_congr_right; intro ht
      change (∃ q, evalForm Eq mem (q :> t :> ![y]) (fun k => if k = 0 then ωSet hZFC else r) _ ∧
        evalForm Eq mem (q :> t :> ![y]) (fun k => if k = 0 then ωSet hZFC else r) _) ↔ _
      constructor
      · rintro ⟨q, hq, hqr⟩
        rw [evalForm_subst, evalForm_emb] at hq
        rw [evalForm_op_mem] at hqr
        have hb : (fun i : Fin 3 => evalTerm (q :> t :> ![y]) (fun k => if k = 0 then ωSet hZFC else r)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) = ![q, t, y] := by
          funext i; fin_cases i <;> rfl
        rw [hb] at hq
        have hty : mem (kpairSet hZFC t y) r := (eval_kpair_dfn hZFC q t y).mp hq ▸ hqr
        obtain ⟨y₀, hy₀, huniq⟩ := hrUniq t ht
        rw [valueSet_eq_of_unique hZFC hy₀ huniq, ← huniq y hty]
      · rintro rfl
        refine ⟨kpairSet hZFC t (valueSet hZFC r t), ?_, ?_⟩
        · rw [evalForm_subst, evalForm_emb]
          have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC t (valueSet hZFC r t) :> t :> ![valueSet hZFC r t])
              (fun k => if k = 0 then ωSet hZFC else r)
              (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
              ![kpairSet hZFC t (valueSet hZFC r t), t, valueSet hZFC r t] := by
            funext i; fin_cases i <;> rfl
          rw [hb]; exact (eval_kpair_dfn hZFC _ _ _).mpr rfl
        · rw [evalForm_op_mem]; exact (valueSet_mem_codomain hZFC hrFunc ht).2
    have hRclosed : mem x₀ R ∧ ∀ y, mem y R → mem (valueSet hZFC F y) R := by
      refine ⟨(hRmem x₀).mpr ⟨hx₀, emptySet hZFC, emptySet_mem_ω hZFC, hr0⟩, fun y hy => ?_⟩
      obtain ⟨hyC, t, ht, rfl⟩ := (hRmem y).mp hy
      exact (hRmem _).mpr ⟨(valueSet_mem_codomain hZFC hF hyC).1,
        succSet hZFC t, succSet_mem_ω hZFC ht, hrStep t ht⟩
    obtain ⟨_, t, ht, hrt⟩ := (hRmem h).mp ((hOspec h).mp hhO R hRclosed)
    exact ⟨r, hrFunc, hr0, hrStep, t, ht, hrt⟩
  · rintro ⟨r', _, hr'0, hr'Step, t₀, ht₀, rfl⟩
    rw [hOspec]
    intro A ⟨hx₀A, hAclosed⟩
    let φA : SetTheorySemiproposition 1 :=
      “t. ∀ v, !(Rewriting.emb value.dfn) v &0 t → v ∈ &1”
    have hφA : ∀ t, evalForm Eq mem ![t] (fun k => if k = 0 then r' else A) φA ↔
        mem (valueSet hZFC r' t) A := by
      intro t
      dsimp only [φA]
      trans (∀ v, v = valueSet hZFC r' t → mem v A)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro v
      rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
      have hb : (fun i : Fin 3 => evalTerm (v :> ![t]) (fun k => if k = 0 then r' else A)
          (((#0 : Semiterm ℒₛₑₜ ℕ 2) :> &0 :> #1 :> ![]) i)) = ![v, r', t] := by
        funext i; fin_cases i <;> rfl
      rw [hb]; exact imp_congr (eval_value_dfn hZFC v r' t) Iff.rfl
    refine (hφA t₀).mp (ω_ind hZFC φA (fun k => if k = 0 then r' else A) ?_ ?_ t₀ ht₀)
    · rw [hφA, hr'0]; exact hx₀A
    · intro t ht iht
      rw [hφA] at iht ⊢
      rw [hr'Step t ht]
      exact hAclosed _ iht

private lemma eval_orbit (hZFC : ModelsZFC M mem) {C x₀ F O : M}
    (hF : IsFuncModel hZFC F C C)
    (hO : ∀ z, mem z O ↔
      ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A)
    (X : M) :
    evalForm Eq mem ![X, F, x₀] Empty.elim orbit ↔ X = O := by
  unfold orbit
  trans (True ∧ ∀ z, mem z X ↔ ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A)
  · refine and_congr ?_ ?_
    · rw [evalForm_nestFormulae_unique mem ![X, F, x₀] Empty.elim IsFunction.dfn _ ![F]]
      · exact iff_true_intro ((eval_IsFunction_dfn hZFC F).mpr ⟨C, C, hF⟩)
      · intro i a; fin_cases i; exact evalForm_op_eq mem _ _ _ _
    · apply forall_congr'; intro z
      rw [evalForm_iff]
      refine iff_congr ?_ ?_
      · exact evalForm_faf_mem mem (z :> ![X, F, x₀]) Empty.elim _ _ z X
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
      · apply forall_congr'; intro A
        rw [evalForm_imply]
        let bA := A :> z :> ![X, F, x₀]
        refine imp_congr (and_congr ?_ ?_) ?_
        · exact evalForm_faf_mem mem bA Empty.elim _ _ x₀ A
            (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
        · rw [evalForm_faf_ball mem bA Empty.elim _ _ A (fun _ => evalForm_op_eq mem _ _ _ _)]
          apply forall_congr'; intro y; apply imp_congr Iff.rfl
          exact evalForm_faf_mem mem (y :> A :> bA) Empty.elim _ _ (valueSet hZFC F y) A
            (fun v => by
              rw [evalForm_nestFormulaeFunc_unique mem v (y :> A :> bA) Empty.elim value.dfn _ ![F, y]]
              · exact eval_value_dfn hZFC v F y
              · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
            (fun _ => evalForm_op_eq mem _ _ _ _)
        · exact evalForm_faf_mem mem bA Empty.elim _ _ z A
            (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
  · simp only [true_and]
    constructor
    · intro h
      apply zfc_ext hZFC
      intro z
      exact (h z).trans (hO z).symm
    · rintro rfl z
      exact hO z

-- Equivalence of `halts M_tm` and `history n M_tm` in EVERY model `(M, mem) ⊧ 𝗭𝗙𝗖`!
private def historySentence (n : ℕ) [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : SetTheorySentence :=
  f“∃ r ∈ !function.dfn (!(configSet (n + 1))) (!isω),
    !value.dfn r (!zero) = (!initialConfig) ∧
    (∀ t ∈ !isω, !value.dfn r (!succ.dfn t) =
      !value.dfn (!(nextStep (n + 1) (instructionTable M_tm))) (!value.dfn r t)) ∧
    ∃ t ∈ !isω, ∃ m ∈ !integers, ∃ g ∈ !function.dfn (!(numeral 2)) (!integers),
      !value.dfn r t = !kpair.dfn (!(numeral n)) (!kpair.dfn m g)”

private lemma models_halts_iff_history (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    ModelsSentence M mem (halts M_tm) ↔ ModelsSentence M mem (historySentence n M_tm) := by
  let C := configSetVal hZFC (n + 1)
  let x₀ := initialConfigSet hZFC
  let F := nextStepSet hZFC M_tm
  have hx₀ : mem x₀ C := initialConfigSet_mem hZFC n
  have hF : IsFuncModel hZFC F C C := nextStepSet_isFunc hZFC M_tm
  obtain ⟨O, hOspec, hOiff⟩ := zfc_orbit_iff_history hZFC hx₀ hF
  -- Common nested-constant helpers in arbitrary context `b`
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hω : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (isω.nestFormulaeFunc ![]) ↔
      x = ωSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim isω _ ![]]
    · exact eval_isω hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (r : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral r).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC r := fun r {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral r) _ ![]]
    · exact eval_numeral hZFC r x
    · intro j; exact j.elim0
  have hC : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = C := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet hZFC (n + 1) x
    · intro j; exact j.elim0
  have hFdfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim ((nextStep (n + 1) (instructionTable M_tm)).nestFormulaeFunc ![]) ↔
        x = F := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (nextStep (n + 1) (instructionTable M_tm)) _ ![]]
    · exact eval_nextStep hZFC M_tm x
    · intro j; exact j.elim0
  have hx₀dfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim (initialConfig.nestFormulaeFunc ![]) ↔ x = x₀ := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim initialConfig _ ![]]
    · exact eval_initialConfig hZFC x
    · intro j; exact j.elim0
  have h0dfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim (zero.nestFormulaeFunc ![]) ↔ x = emptySet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim zero _ ![]]
    · exact eq_emptySet_iff hZFC x
    · intro j; exact j.elim0
  have hTapeSet : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim
        (function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]) ↔
        x = functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC) := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim function.dfn _
      ![numeralSet hZFC 2, integersSet hZFC]]
    · exact eval_function_dfn hZFC x _ _
    · intro i a; fin_cases i
      · exact hnum 2 b a
      · exact hZ b a
  -- 1. Evaluate `halts M_tm`
  have hHalts : ModelsSentence M mem (halts M_tm) ↔
      ∃ m, mem m (integersSet hZFC) ∧
        ∃ g, mem g (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) ∧
          mem (kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g)) O := by
    unfold ModelsSentence halts
    rw [evalForm_faf_bexs mem Fin.elim0 Empty.elim _ _ (integersSet hZFC) (fun x => hZ _ x)]
    apply exists_congr; intro m; apply and_congr_right; intro _
    rw [evalForm_faf_bexs mem (m :> integersSet hZFC :> Fin.elim0) Empty.elim _ _
      (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) (fun x => hTapeSet _ x)]
    apply exists_congr; intro g; apply and_congr_right; intro _
    let b := g :> functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC) :> m :> integersSet hZFC :> Fin.elim0
    exact evalForm_faf_mem mem b Empty.elim _ _
      (kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g)) O
      (fun k => by
        rw [evalForm_nestFormulaeFunc_unique mem k b Empty.elim kpair.dfn _
          ![numeralSet hZFC n, kpairSet hZFC m g]]
        · exact eval_kpair_dfn hZFC k _ _
        · intro i a; fin_cases i
          · exact hnum n b a
          · change evalForm Eq mem (a :> b) Empty.elim (kpair.dfn.nestFormulaeFunc ![“#0 = #3”, “#0 = #1”]) ↔ _
            rw [evalForm_nestFormulaeFunc_unique mem a b Empty.elim kpair.dfn _ ![m, g]]
            · exact eval_kpair_dfn hZFC a m g
            · intro j c; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
      (fun X => by
        rw [evalForm_nestFormulaeFunc_unique mem X (_ :> b) Empty.elim orbit _ ![F, x₀]]
        · exact eval_orbit hZFC hF hOspec X
        · intro i a; fin_cases i
          · exact hFdfn (_ :> b) a
          · exact hx₀dfn (_ :> b) a)
  -- 2. Evaluate `historySentence n M_tm`
  have hHist : ModelsSentence M mem (historySentence n M_tm) ↔
      ∃ r, IsFuncModel hZFC r (ωSet hZFC) C ∧
        valueSet hZFC r (emptySet hZFC) = x₀ ∧
        (∀ t, mem t (ωSet hZFC) → valueSet hZFC r (succSet hZFC t) = valueSet hZFC F (valueSet hZFC r t)) ∧
        ∃ t, mem t (ωSet hZFC) ∧ ∃ m, mem m (integersSet hZFC) ∧
          ∃ g, mem g (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) ∧
            valueSet hZFC r t = kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g) := by
    unfold ModelsSentence historySentence
    rw [evalForm_faf_bexs mem Fin.elim0 Empty.elim _ _ (functionSet hZFC C (ωSet hZFC)) (fun x => by
      rw [evalForm_nestFormulaeFunc_unique mem x Fin.elim0 Empty.elim function.dfn _ ![C, ωSet hZFC]]
      · exact eval_function_dfn hZFC x C (ωSet hZFC)
      · intro i a; fin_cases i
        · exact hC Fin.elim0 a
        · exact hω Fin.elim0 a)]
    apply exists_congr; intro r
    rw [mem_functionSet hZFC]
    apply and_congr_right; intro _
    let br := r :> functionSet hZFC C (ωSet hZFC) :> Fin.elim0
    refine and_congr ?_ (and_congr ?_ ?_)
    · -- `r(0) = x₀`
      exact evalForm_faf_eq mem br Empty.elim _ _ (valueSet hZFC r (emptySet hZFC)) x₀
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v br Empty.elim value.dfn _ ![r, emptySet hZFC]]
          · exact eval_value_dfn hZFC v r _
          · intro i a; fin_cases i
            · exact evalForm_op_eq mem _ _ _ _
            · exact h0dfn br a)
        (fun x => hx₀dfn (_ :> br) x)
    · -- `∀ t ∈ ω, r(succ t) = F(r(t))`
      rw [evalForm_faf_ball mem br Empty.elim _ _ (ωSet hZFC) (fun x => hω br x)]
      apply forall_congr'; intro t; apply imp_congr Iff.rfl
      let bt := t :> ωSet hZFC :> br
      exact evalForm_faf_eq mem bt Empty.elim _ _
        (valueSet hZFC r (succSet hZFC t)) (valueSet hZFC F (valueSet hZFC r t))
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v bt Empty.elim value.dfn _ ![r, succSet hZFC t]]
          · exact eval_value_dfn hZFC v r _
          · intro i a; fin_cases i
            · exact evalForm_op_eq mem _ _ _ _
            · change evalForm Eq mem (a :> bt) Empty.elim (succ.dfn.nestFormulaeFunc ![“#0 = #1”]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a bt Empty.elim succ.dfn _ ![t]]
              · exact eval_succ_dfn hZFC a t
              · intro j c; fin_cases j; exact evalForm_op_eq mem _ _ _ _)
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v (_ :> bt) Empty.elim value.dfn _ ![F, valueSet hZFC r t]]
          · exact eval_value_dfn hZFC v F _
          · intro i a; fin_cases i
            · exact hFdfn (_ :> bt) a
            · change evalForm Eq mem (a :> _ :> bt) Empty.elim (value.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #2”]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a (_ :> bt) Empty.elim value.dfn _ ![r, t]]
              · exact eval_value_dfn hZFC a r t
              · intro j c; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
    · -- `∃ t ∈ ω, ∃ m ∈ ℤ, ∃ g ∈ 2^ℤ, r(t) = ⟨n, ⟨m, g⟩⟩`
      rw [evalForm_faf_bexs mem br Empty.elim _ _ (ωSet hZFC) (fun x => hω br x)]
      apply exists_congr; intro t; apply and_congr_right; intro _
      let bt := t :> ωSet hZFC :> br
      rw [evalForm_faf_bexs mem bt Empty.elim _ _ (integersSet hZFC) (fun x => hZ bt x)]
      apply exists_congr; intro m; apply and_congr_right; intro _
      let bm := m :> integersSet hZFC :> bt
      rw [evalForm_faf_bexs mem bm Empty.elim _ _
        (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) (fun x => hTapeSet bm x)]
      apply exists_congr; intro g; apply and_congr_right; intro _
      let bg := g :> functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC) :> bm
      exact evalForm_faf_eq mem bg Empty.elim _ _
        (valueSet hZFC r t) (kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g))
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v bg Empty.elim value.dfn _ ![r, t]]
          · exact eval_value_dfn hZFC v r t
          · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
        (fun k => by
          rw [evalForm_nestFormulaeFunc_unique mem k (_ :> bg) Empty.elim kpair.dfn _
            ![numeralSet hZFC n, kpairSet hZFC m g]]
          · exact eval_kpair_dfn hZFC k _ _
          · intro i a; fin_cases i
            · exact hnum n (_ :> bg) a
            · change evalForm Eq mem (a :> _ :> bg) Empty.elim (kpair.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #2”]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a (_ :> bg) Empty.elim kpair.dfn _ ![m, g]]
              · exact eval_kpair_dfn hZFC a m g
              · intro j c; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
  -- 3. Combine `hHalts`, `hHist`, and `hOiff`!
  rw [hHalts, hHist]
  constructor
  · rintro ⟨m, hm, g, hg, hmemO⟩
    obtain ⟨r, hrFunc, hr0, hrStep, t, ht, hrt⟩ := (hOiff _).mp hmemO
    exact ⟨r, hrFunc, hr0, hrStep, t, ht, m, hm, g, hg, hrt⟩
  · rintro ⟨r, hrFunc, hr0, hrStep, t, ht, m, hm, g, hg, hrt⟩
    exact ⟨m, hm, g, hg, (hOiff _).mpr ⟨r, hrFunc, hr0, hrStep, t, ht, hrt⟩⟩

end ZFCModel

-- Final proof-system Modus Ponens / Modus Tollens via `Derivation.cut`
private lemma provable_mp {T : SetTheory} {φ ψ : SetTheorySentence}
    (himp : Entailment.Provable T (φ 🡒 ψ)) (hφ : Entailment.Provable T φ) :
    Entailment.Provable T ψ := by
  obtain ⟨⟨A₁, hA₁, d₁⟩⟩ := himp
  obtain ⟨⟨A₂, hA₂, d₂⟩⟩ := hφ
  obtain ⟨dem⟩ := derivation_em (Rewriting.emb ψ)
  have dψ_em : Derivation (⦃Rewriting.emb ψ⦄ + ⦃∼Rewriting.emb ψ⦄) :=
    Derivation.contraction dem (by
      intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; exact hx)
  have dφ' : Derivation ((∼A₂).map Rewriting.emb + ⦃Rewriting.emb φ⦄) :=
    Derivation.contraction d₂ (by
      intro x hx
      simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
        Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      tauto)
  have dand : Derivation (((∼A₂).map Rewriting.emb + ⦃Rewriting.emb ψ⦄) +
      ⦃Rewriting.emb φ ⋏ ∼Rewriting.emb ψ⦄) :=
    Derivation.and
      (Derivation.contraction dφ' (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto))
      (Derivation.contraction dψ_em (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto))
  have himp' : Derivation ((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ ⋏ ∼Rewriting.emb ψ)⦄) := by
    refine Derivation.contraction d₁ ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
      Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    rcases hx with rfl | hmem
    · right
      change (Rew.emb ▹ (∼φ ⋎ ψ)) = ∼Rewriting.emb φ ⋎ ∼(∼Rewriting.emb ψ)
      rw [double_neg]
      change (Rew.emb ▹ ∼φ) ⋎ (Rew.emb ▹ ψ) = _
      rw [rew_neg]
    · left; exact hmem
  have dcut : Derivation (((∼A₂).map Rewriting.emb + ⦃Rewriting.emb ψ⦄) + (∼A₁).map Rewriting.emb) :=
    Derivation.cut (φ := Rewriting.emb φ ⋏ ∼Rewriting.emb ψ) dand himp'
  refine ⟨⟨A₁ + A₂, fun χ hχ => by
      rcases Multiset.mem_add.mp hχ with h1 | h2
      · exact hA₁ χ h1
      · exact hA₂ χ h2, ?_⟩⟩
  change Derivation ((⦃ψ⦄ + ∼(A₁ + A₂)).map Rewriting.emb)
  refine Derivation.contraction dcut ?_
  intro x hx
  simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
    Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
  have hneg_add : ∼(A₁ + A₂) = ∼A₁ + ∼A₂ := Multiset.map_add _ A₁ A₂
  rw [hneg_add, Multiset.map_add]
  simp only [Multiset.mem_add]
  tauto

private lemma provable_mt {T : SetTheory} {φ ψ : SetTheorySentence}
    (himp : Entailment.Provable T (ψ 🡒 φ)) (hneg : Entailment.Provable T (∼φ)) :
    Entailment.Provable T (∼ψ) := by
  have hcontra : Entailment.Provable T (∼φ 🡒 ∼ψ) := by
    obtain ⟨⟨A, hA, d⟩⟩ := himp
    obtain ⟨dem1⟩ := derivation_em (Rewriting.emb φ)
    obtain ⟨dem2⟩ := derivation_em (Rewriting.emb ψ)
    refine ⟨⟨A, hA, ?_⟩⟩
    change Derivation ((⦃∼φ 🡒 ∼ψ⦄ + ∼A).map Rewriting.emb)
    have dor : Derivation (⦃∼(∼Rewriting.emb φ) ⋎ ∼Rewriting.emb ψ⦄ + (∼A).map Rewriting.emb) := by
      -- Since `∼(∼φ) = φ`, `∼φ 🡒 ∼ψ` is `φ ⋎ ∼ψ`, equivalent to `∼ψ ⋎ φ = ψ 🡒 φ`!
      have dand : Derivation (⦃Rewriting.emb φ, ∼Rewriting.emb ψ⦄ +
          ⦃Rewriting.emb ψ ⋏ ∼Rewriting.emb φ⦄) :=
        Derivation.and
          (Derivation.contraction dem2 (by
            intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto))
          (Derivation.contraction dem1 (by
            intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto))
      have d1 : Derivation ((∼A).map Rewriting.emb + ⦃∼(Rewriting.emb ψ ⋏ ∼Rewriting.emb φ)⦄) := by
        refine Derivation.contraction d ?_
        intro x hx
        simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
          Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | hmem
        · right
          change (Rew.emb ▹ (∼ψ ⋎ φ)) = ∼Rewriting.emb ψ ⋎ ∼(∼Rewriting.emb φ)
          rw [double_neg]
          change (Rew.emb ▹ ∼ψ) ⋎ (Rew.emb ▹ φ) = _
          rw [rew_neg]
        · left; exact hmem
      have dcut : Derivation (⦃Rewriting.emb φ, ∼Rewriting.emb ψ⦄ + (∼A).map Rewriting.emb) :=
        Derivation.cut (φ := Rewriting.emb ψ ⋏ ∼Rewriting.emb φ) dand d1
      have dcut' : Derivation ((∼A).map Rewriting.emb + ⦃∼(∼Rewriting.emb φ), ∼Rewriting.emb ψ⦄) := by
        rw [double_neg]
        exact Derivation.contraction dcut (by
          intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
      exact Derivation.contraction (Derivation.or dcut') (by
        intro x hx; simp only [atom_eq_singleton, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢; tauto)
    refine Derivation.contraction dor ?_
    intro x hx
    simp only [atom_eq_singleton, Multiset.map_add, Multiset.map_singleton,
      Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    rcases hx with rfl | hmem
    · left
      change ∼(∼Rewriting.emb φ) ⋎ ∼Rewriting.emb ψ = (Rew.emb ▹ ∼(∼φ)) ⋎ (Rew.emb ▹ ∼ψ)
      rw [rew_neg, rew_neg, rew_neg]
    · right; exact hmem
  exact provable_mp hcontra hneg

end OMA.P_Constant14_c14_upper_bound_R2_H1

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R2.H1 := by
  intro n _ M_tm
  have hfwd : Entailment.Provable 𝗭𝗙𝗖 (halts M_tm 🡒 OMA.P_Constant14_c14_upper_bound_R2_H1.historySentence n M_tm) :=
    OMA.P_Constant14_c14_upper_bound_R2_H1.zfc_complete _ fun M mem hZFC =>
      (OMA.P_Constant14_c14_upper_bound_R2_H1.evalForm_imply Eq mem Fin.elim0 Empty.elim _ _).mpr
        (OMA.P_Constant14_c14_upper_bound_R2_H1.models_halts_iff_history hZFC M_tm).mp
  have hbwd : Entailment.Provable 𝗭𝗙𝗖 (OMA.P_Constant14_c14_upper_bound_R2_H1.historySentence n M_tm 🡒 halts M_tm) :=
    OMA.P_Constant14_c14_upper_bound_R2_H1.zfc_complete _ fun M mem hZFC =>
      (OMA.P_Constant14_c14_upper_bound_R2_H1.evalForm_imply Eq mem Fin.elim0 Empty.elim _ _).mpr
        (OMA.P_Constant14_c14_upper_bound_R2_H1.models_halts_iff_history hZFC M_tm).mpr
  exact ⟨OMA.P_Constant14_c14_upper_bound_R2_H1.provable_mp hfwd,
         OMA.P_Constant14_c14_upper_bound_R2_H1.provable_mt hbwd⟩
