import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the internal unrefutability of the halting sentence of the K230 machine.

Assume that `𝗭𝗙` is consistent and proves that the machine does not halt. By H1 each model of `𝗭𝗙` has a
set-sized structure with the sentence `γ`; by H2 that structure defines a model of `𝗭𝗙`. H3 is the second
incompleteness theorem in the form for set models: some model of `𝗭𝗙` has no such structure.
This is a contradiction. The machine and its proof calculus occur only in H1, the interpretation of
set theory without extensionality only in H2, and self-reference only in H3.

The Tarski truth predicate `exEv` and the soundness of the calculus are proved below.
The Tarski-semantics lemmas are adapted from the ancestor reduction files.
-/

namespace OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14
open scoped Classical

/- ## Part 1: Zero-def Tarski Semantics & Structural Combinators -/

lemma exTv : ∃ tv : ∀ {V : Type} {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) →
      Semiterm ℒₛₑₜ ξ n → V,
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma tv_bvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i) = e i := exTv.choose_spec.1 e ε i

lemma tv_fvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x) = ε x := exTv.choose_spec.2 e ε x

lemma exEv : ∃ ev : ∀ {V : Type}, (V → V → Prop) →
      ∀ {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
        ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.and φ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.or φ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.all φ) ↔ ∀ d : V, ev mem (d :> e) ε φ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.exs φ) ↔ ∃ d : V, ev mem (d :> e) ε φ) :=
  ⟨fun {V} mem {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → V) → Prop)
        (fun {_} _ => True) (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d : V, ih (d :> e'))
        (fun {_} _ ih e' => ∃ d : V, ih (d :> e'))
        n φ e,
    fun {_} _ {_} {_} _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl⟩

lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

lemma ev_verum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

lemma ev_falsum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

lemma ev_rel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := exEv.choose_spec.2.2.1 mem e ε v

lemma ev_rel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.1 mem e ε v

lemma ev_nrel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1) := exEv.choose_spec.2.2.2.2.1 mem e ε v

lemma ev_nrel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
      ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.2.2.1 mem e ε v

lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋏ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_and_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.and φ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋎ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_or_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.or φ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∀¹ φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

lemma ev_all_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.all φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹ φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

lemma ev_exs_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.exs φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

lemma ev_eq_raw {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiformula ℒₛₑₜ Empty m) (e : Fin m → V),
      exEv.choose mem e Empty.elim φ ↔
        let tv {n : ℕ} (e' : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
          @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim)
        @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
          (fun _ => True) (fun _ => False)
          (fun r v e' => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun r v e' => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun _ _ a b e' => a e' ∧ b e') (fun _ _ a b e' => a e' ∨ b e')
          (fun _ a e' => ∀ d, a (d :> e')) (fun _ a e' => ∃ d, a (d :> e')) m φ e := by
  have htv : ∀ {k : ℕ} (e' : Fin k → V) (t : Semiterm ℒₛₑₜ Empty k),
      exTv.choose e' Empty.elim t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => exact tv_bvar e' Empty.elim i
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact ev_verum_raw mem e Empty.elim
  | falsum => intro e; exact ev_falsum_raw mem e Empty.elim
  | rel r v => intro e; cases r <;> simp only [ev_rel_eq, ev_rel_mem, htv]
  | nrel r v => intro e; cases r <;> simp only [ev_nrel_eq, ev_nrel_mem, htv]
  | and φ ψ ih1 ih2 => intro e; exact (ev_and_raw mem e Empty.elim φ ψ).trans (and_congr (ih1 e) (ih2 e))
  | or φ ψ ih1 ih2 => intro e; exact (ev_or_raw mem e Empty.elim φ ψ).trans (or_congr (ih1 e) (ih2 e))
  | all φ ih => intro e; exact (ev_all_raw mem e Empty.elim φ).trans (forall_congr' fun d => ih (d :> e))
  | exs φ ih => intro e; exact (ev_exs_raw mem e Empty.elim φ).trans (exists_congr fun d => ih (d :> e))

lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      exEv.choose mem e ε (∼φ) ↔ ¬ exEv.choose mem e ε φ
  | _, e, ε, Semiformula.verum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_verum_raw]; simp
  | _, e, ε, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_falsum_raw]; simp
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_rel_eq]
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_rel_mem]
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_nrel_eq]; exact not_not.symm
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_nrel_mem]; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by change exEv.choose mem e ε (Semiformula.or (∼φ) (∼ψ)) ↔ _; rw [ev_or_raw, ev_and_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by change exEv.choose mem e ε (Semiformula.and (∼φ) (∼ψ)) ↔ _; rw [ev_and_raw, ev_or_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by change exEv.choose mem e ε (Semiformula.exs (∼φ)) ↔ _; rw [ev_exs_raw, ev_all_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by change exEv.choose mem e ε (Semiformula.all (∼φ)) ↔ _; rw [ev_all_raw, ev_exs_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_exists.symm

lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡒 ψ) ↔ (exEv.choose mem e ε φ → exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε (∼φ ⋎ ψ) ↔ _; rw [ev_or, ev_neg, imp_iff_not_or]

lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡘 ψ) ↔ (exEv.choose mem e ε φ ↔ exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and, ev_imp, ev_imp]; exact iff_iff_implies_and_implies.symm

lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) =
      exTv.choose (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) t := by
  cases t with
  | bvar i => rw [tv_bvar]
  | fvar x => rw [tv_fvar]
  | func f _ => exact (f : Empty).elim

lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (d :> e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar (d :> e) ε i.succ).trans (tv_bvar e ε i).symm
  | fvar x => exact (tv_fvar (d :> e) ε x).trans (tv_fvar e ε x).symm
  | func f _ => exact (f : Empty).elim

lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    exEv.choose mem e₁ ε₁ φ ↔ exEv.choose mem e₂ ε₂ φ := by
  subst he hε; rfl

lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exEv.choose mem e ε (ω ▹ φ) ↔
        exEv.choose mem (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) φ
  | _, _, e, ε, _, Semiformula.verum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | _, _, e, ε, _, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_rel_eq, ev_rel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_rel_mem, ev_rel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_and_raw, ev_and_raw]; exact and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_or_raw, ev_or_raw]; exact or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.all (ω.q ▹ φ)) ↔ _
      rw [ev_all_raw, ev_all_raw]
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.exs (ω.q ▹ φ)) ↔ _
      rw [ev_exs_raw, ev_exs_raw]
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _

lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    exEv.choose mem e ε (φ ⇜ v) ↔ exEv.choose mem (fun i => exTv.choose e ε (v i)) ε φ := by
  change exEv.choose mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]; refine ev_congr mem φ rfl (funext fun x => tv_fvar e ε x)

lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq Semiterm.bvar) ↔ _
  rw [ev_rel_eq, tv_bvar, tv_bvar]
  change exTv.choose _ _ (#0) = exTv.choose _ _ (#1) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (exTv.choose e ε t) (exTv.choose e ε u) := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem Semiterm.bvar) ↔ _
  rw [ev_rel_mem, tv_bvar, tv_bvar]
  change mem (exTv.choose _ _ (#0)) (exTv.choose _ _ (#1)) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (exTv.choose e ε t) → exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball; rw [ev_all]
  refine forall_congr' fun d => ?_; rw [ev_imp, ev_mem_op, tv_bvar, tv_bShift]; rfl

lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (exTv.choose e ε t) ∧ exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs; rw [ev_exs]
  refine exists_congr fun d => ?_; rw [ev_and, ev_mem_op, tv_bvar, tv_bShift]; rfl

lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹! φ) ↔ ∃! d : V, exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) => exTv.choose (y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (y :> e) ε 0
    | succ j => exact tv_bvar (y :> e) ε j.succ
  rw [h1]; refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op, tv_bvar, tv_bvar]
  have h2 : (fun i : Fin (n + 1) => exTv.choose (z :> y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (z :> y :> e) ε 0
    | succ j => exact tv_bvar (z :> y :> e) ε j.succ.succ
  rw [h2]; rfl

lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isEmpty ⇜ ![t]) ↔ ∀ y : V, ¬ mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isEmpty; rw [ev_all]
  refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl

lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isNonempty ⇜ ![t]) ↔ ∃ y : V, mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isNonempty; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) ↔
        z = exTv.choose e Empty.elim u ∨ mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]; unfold isSucc; rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (exEv.choose mem e ε₁ φ ↔ exEv.choose mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → exTv.choose e ε₁ t = exTv.choose e ε₂ t := by
    intro n t e ε₁ ε₂ h; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]; exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro _ _ _ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => intro _ _ _ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, hvi 0, hvi 1]
    | mem => rw [ev_rel_mem, ev_rel_mem, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, hvi 0, hvi 1]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih => intro e ε₁ ε₂ h; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih => intro e ε₁ ε₂ h; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exEv.choose mem e Empty.elim (φ.toEmpty h) ↔ exEv.choose mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exTv.choose e Empty.elim (t.toEmpty ht) = exTv.choose e ε t := by
    intro m t ht e ε; cases t with
    | bvar i => rw [Semiterm.toEmpty, tv_bvar, tv_bvar]
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ e ε; rw [Semiformula.toEmpty, ev_verum, ev_verum_raw]
  | falsum => intro _ e ε; rw [Semiformula.toEmpty, ev_falsum, ev_falsum_raw]
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.eq _) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.mem _) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.eq _) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.mem _) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | and φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.and _ _) ↔ _; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.or _ _) ↔ _; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.all _) ↔ _; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.exs _) ↔ _; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih h (d :> e) ε

lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      exEv.choose mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, exEv.choose mem b ε φ
  | 0, φ, ε => ⟨fun h b => by rw [show b = Fin.elim0 from funext fun i => i.elim0]; exact h, fun h => h Fin.elim0⟩
  | k + 1, φ, ε => by
    change exEv.choose mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := funext fun i => by cases i using Fin.cases <;> rfl
      rw [hb]; exact (ev_all mem (fun i => b i.succ) ε φ).mp (h (fun i => b i.succ)) (b 0)
    · intro h b; exact (ev_all mem b ε φ).mpr fun d => h (d :> b)

lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _; rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']; rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]; rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]; rfl

lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    exEv.choose mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, exEv.choose mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl; rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'; rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val); rw [ev_rew] at hb
    have hcongr : exEv.choose mem Fin.elim0
        (fun x => exTv.choose (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔ exEv.choose mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt, tv_bvar]; exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b; rw [ev_rew]; exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)
lemma exRelativize (φP : SetTheorySemisentence 1) :
    ∃ rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m,
      ∀ {V : Type} (mem : V → V → Prop) (P : V → Prop),
        (∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP) →
        ∀ {ξ : Type} {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x})
          (ψ : Semiformula ℒₛₑₜ ξ m),
          exEv.choose mem (fun i => (e i).1) (fun x => (ε x).1) (rel ψ) ↔
          exEv.choose (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  let pAt0 : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ (m + 1) :=
    fun {ξ} {m} => Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim ▹ φP
  let rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m :=
    fun {ξ} {m} ψ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun n _ => Semiformula ℒₛₑₜ ξ n)
        Semiformula.verum Semiformula.falsum
        (fun r v => Semiformula.rel r v) (fun r v => Semiformula.nrel r v)
        (fun _ _ a b => Semiformula.and a b) (fun _ _ a b => Semiformula.or a b)
        (fun _ a => Semiformula.all (∼pAt0 ⋎ a)) (fun _ a => Semiformula.exs (pAt0 ⋏ a)) m ψ
  have htv : ∀ {V : Type} (P : V → Prop) {ξ : Type} {m : ℕ}
      (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      exTv.choose (fun i => (e i).1) (fun x => (ε x).1) t = (exTv.choose e ε t).1 := by
    intro V P ξ m e ε t; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]
    | func f _ => exact f.elim
  refine ⟨rel, ?_⟩
  intro V mem P hP ξ m e ε ψ
  induction ψ with
  | verum => change exEv.choose mem _ _ Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => change exEv.choose mem _ _ Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq => change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv P e ε (v 0), htv P e ε (v 1), Subtype.ext_iff]
    | mem => change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | nrel r v =>
    cases r with
    | eq => change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv P e ε (v 0), htv P e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem => change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | and ψ₁ ψ₂ ih1 ih2 => change exEv.choose mem _ _ (Semiformula.and (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_and_raw, ev_and_raw]; exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 => change exEv.choose mem _ _ (Semiformula.or (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_or_raw, ev_or_raw]; exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.all (∼pAt0 ⋎ rel ψ₁)) ↔ _
    rw [ev_all_raw, ev_all_raw]
    have hp0_iff : ∀ (d : V), exEv.choose mem (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1, ← hP d]
    constructor
    · intro h d
      have hd := (ev_or mem (d.1 :> fun i => (e i).1) (fun x => (ε x).1) _ _).mp (h d.1)
      rcases hd with hnp | hrel
      · exact False.elim ((ev_neg mem _ _ _).mp hnp ((hp0_iff d.1).mpr d.2))
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel; exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, hp0_iff d]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons]; exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.exs (pAt0 ⋏ rel ψ₁)) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    have hp0_iff : ∀ (d : V), exEv.choose mem (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1, ← hP d]
    constructor
    · rintro ⟨d, hd⟩
      rcases (ev_and mem _ _ _ _).mp hd with ⟨hp0, hrel⟩
      have hdP : P d := (hp0_iff d).mp hp0
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel; exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, (ev_and mem _ _ _ _).mpr ⟨(hp0_iff d.1).mpr d.2, ?_⟩⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons]; exact (ih (d :> e)).mpr hd

/- ## Part 2: `𝗭𝗙` Axioms, Kuratowski Pairs & Basic Set Operations -/

lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h; rw [ev_exs] at h; obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩; rw [ev_all] at he; have hy := he y
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hy; exact hy

lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_exs] at hxy; obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩; rw [ev_all] at hz; have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hw; exact hw

lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h; rw [ev_all] at h; intro x
  have hx := h x; rw [ev_exs] at hx; obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h; rw [ev_all] at h; intro x hx
  have h1 := h x; rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩; rw [ev_ballMem] at hymin
  have hmin := hymin z (by rw [tv_bvar]; exact hz)
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hmin; exact hmin

lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ exEv.choose mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_all] at h1
  have h2 := h1 x; rw [ev_exs] at h2; obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (and_congr Iff.rfl (ev_congr mem φ ?_ rfl))
  funext i; fin_cases i; exact tv_bvar _ _ 0

lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]; intro x; rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only; rw [ev_subst]; refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz; rw [ev_subst] at hz; apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom; rw [ev_all] at h2; have h3 := h2 X; rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3; refine ⟨Y, fun y => ?_⟩; rw [ev_all] at hY; have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]; refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

lemma no_self_mem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x : V) : ¬ mem x x := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨m, hms, hmMin⟩ := zf_found hZF s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs m).mp hms with rfl | rfl <;> exact hmMin m hms

lemma no_two_cycle {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {x y : V} (hxy : mem x y) :
    ¬ mem y x := by
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨m, hmd, hmMin⟩ := zf_found hZF d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

lemma exists_succ {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (u : V) :
    ∃ u' : V, ∀ z : V, mem z u' ↔ z = u ∨ mem z u := by
  obtain ⟨s, hs⟩ := zf_pair hZF u u
  obtain ⟨d, hd⟩ := zf_pair hZF s u
  obtain ⟨u', hu'⟩ := zf_union hZF d
  refine ⟨u', fun z => ?_⟩; rw [hu']
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzu)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨u, (hd u).mpr (Or.inr rfl), hzu⟩

lemma kpair_eval_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (p x y : V) :
    exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn ↔
      ∃ s d : V, (∀ w, mem w s ↔ w = x) ∧ (∀ w, mem w d ↔ w = x ∨ w = y) ∧
        (∀ w, mem w p ↔ w = s ∨ w = d) := by
  have hExt := zf_ext hZF; have hPair := zf_pair hZF
  have hDbl : ∀ a b c : V,
      exEv.choose mem ![a, b, c] Empty.elim SetTheory.doubleton.dfn ↔ ∀ w, mem w a ↔ w = b ∨ w = c := by
    intro a b c; unfold SetTheory.doubleton.dfn; rw [ev_all]
    refine forall_congr' fun w => ?_
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]; rfl
  have hSng : ∀ a b : V,
      exEv.choose mem ![a, b] Empty.elim SetTheory.singleton.dfn ↔ ∀ w, mem w a ↔ w = b := by
    intro a b; unfold SetTheory.singleton.dfn; rw [ev_subst]
    have h1 : (fun i : Fin 3 => exTv.choose ![a, b] Empty.elim ((![#0, #1, #1] : Fin 3 → _) i)) = ![a, b, b] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1, hDbl]; exact forall_congr' fun w => iff_congr Iff.rfl or_self_iff
  unfold SetTheory.kpair.dfn; rw [ev_all]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hPair x x; have hs' : ∀ w, mem w s ↔ w = x := fun w => (hs w).trans or_self_iff
    obtain ⟨d, hd⟩ := hPair x y
    have h1 := h s; rw [ev_imp, ev_subst] at h1
    have h1v : (fun i : Fin 2 => exTv.choose (s :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s, x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng] at h1; have h2 := h1 hs'; rw [ev_all] at h2
    have h3 := h2 d; rw [ev_imp, ev_subst] at h3
    have h3v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d, x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl] at h3; have h4 := h3 hd; rw [ev_subst] at h4
    have h4v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s, d] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl] at h4; exact ⟨s, d, hs', hd, h4⟩
  · rintro ⟨s, d, hs, hd, hp⟩ s'
    rw [ev_imp, ev_subst]
    have h1v : (fun i : Fin 2 => exTv.choose (s' :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s', x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng]; intro hs'
    have hs_eq : s' = s := (hExt s' s).mpr fun w => (hs' w).trans (hs w).symm; subst hs_eq
    rw [ev_all]; intro d'; rw [ev_imp, ev_subst]
    have h3v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d', x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl]; intro hd'
    have hd_eq : d' = d := (hExt d' d).mpr fun w => (hd' w).trans (hd w).symm; subst hd_eq
    rw [ev_subst]
    have h4v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s', d'] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl]; exact hp

lemma kpair_exists {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x y : V) :
    ∃ p : V, exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x; obtain ⟨d, hd⟩ := zf_pair hZF x y; obtain ⟨p, hp⟩ := zf_pair hZF s d
  exact ⟨p, (kpair_eval_iff hZF p x y).mpr ⟨s, d, fun w => (hs w).trans or_self_iff, hd, hp⟩⟩

lemma kpair_inj {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {p a₁ b₁ a₂ b₂ : V}
    (h1 : exEv.choose mem ![p, a₁, b₁] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p, a₂, b₂] Empty.elim SetTheory.kpair.dfn) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p a₁ b₁).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p a₂ b₂).mp h2
  have ha : a₁ = a₂ := by
    have hs1p : mem s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
    rcases (hp₂ s₁).mp hs1p with rfl | rfl
    · exact (hs₂ a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd₂ a₂).mpr (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩; subst ha
  have hsEq : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm; subst hsEq
  by_cases hb : b₁ = a₁
  · subst hb
    have hd1s : d₁ = s₁ := (hExt d₁ s₁).mpr fun w => (hd₁ w).trans (or_self_iff.trans (hs₁ w).symm); subst hd1s
    have hd2p : mem d₂ p := (hp₂ d₂).mpr (Or.inr rfl)
    rcases (hp₁ d₂).mp hd2p with rfl | rfl <;> exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
  · have hd1ne : d₁ ≠ s₁ := fun heq => hb ((hs₁ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)))
    rcases (hp₂ d₁).mp ((hp₁ d₁).mpr (Or.inr rfl)) with heq | heq
    · exact False.elim (hd1ne heq)
    · rcases (hd₂ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
      · exact False.elim (hb hba)
      · exact hbb

/- ## Part 3: Von Neumann Ordinals (`exIsOrd`, `exIsLimit`) & Transfinite Induction -/
lemma exists_insert {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (a A : V) :
    ∃ B : V, ∀ z : V, mem z B ↔ z = a ∨ mem z A := by
  obtain ⟨s, hs⟩ := zf_pair hZF a a
  obtain ⟨d, hd⟩ := zf_pair hZF s A
  obtain ⟨B, hB⟩ := zf_union hZF d
  refine ⟨B, fun z => ?_⟩; rw [hB]
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzA)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨A, (hd A).mpr (Or.inr rfl), hzA⟩

lemma kpair_uniq {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {a b p₁ p₂ : V}
    (h1 : exEv.choose mem ![p₁, a, b] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p₂, a, b] Empty.elim SetTheory.kpair.dfn) : p₁ = p₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p₁ a b).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p₂ a b).mp h2
  have hs : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm
  have hd : d₁ = d₂ := (hExt d₁ d₂).mpr fun w => (hd₁ w).trans (hd₂ w).symm
  subst hs hd; exact (hExt p₁ p₂).mpr fun w => (hp₁ w).trans (hp₂ w).symm

lemma mem_atom' {α : Type*} {a x : α} : x ∈ Multiset.atom a ↔ x = a := Multiset.mem_singleton

lemma sound {V : Type} (mem : V → V → Prop) {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    ∀ ε : ℕ → V, ∃ φ ∈ Γ, exEv.choose mem (Fin.elim0 : Fin 0 → V) ε φ := by
  induction d with
  | identity r v =>
    intro ε
    by_cases h : exEv.choose mem (Fin.elim0 : Fin 0 → V) ε (Semiformula.rel r v)
    · exact ⟨_, Multiset.mem_add.2 (Or.inl (mem_atom'.2 rfl)), h⟩
    · exact ⟨Semiformula.nrel r v, Multiset.mem_add.2 (Or.inr (mem_atom'.2 rfl)),
        (ev_neg mem _ _ (Semiformula.rel r v)).2 h⟩
  | cut d1 d2 ih1 ih2 =>
    rename_i Γ φ Δ
    intro ε
    obtain ⟨χ1, h1, e1⟩ := ih1 ε
    obtain ⟨χ2, h2, e2⟩ := ih2 ε
    rcases Multiset.mem_add.1 h1 with h1 | h1
    · exact ⟨χ1, Multiset.mem_add.2 (Or.inl h1), e1⟩
    rcases Multiset.mem_add.1 h2 with h2 | h2
    · exact ⟨χ2, Multiset.mem_add.2 (Or.inr h2), e2⟩
    rw [mem_atom'] at h1 h2
    subst h1 h2
    exact absurd e1 ((ev_neg mem _ _ _).1 e2)
  | contraction d hsub ih =>
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    exact ⟨χ, hsub h, e⟩
  | verum =>
    intro ε
    exact ⟨_, mem_atom'.2 rfl, (ev_verum mem _ _).2 trivial⟩
  | or d ih =>
    rename_i Γ φ ψ
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    · refine ⟨φ ⋎ ψ, Multiset.mem_add.2 (Or.inr (mem_atom'.2 rfl)), ?_⟩
      rcases Multiset.mem_add.1 h with h | h
      · rw [mem_atom'] at h; subst h; exact (ev_or mem _ _ _ _).2 (Or.inl e)
      · rw [mem_atom'] at h; subst h; exact (ev_or mem _ _ _ _).2 (Or.inr e)
  | and d1 d2 ih1 ih2 =>
    rename_i Γ φ ψ
    intro ε
    obtain ⟨χ1, h1, e1⟩ := ih1 ε
    obtain ⟨χ2, h2, e2⟩ := ih2 ε
    rcases Multiset.mem_add.1 h1 with h1 | h1
    · exact ⟨χ1, Multiset.mem_add.2 (Or.inl h1), e1⟩
    rcases Multiset.mem_add.1 h2 with h2 | h2
    · exact ⟨χ2, Multiset.mem_add.2 (Or.inl h2), e2⟩
    rw [mem_atom'] at h1 h2
    subst h1 h2
    exact ⟨_, Multiset.mem_add.2 (Or.inr (mem_atom'.2 rfl)), (ev_and mem _ _ _ _).2 ⟨e1, e2⟩⟩
  | all d ih =>
    rename_i Γ φ
    intro ε
    by_cases hΓ : ∃ χ ∈ Γ, exEv.choose mem (Fin.elim0 : Fin 0 → V) ε χ
    · obtain ⟨χ, h, e⟩ := hΓ
      exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    refine ⟨∀¹ φ, Multiset.mem_add.2 (Or.inr (mem_atom'.2 rfl)), ?_⟩
    refine (ev_all mem _ _ _).2 ?_
    intro x
    let ε' : ℕ → V := fun k => Nat.casesOn k x ε
    obtain ⟨χ, h, e⟩ := ih ε'
    rcases Multiset.mem_add.1 h with h | h
    · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.1 h
      refine absurd ⟨ψ, hψ, ?_⟩ hΓ
      have e2 := (ev_rew mem _ ε' Rew.shift ψ).1 e
      exact (ev_congr mem ψ (Subsingleton.elim _ _) (funext fun x => tv_fvar _ ε' (x + 1))).1 e2
    · rw [mem_atom'] at h
      subst h
      have e2 := (ev_rew mem _ ε' Rew.free φ).1 e
      refine (ev_congr mem φ ?_ (funext fun x => tv_fvar _ ε' (x + 1))).1 e2
      funext i
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      exact tv_fvar _ ε' 0
  | exs d ih =>
    rename_i Γ φ t
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    · rw [mem_atom'] at h
      subst h
      refine ⟨∃¹ φ, Multiset.mem_add.2 (Or.inr (mem_atom'.2 rfl)),
        (ev_exs mem _ _ _).2 ⟨exTv.choose (Fin.elim0 : Fin 0 → V) ε t, ?_⟩⟩
      refine (ev_congr mem φ ?_ rfl).1 ((ev_subst mem _ ε ![t] φ).1 e)
      funext i
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      rfl

lemma sound_theory {V : Type} (mem : V → V → Prop) (v0 : V) {T : Theory ℒₛₑₜ}
    {σ : Sentence ℒₛₑₜ} (hT : ∀ ψ ∈ T, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (h : FFL.Entailment.Provable T σ) : exEv.choose mem Fin.elim0 Empty.elim σ := by
  have ev_emb : ∀ (ε : ℕ → V) (e : Fin 0 → V) (σ : Sentence ℒₛₑₜ),
      exEv.choose mem e ε (Rewriting.emb σ : Proposition ℒₛₑₜ) ↔
        exEv.choose mem Fin.elim0 Empty.elim σ := fun ε e σ =>
    (ev_rew mem e ε Rew.emb σ).trans
      (ev_congr mem σ (Subsingleton.elim _ _) (funext fun x => x.elim))
  obtain ⟨pf⟩ := h
  obtain ⟨χ, hχ, he⟩ := sound mem pf.derivation (fun _ => v0)
  obtain ⟨χ0, h0, rfl⟩ := Multiset.mem_map.1 hχ
  have he' := (ev_emb _ _ _).1 he
  rcases Multiset.mem_add.1 h0 with h0 | h0
  · rw [mem_atom'] at h0
    subst h0
    exact he'
  · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.1 h0
    exact absurd (hT ψ (pf.axioms_mem ψ hψ)) ((ev_neg mem _ _ ψ).1 he')


/-- The machine. If a model `V` of `𝗭𝗙` thinks that the 230-state machine does not halt, then `V` has a
set-sized structure `(a, e)` that satisfies one fixed sentence `γ`. In each structure with `γ`, the
part given by `δ`, `ε` satisfies Glazer's collection schema K, stated for all formulas `φ`.
`T m e φ` is Tarski truth, fixed by the clauses in `exEv`. -/
def H1 : Prop :=
  let M : Machine (Fin 2) (Fin 230) := fun q b =>
    let w := 0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b >>> (10 * (2 * q.val + b.val)) % 1024
    some (if h : w / 4 % 231 < 230 then some ⟨_, h⟩ else none,
      .write (Fin.ofNat 2 (w / 2)) (if w % 2 = 0 then .left else .right))
  let T {V n} (m : V → V → Prop) (e : Fin n → V) φ : Prop := exEv.choose m e Empty.elim φ
  ∃ γ δ ε, (∀ B (E : B → B → Prop), T E ![] γ → let A := {x // T E ![x] δ}
    let R (x y : A) := T E ![x.1, y.1] ε
    Nonempty A ∧ (∀ x, ¬R x x) ∧ ∀ k φ (p : Fin k → A) a b, let F x y := T R (x :> y :> p) φ
      ∃ C, (F a b → R b C) ∧ ∀ u, R u C → (∃ x, F x u) ∧
        ∀ x, (∀ z, R z x → R z u) → ∀ y, F x y → ∃ z, F x z ∧ R z C) ∧
    ∀ V m, (∀ φ ∈ 𝗭𝗙, T m ![] φ) → T m ![] (∼halts M) → ∃ a e : V,
      T (fun x y : {x // m x a} => ∃ p, m p e ∧ T m ![p, x, y] kpair.dfn) ![] γ

/-- The set theory. The schema K, with equality and irreflexivity but without extensionality and
foundation, interprets `𝗭𝗙` by one formula `ε` on an extensional quotient. No machine and no
coding of formulas occurs. -/
def H2 : Prop :=
  let T {V : Type} {n} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    exEv.choose m e Empty.elim φ
  ∃ ε : SetTheorySemisentence 2, ∀ (A : Type) (R : A → A → Prop),
    Nonempty A → (∀ x, ¬R x x) →
      (∀ k (φ : SetTheorySemisentence (k + 2)) (p : Fin k → A) a b,
        let F x y := T R (x :> y :> p) φ
        ∃ C, (F a b → R b C) ∧ ∀ u, R u C → (∃ x, F x u) ∧
          ∀ x, (∀ z, R z x → R z u) → ∀ y, F x y → ∃ z, F x z ∧ R z C) →
    ∃ (W : Type) (w : W → W → Prop) (π : A → W), (∀ φ ∈ 𝗭𝗙, T w ![] φ) ∧
      Function.Surjective π ∧ ∀ x y, w (π x) (π y) ↔ T R ![x, y] ε

/-- Godel's second theorem for set models. Let each structure with `γ` define a model of `𝗭𝗙` by the fixed
formulas `δ`, `ε`, `ε'`. If `𝗭𝗙` is consistent, some model of `𝗭𝗙` has no set-sized structure with `γ`. -/
def H3 : Prop :=
  let T {V : Type} {n} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    exEv.choose m e Empty.elim φ
  ∀ (γ : SetTheorySentence) (δ : SetTheorySemisentence 1) (ε ε' : SetTheorySemisentence 2),
    (∀ (B : Type) (E : B → B → Prop), T E ![] γ →
      ∃ (W : Type) (w : W → W → Prop) (π : {x // T E ![x] δ} → W), (∀ φ ∈ 𝗭𝗙, T w ![] φ) ∧
        Function.Surjective π ∧ ∀ x y, w (π x) (π y) ↔
          T (fun x y : {x // T E ![x] δ} => T E ![x.1, y.1] ε) ![x, y] ε') →
    (𝗭𝗙 ⊬ ⊥) → ∃ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙, T m ![] φ) ∧
      ∀ a e, ¬ T (fun x y : {x // m x a} => ∃ p, m p e ∧ T m ![p, x.1, y.1] kpair.dfn) ![] γ

theorem main : H1 → H2 → H3 → OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨γ, δ, ε, h4, h5⟩ := h1
  obtain ⟨ε', h6⟩ := h2
  intro hcon hp
  obtain ⟨V, m, h7, h8⟩ := h3 γ δ ε ε' (fun B E hE => by
    obtain ⟨a1, a2, a3⟩ := h4 B E hE
    exact h6 _ _ a1 a2 a3) hcon
  have e0 : ∀ {A : Type} (e : Fin 0 → A), e = ![] := fun e => Subsingleton.elim _ _
  obtain ⟨v0, -⟩ := zf_empty (mem := m) (fun ψ hψ => by rw [e0 Fin.elim0]; exact h7 ψ hψ)
  have h9 := sound_theory m v0 (fun ψ hψ => by rw [e0 Fin.elim0]; exact h7 ψ hψ) hp
  rw [e0 Fin.elim0] at h9
  obtain ⟨a, e, h10⟩ := h5 V m h7 h9
  exact h8 a e h10

end OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1
