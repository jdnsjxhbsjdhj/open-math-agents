import OMAStatements.S_mo_294561
import Mathlib

namespace OMA_Helpers
open FirstOrder FirstOrder.Language OMA.S_mo_294561 Filter

variable {L : FirstOrder.Language.{0, 0}}

lemma snoc_map {A B : Type} (q : A → B) {n : ℕ} (X : Fin n → A) (b : A) :
    (Fin.snoc (fun k => q (X k)) (q b) : Fin (n+1) → B) =
      fun k => q ((Fin.snoc X b : Fin (n+1) → A) k) := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k <;> simp

def toF {n : ℕ} (φ : L.BoundedFormula Empty n) : L.Formula (Fin n) :=
  φ.toFormula.relabel (Sum.elim Empty.elim id)

lemma realize_toF {n : ℕ} (φ : L.BoundedFormula Empty n) {M : Type} [L.Structure M]
    (x : Fin n → M) : (toF φ).Realize x ↔ φ.Realize default x := by
  rw [toF, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have h : (x ∘ Sum.elim Empty.elim id) ∘ (Sum.inl : Empty → Empty ⊕ Fin n) = default :=
    Subsingleton.elim _ _
  rw [h]
  rfl

lemma rel_prod {I : Type} (W : Ultrafilter I) {M : Type} [L.Structure M] [Nonempty M]
    (E : L.Relations 2) (f u : I → M) :
    Structure.RelMap E ![((f : (W : Filter I).Product fun _ => M)),
      (u : (W : Filter I).Product fun _ => M)] ↔
      ∀ᶠ i in W, Structure.RelMap E ![f i, u i] := by
  have h := Ultraproduct.realize_formula_cast (u := W) (M := fun _ => M)
    (E.formula₂ (Term.var (0 : Fin 2)) (Term.var 1)) ![f, u]
  simpa [Formula.realize_rel₂] using h

def diag {I : Type} (W : Ultrafilter I) (M : Type) [L.Structure M] [Nonempty M] :
    M ↪ₑ[L] ((W : Filter I).Product fun _ => M) where
  toFun a := ((fun _ => a : I → M) : (W : Filter I).Product fun _ => M)
  map_formula' n φ x := by
    have h := Ultraproduct.realize_formula_cast (u := W) (M := fun _ => M) φ (fun k _ => x k)
    refine Iff.trans h ?_
    simp

variable [L.IsRelational]

theorem forward (E : L.Relations 2) (M : Type) [L.Structure M] [Nonempty M]
    (h : ReflectionScheme E M) :
    ∃ (N : Type) (_ : L.Structure N) (j : M ↪ₑ[L] N) (U : N),
            IsUniverse E U ∧ ∀ a : M, Structure.RelMap E ![j a, U] := by
  classical
  let I := Finset M × Finset (Σ n : ℕ, L.Formula (Fin n))
  let W : Ultrafilter I := Ultrafilter.of atTop
  have hge : ∀ i : I, ∀ᶠ k in (W : Filter I), i ≤ k := fun i =>
    (Ultrafilter.of_le (atTop : Filter I)) (eventually_ge_atTop i)
  choose u hu1 hu2 using h
  let u' : I → M := fun i => u i.1 i.2
  refine ⟨(W : Filter I).Product fun _ => M, inferInstance, diag W M, (u' : I → M), ?_, ?_⟩
  · apply Substructure.isElementary_of_exists
    intro n φ x a ha
    choose X hX using fun k => Quotient.exists_rep (x k).1
    have hXu : ∀ k, ∀ᶠ i in (W : Filter I), Structure.RelMap E ![X k i, u' i] := by
      intro k
      rw [← rel_prod]
      have := (x k).2
      rw [← hX k] at this
      exact this
    have hx : (Subtype.val ∘ x) = fun k => ((X k : I → M) : (W : Filter I).Product fun _ => M) :=
      funext fun k => (hX k).symm
    have h1 : (toF φ.ex).Realize (Subtype.val ∘ x) := by
      rw [realize_toF, BoundedFormula.realize_ex]
      exact ⟨a, ha⟩
    rw [hx] at h1
    have h1' := (Ultraproduct.realize_formula_cast (u := W) (M := fun _ => M) _ X).1 h1
    have h2 : ∀ᶠ i in (W : Filter I), ∃ b : M, Structure.RelMap E ![b, u' i] ∧
        φ.Realize default (Fin.snoc (fun k => X k i) b : Fin (n+1) → M) := by
      filter_upwards [h1', eventually_all.2 hXu, hge (∅, {⟨n, toF φ.ex⟩, ⟨n+1, toF φ⟩})]
        with i hi1 hi2 hi3
      have r1 := hu2 i.1 i.2 ⟨n, toF φ.ex⟩ (hi3.2 (by simp)) (fun k => ⟨X k i, hi2 k⟩)
      have r2 := hu2 i.1 i.2 ⟨n+1, toF φ⟩ (hi3.2 (by simp))
      have h3 := r1.1 hi1
      rw [realize_toF, BoundedFormula.realize_ex] at h3
      obtain ⟨b, hb⟩ := h3
      refine ⟨b.1, b.2, ?_⟩
      have h4 := (r2 _).2 ((realize_toF _ _).2 hb)
      have h5 := (realize_toF _ _).1 h4
      convert h5 using 1
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
    obtain ⟨b, hb⟩ := h2.choice
    refine ⟨⟨(b : (W : Filter I).Product fun _ => M), ?_⟩, ?_⟩
    · exact (rel_prod W E b u').2 (hb.mono fun i hi => hi.1)
    · rw [← realize_toF, hx]
      have := (Ultraproduct.realize_formula_cast (u := W) (M := fun _ => M) (toF φ)
        (Fin.snoc X b : Fin (n+1) → I → M)).2 (hb.mono fun i hi => by
          rw [realize_toF]
          convert hi.2 using 1
          funext k
          refine Fin.lastCases ?_ (fun k => ?_) k <;> simp)
      exact Eq.mpr (congrArg (fun z => (toF φ).Realize z)
        (snoc_map (fun f : I → M => (f : (W : Filter I).Product fun _ => M)) X b)) this
  · intro a
    refine (rel_prod W E (fun _ => a) u').2 ?_
    filter_upwards [hge ({a}, ∅)] with i hi
    exact hu1 _ _ a (hi.1 (by simp))

def rl (E : L.Relations 2) {α : Type} : ∀ {n : ℕ}, L.BoundedFormula α n →
    L.BoundedFormula (α ⊕ Unit) n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (s.relabel (Sum.map Sum.inl id)) (t.relabel (Sum.map Sum.inl id))
  | _, .rel R ts => .rel R fun i => (ts i).relabel (Sum.map Sum.inl id)
  | _, .imp a b => .imp (rl E a) (rl E b)
  | n, .all a => .all (.imp (E.boundedFormula₂ (Term.var (Sum.inr (Fin.last n)))
      (Term.var (Sum.inl (Sum.inr ())))) (rl E a))

lemma term_rl {E : L.Relations 2} {M : Type} [L.Structure M] {u : M} {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (v : α → inner E u) (xs : Fin n → inner E u) :
    (t.relabel (Sum.map Sum.inl id)).realize
      (Sum.elim (Sum.elim (Subtype.val ∘ v) (fun _ : Unit => u)) (Subtype.val ∘ xs)) =
      (t.realize (Sum.elim v xs)).1 := by
  cases t with
  | var a => cases a <;> rfl
  | func f _ => exact isEmptyElim f

lemma realize_rl {E : L.Relations 2} {M : Type} [L.Structure M] {u : M} {α : Type} {n : ℕ}
    (φ : L.BoundedFormula α n) (v : α → inner E u) (xs : Fin n → inner E u) :
    (rl E φ).Realize (Sum.elim (Subtype.val ∘ v) (fun _ : Unit => u)) (Subtype.val ∘ xs) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal s t =>
    simp only [rl, BoundedFormula.Realize, term_rl]
    exact Subtype.val_injective.eq_iff
  | rel R ts =>
    simp only [rl, BoundedFormula.Realize, term_rl]
    rfl
  | imp a b iha ihb => simp only [rl, BoundedFormula.Realize, iha, ihb]
  | all a ih =>
    simp only [rl, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.snoc_last]
    constructor
    · intro h b
      rw [← ih, Fin.comp_snoc]
      exact h b.1 b.2
    · intro h b hb
      have := (ih (Fin.snoc xs ⟨b, hb⟩)).2 (h ⟨b, hb⟩)
      rwa [Fin.comp_snoc] at this

lemma exists_refl (E : L.Relations 2) {n : ℕ} (φ : L.Formula (Fin n)) :
    ∃ ψ : L.Formula Unit, ∀ (M : Type) [L.Structure M] (u : M),
      ψ.Realize (fun _ => u) ↔ Reflects E u φ := by
  let g : Fin n ⊕ Unit → Unit ⊕ Fin n := Sum.swap
  let ψ0 : L.Formula (Unit ⊕ Fin n) :=
    (Formula.iInf fun k : Fin n =>
      E.formula₂ (Term.var (Sum.inr k)) (Term.var (Sum.inl ()))).imp
      ((φ.relabel Sum.inr).iff (Formula.relabel g (rl E φ)))
  refine ⟨ψ0.iAlls (Fin n), fun M _ u => ?_⟩
  have key : ∀ x : Fin n → inner E u, (Formula.relabel g (rl E φ)).Realize
      (Sum.elim (fun _ => u) (Subtype.val ∘ x)) ↔ φ.Realize x := by
    intro x
    rw [Formula.realize_relabel]
    have := realize_rl φ x default
    rw [Formula.Realize, Formula.Realize, ← this]
    have e : (Sum.elim (fun _ => u) (Subtype.val ∘ x)) ∘ g =
      Sum.elim (Subtype.val ∘ x) (fun _ : Unit => u) := by
      funext k; cases k <;> rfl
    rw [e]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  have ex : ∀ x : Fin n → M, ψ0.Realize (Sum.elim (fun _ => u) x) ↔
      ((∀ k, Structure.RelMap E ![x k, u]) → (φ.Realize x ↔
        (Formula.relabel g (rl E φ)).Realize (Sum.elim (fun _ => u) x))) := by
    intro x
    simp only [ψ0, Formula.realize_imp, Formula.realize_iff, Formula.realize_relabel (g := Sum.inr),
      Sum.elim_comp_inr]
    refine imp_congr ?_ Iff.rfl
    rw [Formula.realize_iInf]
    refine forall_congr' fun k => ?_
    exact Formula.realize_rel₂
  rw [Formula.realize_iAlls]
  constructor
  · intro h x
    exact ((ex _).1 (h (Subtype.val ∘ x)) (fun k => (x k).2)).trans (key x)
  · intro h x
    refine (ex x).2 ?_
    intro hx
    exact (h (fun k => ⟨x k, hx k⟩)).trans (key (fun k => ⟨x k, hx k⟩)).symm

theorem backward (E : L.Relations 2) (M : Type) [L.Structure M]
    (N : Type) [L.Structure N] (j : M ↪ₑ[L] N) (U : N)
    (hU : IsUniverse E U) (hj : ∀ a : M, Structure.RelMap E ![j a, U]) :
    ReflectionScheme E M := by
  intro A D
  choose ψ hψ using fun p : (Σ n : ℕ, L.Formula (Fin n)) => exists_refl E p.2
  let χ : L.Formula (M ⊕ Unit) :=
    (Formula.iInf fun a : A => E.formula₂ (Term.var (Sum.inl a.1)) (Term.var (Sum.inr ()))) ⊓
    (Formula.iInf fun p : D => (ψ p.1).relabel Sum.inr)
  have hχ : ∀ (K : Type) [L.Structure K] (v : M → K) (w : Unit → K),
      χ.Realize (Sum.elim v w) ↔ (∀ a ∈ A, Structure.RelMap E ![v a, w ()]) ∧
        ∀ p ∈ D, Reflects E (w ()) p.2 := by
    intro K _ v w
    simp only [χ, Formula.realize_inf]
    rw [Formula.realize_iInf, Formula.realize_iInf]
    refine and_congr ?_ ?_
    · rw [Subtype.forall]
      refine forall₂_congr fun a _ => ?_
      exact Formula.realize_rel₂
    · rw [Subtype.forall]
      refine forall₂_congr fun p _ => ?_
      rw [← hψ]
      exact Formula.realize_relabel
  have h1 : (χ.iExs Unit).Realize (j ∘ id) := by
    rw [Formula.realize_iExs]
    exact ⟨fun _ => U, (hχ N _ _).2 ⟨fun a _ => hj a, fun p _ x => hU p.2 x⟩⟩
  rw [j.map_formula, Formula.realize_iExs] at h1
  obtain ⟨w, hw⟩ := h1
  exact ⟨w (), (hχ M _ _).1 hw⟩

lemma univ_equiv (E : L.Relations 2) (N : Type) [L.Structure N] (U : N) (h : IsUniverse E U) :
    L.ElementarilyEquivalent (inner E U) N :=
  ElementarySubstructure.elementarilyEquivalent ⟨inner E U, h⟩

end OMA_Helpers

open FirstOrder FirstOrder.Language OMA.S_mo_294561 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_294561.main := by
  intro L _ E
  refine ⟨fun M _ _ => ⟨forward E M, ?_⟩, ?_, ?_⟩
  · rintro ⟨N, _, j, U, hU, hj⟩
    exact backward E M N j U hU hj
  · intro T hT φ
    constructor
    · intro h N _ _ hN U hU
      exact (elementarilyEquivalent_iff.1 (univ_equiv E N U hU) φ).2 (h.realize_sentence N)
    · intro h
      rw [Theory.models_sentence_iff]
      intro M
      obtain ⟨N, _, j, U, hU, -⟩ := forward E M (hT M M.is_model)
      have hN : Theory.Model N T := (j.theory_model_iff T).1 M.is_model
      haveI : Nonempty N := ⟨U⟩
      exact (j.map_sentence φ).2
        ((elementarilyEquivalent_iff.1 (univ_equiv E N U hU) φ).1 (h N hN U hU))
  · intro N _ U V hU hV
    exact (univ_equiv E N U hU).trans (univ_equiv E N V hV).symm
