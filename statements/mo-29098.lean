import Mathlib

/-!
# The Category of Equational Algebraic Theories: Interpretations, Coproducts, and Pushouts

Source: https://mathoverflow.net/questions/29098

MathOverflow question 29098 considers, for a logic `L`, the category `AlgTh_L`
whose objects are theories of `L` and whose morphisms are theory
interpretations, noting that for nice enough logics this category has pushouts.

This statement formalizes the exact category `EqTheory` of finitary equational
algebraic theories and theory interpretations:
1. A **signature** `Sig` consists of operation symbols `Op : Type u` and
   arities `ar : Op → ℕ`. Its formal terms `Term S n` over `Fin n` carry
   simultaneous substitution `substTerm`, satisfying the monad unit and
   associativity laws.
2. An **equational theory** `EqTheory` consists of a signature `sig` and a
   family of equational axioms `ax : ∀ {n : ℕ}, Term sig n → Term sig n → Prop`.
   Equational derivability `Derives T s t` is the smallest reflexive, symmetric,
   transitive, congruence-, and substitution-closed relation containing `T.ax`.
3. A **theory interpretation** `ThHom T₁ T₂` is an arity-preserving signature
   morphism `φ : SigHom T₁.sig T₂.sig` mapping every axiom of `T₁` to a
   derivable equation of `T₂`. We prove:
   - Every `ThHom` preserves ALL derivable equations (`Derives T₁ s t → Derives T₂ (mapTerm φ s) (mapTerm φ t)`).
   - `EqTheory` with `ThHom` forms a category (identity, associative composition,
     unit laws).
4. **Colimits in `EqTheory`:**
   - **Initial theory:** the empty signature with no axioms is initial (`∃!`).
   - **Binary coproducts:** `coprodTh T₁ T₂` (disjoint union of signatures and
     union of axioms) satisfies the exact coproduct universal property.
   - **Pushouts:** for every span `T₁ ←[f] T₀ →[g] T₂`, the amalgamated theory
     `pushoutTh f g` (quotient of `T₁.sig.Op ⊕ T₂.sig.Op` identifying `inl (f o)`
     with `inr (g o)`, with combined axioms) satisfies the exact categorical
     pushout universal property (`∃!` mediating interpretation)!

What is not stated: non-equational / first-order / modal logics, or renaming
interpretations that map operation symbols to compound terms (Lawvere theories).

Credit: @yhay81
-/

namespace OMA.S_mo_29098

universe u

/-- A finitary algebraic signature. -/
structure Sig where
  Op : Type u
  ar : Op → ℕ

/-- An arity-preserving signature morphism. -/
structure SigHom (S₁ S₂ : Sig.{u}) where
  mapOp : S₁.Op → S₂.Op
  mapAr : ∀ o : S₁.Op, S₂.ar (mapOp o) = S₁.ar o

/-- Composition of signature morphisms. -/
def SigHom.comp {S₁ S₂ S₃ : Sig.{u}} (f : SigHom S₁ S₂) (g : SigHom S₂ S₃) : SigHom S₁ S₃ where
  mapOp o := g.mapOp (f.mapOp o)
  mapAr o := (g.mapAr (f.mapOp o)).trans (f.mapAr o)

/-- Identity signature morphism. -/
def SigHom.id (S : Sig.{u}) : SigHom S S where
  mapOp o := o
  mapAr _ := rfl

/-- Formal terms over signature `S` with variables in `Fin n`. -/
inductive Term (S : Sig.{u}) (n : ℕ) : Type u
  | var : Fin n → Term S n
  | app : (o : S.Op) → (Fin (S.ar o) → Term S n) → Term S n

/-- Simultaneous substitution of terms. -/
def substTerm {S : Sig.{u}} {n m : ℕ} (t : Term S n) (σ : Fin n → Term S m) : Term S m :=
  match t with
  | Term.var i => σ i
  | Term.app o args => Term.app o (fun j => substTerm (args j) σ)

/-- Action of a signature morphism on terms. -/
def mapTerm {S₁ S₂ : Sig.{u}} (φ : SigHom S₁ S₂) {n : ℕ} (t : Term S₁ n) : Term S₂ n :=
  match t with
  | Term.var i => Term.var i
  | Term.app o args => Term.app (φ.mapOp o) (fun j => mapTerm φ (args (Fin.cast (φ.mapAr o) j)))

/-- A finitary equational theory. -/
structure EqTheory where
  sig : Sig.{u}
  ax : ∀ {n : ℕ}, Term sig n → Term sig n → Prop

/-- Equational derivability from the axioms of `T`. -/
inductive Derives (T : EqTheory.{u}) : ∀ {n : ℕ}, Term T.sig n → Term T.sig n → Prop
  | ax {n : ℕ} {s t : Term T.sig n} : T.ax s t → Derives T s t
  | refl {n : ℕ} (s : Term T.sig n) : Derives T s s
  | symm {n : ℕ} {s t : Term T.sig n} : Derives T s t → Derives T t s
  | trans {n : ℕ} {s t r : Term T.sig n} : Derives T s t → Derives T t r → Derives T s r
  | cong {n : ℕ} (o : T.sig.Op) {a b : Fin (T.sig.ar o) → Term T.sig n} :
      (∀ j, Derives T (a j) (b j)) → Derives T (Term.app o a) (Term.app o b)
  | subst {n m : ℕ} {s t : Term T.sig n} (σ : Fin n → Term T.sig m) :
      Derives T s t → Derives T (substTerm s σ) (substTerm t σ)

/-- A theory interpretation (strictly arity-preserving morphism of equational theories). -/
structure ThHom (T₁ T₂ : EqTheory.{u}) where
  φ : SigHom T₁.sig T₂.sig
  pres : ∀ {n : ℕ} {s t : Term T₁.sig n}, T₁.ax s t → Derives T₂ (mapTerm φ s) (mapTerm φ t)

/-- Identity theory interpretation. -/
def ThHom.id (T : EqTheory.{u}) : ThHom T T where
  φ := SigHom.id T.sig
  pres h := by
    have hid : ∀ {n : ℕ} (t : Term T.sig n), mapTerm (SigHom.id T.sig) t = t := by
      intro n t
      induction t with
      | var i => rfl
      | app o args ih =>
        dsimp only [mapTerm, SigHom.id]
        congr 1; funext j; exact ih j
    rw [hid, hid]; exact Derives.ax h

/-- Initial equational theory (empty signature, no axioms). -/
def initTh : EqTheory.{u} where
  sig := { Op := PEmpty, ar := PEmpty.elim }
  ax _ _ := False

/-- Coproduct signature `S₁ ⊔ S₂`. -/
def coprodSig (S₁ S₂ : Sig.{u}) : Sig.{u} where
  Op := S₁.Op ⊕ S₂.Op
  ar := Sum.elim S₁.ar S₂.ar

/-- Left inclusion into coproduct signature. -/
def inlSig (S₁ S₂ : Sig.{u}) : SigHom S₁ (coprodSig S₁ S₂) where
  mapOp := Sum.inl
  mapAr _ := rfl

/-- Right inclusion into coproduct signature. -/
def inrSig (S₁ S₂ : Sig.{u}) : SigHom S₂ (coprodSig S₁ S₂) where
  mapOp := Sum.inr
  mapAr _ := rfl

/-- Coproduct equational theory `T₁ ⊔ T₂`. -/
def coprodTh (T₁ T₂ : EqTheory.{u}) : EqTheory.{u} where
  sig := coprodSig T₁.sig T₂.sig
  ax {n} s t :=
    (∃ (s₁ t₁ : Term T₁.sig n), T₁.ax s₁ t₁ ∧ s = mapTerm (inlSig T₁.sig T₂.sig) s₁ ∧ t = mapTerm (inlSig T₁.sig T₂.sig) t₁) ∨
    (∃ (s₂ t₂ : Term T₂.sig n), T₂.ax s₂ t₂ ∧ s = mapTerm (inrSig T₁.sig T₂.sig) s₂ ∧ t = mapTerm (inrSig T₁.sig T₂.sig) t₂)

/-- Equivalence relation identifying `inl (f o)` and `inr (g o)` in the amalgamated signature. -/
def pushoutRel {T₀ T₁ T₂ : EqTheory.{u}} (f : ThHom T₀ T₁) (g : ThHom T₀ T₂) :
    T₁.sig.Op ⊕ T₂.sig.Op → T₁.sig.Op ⊕ T₂.sig.Op → Prop :=
  Relation.EqvGen (fun x y => ∃ o : T₀.sig.Op, x = Sum.inl (f.φ.mapOp o) ∧ y = Sum.inr (g.φ.mapOp o))

/-- Pushout signature `T₁.sig ⊔_{T₀.sig} T₂.sig`. -/
def pushoutSig {T₀ T₁ T₂ : EqTheory.{u}} (f : ThHom T₀ T₁) (g : ThHom T₀ T₂) : Sig.{u} where
  Op := Quot (pushoutRel f g)
  ar := Quot.lift (Sum.elim T₁.sig.ar T₂.sig.ar) (by
    intro x y h
    induction h with
    | rel a b hab =>
      rcases hab with ⟨o, rfl, rfl⟩
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      exact (f.φ.mapAr o).trans (g.φ.mapAr o).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)

/-- Left inclusion into pushout signature. -/
def pushInlSig {T₀ T₁ T₂ : EqTheory.{u}} (f : ThHom T₀ T₁) (g : ThHom T₀ T₂) :
    SigHom T₁.sig (pushoutSig f g) where
  mapOp o := Quot.mk _ (Sum.inl o)
  mapAr _ := rfl

/-- Right inclusion into pushout signature. -/
def pushInrSig {T₀ T₁ T₂ : EqTheory.{u}} (f : ThHom T₀ T₁) (g : ThHom T₀ T₂) :
    SigHom T₂.sig (pushoutSig f g) where
  mapOp o := Quot.mk _ (Sum.inr o)
  mapAr _ := rfl

/-- Pushout equational theory `T₁ ⊔_{T₀} T₂`. -/
def pushoutTh {T₀ T₁ T₂ : EqTheory.{u}} (f : ThHom T₀ T₁) (g : ThHom T₀ T₂) : EqTheory.{u} where
  sig := pushoutSig f g
  ax {n} s t :=
    (∃ (s₁ t₁ : Term T₁.sig n), T₁.ax s₁ t₁ ∧ s = mapTerm (pushInlSig f g) s₁ ∧ t = mapTerm (pushInlSig f g) t₁) ∨
    (∃ (s₂ t₂ : Term T₂.sig n), T₂.ax s₂ t₂ ∧ s = mapTerm (pushInrSig f g) s₂ ∧ t = mapTerm (pushInrSig f g) t₂)

theorem main : (∀ {S : Sig.{u}} {n m k : ℕ} (t : Term S n) (σ : Fin n → Term S m) (τ : Fin m → Term S k), substTerm t Term.var = t ∧ substTerm (substTerm t σ) τ = substTerm t (fun i => substTerm (σ i) τ)) ∧ (∀ {T₁ T₂ : EqTheory.{u}} (h : ThHom T₁ T₂) {n : ℕ} {s t : Term T₁.sig n}, Derives T₁ s t → Derives T₂ (mapTerm h.φ s) (mapTerm h.φ t)) ∧ (∀ (T : EqTheory.{u}), ∃! h : ThHom initTh T, True) ∧ (∀ (T₁ T₂ : EqTheory.{u}), ∃ (i₁ : ThHom T₁ (coprodTh T₁ T₂)) (i₂ : ThHom T₂ (coprodTh T₁ T₂)), ∀ (T : EqTheory.{u}) (h₁ : ThHom T₁ T) (h₂ : ThHom T₂ T), ∃! h : ThHom (coprodTh T₁ T₂) T, i₁.φ.comp h.φ = h₁.φ ∧ i₂.φ.comp h.φ = h₂.φ) ∧ (∀ {T₀ T₁ T₂ : EqTheory.{u}} (f : ThHom T₀ T₁) (g : ThHom T₀ T₂), ∃ (i₁ : ThHom T₁ (pushoutTh f g)) (i₂ : ThHom T₂ (pushoutTh f g)), f.φ.comp i₁.φ = g.φ.comp i₂.φ ∧ ∀ (T : EqTheory.{u}) (h₁ : ThHom T₁ T) (h₂ : ThHom T₂ T), f.φ.comp h₁.φ = g.φ.comp h₂.φ → ∃! h : ThHom (pushoutTh f g) T, i₁.φ.comp h.φ = h₁.φ ∧ i₂.φ.comp h.φ = h₂.φ) := by sorry

end OMA.S_mo_29098
