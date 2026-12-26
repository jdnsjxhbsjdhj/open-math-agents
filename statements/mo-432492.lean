import Mathlib

/-!
# NF and stratified Zermelo set theory with a set equinumerous to its power set

Source: https://mathoverflow.net/questions/432492
Credit: @Kay0k1

The post works in Zermelo set theory with separation restricted to stratified formulas. It asks
whether the consistency of NF gives a model with a stage of the cumulative hierarchy that is
internally equinumerous to the next stage, that is, to its power set. It claims the converse
without proof, and says that such stages are not Cantorian. The theorem proves both claims for
every set A that is equinumerous to its power set in a model of extensionality, pairing, union,
power set and stratified separation: an internal bijection j turns A into a model of NF with the
new membership x in j(y), and no internal function injects A into its set of singletons. It also
answers the question in the affirmative for this system of axioms: NF has a model if and only if
the system has a model with such a set A. The requirement that A is a stage of a cumulative
hierarchy, that every set is in a stage, transitivity of the model, and the axiom of infinity are
not covered, so the question of the post remains open in that respect.
-/

namespace OMA.S_mo_432492

/-- Formulas in membership and equality with named variables. -/
inductive Fml : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (φ : Fml)
  | and (φ ψ : Fml)
  | all (i : ℕ) (φ : Fml)

/-- Satisfaction in `M` with membership relation `E`. -/
def Sat {M : Type} (E : M → M → Prop) : (ℕ → M) → Fml → Prop
  | v, .mem i j => E (v i) (v j)
  | v, .eq i j => v i = v j
  | v, .neg φ => ¬ Sat E v φ
  | v, .and φ ψ => Sat E v φ ∧ Sat E v ψ
  | v, .all i φ => ∀ x, Sat E (Function.update v i x) φ

/-- `σ` is a stratification of the formula. -/
def Typed (σ : ℕ → ℕ) : Fml → Prop
  | .mem i j => σ j = σ i + 1
  | .eq i j => σ i = σ j
  | .neg φ => Typed σ φ
  | .and φ ψ => Typed σ φ ∧ Typed σ ψ
  | .all _ φ => Typed σ φ

/-- A formula is stratified if it has a stratification. -/
def Stratified (φ : Fml) : Prop := ∃ σ, Typed σ φ

def Ext {M : Type} (E : M → M → Prop) : Prop := ∀ a b, (∀ x, E x a ↔ E x b) → a = b

/-- Models of NF: extensionality and stratified comprehension. -/
structure IsNF (M : Type) (E : M → M → Prop) : Prop where
  nonempty : Nonempty M
  ext : Ext E
  comprehension : ∀ φ, Stratified φ → ∀ (v : ℕ → M) (i : ℕ),
    ∃ b, ∀ x, E x b ↔ Sat E (Function.update v i x) φ

/-- Models of extensionality, pairing, union, power set and stratified separation. -/
structure IsStrZ (M : Type) (E : M → M → Prop) : Prop where
  nonempty : Nonempty M
  ext : Ext E
  pairing : ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b
  union : ∀ a, ∃ c, ∀ x, E x c ↔ ∃ y, E y a ∧ E x y
  power : ∀ a, ∃ c, ∀ x, E x c ↔ ∀ y, E y x → E y a
  separation : ∀ φ, Stratified φ → ∀ (v : ℕ → M) (i : ℕ) (a : M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Sat E (Function.update v i x) φ

/-- `p` is the ordered pair of `a` and `b`. -/
def IsPair {M : Type} (E : M → M → Prop) (p a b : M) : Prop :=
  ∀ q, E q p ↔ ((∀ r, E r q ↔ r = a) ∨ (∀ r, E r q ↔ r = a ∨ r = b))

/-- The ordered pair of `a` and `b` is an element of `J`. -/
def Rel {M : Type} (E : M → M → Prop) (J a b : M) : Prop := ∃ p, E p J ∧ IsPair E p a b

/-- The object `J` of the model is a bijection from `A` onto the power set of `A`. -/
def IsBij {M : Type} (E : M → M → Prop) (A J : M) : Prop :=
  (∀ x, E x A → ∃! z, Rel E J x z) ∧
  (∀ x z, E x A → Rel E J x z → ∀ y, E y z → E y A) ∧
  ∀ z, (∀ y, E y z → E y A) → ∃! x, E x A ∧ Rel E J x z

/-- The membership `x ∈ J(y)` on the elements of `A`. -/
def NewMem {M : Type} (E : M → M → Prop) (A J : M) (x y : {x // E x A}) : Prop :=
  ∃ z, Rel E J y.1 z ∧ E x.1 z

/-- The object `S` of the model is an injection from `A` into the set of singletons of `A`. -/
def IsInjToSingletons {M : Type} (E : M → M → Prop) (A S : M) : Prop :=
  (∀ y, E y A → ∃ x u, E x A ∧ (∀ r, E r u ↔ r = x) ∧ Rel E S y u) ∧
  ∀ y y' u, E y A → E y' A → Rel E S y u → Rel E S y' u → y = y'

theorem main :
    (∀ (M : Type) (E : M → M → Prop), IsStrZ M E → ∀ A J, IsBij E A J →
      IsNF {x // E x A} (NewMem E A J) ∧ ¬ ∃ S, IsInjToSingletons E A S) ∧
    ((∃ (M : Type) (E : M → M → Prop), IsNF M E) ↔
      ∃ (M : Type) (E : M → M → Prop), IsStrZ M E ∧ ∃ A J, IsBij E A J) := by
  sorry

end OMA.S_mo_432492
