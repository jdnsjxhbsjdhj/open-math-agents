import Mathlib

namespace OMA.S_k_degrees_forall_exists

/-- Prefix-freeness condition for a partial binary machine `U : List Bool → Option (List Bool)`:
no halting input is a proper prefix of another halting input. -/
def IsPrefixFree (U : List Bool → Option (List Bool)) : Prop :=
  ∀ p q : List Bool, p <+: q → (U p).isSome → (U q).isSome → p = q

/-- Prefix-free Kolmogorov complexity `K_U(s)` with respect to machine `U`. -/
noncomputable def K (U : List Bool → Option (List Bool)) (s : List Bool) : ℕ :=
  sInf {n : ℕ | ∃ p : List Bool, U p = some s ∧ p.length = n}

/-- Length-`n` prefix of an infinite binary sequence `x : ℕ → Bool`. -/
def pre (x : ℕ → Bool) (n : ℕ) : List Bool :=
  (List.range n).map x

/-- K-reducibility preorder `x ≤_K y` relative to a prefix-free machine `U`:
`K_U(x ↾ n) ≤ K_U(y ↾ n) + d` for a constant `d` independent of `n`. -/
def LeK (U : List Bool → Option (List Bool)) (x y : ℕ → Bool) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, K U (pre x n) ≤ K U (pre y n) + d

/-- K-degree equivalence `x ≡_K y`. -/
def EquivK (U : List Bool → Option (List Bool)) (x y : ℕ → Bool) : Prop :=
  LeK U x y ∧ LeK U y x

/-- Additive equivalence of two prefix-free machines `U₁, U₂` (invariance up to `±c`). -/
def AddEquivMachines (U₁ U₂ : List Bool → Option (List Bool)) : Prop :=
  ∃ c : ℕ, ∀ s : List Bool, K U₁ s ≤ K U₂ s + c ∧ K U₂ s ≤ K U₁ s + c

/-- Quantifier-free formulas in the language `{≤}` over variable index type `α`. -/
inductive QFFormula (α : Type) : Type
  | le : α → α → QFFormula α
  | bot : QFFormula α
  | not : QFFormula α → QFFormula α
  | and : QFFormula α → QFFormula α → QFFormula α
  | or : QFFormula α → QFFormula α → QFFormula α

/-- Semantics of a quantifier-free formula in a structure `(D, rel)` under assignment `f`. -/
def HoldsQF {α D : Type} (rel : D → D → Prop) (f : α → D) : QFFormula α → Prop
  | .le i j => rel (f i) (f j)
  | .bot => False
  | .not φ => ¬ HoldsQF rel f φ
  | .and φ ψ => HoldsQF rel f φ ∧ HoldsQF rel f ψ
  | .or φ ψ => HoldsQF rel f φ ∨ HoldsQF rel f ψ

/-- Boolean evaluation of a quantifier-free formula on a finite Boolean relation `R`. -/
def evalQF {α : Type} (R : α → α → Bool) : QFFormula α → Bool
  | .le i j => R i j
  | .bot => false
  | .not φ => !(evalQF R φ)
  | .and φ ψ => evalQF R φ && evalQF R ψ
  | .or φ ψ => evalQF R φ || evalQF R ψ

/-- Computable test checking whether a Boolean relation `R` on a finite type `α` is a preorder. -/
def isFinPreorderBool {α : Type} [Fintype α] (R : α → α → Bool) : Bool :=
  decide ((∀ a : α, R a a = true) ∧
    (∀ a b c : α, R a b = true → R b c = true → R a c = true))

/-- Explicit computable decision algorithm for existential (`∃`) sentences over `{≤}`. -/
def decideExistential {k : ℕ} (φ : QFFormula (Fin k)) : Bool :=
  decide (∃ R : Fin k → Fin k → Bool, isFinPreorderBool R = true ∧ evalQF R φ = true)

/-- Explicit computable decision algorithm for universal (`∀`) sentences over `{≤}`. -/
def decideUniversal {k : ℕ} (φ : QFFormula (Fin k)) : Bool :=
  !(decideExistential (QFFormula.not φ))

/-- Semantics of a two-quantifier (`∀ x₁..xₘ ∃ y₁..yₖ`) sentence in `(D, rel)`. -/
def HoldsAE {D : Type} (rel : D → D → Prop) {m k : ℕ} (φ : QFFormula (Fin m ⊕ Fin k)) : Prop :=
  ∀ x : Fin m → D, ∃ y : Fin k → D, HoldsQF rel (Sum.elim x y) φ

/-- Explicit computable finite-preorder extension checker for `∀∃` sentences:
checks whether every finite preorder on `Fin m` extends to a finite preorder on
`Fin m ⊕ Fin k` satisfying `φ`. -/
def hasFinPreorderExtension {m k : ℕ} (φ : QFFormula (Fin m ⊕ Fin k)) : Bool :=
  decide (∀ R₀ : Fin m → Fin m → Bool, isFinPreorderBool R₀ = true →
    ∃ R : (Fin m ⊕ Fin k) → (Fin m ⊕ Fin k) → Bool,
      isFinPreorderBool R = true ∧
      (∀ i j : Fin m, R (Sum.inl i) (Sum.inl j) = R₀ i j) ∧
      evalQF R φ = true)

/-- Preorder predicate on `(D, rel)`. -/
def IsPreorderRel {D : Type} (rel : D → D → Prop) : Prop :=
  (∀ a, rel a a) ∧ (∀ a b c, rel a b → rel b c → rel a c)

/-- Partial order predicate on `(α, R)`. -/
def IsPartialOrderRel {α : Type} (R : α → α → Prop) : Prop :=
  (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b, R a b → R b a → a = b)

/-- A preorder `(D, rel)` embeds all finite partial orders if every finite partial order
on `Fin m` admits an order-embedding into `(D, rel)`. -/
def EmbedsAllFinPosets (D : Type) (rel : D → D → Prop) : Prop :=
  ∀ (m : ℕ) (R : Fin m → Fin m → Prop), IsPartialOrderRel R →
    ∃ f : Fin m → D, ∀ i j : Fin m, R i j ↔ rel (f i) (f j)

/-- Structural and logical theorems on prefix-free Kolmogorov complexity and the
1-quantifier and 2-quantifier (`∀∃`) theories of K-degrees:
1. Finite Kraft inequality for prefix-free code sets and the prefix-free incompressibility
   theorem: for any prefix-free machine `U` and `n ≥ 1`, there exists an `n`-bit string with
   no `U`-program shorter than `n` (at most `2^{n-1}` strings of length `n` are compressible).
2. `LeK U` is a preorder on `ℕ → Bool`, `EquivK U` is an equivalence relation, and
   additively equivalent prefix-free machines induce the exact same K-reducibility `LeK`.
3. For every poset-universal preorder `(D, rel)`, the explicit computable algorithms
   `decideExistential` and `decideUniversal` decide all 1-quantifier (`∃` and `∀`) sentences
   in `(D, rel)`.
4. For every poset-universal preorder `(D, rel)` and every two-quantifier (`∀∃`) sentence `φ`,
   truth of `φ` in `(D, rel)` implies `hasFinPreorderExtension φ = true`, giving a sound
   computable refutation criterion for `∀∃` sentences. -/
theorem main :
    (∀ (L : ℕ) (S : Finset (List Bool)),
      (∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) →
      (∀ p ∈ S, p.length ≤ L) →
      ∑ p ∈ S, 2 ^ (L - p.length) ≤ 2 ^ L) ∧
    (∀ (U : List Bool → Option (List Bool)), IsPrefixFree U →
      ∀ n : ℕ, 1 ≤ n →
        ∃ s : List Bool, s.length = n ∧ ∀ p : List Bool, U p = some s → n ≤ p.length) ∧
    (∀ (U₁ U₂ : List Bool → Option (List Bool)),
      IsPreorderRel (LeK U₁) ∧ Equivalence (EquivK U₁) ∧
      (AddEquivMachines U₁ U₂ → LeK U₁ = LeK U₂)) ∧
    (∀ (D : Type) (rel : D → D → Prop),
      IsPreorderRel rel → EmbedsAllFinPosets D rel →
      (∀ (k : ℕ) (φ : QFFormula (Fin k)),
        (decideExistential φ = true ↔ ∃ f : Fin k → D, HoldsQF rel f φ) ∧
        (decideUniversal φ = true ↔ ∀ f : Fin k → D, HoldsQF rel f φ)) ∧
      (∀ (m k : ℕ) (φ : QFFormula (Fin m ⊕ Fin k)),
        HoldsAE rel φ → hasFinPreorderExtension φ = true)) := by
  sorry

end OMA.S_k_degrees_forall_exists
