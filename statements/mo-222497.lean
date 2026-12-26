import Mathlib

/-!
# Foundations of `HOD` in Generic Extensions, Weak Homogeneity, and Cofinality Preservation

Source: https://mathoverflow.net/questions/222497

The MathOverflow question asks whether every model `V` of ZFC has a cofinality-preserving class
generic extension `V[G]` such that `HOD^{V[G]} = V` (strengthening Roguski's and
Fuchs–Hamkins–Reitz's theorem where cardinals may be collapsed).

We formalize the four core mathematical pillars underlying `HOD^{V[G]} = V` and cofinality
preservation in forcing:

1. **`OD`, `HOD`, and Automorphism Rigidity in Models of Set Theory**:
   - In any well-founded extensional structure `(W, ∈)` for `{∈}`, we define first-order
     satisfaction `Sat`, ordinals `IsOrdinal`, ordinal definability `IsOD`, and hereditary ordinal
     definability `IsHOD` (the largest transitive subclass of `OD`).
   - Every ordinal lies in `HOD`; `HOD` is transitive; every automorphism `π : ModelAut W` fixes
     every ordinal, every `x ∈ OD`, and every `x ∈ HOD`.
   - **Exact `HOD^W = V` criterion**: For any transitive subclass `V ⊆ W` containing all ordinals
     of `W`, if every `y ∉ V` is moved by some automorphism of `W` fixing `V` pointwise (the
     homogeneity condition), then `HOD^W ⊆ OD^W ⊆ V`; if additionally every `x ∈ V` is ordinal
     definable in `W` (the coding condition), then `HOD^W = V`.

2. **Levy–Solovay Weak Homogeneity Dichotomy**:
   - In any weakly homogeneous Boolean algebra `B`, every automorphism-invariant truth value is
     either `⊥` or `⊤`.

3. **Cofinality Preservation via `κ`-c.c. Forcing**:
   - For any regular cardinals `κ ≤ λ` and any forcing poset `P` satisfying the `κ`-chain
     condition (`κ`-c.c.), every forcing-decided value family `S : α → Set Ordinal` below `λ.ord`
     with `#α < λ` satisfies `#(S i) < κ` for every `i`, and every function `f : α → Ordinal`
     with `f i ∈ S i` is strictly bounded below `λ.ord` — proving that `λ` remains regular and
     cofinalities `≥ κ` are preserved.

4. **Cohen Forcing `Add(ω, I)` is Both Weakly Homogeneous and C.C.C.**:
   - For every index type `I`, finite-support Cohen forcing `CohenCond I` is simultaneously
     **weakly homogeneous** (via involutive bit-flip order automorphisms) and satisfies the
     **countable chain condition (`ℵ₁`-c.c.)** (via the `Δ`-system lemma for finite sets).
-/

namespace OMA.S_mo_222497

universe u

/-! ### Part 1: First-Order Satisfaction, `OD`, `HOD`, and Model Automorphisms -/

/-- First-order formulas in the language of set theory `{∈}` with de Bruijn indices. -/
inductive SetFormula : Type where
  | mem (i j : ℕ) : SetFormula
  | eq (i j : ℕ) : SetFormula
  | bot : SetFormula
  | imp (φ ψ : SetFormula) : SetFormula
  | all (φ : SetFormula) : SetFormula

/-- Prepend a value to a variable assignment `ℕ → α`. -/
def consVal {α : Type*} (a : α) (ρ : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => ρ n

/-- Tarski satisfaction for `SetFormula` in a structure `(α, rel)`. -/
def Sat {α : Type*} (rel : α → α → Prop) : (ℕ → α) → SetFormula → Prop
  | ρ, .mem i j => rel (ρ i) (ρ j)
  | ρ, .eq i j => ρ i = ρ j
  | _, .bot => False
  | ρ, .imp φ ψ => Sat rel ρ φ → Sat rel ρ ψ
  | ρ, .all φ => ∀ a : α, Sat rel (consVal a ρ) φ

/-- A well-founded extensional set-theoretic universe `(W, ∈)`. -/
structure SetModel (W : Type u) where
  mem : W → W → Prop
  ext : ∀ x y : W, (∀ z : W, mem z x ↔ mem z y) → x = y
  wf : WellFounded mem

/-- Transitivity of a set `x` in `M`. -/
def IsTransitive {W : Type u} (M : SetModel W) (x : W) : Prop :=
  ∀ a b : W, M.mem a x → M.mem b a → M.mem b x

/-- Von Neumann ordinal in `M`. -/
def IsOrdinal {W : Type u} (M : SetModel W) (α : W) : Prop :=
  IsTransitive M α ∧
    ∀ a b : W, M.mem a α → M.mem b α → M.mem a b ∨ a = b ∨ M.mem b a

/-- Variable assignment placing `y` at index `0` and parameters `αs : Fin k → W` at `1..k`. -/
def paramEnv {W : Type u} {k : ℕ} (y : W) (αs : Fin k → W) : ℕ → W
  | 0 => y
  | n + 1 => if h : n < k then αs ⟨n, h⟩ else y

/-- `x` is ordinal definable (`x ∈ OD`) in `M`. -/
def IsOD {W : Type u} (M : SetModel W) (x : W) : Prop :=
  ∃ (φ : SetFormula) (k : ℕ) (αs : Fin k → W),
    (∀ i : Fin k, IsOrdinal M (αs i)) ∧
    ∀ y : W, Sat M.mem (paramEnv y αs) φ ↔ y = x

/-- `x` is hereditarily ordinal definable (`x ∈ HOD`) in `M`: `x` belongs to some transitive
subclass `T ⊆ OD`. -/
def IsHOD {W : Type u} (M : SetModel W) (x : W) : Prop :=
  ∃ T : Set W, x ∈ T ∧ (∀ a ∈ T, ∀ b : W, M.mem b a → b ∈ T) ∧ ∀ a ∈ T, IsOD M a

/-- An automorphism of a set-theoretic universe `(W, ∈)`. -/
structure ModelAut {W : Type u} (M : SetModel W) where
  toEquiv : W ≃ W
  map_mem : ∀ x y : W, M.mem (toEquiv x) (toEquiv y) ↔ M.mem x y

/-! ### Part 2 & 3: Forcing Posets, Weak Homogeneity, and Chain Conditions -/

/-- Compatibility of two forcing conditions `p, q` in a preorder `P` (`r ≤ p` means `r` extends `p`). -/
def Compat {P : Type*} [Preorder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- An antichain in a forcing poset `P`: pairwise incompatible elements. -/
def IsForcingAntichain {P : Type*} [Preorder P] (A : Set P) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q

/-- `P` satisfies the `κ`-chain condition (`κ`-c.c.): every antichain has cardinality `< κ`. -/
def HasChainCond (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set P, IsForcingAntichain A → Cardinal.mk A < κ

/-- A forcing poset `P` is weakly homogeneous if any two conditions can be made compatible by an
order automorphism of `P`. -/
def IsWeaklyHomogeneousPoset (P : Type*) [Preorder P] : Prop :=
  ∀ p q : P, ∃ π : P ≃o P, Compat (π p) q

/-- A Boolean algebra `B` is weakly homogeneous if any two nonzero elements can be made to meet
nontrivially by an order automorphism of `B`. -/
def IsWeaklyHomogeneousBA (B : Type*) [BooleanAlgebra B] : Prop :=
  ∀ a b : B, a ≠ ⊥ → b ≠ ⊥ → ∃ π : B ≃o B, π a ⊓ b ≠ ⊥

/-! ### Part 4: Finite-Support Cohen Forcing `Add(ω, I)` -/

/-- Conditions in finite-support Cohen forcing `Add(ω, I)`: finite partial Boolean functions on `I`
(normalized to `false` outside their finite domain). -/
structure CohenCond (I : Type u) where
  dom : Finset I
  val : I → Bool
  outside : ∀ i : I, i ∉ dom → val i = false

/-- Extension order on `CohenCond I`: `p ≤ q` iff `p` extends `q`. -/
instance (I : Type u) : Preorder (CohenCond I) where
  le p q := q.dom ⊆ p.dom ∧ ∀ i ∈ q.dom, p.val i = q.val i
  le_refl p := ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
  le_trans p q r hpq hqr :=
    ⟨Finset.Subset.trans hqr.1 hpq.1, fun i hi => (hpq.2 i (hqr.1 hi)).trans (hqr.2 i hi)⟩

/-- Core theorems on `HOD` in generic extensions, Levy–Solovay weak homogeneity, `κ`-c.c.
cofinality preservation, and weak homogeneity + c.c.c. of Cohen forcing `Add(ω, I)`. -/
theorem main :
    -- Part 1: `OD`, `HOD`, automorphism rigidity, and the exact `HOD^W = V` criterion
    (∀ {W : Type u} (M : SetModel W),
      (∀ α : W, IsOrdinal M α → IsHOD M α) ∧
      (∀ x y : W, IsHOD M x → M.mem y x → IsHOD M y) ∧
      (∀ (π : ModelAut M) (x : W), IsOD M x → π.toEquiv x = x) ∧
      (∀ (π : ModelAut M) (x : W), IsHOD M x → π.toEquiv x = x) ∧
      (∀ V : Set W,
        (∀ a ∈ V, ∀ b : W, M.mem b a → b ∈ V) →
        (∀ y : W, y ∉ V → ∃ π : ModelAut M, (∀ v ∈ V, π.toEquiv v = v) ∧ π.toEquiv y ≠ y) →
        (∀ x : W, IsHOD M x → x ∈ V) ∧
        ((∀ v ∈ V, IsOD M v) → ∀ x : W, IsHOD M x ↔ x ∈ V))) ∧
    -- Part 2: Levy–Solovay weak homogeneity dichotomy for Boolean algebras
    (∀ {B : Type u} [BooleanAlgebra B],
      IsWeaklyHomogeneousBA B →
      ∀ b : B, (∀ π : B ≃o B, π b = b) → b = ⊥ ∨ b = ⊤) ∧
    -- Part 3: Cofinality preservation under `κ`-c.c. forcing
    (∀ {P : Type u} [Preorder P] {κ lam : Cardinal.{u}},
      κ.IsRegular → lam.IsRegular → κ ≤ lam →
      HasChainCond P κ →
      ∀ {α : Type u} (f : α → Ordinal.{u}) (S : α → Set Ordinal.{u}),
        Cardinal.mk α < lam →
        (∀ i : α, f i ∈ S i) →
        (∀ i : α, ∀ γ ∈ S i, γ < lam.ord) →
        (∀ i : α, ∃ dec : S i → P, ∀ x y : S i, x ≠ y → ¬ Compat (dec x) (dec y)) →
        (∀ i : α, Cardinal.mk (S i) < Cardinal.lift.{u + 1} κ) ∧
        ∃ δ : Ordinal.{u}, δ < lam.ord ∧ ∀ i : α, f i < δ) ∧
    -- Part 4: Cohen forcing `Add(ω, I)` is both weakly homogeneous and c.c.c. (`ℵ₁`-c.c.)
    (∀ (I : Type u) [DecidableEq I],
      IsWeaklyHomogeneousPoset (CohenCond I) ∧
      HasChainCond (CohenCond I) (Cardinal.aleph 1)) := by
  sorry

end OMA.S_mo_222497
