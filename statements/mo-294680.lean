import Mathlib

/-!
# Tate Twists and Pure Type `(p, p)` Shifts for Mixed Hodge Structures (MO 294680)

Source: https://mathoverflow.net/q/294680
Claims live in Question body:
- Question considers an isomorphism of mixed Hodge structures
  `(H^k(Z), W, F) ≃ (H^{k+2p}_Z(X), W, F)(p)` and specifically highlights the `k = 0` case:
  twisting a pure `(0, 0)` Hodge structure (like `H^0(Z)`) by `(-p)` produces a pure Hodge
  structure of type `(p, p)` and weight `2p`.

Conventions mapped to Mathlib:
- Represent a filtered structure on a `ℂ`-vector space `V : Type u` by an increasing weight
  filtration `W : ℤ → Submodule ℂ V` and two decreasing Hodge filtrations
  `F Fc : ℤ → Submodule ℂ V` (representing `F` and its complex conjugate `F̄`).
- The Tate twist by `k : ℤ` is defined by `twistInc k W w = W (w + 2 * k)` and
  `twistDec k F p = F (p + k)` (matching Deligne's convention that `ℤ(k)` is pure of weight
  `-2k` and type `(-k, -k)`).
- We verify:
  1. `twist` defines a strict `ℤ`-action on weight and Hodge filtrations (`twist 0 = id`,
     `twist l ∘ twist k = twist (k + l)`) and preserves monotonicity / antitonicity.
  2. Graded piece dimensions shift by `grDecDim (twistDec k F) r = grDecDim F (r + k)` and
     `grIncDim (twistInc k W) w = grIncDim W (w + 2 * k)`.
  3. Opposition (`IsOpposed F Fc w := ∀ p, IsCompl (F p) (Fc (w - p + 1))`) and purity
     (`IsPure W F Fc w p q := p + q = w ∧ W (w - 1) = ⊥ ∧ W w = ⊤ ∧ F p = ⊤ ∧ F (p + 1) = ⊥ ∧
     Fc q = ⊤ ∧ Fc (q + 1) = ⊥ ∧ IsOpposed F Fc w`) are preserved under Tate twist, shifting
     `(w, p, q)` to `(w - 2k, p - k, q - k)`.
  4. In particular (`k = 0` case of the question), twisting any pure `(0, 0)` structure of weight
     `0` by `-p` yields a pure `(p, p)` structure of weight `2p`, and twisting back by `p`
     recovers pure `(0, 0)`.
  5. Concrete witness on `V = ℂ`: the trivial filtration (`W w = ⊤` for `w ≥ 0`, `⊥` otherwise;
     `F q = ⊤` for `q ≤ 0`, `⊥` otherwise) is pure `(0, 0)` of weight `0`, and for every `p : ℤ`
     its twist by `-p` is pure `(p, p)` of weight `2p` with `grDecDim = 1` at `p` and `0` elsewhere.

What is not stated: existence of Deligne's mixed Hodge structure on cohomology of non-compact
algebraic varieties, the Thom isomorphism in cohomology with supports, or Fujiki duality.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_294680

/-- Tate twist on an increasing weight filtration: `(W(k))_w = W_{w + 2k}`. -/
def twistInc {V : Type u} [AddCommGroup V] [Module ℂ V] (k : ℤ)
    (W : ℤ → Submodule ℂ V) : ℤ → Submodule ℂ V :=
  fun w => W (w + 2 * k)

/-- Tate twist on a decreasing Hodge filtration: `(F(k))^p = F^{p + k}`. -/
def twistDec {V : Type u} [AddCommGroup V] [Module ℂ V] (k : ℤ)
    (F : ℤ → Submodule ℂ V) : ℤ → Submodule ℂ V :=
  fun p => F (p + k)

/-- Dimension jump of a decreasing filtration at index `p`. -/
noncomputable def grDecDim {V : Type u} [AddCommGroup V] [Module ℂ V]
    (F : ℤ → Submodule ℂ V) (p : ℤ) : ℕ :=
  Module.finrank ℂ (F p) - Module.finrank ℂ (F (p + 1))

/-- Dimension jump of an increasing filtration at index `w`. -/
noncomputable def grIncDim {V : Type u} [AddCommGroup V] [Module ℂ V]
    (W : ℤ → Submodule ℂ V) (w : ℤ) : ℕ :=
  Module.finrank ℂ (W w) - Module.finrank ℂ (W (w - 1))

/-- Two decreasing filtrations are `w`-opposed if `F^p` and `Fc^{w - p + 1}` are complementary. -/
def IsOpposed {V : Type u} [AddCommGroup V] [Module ℂ V]
    (F Fc : ℤ → Submodule ℂ V) (w : ℤ) : Prop :=
  ∀ p : ℤ, IsCompl (F p) (Fc (w - p + 1))

/-- Pure Hodge structure of weight `w` and bidegree `(p, q)`. -/
def IsPure {V : Type u} [AddCommGroup V] [Module ℂ V]
    (W F Fc : ℤ → Submodule ℂ V) (w p q : ℤ) : Prop :=
  p + q = w ∧ W (w - 1) = ⊥ ∧ W w = ⊤ ∧ F p = ⊤ ∧ F (p + 1) = ⊥ ∧
    Fc q = ⊤ ∧ Fc (q + 1) = ⊥ ∧ IsOpposed F Fc w

/-- Tate twist `ℤ`-action, graded dimension shifts, preservation of opposition and purity with
`(w, p, q) ↦ (w - 2k, p - k, q - k)`, the `k = 0` specialization `(0, 0) ↦ (p, p)`, and a
concrete `ℂ` witness. -/
theorem main : (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (W F Fc : ℤ → Submodule ℂ V) (k l : ℤ), twistInc 0 W = W ∧ twistDec 0 F = F ∧ twistInc l (twistInc k W) = twistInc (k + l) W ∧ twistDec l (twistDec k F) = twistDec (k + l) F ∧ (Monotone W → Monotone (twistInc k W)) ∧ (Antitone F → Antitone (twistDec k F)) ∧ (∀ r : ℤ, grDecDim (twistDec k F) r = grDecDim F (r + k)) ∧ (∀ w : ℤ, grIncDim (twistInc k W) w = grIncDim W (w + 2 * k)) ∧ (∀ w : ℤ, IsOpposed F Fc w ↔ IsOpposed (twistDec k F) (twistDec k Fc) (w - 2 * k)) ∧ (∀ w p q : ℤ, IsPure W F Fc w p q → IsPure (twistInc k W) (twistDec k F) (twistDec k Fc) (w - 2 * k) (p - k) (q - k)) ∧ (∀ p : ℤ, IsPure W F Fc 0 0 0 → IsPure (twistInc (-p) W) (twistDec (-p) F) (twistDec (-p) Fc) (2 * p) p p ∧ twistInc p (twistInc (-p) W) = W ∧ twistDec p (twistDec (-p) F) = F)) ∧ (∃ (W F Fc : ℤ → Submodule ℂ ℂ), Monotone W ∧ Antitone F ∧ Antitone Fc ∧ IsPure W F Fc 0 0 0 ∧ ∀ p : ℤ, IsPure (twistInc (-p) W) (twistDec (-p) F) (twistDec (-p) Fc) (2 * p) p p ∧ grDecDim (twistDec (-p) F) p = 1 ∧ (∀ r : ℤ, r ≠ p → grDecDim (twistDec (-p) F) r = 0)) := by sorry

end OMA.S_mo_294680
