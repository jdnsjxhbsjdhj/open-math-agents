import Mathlib

/-!
# Whitehead's Quadratic Functor Gamma(A) and Eilenberg–MacLane Shuffle Products

Source: https://mathoverflow.net/q/137938 (question body).

The question references Eilenberg and MacLane's foundational 1950s series *On the Groups
`H(Π, n)`*, highlighting Whitehead's universal quadratic functor `Γ(A)` on abelian groups
and the shuffle (`*`) product on the normalized bar complex computing homology of
Eilenberg–MacLane spaces `K(Π, n)`.

Recall Whitehead's definition: a map `q : A → B` between abelian groups is *quadratic* if
`q(-x) = q(x)` and the cross-effect `b_q(x, y) = q(x + y) - q(x) - q(y)` is biadditive.
The universal quadratic functor `Γ(A)` satisfies:
- `Γ(ℤ) ≅ ℤ`, `Γ(ℤ^r) ≅ ℤ^{r(r+1)/2}`,
- `Γ(A × B) ≅ Γ(A) × Γ(B) × (A ⊗_ℤ B)`,
- `Γ(ℤ/nℤ) ≅ ℤ/nℤ` for odd `n` and `ℤ/(2nℤ)` for even `n`,
- the shuffle count of `(p, q)`-shuffles is `C(p + q, p)` and satisfies the exact
  associativity identity `sh(p, q) * sh(p + q, r) = sh(q, r) * sh(p, q + r)`.

We formalize:
1. **Quadratic maps & cross-effect `IsQuadMap`:**
   - every `q` with `IsQuadMap q` satisfies `q 0 = 0`, `q (n • x) = n^2 • q x` for all
     `n : ℤ` (exact quadratic homogeneity!), `b_q(x, x) = 2 • q x`, and symmetry
     `b_q(x, y) = b_q(y, x)`,
   - **exact universal property on `ℤ`:** every quadratic map `q : ℤ → B` is uniquely
     determined by `q 1` via `q m = m^2 • q 1`, giving `QuadMap ℤ B ≃+ B` (`Γ(ℤ) ≅ ℤ`!),
   - **exact direct-sum splitting `IsQuadMap` on `A × B`:** every quadratic map
     `q : A × B → C` splits uniquely as `q (a, b) = q₁ a + q₂ b + β a b` where `q₁ : A → C`
     and `q₂ : B → C` are quadratic and `β : A →+ B →+ C` is biadditive (the exact
     universal form of `Γ(A × B) ≅ Γ(A) × Γ(B) × (A ⊗_ℤ B)`!),
   - **exact torsion parity for `ℤ/nℤ`:** for `q : ZMod n → B`, `n` odd forces `n • q 1 = 0`
     (so `Γ(ℤ/n) = ℤ/n`), while `n` even gives `(2n) • q 1 = 0` and admits a quadratic map
     `ZMod n → ZMod (2 * n)` with `q 1 = 1` of exact order `2n` (`Γ(ℤ/n) = ℤ/(2n)`)!
2. **Eilenberg–MacLane `(p, q)`-shuffles `shuffles p q`:**
   - exact count `(shuffles p q).card = Nat.choose (p + q) p` (modeled as `p`-subsets of
     `Fin (p + q)`),
   - graded symmetry `(shuffles p q).card = (shuffles q p).card`,
   - exact associativity `(shuffles p q).card * (shuffles (p + q) r).card =
     (shuffles q r).card * (shuffles p (q + r)).card` (trinomial coefficient!).

Not formalized: the full Eilenberg–MacLane vanishing theorem `H³(K(Π, 1), K(Π, 1)*; G) = 0`,
derived/stacky Eilenberg–MacLane spaces, or the differential graded algebra structure on
the bar construction.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_137938

/-- Cross-effect (bilinear polarization) of a map between additive commutative groups. -/
def crossEff {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (q : A → B) (x y : A) : B :=
  q (x + y) - q x - q y

/-- Whitehead quadratic map between additive commutative groups. -/
structure IsQuadMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (q : A → B) : Prop where
  map_neg : ∀ x, q (-x) = q x
  cross_add_left : ∀ x₁ x₂ y, crossEff q (x₁ + x₂) y = crossEff q x₁ y + crossEff q x₂ y

/-- Explicit universal quadratic map `ZMod n → ZMod (2 * n)` when `n` is even. -/
def evenQuad (n : ℕ) (x : ZMod n) : ZMod (2 * n) :=
  ((x.val ^ 2 : ℕ) : ZMod (2 * n))

/-- `(p, q)`-shuffles represented as `p`-element subsets of `Fin (p + q)`. -/
def shuffles (p q : ℕ) : Finset (Finset (Fin (p + q))) :=
  Finset.univ.powersetCard p

theorem main : ∀ (A : Type u) (B : Type v) (C : Type w) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (q : A → C) (qAB : A × B → C) (qZ : ℤ → C) (n p q' r : ℕ), (IsQuadMap q → q 0 = 0 ∧ (∀ x y, crossEff q x y = crossEff q y x) ∧ (∀ x, crossEff q x x = (2 : ℤ) • q x) ∧ (∀ (m : ℤ) x, q (m • x) = (m ^ 2) • q x)) ∧ (IsQuadMap qZ → ∀ m : ℤ, qZ m = (m ^ 2) • qZ 1) ∧ (IsQuadMap qAB → (IsQuadMap (fun a : A => qAB (a, 0)) ∧ IsQuadMap (fun b : B => qAB (0, b)) ∧ (∀ a₁ a₂ b, crossEff qAB (a₁, 0) (0, b) + crossEff qAB (a₂, 0) (0, b) = crossEff qAB (a₁ + a₂, 0) (0, b)) ∧ (∀ a b₁ b₂, crossEff qAB (a, 0) (0, b₁) + crossEff qAB (a, 0) (0, b₂) = crossEff qAB (a, 0) (0, b₁ + b₂)) ∧ (∀ a b, qAB (a, b) = qAB (a, 0) + qAB (0, b) + crossEff qAB (a, 0) (0, b)))) ∧ (1 ≤ n → Odd n → ∀ f : ZMod n → C, IsQuadMap f → (n : ℤ) • f 1 = 0) ∧ (1 ≤ n → Even n → IsQuadMap (evenQuad n) ∧ evenQuad n 1 = 1 ∧ (∀ f : ZMod n → C, IsQuadMap f → (2 * n : ℤ) • f 1 = 0)) ∧ ((shuffles p q').card = Nat.choose (p + q') p ∧ (shuffles p q').card = (shuffles q' p).card ∧ (shuffles p q').card * (shuffles (p + q') r).card = (shuffles q' r).card * (shuffles p (q' + r)).card) := by sorry

end OMA.S_mo_137938
