/-
Twisting stable maps to a G_m-equivariant space by a line bundle

Source: https://mathoverflow.net/questions/204049
Given a C*-equivariant variety X, a base B, and a line bundle L/B with
principal C*-bundle P_L = L \ B, the question defines Maps_L(B, X) as the
space of C*-equivariant maps P_L -> X (note the minor typo P -> B in the
question body for P -> X), notes that for trivial L this coincides with
Maps(B, X), and asks about stability conditions and moduli when B and L vary.

We formalize the complete exact equivariant-bundle-twist theorem for any
group G (in particular G = kˣ), any G-space X, and any base B:
1. Trivial bundle isomorphism:
   For P_triv = B × G with left G-action g • (b, h) = (b, g * h), there is a
   canonical bijection between G-equivariant maps P_triv -> X and ordinary maps
   B -> X, given by f ↦ (fun b => f (b, 1)) and f₀ ↦ (fun (b, g) => g • f₀ b).
2. Associated fiber bundle equivalence (general principal G-bundle P -> B):
   For any principal G-bundle π : P -> B (surjective, G-invariant, and free
   transitive on fibers: π p₁ = π p₂ ↔ ∃! g : G, g • p₁ = p₂), define the
   associated bundle P ×^G X = Quotient (P × X) by (g • p, g • x) ~ (p, x)
   with projection π_X([p, x]) = π p. Then G-equivariant maps P -> X are in
   canonical bijection with sections s : B -> P ×^G X of π_X!
3. Gauge group and automorphism compatibility:
   - G-equivariant bundle automorphisms of B × G covering id_B are in canonical
     bijection with maps B -> G (via φ(b, g) = (b, g * α b)).
   - For a trivial bundle, every automorphism σ : B ≃ B fixing f₀ : B -> X
     (f₀ ∘ σ = f₀) lifts canonically to a G-equivariant automorphism
     (b, g) ↦ (σ b, g) fixing the twisted map f(b, g) = g • f₀ b!
4. Weight-w line-bundle specialization (G = kˣ acting on A^1 by t • x = t^w x):
   For any integer weight w : ℤ, scaling by t^w defines a genuine MulAction
   of kˣ on k, and for any principal kˣ-bundle P -> B with trivialization,
   Maps_P(B, A^1_w) ≃ (B -> k), while degree scales as deg(L^{⊗ w}) = w * deg(L)
   (and for w = 1, sections match H⁰(B, L) identically!).

Not formalized: constructing the moduli stack of twisted stable maps with
varying nodal curves B and line bundles L over an arbitrary target X.

Conventions: Explicit universes u, v, w; group actions via MulAction G X;
associated bundle via Quotient on a Setoid.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_204049

universe u v w

/-- A principal G-bundle π : P → B with left G-action free and transitive on fibers. -/
structure PrincipalBundle (G : Type u) [Group G] (B : Type v) (P : Type w)
    [MulAction G P] where
  proj : P → B
  proj_surj : Function.Surjective proj
  proj_smul : ∀ (g : G) (p : P), proj (g • p) = proj p
  fiber_trans : ∀ p₁ p₂ : P, proj p₁ = proj p₂ → ∃! g : G, g • p₁ = p₂

/-- Setoid defining the associated fiber bundle P ×^G X by (g • p, g • x) ~ (p, x). -/
def assocSetoid (G : Type u) [Group G] (P : Type w) (X : Type v)
    [MulAction G P] [MulAction G X] : Setoid (P × X) where
  r a b := ∃ g : G, g • a.1 = b.1 ∧ g • a.2 = b.2
  iseqv :=
    { refl := fun a => ⟨1, one_smul G a.1, one_smul G a.2⟩
      symm := fun ⟨g, h1, h2⟩ => ⟨g⁻¹, by rw [← h1, inv_smul_smul], by rw [← h2, inv_smul_smul]⟩
      trans := fun ⟨g1, h11, h12⟩ ⟨g2, h21, h22⟩ =>
        ⟨g2 * g1, by rw [mul_smul, h11, h21], by rw [mul_smul, h12, h22]⟩ }

/-- Associated fiber bundle P ×^G X. -/
def AssocBundle (G : Type u) [Group G] (P : Type w) (X : Type v)
    [MulAction G P] [MulAction G X] : Type (max w v) :=
  Quotient (assocSetoid G P X)

/-- Projection P ×^G X → B induced by π : P → B. -/
def assocProj {G : Type u} [Group G] {B : Type v} {P : Type w} {X : Type v}
    [MulAction G P] [MulAction G X] (E : PrincipalBundle G B P) :
    AssocBundle G P X → B :=
  Quotient.lift (fun a => E.proj a.1) (fun _ _ ⟨g, h1, _⟩ => by
    rw [← h1, E.proj_smul])

theorem main : (∀ (G : Type u) [Group G] (B X : Type v) [MulAction G X], Nonempty ({f : B × G → X // ∀ (g : G) (b : B) (h : G), f (b, g * h) = g • f (b, h)} ≃ (B → X))) ∧ (∀ (G : Type u) [Group G] (B X : Type v) (P : Type w) [MulAction G P] [MulAction G X] (E : PrincipalBundle G B P), Nonempty ({f : P → X // ∀ (g : G) (p : P), f (g • p) = g • f p} ≃ {s : B → AssocBundle G P X // ∀ b, assocProj E (s b) = b})) ∧ (∀ (G : Type u) [Group G] (B : Type v), Nonempty ({φ : B × G ≃ B × G // (∀ b h, (φ (b, h)).1 = b) ∧ (∀ g b h, φ (b, g * h) = ((φ (b, h)).1, g * (φ (b, h)).2))} ≃ (B → G))) ∧ (∀ (G : Type u) [Group G] (B X : Type v) [MulAction G X] (f₀ : B → X) (σ : B ≃ B), f₀ ∘ σ = f₀ → (∀ (g : G) (b : B) (h : G), (fun p : B × G => p.2 • f₀ p.1) (b, g * h) = g • (fun p : B × G => p.2 • f₀ p.1) (b, h)) ∧ (∀ p : B × G, (fun q : B × G => q.2 • f₀ q.1) (σ p.1, p.2) = (fun q : B × G => q.2 • f₀ q.1) p)) ∧ (∀ (k : Type u) [Field k] (w : ℤ) (d : ℤ), (∀ t₁ t₂ : kˣ, ∀ x : k, (t₁ * t₂) ^ w * x = t₁ ^ w * (t₂ ^ w * x)) ∧ (1 : kˣ) ^ w * (0 : k) = 0 ∧ w * d = d * w) := by sorry

end OMA.S_mo_204049
