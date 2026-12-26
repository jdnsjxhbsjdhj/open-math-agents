import Mathlib

/-!
# Galois descent for representations of a group extension: no condition is needed

Source: https://mathoverflow.net/questions/149718

The post takes an extension 1 -> P_0 -> P -> Gal[F] -> 1, writes P[F'] for the preimage of Gal[F'] and calls a
representation of P[F'] a P-motive over F'. It asks whether there is a simple condition (for example in terms of Galois
cohomology and P_0) which dictates whether P-motives obey Galois descent.

Here `P` is any group, `N` is any normal subgroup (the group P[F'] for a finite Galois extension F' of F, so that `P ⧸ N`
is Gal(F'/F)), `k` is any commutative ring and `V` any `k`-module. Fix a set-theoretic section `s` of `P → P ⧸ N`.
A descent datum on a representation `ρ₁` of `N` on `V` is a family `φ γ` of endomorphisms of `V`, for `γ` in `P ⧸ N`, with
* `twist`: `φ γ` intertwines `ρ₁` with its conjugate by `s γ`,
* `cocycle`: `φ γ * φ δ = ρ₁ (c γ δ) * φ (γ * δ)`, where `c γ δ = s γ * s δ * (s (γ * δ))⁻¹` is the 2-cocycle of the
  extension, with values in `N`,
* `unit`: `φ 1 = ρ₁ (s 1)`.
If `s` is a homomorphism (a split extension), this is an action of `P ⧸ N` on `V` that normalizes `ρ₁` as prescribed.

`main` states that descent holds with no condition on the extension: the elements of `N` that occur in the
conditions exist, the restriction of a representation of `P` is a descent datum, every descent datum comes from exactly
one representation of `P` that extends `ρ₁`, and a linear map between representations of `P` is equivariant if and only if
it is equivariant for `N` and commutes with the descent data.
-/

namespace OMA.S_mo_149718

/-- A descent datum from `N` to `P` on the representation `ρ₁` of `N`, relative to the section `s`. -/
structure IsDescentDatum {k P V : Type} [CommRing k] [Group P] [AddCommGroup V] [Module k V]
    (N : Subgroup P) [N.Normal] (s : P ⧸ N → P) (ρ₁ : N →* Module.End k V)
    (φ : P ⧸ N → Module.End k V) : Prop where
  twist : ∀ (γ : P ⧸ N) (n m : N), (m : P) = s γ * n * (s γ)⁻¹ → φ γ * ρ₁ n = ρ₁ m * φ γ
  cocycle : ∀ (γ δ : P ⧸ N) (m : N), (m : P) = s γ * s δ * (s (γ * δ))⁻¹ → φ γ * φ δ = ρ₁ m * φ (γ * δ)
  unit : ∀ m : N, (m : P) = s 1 → φ 1 = ρ₁ m

theorem main :
    ∀ (k : Type) [CommRing k] (P : Type) [Group P] (N : Subgroup P) [N.Normal]
      (s : P ⧸ N → P), (∀ γ : P ⧸ N, (QuotientGroup.mk (s γ) : P ⧸ N) = γ) →
      -- the elements of N that occur in the conditions exist
      ((∀ (γ : P ⧸ N) (n : N), ∃ m : N, (m : P) = s γ * n * (s γ)⁻¹) ∧
        (∀ γ δ : P ⧸ N, ∃ m : N, (m : P) = s γ * s δ * (s (γ * δ))⁻¹) ∧ ∃ m : N, (m : P) = s 1) ∧
      ∀ (V : Type) [AddCommGroup V] [Module k V] (ρ₁ : N →* Module.End k V),
        -- restriction gives a descent datum
        (∀ ρ : P →* Module.End k V, (∀ n : N, ρ n = ρ₁ n) → IsDescentDatum N s ρ₁ fun γ => ρ (s γ)) ∧
        -- every descent datum is effective, in a unique way
        (∀ φ : P ⧸ N → Module.End k V, IsDescentDatum N s ρ₁ φ →
          ∃! ρ : P →* Module.End k V, (∀ n : N, ρ n = ρ₁ n) ∧ ∀ γ, ρ (s γ) = φ γ) ∧
        -- morphisms descend
        (∀ (W : Type) [AddCommGroup W] [Module k W] (ρ : P →* Module.End k V) (σ : P →* Module.End k W)
          (f : V →ₗ[k] W),
          (∀ (g : P) (v : V), f (ρ g v) = σ g (f v)) ↔
            ((∀ (n : N) (v : V), f (ρ n v) = σ n (f v)) ∧
              ∀ (γ : P ⧸ N) (v : V), f (ρ (s γ) v) = σ (s γ) (f v))) := by
  sorry

end OMA.S_mo_149718
