import Mathlib

namespace OMA.S_mo_140510

/-!
# Normal Cartan connections: quotient Lie algebra, CE 2-cocycle pullback, and Ad-invariance

Source: https://mathoverflow.net/q/140510 (question body considers a normal inclusion of Lie
groups H hookrightarrow G with quotient Lie algebra k = g / h, a Cartan connection inducing
phi_x : T_x X -> g / h a linear isomorphism, and pullbacks phi^* mu of H-invariant
Chevalley-Eilenberg cocycles mu in CE^{n+1}(k)).

Formalized here are the exact Lie-algebraic and Chevalley-Eilenberg cocycle identities:
(1) exact induced Lie bracket on the quotient k = g / h of any Lie algebra g by a Lie ideal h:
    the quotient map q : g -> g / h is surjective, preserves the bracket, and g / h obeys
    skew-symmetry and the Jacobi identity;
(2) exact pullback invariance of Chevalley-Eilenberg 2-cocycles under any Lie algebra morphism
    phi : L -> k: if mu : k -> k -> R is bilinear, alternating (mu x x = 0), and satisfies the CE
    2-cocycle identity mu [x, y] z + mu [y, z] x + mu [z, x] y = 0, then phi^* mu (u, v) =
    mu (phi u) (phi v) is a CE 2-cocycle on L (and if phi is a Lie algebra equivalence, mu is a
    CE 2-cocycle iff phi^* mu is a CE 2-cocycle!);
(3) exact descent of an H-automorphism preserving h: if sigma : g -> g is a Lie-algebra morphism
    with sigma(h) subset h, then sigma descends to a unique Lie-algebra morphism sigma_bar on g / h
    commuting with the quotient map;
(4) exact H-invariance preservation under equivariant pullback: if mu is sigma_bar-invariant and
    phi is (tau, sigma_bar)-equivariant, then phi^* mu is tau-invariant.

Not formalized: higher-degree (n + 1 >= 3) Cartan-geometry prolongation theory or super-Poincare
cocycle classifications in supergravity.

Credit: @yhay81
-/

universe u v w

def ce2Cocycle {R : Type u} [CommRing R] {K : Type v} [LieRing K] [LieAlgebra R K]
    (μ : K →ₗ[R] K →ₗ[R] R) : Prop :=
  (∀ x : K, μ x x = 0) ∧
  (∀ x y z : K, μ ⁅x, y⁆ z + μ ⁅y, z⁆ x + μ ⁅z, x⁆ y = 0)

def pullback2 {R : Type u} [CommRing R] {L : Type v} {K : Type w}
    [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K]
    (φ : L →ₗ⁅R⁆ K) (μ : K →ₗ[R] K →ₗ[R] R) : L →ₗ[R] L →ₗ[R] R :=
  { toFun := fun x => (μ (φ x)).comp φ.toLinearMap
    map_add' := fun x y => by ext z; simp [map_add]
    map_smul' := fun r x => by ext z; simp [map_smul] }

def quotHom {R : Type u} [CommRing R] {G : Type v} [LieRing G] [LieAlgebra R G]
    (H : LieIdeal R G) : G →ₗ⁅R⁆ G ⧸ H :=
  { Submodule.mkQ H.toSubmodule with
    map_lie' := fun {_ _} => rfl }

theorem main : (∀ (R : Type u) [CommRing R] (G : Type v) [LieRing G] [LieAlgebra R G] (H : LieIdeal R G), let q : G →ₗ⁅R⁆ G ⧸ H := quotHom H; Function.Surjective q ∧ (∀ x y : G, q ⁅x, y⁆ = ⁅q x, q y⁆) ∧ (∀ a b : G ⧸ H, ⁅a, b⁆ = -⁅b, a⁆) ∧ (∀ a b c : G ⧸ H, ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ = 0)) ∧ (∀ (R : Type u) [CommRing R] (L : Type v) (K : Type w) [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K] (φ : L →ₗ⁅R⁆ K) (μ : K →ₗ[R] K →ₗ[R] R), ce2Cocycle μ → ce2Cocycle (pullback2 φ μ)) ∧ (∀ (R : Type u) [CommRing R] (L : Type v) (K : Type w) [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K] (φ : L ≃ₗ⁅R⁆ K) (μ : K →ₗ[R] K →ₗ[R] R), ce2Cocycle (pullback2 φ.toLieHom μ) ↔ ce2Cocycle μ) ∧ (∀ (R : Type u) [CommRing R] (G : Type v) [LieRing G] [LieAlgebra R G] (H : LieIdeal R G) (σ : G →ₗ⁅R⁆ G), (∀ h ∈ H, σ h ∈ H) → ∃! σbar : (G ⧸ H) →ₗ⁅R⁆ (G ⧸ H), ∀ x : G, σbar (quotHom H x) = quotHom H (σ x)) ∧ (∀ (R : Type u) [CommRing R] (L : Type v) (K : Type w) [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K] (φ : L →ₗ⁅R⁆ K) (τ : L →ₗ⁅R⁆ L) (σ : K →ₗ⁅R⁆ K) (μ : K →ₗ[R] K →ₗ[R] R), (∀ u, φ (τ u) = σ (φ u)) → (∀ x y, μ (σ x) (σ y) = μ x y) → ∀ u v, pullback2 φ μ (τ u) (τ v) = pullback2 φ μ u v) := by sorry

end OMA.S_mo_140510
