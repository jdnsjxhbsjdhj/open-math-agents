import Mathlib

namespace OMA.S_mo_135743

/-!
# Holomorphic foliation filtration on differential forms and filtration-preserving parametrices

Source: https://mathoverflow.net/q/135743 (question body considers a regular holomorphic
foliation F on a compact complex manifold X inducing a decreasing filtration on differential forms
by annihilation by Lambda^k F, preserved by dbar, and asks for a parametrix P preserving the same
filtration).

Formalized here are the exact filtered homological-algebra and matrix-block identities:
(1) exact filtration stability of the homotopy defect H = id - (d o P + P o d): if d and P
    preserve every filtration level F^k, then H preserves every F^k, and if d o P + P o d = id
    with d^2 = 0 then d(F^k) subset ker d inter F^k and P sends every d-cocycle in F^k to a
    cochain in F^k whose differential recovers the cocycle;
(2) exact annihilator filtration characterization: for any bilinear pairing mu : L -> M -> N
    and subspace S subset L, define annFil mu S = {a in M | forall b in S, mu b a = 0}; any linear
    map T intertwining mu (mu b (T a) = Q (mu b a) for linear Q) preserves annFil mu S;
(3) exact 2x2 lower-triangular block-matrix algebra modeling a 2-step filtration-preserving
    operator (A_{0,1} = 0): closed under addition, multiplication, and explicit inverse when
    the diagonal entries are nonzero;
(4) exact n x n lower-triangular matrix closure under addition, identity, and multiplication
    (modeling general n-step filtration-preserving linear operators on Fin n -> R).

Not formalized: elliptic pseudodifferential parametrix construction for dbar on compact complex
manifolds or Lie-foliation leafwise Hodge theory.

Credit: @yhay81
-/

universe u v w

def annFil {R : Type u} [CommRing R] {L : Type v} {M : Type w} {N : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (μ : L →ₗ[R] M →ₗ[R] N) (S : Submodule R L) :
    Submodule R M where
  carrier := {a | ∀ b ∈ S, μ b a = 0}
  add_mem' ha₁ ha₂ b hb := by rw [map_add, ha₁ b hb, ha₂ b hb, add_zero]
  zero_mem' b _ := map_zero (μ b)
  smul_mem' r _ ha b hb := by rw [map_smul, ha b hb, smul_zero]

def lowerTriMat {R : Type u} [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i.val < j.val → A i j = 0

def low2 {R : Type u} [CommRing R] (a c d : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![a, 0], ![c, d]]

theorem main : (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] (F : ℕ → Submodule R M) (d P : M →ₗ[R] M), (∀ k v, v ∈ F k → d v ∈ F k) → (∀ k v, v ∈ F k → P v ∈ F k) → (∀ k v, v ∈ F k → v - (d (P v) + P (d v)) ∈ F k) ∧ (d.comp d = 0 → ∀ k v, v ∈ F k → d v ∈ F k ∧ d (d v) = 0) ∧ (d.comp P + P.comp d = LinearMap.id → ∀ k v, v ∈ F k → d v = 0 → P v ∈ F k ∧ d (P v) = v)) ∧ (∀ (R : Type u) [CommRing R] (L : Type v) (M N : Type w) [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (μ : L →ₗ[R] M →ₗ[R] N) (S₁ S₂ : Submodule R L) (T : M →ₗ[R] M) (Q : N →ₗ[R] N), (S₁ ≤ S₂ → annFil μ S₂ ≤ annFil μ S₁) ∧ ((∀ b ∈ S₁, ∀ a, μ b (T a) = Q (μ b a)) → ∀ a ∈ annFil μ S₁, T a ∈ annFil μ S₁)) ∧ (∀ (K : Type u) [Field K] (a c d : K), a ≠ 0 → d ≠ 0 → low2 a c d * low2 a⁻¹ (-c / (a * d)) d⁻¹ = 1 ∧ low2 a⁻¹ (-c / (a * d)) d⁻¹ * low2 a c d = 1 ∧ lowerTriMat 2 (low2 a⁻¹ (-c / (a * d)) d⁻¹)) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), lowerTriMat n (1 : Matrix (Fin n) (Fin n) R) ∧ (lowerTriMat n A → lowerTriMat n B → lowerTriMat n (A + B) ∧ lowerTriMat n (A * B))) := by sorry

end OMA.S_mo_135743
