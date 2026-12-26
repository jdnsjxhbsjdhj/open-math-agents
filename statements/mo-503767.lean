/-
MMP over finite fields: Galois invariance of canonical class, adjunction, and surface contraction termination

Source: https://mathoverflow.net/questions/503767
Asking how much of the Minimal Model Programme extends from algebraically
closed fields to finite fields (expressing concern about Gal(k̄/k)-invariance
of K_X and running surface MMP over finite fields including 𝔽₂).

We formalize the exact algebraic, Galois-invariance, and intersection-theoretic
theorems behind these two points:
1. Galois invariance of the canonical bundle transition determinant (all char!):
   For ANY field extension L / k, ANY k-algebra automorphism σ : L ≃ₐ[k] L
   (e.g. σ ∈ Gal(k̄/k)), ANY dimension d, ANY Jacobian transition matrix
   A : Matrix (Fin d) (Fin d) k, and ANY pluricanonical power m : ℕ:
   σ ((A.map (algebraMap k L)).det ^ m) = (A.map (algebraMap k L)).det ^ m!
   (More generally, for ANY L-matrix B, (B.map σ).det = σ B.det, so the
    canonical bundle K_X and every pluricanonical bundle mK_X are canonically
    Gal(k̄/k)-invariant in EVERY characteristic!)
2. Galois invariance of the canonical adjunction genus on a surface:
   Given ANY group G acting on an abelian group N (modeling N¹(X_{k̄})) by
   additive automorphisms preserving an intersection pairing I : N →+ N →+ ℤ
   and fixing the canonical class K (∀ g, g • K = K):
   For every g ∈ G and C ∈ N, I (g • K) (g • C) + I (g • C) (g • C) =
     I K C + I C C, and g • K + g • C = g • (K + C)!
3. Smooth surface MMP termination bound (Castelnuovo (-1)-curve contractions):
   When contracting a (-1)-curve E (E² = -1, K·E = -1) via π : X → Y,
   K_X = π^* K_Y + E gives K_X² = K_Y² - 1 (so K_Y² = K_X² + 1 strictly increases!)
   and Picard rank drops ρ(Y) = ρ(X) - 1; hence any finite sequence of
   contractions starting from Picard rank ρ₀ ≥ 1 terminates in at most ρ₀ - 1 steps!
4. Frobenius invariance on 𝔽_p (characteristic-p base field):
   For EVERY prime p and EVERY k : ℕ, ∀ a : ZMod p, a ^ (p ^ k) = a!

Not formalized: threefold MMP termination/abundance for p > 5 or Tanaka's
theorem on excellent surfaces.

Conventions: Explicit universes u, v; Galois automorphisms via L ≃ₐ[k] L;
matrices over Fin d.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_503767

universe u v

theorem main : (∀ (k L : Type u) [Field k] [Field L] [Algebra k L] (σ : L ≃ₐ[k] L) (d m : ℕ) (B : Matrix (Fin d) (Fin d) L) (A : Matrix (Fin d) (Fin d) k), (B.map σ).det = σ B.det ∧ σ ((A.map (algebraMap k L)).det ^ m) = (A.map (algebraMap k L)).det ^ m) ∧ (∀ (G : Type u) [Group G] (N : Type v) [AddCommGroup N] [DistribMulAction G N] (I : N →+ N →+ ℤ) (K : N), (∀ (g : G) (x y : N), I (g • x) (g • y) = I x y) → (∀ g : G, g • K = K) → ∀ (g : G) (C : N), I (g • K) (g • C) + I (g • C) (g • C) = I K C + I C C ∧ I K (g • C) = I K C) ∧ (∀ (ρ0 : ℕ) (k0 : ℤ) (ρ : ℕ → ℕ) (Ksq : ℕ → ℤ) (steps : ℕ), ρ 0 = ρ0 → Ksq 0 = k0 → (∀ t < steps, 1 ≤ ρ (t + 1) ∧ ρ (t + 1) + 1 = ρ t ∧ Ksq (t + 1) = Ksq t + 1) → 1 ≤ ρ0 → steps ≤ ρ0 - 1 ∧ Ksq steps = k0 + (steps : ℤ)) ∧ (∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ZMod p), a ^ (p ^ k) = a) := by sorry

end OMA.S_mo_503767
