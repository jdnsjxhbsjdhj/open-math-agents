/-
Tautological classes on moduli of flat connections via the Künneth slant product

Source: https://mathoverflow.net/questions/446127
Given a smooth complex manifold X, a connected complex algebraic group G, and
the moduli stack M of flat G-connections with tautological bundle E on M × X,
the question defines tautological classes c_γ(E) ∈ H^*(M) by taking a universal
class c(E) ∈ H^*(M × X) = H^*(M) ⊗ H^*(X) and projecting against γ ∈ H^*(X),
and asks when these tautological classes generate H^*(M) (noting Markman's
theorem for curves X and G = GL_r).

We formalize the exact algebraic and cohomological core of the slant product
producing tautological classes from H^*(M) ⊗_k H^*(X):
1. Construction and bilinearity of the slant product:
   For any k-modules M, H and any linear functional α : H ->ₗ[k] k (modeling
   evaluation against a homology class γ ∈ H_j(X) or Poincaré pairing
   ∫_X (-) ∪ γ), define slant α : M ⊗_k H ->ₗ[k] M by m ⊗ h ↦ α h • m.
   Prove slant is k-linear in α: slant (a • α + b • β) = a • slant α + b • slant β.
2. Naturality / base-change projection formula:
   For any pullback f^* : M' ->ₗ[k] M (induced by a morphism of moduli stacks
   N -> M) and any z ∈ M' ⊗_k H:
   slant α ((f^* ⊗ id) z) = f^* (slant α z)!
   (So tautological classes are strictly functorial under pullback!)
3. Exact Künneth recovery via dual basis:
   If H has a finite basis b : Basis (Fin r) k H (modeling H^j(X, ℚ) of Betti
   number r = b_j(X)), then EVERY class z ∈ M ⊗_k H decomposes uniquely as
   z = ∑ l : Fin r, (slant (b.coord l) z) ⊗ₜ b l!
   In particular, z = 0 iff ALL tautological classes slant (b.coord l) z vanish!
4. Degree bookkeeping for a compact Riemann surface X = Σ_g:
   A universal class c_d ∈ H^{2d}(BG) paired with H^j(Σ_g) (j ∈ {0, 1, 2})
   gives tautological classes in degrees 2d, 2d - 1, 2d - 2, and with Betti
   numbers (b_0, b_1, b_2) = (1, 2g, 1), the total number of tautological
   generators from c_d is 1 + 2g + 1 = 2g + 2 (and for d = 1, 2g + 2 classes)!

Not formalized: Markman's theorem that tautological classes generate the full
rational cohomology ring H^*(M_{flat}(Σ_g, GL_r), ℚ).

Conventions: Explicit universes u, v; tensor products via TensorProduct k M H;
bases via Module.Basis (Fin r) k H.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_446127

universe u v

/-- Slant product M ⊗_k H →ₗ[k] M induced by a functional α : H →ₗ[k] k. -/
noncomputable def slant {k : Type u} [CommRing k] {M H : Type v}
    [AddCommGroup M] [Module k M] [AddCommGroup H] [Module k H]
    (α : H →ₗ[k] k) : TensorProduct k M H →ₗ[k] M :=
  TensorProduct.lift
    { toFun := fun m =>
        { toFun := fun h => α h • m
          map_add' := fun h1 h2 => by rw [map_add, add_smul]
          map_smul' := fun c h => by simp [smul_smul] }
      map_add' := fun m1 m2 => LinearMap.ext fun h => smul_add (α h) m1 m2
      map_smul' := fun c m => LinearMap.ext fun h => by
        dsimp; rw [smul_comm] }

theorem main : (∀ (k : Type u) [CommRing k] (M H : Type v) [AddCommGroup M] [Module k M] [AddCommGroup H] [Module k H] (a b : k) (α β : H →ₗ[k] k), slant (a • α + b • β) = a • slant (M := M) α + b • slant (M := M) β) ∧ (∀ (k : Type u) [CommRing k] (M' M H : Type v) [AddCommGroup M'] [Module k M'] [AddCommGroup M] [Module k M] [AddCommGroup H] [Module k H] (α : H →ₗ[k] k) (f : M' →ₗ[k] M) (z : TensorProduct k M' H), slant α (TensorProduct.map f LinearMap.id z) = f (slant α z)) ∧ (∀ (k : Type u) [CommRing k] (M H : Type v) [AddCommGroup M] [Module k M] [AddCommGroup H] [Module k H] (r : ℕ) (b : Module.Basis (Fin r) k H) (z : TensorProduct k M H), z = ∑ l : Fin r, (slant (b.coord l) z) ⊗ₜ[k] b l ∧ (z = 0 ↔ ∀ l : Fin r, slant (b.coord l) z = 0)) ∧ (∀ (g d : ℕ), 1 ≤ d → (2 * d - 0 = 2 * d) ∧ (2 * d - 1 + 1 = 2 * d) ∧ (2 * d - 2 + 2 = 2 * d) ∧ (1 + 2 * g + 1 = 2 * g + 2)) := by sorry

end OMA.S_mo_446127
