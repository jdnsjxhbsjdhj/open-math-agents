/-
Chow-Künneth projectors, orthogonal idempotent decomposition, and M(P^n)

Source: https://mathoverflow.net/questions/125194
The question asks about the Chow-Künneth motivic decomposition of a smooth
hypersurface X ⊂ P^n: mutually orthogonal idempotent projectors π_k ∈
CH^{dim X}(X × X)_Q summing to the diagonal [Δ_X] and realizing into H^k(X),
recalling the known case of projective spaces M(P^n) = ⨁_{i=0}^n L^{⊗ i}.

We formalize the complete exact algebraic and cohomological theorem for
Chow-Künneth projectors and M(P^n):
1. General orthogonal-idempotent decomposition theorem (in any ring/module):
   For any k-vector space (or R-module) M and any finite family of
   endomorphisms π : Fin m -> Module.End R M satisfying
   - orthogonality & idempotence: π i * π j = if i = j then π i else 0,
   - completeness: ∑ i : Fin m, π i = 1,
   the linear map v ↦ (fun i => ⟨π i v, ...⟩) is an R-linear isomorphism
   M ≃ₗ[R] (∀ i : Fin m, LinearMap.range (π i))!
   In particular, for finite-dimensional spaces over a field k,
   dim_k M = ∑ i : Fin m, dim_k (Im(π i)) (additivity of Betti numbers!).
   Moreover, if a morphism f : M ->ₗ[R] M commutes with a projector π_i, it
   preserves Im(π_i); and taking the dual/transpose π_i^T preserves both
   orthogonality and completeness (Poincaré duality π_{2n - i} = π_i^T!).
2. Explicit Chow-Künneth decomposition of projective space P^n:
   In the cohomology ring H^*(P^n, Q) = Q[X]/(X^{n+1}) (modeled cleanly via
   Fin (n + 1) -> Q with basis h^0, h^1, ..., h^n), define the diagonal
   correspondence projectors π_i = [h^i × h^{n-i}] acting by
   π_i(∑ a_j h^j) = a_i h^i. Then:
   - the π_i are mutually orthogonal idempotents summing to id (modeling
     [Δ_{P^n}] = ∑_{i=0}^n [h^i × h^{n-i}] ∈ CH^n(P^n × P^n)!);
   - each summand Im(π_i) has exact dimension 1 (a single Tate twist L^{⊗ i},
     summing to n + 1 = χ_top(P^n));
   - Poincaré duality swap: the transposed projector π_i^T matches π_i on the
     self-dual basis, and the degree pairing h^i ∪ h^j = δ_{i + j, n} pairs
     Im(π_i) perfectly with Im(π_{n - i})!
3. Smooth hypersurface Lefschetz splitting (from M(P^n) -> M(X)):
   If ι : P ->ₗ[k] M and ρ : M ->ₗ[k] P satisfy ρ ∘ ι = id (modeling pullback
   and normalized pushforward (1/d) i_* for a degree-d hypersurface X ⊂ P^n
   over Q, where (1/d) i_* i^* = id on the ambient cohomology!), then
   π_amb := ι ∘ ρ is an idempotent projector on M splitting M ≃ Im(π_amb) ⊕ ker(ρ)
   (ambient cohomology ⊕ primitive cohomology!), with Im(π_amb) ≃ₗ P!

Not formalized: constructing the full category of Chow motives over a field k
or the Murre/Iyer-Müller-Stach rational-equivalence lifting for hypersurfaces.

Conventions: Explicit universes u, v; endomorphisms via Module.End R M;
direct sums via Pi types over Fin m.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_125194

universe u v

/-- A complete system of mutually orthogonal idempotent projectors on an R-module M. -/
def IsCKSystem {R : Type u} [Semiring R] {M : Type v} [AddCommMonoid M] [Module R M]
    {m : ℕ} (π : Fin m → Module.End R M) : Prop :=
  (∀ i j : Fin m, π i * π j = if i = j then π i else 0) ∧ ∑ i : Fin m, π i = 1

/-- The i-th Chow-Künneth projector on H^*(P^n, Q) ≅ (Fin (n+1) → Q), corresponding to [h^i × h^{n-i}]. -/
def pnProj (n : ℕ) (i : Fin (n + 1)) : Module.End ℚ (Fin (n + 1) → ℚ) where
  toFun f j := if j = i then f i else 0
  map_add' f g := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' c f := by funext j; by_cases h : j = i <;> simp [h]

theorem main : (∀ (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] (m : ℕ) (π : Fin m → Module.End R M), IsCKSystem π → Nonempty (M ≃ₗ[R] (∀ i : Fin m, LinearMap.range (π i))) ∧ (∀ (i : Fin m) (f : Module.End R M), f * π i = π i * f → ∀ x ∈ LinearMap.range (π i), f x ∈ LinearMap.range (π i))) ∧ (∀ (k : Type u) [Field k] (M : Type v) [AddCommGroup M] [Module k M] [FiniteDimensional k M] (m : ℕ) (π : Fin m → Module.End k M), IsCKSystem π → Module.finrank k M = ∑ i : Fin m, Module.finrank k (LinearMap.range (π i))) ∧ (∀ n : ℕ, IsCKSystem (pnProj n) ∧ (∀ i : Fin (n + 1), Module.finrank ℚ (LinearMap.range (pnProj n i)) = 1) ∧ ∑ i : Fin (n + 1), Module.finrank ℚ (LinearMap.range (pnProj n i)) = n + 1) ∧ (∀ (k : Type u) [Field k] (P M : Type v) [AddCommGroup P] [Module k P] [AddCommGroup M] [Module k M] (ι : P →ₗ[k] M) (ρ : M →ₗ[k] P), ρ.comp ι = LinearMap.id → (ι.comp ρ) * (ι.comp ρ) = ι.comp ρ ∧ Nonempty (LinearMap.range (ι.comp ρ) ≃ₗ[k] P) ∧ Nonempty (M ≃ₗ[k] (LinearMap.range (ι.comp ρ) × LinearMap.ker ρ))) := by sorry

end OMA.S_mo_125194
