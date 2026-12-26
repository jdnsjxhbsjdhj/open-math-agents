/-
Crystalline cycle class map c_{1,cris} : NS(X)_Q -> H^2_cris(X/W)[1/p], Hodge index theorem, and Picard bound

Source: https://mathoverflow.net/questions/496423
The question asks about the image of the crystalline first Chern class map
c_{1,cris} : Pic(X) -> H^2_cris(X/W)[1/p] for a smooth projective variety X
over an algebraically closed field of characteristic p > 0, in analogy with the
characteristic-0 Lefschetz (1,1)-theorem.

We formalize the exact intersection-theoretic and cohomological theorems
governing c_{1,cris} (Hodge index, numerical-to-cohomological injectivity,
Picard bound rho <= b_2, and the char-0 vs char-p K3 contrast):
1. Generalized Hodge Index Theorem and injectivity of the cycle class map:
   Let V (modeling NS(X)_Q) and H2 (modeling H^2_cris(X/W)[1/p]) be finite-
   dimensional Q-vector spaces equipped with symmetric bilinear pairings B on V
   and Q on H2, an ample class H : V with B H H > 0 such that B is negative
   definite on H^perp (for all v, B H v = 0 -> v != 0 -> B v v < 0), and a
   Q-linear cycle-class map c1 : V ->ₗ[Q] H2 preserving pairings
   (Q (c1 u) (c1 v) = B u v). Then:
   - Hodge Index inequality: for every D : V, B D D * B H H <= (B D H)^2,
     with equality iff D is a scalar multiple of H (∃ t : Q, D = t • H);
   - Nondegeneracy of B: (∀ w : V, B v w = 0) -> v = 0;
   - Injectivity of c1: Function.Injective c1;
   - Picard number bound: Module.finrank Q V <= Module.finrank Q H2 (rho <= b_2).
2. Characteristic-0 vs characteristic-p K3 numerical contrast:
   For a K3 surface (b_2 = 22, h^{2,0} = h^{0,2} = 1, h^{1,1} = 20):
   - b_2 = h^{2,0} + h^{1,1} + h^{0,2} = 22;
   - in characteristic 0, Lefschetz (1,1) forces rho <= h^{1,1} = 20 < b_2;
   - in characteristic p > 0, crystalline cohomology admits a full-rank
     signature-(1, 21) lattice embedding into H^2_cris of dimension 22
     (explicitly modeled by diag(1, -1, ..., -1) on Fin 22 -> Q), achieving
     rho = 22 = b_2 > h^{1,1} = 20 (modeling supersingular K3 surfaces)!

Not formalized: the crystalline Tate conjecture predicting that the image of
c_{1,cris} equals the Frobenius-invariant subspace H^2_cris(X/W)[1/p]^{F=p}.

Conventions: Explicit universes u, v; symmetric bilinear forms via LinearMap.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_496423

universe u v

/-- Standard Minkowski signature-(1, n) pairing on Fin (n + 1) -> Q: u_0 v_0 - sum_{i>=1} u_i v_i. -/
def minkPair (n : ℕ) : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ where
  toFun u :=
    { toFun := fun v => u 0 * v 0 - ∑ i : Fin n, u i.succ * v i.succ
      map_add' := fun v1 v2 => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∑ i : Fin n, u i.succ * (c * v i.succ) = c * ∑ i : Fin n, u i.succ * v i.succ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        rw [h]; ring }
  map_add' u1 u2 := LinearMap.ext fun v => by
    dsimp; simp only [add_mul, Finset.sum_add_distrib]; ring
  map_smul' c u := LinearMap.ext fun v => by
    dsimp
    have h : ∑ i : Fin n, c * u i.succ * v i.succ = c * ∑ i : Fin n, u i.succ * v i.succ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h]; ring

theorem main : (∀ (V : Type u) (H2 : Type v) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup H2] [Module ℚ H2] [FiniteDimensional ℚ H2] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (Q : H2 →ₗ[ℚ] H2 →ₗ[ℚ] ℚ) (H : V) (c1 : V →ₗ[ℚ] H2), (∀ x y : V, B x y = B y x) → 0 < B H H → (∀ v : V, B H v = 0 → v ≠ 0 → B v v < 0) → (∀ x y : V, Q (c1 x) (c1 y) = B x y) → (∀ D : V, B D D * B H H ≤ (B D H) ^ 2 ∧ (B D D * B H H = (B D H) ^ 2 ↔ ∃ t : ℚ, D = t • H)) ∧ (∀ v : V, (∀ w : V, B v w = 0) → v = 0) ∧ Function.Injective c1 ∧ Module.finrank ℚ V ≤ Module.finrank ℚ H2) ∧ ((1 : ℕ) + 20 + 1 = 22 ∧ 20 < 22 ∧ (∀ x y : Fin 22 → ℚ, minkPair 21 x y = minkPair 21 y x) ∧ 0 < minkPair 21 (fun i => if i = 0 then 1 else 0) (fun i => if i = 0 then 1 else 0) ∧ (∀ v : Fin 22 → ℚ, minkPair 21 (fun i => if i = 0 then 1 else 0) v = 0 → v ≠ 0 → minkPair 21 v v < 0) ∧ Module.finrank ℚ (Fin 22 → ℚ) = 22 ∧ 20 < Module.finrank ℚ (Fin 22 → ℚ)) := by sorry

end OMA.S_mo_496423
