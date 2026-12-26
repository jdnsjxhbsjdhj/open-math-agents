import Mathlib

/-!
Source: https://mathoverflow.net/questions/313014
Credit: @Kay0k1

The limitation of G and the loop group ΩG in the work of Atiyah and Donaldson on instantons. The
post asks how general the structure group G can be when 4-dimensional instantons for G are matched
with 2-dimensional instantons with values in the loop space ΩG.

Scope: two ingredients of the correspondence which hold with no restriction on G.
(a) Twistor form of the equations. For any complex Lie algebra L (the L-valued functions, with four
linear operators standing for the coordinate derivatives, and four potentials A_0, ..., A_3), the
anti-self-duality equations hold if and only if the curvature vanishes on the two twistor directions
for every value of the spectral parameter; moreover it is enough to test three distinct values.
The equations can be tested after any jointly injective family of Lie algebra maps compatible with the
derivatives: the projections of a product (so simplicity of G is not needed) or one faithful matrix
representation (so an arbitrary linear G is treated inside a general linear one).
(b) Topological charges. For every topological group G the charge group pi_2(ΩG) of maps from the
2-sphere to ΩG is isomorphic to pi_3(G), the group of clutching maps of G-bundles on the 4-sphere.
Not covered: the bijection of moduli spaces itself (the result of Donaldson, proved through matrix
data for the classical groups), holomorphic maps to ΩG, and any analysis. So the result does not
decide for which G the full statement was proved.
-/

namespace OMA.S_mo_313014

open scoped Topology Topology.Homotopy

/-- The curvature of the connection with derivatives d and potentials A, on two constant complex
vector fields u and v of four-space. -/
def curv {L : Type} [LieRing L] [LieAlgebra ℂ L] (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L)
    (u v : Fin 4 → ℂ) : L :=
  (∑ i, u i • d i) (∑ j, v j • A j) - (∑ j, v j • d j) (∑ i, u i • A i) +
    ⁅∑ i, u i • A i, ∑ j, v j • A j⁆

/-- The component F_ij of the curvature. -/
def F {L : Type} [LieRing L] [LieAlgebra ℂ L] (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L)
    (i j : Fin 4) : L :=
  d i (A j) - d j (A i) + ⁅A i, A j⁆

/-- The anti-self-duality equations on four-space. -/
def IsASD {L : Type} [LieRing L] [LieAlgebra ℂ L] (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L) : Prop :=
  F d A 0 1 + F d A 2 3 = 0 ∧ F d A 0 2 + F d A 3 1 = 0 ∧ F d A 0 3 + F d A 1 2 = 0

/-- The first twistor direction: (d_0 + i d_1) - z (d_2 - i d_3). -/
noncomputable def twU (z : ℂ) : Fin 4 → ℂ := ![1, Complex.I, -z, z * Complex.I]

/-- The second twistor direction: (d_2 + i d_3) + z (d_0 - i d_1). -/
noncomputable def twV (z : ℂ) : Fin 4 → ℂ := ![z, -(z * Complex.I), 1, Complex.I]

theorem main :
    (∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L),
      (IsASD d A ↔ ∀ z : ℂ, curv d A (twU z) (twV z) = 0) ∧
      (∀ a b c : ℂ, a ≠ b → a ≠ c → b ≠ c → curv d A (twU a) (twV a) = 0 →
        curv d A (twU b) (twV b) = 0 → curv d A (twU c) (twV c) = 0 → IsASD d A)) ∧
    (∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] (ι : Type) (M : ι → Type) [∀ s, LieRing (M s)]
      [∀ s, LieAlgebra ℂ (M s)] (φ : ∀ s, L →ₗ⁅ℂ⁆ M s) (d : Fin 4 → L →ₗ[ℂ] L)
      (d' : ∀ s, Fin 4 → M s →ₗ[ℂ] M s) (A : Fin 4 → L),
      (∀ x : L, (∀ s, φ s x = 0) → x = 0) → (∀ s i x, φ s (d i x) = d' s i (φ s x)) →
        (IsASD d A ↔ ∀ s, IsASD (d' s) (fun i => φ s (A i)))) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
      Nonempty (π_ 2 (Ω^ (Fin 1) G 1) GenLoop.const ≃* π_ 3 G 1)) := by
  sorry

end OMA.S_mo_313014
