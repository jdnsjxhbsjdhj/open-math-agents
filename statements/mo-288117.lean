import Mathlib

/-! Infinitely many genera carrying two non isometric totally geodesic surfaces.
G is the isometry group of hyperbolic three space, H1 and H2 are the surface groups in the
fundamental group of X of two closed totally geodesic surfaces of genera g1 and g2. A closed surface
group of genus at least 2 maps onto the integers. A finite cover of degree m of a surface of genus g
has genus m (g - 1) + 1 and is again an immersed totally geodesic surface, with group a subgroup of
index m. Two such surfaces are isometric only if their groups are conjugate in G. -/

namespace OMA.S_mo_288117

theorem main :
    ∀ (G : Type) [Group G] (H1 H2 : Subgroup G) (g1 g2 : ℕ), 2 ≤ g1 → 2 ≤ g2 →
      (∃ f : H1 →* Multiplicative ℤ, Function.Surjective f) →
      (∃ f : H2 →* Multiplicative ℤ, Function.Surjective f) →
      (∀ γ : G, ¬ Subgroup.Commensurable H1 (H2.map (MulAut.conj γ).toMonoidHom)) →
      ∀ k : ℕ, 1 ≤ k →
        ∃ K1 K2 : Subgroup G, K1 ≤ H1 ∧ K2 ≤ H2 ∧
          K1.relIndex H1 = k * (g2 - 1) ∧ K2.relIndex H2 = k * (g1 - 1) ∧
          K1.relIndex H1 * (g1 - 1) + 1 = k * (g1 - 1) * (g2 - 1) + 1 ∧
          K2.relIndex H2 * (g2 - 1) + 1 = k * (g1 - 1) * (g2 - 1) + 1 ∧
          k + 1 ≤ k * (g1 - 1) * (g2 - 1) + 1 ∧
          (∀ γ : G, K2.map (MulAut.conj γ).toMonoidHom ≠ K1) := by
  sorry

end OMA.S_mo_288117
