import Mathlib

namespace OMA.S_mo_413582

abbrev Taut (K V : Type) [Field K] [AddCommGroup V] [Module K V] : Type :=
  {p : Projectivization K V × V // p.2 ∈ p.1.submodule}

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (v : V), v ≠ 0 →
      ∃! L : Projectivization K V, v ∈ L.submodule) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (g : V →ₗ[K] V),
      ((∀ p : Taut K V, g p.1.2 ∈ p.1.1.submodule) ↔ ∃ a : K, g = a • LinearMap.id) ∧
      ((∀ p : Taut K V, g p.1.2 = p.1.2) ↔ g = LinearMap.id)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V],
      ∃ e : {h : Taut ℂ V → ℝ // ∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
              h q = ‖c‖ ^ 2 * h p} ≃
            {F : V → ℝ // ∀ (c : ℂ) (v : V), F (c • v) = ‖c‖ ^ 2 * F v},
        ∀ h (p : Taut ℂ V), (e h).1 p.1.2 = h.1 p) ∧
    (∀ (A : Type) [CommRing A] [Nontrivial A] (f : Polynomial A), f.Monic →
      ∃ b : Module.Basis (Fin f.natDegree) A (AdjoinRoot f),
        (∀ i, b i = AdjoinRoot.root f ^ (i : ℕ)) ∧
        (Algebra.leftMulMatrix b (AdjoinRoot.root f)).charpoly = f) := by
  sorry

end OMA.S_mo_413582
