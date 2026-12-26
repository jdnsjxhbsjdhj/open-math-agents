import Mathlib

/-!
# The generators of instanton Floer homology are not determined by singular homology

Source: https://mathoverflow.net/questions/342031
Credit: @Kay0k1

The post asks what the Floer homology of a 3-manifold is, in particular instanton Floer homology, and whether it can be defined
solely in terms of singular homology.  main shows on the first example that it cannot.

Dictionary.  For a homology 3-sphere Y, Floer's chain complex is the Morse complex of the Chern-Simons function.  Its critical points
are the flat SU(2) connections on Y.  By holonomy, the irreducible ones up to gauge are the irreducible homomorphisms from the
fundamental group of Y to SU(2) up to conjugation.  If they are nondegenerate, they are the generators of the complex.

The Poincare sphere has the fundamental group with generators x, y, z and relations x^2 = y^3 = z^5 = xyz.  This group is perfect, so
the Poincare sphere has the same singular homology as the 3-sphere.  main says that it has exactly two generators, while a simply
connected manifold has none.
-/

namespace OMA.S_mo_342031

/-- The group SU(2). -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The relations x^2 = xyz, y^3 = xyz, z^5 = xyz. -/
def poincareRelations : Set (FreeGroup (Fin 3)) :=
  let x := FreeGroup.of 0
  let y := FreeGroup.of 1
  let z := FreeGroup.of 2
  {x ^ 2 * (x * y * z)⁻¹, y ^ 3 * (x * y * z)⁻¹, z ^ 5 * (x * y * z)⁻¹}

/-- The fundamental group of the Poincare sphere. -/
abbrev PoincareGroup := PresentedGroup poincareRelations

/-- A homomorphism to SU(2) is irreducible if its image has no common eigenvector in the plane. -/
def IsIrreducible {G : Type} [Group G] (ρ : G →* SU2) : Prop :=
  ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ g : G, ∀ c : ℂ, (ρ g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ≠ c • v

/-- Conjugation by an element of SU(2), that is, gauge equivalence of the flat connections. -/
def GaugeEquivalent {G : Type} [Group G] (ρ σ : {ρ : G →* SU2 // IsIrreducible ρ}) : Prop :=
  ∃ u : SU2, ∀ g : G, σ.1 g = u * ρ.1 g * u⁻¹

/-- The irreducible flat connections up to gauge: the generators of the instanton Floer complex. -/
def FloerGenerators (G : Type) [Group G] : Type := Quot (GaugeEquivalent (G := G))

theorem main :
    -- the first homology of the Poincare sphere vanishes, as for the 3-sphere
    Subsingleton (Abelianization PoincareGroup) ∧
    -- gauge equivalence is an equivalence relation
    (∀ (G : Type) [Group G], Equivalence (GaugeEquivalent (G := G))) ∧
    -- the Poincare sphere has exactly two generators
    Nat.card (FloerGenerators PoincareGroup) = 2 ∧
    -- a simply connected manifold has none
    (∀ (G : Type) [Group G] [Subsingleton G], IsEmpty (FloerGenerators G)) ∧
    -- so the number of generators is not a function of the first homology group
    ¬ ∃ F : (A : Type) → [CommGroup A] → ℕ,
        (∀ (A B : Type) [CommGroup A] [CommGroup B], Nonempty (A ≃* B) → F A = F B) ∧
        ∀ (G : Type) [Group G], F (Abelianization G) = Nat.card (FloerGenerators G) := by
  sorry

end OMA.S_mo_342031
