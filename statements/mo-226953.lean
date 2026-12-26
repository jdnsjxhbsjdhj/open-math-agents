import Mathlib

/-!
# Removing a low dimensional submanifold can change the embedding dimension

Source: https://mathoverflow.net/questions/226953

For a manifold M of dimension m the post asks for the maximal n such that removing an
n-dimensional submanifold N never changes the embedding dimension of M. It quotes the claim that
removing a point changes nothing unless M is a sphere, and it argues that nothing changes as soon
as n < d - m, where d is the embedding dimension of the complement of N.

main shows that both statements fail, already for n = 0. Take M the real projective plane, so
m = 2, and N one point. Then M has embedding dimension 4, while the complement of the point (an
open Moebius band) has embedding dimension d = 3. Here n = 0 < 1 = d - m, M is a closed connected
surface that is not a sphere, and the embedding dimension drops from 4 to 3. So no n ≥ 0 has the
property asked for when M is the projective plane, and the bound n < d - m is not valid in general.

Conventions. The projective plane RP2 is the quotient of the nonzero vectors x of ℝ³ by scaling;
x ↦ [x] is a smooth submersion with fibres the punctured lines. Hence a map f from an open subset U
of RP2 to ℝᵏ is a smooth immersion iff x ↦ f [x] is smooth and the kernel of its derivative at x is
the line of x. A smooth embedding is such a map that is moreover a homeomorphism onto its image.
The embedding dimension is the least k for which a smooth embedding in ℝᵏ exists.

Scope: other values of m and d, and positive results under extra hypotheses, are not treated.
-/

namespace OMA.S_mo_226953

/-- Nonzero vectors of ℝ³. -/
abbrev Vec := {x : Fin 3 → ℝ // x ≠ 0}

/-- Two nonzero vectors are related if they span the same line. -/
instance lineSetoid : Setoid Vec where
  r x y := ∃ c : ℝ, c ≠ 0 ∧ (y : Fin 3 → ℝ) = c • (x : Fin 3 → ℝ)
  iseqv :=
    { refl := fun x => ⟨1, one_ne_zero, by simp⟩
      symm := fun {x y} ⟨c, hc, h⟩ => ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul]; simp [hc]⟩
      trans := fun {x y z} ⟨c, hc, h⟩ ⟨b, hb, h'⟩ =>
        ⟨b * c, mul_ne_zero hb hc, by rw [h', h, smul_smul]⟩ }

/-- The real projective plane, with the quotient topology. -/
def RP2 := Quotient lineSetoid

instance : TopologicalSpace RP2 := inferInstanceAs (TopologicalSpace (Quotient lineSetoid))

/-- The point of the projective plane given by a nonzero vector. -/
def pt (x : Fin 3 → ℝ) (hx : x ≠ 0) : RP2 := Quotient.mk lineSetoid ⟨x, hx⟩

/-- The map f on the projective plane as a function of a vector. -/
noncomputable def onVec {k : ℕ} (f : RP2 → (Fin k → ℝ)) (x : Fin 3 → ℝ) : Fin k → ℝ :=
  open Classical in if hx : x ≠ 0 then f (pt x hx) else 0

/-- f restricts to a smooth embedding of the open set U in ℝᵏ. -/
def IsSmoothEmbeddingOn (U : Set RP2) {k : ℕ} (f : RP2 → (Fin k → ℝ)) : Prop :=
  Topology.IsEmbedding (fun x : U => f x) ∧
  ∀ (x : Fin 3 → ℝ) (hx : x ≠ 0), pt x hx ∈ U →
    ContDiffAt ℝ (⊤ : ℕ∞) (onVec f) x ∧
    ∀ v, fderiv ℝ (onVec f) x v = 0 → ∃ c : ℝ, v = c • x

/-- U embeds smoothly in ℝᵏ. -/
def Embeds (U : Set RP2) (k : ℕ) : Prop := ∃ f : RP2 → (Fin k → ℝ), IsSmoothEmbeddingOn U f

/-- The embedding dimension. -/
noncomputable def embDim (U : Set RP2) : ℕ := sInf {k | Embeds U k}

theorem main :
    (Embeds Set.univ 4 ∧ ¬ Embeds Set.univ 3 ∧ embDim Set.univ = 4) ∧
    ∃ p : RP2, IsOpen ({p}ᶜ : Set RP2) ∧ Embeds {p}ᶜ 3 ∧ ¬ Embeds {p}ᶜ 2 ∧ embDim {p}ᶜ = 3 := by
  sorry

end OMA.S_mo_226953
