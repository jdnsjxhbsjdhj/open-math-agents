import Mathlib

/-!
# The Tits building of GL3 over a finite field has first homology of rank q^3

Source: https://mathoverflow.net/questions/167408

The question computes dim H^2(GL_3(F_q[C]), Q) = q^3 for an elliptic curve C minus a point and
asks for a representation theoretic explanation, noting that the Steinberg representation of
GL_3(F_q) has dimension q^3. The Steinberg module is the top reduced homology of the Tits
building. main computes this homology for every finite field F with q elements. The building
of GL_3(F) is the incidence graph of the projective plane over F: vertices are the points and
the lines (a line is given by its dual coordinates, so both are points of Pt F), and edges are
the flags, incident pairs. main proves: there are q^2 + q + 1 points (and as many lines),
there are (q^2 + q + 1)(q + 1) flags, the graph is connected (the boundary map has image equal
to the kernel of the augmentation, so reduced H_0 vanishes), and the cycle space, the kernel of
the boundary map with rational coefficients, has dimension exactly q^3.
-/

namespace OMA.S_mo_167408

/-- Points of the projective plane over F; by duality the same type parametrizes lines. -/
abbrev Pt (F : Type) [Field F] : Type := Projectivization F (Fin 3 → F)

/-- Incidence: the point P lies on the line with dual coordinates L. -/
def Inc {F : Type} [Field F] (P L : Pt F) : Prop := dotProduct P.rep L.rep = 0

/-- Flags, the edges of the Tits building of GL3 over F. -/
abbrev Flag (F : Type) [Field F] : Type := {e : Pt F × Pt F // Inc e.1 e.2}

/-- Boundary from edge chains to vertex chains; vertices are points (inl) and lines (inr). -/
noncomputable def bd (F : Type) [Field F] : (Flag F →₀ ℚ) →ₗ[ℚ] (Pt F ⊕ Pt F →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun e : Flag F =>
    Finsupp.single (Sum.inr e.1.2) (1 : ℚ) - Finsupp.single (Sum.inl e.1.1) 1)

/-- Augmentation of vertex chains. -/
noncomputable def aug (F : Type) [Field F] : (Pt F ⊕ Pt F →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem main : ∀ (F : Type) [Field F] [Fintype F],
    Nat.card (Pt F) = Fintype.card F ^ 2 + Fintype.card F + 1 ∧
    Nat.card (Flag F) = (Fintype.card F ^ 2 + Fintype.card F + 1) * (Fintype.card F + 1) ∧
    LinearMap.range (bd F) = LinearMap.ker (aug F) ∧
    Module.finrank ℚ (LinearMap.ker (bd F)) = Fintype.card F ^ 3 := by
  sorry

end OMA.S_mo_167408
