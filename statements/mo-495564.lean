import Mathlib

/-!
Higher categories enriched over Kan complexes (MathOverflow 495564).

The post asks whether restricting simplicial enrichment from all simplicial
sets to Kan complexes gives a valid foundation for (infinity, 1)-category
theory, recalling Lurie Higher Topos Theory Appendix A.3.

We formalize the exact 2-truncated horn-filling distinction between
quasi-categories (inner horn Lambda^2_1 fillers) and Kan complexes (all
2-horn fillers Lambda^2_0, Lambda^2_1, Lambda^2_2):
1. In any 2-truncated simplicial set (X0, X1, X2 with face maps d0, d1, f0, f1, f2
   and degeneracy s0 satisfying the simplicial identities), having left outer
   horn fillers (Lambda^2_0) gives every 1-simplex f a left homotopy inverse g
   (witnessed by a 2-simplex with f2 = f, f0 = g, f1 = s0 (d1 f)), and having
   right outer horn fillers (Lambda^2_2) gives every 1-simplex f a right
   homotopy inverse g (witnessed by a 2-simplex with f0 = f, f2 = g, f1 = s0 (d0 f)).
2. Consequently, Kan-complex hom-objects force all 1-morphisms inside a
   hom-object to be invertible up to homotopy (making them infinity-groupoids).
3. Explicit separation: the 2-truncated nerve of the walking arrow (Fin 2, <=)
   satisfies the inner horn condition Lambda^2_1 (it is a quasi-category) yet
   fails both outer horn conditions Lambda^2_0 and Lambda^2_2 (it is not Kan).

Caveat: This formalizes the 2-truncated horn-filling characterization of
homotopy invertibility and the walking-arrow separation between Lambda^2_1
and Lambda^2_0 / Lambda^2_2. It does not formalize higher horns (n >= 3),
the full Bergner or Joyal model structures, or homotopy coherent nerves.
-/
namespace OMA.S_mo_495564

theorem main :
    (∀ (X0 X1 X2 : Type)
      (d0 d1 : X1 → X0) (s0 : X0 → X1)
      (f0 f1 f2 : X2 → X1),
      (∀ x, d0 (s0 x) = x) →
      (∀ x, d1 (s0 x) = x) →
      (∀ σ, d0 (f0 σ) = d0 (f1 σ)) →
      (∀ σ, d1 (f0 σ) = d0 (f2 σ)) →
      (∀ σ, d1 (f1 σ) = d1 (f2 σ)) →
      let leftOuter := ∀ f h : X1, d1 f = d1 h → ∃ σ : X2, f2 σ = f ∧ f1 σ = h
      let rightOuter := ∀ g h : X1, d0 g = d0 h → ∃ σ : X2, f0 σ = g ∧ f1 σ = h
      (leftOuter → ∀ f : X1, ∃ (g : X1) (σ : X2),
        d0 f = d1 g ∧ d0 g = d1 f ∧ f2 σ = f ∧ f0 σ = g ∧ f1 σ = s0 (d1 f)) ∧
      (rightOuter → ∀ f : X1, ∃ (g : X1) (σ : X2),
        d0 g = d1 f ∧ d1 g = d0 f ∧ f0 σ = f ∧ f2 σ = g ∧ f1 σ = s0 (d0 f))) ∧
    (let X0 := Fin 2
     let X1 := { p : Fin 2 × Fin 2 // p.1 ≤ p.2 }
     let X2 := { t : Fin 2 × Fin 2 × Fin 2 // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 }
     let d0 : X1 → X0 := fun p => p.1.2
     let d1 : X1 → X0 := fun p => p.1.1
     let s0 : X0 → X1 := fun x => ⟨(x, x), le_rfl⟩
     let f0 : X2 → X1 := fun t => ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
     let f1 : X2 → X1 := fun t => ⟨(t.1.1, t.1.2.2), le_trans t.2.1 t.2.2⟩
     let f2 : X2 → X1 := fun t => ⟨(t.1.1, t.1.2.1), t.2.1⟩
     (∀ x, d0 (s0 x) = x) ∧
     (∀ x, d1 (s0 x) = x) ∧
     (∀ f g : X1, d0 f = d1 g → ∃ σ : X2, f2 σ = f ∧ f0 σ = g) ∧
     ¬ (∀ f h : X1, d1 f = d1 h → ∃ σ : X2, f2 σ = f ∧ f1 σ = h) ∧
     ¬ (∀ g h : X1, d0 g = d0 h → ∃ σ : X2, f0 σ = g ∧ f1 σ = h)) := by
  sorry

end OMA.S_mo_495564
