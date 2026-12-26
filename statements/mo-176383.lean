import Mathlib

/-!
Gluing slices into an orbit space, and failure of separatedness.
Slices V_a with G × V_a → X an open embedding give open charts of the orbit space X/G, a surjective local homeomorphism from their disjoint union, and unique transition elements. For t·(x,y) = (tx, t⁻¹y) on C² minus the origin, the two slices x = 1 and y = 1 are of this kind and cover, yet the glued space is not Hausdorff.
Limits: This is the topological, Zariski-type-slice model. Étale slices, algebraic spaces and moduli of sheaves are not formalized.
-/

open Topology MulAction

namespace OMA.S_mo_176383

abbrev Punctured := {p : ℂ × ℂ // p ≠ 0}

def act (t : ℂˣ) (p : Punctured) : Punctured :=
  ⟨((t : ℂ) * p.1.1, ((t⁻¹ : ℂˣ) : ℂ) * p.1.2), by
    intro h
    apply p.2
    simp only [Prod.mk_eq_zero, mul_eq_zero, Units.ne_zero, false_or] at h
    exact Prod.ext h.1 h.2⟩

instance : MulAction ℂˣ Punctured where
  smul := act
  one_smul p := by
    apply Subtype.ext
    show (act 1 p).1 = p.1
    simp [act]
  mul_smul s t p := by
    apply Subtype.ext
    show (act (s * t) p).1 = (act s (act t p)).1
    simp [act]
    constructor <;> ring

def sliceX : Set Punctured := {p | p.1.1 = 1}
def sliceY : Set Punctured := {p | p.1.2 = 1}

theorem main :
    (∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
      (ι : Type) (V : ι → Set X),
      (∀ a, IsOpenEmbedding (fun q : G × V a => q.1 • (q.2 : X))) →
      (∀ x : X, ∃ a, ∃ g : G, g • x ∈ V a) →
      (∀ a, IsOpenEmbedding (fun v : V a => (Quotient.mk'' (v : X) : orbitRel.Quotient G X))) ∧
      IsLocalHomeomorph
        (fun v : Σ a, V a => (Quotient.mk'' (v.2 : X) : orbitRel.Quotient G X)) ∧
      Function.Surjective
        (fun v : Σ a, V a => (Quotient.mk'' (v.2 : X) : orbitRel.Quotient G X)) ∧
      (∀ a b (v : V a) (w : V b),
        (Quotient.mk'' (v : X) : orbitRel.Quotient G X) = Quotient.mk'' (w : X) →
        ∃! g : G, g • (v : X) = w)) ∧
    IsOpenEmbedding (fun q : ℂˣ × sliceX => q.1 • (q.2 : Punctured)) ∧
    IsOpenEmbedding (fun q : ℂˣ × sliceY => q.1 • (q.2 : Punctured)) ∧
    (∀ p : Punctured, (∃ g : ℂˣ, g • p ∈ sliceX) ∨ (∃ g : ℂˣ, g • p ∈ sliceY)) ∧
    ¬ T2Space (orbitRel.Quotient ℂˣ Punctured) := by
  sorry

end OMA.S_mo_176383
