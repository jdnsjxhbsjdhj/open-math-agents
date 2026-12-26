import Mathlib

/-!
# Sutured state spaces from the first homology of a surface relative to marked boundary points

Source: https://mathoverflow.net/questions/245350
Credit: @Kay0k1

The post asks whether a sutured TQFT can be seen as a more ordinary TQFT for decorated surfaces.  In the sutured TQFT of Honda, Kazez
and Matić, a surface Σ with 2 n marked points on the boundary has a graded state space of total rank 2 ^ (n - χ(Σ)), if each
component of Σ has marked points.  main shows that the exterior powers of the first homology of Σ relative to n marked points,
one for each positive arc of the boundary, have these ranks, and that they are compatible with gluing at marked points.

* The surface is replaced by a finite graph to which it retracts, with vertices V, edges E, and a set P of marked vertices.
  Then χ(Σ) = |V| - |E|.
* relCycles src tgt P is the first homology of the graph relative to P: the combinations of edges with boundary in P.
* Marked src tgt P says that each vertex is joined to a marked one, so that each component is marked.
-/

namespace OMA.S_mo_245350

open scoped Classical in
/-- The boundary map of a graph. -/
noncomputable def bd (K : Type) [Field K] {V E : Type} [Fintype E] (src tgt : E → V) : (E → K) →ₗ[K] (V → K) where
  toFun x v := ∑ e, x e * ((if tgt e = v then 1 else 0) - (if src e = v then 1 else 0))
  map_add' x y := by
    funext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

/-- The first homology of a graph relative to a set P of vertices. -/
noncomputable def relCycles (K : Type) [Field K] {V E : Type} [Fintype E] (src tgt : E → V) (P : Set V) :
    Submodule K (E → K) where
  carrier := {x | ∀ v ∉ P, bd K src tgt x v = 0}
  add_mem' := by
    intro x y hx hy v hv
    rw [map_add, Pi.add_apply, hx v hv, hy v hv, add_zero]
  zero_mem' := by
    intro v _
    rw [map_zero, Pi.zero_apply]
  smul_mem' := by
    intro c x hx v hv
    rw [map_smul, Pi.smul_apply, hx v hv, smul_zero]

/-- Two vertices are joined by a path of edges, in any directions. -/
def Joined {V E : Type} (src tgt : E → V) : V → V → Prop :=
  Relation.EqvGen fun v w => ∃ e, src e = v ∧ tgt e = w

/-- Each vertex is joined to a marked one. -/
def Marked {V E : Type} (src tgt : E → V) (P : Set V) : Prop := ∀ v, ∃ p ∈ P, Joined src tgt v p

/-- The state space of degree k. -/
abbrev State (K : Type) [Field K] {V E : Type} [Fintype E] (src tgt : E → V) (P : Set V) (k : ℕ) : Type :=
  ⋀[K]^k (relCycles K src tgt P)

theorem main :
    ∀ (K : Type) [Field K],
    -- if each component is marked, the ranks are those of the sutured TQFT, with |P| - χ = |P| + |E| - |V|
    (∀ (V E : Type) [Fintype V] [Fintype E] (src tgt : E → V) (P : Finset V), Marked src tgt (P : Set V) →
      Fintype.card V ≤ P.card + Fintype.card E ∧
      (∀ k, Module.finrank K (State K src tgt (P : Set V) k) = (P.card + Fintype.card E - Fintype.card V).choose k) ∧
      ∑ k ∈ Finset.range (P.card + Fintype.card E - Fintype.card V + 1),
        Module.finrank K (State K src tgt (P : Set V) k) = 2 ^ (P.card + Fintype.card E - Fintype.card V)) ∧
    -- without marked points the rule fails: for a connected surface the rank is that of a surface with one marked point
    (∀ (V E : Type) [Fintype V] [Fintype E] (src tgt : E → V), Nonempty V → (∀ v w, Joined src tgt v w) →
      Module.finrank K (relCycles K src tgt ∅) + Fintype.card V = Fintype.card E + 1) ∧
    -- gluing: if two pieces meet only in marked vertices, the relative homology of the union is the direct sum, so that the
    -- exterior algebra of the union is the tensor product of the exterior algebras
    (∀ (V E₁ E₂ : Type) [Fintype E₁] [Fintype E₂] (s₁ t₁ : E₁ → V) (s₂ t₂ : E₂ → V) (P : Set V),
      (∀ v ∉ P, (∀ e, s₁ e ≠ v ∧ t₁ e ≠ v) ∨ (∀ e, s₂ e ≠ v ∧ t₂ e ≠ v)) →
      ∃ f : relCycles K (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) P ≃ₗ[K] relCycles K s₁ t₁ P × relCycles K s₂ t₂ P,
        ∀ x, ((f x).1 : E₁ → K) = (fun e => (x : E₁ ⊕ E₂ → K) (Sum.inl e)) ∧
          ((f x).2 : E₂ → K) = (fun e => (x : E₁ ⊕ E₂ → K) (Sum.inr e))) := by
  sorry

end OMA.S_mo_245350
