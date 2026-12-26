import Mathlib

/- Why the glued development of Choquet-Bruhat and York can be chosen Hausdorff. Local developments X i are glued along transition homeomorphisms e i j between open subsets, satisfying the cocycle conditions. Each patch X i contains a compact core K i (its piece of the initial surface), and overlaps only finitely many other patches. The only geometric input assumed is separation on the cores: a limit of glued pairs which lies in K i times K j is itself a glued pair (in relativity this comes from local uniqueness of solutions near the initial surface). Then one can shrink every patch to an open neighbourhood W i of K i so that the glued space is Hausdorff and each shrunk patch embeds openly in it. Lorentzian geometry, Sobolev regularity and the Einstein equations are not formalised. -/
namespace OMA.S_mo_177114

open Topology

structure GluingData (ι : Type*) (X : ι → Type*) [∀ i, TopologicalSpace (X i)] where
  e : ∀ i j, OpenPartialHomeomorph (X i) (X j)
  refl : ∀ i x, x ∈ (e i i).source ∧ e i i x = x
  symm : ∀ i j x, x ∈ (e i j).source → e i j x ∈ (e j i).source ∧ e j i (e i j x) = x
  trans : ∀ i j k x, x ∈ (e i j).source → e i j x ∈ (e j k).source →
    x ∈ (e i k).source ∧ e i k x = e j k (e i j x)

def graph {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (d : GluingData ι X)
    (i j : ι) : Set (X i × X j) :=
  {p | p.1 ∈ (d.e i j).source ∧ d.e i j p.1 = p.2}

def rel {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (d : GluingData ι X)
    (W : ∀ i, Set (X i)) (a b : Σ i, W i) : Prop :=
  ((a.2 : X a.1), (b.2 : X b.1)) ∈ graph d a.1 b.1

theorem main :
    ∀ (ι : Type) (X : ι → Type) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
      (d : GluingData ι X) (K : ∀ i, Set (X i)), (∀ i, IsCompact (K i)) →
      (∀ i, {j | (d.e i j).source.Nonempty}.Finite) →
      (∀ i j, ∀ p ∈ closure (graph d i j), p.1 ∈ K i → p.2 ∈ K j → p ∈ graph d i j) →
      ∃ (W : ∀ i, Set (X i)) (s : Setoid (Σ i, W i)),
        (∀ i, IsOpen (W i) ∧ K i ⊆ W i) ∧ (∀ a b, s.r a b ↔ rel d W a b) ∧
        T2Space (Quotient s) ∧
        ∀ i, IsOpenEmbedding (fun x : W i => Quotient.mk s ⟨i, x⟩) := by
  sorry

end OMA.S_mo_177114
