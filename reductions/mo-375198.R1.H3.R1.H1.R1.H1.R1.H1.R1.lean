import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-375198.R1.H3.R1.H1.R1.H1.R1.H1: cutting a closed connected
orientable smooth surface down to a one-vertex-orbit polygon or the 2-sphere.

We split the classical surface cutting theorem into three independent steps:
1. H1 (Smooth oriented triangulation): every closed connected orientable smooth
   surface is homeomorphic to the edge-glued quotient of finitely many coherently
   oriented triangles with connected dual graph.
2. H2 (Dual spanning-tree merging): gluing a connected finite family of coherently
   oriented triangles along a dual spanning tree yields a single oriented polygon
   quotient Quot (R partner).
3. H3 (Polygon vertex-orbit reduction): every oriented polygon quotient is
   homeomorphic either to the 2-sphere (via the 2-gon) or to a one-vertex-orbit
   oriented polygon quotient (via adjacent edge cancellation and triangle
   cut-and-paste moves).
-/

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_375198 Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

/-- Every closed connected orientable smooth surface admits a finite coherently
oriented triangle decomposition with connected dual graph. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨t.fourierChar, t.fourierChar.2.le⟩
  let TriRel {m : ℕ} (glue : Fin m × Fin 3 → Fin m × Fin 3) (u v : Fin m × D) :=
    ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
      u = (a, z ((i.val + t.val) / 3)) ∧
      v = ((glue (a, i)).1, z (((glue (a, i)).2.val + 1 - t.val) / 3))
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ∃ (m : ℕ) (_ : 0 < m) (glue : Fin m × Fin 3 → Fin m × Fin 3),
      Function.Involutive glue ∧ (∀ e, glue e ≠ e) ∧
      (∀ a b : Fin m, Relation.ReflTransGen
        (fun x y => ∃ i : Fin 3, (glue (x, i)).1 = y) a b) ∧
      Nonempty (S ≃ₜ Quot (TriRel glue))

/-- Merging a connected finite family of coherently oriented triangles along a dual
spanning tree produces a single oriented polygon quotient. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨t.fourierChar, t.fourierChar.2.le⟩
  let TriRel {m : ℕ} (glue : Fin m × Fin 3 → Fin m × Fin 3) (u v : Fin m × D) :=
    ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
      u = (a, z ((i.val + t.val) / 3)) ∧
      v = ((glue (a, i)).1, z (((glue (a, i)).2.val + 1 - t.val) / 3))
  let R {n : ℕ} (partner : Fin n → Fin n) (u v : D) :=
    ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
      u = z ((i.val + t.val) / n) ∧ v = z (((partner i).val + 1 - t.val) / n)
  ∀ (m : ℕ) (_ : 0 < m) (glue : Fin m × Fin 3 → Fin m × Fin 3),
    Function.Involutive glue → (∀ e, glue e ≠ e) →
    (∀ a b : Fin m, Relation.ReflTransGen
      (fun x y => ∃ i : Fin 3, (glue (x, i)).1 = y) a b) →
    ∃ (n : ℕ) (_ : 0 < n) (partner : Fin n → Fin n),
      Function.Involutive partner ∧ (∀ i, partner i ≠ i) ∧
      Nonempty (Quot (TriRel glue) ≃ₜ Quot (R partner))

/-- Every oriented polygon quotient is homeomorphic either to the 2-sphere or to a
one-vertex-orbit oriented polygon quotient. -/
def H3 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨t.fourierChar, t.fourierChar.2.le⟩
  let R {n : ℕ} (partner : Fin n → Fin n) (u v : D) :=
    ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
      u = z ((i.val + t.val) / n) ∧ v = z (((partner i).val + 1 - t.val) / n)
  ∀ (n : ℕ) (_ : 0 < n) (partner : Fin n → Fin n),
    Function.Involutive partner → (∀ i, partner i ≠ i) →
    Nonempty (Quot (R partner) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      ∃ (n' : ℕ) (hn' : 0 < n') (partner' : Fin n' → Fin n'),
        Function.Involutive partner' ∧ (∀ i, partner' i ≠ i) ∧
        (∀ i j, ∃ k, (fun a : Fin n' =>
          (⟨((partner' a).val + 1) % n', Nat.mod_lt _ hn'⟩ : Fin n'))^[k] i = j) ∧
        Nonempty (Quot (R partner) ≃ₜ Quot (R partner'))

theorem main : H1 → H2 → H3 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 S _ _ _ _ _ _ hOrient
  obtain ⟨m, hm, glue, hginv, hgfix, hgconn, ⟨e1⟩⟩ := h1 S hOrient
  obtain ⟨n, hn, partner, hpinv, hpfix, ⟨e2⟩⟩ := h2 m hm glue hginv hgfix hgconn
  rcases h3 n hn partner hpinv hpfix with hSph | ⟨n', hn', partner', hpinv', hpfix', hone, ⟨e3⟩⟩
  · obtain ⟨e3⟩ := hSph
    exact Or.inl ⟨(e1.trans e2).trans e3⟩
  · exact Or.inr ⟨n', hn', partner', hpinv', hpfix', hone, ⟨(e1.trans e2).trans e3⟩⟩

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1
