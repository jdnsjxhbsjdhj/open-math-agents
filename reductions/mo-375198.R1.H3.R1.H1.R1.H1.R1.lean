import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1
import Mathlib
-- Credit: @bigdegenenergy

/-!
A polygon with one vertex orbit must have interlaced edge pairs. The chord
joining the midpoints of one such pair descends to a topological circle.
The other pair joins the two sides of the chord in the quotient, which
gives connected complement. Ambient smoothing carries this circle to a
smooth embedding. Smooth sphere recognition excludes the sphere case.
-/

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1

open OMA.S_mo_375198 Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

/-- A nonempty fixed-point-free involution of polygon edges has interlaced
pairs or a pair of consecutive edges. In the consecutive case, oppositely
oriented gluing fixes the vertex between the two edges. -/
private theorem crossing_or_consecutive {n : ℕ} (hn : 0 < n)
    (partner : Fin n → Fin n) (hinv : Function.Involutive partner)
    (hfixed : ∀ i, partner i ≠ i) :
    (∃ i j, i < j ∧ j < partner i ∧ partner i < partner j) ∨
    ∃ i, (partner i).val = i.val + 1 := by
  classical
  let P (d : ℕ) := ∃ i : Fin n, i < partner i ∧ (partner i).val - i.val = d
  have hP : ∃ d, P d := by
    let first : Fin n := ⟨0, hn⟩
    have hpos : first < partner first :=
      lt_of_le_of_ne (Nat.zero_le _) (hfixed first).symm
    exact ⟨_, first, hpos, rfl⟩
  obtain ⟨i, hi, hgap⟩ := Nat.find_spec hP
  change i.val < (partner i).val at hi
  by_cases hadj : (partner i).val = i.val + 1
  · exact Or.inr ⟨i, hadj⟩
  have hj_lt : i.val + 1 < (partner i).val := by omega
  let j : Fin n := ⟨i.val + 1, hj_lt.trans (partner i).isLt⟩
  have hji : i < j := Nat.lt_succ_self _
  have hjp : j < partner i := hj_lt
  have hmin (a : Fin n) (ha : a < partner a) : Nat.find hP ≤ (partner a).val - a.val :=
    Nat.find_min' hP ⟨a, ha, rfl⟩
  by_cases hleft : partner j < i
  · exact Or.inl ⟨partner j, i, hleft, by simpa only [hinv j] using hji,
      by simpa only [hinv j] using hjp⟩
  by_cases hright : partner i < partner j
  · exact Or.inl ⟨i, j, hji, hjp, hright⟩
  have hlo : i < partner j := lt_of_le_of_ne (le_of_not_gt hleft) (by
    intro heq
    exact (ne_of_lt hjp) ((congrArg partner heq).trans (hinv j)).symm)
  have hhi : partner j < partner i := lt_of_le_of_ne (le_of_not_gt hright)
    (fun heq => (ne_of_gt hji) (hinv.injective heq))
  have hvlo : i.val < (partner j).val := hlo
  have hvhi : (partner j).val < (partner i).val := hhi
  have hvj : j.val = i.val + 1 := rfl
  rcases lt_or_gt_of_ne (hfixed j) with hjleft | hjright
  · have hsmall := hmin (partner j) (by simpa only [hinv j] using hjleft)
    rw [hinv j, ← hgap] at hsmall
    omega
  · have hsmall := hmin j hjright
    rw [← hgap] at hsmall
    omega

/-- Reversing paired sides identifies each starting vertex with the ending
vertex of its partner. If all vertices form one orbit, some pairs interlace. -/
private theorem crossing_of_one_vertex {n : ℕ} (hn : 0 < n)
    (partner : Fin n → Fin n) (hinv : Function.Involutive partner)
    (hfixed : ∀ i, partner i ≠ i)
    (hone : ∀ i j, ∃ k, (fun a : Fin n =>
      (⟨((partner a).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n))^[k] i = j) :
    ∃ i j, i < j ∧ j < partner i ∧ partner i < partner j := by
  rcases crossing_or_consecutive hn partner hinv hfixed with h | ⟨i, hi⟩
  · exact h
  · let step (a : Fin n) : Fin n := ⟨((partner a).val + 1) % n, Nat.mod_lt _ hn⟩
    have hstep : step (partner i) = partner i := by
      apply Fin.ext
      change ((partner (partner i)).val + 1) % n = (partner i).val
      rw [hinv i, ← hi, Nat.mod_eq_of_lt (partner i).isLt]
    obtain ⟨k, hk⟩ := hone (partner i) i
    change step^[k] (partner i) = i at hk
    exact (hfixed i ((Function.iterate_fixed hstep k).symm.trans hk)).elim

private theorem isConnected_compl_range_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (α : Z → X) (hc : IsConnected (range α)ᶜ) :
    IsConnected (range (e ∘ α))ᶜ := by
  rw [range_comp, ← e.image_compl]
  exact hc.image e e.continuous.continuousOn

/-- Cut an orientable surface down to a polygon with one vertex orbit, or recognize the sphere.
The edge involution reverses boundary orientation on every glued pair. The vertex permutation
takes the starting vertex of an edge to the ending vertex of its partner. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨t.fourierChar, t.fourierChar.2.le⟩
  let R {n : ℕ} (partner : Fin n → Fin n) (u v : D) :=
    ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
      u = z ((i.val + t.val) / n) ∧ v = z (((partner i).val + 1 - t.val) / n)
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      ∃ (n : ℕ) (hn : 0 < n) (partner : Fin n → Fin n),
        Function.Involutive partner ∧ (∀ i, partner i ≠ i) ∧
        (∀ i j, ∃ k, (fun a : Fin n =>
          (⟨((partner a).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n))^[k] i = j) ∧
        Nonempty (S ≃ₜ Quot (R partner))

/-- The core chord of a pair with interlaced endpoints is nonseparating in the quotient. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨t.fourierChar, t.fourierChar.2.le⟩
  let R {n : ℕ} (partner : Fin n → Fin n) (u v : D) :=
    ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
      u = z ((i.val + t.val) / n) ∧ v = z (((partner i).val + 1 - t.val) / n)
  ∀ (n : ℕ) (partner : Fin n → Fin n) [T2Space (Quot (R partner))],
    Function.Involutive partner → (∀ i, partner i ≠ i) →
    (∃ i j, i < j ∧ j < partner i ∧ partner i < partner j) →
    ∃ α : Circle → Quot (R partner), Topology.IsEmbedding α ∧ IsConnected (range α)ᶜ

/-- A smooth surface homeomorphic to the sphere is diffeomorphic to it. -/
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    Nonempty (Diffeomorph (𝓡 2) (𝓡 2) S
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)

/-- A circle embedded in a smooth surface can be made smooth by an ambient homeomorphism. -/
def H4 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S] (α : Circle → S),
    Topology.IsEmbedding α →
    ∃ h : S ≃ₜ S, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (h ∘ α)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_375198_R1_H3_R1_H1_R1.H1 := by
  intro hclass hpoly hsphere hsmooth S _ _ _ _ _ _ hOrient hNotSphere
  rcases hclass S hOrient with hSphere | ⟨n, hn, partner, hinv, hfixed, hone, ⟨e⟩⟩
  · exact (hNotSphere (hsphere S hSphere)).elim
  · have := e.t2Space
    obtain ⟨α, hEmb, hConn⟩ := hpoly n partner hinv hfixed
      (crossing_of_one_vertex hn partner hinv hfixed hone)
    let β := e.symm ∘ α
    obtain ⟨h, hSmooth⟩ := hsmooth S β (e.symm.isEmbedding.comp hEmb)
    exact ⟨h ∘ β, hSmooth, isConnected_compl_range_comp h β
      (isConnected_compl_range_comp e.symm α hConn)⟩

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1
