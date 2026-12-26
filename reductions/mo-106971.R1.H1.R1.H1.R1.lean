import OMAReductions.R_mo_106971_R1_H1_R1
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

-- Credit: @bigdegenenergy
open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

/-- Finiteness of higher homotopy groups of the PL realization from SO(4). -/
def H1 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let P := Σ k : ℕ, Σ _ : {u : Family k // LocallyPL (fun s v => u s v) ∧
    LocallyPL (fun s v => (u s).symm v)}, Delta k
  let d : P → Cells := fun c => ⟨c.1, c.2.1.val, c.2.2⟩
  let L := Quot fun a b : P => r (d a) (d b)
  let h0 : LocallyPL (fun (_ : Delta 0) (v : E) => v) :=
    fun _ _ => ⟨Set.univ, isOpen_univ, trivial, 1, fun _ => Set.univ,
      fun _ => AffineMap.snd,
      fun _ => ⟨0, Fin.elim0, by ext; simp⟩,
      fun _ _ => ⟨0, trivial⟩, fun _ _ _ _ => rfl⟩
  let x0 : L := Quot.mk _ ⟨0, ⟨ContinuousMap.const _ (Homeomorph.refl E), h0, h0⟩,
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  ∀ n : ℕ, 4 ≤ n →
    Finite (HomotopyGroup.Pi n (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) →
    Finite (HomotopyGroup.Pi n L x0)

/-- Finiteness of higher homotopy groups of SO(4) from the Euclidean 3-sphere. -/
def H2 : Prop :=
  let S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}
  let s0 : S3 := ⟨fun i => if i = 0 then 1 else 0, by simp⟩
  ∀ n : ℕ, 4 ≤ n →
    Finite (HomotopyGroup.Pi n S3 s0) →
    Finite (HomotopyGroup.Pi n (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1)

/-- Higher homotopy groups of the Euclidean 3-sphere are finite in degrees at least four. -/
def H3 : Prop :=
  let S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}
  let s0 : S3 := ⟨fun i => if i = 0 then 1 else 0, by simp⟩
  ∀ n : ℕ, 4 ≤ n → Finite (HomotopyGroup.Pi n S3 s0)

/-- Existence of an infinite higher homotopy group of TOP in a degree at least four. -/
def H4 : Prop :=
  ∃ n : ℕ, 4 ≤ n ∧ Infinite (HomotopyGroup.Pi n TOP (Homeomorph.refl E))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_106971_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_mo_106971_R1_H1_R1.H1
  dsimp only at h1 h2 h3 h4 ⊢
  obtain ⟨n, hn, hinf⟩ := h4
  have hfinL := h1 n hn (h2 n hn (h3 n hn))
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let P := Σ k : ℕ, Σ _ : {u : Family k // LocallyPL (fun s v => u s v) ∧
    LocallyPL (fun s v => (u s).symm v)}, Delta k
  let d : P → Cells := fun c => ⟨c.1, c.2.1.val, c.2.2⟩
  let L := Quot fun a b : P => r (d a) (d b)
  let j : C(L, TOP) := ⟨Quot.lift (fun c : P => (fun z : Cells => z.2.1 z.2.2) (d c)) (by
    rintro _ _ ⟨_, _, _, _, _, h1, h2⟩
    rw [h1, h2]; rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.val.continuous)⟩
  let h0 : LocallyPL (fun (_ : Delta 0) (v : E) => v) :=
    fun _ _ => ⟨Set.univ, isOpen_univ, trivial, 1, fun _ => Set.univ,
      fun _ => AffineMap.snd,
      fun _ => ⟨0, Fin.elim0, by ext; simp⟩,
      fun _ _ => ⟨0, trivial⟩, fun _ _ _ _ => rfl⟩
  let x0 : L := Quot.mk _ ⟨0, ⟨ContinuousMap.const _ (Homeomorph.refl E), h0, h0⟩,
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  left
  refine ⟨n, hn, ?_⟩
  by_contra hall
  push Not at hall
  let jLoop : GenLoop (Fin n) L x0 → GenLoop (Fin n) TOP (Homeomorph.refl E) := fun w =>
    ⟨j.comp w.val, fun t ht => congrArg j (GenLoop.boundary w t ht)⟩
  let jMap : HomotopyGroup.Pi n L x0 → HomotopyGroup.Pi n TOP (Homeomorph.refl E) :=
    Quotient.lift (fun w => ⟦jLoop w⟧) (fun _ _ hab => Quotient.sound (hab.comp_continuousMap j))
  have hsurj : Function.Surjective jMap := by
    intro y
    refine Quotient.inductionOn y fun f => ?_
    obtain ⟨w, hw⟩ := hall f
    exact ⟨⟦w⟧, Quotient.sound hw⟩
  have hfinTop : Finite (HomotopyGroup.Pi n TOP (Homeomorph.refl E)) :=
    @Finite.of_surjective _ _ hfinL jMap hsurj
  exact @not_finite _ hinf hfinTop

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1
