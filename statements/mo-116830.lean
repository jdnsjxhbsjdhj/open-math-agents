import Mathlib

/-! Microlocal picture of a map f : X → Y in trivialised cotangent bundles. The transpose of the
derivative is a continuous family A x of linear maps from the covectors of Y to the covectors of X.
The characteristic variety is a closed set stable under multiplication of covectors by scalars t with
0 ≤ t (for t = 0 this follows from closedness). -/

namespace OMA.S_mo_116830

/-- Stable under nonnegative scaling of the fibre variable. -/
def Conic {X W : Type*} [SMul ℝ W] (C : Set (X × W)) : Prop :=
  ∀ x w, (x, w) ∈ C → ∀ t : ℝ, 0 ≤ t → (x, t • w) ∈ C

theorem main :
    ∀ (X Y V W : Type) [MetricSpace X] [MetricSpace Y]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (f : X → Y) (A : X → W →L[ℝ] V), Continuous f → Continuous A →
      (∀ C : Set (X × W), IsClosed C → Conic C →
        (IsProperMap (fun p : C => (p.1.1, A p.1.1 p.1.2)) ↔
          ∀ x w, (x, w) ∈ C → A x w = 0 → w = 0)) ∧
      (∀ L : Set (X × V), IsClosed L → Conic L →
        (IsProperMap (fun p : {p : X × W | (p.1, A p.1 p.2) ∈ L} => (f p.1.1, p.1.2)) ↔
          IsProperMap (fun x : {x : X | (x, (0 : V)) ∈ L} => f x.1))) := by
  sorry

end OMA.S_mo_116830
