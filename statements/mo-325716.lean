import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas

universe u v

namespace OMA.S_mo_325716

abbrev UnitCube (n : ℕ) : Type :=
  Fin n → Set.Icc (0 : ℝ) 1

abbrev NonnegReal : Type :=
  { t : ℝ // 0 ≤ t }

def IsNumerableCover {X : Type u} [TopologicalSpace X] {A : Type v}
    (U : A → Set X) : Prop :=
  ∃ f : A → C(X, ℝ),
    (∀ a x, 0 ≤ f a x) ∧
    LocallyFinite (fun a => Function.support (f a)) ∧
    (∀ a x, f a x ≠ 0 → x ∈ U a) ∧
    (∀ x, ∑ᶠ a, f a x = 1)

abbrev CubeGrid (n : ℕ) (A : Type v) : Type v :=
  Σ m : Fin n → ℕ, ((d : Fin n) → Fin (m d)) → A

abbrev CubeSchedule (n : ℕ) (A : Type v) : Type v :=
  Σ g : CubeGrid n A, (d : Fin n) → Fin (g.1 d) → NonnegReal

def IsReduced {n : ℕ} {A : Type v} (s : CubeSchedule n A) : Prop :=
  ∀ (d : Fin n) (r : Fin (s.1.1 d)), (0 : ℝ) < (s.2 d r).1

abbrev ReducedCubeSchedule (n : ℕ) (A : Type v) : Type v :=
  { s : CubeSchedule n A // IsReduced s }

noncomputable def posIndices :
    {m : ℕ} → (w : Fin m → NonnegReal) → List { i : Fin m // (0 : ℝ) < (w i).1 }
  | 0, _ => []
  | _ + 1, w =>
    let tail :=
      (posIndices (fun i => w i.succ)).map (fun p => ⟨p.1.succ, p.2⟩)
    let _ := Classical.propDecidable ((0 : ℝ) < (w 0).1)
    if h : (0 : ℝ) < (w 0).1 then ⟨0, h⟩ :: tail else tail

noncomputable def reduceSchedule {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) : ReducedCubeSchedule n A :=
  let idx := fun d : Fin n => posIndices (s.2 d)
  ⟨⟨⟨fun d => (idx d).length,
     fun r => s.1.2 (fun d => ((idx d).get (r d)).1)⟩,
    fun d r => s.2 d ((idx d).get r).1⟩,
   fun d r => ((idx d).get r).2⟩

noncomputable abbrev reducedCubeScheduleTopology (n : ℕ) (A : Type v) :
    TopologicalSpace (ReducedCubeSchedule n A) :=
  TopologicalSpace.coinduced reduceSchedule inferInstance

def sideLength {n : ℕ} {A : Type v} (s : CubeSchedule n A) (d : Fin n) : ℝ :=
  ∑ r : Fin (s.1.1 d), (s.2 d r).1

def IsUnitSchedule {n : ℕ} {A : Type v} (s : CubeSchedule n A) : Prop :=
  ∀ d : Fin n, sideLength s d = 1

def cellLower {n : ℕ} {A : Type v} (s : CubeSchedule n A)
    (d : Fin n) (r : Fin (s.1.1 d)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (s.1.1 d) => k < r), (s.2 d k).1

def cellUpper {n : ℕ} {A : Type v} (s : CubeSchedule n A)
    (d : Fin n) (r : Fin (s.1.1 d)) : ℝ :=
  cellLower s d r + (s.2 d r).1

def cellBox {n : ℕ} {A : Type v} (s : CubeSchedule n A)
    (r : (d : Fin n) → Fin (s.1.1 d)) : Set (UnitCube n) :=
  { x | ∀ d : Fin n, cellLower s d (r d) ≤ (x d).1 ∧ (x d).1 ≤ cellUpper s d (r d) }

def cellInterior {n : ℕ} {A : Type v} (s : CubeSchedule n A)
    (r : (d : Fin n) → Fin (s.1.1 d)) : Set (UnitCube n) :=
  { x | ∀ d : Fin n, cellLower s d (r d) < (x d).1 ∧ (x d).1 < cellUpper s d (r d) }

def cellLabel {n : ℕ} {A : Type v} (s : CubeSchedule n A)
    (r : (d : Fin n) → Fin (s.1.1 d)) : A :=
  s.1.2 r

def IsCubeDecomposition {n : ℕ} {A : Type v}
    (s : ReducedCubeSchedule n A) : Prop :=
  IsUnitSchedule s.1 ∧
  (∀ (d : Fin n) (r : Fin (s.1.1.1 d)),
    0 ≤ cellLower s.1 d r ∧
    cellLower s.1 d r < cellUpper s.1 d r ∧
    cellUpper s.1 d r ≤ 1) ∧
  (⋃ r : (d : Fin n) → Fin (s.1.1.1 d), cellBox s.1 r) = Set.univ ∧
  Pairwise (fun r₁ r₂ : (d : Fin n) → Fin (s.1.1.1 d) =>
    Disjoint (cellInterior s.1 r₁) (cellInterior s.1 r₂))

def CubeFitsSchedule {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (U : A → Set X) (α : C(UnitCube n, X)) (s : CubeSchedule n A) : Prop :=
  IsUnitSchedule s ∧
  ∀ r : (d : Fin n) → Fin (s.1.1 d), α '' cellBox s r ⊆ U (cellLabel s r)

/-- For every dimension `n ≥ 1` (in particular `n = 2`), every topological space `X`, and every
numerable cover `{U a}` of `X`, the space of reduced schedules of `n`-cubes (with the quotient
topology extending Dyer and Eilenberg's 1988 schedule space) is Hausdorff and admits a continuous
map from the cube space `C(I^n, X)` (with the compact-open topology) decomposing each cube `I^n`
into subcubes lying in prescribed sets of the cover. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (X : Type u) [TopologicalSpace X] (A : Type v) (U : A → Set X),
      IsNumerableCover U →
      @T2Space (ReducedCubeSchedule n A) (reducedCubeScheduleTopology n A) ∧
      ∃ schedule : C(UnitCube n, X) → ReducedCubeSchedule n A,
        @Continuous (C(UnitCube n, X)) (ReducedCubeSchedule n A)
          ContinuousMap.compactOpen (reducedCubeScheduleTopology n A) schedule ∧
        ∀ α : C(UnitCube n, X),
          IsCubeDecomposition (schedule α) ∧
          CubeFitsSchedule U α (schedule α).1 := by
  sorry

end OMA.S_mo_325716
