import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Representing rational homotopy classes by geometric objects

Source: https://mathoverflow.net/questions/215745 (Xiaoyang Chen, CC BY-SA)
Credit: @PianothShaveck

We use topological representatives. A spherical correspondence is a pair
of based maps S^k ← S^k → M. The left leg pinches the sphere into d
spheres and folds them back onto one sphere. The right leg is arbitrary.
We realize every rational homotopy class and specify exactly when the
correspondences give the same class, by homotopies after common repeats.

Here k = n+1 and the sphere is the cube with its boundary collapsed.
The ordinary rational homotopy groups in degrees k ≥ 2 are taken over ℤ.
In degree one we also give representatives for the rationalized
abelianization. All pointed spaces, in particular smooth manifolds, are
allowed. Neither embedded submanifolds in M nor harmonicity are required.
-/

open scoped Topology unitInterval TensorProduct
universe u

namespace OMA.S_mo_215745

abbrev Box (n : ℕ) := Fin (n+1) → I

def collapse (n : ℕ) (s t : Box n) : Prop :=
  s ∈ Cube.boundary _ ∧ t ∈ Cube.boundary _

abbrev Sphere (n : ℕ) := Quot (collapse n)

def base (n : ℕ) : Sphere n := Quot.mk _ 0

def cell (n : ℕ) : GenLoop (Fin (n+1)) (Sphere n) (base n) :=
  ⟨⟨Quot.mk _, continuous_quot_mk⟩,
    fun _ h => Quot.sound (show collapse n _ 0 from ⟨h, 0, Or.inl rfl⟩)⟩

/-- Cut in the first coordinate, including a constant map for zero copies. -/
noncomputable def folds (n : ℕ) : ℕ → GenLoop (Fin (n+1)) (Sphere n) (base n)
  | 0 => GenLoop.const
  | 1 => cell n
  | d + 2 => GenLoop.transAt 0 (folds n (d+1)) (cell n)

variable {M : Type u} [TopologicalSpace M] {x : M}

abbrev Based (n : ℕ) (x : M) := {u : C(Sphere n, M) // u (base n) = x}

/-- A based map pulled back along the d-copy map, in cube coordinates. -/
noncomputable def pull {n : ℕ} (u : Based n x) (d : ℕ) : GenLoop (Fin (n+1)) M x :=
  ⟨u.val.comp (folds n d).val, fun t ht =>
    (congrArg u.val ((folds n d).property t ht)).trans u.property⟩

noncomputable def integral {n : ℕ} (u : Based n x) : π_ (n+1) M x := ⟦pull u 1⟧

/-- A positive multiplicity specifies the left leg. -/
noncomputable def value {n : ℕ} (d : ℕ) (u : Based (n+1) x) :
    ℚ ⊗[ℤ] Additive (π_ (n+2) M x) :=
  (d : ℚ)⁻¹ ⊗ₜ[ℤ] Additive.ofMul (integral u)

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] (x : M),
    (∀ (n d : ℕ) (u : Based n x), (⟦pull u d⟧ : π_ (n+1) M x) = integral u ^ d) ∧
    (∀ (n : ℕ) (z : ℚ ⊗[ℤ] Additive (π_ (n+2) M x)),
      ∃ (d : ℕ) (u : Based (n+1) x), 0 < d ∧ value d u = z) ∧
    (∀ (n d e : ℕ) (u v : Based (n+1) x), 0 < d → 0 < e →
      (value d u = value e v ↔
        ∃ m : ℕ, 0 < m ∧ GenLoop.Homotopic (pull u (m * e)) (pull v (m * d)))) ∧
    (∀ z : ℚ ⊗[ℤ] Additive (Abelianization (π_ 1 M x)),
      ∃ (d : ℕ) (u : Based 0 x), 0 < d ∧
        (d : ℚ)⁻¹ ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (integral u)) = z) := by
  sorry

end OMA.S_mo_215745
