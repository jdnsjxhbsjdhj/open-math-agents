import Mathlib

/-!
# No weakly continuous invariant antisymmetric pairing on geodesic currents

Source: https://mathoverflow.net/questions/471215

The question asks for a nondegenerate antisymmetric pairing on the linear space of (signed) geodesic
currents, equivariant under the mapping class group, extending the forms on Teichmuller space and on
measured laminations.

Part 1 is a general obstruction from Dehn twists, for an arbitrary surface. Let V be a real topological
vector space with a linear group action, T a group element, a a vector with T a = a. The Dehn twist
asymptotics T^n c / n → i(a,c) a is the hypothesis. Then an invariant, separately continuous,
antisymmetric form kills (a, b) as soon as b is fixed by T (b disjoint from a) and some c has
i(a,c) ≠ 0, or b itself has T^n b / n → i a and T^(-n) b / n → i a with i ≠ 0 (b crosses a).

Part 2 is unconditional, for the torus. A translation invariant signed current is a functional on the
even functions on the plane that are homogeneous of degree one (its length pairing); the closed geodesic
in the class v is evaluation at v. With the weak-* topology and the action of SL(2,Z), every separately
continuous invariant antisymmetric form is zero. The intersection number, by contrast, does extend to a
nonzero invariant form, continuous in the first variable.
-/

open Filter Topology Matrix

namespace OMA.S_mo_471215

/-- Even homogeneous functions of degree one: f (t v) = |t| f v, inside the continuous functions with
the topology of uniform convergence on compact sets. -/
def Hom1 : Submodule ℝ C(Fin 2 → ℝ, ℝ) where
  carrier := {f | ∀ (t : ℝ) (v : Fin 2 → ℝ), f (t • v) = |t| * f v}
  add_mem' := by
    intro f g hf hg t v
    simp only [Set.mem_ofPred_eq] at hf hg
    simp only [ContinuousMap.add_apply, hf t v, hg t v]
    ring
  zero_mem' := by intro t v; simp
  smul_mem' := by
    intro c f hf t v
    simp only [Set.mem_ofPred_eq] at hf
    simp only [ContinuousMap.smul_apply, hf t v, smul_eq_mul]
    ring

/-- Signed translation invariant geodesic currents on the torus, with the weak-* topology. -/
abbrev Cur := WeakDual ℝ Hom1

/-- The current of the geodesic in the direction v, with mass the length of v. -/
def geod (v : Fin 2 → ℝ) : Cur :=
  { toFun := fun f => f.1 v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (continuous_eval_const v).comp continuous_subtype_val }

/-- Precomposition of a homogeneous function with a linear map. -/
def pull (A : SpecialLinearGroup (Fin 2) ℤ) : Hom1 →L[ℝ] Hom1 :=
  { toFun := fun f => ⟨f.1.comp ⟨fun v => (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v, by fun_prop⟩, by
      intro t v
      change f.1 (_ *ᵥ (t • v)) = |t| * f.1 (_ *ᵥ v)
      rw [mulVec_smul]
      exact f.2 t _⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _ }

/-- The action of the mapping class group SL(2,Z) of the torus on currents (push forward). -/
def push (A : SpecialLinearGroup (Fin 2) ℤ) (m : Cur) : Cur :=
  ContinuousLinearMap.comp (show Hom1 →L[ℝ] ℝ from m) (pull A)

theorem main :
    -- Part 1: the obstruction given by a Dehn twist
    (∀ (V G : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [Group G]
        [DistribMulAction G V] (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
      (∀ x, Continuous (w x)) → (∀ y, Continuous fun x => w x y) →
      (∀ x y, w x y = -w y x) → (∀ (T : G) x y, w (T • x) (T • y) = w x y) →
      ∀ (T : G) (a b : V), T • a = a →
        ((T • b = b ∧ ∃ (c : V) (i : ℝ), i ≠ 0 ∧
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (T ^ n • c)) atTop (𝓝 (i • a))) ∨
          (∃ i : ℝ, i ≠ 0 ∧
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (T ^ n • b)) atTop (𝓝 (i • a)) ∧
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ((T⁻¹) ^ n • b)) atTop (𝓝 (i • a)))) →
        w a b = 0) ∧
    -- the action on torus currents is the expected one on closed geodesics
    (∀ A v, push A (geod v) = geod ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v)) ∧
    -- Part 2: on the torus every invariant antisymmetric form vanishes
    (∀ w : Cur →ₗ[ℝ] Cur →ₗ[ℝ] ℝ,
      (∀ x, Continuous (w x)) → (∀ y, Continuous fun x => w x y) →
      (∀ x y, w x y = -w y x) → (∀ A x y, w (push A x) (push A y) = w x y) → w = 0) ∧
    -- while the intersection number |det| extends to a nonzero invariant form
    (∃ w : Cur →ₗ[ℝ] Cur →ₗ[ℝ] ℝ,
      (∀ y, Continuous fun x => w x y) ∧ (∀ A x y, w (push A x) (push A y) = w x y) ∧
      (∀ u v, w (geod u) (geod v) = |u 0 * v 1 - u 1 * v 0|)) := by
  sorry

end OMA.S_mo_471215
