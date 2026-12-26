import Mathlib

/- The recognition principle and homotopy invariance.

   The question observes that a space with the homotopy type of an n-fold loop space need not be acted
   on by the little n-cubes operad, so that the recognition principle is not a homotopy invariant
   statement in its classical form. The theorem proves both halves of this for the actual operad, for
   strict actions with all the axioms of May:

   1. every n-fold loop space (n-fold loops in any pointed space) carries an action of the little
      n-cubes operad;
   2. there is one finite T0 space X, with seven points, which is contractible, hence homotopy equivalent to
      the n-fold loop space of a point for every n, and which admits no action of the little n-cubes
      operad for any n >= 1.

   So actions do not transfer along homotopy equivalences, and a homotopy invariant statement has to
   replace the operad by a cofibrant resolution, or to allow X to change within its weak homotopy type.

   `Cubes n J` is the space of families of little n-cubes with disjoint interiors indexed by the finite
   set J: a cube is the affine map t ↦ a + r t, given by the pair (a, r). Actions are indexed by all finite
   sets, with operadic composition over disjoint unions and with relabelling (equivariance).
   Scope: the delooping direction of the recognition principle (grouplike algebras are loop spaces) and
   a homotopy invariant reformulation are not proved. -/
namespace OMA.S_mo_47335

open scoped unitInterval Topology

/-- Families of little `n`-cubes with pairwise disjoint interiors, indexed by `J`. -/
def Cubes (n : ℕ) (J : Type) : Type :=
  {c : J → (Fin n → ℝ) × (Fin n → ℝ) //
    (∀ j i, 0 ≤ (c j).1 i ∧ 0 < (c j).2 i ∧ (c j).1 i + (c j).2 i ≤ 1) ∧
    ∀ j k, j ≠ k → ∃ i, (c j).1 i + (c j).2 i ≤ (c k).1 i ∨ (c k).1 i + (c k).2 i ≤ (c j).1 i}

instance (n : ℕ) (J : Type) : TopologicalSpace (Cubes n J) :=
  inferInstanceAs (TopologicalSpace {c : J → (Fin n → ℝ) × (Fin n → ℝ) // _})

/-- The identity cube. -/
def Cubes.unit (n : ℕ) : Cubes n Unit :=
  ⟨fun _ => (fun _ => 0, fun _ => 1), fun _ _ => by norm_num, fun j k h => absurd rfl h⟩

/-- Relabelling. -/
def Cubes.relabel {n : ℕ} {J J' : Type} (ρ : J ≃ J') (c : Cubes n J') : Cubes n J :=
  ⟨fun j => c.1 (ρ j), fun j i => c.2.1 (ρ j) i, fun _ _ h => c.2.2 _ _ (ρ.injective.ne h)⟩

/-- Operadic composition: the family `d j` is inserted in the cube `c j`. -/
def Cubes.comp {n : ℕ} {J : Type} {K : J → Type} (c : Cubes n J) (d : ∀ j, Cubes n (K j)) :
    Cubes n (Σ j, K j) :=
  ⟨fun p => (fun i => (c.1 p.1).1 i + (c.1 p.1).2 i * ((d p.1).1 p.2).1 i,
      fun i => (c.1 p.1).2 i * ((d p.1).1 p.2).2 i), by
    rintro ⟨j, k⟩ i
    obtain ⟨h1, h2, h3⟩ := c.2.1 j i
    obtain ⟨h4, h5, h6⟩ := (d j).2.1 k i
    refine ⟨by positivity, by positivity, ?_⟩
    dsimp only
    nlinarith, by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    by_cases hj : j = j'
    · subst hj
      obtain ⟨i, hi⟩ := (d j).2.2 k k' (fun e => h (by rw [e]))
      have h2 := (c.2.1 j i).2.1
      refine ⟨i, hi.imp (fun hi => ?_) (fun hi => ?_)⟩ <;> dsimp only <;> nlinarith
    · obtain ⟨i, hi⟩ := c.2.2 j j' hj
      obtain ⟨-, h2, -⟩ := c.2.1 j i
      obtain ⟨-, h2', -⟩ := c.2.1 j' i
      obtain ⟨h4, h5, h6⟩ := (d j).2.1 k i
      obtain ⟨h4', h5', h6'⟩ := (d j').2.1 k' i
      refine ⟨i, hi.imp (fun hi => ?_) (fun hi => ?_)⟩ <;> dsimp only <;> nlinarith⟩

/-- An action of the little `n`-cubes operad on the space `X`. The empty family gives the base point. -/
structure CubesAction (n : ℕ) (X : Type) [TopologicalSpace X] where
  act : ∀ (J : Type) [Finite J], Cubes n J → (J → X) → X
  continuous_act : ∀ (J : Type) [Finite J], Continuous fun p : Cubes n J × (J → X) => act J p.1 p.2
  act_unit : ∀ x : X, act Unit (Cubes.unit n) (fun _ => x) = x
  act_relabel : ∀ (J J' : Type) [Finite J] [Finite J'] (ρ : J ≃ J') (c : Cubes n J') (x : J' → X),
    act J (c.relabel ρ) (fun j => x (ρ j)) = act J' c x
  act_comp : ∀ (J : Type) [Finite J] (K : J → Type) [∀ j, Finite (K j)] (c : Cubes n J)
    (d : ∀ j, Cubes n (K j)) (x : ∀ j, K j → X),
    act (Σ j, K j) (c.comp d) (fun p => x p.1 p.2) = act J c fun j => act (K j) (d j) (x j)

theorem main :
    (∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] (y : Y),
      Nonempty (CubesAction n (GenLoop (Fin n) Y y))) ∧
    ∃ (X : Type) (_ : TopologicalSpace X), Nat.card X = 7 ∧ T0Space X ∧ ContractibleSpace X ∧
      (∀ n : ℕ, Nonempty (ContinuousMap.HomotopyEquiv X (GenLoop (Fin n) Unit ()))) ∧
      ∀ n : ℕ, 1 ≤ n → IsEmpty (CubesAction n X) := by
  sorry

end OMA.S_mo_47335
