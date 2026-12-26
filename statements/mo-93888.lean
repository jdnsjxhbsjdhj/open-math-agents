import Mathlib

/-!
# Which Poisson structures on R^n are reached by quantization of Lie bialgebras

Source: https://mathoverflow.net/questions/93888

The theorem of Etingof and Kazhdan quantizes Lie bialgebras, hence Poisson-Lie groups: the group law must be a Poisson map.
Coordinates are indexed by a finite type I, a Poisson structure is given by the brackets P x i j = {x_i, x_j}(x).
Part 1: for the additive group R^I the condition holds exactly for the linear Poisson structures, that is for Lie algebra
structures on the dual space, with structure constants c.
Part 2: for any smooth multiplication with a unit e on R^I, a multiplicative Poisson structure vanishes at e. So a structure without zeros,
such as the symplectic one, is Poisson-Lie for no group law on R^I.
Part 3: every constant structure is nevertheless the restriction to the hyperplane z = 1 of a linear one with one more central
coordinate z, where Part 1 applies.
-/

namespace OMA.S_mo_93888

open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Partial derivative. -/
noncomputable def pd (k : I) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ := fderiv ℝ f x (Pi.single k 1)

/-- Smooth Poisson structure on R^I: antisymmetry and the Jacobi identity in coordinates. -/
def IsPoisson (P : (I → ℝ) → I → I → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun x => P x i j)) ∧ (∀ x i j, P x i j = - P x j i) ∧
    ∀ x i j k, ∑ l, (P x i l * pd l (fun y => P y j k) x + P x j l * pd l (fun y => P y k i) x +
      P x k l * pd l (fun y => P y i j) x) = 0

/-- The map m from R^I x R^I with the product Poisson structure to R^I preserves brackets. -/
def IsMultiplicative (m : (I → ℝ) → (I → ℝ) → I → ℝ) (P : (I → ℝ) → I → I → ℝ) : Prop :=
  ∀ x y i j, P (m x y) i j =
    (∑ k, ∑ l, pd k (fun z => m z y i) x * pd l (fun z => m z y j) x * P x k l) +
    ∑ k, ∑ l, pd k (fun z => m x z i) y * pd l (fun z => m x z j) y * P y k l

/-- Structure constants of a Lie algebra: [e_i, e_j] is the sum of c i j k e_k. -/
def IsLieConst (c : I → I → I → ℝ) : Prop :=
  (∀ i j k, c i j k = - c j i k) ∧
    ∀ i j k m, ∑ l, (c j k l * c i l m + c k i l * c j l m + c i j l * c k l m) = 0

/-- The linear (Lie, Kirillov, Kostant, Souriau) Poisson structure. -/
def linPoisson (c : I → I → I → ℝ) : (I → ℝ) → I → I → ℝ := fun x i j => ∑ k, c i j k * x k

theorem main :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (P : (I → ℝ) → I → I → ℝ),
      (IsPoisson P ∧ IsMultiplicative (fun x y => x + y) P) ↔ ∃ c, IsLieConst c ∧ P = linPoisson c) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] (P : (I → ℝ) → I → I → ℝ) (m : (I → ℝ) → (I → ℝ) → I → ℝ) (e : I → ℝ),
      (∀ x, m e x = x) → (∀ x, m x e = x) → IsMultiplicative m P → P e = 0) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] (w : I → I → ℝ), (∀ i j, w i j = - w j i) →
      ∃ c : Option I → Option I → Option I → ℝ, IsLieConst c ∧
        (∀ x i, linPoisson c x none i = 0) ∧
        ∀ x : Option I → ℝ, x none = 1 → ∀ i j, linPoisson c x (some i) (some j) = w i j) := by
  sorry

end OMA.S_mo_93888
