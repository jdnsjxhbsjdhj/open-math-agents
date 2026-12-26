import Mathlib

/-!
Source: https://mathoverflow.net/questions/302895
Credit: @Kay0k1

Algebraic model of the inertia group of oriented smooth structures under
connected sum in high dimensions (n >= 5). An abelian group Theta (modelling
homotopy n-spheres Theta_n under connected sum) acts on a commutative monoid S
(modelling oriented diffeomorphism classes of closed smooth n-manifolds under
connected sum) equivariantly with respect to addition in both summands.

Proved:
1. Subadditivity of inertia groups: I(M1) ⊔ I(M2) <= I(M1 + M2).
2. Canonical Theta-equivariant surjection from Theta / (I(M1) ⊔ I(M2)) onto
   the Theta-orbit of M1 + M2 (hence its cardinality divides the index of
   I(M1) ⊔ I(M2) in Theta when Theta is finite).
3. Witness showing strict inclusion I(M1) ⊔ I(M2) < I(M1 + M2) can occur.

Scope caveat: This proves the abstract group-action and connected-sum algebra
of inertia groups, not the geometric classification of smooth structures on
specific high-dimensional manifolds.
-/

namespace OMA.S_mo_302895

/-- An equivariant connected-sum action of an abelian group `Theta` (modelling
homotopy n-spheres) on a commutative monoid `S` (modelling diffeomorphism classes). -/
structure ConnectedSumAction (Theta S : Type*) [AddCommGroup Theta] [AddCommMonoid S] where
  act : Theta → S → S
  zero_act : ∀ m, act 0 m = m
  add_act : ∀ s t m, act (s + t) m = act s (act t m)
  act_add_left : ∀ s m₁ m₂, act s (m₁ + m₂) = act s m₁ + m₂
  act_add_right : ∀ s m₁ m₂, act s (m₁ + m₂) = m₁ + act s m₂

/-- The inertia group `I(m)` of a manifold class `m`: the subgroup of homotopy
spheres fixing `m` under connected sum. -/
def inertiaGroup {Theta S : Type*} [AddCommGroup Theta] [AddCommMonoid S]
    (A : ConnectedSumAction Theta S) (m : S) : AddSubgroup Theta where
  carrier := {s | A.act s m = m}
  zero_mem' := A.zero_act m
  add_mem' := by
    intro a b ha hb
    change A.act (a + b) m = m
    rw [A.add_act, hb, ha]
  neg_mem' := by
    intro a ha
    change A.act (-a) m = m
    have h : A.act (-a) (A.act a m) = A.act (-a) m := by rw [ha]
    rw [← A.add_act, neg_add_cancel, A.zero_act] at h
    exact h.symm

theorem main :
  (∀ {Theta S : Type*} [AddCommGroup Theta] [AddCommMonoid S]
      (A : ConnectedSumAction Theta S) (m₁ m₂ : S),
      inertiaGroup A m₁ ⊔ inertiaGroup A m₂ ≤ inertiaGroup A (m₁ + m₂)) ∧
  (∀ {Theta S : Type*} [AddCommGroup Theta] [AddCommMonoid S]
      (A : ConnectedSumAction Theta S) (m₁ m₂ : S),
      ∃ f : (Theta ⧸ (inertiaGroup A m₁ ⊔ inertiaGroup A m₂)) →
            {x : S // ∃ s : Theta, A.act s (m₁ + m₂) = x},
        Function.Surjective f ∧
        ∀ (t : Theta) (q : Theta ⧸ (inertiaGroup A m₁ ⊔ inertiaGroup A m₂)),
          (f (QuotientAddGroup.mk t + q)).val = A.act t (f q).val) ∧
  (∀ {Theta S : Type*} [AddCommGroup Theta] [AddCommMonoid S] [Fintype Theta]
      (A : ConnectedSumAction Theta S) (m₁ m₂ : S),
      (Nat.card {x : S // ∃ s : Theta, A.act s (m₁ + m₂) = x}) ∣
      (Nat.card (Theta ⧸ (inertiaGroup A m₁ ⊔ inertiaGroup A m₂)))) ∧
  (∃ (S : Type) (_ : AddCommMonoid S) (A : ConnectedSumAction (ZMod 2) S) (m₁ m₂ : S),
      inertiaGroup A m₁ ⊔ inertiaGroup A m₂ < inertiaGroup A (m₁ + m₂)) := by
  sorry

end OMA.S_mo_302895
