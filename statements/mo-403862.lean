import Mathlib

/-!
# The quotient of the space of cocycles Z^1(W, G) by G as the groupoid of local systems

Source: https://mathoverflow.net/questions/403862

The post asks, about the work of Fargues and Scholze, how the quotient Z^1(W_E, G^)/G^ is related to local systems (it
suggests that it should be the moduli space of G^-local systems), and what the benefit of working with this quotient is.
It also asks whether the same geometric conjecture gives local Langlands for local fields of positive characteristic.

This file proves the algebraic core of the second point for an abstract group `W` (in place of the Weil group, without
topology) acting on a group `G` (the dual group) through `α`, as in the L-group G^ ⋊ W.

`main` states, first, for all `W`, `G`, `α`:
1. cocycles are the same as L-homomorphisms, that is sections `W → G ⋊ W` of the projection, and the action `twist` of
   `G` on cocycles is conjugation by `G` on L-homomorphisms;
2. every `G`-local system on the classifying space of `W` (`LocSys α`: a `G`-torsor with a semilinear action of `W`)
   is isomorphic to the local system `std α c hc` of a cocycle `c`;
3. the isomorphisms from the local system of `c` to that of `c'` are in bijection with the `g` in `G` that carry `c` to
   `c'`. So the groupoid of local systems is equivalent to the quotient groupoid of Z^1(W, G) by G, and the automorphism
   group of a local system is the centralizer of the parameter.
Second (the tame relation): over an algebraically closed field, if invertible matrices `F`, `T` of size n satisfy
`F T F^{-1} = T^q`, then every eigenvalue x of `T` satisfies x^(q^k - 1) = 1 for some k between 1 and n. So the image of a
generator of tame inertia is quasi-unipotent with eigenvalues of order prime to q, which is the reason why cocycles of the
Weil group are given by finitely many matrices and equations.
-/

namespace OMA.S_mo_403862

/-- `c` is a 1-cocycle of `W` with values in `G`, for the action `α`. -/
def IsCocycle {W G : Type} [Group W] [Group G] (α : W →* MulAut G) (c : W → G) : Prop :=
  ∀ v w, c (v * w) = c v * α v (c w)

/-- The action of `g` in `G` on a cocycle (twisted conjugation). -/
def twist {W G : Type} [Group W] [Group G] (α : W →* MulAut G) (g : G) (c : W → G) : W → G :=
  fun w => g * c w * (α w g)⁻¹

/-- A `G`-local system on the classifying space of `W`, for the action `α`: a set `P` with a simply transitive right
action `act` of `G` and an action `mon` of `W` that is semilinear for `α`. -/
structure LocSys {W G : Type} [Group W] [Group G] (α : W →* MulAut G) where
  P : Type
  act : P → G → P
  mon : W → P → P
  inh : Nonempty P
  act_one : ∀ x, act x 1 = x
  act_mul : ∀ x g h, act (act x g) h = act x (g * h)
  free : ∀ x g, act x g = x → g = 1
  trans : ∀ x y, ∃ g, act x g = y
  mon_one : ∀ x, mon 1 x = x
  mon_mul : ∀ v w x, mon (v * w) x = mon v (mon w x)
  semi : ∀ w x g, mon w (act x g) = act (mon w x) (α w g)

/-- An isomorphism of local systems: a bijection that commutes with the two actions. -/
structure LocSys.Iso {W G : Type} [Group W] [Group G] {α : W →* MulAut G} (A B : LocSys α) where
  e : A.P ≃ B.P
  e_act : ∀ x g, e (A.act x g) = B.act (e x) g
  e_mon : ∀ w x, e (A.mon w x) = B.mon w (e x)

/-- The local system of a cocycle `c`: `P = G` with right multiplication, and `w` acts by `x ↦ c w * α w x`. -/
def std {W G : Type} [Group W] [Group G] (α : W →* MulAut G) (c : W → G) (hc : IsCocycle α c) :
    LocSys α where
  P := G
  act := fun x g => x * g
  mon := fun w x => c w * α w x
  inh := ⟨1⟩
  act_one := fun x => mul_one x
  act_mul := fun x g h => mul_assoc x g h
  free := fun x g h => mul_eq_left.1 h
  trans := fun x y => ⟨x⁻¹ * y, mul_inv_cancel_left x y⟩
  mon_one := fun x => by
    have h := hc 1 1
    rw [mul_one, map_one, MulAut.one_apply] at h
    rw [left_eq_mul.1 h, map_one, MulAut.one_apply, one_mul]
  mon_mul := fun v w x => by
    rw [hc v w, map_mul α v w, MulAut.mul_apply, map_mul (α v), mul_assoc]
  semi := fun w x g => by
    rw [map_mul (α w), mul_assoc]

theorem main :
    (∀ (W G : Type) [Group W] [Group G] (α : W →* MulAut G),
      -- 1. cocycles and L-homomorphisms
      (∃ Φ : {c : W → G // IsCocycle α c} ≃
          {φ : W →* SemidirectProduct G W α // SemidirectProduct.rightHom.comp φ = MonoidHom.id W},
        (∀ c w, (Φ c : W →* SemidirectProduct G W α) w = ⟨c.1 w, w⟩) ∧
        ∀ (g : G) (c c' : {c : W → G // IsCocycle α c}), c'.1 = twist α g c.1 →
          ∀ w, (Φ c' : W →* SemidirectProduct G W α) w =
            SemidirectProduct.inl g * (Φ c : W →* SemidirectProduct G W α) w * (SemidirectProduct.inl g)⁻¹) ∧
      (∀ (g : G) (c : W → G), IsCocycle α c → IsCocycle α (twist α g c)) ∧
      -- 2. every local system comes from a cocycle
      (∀ A : LocSys α, ∃ (c : W → G) (hc : IsCocycle α c), Nonempty (LocSys.Iso (std α c hc) A)) ∧
      -- 3. isomorphisms of local systems are the elements of G that carry one cocycle to the other
      (∀ (c c' : W → G) (hc : IsCocycle α c) (hc' : IsCocycle α c'),
        Nonempty (LocSys.Iso (std α c hc) (std α c' hc') ≃ {g : G // c' = twist α g c}))) ∧
    -- the tame relation forces eigenvalues that are roots of unity of order prime to q
    (∀ (K : Type) [Field K] [IsAlgClosed K] (n q : ℕ), 0 < q → ∀ F T : Matrix (Fin n) (Fin n) K,
      IsUnit F → IsUnit T → F * T = T ^ q * F →
      ∀ x ∈ spectrum K T, ∃ k, 1 ≤ k ∧ k ≤ n ∧ x ^ (q ^ k - 1) = 1) := by
  sorry

end OMA.S_mo_403862
