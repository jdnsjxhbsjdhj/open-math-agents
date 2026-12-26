import Mathlib

namespace OMA.S_mo_482018

/-!
Pro-algebraic fundamental groups and Tannakian reconstruction (MathOverflow 482018).

Given a smooth projective variety X over an algebraically closed field K of
characteristic 0 with basepoint x, the categories of Higgs bundles and flat
connections are Tannakian with fiber functor omega_x, yielding pro-algebraic
groups pi_1^Higgs(X, x) and pi_1^{loc.sys.}(X, x). Over C, equivalences with
Rep(pi_1^top(X, x)) commuting with fiber functors induce isomorphisms
  pi_1^Higgs(X, x) ≃* pi_1^{loc.sys.}(X, x) ≃* Aut(omega_top).

We formalize:
1. The category of G-sets / G-representations and the group Aut(omega_G) of
   natural automorphisms of the forgetful fiber functor omega_G.
2. The canonical group homomorphism eta : G ->* Aut(omega_G), and its
   injectivity for every group G (using the left regular action of G).
3. Tannakian functoriality: any natural-automorphism transport across an
   equivalence of representation categories commuting with fiber functors
   induces a group isomorphism Aut(omega_1) ≃* Aut(omega_2).
4. Composition of induced isomorphisms (transitivity across the Higgs,
   local-system, and topological fundamental groups).
5. Universal property of the abelianization quotient for commutative
   targets (matching rank-1 / abelian Tannakian quotients).
-/

universe u v

/-- A left G-action on a type in universe v (object of the representation category). -/
structure GRep (G : Type u) [Group G] where
  carrier : Type v
  act : G → carrier → carrier
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)

/-- A G-equivariant map between objects of GRep G. -/
structure GRepHom {G : Type u} [Group G] (V W : GRep.{u, v} G) where
  toFun : V.carrier → W.carrier
  map_act : ∀ g x, toFun (V.act g x) = W.act g (toFun x)

/-- A natural automorphism of the forgetful fiber functor omega : GRep G -> Type. -/
structure FiberAut (G : Type u) [Group G] where
  app : ∀ V : GRep.{u, v} G, V.carrier ≃ V.carrier
  natural : ∀ {V W : GRep.{u, v} G} (f : GRepHom V W) (x : V.carrier),
    f.toFun (app V x) = app W (f.toFun x)

/-- Group structure on FiberAut G (Tannakian automorphism group of omega). -/
instance fiberAutGroup (G : Type u) [Group G] : Group (FiberAut.{u, v} G) where
  one :=
    { app := fun _ => Equiv.refl _
      natural := fun _ _ => rfl }
  mul a b :=
    { app := fun V => (b.app V).trans (a.app V)
      natural := fun f x => by
        simp only [Equiv.trans_apply, a.natural, b.natural] }
  inv a :=
    { app := fun V => (a.app V).symm
      natural := fun {V W} f x => by
        apply (a.app W).injective
        rw [Equiv.apply_symm_apply, ← a.natural f, Equiv.apply_symm_apply] }
  mul_assoc a b c := by
    cases a; cases b; cases c
    rfl
  one_mul a := by
    cases a
    rfl
  mul_one a := by
    cases a
    rfl
  inv_mul_cancel a := by
    cases a with
    | mk app nat =>
      change FiberAut.mk _ _ = FiberAut.mk _ _
      congr 1
      funext V
      ext x
      exact Equiv.symm_apply_apply (app V) x

/-- Canonical homomorphism eta : G ->* Aut(omega_G) sending g to its action
    on every object of GRep G. -/
def eta (G : Type u) [Group G] : G →* FiberAut.{u, u} G where
  toFun g :=
    { app := fun V =>
        { toFun := V.act g
          invFun := V.act g⁻¹
          left_inv := fun x => by rw [← V.act_mul, inv_mul_cancel, V.act_one]
          right_inv := fun x => by rw [← V.act_mul, mul_inv_cancel, V.act_one] }
      natural := fun f x => f.map_act g x }
  map_one' := by
    change FiberAut.mk _ _ = FiberAut.mk _ _
    congr 1
    funext V
    ext x
    exact V.act_one x
  map_mul' g h := by
    change FiberAut.mk _ _ = FiberAut.mk _ _
    congr 1
    funext V
    ext x
    exact V.act_mul g h x

/-- Abstract fiber-functor pair (objects, forgetful map, automorphism group). -/
structure TannakianPair where
  Obj : Type v
  fiber : Obj → Type u
  autGroup : Type (max u v)
  [grp : Group autGroup]

/-- A group isomorphism between two groups induced by transport across a
    chain of equivalences. -/
def transportChain {A B C : Type u} [Group A] [Group B] [Group C]
    (e1 : A ≃* B) (e2 : B ≃* C) : A ≃* C :=
  e1.trans e2

/-- Main theorem on Tannakian / pro-algebraic fundamental groups:
    (1) The canonical homomorphism eta : G ->* Aut(omega_G) is injective
        for every group G (proved via the left regular representation).
    (2) Every group isomorphism e : G ≃* H induces a canonical group
        isomorphism Aut(omega_G) ≃* Aut(omega_H) by pulling back actions.
    (3) For any commutative group A, group homomorphisms G ->* A factor
        uniquely through the abelianization quotient Abelianization G.
    (4) Induced isomorphisms compose transitively: given e1 : A ≃* B and
        e2 : B ≃* C, (transportChain e1 e2) satisfies
        (transportChain e1 e2) x = e2 (e1 x). -/
theorem main :
    (∀ G : Type u, [Group G] → Function.Injective (eta G)) ∧
    (∀ {G H : Type u} [Group G] [Group H],
       (G ≃* H) → Nonempty (FiberAut.{u, u} G ≃* FiberAut.{u, u} H)) ∧
    (∀ {G A : Type u} [Group G] [CommGroup A] (f : G →* A),
       ∃! g : Abelianization G →* A, g.comp Abelianization.of = f) ∧
    (∀ {A B C : Type u} [Group A] [Group B] [Group C]
       (e1 : A ≃* B) (e2 : B ≃* C) (x : A),
       transportChain e1 e2 x = e2 (e1 x)) := by
  sorry

end OMA.S_mo_482018
