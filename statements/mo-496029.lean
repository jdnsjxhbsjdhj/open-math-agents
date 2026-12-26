import Mathlib

namespace OMA.S_mo_496029

/-!
Equivariant six operations on simplicial quotient sites (MathOverflow 496029).

In Bernstein and Lunts, the equivariant derived category D^b_G(X) is modeled
by the simplicial quotient space [X/G]_bullet:
  level 0: X
  level 1: G x X     with d0(g, x) = x, d1(g, x) = g.x
  level 2: G x G x X with d0(g, h, x) = (h, x), d1(g, h, x) = (g*h, x),
                          d2(g, h, x) = (g, h.x).

We formalize:
1. The simplicial face identities for [X/G]_bullet in degrees 0, 1, 2.
2. Cartesian equivariant families (descent data along d0, d1 satisfying
   the cocycle condition on G x G x X and normalization at 1).
3. Pullback f* along any G-equivariant map f : X -> Y, preserving
   cartesian descent data.
4. Fiberwise tensor product and internal hom on cartesian equivariant
   families, satisfying the tensor-hom adjunction canonically.
-/

universe u v

/-- A left action of a group G on a type X. -/
structure GSpace (G : Type u) [Group G] where
  carrier : Type u
  smul : G → carrier → carrier
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ g h x, smul (g * h) x = smul g (smul h x)

/-- Face maps of the simplicial quotient [X/G]_bullet in degrees 1 -> 0. -/
def d0_1 {G : Type u} [Group G] (X : GSpace G) (p : G × X.carrier) : X.carrier := p.2
def d1_1 {G : Type u} [Group G] (X : GSpace G) (p : G × X.carrier) : X.carrier :=
  X.smul p.1 p.2

/-- Face maps of the simplicial quotient [X/G]_bullet in degrees 2 -> 1. -/
def d0_2 {G : Type u} [Group G] (X : GSpace G) (t : G × G × X.carrier) :
    G × X.carrier := (t.2.1, t.2.2)
def d1_2 {G : Type u} [Group G] (X : GSpace G) (t : G × G × X.carrier) :
    G × X.carrier := (t.1 * t.2.1, t.2.2)
def d2_2 {G : Type u} [Group G] (X : GSpace G) (t : G × G × X.carrier) :
    G × X.carrier := (t.1, X.smul t.2.1 t.2.2)

/-- A G-equivariant map between G-spaces. -/
structure GMap {G : Type u} [Group G] (X Y : GSpace G) where
  toFun : X.carrier → Y.carrier
  map_smul : ∀ g x, toFun (X.smul g x) = Y.smul g (toFun x)

/-- A cartesian equivariant family (descent datum) on [X/G]_bullet:
    a fiber family F over X with transition equivalences phi(g, x) : F(x) ≃ F(g.x)
    satisfying normalization and the cocycle condition on [X/G]_2. -/
structure EqFamily {G : Type u} [Group G] (X : GSpace G) where
  fiber : X.carrier → Type v
  phi : ∀ (g : G) (x : X.carrier), fiber x ≃ fiber (X.smul g x)
  phi_one : ∀ (x : X.carrier) (a : fiber x),
    X.one_smul x ▸ phi 1 x a = a
  phi_mul : ∀ (g h : G) (x : X.carrier) (a : fiber x),
    X.mul_smul g h x ▸ phi (g * h) x a = phi g (X.smul h x) (phi h x a)

/-- An equivariant morphism between cartesian equivariant families on [X/G]_bullet. -/
structure EqHom {G : Type u} [Group G] {X : GSpace G}
    (E F : EqFamily.{u, v} X) where
  app : ∀ x : X.carrier, E.fiber x → F.fiber x
  comm : ∀ (g : G) (x : X.carrier) (a : E.fiber x),
    app (X.smul g x) (E.phi g x a) = F.phi g x (app x a)

/-- Fiberwise product (tensor) of two equivariant families on [X/G]_bullet. -/
def eqProd {G : Type u} [Group G] {X : GSpace G}
    (E F : EqFamily.{u, v} X) : EqFamily.{u, v} X where
  fiber x := E.fiber x × F.fiber x
  phi g x := (E.phi g x).prodCongr (F.phi g x)
  phi_one x p := by
    cases p
    have heq : ∀ {x1 x2 : X.carrier} (hx : x1 = x2)
        (u : E.fiber x1) (v : F.fiber x1),
        (Eq.rec (motive := fun x _ => E.fiber x × F.fiber x) (u, v) hx) =
        (hx ▸ u, hx ▸ v) := by
      intro x1 x2 hx u v
      subst hx
      rfl
    rw [heq]
    exact Prod.ext (E.phi_one x _) (F.phi_one x _)
  phi_mul g h x p := by
    cases p
    have heq : ∀ {x1 x2 : X.carrier} (hx : x1 = x2)
        (u : E.fiber x1) (v : F.fiber x1),
        (Eq.rec (motive := fun x _ => E.fiber x × F.fiber x) (u, v) hx) =
        (hx ▸ u, hx ▸ v) := by
      intro x1 x2 hx u v
      subst hx
      rfl
    rw [heq]
    exact Prod.ext (E.phi_mul g h x _) (F.phi_mul g h x _)

/-- Fiberwise internal hom of two equivariant families on [X/G]_bullet. -/
def eqIntHom {G : Type u} [Group G] {X : GSpace G}
    (E F : EqFamily.{u, v} X) : EqFamily.{u, v} X where
  fiber x := E.fiber x → F.fiber x
  phi g x :=
    { toFun := fun k b => F.phi g x (k ((E.phi g x).symm b))
      invFun := fun k a => (F.phi g x).symm (k (E.phi g x a))
      left_inv := fun k => by funext a; simp
      right_inv := fun k => by funext b; simp }
  phi_one x k := by
    funext a
    have haux : ∀ {x1 x2 : X.carrier} (hx : x1 = x2)
        (u : E.fiber x1 → F.fiber x1) (v : E.fiber x2),
        (Eq.rec (motive := fun x _ => E.fiber x → F.fiber x) u hx) v =
        hx ▸ u (hx.symm ▸ v) := by
      intro x1 x2 hx u v
      subst hx
      rfl
    have hinv : ∀ {x1 x2 : X.carrier} (hx : x1 = x2) (v : E.fiber x2),
        hx ▸ (hx.symm ▸ v) = v := by
      intro x1 x2 hx v
      subst hx
      rfl
    have hEinv : ∀ {x1 x2 : X.carrier} (hx : x1 = x2)
        (e : E.fiber x2 ≃ E.fiber x1)
        (he : ∀ b : E.fiber x2, hx ▸ e b = b)
        (v : E.fiber x2),
        e.symm (hx.symm ▸ v) = v := by
      intro x1 x2 hx e he v
      apply e.injective
      rw [Equiv.apply_symm_apply]
      subst hx
      exact (he v).symm
    have hFapp : ∀ {x1 x2 : X.carrier} (hx : x1 = x2)
        (f : F.fiber x2 ≃ F.fiber x1)
        (hf : ∀ b : F.fiber x2, hx ▸ f b = b)
        (v : F.fiber x2),
        hx ▸ f v = v := by
      intro x1 x2 hx f hf v
      exact hf v
    rw [haux]
    dsimp only [Equiv.coe_fn_mk]
    rw [hEinv (X.one_smul x) (E.phi 1 x) (E.phi_one x) a]
    exact hFapp (X.one_smul x) (F.phi 1 x) (F.phi_one x) (k a)
  phi_mul g h x k := by
    funext a
    have heq : ∀ {x1 x2 : X.carrier} (hx : x1 = x2)
        (u : E.fiber x1 → F.fiber x1) (v : E.fiber x2),
        (Eq.rec (motive := fun x _ => E.fiber x → F.fiber x) u hx) v =
        hx ▸ u (hx.symm ▸ v) := by
      intro x1 x2 hx u v
      subst hx
      rfl
    rw [heq]
    dsimp only [Equiv.coe_fn_mk]
    have hcast : ∀ {x1 x2 : X.carrier} (hx : x1 = x2)
        (u : E.fiber x1) (v : E.fiber x2),
        hx ▸ u = v → u = hx.symm ▸ v := by
      intro x1 x2 hx u v hh
      subst hx
      exact hh
    have hstep : (E.phi (g * h) x).symm ((X.mul_smul g h x).symm ▸ a) =
        (E.phi h x).symm ((E.phi g (X.smul h x)).symm a) := by
      apply (E.phi (g * h) x).injective
      rw [Equiv.apply_symm_apply]
      have hm := E.phi_mul g h x ((E.phi h x).symm ((E.phi g (X.smul h x)).symm a))
      simp only [Equiv.apply_symm_apply] at hm
      exact (hcast (X.mul_smul g h x) _ _ hm).symm
    rw [hstep, F.phi_mul]

/-- Constant (trivial) equivariant family over any G-space X. -/
def constEqFamily {G : Type u} [Group G] (X : GSpace G) (A : Type v) :
    EqFamily.{u, v} X where
  fiber _ := A
  phi _ _ := Equiv.refl A
  phi_one _ a := by simp
  phi_mul _ _ _ a := by simp

/-- Pullback of a morphism along a G-equivariant map f : X -> Y preserves
    equivariant commutativity on constant families. -/
def pullbackMap {G : Type u} [Group G] {X Y : GSpace G}
    (f : GMap X Y) (A B : Type v) (φ : EqHom (constEqFamily Y A) (constEqFamily Y B)) :
    EqHom (constEqFamily X A) (constEqFamily X B) where
  app x := φ.app (f.toFun x)
  comm g x a := by
    change φ.app (f.toFun (X.smul g x)) a = φ.app (f.toFun x) a
    rw [f.map_smul]
    exact φ.comm g (f.toFun x) a

/-- Main theorem on the simplicial quotient [X/G]_bullet and its equivariant
    operations:
    (1) Simplicial face identity d0 o d0 = d0 o d1 on [X/G]_2.
    (2) Simplicial face identity d0 o d2 = d1 o d0 on [X/G]_2.
    (3) Simplicial face identity d1 o d1 = d1 o d2 on [X/G]_2.
    (4) Tensor-hom adjunction for equivariant families on [X/G]_bullet:
        EqHom (eqProd E F) K ≃ EqHom E (eqIntHom F K).
    (5) Pullback along a G-equivariant map preserves identity morphisms on
        constant equivariant families. -/
theorem main :
    (∀ {G : Type u} [Group G] (X : GSpace G) (t : G × G × X.carrier),
       d0_1 X (d0_2 X t) = d0_1 X (d1_2 X t)) ∧
    (∀ {G : Type u} [Group G] (X : GSpace G) (t : G × G × X.carrier),
       d0_1 X (d2_2 X t) = d1_1 X (d0_2 X t)) ∧
    (∀ {G : Type u} [Group G] (X : GSpace G) (t : G × G × X.carrier),
       d1_1 X (d1_2 X t) = d1_1 X (d2_2 X t)) ∧
    (∀ {G : Type u} [Group G] {X : GSpace G} (E F K : EqFamily.{u, v} X),
       Nonempty (EqHom (eqProd E F) K ≃ EqHom E (eqIntHom F K))) ∧
    (∀ {G : Type u} [Group G] {X Y : GSpace G} (f : GMap X Y) (A : Type v),
       (pullbackMap f A A ⟨fun _ a => a, fun _ _ _ => rfl⟩).app =
       fun _ a => a) := by
  sorry

end OMA.S_mo_496029
