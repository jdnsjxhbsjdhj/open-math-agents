import Mathlib

/-!
# Theta bundles on the moduli space of principal G-bundles

Source: https://mathoverflow.net/questions/337678

The determinant of cohomology L_V on the stack of G-bundles has fibre det H^0(C, E_V)^* tensor det H^1(C, E_V) at E.
By the descent lemma of Kempf (Drezet--Narasimhan) it descends from the semistable locus to the moduli space
M_G exactly when the automorphism groups Aut(E) act trivially on these fibres, for E with closed orbit.
The theorem below computes this action and shows that it is trivial, for every semistable E.

Setting: B is the category of semistable bundles of degree 0 on C, which contains all E_V with E semistable since G is
semisimple; omega is the fibre at a point of C, H0 and H1 are the cohomology functors, and the only input about the
curve is Riemann--Roch in degree zero, dim H0(W) - dim H1(W) = (1 - g) rank W.

* For every endomorphism t of W in B: det H1(t) = det H0(t) * det(omega t)^(g-1). So the character by which
  Aut(W) acts on the fibre of L is the (g-1)-st power of the determinant on the fibre of W at a point.
* If the automorphisms act on omega(W) = V through a representation of a perfect group G (a semisimple group
  is perfect), then they act trivially on the fibre of L_V: the obstruction to descent vanishes.
* A scalar c acts by c^((g-1) rank W), so for groups with a central torus such as GL_n
  the same line bundle does not descend when g is at least 2.
-/

open CategoryTheory

namespace OMA.S_mo_337678

universe v u w

/-- The scalar by which an endomorphism t of W acts on the line det H0(W)^* tensor det H1(W). -/
noncomputable def thetaCharacter {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    (H0 H1 : B ⥤ ModuleCat.{w} k) {W : B} (t : W ⟶ W) : k :=
  (LinearMap.det (H0.map t).hom)⁻¹ * LinearMap.det (H1.map t).hom

theorem main :
    ∀ (k : Type w) [Field k] [IsAlgClosed k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]
      [IsIdempotentComplete B] (omega H0 H1 : B ⥤ ModuleCat.{w} k)
      [omega.Additive] [H0.Additive] [H1.Additive]
      [omega.Linear k] [H0.Linear k] [H1.Linear k] [omega.Faithful]
      [∀ W, FiniteDimensional k (omega.obj W)] [∀ W, FiniteDimensional k (H0.obj W)]
      [∀ W, FiniteDimensional k (H1.obj W)] (g : ℕ) (_ : 1 ≤ g)
      (_ : ∀ W, (Module.finrank k (H0.obj W) : ℤ) - Module.finrank k (H1.obj W) =
        (1 - (g : ℤ)) * Module.finrank k (omega.obj W)),
      (∀ (W : B) (t : W ⟶ W), LinearMap.det (H1.map t).hom =
        LinearMap.det (H0.map t).hom * LinearMap.det (omega.map t).hom ^ (g - 1)) ∧
      (∀ (G : Type) [Group G] (_ : commutator G = ⊤) (V : Type w) [AddCommGroup V] [Module k V]
        (rho : Representation k G V) (A : Type) [Group A] (ev : A →* G) (W : B) (act : A →* Aut W)
        (theta : omega.obj W ≃ₗ[k] V)
        (_ : ∀ a x, theta ((omega.map (act a).hom).hom x) = rho (ev a) (theta x)),
        ∀ a, thetaCharacter H0 H1 (act a).hom = 1) ∧
      (∀ (W : B) (c : k), c ≠ 0 → thetaCharacter H0 H1 (c • 𝟙 W) =
        c ^ ((g - 1) * Module.finrank k (omega.obj W))) := by
  sorry

end OMA.S_mo_337678
