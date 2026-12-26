import Mathlib

/-!
# Lifting abelian varieties with an action of O_E, and lifting isogenies: the Dieudonne module side

Source: https://mathoverflow.net/questions/92679

A principally polarized abelian variety over an algebraically closed field k of characteristic p with an action of O_E,
E the unramified quadratic extension of Q_p, gives a Dieudonne module M over W = W(k) with a perfect alternating form and
an action of O_E = W(F_{p^2}). The question proposes to describe the lifts to W by submodules M' of M such that
(1) M' is a direct factor, (2) M' is stable under O_E, (3) M' is isotropic, (4) M' + pM = VM. It then asks whether
lifting an isogeny A_1 to A_0 amounts to finding such M'_1 and M'_0 with M'_1 contained in M'_0.

`main` studies this linear algebra problem. (1) Every M' as above is its own orthogonal. (2) For an isogeny f from M1 to
M0, M'_1 is determined by M'_0: it is the inverse image of M'_0. So the condition of the second question can be satisfied
with a given M'_0 iff the inverse image of M'_0 satisfies (1)-(4). (3) The condition can fail: for every p and k there is
an isogeny such that both M0 and M1 have exactly one submodule with (1)-(4), and these are not compatible. It is the
situation of the Frobenius isogeny of a supersingular elliptic curve with an action of O_E.
The passage from abelian schemes to these data (Serre-Tate, Grothendieck-Messing) is not formalized.
-/

namespace OMA.S_mo_92679

open WittVector

/-- A Dieudonne module with a principal polarization and an action of `O_E`. The operator `V` is linear for the inverse of
the Frobenius of `W`. The adjoint of the action of `a` is the action of its conjugate. -/
structure Dieu (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (M : Type) [AddCommGroup M] [Module (WittVector p k) M] where
  F : M →+ M
  V : M →+ M
  form : M →ₗ[WittVector p k] M →ₗ[WittVector p k] WittVector p k
  act : WittVector p (GaloisField p 2) →+* Module.End (WittVector p k) M
  F_smul : ∀ (a : WittVector p k) (x : M), F (a • x) = frobenius a • F x
  V_smul : ∀ (a : WittVector p k) (x : M), V (frobenius a • x) = a • V x
  F_V : ∀ x : M, F (V x) = (p : WittVector p k) • x
  V_F : ∀ x : M, V (F x) = (p : WittVector p k) • x
  form_self : ∀ x : M, form x x = 0
  form_perfect : Function.Bijective form
  form_F : ∀ x y : M, form (F x) y = frobenius (form x (V y))
  act_F : ∀ (a : WittVector p (GaloisField p 2)) (x : M), act a (F x) = F (act a x)
  act_V : ∀ (a : WittVector p (GaloisField p 2)) (x : M), act a (V x) = V (act a x)
  form_act : ∀ (a : WittVector p (GaloisField p 2)) (x y : M), form (act a x) y = form x (act (frobenius a) y)

/-- The conditions (1)-(4) of the question on a submodule `N` of `M`. -/
structure IsLift {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {M : Type} [AddCommGroup M] [Module (WittVector p k) M] (D : Dieu p k M)
    (N : Submodule (WittVector p k) M) : Prop where
  factor : ∃ N' : Submodule (WittVector p k) M, IsCompl N N'
  stable : ∀ a, ∀ x ∈ N, D.act a x ∈ N
  isotropic : ∀ x ∈ N, ∀ y ∈ N, D.form x y = 0
  hodge : ∀ x : M, (∃ m ∈ N, ∃ y : M, x = m + (p : WittVector p k) • y) ↔ ∃ y : M, D.V y = x

/-- `f` is the map on Dieudonne modules given by an isogeny which commutes with the action of `O_E`. -/
structure IsIsogeny {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {M1 : Type} [AddCommGroup M1] [Module (WittVector p k) M1]
    {M0 : Type} [AddCommGroup M0] [Module (WittVector p k) M0] (D1 : Dieu p k M1) (D0 : Dieu p k M0)
    (f : M1 →ₗ[WittVector p k] M0) : Prop where
  injective : Function.Injective f
  map_F : ∀ x, f (D1.F x) = D0.F (f x)
  map_V : ∀ x, f (D1.V x) = D0.V (f x)
  map_act : ∀ a x, f (D1.act a x) = D0.act a (f x)
  cofinite : ∃ n : ℕ, ∀ x : M0, ∃ y : M1, f y = (p : WittVector p k) ^ n • x

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
    (∀ (M : Type) [AddCommGroup M] [Module (WittVector p k) M] [Module.Free (WittVector p k) M]
      [Module.Finite (WittVector p k) M] (D : Dieu p k M) (N : Submodule (WittVector p k) M), IsLift D N →
      ∀ y : M, y ∈ N ↔ ∀ x ∈ N, D.form x y = 0) ∧
    (∀ (M1 M0 : Type) [AddCommGroup M1] [Module (WittVector p k) M1] [Module.Free (WittVector p k) M1]
      [Module.Finite (WittVector p k) M1] [AddCommGroup M0] [Module (WittVector p k) M0]
      [Module.Free (WittVector p k) M0] [Module.Finite (WittVector p k) M0]
      (D1 : Dieu p k M1) (D0 : Dieu p k M0) (f : M1 →ₗ[WittVector p k] M0), IsIsogeny D1 D0 f →
      ∀ N0 : Submodule (WittVector p k) M0, IsLift D0 N0 →
        (∀ N1 : Submodule (WittVector p k) M1, IsLift D1 N1 → N1.map f ≤ N0 → N1 = N0.comap f) ∧
        ((∃ N1 : Submodule (WittVector p k) M1, IsLift D1 N1 ∧ N1.map f ≤ N0) ↔ IsLift D1 (N0.comap f))) ∧
    (∃ (D1 D0 : Dieu p k (WittVector p k × WittVector p k))
      (f : (WittVector p k × WittVector p k) →ₗ[WittVector p k] (WittVector p k × WittVector p k)),
      IsIsogeny D1 D0 f ∧ (∃! N1, IsLift D1 N1) ∧ (∃! N0, IsLift D0 N0) ∧
      ¬ ∃ N1 N0, IsLift D1 N1 ∧ IsLift D0 N0 ∧ N1.map f ≤ N0) := by
  sorry

end OMA.S_mo_92679
