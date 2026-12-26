import Mathlib

/-!
# Splitting of BGL₁(KR) (MathOverflow 430799)

Source: https://mathoverflow.net/questions/430799

The problem asks whether the `C₂`-equivariant space `BGL₁(KR)` admits an equivariantly
truncated split summand whose underlying space is `BGL₁(KU)[0,3]` and whose fixed points
are `BGL₁(KO)[0,2]`.

Because `BGL₁(KR)` is a `C₂`-infinite loop space, its equivariant homotopy groups form
`C₂`-Mackey functors `π̲_n(BGL₁(KR)) ≅ π̲_{n-1}(KR)` for `n ≥ 2`. By the Wood cofiber
sequence, in the critical degree `n = 3` (where `[0,3]` keeps the underlying group
`π₃(BGL₁(KU)) = π₂(KU) = ℤ_σ` while `[0,2]` kills the fixed-point group
`π₃(BGL₁(KO)) = π₂(KO) = ℤ/2`), the `C₂`-Mackey functor `M_Bott = π̲₃(BGL₁(KR))` has:
- underlying `C₂`-module `ℤ_σ` (with Weyl involution `w(x) = -x`),
- fixed-point group `ℤ/2`,
- restriction `res = 0 : ℤ/2 → ℤ_σ`,
- transfer `tr : ℤ_σ ↠ ℤ/2` given by reduction modulo 2.

We formalize four structural theorems establishing the exact algebraic obstruction to a
`C₂`-infinite loop space splitting and contrasting it with unstable coefficient systems:

1. **Exact Splitting Criterion for `C₂`-Mackey Functors**:
   A `C₂`-Mackey functor `M` splits as `M ≅ N ⊕ Q` with `N` having trivial fixed points
   (`Subsingleton N.G`) and `Q` having trivial underlying group (`Subsingleton Q.e`)
   if and only if `M.res = 0 ∧ M.tr = 0`.

2. **Unstable (Coefficient-System) Splitting**:
   Forgetting the transfer map, the underlying `C₂`-coefficient system of `M_Bott` DOES
   split as `(ℤ_σ, 0) ⊕ (0, ℤ/2)` because `res = 0`.

3. **Stable / Infinite-Loop-Space Obstruction (Transfer Index Obstruction)**:
   For any `C₂`-Mackey functor `N` with trivial fixed points (`Subsingleton N.G`) and any
   Mackey morphism `f : N → M_Bott`, the image of `f_e : N.e → ℤ` is contained in `2ℤ`,
   so `f_e` is never surjective. Consequently, `M_Bott` admits NO Mackey splitting
   `M_Bott ≅ N ⊕ Q` with `Subsingleton N.G` and `Subsingleton Q.e`.

4. **Strict Indecomposability of `π̲₃(BGL₁(KR))`**:
   `M_Bott` is indecomposable as a `C₂`-Mackey functor: in any direct sum decomposition
   `M_Bott ≅ A ⊕ B`, either `A` is trivial (`Subsingleton A.e ∧ Subsingleton A.G`) or
   `B` is trivial (`Subsingleton B.e ∧ Subsingleton B.G`).
-/

namespace OMA.S_mo_430799

/-- A `C₂`-coefficient system (presheaf of abelian groups on the orbit category `𝒪(C₂)^op`,
modelling unstable `C₂`-homotopy groups with Weyl action and restriction, without transfer). -/
structure C2CoeffSys where
  e : Type
  G : Type
  instE : AddCommGroup e
  instG : AddCommGroup G
  weyl : e →+ e
  res : G →+ e
  weyl_invol : ∀ x : e, weyl (weyl x) = x
  weyl_res : ∀ y : G, weyl (res y) = res y

instance instAddCommGroupC2CoeffSysE (M : C2CoeffSys) : AddCommGroup M.e := M.instE
instance instAddCommGroupC2CoeffSysG (M : C2CoeffSys) : AddCommGroup M.G := M.instG

/-- A `C₂`-Mackey functor (modelling stable / `C₂`-infinite loop space homotopy groups):
a `C₂`-coefficient system equipped with a transfer map `tr : e →+ G` satisfying Weyl invariance
and the double coset formula `res (tr x) = x + weyl x`. -/
structure C2Mackey extends C2CoeffSys where
  tr : e →+ G
  tr_weyl : ∀ x : e, tr (weyl x) = tr x
  double_coset : ∀ x : e, res (tr x) = x + weyl x

/-- A morphism of `C₂`-coefficient systems. -/
structure C2CoeffSysHom (M N : C2CoeffSys) where
  toE : M.e →+ N.e
  toG : M.G →+ N.G
  comm_weyl : ∀ x : M.e, toE (M.weyl x) = N.weyl (toE x)
  comm_res : ∀ y : M.G, toE (M.res y) = N.res (toG y)

/-- An isomorphism of `C₂`-coefficient systems. -/
structure C2CoeffSysIso (M N : C2CoeffSys) where
  toEquivE : M.e ≃+ N.e
  toEquivG : M.G ≃+ N.G
  comm_weyl : ∀ x : M.e, toEquivE (M.weyl x) = N.weyl (toEquivE x)
  comm_res : ∀ y : M.G, toEquivE (M.res y) = N.res (toEquivG y)

/-- A morphism of `C₂`-Mackey functors. -/
structure C2MackeyHom (M N : C2Mackey) extends C2CoeffSysHom M.toC2CoeffSys N.toC2CoeffSys where
  comm_tr : ∀ x : M.e, toG (M.tr x) = N.tr (toE x)

/-- An isomorphism of `C₂`-Mackey functors. -/
structure C2MackeyIso (M N : C2Mackey) extends C2CoeffSysIso M.toC2CoeffSys N.toC2CoeffSys where
  comm_tr : ∀ x : M.e, toEquivG (M.tr x) = N.tr (toEquivE x)

/-- Direct sum (biproduct) of two `C₂`-coefficient systems. -/
def C2CoeffSys.prod (A B : C2CoeffSys) : C2CoeffSys where
  e := A.e × B.e
  G := A.G × B.G
  instE := inferInstance
  instG := inferInstance
  weyl := AddMonoidHom.prodMap A.weyl B.weyl
  res := AddMonoidHom.prodMap A.res B.res
  weyl_invol x := Prod.ext (A.weyl_invol x.1) (B.weyl_invol x.2)
  weyl_res y := Prod.ext (A.weyl_res y.1) (B.weyl_res y.2)

/-- Direct sum (biproduct) of two `C₂`-Mackey functors. -/
def C2Mackey.prod (A B : C2Mackey) : C2Mackey where
  toC2CoeffSys := C2CoeffSys.prod A.toC2CoeffSys B.toC2CoeffSys
  tr := AddMonoidHom.prodMap A.tr B.tr
  tr_weyl x := Prod.ext (A.tr_weyl x.1) (B.tr_weyl x.2)
  double_coset x := Prod.ext (A.double_coset x.1) (B.double_coset x.2)

/-- The Bott degree-3 `C₂`-Mackey functor `π̲₃(BGL₁(KR)) ≅ π̲₂(KR)`:
underlying group `ℤ_σ` (sign action `x ↦ -x`), fixed-point group `ℤ/2`,
restriction `res = 0`, and surjective transfer `tr : ℤ ↠ ℤ/2`. -/
def mackeyBott : C2Mackey where
  e := ℤ
  G := ZMod 2
  instE := inferInstance
  instG := inferInstance
  weyl := AddMonoidHom.mk' (fun x : ℤ => -x) (fun x y => neg_add x y)
  res := 0
  weyl_invol x := neg_neg x
  weyl_res _ := neg_zero
  tr := Int.castAddHom (ZMod 2)
  tr_weyl x := by
    change ((-x : ℤ) : ZMod 2) = (x : ZMod 2)
    rw [Int.cast_neg]
    exact CharTwo.neg_eq (x : ZMod 2)
  double_coset x := by
    change (0 : ℤ) = x + (-x)
    exact (add_neg_cancel x).symm

theorem main :
    (∀ M : C2Mackey,
      (∃ (N Q : C2Mackey),
        Subsingleton N.G ∧ Subsingleton Q.e ∧
        Nonempty (C2MackeyIso M (C2Mackey.prod N Q))) ↔
      (M.res = 0 ∧ M.tr = 0)) ∧
    (∃ (N Q : C2CoeffSys),
      Subsingleton N.G ∧ Subsingleton Q.e ∧
      Nonempty (C2CoeffSysIso mackeyBott.toC2CoeffSys (C2CoeffSys.prod N Q))) ∧
    (∀ (N : C2Mackey) (_ : Subsingleton N.G) (f : C2MackeyHom N mackeyBott),
      (∀ x : N.e, Even (f.toE x)) ∧ ¬ Function.Surjective f.toE) ∧
    (∀ (A B : C2Mackey),
      Nonempty (C2MackeyIso mackeyBott (C2Mackey.prod A B)) →
      (Subsingleton A.e ∧ Subsingleton A.G) ∨ (Subsingleton B.e ∧ Subsingleton B.G)) := by
  sorry

end OMA.S_mo_430799
