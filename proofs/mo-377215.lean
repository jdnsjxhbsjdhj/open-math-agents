import OMAStatements.S_mo_377215
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Section: Disproof of MathOverflow 377215

For every field `k` (in any universe `u`), the Morita bicategory `Bimod k` of `k`-algebras,
`k`-central bimodules, and bimodule homomorphisms does *not* have all codescent objects.

We construct the codescent diagram `D` with `X₀ = X₂ = k`, `X₁ = k × k`, `ι = δ₂₀ = δ₂₁ = δ₂₂ = k`
(with right `k × k`-action via the first projection), `δ₁₀ = k × (ℕ →₀ k)`, and `δ₁₁ = k × k`.
At nadir `R = k`, the category `WeightedCocone D k` is equivalent to the category `InfSplitCat k`
of `k`-vector spaces `V` equipped with a `k`-linear isomorphism `ξ : (ℕ →₀ V) ≃ₗ[k] V`.
If `D` had a codescent object `Q`, then `InfSplitCat k` would be equivalent to `ModuleCat Q`, so
the image `P` of the free rank-`1` left `Q`-module would be generated under `ξ` and `ξ⁻¹` by a
finite subset `F ⊆ P`. Diagonalizing against the finite depth-`m` support bounds of `F` produces
a nonzero countable-dimensional object `V_d ∈ InfSplitCat k` with `Hom(P, V_d) = 0`, contradiction.
-/

open CategoryTheory Bicategory OMA.S_mo_377215

universe u

namespace Mo377215Proof

/- Section: Section 1: The category `InfSplitCat k` of `V` with `(ℕ →₀ V) ≃ₗ[k] V` -/

private abbrev Idx : Type u := ULift.{u} ℕ

private structure InfSplit (k : Type u) [Field k] : Type (u + 1) where
  V : Type u
  [instAdd : AddCommGroup V]
  [instMod : Module k V]
  xi : (Idx.{u} →₀ V) ≃ₗ[k] V

private instance instAddInfSplit {k : Type u} [Field k] (X : InfSplit.{u} k) :
    AddCommGroup X.V := X.instAdd

private instance instModInfSplit {k : Type u} [Field k] (X : InfSplit.{u} k) :
    Module k X.V := X.instMod

section InfSplitSection

variable {k : Type u} [Field k]

private lemma bimod2_ext {A B : BimodObj.{u} k} {M N : Bimod1 A B} {f g : Bimod2 M N}
    (h : ∀ m : M.Carrier, f.toLinearMap m = g.toLinearMap m) : f = g :=
  (bimod2Sub M N).injective (Subtype.ext (LinearMap.ext h))

private lemma rtmul_bal {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C)
    (b : B.Carrier) (m : M.Carrier) (n : N.Carrier) :
    rtmul M N (MulOpposite.op b • m) n = rtmul M N m (b • n) :=
  (Submodule.Quotient.eq (balSub M N)).mpr (Submodule.subset_span ⟨b, m, n, rfl⟩)

private lemma relHom_ext {A B C : BimodObj.{u} k} {M : Bimod1 A B} {N : Bimod1 B C}
    {P : Type u} [AddCommGroup P] [Module k P] {f g : RelTensor M N →ₗ[k] P}
    (h : ∀ (m : M.Carrier) (n : N.Carrier), f (rtmul M N m n) = g (rtmul M N m n)) : f = g :=
  Submodule.linearMap_qext (balSub M N) (TensorProduct.ext' h)

private lemma relApply_eq {A B C : BimodObj.{u} k} {M : Bimod1 A B} {N : Bimod1 B C}
    {P : Type u} [AddCommGroup P] [Module k P] (f g : RelTensor M N →ₗ[k] P)
    (h : ∀ (m : M.Carrier) (n : N.Carrier), f (rtmul M N m n) = g (rtmul M N m n))
    (z : RelTensor M N) : f z = g z :=
  DFunLike.congr_fun (relHom_ext h) z

private lemma coconeHom_ext {D : CodescentDiagram.{u} k} {R : BimodObj.{u} k}
    {c₁ c₂ : WeightedCocone D R} {α β : WeightedCoconeHom c₁ c₂}
    (h₀ : α.m₀ = β.m₀) (h₁ : α.m₁ = β.m₁) (h₂ : α.m₂ = β.m₂) : α = β :=
  (coconeHomSub c₁ c₂).injective (Subtype.ext (Prod.ext h₀ (Prod.ext h₁ h₂)))

private noncomputable def InfSplit.sig (X : InfSplit.{u} k) (n : ℕ) : X.V →ₗ[k] X.V :=
  X.xi.toLinearMap.comp (Finsupp.lsingle ⟨n⟩)

private noncomputable def InfSplit.bet (X : InfSplit.{u} k) (n : ℕ) : X.V →ₗ[k] X.V :=
  (Finsupp.lapply (⟨n⟩ : Idx.{u})).comp X.xi.symm.toLinearMap

private structure InfSplitHom (X Y : InfSplit.{u} k) : Type u where
  map : X.V →ₗ[k] Y.V
  comm_sig : ∀ (n : ℕ) (x : X.V), map (X.sig n x) = Y.sig n (map x)

private lemma InfSplitHom.ext {X Y : InfSplit.{u} k} {f g : InfSplitHom X Y}
    (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

private lemma InfSplitHom.comm_xi {X Y : InfSplit.{u} k} (f : InfSplitHom X Y)
    (u : Idx.{u} →₀ X.V) :
    f.map (X.xi u) = Y.xi (Finsupp.mapRange.linearMap f.map u) := by
  refine Finsupp.induction u ?_ ?_
  · simp
  · intro ⟨n⟩ v w _ _ ih
    rw [map_add, map_add, map_add, map_add, ih]
    have hs : Finsupp.mapRange.linearMap f.map (Finsupp.single (⟨n⟩ : Idx.{u}) v) =
        Finsupp.single ⟨n⟩ (f.map v) := by
      ext i; simp [Finsupp.single_apply]
    rw [hs]
    exact congrArg (· + _) (f.comm_sig n v)

private lemma InfSplitHom.comm_bet {X Y : InfSplit.{u} k} (f : InfSplitHom X Y)
    (n : ℕ) (x : X.V) : f.map (X.bet n x) = Y.bet n (f.map x) := by
  have h := f.comm_xi (X.xi.symm x)
  rw [X.xi.apply_symm_apply] at h
  have h' : Y.xi.symm (f.map x) = Finsupp.mapRange.linearMap f.map (X.xi.symm x) := by
    rw [h, Y.xi.symm_apply_apply]
  simpa [InfSplit.bet, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] using
    (congrArg (fun u : Idx.{u} →₀ Y.V => u ⟨n⟩) h').symm

private instance instCatInfSplit : Category.{u} (InfSplit.{u} k) where
  Hom := InfSplitHom
  id _ := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp {X _ _} f g := ⟨g.map.comp f.map, fun n x => by
    change g.map (f.map (X.sig n x)) = _
    simp [f.comm_sig, g.comm_sig]⟩
  id_comp _ := InfSplitHom.ext rfl
  comp_id _ := InfSplitHom.ext rfl
  assoc _ _ _ := InfSplitHom.ext rfl

private def spanSub (X : InfSplit.{u} k) (a : X.V) : Submodule k X.V :=
  sInf {S : Submodule k X.V |
    a ∈ S ∧ (∀ n x, x ∈ S → X.sig n x ∈ S) ∧ (∀ n x, x ∈ S → X.bet n x ∈ S)}

private lemma mem_spanSub_self (X : InfSplit.{u} k) (a : X.V) : a ∈ spanSub X a :=
  Submodule.mem_sInf.mpr fun _ hS => hS.1

private lemma sig_mem_spanSub (X : InfSplit.{u} k) (a : X.V) (n : ℕ) {x : X.V}
    (hx : x ∈ spanSub X a) : X.sig n x ∈ spanSub X a :=
  Submodule.mem_sInf.mpr fun S hS => hS.2.1 n x (Submodule.mem_sInf.mp hx S hS)

private lemma bet_mem_spanSub (X : InfSplit.{u} k) (a : X.V) (n : ℕ) {x : X.V}
    (hx : x ∈ spanSub X a) : X.bet n x ∈ spanSub X a :=
  Submodule.mem_sInf.mpr fun S hS => hS.2.2 n x (Submodule.mem_sInf.mp hx S hS)

private lemma spanSub_le_ker {X Y : InfSplit.{u} k} (f : X ⟶ Y) {a : X.V}
    (ha : f.map a = 0) : spanSub X a ≤ LinearMap.ker f.map :=
  sInf_le ⟨ha,
    fun n x hx => by change f.map (X.sig n x) = 0; rw [f.comm_sig, hx, map_zero],
    fun n x hx => by change f.map (X.bet n x) = 0; rw [f.comm_bet, hx, map_zero]⟩

private noncomputable def subObj (X : InfSplit.{u} k) (a : X.V) : InfSplit.{u} k :=
  let S := spanSub X a
  let mr : (Idx.{u} →₀ S) →ₗ[k] (Idx.{u} →₀ X.V) := Finsupp.mapRange.linearMap S.subtype
  have hfwd : ∀ u : Idx.{u} →₀ S, X.xi (mr u) ∈ S := fun u => by
    refine Finsupp.induction u (by simp) fun ⟨n⟩ v w _ _ ih => ?_
    rw [map_add, map_add]
    have hs : mr (Finsupp.single (⟨n⟩ : Idx.{u}) v) = Finsupp.single ⟨n⟩ v.1 := by
      simp [mr]
    rw [hs]
    exact S.add_mem (sig_mem_spanSub X a n v.2) ih
  let toF : (Idx.{u} →₀ S) →ₗ[k] S :=
    { toFun := fun u => ⟨X.xi (mr u), hfwd u⟩
      map_add' := fun u v =>
        Subtype.ext (by change X.xi (mr (u + v)) = X.xi (mr u) + X.xi (mr v); rw [map_add, map_add])
      map_smul' := fun r u =>
        Subtype.ext (by change X.xi (mr (r • u)) = r • X.xi (mr u); rw [map_smul, map_smul]) }
  let invF (x : S) : Idx.{u} →₀ S :=
    { support := (X.xi.symm x.1).support
      toFun := fun i => ⟨(X.xi.symm x.1) i, bet_mem_spanSub X a i.down x.2⟩
      mem_support_toFun := fun i =>
        (Finsupp.mem_support_iff).trans
          (not_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩) }
  { V := S
    xi := LinearEquiv.ofLinearMap toF
      { toFun := invF
        map_add' := fun x y => Finsupp.ext fun i => Subtype.ext
          (congrArg (fun u : Idx.{u} →₀ X.V => u i) (map_add X.xi.symm x.1 y.1))
        map_smul' := fun r x => Finsupp.ext fun i => Subtype.ext
          (congrArg (fun u : Idx.{u} →₀ X.V => u i) (map_smul X.xi.symm r x.1)) }
      (LinearMap.ext fun x => Subtype.ext (by
        have hmr : mr (invF x) = X.xi.symm x.1 := Finsupp.ext fun _ => rfl
        change X.xi (mr (invF x)) = x.1
        rw [hmr, X.xi.apply_symm_apply]))
      (LinearMap.ext fun u => Finsupp.ext fun i => Subtype.ext (by
        change (X.xi.symm (X.xi (mr u))) i = (u i).1
        rw [X.xi.symm_apply_apply]; rfl)) }

private noncomputable def subIncl (X : InfSplit.{u} k) (a : X.V) : subObj X a ⟶ X where
  map := (spanSub X a).subtype
  comm_sig n x := by
    let x' : spanSub X a := x
    have hs : Finsupp.mapRange.linearMap (spanSub X a).subtype
        (Finsupp.single (⟨n⟩ : Idx.{u}) x') = Finsupp.single ⟨n⟩ x'.1 := by
      ext i; simp [Finsupp.single_apply]
    change X.xi (Finsupp.mapRange.linearMap (spanSub X a).subtype
      (Finsupp.single (⟨n⟩ : Idx.{u}) x')) = X.sig n x'.1
    rw [hs]; rfl

private noncomputable def coprodSwapTo {α : Type u} [DecidableEq α]
    (Y : α → InfSplit.{u} k) :
    (Idx.{u} →₀ DirectSum α (fun a => (Y a).V)) →ₗ[k]
      DirectSum α (fun a => Idx.{u} →₀ (Y a).V) :=
  letI : DecidableEq Idx.{u} := Classical.decEq Idx.{u}
  Finsupp.lsum k fun i => DirectSum.toModule k α _ fun a =>
    (DirectSum.lof k α (fun b => Idx.{u} →₀ (Y b).V) a).comp (Finsupp.lsingle i)

private noncomputable def coprodCompTo {α : Type u} [DecidableEq α]
    (Y : α → InfSplit.{u} k) :
    DirectSum α (fun a => Idx.{u} →₀ (Y a).V) →ₗ[k] DirectSum α (fun a => (Y a).V) :=
  DirectSum.toModule k α _ fun a =>
    (DirectSum.lof k α (fun b => (Y b).V) a).comp (Y a).xi.toLinearMap

/-- Direct-sum coproduct in `InfSplit k` indexed by any `α : Type u`. -/
private noncomputable def coprodObj {α : Type u} [DecidableEq α]
    (Y : α → InfSplit.{u} k) : InfSplit.{u} k :=
  letI : DecidableEq Idx.{u} := Classical.decEq Idx.{u}
  let swapInv : DirectSum α (fun a => Idx.{u} →₀ (Y a).V) →ₗ[k]
      (Idx.{u} →₀ DirectSum α (fun a => (Y a).V)) :=
    DirectSum.toModule k α _ fun a =>
      Finsupp.lsum k fun i =>
        (Finsupp.lsingle i).comp (DirectSum.lof k α (fun b => (Y b).V) a)
  have hL : swapInv.comp (coprodSwapTo Y) = LinearMap.id :=
    Finsupp.lhom_ext' fun i => DirectSum.linearMap_ext k fun a => LinearMap.ext fun v => by
      simp [coprodSwapTo, swapInv]
  have hR : (coprodSwapTo Y).comp swapInv = LinearMap.id :=
    DirectSum.linearMap_ext k fun a => Finsupp.lhom_ext' fun i => LinearMap.ext fun v => by
      simp [coprodSwapTo, swapInv]
  let swapEq : (Idx.{u} →₀ DirectSum α (fun a => (Y a).V)) ≃ₗ[k]
      DirectSum α (fun a => Idx.{u} →₀ (Y a).V) :=
    LinearEquiv.ofLinearMap (coprodSwapTo Y) swapInv hR hL
  let compEq : DirectSum α (fun a => Idx.{u} →₀ (Y a).V) ≃ₗ[k]
      DirectSum α (fun a => (Y a).V) :=
    LinearEquiv.ofLinearMap (coprodCompTo Y)
      (DirectSum.toModule k α _ fun a =>
        (DirectSum.lof k α (fun b => Idx.{u} →₀ (Y b).V) a).comp (Y a).xi.symm.toLinearMap)
      (DirectSum.linearMap_ext k fun a => LinearMap.ext fun v => by simp [coprodCompTo])
      (DirectSum.linearMap_ext k fun a => LinearMap.ext fun u => by simp [coprodCompTo])
  { V := DirectSum α (fun a => (Y a).V)
    xi := swapEq.trans compEq }

private noncomputable def coprodIota {α : Type u} [DecidableEq α]
    (Y : α → InfSplit.{u} k) (a : α) : Y a ⟶ coprodObj Y where
  map := DirectSum.lof k α (fun b => (Y b).V) a
  comm_sig n v := by
    have h1 : coprodSwapTo Y
        (Finsupp.single (⟨n⟩ : Idx.{u}) (DirectSum.lof k α (fun b => (Y b).V) a v)) =
        DirectSum.lof k α (fun c => Idx.{u} →₀ (Y c).V) a (Finsupp.single ⟨n⟩ v) := by
      simp [coprodSwapTo]
    have h2 : coprodCompTo Y
        (DirectSum.lof k α (fun c => Idx.{u} →₀ (Y c).V) a (Finsupp.single ⟨n⟩ v)) =
        DirectSum.lof k α (fun b => (Y b).V) a ((Y a).xi (Finsupp.single ⟨n⟩ v)) := by
      simp [coprodCompTo]
    change DirectSum.lof k α (fun b => (Y b).V) a ((Y a).xi (Finsupp.single ⟨n⟩ v)) =
      coprodCompTo Y (coprodSwapTo Y
        (Finsupp.single (⟨n⟩ : Idx.{u}) (DirectSum.lof k α (fun b => (Y b).V) a v)))
    rw [h1, h2]

private noncomputable def coprodDesc {α : Type u} [DecidableEq α] {Y : α → InfSplit.{u} k}
    {Z : InfSplit.{u} k} (f : ∀ a, Y a ⟶ Z) : coprodObj Y ⟶ Z where
  map := DirectSum.toModule k α Z.V fun a => (f a).map
  comm_sig n w := by
    have hEq : ((DirectSum.toModule k α Z.V fun a => (f a).map).comp
        ((coprodObj Y).sig n)) =
        (Z.sig n).comp (DirectSum.toModule k α Z.V fun a => (f a).map) :=
      DirectSum.linearMap_ext k fun a => LinearMap.ext fun v => by
        have hi : (coprodObj Y).sig n (DirectSum.lof k α (fun b => (Y b).V) a v) =
            DirectSum.lof k α (fun b => (Y b).V) a ((Y a).sig n v) :=
          ((coprodIota Y a).comm_sig n v).symm
        change (DirectSum.toModule k α Z.V fun b => (f b).map)
          ((coprodObj Y).sig n (DirectSum.lof k α (fun b => (Y b).V) a v)) =
          Z.sig n ((DirectSum.toModule k α Z.V fun b => (f b).map)
            (DirectSum.lof k α (fun b => (Y b).V) a v))
        rw [hi, DirectSum.toModule_lof, DirectSum.toModule_lof, (f a).comm_sig]
    exact DFunLike.congr_fun hEq w

private noncomputable def coprodIsColimit {α : Type u} [DecidableEq α]
    (Y : α → InfSplit.{u} k) :
    Limits.IsColimit (Limits.Cofan.mk (coprodObj Y) (coprodIota Y)) :=
  Limits.Cofan.IsColimit.mk _
    (fun s => coprodDesc fun a => s.inj a)
    (fun s a => InfSplitHom.ext (LinearMap.ext fun v => by
      change (DirectSum.toModule k α s.pt.V fun b => (s.inj b).map)
        (DirectSum.lof k α (fun b => (Y b).V) a v) = (s.inj a).map v
      rw [DirectSum.toModule_lof]))
    (fun s m hm => InfSplitHom.ext
      (DirectSum.linearMap_ext k fun a => LinearMap.ext fun v => by
        have ha : m.map (DirectSum.lof k α (fun i => (Y i).V) a v) = (s.inj a).map v :=
          DFunLike.congr_fun (congrArg InfSplitHom.map (hm a)) v
        change m.map (DirectSum.lof k α (fun i => (Y i).V) a v) =
          (DirectSum.toModule k α s.pt.V fun b => (s.inj b).map)
            (DirectSum.lof k α (fun i => (Y i).V) a v)
        rw [ha, DirectSum.toModule_lof]))

private lemma mod_epi_surjective {Q : Type u} [Ring Q] {M N : ModuleCat.{u} Q} (f : M ⟶ N)
    [Epi f] : Function.Surjective f.hom := by
  intro y
  by_contra hy
  let S : Submodule Q N := LinearMap.range f.hom
  have h1 : f ≫ ModuleCat.ofHom S.mkQ = f ≫ (0 : N ⟶ ModuleCat.of Q (N ⧸ S)) := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, rfl⟩
  have h2 := cancel_epi f |>.mp h1
  have h3 : S.mkQ y = 0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h2) y
  exact hy ((Submodule.Quotient.mk_eq_zero S).mp h3)

private lemma exists_finset_gen {Q : Type u} [Ring Q]
    (Psi : ModuleCat.{u} Q ⥤ InfSplit.{u} k) [Psi.IsEquivalence] :
    ∃ F : Finset (Psi.obj (ModuleCat.of Q Q)).V,
      ∀ x : (Psi.obj (ModuleCat.of Q Q)).V,
        x ∈ ⨆ a ∈ F, spanSub (Psi.obj (ModuleCat.of Q Q)) a := by
  classical
  let Qreg : ModuleCat.{u} Q := ModuleCat.of Q Q
  let P : InfSplit.{u} k := Psi.obj Qreg
  let G : InfSplit.{u} k ⥤ ModuleCat.{u} Q := Psi.inv
  have : G.IsEquivalence := inferInstance
  have : DecidableEq P.V := Classical.decEq P.V
  let sumHom : coprodObj (fun a : P.V => subObj P a) ⟶ P := coprodDesc fun a => subIncl P a
  have hsum_epi : Epi sumHom := ⟨fun {Z} g₁ g₂ h => InfSplitHom.ext (LinearMap.ext fun x => by
    let x' : (subObj P x).V := ⟨x, mem_spanSub_self P x⟩
    have hx : sumHom.map (DirectSum.lof k P.V (fun a => (subObj P a).V) x x') = x := by
      change (DirectSum.toModule k P.V P.V fun a => (subIncl P a).map)
        (DirectSum.lof k P.V (fun a => (subObj P a).V) x x') = x
      rw [DirectSum.toModule_lof]; rfl
    have hc := DFunLike.congr_fun (congrArg InfSplitHom.map h)
      (DirectSum.lof k P.V (fun a => (subObj P a).V) x x')
    change g₁.map (sumHom.map _) = g₂.map (sumHom.map _) at hc
    rwa [hx] at hc)⟩
  let M : P.V → ModuleCat.{u} Q := fun a => G.obj (subObj P a)
  let modSum : ModuleCat.{u} Q := ModuleCat.of Q (DirectSum P.V fun a => M a)
  let modIota (a : P.V) : M a ⟶ modSum :=
    ModuleCat.ofHom (DirectSum.lof Q P.V (fun b => M b) a)
  let modColim : Limits.IsColimit (Limits.Cofan.mk modSum modIota) :=
    Limits.Cofan.IsColimit.mk _
      (fun s => ModuleCat.ofHom (DirectSum.toModule Q P.V s.pt fun a => (s.inj a).hom))
      (fun s a => ModuleCat.hom_ext (LinearMap.ext fun v => by
        change (DirectSum.toModule Q P.V s.pt fun b => (s.inj b).hom)
          (DirectSum.lof Q P.V (fun b => M b) a v) = (s.inj a).hom v
        rw [DirectSum.toModule_lof]))
      (fun s m hm => ModuleCat.hom_ext (DirectSum.linearMap_ext Q fun a => LinearMap.ext fun v => by
        have ha : m.hom (DirectSum.lof Q P.V (fun b => M b) a v) = (s.inj a).hom v :=
          DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hm a)) v
        change m.hom (DirectSum.lof Q P.V (fun b => M b) a v) =
          (DirectSum.toModule Q P.V s.pt fun b => (s.inj b).hom)
            (DirectSum.lof Q P.V (fun b => M b) a v)
        rw [ha, DirectSum.toModule_lof]))
  let baseCofan := Limits.Cofan.mk (coprodObj (fun a : P.V => subObj P a))
    (coprodIota (fun b : P.V => subObj P b))
  let baseColim := Limits.isColimitOfPreserves G
    (coprodIsColimit (fun a : P.V => subObj P a))
  let imgCofan : Limits.Cofan M := Limits.Cofan.mk
    (G.obj (coprodObj (fun a : P.V => subObj P a)))
    (fun a => G.map (coprodIota (fun b : P.V => subObj P b) a))
  let mkMapCocone (s : Limits.Cofan M) :
      Limits.Cocone (Discrete.functor (fun a : P.V => subObj P a) ⋙ G) :=
    { pt := s.pt
      ι := { app := fun ⟨a⟩ => s.inj a
             naturality := fun ⟨a⟩ ⟨b⟩ f => by
               cases Discrete.eq_of_hom f
               have hf : f = 𝟙 (Discrete.mk a) := Subsingleton.elim _ _
               subst hf
               have hid : (Discrete.functor (fun b : P.V => subObj P b) ⋙ G).map
                   (𝟙 (Discrete.mk a)) = 𝟙 (G.obj (subObj P a)) :=
                 CategoryTheory.Functor.map_id _ _
               exact ((congrArg (· ≫ s.inj a) hid).trans (Category.id_comp _)).trans
                 (Category.comp_id _).symm } }
  let imgColim : Limits.IsColimit imgCofan :=
    Limits.Cofan.IsColimit.mk _
      (fun s => baseColim.desc (mkMapCocone s))
      (fun s a => baseColim.fac (mkMapCocone s) ⟨a⟩)
      (fun s m hm => baseColim.uniq (mkMapCocone s) m fun ⟨a⟩ => hm a)
  let isoSum : modSum ≅ G.obj (coprodObj (fun a : P.V => subObj P a)) :=
    modColim.coconePointUniqueUpToIso imgColim
  have hiso_iota : ∀ a : P.V,
      modIota a ≫ isoSum.hom = G.map (coprodIota (fun b : P.V => subObj P b) a) :=
    fun a => modColim.comp_coconePointUniqueUpToIso_hom imgColim ⟨a⟩
  let eQ : G.obj P ≅ Qreg := Psi.asEquivalence.unitIso.symm.app Qreg
  let piHom : modSum ⟶ Qreg := isoSum.hom ≫ G.map sumHom ≫ eQ.hom
  have : Epi (G.map sumHom) := inferInstance
  have : Epi piHom := epi_comp isoSum.hom (G.map sumHom ≫ eQ.hom)
  obtain ⟨m, hm⟩ := mod_epi_surjective piHom (1 : Q)
  let F : Finset P.V := DFinsupp.support m
  refine ⟨F, fun x => ?_⟩
  let mF : DirectSum {a : P.V // a ∈ F} (fun a => M a.1) :=
    ∑ a : {a : P.V // a ∈ F}, DirectSum.lof Q _ (fun b => M b.1) a (m a.1)
  let inclMod : ModuleCat.of Q (DirectSum {a : P.V // a ∈ F} (fun a => M a.1)) ⟶ modSum :=
    ModuleCat.ofHom (DirectSum.toModule Q _ _ fun a => (modIota a.1).hom)
  have hincl_m : inclMod.hom mF = m := by
    simp only [mF, map_sum, inclMod, modIota, ModuleCat.hom_ofHom, DirectSum.toModule_lof]
    refine DFinsupp.ext fun a => ?_
    rw [DFinsupp.finsetSum_apply]
    by_cases ha : a ∈ F
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · exact DFinsupp.single_eq_same
      · rintro ⟨b, _⟩ _ hne
        exact DFinsupp.single_eq_of_ne fun e => hne (Subtype.ext e.symm)
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [Finset.sum_eq_zero]
      · exact (not_not.mp fun hne => ha (DFinsupp.mem_support_toFun m a |>.mpr hne)).symm
      · rintro ⟨b, hb⟩ _
        exact DFinsupp.single_eq_of_ne fun e => ha (e.symm ▸ hb)
  let secQ : Qreg ⟶ ModuleCat.of Q (DirectSum {a : P.V // a ∈ F} (fun a => M a.1)) :=
    ModuleCat.ofHom
      { toFun := fun r => r • mF
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ mF
        map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ mF }
  have hsec : secQ ≫ inclMod ≫ piHom = 𝟙 Qreg :=
    ModuleCat.hom_ext (LinearMap.ext fun r => by
      change piHom.hom (inclMod.hom (r • mF)) = r
      rw [map_smul, map_smul, hincl_m, hm, smul_eq_mul, mul_one])
  let inclInf : coprodObj (fun a : {a : P.V // a ∈ F} => subObj P a.1) ⟶
      coprodObj (fun a : P.V => subObj P a) :=
    coprodDesc fun a => coprodIota _ a.1
  let cF : InfSplit.{u} k := coprodObj (fun a : {a : P.V // a ∈ F} => subObj P a.1)
  let mapFComp (a : {a : P.V // a ∈ F}) : (M a.1 : Type u) →ₗ[Q] (G.obj cF : Type u) :=
    (G.map (coprodIota (fun b : {b : P.V // b ∈ F} => subObj P b.1) a)).hom
  let mapFLM : DirectSum {a : P.V // a ∈ F} (fun a => (M a.1 : Type u)) →ₗ[Q]
      (G.obj cF : Type u) :=
    DirectSum.toModule Q {a : P.V // a ∈ F} (G.obj cF : Type u) mapFComp
  let mapF : ModuleCat.of Q (DirectSum {a : P.V // a ∈ F} (fun a => M a.1)) ⟶ G.obj cF :=
    ModuleCat.ofHom mapFLM
  have hcommF : mapF ≫ G.map inclInf = inclMod ≫ isoSum.hom := by
    apply ModuleCat.hom_ext
    refine DirectSum.linearMap_ext Q fun a => LinearMap.ext fun v => ?_
    have h1 : G.map (coprodIota (fun b : {b : P.V // b ∈ F} => subObj P b.1) a) ≫
        G.map inclInf = modIota a.1 ≫ isoSum.hom := by
      rw [← G.map_comp, hiso_iota]
      refine congrArg G.map (InfSplitHom.ext (LinearMap.ext fun u => ?_))
      exact DirectSum.toModule_lof k
        (M := fun b : {b : P.V // b ∈ F} => (subObj P b.1).V)
        (φ := fun b => (coprodIota (fun c : P.V => subObj P c) b.1).map) a u
    have hv : (G.map inclInf).hom (mapFComp a v) = isoSum.hom.hom ((modIota a.1).hom v) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h1) v
    have hl1 : mapFLM (DirectSum.lof Q _ (fun i => (M i.1 : Type u)) a v) = mapFComp a v :=
      DirectSum.toModule_lof Q (M := fun i : {i : P.V // i ∈ F} => (M i.1 : Type u))
        (φ := mapFComp) a v
    have hr1 : inclMod.hom (DirectSum.lof Q _ (fun i => (M i.1 : Type u)) a v) =
        (modIota a.1).hom v :=
      DirectSum.toModule_lof Q (M := fun i : {i : P.V // i ∈ F} => (M i.1 : Type u))
        (φ := fun b : {b : P.V // b ∈ F} => (modIota b.1).hom) a v
    exact (congrArg (G.map inclInf).hom hl1).trans (hv.trans (congrArg isoSum.hom.hom hr1).symm)
  let sumF : cF ⟶ P := inclInf ≫ sumHom
  have hGsec : (eQ.hom ≫ secQ ≫ mapF) ≫ G.map sumF = 𝟙 (G.obj P) := by
    simp only [sumF, Functor.map_comp, Category.assoc]
    rw [← Category.assoc mapF, hcommF]
    have : isoSum.hom ≫ G.map sumHom = piHom ≫ eQ.inv := by simp [piHom]
    rw [Category.assoc inclMod, this, ← Category.assoc inclMod, ← Category.assoc secQ, hsec,
      Category.id_comp, eQ.hom_inv_id]
  let counit := Psi.asEquivalence.counitIso
  let uHom : G.obj P ⟶ G.obj cF := eQ.hom ≫ secQ ≫ mapF
  let liftP : P ⟶ cF := (counit.app P).inv ≫ Psi.map uHom ≫ (counit.app cF).hom
  have hlift : liftP ≫ sumF = 𝟙 P := by
    have hnat : (counit.app cF).hom ≫ sumF = Psi.map (G.map sumF) ≫ (counit.app P).hom :=
      (counit.hom.naturality sumF).symm
    have hcomp : Psi.map uHom ≫ Psi.map (G.map sumF) = 𝟙 (Psi.obj (G.obj P)) :=
      (Psi.map_comp uHom (G.map sumF)).symm.trans ((congrArg Psi.map hGsec).trans (Psi.map_id _))
    have hs1 : liftP ≫ sumF =
        (counit.app P).inv ≫ Psi.map uHom ≫ ((counit.app cF).hom ≫ sumF) :=
      InfSplitHom.ext rfl
    have hs2 : Psi.map uHom ≫ (Psi.map (G.map sumF) ≫ (counit.app P).hom) =
        (counit.app P).hom :=
      (Category.assoc (Psi.map uHom) (Psi.map (G.map sumF)) (counit.app P).hom).symm.trans
        ((congrArg (· ≫ (counit.app P).hom) hcomp).trans (Category.id_comp _))
    exact hs1.trans ((congrArg ((counit.app P).inv ≫ ·)
      ((congrArg (Psi.map uHom ≫ ·) hnat).trans hs2)).trans (counit.app P).inv_hom_id)
  have hx : sumF.map (liftP.map x) = x :=
    DFunLike.congr_fun (congrArg InfSplitHom.map hlift) x
  rw [← hx]
  let gF : DirectSum {a : P.V // a ∈ F} (fun a => (subObj P a.1).V) →ₗ[k] P.V := sumF.map
  have hmem : ∀ w : DirectSum {a : P.V // a ∈ F} (fun a => (subObj P a.1).V),
      gF w ∈ ⨆ a ∈ F, spanSub P a := by
    intro w
    refine DirectSum.induction_on w
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a v => ?_)
      (fun w₁ w₂ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    have h1 : inclInf.map (DirectSum.lof k _ (fun b => (subObj P b.1).V) a v) =
        DirectSum.lof k P.V (fun b => (subObj P b).V) a.1 v :=
      DirectSum.toModule_lof k (M := fun b : {b : P.V // b ∈ F} => (subObj P b.1).V) a v
    have h2 : sumHom.map (DirectSum.lof k P.V (fun b => (subObj P b).V) a.1 v) = v.1 :=
      DirectSum.toModule_lof k (M := fun b : P.V => (subObj P b).V) a.1 v
    have hval : gF (DirectSum.lof k _ (fun b => (subObj P b.1).V) a v) = v.1 :=
      (congrArg sumHom.map h1).trans h2
    rw [← DirectSum.lof_eq_of k, hval]
    exact Submodule.mem_iSup_of_mem a.1 (Submodule.mem_iSup_of_mem a.2 v.2)
  exact hmem (liftP.map x)

/- Section: Section 2: Diagonal tree object `diagObj P F` with `Hom(P, diagObj P F) = 0` -/

private noncomputable def iterBet (X : InfSplit.{u} k) : List ℕ → X.V → X.V
  | [], x => x
  | n :: w, x => iterBet X w (X.bet n x)

private lemma iterBet_append (X : InfSplit.{u} k) (w₁ w₂ : List ℕ) (x : X.V) :
    iterBet X (w₁ ++ w₂) x = iterBet X w₂ (iterBet X w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons n w ih => exact ih (X.bet n x)

private lemma comm_iterBet {X Y : InfSplit.{u} k} (f : X ⟶ Y) (w : List ℕ) (x : X.V) :
    f.map (iterBet X w x) = iterBet Y w (f.map x) := by
  induction w generalizing x with
  | nil => rfl
  | cons n w ih =>
    simp only [iterBet]
    rw [← f.comm_bet n x]
    exact ih (X.bet n x)

private noncomputable def lvlSet (P : InfSplit.{u} k) (F : Finset P.V) : ℕ → Finset P.V
  | 0 => F
  | m + 1 => by
    classical
    exact (lvlSet P F m).biUnion fun u => (P.xi.symm u).support.image fun i => P.bet i.down u

private lemma iterBet_mem_lvl (P : InfSplit.{u} k) (F : Finset P.V) {a : P.V} (ha : a ∈ F) :
    ∀ (w : List ℕ), iterBet P w a ≠ 0 → iterBet P w a ∈ lvlSet P F w.length := by
  classical
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; exact ha
  | append_singleton w n ih =>
    rw [iterBet_append, List.length_append, List.length_singleton]
    intro hne
    have hprev : iterBet P w a ≠ 0 := fun h0 => hne (by simp [iterBet, h0])
    have hmem := ih hprev
    simp only [lvlSet, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨iterBet P w a, hmem, ⟨n⟩, ?_, rfl⟩
    exact Finsupp.mem_support_iff.mpr (show (P.xi.symm (iterBet P w a)) ⟨n⟩ ≠ 0 from hne)

private noncomputable def boundB (P : InfSplit.{u} k) (F : Finset P.V) (m : ℕ) : ℕ :=
  ((lvlSet P F m).biUnion fun u => (P.xi.symm u).support).sup ULift.down

private noncomputable def diagFn (P : InfSplit.{u} k) (F : Finset P.V) (m : ℕ) : ℕ :=
  1 + (Finset.range (m + 1)).sup (boundB P F)

private lemma diagFn_mono (P : InfSplit.{u} k) (F : Finset P.V) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    diagFn P F m₁ ≤ diagFn P F m₂ :=
  Nat.add_le_add_left (Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right h 1))) 1

private lemma boundB_lt_diagFn (P : InfSplit.{u} k) (F : Finset P.V) (m : ℕ) :
    boundB P F m < diagFn P F m := by
  have hle : boundB P F m ≤ (Finset.range (m + 1)).sup (boundB P F) :=
    Finset.le_sup (f := boundB P F) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  dsimp [diagFn]; omega

private lemma bet_diagFn_eq_zero (P : InfSplit.{u} k) (F : Finset P.V) {a : P.V} (ha : a ∈ F)
    (w : List ℕ) {m : ℕ} (hm : w.length ≤ m) :
    P.bet (diagFn P F m) (iterBet P w a) = 0 := by
  by_contra hne
  have hprev : iterBet P w a ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  have hlvl := iterBet_mem_lvl P F ha w hprev
  have hsup : (⟨diagFn P F m⟩ : Idx.{u}) ∈ (P.xi.symm (iterBet P w a)).support :=
    Finsupp.mem_support_iff.mpr (by simpa [InfSplit.bet] using hne)
  have hle : diagFn P F m ≤ boundB P F w.length :=
    Finset.le_sup (f := ULift.down) (Finset.mem_biUnion.mpr ⟨iterBet P w a, hlvl, hsup⟩)
  have hlt : boundB P F w.length < diagFn P F m :=
    lt_of_lt_of_le (boundB_lt_diagFn P F w.length) (diagFn_mono P F hm)
  omega

private def isValid (d : ℕ → ℕ) : List ℕ → ℕ → Prop
  | [], _ => True
  | [n], m => ∀ j, m = 2 * j + 1 → n ≠ d j
  | _ :: a :: w, m => isValid d (a :: w) m

private def DiagBasis (d : ℕ → ℕ) : Type :=
  {p : List ℕ × ℕ // isValid d p.1 p.2}

private def diagTo (d : ℕ → ℕ) : ℕ × DiagBasis d → DiagBasis d
  | (n, ⟨([], m), _⟩) =>
    if h : m % 2 = 1 ∧ n = d (m / 2) then ⟨([], m / 2), trivial⟩
    else ⟨([n], m), fun j hj hn => h ⟨by omega, by
      have hdiv : m / 2 = j := by omega
      rw [hdiv, hn]⟩⟩
  | (n, ⟨(a :: w, m), hv⟩) => ⟨(n :: a :: w, m), hv⟩

private def diagInv (d : ℕ → ℕ) : DiagBasis d → ℕ × DiagBasis d
  | ⟨([], m), _⟩ => (d m, ⟨([], 2 * m + 1), trivial⟩)
  | ⟨([n], m), _⟩ => (n, ⟨([], m), trivial⟩)
  | ⟨(n :: a :: w, m), hv⟩ => (n, ⟨(a :: w, m), hv⟩)

private def diagEquiv (d : ℕ → ℕ) : ℕ × DiagBasis d ≃ DiagBasis d where
  toFun := diagTo d
  invFun := diagInv d
  left_inv := by
    rintro ⟨n, ⟨⟨w, m⟩, hv⟩⟩
    cases w with
    | nil =>
      by_cases h : m % 2 = 1 ∧ n = d (m / 2)
      · have hto : diagTo d (n, ⟨([], m), hv⟩) = ⟨([], m / 2), trivial⟩ := dif_pos h
        rw [hto]
        have hm1 : m % 2 = 1 := h.1
        exact Prod.ext h.2.symm (Subtype.ext (Prod.ext rfl (show 2 * (m / 2) + 1 = m by omega)))
      · have hto : diagTo d (n, ⟨([], m), hv⟩) = ⟨([n], m), fun j hj hn => h ⟨by omega, by
            have hdiv : m / 2 = j := by omega
            rw [hdiv, hn]⟩⟩ := dif_neg h
        rw [hto]; rfl
    | cons a w => rfl
  right_inv := by
    rintro ⟨⟨w, m⟩, hv⟩
    cases w with
    | nil =>
      have hcond : (2 * m + 1) % 2 = 1 ∧ d m = d ((2 * m + 1) / 2) :=
        ⟨by omega, congrArg d (by omega)⟩
      change (if h : (2 * m + 1) % 2 = 1 ∧ d m = d ((2 * m + 1) / 2) then
        (⟨([], (2 * m + 1) / 2), trivial⟩ : DiagBasis d) else _) = ⟨([], m), trivial⟩
      rw [dif_pos hcond]
      exact Subtype.ext (Prod.ext rfl (by dsimp; omega))
    | cons n w =>
      cases w with
      | nil =>
        have hnot : ¬ (m % 2 = 1 ∧ n = d (m / 2)) := fun ⟨_, hn⟩ => hv (m / 2) (by omega) hn
        change (if h : m % 2 = 1 ∧ n = d (m / 2) then
          (⟨([], m / 2), trivial⟩ : DiagBasis d) else ⟨([n], m), _⟩) = ⟨([n], m), hv⟩
        rw [dif_neg hnot]
      | cons a w => rfl

private noncomputable def diagObj (d : ℕ → ℕ) : InfSplit.{u} k :=
  let B : Type u := ULift.{u} (DiagBasis d)
  let eIdx : Idx.{u} × B ≃ B :=
    { toFun := fun p => ⟨diagEquiv d (p.1.down, p.2.down)⟩
      invFun := fun b => (⟨((diagEquiv d).symm b.down).1⟩, ⟨((diagEquiv d).symm b.down).2⟩)
      left_inv := fun ⟨⟨n⟩, ⟨b⟩⟩ => by simp
      right_inv := fun ⟨b⟩ => by simp }
  let curry : (Idx.{u} →₀ (B →₀ k)) ≃ₗ[k] (Idx.{u} × B →₀ k) :=
    (Finsupp.curryLinearEquiv k).symm
  { V := B →₀ k
    xi := curry.trans (Finsupp.domLCongr eIdx) }

private def diagCoeff {d : ℕ → ℕ} (v : (diagObj (k := k) d).V) (b : DiagBasis d) : k :=
  (show ULift.{u} (DiagBasis d) →₀ k from v) ⟨b⟩

private lemma diagObj_bet_apply (d : ℕ → ℕ) (n : ℕ) (v : (diagObj (k := k) d).V)
    (b : DiagBasis d) :
    diagCoeff ((diagObj (k := k) d).bet n v) b = diagCoeff v (diagTo d (n, b)) := by
  let B : Type u := ULift.{u} (DiagBasis d)
  let eIdx : Idx.{u} × B ≃ B :=
    { toFun := fun p => ⟨diagEquiv d (p.1.down, p.2.down)⟩
      invFun := fun b => (⟨((diagEquiv d).symm b.down).1⟩, ⟨((diagEquiv d).symm b.down).2⟩)
      left_inv := fun ⟨⟨n⟩, ⟨b⟩⟩ => by simp
      right_inv := fun ⟨b⟩ => by simp }
  let v' : B →₀ k := v
  change ((Finsupp.curry (Finsupp.equivMapDomain eIdx.symm v')) ⟨n⟩) ⟨b⟩ = v' (eIdx (⟨n⟩, ⟨b⟩))
  rw [Finsupp.curry_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm]

private lemma diagObj_iterBet_nil (d : ℕ → ℕ) :
    ∀ (w : List ℕ) (m : ℕ) (hv : isValid d w m) (v : (diagObj (k := k) d).V),
      diagCoeff (iterBet (diagObj (k := k) d) w v) ⟨([], m), trivial⟩ =
        diagCoeff v ⟨(w, m), hv⟩
  | [], _, _, _ => rfl
  | [n], m, hv, v => by
    have hnot : ¬ (m % 2 = 1 ∧ n = d (m / 2)) := fun ⟨_, hn⟩ => hv (m / 2) (by omega) hn
    have hto : diagTo d (n, ⟨([], m), trivial⟩) = ⟨([n], m), hv⟩ := dif_neg hnot
    exact (diagObj_bet_apply d n v ⟨([], m), trivial⟩).trans (congrArg (diagCoeff v) hto)
  | n :: a :: w, m, hv, v =>
    (diagObj_iterBet_nil d (a :: w) m hv ((diagObj (k := k) d).bet n v)).trans
      (diagObj_bet_apply d n v ⟨(a :: w, m), hv⟩)

private def catchIdx (m : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => 2 * catchIdx m t + 1

private def catchWord (d : ℕ → ℕ) (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => catchWord d m t ++ [d (catchIdx m t)]

private lemma catchWord_length (d : ℕ → ℕ) (m t : ℕ) :
    (catchWord d m t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [catchWord, ih]

private lemma catchIdx_ge (m : ℕ) : ∀ t : ℕ, 2 ^ t - 1 ≤ catchIdx m t
  | 0 => Nat.zero_le m
  | t + 1 => by
    have ih := catchIdx_ge m t
    have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    dsimp [catchIdx]; rw [Nat.pow_succ]; omega

private lemma two_pow_succ_ge (l : ℕ) : 2 * l + 2 ≤ 2 ^ (l + 1) := by
  induction l with
  | zero => norm_num
  | succ l ih => rw [Nat.pow_succ]; omega

private lemma diagObj_catch_coeff (d : ℕ → ℕ) (m : ℕ) (u : (diagObj (k := k) d).V) :
    ∀ t : ℕ,
      diagCoeff (iterBet (diagObj (k := k) d) (catchWord d m t) u) ⟨([], catchIdx m t), trivial⟩ =
        diagCoeff u ⟨([], m), trivial⟩
  | 0 => rfl
  | t + 1 => by
    have hcw : catchWord d m (t + 1) = catchWord d m t ++ [d (catchIdx m t)] := rfl
    rw [hcw, iterBet_append]
    let u' := iterBet (diagObj (k := k) d) (catchWord d m t) u
    have hcond : (2 * catchIdx m t + 1) % 2 = 1 ∧
        d (catchIdx m t) = d ((2 * catchIdx m t + 1) / 2) :=
      ⟨by omega, congrArg d (by omega)⟩
    have hto : diagTo d (d (catchIdx m t), ⟨([], 2 * catchIdx m t + 1), trivial⟩) =
        ⟨([], catchIdx m t), trivial⟩ :=
      (dif_pos hcond).trans (Subtype.ext (Prod.ext rfl (by dsimp; omega)))
    exact (diagObj_bet_apply d (d (catchIdx m t)) u' ⟨([], 2 * catchIdx m t + 1), trivial⟩).trans
      ((congrArg (diagCoeff u') hto).trans (diagObj_catch_coeff d m u t))

private lemma hom_to_diagObj_eq_zero (P : InfSplit.{u} k) (F : Finset P.V)
    (hgen : ∀ x : P.V, x ∈ ⨆ a ∈ F, spanSub P a)
    (f : P ⟶ diagObj (k := k) (diagFn P F)) : f.map = 0 := by
  let d := diagFn P F
  have ha0 : ∀ a ∈ F, f.map a = 0 := by
    intro a ha
    refine Finsupp.ext fun ⟨⟨⟨w, m⟩, hv⟩⟩ => ?_
    change diagCoeff (f.map a) ⟨(w, m), hv⟩ = 0
    let t := w.length + 1
    have h1 := (diagObj_iterBet_nil (k := k) d w m hv (f.map a)).symm
    have h2 := (diagObj_catch_coeff (k := k) d m
      (iterBet (diagObj (k := k) d) w (f.map a)) (t + 1)).symm
    have hcw : catchWord d m (t + 1) = catchWord d m t ++ [d (catchIdx m t)] := rfl
    rw [h1, h2, ← iterBet_append, ← comm_iterBet f, hcw, ← List.append_assoc,
      iterBet_append]
    have hlen : (w ++ catchWord d m t).length ≤ catchIdx m t := by
      rw [List.length_append, catchWord_length]
      have hge := catchIdx_ge m t
      have hpw := two_pow_succ_ge w.length
      dsimp [t] at hge ⊢; omega
    have hb0 : iterBet P [d (catchIdx m t)] (iterBet P (w ++ catchWord d m t) a) = 0 :=
      bet_diagFn_eq_zero P F ha (w ++ catchWord d m t) hlen
    rw [hb0, map_zero]; rfl
  have hle : (⨆ a ∈ F, spanSub P a) ≤ LinearMap.ker f.map :=
    iSup₂_le fun a ha => spanSub_le_ker f (ha0 a ha)
  exact LinearMap.ext fun x => hle (hgen x)

private lemma no_moduleCat_equiv {Q : Type u} [Ring Q]
    (Psi : ModuleCat.{u} Q ⥤ InfSplit.{u} k) [Psi.IsEquivalence] : False := by
  obtain ⟨F, hgen⟩ := exists_finset_gen Psi
  let Qreg : ModuleCat.{u} Q := ModuleCat.of Q Q
  let P : InfSplit.{u} k := Psi.obj Qreg
  let Vd : InfSplit.{u} k := diagObj (k := k) (diagFn P F)
  let N : ModuleCat.{u} Q := Psi.inv.obj Vd
  let eV : Psi.obj N ≅ Vd := Psi.asEquivalence.counitIso.app Vd
  have hN0 : ∀ y : N, y = 0 := by
    intro y
    let fy : Qreg ⟶ N := ModuleCat.ofHom
      { toFun := fun r => r • y
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ y
        map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ y }
    have hz : Psi.map fy ≫ eV.hom = Psi.map (0 : Qreg ⟶ N) ≫ eV.hom :=
      InfSplitHom.ext (by
        have h1 := hom_to_diagObj_eq_zero P F hgen (Psi.map fy ≫ eV.hom)
        have h2 := hom_to_diagObj_eq_zero P F hgen (Psi.map (0 : Qreg ⟶ N) ≫ eV.hom)
        exact h1.trans h2.symm)
    have hfy : fy = 0 := Psi.map_injective ((cancel_mono eV.hom).mp hz)
    have h1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hfy) (1 : Q)
    change (1 : Q) • y = 0 at h1
    rwa [one_smul] at h1
  have hidN : 𝟙 N = (0 : N ⟶ N) := by ext y; exact hN0 y
  have hidV : 𝟙 Vd = eV.inv ≫ Psi.map (0 : N ⟶ N) ≫ eV.hom := by
    rw [← hidN, Psi.map_id, Category.id_comp, eV.inv_hom_id]
  have hzero : Psi.map (0 : N ⟶ N) = ⟨0, fun _ _ => by simp⟩ := by
    refine InfSplitHom.ext (LinearMap.ext fun _ => ?_)
    have hNid : ∀ x : (Psi.obj N).V, x = 0 := by
      intro x
      let z0 : ModuleCat.{u} Q := ModuleCat.of Q PUnit.{u + 1}
      let i1 : N ≅ z0 :=
        { hom := ModuleCat.ofHom 0
          inv := ModuleCat.ofHom 0
          hom_inv_id := by ext y; exact (hN0 y).symm
          inv_hom_id := by ext x }
      have hsub : ∀ w : (Psi.obj z0).V, w = 0 := by
        intro w
        have h0id : (⟨0, fun _ _ => by simp⟩ : Psi.obj z0 ⟶ Psi.obj z0) = 𝟙 (Psi.obj z0) := by
          let f0 := Psi.inv.map (⟨0, fun _ _ => by simp⟩ : Psi.obj z0 ⟶ Psi.obj z0)
          have hf0 : f0 = 𝟙 (Psi.inv.obj (Psi.obj z0)) := by
            let he : Psi.inv.obj (Psi.obj z0) ≅ z0 := (Psi.asEquivalence.unitIso.app z0).symm
            rw [← cancel_mono he.hom]
            ext t
          exact Psi.inv.map_injective (hf0.trans (Psi.inv.map_id _).symm)
        exact (DFunLike.congr_fun (congrArg InfSplitHom.map h0id) w).symm
      have hx0 := hsub ((Psi.map i1.hom).map x)
      have hx' : ((Psi.map i1.hom ≫ Psi.map i1.inv).map) x = 0 := by
        change (Psi.map i1.inv).map ((Psi.map i1.hom).map x) = 0
        rw [hx0, map_zero]
      rwa [← Psi.map_comp, i1.hom_inv_id, Psi.map_id] at hx'
    exact hNid _
  let b0 : DiagBasis (diagFn P F) := ⟨([], 0), trivial⟩
  let v0 : Vd.V := (Finsupp.single (⟨b0⟩ : ULift.{u} (DiagBasis (diagFn P F))) (1 : k))
  have hv0 : v0 = 0 := by
    have h := DFunLike.congr_fun (congrArg InfSplitHom.map hidV) v0
    rw [hzero] at h
    exact h.trans (by
      change eV.hom.map ((0 : (Psi.obj N).V →ₗ[k] (Psi.obj N).V) (eV.inv.map v0)) = 0
      simp)
  have h10 : (1 : k) = 0 := by
    have hc := congrArg (fun u : Vd.V => diagCoeff u b0) hv0
    change (Finsupp.single (⟨b0⟩ : ULift.{u} (DiagBasis (diagFn P F))) (1 : k)) ⟨b0⟩ = 0 at hc
    rwa [Finsupp.single_eq_same] at hc
  exact one_ne_zero h10

/- Section: Section 3: The counterexample codescent diagram in `Bimod k` -/

private def kObj (k : Type u) [Field k] : BimodObj.{u} k where
  Carrier := k

private def kkObj (k : Type u) [Field k] : BimodObj.{u} k where
  Carrier := k × k

private def mkCentralFromComm {A B : BimodObj.{u} k} (V : Type u) [AddCommGroup V] [Module k V]
    (lAct : A.Carrier →+* (V →ₗ[k] V)) (hlk : ∀ r : k, lAct (algebraMap k A.Carrier r) = r • 1)
    (rAct : B.Carrierᵐᵒᵖ →+* (V →ₗ[k] V))
    (hrk : ∀ r : k, rAct (algebraMap k B.Carrierᵐᵒᵖ r) = r • 1)
    (hcomm : ∀ a b v, lAct a (rAct b v) = rAct b (lAct a v)) : Bimod1 A B :=
  letI : Module A.Carrier V :=
    { smul := fun a v => lAct a v
      one_smul := fun v => DFunLike.congr_fun (map_one lAct) v
      mul_smul := fun a₁ a₂ v => DFunLike.congr_fun (map_mul lAct a₁ a₂) v
      smul_zero := fun a => map_zero (lAct a)
      smul_add := fun a => map_add (lAct a)
      add_smul := fun a₁ a₂ v => DFunLike.congr_fun (map_add lAct a₁ a₂) v
      zero_smul := fun v => DFunLike.congr_fun (map_zero lAct) v }
  letI : Module B.Carrierᵐᵒᵖ V :=
    { smul := fun b v => rAct b v
      one_smul := fun v => DFunLike.congr_fun (map_one rAct) v
      mul_smul := fun b₁ b₂ v => DFunLike.congr_fun (map_mul rAct b₁ b₂) v
      smul_zero := fun b => map_zero (rAct b)
      smul_add := fun b => map_add (rAct b)
      add_smul := fun b₁ b₂ v => DFunLike.congr_fun (map_add rAct b₁ b₂) v
      zero_smul := fun v => DFunLike.congr_fun (map_zero rAct) v }
  { Carrier := V
    instModuleLeft := ‹_›
    instModuleRight := ‹_›
    instTowerLeft := ⟨fun r a v => by
      change lAct (r • a) v = r • lAct a v
      rw [Algebra.smul_def, map_mul, hlk r]; rfl⟩
    instTowerRight := ⟨fun r b v => by
      change rAct (r • b) v = r • rAct b v
      rw [Algebra.smul_def, map_mul, hrk r]; rfl⟩
    instSMulComm := ⟨hcomm⟩ }

private def scalarEnd (V : Type u) [AddCommGroup V] [Module k V] : k →+* (V →ₗ[k] V) :=
  (Algebra.lsmul k k V).toRingHom

private def scalarEndOp (V : Type u) [AddCommGroup V] [Module k V] :
    kᵐᵒᵖ →+* (V →ₗ[k] V) where
  toFun b := b.unop • (1 : V →ₗ[k] V)
  map_one' := one_smul k _
  map_mul' b₁ b₂ := LinearMap.ext fun v => by
    change (b₂.unop * b₁.unop) • v = b₁.unop • (b₂.unop • v)
    rw [mul_comm, mul_smul]
  map_zero' := zero_smul k _
  map_add' b₁ b₂ := add_smul b₁.unop b₂.unop _

private def prodLeftEnd (V₁ V₂ : Type u) [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] : (k × k) →+* (V₁ × V₂ →ₗ[k] V₁ × V₂) where
  toFun p := LinearMap.prodMap (p.1 • LinearMap.id) (p.2 • LinearMap.id)
  map_one' := LinearMap.ext fun v => Prod.ext
    (by change (1 : k) • v.1 = v.1; exact one_smul k v.1)
    (by change (1 : k) • v.2 = v.2; exact one_smul k v.2)
  map_mul' p q := LinearMap.ext fun v => Prod.ext
    (by change (p.1 * q.1) • v.1 = p.1 • (q.1 • v.1); exact mul_smul p.1 q.1 v.1)
    (by change (p.2 * q.2) • v.2 = p.2 • (q.2 • v.2); exact mul_smul p.2 q.2 v.2)
  map_zero' := LinearMap.ext fun v => Prod.ext
    (by change (0 : k) • v.1 = 0; exact zero_smul k v.1)
    (by change (0 : k) • v.2 = 0; exact zero_smul k v.2)
  map_add' p q := LinearMap.ext fun v => Prod.ext
    (by change (p.1 + q.1) • v.1 = p.1 • v.1 + q.1 • v.1; exact add_smul p.1 q.1 v.1)
    (by change (p.2 + q.2) • v.2 = p.2 • v.2 + q.2 • v.2; exact add_smul p.2 q.2 v.2)

private def proj1RightEnd : (k × k)ᵐᵒᵖ →+* (k →ₗ[k] k) where
  toFun p := p.unop.1 • (1 : k →ₗ[k] k)
  map_one' := one_smul k _
  map_mul' p q := LinearMap.ext fun x => by
    change (q.unop.1 * p.unop.1) • x = p.unop.1 • (q.unop.1 • x)
    rw [mul_comm, mul_smul]
  map_zero' := zero_smul k _
  map_add' p q := add_smul p.unop.1 q.unop.1 _

private def prodBimod (W : Type u) [AddCommGroup W] [Module k W] : kkObj k ⟶ kObj k :=
  mkCentralFromComm (A := kkObj k) (B := kObj k) (k × W)
    (prodLeftEnd (k := k) k W)
    (fun r => LinearMap.ext fun v => Prod.ext
      (by change (algebraMap k (k × k) r).1 • v.1 = r • v.1; rw [Algebra.algebraMap_eq_smul_one];
          change (r • (1 : k)) • v.1 = r • v.1; simp)
      (by change (algebraMap k (k × k) r).2 • v.2 = r • v.2; rw [Algebra.algebraMap_eq_smul_one];
          change (r • (1 : k)) • v.2 = r • v.2; simp))
    (scalarEndOp (k := k) (k × W))
    (fun r => LinearMap.ext fun v => by
      change (algebraMap k kᵐᵒᵖ r).unop • v = r • v
      rw [Algebra.algebraMap_eq_smul_one]; simp)
    (fun a b v => Prod.ext
      (smul_comm a.1 (show k from b.unop) v.1) (smul_comm a.2 (show k from b.unop) v.2))

private noncomputable def d0Bimod (k : Type u) [Field k] : kkObj k ⟶ kObj k :=
  prodBimod (Idx.{u} →₀ k)

private def d1Bimod (k : Type u) [Field k] : kkObj k ⟶ kObj k :=
  prodBimod k

private def p1Bimod (k : Type u) [Field k] : kObj k ⟶ kkObj k :=
  mkCentralFromComm (A := kObj k) (B := kkObj k) k
    (scalarEnd (k := k) k)
    (fun r => LinearMap.ext fun v => by
      change (algebraMap k k r) • v = r • v
      rw [Algebra.algebraMap_eq_smul_one]; simp)
    (proj1RightEnd (k := k))
    (fun r => LinearMap.ext fun v => by
      change (algebraMap k (k × k)ᵐᵒᵖ r).unop.1 • v = r • v
      rw [Algebra.algebraMap_eq_smul_one]; change (r • (1 : k)) • v = r • v; simp)
    (fun a b v => smul_comm (show k from a) b.unop.1 v)

private def vBimod (V : Type u) [AddCommGroup V] [Module k V] : kObj k ⟶ kObj k :=
  mkCentralFromComm (A := kObj k) (B := kObj k) V
    (scalarEnd (k := k) V)
    (fun r => LinearMap.ext fun v => by
      change (algebraMap k k r) • v = r • v
      rw [Algebra.algebraMap_eq_smul_one]; simp)
    (scalarEndOp (k := k) V)
    (fun r => LinearMap.ext fun v => by
      change (algebraMap k kᵐᵒᵖ r).unop • v = r • v
      rw [Algebra.algebraMap_eq_smul_one]; simp)
    (fun a b v => smul_comm (show k from a) (show k from b.unop) v)

private lemma kBimod_left_smul (M : kObj k ⟶ kObj k) (r : k) (m : M.Carrier) :
    (show (kObj k).Carrier from r) • m = r • m :=
  algebraMap_smul (kObj k).Carrier r m

private lemma kBimod_right_smul {A : BimodObj.{u} k} (M : A ⟶ kObj k) (r : (kObj k).Carrierᵐᵒᵖ)
    (m : M.Carrier) : r • m = (show k from r.unop) • m := by
  let r' : k := r.unop
  have h := algebraMap_smul (kObj k).Carrierᵐᵒᵖ r' m
  have ha : algebraMap k (kObj k).Carrierᵐᵒᵖ r' = r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact MulOpposite.unop_injective (show r' * (1 : k) = r' from mul_one r')
  rwa [ha] at h

private def mkK (c : k) : (𝟙 (kObj k) : kObj k ⟶ kObj k).Carrier := c
private def mkP1 (c : k) : (p1Bimod k : kObj k ⟶ kkObj k).Carrier := c
private def mkKK (a b : k) : (kkObj k).Carrier := (a, b)
private def mkD0 (c : k) (f : Idx.{u} →₀ k) : (d0Bimod k : kkObj k ⟶ kObj k).Carrier := (c, f)
private def mkD1 (a b : k) : (d1Bimod k : kkObj k ⟶ kObj k).Carrier := (a, b)

private noncomputable def p1CompProdIso (W : Type u) [AddCommGroup W] [Module k W] :
    p1Bimod k ≫ prodBimod W ≅ 𝟙 (kObj k) :=
  let toB : (p1Bimod k : kObj k ⟶ kkObj k).Carrier →ₗ[k]
      (prodBimod (k := k) W : kkObj k ⟶ kObj k).Carrier →ₗ[k]
      (𝟙 (kObj k) : kObj k ⟶ kObj k).Carrier :=
    { toFun := fun c =>
        { toFun := fun p => mkK ((show k from c) * (show k × W from p).1)
          map_add' := fun p₁ p₂ =>
            show (show k from c) * ((show k × W from p₁).1 + (show k × W from p₂).1) = _ from
              mul_add _ _ _
          map_smul' := fun r p =>
            show (show k from c) * (r * (show k × W from p).1) =
              r * ((show k from c) * (show k × W from p).1) by ring }
      map_add' := fun c₁ c₂ => LinearMap.ext fun p =>
        show ((show k from c₁) + (show k from c₂)) * (show k × W from p).1 = _ from add_mul _ _ _
      map_smul' := fun r c => LinearMap.ext fun p =>
        show (r * (show k from c)) * (show k × W from p).1 = _ from mul_assoc _ _ _ }
  let mk0 (c : k) : (prodBimod (k := k) W : kkObj k ⟶ kObj k).Carrier :=
    show k × W from (c, 0)
  let oneP : (p1Bimod k : kObj k ⟶ kkObj k).Carrier := mkP1 1
  let homLM := relLift (M := p1Bimod k) (N := prodBimod W) toB
    (fun b c p =>
      show ((show k × k from b).1 * (show k from c)) * (show k × W from p).1 =
        (show k from c) * ((show k × k from b).1 * (show k × W from p).1) by ring)
  let invLM : (𝟙 (kObj k) : kObj k ⟶ kObj k).Carrier →ₗ[k]
      RelTensor (p1Bimod k) (prodBimod W) :=
    { toFun := fun c => rtmul (p1Bimod k) (prodBimod W) oneP (mk0 (show k from c))
      map_add' := fun c₁ c₂ => by
        have h : mk0 ((show k from c₁) + (show k from c₂)) =
            mk0 (show k from c₁) + mk0 (show k from c₂) :=
          show ((_, (0 : W)) : k × W) = (_, (0 : W) + 0) from
            Prod.ext rfl (add_zero (0 : W)).symm
        exact (congrArg (rtmul (p1Bimod k) (prodBimod W) oneP) h).trans
          (map_add (rtmulLM (p1Bimod k) (prodBimod W) oneP) _ _)
      map_smul' := fun r c => by
        have h : mk0 (r * (show k from c)) = r • mk0 (show k from c) :=
          show ((_, (0 : W)) : k × W) = (_, r • (0 : W)) from
            Prod.ext rfl (smul_zero r).symm
        exact (congrArg (rtmul (p1Bimod k) (prodBimod W) oneP) h).trans
          (map_smul (rtmulLM (p1Bimod k) (prodBimod W) oneP) r _) }
  { hom :=
      { toLinearMap := homLM
        map_smul_left := fun a =>
          relApply_eq (homLM.comp (relLeftAct (p1Bimod k) (prodBimod W) a))
            ((leftActLM (𝟙 (kObj k)) a).comp homLM) fun c p => by
            let a' : k := a; let c' : k := c; let p1 : k := (show k × W from p).1
            exact show (a' * c') * p1 = a' * (c' * p1) by ring
        map_smul_right := fun b =>
          relApply_eq (homLM.comp (relRightAct (p1Bimod k) (prodBimod W) b))
            ((rightActLM (𝟙 (kObj k)) b).comp homLM) fun c p => by
            let b' : k := b.unop; let c' : k := c; let p1 : k := (show k × W from p).1
            exact show c' * (b' * p1) = (c' * p1) * b' by ring }
    inv :=
      { toLinearMap := invLM
        map_smul_left := fun a c => by
          let a' : k := a; let c' : k := c
          have h1 := rtmul_bal (p1Bimod k) (prodBimod W) (mkKK a' 0) oneP (mk0 c')
          have hl : MulOpposite.op (mkKK a' 0) • oneP = mkP1 a' :=
            show a' * (1 : k) = a' from mul_one a'
          have hr : mkKK a' 0 • mk0 c' = mk0 (a' * c') :=
            show ((a' * c', (0 : k) • (0 : W)) : k × W) = (a' * c', 0) from
              Prod.ext rfl (zero_smul k (0 : W))
          rw [hl, hr] at h1
          have hlhs : invLM (a • c) = rtmul (p1Bimod k) (prodBimod W) oneP (mk0 (a' * c')) := rfl
          have hrhs : a • invLM c = rtmul (p1Bimod k) (prodBimod W) (mkP1 a') (mk0 c') :=
            congrArg (fun x => rtmul (p1Bimod k) (prodBimod W) x (mk0 c'))
              (show a' * (1 : k) = a' from mul_one a')
          exact hlhs.trans (h1.symm.trans hrhs.symm)
        map_smul_right := fun b c => by
          let b' : k := b.unop; let c' : k := c
          have hlhs : invLM (b • c) = rtmul (p1Bimod k) (prodBimod W) oneP (mk0 (c' * b')) := rfl
          have hrhs : b • invLM c = rtmul (p1Bimod k) (prodBimod W) oneP (mk0 (b' * c')) :=
            congrArg (rtmul (p1Bimod k) (prodBimod W) oneP)
              (show ((b' * c', b' • (0 : W)) : k × W) = (b' * c', 0) from
                Prod.ext rfl (smul_zero b'))
          exact hlhs.trans
            ((congrArg (fun x => rtmul (p1Bimod k) (prodBimod W) oneP (mk0 x))
              (mul_comm c' b')).trans hrhs.symm) }
    hom_inv_id := bimod2_ext
      (relApply_eq (invLM.comp homLM) LinearMap.id fun c p => by
      let c' : k := c; let p' : k × W := p
      let p2 : (prodBimod (k := k) W : kkObj k ⟶ kObj k).Carrier := show k × W from (0, p'.2)
      have hp : p = mkKK (1 : k) 0 • mk0 p'.1 + mkKK (0 : k) 1 • p2 :=
        show p' = ((1 : k) * p'.1 + (0 : k) * 0, (0 : k) • (0 : W) + (1 : k) • p'.2) from
          Prod.ext (by ring) (by simp)
      have hb1 := rtmul_bal (p1Bimod k) (prodBimod W) (mkKK (1 : k) 0) c (mk0 p'.1)
      have hb0 := rtmul_bal (p1Bimod k) (prodBimod W) (mkKK (0 : k) 1) c p2
      have h0 : MulOpposite.op (mkKK (0 : k) 1) • c = 0 := show (0 : k) * c' = 0 from zero_mul c'
      have h1 : MulOpposite.op (mkKK (1 : k) 0) • c = c := show (1 : k) * c' = c' from one_mul c'
      have hz0 : rtmul (p1Bimod k) (prodBimod W) 0 p2 = 0 :=
        map_zero ((rtmulLM (p1Bimod k) (prodBimod W)).flip p2)
      rw [h1] at hb1
      rw [h0, hz0] at hb0
      have hsplit : rtmul (p1Bimod k) (prodBimod W) c p =
          rtmul (p1Bimod k) (prodBimod W) c (mk0 p'.1) :=
        ((congrArg (rtmul (p1Bimod k) (prodBimod W) c) hp).trans
          (map_add (rtmulLM (p1Bimod k) (prodBimod W) c) _ _)).trans
          ((congrArg₂ (· + ·) hb1.symm hb0.symm).trans (add_zero _))
      have hc := rtmul_bal (p1Bimod k) (prodBimod W) (mkKK c' 0) oneP (mk0 p'.1)
      have hcl : MulOpposite.op (mkKK c' 0) • oneP = c := show c' * (1 : k) = c' from mul_one c'
      have hcr : mkKK c' 0 • mk0 p'.1 = mk0 (c' * p'.1) :=
        show ((c' * p'.1, (0 : k) • (0 : W)) : k × W) = (c' * p'.1, 0) from
          Prod.ext rfl (zero_smul k (0 : W))
      rw [hcl, hcr] at hc
      exact hc.symm.trans hsplit.symm)
    inv_hom_id := bimod2_ext fun c =>
      show (1 : k) * (show k from c) = show k from c from one_mul _ }

private noncomputable def p1d0Iso : p1Bimod k ≫ d0Bimod k ≅ 𝟙 (kObj k) :=
  p1CompProdIso (Idx.{u} →₀ k)

private noncomputable def p1d1Iso : p1Bimod k ≫ d1Bimod k ≅ 𝟙 (kObj k) :=
  p1CompProdIso k

private noncomputable abbrev badDiag (k : Type u) [Field k] : CodescentDiagram.{u} k where
  X₂ := kObj k
  X₁ := kkObj k
  X₀ := kObj k
  δ₂₀ := p1Bimod k
  δ₂₁ := p1Bimod k
  δ₂₂ := p1Bimod k
  δ₁₀ := d0Bimod k
  δ₁₁ := d1Bimod k
  ι := p1Bimod k
  σ₀₁ := Iso.refl _
  σ₀₂ := p1d0Iso ≪≫ p1d1Iso.symm
  σ₁₂ := Iso.refl _
  n₀ := p1d0Iso
  n₁ := p1d1Iso.symm

/- Section: Unpacking `d0Bimod k ≫ M` and `d1Bimod k ≫ M` for `M : kObj k ⟶ kObj k` -/

private noncomputable def scaleFinsupp {V : Type u} [AddCommGroup V] [Module k V]
    (f : Idx.{u} →₀ k) (m : V) : Idx.{u} →₀ V :=
  Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton k V m) f

private lemma scaleFinsupp_apply {V : Type u} [AddCommGroup V] [Module k V]
    (f : Idx.{u} →₀ k) (m : V) (i : Idx.{u}) :
    scaleFinsupp f m i = f i • m := rfl

private noncomputable def d0TensorEquiv (M : kObj k ⟶ kObj k) :
    (d0Bimod k ≫ M).Carrier ≃ₗ[k] M.Carrier × (Idx.{u} →₀ M.Carrier) :=
  let mk0 (c : k) (f : Idx.{u} →₀ k) : (d0Bimod k).Carrier := (c, f)
  let toF : (d0Bimod k ≫ M).Carrier →ₗ[k] M.Carrier × (Idx.{u} →₀ M.Carrier) :=
    relLift (M := d0Bimod k) (N := M)
      { toFun := fun p =>
          let p' : k × (Idx.{u} →₀ k) := p
          { toFun := fun m => (p'.1 • m, scaleFinsupp p'.2 m)
            map_add' := fun m₁ m₂ => Prod.ext (smul_add p'.1 m₁ m₂)
              (Finsupp.ext fun i => smul_add (p'.2 i) m₁ m₂)
            map_smul' := fun r m => Prod.ext (smul_comm p'.1 r m)
              (Finsupp.ext fun i => smul_comm (p'.2 i) r m) }
        map_add' := fun p₁ p₂ => LinearMap.ext fun m => Prod.ext
          (add_smul (show k × _ from p₁).1 (show k × _ from p₂).1 m)
          (Finsupp.ext fun i => add_smul ((show k × _ from p₁).2 i) ((show k × _ from p₂).2 i) m)
        map_smul' := fun r p => LinearMap.ext fun m => Prod.ext
          (mul_smul r (show k × _ from p).1 m)
          (Finsupp.ext fun i => mul_smul r ((show k × _ from p).2 i) m) }
      (fun b p m => by
        let b' : k := b; let p' : k × (Idx.{u} →₀ k) := p
        rw [kBimod_left_smul M b' m]
        refine Prod.ext ?_ (Finsupp.ext fun i => ?_)
        · change (b' * p'.1) • m = p'.1 • (b' • m); rw [mul_comm, mul_smul]
        · change (b' * p'.2 i) • m = p'.2 i • (b' • m); rw [mul_comm, mul_smul])
  let invR : (Idx.{u} →₀ M.Carrier) →ₗ[k] (d0Bimod k ≫ M).Carrier :=
    Finsupp.lsum k fun i => rtmulLM (d0Bimod k) M (mk0 0 (Finsupp.single i 1))
  let invF : M.Carrier × (Idx.{u} →₀ M.Carrier) →ₗ[k] (d0Bimod k ≫ M).Carrier :=
    (rtmulLM (d0Bimod k) M (mk0 1 0)).coprod invR
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun ⟨m, u⟩ => by
      have h1 : toF (rtmul (d0Bimod k) M (mk0 1 0) m) = (m, 0) :=
        Prod.ext (one_smul k m) (Finsupp.ext fun _ => zero_smul k m)
      have h2 : toF (invR u) = (0, u) := by
        refine Finsupp.induction u (by rw [map_zero, map_zero]; rfl) fun i v w _ _ ih => ?_
        rw [map_add, map_add, ih]
        have hs : toF (invR (Finsupp.single i v)) = (0, Finsupp.single i v) := by
          have hi : invR (Finsupp.single i v) =
              rtmul (d0Bimod k) M (mk0 0 (Finsupp.single i 1)) v := by
            dsimp [invR]; exact Finsupp.lsum_single _ _ i v
          refine (congrArg toF hi).trans (Prod.ext (zero_smul k v) (Finsupp.ext fun j => ?_))
          change (Finsupp.single i (1 : k) j) • v = Finsupp.single i v j
          simp [Finsupp.single_apply]
        rw [hs]; exact Prod.ext (zero_add 0) rfl
      let t1 : (d0Bimod k ≫ M).Carrier := rtmul (d0Bimod k) M (mk0 1 0) m
      have hinv : invF (m, u) = t1 + invR u := rfl
      exact (congrArg toF hinv).trans
        ((map_add toF t1 (invR u)).trans
          ((congrArg₂ (· + ·) h1 h2).trans (Prod.ext (add_zero m) (zero_add u)))))
    (relHom_ext fun p m => by
      let c : k := (show k × (Idx.{u} →₀ k) from p).1
      let f : Idx.{u} →₀ k := (show k × (Idx.{u} →₀ k) from p).2
      let tc : (d0Bimod k ≫ M).Carrier := rtmul (d0Bimod k) M (mk0 1 0) (c • m)
      change tc + invR (scaleFinsupp f m) = rtmul (d0Bimod k) M (mk0 c f) m
      have hsplit : mk0 c f = mk0 c 0 + mk0 0 f :=
        show ((c, f) : k × _) = (c + 0, 0 + f) from Prod.ext (add_zero c).symm (zero_add f).symm
      have hc_eq : tc = rtmul (d0Bimod k) M (mk0 c 0) m := by
        have hb := rtmul_bal (d0Bimod k) M (show (kObj k).Carrier from c) (mk0 1 0) m
        rw [kBimod_left_smul M c m] at hb
        exact hb.symm.trans (congrArg (fun x => rtmul (d0Bimod k) M x m)
          (show ((c * 1, c • (0 : Idx.{u} →₀ k)) : k × _) = (c, 0) from
            Prod.ext (mul_one c) (smul_zero c)))
      have hf_eq : invR (scaleFinsupp f m) = rtmul (d0Bimod k) M (mk0 0 f) m := by
        refine Finsupp.induction f (by
          change invR (scaleFinsupp 0 m) = rtmul (d0Bimod k) M 0 m
          simp only [scaleFinsupp, map_zero]
          exact (map_zero ((rtmulLM (d0Bimod k) M).flip m)).symm) fun i r w _ _ ih => ?_
        have haddS : scaleFinsupp (Finsupp.single i r + w) m =
            Finsupp.single i (r • m) + scaleFinsupp w m := by
          rw [scaleFinsupp, map_add]
          refine congrArg (· + _) (Finsupp.ext fun j => ?_)
          change (Finsupp.single i r j) • m = Finsupp.single i (r • m) j
          simp [Finsupp.single_apply]
        have hadd : mk0 0 (Finsupp.single i r + w) = mk0 0 (Finsupp.single i r) + mk0 0 w :=
          show (((0 : k), _) : k × _) = (0 + 0, _) from Prod.ext (add_zero 0).symm rfl
        have hls : invR (Finsupp.single i (r • m)) =
            rtmul (d0Bimod k) M (mk0 0 (Finsupp.single i 1)) (r • m) :=
          Finsupp.lsum_single _ _ i (r • m)
        have hb := rtmul_bal (d0Bimod k) M (show (kObj k).Carrier from r)
          (mk0 0 (Finsupp.single i 1)) m
        rw [kBimod_left_smul M r m] at hb
        have hsr : invR (Finsupp.single i (r • m)) =
            rtmul (d0Bimod k) M (mk0 0 (Finsupp.single i r)) m :=
          hls.trans (hb.symm.trans (congrArg (fun x => rtmul (d0Bimod k) M x m)
            (show ((r * 0, r • Finsupp.single i (1 : k)) : k × _) = (0, Finsupp.single i r) from
              Prod.ext (mul_zero r) (Finsupp.ext fun j => by
                change r * Finsupp.single i (1 : k) j = Finsupp.single i r j
                simp [Finsupp.single_apply]))))
        exact ((congrArg invR haddS).trans (map_add invR _ _)).trans
          ((congrArg₂ (· + ·) hsr ih).trans
            ((map_add ((rtmulLM (d0Bimod k) M).flip m) _ _).symm.trans
              (congrArg (fun x => rtmul (d0Bimod k) M x m) hadd.symm)))
      exact (congrArg₂ (· + ·) hc_eq hf_eq).trans
        ((map_add ((rtmulLM (d0Bimod k) M).flip m) (mk0 c 0) (mk0 0 f)).symm.trans
          (congrArg (fun x => rtmul (d0Bimod k) M x m) hsplit.symm)))

private lemma d0TensorEquiv_smul (M : kObj k ⟶ kObj k) (a : k × k)
    (z : (d0Bimod k ≫ M).Carrier) :
    d0TensorEquiv M (mkKK a.1 a.2 • z) =
      (a.1 • (d0TensorEquiv M z).1, a.2 • (d0TensorEquiv M z).2) :=
  relApply_eq
    ((d0TensorEquiv M).toLinearMap.comp (relLeftAct (d0Bimod k) M (mkKK a.1 a.2)))
    ((prodLeftEnd M.Carrier (Idx.{u} →₀ M.Carrier) a).comp (d0TensorEquiv M).toLinearMap)
    (fun p m =>
      let p' : k × (Idx.{u} →₀ k) := p
      Prod.ext (mul_smul a.1 p'.1 m) (Finsupp.ext fun i => mul_smul a.2 (p'.2 i) m)) z

private noncomputable def d1TensorEquiv (M : kObj k ⟶ kObj k) :
    (d1Bimod k ≫ M).Carrier ≃ₗ[k] M.Carrier × M.Carrier :=
  let mk1 (c₁ c₂ : k) : (d1Bimod k).Carrier := (c₁, c₂)
  let toF : (d1Bimod k ≫ M).Carrier →ₗ[k] M.Carrier × M.Carrier :=
    relLift (M := d1Bimod k) (N := M)
      { toFun := fun p =>
          let p' : k × k := p
          { toFun := fun m => (p'.1 • m, p'.2 • m)
            map_add' := fun m₁ m₂ => Prod.ext (smul_add p'.1 m₁ m₂) (smul_add p'.2 m₁ m₂)
            map_smul' := fun r m => Prod.ext (smul_comm p'.1 r m) (smul_comm p'.2 r m) }
        map_add' := fun p₁ p₂ => LinearMap.ext fun m => Prod.ext
          (add_smul (show k × k from p₁).1 (show k × k from p₂).1 m)
          (add_smul (show k × k from p₁).2 (show k × k from p₂).2 m)
        map_smul' := fun r p => LinearMap.ext fun m => Prod.ext
          (mul_smul r (show k × k from p).1 m) (mul_smul r (show k × k from p).2 m) }
      (fun b p m => by
        let b' : k := b; let p' : k × k := p
        rw [kBimod_left_smul M b' m]
        refine Prod.ext ?_ ?_
        · change (b' * p'.1) • m = p'.1 • (b' • m); rw [mul_comm, mul_smul]
        · change (b' * p'.2) • m = p'.2 • (b' • m); rw [mul_comm, mul_smul])
  let invF : M.Carrier × M.Carrier →ₗ[k] (d1Bimod k ≫ M).Carrier :=
    (rtmulLM (d1Bimod k) M (mk1 1 0)).coprod (rtmulLM (d1Bimod k) M (mk1 0 1))
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun ⟨m₁, m₂⟩ => by
      have h1 : toF (rtmul (d1Bimod k) M (mk1 1 0) m₁) = (m₁, 0) :=
        Prod.ext (one_smul k m₁) (zero_smul k m₁)
      have h2 : toF (rtmul (d1Bimod k) M (mk1 0 1) m₂) = (0, m₂) :=
        Prod.ext (zero_smul k m₂) (one_smul k m₂)
      exact (map_add toF (rtmul (d1Bimod k) M (mk1 1 0) m₁)
        (rtmul (d1Bimod k) M (mk1 0 1) m₂)).trans
        ((congrArg₂ (· + ·) h1 h2).trans (Prod.ext (add_zero m₁) (zero_add m₂))))
    (relHom_ext fun p m => by
      let c₁ : k := (show k × k from p).1
      let c₂ : k := (show k × k from p).2
      have hb1 := rtmul_bal (d1Bimod k) M (show (kObj k).Carrier from c₁) (mk1 1 0) m
      have hb2 := rtmul_bal (d1Bimod k) M (show (kObj k).Carrier from c₂) (mk1 0 1) m
      rw [kBimod_left_smul M c₁ m] at hb1
      rw [kBimod_left_smul M c₂ m] at hb2
      have h1 : MulOpposite.op (show (kObj k).Carrier from c₁) • mk1 1 0 = mk1 c₁ 0 :=
        show ((c₁ * 1, c₁ * 0) : k × k) = (c₁, 0) from Prod.ext (mul_one c₁) (mul_zero c₁)
      have h2 : MulOpposite.op (show (kObj k).Carrier from c₂) • mk1 0 1 = mk1 0 c₂ :=
        show ((c₂ * 0, c₂ * 1) : k × k) = (0, c₂) from Prod.ext (mul_zero c₂) (mul_one c₂)
      have hadd := (map_add ((rtmulLM (d1Bimod k) M).flip m) (mk1 c₁ 0) (mk1 0 c₂)).symm
      change rtmul (d1Bimod k) M (mk1 1 0) (c₁ • m) + rtmul (d1Bimod k) M (mk1 0 1) (c₂ • m) =
        rtmul (d1Bimod k) M (mk1 c₁ c₂) m
      rw [← hb1, ← hb2, h1, h2]
      exact hadd.trans (congrArg (fun x => rtmul (d1Bimod k) M x m)
        (show ((c₁ + 0, 0 + c₂) : k × k) = (c₁, c₂) from Prod.ext (add_zero c₁) (zero_add c₂))))

private lemma d1TensorEquiv_smul (M : kObj k ⟶ kObj k) (a : k × k)
    (z : (d1Bimod k ≫ M).Carrier) :
    d1TensorEquiv M (mkKK a.1 a.2 • z) =
      (a.1 • (d1TensorEquiv M z).1, a.2 • (d1TensorEquiv M z).2) :=
  relApply_eq
    ((d1TensorEquiv M).toLinearMap.comp (relLeftAct (d1Bimod k) M (mkKK a.1 a.2)))
    ((prodLeftEnd M.Carrier M.Carrier a).comp (d1TensorEquiv M).toLinearMap)
    (fun p m => Prod.ext
      (mul_smul a.1 (show k × k from p).1 m) (mul_smul a.2 (show k × k from p).2 m)) z

private noncomputable def extractXi2 {M : kObj k ⟶ kObj k}
    (xi : d0Bimod k ≫ M ≅ d1Bimod k ≫ M) : (Idx.{u} →₀ M.Carrier) ≃ₗ[k] M.Carrier :=
  let xiEq : (d0Bimod k ≫ M).Carrier ≃ₗ[k] (d1Bimod k ≫ M).Carrier :=
    LinearEquiv.ofLinearMap xi.hom.toLinearMap xi.inv.toLinearMap
      (congrArg Bimod2.toLinearMap xi.inv_hom_id)
      (congrArg Bimod2.toLinearMap xi.hom_inv_id)
  let e := (d0TensorEquiv M).symm.trans (xiEq.trans (d1TensorEquiv M))
  have he_smul : ∀ (a : k × k) q, e (a.1 • q.1, a.2 • q.2) = (a.1 • (e q).1, a.2 • (e q).2) := by
    intro a q
    obtain ⟨z, rfl⟩ := (d0TensorEquiv M).surjective q
    rw [← d0TensorEquiv_smul M a z]
    have happ : ∀ w, e (d0TensorEquiv M w) = d1TensorEquiv M (xi.hom.toLinearMap w) := fun w => by
      dsimp [e]; rw [LinearEquiv.symm_apply_apply]; rfl
    rw [happ, happ, xi.hom.map_smul_left (mkKK a.1 a.2) z, d1TensorEquiv_smul]
  have he_inv_smul : ∀ (a : k × k) q,
      e.symm (a.1 • q.1, a.2 • q.2) = (a.1 • (e.symm q).1, a.2 • (e.symm q).2) := by
    intro a q
    apply e.injective
    rw [e.apply_symm_apply, he_smul, e.apply_symm_apply]
  LinearEquiv.ofLinearMap
    ((LinearMap.snd k M.Carrier M.Carrier).comp
      (e.toLinearMap.comp (LinearMap.inr k M.Carrier (Idx.{u} →₀ M.Carrier))))
    ((LinearMap.snd k M.Carrier (Idx.{u} →₀ M.Carrier)).comp
      (e.symm.toLinearMap.comp (LinearMap.inr k M.Carrier M.Carrier)))
    (LinearMap.ext fun m => by
      have h1 : (e.symm (0, m)).1 = 0 := by
        have := congrArg Prod.fst (he_inv_smul (0, 1) (0, m)); simpa using this
      have hpair : ((0 : M.Carrier), (e.symm (0, m)).2) = e.symm (0, m) :=
        Prod.ext h1.symm rfl
      change (e (0, (e.symm (0, m)).2)).2 = m
      rw [hpair, e.apply_symm_apply])
    (LinearMap.ext fun u => by
      have h1 : (e (0, u)).1 = 0 := by
        have := congrArg Prod.fst (he_smul (0, 1) (0, u)); simpa using this
      have hpair : ((0 : M.Carrier), (e (0, u)).2) = e (0, u) := Prod.ext h1.symm rfl
      change (e.symm (0, (e (0, u)).2)).2 = u
      rw [hpair, e.symm_apply_apply])

private noncomputable def assembleXi {M : kObj k ⟶ kObj k}
    (xi2 : (Idx.{u} →₀ M.Carrier) ≃ₗ[k] M.Carrier) : d0Bimod k ≫ M ≅ d1Bimod k ≫ M :=
  let mid := LinearEquiv.prodCongr (LinearEquiv.refl k M.Carrier) xi2
  let tot := (d0TensorEquiv M).trans (mid.trans (d1TensorEquiv M).symm)
  { hom :=
      { toLinearMap := tot.toLinearMap
        map_smul_left := fun a z => by
          let a' : k × k := a
          apply (d1TensorEquiv M).injective
          change d1TensorEquiv M (tot (mkKK a'.1 a'.2 • z)) =
            d1TensorEquiv M (mkKK a'.1 a'.2 • tot z)
          rw [d1TensorEquiv_smul]
          dsimp [tot, mid]
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, d0TensorEquiv_smul]
          exact Prod.ext rfl (map_smul xi2 a'.2 (d0TensorEquiv M z).2)
        map_smul_right := fun b z => by
          rw [kBimod_right_smul, kBimod_right_smul]
          exact map_smul tot.toLinearMap (show k from b.unop) z }
    inv :=
      { toLinearMap := tot.symm.toLinearMap
        map_smul_left := fun a z => by
          let a' : k × k := a
          apply (d0TensorEquiv M).injective
          change d0TensorEquiv M (tot.symm (mkKK a'.1 a'.2 • z)) =
            d0TensorEquiv M (mkKK a'.1 a'.2 • tot.symm z)
          rw [d0TensorEquiv_smul]; dsimp [tot, mid]
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, d1TensorEquiv_smul]
          exact Prod.ext rfl (map_smul xi2.symm a'.2 (d1TensorEquiv M z).2)
        map_smul_right := fun b z => by
          rw [kBimod_right_smul, kBimod_right_smul]
          exact map_smul tot.symm.toLinearMap (show k from b.unop) z }
    hom_inv_id := bimod2_ext fun z => tot.symm_apply_apply z
    inv_hom_id := bimod2_ext fun z => tot.apply_symm_apply z }

private lemma extractXi2_apply {M : kObj k ⟶ kObj k} (xi : d0Bimod k ≫ M ≅ d1Bimod k ≫ M)
    (u : Idx.{u} →₀ M.Carrier) :
    extractXi2 xi u = (d1TensorEquiv M (xi.hom.toLinearMap ((d0TensorEquiv M).symm (0, u)))).2 :=
  rfl

private lemma assembleXi_d1 {M : kObj k ⟶ kObj k} (xi2 : (Idx.{u} →₀ M.Carrier) ≃ₗ[k] M.Carrier)
    (q : M.Carrier × (Idx.{u} →₀ M.Carrier)) :
    d1TensorEquiv M ((assembleXi xi2).hom.toLinearMap ((d0TensorEquiv M).symm q)) =
      (q.1, xi2 q.2) := by
  change d1TensorEquiv M ((d1TensorEquiv M).symm
    ((d0TensorEquiv M ((d0TensorEquiv M).symm q)).1,
      xi2 (d0TensorEquiv M ((d0TensorEquiv M).symm q)).2)) = (q.1, xi2 q.2)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma p1Whisker_fst {M : kObj k ⟶ kObj k} (xi : d0Bimod k ≫ M ≅ d1Bimod k ≫ M)
    (hunit : (λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d0Bimod k) M).hom ≫
      (p1Bimod k ◁ xi.hom) ≫ (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫
      (λ_ M).hom = 𝟙 M) (m : M.Carrier) :
    (d1TensorEquiv M (xi.hom.toLinearMap ((d0TensorEquiv M).symm (m, 0)))).1 = m := by
  have hm := DFunLike.congr_fun (congrArg Bimod2.toLinearMap hunit) m
  let tail := (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫ (λ_ M).hom
  have heval : ∀ z : (d1Bimod k ≫ M).Carrier,
      tail.toLinearMap (rtmul (p1Bimod k) (d1Bimod k ≫ M) (mkP1 1) z) = (d1TensorEquiv M z).1 :=
    relApply_eq
      (tail.toLinearMap.comp (rtmulLM (p1Bimod k) (d1Bimod k ≫ M) (mkP1 1)))
      ((LinearMap.fst k M.Carrier M.Carrier).comp (d1TensorEquiv M).toLinearMap)
      (fun p x => by
        let p1 : k := (show k × k from p).1
        have h : tail.toLinearMap
            (rtmul (p1Bimod k) (d1Bimod k ≫ M) (mkP1 1) (rtmul (d1Bimod k) M p x)) =
            (show (kObj k).Carrier from (1 : k) * p1) • x := rfl
        exact h.trans ((congrArg (fun r : k => (show (kObj k).Carrier from r) • x)
          (one_mul p1)).trans (kBimod_left_smul M p1 x)))
  have hhead : (((λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫
      (α_ (p1Bimod k) (d0Bimod k) M).hom).toLinearMap) m =
      rtmul (p1Bimod k) (d0Bimod k ≫ M) (mkP1 1) (rtmul (d0Bimod k) M (mkD0 1 0) m) := rfl
  have hstep : (((λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d0Bimod k) M).hom ≫
      (p1Bimod k ◁ xi.hom) ≫ tail).toLinearMap) m =
      tail.toLinearMap (rtmul (p1Bimod k) (d1Bimod k ≫ M) (mkP1 1)
        (xi.hom.toLinearMap (rtmul (d0Bimod k) M (mkD0 1 0) m))) :=
    congrArg (((p1Bimod k ◁ xi.hom) ≫ tail).toLinearMap) hhead
  have hd0s : (d0TensorEquiv M).symm (m, 0) = rtmul (d0Bimod k) M (mkD0 1 0) m := by
    change rtmul (d0Bimod k) M (mkD0 1 0) m + 0 = _; exact add_zero _
  change (((λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d0Bimod k) M).hom ≫
    (p1Bimod k ◁ xi.hom) ≫ tail).toLinearMap) m = m at hm
  rw [hstep, heval, ← hd0s] at hm
  exact hm

private lemma p1Whisker_assembleXi {M : kObj k ⟶ kObj k}
    (xi2 : (Idx.{u} →₀ M.Carrier) ≃ₗ[k] M.Carrier) :
    (p1Bimod k ◁ (assembleXi xi2).hom) =
      (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ ((p1d0Iso.hom ≫ p1d1Iso.inv) ▷ M) ≫
        (α_ (p1Bimod k) (d1Bimod k) M).hom := by
  refine bimod2_ext (relApply_eq _ _ fun c z => ?_)
  refine relApply_eq
    (((p1Bimod k ◁ (assembleXi xi2).hom).toLinearMap).comp
      (rtmulLM (p1Bimod k) (d0Bimod k ≫ M) c))
    ((((α_ (p1Bimod k) (d0Bimod k) M).inv ≫ ((p1d0Iso.hom ≫ p1d1Iso.inv) ▷ M) ≫
      (α_ (p1Bimod k) (d1Bimod k) M).hom).toLinearMap).comp
      (rtmulLM (p1Bimod k) (d0Bimod k ≫ M) c))
    (fun p m => ?_) z
  let c' : k := c
  let a : k := (show k × (Idx.{u} →₀ k) from p).1
  let f : Idx.{u} →₀ k := (show k × (Idx.{u} →₀ k) from p).2
  have hlhs : (p1Bimod k ◁ (assembleXi xi2).hom).toLinearMap
      (rtmul (p1Bimod k) (d0Bimod k ≫ M) c (rtmul (d0Bimod k) M p m)) =
      rtmul (p1Bimod k) (d1Bimod k ≫ M) c
        (rtmul (d1Bimod k) M (mkD1 1 0) (a • m) +
          rtmul (d1Bimod k) M (mkD1 0 1) (xi2 (scaleFinsupp f m))) := rfl
  have hrhs : (((α_ (p1Bimod k) (d0Bimod k) M).inv ≫ ((p1d0Iso.hom ≫ p1d1Iso.inv) ▷ M) ≫
      (α_ (p1Bimod k) (d1Bimod k) M).hom).toLinearMap)
      (rtmul (p1Bimod k) (d0Bimod k ≫ M) c (rtmul (d0Bimod k) M p m)) =
      rtmul (p1Bimod k) (d1Bimod k ≫ M) (mkP1 1) (rtmul (d1Bimod k) M (mkD1 (c' * a) 0) m) := rfl
  refine hlhs.trans ((map_add (rtmulLM (p1Bimod k) (d1Bimod k ≫ M) c)
    (rtmul (d1Bimod k) M (mkD1 1 0) (a • m))
    (rtmul (d1Bimod k) M (mkD1 0 1) (xi2 (scaleFinsupp f m)))).trans (Eq.trans ?_ hrhs.symm))
  have hkill : rtmul (p1Bimod k) (d1Bimod k ≫ M) c
      (rtmul (d1Bimod k) M (mkD1 0 1) (xi2 (scaleFinsupp f m))) = 0 := by
    set w := xi2 (scaleFinsupp f m)
    have h2 : rtmul (d1Bimod k) M (mkD1 0 1) w =
        mkKK (0 : k) 1 • rtmul (d1Bimod k) M (mkD1 0 1) w :=
      congrArg (fun x => rtmul (d1Bimod k) M x w)
        (show ((0, 1) : k × k) = ((0 : k) * 0, (1 : k) * 1) from
          Prod.ext (zero_mul (0 : k)).symm (one_mul (1 : k)).symm)
    have hbal := rtmul_bal (p1Bimod k) (d1Bimod k ≫ M) (mkKK (0 : k) 1) c
      (rtmul (d1Bimod k) M (mkD1 0 1) w)
    have hc0 : MulOpposite.op (mkKK (0 : k) 1) • c = 0 := show (0 : k) * c' = 0 from zero_mul c'
    have hz0 : rtmul (p1Bimod k) (d1Bimod k ≫ M) 0 (rtmul (d1Bimod k) M (mkD1 0 1) w) = 0 :=
      map_zero ((rtmulLM (p1Bimod k) (d1Bimod k ≫ M)).flip (rtmul (d1Bimod k) M (mkD1 0 1) w))
    rw [hc0, hz0] at hbal
    exact (congrArg (rtmul (p1Bimod k) (d1Bimod k ≫ M) c) h2).trans hbal.symm
  have hb := rtmul_bal (d1Bimod k) M (show (kObj k).Carrier from a) (mkD1 1 0) m
  rw [kBimod_left_smul M a m] at hb
  have ha : MulOpposite.op (show (kObj k).Carrier from a) • mkD1 1 0 = mkD1 a 0 :=
    show ((a * 1, a * 0) : k × k) = (a, 0) from Prod.ext (mul_one a) (mul_zero a)
  rw [ha] at hb
  have hc := rtmul_bal (p1Bimod k) (d1Bimod k ≫ M) (mkKK c' 0) (mkP1 1)
    (rtmul (d1Bimod k) M (mkD1 a 0) m)
  have hcl : MulOpposite.op (mkKK c' 0) • mkP1 1 = c := show c' * (1 : k) = c' from mul_one c'
  have hcr : mkKK c' 0 • rtmul (d1Bimod k) M (mkD1 a 0) m =
      rtmul (d1Bimod k) M (mkD1 (c' * a) 0) m :=
    congrArg (fun x => rtmul (d1Bimod k) M x m)
      (show ((c' * a, (0 : k) * 0) : k × k) = (c' * a, 0) from Prod.ext rfl (zero_mul (0 : k)))
  have hc' : rtmul (p1Bimod k) (d1Bimod k ≫ M) c (rtmul (d1Bimod k) M (mkD1 a 0) m) =
      rtmul (p1Bimod k) (d1Bimod k ≫ M) (mkP1 1) (rtmul (d1Bimod k) M (mkD1 (c' * a) 0) m) :=
    ((congrArg (fun x => rtmul (p1Bimod k) (d1Bimod k ≫ M) x _) hcl.symm).trans hc).trans
      (congrArg (rtmul (p1Bimod k) (d1Bimod k ≫ M) (mkP1 1)) hcr)
  exact ((congrArg₂ (· + ·) (congrArg (rtmul (p1Bimod k) (d1Bimod k ≫ M) c) hb.symm) hkill).trans
    (add_zero _)).trans hc'

private lemma assembleXi_extractXi2 {M : kObj k ⟶ kObj k}
    (xi : d0Bimod k ≫ M ≅ d1Bimod k ≫ M)
    (hunit : (λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d0Bimod k) M).hom ≫
      (p1Bimod k ◁ xi.hom) ≫ (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫
      (λ_ M).hom = 𝟙 M) : assembleXi (extractXi2 xi) = xi := by
  ext1; apply bimod2_ext; intro z
  apply (d1TensorEquiv M).injective
  obtain ⟨⟨m, u⟩, hmu⟩ := (d0TensorEquiv M).symm.surjective z
  subst hmu
  have hsplit : ((m, u) : M.Carrier × (Idx.{u} →₀ M.Carrier)) = (m, 0) + (0, u) := by simp
  rw [hsplit, map_add, map_add, map_add, map_add, map_add]
  congr 1
  · rw [assembleXi_d1, map_zero]
    have hfst := p1Whisker_fst xi hunit m
    have hsnd : (d1TensorEquiv M (xi.hom.toLinearMap ((d0TensorEquiv M).symm (m, 0)))).2 = 0 := by
      have h1 : mkKK (1 : k) 0 • (d0TensorEquiv M).symm (m, 0) =
          (d0TensorEquiv M).symm (m, 0) := by
        apply (d0TensorEquiv M).injective
        rw [d0TensorEquiv_smul M (1, 0)]; simp
      conv_lhs => rw [← h1, xi.hom.map_smul_left, d1TensorEquiv_smul M (1, 0)]
      simp
    exact Prod.ext hfst.symm hsnd.symm
  · rw [assembleXi_d1, extractXi2_apply]
    have hfst : (d1TensorEquiv M (xi.hom.toLinearMap ((d0TensorEquiv M).symm (0, u)))).1 = 0 := by
      have h1 : mkKK (0 : k) 1 • (d0TensorEquiv M).symm (0, u) =
          (d0TensorEquiv M).symm (0, u) := by
        apply (d0TensorEquiv M).injective
        rw [d0TensorEquiv_smul M (0, 1)]; simp
      conv_lhs => rw [← h1, xi.hom.map_smul_left, d1TensorEquiv_smul M (0, 1)]
      simp
    exact Prod.ext hfst.symm rfl

/- Section: Equivalence `WeightedCocone (badDiag k) (kObj k) ≌ InfSplit k` -/

private abbrev pt0 : Indisc.{u} 1 := ⟨0⟩
private abbrev i20 : Indisc.{u} 2 := ⟨0⟩
private abbrev i21 : Indisc.{u} 2 := ⟨1⟩
private abbrev e01 : i20.{u} ⟶ i21.{u} := PUnit.unit

private noncomputable def coconeXi (c : WeightedCocone (badDiag k) (kObj k)) :
    d0Bimod k ≫ c.F₀.obj pt0 ≅ d1Bimod k ≫ c.F₀.obj pt0 :=
  c.ψ₁₀.app pt0 ≪≫
    { hom := c.F₁.map e01
      inv := c.F₁.map PUnit.unit
      hom_inv_id := c.F₁.map_id i20 ▸ (c.F₁.map_comp _ _).symm
      inv_hom_id := c.F₁.map_id i21 ▸ (c.F₁.map_comp _ _).symm } ≪≫
    (c.ψ₁₁.app pt0).symm

private lemma coconeXi_unit (c : WeightedCocone (badDiag k) (kObj k)) :
    (λ_ (c.F₀.obj pt0)).inv ≫ (p1d0Iso.inv ▷ c.F₀.obj pt0) ≫
      (α_ (p1Bimod k) (d0Bimod k) (c.F₀.obj pt0)).hom ≫
      (p1Bimod k ◁ (coconeXi c).hom) ≫
      (α_ (p1Bimod k) (d1Bimod k) (c.F₀.obj pt0)).inv ≫
      (p1d1Iso.hom ▷ c.F₀.obj pt0) ≫ (λ_ (c.F₀.obj pt0)).hom = 𝟙 _ := by
  have hn0 := (c.coh_n₀ pt0).trans
    (congrArg ((α_ _ _ _).inv ≫ (_ ▷ _) ≫ ·)
      ((congrArg ((λ_ _).hom ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id _)))
  have hn1 := (c.coh_n₁ pt0).trans (eqToHom_refl _ rfl)
  have hnat : (p1Bimod k ◁ c.F₁.map e01) ≫ c.ψι.hom.app i21 = c.ψι.hom.app i20 :=
    (c.ψι.hom.naturality e01).trans
      ((congrArg (c.ψι.hom.app i20 ≫ ·) (c.F₀.map_id pt0)).trans (Category.comp_id _))
  let M : kObj k ⟶ kObj k := c.F₀.obj pt0
  let h₁ : d1Bimod k ≫ M ⟶ c.F₁.obj i21 := c.ψ₁₁.hom.app pt0
  let f₀ : d0Bimod k ≫ M ⟶ c.F₁.obj i20 := c.ψ₁₀.hom.app pt0
  let p₂₁ : p1Bimod k ≫ c.F₁.obj i21 ⟶ M := c.ψι.hom.app i21
  let p₂₀ : p1Bimod k ≫ c.F₁.obj i20 ⟶ M := c.ψι.hom.app i20
  have h1 : (p1Bimod k ◁ (coconeXi c).hom) ≫ (p1Bimod k ◁ h₁) ≫ p₂₁ =
      (p1Bimod k ◁ f₀) ≫ p₂₀ := by
    let f₁ : c.F₁.obj i20 ⟶ c.F₁.obj i21 := c.F₁.map e01
    let g₁ : c.F₁.obj i21 ⟶ d1Bimod k ≫ M := c.ψ₁₁.inv.app pt0
    have hcxi : (coconeXi c).hom ≫ h₁ = f₀ ≫ f₁ := by
      change ((f₀ ≫ f₁) ≫ g₁) ≫ h₁ = f₀ ≫ f₁
      rw [Category.assoc, show g₁ ≫ h₁ = 𝟙 _ from (c.ψ₁₁.app pt0).inv_hom_id, Category.comp_id]
    have hnat' : (p1Bimod k ◁ f₁) ≫ p₂₁ = p₂₀ := hnat
    rw [← Category.assoc, ← whiskerLeft_comp, hcxi, whiskerLeft_comp, Category.assoc, hnat']
  have hn1' : (p1Bimod k ◁ h₁) ≫ p₂₁ =
      (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫ (λ_ M).hom := by
    have hn1e : (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d1Bimod k) M).hom ≫
        (p1Bimod k ◁ h₁) ≫ p₂₁ = 𝟙 M := hn1
    rw [← cancel_epi (α_ (p1Bimod k) (d1Bimod k) M).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi (p1d1Iso.inv ▷ M), ← comp_whiskerRight_assoc, p1d1Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, ← cancel_epi (λ_ M).inv, Iso.inv_hom_id]
    exact hn1e
  have hn0e : (p1Bimod k ◁ (c.ψ₁₀.hom.app pt0 : d0Bimod k ≫ M ⟶ c.F₁.obj i20)) ≫
      c.ψι.hom.app i20 =
      (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (p1d0Iso.hom ▷ M) ≫ (λ_ M).hom := hn0
  have h1' : (p1Bimod k ◁ (coconeXi c).hom) ≫
      ((α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫ (λ_ M).hom) =
      (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (p1d0Iso.hom ▷ M) ≫ (λ_ M).hom :=
    (congrArg ((p1Bimod k ◁ (coconeXi c).hom) ≫ ·) hn1'.symm).trans (h1.trans hn0e)
  change (λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d0Bimod k) M).hom ≫
    ((p1Bimod k ◁ (coconeXi c).hom) ≫
      ((α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫ (λ_ M).hom)) = 𝟙 M
  rw [h1', Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, p1d0Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

private noncomputable def coconeToInf :
    WeightedCocone (badDiag k) (kObj k) ⥤ InfSplit.{u} k where
  obj c :=
    { V := (c.F₀.obj pt0).Carrier
      xi := extractXi2 (M := c.F₀.obj pt0) (coconeXi c) }
  map {c₁ c₂} α :=
    { map := (α.m₀.app pt0).toLinearMap
      comm_sig := fun n x => by
        let M₁ : kObj k ⟶ kObj k := c₁.F₀.obj pt0
        let M₂ : kObj k ⟶ kObj k := c₂.F₀.obj pt0
        let φ : M₁ ⟶ M₂ := α.m₀.app pt0
        let f₁₀ : d0Bimod k ≫ M₁ ⟶ c₁.F₁.obj i20 := c₁.ψ₁₀.hom.app pt0
        let f₂₀ : d0Bimod k ≫ M₂ ⟶ c₂.F₁.obj i20 := c₂.ψ₁₀.hom.app pt0
        let f₁₁ : d1Bimod k ≫ M₁ ⟶ c₁.F₁.obj i21 := c₁.ψ₁₁.hom.app pt0
        let f₂₁ : d1Bimod k ≫ M₂ ⟶ c₂.F₁.obj i21 := c₂.ψ₁₁.hom.app pt0
        let g₁₁ : c₁.F₁.obj i21 ⟶ d1Bimod k ≫ M₁ := c₁.ψ₁₁.inv.app pt0
        let g₂₁ : c₂.F₁.obj i21 ⟶ d1Bimod k ≫ M₂ := c₂.ψ₁₁.inv.app pt0
        let a₀ : c₁.F₁.obj i20 ⟶ c₂.F₁.obj i20 := α.m₁.app i20
        let a₁ : c₁.F₁.obj i21 ⟶ c₂.F₁.obj i21 := α.m₁.app i21
        have h0 : (d0Bimod k ◁ φ) ≫ f₂₀ = f₁₀ ≫ a₀ := α.mod_δ₁₀ pt0
        have h1 : (d1Bimod k ◁ φ) ≫ f₂₁ = f₁₁ ≫ a₁ := α.mod_δ₁₁ pt0
        have hm : c₁.F₁.map e01 ≫ a₁ = a₀ ≫ c₂.F₁.map e01 := α.m₁.naturality e01
        have hinv1 : g₁₁ ≫ f₁₁ = 𝟙 _ := (c₁.ψ₁₁.app pt0).inv_hom_id
        have hhom2 : f₂₁ ≫ g₂₁ = 𝟙 _ := (c₂.ψ₁₁.app pt0).hom_inv_id
        have h1' : g₁₁ ≫ (d1Bimod k ◁ φ) = a₁ ≫ g₂₁ :=
          calc g₁₁ ≫ (d1Bimod k ◁ φ)
              = g₁₁ ≫ ((d1Bimod k ◁ φ) ≫ (f₂₁ ≫ g₂₁)) := by rw [hhom2, Category.comp_id]
            _ = g₁₁ ≫ (((d1Bimod k ◁ φ) ≫ f₂₁) ≫ g₂₁) := by rw [Category.assoc]
            _ = g₁₁ ≫ ((f₁₁ ≫ a₁) ≫ g₂₁) := by rw [h1]
            _ = (g₁₁ ≫ f₁₁) ≫ (a₁ ≫ g₂₁) := by simp only [Category.assoc]
            _ = a₁ ≫ g₂₁ := by rw [hinv1, Category.id_comp]
        let e₁ : c₁.F₁.obj i20 ⟶ c₁.F₁.obj i21 := c₁.F₁.map e01
        let e₂ : c₂.F₁.obj i20 ⟶ c₂.F₁.obj i21 := c₂.F₁.map e01
        have hm' : e₁ ≫ a₁ = a₀ ≫ e₂ := hm
        let xi₁ : d0Bimod k ≫ M₁ ⟶ d1Bimod k ≫ M₁ := (coconeXi c₁).hom
        let xi₂ : d0Bimod k ≫ M₂ ⟶ d1Bimod k ≫ M₂ := (coconeXi c₂).hom
        have hxi : (d0Bimod k ◁ φ) ≫ xi₂ = xi₁ ≫ (d1Bimod k ◁ φ) := by
          have hc1 : xi₁ = (f₁₀ ≫ e₁) ≫ g₁₁ := rfl
          have hc2 : xi₂ = (f₂₀ ≫ e₂) ≫ g₂₁ := rfl
          rw [hc1, hc2]
          calc (d0Bimod k ◁ φ) ≫ ((f₂₀ ≫ e₂) ≫ g₂₁)
              = ((d0Bimod k ◁ φ) ≫ f₂₀) ≫ (e₂ ≫ g₂₁) := by simp only [Category.assoc]
            _ = f₁₀ ≫ ((a₀ ≫ e₂) ≫ g₂₁) := by rw [h0]; simp only [Category.assoc]
            _ = f₁₀ ≫ (e₁ ≫ (a₁ ≫ g₂₁)) := by rw [← hm']; simp only [Category.assoc]
            _ = ((f₁₀ ≫ e₁) ≫ g₁₁) ≫ (d1Bimod k ◁ φ) := by rw [← h1']; simp only [Category.assoc]
        let g : M₁.Carrier →ₗ[k] M₂.Carrier := φ.toLinearMap
        let idxN : Idx.{u} := ⟨n⟩
        have hd0 : ∀ (N : kObj k ⟶ kObj k) (y : N.Carrier),
            (d0TensorEquiv N).symm (0, Finsupp.single idxN y) =
              rtmul (d0Bimod k) N (mkD0 0 (Finsupp.single idxN 1)) y := fun N y => by
          let fL : Idx.{u} → N.Carrier →ₗ[k] RelTensor (d0Bimod k) N :=
            fun i => rtmulLM (d0Bimod k) N (mkD0 0 (Finsupp.single i 1))
          have hz : rtmul (d0Bimod k) N (mkD0 1 0) (0 : N.Carrier) = 0 :=
            map_zero (rtmulLM (d0Bimod k) N (mkD0 1 0))
          have hs : Finsupp.lsum k fL (Finsupp.single idxN y) = fL idxN y :=
            Finsupp.lsum_single k fL idxN y
          exact (congrArg₂ (· + ·) hz hs).trans (zero_add _)
        have hsnd : (d1TensorEquiv M₂
            ((d1Bimod k ◁ φ).toLinearMap
              (xi₁.toLinearMap ((d0TensorEquiv M₁).symm (0, Finsupp.single idxN x))))).2 =
            (d1TensorEquiv M₂
              (xi₂.toLinearMap ((d0TensorEquiv M₂).symm (0, Finsupp.single idxN (g x))))).2 := by
          rw [hd0 M₁ x, hd0 M₂ (g x)]
          have heq := DFunLike.congr_fun (congrArg Bimod2.toLinearMap hxi)
            (rtmul (d0Bimod k) M₁ (mkD0 0 (Finsupp.single idxN 1)) x)
          exact congrArg (fun w => (d1TensorEquiv M₂ w).2) heq.symm
        have hmap : ∀ z : (d1Bimod k ≫ M₁).Carrier,
            (d1TensorEquiv M₂ ((d1Bimod k ◁ φ).toLinearMap z)).2 =
              g (d1TensorEquiv M₁ z).2 :=
          relApply_eq
            ((LinearMap.snd k M₂.Carrier M₂.Carrier).comp
              ((d1TensorEquiv M₂).toLinearMap.comp (d1Bimod k ◁ φ).toLinearMap))
            (g.comp ((LinearMap.snd k M₁.Carrier M₁.Carrier).comp (d1TensorEquiv M₁).toLinearMap))
            (fun p m => show (show k × k from p).2 • g m = g ((show k × k from p).2 • m) from
              (map_smul g (show k × k from p).2 m).symm)
        exact (hmap _).symm.trans hsnd }
  map_id _ := InfSplitHom.ext rfl
  map_comp _ _ := InfSplitHom.ext rfl

private noncomputable abbrev constFunc (n : ℕ) {C : Type (u + 1)} [Category.{u} C] (X : C) :
    Indisc.{u} n ⥤ C where
  obj _ := X
  map _ := 𝟙 X

private noncomputable abbrev pairFunc {C : Type (u + 1)} [Category.{u} C] {X₀ X₁ : C}
    (e : X₀ ≅ X₁) : Indisc.{u} 2 ⥤ C where
  obj
    | ⟨⟨0, _⟩⟩ => X₀
    | ⟨⟨1, _⟩⟩ => X₁
  map {i j} _ :=
    match i, j with
    | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩ => 𝟙 X₀
    | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩ => e.hom
    | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩ => e.inv
    | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩ => 𝟙 X₁
  map_id
    | ⟨⟨0, _⟩⟩ => rfl
    | ⟨⟨1, _⟩⟩ => rfl
  map_comp {i j l} _ _ :=
    match i, j, l with
    | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩ => (Category.id_comp _).symm
    | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩ => (Category.id_comp _).symm
    | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩ => e.hom_inv_id.symm
    | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩ => (Category.comp_id _).symm
    | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩ => (Category.comp_id _).symm
    | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩ => e.inv_hom_id.symm
    | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩ => (Category.id_comp _).symm
    | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩ => (Category.id_comp _).symm

private noncomputable def infToCoconeObj (X : InfSplit.{u} k) :
    WeightedCocone (badDiag k) (kObj k) :=
    let M : kObj k ⟶ kObj k := vBimod X.V
    let xi : d0Bimod k ≫ M ≅ d1Bimod k ≫ M := assembleXi (M := M) X.xi
    let F0 : Indisc.{u} 1 ⥤ (kObj k ⟶ kObj k) := constFunc 1 M
    let F1 : Indisc.{u} 2 ⥤ (kkObj k ⟶ kObj k) := pairFunc xi
    let F2 : Indisc.{u} 3 ⥤ (kObj k ⟶ kObj k) := constFunc 3 M
    let pApp : ∀ i : Indisc.{u} 2, p1Bimod k ≫ F1.obj i ≅ M
      | ⟨⟨0, _⟩⟩ => (α_ (p1Bimod k) (d0Bimod k) M).symm ≪≫ whiskerRightIso p1d0Iso M ≪≫ λ_ M
      | ⟨⟨1, _⟩⟩ => (α_ (p1Bimod k) (d1Bimod k) M).symm ≪≫ whiskerRightIso p1d1Iso M ≪≫ λ_ M
    have hpNat : ∀ {i j : Indisc.{u} 2} (u : i ⟶ j),
        (p1Bimod k ◁ F1.map u) ≫ (pApp j).hom = (pApp i).hom ≫ 𝟙 M := fun {i j} _ => by
      have hwh := p1Whisker_assembleXi (M := M) X.xi
      have h01 : (p1Bimod k ◁ xi.hom) ≫
          ((α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫ (λ_ M).hom) =
          (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (p1d0Iso.hom ▷ M) ≫ (λ_ M).hom := by
        rw [hwh]; simp only [Category.assoc]
        rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Category.assoc,
          p1d1Iso.inv_hom_id, Category.comp_id]
      have h10 : (p1Bimod k ◁ xi.inv) ≫
          ((α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (p1d0Iso.hom ▷ M) ≫ (λ_ M).hom) =
          (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫ (λ_ M).hom := by
        rw [← cancel_epi (p1Bimod k ◁ xi.hom), ← whiskerLeft_comp_assoc, xi.hom_inv_id,
          whiskerLeft_id, Category.id_comp, h01]
      rw [Category.comp_id]
      rcases i with ⟨i⟩; rcases j with ⟨j⟩
      fin_cases i <;> fin_cases j
      · exact (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)
      · exact h01
      · exact h10
      · exact (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)
    { F₀ := F0
      F₁ := F1
      F₂ := F2
      ψ₁₀ := NatIso.ofComponents (fun ⟨⟨0, _⟩⟩ => Iso.refl _)
        (fun {x y} _ =>
          match x, y with
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩ =>
            ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)).trans
              (Category.id_comp _).symm)
      ψ₁₁ := NatIso.ofComponents (fun ⟨⟨0, _⟩⟩ => Iso.refl _)
        (fun {x y} _ =>
          match x, y with
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩ =>
            ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)).trans
              (Category.id_comp _).symm)
      ψι := NatIso.ofComponents pApp hpNat
      ψ₂₀ := NatIso.ofComponents pApp hpNat
      ψ₂₁ := NatIso.ofComponents pApp hpNat
      ψ₂₂ := NatIso.ofComponents pApp hpNat
      coh_σ₀₁ := fun ⟨⟨0, _⟩⟩ => by
        change (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (𝟙 _ ▷ M) ≫
          (α_ (p1Bimod k) (d0Bimod k) M).hom ≫ (p1Bimod k ◁ 𝟙 _) ≫ (pApp i20).hom =
          (p1Bimod k ◁ 𝟙 _) ≫ (pApp i20).hom
        simp [whiskerLeft_id, id_whiskerRight]
      coh_σ₀₂ := fun ⟨⟨0, _⟩⟩ => by
        change (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ ((p1d0Iso.hom ≫ p1d1Iso.inv) ▷ M) ≫
          (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ 𝟙 _) ≫ (pApp i21).hom =
          (p1Bimod k ◁ 𝟙 _) ≫ (pApp i20).hom
        dsimp [pApp, i20, i21, whiskerRightIso]
        simp only [whiskerLeft_id, Category.id_comp, comp_whiskerRight, Category.assoc]
        rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc (p1d1Iso.inv) (p1d1Iso.hom),
          p1d1Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
      coh_σ₁₂ := fun ⟨⟨0, _⟩⟩ => by
        change (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (𝟙 _ ▷ M) ≫
          (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ 𝟙 _) ≫ (pApp i21).hom =
          (p1Bimod k ◁ 𝟙 _) ≫ (pApp i21).hom
        simp [whiskerLeft_id, id_whiskerRight]
      coh_n₀ := fun ⟨⟨0, _⟩⟩ => by
        change (p1Bimod k ◁ 𝟙 _) ≫ (pApp i20).hom =
          (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (p1d0Iso.hom ▷ M) ≫ (λ_ M).hom ≫ 𝟙 M
        dsimp [pApp, i20, whiskerRightIso]
        rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
      coh_n₁ := fun ⟨⟨0, _⟩⟩ => by
        change (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d1Bimod k) M).hom ≫
          (p1Bimod k ◁ 𝟙 _) ≫ (pApp i21).hom = 𝟙 M
        dsimp [pApp, i21, whiskerRightIso]
        rw [whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
          p1d1Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id] }

private def vBimodHom {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (g : V →ₗ[k] W) : vBimod (k := k) V ⟶ vBimod (k := k) W where
  toLinearMap := g
  map_smul_left a v := map_smul g (show k from a) v
  map_smul_right b v := map_smul g (show k from b.unop) v

private lemma assembleXi_natural {X Y : InfSplit.{u} k} (f : X ⟶ Y) :
    (d0Bimod k ◁ vBimodHom f.map) ≫ (assembleXi (M := vBimod Y.V) Y.xi).hom =
      (assembleXi (M := vBimod X.V) X.xi).hom ≫ (d1Bimod k ◁ vBimodHom f.map) := by
  let MX : kObj k ⟶ kObj k := vBimod X.V
  let MY : kObj k ⟶ kObj k := vBimod Y.V
  let φ : MX ⟶ MY := vBimodHom f.map
  have hd0 : ∀ z : (d0Bimod k ≫ MX).Carrier,
      d0TensorEquiv MY ((d0Bimod k ◁ φ).toLinearMap z) =
        (f.map (d0TensorEquiv MX z).1,
          Finsupp.mapRange.linearMap f.map (d0TensorEquiv MX z).2) :=
    relApply_eq
      ((d0TensorEquiv MY).toLinearMap.comp (d0Bimod k ◁ φ).toLinearMap)
      ((LinearMap.prodMap f.map (Finsupp.mapRange.linearMap f.map)).comp
        (d0TensorEquiv MX).toLinearMap)
      (fun p v => Prod.ext
        (map_smul f.map (show k × (Idx.{u} →₀ k) from p).1 v).symm
        (Finsupp.ext fun i => (map_smul f.map ((show k × (Idx.{u} →₀ k) from p).2 i) v).symm))
  have hd1 : ∀ z : (d1Bimod k ≫ MX).Carrier,
      d1TensorEquiv MY ((d1Bimod k ◁ φ).toLinearMap z) =
        (f.map (d1TensorEquiv MX z).1, f.map (d1TensorEquiv MX z).2) :=
    relApply_eq
      ((d1TensorEquiv MY).toLinearMap.comp (d1Bimod k ◁ φ).toLinearMap)
      ((LinearMap.prodMap f.map f.map).comp (d1TensorEquiv MX).toLinearMap)
      (fun q m => Prod.ext
        (map_smul f.map (show k × k from q).1 m).symm
        (map_smul f.map (show k × k from q).2 m).symm)
  refine bimod2_ext fun z => (d1TensorEquiv MY).injective ?_
  let zL : (d0Bimod k ≫ MY).Carrier := (d0Bimod k ◁ φ).toLinearMap z
  let zR : (d1Bimod k ≫ MX).Carrier := (assembleXi (M := MX) X.xi).hom.toLinearMap z
  let qX : MX.Carrier × (Idx.{u} →₀ MX.Carrier) := d0TensorEquiv MX z
  let qY : MY.Carrier × (Idx.{u} →₀ MY.Carrier) := d0TensorEquiv MY zL
  let aY : d0Bimod k ≫ MY ⟶ d1Bimod k ≫ MY := (assembleXi (M := MY) Y.xi).hom
  let aX : d0Bimod k ≫ MX ⟶ d1Bimod k ≫ MX := (assembleXi (M := MX) X.xi).hom
  have haY : ∀ q, d1TensorEquiv MY (aY.toLinearMap ((d0TensorEquiv MY).symm q)) =
      (q.1, Y.xi q.2) := assembleXi_d1 (M := MY) Y.xi
  have haX : ∀ q, d1TensorEquiv MX (aX.toLinearMap ((d0TensorEquiv MX).symm q)) =
      (q.1, X.xi q.2) := assembleXi_d1 (M := MX) X.xi
  have hL : d1TensorEquiv MY (aY.toLinearMap zL) = (qY.1, Y.xi qY.2) :=
    (congrArg (fun w => d1TensorEquiv MY (aY.toLinearMap w))
      ((d0TensorEquiv MY).symm_apply_apply zL).symm).trans (haY qY)
  have hR : d1TensorEquiv MX zR = (qX.1, X.xi qX.2) :=
    (congrArg (fun w => d1TensorEquiv MX (aX.toLinearMap w))
      ((d0TensorEquiv MX).symm_apply_apply z).symm).trans (haX qX)
  have hq : qY = (f.map qX.1, Finsupp.mapRange.linearMap f.map qX.2) := hd0 z
  have hmid : (f.map qX.1, Y.xi (Finsupp.mapRange.linearMap f.map qX.2)) =
      (f.map qX.1, f.map (X.xi qX.2)) :=
    congrArg (Prod.mk (f.map qX.1)) (f.comm_xi qX.2).symm
  exact hL.trans ((congrArg (fun r : MY.Carrier × (Idx.{u} →₀ MY.Carrier) => (r.1, Y.xi r.2))
    hq).trans (hmid.trans
      ((congrArg (fun r : MX.Carrier × MX.Carrier => (f.map r.1, f.map r.2)) hR.symm).trans
        (hd1 zR).symm)))

private noncomputable def infToCoconeMap {X Y : InfSplit.{u} k} (f : X ⟶ Y) :
    infToCoconeObj X ⟶ infToCoconeObj Y :=
    let MX : kObj k ⟶ kObj k := vBimod X.V
    let MY : kObj k ⟶ kObj k := vBimod Y.V
    let φ : MX ⟶ MY := vBimodHom f.map
    have hxi : (d0Bimod k ◁ φ) ≫ (assembleXi (M := MY) Y.xi).hom =
        (assembleXi (M := MX) X.xi).hom ≫ (d1Bimod k ◁ φ) := assembleXi_natural f
    have hxi_inv : (d1Bimod k ◁ φ) ≫ (assembleXi (M := MY) Y.xi).inv =
        (assembleXi (M := MX) X.xi).inv ≫ (d0Bimod k ◁ φ) := by
      rw [← cancel_mono (assembleXi (M := MY) Y.xi).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, hxi, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    let m1App : ∀ i : Indisc.{u} 2,
        (pairFunc (assembleXi (M := MX) X.xi)).obj i ⟶
          (pairFunc (assembleXi (M := MY) Y.xi)).obj i
      | ⟨⟨0, _⟩⟩ => d0Bimod k ◁ φ
      | ⟨⟨1, _⟩⟩ => d1Bimod k ◁ φ
    let m1 : pairFunc (assembleXi (M := MX) X.xi) ⟶ pairFunc (assembleXi (M := MY) Y.xi) :=
      { app := m1App
        naturality := fun {i j} _ => by
          rcases i with ⟨i⟩; rcases j with ⟨j⟩
          fin_cases i <;> fin_cases j
          · exact (Category.id_comp _).trans (Category.comp_id _).symm
          · exact hxi.symm
          · exact hxi_inv.symm
          · exact (Category.id_comp _).trans (Category.comp_id _).symm }
    have hnat_p : ∀ {N : kkObj k ⟶ kObj k} (p : p1Bimod k ≫ N ≅ 𝟙 (kObj k)),
        (p1Bimod k ◁ (N ◁ φ)) ≫ ((α_ (p1Bimod k) N MY).inv ≫ (p.hom ▷ MY) ≫ (λ_ MY).hom) =
          ((α_ (p1Bimod k) N MX).inv ≫ (p.hom ▷ MX) ≫ (λ_ MX).hom) ≫ φ := fun p => by
      simp only [Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    { m₀ := { app := fun _ => φ
              naturality := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
      m₁ := m1
      m₂ := { app := fun _ => φ
              naturality := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
      mod_δ₁₀ := fun ⟨⟨0, _⟩⟩ => (Category.comp_id _).trans (Category.id_comp _).symm
      mod_δ₁₁ := fun ⟨⟨0, _⟩⟩ => (Category.comp_id _).trans (Category.id_comp _).symm
      mod_ι := fun ⟨i⟩ => by fin_cases i; exacts [hnat_p p1d0Iso, hnat_p p1d1Iso]
      mod_δ₂₀ := fun ⟨i⟩ => by fin_cases i; exacts [hnat_p p1d0Iso, hnat_p p1d1Iso]
      mod_δ₂₁ := fun ⟨i⟩ => by fin_cases i; exacts [hnat_p p1d0Iso, hnat_p p1d1Iso]
      mod_δ₂₂ := fun ⟨i⟩ => by fin_cases i; exacts [hnat_p p1d0Iso, hnat_p p1d1Iso] }

private noncomputable def infToCocone :
    InfSplit.{u} k ⥤ WeightedCocone (badDiag k) (kObj k) where
  obj := infToCoconeObj
  map := infToCoconeMap
  map_id X := by
    have hid : vBimodHom (k := k) (LinearMap.id : X.V →ₗ[k] X.V) = 𝟙 (vBimod X.V) :=
      bimod2_ext fun _ => rfl
    exact coconeHom_ext
      (NatTrans.ext (funext fun _ => hid))
      (NatTrans.ext (funext fun
        | ⟨⟨0, _⟩⟩ => (congrArg (d0Bimod k ◁ ·) hid).trans (whiskerLeft_id (d0Bimod k) _)
        | ⟨⟨1, _⟩⟩ => (congrArg (d1Bimod k ◁ ·) hid).trans (whiskerLeft_id (d1Bimod k) _)))
      (NatTrans.ext (funext fun _ => hid))
  map_comp {X Y Z} f g := by
    have hcp : vBimodHom (k := k) (g.map.comp f.map) =
        vBimodHom (k := k) f.map ≫ vBimodHom (k := k) g.map :=
      bimod2_ext fun _ => rfl
    exact coconeHom_ext
      (NatTrans.ext (funext fun _ => hcp))
      (NatTrans.ext (funext fun
        | ⟨⟨0, _⟩⟩ => (congrArg (d0Bimod k ◁ ·) hcp).trans
            (whiskerLeft_comp (d0Bimod k) (vBimodHom f.map) (vBimodHom g.map))
        | ⟨⟨1, _⟩⟩ => (congrArg (d1Bimod k ◁ ·) hcp).trans
            (whiskerLeft_comp (d1Bimod k) (vBimodHom f.map) (vBimodHom g.map))))
      (NatTrans.ext (funext fun _ => hcp))

private lemma mod_unique_from_m0 {c₁ c₂ : WeightedCocone (badDiag k) (kObj k)}
    {α β : c₁ ⟶ c₂} (h : α.m₀.app pt0 = β.m₀.app pt0) : α = β := by
  have hm0 : α.m₀ = β.m₀ := NatTrans.ext (funext fun x => by
    have hx : x = pt0 := congrArg Indisc.mk (Subsingleton.elim _ _); subst hx; exact h)
  have hm1_0 : α.m₁.app i20 = β.m₁.app i20 := by
    change α.m₁.app (weightDelta10.obj pt0) = β.m₁.app (weightDelta10.obj pt0)
    rw [← cancel_epi (c₁.ψ₁₀.hom.app pt0), ← α.mod_δ₁₀ pt0, ← β.mod_δ₁₀ pt0, h]
  have hm1_1 : α.m₁.app i21 = β.m₁.app i21 := by
    change α.m₁.app (weightDelta11.obj pt0) = β.m₁.app (weightDelta11.obj pt0)
    rw [← cancel_epi (c₁.ψ₁₁.hom.app pt0), ← α.mod_δ₁₁ pt0, ← β.mod_δ₁₁ pt0, h]
  have hm1 : α.m₁ = β.m₁ := NatTrans.ext (funext fun ⟨i⟩ => by
    fin_cases i; exacts [hm1_0, hm1_1])
  have hm2 : α.m₂ = β.m₂ := NatTrans.ext (funext fun ⟨i⟩ => by
    fin_cases i
    · change α.m₂.app (weightDelta20.obj i20) = β.m₂.app (weightDelta20.obj i20)
      rw [← cancel_epi (c₁.ψ₂₀.hom.app i20), ← α.mod_δ₂₀ i20, ← β.mod_δ₂₀ i20, hm1_0]
    · change α.m₂.app (weightDelta20.obj i21) = β.m₂.app (weightDelta20.obj i21)
      rw [← cancel_epi (c₁.ψ₂₀.hom.app i21), ← α.mod_δ₂₀ i21, ← β.mod_δ₂₀ i21, hm1_1]
    · change α.m₂.app (weightDelta21.obj i21) = β.m₂.app (weightDelta21.obj i21)
      rw [← cancel_epi (c₁.ψ₂₁.hom.app i21), ← α.mod_δ₂₁ i21, ← β.mod_δ₂₁ i21, hm1_1])
  exact coconeHom_ext hm0 hm1 hm2

private lemma invModLaw {m n : ℕ} {A B : BimodObj.{u} k} (P : A ⟶ B)
    {F₁ F₂ : Indisc.{u} m ⥤ (B ⟶ kObj k)} {G₁ G₂ : Indisc.{u} n ⥤ (A ⟶ kObj k)}
    {w : Indisc.{u} m ⥤ Indisc.{u} n} (μ : F₁ ≅ F₂) (ν : G₁ ≅ G₂)
    (ψ₁ : F₁ ⋙ precompBimod P (kObj k) ≅ w ⋙ G₁)
    (ψ₂ : F₂ ⋙ precompBimod P (kObj k) ≅ w ⋙ G₂)
    (x : Indisc.{u} m)
    (h : (P ◁ μ.hom.app x) ≫ ψ₂.hom.app x = ψ₁.hom.app x ≫ ν.hom.app (w.obj x)) :
    (P ◁ μ.inv.app x) ≫ ψ₁.hom.app x = ψ₂.hom.app x ≫ ν.inv.app (w.obj x) := by
  let p₁ : P ≫ F₁.obj x ⟶ G₁.obj (w.obj x) := ψ₁.hom.app x
  let p₂ : P ≫ F₂.obj x ⟶ G₂.obj (w.obj x) := ψ₂.hom.app x
  let nh : G₁.obj (w.obj x) ⟶ G₂.obj (w.obj x) := ν.hom.app (w.obj x)
  let ni : G₂.obj (w.obj x) ⟶ G₁.obj (w.obj x) := ν.inv.app (w.obj x)
  have h' : (P ◁ μ.hom.app x) ≫ p₂ = p₁ ≫ nh := h
  have hni : ni ≫ nh = 𝟙 _ := (ν.app (w.obj x)).inv_hom_id
  have hnh : nh ≫ ni = 𝟙 _ := (ν.app (w.obj x)).hom_inv_id
  have hmi : μ.inv.app x ≫ μ.hom.app x = 𝟙 _ := (μ.app x).inv_hom_id
  have _ := hni
  calc (P ◁ μ.inv.app x) ≫ p₁
      = (P ◁ μ.inv.app x) ≫ p₁ ≫ (nh ≫ ni) := by rw [hnh, Category.comp_id]
    _ = (P ◁ μ.inv.app x) ≫ ((p₁ ≫ nh) ≫ ni) := by rw [Category.assoc]
    _ = ((P ◁ μ.inv.app x) ≫ (P ◁ μ.hom.app x)) ≫ (p₂ ≫ ni) := by
        rw [← h']; simp only [Category.assoc]
    _ = p₂ ≫ ni := by rw [← whiskerLeft_comp, hmi, whiskerLeft_id, Category.id_comp]

private def vBimodSelfIso (M : kObj k ⟶ kObj k) : vBimod (k := k) M.Carrier ≅ M where
  hom :=
    { toLinearMap := LinearMap.id
      map_smul_left := fun a m => (kBimod_left_smul M a m).symm
      map_smul_right := fun b m => (kBimod_right_smul M b m).symm }
  inv :=
    { toLinearMap := LinearMap.id
      map_smul_left := fun a m => kBimod_left_smul M a m
      map_smul_right := fun b m => kBimod_right_smul M b m }
  hom_inv_id := bimod2_ext fun _ => rfl
  inv_hom_id := bimod2_ext fun _ => rfl

private lemma assembleXi_vBimodSelf (M : kObj k ⟶ kObj k)
    (xiM : (Idx.{u} →₀ M.Carrier) ≃ₗ[k] M.Carrier) :
    (d0Bimod k ◁ (vBimodSelfIso M).hom) ≫ (assembleXi (M := M) xiM).hom =
      (assembleXi (M := vBimod M.Carrier) xiM).hom ≫ (d1Bimod k ◁ (vBimodSelfIso M).hom) := by
  let V : kObj k ⟶ kObj k := vBimod M.Carrier
  let e0h : V ⟶ M := (vBimodSelfIso M).hom
  let xiV : (Idx.{u} →₀ V.Carrier) ≃ₗ[k] V.Carrier := xiM
  let aM : d0Bimod k ≫ M ⟶ d1Bimod k ≫ M := (assembleXi (M := M) xiM).hom
  let aV : d0Bimod k ≫ V ⟶ d1Bimod k ≫ V := (assembleXi (M := V) xiV).hom
  have haM : ∀ q, d1TensorEquiv M (aM.toLinearMap ((d0TensorEquiv M).symm q)) = (q.1, xiM q.2) :=
    assembleXi_d1 (M := M) xiM
  have haV : ∀ q, d1TensorEquiv V (aV.toLinearMap ((d0TensorEquiv V).symm q)) = (q.1, xiV q.2) :=
    assembleXi_d1 (M := V) xiV
  have hd0 : ∀ z : (d0Bimod k ≫ V).Carrier, d0TensorEquiv M ((d0Bimod k ◁ e0h).toLinearMap z) =
      d0TensorEquiv V z :=
    relApply_eq ((d0TensorEquiv M).toLinearMap.comp (d0Bimod k ◁ e0h).toLinearMap)
      (d0TensorEquiv V).toLinearMap (fun p v =>
        let q : k × (Idx.{u} →₀ k) := p
        show (q.1 • v, scaleFinsupp q.2 v) = (q.1 • v, scaleFinsupp q.2 v) from rfl)
  have hd1 : ∀ z : (d1Bimod k ≫ V).Carrier, d1TensorEquiv M ((d1Bimod k ◁ e0h).toLinearMap z) =
      d1TensorEquiv V z :=
    relApply_eq ((d1TensorEquiv M).toLinearMap.comp (d1Bimod k ◁ e0h).toLinearMap)
      (d1TensorEquiv V).toLinearMap (fun p v =>
        let q : k × k := p
        show (q.1 • v, q.2 • v) = (q.1 • v, q.2 • v) from rfl)
  have hpt : ∀ z : (d0Bimod k ≫ V).Carrier,
      aM.toLinearMap ((d0Bimod k ◁ e0h).toLinearMap z) =
        (d1Bimod k ◁ e0h).toLinearMap (aV.toLinearMap z) := fun z => by
    apply (d1TensorEquiv M).injective
    let zL : (d0Bimod k ≫ M).Carrier := (d0Bimod k ◁ e0h).toLinearMap z
    let zR : (d1Bimod k ≫ V).Carrier := aV.toLinearMap z
    have hL : d1TensorEquiv M (aM.toLinearMap zL) =
        ((d0TensorEquiv M zL).1, xiM (d0TensorEquiv M zL).2) :=
      (congrArg (fun w => d1TensorEquiv M (aM.toLinearMap w))
        ((d0TensorEquiv M).symm_apply_apply zL).symm).trans (haM _)
    have hR : d1TensorEquiv V zR = ((d0TensorEquiv V z).1, xiV (d0TensorEquiv V z).2) :=
      (congrArg (fun w => d1TensorEquiv V (aV.toLinearMap w))
        ((d0TensorEquiv V).symm_apply_apply z).symm).trans (haV _)
    have h1 : d1TensorEquiv M (aM.toLinearMap zL) =
        ((d0TensorEquiv V z).1, xiV (d0TensorEquiv V z).2) :=
      hL.trans (congrArg (fun r : M.Carrier × (Idx.{u} →₀ M.Carrier) => (r.1, xiM r.2)) (hd0 z))
    have h2 : d1TensorEquiv M ((d1Bimod k ◁ e0h).toLinearMap zR) =
        ((d0TensorEquiv V z).1, xiV (d0TensorEquiv V z).2) :=
      (hd1 zR).trans hR
    exact h1.trans h2.symm
  exact bimod2_ext hpt

private noncomputable def coconeUnitIso (c : WeightedCocone (badDiag k) (kObj k)) :
    infToCocone.obj (coconeToInf.obj c) ≅ c :=
  let M : kObj k ⟶ kObj k := c.F₀.obj pt0
  let V : kObj k ⟶ kObj k := vBimod M.Carrier
  let e0 : V ≅ M := vBimodSelfIso M
  let xiV : (Idx.{u} →₀ V.Carrier) ≃ₗ[k] V.Carrier := extractXi2 (M := M) (coconeXi c)
  have hxi_eq : assembleXi (M := M) (extractXi2 (M := M) (coconeXi c)) = coconeXi c :=
    assembleXi_extractXi2 (coconeXi c) (coconeXi_unit c)
  have hxi_e0 : (d0Bimod k ◁ e0.hom) ≫ (coconeXi c).hom =
      (assembleXi (M := V) xiV).hom ≫ (d1Bimod k ◁ e0.hom) :=
    (congrArg (fun t : d0Bimod k ≫ M ≅ d1Bimod k ≫ M => (d0Bimod k ◁ e0.hom) ≫ t.hom)
      hxi_eq.symm).trans (assembleXi_vBimodSelf M (extractXi2 (M := M) (coconeXi c)))
  let p10 : d0Bimod k ≫ M ⟶ c.F₁.obj i20 := c.ψ₁₀.hom.app pt0
  let p11 : d1Bimod k ≫ M ⟶ c.F₁.obj i21 := c.ψ₁₁.hom.app pt0
  let q11 : c.F₁.obj i21 ⟶ d1Bimod k ≫ M := c.ψ₁₁.inv.app pt0
  let f01 : c.F₁.obj i20 ⟶ c.F₁.obj i21 := c.F₁.map e01
  let f10 : c.F₁.obj i21 ⟶ c.F₁.obj i20 := c.F₁.map (PUnit.unit : i21 ⟶ i20)
  let pi0 : p1Bimod k ≫ c.F₁.obj i20 ⟶ M := c.ψι.hom.app i20
  let pi1 : p1Bimod k ≫ c.F₁.obj i21 ⟶ M := c.ψι.hom.app i21
  let r0 : Indisc.{u} 3 := ⟨0⟩
  let r1 : Indisc.{u} 3 := ⟨1⟩
  let r2 : Indisc.{u} 3 := ⟨2⟩
  let p20_0 : p1Bimod k ≫ c.F₁.obj i20 ⟶ c.F₂.obj r0 := c.ψ₂₀.hom.app i20
  let p20_1 : p1Bimod k ≫ c.F₁.obj i21 ⟶ c.F₂.obj r1 := c.ψ₂₀.hom.app i21
  let p21_0 : p1Bimod k ≫ c.F₁.obj i20 ⟶ c.F₂.obj r0 := c.ψ₂₁.hom.app i20
  let p21_1 : p1Bimod k ≫ c.F₁.obj i21 ⟶ c.F₂.obj r2 := c.ψ₂₁.hom.app i21
  let p22_0 : p1Bimod k ≫ c.F₁.obj i20 ⟶ c.F₂.obj r1 := c.ψ₂₂.hom.app i20
  let p22_1 : p1Bimod k ≫ c.F₁.obj i21 ⟶ c.F₂.obj r2 := c.ψ₂₂.hom.app i21
  have hqp11 : q11 ≫ p11 = 𝟙 _ := (c.ψ₁₁.app pt0).inv_hom_id
  have hcxi_p11 : (coconeXi c).hom ≫ p11 = p10 ≫ f01 := by
    have hc : (coconeXi c).hom = (p10 ≫ f01) ≫ q11 := rfl
    rw [hc, Category.assoc, hqp11, Category.comp_id]
  let m0Iso : (infToCocone.obj (coconeToInf.obj c)).F₀ ≅ c.F₀ :=
    NatIso.ofComponents
      (fun ⟨⟨0, _⟩⟩ => e0)
      (fun {x y} u => by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        fin_cases x; fin_cases y
        have hu : u = 𝟙 pt0 := rfl
        change 𝟙 V ≫ e0.hom = e0.hom ≫ c.F₀.map u
        rw [hu, c.F₀.map_id, Category.id_comp, Category.comp_id])
  let m1App : (i : Indisc.{u} 2) →
      (infToCocone.obj (coconeToInf.obj c)).F₁.obj i ≅ c.F₁.obj i := fun
    | ⟨⟨0, _⟩⟩ => whiskerLeftIso (d0Bimod k) e0 ≪≫ c.ψ₁₀.app pt0
    | ⟨⟨1, _⟩⟩ => whiskerLeftIso (d1Bimod k) e0 ≪≫ c.ψ₁₁.app pt0
  let m1Iso : (infToCocone.obj (coconeToInf.obj c)).F₁ ≅ c.F₁ :=
    NatIso.ofComponents m1App
      (fun {i j} _ => by
        have h01 : (d0Bimod k ◁ e0.hom) ≫ (p10 ≫ f01) =
            (assembleXi (M := V) xiV).hom ≫ ((d1Bimod k ◁ e0.hom) ≫ p11) := by
          rw [← hcxi_p11, ← Category.assoc, hxi_e0, Category.assoc]
        have h10 : (d1Bimod k ◁ e0.hom) ≫ (p11 ≫ f10) =
            (assembleXi (M := V) xiV).inv ≫ ((d0Bimod k ◁ e0.hom) ≫ p10) := by
          have hcomp : f01 ≫ f10 = 𝟙 _ := (c.F₁.map_comp _ _).symm.trans (c.F₁.map_id i20)
          rw [← cancel_epi (assembleXi (M := V) xiV).hom, Iso.hom_inv_id_assoc]
          calc (assembleXi (M := V) xiV).hom ≫ ((d1Bimod k ◁ e0.hom) ≫ (p11 ≫ f10))
              = ((assembleXi (M := V) xiV).hom ≫ ((d1Bimod k ◁ e0.hom) ≫ p11)) ≫ f10 := by
                  simp only [Category.assoc]
            _ = (d0Bimod k ◁ e0.hom) ≫ (p10 ≫ (f01 ≫ f10)) := by
                  rw [← h01]; simp only [Category.assoc]
            _ = (d0Bimod k ◁ e0.hom) ≫ p10 := by rw [hcomp, Category.comp_id]
        rcases i with ⟨i⟩; rcases j with ⟨j⟩
        fin_cases i <;> fin_cases j
        · exact (Category.id_comp _).trans
            ((congrArg (_ ≫ ·) (c.F₁.map_id i20)).trans (Category.comp_id _)).symm
        · exact h01.symm
        · exact h10.symm
        · exact (Category.id_comp _).trans
            ((congrArg (_ ≫ ·) (c.F₁.map_id i21)).trans (Category.comp_id _)).symm)
  let m2Comp : (r : Indisc.{u} 3) → V ≅ c.F₂.obj r := fun
    | ⟨⟨0, _⟩⟩ =>
      e0 ≪≫ (λ_ M).symm ≪≫ whiskerRightIso p1d0Iso.symm M ≪≫ α_ (p1Bimod k) (d0Bimod k) M ≪≫
        whiskerLeftIso (p1Bimod k) (c.ψ₁₀.app pt0) ≪≫ c.ψ₂₀.app i20
    | ⟨⟨1, _⟩⟩ =>
      e0 ≪≫ (λ_ M).symm ≪≫ whiskerRightIso p1d1Iso.symm M ≪≫ α_ (p1Bimod k) (d1Bimod k) M ≪≫
        whiskerLeftIso (p1Bimod k) (c.ψ₁₁.app pt0) ≪≫ c.ψ₂₀.app i21
    | ⟨⟨2, _⟩⟩ =>
      e0 ≪≫ (λ_ M).symm ≪≫ whiskerRightIso p1d1Iso.symm M ≪≫ α_ (p1Bimod k) (d1Bimod k) M ≪≫
        whiskerLeftIso (p1Bimod k) (c.ψ₁₁.app pt0) ≪≫ c.ψ₂₁.app i21
  have hstep1 : (p1Bimod k ◁ p10) ≫ (p1Bimod k ◁ f01) =
      (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ ((p1d0Iso.hom ≫ p1d1Iso.inv) ▷ M) ≫
        (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ p11) := by
    have hwh : (p1Bimod k ◁ (coconeXi c).hom) =
        (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ ((p1d0Iso.hom ≫ p1d1Iso.inv) ▷ M) ≫
          (α_ (p1Bimod k) (d1Bimod k) M).hom := by
      rw [← hxi_eq]; exact p1Whisker_assembleXi _
    rw [← whiskerLeft_comp, ← hcxi_p11, whiskerLeft_comp, hwh]
    simp only [Category.assoc]
  have heq01 : (m2Comp r0).hom ≫ c.F₂.map (PUnit.unit : r0 ⟶ r1) = (m2Comp r1).hom := by
    let g01 : c.F₂.obj r0 ⟶ c.F₂.obj r1 := c.F₂.map (PUnit.unit : r0 ⟶ r1)
    have hnat : (p1Bimod k ◁ f01) ≫ p20_1 = p20_0 ≫ g01 := c.ψ₂₀.hom.naturality e01
    change (e0.hom ≫ (λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d0Bimod k) M).hom ≫
        (p1Bimod k ◁ p10) ≫ p20_0) ≫ g01 =
      e0.hom ≫ (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d1Bimod k) M).hom ≫
        (p1Bimod k ◁ p11) ≫ p20_1
    simp only [Category.assoc]
    rw [← hnat, ← Category.assoc (p1Bimod k ◁ p10), hstep1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
    rw [← comp_whiskerRight_assoc p1d0Iso.inv p1d0Iso.hom, p1d0Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  have hs01 : (p1Bimod k ◁ p10) ≫ p20_0 = (p1Bimod k ◁ p10) ≫ p21_0 := by
    have h : (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (𝟙 _ ▷ M) ≫
        (α_ (p1Bimod k) (d0Bimod k) M).hom ≫ (p1Bimod k ◁ p10) ≫ p20_0 =
        (p1Bimod k ◁ p10) ≫ p21_0 := c.coh_σ₀₁ pt0
    rwa [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc] at h
  have heq02 : (m2Comp r0).hom ≫ c.F₂.map (PUnit.unit : r0 ⟶ r2) = (m2Comp r2).hom := by
    let g02 : c.F₂.obj r0 ⟶ c.F₂.obj r2 := c.F₂.map (PUnit.unit : r0 ⟶ r2)
    have hnat : (p1Bimod k ◁ f01) ≫ p21_1 = p21_0 ≫ g02 := c.ψ₂₁.hom.naturality e01
    change (e0.hom ≫ (λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d0Bimod k) M).hom ≫
        (p1Bimod k ◁ p10) ≫ p20_0) ≫ g02 =
      e0.hom ≫ (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d1Bimod k) M).hom ≫
        (p1Bimod k ◁ p11) ≫ p21_1
    simp only [Category.assoc]
    rw [← Category.assoc (p1Bimod k ◁ p10), hs01, Category.assoc, ← hnat,
      ← Category.assoc (p1Bimod k ◁ p10), hstep1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
    rw [← comp_whiskerRight_assoc p1d0Iso.inv p1d0Iso.hom, p1d0Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  let m2Iso : (infToCocone.obj (coconeToInf.obj c)).F₂ ≅ c.F₂ :=
    NatIso.ofComponents m2Comp (fun {x y} u => by
      have hfrom0 : ∀ r : Indisc.{u} 3,
          (m2Comp r0).hom ≫ c.F₂.map (PUnit.unit : r0 ⟶ r) = (m2Comp r).hom := by
        rintro ⟨r⟩; fin_cases r
        · change (m2Comp r0).hom ≫ c.F₂.map (𝟙 r0) = (m2Comp r0).hom
          rw [c.F₂.map_id, Category.comp_id]
        · exact heq01
        · exact heq02
      change 𝟙 V ≫ (m2Comp y).hom = (m2Comp x).hom ≫ c.F₂.map u
      have hpu : @CategoryStruct.comp (Indisc.{u} 3) _ r0 x y PUnit.unit u = PUnit.unit := rfl
      rw [Category.id_comp, ← hfrom0 x, Category.assoc, ← c.F₂.map_comp, hpu, hfrom0 y])
  have hnat_e0 : ∀ {N : kkObj k ⟶ kObj k} (p : p1Bimod k ≫ N ≅ 𝟙 (kObj k)),
      (p1Bimod k ◁ (N ◁ e0.hom)) ≫ ((α_ (p1Bimod k) N M).inv ≫ (p.hom ▷ M) ≫ (λ_ M).hom) =
        ((α_ (p1Bimod k) N V).inv ≫ (p.hom ▷ V) ≫ (λ_ V).hom) ≫ e0.hom := fun p => by
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have hmod_ι : ∀ i : Indisc.{u} 2,
      (p1Bimod k ◁ m1Iso.hom.app i) ≫ c.ψι.hom.app i =
        (infToCocone.obj (coconeToInf.obj c)).ψι.hom.app i ≫
          m0Iso.hom.app (weightIota.obj i) := by
    rintro ⟨i⟩; fin_cases i
    · have hn0 : (p1Bimod k ◁ p10) ≫ pi0 =
          (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ (p1d0Iso.hom ▷ M) ≫ (λ_ M).hom :=
        (c.coh_n₀ pt0).trans (congrArg ((α_ _ _ _).inv ≫ (_ ▷ _) ≫ ·)
          ((congrArg ((λ_ _).hom ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id _)))
      change (p1Bimod k ◁ ((d0Bimod k ◁ e0.hom) ≫ p10)) ≫ pi0 =
        ((α_ (p1Bimod k) (d0Bimod k) V).inv ≫ (p1d0Iso.hom ▷ V) ≫ (λ_ V).hom) ≫ e0.hom
      rw [whiskerLeft_comp, Category.assoc, hn0]; exact hnat_e0 p1d0Iso
    · have hn1 : (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫ (α_ (p1Bimod k) (d1Bimod k) M).hom ≫
          (p1Bimod k ◁ p11) ≫ pi1 = 𝟙 M :=
        (c.coh_n₁ pt0).trans (eqToHom_refl _ rfl)
      have hn1' : (p1Bimod k ◁ p11) ≫ pi1 =
          (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (p1d1Iso.hom ▷ M) ≫ (λ_ M).hom := by
        rw [← cancel_epi (α_ (p1Bimod k) (d1Bimod k) M).hom, Iso.hom_inv_id_assoc,
          ← cancel_epi (p1d1Iso.inv ▷ M), ← comp_whiskerRight_assoc, p1d1Iso.inv_hom_id,
          id_whiskerRight, Category.id_comp, ← cancel_epi (λ_ M).inv, Iso.inv_hom_id]
        exact hn1
      change (p1Bimod k ◁ ((d1Bimod k ◁ e0.hom) ≫ p11)) ≫ pi1 =
        ((α_ (p1Bimod k) (d1Bimod k) V).inv ≫ (p1d1Iso.hom ▷ V) ≫ (λ_ V).hom) ≫ e0.hom
      rw [whiskerLeft_comp, Category.assoc, hn1']; exact hnat_e0 p1d1Iso
  have hcancel_p : ∀ {N : kkObj k ⟶ kObj k} (p : p1Bimod k ≫ N ≅ 𝟙 (kObj k))
      {Z : kObj k ⟶ kObj k} (g : p1Bimod k ≫ (N ≫ M) ⟶ Z),
      (p1Bimod k ◁ (N ◁ e0.hom)) ≫ g =
        ((α_ (p1Bimod k) N V).inv ≫ (p.hom ▷ V) ≫ (λ_ V).hom) ≫
          (e0.hom ≫ (λ_ M).inv ≫ (p.inv ▷ M) ≫ (α_ (p1Bimod k) N M).hom ≫ g) := by
    intro N p Z g
    have hinv : ((α_ (p1Bimod k) N M).inv ≫ (p.hom ▷ M) ≫ (λ_ M).hom) ≫
        ((λ_ M).inv ≫ (p.inv ▷ M) ≫ (α_ (p1Bimod k) N M).hom ≫ g) = g := by
      simp only [Category.assoc]
      rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, p.hom_inv_id, id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id_assoc]
    rw [← Category.assoc _ e0.hom, ← hnat_e0 p, Category.assoc, hinv]
  let homMod : infToCocone.obj (coconeToInf.obj c) ⟶ c :=
    { m₀ := m0Iso.hom
      m₁ := m1Iso.hom
      m₂ := m2Iso.hom
      mod_δ₁₀ := fun ⟨⟨0, _⟩⟩ => (Category.id_comp _).symm
      mod_δ₁₁ := fun ⟨⟨0, _⟩⟩ => (Category.id_comp _).symm
      mod_ι := hmod_ι
      mod_δ₂₀ := fun ⟨i⟩ => by
        fin_cases i
        · change (p1Bimod k ◁ ((d0Bimod k ◁ e0.hom) ≫ p10)) ≫ p20_0 =
            ((α_ (p1Bimod k) (d0Bimod k) V).inv ≫ (p1d0Iso.hom ▷ V) ≫ (λ_ V).hom) ≫
              (e0.hom ≫ (λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫
                (α_ (p1Bimod k) (d0Bimod k) M).hom ≫ (p1Bimod k ◁ p10) ≫ p20_0)
          rw [whiskerLeft_comp, Category.assoc]; exact hcancel_p p1d0Iso _
        · change (p1Bimod k ◁ ((d1Bimod k ◁ e0.hom) ≫ p11)) ≫ p20_1 =
            ((α_ (p1Bimod k) (d1Bimod k) V).inv ≫ (p1d1Iso.hom ▷ V) ≫ (λ_ V).hom) ≫
              (e0.hom ≫ (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫
                (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ p11) ≫ p20_1)
          rw [whiskerLeft_comp, Category.assoc]; exact hcancel_p p1d1Iso _
      mod_δ₂₁ := fun ⟨i⟩ => by
        fin_cases i
        · change (p1Bimod k ◁ ((d0Bimod k ◁ e0.hom) ≫ p10)) ≫ p21_0 =
            ((α_ (p1Bimod k) (d0Bimod k) V).inv ≫ (p1d0Iso.hom ▷ V) ≫ (λ_ V).hom) ≫
              (e0.hom ≫ (λ_ M).inv ≫ (p1d0Iso.inv ▷ M) ≫
                (α_ (p1Bimod k) (d0Bimod k) M).hom ≫ (p1Bimod k ◁ p10) ≫ p20_0)
          rw [whiskerLeft_comp, Category.assoc, ← hs01]; exact hcancel_p p1d0Iso _
        · change (p1Bimod k ◁ ((d1Bimod k ◁ e0.hom) ≫ p11)) ≫ p21_1 =
            ((α_ (p1Bimod k) (d1Bimod k) V).inv ≫ (p1d1Iso.hom ▷ V) ≫ (λ_ V).hom) ≫
              (e0.hom ≫ (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫
                (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ p11) ≫ p21_1)
          rw [whiskerLeft_comp, Category.assoc]; exact hcancel_p p1d1Iso _
      mod_δ₂₂ := fun ⟨i⟩ => by
        fin_cases i
        · have hs02 : (α_ (p1Bimod k) (d0Bimod k) M).inv ≫ ((p1d0Iso.hom ≫ p1d1Iso.inv) ▷ M) ≫
              (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ p11) ≫ p20_1 =
              (p1Bimod k ◁ p10) ≫ p22_0 := c.coh_σ₀₂ pt0
          change (p1Bimod k ◁ ((d0Bimod k ◁ e0.hom) ≫ p10)) ≫ p22_0 =
            ((α_ (p1Bimod k) (d0Bimod k) V).inv ≫ (p1d0Iso.hom ▷ V) ≫ (λ_ V).hom) ≫
              (e0.hom ≫ (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫
                (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ p11) ≫ p20_1)
          rw [whiskerLeft_comp, Category.assoc, ← hs02, hcancel_p p1d0Iso]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
          rw [← comp_whiskerRight_assoc p1d0Iso.inv p1d0Iso.hom, p1d0Iso.inv_hom_id,
            id_whiskerRight, Category.id_comp]
        · have hs12 : (p1Bimod k ◁ p11) ≫ p21_1 = (p1Bimod k ◁ p11) ≫ p22_1 := by
            have h : (α_ (p1Bimod k) (d1Bimod k) M).inv ≫ (𝟙 _ ▷ M) ≫
                (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ p11) ≫ p21_1 =
                (p1Bimod k ◁ p11) ≫ p22_1 := c.coh_σ₁₂ pt0
            rwa [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc] at h
          change (p1Bimod k ◁ ((d1Bimod k ◁ e0.hom) ≫ p11)) ≫ p22_1 =
            ((α_ (p1Bimod k) (d1Bimod k) V).inv ≫ (p1d1Iso.hom ▷ V) ≫ (λ_ V).hom) ≫
              (e0.hom ≫ (λ_ M).inv ≫ (p1d1Iso.inv ▷ M) ≫
                (α_ (p1Bimod k) (d1Bimod k) M).hom ≫ (p1Bimod k ◁ p11) ≫ p21_1)
          rw [whiskerLeft_comp, Category.assoc, ← hs12]; exact hcancel_p p1d1Iso _ }
  let invMod : c ⟶ infToCocone.obj (coconeToInf.obj c) :=
    { m₀ := m0Iso.inv
      m₁ := m1Iso.inv
      m₂ := m2Iso.inv
      mod_δ₁₀ := fun x => invModLaw _ m0Iso m1Iso _ _ x (homMod.mod_δ₁₀ x)
      mod_δ₁₁ := fun x => invModLaw _ m0Iso m1Iso _ _ x (homMod.mod_δ₁₁ x)
      mod_ι := fun x => invModLaw _ m1Iso m0Iso _ _ x (homMod.mod_ι x)
      mod_δ₂₀ := fun x => invModLaw _ m1Iso m2Iso _ _ x (homMod.mod_δ₂₀ x)
      mod_δ₂₁ := fun x => invModLaw _ m1Iso m2Iso _ _ x (homMod.mod_δ₂₁ x)
      mod_δ₂₂ := fun x => invModLaw _ m1Iso m2Iso _ _ x (homMod.mod_δ₂₂ x) }
  { hom := homMod
    inv := invMod
    hom_inv_id := coconeHom_ext m0Iso.hom_inv_id m1Iso.hom_inv_id m2Iso.hom_inv_id
    inv_hom_id := coconeHom_ext m0Iso.inv_hom_id m1Iso.inv_hom_id m2Iso.inv_hom_id }

private noncomputable def coconeEquivInf :
    WeightedCocone (badDiag k) (kObj k) ≌ InfSplit.{u} k :=
  have hsig : ∀ (X : InfSplit.{u} k) (n : ℕ) (x : X.V),
      (coconeToInf.obj (infToCocone.obj X)).sig n x = X.sig n x := fun X n x => by
    let MX : kObj k ⟶ kObj k := vBimod X.V
    let xiX : (Idx.{u} →₀ MX.Carrier) ≃ₗ[k] MX.Carrier := X.xi
    have hck : coconeXi (infToCocone.obj X) = assembleXi (M := MX) xiX := by
      ext1
      change (𝟙 _ ≫ (assembleXi (M := MX) xiX).hom) ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.comp_id]
    let u : Idx.{u} →₀ MX.Carrier := Finsupp.single ⟨n⟩ x
    have h1 : extractXi2 (M := MX) (coconeXi (infToCocone.obj X)) u = xiX u := by
      rw [hck, extractXi2_apply, assembleXi_d1]
    exact h1
  { functor := coconeToInf
    inverse := infToCocone
    unitIso := NatIso.ofComponents (fun c => (coconeUnitIso c).symm) (fun _ =>
      mod_unique_from_m0 (bimod2_ext fun _ => rfl))
    counitIso := NatIso.ofComponents
      (fun X =>
        { hom := ⟨LinearMap.id, fun n x => hsig X n x⟩
          inv := ⟨LinearMap.id, fun n x => (hsig X n x).symm⟩
          hom_inv_id := InfSplitHom.ext rfl
          inv_hom_id := InfSplitHom.ext rfl })
      (fun _ => InfSplitHom.ext rfl)
    functor_unitIso_comp := fun _ => InfSplitHom.ext (LinearMap.ext fun _ => rfl) }

/- Section: Equivalence `ModuleCat Q.Carrier ≌ (Q ⟶ kObj k)` and main disproof -/

private def modToBimodKObj (Q : BimodObj.{u} k) (N : ModuleCat.{u} Q.Carrier) : Q ⟶ kObj k :=
  let mk : Module k N := Module.compHom N (algebraMap k Q.Carrier)
  let mr : Module (kObj k).Carrierᵐᵒᵖ N :=
    Module.compHom N
      { toFun := fun b => algebraMap k Q.Carrier (show k from b.unop)
        map_one' := map_one (algebraMap k Q.Carrier)
        map_mul' := fun b₁ b₂ => by
          let r₁ : k := b₁.unop; let r₂ : k := b₂.unop
          change algebraMap k Q.Carrier (r₂ * r₁) =
            algebraMap k Q.Carrier r₁ * algebraMap k Q.Carrier r₂
          rw [mul_comm, map_mul]
        map_zero' := map_zero (algebraMap k Q.Carrier)
        map_add' := fun b₁ b₂ =>
          map_add (algebraMap k Q.Carrier) (show k from b₁.unop) (show k from b₂.unop) }
  { Carrier := N
    instModuleK := mk
    instModuleRight := mr
    instTowerLeft :=
      letI := mk
      ⟨fun r a v => show (r • a) • v = algebraMap k Q.Carrier r • (a • v) by
        rw [Algebra.smul_def, mul_smul]⟩
    instTowerRight :=
      letI := mk; letI := mr
      ⟨fun r b v => by
        let rb : k := b.unop
        change algebraMap k Q.Carrier (r * rb) • v =
          algebraMap k Q.Carrier r • (algebraMap k Q.Carrier rb • v)
        rw [map_mul, mul_smul]⟩
    instSMulComm :=
      letI := mr
      ⟨fun a b v => by
        let rb : k := b.unop
        change a • (algebraMap k Q.Carrier rb • v) = algebraMap k Q.Carrier rb • (a • v)
        rw [← mul_smul, ← mul_smul, Algebra.commutes rb a]⟩ }

private def modToBimodK (Q : BimodObj.{u} k) :
    ModuleCat.{u} Q.Carrier ⥤ (Q ⟶ kObj k) where
  obj := modToBimodKObj Q
  map {N₁ N₂} f :=
    { toLinearMap :=
        { toFun := fun v : (modToBimodKObj Q N₁).Carrier =>
            show (modToBimodKObj Q N₂).Carrier from f.hom v
          map_add' := fun u v => map_add f.hom u v
          map_smul' := fun r v => f.hom.map_smul (algebraMap k Q.Carrier r) v }
      map_smul_left := fun a v => f.hom.map_smul a v
      map_smul_right := fun b v => f.hom.map_smul (algebraMap k Q.Carrier (show k from b.unop)) v }
  map_id _ := bimod2_ext fun _ => rfl
  map_comp _ _ := bimod2_ext fun _ => rfl

private def bimodKToMod (Q : BimodObj.{u} k) :
    (Q ⟶ kObj k) ⥤ ModuleCat.{u} Q.Carrier where
  obj M := ModuleCat.of Q.Carrier M.Carrier
  map φ := ModuleCat.ofHom
    { toFun := φ.toLinearMap
      map_add' := map_add φ.toLinearMap
      map_smul' := φ.map_smul_left }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def modEquivBimodK (Q : BimodObj.{u} k) :
    ModuleCat.{u} Q.Carrier ≌ (Q ⟶ kObj k) where
  functor := modToBimodK Q
  inverse := bimodKToMod Q
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun M =>
      { hom :=
          { toLinearMap :=
              { toFun := fun m => show M.Carrier from m
                map_add' := fun _ _ => rfl
                map_smul' := fun r m => algebraMap_smul Q.Carrier r (show M.Carrier from m) }
            map_smul_left := fun _ _ => rfl
            map_smul_right := fun b m =>
              (algebraMap_smul Q.Carrier (show k from b.unop) (show M.Carrier from m)).trans
                (kBimod_right_smul M b (show M.Carrier from m)).symm }
        inv :=
          { toLinearMap :=
              { toFun := fun m => show (modToBimodKObj Q (ModuleCat.of Q.Carrier M.Carrier)).Carrier
                  from m
                map_add' := fun _ _ => rfl
                map_smul' := fun r m => (algebraMap_smul Q.Carrier r m).symm }
            map_smul_left := fun _ _ => rfl
            map_smul_right := fun b m =>
              (kBimod_right_smul M b m).trans
                (algebraMap_smul Q.Carrier (show k from b.unop) m).symm }
        hom_inv_id := bimod2_ext fun _ => rfl
        inv_hom_id := bimod2_ext fun _ => rfl })
    (fun _ => bimod2_ext fun _ => rfl)
  functor_unitIso_comp := fun _ => bimod2_ext fun _ => rfl

private theorem not_hasCodescentObjects (h : HasCodescentObjects.{u} k) : False := by
  obtain ⟨Q, c, hc⟩ := h (badDiag k)
  have : (coconePostcomp (badDiag k) c (kObj k)).IsEquivalence := hc (kObj k)
  let e1 : ModuleCat.{u} Q.Carrier ≌ (Q ⟶ kObj k) := modEquivBimodK (k := k) Q
  let e2 : WeightedCocone (badDiag k) (kObj k) ≌ InfSplit.{u} k := coconeEquivInf (k := k)
  let Psi : ModuleCat.{u} Q.Carrier ⥤ InfSplit.{u} k :=
    e1.functor ⋙ coconePostcomp (badDiag k) c (kObj k) ⋙ e2.functor
  have : Psi.IsEquivalence := inferInstance
  exact no_moduleCat_equiv Psi

end InfSplitSection

end Mo377215Proof

/-- The Morita bicategory `Bimod k` of algebras, bimodules, and bimodule homomorphisms over a
field `k` does not have all codescent objects (indeed, it fails over every field `k`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377215.main) := fun h =>
  Mo377215Proof.not_hasCodescentObjects (h (ULift ℚ))
