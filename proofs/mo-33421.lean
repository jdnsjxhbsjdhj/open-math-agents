import OMAStatements.S_mo_33421
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open CategoryTheory Polynomial
open OMA.S_mo_33421

namespace MO33421Proof

universe u v

/-! ### Section 1: Koszul signs and general `ℤ/2ℤ`-graded dg module constructions -/

lemma zmod2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_add_self (i : ZMod 2) : i + i = 0 := by
  rcases zmod2_cases i with rfl | rfl <;> rfl

lemma zmod2_add_one_add_one (i : ZMod 2) : i + 1 + 1 = i := by
  rcases zmod2_cases i with rfl | rfl <;> rfl

lemma zmod2_sub_eq_add (i j : ZMod 2) : i - j = i + j := by
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;> rfl

lemma koszulSign_zero : koszulSign 0 = 1 := rfl

lemma koszulSign_one : koszulSign 1 = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : ℤ) else -1) = -1
  rw [if_neg one_ne_zero]

lemma koszulSign_mul_self (i : ZMod 2) : koszulSign i * koszulSign i = 1 := by
  rcases zmod2_cases i with rfl | rfl
  · simp [koszulSign_zero]
  · simp [koszulSign_one]

lemma koszulSign_add (i j : ZMod 2) :
    koszulSign (i + j) = koszulSign i * koszulSign j := by
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [koszulSign_zero, koszulSign_one, zmod2_add_self]

lemma koszulSign_add_one (i : ZMod 2) : koszulSign (i + 1) = -koszulSign i := by
  rw [koszulSign_add, koszulSign_one, mul_neg_one]

lemma koszulPairSign_zero_left (j : ZMod 2) : koszulPairSign 0 j = 1 := by
  simp [koszulPairSign]

lemma koszulPairSign_zero_right (i : ZMod 2) : koszulPairSign i 0 = 1 := by
  simp [koszulPairSign]

lemma koszulPairSign_one_one : koszulPairSign 1 1 = -1 := by
  change (if (1 : ZMod 2) = 0 ∨ (1 : ZMod 2) = 0 then (1 : ℤ) else -1) = -1
  simp [one_ne_zero]

lemma koszulPairSign_one_left (j : ZMod 2) : koszulPairSign 1 j = koszulSign j := by
  rcases zmod2_cases j with rfl | rfl
  · rw [koszulPairSign_zero_right, koszulSign_zero]
  · rw [koszulPairSign_one_one, koszulSign_one]

lemma koszulPairSign_one_right (i : ZMod 2) : koszulPairSign i 1 = koszulSign i := by
  rcases zmod2_cases i with rfl | rfl
  · rw [koszulPairSign_zero_left, koszulSign_zero]
  · rw [koszulPairSign_one_one, koszulSign_one]

lemma zsmul_act {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (z : ℤ) (r : R) (m : M) :
    (z • r) • m = z • (r • m) := by
  rw [← Int.cast_smul_eq_zsmul R z r, smul_assoc, Int.cast_smul_eq_zsmul]

lemma isInternal_zmod2 {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] [Module k M]
    (part : ZMod 2 → Submodule k M)
    (hspan : ∀ m : M, ∃ m₀ ∈ part 0, ∃ m₁ ∈ part 1, m₀ + m₁ = m)
    (hdisj : ∀ m : M, m ∈ part 0 → m ∈ part 1 → m = 0) :
    DirectSum.IsInternal part := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff_inf_le]
    intro x ⟨hxi, hxsup⟩
    have hle : (⨆ (j : ZMod 2) (_ : j ≠ i), part j) ≤ part (i + 1) := by
      refine iSup₂_le fun j hji => ?_
      have hj : j = i + 1 := by
        rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
        · exact False.elim (hji rfl)
        · rfl
        · rfl
        · exact False.elim (hji rfl)
      rw [hj]
    have hxi1 : x ∈ part (i + 1) := hle hxsup
    rcases zmod2_cases i with rfl | rfl
    · exact hdisj x hxi hxi1
    · exact hdisj x hxi1 hxi
  · rw [eq_top_iff]
    intro m _
    rcases hspan m with ⟨m₀, hm₀, m₁, hm₁, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hm₀)
      (Submodule.mem_iSup_of_mem 1 hm₁)

lemma decomp_zmod2 {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] [Module k M]
    {part : ZMod 2 → Submodule k M} (hint : DirectSum.IsInternal part) (m : M) :
    ∃ m₀ ∈ part 0, ∃ m₁ ∈ part 1, m = m₀ + m₁ := by
  obtain ⟨df, rfl⟩ := hint.surjective m
  refine ⟨(df 0 : M), (df 0).2, (df 1 : M), (df 1).2, ?_⟩
  classical
  induction df using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rcases zmod2_cases i with rfl | rfl
    · have h1 : (DirectSum.of (fun j => part j) 0 x) 1 = 0 :=
        DFinsupp.single_eq_of_ne one_ne_zero
      simp [DirectSum.coeAddMonoidHom_of, h1]
    · have h0 : (DirectSum.of (fun j => part j) 1 x) 0 = 0 :=
        DFinsupp.single_eq_of_ne zero_ne_one
      simp [DirectSum.coeAddMonoidHom_of, h0]
  | add x y hx hy =>
    rw [map_add, hx, hy]
    simp only [DirectSum.add_apply, Submodule.coe_add]
    abel

lemma disjoint_zmod2 {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] [Module k M]
    {part : ZMod 2 → Submodule k M} (hint : DirectSum.IsInternal part)
    {m : M} (h0 : m ∈ part 0) (h1 : m ∈ part 1) : m = 0 := by
  have hind := hint.submodule_iSupIndep
  have hle : part 1 ≤ ⨆ (j : ZMod 2) (_ : j ≠ 0), part j :=
    le_iSup₂_of_le 1 one_ne_zero le_rfl
  exact Disjoint.le_bot (hind 0) ⟨h0, hle h1⟩

/-- The `k`-linear degree involution `a₀ + a₁ ↦ a₀ - a₁` of a `ℤ/2ℤ`-graded dg `k`-algebra. -/
noncomputable def gradeInv {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k) :
    R.Carrier →ₗ[k] R.Carrier :=
  (DirectSum.toModule k (ZMod 2) R.Carrier
    (fun i => koszulSign i • (R.part i).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap R.part) R.isInternal).symm.toLinearMap

lemma gradeInv_of_mem {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k)
    {i : ZMod 2} {r : R.Carrier} (hr : r ∈ R.part i) :
    gradeInv R r = koszulSign i • r := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap R.part) R.isInternal
  have he : e.symm r = DirectSum.lof k (ZMod 2) (fun j => R.part j) i ⟨r, hr⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of R.part i ⟨r, hr⟩).symm
  change DirectSum.toModule k (ZMod 2) R.Carrier
    (fun j => koszulSign j • (R.part j).subtype) (e.symm r) = koszulSign i • r
  rw [he, DirectSum.toModule_lof]
  simp

lemma gradeInv_one {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k) :
    gradeInv R 1 = 1 := by
  rw [gradeInv_of_mem R R.one_mem, koszulSign_zero, one_zsmul]

lemma gradeInv_mul {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k)
    (a b : R.Carrier) : gradeInv R (a * b) = gradeInv R a * gradeInv R b := by
  rcases decomp_zmod2 R.isInternal a with ⟨a₀, ha₀, a₁, ha₁, rfl⟩
  rcases decomp_zmod2 R.isInternal b with ⟨b₀, hb₀, b₁, hb₁, rfl⟩
  have hhom : ∀ {i j : ZMod 2} {x y : R.Carrier}, x ∈ R.part i → y ∈ R.part j →
      gradeInv R (x * y) = gradeInv R x * gradeInv R y := by
    intro i j x y hx hy
    rw [gradeInv_of_mem R (R.mul_mem hx hy), gradeInv_of_mem R hx, gradeInv_of_mem R hy]
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
      simp [koszulSign, zmod2_add_self]
  simp only [add_mul, mul_add, map_add,
    hhom ha₀ hb₀, hhom ha₀ hb₁, hhom ha₁ hb₀, hhom ha₁ hb₁]

lemma gradeInv_mem {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k)
    {i : ZMod 2} {r : R.Carrier} (hr : r ∈ R.part i) :
    gradeInv R r ∈ R.part i := by
  rw [gradeInv_of_mem R hr]
  rcases zmod2_cases i with rfl | rfl <;> simp [koszulSign, hr]

/-- Wrapper type for the shifted dg `R`-module `M[1]`. -/
structure ShiftCarrier (α : Type v) where
  val : α

section ShiftAndCone

variable {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}

noncomputable def shiftMod (M : Z2DGModule.{u, v, v} R) : Z2DGModule.{u, v, v} R :=
  letI : AddCommGroup (ShiftCarrier M.Carrier) :=
    { add := fun x y => ⟨x.val + y.val⟩
      zero := ⟨0⟩
      neg := fun x => ⟨-x.val⟩
      sub := fun x y => ⟨x.val - y.val⟩
      nsmul := fun n x => ⟨n • x.val⟩
      zsmul := fun z x => ⟨z • x.val⟩
      add_assoc := fun _ _ _ => congrArg ShiftCarrier.mk (add_assoc _ _ _)
      zero_add := fun _ => congrArg ShiftCarrier.mk (zero_add _)
      add_zero := fun _ => congrArg ShiftCarrier.mk (add_zero _)
      neg_add_cancel := fun _ => congrArg ShiftCarrier.mk (neg_add_cancel _)
      add_comm := fun _ _ => congrArg ShiftCarrier.mk (add_comm _ _)
      sub_eq_add_neg := fun _ _ => congrArg ShiftCarrier.mk (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => congrArg ShiftCarrier.mk (zero_nsmul _)
      nsmul_succ := fun n x => congrArg ShiftCarrier.mk (succ_nsmul x.val n)
      zsmul_zero' := fun _ => congrArg ShiftCarrier.mk (zero_zsmul _)
      zsmul_succ' := fun n x => congrArg ShiftCarrier.mk (SubNegMonoid.zsmul_succ' n x.val)
      zsmul_neg' := fun n x => congrArg ShiftCarrier.mk (SubNegMonoid.zsmul_neg' n x.val) }
  letI : Module k (ShiftCarrier M.Carrier) :=
    { smul := fun c x => ⟨c • x.val⟩
      one_smul := fun _ => congrArg ShiftCarrier.mk (one_smul _ _)
      mul_smul := fun _ _ _ => congrArg ShiftCarrier.mk (mul_smul _ _ _)
      smul_zero := fun _ => congrArg ShiftCarrier.mk (smul_zero _)
      smul_add := fun _ _ _ => congrArg ShiftCarrier.mk (smul_add _ _ _)
      add_smul := fun _ _ _ => congrArg ShiftCarrier.mk (add_smul _ _ _)
      zero_smul := fun _ => congrArg ShiftCarrier.mk (zero_smul _ _) }
  letI : Module R.Carrier (ShiftCarrier M.Carrier) :=
    { smul := fun r x => ⟨gradeInv R r • x.val⟩
      one_smul := fun x => congrArg ShiftCarrier.mk
        (by change gradeInv R 1 • x.val = x.val; rw [gradeInv_one, one_smul])
      mul_smul := fun a b x => congrArg ShiftCarrier.mk
        (by change gradeInv R (a * b) • x.val = gradeInv R a • (gradeInv R b • x.val)
            rw [gradeInv_mul, mul_smul])
      smul_zero := fun r => congrArg ShiftCarrier.mk (smul_zero (gradeInv R r))
      smul_add := fun r x y => congrArg ShiftCarrier.mk (smul_add (gradeInv R r) x.val y.val)
      add_smul := fun a b x => congrArg ShiftCarrier.mk
        (by change gradeInv R (a + b) • x.val = gradeInv R a • x.val + gradeInv R b • x.val
            rw [map_add, add_smul])
      zero_smul := fun x => congrArg ShiftCarrier.mk
        (by change gradeInv R 0 • x.val = 0; rw [map_zero, zero_smul]) }
  letI : IsScalarTower k R.Carrier (ShiftCarrier M.Carrier) :=
    ⟨fun c r x => congrArg ShiftCarrier.mk
      (by change gradeInv R (c • r) • x.val = c • (gradeInv R r • x.val)
          rw [map_smul, smul_assoc])⟩
  let partS : ZMod 2 → Submodule k (ShiftCarrier M.Carrier) := fun i =>
    { carrier := {x | x.val ∈ M.part (i + 1)}
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun c _ ha => Submodule.smul_mem _ c ha }
  { Carrier := ShiftCarrier M.Carrier
    part := partS
    isInternal := isInternal_zmod2 partS
      (fun x => by
        rcases decomp_zmod2 M.isInternal x.val with ⟨m₀, hm₀, m₁, hm₁, hx⟩
        refine ⟨⟨m₁⟩, hm₁, ⟨m₀⟩, hm₀, congrArg ShiftCarrier.mk ?_⟩
        rw [add_comm, ← hx])
      (fun x h0 h1 => congrArg ShiftCarrier.mk (disjoint_zmod2 M.isInternal h1 h0))
    smul_mem := fun {i j r m} hr hm => by
      change gradeInv R r • m.val ∈ M.part (i + j + 1)
      rw [add_assoc]
      exact M.smul_mem (gradeInv_mem R hr) hm
    d :=
      { toFun := fun x => ⟨-M.d x.val⟩
        map_add' := fun x y => congrArg ShiftCarrier.mk
          (by change -M.d (x.val + y.val) = -M.d x.val + -M.d y.val; rw [map_add, neg_add])
        map_smul' := fun c x => congrArg ShiftCarrier.mk
          (by change -M.d (c • x.val) = c • -M.d x.val; rw [map_smul, smul_neg]) }
    d_mem := fun hm => Submodule.neg_mem _ (M.d_mem hm)
    d_sq := fun x => congrArg ShiftCarrier.mk
      (by change -M.d (-M.d x.val) = 0; rw [map_neg, M.d_sq, neg_zero, neg_zero])
    d_smul := fun {i r} x hr => congrArg ShiftCarrier.mk (by
      change -M.d (gradeInv R r • x.val) =
        gradeInv R (R.d r) • x.val + koszulSign i • (gradeInv R r • (-M.d x.val))
      rw [gradeInv_of_mem R hr, gradeInv_of_mem R (R.d_mem hr)]
      rcases zmod2_cases i with rfl | rfl
      · rw [zero_add, koszulSign_zero, koszulSign_one, one_zsmul, one_zsmul, neg_one_zsmul,
          M.d_smul x.val hr, koszulSign_zero, one_zsmul, neg_add, neg_smul, smul_neg]
      · rw [zmod2_add_self, koszulSign_one, koszulSign_zero, neg_one_zsmul, one_zsmul,
          neg_smul, map_neg, neg_neg, M.d_smul x.val hr, koszulSign_one, neg_one_zsmul,
          neg_one_zsmul, neg_smul, neg_neg, smul_neg]) }

noncomputable def shiftLin (M : Z2DGModule.{u, v, v} R) :
    M.Carrier ≃ₗ[k] (shiftMod M).Carrier where
  toFun m := ⟨m⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

lemma isShift_shiftMod (M : Z2DGModule.{u, v, v} R) :
    IsShiftDGMod M (shiftMod M) (shiftLin M) where
  part_iff _ _ := Iff.rfl
  d_eq _ := rfl
  smul_eq {i r} m hr := congrArg ShiftCarrier.mk (by
    change gradeInv R r • m = koszulSign i • (r • m)
    rw [gradeInv_of_mem R hr, zsmul_act])

lemma isPerfect_shift {M : Z2DGModule.{u, v, v} R} (hM : IsPerfectDGModule R M) :
    IsPerfectDGModule R (shiftMod M) :=
  IsPerfectObj.shift (shiftLin M) (isShift_shiftMod M) hM

/-- Wrapper type for the mapping cone `Cone(f) = M[1] ⊕ N`. -/
structure ConeCarrier (α β : Type v) where
  fst : α
  snd : β

lemma ConeCarrier.ext {α β : Type v} {x y : ConeCarrier α β}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

noncomputable def coneMod {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N) :
    Z2DGModule.{u, v, v} R :=
  letI : AddCommGroup (ConeCarrier M.Carrier N.Carrier) :=
    { add := fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩
      zero := ⟨0, 0⟩
      neg := fun x => ⟨-x.fst, -x.snd⟩
      sub := fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩
      nsmul := fun n x => ⟨n • x.fst, n • x.snd⟩
      zsmul := fun z x => ⟨z • x.fst, z • x.snd⟩
      add_assoc := fun _ _ _ => ConeCarrier.ext (add_assoc _ _ _) (add_assoc _ _ _)
      zero_add := fun _ => ConeCarrier.ext (zero_add _) (zero_add _)
      add_zero := fun _ => ConeCarrier.ext (add_zero _) (add_zero _)
      neg_add_cancel := fun _ => ConeCarrier.ext (neg_add_cancel _) (neg_add_cancel _)
      add_comm := fun _ _ => ConeCarrier.ext (add_comm _ _) (add_comm _ _)
      sub_eq_add_neg := fun _ _ => ConeCarrier.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => ConeCarrier.ext (zero_nsmul _) (zero_nsmul _)
      nsmul_succ := fun _ _ => ConeCarrier.ext (succ_nsmul _ _) (succ_nsmul _ _)
      zsmul_zero' := fun _ => ConeCarrier.ext (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' := fun _ _ =>
        ConeCarrier.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' := fun _ _ =>
        ConeCarrier.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _) }
  letI : Module k (ConeCarrier M.Carrier N.Carrier) :=
    { smul := fun c x => ⟨c • x.fst, c • x.snd⟩
      one_smul := fun _ => ConeCarrier.ext (one_smul _ _) (one_smul _ _)
      mul_smul := fun _ _ _ => ConeCarrier.ext (mul_smul _ _ _) (mul_smul _ _ _)
      smul_zero := fun _ => ConeCarrier.ext (smul_zero _) (smul_zero _)
      smul_add := fun _ _ _ => ConeCarrier.ext (smul_add _ _ _) (smul_add _ _ _)
      add_smul := fun _ _ _ => ConeCarrier.ext (add_smul _ _ _) (add_smul _ _ _)
      zero_smul := fun _ => ConeCarrier.ext (zero_smul _ _) (zero_smul _ _) }
  letI : Module R.Carrier (ConeCarrier M.Carrier N.Carrier) :=
    { smul := fun r x => ⟨gradeInv R r • x.fst, r • x.snd⟩
      one_smul := fun x => ConeCarrier.ext
        (by change gradeInv R 1 • x.fst = x.fst; rw [gradeInv_one, one_smul]) (one_smul _ x.snd)
      mul_smul := fun a b x => ConeCarrier.ext
        (by change gradeInv R (a * b) • x.fst = gradeInv R a • (gradeInv R b • x.fst)
            rw [gradeInv_mul, mul_smul]) (mul_smul a b x.snd)
      smul_zero := fun r => ConeCarrier.ext (smul_zero (gradeInv R r)) (smul_zero r)
      smul_add := fun r x y =>
        ConeCarrier.ext (smul_add (gradeInv R r) x.fst y.fst) (smul_add r x.snd y.snd)
      add_smul := fun a b x => ConeCarrier.ext
        (by change gradeInv R (a + b) • x.fst = gradeInv R a • x.fst + gradeInv R b • x.fst
            rw [map_add, add_smul]) (add_smul a b x.snd)
      zero_smul := fun x => ConeCarrier.ext
        (by change gradeInv R 0 • x.fst = 0; rw [map_zero, zero_smul]) (zero_smul _ x.snd) }
  letI : IsScalarTower k R.Carrier (ConeCarrier M.Carrier N.Carrier) :=
    ⟨fun c r x => ConeCarrier.ext
      (by change gradeInv R (c • r) • x.fst = c • (gradeInv R r • x.fst)
          rw [map_smul, smul_assoc]) (smul_assoc c r x.snd)⟩
  let partC : ZMod 2 → Submodule k (ConeCarrier M.Carrier N.Carrier) := fun i =>
    { carrier := {x | x.fst ∈ M.part (i + 1) ∧ x.snd ∈ N.part i}
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      smul_mem' := fun c _ ha =>
        ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩ }
  { Carrier := ConeCarrier M.Carrier N.Carrier
    part := partC
    isInternal := isInternal_zmod2 partC
      (fun x => by
        rcases decomp_zmod2 M.isInternal x.fst with ⟨m₀, hm₀, m₁, hm₁, hmx⟩
        rcases decomp_zmod2 N.isInternal x.snd with ⟨n₀, hn₀, n₁, hn₁, hnx⟩
        refine ⟨⟨m₁, n₀⟩, ⟨hm₁, hn₀⟩, ⟨m₀, n₁⟩, ⟨hm₀, hn₁⟩, ?_⟩
        cases x
        change ConeCarrier.mk (m₁ + m₀) (n₀ + n₁) = _
        rw [add_comm m₁ m₀, ← hmx, ← hnx])
      (fun x h0 h1 => ConeCarrier.ext (disjoint_zmod2 M.isInternal h1.1 h0.1)
        (disjoint_zmod2 N.isInternal h0.2 h1.2))
    smul_mem := fun {i j r x} hr hx => by
      refine ⟨?_, N.smul_mem hr hx.2⟩
      change gradeInv R r • x.fst ∈ M.part (i + j + 1)
      rw [add_assoc]
      exact M.smul_mem (gradeInv_mem R hr) hx.1
    d :=
      { toFun := fun x => ⟨-M.d x.fst, f.toLinearMap x.fst + N.d x.snd⟩
        map_add' := fun x y => ConeCarrier.ext
          (by change -M.d (x.fst + y.fst) = -M.d x.fst + -M.d y.fst; rw [map_add]; abel)
          (by change f.toLinearMap (x.fst + y.fst) + N.d (x.snd + y.snd) =
                (f.toLinearMap x.fst + N.d x.snd) + (f.toLinearMap y.fst + N.d y.snd)
              rw [map_add, map_add]; abel)
        map_smul' := fun c x => ConeCarrier.ext
          (by change -M.d (c • x.fst) = c • -M.d x.fst; rw [map_smul, smul_neg])
          (by change f.toLinearMap (c • x.fst) + N.d (c • x.snd) =
                c • (f.toLinearMap x.fst + N.d x.snd)
              have hfc : f.toLinearMap (c • x.fst) = c • f.toLinearMap x.fst := by
                rw [← algebraMap_smul R.Carrier c x.fst, f.toLinearMap.map_smul,
                  algebraMap_smul R.Carrier]
              rw [hfc, map_smul, smul_add]) }
    d_mem := fun hx =>
      ⟨Submodule.neg_mem _ (M.d_mem hx.1),
        Submodule.add_mem _ (f.map_mem hx.1) (N.d_mem hx.2)⟩
    d_sq := fun x => ConeCarrier.ext
      (by change -M.d (-M.d x.fst) = 0; rw [map_neg, M.d_sq, neg_zero, neg_zero])
      (by change f.toLinearMap (-M.d x.fst) + N.d (f.toLinearMap x.fst + N.d x.snd) = 0
          rw [map_neg, f.comm_d, map_add, N.d_sq, add_zero, neg_add_cancel])
    d_smul := fun {i r} x hr => ConeCarrier.ext
      (by change -M.d (gradeInv R r • x.fst) =
            gradeInv R (R.d r) • x.fst + koszulSign i • (gradeInv R r • (-M.d x.fst))
          rw [gradeInv_of_mem R hr, gradeInv_of_mem R (R.d_mem hr)]
          rcases zmod2_cases i with rfl | rfl
          · rw [zero_add, koszulSign_zero, koszulSign_one, one_zsmul, one_zsmul, neg_one_zsmul,
              M.d_smul x.fst hr, koszulSign_zero, one_zsmul, neg_add, neg_smul, smul_neg]
          · rw [zmod2_add_self, koszulSign_one, koszulSign_zero, neg_one_zsmul, one_zsmul,
              neg_smul, map_neg, neg_neg, M.d_smul x.fst hr, koszulSign_one, neg_one_zsmul,
              neg_one_zsmul, neg_smul, neg_neg, smul_neg])
      (by change f.toLinearMap (gradeInv R r • x.fst) + N.d (r • x.snd) =
            R.d r • x.snd + koszulSign i • (r • (f.toLinearMap x.fst + N.d x.snd))
          rw [gradeInv_of_mem R hr]
          rcases zmod2_cases i with rfl | rfl
          · simp [koszulSign_zero, N.d_smul x.snd hr]; abel
          · simp [koszulSign_one, N.d_smul x.snd hr]; abel) }

noncomputable def coneLin {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N) :
    (M.Carrier × N.Carrier) ≃ₗ[k] (coneMod f).Carrier where
  toFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (x.fst, x.snd)
  left_inv _ := rfl
  right_inv _ := rfl

lemma isCone_coneMod {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N) :
    IsConeDGMod f (coneMod f) (coneLin f) where
  part_iff _ _ := Iff.rfl
  d_eq _ := rfl
  smul_eq {i r} p hr := by
    change ConeCarrier.mk (gradeInv R r • p.1) (r • p.2) =
      ConeCarrier.mk (koszulSign i • (r • p.1)) (r • p.2)
    congr 1
    rw [gradeInv_of_mem R hr]
    rcases zmod2_cases i with rfl | rfl <;> simp [koszulSign]

lemma isPerfect_cone {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N)
    (hM : IsPerfectDGModule R M) (hN : IsPerfectDGModule R N) :
    IsPerfectDGModule R (coneMod f) :=
  IsPerfectObj.cone f (coneLin f) (isCone_coneMod f) hM hN

lemma isPerfect_of_qiso_to {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N)
    (hf : IsQuasiIso f) (hM : IsPerfectDGModule R M) :
    IsPerfectDGModule R N := by
  have : IsIso ((quasiIso R).Q.map f) :=
    Localization.inverts (quasiIso R).Q (quasiIso R) f hf
  exact IsPerfectObj.of_iso ⟨asIso ((quasiIso R).Q.map f)⟩ hM

lemma isPerfect_of_qiso_from {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N)
    (hf : IsQuasiIso f) (hN : IsPerfectDGModule R N) :
    IsPerfectDGModule R M := by
  have : IsIso ((quasiIso R).Q.map f) :=
    Localization.inverts (quasiIso R).Q (quasiIso R) f hf
  exact IsPerfectObj.of_iso ⟨(asIso ((quasiIso R).Q.map f)).symm⟩ hN

lemma isQuasiIso_of_bijective {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N)
    (hbij : Function.Bijective f.toLinearMap)
    (hmem : ∀ (i : ZMod 2) (m : M.Carrier), f.toLinearMap m ∈ N.part i → m ∈ M.part i) :
    IsQuasiIso f := by
  refine ⟨fun i y hy hdy => ?_, fun i x _ _ ⟨b, hb, hfb⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := hbij.2 y
    refine ⟨x, hmem i x hy, hbij.1 ?_, 0, Submodule.zero_mem _, by simp⟩
    rw [f.comm_d, hdy, map_zero]
  · obtain ⟨a, rfl⟩ := hbij.2 b
    refine ⟨a, hmem (i - 1) a hb, hbij.1 ?_⟩
    rw [hfb, f.comm_d]

/-- The zero dg `R`-module on `PUnit`. -/
def zeroMod (R : Z2DGAlgebra.{u, v} k) : Z2DGModule.{u, v, v} R where
  Carrier := PUnit.{v + 1}
  part := fun _ => ⊤
  isInternal := isInternal_zmod2 (fun _ => ⊤)
    (fun _ => ⟨PUnit.unit, trivial, PUnit.unit, trivial, rfl⟩)
    (fun _ _ _ => rfl)
  smul_mem := fun _ _ => trivial
  d := 0
  d_mem := fun _ => trivial
  d_sq := fun _ => rfl
  d_smul := fun _ _ => by simp

lemma zeroMod_isPerfect (R : Z2DGAlgebra.{u, v} k) :
    IsPerfectDGModule R (zeroMod R) := by
  let C := coneMod (𝟙 (regularDGMod R))
  have hC : IsPerfectDGModule R C :=
    isPerfect_cone (𝟙 (regularDGMod R)) IsPerfectObj.base IsPerfectObj.base
  let z : zeroMod R ⟶ C :=
    { toLinearMap := 0
      map_mem := fun _ => Submodule.zero_mem _
      comm_d := fun _ => by simp }
  refine isPerfect_of_qiso_from z ⟨fun i y hy hdy => ?_, fun _ _ _ _ _ => ?_⟩ hC
  · refine ⟨PUnit.unit, trivial, rfl, ⟨-y.snd, 0⟩, ?_, ?_⟩
    · refine ⟨?_, Submodule.zero_mem _⟩
      rw [zmod2_sub_eq_add, zmod2_add_one_add_one]
      exact Submodule.neg_mem _ hy.2
    · have h1 : -R.d y.fst = 0 := congrArg ConeCarrier.fst hdy
      have h2 : (show R.Carrier from y.fst) + R.d y.snd = 0 := congrArg ConeCarrier.snd hdy
      have hy1 : (show R.Carrier from y.fst) = -R.d y.snd := eq_neg_of_add_eq_zero_left h2
      rcases y with ⟨y1, y2⟩
      exact ConeCarrier.ext
        (by change (0 : R.Carrier) - (show R.Carrier from y1) = -R.d (-y2)
            change (show R.Carrier from y1) = -R.d y2 at hy1
            rw [zero_sub, hy1]; exact congrArg Neg.neg (R.d.map_neg y2).symm)
        (by change (0 : R.Carrier) - (show R.Carrier from y2) =
              -(show R.Carrier from y2) + R.d 0
            rw [map_zero, add_zero, zero_sub])
  · exact ⟨PUnit.unit, trivial, rfl⟩

/-- Path object `Path(N) = N ⊕ N ⊕ N[-1]` turning chain homotopies into equalities in `D(R)`. -/
structure PathCarrier (α : Type v) where
  n0 : α
  n1 : α
  p : α

lemma PathCarrier.ext {α : Type v} {x y : PathCarrier α}
    (h0 : x.n0 = y.n0) (h1 : x.n1 = y.n1) (hp : x.p = y.p) : x = y := by
  cases x; cases y; cases h0; cases h1; cases hp; rfl

noncomputable def pathMod (N : Z2DGModule.{u, v, v} R) : Z2DGModule.{u, v, v} R :=
  letI : AddCommGroup (PathCarrier N.Carrier) :=
    { add := fun x y => ⟨x.n0 + y.n0, x.n1 + y.n1, x.p + y.p⟩
      zero := ⟨0, 0, 0⟩
      neg := fun x => ⟨-x.n0, -x.n1, -x.p⟩
      sub := fun x y => ⟨x.n0 - y.n0, x.n1 - y.n1, x.p - y.p⟩
      nsmul := fun n x => ⟨n • x.n0, n • x.n1, n • x.p⟩
      zsmul := fun z x => ⟨z • x.n0, z • x.n1, z • x.p⟩
      add_assoc := fun _ _ _ =>
        PathCarrier.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
      zero_add := fun _ => PathCarrier.ext (zero_add _) (zero_add _) (zero_add _)
      add_zero := fun _ => PathCarrier.ext (add_zero _) (add_zero _) (add_zero _)
      neg_add_cancel := fun _ =>
        PathCarrier.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
      add_comm := fun _ _ => PathCarrier.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
      sub_eq_add_neg := fun _ _ =>
        PathCarrier.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => PathCarrier.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
      nsmul_succ := fun _ _ =>
        PathCarrier.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
      zsmul_zero' := fun _ => PathCarrier.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' := fun _ _ => PathCarrier.ext (SubNegMonoid.zsmul_succ' _ _)
        (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' := fun _ _ => PathCarrier.ext (SubNegMonoid.zsmul_neg' _ _)
        (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _) }
  letI : Module k (PathCarrier N.Carrier) :=
    { smul := fun c x => ⟨c • x.n0, c • x.n1, c • x.p⟩
      one_smul := fun _ => PathCarrier.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
      mul_smul := fun _ _ _ =>
        PathCarrier.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
      smul_zero := fun _ => PathCarrier.ext (smul_zero _) (smul_zero _) (smul_zero _)
      smul_add := fun _ _ _ =>
        PathCarrier.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
      add_smul := fun _ _ _ =>
        PathCarrier.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
      zero_smul := fun _ => PathCarrier.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) }
  letI : Module R.Carrier (PathCarrier N.Carrier) :=
    { smul := fun r x => ⟨r • x.n0, r • x.n1, gradeInv R r • x.p⟩
      one_smul := fun x => PathCarrier.ext (one_smul _ x.n0) (one_smul _ x.n1)
        (by change gradeInv R 1 • x.p = x.p; rw [gradeInv_one, one_smul])
      mul_smul := fun a b x => PathCarrier.ext (mul_smul a b x.n0) (mul_smul a b x.n1)
        (by change gradeInv R (a * b) • x.p = gradeInv R a • (gradeInv R b • x.p)
            rw [gradeInv_mul, mul_smul])
      smul_zero := fun r =>
        PathCarrier.ext (smul_zero r) (smul_zero r) (smul_zero (gradeInv R r))
      smul_add := fun r x y => PathCarrier.ext
        (smul_add r x.n0 y.n0) (smul_add r x.n1 y.n1) (smul_add (gradeInv R r) x.p y.p)
      add_smul := fun a b x => PathCarrier.ext (add_smul a b x.n0) (add_smul a b x.n1)
        (by change gradeInv R (a + b) • x.p = gradeInv R a • x.p + gradeInv R b • x.p
            rw [map_add, add_smul])
      zero_smul := fun x => PathCarrier.ext (zero_smul _ x.n0) (zero_smul _ x.n1)
        (by change gradeInv R 0 • x.p = 0; rw [map_zero, zero_smul]) }
  letI : IsScalarTower k R.Carrier (PathCarrier N.Carrier) :=
    ⟨fun c r x => PathCarrier.ext (smul_assoc c r x.n0) (smul_assoc c r x.n1)
      (by change gradeInv R (c • r) • x.p = c • (gradeInv R r • x.p)
          rw [map_smul, smul_assoc])⟩
  let partP : ZMod 2 → Submodule k (PathCarrier N.Carrier) := fun i =>
    { carrier := {x | x.n0 ∈ N.part i ∧ x.n1 ∈ N.part i ∧ x.p ∈ N.part (i + 1)}
      add_mem' := fun ha hb =>
        ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2.1 hb.2.1,
          Submodule.add_mem _ ha.2.2 hb.2.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
      smul_mem' := fun c _ ha =>
        ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2.1,
          Submodule.smul_mem _ c ha.2.2⟩ }
  { Carrier := PathCarrier N.Carrier
    part := partP
    isInternal := isInternal_zmod2 partP
      (fun x => by
        rcases decomp_zmod2 N.isInternal x.n0 with ⟨a₀, ha₀, a₁, ha₁, ha⟩
        rcases decomp_zmod2 N.isInternal x.n1 with ⟨b₀, hb₀, b₁, hb₁, hb⟩
        rcases decomp_zmod2 N.isInternal x.p with ⟨c₀, hc₀, c₁, hc₁, hc⟩
        refine ⟨⟨a₀, b₀, c₁⟩, ⟨ha₀, hb₀, hc₁⟩, ⟨a₁, b₁, c₀⟩, ⟨ha₁, hb₁, hc₀⟩, ?_⟩
        cases x
        change PathCarrier.mk (a₀ + a₁) (b₀ + b₁) (c₁ + c₀) = _
        rw [add_comm c₁ c₀, ← ha, ← hb, ← hc])
      (fun x h0 h1 => PathCarrier.ext (disjoint_zmod2 N.isInternal h0.1 h1.1)
        (disjoint_zmod2 N.isInternal h0.2.1 h1.2.1)
        (disjoint_zmod2 N.isInternal h1.2.2 h0.2.2))
    smul_mem := fun {i j r x} hr hx =>
      ⟨N.smul_mem hr hx.1, N.smul_mem hr hx.2.1, by
        rw [add_assoc]
        exact N.smul_mem (gradeInv_mem R hr) hx.2.2⟩
    d :=
      { toFun := fun x => ⟨N.d x.n0, N.d x.n1, x.n0 - x.n1 - N.d x.p⟩
        map_add' := fun x y => PathCarrier.ext (map_add N.d x.n0 y.n0) (map_add N.d x.n1 y.n1)
          (by change (x.n0 + y.n0) - (x.n1 + y.n1) - N.d (x.p + y.p) =
                (x.n0 - x.n1 - N.d x.p) + (y.n0 - y.n1 - N.d y.p)
              rw [map_add]; abel)
        map_smul' := fun c x => PathCarrier.ext (map_smul N.d c x.n0) (map_smul N.d c x.n1)
          (by change c • x.n0 - c • x.n1 - N.d (c • x.p) = c • (x.n0 - x.n1 - N.d x.p)
              rw [map_smul, smul_sub, smul_sub]) }
    d_mem := fun {i x} hx =>
      ⟨N.d_mem hx.1, N.d_mem hx.2.1,
        Submodule.sub_mem _
          (by
            rw [zmod2_add_one_add_one]
            exact Submodule.sub_mem _ hx.1 hx.2.1)
          (N.d_mem hx.2.2)⟩
    d_sq := fun x => PathCarrier.ext (N.d_sq x.n0) (N.d_sq x.n1)
      (by change N.d x.n0 - N.d x.n1 - N.d (x.n0 - x.n1 - N.d x.p) = 0
          rw [map_sub, map_sub, N.d_sq]; abel)
    d_smul := fun {i r} x hr => PathCarrier.ext (N.d_smul x.n0 hr) (N.d_smul x.n1 hr)
      (by change r • x.n0 - r • x.n1 - N.d (gradeInv R r • x.p) =
            gradeInv R (R.d r) • x.p +
              koszulSign i • (gradeInv R r • (x.n0 - x.n1 - N.d x.p))
          rw [gradeInv_of_mem R hr, gradeInv_of_mem R (R.d_mem hr)]
          rcases zmod2_cases i with rfl | rfl
          · rw [zero_add, koszulSign_zero, koszulSign_one, one_zsmul, one_zsmul, neg_one_zsmul,
              N.d_smul x.p hr, koszulSign_zero, one_zsmul, neg_smul, smul_sub, smul_sub]; abel
          · rw [zmod2_add_self, koszulSign_one, koszulSign_zero, neg_one_zsmul, one_zsmul,
              neg_smul, map_neg, N.d_smul x.p hr, koszulSign_one, neg_one_zsmul,
              neg_one_zsmul, neg_smul, neg_neg, smul_sub, smul_sub]; abel) }

lemma qmap_eq_of_homotopy {M N : Z2DGModule.{u, v, v} R} (f g : M ⟶ N)
    (h : M.Carrier →ₗ[k] N.Carrier)
    (hdeg : ∀ {i : ZMod 2} {m : M.Carrier}, m ∈ M.part i → h m ∈ N.part (i + 1))
    (hsmul : ∀ {i : ZMod 2} {r : R.Carrier} (m : M.Carrier),
      r ∈ R.part i → h (r • m) = koszulSign i • (r • h m))
    (hhtpy : ∀ m : M.Carrier, f.toLinearMap m - g.toLinearMap m = N.d (h m) + h (M.d m)) :
    (quasiIso R).Q.map f = (quasiIso R).Q.map g := by
  let P := pathMod N
  let diag : N ⟶ P :=
    { toLinearMap :=
        { toFun := fun n => ⟨n, n, 0⟩
          map_add' := fun _ _ => PathCarrier.ext rfl rfl (add_zero 0).symm
          map_smul' := fun r _ => PathCarrier.ext rfl rfl (smul_zero (gradeInv R r)).symm }
      map_mem := fun hn => ⟨hn, hn, Submodule.zero_mem _⟩
      comm_d := fun n => PathCarrier.ext rfl rfl
        (by change (0 : N.Carrier) = n - n - N.d 0; simp) }
  let pi0 : P ⟶ N :=
    { toLinearMap :=
        { toFun := fun x => x.n0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_mem := fun hx => hx.1
      comm_d := fun _ => rfl }
  let pi1 : P ⟶ N :=
    { toLinearMap :=
        { toFun := fun x => x.n1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_mem := fun hx => hx.2.1
      comm_d := fun _ => rfl }
  have hdiag : IsQuasiIso diag := by
    refine ⟨fun i y hy hdy => ?_, fun i x _ _ ⟨b, hb, hfb⟩ => ?_⟩
    · have hd0 : N.d y.n0 = 0 := congrArg PathCarrier.n0 hdy
      have hdp : y.n0 - y.n1 - N.d y.p = 0 := congrArg PathCarrier.p hdy
      have hdiff : y.n0 - y.n1 = N.d y.p := sub_eq_zero.mp hdp
      refine ⟨y.n0, hy.1, hd0, ⟨0, y.p, 0⟩, ?_, ?_⟩
      · refine ⟨Submodule.zero_mem _, ?_, Submodule.zero_mem _⟩
        rw [zmod2_sub_eq_add]
        exact hy.2.2
      · rcases y with ⟨yn0, yn1, yp⟩
        exact PathCarrier.ext
          (by change yn0 - yn0 = N.d 0; simp)
          (by change yn0 - yn1 = N.d yp; exact hdiff)
          (by change 0 - yp = 0 - yp - N.d 0; simp)
    · exact ⟨b.n0, hb.1, congrArg PathCarrier.n0 hfb⟩
  have : IsIso ((quasiIso R).Q.map diag) :=
    Localization.inverts (quasiIso R).Q (quasiIso R) diag hdiag
  have hpi : (quasiIso R).Q.map pi0 = (quasiIso R).Q.map pi1 := by
    rw [← cancel_epi ((quasiIso R).Q.map diag), ← Functor.map_comp, ← Functor.map_comp]
    rfl
  let H : M ⟶ P :=
    { toLinearMap :=
        { toFun := fun m => ⟨f.toLinearMap m, g.toLinearMap m, h m⟩
          map_add' := fun x y => PathCarrier.ext (map_add _ x y) (map_add _ x y) (map_add h x y)
          map_smul' := fun r m => PathCarrier.ext (f.toLinearMap.map_smul r m)
            (g.toLinearMap.map_smul r m) (by
              change h (r • m) = gradeInv R r • h m
              rcases decomp_zmod2 R.isInternal r with ⟨r₀, hr₀, r₁, hr₁, rfl⟩
              rw [add_smul, map_add, map_add, add_smul, hsmul m hr₀, hsmul m hr₁,
                gradeInv_of_mem R hr₀, gradeInv_of_mem R hr₁, zsmul_act, zsmul_act]) }
      map_mem := fun hm => ⟨f.map_mem hm, g.map_mem hm, hdeg hm⟩
      comm_d := fun m => by
        change PathCarrier.mk (f.toLinearMap (M.d m)) (g.toLinearMap (M.d m)) (h (M.d m)) =
          PathCarrier.mk (N.d (f.toLinearMap m)) (N.d (g.toLinearMap m))
            (f.toLinearMap m - g.toLinearMap m - N.d (h m))
        rw [f.comm_d, g.comm_d, hhtpy m, add_sub_cancel_left] }
  have hfH : H ≫ pi0 = f := rfl
  have hgH : H ≫ pi1 = g := rfl
  rw [← hfH, ← hgH, Functor.map_comp, Functor.map_comp, hpi]

end ShiftAndCone

/-! ### Transport of `IsPerfectDGModule` along an isomorphism of `Z2DGAlgebra`s -/

section Transport

variable {k : Type u} [CommRing k]

structure Z2DGAlgEquiv (R₁ R₂ : Z2DGAlgebra.{u, v} k) where
  equiv : R₁.Carrier ≃ₐ[k] R₂.Carrier
  part_iff : ∀ (i : ZMod 2) (r : R₁.Carrier), r ∈ R₁.part i ↔ equiv r ∈ R₂.part i
  comm_d : ∀ r : R₁.Carrier, equiv (R₁.d r) = R₂.d (equiv r)

def pushMod {R₁ R₂ : Z2DGAlgebra.{u, v} k} (φ : Z2DGAlgEquiv R₁ R₂)
    (M : Z2DGModule.{u, v, v} R₁) : Z2DGModule.{u, v, v} R₂ :=
  letI modR2 : Module R₂.Carrier M.Carrier :=
    Module.compHom M.Carrier φ.equiv.symm.toRingHom
  letI : IsScalarTower k R₂.Carrier M.Carrier :=
    ⟨fun c r m => by
      change φ.equiv.symm (c • r) • m = c • (φ.equiv.symm r • m)
      rw [map_smul, smul_assoc]⟩
  { Carrier := M.Carrier
    module := modR2
    part := M.part
    isInternal := M.isInternal
    smul_mem := fun {i j r m} hr hm => by
      have hr1 : φ.equiv.symm r ∈ R₁.part i := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]
        exact hr
      exact M.smul_mem hr1 hm
    d := M.d
    d_mem := M.d_mem
    d_sq := M.d_sq
    d_smul := fun {i r} m hr => by
      have hr1 : φ.equiv.symm r ∈ R₁.part i := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]
        exact hr
      change M.d (φ.equiv.symm r • m) =
        φ.equiv.symm (R₂.d r) • m + koszulSign i • (φ.equiv.symm r • M.d m)
      have hd : φ.equiv.symm (R₂.d r) = R₁.d (φ.equiv.symm r) := by
        apply φ.equiv.injective
        rw [AlgEquiv.apply_symm_apply, φ.comm_d, AlgEquiv.apply_symm_apply]
      rw [hd, M.d_smul m hr1] }

def pushFunctor {R₁ R₂ : Z2DGAlgebra.{u, v} k} (φ : Z2DGAlgEquiv R₁ R₂) :
    Z2DGModule.{u, v, v} R₁ ⥤ Z2DGModule.{u, v, v} R₂ where
  obj := pushMod φ
  map f :=
    { toLinearMap :=
        { toFun := f.toLinearMap
          map_add' := f.toLinearMap.map_add
          map_smul' := fun r m => f.toLinearMap.map_smul (φ.equiv.symm r) m }
      map_mem := f.map_mem
      comm_d := f.comm_d }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma isPerfect_transport {R₁ R₂ : Z2DGAlgebra.{u, v} k} (φ : Z2DGAlgEquiv R₁ R₂)
    {M₁ : Z2DGModule.{u, v, v} R₁} {M₂ : Z2DGModule.{u, v, v} R₂}
    (ψ : M₁.Carrier ≃ₗ[k] M₂.Carrier)
    (hpart : ∀ (i : ZMod 2) (m : M₁.Carrier), m ∈ M₁.part i ↔ ψ m ∈ M₂.part i)
    (hd : ∀ m : M₁.Carrier, ψ (M₁.d m) = M₂.d (ψ m))
    (hsmul : ∀ (r : R₁.Carrier) (m : M₁.Carrier), ψ (r • m) = φ.equiv r • ψ m)
    (hperf : IsPerfectDGModule R₁ M₁) :
    IsPerfectDGModule R₂ M₂ := by
  let G : Z2DGModule.{u, v, v} R₁ ⥤ (quasiIso R₂).Localization :=
    pushFunctor φ ⋙ (quasiIso R₂).Q
  have hinv : (quasiIso R₁).IsInvertedBy G := fun _ _ f hf =>
    Localization.inverts (quasiIso R₂).Q (quasiIso R₂) ((pushFunctor φ).map f) hf
  let L : (quasiIso R₁).Localization ⥤ (quasiIso R₂).Localization :=
    Localization.lift G hinv (quasiIso R₁).Q
  let eIso : (quasiIso R₁).Q ⋙ L ≅ G := Localization.fac G hinv (quasiIso R₁).Q
  have hL : ∀ X : (quasiIso R₁).Localization, IsPerfectObj R₁ X →
      IsPerfectObj R₂ (L.obj X) := by
    intro X hX
    induction hX with
    | base =>
      refine IsPerfectObj.of_iso ⟨(eIso.app (regularDGMod R₁)).symm⟩ ?_
      let regHom : pushMod φ (regularDGMod R₁) ⟶ regularDGMod R₂ :=
        { toLinearMap :=
            { toFun := φ.equiv
              map_add' := map_add φ.equiv
              map_smul' := fun r m => by
                change φ.equiv (φ.equiv.symm r * (show R₁.Carrier from m)) = r * φ.equiv m
                rw [map_mul, AlgEquiv.apply_symm_apply] }
          map_mem := fun hr => (φ.part_iff _ _).mp hr
          comm_d := φ.comm_d }
      refine isPerfect_of_qiso_from regHom
        (isQuasiIso_of_bijective regHom φ.equiv.bijective
          (fun i m hm => (φ.part_iff i m).mpr hm)) IsPerfectObj.base
    | of_iso hiso _ ih =>
      rcases hiso with ⟨α⟩
      exact IsPerfectObj.of_iso ⟨L.mapIso α⟩ ih
    | @shift M S lin hS _ ih =>
      refine IsPerfectObj.of_iso ⟨(eIso.app S).symm⟩ ?_
      have hMp : IsPerfectDGModule R₂ (pushMod φ M) :=
        IsPerfectObj.of_iso ⟨eIso.app M⟩ ih
      have hSp : IsShiftDGMod (pushMod φ M) (pushMod φ S) lin :=
        { part_iff := hS.part_iff
          d_eq := hS.d_eq
          smul_eq := fun {i r} m hr => by
            have hr1 : φ.equiv.symm r ∈ R₁.part i := by
              rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hr
            exact hS.smul_eq m hr1 }
      exact IsPerfectObj.shift lin hSp hMp
    | @cone M N C f lin hC _ _ ihM ihN =>
      refine IsPerfectObj.of_iso ⟨(eIso.app C).symm⟩ ?_
      have hMp : IsPerfectDGModule R₂ (pushMod φ M) :=
        IsPerfectObj.of_iso ⟨eIso.app M⟩ ihM
      have hNp : IsPerfectDGModule R₂ (pushMod φ N) :=
        IsPerfectObj.of_iso ⟨eIso.app N⟩ ihN
      have hCp : IsConeDGMod ((pushFunctor φ).map f) (pushMod φ C) lin :=
        { part_iff := hC.part_iff
          d_eq := hC.d_eq
          smul_eq := fun {i r} mn hr => by
            have hr1 : φ.equiv.symm r ∈ R₁.part i := by
              rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hr
            exact hC.smul_eq mn hr1 }
      exact IsPerfectObj.cone ((pushFunctor φ).map f) lin hCp hMp hNp
    | retract i r hir _ ih =>
      refine IsPerfectObj.retract (L.map i) (L.map r) ?_ ih
      rw [← L.map_comp, hir, L.map_id]
  have hpush : IsPerfectDGModule R₂ (pushMod φ M₁) :=
    IsPerfectObj.of_iso ⟨eIso.app M₁⟩ (hL _ hperf)
  let mHom : pushMod φ M₁ ⟶ M₂ :=
    { toLinearMap :=
        { toFun := ψ
          map_add' := ψ.map_add
          map_smul' := fun r m => by
            change ψ (φ.equiv.symm r • (show M₁.Carrier from m)) = r • ψ m
            rw [hsmul, AlgEquiv.apply_symm_apply] }
      map_mem := fun hm => (hpart _ _).mp hm
      comm_d := hd }
  exact isPerfect_of_qiso_to mHom
    (isQuasiIso_of_bijective mHom ψ.bijective (fun i m hm => (hpart i m).mpr hm)) hpush

end Transport

/-! ### Section 2: Concrete model of `A_n = (ℚ[x, e]/(x e - e x, e² - 1), dx = 0, de = xⁿ)` -/

structure AlgElem where
  f0 : Polynomial ℚ
  f1 : Polynomial ℚ

lemma AlgElem.ext {a b : AlgElem} (h0 : a.f0 = b.f0) (h1 : a.f1 = b.f1) : a = b := by
  cases a; cases b; cases h0; cases h1; rfl

noncomputable instance : CommRing AlgElem where
  add a b := ⟨a.f0 + b.f0, a.f1 + b.f1⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.f0, -a.f1⟩
  sub a b := ⟨a.f0 - b.f0, a.f1 - b.f1⟩
  nsmul n a := ⟨n • a.f0, n • a.f1⟩
  zsmul z a := ⟨z • a.f0, z • a.f1⟩
  mul a b := ⟨a.f0 * b.f0 + a.f1 * b.f1, a.f0 * b.f1 + a.f1 * b.f0⟩
  one := ⟨1, 0⟩
  add_assoc _ _ _ := AlgElem.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := AlgElem.ext (zero_add _) (zero_add _)
  add_zero _ := AlgElem.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := AlgElem.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := AlgElem.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := AlgElem.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := AlgElem.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := AlgElem.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := AlgElem.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := AlgElem.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AlgElem.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  left_distrib a b c := AlgElem.ext
    (by show a.f0 * (b.f0 + c.f0) + a.f1 * (b.f1 + c.f1) =
          (a.f0 * b.f0 + a.f1 * b.f1) + (a.f0 * c.f0 + a.f1 * c.f1); ring)
    (by show a.f0 * (b.f1 + c.f1) + a.f1 * (b.f0 + c.f0) =
          (a.f0 * b.f1 + a.f1 * b.f0) + (a.f0 * c.f1 + a.f1 * c.f0); ring)
  right_distrib a b c := AlgElem.ext
    (by show (a.f0 + b.f0) * c.f0 + (a.f1 + b.f1) * c.f1 =
          (a.f0 * c.f0 + a.f1 * c.f1) + (b.f0 * c.f0 + b.f1 * c.f1); ring)
    (by show (a.f0 + b.f0) * c.f1 + (a.f1 + b.f1) * c.f0 =
          (a.f0 * c.f1 + a.f1 * c.f0) + (b.f0 * c.f1 + b.f1 * c.f0); ring)
  zero_mul a := AlgElem.ext
    (by show 0 * a.f0 + 0 * a.f1 = 0; ring) (by show 0 * a.f1 + 0 * a.f0 = 0; ring)
  mul_zero a := AlgElem.ext
    (by show a.f0 * 0 + a.f1 * 0 = 0; ring) (by show a.f0 * 0 + a.f1 * 0 = 0; ring)
  mul_assoc a b c := AlgElem.ext
    (by show (a.f0 * b.f0 + a.f1 * b.f1) * c.f0 + (a.f0 * b.f1 + a.f1 * b.f0) * c.f1 =
          a.f0 * (b.f0 * c.f0 + b.f1 * c.f1) + a.f1 * (b.f0 * c.f1 + b.f1 * c.f0); ring)
    (by show (a.f0 * b.f0 + a.f1 * b.f1) * c.f1 + (a.f0 * b.f1 + a.f1 * b.f0) * c.f0 =
          a.f0 * (b.f0 * c.f1 + b.f1 * c.f0) + a.f1 * (b.f0 * c.f0 + b.f1 * c.f1); ring)
  one_mul a := AlgElem.ext
    (by show 1 * a.f0 + 0 * a.f1 = a.f0; ring) (by show 1 * a.f1 + 0 * a.f0 = a.f1; ring)
  mul_one a := AlgElem.ext
    (by show a.f0 * 1 + a.f1 * 0 = a.f0; ring) (by show a.f0 * 0 + a.f1 * 1 = a.f1; ring)
  mul_comm a b := AlgElem.ext
    (by show a.f0 * b.f0 + a.f1 * b.f1 = b.f0 * a.f0 + b.f1 * a.f1; ring)
    (by show a.f0 * b.f1 + a.f1 * b.f0 = b.f0 * a.f1 + b.f1 * a.f0; ring)

lemma AlgElem.zero_f0 : (0 : AlgElem).f0 = 0 := rfl
lemma AlgElem.zero_f1 : (0 : AlgElem).f1 = 0 := rfl
lemma AlgElem.one_f0 : (1 : AlgElem).f0 = 1 := rfl
lemma AlgElem.one_f1 : (1 : AlgElem).f1 = 0 := rfl
lemma AlgElem.add_f0 (a b : AlgElem) : (a + b).f0 = a.f0 + b.f0 := rfl
lemma AlgElem.add_f1 (a b : AlgElem) : (a + b).f1 = a.f1 + b.f1 := rfl
lemma AlgElem.neg_f0 (a : AlgElem) : (-a).f0 = -a.f0 := rfl
lemma AlgElem.neg_f1 (a : AlgElem) : (-a).f1 = -a.f1 := rfl
lemma AlgElem.sub_f0 (a b : AlgElem) : (a - b).f0 = a.f0 - b.f0 := rfl
lemma AlgElem.sub_f1 (a b : AlgElem) : (a - b).f1 = a.f1 - b.f1 := rfl
lemma AlgElem.mul_f0 (a b : AlgElem) : (a * b).f0 = a.f0 * b.f0 + a.f1 * b.f1 := rfl
lemma AlgElem.mul_f1 (a b : AlgElem) : (a * b).f1 = a.f0 * b.f1 + a.f1 * b.f0 := rfl

noncomputable instance instModuleRatAlgElem : Module ℚ AlgElem where
  smul q a := ⟨q • a.f0, q • a.f1⟩
  one_smul _ := AlgElem.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := AlgElem.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := AlgElem.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := AlgElem.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := AlgElem.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := AlgElem.ext (zero_smul _ _) (zero_smul _ _)

lemma AlgElem.smul_f0 (q : ℚ) (a : AlgElem) : (q • a).f0 = q • a.f0 := rfl
lemma AlgElem.smul_f1 (q : ℚ) (a : AlgElem) : (q • a).f1 = q • a.f1 := rfl

noncomputable instance instAlgebraRatAlgElem : Algebra ℚ AlgElem where
  algebraMap :=
    { toFun := fun q => ⟨C q, 0⟩
      map_one' := AlgElem.ext C_1 rfl
      map_mul' := fun p q => AlgElem.ext
        (by change C (p * q) = C p * C q + 0 * 0; simp [map_mul])
        (by change (0 : Polynomial ℚ) = C p * 0 + 0 * C q; simp)
      map_zero' := AlgElem.ext C_0 rfl
      map_add' := fun p q => AlgElem.ext C_add (zero_add 0).symm }
  commutes' _ _ := mul_comm _ _
  smul_def' q a := AlgElem.ext
    (by change q • a.f0 = C q * a.f0 + 0 * a.f1; simp [Algebra.smul_def])
    (by change q • a.f1 = C q * a.f1 + 0 * a.f0; simp [Algebra.smul_def])

def algPart (i : ZMod 2) : Submodule ℚ AlgElem where
  carrier := if i = 0 then {a | a.f1 = 0} else {a | a.f0 = 0}
  add_mem' {a b} ha hb := by
    rcases zmod2_cases i with rfl | rfl
    · change a.f1 + b.f1 = 0; rw [ha, hb, add_zero]
    · simp only [one_ne_zero, ↓reduceIte] at ha hb ⊢
      change a.f0 + b.f0 = 0; rw [ha, hb, add_zero]
  zero_mem' := by rcases zmod2_cases i with rfl | rfl <;> simp [one_ne_zero]; all_goals rfl
  smul_mem' q {a} ha := by
    rcases zmod2_cases i with rfl | rfl
    · change q • a.f1 = 0; rw [ha, smul_zero]
    · simp only [one_ne_zero, ↓reduceIte] at ha ⊢
      change q • a.f0 = 0; rw [ha, smul_zero]

lemma mem_algPart_zero (a : AlgElem) : a ∈ algPart 0 ↔ a.f1 = 0 := Iff.rfl

lemma mem_algPart_one (a : AlgElem) : a ∈ algPart 1 ↔ a.f0 = 0 := by
  change a ∈ (if (1 : ZMod 2) = 0 then {x : AlgElem | x.f1 = 0} else {x | x.f0 = 0}) ↔ a.f0 = 0
  rw [if_neg one_ne_zero]; rfl

noncomputable abbrev algDGA (n : ℕ) : Z2DGAlgebra.{0, 0} ℚ where
  Carrier := AlgElem
  algebra := instAlgebraRatAlgElem
  part := algPart
  isInternal := isInternal_zmod2 algPart
    (fun a => ⟨⟨a.f0, 0⟩, rfl, ⟨0, a.f1⟩, (mem_algPart_one _).mpr rfl,
      AlgElem.ext (add_zero _) (zero_add _)⟩)
    (fun a h0 h1 => AlgElem.ext ((mem_algPart_one a).mp h1) h0)
  one_mem := rfl
  mul_mem {i j a b} ha hb := by
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · rw [zero_add]; rw [mem_algPart_zero] at ha hb ⊢
      change a.f0 * b.f1 + a.f1 * b.f0 = 0; simp [ha, hb]
    · rw [zero_add]; rw [mem_algPart_zero] at ha; rw [mem_algPart_one] at hb ⊢
      change a.f0 * b.f0 + a.f1 * b.f1 = 0; simp [ha, hb]
    · rw [add_zero]; rw [mem_algPart_one] at ha; rw [mem_algPart_zero] at hb; rw [mem_algPart_one]
      change a.f0 * b.f0 + a.f1 * b.f1 = 0; simp [ha, hb]
    · rw [mem_algPart_one] at ha hb; rw [zmod2_add_self, mem_algPart_zero]
      change a.f0 * b.f1 + a.f1 * b.f0 = 0; simp [ha, hb]
  d :=
    { toFun := fun a => ⟨a.f1 * X ^ n, 0⟩
      map_add' := fun a b => AlgElem.ext (add_mul a.f1 b.f1 (X ^ n)) (add_zero 0).symm
      map_smul' := fun q a => AlgElem.ext (smul_mul_assoc q a.f1 (X ^ n)) (smul_zero q).symm }
  d_mem {i a} ha := by
    rcases zmod2_cases i with rfl | rfl
    · rw [mem_algPart_zero] at ha; rw [zero_add, mem_algPart_one]
      change a.f1 * X ^ n = 0; simp [ha]
    · rw [zmod2_add_self, mem_algPart_zero]; rfl
  d_sq _ := AlgElem.ext (zero_mul _) rfl
  d_mul {i a} b ha := by
    rcases zmod2_cases i with rfl | rfl
    · rw [mem_algPart_zero] at ha
      rw [koszulSign_zero, one_zsmul]
      refine AlgElem.ext ?_ ?_
      · change (a.f0 * b.f1 + a.f1 * b.f0) * X ^ n =
          (a.f1 * X ^ n * b.f0 + 0 * b.f1) + (a.f0 * (b.f1 * X ^ n) + a.f1 * 0)
        rw [ha]; ring
      · change (0 : Polynomial ℚ) =
          (a.f1 * X ^ n * b.f1 + 0 * b.f0) + (a.f0 * 0 + a.f1 * (b.f1 * X ^ n))
        rw [ha]; ring
    · rw [mem_algPart_one] at ha
      rw [koszulSign_one, neg_one_zsmul]
      refine AlgElem.ext ?_ ?_
      · change (a.f0 * b.f1 + a.f1 * b.f0) * X ^ n =
          (a.f1 * X ^ n * b.f0 + 0 * b.f1) - (a.f0 * (b.f1 * X ^ n) + a.f1 * 0)
        rw [ha]; ring
      · change (0 : Polynomial ℚ) =
          (a.f1 * X ^ n * b.f1 + 0 * b.f0) - (a.f0 * 0 + a.f1 * (b.f1 * X ^ n))
        rw [ha]; ring

noncomputable def xGen : AlgElem := ⟨X, 0⟩
noncomputable def eGen : AlgElem := ⟨0, 1⟩

lemma polyEven_eq (p : Polynomial ℚ) :
    Polynomial.aeval xGen p = (⟨p, 0⟩ : AlgElem) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    exact AlgElem.ext rfl (add_zero 0)
  | monomial m q =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial]
    have hpow : xGen ^ m = (⟨X ^ m, 0⟩ : AlgElem) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        exact AlgElem.ext (by change X ^ m * X + 0 * 0 = X ^ m * X; ring)
          (by change X ^ m * 0 + 0 * X = 0; ring)
    rw [hpow]
    exact AlgElem.ext (by change C q * X ^ m + 0 * 0 = C q * X ^ m; ring)
      (by change C q * 0 + 0 * X ^ m = 0; ring)

lemma algElem_decomp (a : AlgElem) :
    a = Polynomial.aeval xGen a.f0 + Polynomial.aeval xGen a.f1 * eGen := by
  rw [polyEven_eq, polyEven_eq]
  refine AlgElem.ext ?_ ?_
  · change a.f0 = a.f0 + (a.f1 * 0 + 0 * 1); ring
  · change a.f1 = 0 + (a.f1 * 1 + 0 * 0); ring

lemma isTwisted_algDGA (n : ℕ) : IsTwistedCliffordPolyDGA n (algDGA n) xGen eGen where
  x_mem := rfl
  e_mem := (mem_algPart_one _).mpr rfl
  comm_xe := mul_comm _ _
  e_sq := by
    rw [sq]
    exact AlgElem.ext (by simp [AlgElem.mul_f0, AlgElem.one_f0, eGen])
      (by simp [AlgElem.mul_f1, AlgElem.one_f1, eGen])
  universal B _ _ x' e' hcomm hesq := by
    let : Algebra ℚ (algDGA n).Carrier := (algDGA n).algebra
    have hcomm_poly : ∀ p : Polynomial ℚ, Commute (Polynomial.aeval x' p) e' := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add_left hq
      | monomial m q =>
        rw [aeval_monomial]
        exact (show Commute (algebraMap ℚ B q) e' from Algebra.commutes q e').mul_left
          (Commute.pow_left hcomm m)
    have he2 : e' * e' = 1 := by rwa [sq] at hesq
    let φ : (algDGA n).Carrier →ₐ[ℚ] B :=
      { toFun := fun a => Polynomial.aeval x' a.f0 + Polynomial.aeval x' a.f1 * e'
        map_one' := by change Polynomial.aeval x' 1 + Polynomial.aeval x' 0 * e' = 1; simp
        map_mul' := fun a b => by
          change Polynomial.aeval x' (a.f0 * b.f0 + a.f1 * b.f1) +
              Polynomial.aeval x' (a.f0 * b.f1 + a.f1 * b.f0) * e' =
            (Polynomial.aeval x' a.f0 + Polynomial.aeval x' a.f1 * e') *
              (Polynomial.aeval x' b.f0 + Polynomial.aeval x' b.f1 * e')
          simp only [map_add, map_mul, add_mul, mul_add]
          have hc : e' * Polynomial.aeval x' b.f0 = Polynomial.aeval x' b.f0 * e' :=
            (hcomm_poly b.f0).symm
          have hd : e' * (Polynomial.aeval x' b.f1 * e') = Polynomial.aeval x' b.f1 := by
            rw [← mul_assoc, (hcomm_poly b.f1).symm, mul_assoc, he2, mul_one]
          rw [mul_assoc (Polynomial.aeval x' a.f1) e' (Polynomial.aeval x' b.f0), hc,
            ← mul_assoc (Polynomial.aeval x' a.f1) (Polynomial.aeval x' b.f0) e',
            mul_assoc (Polynomial.aeval x' a.f1) e' (Polynomial.aeval x' b.f1 * e'), hd,
            ← mul_assoc (Polynomial.aeval x' a.f0) (Polynomial.aeval x' b.f1) e']
          abel
        map_zero' := by change Polynomial.aeval x' 0 + Polynomial.aeval x' 0 * e' = 0; simp
        map_add' := fun a b => by
          change Polynomial.aeval x' (a.f0 + b.f0) + Polynomial.aeval x' (a.f1 + b.f1) * e' = _
          simp only [map_add, add_mul]
          abel
        commutes' := fun q => by
          change Polynomial.aeval x' (C q) + Polynomial.aeval x' 0 * e' = algebraMap ℚ B q
          simp }
    refine ⟨φ, ⟨by simp [φ, xGen], by simp [φ, eGen]⟩, fun ψ ⟨hψx, hψe⟩ => ?_⟩
    ext a
    have hψp : ∀ p : Polynomial ℚ, ψ (Polynomial.aeval xGen p) = Polynomial.aeval x' p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial m q => simp [aeval_monomial, map_mul, map_pow, hψx]
    conv_lhs => rw [algElem_decomp a]
    simp [φ, map_add, map_mul, hψp, hψe]
  d_x := AlgElem.ext (zero_mul _) rfl
  d_e := by
    have hpow : xGen ^ n = (⟨X ^ n, 0⟩ : AlgElem) := by
        rw [← polyEven_eq (X ^ n), map_pow, aeval_X]
    rw [hpow]
    exact AlgElem.ext (one_mul _) rfl

noncomputable def equivOfIsTwisted (n : ℕ) (A : Z2DGAlgebra.{0, 0} ℚ) (x e : A.Carrier)
    (hA : IsTwistedCliffordPolyDGA n A x e) : Z2DGAlgEquiv (algDGA n) A := by
  let : Algebra ℚ (algDGA n).Carrier := (algDGA n).algebra
  have h0 := isTwisted_algDGA n
  let uφ := h0.universal A.Carrier x e hA.comm_xe hA.e_sq
  let φ : (algDGA n).Carrier →ₐ[ℚ] A.Carrier := uφ.choose
  have hφx : φ xGen = x := uφ.choose_spec.1.1
  have hφe : φ eGen = e := uφ.choose_spec.1.2
  let uψ := hA.universal (algDGA n).Carrier xGen eGen h0.comm_xe h0.e_sq
  let ψ : A.Carrier →ₐ[ℚ] (algDGA n).Carrier := uψ.choose
  have hψx : ψ x = xGen := uψ.choose_spec.1.1
  have hψe : ψ e = eGen := uψ.choose_spec.1.2
  have hψφ : ψ.comp φ = AlgHom.id ℚ (algDGA n).Carrier := by
    obtain ⟨_, _, hu⟩ := h0.universal (algDGA n).Carrier xGen eGen h0.comm_xe h0.e_sq
    exact (hu (ψ.comp φ) ⟨by simp [hφx, hψx], by simp [hφe, hψe]⟩).trans
      (hu (AlgHom.id ℚ _) ⟨rfl, rfl⟩).symm
  have hφψ : φ.comp ψ = AlgHom.id ℚ A.Carrier := by
    obtain ⟨_, _, hu⟩ := hA.universal A.Carrier x e hA.comm_xe hA.e_sq
    exact (hu (φ.comp ψ) ⟨by simp [hψx, hφx], by simp [hψe, hφe]⟩).trans
      (hu (AlgHom.id ℚ _) ⟨rfl, rfl⟩).symm
  let eqv : (algDGA n).Carrier ≃ₐ[ℚ] A.Carrier :=
    AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  have hφp : ∀ p : Polynomial ℚ, φ (⟨p, 0⟩ : AlgElem) = Polynomial.aeval x p := by
    intro p
    rw [← polyEven_eq p]
    exact Polynomial.aeval_algHom_apply φ xGen p ▸ (hφx ▸ rfl)
  have hp_mem : ∀ p : Polynomial ℚ, Polynomial.aeval x p ∈ A.part 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | monomial m q =>
      rw [aeval_monomial]
      have hxm : x ^ m ∈ A.part 0 := by
        induction m with
        | zero => rw [pow_zero]; exact A.one_mem
        | succ m ih =>
          rw [pow_succ]
          simpa using A.mul_mem ih hA.x_mem
      have hqm : (algebraMap ℚ A.Carrier q) ∈ A.part 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ q A.one_mem
      simpa using A.mul_mem hqm hxm
  have hpart_fwd : ∀ (i : ZMod 2) (a : (algDGA n).Carrier),
      a ∈ (algDGA n).part i → eqv a ∈ A.part i := by
    intro i a ha
    have hfa : eqv a = Polynomial.aeval x a.f0 + Polynomial.aeval x a.f1 * e := by
      change φ a = _
      conv_lhs => rw [algElem_decomp a]
      rw [map_add, map_mul, polyEven_eq, polyEven_eq, hφp, hφp, hφe]
    rw [hfa]
    rcases zmod2_cases i with rfl | rfl
    · have ha1 : a.f1 = 0 := ha
      rw [ha1, map_zero, zero_mul, add_zero]
      exact hp_mem a.f0
    · have ha0 : a.f0 = 0 := (mem_algPart_one a).mp ha
      rw [ha0, map_zero, zero_add]
      simpa using A.mul_mem (hp_mem a.f1) hA.e_mem
  have hd_one : A.d 1 = 0 := by
    have h := A.d_mul (1 : A.Carrier) A.one_mem
    rw [mul_one, mul_one, one_mul, koszulSign_zero, one_zsmul] at h
    exact left_eq_add.mp h
  have hd_pow : ∀ m : ℕ, A.d (x ^ m) = 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact hd_one
    | succ m ih =>
      rw [pow_succ', A.d_mul (x ^ m) hA.x_mem, hA.d_x, zero_mul, zero_add,
        koszulSign_zero, one_zsmul, ih, mul_zero]
  have hd_poly : ∀ p : Polynomial ℚ, A.d (Polynomial.aeval x p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial m q =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        map_smul, hd_pow, smul_zero]
  refine ⟨eqv, fun i a => ⟨hpart_fwd i a, fun hfa => ?_⟩, fun a => ?_⟩
  · rcases zmod2_cases i with rfl | rfl
    · have he1 : eqv (⟨0, a.f1⟩ : AlgElem) ∈ A.part 1 :=
        hpart_fwd 1 ⟨0, a.f1⟩ ((mem_algPart_one _).mpr rfl)
      have he0 : eqv (⟨a.f0, 0⟩ : AlgElem) ∈ A.part 0 := hpart_fwd 0 ⟨a.f0, 0⟩ rfl
      have hsplit : (⟨0, a.f1⟩ : AlgElem) = a - ⟨a.f0, 0⟩ :=
        AlgElem.ext (sub_self _).symm (sub_zero _).symm
      have he10 : eqv (⟨0, a.f1⟩ : AlgElem) ∈ A.part 0 := by
        rw [hsplit, map_sub]
        exact Submodule.sub_mem _ hfa he0
      have hzero : (⟨0, a.f1⟩ : AlgElem) = 0 :=
        eqv.injective ((disjoint_zmod2 A.isInternal he10 he1).trans (map_zero eqv).symm)
      exact congrArg AlgElem.f1 hzero
    · have he0 : eqv (⟨a.f0, 0⟩ : AlgElem) ∈ A.part 0 := hpart_fwd 0 ⟨a.f0, 0⟩ rfl
      have he1 : eqv (⟨0, a.f1⟩ : AlgElem) ∈ A.part 1 :=
        hpart_fwd 1 ⟨0, a.f1⟩ ((mem_algPart_one _).mpr rfl)
      have hsplit : (⟨a.f0, 0⟩ : AlgElem) = a - ⟨0, a.f1⟩ :=
        AlgElem.ext (sub_zero _).symm (sub_self _).symm
      have he01 : eqv (⟨a.f0, 0⟩ : AlgElem) ∈ A.part 1 := by
        rw [hsplit, map_sub]
        exact Submodule.sub_mem _ hfa he1
      have hzero : (⟨a.f0, 0⟩ : AlgElem) = 0 :=
        eqv.injective ((disjoint_zmod2 A.isInternal he0 he01).trans (map_zero eqv).symm)
      exact (mem_algPart_one a).mpr (congrArg AlgElem.f0 hzero)
  · have hfa : eqv a = Polynomial.aeval x a.f0 + Polynomial.aeval x a.f1 * e := by
      change φ a = _
      conv_lhs => rw [algElem_decomp a]
      rw [map_add, map_mul, polyEven_eq, polyEven_eq, hφp, hφp, hφe]
    rw [hfa, map_add, hd_poly, zero_add, A.d_mul e (hp_mem a.f1), hd_poly, zero_mul, zero_add,
      koszulSign_zero, one_zsmul, hA.d_e]
    change φ ⟨a.f1 * X ^ n, 0⟩ = Polynomial.aeval x a.f1 * x ^ n
    rw [hφp, map_mul, map_pow, aeval_X]

/-! ### Section 3: Concrete enveloping algebra `E_n = A_n ⊗_ℚ A_nᵒᵖ` and diagonal bimodule -/

abbrev Biv := MvPolynomial (Fin 2) ℚ

noncomputable def X1 : Biv := MvPolynomial.X 0
noncomputable def X2 : Biv := MvPolynomial.X 1

noncomputable def inlPoly : Polynomial ℚ →ₐ[ℚ] Biv := Polynomial.aeval X1
noncomputable def inrPoly : Polynomial ℚ →ₐ[ℚ] Biv := Polynomial.aeval X2
noncomputable def diagEval : Biv →ₐ[ℚ] Polynomial ℚ := MvPolynomial.aeval (fun _ => X)

lemma diagEval_X1 : diagEval X1 = X := MvPolynomial.aeval_X _ 0
lemma diagEval_X2 : diagEval X2 = X := MvPolynomial.aeval_X _ 1

lemma diagEval_inl (p : Polynomial ℚ) : diagEval (inlPoly p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m q => simp [inlPoly, map_pow, diagEval_X1, ← C_mul_X_pow_eq_monomial]

lemma diagEval_inr (p : Polynomial ℚ) : diagEval (inrPoly p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m q => simp [inrPoly, map_pow, diagEval_X2, ← C_mul_X_pow_eq_monomial]

structure EnvElem where
  c00 : Biv
  c10 : Biv
  c01 : Biv
  c11 : Biv

lemma EnvElem.ext {a b : EnvElem} (h00 : a.c00 = b.c00) (h10 : a.c10 = b.c10)
    (h01 : a.c01 = b.c01) (h11 : a.c11 = b.c11) : a = b := by
  cases a; cases b; cases h00; cases h10; cases h01; cases h11; rfl

noncomputable def envMul (a b : EnvElem) : EnvElem :=
  ⟨a.c00 * b.c00 + a.c10 * b.c10 - a.c01 * b.c01 + a.c11 * b.c11,
   a.c00 * b.c10 + a.c10 * b.c00 + a.c01 * b.c11 - a.c11 * b.c01,
   a.c00 * b.c01 + a.c01 * b.c00 + a.c10 * b.c11 - a.c11 * b.c10,
   a.c00 * b.c11 + a.c11 * b.c00 + a.c10 * b.c01 - a.c01 * b.c10⟩

noncomputable def envAdd (a b : EnvElem) : EnvElem :=
  ⟨a.c00 + b.c00, a.c10 + b.c10, a.c01 + b.c01, a.c11 + b.c11⟩

noncomputable instance : Ring EnvElem where
  add := envAdd
  zero := ⟨0, 0, 0, 0⟩
  neg a := ⟨-a.c00, -a.c10, -a.c01, -a.c11⟩
  sub a b := ⟨a.c00 - b.c00, a.c10 - b.c10, a.c01 - b.c01, a.c11 - b.c11⟩
  nsmul n a := ⟨n • a.c00, n • a.c10, n • a.c01, n • a.c11⟩
  zsmul z a := ⟨z • a.c00, z • a.c10, z • a.c01, z • a.c11⟩
  mul := envMul
  one := ⟨1, 0, 0, 0⟩
  add_assoc _ _ _ :=
    EnvElem.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := EnvElem.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := EnvElem.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ :=
    EnvElem.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := EnvElem.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := EnvElem.ext
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := EnvElem.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ :=
    EnvElem.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := EnvElem.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := EnvElem.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := EnvElem.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  left_distrib a b c := EnvElem.ext
    (by change (envMul a (envAdd b c)).c00 = (envAdd (envMul a b) (envMul a c)).c00
        dsimp [envMul, envAdd]; ring)
    (by change (envMul a (envAdd b c)).c10 = (envAdd (envMul a b) (envMul a c)).c10
        dsimp [envMul, envAdd]; ring)
    (by change (envMul a (envAdd b c)).c01 = (envAdd (envMul a b) (envMul a c)).c01
        dsimp [envMul, envAdd]; ring)
    (by change (envMul a (envAdd b c)).c11 = (envAdd (envMul a b) (envMul a c)).c11
        dsimp [envMul, envAdd]; ring)
  right_distrib a b c := EnvElem.ext
    (by change (envMul (envAdd a b) c).c00 = (envAdd (envMul a c) (envMul b c)).c00
        dsimp [envMul, envAdd]; ring)
    (by change (envMul (envAdd a b) c).c10 = (envAdd (envMul a c) (envMul b c)).c10
        dsimp [envMul, envAdd]; ring)
    (by change (envMul (envAdd a b) c).c01 = (envAdd (envMul a c) (envMul b c)).c01
        dsimp [envMul, envAdd]; ring)
    (by change (envMul (envAdd a b) c).c11 = (envAdd (envMul a c) (envMul b c)).c11
        dsimp [envMul, envAdd]; ring)
  zero_mul a := EnvElem.ext
    (by change (envMul ⟨0, 0, 0, 0⟩ a).c00 = 0; dsimp [envMul]; ring)
    (by change (envMul ⟨0, 0, 0, 0⟩ a).c10 = 0; dsimp [envMul]; ring)
    (by change (envMul ⟨0, 0, 0, 0⟩ a).c01 = 0; dsimp [envMul]; ring)
    (by change (envMul ⟨0, 0, 0, 0⟩ a).c11 = 0; dsimp [envMul]; ring)
  mul_zero a := EnvElem.ext
    (by change (envMul a ⟨0, 0, 0, 0⟩).c00 = 0; dsimp [envMul]; ring)
    (by change (envMul a ⟨0, 0, 0, 0⟩).c10 = 0; dsimp [envMul]; ring)
    (by change (envMul a ⟨0, 0, 0, 0⟩).c01 = 0; dsimp [envMul]; ring)
    (by change (envMul a ⟨0, 0, 0, 0⟩).c11 = 0; dsimp [envMul]; ring)
  mul_assoc a b c := EnvElem.ext
    (by change (envMul (envMul a b) c).c00 = (envMul a (envMul b c)).c00; dsimp [envMul]; ring)
    (by change (envMul (envMul a b) c).c10 = (envMul a (envMul b c)).c10; dsimp [envMul]; ring)
    (by change (envMul (envMul a b) c).c01 = (envMul a (envMul b c)).c01; dsimp [envMul]; ring)
    (by change (envMul (envMul a b) c).c11 = (envMul a (envMul b c)).c11; dsimp [envMul]; ring)
  one_mul a := EnvElem.ext
    (by change (envMul ⟨1, 0, 0, 0⟩ a).c00 = a.c00; dsimp [envMul]; ring)
    (by change (envMul ⟨1, 0, 0, 0⟩ a).c10 = a.c10; dsimp [envMul]; ring)
    (by change (envMul ⟨1, 0, 0, 0⟩ a).c01 = a.c01; dsimp [envMul]; ring)
    (by change (envMul ⟨1, 0, 0, 0⟩ a).c11 = a.c11; dsimp [envMul]; ring)
  mul_one a := EnvElem.ext
    (by change (envMul a ⟨1, 0, 0, 0⟩).c00 = a.c00; dsimp [envMul]; ring)
    (by change (envMul a ⟨1, 0, 0, 0⟩).c10 = a.c10; dsimp [envMul]; ring)
    (by change (envMul a ⟨1, 0, 0, 0⟩).c01 = a.c01; dsimp [envMul]; ring)
    (by change (envMul a ⟨1, 0, 0, 0⟩).c11 = a.c11; dsimp [envMul]; ring)

lemma EnvElem.zero_c00 : (0 : EnvElem).c00 = 0 := rfl
lemma EnvElem.zero_c10 : (0 : EnvElem).c10 = 0 := rfl
lemma EnvElem.zero_c01 : (0 : EnvElem).c01 = 0 := rfl
lemma EnvElem.zero_c11 : (0 : EnvElem).c11 = 0 := rfl
lemma EnvElem.one_c00 : (1 : EnvElem).c00 = 1 := rfl
lemma EnvElem.one_c10 : (1 : EnvElem).c10 = 0 := rfl
lemma EnvElem.one_c01 : (1 : EnvElem).c01 = 0 := rfl
lemma EnvElem.one_c11 : (1 : EnvElem).c11 = 0 := rfl
lemma EnvElem.add_c00 (a b : EnvElem) : (a + b).c00 = a.c00 + b.c00 := rfl
lemma EnvElem.add_c10 (a b : EnvElem) : (a + b).c10 = a.c10 + b.c10 := rfl
lemma EnvElem.add_c01 (a b : EnvElem) : (a + b).c01 = a.c01 + b.c01 := rfl
lemma EnvElem.add_c11 (a b : EnvElem) : (a + b).c11 = a.c11 + b.c11 := rfl
lemma EnvElem.neg_c00 (a : EnvElem) : (-a).c00 = -a.c00 := rfl
lemma EnvElem.neg_c10 (a : EnvElem) : (-a).c10 = -a.c10 := rfl
lemma EnvElem.neg_c01 (a : EnvElem) : (-a).c01 = -a.c01 := rfl
lemma EnvElem.neg_c11 (a : EnvElem) : (-a).c11 = -a.c11 := rfl
lemma EnvElem.sub_c00 (a b : EnvElem) : (a - b).c00 = a.c00 - b.c00 := rfl
lemma EnvElem.sub_c10 (a b : EnvElem) : (a - b).c10 = a.c10 - b.c10 := rfl
lemma EnvElem.sub_c01 (a b : EnvElem) : (a - b).c01 = a.c01 - b.c01 := rfl
lemma EnvElem.sub_c11 (a b : EnvElem) : (a - b).c11 = a.c11 - b.c11 := rfl
lemma EnvElem.mul_c00 (a b : EnvElem) :
    (a * b).c00 = a.c00 * b.c00 + a.c10 * b.c10 - a.c01 * b.c01 + a.c11 * b.c11 := rfl
lemma EnvElem.mul_c10 (a b : EnvElem) :
    (a * b).c10 = a.c00 * b.c10 + a.c10 * b.c00 + a.c01 * b.c11 - a.c11 * b.c01 := rfl
lemma EnvElem.mul_c01 (a b : EnvElem) :
    (a * b).c01 = a.c00 * b.c01 + a.c01 * b.c00 + a.c10 * b.c11 - a.c11 * b.c10 := rfl
lemma EnvElem.mul_c11 (a b : EnvElem) :
    (a * b).c11 = a.c00 * b.c11 + a.c11 * b.c00 + a.c10 * b.c01 - a.c01 * b.c10 := rfl

noncomputable def polyEnv (p : Biv) : EnvElem := ⟨p, 0, 0, 0⟩

lemma polyEnv_c00 (p : Biv) : (polyEnv p).c00 = p := rfl
lemma polyEnv_c10 (p : Biv) : (polyEnv p).c10 = 0 := rfl
lemma polyEnv_c01 (p : Biv) : (polyEnv p).c01 = 0 := rfl
lemma polyEnv_c11 (p : Biv) : (polyEnv p).c11 = 0 := rfl

lemma polyEnv_add (p q : Biv) : polyEnv (p + q) = polyEnv p + polyEnv q :=
  EnvElem.ext rfl (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm

lemma polyEnv_mul_left (p : Biv) (a : EnvElem) :
    polyEnv p * a = ⟨p * a.c00, p * a.c10, p * a.c01, p * a.c11⟩ :=
  EnvElem.ext
    (by simp only [EnvElem.mul_c00, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)
    (by simp only [EnvElem.mul_c10, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)
    (by simp only [EnvElem.mul_c01, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)
    (by simp only [EnvElem.mul_c11, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)

lemma polyEnv_mul_right (a : EnvElem) (p : Biv) :
    a * polyEnv p = ⟨a.c00 * p, a.c10 * p, a.c01 * p, a.c11 * p⟩ :=
  EnvElem.ext
    (by simp only [EnvElem.mul_c00, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)
    (by simp only [EnvElem.mul_c10, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)
    (by simp only [EnvElem.mul_c01, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)
    (by simp only [EnvElem.mul_c11, polyEnv_c00, polyEnv_c10, polyEnv_c01, polyEnv_c11]; ring)

lemma polyEnv_comm (p : Biv) (a : EnvElem) : polyEnv p * a = a * polyEnv p := by
  rw [polyEnv_mul_left, polyEnv_mul_right]
  exact EnvElem.ext (mul_comm _ _) (mul_comm _ _) (mul_comm _ _) (mul_comm _ _)

lemma polyEnv_mul (p q : Biv) : polyEnv (p * q) = polyEnv p * polyEnv q := by
  rw [polyEnv_mul_left]
  exact EnvElem.ext rfl (mul_zero p).symm (mul_zero p).symm (mul_zero p).symm

noncomputable instance : Module ℚ EnvElem where
  smul q a := ⟨q • a.c00, q • a.c10, q • a.c01, q • a.c11⟩
  one_smul _ := EnvElem.ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ :=
    EnvElem.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := EnvElem.ext (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ :=
    EnvElem.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ :=
    EnvElem.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := EnvElem.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

lemma EnvElem.smul_c00 (q : ℚ) (a : EnvElem) : (q • a).c00 = q • a.c00 := rfl
lemma EnvElem.smul_c10 (q : ℚ) (a : EnvElem) : (q • a).c10 = q • a.c10 := rfl
lemma EnvElem.smul_c01 (q : ℚ) (a : EnvElem) : (q • a).c01 = q • a.c01 := rfl
lemma EnvElem.smul_c11 (q : ℚ) (a : EnvElem) : (q • a).c11 = q • a.c11 := rfl

noncomputable instance : Algebra ℚ EnvElem where
  algebraMap :=
    { toFun := fun q => polyEnv (MvPolynomial.C q)
      map_one' := EnvElem.ext MvPolynomial.C_1 rfl rfl rfl
      map_mul' := fun p q => by rw [map_mul, polyEnv_mul]
      map_zero' := EnvElem.ext MvPolynomial.C_0 rfl rfl rfl
      map_add' := fun p q => by rw [map_add, polyEnv_add] }
  commutes' q a := polyEnv_comm (MvPolynomial.C q) a
  smul_def' q a := by
    change EnvElem.mk (q • a.c00) (q • a.c10) (q • a.c01) (q • a.c11) =
      polyEnv (MvPolynomial.C q) * a
    rw [polyEnv_mul_left]
    exact EnvElem.ext (Algebra.smul_def q a.c00) (Algebra.smul_def q a.c10)
      (Algebra.smul_def q a.c01) (Algebra.smul_def q a.c11)

def envPart (i : ZMod 2) : Submodule ℚ EnvElem where
  carrier := if i = 0 then {a | a.c10 = 0 ∧ a.c01 = 0} else {a | a.c00 = 0 ∧ a.c11 = 0}
  add_mem' {a b} ha hb := by
    rcases zmod2_cases i with rfl | rfl
    · exact ⟨by change a.c10 + b.c10 = 0; rw [ha.1, hb.1, add_zero],
             by change a.c01 + b.c01 = 0; rw [ha.2, hb.2, add_zero]⟩
    · simp only [one_ne_zero, ↓reduceIte] at ha hb ⊢
      exact ⟨by change a.c00 + b.c00 = 0; rw [ha.1, hb.1, add_zero],
             by change a.c11 + b.c11 = 0; rw [ha.2, hb.2, add_zero]⟩
  zero_mem' := by
    rcases zmod2_cases i with rfl | rfl <;> simp [one_ne_zero] <;> exact ⟨rfl, rfl⟩
  smul_mem' q {a} ha := by
    rcases zmod2_cases i with rfl | rfl
    · exact ⟨by change q • a.c10 = 0; rw [ha.1, smul_zero],
             by change q • a.c01 = 0; rw [ha.2, smul_zero]⟩
    · simp only [one_ne_zero, ↓reduceIte] at ha ⊢
      exact ⟨by change q • a.c00 = 0; rw [ha.1, smul_zero],
             by change q • a.c11 = 0; rw [ha.2, smul_zero]⟩

lemma mem_envPart_zero (a : EnvElem) : a ∈ envPart 0 ↔ a.c10 = 0 ∧ a.c01 = 0 := Iff.rfl

lemma mem_envPart_one (a : EnvElem) : a ∈ envPart 1 ↔ a.c00 = 0 ∧ a.c11 = 0 := by
  change a ∈ (if (1 : ZMod 2) = 0 then ({b : EnvElem | b.c10 = 0 ∧ b.c01 = 0} : Set EnvElem)
    else {b | b.c00 = 0 ∧ b.c11 = 0}) ↔ _
  rw [if_neg one_ne_zero]; rfl

noncomputable def envD (n : ℕ) : EnvElem →ₗ[ℚ] EnvElem where
  toFun a := ⟨a.c10 * X1 ^ n + a.c01 * X2 ^ n, -a.c11 * X2 ^ n, a.c11 * X1 ^ n, 0⟩
  map_add' a b := EnvElem.ext
    (by simp only [EnvElem.add_c00, EnvElem.add_c10, EnvElem.add_c01]; ring)
    (by simp only [EnvElem.add_c10, EnvElem.add_c11]; ring)
    (by simp only [EnvElem.add_c01, EnvElem.add_c11]; ring)
    (add_zero 0).symm
  map_smul' q a := EnvElem.ext
    (by change q • a.c10 * X1 ^ n + q • a.c01 * X2 ^ n = q • (a.c10 * X1 ^ n + a.c01 * X2 ^ n)
        simp [smul_add])
    (by change -(q • a.c11) * X2 ^ n = q • (-a.c11 * X2 ^ n); simp)
    (by change q • a.c11 * X1 ^ n = q • (a.c11 * X1 ^ n); simp)
    (smul_zero q).symm

noncomputable def envDGA (n : ℕ) : Z2DGAlgebra.{0, 0} ℚ where
  Carrier := EnvElem
  part := envPart
  isInternal := isInternal_zmod2 envPart
    (fun a => ⟨⟨a.c00, 0, 0, a.c11⟩, ⟨rfl, rfl⟩, ⟨0, a.c10, a.c01, 0⟩,
      (mem_envPart_one _).mpr ⟨rfl, rfl⟩,
      EnvElem.ext (add_zero _) (zero_add _) (zero_add _) (add_zero _)⟩)
    (fun a h0 h1 => by
      rw [mem_envPart_one] at h1
      exact EnvElem.ext h1.1 h0.1 h0.2 h1.2)
  one_mem := ⟨rfl, rfl⟩
  mul_mem {i j a b} ha hb := by
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · rw [zero_add]; rw [mem_envPart_zero] at ha hb ⊢
      exact ⟨by simp [EnvElem.mul_c10, ha.1, ha.2, hb.1, hb.2],
             by simp [EnvElem.mul_c01, ha.1, ha.2, hb.1, hb.2]⟩
    · rw [zero_add]; rw [mem_envPart_zero] at ha; rw [mem_envPart_one] at hb ⊢
      exact ⟨by simp [EnvElem.mul_c00, ha.1, ha.2, hb.1, hb.2],
             by simp [EnvElem.mul_c11, ha.1, ha.2, hb.1, hb.2]⟩
    · rw [add_zero]; rw [mem_envPart_one] at ha; rw [mem_envPart_zero] at hb; rw [mem_envPart_one]
      exact ⟨by simp [EnvElem.mul_c00, ha.1, ha.2, hb.1, hb.2],
             by simp [EnvElem.mul_c11, ha.1, ha.2, hb.1, hb.2]⟩
    · rw [zmod2_add_self]; rw [mem_envPart_one] at ha hb; rw [mem_envPart_zero]
      exact ⟨by simp [EnvElem.mul_c10, ha.1, ha.2, hb.1, hb.2],
             by simp [EnvElem.mul_c01, ha.1, ha.2, hb.1, hb.2]⟩
  d := envD n
  d_mem {i a} ha := by
    rcases zmod2_cases i with rfl | rfl
    · rw [mem_envPart_zero] at ha; rw [zero_add, mem_envPart_one]
      exact ⟨by change a.c10 * X1 ^ n + a.c01 * X2 ^ n = 0; simp [ha.1, ha.2], rfl⟩
    · rw [mem_envPart_one] at ha; rw [zmod2_add_self, mem_envPart_zero]
      exact ⟨by change -a.c11 * X2 ^ n = 0; simp [ha.2],
             by change a.c11 * X1 ^ n = 0; simp [ha.2]⟩
  d_sq a := EnvElem.ext
    (by change -a.c11 * X2 ^ n * X1 ^ n + a.c11 * X1 ^ n * X2 ^ n = 0; ring)
    (by change -(0 : Biv) * X2 ^ n = 0; ring)
    (by change (0 : Biv) * X1 ^ n = 0; ring) rfl
  d_mul {i a} b ha := by
    rcases zmod2_cases i with rfl | rfl
    · rcases (mem_envPart_zero a).mp ha with ⟨ha10, ha01⟩
      rw [koszulSign_zero, one_zsmul]
      exact EnvElem.ext
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c00,
              EnvElem.mul_c00, EnvElem.mul_c10, EnvElem.mul_c01, ha10, ha01]; ring)
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c10,
              EnvElem.mul_c10, EnvElem.mul_c11, ha10, ha01]; ring)
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c01,
              EnvElem.mul_c01, EnvElem.mul_c11, ha10, ha01]; ring)
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c11,
              EnvElem.mul_c11, ha10, ha01]; ring)
    · rcases (mem_envPart_one a).mp ha with ⟨ha00, ha11⟩
      rw [koszulSign_one, neg_one_zsmul]
      exact EnvElem.ext
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c00,
              EnvElem.neg_c00, EnvElem.mul_c00, EnvElem.mul_c10, EnvElem.mul_c01, ha00, ha11]
            ring)
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c10,
              EnvElem.neg_c10, EnvElem.mul_c10, EnvElem.mul_c11, ha00, ha11]; ring)
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c01,
              EnvElem.neg_c01, EnvElem.mul_c01, EnvElem.mul_c11, ha00, ha11]; ring)
        (by simp only [envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.add_c11,
              EnvElem.neg_c11, EnvElem.mul_c11, ha00, ha11]; ring)

noncomputable def envInv : EnvElem →ₗ[ℚ] EnvElem where
  toFun a := ⟨a.c00, -a.c10, -a.c01, a.c11⟩
  map_add' a b := EnvElem.ext rfl (neg_add a.c10 b.c10) (neg_add a.c01 b.c01) rfl
  map_smul' q a := EnvElem.ext rfl (smul_neg q a.c10).symm (smul_neg q a.c01).symm rfl

lemma envInv_one : envInv 1 = 1 :=
  EnvElem.ext rfl neg_zero neg_zero rfl

lemma envInv_mul (a b : EnvElem) : envInv (a * b) = envInv a * envInv b :=
  EnvElem.ext
    (by simp only [envInv, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.mul_c00]; ring)
    (by simp only [envInv, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.mul_c10]; ring)
    (by simp only [envInv, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.mul_c01]; ring)
    (by simp only [envInv, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.mul_c11]; ring)

lemma envInv_mem {i : ZMod 2} {a : EnvElem} (ha : a ∈ envPart i) : envInv a ∈ envPart i := by
  rcases zmod2_cases i with rfl | rfl
  · rcases (mem_envPart_zero a).mp ha with ⟨h1, h2⟩
    exact ⟨by change -a.c10 = 0; simp [h1], by change -a.c01 = 0; simp [h2]⟩
  · rcases (mem_envPart_one a).mp ha with ⟨h1, h2⟩
    exact (mem_envPart_one _).mpr ⟨h1, h2⟩

lemma gradeInv_envElem {n : ℕ} (a : EnvElem) :
    gradeInv (envDGA n) a = envInv a := by
  have hsplit : a = ⟨a.c00, 0, 0, a.c11⟩ + ⟨0, a.c10, a.c01, 0⟩ :=
    EnvElem.ext (add_zero _).symm (zero_add _).symm (zero_add _).symm (add_zero _).symm
  have h0 : (⟨a.c00, 0, 0, a.c11⟩ : EnvElem) ∈ (envDGA n).part 0 := ⟨rfl, rfl⟩
  have h1 : (⟨0, a.c10, a.c01, 0⟩ : EnvElem) ∈ (envDGA n).part 1 :=
    (mem_envPart_one _).mpr ⟨rfl, rfl⟩
  have hsum : gradeInv (envDGA n) a =
      gradeInv (envDGA n) (⟨a.c00, 0, 0, a.c11⟩ : EnvElem) +
      gradeInv (envDGA n) (⟨0, a.c10, a.c01, 0⟩ : EnvElem) := by
    conv_lhs => rw [hsplit]
    exact (gradeInv (envDGA n)).map_add _ _
  rw [hsum, gradeInv_of_mem (envDGA n) h0, gradeInv_of_mem (envDGA n) h1,
    koszulSign_zero, koszulSign_one]
  change (1 : ℤ) • (⟨a.c00, 0, 0, a.c11⟩ : EnvElem) +
    (-1 : ℤ) • (⟨0, a.c10, a.c01, 0⟩ : EnvElem) = _
  rw [one_zsmul, neg_one_zsmul]
  exact EnvElem.ext (add_zero _) (zero_add _) (zero_add _) (add_zero _)

noncomputable def envEmbRaw : AlgElem →ₗ[ℚ] AlgElem →ₗ[ℚ] EnvElem where
  toFun a :=
    { toFun := fun b =>
        ⟨inlPoly a.f0 * inrPoly b.f0, inlPoly a.f1 * inrPoly b.f0,
         inlPoly a.f0 * inrPoly b.f1, inlPoly a.f1 * inrPoly b.f1⟩
      map_add' := fun b c => EnvElem.ext
        (by simp only [AlgElem.add_f0, EnvElem.add_c00, map_add, mul_add])
        (by simp only [AlgElem.add_f0, EnvElem.add_c10, map_add, mul_add])
        (by simp only [AlgElem.add_f1, EnvElem.add_c01, map_add, mul_add])
        (by simp only [AlgElem.add_f1, EnvElem.add_c11, map_add, mul_add])
      map_smul' := fun q b => EnvElem.ext
        (by simp [AlgElem.smul_f0, EnvElem.smul_c00])
        (by simp [AlgElem.smul_f0, EnvElem.smul_c10])
        (by simp [AlgElem.smul_f1, EnvElem.smul_c01])
        (by simp [AlgElem.smul_f1, EnvElem.smul_c11]) }
  map_add' a a' := LinearMap.ext fun b => EnvElem.ext
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          AlgElem.add_f0, EnvElem.add_c00, map_add, add_mul])
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          AlgElem.add_f1, EnvElem.add_c10, map_add, add_mul])
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          AlgElem.add_f0, EnvElem.add_c01, map_add, add_mul])
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          AlgElem.add_f1, EnvElem.add_c11, map_add, add_mul])
  map_smul' q a := LinearMap.ext fun b => EnvElem.ext
    (by simp [AlgElem.smul_f0, EnvElem.smul_c00])
    (by simp [AlgElem.smul_f1, EnvElem.smul_c10])
    (by simp [AlgElem.smul_f0, EnvElem.smul_c01])
    (by simp [AlgElem.smul_f1, EnvElem.smul_c11])

lemma envEmbRaw_c00 (a b : AlgElem) : (envEmbRaw a b).c00 = inlPoly a.f0 * inrPoly b.f0 := rfl
lemma envEmbRaw_c10 (a b : AlgElem) : (envEmbRaw a b).c10 = inlPoly a.f1 * inrPoly b.f0 := rfl
lemma envEmbRaw_c01 (a b : AlgElem) : (envEmbRaw a b).c01 = inlPoly a.f0 * inrPoly b.f1 := rfl
lemma envEmbRaw_c11 (a b : AlgElem) : (envEmbRaw a b).c11 = inlPoly a.f1 * inrPoly b.f1 := rfl

lemma envD_c00 (n : ℕ) (a : EnvElem) :
    (envD n a).c00 = a.c10 * X1 ^ n + a.c01 * X2 ^ n := rfl
lemma envD_c10 (n : ℕ) (a : EnvElem) : (envD n a).c10 = -a.c11 * X2 ^ n := rfl
lemma envD_c01 (n : ℕ) (a : EnvElem) : (envD n a).c01 = a.c11 * X1 ^ n := rfl
lemma envD_c11 (n : ℕ) (a : EnvElem) : (envD n a).c11 = 0 := rfl

lemma algD_f0 (n : ℕ) (a : AlgElem) : ((algDGA n).d a : AlgElem).f0 = a.f1 * X ^ n := rfl
lemma algD_f1 (n : ℕ) (a : AlgElem) : ((algDGA n).d a : AlgElem).f1 = 0 := rfl

noncomputable def envEmb (n : ℕ) :
    (algDGA n).Carrier →ₗ[ℚ] (algDGA n).Carrier →ₗ[ℚ] (envDGA n).Carrier :=
  envEmbRaw

lemma envEmb_apply (n : ℕ) (a b : (algDGA n).Carrier) :
    (envEmb n a b : EnvElem) = envEmbRaw a b := rfl

noncomputable def bivSlotTerm (n : ℕ) (u v : Bool) (s : Fin 2 →₀ ℕ) (q : ℚ) :
    TensorProduct ℚ (algDGA n).Carrier (algDGA n).Carrier :=
  q • TensorProduct.tmul ℚ
    (show (algDGA n).Carrier from if u then (⟨0, X ^ (s 0)⟩ : AlgElem) else ⟨X ^ (s 0), 0⟩)
    (show (algDGA n).Carrier from if v then (⟨0, X ^ (s 1)⟩ : AlgElem) else ⟨X ^ (s 1), 0⟩)

noncomputable def bivSlot (n : ℕ) (u v : Bool) :
    Biv →ₗ[ℚ] TensorProduct ℚ (algDGA n).Carrier (algDGA n).Carrier where
  toFun p := ∑ s ∈ p.support, bivSlotTerm n u v s (MvPolynomial.coeff s p)
  map_add' p₁ p₂ := by
    classical
    let S : Finset (Fin 2 →₀ ℕ) := p₁.support ∪ p₂.support
    have hs12 : ∑ s ∈ (p₁ + p₂).support, bivSlotTerm n u v s (MvPolynomial.coeff s (p₁ + p₂)) =
        ∑ s ∈ S, bivSlotTerm n u v s (MvPolynomial.coeff s (p₁ + p₂)) :=
      Finset.sum_subset MvPolynomial.support_add fun s _ hns => by
        rw [MvPolynomial.notMem_support_iff.mp hns]; exact zero_smul ℚ _
    have hs1 : ∑ s ∈ p₁.support, bivSlotTerm n u v s (MvPolynomial.coeff s p₁) =
        ∑ s ∈ S, bivSlotTerm n u v s (MvPolynomial.coeff s p₁) :=
      Finset.sum_subset Finset.subset_union_left fun s _ hns => by
        rw [MvPolynomial.notMem_support_iff.mp hns]; exact zero_smul ℚ _
    have hs2 : ∑ s ∈ p₂.support, bivSlotTerm n u v s (MvPolynomial.coeff s p₂) =
        ∑ s ∈ S, bivSlotTerm n u v s (MvPolynomial.coeff s p₂) :=
      Finset.sum_subset Finset.subset_union_right fun s _ hns => by
        rw [MvPolynomial.notMem_support_iff.mp hns]; exact zero_smul ℚ _
    rw [hs12, hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      rw [MvPolynomial.coeff_add]; exact add_smul _ _ _
  map_smul' c p := by
    dsimp only [RingHom.id_apply]
    have hs : ∑ s ∈ (c • p).support, bivSlotTerm n u v s (MvPolynomial.coeff s (c • p)) =
        ∑ s ∈ p.support, bivSlotTerm n u v s (MvPolynomial.coeff s (c • p)) :=
      Finset.sum_subset MvPolynomial.support_smul fun s _ hns => by
        rw [MvPolynomial.notMem_support_iff.mp hns]; exact zero_smul ℚ _
    rw [hs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    exact mul_smul c _ _

lemma bivSlot_monomial (n : ℕ) (u v : Bool) (s : Fin 2 →₀ ℕ) (q : ℚ) :
    bivSlot n u v (MvPolynomial.monomial s q) = bivSlotTerm n u v s q := by
  classical
  by_cases hq : q = 0
  · subst hq; simp [bivSlot, bivSlotTerm]
  · change ∑ t ∈ (MvPolynomial.monomial s q).support,
        bivSlotTerm n u v t (MvPolynomial.coeff t (MvPolynomial.monomial s q)) = _
    rw [MvPolynomial.support_monomial, if_neg hq, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

lemma bivSlot_monomial_mul (n : ℕ) (u v : Bool) (m₁ m₂ : ℕ) (p q : ℚ) :
    bivSlot n u v (inlPoly (monomial m₁ p) * inrPoly (monomial m₂ q)) =
      TensorProduct.tmul ℚ
        (if u then (⟨0, monomial m₁ p⟩ : AlgElem) else ⟨monomial m₁ p, 0⟩)
        (if v then (⟨0, monomial m₂ q⟩ : AlgElem) else ⟨monomial m₂ q, 0⟩) := by
  have h1 : inlPoly (monomial m₁ p) = MvPolynomial.monomial (Finsupp.single 0 m₁) p := by
    rw [inlPoly, aeval_monomial, X1, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
  have h2 : inrPoly (monomial m₂ q) = MvPolynomial.monomial (Finsupp.single 1 m₂) q := by
    rw [inrPoly, aeval_monomial, X2, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, h2, MvPolynomial.monomial_mul]
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 m₁ + Finsupp.single 1 m₂
  have hs0 : s 0 = m₁ := by simp [s]
  have hs1 : s 1 = m₂ := by simp [s]
  rw [bivSlot_monomial]
  unfold bivSlotTerm
  rw [hs0, hs1]
  have hmp : monomial m₁ p = p • (X ^ m₁ : Polynomial ℚ) := by
    rw [← C_mul_X_pow_eq_monomial, Algebra.smul_def, algebraMap_eq]
  have hmq : monomial m₂ q = q • (X ^ m₂ : Polynomial ℚ) := by
    rw [← C_mul_X_pow_eq_monomial, Algebra.smul_def, algebraMap_eq]
  have h1 : ∀ (b : Bool) (c : ℚ) (f : Polynomial ℚ),
      (show (algDGA n).Carrier from if b then (⟨0, c • f⟩ : AlgElem) else ⟨c • f, 0⟩) =
        c • (show (algDGA n).Carrier from if b then (⟨0, f⟩ : AlgElem) else ⟨f, 0⟩) := by
    intro b c f; cases b
    · exact AlgElem.ext rfl (smul_zero c).symm
    · exact AlgElem.ext (smul_zero c).symm rfl
  rw [hmp, hmq, mul_smul]
  symm
  calc TensorProduct.tmul ℚ
        (show (algDGA n).Carrier from
          if u then (⟨0, p • X ^ m₁⟩ : AlgElem) else ⟨p • X ^ m₁, 0⟩)
        (show (algDGA n).Carrier from
          if v then (⟨0, q • X ^ m₂⟩ : AlgElem) else ⟨q • X ^ m₂, 0⟩)
      = TensorProduct.tmul ℚ
          (p • (show (algDGA n).Carrier from
            if u then (⟨0, X ^ m₁⟩ : AlgElem) else ⟨X ^ m₁, 0⟩))
          (q • (show (algDGA n).Carrier from
            if v then (⟨0, X ^ m₂⟩ : AlgElem) else ⟨X ^ m₂, 0⟩)) :=
        by rw [h1 u p, h1 v q]
    _ = p • (q • TensorProduct.tmul ℚ
          (show (algDGA n).Carrier from
            if u then (⟨0, X ^ m₁⟩ : AlgElem) else ⟨X ^ m₁, 0⟩)
          (show (algDGA n).Carrier from
            if v then (⟨0, X ^ m₂⟩ : AlgElem) else ⟨X ^ m₂, 0⟩)) := by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_comm q p]

lemma bivSlot_poly_mul (n : ℕ) (u v : Bool) (f g : Polynomial ℚ) :
    bivSlot n u v (inlPoly f * inrPoly g) =
      TensorProduct.tmul ℚ
        (if u then (⟨0, f⟩ : AlgElem) else ⟨f, 0⟩)
        (if v then (⟨0, g⟩ : AlgElem) else ⟨g, 0⟩) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, add_mul, map_add, hf₁, hf₂]
    cases u <;> simp only [↓reduceIte, Bool.false_eq_true, ← TensorProduct.add_tmul] <;>
      exact congrArg (fun z => TensorProduct.tmul ℚ z _)
        (AlgElem.ext (by simp [AlgElem.add_f0]) (by simp [AlgElem.add_f1]))
  | monomial m₁ p =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ hg₁ hg₂ =>
      rw [map_add, mul_add, map_add, hg₁, hg₂]
      cases v <;> simp only [↓reduceIte, Bool.false_eq_true, ← TensorProduct.tmul_add] <;>
        exact congrArg (TensorProduct.tmul ℚ _)
          (AlgElem.ext (by simp [AlgElem.add_f0]) (by simp [AlgElem.add_f1]))
    | monomial m₂ q => exact bivSlot_monomial_mul n u v m₁ m₂ p q

lemma lift_bivSlot (n : ℕ) (u v : Bool) (p : Biv) :
    TensorProduct.lift (envEmb n) (bivSlot n u v p) =
      match u, v with
      | false, false => ⟨p, 0, 0, 0⟩
      | true, false => ⟨0, p, 0, 0⟩
      | false, true => ⟨0, 0, p, 0⟩
      | true, true => ⟨0, 0, 0, p⟩ := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    cases u <;> cases v <;>
      exact EnvElem.ext (by change _ + _ = _; simp) (by change _ + _ = _; simp)
        (by change _ + _ = _; simp) (by change _ + _ = _; simp)
  | monomial s q =>
    have hmon : MvPolynomial.monomial s q =
        q • (inlPoly (X ^ (s 0)) * inrPoly (X ^ (s 1))) := by
      have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i
        fin_cases i <;> simp
      conv_lhs => rw [hs]
      rw [inlPoly, inrPoly, map_pow, map_pow, aeval_X, aeval_X, X1, X2,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [bivSlot_monomial, bivSlotTerm, map_smul, TensorProduct.lift.tmul]
    cases u <;> cases v <;> dsimp only [↓reduceIte, Bool.false_eq_true]
    · change q • envEmbRaw ⟨X ^ s 0, 0⟩ ⟨X ^ s 1, 0⟩ = ⟨MvPolynomial.monomial s q, 0, 0, 0⟩
      exact EnvElem.ext hmon.symm (by simp [EnvElem.smul_c10, envEmbRaw_c10])
        (by simp [EnvElem.smul_c01, envEmbRaw_c01]) (by simp [EnvElem.smul_c11, envEmbRaw_c11])
    · change q • envEmbRaw ⟨X ^ s 0, 0⟩ ⟨0, X ^ s 1⟩ = ⟨0, 0, MvPolynomial.monomial s q, 0⟩
      exact EnvElem.ext (by simp [EnvElem.smul_c00, envEmbRaw_c00])
        (by simp [EnvElem.smul_c10, envEmbRaw_c10]) hmon.symm
        (by simp [EnvElem.smul_c11, envEmbRaw_c11])
    · change q • envEmbRaw ⟨0, X ^ s 0⟩ ⟨X ^ s 1, 0⟩ = ⟨0, MvPolynomial.monomial s q, 0, 0⟩
      exact EnvElem.ext (by simp [EnvElem.smul_c00, envEmbRaw_c00]) hmon.symm
        (by simp [EnvElem.smul_c01, envEmbRaw_c01]) (by simp [EnvElem.smul_c11, envEmbRaw_c11])
    · change q • envEmbRaw ⟨0, X ^ s 0⟩ ⟨0, X ^ s 1⟩ = ⟨0, 0, 0, MvPolynomial.monomial s q⟩
      exact EnvElem.ext (by simp [EnvElem.smul_c00, envEmbRaw_c00])
        (by simp [EnvElem.smul_c10, envEmbRaw_c10]) (by simp [EnvElem.smul_c01, envEmbRaw_c01])
        hmon.symm

lemma isEnveloping_envDGA (n : ℕ) : IsEnvelopingAlgebra (algDGA n) (envDGA n) (envEmb n) where
  lift_bijective := by
    let inv : (envDGA n).Carrier →ₗ[ℚ] TensorProduct ℚ (algDGA n).Carrier (algDGA n).Carrier :=
      { toFun := fun e =>
          bivSlot n false false e.c00 + bivSlot n true false e.c10 +
          bivSlot n false true e.c01 + bivSlot n true true e.c11
        map_add' := fun a b => by
          change bivSlot n false false (a.c00 + b.c00) + bivSlot n true false (a.c10 + b.c10) +
            bivSlot n false true (a.c01 + b.c01) + bivSlot n true true (a.c11 + b.c11) = _
          simp only [map_add]; abel
        map_smul' := fun q a => by
          change bivSlot n false false (q • a.c00) + bivSlot n true false (q • a.c10) +
            bivSlot n false true (q • a.c01) + bivSlot n true true (q • a.c11) =
            q • (bivSlot n false false a.c00 + bivSlot n true false a.c10 +
              bivSlot n false true a.c01 + bivSlot n true true a.c11)
          simp only [map_smul, smul_add] }
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun t => ?_, fun e => ?_⟩
    · have hcomp : inv.comp (TensorProduct.lift (envEmb n)) = LinearMap.id := by
        apply TensorProduct.ext'
        intro a b
        change bivSlot n false false (inlPoly a.f0 * inrPoly b.f0) +
            bivSlot n true false (inlPoly a.f1 * inrPoly b.f0) +
            bivSlot n false true (inlPoly a.f0 * inrPoly b.f1) +
            bivSlot n true true (inlPoly a.f1 * inrPoly b.f1) = TensorProduct.tmul ℚ a b
        rw [bivSlot_poly_mul, bivSlot_poly_mul, bivSlot_poly_mul, bivSlot_poly_mul]
        dsimp only [↓reduceIte, Bool.false_eq_true]
        have ha : a = (⟨a.f0, 0⟩ : (algDGA n).Carrier) + (⟨0, a.f1⟩ : (algDGA n).Carrier) :=
          AlgElem.ext (add_zero _).symm (zero_add _).symm
        have hb : b = (⟨b.f0, 0⟩ : (algDGA n).Carrier) + (⟨0, b.f1⟩ : (algDGA n).Carrier) :=
          AlgElem.ext (add_zero _).symm (zero_add _).symm
        conv_rhs => rw [ha, hb]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      exact LinearMap.congr_fun hcomp t
    · change TensorProduct.lift (envEmb n) (bivSlot n false false e.c00 +
        bivSlot n true false e.c10 + bivSlot n false true e.c01 + bivSlot n true true e.c11) = e
      rw [map_add, map_add, map_add, lift_bivSlot, lift_bivSlot, lift_bivSlot, lift_bivSlot]
      exact EnvElem.ext (by change e.c00 + 0 + 0 + 0 = e.c00; simp)
        (by change 0 + e.c10 + 0 + 0 = e.c10; simp)
        (by change 0 + 0 + e.c01 + 0 = e.c01; simp)
        (by change 0 + 0 + 0 + e.c11 = e.c11; simp)
  part_eq m := by
    apply le_antisymm
    · intro e he
      have hmem_slot : ∀ (u v : Bool) (p : Biv),
          let i : ZMod 2 := if u then 1 else 0
          let j : ZMod 2 := if v then 1 else 0
          (match u, v with
           | false, false => (⟨p, 0, 0, 0⟩ : EnvElem)
           | true, false => ⟨0, p, 0, 0⟩
           | false, true => ⟨0, 0, p, 0⟩
           | true, true => ⟨0, 0, 0, p⟩) ∈
            Submodule.map₂ (envEmb n) ((algDGA n).part i) ((algDGA n).part j) := by
        intro u v p
        induction p using MvPolynomial.induction_on' with
        | add p q hp hq =>
          have hadd := Submodule.add_mem _ hp hq
          cases u <;> cases v <;>
            (convert hadd using 1; exact EnvElem.ext (by change _ = _ + _; simp)
              (by change _ = _ + _; simp) (by change _ = _ + _; simp)
              (by change _ = _ + _; simp))
        | monomial s q =>
          have hmon : MvPolynomial.monomial s q =
              inlPoly (C q * X ^ (s 0)) * inrPoly (X ^ (s 1)) := by
            have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
              ext idx; fin_cases idx <;> simp
            conv_lhs => rw [hs]
            rw [inlPoly, inrPoly, map_mul, map_pow, map_pow, aeval_C, aeval_X, aeval_X,
              MvPolynomial.algebraMap_eq, X1, X2, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.X_pow_eq_monomial, mul_assoc, MvPolynomial.monomial_mul,
              one_mul, MvPolynomial.C_mul_monomial, mul_one]
          cases u <;> cases v
          · have heq : envEmb n ⟨C q * X ^ (s 0), 0⟩ ⟨X ^ (s 1), 0⟩ =
                (show (envDGA n).Carrier from ⟨MvPolynomial.monomial s q, 0, 0, 0⟩) :=
              EnvElem.ext hmon.symm (by change inlPoly 0 * _ = 0; simp)
                (by change _ * inrPoly 0 = 0; simp) (by change inlPoly 0 * _ = 0; simp)
            change (show (envDGA n).Carrier from ⟨MvPolynomial.monomial s q, 0, 0, 0⟩) ∈
              Submodule.map₂ (envEmb n) ((algDGA n).part 0) ((algDGA n).part 0)
            rw [← heq]
            exact Submodule.apply_mem_map₂ (envEmb n)
              (show (⟨C q * X ^ (s 0), 0⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 0 from rfl)
              (show (⟨X ^ (s 1), 0⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 0 from rfl)
          · have heq : envEmb n ⟨C q * X ^ (s 0), 0⟩ ⟨0, X ^ (s 1)⟩ =
                (show (envDGA n).Carrier from ⟨0, 0, MvPolynomial.monomial s q, 0⟩) :=
              EnvElem.ext (by change _ * inrPoly 0 = 0; simp)
                (by change inlPoly 0 * _ = 0; simp) hmon.symm
                (by change inlPoly 0 * _ = 0; simp)
            change (show (envDGA n).Carrier from ⟨0, 0, MvPolynomial.monomial s q, 0⟩) ∈
              Submodule.map₂ (envEmb n) ((algDGA n).part 0) ((algDGA n).part 1)
            rw [← heq]
            exact Submodule.apply_mem_map₂ (envEmb n)
              (show (⟨C q * X ^ (s 0), 0⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 0 from rfl)
              (show (⟨0, X ^ (s 1)⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 1 from
                (mem_algPart_one _).mpr rfl)
          · have heq : envEmb n ⟨0, C q * X ^ (s 0)⟩ ⟨X ^ (s 1), 0⟩ =
                (show (envDGA n).Carrier from ⟨0, MvPolynomial.monomial s q, 0, 0⟩) :=
              EnvElem.ext (by change inlPoly 0 * _ = 0; simp) hmon.symm
                (by change inlPoly 0 * _ = 0; simp) (by change _ * inrPoly 0 = 0; simp)
            change (show (envDGA n).Carrier from ⟨0, MvPolynomial.monomial s q, 0, 0⟩) ∈
              Submodule.map₂ (envEmb n) ((algDGA n).part 1) ((algDGA n).part 0)
            rw [← heq]
            exact Submodule.apply_mem_map₂ (envEmb n)
              (show (⟨0, C q * X ^ (s 0)⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 1 from
                (mem_algPart_one _).mpr rfl)
              (show (⟨X ^ (s 1), 0⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 0 from rfl)
          · have heq : envEmb n ⟨0, C q * X ^ (s 0)⟩ ⟨0, X ^ (s 1)⟩ =
                (show (envDGA n).Carrier from ⟨0, 0, 0, MvPolynomial.monomial s q⟩) :=
              EnvElem.ext (by change inlPoly 0 * _ = 0; simp)
                (by change _ * inrPoly 0 = 0; simp) (by change inlPoly 0 * _ = 0; simp)
                hmon.symm
            change (show (envDGA n).Carrier from ⟨0, 0, 0, MvPolynomial.monomial s q⟩) ∈
              Submodule.map₂ (envEmb n) ((algDGA n).part 1) ((algDGA n).part 1)
            rw [← heq]
            exact Submodule.apply_mem_map₂ (envEmb n)
              (show (⟨0, C q * X ^ (s 0)⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 1 from
                (mem_algPart_one _).mpr rfl)
              (show (⟨0, X ^ (s 1)⟩ : (algDGA n).Carrier) ∈ (algDGA n).part 1 from
                (mem_algPart_one _).mpr rfl)
      rcases zmod2_cases m with rfl | rfl
      · rcases he with ⟨h10, h01⟩
        have heq : e = (show (envDGA n).Carrier from ⟨e.c00, 0, 0, 0⟩) +
            (show (envDGA n).Carrier from ⟨0, 0, 0, e.c11⟩) :=
          EnvElem.ext (add_zero _).symm (h10.trans (add_zero 0).symm)
            (h01.trans (add_zero 0).symm) (zero_add _).symm
        rw [heq]
        refine Submodule.add_mem _
          (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 1 ?_)
        · simpa using hmem_slot false false e.c00
        · simpa [zmod2_sub_eq_add] using hmem_slot true true e.c11
      · rcases (mem_envPart_one e).mp he with ⟨h00, h11⟩
        have heq : e = (show (envDGA n).Carrier from ⟨0, 0, e.c01, 0⟩) +
            (show (envDGA n).Carrier from ⟨0, e.c10, 0, 0⟩) :=
          EnvElem.ext (h00.trans (add_zero 0).symm) (zero_add _).symm
            (add_zero _).symm (h11.trans (add_zero 0).symm)
        rw [heq]
        refine Submodule.add_mem _
          (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 1 ?_)
        · simpa [zmod2_sub_eq_add] using hmem_slot false true e.c01
        · simpa using hmem_slot true false e.c10
    · refine iSup_le fun i => Submodule.map₂_le.mpr fun a ha b hb => ?_
      rcases zmod2_cases m with rfl | rfl <;> rcases zmod2_cases i with rfl | rfl
      · simp only [sub_zero] at hb
        exact ⟨by change inlPoly a.f1 * inrPoly b.f0 = 0; rw [ha, map_zero, zero_mul],
               by change inlPoly a.f0 * inrPoly b.f1 = 0; rw [hb, map_zero, mul_zero]⟩
      · rw [zmod2_sub_eq_add, zero_add] at hb
        have ha' : a.f0 = 0 := (mem_algPart_one a).mp ha
        have hb' : b.f0 = 0 := (mem_algPart_one b).mp hb
        exact ⟨by change inlPoly a.f1 * inrPoly b.f0 = 0; rw [hb', map_zero, mul_zero],
               by change inlPoly a.f0 * inrPoly b.f1 = 0; rw [ha', map_zero, zero_mul]⟩
      · rw [sub_zero] at hb
        have hb' : b.f0 = 0 := (mem_algPart_one b).mp hb
        exact (mem_envPart_one (envEmbRaw a b)).mpr
          ⟨by change inlPoly a.f0 * inrPoly b.f0 = 0; rw [hb', map_zero, mul_zero],
               by change inlPoly a.f1 * inrPoly b.f1 = 0; rw [ha, map_zero, zero_mul]⟩
      · rw [sub_self] at hb
        have ha' : a.f0 = 0 := (mem_algPart_one a).mp ha
        exact (mem_envPart_one (envEmbRaw a b)).mpr
          ⟨by change inlPoly a.f0 * inrPoly b.f0 = 0; rw [ha', map_zero, zero_mul],
               by change inlPoly a.f1 * inrPoly b.f1 = 0; rw [hb, map_zero, mul_zero]⟩
  one_eq := EnvElem.ext (by change inlPoly 1 * inrPoly 1 = 1; simp)
    (by change inlPoly 0 * inrPoly 1 = 0; simp)
    (by change inlPoly 1 * inrPoly 0 = 0; simp)
    (by change inlPoly 0 * inrPoly 0 = 0; simp)
  mul_eq {i₁ j₁ i₂ j₂ a₁ b₁ a₂ b₂} _ hb₁ ha₂ hb₂ := by
    have hpos : ∀ (x₁ y₁ x₂ y₂ : AlgElem),
        y₁.f1 = 0 ∨ (x₂.f1 = 0 ∧ y₂.f1 = 0) ∨ (x₂.f0 = 0 ∧ y₂.f0 = 0) →
        envEmbRaw x₁ y₁ * envEmbRaw x₂ y₂ = envEmbRaw (x₁ * x₂) (y₂ * y₁) := by
      intro x₁ y₁ x₂ y₂ h
      rcases h with h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · refine EnvElem.ext ?_ ?_ ?_ ?_ <;>
          (simp only [EnvElem.mul_c00, EnvElem.mul_c10, EnvElem.mul_c01, EnvElem.mul_c11,
            envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
            AlgElem.mul_f0, AlgElem.mul_f1, h1, map_zero, map_add, map_mul]; ring)
      · refine EnvElem.ext ?_ ?_ ?_ ?_ <;>
          (simp only [EnvElem.mul_c00, EnvElem.mul_c10, EnvElem.mul_c01, EnvElem.mul_c11,
            envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
            AlgElem.mul_f0, AlgElem.mul_f1, h2, h3, map_zero, map_add, map_mul]; ring)
      · refine EnvElem.ext ?_ ?_ ?_ ?_ <;>
          (simp only [EnvElem.mul_c00, EnvElem.mul_c10, EnvElem.mul_c01, EnvElem.mul_c11,
            envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
            AlgElem.mul_f0, AlgElem.mul_f1, h2, h3, map_zero, map_add, map_mul]; ring)
    have hneg : ∀ (x₁ y₁ x₂ y₂ : AlgElem),
        (y₁.f0 = 0 ∧ x₂.f0 = 0 ∧ y₂.f1 = 0) ∨ (y₁.f0 = 0 ∧ x₂.f1 = 0 ∧ y₂.f0 = 0) →
        envEmbRaw x₁ y₁ * envEmbRaw x₂ y₂ = -(envEmbRaw (x₁ * x₂) (y₂ * y₁)) := by
      intro x₁ y₁ x₂ y₂ h
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        (refine EnvElem.ext ?_ ?_ ?_ ?_ <;>
          (simp only [EnvElem.mul_c00, EnvElem.mul_c10, EnvElem.mul_c01, EnvElem.mul_c11,
            EnvElem.neg_c00, EnvElem.neg_c10, EnvElem.neg_c01, EnvElem.neg_c11,
            envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
            AlgElem.mul_f0, AlgElem.mul_f1, h1, h2, h3, map_zero, map_add, map_mul]; ring))
    rcases zmod2_cases j₁ with rfl | rfl
    · simp only [koszulPairSign_zero_left, mul_one, one_zsmul]
      exact hpos a₁ b₁ a₂ b₂ (.inl hb₁)
    · rcases zmod2_cases i₂ with rfl | rfl <;> rcases zmod2_cases j₂ with rfl | rfl
      · rw [koszulPairSign_zero_right, mul_one, one_zsmul]
        exact hpos a₁ b₁ a₂ b₂ (.inr (.inl ⟨ha₂, hb₂⟩))
      · rw [koszulPairSign_zero_right, koszulPairSign_one_one, one_mul, neg_one_zsmul]
        exact hneg a₁ b₁ a₂ b₂
          (.inr ⟨(mem_algPart_one b₁).mp hb₁, ha₂, (mem_algPart_one b₂).mp hb₂⟩)
      · rw [koszulPairSign_one_one, koszulPairSign_zero_right, mul_one, neg_one_zsmul]
        exact hneg a₁ b₁ a₂ b₂
          (.inl ⟨(mem_algPart_one b₁).mp hb₁, (mem_algPart_one a₂).mp ha₂, hb₂⟩)
      · have hm1 : (-1 : ℤ) * (-1 : ℤ) = 1 := by ring
        rw [koszulPairSign_one_one, hm1, one_zsmul]
        exact hpos a₁ b₁ a₂ b₂
          (.inr (.inr ⟨(mem_algPart_one a₂).mp ha₂, (mem_algPart_one b₂).mp hb₂⟩))
  d_eq {i j a b} ha hb := by
    have hinlX : inlPoly (X ^ n) = X1 ^ n := by simp [inlPoly]
    have hinrX : inrPoly (X ^ n) = X2 ^ n := by simp [inrPoly]
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · have ha' : a.f1 = 0 := ha
      have hb' : b.f1 = 0 := hb
      rw [koszulSign_zero, one_zsmul]
      change envD n (envEmbRaw a b) =
        envEmbRaw ⟨a.f1 * X ^ n, 0⟩ b + envEmbRaw a ⟨b.f1 * X ^ n, 0⟩
      exact EnvElem.ext
        (by simp [EnvElem.add_c00, envD_c00, envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, ha', hb'])
        (by simp [EnvElem.add_c10, envD_c10, envEmbRaw_c10, envEmbRaw_c11, ha', hb'])
        (by simp [EnvElem.add_c01, envD_c01, envEmbRaw_c01, envEmbRaw_c11, ha', hb'])
        (by simp [EnvElem.add_c11, envD_c11, envEmbRaw_c11])
    · have ha' : a.f1 = 0 := ha
      rw [koszulSign_zero, one_zsmul]
      change envD n (envEmbRaw a b) =
        envEmbRaw ⟨a.f1 * X ^ n, 0⟩ b + envEmbRaw a ⟨b.f1 * X ^ n, 0⟩
      exact EnvElem.ext
        (by rw [EnvElem.add_c00, envD_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c00,
              envEmbRaw_c00, ha', zero_mul, map_zero inlPoly, map_mul inrPoly, hinrX]; ring)
        (by rw [EnvElem.add_c10, envD_c10, envEmbRaw_c11, envEmbRaw_c10, envEmbRaw_c10,
              ha', map_zero inlPoly]; ring)
        (by rw [EnvElem.add_c01, envD_c01, envEmbRaw_c11, envEmbRaw_c01, envEmbRaw_c01,
              ha', zero_mul, map_zero inlPoly, map_zero inrPoly]; ring)
        (by rw [EnvElem.add_c11, envD_c11, envEmbRaw_c11, envEmbRaw_c11,
              map_zero inlPoly, map_zero inrPoly]; ring)
    · have ha' : a.f0 = 0 := (mem_algPart_one a).mp ha
      have hb' : b.f1 = 0 := hb
      rw [koszulSign_one, neg_one_zsmul]
      change envD n (envEmbRaw a b) =
        envEmbRaw ⟨a.f1 * X ^ n, 0⟩ b + -(envEmbRaw a ⟨b.f1 * X ^ n, 0⟩)
      exact EnvElem.ext
        (by rw [EnvElem.add_c00, EnvElem.neg_c00, envD_c00, envEmbRaw_c10, envEmbRaw_c01,
              envEmbRaw_c00, envEmbRaw_c00, ha', map_zero inlPoly, map_mul inlPoly, hinlX]; ring)
        (by rw [EnvElem.add_c10, EnvElem.neg_c10, envD_c10, envEmbRaw_c11, envEmbRaw_c10,
              envEmbRaw_c10, hb', zero_mul, map_zero inlPoly, map_zero inrPoly]; ring)
        (by rw [EnvElem.add_c01, EnvElem.neg_c01, envD_c01, envEmbRaw_c11, envEmbRaw_c01,
              envEmbRaw_c01, hb', map_zero inrPoly]; ring)
        (by rw [EnvElem.add_c11, EnvElem.neg_c11, envD_c11, envEmbRaw_c11, envEmbRaw_c11,
              map_zero inlPoly, map_zero inrPoly]; ring)
    · have ha' : a.f0 = 0 := (mem_algPart_one a).mp ha
      have hb' : b.f0 = 0 := (mem_algPart_one b).mp hb
      rw [koszulSign_one, neg_one_zsmul]
      change envD n (envEmbRaw a b) =
        envEmbRaw ⟨a.f1 * X ^ n, 0⟩ b + -(envEmbRaw a ⟨b.f1 * X ^ n, 0⟩)
      exact EnvElem.ext
        (by rw [EnvElem.add_c00, EnvElem.neg_c00, envD_c00, envEmbRaw_c10, envEmbRaw_c01,
              envEmbRaw_c00, envEmbRaw_c00, ha', hb', map_zero inlPoly, map_zero inrPoly]; ring)
        (by rw [EnvElem.add_c10, EnvElem.neg_c10, envD_c10, envEmbRaw_c11, envEmbRaw_c10,
              envEmbRaw_c10, map_zero inlPoly, map_mul inrPoly, hinrX]; ring)
        (by rw [EnvElem.add_c01, EnvElem.neg_c01, envD_c01, envEmbRaw_c11, envEmbRaw_c01,
              envEmbRaw_c01, map_zero inrPoly, map_mul inlPoly, hinlX]; ring)
        (by rw [EnvElem.add_c11, EnvElem.neg_c11, envD_c11, envEmbRaw_c11, envEmbRaw_c11,
              map_zero inlPoly, map_zero inrPoly]; ring)

noncomputable def diagAct (e : EnvElem) (m : AlgElem) : AlgElem :=
  ⟨(diagEval e.c00 + diagEval e.c11) * m.f0 + (diagEval e.c10 - diagEval e.c01) * m.f1,
   (diagEval e.c10 + diagEval e.c01) * m.f0 + (diagEval e.c00 - diagEval e.c11) * m.f1⟩

lemma diagAct_f0 (e : EnvElem) (m : AlgElem) :
    (diagAct e m).f0 =
      (diagEval e.c00 + diagEval e.c11) * m.f0 + (diagEval e.c10 - diagEval e.c01) * m.f1 := rfl
lemma diagAct_f1 (e : EnvElem) (m : AlgElem) :
    (diagAct e m).f1 =
      (diagEval e.c10 + diagEval e.c01) * m.f0 + (diagEval e.c00 - diagEval e.c11) * m.f1 := rfl

lemma diagMod_d_smul_aux (n : ℕ) (i : ZMod 2) (r : EnvElem) (m : AlgElem) (hr : r ∈ envPart i) :
    (⟨(diagAct r m).f1 * X ^ n, 0⟩ : AlgElem) =
      diagAct (envD n r) m + koszulSign i • diagAct r ⟨m.f1 * X ^ n, 0⟩ := by
  have hd1 : diagEval (X1 ^ n) = X ^ n := by rw [map_pow, diagEval_X1]
  have hd2 : diagEval (X2 ^ n) = X ^ n := by rw [map_pow, diagEval_X2]
  have hnf0 : ∀ a : AlgElem, (-a).f0 = -a.f0 := fun _ => rfl
  have hnf1 : ∀ a : AlgElem, (-a).f1 = -a.f1 := fun _ => rfl
  rcases zmod2_cases i with rfl | rfl
  · rcases (mem_envPart_zero r).mp hr with ⟨hr10, hr01⟩
    rw [koszulSign_zero, one_zsmul]
    refine AlgElem.ext ?_ ?_
    · rw [AlgElem.add_f0, diagAct_f1, diagAct_f0, diagAct_f0,
        envD_c00, envD_c10, envD_c01, envD_c11, hr10, hr01, zero_mul, zero_mul, add_zero,
        map_zero diagEval, map_mul diagEval, map_mul diagEval, map_neg diagEval, hd1, hd2]
      dsimp only; ring
    · dsimp only
      rw [AlgElem.add_f1, diagAct_f1, diagAct_f1,
        envD_c00, envD_c10, envD_c01, envD_c11, hr10, hr01, zero_mul, zero_mul, add_zero,
        map_zero diagEval, map_mul diagEval, map_mul diagEval, map_neg diagEval, hd1, hd2]
      dsimp only; ring
  · rcases (mem_envPart_one r).mp hr with ⟨hr00, hr11⟩
    rw [koszulSign_one, neg_one_zsmul]
    refine AlgElem.ext ?_ ?_
    · rw [AlgElem.add_f0, hnf0, diagAct_f1, diagAct_f0, diagAct_f0,
        envD_c00, envD_c10, envD_c01, envD_c11, hr00, hr11, neg_zero, zero_mul, zero_mul,
        map_zero diagEval, map_add diagEval, map_mul diagEval, map_mul diagEval, hd1, hd2]
      dsimp only; ring
    · dsimp only
      rw [AlgElem.add_f1, hnf1, diagAct_f1, diagAct_f1,
        envD_c00, envD_c10, envD_c01, envD_c11, hr00, hr11, neg_zero, zero_mul, zero_mul,
        map_zero diagEval, map_add diagEval, map_mul diagEval, map_mul diagEval, hd1, hd2]
      dsimp only; ring

noncomputable def diagMod (n : ℕ) : Z2DGModule.{0, 0, 0} (envDGA n) :=
  letI modE0 : Module EnvElem AlgElem :=
    { smul := diagAct
      one_smul := fun m => AlgElem.ext
        (by change (diagEval 1 + diagEval 0) * m.f0 + (diagEval 0 - diagEval 0) * m.f1 = m.f0
            simp)
        (by change (diagEval 0 + diagEval 0) * m.f0 + (diagEval 1 - diagEval 0) * m.f1 = m.f1
            simp)
      mul_smul := fun a b m => AlgElem.ext
        (by change (diagAct (a * b) m).f0 = (diagAct a (diagAct b m)).f0
            simp only [diagAct_f0, diagAct_f1, EnvElem.mul_c00, EnvElem.mul_c10,
              EnvElem.mul_c01, EnvElem.mul_c11, map_add, map_sub, map_mul]; ring)
        (by change (diagAct (a * b) m).f1 = (diagAct a (diagAct b m)).f1
            simp only [diagAct_f0, diagAct_f1, EnvElem.mul_c00, EnvElem.mul_c10,
              EnvElem.mul_c01, EnvElem.mul_c11, map_add, map_sub, map_mul]; ring)
      smul_zero := fun a => AlgElem.ext
        (by change (diagAct a 0).f0 = 0; simp [diagAct_f0, AlgElem.zero_f0, AlgElem.zero_f1])
        (by change (diagAct a 0).f1 = 0; simp [diagAct_f1, AlgElem.zero_f0, AlgElem.zero_f1])
      smul_add := fun a m₁ m₂ => AlgElem.ext
        (by change (diagAct a (m₁ + m₂)).f0 = (diagAct a m₁).f0 + (diagAct a m₂).f0
            simp only [diagAct_f0, AlgElem.add_f0, AlgElem.add_f1]; ring)
        (by change (diagAct a (m₁ + m₂)).f1 = (diagAct a m₁).f1 + (diagAct a m₂).f1
            simp only [diagAct_f1, AlgElem.add_f0, AlgElem.add_f1]; ring)
      add_smul := fun a b m => AlgElem.ext
        (by change (diagAct (a + b) m).f0 = (diagAct a m).f0 + (diagAct b m).f0
            simp only [diagAct_f0, EnvElem.add_c00, EnvElem.add_c10, EnvElem.add_c01,
              EnvElem.add_c11, map_add]; ring)
        (by change (diagAct (a + b) m).f1 = (diagAct a m).f1 + (diagAct b m).f1
            simp only [diagAct_f1, EnvElem.add_c00, EnvElem.add_c10, EnvElem.add_c01,
              EnvElem.add_c11, map_add]; ring)
      zero_smul := fun m => AlgElem.ext
        (by change (diagAct 0 m).f0 = 0
            simp [diagAct_f0, EnvElem.zero_c00, EnvElem.zero_c10, EnvElem.zero_c01,
              EnvElem.zero_c11])
        (by change (diagAct 0 m).f1 = 0
            simp [diagAct_f1, EnvElem.zero_c00, EnvElem.zero_c10, EnvElem.zero_c01,
              EnvElem.zero_c11]) }
  letI modE : Module (envDGA n).Carrier AlgElem := modE0
  letI tow0 : IsScalarTower ℚ EnvElem AlgElem :=
    ⟨fun q a m => AlgElem.ext
      (by change (diagAct (q • a) m).f0 = q • (diagAct a m).f0
          simp only [diagAct_f0, EnvElem.smul_c00, EnvElem.smul_c10,
            EnvElem.smul_c01, EnvElem.smul_c11, map_smul, add_mul, sub_mul,
            smul_add, smul_sub, smul_mul_assoc])
      (by change (diagAct (q • a) m).f1 = q • (diagAct a m).f1
          simp only [diagAct_f1, EnvElem.smul_c00, EnvElem.smul_c10,
            EnvElem.smul_c01, EnvElem.smul_c11, map_smul, add_mul, sub_mul,
            smul_add, smul_sub, smul_mul_assoc])⟩
  letI : IsScalarTower ℚ (envDGA n).Carrier AlgElem := tow0
  { Carrier := AlgElem
    moduleBase := instModuleRatAlgElem
    module := modE
    part := algPart
    isInternal := (algDGA n).isInternal
    smul_mem := fun {i j r m} hr hm => by
      rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
      · rcases hr with ⟨hr10, hr01⟩
        change (diagEval r.c10 + diagEval r.c01) * m.f0 +
          (diagEval r.c00 - diagEval r.c11) * m.f1 = 0
        have hm' : m.f1 = 0 := hm
        simp [hr10, hr01, hm']
      · rcases hr with ⟨hr10, hr01⟩
        rw [zero_add]; rw [mem_algPart_one] at hm ⊢
        change (diagEval r.c00 + diagEval r.c11) * m.f0 +
          (diagEval r.c10 - diagEval r.c01) * m.f1 = 0
        simp [hr10, hr01, hm]
      · rcases (mem_envPart_one r).mp hr with ⟨hr00, hr11⟩
        have hm' : m.f1 = 0 := hm
        rw [add_zero, mem_algPart_one]
        change (diagEval r.c00 + diagEval r.c11) * m.f0 +
          (diagEval r.c10 - diagEval r.c01) * m.f1 = 0
        simp [hr00, hr11, hm']
      · rcases (mem_envPart_one r).mp hr with ⟨hr00, hr11⟩
        rw [mem_algPart_one] at hm; rw [zmod2_add_self]
        change (diagEval r.c10 + diagEval r.c01) * m.f0 +
          (diagEval r.c00 - diagEval r.c11) * m.f1 = 0
        simp [hr00, hr11, hm]
    d := (algDGA n).d
    d_mem := (algDGA n).d_mem
    d_sq := (algDGA n).d_sq
    d_smul := fun {i r} m hr => diagMod_d_smul_aux n i r m hr }

lemma isDiagonal_diagMod (n : ℕ) :
    IsDiagonalBimodule (A := algDGA n) (E := envDGA n) (envEmb n) (diagMod n)
      (LinearEquiv.refl ℚ (algDGA n).Carrier) where
  part_iff _ _ := Iff.rfl
  d_eq _ := rfl
  smul_eq {i j l a b m} _ hb hm := by
    have hcases : ∀ (s : ZMod 2) (x : AlgElem), x ∈ (algDGA n).part s →
        (s = 0 ∧ x.f1 = 0) ∨ (s = 1 ∧ x.f0 = 0) := fun s x hx => by
      rcases zmod2_cases s with rfl | rfl
      · exact Or.inl ⟨rfl, hx⟩
      · exact Or.inr ⟨rfl, (mem_algPart_one x).mp hx⟩
    have hact_pos : ∀ (x y z : AlgElem), y.f1 = 0 ∨ z.f1 = 0 →
        diagAct (envEmbRaw x y) z = (x * z) * y := by
      intro x y z h
      rcases h with hy | hz
      · exact AlgElem.ext
          (by simp only [diagAct_f0, envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
                AlgElem.mul_f0, AlgElem.mul_f1, hy, map_zero, map_mul,
                diagEval_inl, diagEval_inr]; ring)
          (by simp only [diagAct_f1, envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
                AlgElem.mul_f0, AlgElem.mul_f1, hy, map_zero, map_mul,
                diagEval_inl, diagEval_inr]; ring)
      · exact AlgElem.ext
          (by simp only [diagAct_f0, envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
                AlgElem.mul_f0, AlgElem.mul_f1, hz, map_mul,
                diagEval_inl, diagEval_inr]; ring)
          (by simp only [diagAct_f1, envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
                AlgElem.mul_f0, AlgElem.mul_f1, hz, map_mul,
                diagEval_inl, diagEval_inr]; ring)
    rcases hcases j b hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩
    · rw [koszulPairSign_zero_left, one_zsmul]
      exact hact_pos a b m (.inl hb')
    · rcases hcases l m hm with ⟨rfl, hm'⟩ | ⟨rfl, hm'⟩
      · rw [koszulPairSign_zero_right, one_zsmul]
        exact hact_pos a b m (.inr hm')
      · rw [koszulPairSign_one_one, neg_one_zsmul]
        have hnf0 : ∀ x : AlgElem, (-x).f0 = -x.f0 := fun _ => rfl
        have hnf1 : ∀ x : AlgElem, (-x).f1 = -x.f1 := fun _ => rfl
        change diagAct (envEmbRaw a b) m = -(((a : AlgElem) * m) * b)
        exact AlgElem.ext
          (by simp only [diagAct_f0, envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
                hnf0, AlgElem.mul_f0, AlgElem.mul_f1, hb', hm', map_zero, map_mul,
                diagEval_inl, diagEval_inr]; ring)
          (by simp only [diagAct_f1, envEmbRaw_c00, envEmbRaw_c10, envEmbRaw_c01, envEmbRaw_c11,
                hnf1, AlgElem.mul_f0, AlgElem.mul_f1, hb', hm', map_zero, map_mul,
                diagEval_inl, diagEval_inr]; ring)

/-- General uniqueness of `(IsEnvelopingAlgebra, IsDiagonalBimodule)` under a dg algebra iso. -/
lemma isHomologicallySmooth_of_model {k : Type u} [CommRing k]
    {A₀ A : Z2DGAlgebra.{u, v} k} (φ : Z2DGAlgEquiv A₀ A)
    {E₀ : Z2DGAlgebra.{u, v} k} {emb₀ : A₀.Carrier →ₗ[k] A₀.Carrier →ₗ[k] E₀.Carrier}
    {M₀ : Z2DGModule.{u, v, v} E₀} {lin₀ : A₀.Carrier ≃ₗ[k] M₀.Carrier}
    (hE₀ : IsEnvelopingAlgebra A₀ E₀ emb₀) (hM₀ : IsDiagonalBimodule emb₀ M₀ lin₀)
    (hP₀ : IsPerfectDGModule E₀ M₀) :
    IsHomologicallySmooth A := by
  let invA : A.Carrier →ₗ[k] A₀.Carrier := φ.equiv.symm.toLinearMap
  let embA : A.Carrier →ₗ[k] A.Carrier →ₗ[k] E₀.Carrier :=
    (emb₀.comp invA).flip.comp invA |>.flip
  have hembA : ∀ a b : A.Carrier, embA a b = emb₀ (φ.equiv.symm a) (φ.equiv.symm b) :=
    fun _ _ => rfl
  have hEA : IsEnvelopingAlgebra A E₀ embA := by
    refine ⟨?_, fun m => ?_, ?_, fun {i₁ j₁ i₂ j₂ a₁ b₁ a₂ b₂} ha₁ hb₁ ha₂ hb₂ => ?_,
      fun {i j a b} ha hb => ?_⟩
    · let tEq : TensorProduct k A.Carrier A.Carrier ≃ₗ[k]
          TensorProduct k A₀.Carrier A₀.Carrier :=
        TensorProduct.congr φ.equiv.symm.toLinearEquiv φ.equiv.symm.toLinearEquiv
      have hcomp : TensorProduct.lift embA =
          (TensorProduct.lift emb₀).comp tEq.toLinearMap := by
        apply TensorProduct.ext'; intro a b; rfl
      rw [hcomp]
      exact hE₀.lift_bijective.comp tEq.bijective
    · rw [hE₀.part_eq m]
      refine congrArg iSup (funext fun i => le_antisymm ?_ ?_)
      · refine Submodule.map₂_le.mpr fun a₀ ha₀ b₀ hb₀ => ?_
        have ha : φ.equiv a₀ ∈ A.part i := (φ.part_iff i a₀).mp ha₀
        have hb : φ.equiv b₀ ∈ A.part (m - i) := (φ.part_iff (m - i) b₀).mp hb₀
        have h := Submodule.apply_mem_map₂ embA ha hb
        simpa [hembA] using h
      · refine Submodule.map₂_le.mpr fun a ha b hb => ?_
        have ha₀ : φ.equiv.symm a ∈ A₀.part i := by
          rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact ha
        have hb₀ : φ.equiv.symm b ∈ A₀.part (m - i) := by
          rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hb
        exact Submodule.apply_mem_map₂ emb₀ ha₀ hb₀
    · rw [hembA, map_one, hE₀.one_eq]
    · have ha₁' : φ.equiv.symm a₁ ∈ A₀.part i₁ := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact ha₁
      have hb₁' : φ.equiv.symm b₁ ∈ A₀.part j₁ := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hb₁
      have ha₂' : φ.equiv.symm a₂ ∈ A₀.part i₂ := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact ha₂
      have hb₂' : φ.equiv.symm b₂ ∈ A₀.part j₂ := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hb₂
      simp only [hembA, map_mul, hE₀.mul_eq ha₁' hb₁' ha₂' hb₂']
    · have ha' : φ.equiv.symm a ∈ A₀.part i := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact ha
      have hb' : φ.equiv.symm b ∈ A₀.part j := by
        rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hb
      have hda : φ.equiv.symm (A.d a) = A₀.d (φ.equiv.symm a) :=
        φ.equiv.injective (by simp [φ.comm_d])
      have hdb : φ.equiv.symm (A.d b) = A₀.d (φ.equiv.symm b) :=
        φ.equiv.injective (by simp [φ.comm_d])
      simp only [hembA, hda, hdb, hE₀.d_eq ha' hb']
  let linA : A.Carrier ≃ₗ[k] M₀.Carrier := φ.equiv.symm.toLinearEquiv.trans lin₀
  have hMA : IsDiagonalBimodule embA M₀ linA :=
    { part_iff := fun i a => by
        change a ∈ A.part i ↔ lin₀ (φ.equiv.symm a) ∈ M₀.part i
        rw [← hM₀.part_iff, φ.part_iff, AlgEquiv.apply_symm_apply]
      d_eq := fun a => by
        change M₀.d (lin₀ (φ.equiv.symm a)) = lin₀ (φ.equiv.symm (A.d a))
        rw [hM₀.d_eq]
        exact congrArg lin₀ (φ.equiv.injective (by simp [φ.comm_d])).symm
      smul_eq := fun {i j l a b m} ha hb hm => by
        have ha' : φ.equiv.symm a ∈ A₀.part i := by
          rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact ha
        have hb' : φ.equiv.symm b ∈ A₀.part j := by
          rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hb
        have hm' : φ.equiv.symm m ∈ A₀.part l := by
          rw [φ.part_iff, AlgEquiv.apply_symm_apply]; exact hm
        change emb₀ (φ.equiv.symm a) (φ.equiv.symm b) • lin₀ (φ.equiv.symm m) =
          koszulPairSign j l • lin₀ (φ.equiv.symm (a * m * b))
        rw [hM₀.smul_eq ha' hb' hm', ← map_mul φ.equiv.symm, ← map_mul φ.equiv.symm] }
  refine ⟨⟨E₀, embA, M₀, linA, hEA, hMA⟩, fun E emb M lin hE hM => ?_⟩
  let eL0 := LinearEquiv.ofBijective (TensorProduct.lift embA) hEA.lift_bijective
  let eL1 := LinearEquiv.ofBijective (TensorProduct.lift emb) hE.lift_bijective
  let αL : E₀.Carrier ≃ₗ[k] E.Carrier := eL0.symm.trans eL1
  have hα_emb : ∀ a b : A.Carrier, αL (embA a b) = emb a b := fun a b => by
    change eL1 (eL0.symm (eL0 (TensorProduct.tmul k a b))) = emb a b
    rw [LinearEquiv.symm_apply_apply]
    exact TensorProduct.lift.tmul a b
  have hα_hom : ∀ (i₁ j₁ : ZMod 2) {a₁ b₁ : A.Carrier},
      a₁ ∈ A.part i₁ → b₁ ∈ A.part j₁ →
      ∀ (i₂ j₂ : ZMod 2) {a₂ b₂ : A.Carrier},
      a₂ ∈ A.part i₂ → b₂ ∈ A.part j₂ →
      αL (embA a₁ b₁ * embA a₂ b₂) = αL (embA a₁ b₁) * αL (embA a₂ b₂) := by
    intro i₁ j₁ a₁ b₁ ha₁ hb₁ i₂ j₂ a₂ b₂ ha₂ hb₂
    rw [hEA.mul_eq ha₁ hb₁ ha₂ hb₂, map_zsmul, hα_emb, hα_emb, hα_emb,
      hE.mul_eq ha₁ hb₁ ha₂ hb₂]
  have hα_mul : ∀ x y : E₀.Carrier, αL (x * y) = αL x * αL y := by
    intro x y
    obtain ⟨tx, rfl⟩ : ∃ tx, eL0 tx = x := ⟨eL0.symm x, eL0.apply_symm_apply x⟩
    obtain ⟨ty, rfl⟩ : ∃ ty, eL0 ty = y := ⟨eL0.symm y, eL0.apply_symm_apply y⟩
    induction tx using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [map_add, add_mul, hu, hv]
    | tmul a₁ b₁ =>
      induction ty using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [map_add, mul_add, hu, hv]
      | tmul a₂ b₂ =>
        change αL (embA a₁ b₁ * embA a₂ b₂) = αL (embA a₁ b₁) * αL (embA a₂ b₂)
        rcases decomp_zmod2 A.isInternal a₁ with ⟨a₁₀, ha₁₀, a₁₁, ha₁₁, rfl⟩
        rcases decomp_zmod2 A.isInternal b₁ with ⟨b₁₀, hb₁₀, b₁₁, hb₁₁, rfl⟩
        rcases decomp_zmod2 A.isInternal a₂ with ⟨a₂₀, ha₂₀, a₂₁, ha₂₁, rfl⟩
        rcases decomp_zmod2 A.isInternal b₂ with ⟨b₂₀, hb₂₀, b₂₁, hb₂₁, rfl⟩
        simp only [map_add, LinearMap.add_apply, add_mul, mul_add]
        simp only [hα_hom 0 0 ha₁₀ hb₁₀ 0 0 ha₂₀ hb₂₀, hα_hom 0 0 ha₁₀ hb₁₀ 0 1 ha₂₀ hb₂₁,
          hα_hom 0 0 ha₁₀ hb₁₀ 1 0 ha₂₁ hb₂₀, hα_hom 0 0 ha₁₀ hb₁₀ 1 1 ha₂₁ hb₂₁,
          hα_hom 0 1 ha₁₀ hb₁₁ 0 0 ha₂₀ hb₂₀, hα_hom 0 1 ha₁₀ hb₁₁ 0 1 ha₂₀ hb₂₁,
          hα_hom 0 1 ha₁₀ hb₁₁ 1 0 ha₂₁ hb₂₀, hα_hom 0 1 ha₁₀ hb₁₁ 1 1 ha₂₁ hb₂₁,
          hα_hom 1 0 ha₁₁ hb₁₀ 0 0 ha₂₀ hb₂₀, hα_hom 1 0 ha₁₁ hb₁₀ 0 1 ha₂₀ hb₂₁,
          hα_hom 1 0 ha₁₁ hb₁₀ 1 0 ha₂₁ hb₂₀, hα_hom 1 0 ha₁₁ hb₁₀ 1 1 ha₂₁ hb₂₁,
          hα_hom 1 1 ha₁₁ hb₁₁ 0 0 ha₂₀ hb₂₀, hα_hom 1 1 ha₁₁ hb₁₁ 0 1 ha₂₀ hb₂₁,
          hα_hom 1 1 ha₁₁ hb₁₁ 1 0 ha₂₁ hb₂₀, hα_hom 1 1 ha₁₁ hb₁₁ 1 1 ha₂₁ hb₂₁]
  have hα_one : αL 1 = 1 := by rw [← hEA.one_eq, hα_emb, hE.one_eq]
  let αAlg : E₀.Carrier ≃ₐ[k] E.Carrier :=
    AlgEquiv.ofLinearEquiv αL hα_one hα_mul
  have hα_part : ∀ (m : ZMod 2) (x : E₀.Carrier), x ∈ E₀.part m ↔ αAlg x ∈ E.part m := by
    intro m x
    have hmap : Submodule.map αL.toLinearMap (E₀.part m) = E.part m := by
      rw [hEA.part_eq m, hE.part_eq m, Submodule.map_iSup]
      refine congrArg iSup (funext fun i => le_antisymm ?_ ?_)
      · rw [Submodule.map_le_iff_le_comap]
        refine Submodule.map₂_le.mpr fun a ha b hb => ?_
        rw [Submodule.mem_comap]
        change αL (embA a b) ∈ _
        rw [hα_emb]
        exact Submodule.apply_mem_map₂ emb ha hb
      · refine Submodule.map₂_le.mpr fun a ha b hb => ?_
        exact ⟨embA a b, Submodule.apply_mem_map₂ embA ha hb, hα_emb a b⟩
    rw [← hmap]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => αL.injective hyx ▸ hy⟩
  have hα_d : ∀ x : E₀.Carrier, αAlg (E₀.d x) = E.d (αAlg x) := by
    intro x
    obtain ⟨tx, rfl⟩ : ∃ tx, eL0 tx = x := ⟨eL0.symm x, eL0.apply_symm_apply x⟩
    induction tx using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | tmul a b =>
      change αL (E₀.d (embA a b)) = E.d (αL (embA a b))
      have hd_hom : ∀ (i j : ZMod 2) {a' b' : A.Carrier},
          a' ∈ A.part i → b' ∈ A.part j →
          αL (E₀.d (embA a' b')) = E.d (αL (embA a' b')) := by
        intro i j a' b' ha' hb'
        rw [hEA.d_eq ha' hb', map_add, map_zsmul, hα_emb, hα_emb, hα_emb, hE.d_eq ha' hb']
      rcases decomp_zmod2 A.isInternal a with ⟨a₀, ha₀, a₁, ha₁, rfl⟩
      rcases decomp_zmod2 A.isInternal b with ⟨b₀, hb₀, b₁, hb₁, rfl⟩
      simp only [map_add, LinearMap.add_apply, hd_hom 0 0 ha₀ hb₀, hd_hom 0 1 ha₀ hb₁,
        hd_hom 1 0 ha₁ hb₀, hd_hom 1 1 ha₁ hb₁]
  let Φ : Z2DGAlgEquiv E₀ E := ⟨αAlg, hα_part, hα_d⟩
  let Ψ : M₀.Carrier ≃ₗ[k] M.Carrier := linA.symm.trans lin
  refine isPerfect_transport Φ Ψ
    (fun i m => by
      obtain ⟨a, rfl⟩ := linA.surjective m
      simp only [Ψ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rw [← hMA.part_iff, ← hM.part_iff])
    (fun m => by
      obtain ⟨a, rfl⟩ := linA.surjective m
      change Ψ (M₀.d (linA a)) = M.d (Ψ (linA a))
      simp [Ψ, hMA.d_eq, hM.d_eq])
    (fun r m => by
      obtain ⟨a, rfl⟩ := linA.surjective m
      obtain ⟨tr, rfl⟩ : ∃ tr, eL0 tr = r := ⟨eL0.symm r, eL0.apply_symm_apply r⟩
      induction tr using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [map_add, add_smul, hu, hv]
      | tmul x y =>
        change Ψ (embA x y • linA a) = αL (embA x y) • Ψ (linA a)
        rw [hα_emb]
        have hs_hom : ∀ (i j l : ZMod 2) {x' y' a' : A.Carrier},
            x' ∈ A.part i → y' ∈ A.part j → a' ∈ A.part l →
            Ψ (embA x' y' • linA a') = emb x' y' • Ψ (linA a') := by
          intro i j l x' y' a' hx' hy' ha'
          have hΨ : ∀ z, Ψ (linA z) = lin z := fun z => by simp [Ψ]
          rw [hMA.smul_eq hx' hy' ha', hΨ, hM.smul_eq hx' hy' ha']
          by_cases h : j = 0 ∨ l = 0 <;> simp [koszulPairSign, h, hΨ]
        rcases decomp_zmod2 A.isInternal x with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
        rcases decomp_zmod2 A.isInternal y with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
        rcases decomp_zmod2 A.isInternal a with ⟨a₀, ha₀, a₁, ha₁, rfl⟩
        simp only [map_add, LinearMap.add_apply, add_smul, smul_add,
          hs_hom 0 0 0 hx₀ hy₀ ha₀, hs_hom 0 0 1 hx₀ hy₀ ha₁,
          hs_hom 0 1 0 hx₀ hy₁ ha₀, hs_hom 0 1 1 hx₀ hy₁ ha₁,
          hs_hom 1 0 0 hx₁ hy₀ ha₀, hs_hom 1 0 1 hx₁ hy₀ ha₁,
          hs_hom 1 1 0 hx₁ hy₁ ha₀, hs_hom 1 1 1 hx₁ hy₁ ha₁])
    hP₀

/-! ### Section 4: Perfection of the diagonal bimodule for `n = 0` -/

lemma diagMod_zero_isPerfect : IsPerfectDGModule (envDGA 0) (diagMod 0) := by
  let z : zeroMod (envDGA 0) ⟶ diagMod 0 :=
    { toLinearMap := 0
      map_mem := fun _ => Submodule.zero_mem _
      comm_d := fun _ => AlgElem.ext (by change 0 = (0 : Polynomial ℚ) * X ^ 0; simp) rfl }
  refine isPerfect_of_qiso_to z ⟨fun i y hy hdy => ?_, fun _ _ _ _ _ => ?_⟩
    (zeroMod_isPerfect (envDGA 0))
  · rcases zmod2_cases i with rfl | rfl
    · have hy1 : y.f1 = 0 := hy
      refine ⟨PUnit.unit, trivial, rfl, ⟨0, -y.f0⟩, ?_, ?_⟩
      · rw [zmod2_sub_eq_add, zero_add]
        exact (mem_algPart_one _).mpr rfl
      · refine AlgElem.ext ?_ ?_
        · change 0 - y.f0 = -y.f0 * X ^ 0; simp
        · change 0 - y.f1 = 0; simp [hy1]
    · have hy0 : y.f0 = 0 := (mem_algPart_one y).mp hy
      have hy1 : y.f1 = 0 := by
        have h : y.f1 * X ^ 0 = 0 := congrArg AlgElem.f0 hdy
        simpa using h
      refine ⟨PUnit.unit, trivial, rfl, 0, Submodule.zero_mem _, ?_⟩
      have hyz : y = 0 := AlgElem.ext hy0 hy1
      rw [hyz]; exact sub_zero 0
  · exact ⟨PUnit.unit, trivial, rfl⟩

/-! ### Section 5: Polynomial identities and semi-free resolution for `n ≥ 1` -/

noncomputable def deltaPoly : Biv := X1 - X2

noncomputable def wPoly (n : ℕ) : Biv :=
  ∑ r ∈ Finset.range n, X1 ^ r * X2 ^ (n - 1 - r)

noncomputable def qPoly (n : ℕ) : Biv :=
  ∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (n - 1 - r),
    X1 ^ (r + j) * X2 ^ (n - 2 - r - j)

noncomputable def aPoly (n : ℕ) : Biv := MvPolynomial.C ((n : ℚ)⁻¹) * X1

noncomputable def bPoly (n : ℕ) : Biv := aPoly n * qPoly n

lemma geom_diff_biv (m : ℕ) :
    (∑ r ∈ Finset.range m, X1 ^ r * X2 ^ (m - 1 - r)) * deltaPoly = X1 ^ m - X2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp [deltaPoly]
    | succ m =>
      rw [Finset.sum_range_succ', add_mul]
      have hfactor : (∑ k ∈ Finset.range (m + 1), X1 ^ (k + 1) * X2 ^ (m + 1 - (k + 1))) *
          deltaPoly = X1 * ((∑ k ∈ Finset.range (m + 1), X1 ^ k * X2 ^ (m - k)) * deltaPoly) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
        rw [hsub, pow_succ']; ring
      have hih : (∑ k ∈ Finset.range (m + 1), X1 ^ k * X2 ^ (m - k)) * deltaPoly =
          X1 ^ (m + 1) - X2 ^ (m + 1) := ih
      have hts : m + 1 + 1 - 1 = m + 1 := rfl
      simp only [hts]
      rw [hfactor, hih, pow_zero, one_mul, Nat.sub_zero]
      simp only [deltaPoly, pow_succ]; ring

lemma wPoly_mul_delta (n : ℕ) : wPoly n * deltaPoly = X1 ^ n - X2 ^ n :=
  geom_diff_biv n

lemma delta_mul_wPoly (n : ℕ) : deltaPoly * wPoly n = X1 ^ n - X2 ^ n := by
  rw [mul_comm, wPoly_mul_delta]

lemma euler_biv (n : ℕ) (hn : 1 ≤ n) :
    aPoly n * wPoly n + bPoly n * deltaPoly = X1 ^ n := by
  have hq : wPoly n + qPoly n * deltaPoly = (n : Biv) * X1 ^ (n - 1) := by
    unfold wPoly qPoly
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have hterm : ∀ r ∈ Finset.range n,
        X1 ^ r * X2 ^ (n - 1 - r) +
          (∑ j ∈ Finset.range (n - 1 - r), X1 ^ (r + j) * X2 ^ (n - 2 - r - j)) * deltaPoly =
        X1 ^ (n - 1) := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hfactor : (∑ j ∈ Finset.range (n - 1 - r), X1 ^ (r + j) * X2 ^ (n - 2 - r - j)) *
          deltaPoly =
          X1 ^ r * ((∑ j ∈ Finset.range (n - 1 - r),
            X1 ^ j * X2 ^ (n - 1 - r - 1 - j)) * deltaPoly) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : n - 2 - r - j = n - 1 - r - 1 - j := by omega
        rw [hsub, pow_add]; ring
      rw [hfactor, geom_diff_biv (n - 1 - r)]
      have hadd : r + (n - 1 - r) = n - 1 := by omega
      calc X1 ^ r * X2 ^ (n - 1 - r) + X1 ^ r * (X1 ^ (n - 1 - r) - X2 ^ (n - 1 - r))
          = X1 ^ r * X1 ^ (n - 1 - r) := by ring
        _ = X1 ^ (n - 1) := by rw [← pow_add, hadd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcalc : aPoly n * wPoly n + bPoly n * deltaPoly =
      aPoly n * (wPoly n + qPoly n * deltaPoly) := by unfold bPoly; ring
  rw [hcalc, hq, aPoly]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (n : Biv) = MvPolynomial.C (n : ℚ) := (map_natCast MvPolynomial.C n).symm
  rw [hcast]
  calc MvPolynomial.C (n : ℚ)⁻¹ * X1 * (MvPolynomial.C (n : ℚ) * X1 ^ (n - 1))
      = (MvPolynomial.C (n : ℚ)⁻¹ * MvPolynomial.C (n : ℚ)) * (X1 * X1 ^ (n - 1)) := by ring
    _ = 1 * X1 ^ n := by
        rw [← map_mul, inv_mul_cancel₀ hn0, map_one, ← pow_succ',
          show n - 1 + 1 = n by omega]
    _ = X1 ^ n := one_mul _

lemma deltaPoly_ne_zero : deltaPoly ≠ 0 := by
  intro h
  have hev : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0) deltaPoly = 0 := by
    rw [h, map_zero]
  simp [deltaPoly, X1, X2] at hev

lemma deltaPoly_dvd_of_diagEval_zero {p : Biv} (hp : diagEval p = 0) :
    ∃ q : Biv, p = q * deltaPoly := by
  suffices ∀ p : Biv, ∃ q : Biv, p - inlPoly (diagEval p) = q * deltaPoly by
    obtain ⟨q, hq⟩ := this p
    rw [hp, map_zero, sub_zero] at hq
    exact ⟨q, hq⟩
  intro f
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rcases hf₁ with ⟨q₁, hq₁⟩
    rcases hf₂ with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    rw [map_add, map_add, add_mul, ← hq₁, ← hq₂]; ring
  | monomial s c =>
    have hs : MvPolynomial.monomial s c = MvPolynomial.C c * X1 ^ (s 0) * X2 ^ (s 1) := by
      have hsf : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hsf]
      rw [X1, X2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
        MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    have hev : inlPoly (diagEval (MvPolynomial.monomial s c)) =
        MvPolynomial.C c * X1 ^ (s 0) * X1 ^ (s 1) := by
      rw [hs]
      simp only [map_mul, map_pow, diagEval_X1, diagEval_X2,
        show diagEval (MvPolynomial.C c) = C c from MvPolynomial.aeval_C _ c,
        inlPoly, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
    obtain ⟨g, hg⟩ : ∃ g : Biv, X2 ^ (s 1) - X1 ^ (s 1) = g * deltaPoly :=
      ⟨-(∑ r ∈ Finset.range (s 1), X1 ^ r * X2 ^ (s 1 - 1 - r)), by
        rw [neg_mul, geom_diff_biv]; ring⟩
    refine ⟨MvPolynomial.C c * X1 ^ (s 0) * g, ?_⟩
    rw [hev, hs]
    calc MvPolynomial.C c * X1 ^ (s 0) * X2 ^ (s 1) -
            MvPolynomial.C c * X1 ^ (s 0) * X1 ^ (s 1)
        = MvPolynomial.C c * X1 ^ (s 0) * (X2 ^ (s 1) - X1 ^ (s 1)) := by ring
      _ = MvPolynomial.C c * X1 ^ (s 0) * g * deltaPoly := by rw [hg]; ring

lemma eq_zero_of_mul_deltaPoly {p : Biv} (hp : p * deltaPoly = 0) : p = 0 := by
  have h1 : MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) ≠ (0 : Biv) :=
    deltaPoly_ne_zero
  let e : Biv ≃ₐ[ℚ] Polynomial (Polynomial ℚ) :=
    (MvPolynomial.finSuccEquiv ℚ 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv ℚ 0 |>.trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)))))
  have : IsDomain (Polynomial (Polynomial ℚ)) := inferInstance
  have he : e p * e deltaPoly = 0 := by rw [← map_mul, hp, map_zero]
  have hd : e deltaPoly ≠ 0 := fun h => h1 (e.injective (h.trans (map_zero e).symm))
  exact e.injective ((mul_eq_zero.mp he).resolve_right hd |>.trans (map_zero e).symm)

noncomputable def eDiff : EnvElem := ⟨0, 1, -1, 0⟩
noncomputable def hElem : EnvElem := ⟨0, MvPolynomial.C (2 : ℚ)⁻¹, 0, 0⟩
noncomputable def deltaEnv : EnvElem := polyEnv deltaPoly
noncomputable def wEnv (n : ℕ) : EnvElem := polyEnv (wPoly n)
noncomputable def aEnv (n : ℕ) : EnvElem := polyEnv (aPoly n)
noncomputable def bEnv (n : ℕ) : EnvElem := polyEnv (bPoly n)

lemma eDiff_mem : eDiff ∈ envPart 1 := (mem_envPart_one _).mpr ⟨rfl, rfl⟩
lemma hElem_mem : hElem ∈ envPart 1 := (mem_envPart_one _).mpr ⟨rfl, rfl⟩
lemma polyEnv_mem (p : Biv) : polyEnv p ∈ envPart 0 := ⟨rfl, rfl⟩

lemma eDiff_sq : eDiff * eDiff = 0 :=
  EnvElem.ext
    (by simp only [EnvElem.mul_c00, EnvElem.zero_c00, eDiff]; ring)
    (by simp only [EnvElem.mul_c10, EnvElem.zero_c10, eDiff]; ring)
    (by simp only [EnvElem.mul_c01, EnvElem.zero_c01, eDiff]; ring)
    (by simp only [EnvElem.mul_c11, EnvElem.zero_c11, eDiff]; ring)

lemma eDiff_hElem_add : eDiff * hElem + hElem * eDiff = 1 := by
  have h2 : MvPolynomial.C (2 : ℚ)⁻¹ + MvPolynomial.C (2 : ℚ)⁻¹ = (1 : Biv) := by
    rw [← map_add]; norm_num
  refine EnvElem.ext ?_ ?_ ?_ ?_
  · change (0 * 0 + 1 * MvPolynomial.C 2⁻¹ - (-1) * 0 + 0 * 0) +
      (0 * 0 + MvPolynomial.C 2⁻¹ * 1 - 0 * (-1) + 0 * 0) = 1
    simpa using h2
  · simp only [EnvElem.add_c10, EnvElem.mul_c10, EnvElem.one_c10, eDiff, hElem]; ring
  · simp only [EnvElem.add_c01, EnvElem.mul_c01, EnvElem.one_c01, eDiff, hElem]; ring
  · simp only [EnvElem.add_c11, EnvElem.mul_c11, EnvElem.one_c11, eDiff, hElem]; ring

lemma d_polyEnv (n : ℕ) (p : Biv) : envD n (polyEnv p) = 0 :=
  EnvElem.ext (by change 0 * X1 ^ n + 0 * X2 ^ n = 0; ring)
    (by change -(0 : Biv) * X2 ^ n = 0; ring)
    (by change (0 : Biv) * X1 ^ n = 0; ring) rfl

lemma d_eDiff (n : ℕ) : envD n eDiff = deltaEnv * wEnv n := by
  rw [deltaEnv, wEnv, ← polyEnv_mul, delta_mul_wPoly]
  exact EnvElem.ext (by change 1 * X1 ^ n + (-1) * X2 ^ n = X1 ^ n - X2 ^ n; ring)
    (by change -(0 : Biv) * X2 ^ n = 0; ring)
    (by change (0 : Biv) * X1 ^ n = 0; ring) rfl

lemma d_hElem (n : ℕ) : envD n hElem = polyEnv (MvPolynomial.C (2 : ℚ)⁻¹ * X1 ^ n) :=
  EnvElem.ext (by change MvPolynomial.C 2⁻¹ * X1 ^ n + 0 * X2 ^ n =
                    MvPolynomial.C 2⁻¹ * X1 ^ n; ring)
    (by change -(0 : Biv) * X2 ^ n = 0; ring)
    (by change (0 : Biv) * X1 ^ n = 0; ring) rfl

lemma euler_env (n : ℕ) (hn : 1 ≤ n) :
    polyEnv (MvPolynomial.C (2 : ℚ)⁻¹) * (aEnv n * wEnv n + bEnv n * deltaEnv) =
      envD n hElem := by
  rw [d_hElem, aEnv, wEnv, bEnv, deltaEnv, ← polyEnv_mul, ← polyEnv_mul, ← polyEnv_add,
    ← polyEnv_mul, euler_biv n hn]

/-- Carrier `ℕ →₀ (E_n × E_n)` of the semi-free resolution `P = ⨁_{k ≥ 0} (E_n w_k ⊕ E_n u_k)`. -/
abbrev ResCarrier := ℕ →₀ (EnvElem × EnvElem)

noncomputable instance instModEnvElemRes : Module EnvElem ResCarrier where
  smul r p := p.mapRange (fun ab => (r * ab.1, r * ab.2)) (by simp)
  one_smul p := by ext k <;> simp
  mul_smul a b p := by ext k <;> simp [mul_assoc]
  smul_zero r := by ext k <;> simp
  smul_add r p q := by ext k <;> simp
  add_smul a b p := by ext k <;> simp [add_mul]
  zero_smul p := by ext k <;> simp

instance instTowerEnvElemRes : IsScalarTower ℚ EnvElem ResCarrier :=
  ⟨fun q r p => by ext k <;> simp⟩

lemma res_smul_single (x : EnvElem) (k : ℕ) (ab : EnvElem × EnvElem) :
    x • (Finsupp.single k ab : ResCarrier) = Finsupp.single k (x * ab.1, x * ab.2) := by
  ext m <;> by_cases h : k = m <;> simp [h]

noncomputable def wCell (k : ℕ) (a : EnvElem) : ResCarrier := Finsupp.single k (a, 0)
noncomputable def uCell (k : ℕ) (b : EnvElem) : ResCarrier := Finsupp.single k (0, b)

noncomputable def resDCell (n k : ℕ) : (EnvElem × EnvElem) →ₗ[ℚ] ResCarrier where
  toFun ab :=
    let a := ab.1
    let b := ab.2
    let da := envInv a
    let db := envInv b
    wCell k (envD n a + db * deltaEnv) + uCell k (envD n b) +
      (match k with
       | 0 => 0
       | m + 1 =>
         wCell m (da * eDiff) + uCell m (-(da * wEnv n) + db * eDiff))
  map_add' x y := by
    have hw : ∀ l a b, wCell l (a + b) = wCell l a + wCell l b := fun l a b => by
      ext m <;> by_cases h : l = m <;> simp [wCell, h]
    have hu : ∀ l a b, uCell l (a + b) = uCell l a + uCell l b := fun l a b => by
      ext m <;> by_cases h : l = m <;> simp [uCell, h]
    cases k <;>
      simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, neg_add, hw, hu, add_zero] <;>
      abel
  map_smul' q x := by
    have hws : ∀ l (c : ℚ) a, wCell l (c • a) = c • wCell l a := fun l c a => by
      ext m <;> by_cases h : l = m <;> simp [wCell, h]
    have hus : ∀ l (c : ℚ) b, uCell l (c • b) = c • uCell l b := fun l c b => by
      ext m <;> by_cases h : l = m <;> simp [uCell, h]
    have hwa : ∀ l a b, wCell l (a + b) = wCell l a + wCell l b := fun l a b => by
      ext m <;> by_cases h : l = m <;> simp [wCell, h]
    have hua : ∀ l a b, uCell l (a + b) = uCell l a + uCell l b := fun l a b => by
      ext m <;> by_cases h : l = m <;> simp [uCell, h]
    cases k with
    | zero =>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc,
        RingHom.id_apply, smul_add, add_zero, hwa, hws, hus]
    | succ m =>
      have hun : ∀ l b, uCell l (-b) = -uCell l b := fun l b => by
        ext r <;> by_cases h : l = r <;> simp [uCell, h]
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc, hun, smul_neg,
        RingHom.id_apply, smul_add, hwa, hua, hws, hus]

noncomputable def resD (n : ℕ) : ResCarrier →ₗ[ℚ] ResCarrier :=
  Finsupp.lsum ℚ (resDCell n)

lemma resD_wCell_zero (n : ℕ) (a : EnvElem) :
    resD n (wCell 0 a) = wCell 0 (envD n a) := by
  rw [resD, wCell, Finsupp.lsum_single]
  simp [resDCell, wCell, uCell]

lemma resD_wCell_succ (n m : ℕ) (a : EnvElem) :
    resD n (wCell (m + 1) a) =
      wCell (m + 1) (envD n a) + wCell m (envInv a * eDiff) +
        uCell m (-(envInv a * wEnv n)) := by
  rw [resD, wCell, Finsupp.lsum_single]
  simp only [resDCell, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_mul, add_zero]
  have hu0 : uCell (m + 1) 0 = 0 := by simp [uCell]
  rw [hu0, add_zero, add_assoc]

lemma resD_uCell_zero (n : ℕ) (b : EnvElem) :
    resD n (uCell 0 b) = wCell 0 (envInv b * deltaEnv) + uCell 0 (envD n b) := by
  rw [resD, uCell, Finsupp.lsum_single]
  simp [resDCell, wCell, uCell]

lemma resD_uCell_succ (n m : ℕ) (b : EnvElem) :
    resD n (uCell (m + 1) b) =
      wCell (m + 1) (envInv b * deltaEnv) + uCell (m + 1) (envD n b) +
        uCell m (envInv b * eDiff) := by
  rw [resD, uCell, Finsupp.lsum_single]
  simp only [resDCell, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_mul, zero_add, neg_zero]
  have hw0 : wCell m 0 = 0 := by simp [wCell]
  rw [hw0, zero_add]

lemma gradeInv_envD (n : ℕ) (a : EnvElem) :
    envInv (envD n a) = -envD n (envInv a) := by
  exact EnvElem.ext
    (by simp only [envInv, envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.neg_c00]; ring)
    (by simp only [envInv, envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.neg_c10])
    (by simp only [envInv, envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.neg_c01])
    (by simp only [envInv, envD, LinearMap.coe_mk, AddHom.coe_mk, EnvElem.neg_c11, neg_zero])

lemma gradeInv_invol (a : EnvElem) :
    envInv (envInv a) = a := by
  exact EnvElem.ext rfl (neg_neg _) (neg_neg _) rfl

lemma gradeInv_eDiff : envInv eDiff = -eDiff := by
  dsimp [envInv]
  exact EnvElem.ext neg_zero.symm rfl rfl neg_zero.symm

lemma gradeInv_hElem : envInv hElem = -hElem := by
  dsimp [envInv]
  exact EnvElem.ext neg_zero.symm rfl rfl neg_zero.symm

lemma gradeInv_polyEnv (p : Biv) : envInv (polyEnv p) = polyEnv p := by
  dsimp [envInv]
  exact EnvElem.ext rfl neg_zero neg_zero rfl

lemma envD_mul_gen (n : ℕ) (a b : EnvElem) :
    envD n (a * b) = envD n a * b + envInv a * envD n b := by
  let a₀ : EnvElem := ⟨a.c00, 0, 0, a.c11⟩
  let a₁ : EnvElem := ⟨0, a.c10, a.c01, 0⟩
  have hsplit : a = a₀ + a₁ :=
    EnvElem.ext (add_zero _).symm (zero_add _).symm (zero_add _).symm (add_zero _).symm
  have ha₀ : (a₀ : (envDGA n).Carrier) ∈ (envDGA n).part 0 := ⟨rfl, rfl⟩
  have ha₁ : (a₁ : (envDGA n).Carrier) ∈ (envDGA n).part 1 := (mem_envPart_one a₁).mpr ⟨rfl, rfl⟩
  have h0 : envD n (a₀ * b) = envD n a₀ * b + envInv a₀ * envD n b := by
    have hd : envD n (a₀ * b) = envD n a₀ * b + koszulSign 0 • (a₀ * envD n b) :=
      (envDGA n).d_mul b ha₀
    rw [koszulSign_zero, one_zsmul] at hd
    have hg : envInv a₀ = a₀ := EnvElem.ext rfl neg_zero neg_zero rfl
    rw [hg]; exact hd
  have h1 : envD n (a₁ * b) = envD n a₁ * b + envInv a₁ * envD n b := by
    have hd : envD n (a₁ * b) = envD n a₁ * b + koszulSign 1 • (a₁ * envD n b) :=
      (envDGA n).d_mul b ha₁
    rw [koszulSign_one, neg_one_zsmul] at hd
    have hg : envInv a₁ = -a₁ := EnvElem.ext neg_zero.symm rfl rfl neg_zero.symm
    rw [hg, neg_mul]; exact hd
  rw [hsplit, add_mul, map_add, map_add, map_add, add_mul, add_mul, h0, h1]
  abel

lemma wCell_add (k : ℕ) (a b : EnvElem) : wCell k (a + b) = wCell k a + wCell k b := by
  ext m <;> by_cases h : k = m <;> simp [wCell, h]

lemma uCell_add (k : ℕ) (a b : EnvElem) : uCell k (a + b) = uCell k a + uCell k b := by
  ext m <;> by_cases h : k = m <;> simp [uCell, h]

lemma wCell_zero (k : ℕ) : wCell k 0 = 0 := by simp [wCell]
lemma uCell_zero (k : ℕ) : uCell k 0 = 0 := by simp [uCell]
lemma wCell_neg (k : ℕ) (a : EnvElem) : wCell k (-a) = -wCell k a := by
  ext m <;> by_cases h : k = m <;> simp [wCell, h]
lemma uCell_neg (k : ℕ) (a : EnvElem) : uCell k (-a) = -uCell k a := by
  ext m <;> by_cases h : k = m <;> simp [uCell, h]

lemma resD_smul_gen (n : ℕ) (r : EnvElem) (p : ResCarrier) :
    resD n (r • p) = envD n r • p + envInv r • resD n p := by
  have hsw : ∀ x k a, x • wCell k a = wCell k (x * a) := fun x k a => by
    rw [wCell, res_smul_single, mul_zero]; rfl
  have hsu : ∀ x k b, x • uCell k b = uCell k (x * b) := fun x k b => by
    rw [uCell, res_smul_single, mul_zero]; rfl
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]; abel
  | single k ab =>
    have hsplit : Finsupp.single k ab = wCell k ab.1 + uCell k ab.2 := by
      rw [wCell, uCell, ← Finsupp.single_add]; simp
    rw [hsplit, smul_add, map_add, map_add, smul_add, smul_add]
    cases k with
    | zero =>
      simp only [hsw, hsu, resD_wCell_zero, resD_uCell_zero, envD_mul_gen,
        envInv_mul, mul_assoc, smul_add, wCell_add, uCell_add]
      abel
    | succ m =>
      have rearr : ∀ (x1 x2 x3 x4 x5 x6 x7 x8 : ResCarrier),
          ((x1 + x2) + x3 + -x4) + (x5 + (x6 + x7) + x8) =
            (x1 + x6) + ((x2 + x3 + -x4) + (x5 + x7 + x8)) := fun _ _ _ _ _ _ _ _ => by abel
      simp only [hsw, hsu, resD_wCell_succ, resD_uCell_succ, envD_mul_gen,
        envInv_mul, mul_assoc, smul_add, smul_neg, wCell_add, uCell_add, uCell_neg]
      exact rearr _ _ _ _ _ _ _ _

lemma resD_sq (n : ℕ) (p : ResCarrier) : resD n (resD n p) = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | single k ab =>
    have hsplit : Finsupp.single k ab = wCell k ab.1 + uCell k ab.2 := by
      rw [wCell, uCell, ← Finsupp.single_add]; simp
    rw [hsplit, map_add, map_add]
    have hw : resD n (resD n (wCell k ab.1)) = 0 := by
      have hsw : wCell k ab.1 = ab.1 • wCell k 1 := by
        symm; rw [wCell, res_smul_single, mul_one, mul_zero]; rfl
      rw [hsw, resD_smul_gen, map_add, resD_smul_gen, resD_smul_gen,
        show ∀ x, envD n (envD n x) = 0 from (envDGA n).d_sq, zero_smul, zero_add,
        gradeInv_envD, neg_smul, gradeInv_invol,
        neg_add_cancel_left]
      suffices resD n (resD n (wCell k 1)) = 0 by rw [this, smul_zero]
      cases k with
      | zero =>
        simp [resD_wCell_zero, show envD n 1 = 0 from d_polyEnv n 1, wCell_zero]
      | succ m =>
        rw [resD_wCell_succ, show envD n 1 = 0 from d_polyEnv n 1, envInv_one, one_mul,
          one_mul, wCell_zero, zero_add, map_add]
        cases m with
        | zero =>
          rw [resD_wCell_zero, uCell_neg, map_neg, resD_uCell_zero, d_eDiff,
            show envInv (wEnv n) = wEnv n from gradeInv_polyEnv _,
            show envD n (wEnv n) = 0 from d_polyEnv n _, uCell_zero,
            add_zero, show wEnv n * deltaEnv = deltaEnv * wEnv n from polyEnv_comm _ _,
            add_neg_cancel]
        | succ l =>
          rw [resD_wCell_succ, d_eDiff, gradeInv_eDiff, neg_mul, eDiff_sq, neg_zero, wCell_zero,
            add_zero, neg_mul, neg_neg, uCell_neg, map_neg, resD_uCell_succ,
            show envInv (wEnv n) = wEnv n from gradeInv_polyEnv _,
            show envD n (wEnv n) = 0 from d_polyEnv n _, uCell_zero, add_zero,
            show wEnv n * deltaEnv = deltaEnv * wEnv n from polyEnv_comm _ _,
            show eDiff * wEnv n = wEnv n * eDiff from (polyEnv_comm _ _).symm, neg_add]
          abel
    have hu : resD n (resD n (uCell k ab.2)) = 0 := by
      have hsu : uCell k ab.2 = ab.2 • uCell k 1 := by
        symm; rw [uCell, res_smul_single, mul_one, mul_zero]; rfl
      rw [hsu, resD_smul_gen, map_add, resD_smul_gen, resD_smul_gen,
        show ∀ x, envD n (envD n x) = 0 from (envDGA n).d_sq, zero_smul, zero_add,
        gradeInv_envD, neg_smul, gradeInv_invol,
        neg_add_cancel_left]
      suffices resD n (resD n (uCell k 1)) = 0 by rw [this, smul_zero]
      cases k with
      | zero =>
        rw [resD_uCell_zero, show envD n 1 = 0 from d_polyEnv n 1, envInv_one, one_mul,
          uCell_zero, add_zero, resD_wCell_zero, show envD n deltaEnv = 0 from d_polyEnv n _,
          wCell_zero]
      | succ m =>
        rw [resD_uCell_succ, show envD n 1 = 0 from d_polyEnv n 1, envInv_one, one_mul,
          one_mul, uCell_zero, add_zero, map_add, resD_wCell_succ,
          show envD n deltaEnv = 0 from d_polyEnv n _, wCell_zero, zero_add,
          show envInv deltaEnv = deltaEnv from gradeInv_polyEnv _]
        cases m with
        | zero =>
          rw [resD_uCell_zero, d_eDiff, gradeInv_eDiff, neg_mul,
            show eDiff * deltaEnv = deltaEnv * eDiff from (polyEnv_comm _ _).symm,
            wCell_neg, uCell_neg]
          abel
        | succ l =>
          rw [resD_uCell_succ, d_eDiff, gradeInv_eDiff, neg_mul, neg_mul, eDiff_sq, neg_zero,
            uCell_zero, add_zero,
            show eDiff * deltaEnv = deltaEnv * eDiff from (polyEnv_comm _ _).symm,
            wCell_neg, uCell_neg]
          abel
    rw [hw, hu, add_zero]

def resPart (i : ZMod 2) : Submodule ℚ ResCarrier where
  carrier := {p | ∀ k : ℕ, (p k).1 ∈ envPart i ∧ (p k).2 ∈ envPart (i + 1)}
  add_mem' ha hb k := ⟨Submodule.add_mem _ (ha k).1 (hb k).1,
    Submodule.add_mem _ (ha k).2 (hb k).2⟩
  zero_mem' _ := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  smul_mem' q _ ha k := ⟨Submodule.smul_mem _ q (ha k).1,
    Submodule.smul_mem _ q (ha k).2⟩

noncomputable instance instModEnvDGARes (n : ℕ) : Module (envDGA n).Carrier ResCarrier :=
  instModEnvElemRes

instance instTowerEnvDGARes (n : ℕ) : IsScalarTower ℚ (envDGA n).Carrier ResCarrier :=
  instTowerEnvElemRes

noncomputable def resMod (n : ℕ) : Z2DGModule.{0, 0, 0} (envDGA n) :=
  { Carrier := ResCarrier
    part := resPart
    isInternal := isInternal_zmod2 resPart
      (fun p => by
        let proj0 : EnvElem → EnvElem := fun a => ⟨a.c00, 0, 0, a.c11⟩
        let proj1 : EnvElem → EnvElem := fun a => ⟨0, a.c10, a.c01, 0⟩
        let p0 : ResCarrier := p.mapRange (fun ab => (proj0 ab.1, proj1 ab.2)) (by rfl)
        let p1 : ResCarrier := p.mapRange (fun ab => (proj1 ab.1, proj0 ab.2)) (by rfl)
        refine ⟨p0, fun k => ⟨⟨rfl, rfl⟩, (mem_envPart_one _).mpr ⟨rfl, rfl⟩⟩,
          p1, fun k => ⟨(mem_envPart_one _).mpr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
        ext k
        · exact EnvElem.ext (add_zero _) (zero_add _) (zero_add _) (add_zero _)
        · exact EnvElem.ext (zero_add _) (add_zero _) (add_zero _) (zero_add _))
      (fun p h0 h1 => by
        ext k
        · exact disjoint_zmod2 (envDGA n).isInternal (h0 k).1 (h1 k).1
        · exact disjoint_zmod2 (envDGA n).isInternal (h1 k).2 (h0 k).2)
    smul_mem := fun {i j r p} hr hp k =>
      ⟨(envDGA n).mul_mem hr (hp k).1, by
        have h := (envDGA n).mul_mem hr (hp k).2
        rwa [← add_assoc] at h⟩
    d := resD n
    d_mem := fun {i p} hp => by
      have hsingle : ∀ (k : ℕ) (a b : EnvElem),
          a ∈ envPart i → b ∈ envPart (i + 1) →
          resD n (Finsupp.single k (a, b)) ∈ resPart (i + 1) := by
        intro k a b ha hb
        have hwc : ∀ m x, x ∈ envPart (i + 1) → wCell m x ∈ resPart (i + 1) := fun m x hx l => by
          by_cases h : m = l <;> simp [wCell, h, hx]
        have huc : ∀ m y, y ∈ envPart i → uCell m y ∈ resPart (i + 1) := fun m y hy l => by
          rw [zmod2_add_one_add_one]
          by_cases h : m = l <;> simp [uCell, h, hy]
        have hda : envD n a ∈ envPart (i + 1) := (envDGA n).d_mem ha
        have hdb : envD n b ∈ envPart i := by
          have h := (envDGA n).d_mem hb; rwa [zmod2_add_one_add_one] at h
        have hga : envInv a ∈ envPart i := envInv_mem ha
        have hgb : envInv b ∈ envPart (i + 1) := envInv_mem hb
        have h1 : envInv b * deltaEnv ∈ envPart (i + 1) := by
          rw [← add_zero (i + 1)]; exact (envDGA n).mul_mem hgb (polyEnv_mem deltaPoly)
        have h2 : envInv a * eDiff ∈ envPart (i + 1) :=
          (envDGA n).mul_mem hga eDiff_mem
        have h3 : -(envInv a * wEnv n) ∈ envPart i :=
          Submodule.neg_mem _ (by
            rw [← add_zero i]; exact (envDGA n).mul_mem hga (polyEnv_mem (wPoly n)))
        have h4 : envInv b * eDiff ∈ envPart i := by
          have h := (envDGA n).mul_mem hgb eDiff_mem; rwa [zmod2_add_one_add_one] at h
        have hsp : Finsupp.single k (a, b) = wCell k a + uCell k b := by
          rw [wCell, uCell, ← Finsupp.single_add]; simp
        rw [hsp, map_add]
        cases k with
        | zero =>
          rw [resD_wCell_zero, resD_uCell_zero]
          exact Submodule.add_mem _ (hwc 0 _ hda)
            (Submodule.add_mem _ (hwc 0 _ h1) (huc 0 _ hdb))
        | succ m =>
          rw [resD_wCell_succ, resD_uCell_succ]
          exact Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.add_mem _ (hwc _ _ hda) (hwc _ _ h2)) (huc _ _ h3))
            (Submodule.add_mem _ (Submodule.add_mem _ (hwc _ _ h1) (huc _ _ hdb)) (huc _ _ h4))
      have hpeq : resD n p = resD n (p.sum (fun k ab => Finsupp.single k ab)) :=
        congrArg (resD n) (Finsupp.sum_single p).symm
      rw [hpeq]
      rw [Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun k _ => hsingle k (p k).1 (p k).2 (hp k).1 (hp k).2
    d_sq := resD_sq n
    d_smul := fun {i r} p hr => by
      have hg : (envInv r : (envDGA n).Carrier) = koszulSign i • r := by
        rw [← gradeInv_envElem (n := n) r, gradeInv_of_mem (envDGA n) hr]
      have hrs : resD n ((r : EnvElem) • p) =
          envD n r • p + (envInv r : (envDGA n).Carrier) • resD n p :=
        resD_smul_gen n r p
      change resD n ((r : EnvElem) • p) =
        envD n r • p + koszulSign i • (r • resD n p)
      rw [hrs, hg]
      rcases zmod2_cases i with rfl | rfl
      · rw [koszulSign_zero, one_zsmul, one_zsmul]; rfl
      · rw [koszulSign_one, neg_one_zsmul, neg_one_zsmul]
        exact congrArg (envD n r • p + ·) (neg_smul (r : EnvElem) (resD n p)) }

/-- Explicit coefficient formula for `(resD n p) k`. -/
lemma resD_apply_fst (n : ℕ) (p : ResCarrier) (k : ℕ) :
    (resD n p k).1 =
      envD n (p k).1 + envInv (p k).2 * deltaEnv +
        envInv (p (k + 1)).1 * eDiff := by
  induction p using Finsupp.induction_linear with
  | zero => simp [map_zero]
  | add p q hp hq =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      add_mul, hp, hq]
    abel
  | single m ab =>
    cases m with
    | zero =>
      have hsp : Finsupp.single 0 ab = wCell 0 ab.1 + uCell 0 ab.2 := by
        rw [wCell, uCell, ← Finsupp.single_add]; simp
      rw [hsp, map_add, resD_wCell_zero, resD_uCell_zero]
      by_cases hk : k = 0
      · subst hk; simp [wCell, uCell]
      · have hk' : 0 ≠ k := fun h => hk h.symm
        simp [wCell, uCell, hk', map_zero]
    | succ l =>
      have hsp : Finsupp.single (l + 1) ab = wCell (l + 1) ab.1 + uCell (l + 1) ab.2 := by
        rw [wCell, uCell, ← Finsupp.single_add]; simp
      rw [hsp, map_add, resD_wCell_succ, resD_uCell_succ]
      by_cases h1 : l + 1 = k
      · subst h1
        have hne1 : l ≠ l + 1 := Nat.ne_of_lt (Nat.lt_succ_self l)
        simp [wCell, uCell, map_zero]
      · by_cases h2 : l = k
        · subst h2
          have hne : l + 1 ≠ l := Nat.succ_ne_self l
          simp [wCell, uCell, map_zero]
        · have hne2 : l + 1 ≠ k + 1 := fun h => h2 (Nat.succ.inj h)
          simp [wCell, uCell, h1, h2, map_zero]

noncomputable def augHom (n : ℕ) : resMod n ⟶ diagMod n :=
  let oneM : (diagMod n).Carrier := (1 : AlgElem)
  { toLinearMap :=
      { toFun := fun p : ResCarrier => (show (diagMod n).Carrier from diagAct (p 0).1 1)
        map_add' := fun (p q : ResCarrier) =>
          add_smul (show (envDGA n).Carrier from (p 0).1)
            (show (envDGA n).Carrier from (q 0).1) oneM
        map_smul' := fun r (p : ResCarrier) =>
          mul_smul r (show (envDGA n).Carrier from (p 0).1) oneM }
    map_mem := fun {i} (p : ResCarrier) hp => by
      have h := (diagMod n).smul_mem (hp 0).1 (show oneM ∈ (diagMod n).part 0 from rfl)
      rwa [add_zero] at h
    comm_d := fun (p : ResCarrier) => by
      have hd1 : (diagMod n).d oneM = 0 := AlgElem.ext (zero_mul _) rfl
      have hsm : ∀ a : (envDGA n).Carrier, (diagMod n).d (a • oneM) = (envDGA n).d a • oneM := by
        intro a
        rcases decomp_zmod2 (envDGA n).isInternal a with ⟨a₀, ha₀, a₁, ha₁, rfl⟩
        rw [add_smul, map_add, (diagMod n).d_smul oneM ha₀, (diagMod n).d_smul oneM ha₁,
          hd1, smul_zero, smul_zero, smul_zero, smul_zero, add_zero, add_zero, map_add, add_smul]
      have hdel : ∀ b : EnvElem, (show (envDGA n).Carrier from b * deltaEnv) • oneM = 0 := by
        intro b
        rw [show (show (envDGA n).Carrier from b * deltaEnv) =
              (show (envDGA n).Carrier from b) * (show (envDGA n).Carrier from deltaEnv) from rfl,
          mul_smul]
        have hz : diagEval deltaPoly = 0 := by
          simp [deltaPoly, map_sub, diagEval_X1, diagEval_X2]
        have h0 : (show (envDGA n).Carrier from deltaEnv) • oneM = 0 := AlgElem.ext
          (by change (diagEval deltaPoly + diagEval 0) * 1 +
                (diagEval 0 - diagEval 0) * 0 = 0; simp [hz])
          (by change (diagEval 0 + diagEval 0) * 1 + (diagEval deltaPoly - diagEval 0) * 0 = 0
              simp [hz])
        rw [h0, smul_zero]
      have hedf : ∀ a : EnvElem, (show (envDGA n).Carrier from a * eDiff) • oneM = 0 := by
        intro a
        rw [show (show (envDGA n).Carrier from a * eDiff) =
              (show (envDGA n).Carrier from a) * (show (envDGA n).Carrier from eDiff) from rfl,
          mul_smul]
        have h0 : (show (envDGA n).Carrier from eDiff) • oneM = 0 := AlgElem.ext
          (by change (diagEval 0 + diagEval 0) * 1 + (diagEval 1 - diagEval (-1)) * 0 = 0; simp)
          (by change (diagEval 1 + diagEval (-1)) * 1 + (diagEval 0 - diagEval 0) * 0 = 0; simp)
        rw [h0, smul_zero]
      have hrf : (show (envDGA n).Carrier from (resD n p 0).1) =
          (show (envDGA n).Carrier from envD n (p 0).1) +
            (show (envDGA n).Carrier from envInv (p 0).2 * deltaEnv) +
            (show (envDGA n).Carrier from envInv (p 1).1 * eDiff) :=
        resD_apply_fst n p 0
      change (show (envDGA n).Carrier from (resD n p 0).1) • oneM =
        (diagMod n).d ((show (envDGA n).Carrier from (p 0).1) • oneM)
      rw [hrf, add_smul, add_smul, hdel, hedf, add_zero, add_zero, hsm]; rfl }

lemma augHom_apply (n : ℕ) (p : ResCarrier) :
    ((augHom n).toLinearMap p : AlgElem) = diagAct (p 0).1 1 := rfl

lemma diagAct_one (a : EnvElem) :
    diagAct a 1 = ⟨diagEval a.c00 + diagEval a.c11, diagEval a.c10 + diagEval a.c01⟩ :=
  AlgElem.ext
    (by simp [diagAct_f0, AlgElem.one_f0, AlgElem.one_f1])
    (by simp [diagAct_f1, AlgElem.one_f0, AlgElem.one_f1])

lemma augHom_diag_reduce (n : ℕ) : ∀ (p : ResCarrier) (i : ZMod 2),
      p ∈ resPart i → resD n p = 0 → (∀ k : ℕ, diagEval (p k).1.c00 = 0 ∧
        diagEval (p k).1.c10 = 0 ∧ diagEval (p k).1.c01 = 0 ∧ diagEval (p k).1.c11 = 0) →
      ∃ q : ResCarrier, q ∈ resPart (i - 1) ∧ p = resD n q := by
    intro p i hp hdp hdiag
    have hdiv : ∀ k : ℕ, ∃ a' : EnvElem, a' ∈ envPart i ∧ (p k).1 = a' * deltaEnv := by
      intro k
      obtain ⟨g00, hg00⟩ := deltaPoly_dvd_of_diagEval_zero (hdiag k).1
      obtain ⟨g10, hg10⟩ := deltaPoly_dvd_of_diagEval_zero (hdiag k).2.1
      obtain ⟨g01, hg01⟩ := deltaPoly_dvd_of_diagEval_zero (hdiag k).2.2.1
      obtain ⟨g11, hg11⟩ := deltaPoly_dvd_of_diagEval_zero (hdiag k).2.2.2
      refine ⟨⟨g00, g10, g01, g11⟩, ?_, ?_⟩
      · rcases zmod2_cases i with rfl | rfl
        · rcases (hp k).1 with ⟨h10, h01⟩
          exact ⟨eq_zero_of_mul_deltaPoly (hg10.symm.trans h10),
                 eq_zero_of_mul_deltaPoly (hg01.symm.trans h01)⟩
        · have h1 := (mem_envPart_one _).mp (hp k).1
          exact (mem_envPart_one _).mpr
            ⟨eq_zero_of_mul_deltaPoly (hg00.symm.trans h1.1),
             eq_zero_of_mul_deltaPoly (hg11.symm.trans h1.2)⟩
      · rw [deltaEnv, polyEnv_mul_right]
        exact EnvElem.ext hg00 hg10 hg01 hg11
    choose a' ha'mem ha'eq using hdiv
    have ha'zero : ∀ k, k ∉ p.support → a' k = 0 := by
      intro k hk
      have hpk : p k = 0 := Finsupp.notMem_support_iff.mp hk
      have hm : a' k * deltaEnv = 0 := by rw [← ha'eq k, hpk]; rfl
      rw [deltaEnv, polyEnv_mul_right] at hm
      exact EnvElem.ext (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c00 hm))
        (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c10 hm))
        (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c01 hm))
        (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c11 hm))
    let q : ResCarrier :=
      Finsupp.onFinset p.support (fun k => (0, envInv (a' k)))
        (fun k hk => by
          by_contra hns
          apply hk
          simp [ha'zero k hns])
    have hq_app : ∀ k : ℕ, q k = (0, envInv (a' k)) := fun _ => rfl
    have hq_mem : q ∈ resPart (i - 1) := fun k => by
      rw [hq_app, zmod2_sub_eq_add, zmod2_add_one_add_one]
      exact ⟨Submodule.zero_mem _, envInv_mem (ha'mem k)⟩
    refine ⟨q, hq_mem, ?_⟩
    let r : ResCarrier := p - resD n q
    have hr_fst : ∀ k : ℕ, (r k).1 = 0 := by
      intro k
      change (p k).1 - (resD n q k).1 = 0
      rw [resD_apply_fst, hq_app, hq_app]
      simp only [map_zero, zero_add, zero_mul, add_zero, gradeInv_invol, ← ha'eq k, sub_self]
    have hdr : resD n r = 0 := by rw [map_sub, hdp, resD_sq, sub_zero]
    have hr_snd : ∀ k : ℕ, (r k).2 = 0 := by
      intro k
      have h0 : (resD n r k).1 = 0 := by rw [hdr]; rfl
      rw [resD_apply_fst, hr_fst k, hr_fst (k + 1), map_zero, map_zero, zero_add, zero_mul,
        add_zero] at h0
      rw [deltaEnv, polyEnv_mul_right] at h0
      have hgz : envInv (r k).2 = 0 :=
        EnvElem.ext (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c00 h0))
          (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c10 h0))
          (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c01 h0))
          (eq_zero_of_mul_deltaPoly (congrArg EnvElem.c11 h0))
      rw [← gradeInv_invol (r k).2, hgz, map_zero]
    have hrz : r = 0 := by ext k; exact hr_fst k; exact hr_snd k
    exact sub_eq_zero.mp hrz

noncomputable def mkShiftW (p : ResCarrier) (f : EnvElem → EnvElem) : ResCarrier :=
  ∑ k ∈ p.support, wCell (k + 1) (f (p k).1)

lemma mkShiftW_succ (p : ResCarrier) (f : EnvElem → EnvElem) (hf0 : f 0 = 0) (m : ℕ) :
    (mkShiftW p f (m + 1)).1 = f (p m).1 := by
  rw [mkShiftW, Finsupp.finsetSum_apply, Prod.fst_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp [wCell]
    · intro x _ hxm
      simp [wCell, hxm]
    · intro h; exact False.elim (h hm)
  · have hpm : p m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [Finset.sum_eq_zero]
    · rw [hpm]; exact hf0.symm
    · intro x hx
      have hxm : x ≠ m := fun h => hm (h ▸ hx)
      simp [wCell, hxm]

lemma mkShiftW_zero (p : ResCarrier) (f : EnvElem → EnvElem) :
    (mkShiftW p f 0).1 = 0 := by
  rw [mkShiftW, Finsupp.finsetSum_apply, Prod.fst_sum]
  exact Finset.sum_eq_zero fun _ _ => by simp [wCell]

lemma mkShiftW_snd (p : ResCarrier) (f : EnvElem → EnvElem) (k : ℕ) :
    (mkShiftW p f k).2 = 0 := by
  rw [mkShiftW, Finsupp.finsetSum_apply, Prod.snd_sum]
  exact Finset.sum_eq_zero fun x _ => by by_cases h : x + 1 = k <;> simp [wCell, h]

lemma envInv_mul_eDiff_c00 (a : EnvElem) :
    (envInv a * eDiff).c00 = -a.c10 - a.c01 := by
  change a.c00 * 0 + (-a.c10) * 1 - (-a.c01) * (-1) + a.c11 * 0 = -a.c10 - a.c01
  ring

lemma envInv_mul_eDiff_c10 (a : EnvElem) :
    (envInv a * eDiff).c10 = a.c00 + a.c11 := by
  change a.c00 * 1 + (-a.c10) * 0 + (-a.c01) * 0 - a.c11 * (-1) = a.c00 + a.c11
  ring

lemma envInv_mul_eDiff_c11 (a : EnvElem) :
    (envInv a * eDiff).c11 = a.c10 + a.c01 := by
  change a.c00 * 0 + a.c11 * 0 + (-a.c10) * (-1) - (-a.c01) * 1 = a.c10 + a.c01
  ring

lemma mul_deltaEnv_c00 (a : EnvElem) : (a * deltaEnv).c00 = a.c00 * deltaPoly := by
  rw [deltaEnv, polyEnv_mul_right]

lemma mul_deltaEnv_c10 (a : EnvElem) : (a * deltaEnv).c10 = a.c10 * deltaPoly := by
  rw [deltaEnv, polyEnv_mul_right]

lemma mul_deltaEnv_c11 (a : EnvElem) : (a * deltaEnv).c11 = a.c11 * deltaPoly := by
  rw [deltaEnv, polyEnv_mul_right]

lemma diagEval_deltaPoly : diagEval deltaPoly = 0 := by
  simp [deltaPoly, map_sub, diagEval_X1, diagEval_X2]

lemma augHom_even_rel (n : ℕ) (p1 : ResCarrier)
    (hp1_d : resD n p1 = 0) (m : ℕ) :
    diagEval (p1 (m + 1)).1.c00 + diagEval (p1 (m + 1)).1.c11 =
      diagEval (p1 m).1.c11 * X ^ n := by
  have hz : (resD n p1 m).1 = 0 := by rw [hp1_d]; rfl
  rw [resD_apply_fst] at hz
  have hc10 : diagEval (envD n (p1 m).1 + envInv (p1 m).2 * deltaEnv +
      envInv (p1 (m + 1)).1 * eDiff).c10 = 0 := by
    rw [hz]; exact map_zero diagEval
  rw [EnvElem.add_c10, EnvElem.add_c10, envD_c10, mul_deltaEnv_c10,
    envInv_mul_eDiff_c10] at hc10
  simp only [map_add, map_mul, map_neg, map_pow, diagEval_X2, diagEval_deltaPoly,
    mul_zero, add_zero] at hc10
  exact eq_of_sub_eq_zero (by linear_combination hc10)

lemma augHom_exact_even (n : ℕ) (p : ResCarrier) (hp : p ∈ (resMod n).part 0)
    (hdp : (resMod n).d p = 0) (b : (diagMod n).Carrier)
    (hpb : (augHom n).toLinearMap p = (diagMod n).d b) :
    ∃ q ∈ (resMod n).part (0 - 1), (resMod n).d q = p := by
  have hd_reduce := augHom_diag_reduce n
  set q0 : ResCarrier := wCell 0 ⟨0, inlPoly b.f1, 0, 0⟩
  have hq0_zero : (q0 0).1 = ⟨0, inlPoly b.f1, 0, 0⟩ := by simp [q0, wCell]
  have hq0_mem : q0 ∈ resPart 1 := fun k => by
    by_cases hk : 0 = k
    · subst hk; simp [q0, wCell, mem_envPart_one]
    · simp [q0, wCell, hk]
  have hp_r : (p : ResCarrier) ∈ resPart 0 := hp
  have hdp_r : resD n p = 0 := hdp
  set p1 : ResCarrier := p - resD n q0
  have hp1_mem : p1 ∈ resPart 0 :=
    Submodule.sub_mem _ hp_r (by
      have h : resD n q0 ∈ resPart (1 + 1) := (resMod n).d_mem hq0_mem
      rwa [zmod2_add_self] at h)
  have hp1_d : resD n p1 = 0 := by rw [map_sub, hdp_r, resD_sq, sub_zero]
  have ha0 : diagEval (p1 0).1.c00 + diagEval (p1 0).1.c11 = 0 := by
    have hp0 : diagEval (p 0).1.c00 + diagEval (p 0).1.c11 = (b : AlgElem).f1 * X ^ n := by
      have h : (diagAct (p 0).1 1).f0 = (b : AlgElem).f1 * X ^ n :=
        congrArg AlgElem.f0 ((augHom_apply n p).symm.trans hpb)
      rwa [diagAct_one] at h
    have hq0_snd : (q0 0).2 = 0 := by simp [q0, wCell]
    have hq0_one : (q0 1).1 = 0 := by simp [q0, wCell]
    have hd0 : (resD n q0 0).1 = envD n ⟨0, inlPoly (b : AlgElem).f1, 0, 0⟩ := by
      rw [resD_apply_fst, hq0_zero, hq0_snd, hq0_one, map_zero, zero_mul, zero_mul,
        add_zero, add_zero]
    change diagEval ((p 0).1.c00 - (resD n q0 0).1.c00) +
      diagEval ((p 0).1.c11 - (resD n q0 0).1.c11) = 0
    rw [hd0, envD_c00, envD_c11]
    simp only [zero_mul, add_zero, sub_zero, map_sub, map_mul, map_pow, diagEval_inl, diagEval_X1]
    linear_combination hp0
  -- In the diagonal quotient, `(p1 k).1` has basis `1` (coeff `c00 + c11`) and `1 - e1 e2`
  -- (coeff `-c11`). Set `q1` on `w_{k+1}` to `diagEval ((p1 k).1.c11) * e1`.
  let fe : EnvElem → EnvElem := fun a => ⟨0, inlPoly (diagEval a.c11), 0, 0⟩
  have hfe0 : fe 0 = 0 :=
    EnvElem.ext rfl (by change inlPoly (diagEval 0) = 0; simp) rfl rfl
  set q1 : ResCarrier := mkShiftW p1 fe
  have hq1_app : ∀ m : ℕ, (q1 (m + 1)).1 = ⟨0, inlPoly (diagEval (p1 m).1.c11), 0, 0⟩ :=
    mkShiftW_succ p1 fe hfe0
  have hq1_zero : (q1 0).1 = 0 := mkShiftW_zero p1 fe
  have hq1_snd : ∀ k : ℕ, (q1 k).2 = 0 := mkShiftW_snd p1 fe
  have hq1_mem : q1 ∈ resPart 1 := fun k => by
    refine ⟨?_, by rw [hq1_snd]; exact Submodule.zero_mem _⟩
    cases k with
    | zero => rw [hq1_zero]; exact Submodule.zero_mem _
    | succ m => rw [hq1_app]; exact (mem_envPart_one _).mpr ⟨rfl, rfl⟩
  let p2 : ResCarrier := p1 - resD n q1
  have hp2_mem : p2 ∈ resPart 0 :=
    Submodule.sub_mem _ hp1_mem (by
      have h : resD n q1 ∈ resPart (1 + 1) := (resMod n).d_mem hq1_mem
      rwa [zmod2_add_self] at h)
  have hp2_d : resD n p2 = 0 := by rw [map_sub, hp1_d, resD_sq, sub_zero]
  have hp2_diag : ∀ k : ℕ, diagEval (p2 k).1.c00 = 0 ∧ diagEval (p2 k).1.c10 = 0 ∧
      diagEval (p2 k).1.c01 = 0 ∧ diagEval (p2 k).1.c11 = 0 := by
    intro k
    have h10 : (p2 k).1.c10 = 0 := (hp2_mem k).1.1
    have h01 : (p2 k).1.c01 = 0 := (hp2_mem k).1.2
    have hrel := augHom_even_rel n p1 hp1_d
    have hc11 : diagEval (p2 k).1.c11 = 0 := by
      change diagEval ((p1 k).1.c11 - (resD n q1 k).1.c11) = 0
      rw [resD_apply_fst, hq1_snd, map_zero, zero_mul, add_zero, hq1_app,
        EnvElem.add_c11, envD_c11, zero_add, envInv_mul_eDiff_c11]
      simp [diagEval_inl]
    have hsum : diagEval (p2 k).1.c00 + diagEval (p2 k).1.c11 = 0 := by
      cases k with
      | zero =>
        change diagEval ((p1 0).1.c00 - (resD n q1 0).1.c00) +
          diagEval ((p1 0).1.c11 - (resD n q1 0).1.c11) = 0
        rw [resD_apply_fst, hq1_zero, hq1_snd, hq1_app, (envD n).map_zero, zero_add,
          envInv.map_zero, zero_mul, zero_add, envInv_mul_eDiff_c00, envInv_mul_eDiff_c11]
        simp only [add_zero, sub_zero, sub_neg_eq_add, map_add, map_sub, diagEval_inl]
        linear_combination ha0
      | succ m =>
        change diagEval ((p1 (m + 1)).1.c00 - (resD n q1 (m + 1)).1.c00) +
          diagEval ((p1 (m + 1)).1.c11 - (resD n q1 (m + 1)).1.c11) = 0
        rw [resD_apply_fst, hq1_app m, hq1_app (m + 1), hq1_snd, map_zero, zero_mul,
          add_zero, EnvElem.add_c00, envD_c00, envInv_mul_eDiff_c00,
          EnvElem.add_c11, envD_c11, zero_add, envInv_mul_eDiff_c11]
        simp only [zero_mul, add_zero, sub_zero, map_sub, map_add, map_neg, map_mul,
          map_pow, diagEval_inl, diagEval_X1]
        linear_combination hrel m
    have hc00 : diagEval (p2 k).1.c00 = 0 := by rwa [hc11, add_zero] at hsum
    exact ⟨hc00, by simp [h10], by simp [h01], hc11⟩
  obtain ⟨q2, hq2_mem, hp2_eq⟩ := hd_reduce p2 0 hp2_mem hp2_d hp2_diag
  rw [zmod2_sub_eq_add, zero_add] at hq2_mem ⊢
  refine ⟨q0 + q1 + q2,
    Submodule.add_mem _ (Submodule.add_mem _ hq0_mem hq1_mem) hq2_mem, ?_⟩
  change resD n (q0 + q1 + q2) = p
  rw [map_add, map_add, ← hp2_eq]
  dsimp only [p2, p1]
  abel

lemma augHom_odd_sum_zero (n : ℕ) (p : ResCarrier)
    (hdp : (resMod n).d p = 0) (k : ℕ) :
    diagEval (p k).1.c10 + diagEval (p k).1.c01 = 0 := by
  have hxn : (X : Polynomial ℚ) ^ n ≠ 0 := pow_ne_zero n X_ne_zero
  have hdp_r : resD n p = 0 := hdp
  have hz : (resD n p k).1 = 0 := by rw [hdp_r]; rfl
  rw [resD_apply_fst] at hz
  have hc00 : diagEval (envD n (p k).1 + envInv (p k).2 * deltaEnv +
      envInv (p (k + 1)).1 * eDiff).c00 = 0 := by
    rw [hz]; exact map_zero _
  rw [EnvElem.add_c00, EnvElem.add_c00, envD_c00, mul_deltaEnv_c00,
    envInv_mul_eDiff_c00] at hc00
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, diagEval_X1, diagEval_X2,
    diagEval_deltaPoly, mul_zero, add_zero] at hc00
  have hnext : diagEval (p (k + 1)).1.c10 + diagEval (p (k + 1)).1.c01 = 0 := by
    have hc : diagEval (envD n (p k).1 + envInv (p k).2 * deltaEnv +
        envInv (p (k + 1)).1 * eDiff).c11 = 0 := by
      rw [hz]; exact map_zero _
    rw [EnvElem.add_c11, EnvElem.add_c11, envD_c11, zero_add, mul_deltaEnv_c11,
      envInv_mul_eDiff_c11] at hc
    simp only [map_add, map_mul, diagEval_deltaPoly, mul_zero, zero_add] at hc
    exact hc
  have hmul : (diagEval (p k).1.c10 + diagEval (p k).1.c01) * X ^ n = 0 := by
    linear_combination hc00 + hnext
  exact (mul_eq_zero.mp hmul).resolve_right hxn

lemma augHom_exact_odd (n : ℕ) (p : ResCarrier) (hp : p ∈ (resMod n).part 1)
    (hdp : (resMod n).d p = 0) :
    ∃ q ∈ (resMod n).part (1 - 1), (resMod n).d q = p := by
  have hd_reduce := augHom_diag_reduce n
  have hsum0 : ∀ k : ℕ, diagEval (p k).1.c10 + diagEval (p k).1.c01 = 0 :=
    augHom_odd_sum_zero n p hdp
  -- Set `q1` on `w_{k+1}` to `inlPoly (diagEval (p k).1.c10) * 1`.
  let fo : EnvElem → EnvElem := fun a => polyEnv (inlPoly (diagEval a.c10))
  have hfo0 : fo 0 = 0 :=
    EnvElem.ext (by change inlPoly (diagEval 0) = 0; simp) rfl rfl rfl
  set q1 : ResCarrier := mkShiftW p fo
  have hq1_app : ∀ m : ℕ, (q1 (m + 1)).1 = polyEnv (inlPoly (diagEval (p m).1.c10)) :=
    mkShiftW_succ p fo hfo0
  have hq1_zero : (q1 0).1 = 0 := mkShiftW_zero p fo
  have hq1_snd : ∀ k : ℕ, (q1 k).2 = 0 := mkShiftW_snd p fo
  have hq1_mem : q1 ∈ resPart 0 := fun k => by
    refine ⟨?_, by rw [hq1_snd]; exact Submodule.zero_mem _⟩
    cases k with
    | zero => rw [hq1_zero]; exact Submodule.zero_mem _
    | succ m => rw [hq1_app]; exact polyEnv_mem _
  have hdp_r : resD n p = 0 := hdp
  let p2 : ResCarrier := p - resD n q1
  have hp2_mem : p2 ∈ resPart 1 :=
    Submodule.sub_mem _ hp (by
      have h : resD n q1 ∈ resPart (0 + 1) := (resMod n).d_mem hq1_mem
      rwa [zero_add] at h)
  have hp2_d : resD n p2 = 0 := by rw [map_sub, hdp_r, resD_sq, sub_zero]
  have hp2_diag : ∀ k : ℕ, diagEval (p2 k).1.c00 = 0 ∧ diagEval (p2 k).1.c10 = 0 ∧
      diagEval (p2 k).1.c01 = 0 ∧ diagEval (p2 k).1.c11 = 0 := by
    intro k
    rcases (mem_envPart_one _).mp (hp2_mem k).1 with ⟨h00, h11⟩
    have hge : envD n (q1 k).1 = 0 := by
      cases k with
      | zero => rw [hq1_zero, map_zero]
      | succ m => rw [hq1_app, d_polyEnv]
    have hc10 : diagEval (p2 k).1.c10 = 0 := by
      change diagEval ((p k).1.c10 - (resD n q1 k).1.c10) = 0
      rw [resD_apply_fst, hge, zero_add, hq1_snd, map_zero, zero_mul, zero_add,
        hq1_app, gradeInv_polyEnv, polyEnv_mul_left]
      change diagEval ((p k).1.c10 - inlPoly (diagEval (p k).1.c10) * 1) = 0
      simp [diagEval_inl]
    have hc01 : diagEval (p2 k).1.c01 = 0 := by
      change diagEval ((p k).1.c01 - (resD n q1 k).1.c01) = 0
      rw [resD_apply_fst, hge, zero_add, hq1_snd, map_zero, zero_mul, zero_add,
        hq1_app, gradeInv_polyEnv, polyEnv_mul_left]
      change diagEval ((p k).1.c01 - inlPoly (diagEval (p k).1.c10) * (-1)) = 0
      rw [mul_neg, mul_one, sub_neg_eq_add, map_add, diagEval_inl, add_comm]
      exact hsum0 k
    exact ⟨by simp [h00], hc10, hc01, by simp [h11]⟩
  obtain ⟨q2, hq2_mem, hp2_eq⟩ := hd_reduce p2 1 hp2_mem hp2_d hp2_diag
  rw [sub_self] at hq2_mem ⊢
  refine ⟨q1 + q2, Submodule.add_mem _ hq1_mem hq2_mem, ?_⟩
  change resD n (q1 + q2) = p
  rw [map_add, ← hp2_eq]
  exact add_sub_cancel _ _

lemma isQuasiIso_augHom (n : ℕ) : IsQuasiIso (augHom n) := by
  have hxn : (X : Polynomial ℚ) ^ n ≠ 0 := pow_ne_zero n X_ne_zero
  refine ⟨fun i y hy hdy => ?_, fun i (p : ResCarrier) hp hdp ⟨b, _, hpb⟩ => ?_⟩
  · rcases zmod2_cases i with rfl | rfl
    · have hy1 : y.f1 = 0 := hy
      let x : ResCarrier := wCell 0 (polyEnv (inlPoly y.f0))
      refine ⟨x, fun k => ?_, ?_, 0, Submodule.zero_mem _, ?_⟩
      · by_cases hk : 0 = k <;> simp [x, wCell, hk, polyEnv_mem]
      · show resD n x = 0; simp [x, resD_wCell_zero, d_polyEnv, wCell_zero]
      · rw [map_zero]
        have hx0 : (x 0).1 = polyEnv (inlPoly y.f0) := by simp [x, wCell]
        have hax : ((augHom n).toLinearMap x : AlgElem) =
            diagAct (polyEnv (inlPoly y.f0)) 1 := by
          rw [augHom_apply, hx0]
        change ((augHom n).toLinearMap x : AlgElem) - y = 0
        rw [hax, diagAct_one]
        exact AlgElem.ext
          (by change (diagEval (inlPoly y.f0) + diagEval 0) - y.f0 = 0; simp [diagEval_inl])
          (by change (diagEval 0 + diagEval 0) - y.f1 = 0; simp [hy1])
    · have hy0 : y.f0 = 0 := (mem_algPart_one y).mp hy
      have hy1 : y.f1 = 0 :=
        (mul_eq_zero.mp (show y.f1 * X ^ n = 0 from congrArg AlgElem.f0 hdy)).resolve_right hxn
      refine ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, ?_⟩
      have hyz : y = 0 := AlgElem.ext hy0 hy1
      rw [hyz, map_zero, map_zero, sub_self]
  · rcases zmod2_cases i with rfl | rfl
    · obtain ⟨q, hq, hqd⟩ := augHom_exact_even n p hp hdp b hpb
      exact ⟨q, hq, hqd.symm⟩
    · obtain ⟨q, hq, hqd⟩ := augHom_exact_odd n p hp hdp
      exact ⟨q, hq, hqd.symm⟩

/-! ### Section 6: Exact 2-line chain homotopy `S² = d h + h d` and 4-cell perfection -/

noncomputable def halfEnv : EnvElem := polyEnv (MvPolynomial.C (2 : ℚ)⁻¹)

noncomputable def resHCell (n k : ℕ) : (EnvElem × EnvElem) →ₗ[ℚ] ResCarrier where
  toFun ab :=
    let ga := envInv ab.1
    let gb := envInv ab.2
    wCell k (-(gb * (halfEnv * aEnv n))) +
      (match k with
       | 0 => 0
       | m + 1 =>
         wCell m (-(ga * hElem)) +
           uCell m (ga * (halfEnv * bEnv n) - gb * hElem))
  map_add' x y := by
    cases k with
    | zero => simp only [Prod.snd_add, map_add, add_mul, neg_add, wCell_add, add_zero]
    | succ m =>
      simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, neg_add, sub_eq_add_neg,
        wCell_add, uCell_add, uCell_neg]
      abel
  map_smul' q x := by
    have hws : ∀ l (c : ℚ) a, wCell l (c • a) = c • wCell l a := fun l c a => by
      ext m <;> by_cases h : l = m <;> simp [wCell, h]
    have hus : ∀ l (c : ℚ) b, uCell l (c • b) = c • uCell l b := fun l c b => by
      ext m <;> by_cases h : l = m <;> simp [uCell, h]
    cases k with
    | zero =>
      simp only [Prod.smul_snd, map_smul, smul_mul_assoc, wCell_neg, smul_neg,
        RingHom.id_apply, add_zero, hws]
    | succ m =>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc, wCell_neg, smul_neg,
        smul_add, RingHom.id_apply, uCell_add, uCell_neg, sub_eq_add_neg, hws, hus]

noncomputable def resH (n : ℕ) : ResCarrier →ₗ[ℚ] ResCarrier :=
  Finsupp.lsum ℚ (resHCell n)

lemma resH_smul (n : ℕ) (r : EnvElem) (p : ResCarrier) :
    resH n (r • p) = envInv r • resH n p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [smul_add, map_add, hp, hq]
  | single k ab =>
    rw [res_smul_single, resH, Finsupp.lsum_single, Finsupp.lsum_single]
    cases k with
    | zero =>
      simp only [resHCell, LinearMap.coe_mk, AddHom.coe_mk, envInv_mul, mul_assoc,
        wCell, res_smul_single, mul_neg, mul_zero, add_zero]
    | succ m =>
      simp only [resHCell, LinearMap.coe_mk, AddHom.coe_mk, envInv_mul, mul_assoc,
        smul_add, wCell, uCell, res_smul_single, mul_neg, mul_sub, mul_zero]

lemma resH_deg (n : ℕ) {i : ZMod 2} {p : ResCarrier} (hp : p ∈ resPart i) :
    resH n p ∈ resPart (i + 1) := by
  have hwc : ∀ m x, x ∈ envPart (i + 1) → wCell m x ∈ resPart (i + 1) := fun m x hx l => by
    by_cases h : m = l <;> simp [wCell, h, hx]
  have huc : ∀ m y, y ∈ envPart i → uCell m y ∈ resPart (i + 1) := fun m y hy l => by
    rw [zmod2_add_one_add_one]
    by_cases h : m = l <;> simp [uCell, h, hy]
  have hha : halfEnv * aEnv n ∈ envPart 0 := by
    rw [← zero_add (0 : ZMod 2)]; exact (envDGA n).mul_mem (polyEnv_mem _) (polyEnv_mem _)
  have hhb : halfEnv * bEnv n ∈ envPart 0 := by
    rw [← zero_add (0 : ZMod 2)]; exact (envDGA n).mul_mem (polyEnv_mem _) (polyEnv_mem _)
  have hpeq : resH n p = resH n (p.sum (fun k ab => Finsupp.single k ab)) :=
    congrArg (resH n) (Finsupp.sum_single p).symm
  rw [hpeq]
  rw [Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hga : envInv (p k).1 ∈ envPart i := envInv_mem (hp k).1
  have hgb : envInv (p k).2 ∈ envPart (i + 1) := envInv_mem (hp k).2
  have ht1 : -(envInv (p k).2 * (halfEnv * aEnv n)) ∈ envPart (i + 1) :=
    Submodule.neg_mem _ (by rw [← add_zero (i + 1)]; exact (envDGA n).mul_mem hgb hha)
  have ht2 : -(envInv (p k).1 * hElem) ∈ envPart (i + 1) :=
    Submodule.neg_mem _ ((envDGA n).mul_mem hga hElem_mem)
  have ht3 : envInv (p k).1 * (halfEnv * bEnv n) -
      envInv (p k).2 * hElem ∈ envPart i :=
    Submodule.sub_mem _ (by rw [← add_zero i]; exact (envDGA n).mul_mem hga hhb)
      (by have h := (envDGA n).mul_mem hgb hElem_mem; rwa [zmod2_add_one_add_one] at h)
  rw [resH, Finsupp.lsum_single]
  cases k with
  | zero =>
    change wCell 0 _ + 0 ∈ resPart (i + 1)
    rw [add_zero]; exact hwc 0 _ ht1
  | succ m =>
    exact Submodule.add_mem _ (hwc _ _ ht1) (Submodule.add_mem _ (hwc _ _ ht2) (huc _ _ ht3))

noncomputable def shiftSq : ResCarrier →ₗ[ℚ] ResCarrier :=
  Finsupp.lsum ℚ (fun k =>
    { toFun := fun ab =>
        match k with
        | 0 => 0
        | 1 => 0
        | m + 2 => Finsupp.single m ab
      map_add' := fun x y => by cases k with | zero => simp | succ l => cases l <;> simp
      map_smul' := fun q x => by cases k with | zero => simp | succ l => cases l <;> simp })

noncomputable def tauMap : ResCarrier →ₗ[ℚ] ResCarrier :=
  Finsupp.lsum ℚ (fun k => Finsupp.lsingle (k + 2))

lemma shiftSq_tau (p : ResCarrier) : shiftSq (tauMap p) = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | single k ab => simp [tauMap, shiftSq]

lemma tau_deg {i : ZMod 2} {p : ResCarrier} (hp : p ∈ resPart i) :
    tauMap p ∈ resPart i := by
  have hpeq : tauMap p = tauMap (p.sum (fun k ab => Finsupp.single k ab)) :=
    congrArg tauMap (Finsupp.sum_single p).symm
  rw [hpeq]
  rw [Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun k _ => fun m => ?_
  by_cases h : k + 2 = m
  · subst h; simpa [tauMap] using hp k
  · simp [tauMap, h]

lemma tau_smul (r : EnvElem) (p : ResCarrier) :
    tauMap (r • p) = r • tauMap p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [smul_add, map_add, hp, hq]
  | single k ab =>
    rw [res_smul_single, tauMap, Finsupp.lsum_single, Finsupp.lsum_single]
    simp only [Finsupp.lsingle_apply, res_smul_single]

/-- The central identity `d(h(p)) + h(d(p)) = S²(p)` for every `n ≥ 1` and every `p ∈ P`. -/
lemma dh_add_hd (n : ℕ) (hn : 1 ≤ n) (p : ResCarrier) :
    resD n (resH n p) + resH n (resD n p) = shiftSq p := by
  have hEul : envD n hElem = halfEnv * aEnv n * wEnv n + halfEnv * bEnv n * deltaEnv := by
    rw [← euler_env n hn, ← halfEnv, mul_add, mul_assoc, mul_assoc]
  have hd_ha : envD n (halfEnv * aEnv n) = 0 := by
    rw [halfEnv, aEnv, ← polyEnv_mul, d_polyEnv]
  have hd_hb : envD n (halfEnv * bEnv n) = 0 := by
    rw [halfEnv, bEnv, ← polyEnv_mul, d_polyEnv]
  have hg_ha : envInv (halfEnv * aEnv n) = halfEnv * aEnv n := by
    rw [halfEnv, aEnv, ← polyEnv_mul, gradeInv_polyEnv]
  have hg_hb : envInv (halfEnv * bEnv n) = halfEnv * bEnv n := by
    rw [halfEnv, bEnv, ← polyEnv_mul, gradeInv_polyEnv]
  have hcomm_ha : ∀ x : EnvElem, x * (halfEnv * aEnv n) = halfEnv * aEnv n * x := fun x => by
    rw [halfEnv, aEnv, ← polyEnv_mul, polyEnv_comm]
  have hcomm_hb : ∀ x : EnvElem, x * (halfEnv * bEnv n) = halfEnv * bEnv n * x := fun x => by
    rw [halfEnv, bEnv, ← polyEnv_mul, polyEnv_comm]
  have hcomm_w : ∀ x : EnvElem, x * wEnv n = wEnv n * x := fun x => (polyEnv_comm _ x).symm
  have hcomm_del : ∀ x : EnvElem, x * deltaEnv = deltaEnv * x := fun x => (polyEnv_comm _ x).symm
  have hhw0 : resH n (wCell 0 1) = 0 := by
    rw [resH, wCell, Finsupp.lsum_single]; simp [resHCell, wCell]
  have hhwS : ∀ m, resH n (wCell (m + 1) 1) =
      wCell m (-hElem) + uCell m (halfEnv * bEnv n) := by
    intro m; rw [resH, wCell, Finsupp.lsum_single]
    simp [resHCell, envInv_one, wCell_zero]
  have hhu0 : resH n (uCell 0 1) = wCell 0 (-(halfEnv * aEnv n)) := by
    rw [resH, uCell, Finsupp.lsum_single]; simp [resHCell, envInv_one]
  have hhuS : ∀ m, resH n (uCell (m + 1) 1) =
      wCell (m + 1) (-(halfEnv * aEnv n)) + uCell m (-hElem) := by
    intro m; rw [resH, uCell, Finsupp.lsum_single]
    simp [resHCell, envInv_one, wCell_zero]
  have hkey_w : -envD n hElem + halfEnv * bEnv n * deltaEnv + wEnv n * (halfEnv * aEnv n) = 0 := by
    rw [hcomm_ha (wEnv n), hEul]
    abel
  have hkey_u : -envD n hElem + halfEnv * aEnv n * wEnv n + deltaEnv * (halfEnv * bEnv n) = 0 := by
    rw [hcomm_hb deltaEnv, hEul]
    abel
  have hgen_w : ∀ k : ℕ, resD n (resH n (wCell k 1)) + resH n (resD n (wCell k 1)) =
      shiftSq (wCell k 1) := by
    intro k
    cases k with
    | zero =>
      rw [hhw0, map_zero, resD_wCell_zero, show envD n 1 = 0 from d_polyEnv n 1,
        wCell_zero, map_zero, add_zero, shiftSq, wCell, Finsupp.lsum_single]; rfl
    | succ m =>
      rw [hhwS, resD_wCell_succ, show envD n 1 = 0 from d_polyEnv n 1, wCell_zero, zero_add,
        envInv_one, one_mul, one_mul, map_add, map_add]
      have hre : ∀ x, resH n (wCell m x) = x • resH n (wCell m 1) |> fun _ =>
          resH n (wCell m eDiff) = -(eDiff • resH n (wCell m 1)) := fun _ => by
        have hs : wCell m eDiff = eDiff • wCell m 1 := by
          symm; rw [wCell, res_smul_single, mul_one, mul_zero]; rfl
        rw [hs, resH_smul, gradeInv_eDiff, neg_smul]
      have hrw : resH n (uCell m (-wEnv n)) = -(wEnv n • resH n (uCell m 1)) := by
        have hs : uCell m (-wEnv n) = (-wEnv n) • uCell m 1 := by
          symm; rw [uCell, res_smul_single, mul_one, mul_zero]; rfl
        rw [hs, resH_smul, map_neg, show envInv (wEnv n) = wEnv n from gradeInv_polyEnv _, neg_smul]
      have hsmw : ∀ (r : EnvElem) l a, r • wCell l a = wCell l (r * a) := fun r l a => by
        rw [wCell, res_smul_single, mul_zero]; rfl
      have hsmu : ∀ (r : EnvElem) l b, r • uCell l b = uCell l (r * b) := fun r l b => by
        rw [uCell, res_smul_single, mul_zero]; rfl
      rw [hre 0, hrw]
      cases m with
      | zero =>
        rw [resD_wCell_zero, resD_uCell_zero, hhw0, hhu0, smul_zero, neg_zero, zero_add,
          hsmw, mul_neg, wCell_neg, neg_neg, map_neg, hg_hb, hd_hb, uCell_zero, add_zero,
          ← wCell_add, ← wCell_add, hkey_w, wCell_zero]
        rw [shiftSq, wCell, Finsupp.lsum_single]; rfl
      | succ l =>
        rw [resD_wCell_succ, resD_uCell_succ, hhwS, hhuS, smul_add, smul_add,
          hsmw, hsmu, hsmw, hsmu, map_neg, map_neg, gradeInv_hElem, neg_neg, hg_hb, hd_hb,
          uCell_zero, add_zero]
        simp only [mul_neg, wCell_neg, uCell_neg, neg_add, neg_neg]
        have h1 : wCell l (hElem * eDiff) + wCell l (eDiff * hElem) = wCell l 1 := by
          rw [← wCell_add, add_comm (hElem * eDiff), eDiff_hElem_add]
        have h2 : -wCell (l + 1) (envD n hElem) +
            wCell (l + 1) (halfEnv * bEnv n * deltaEnv) +
            wCell (l + 1) (wEnv n * (halfEnv * aEnv n)) = 0 := by
          rw [← wCell_neg, ← wCell_add, ← wCell_add, hkey_w, wCell_zero]
        have h3 : -uCell l (hElem * wEnv n) + uCell l (wEnv n * hElem) = 0 := by
          rw [hcomm_w hElem, neg_add_cancel]
        have h4 : uCell l (halfEnv * bEnv n * eDiff) +
            (-uCell l (eDiff * (halfEnv * bEnv n))) = 0 := by
          rw [hcomm_hb eDiff, add_neg_cancel]
        have hsh : shiftSq (wCell (l + 2) 1) = wCell l 1 := by
          rw [shiftSq, wCell, Finsupp.lsum_single]; rfl
        rw [hsh]
        calc (-wCell (l + 1) (envD n hElem) + wCell l (hElem * eDiff) +
                -uCell l (hElem * wEnv n)) +
              (wCell (l + 1) (halfEnv * bEnv n * deltaEnv) +
                uCell l (halfEnv * bEnv n * eDiff)) +
              (wCell l (eDiff * hElem) + -uCell l (eDiff * (halfEnv * bEnv n)) +
                (wCell (l + 1) (wEnv n * (halfEnv * aEnv n)) + uCell l (wEnv n * hElem)))
            = (wCell l (hElem * eDiff) + wCell l (eDiff * hElem)) +
              (-wCell (l + 1) (envD n hElem) + wCell (l + 1) (halfEnv * bEnv n * deltaEnv) +
                wCell (l + 1) (wEnv n * (halfEnv * aEnv n))) +
              (-uCell l (hElem * wEnv n) + uCell l (wEnv n * hElem)) +
              (uCell l (halfEnv * bEnv n * eDiff) + -uCell l (eDiff * (halfEnv * bEnv n))) := by
              abel
          _ = wCell l 1 := by rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]
  have hgen_u : ∀ k : ℕ, resD n (resH n (uCell k 1)) + resH n (resD n (uCell k 1)) =
      shiftSq (uCell k 1) := by
    intro k
    have hsmw : ∀ (r : EnvElem) l a, r • wCell l a = wCell l (r * a) := fun r l a => by
      rw [wCell, res_smul_single, mul_zero]; rfl
    have hsmu : ∀ (r : EnvElem) l b, r • uCell l b = uCell l (r * b) := fun r l b => by
      rw [uCell, res_smul_single, mul_zero]; rfl
    cases k with
    | zero =>
      rw [hhu0, resD_wCell_zero, map_neg, hd_ha, neg_zero, wCell_zero, zero_add,
        resD_uCell_zero, show envD n 1 = 0 from d_polyEnv n 1, uCell_zero, add_zero,
        envInv_one, one_mul]
      have hs : wCell 0 deltaEnv = deltaEnv • wCell 0 1 := by rw [hsmw, mul_one]
      rw [hs, resH_smul, hhw0, smul_zero]
      rw [shiftSq, uCell, Finsupp.lsum_single]; rfl
    | succ m =>
      rw [hhuS, map_add, resD_wCell_succ, map_neg, hd_ha, neg_zero, wCell_zero, zero_add,
        map_neg, hg_ha, neg_mul, neg_mul, neg_neg,
        resD_uCell_succ, show envD n 1 = 0 from d_polyEnv n 1, uCell_zero, add_zero,
        envInv_one, one_mul, one_mul, map_add]
      have hrd : resH n (wCell (m + 1) deltaEnv) = deltaEnv • resH n (wCell (m + 1) 1) := by
        have hs : wCell (m + 1) deltaEnv = deltaEnv • wCell (m + 1) 1 := by rw [hsmw, mul_one]
        rw [hs, resH_smul, show envInv deltaEnv = deltaEnv from gradeInv_polyEnv _]
      have hre : resH n (uCell m eDiff) = -(eDiff • resH n (uCell m 1)) := by
        have hs : uCell m eDiff = eDiff • uCell m 1 := by rw [hsmu, mul_one]
        rw [hs, resH_smul, gradeInv_eDiff, neg_smul]
      rw [hrd, hhwS, smul_add, hsmw, hsmu, hre]
      cases m with
      | zero =>
        rw [resD_uCell_zero, map_neg, map_neg, gradeInv_hElem, neg_neg, hhu0, hsmw]
        simp only [mul_neg, wCell_neg, uCell_neg, neg_neg]
        have h1 : -wCell 0 (halfEnv * aEnv n * eDiff) +
            wCell 0 (eDiff * (halfEnv * aEnv n)) = 0 := by
          rw [hcomm_ha eDiff, neg_add_cancel]
        have h2 : wCell 0 (hElem * deltaEnv) + -wCell 0 (deltaEnv * hElem) = 0 := by
          rw [hcomm_del hElem, add_neg_cancel]
        have h3 : -uCell 0 (envD n hElem) + uCell 0 (halfEnv * aEnv n * wEnv n) +
            uCell 0 (deltaEnv * (halfEnv * bEnv n)) = 0 := by
          rw [← uCell_neg, ← uCell_add, ← uCell_add, hkey_u, uCell_zero]
        have hsh : shiftSq (uCell 1 1) = 0 := by rw [shiftSq, uCell, Finsupp.lsum_single]; rfl
        rw [hsh]
        calc (-wCell 0 (halfEnv * aEnv n * eDiff) + uCell 0 (halfEnv * aEnv n * wEnv n) +
                (wCell 0 (hElem * deltaEnv) + -uCell 0 (envD n hElem))) +
              ((-wCell 0 (deltaEnv * hElem) + uCell 0 (deltaEnv * (halfEnv * bEnv n))) +
                wCell 0 (eDiff * (halfEnv * aEnv n)))
            = (-wCell 0 (halfEnv * aEnv n * eDiff) + wCell 0 (eDiff * (halfEnv * aEnv n))) +
              (wCell 0 (hElem * deltaEnv) + -wCell 0 (deltaEnv * hElem)) +
              (-uCell 0 (envD n hElem) + uCell 0 (halfEnv * aEnv n * wEnv n) +
                uCell 0 (deltaEnv * (halfEnv * bEnv n))) := by abel
          _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]
      | succ l =>
        rw [resD_uCell_succ, map_neg, map_neg, gradeInv_hElem, neg_neg, hhuS, smul_add,
          hsmw, hsmu]
        simp only [mul_neg, wCell_neg, uCell_neg, neg_add, neg_neg]
        have h1 : uCell l (hElem * eDiff) + uCell l (eDiff * hElem) = uCell l 1 := by
          rw [← uCell_add, add_comm (hElem * eDiff), eDiff_hElem_add]
        have h2 : -wCell (l + 1) (halfEnv * aEnv n * eDiff) +
            wCell (l + 1) (eDiff * (halfEnv * aEnv n)) = 0 := by
          rw [hcomm_ha eDiff, neg_add_cancel]
        have h3 : wCell (l + 1) (hElem * deltaEnv) +
            -wCell (l + 1) (deltaEnv * hElem) = 0 := by
          rw [hcomm_del hElem, add_neg_cancel]
        have h4 : -uCell (l + 1) (envD n hElem) +
            uCell (l + 1) (halfEnv * aEnv n * wEnv n) +
            uCell (l + 1) (deltaEnv * (halfEnv * bEnv n)) = 0 := by
          rw [← uCell_neg, ← uCell_add, ← uCell_add, hkey_u, uCell_zero]
        have hsh : shiftSq (uCell (l + 2) 1) = uCell l 1 := by
          rw [shiftSq, uCell, Finsupp.lsum_single]; rfl
        rw [hsh]
        calc (-wCell (l + 1) (halfEnv * aEnv n * eDiff) +
                uCell (l + 1) (halfEnv * aEnv n * wEnv n) +
                (wCell (l + 1) (hElem * deltaEnv) + -uCell (l + 1) (envD n hElem) +
                  uCell l (hElem * eDiff))) +
              ((-wCell (l + 1) (deltaEnv * hElem) +
                  uCell (l + 1) (deltaEnv * (halfEnv * bEnv n))) +
                (wCell (l + 1) (eDiff * (halfEnv * aEnv n)) + uCell l (eDiff * hElem)))
            = (uCell l (hElem * eDiff) + uCell l (eDiff * hElem)) +
              (-wCell (l + 1) (halfEnv * aEnv n * eDiff) +
                wCell (l + 1) (eDiff * (halfEnv * aEnv n))) +
              (wCell (l + 1) (hElem * deltaEnv) + -wCell (l + 1) (deltaEnv * hElem)) +
              (-uCell (l + 1) (envD n hElem) + uCell (l + 1) (halfEnv * aEnv n * wEnv n) +
                uCell (l + 1) (deltaEnv * (halfEnv * bEnv n))) := by abel
          _ = uCell l 1 := by rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]
  have hsmul_sh : ∀ (r : EnvElem) (q : ResCarrier), shiftSq (r • q) = r • shiftSq q := by
    intro r q
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ h1 h2 => simp [smul_add, map_add, h1, h2]
    | single k ab =>
      rw [res_smul_single]
      rcases k with _ | _ | m
      · simp [shiftSq]
      · simp [shiftSq]
      · simp [shiftSq]; rfl
  have hlin : ∀ (r : EnvElem) (q : ResCarrier),
      resD n (resH n q) + resH n (resD n q) = shiftSq q →
      resD n (resH n (r • q)) + resH n (resD n (r • q)) = shiftSq (r • q) := by
    intro r q hq
    have hcan : ∀ (a b c : ResCarrier), (a + b) + (-a + c) = b + c := fun _ _ _ => by abel
    rw [resH_smul, resD_smul_gen, resD_smul_gen, map_add, resH_smul, resH_smul,
      gradeInv_envD, gradeInv_invol, neg_smul, hcan, ← smul_add, hq, hsmul_sh]
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, ← hp, ← hq]; abel
  | single k ab =>
    have hsp : Finsupp.single k ab = ab.1 • wCell k 1 + ab.2 • uCell k 1 := by
      rw [wCell, uCell, res_smul_single, res_smul_single, ← Finsupp.single_add]
      simp
    rw [hsp, map_add, map_add, map_add, map_add, map_add,
      ← hlin ab.1 _ (hgen_w k), ← hlin ab.2 _ (hgen_u k)]
    abel

/-- Build the 4-cell truncation `P_{≤ 1}` via 3 strict mapping cones and prove it is perfect. -/
lemma cellAttach_even (n : ℕ) {N : Z2DGModule.{0, 0, 0} (envDGA n)}
    (z : N.Carrier) (hz_mem : z ∈ N.part 0) (hz_d : N.d z = 0) :
    ∃ f : regularDGMod (envDGA n) ⟶ N, f.toLinearMap (1 : EnvElem) = z := by
  refine ⟨{ toLinearMap :=
              { toFun := fun r : (envDGA n).Carrier => r • z
                map_add' := fun (a b : (envDGA n).Carrier) => add_smul a b z
                map_smul' := fun a (b : (envDGA n).Carrier) => mul_smul a b z }
            map_mem := fun {i} (r : (envDGA n).Carrier) hr => by
              have h := N.smul_mem hr hz_mem; rwa [add_zero] at h
            comm_d := fun (r : (envDGA n).Carrier) => by
              rcases decomp_zmod2 (envDGA n).isInternal r with ⟨r₀, hr₀, r₁, hr₁, rfl⟩
              change (envDGA n).d (r₀ + r₁) • z = N.d ((r₀ + r₁) • z)
              rw [add_smul, map_add, map_add, add_smul, N.d_smul z hr₀, N.d_smul z hr₁,
                hz_d, smul_zero, smul_zero, smul_zero, smul_zero, add_zero, add_zero] },
    one_smul (envDGA n).Carrier z⟩

lemma cellAttach_odd (n : ℕ) {N : Z2DGModule.{0, 0, 0} (envDGA n)}
    (z : N.Carrier) (hz_mem : z ∈ N.part 1) (hz_d : N.d z = 0) :
    ∃ f : shiftMod (regularDGMod (envDGA n)) ⟶ N, f.toLinearMap ⟨(1 : EnvElem)⟩ = z := by
  refine ⟨{ toLinearMap :=
              { toFun := fun r => gradeInv (envDGA n) r.val • z
                map_add' := fun a b => by
                  have h : gradeInv (envDGA n)
                      ((show (envDGA n).Carrier from a.val) +
                        (show (envDGA n).Carrier from b.val)) =
                      gradeInv (envDGA n) a.val + gradeInv (envDGA n) b.val :=
                    map_add (gradeInv (envDGA n)) _ _
                  exact (congrArg (· • z) h).trans (add_smul _ _ z)
                map_smul' := fun a b => by
                  have h : gradeInv (envDGA n)
                      (gradeInv (envDGA n) a * (show (envDGA n).Carrier from b.val)) =
                      a * gradeInv (envDGA n) b.val := by
                    rw [gradeInv_mul]
                    have haa : gradeInv (envDGA n) (gradeInv (envDGA n) a) = a := by
                      rw [gradeInv_envElem (n := n) a, gradeInv_envElem (n := n) (envInv a)]
                      exact gradeInv_invol a
                    exact congrArg (· * gradeInv (envDGA n) b.val) haa
                  exact (congrArg (· • z) h).trans (mul_smul _ _ z) }
            map_mem := fun {i r} hr => by
              have hgr : gradeInv (envDGA n) r.val ∈ envPart (i + 1) :=
                gradeInv_mem (envDGA n) hr
              have hsm := N.smul_mem hgr hz_mem
              rwa [add_assoc, zmod2_add_self, add_zero] at hsm
            comm_d := fun r => by
              have hneg : gradeInv (envDGA n) (-(show (envDGA n).Carrier from envD n r.val)) =
                  (envDGA n).d (gradeInv (envDGA n) r.val) := by
                rw [map_neg (gradeInv (envDGA n)), gradeInv_envElem,
                  gradeInv_envElem (n := n) r.val]
                have hgd : envInv (envD n r.val) = -envD n (envInv r.val) :=
                  gradeInv_envD n r.val
                exact (congrArg Neg.neg hgd).trans (neg_neg _)
              change gradeInv (envDGA n) (-(show (envDGA n).Carrier from envD n r.val)) • z =
                N.d (gradeInv (envDGA n) r.val • z)
              rw [hneg]
              rcases decomp_zmod2 (envDGA n).isInternal (gradeInv (envDGA n) r.val) with
                ⟨r₀, hr₀, r₁, hr₁, heq⟩
              rw [heq, map_add, add_smul, add_smul, map_add,
                N.d_smul z hr₀, N.d_smul z hr₁, hz_d, smul_zero, smul_zero,
                smul_zero, smul_zero, add_zero, add_zero] },
    by change gradeInv (envDGA n) 1 • z = z; rw [gradeInv_one, one_smul]⟩

/-- Direct 4-tuple carrier `(w₀, u₀, w₁, u₁)` of the 4-cell truncation `P_{≤ 1} = ker(S²)`. -/
def toEnv (n : ℕ) (a : EnvElem) : (envDGA n).Carrier := a

def toRes {n : ℕ} (p : (resMod n).Carrier) : ResCarrier := p

lemma toRes_add {n : ℕ} (p q : (resMod n).Carrier) :
    toRes (p + q) = toRes p + toRes q := rfl

lemma toRes_neg {n : ℕ} (p : (resMod n).Carrier) :
    toRes (-p) = -toRes p := rfl

lemma toRes_smul {n : ℕ} (r : (envDGA n).Carrier) (p : (resMod n).Carrier) :
    toRes (r • p) = (r : EnvElem) • toRes p := rfl

lemma truncC1 (n : ℕ) :
    ∃ C1 : Z2DGModule.{0, 0, 0} (envDGA n),
      IsPerfectDGModule (envDGA n) C1 ∧
      ∃ (j1 : C1 ⟶ resMod n) (lin1 : C1.Carrier ≃ₗ[ℚ] EnvElem × EnvElem),
        (∀ x : C1.Carrier,
          toRes (j1.toLinearMap x) = wCell 0 (lin1 x).2 + uCell 0 (envInv (lin1 x).1)) ∧
        (∀ (i : ZMod 2) (x : C1.Carrier),
          x ∈ C1.part i ↔ (lin1 x).1 ∈ envPart (i + 1) ∧ (lin1 x).2 ∈ envPart i) ∧
        (∀ (a b : EnvElem),
          lin1 (C1.d (lin1.symm (a, b))) = (-envD n a, a * deltaEnv + envD n b)) := by
  let C0 : Z2DGModule.{0, 0, 0} (envDGA n) := regularDGMod (envDGA n)
  have hC0 : IsPerfectDGModule (envDGA n) C0 := IsPerfectObj.base
  let j0 : C0 ⟶ resMod n :=
    { toLinearMap :=
        { toFun := fun a : EnvElem => (wCell 0 a : (resMod n).Carrier)
          map_add' := fun (a b : EnvElem) => wCell_add 0 a b
          map_smul' := fun r (a : EnvElem) => by
            let r0 : EnvElem := r
            show wCell 0 (r0 * a) = r0 • wCell 0 a
            symm; rw [wCell, res_smul_single, mul_zero]; rfl }
      map_mem := fun {i} (a : EnvElem) (ha : a ∈ envPart i) k => by
        change (wCell 0 a k).1 ∈ envPart i ∧ (wCell 0 a k).2 ∈ envPart (i + 1)
        by_cases hk : 0 = k
        · subst hk; simp only [wCell, Finsupp.single_eq_same]; exact ⟨ha, Submodule.zero_mem _⟩
        · simp [wCell, hk]
      comm_d := fun a => (resD_wCell_zero n a).symm }
  -- Attach `u₀` with `d(u₀) = Δ w₀`
  have hf1_ex := cellAttach_even n (N := C0) deltaEnv (polyEnv_mem deltaPoly) (d_polyEnv n _)
  let f1 : regularDGMod (envDGA n) ⟶ C0 := Classical.choose hf1_ex
  have hf1 : f1.toLinearMap (1 : (envDGA n).Carrier) = toEnv n deltaEnv :=
    Classical.choose_spec hf1_ex
  let C1 := coneMod f1
  have hC1 : IsPerfectDGModule (envDGA n) C1 := isPerfect_cone f1 IsPerfectObj.base hC0
  have hf1_ap : ∀ b : EnvElem,
      f1.toLinearMap (toEnv n b) = (toEnv n (b * deltaEnv) : C0.Carrier) := fun b => by
    let bE : (envDGA n).Carrier := toEnv n b
    let one0 : C0.Carrier := (1 : (envDGA n).Carrier)
    have hb : (toEnv n b : C0.Carrier) = bE • one0 := (mul_one bE).symm
    exact (congrArg f1.toLinearMap hb).trans
      ((f1.toLinearMap.map_smul bE one0).trans (congrArg (bE • ·) hf1))
  let j1 : C1 ⟶ resMod n :=
    { toLinearMap :=
        { toFun := fun x => toRes (j0.toLinearMap x.snd) + uCell 0 (envInv x.fst)
          map_add' := fun (x y : ConeCarrier _ C0.Carrier) => by
            let a0 : EnvElem := x.fst
            let b0 : EnvElem := y.fst
            have h1 : toRes (j0.toLinearMap (x.snd + y.snd)) =
                toRes (j0.toLinearMap x.snd) + toRes (j0.toLinearMap y.snd) := by
              rw [j0.toLinearMap.map_add, toRes_add]
            have h2 : uCell 0 (envInv (a0 + b0)) =
                uCell 0 (envInv a0) + uCell 0 (envInv b0) := by
              rw [envInv.map_add, uCell_add]
            show toRes (j0.toLinearMap (x.snd + y.snd)) + uCell 0 (envInv (a0 + b0)) =
              (toRes (j0.toLinearMap x.snd) + uCell 0 (envInv a0)) +
                (toRes (j0.toLinearMap y.snd) + uCell 0 (envInv b0))
            rw [h1, h2]; abel
          map_smul' := fun r (x : ConeCarrier _ C0.Carrier) => by
            let r0 : EnvElem := r
            let a0 : EnvElem := x.fst
            let gr : EnvElem := gradeInv (envDGA n) r
            have hgr : gr = envInv r0 := gradeInv_envElem (n := n) r
            have h1 : uCell 0 (envInv (gr * a0)) = uCell 0 (r0 * envInv a0) := by
              rw [hgr, envInv_mul, gradeInv_invol]
            have huc : uCell 0 (r0 * envInv a0) = r0 • uCell 0 (envInv a0) := by
              symm; rw [uCell, res_smul_single, mul_zero]; rfl
            show toRes (j0.toLinearMap (r • x.snd)) + uCell 0 (envInv (gr * a0)) =
              r0 • (toRes (j0.toLinearMap x.snd) + uCell 0 (envInv a0))
            rw [h1, j0.toLinearMap.map_smul, toRes_smul, smul_add, huc]; rfl }
      map_mem := fun {i} (x : ConeCarrier _ C0.Carrier) hx => by
        have h0m : toRes (j0.toLinearMap x.snd) ∈ resPart i := j0.map_mem hx.2
        have hg : envInv x.fst ∈ envPart (i + 1) := envInv_mem hx.1
        have hum : uCell 0 (envInv x.fst) ∈ resPart i := fun k => by
          by_cases hk : 0 = k
          · subst hk; simp only [uCell, Finsupp.single_eq_same]; exact ⟨Submodule.zero_mem _, hg⟩
          · simp [uCell, hk]
        exact Submodule.add_mem (resPart i) h0m hum
      comm_d := fun (x : ConeCarrier _ C0.Carrier) => by
        let a0 : EnvElem := x.fst
        let b0 : EnvElem := x.snd
        let db0 : C0.Carrier := toEnv n (envD n b0)
        have hf1x : f1.toLinearMap (toEnv n a0) = (toEnv n (a0 * deltaEnv) : C0.Carrier) :=
          hf1_ap a0
        have h1 : toRes (j0.toLinearMap (f1.toLinearMap (toEnv n a0) + db0)) =
            wCell 0 (a0 * deltaEnv) + wCell 0 (envD n b0) := by
          rw [j0.toLinearMap.map_add, toRes_add, hf1x]; rfl
        have h2 : uCell 0 (envInv (-envD n a0)) = uCell 0 (envD n (envInv a0)) := by
          rw [envInv.map_neg, gradeInv_envD, neg_neg]
        have h3 : resD n (wCell 0 b0 + uCell 0 (envInv a0)) =
            wCell 0 (envD n b0) + (wCell 0 (a0 * deltaEnv) + uCell 0 (envD n (envInv a0))) := by
          rw [(resD n).map_add, resD_wCell_zero, resD_uCell_zero, gradeInv_invol]
        show toRes (j0.toLinearMap (f1.toLinearMap (toEnv n a0) + db0)) +
            uCell 0 (envInv (-envD n a0)) =
          resD n (wCell 0 b0 + uCell 0 (envInv a0))
        rw [h1, h2, h3]; abel }
  let lin1 : C1.Carrier ≃ₗ[ℚ] EnvElem × EnvElem :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun p => ⟨toEnv n p.1, toEnv n p.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun p => by cases p; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨C1, hC1, j1, lin1, fun _ => rfl, fun _ _ => Iff.rfl, fun a b => ?_⟩
  let fa : EnvElem := f1.toLinearMap (toEnv n a)
  have hfa : fa = a * deltaEnv := hf1_ap a
  show (-envD n a, fa + envD n b) = (-envD n a, a * deltaEnv + envD n b)
  rw [hfa]

lemma truncC2 (n : ℕ) :
    ∃ C2 : Z2DGModule.{0, 0, 0} (envDGA n),
      IsPerfectDGModule (envDGA n) C2 ∧
      ∃ (j2 : C2 ⟶ resMod n) (lin2 : C2.Carrier ≃ₗ[ℚ] EnvElem × EnvElem × EnvElem),
        (∀ x : C2.Carrier,
          toRes (j2.toLinearMap x) =
            wCell 0 (lin2 x).2.2 + uCell 0 (envInv (lin2 x).2.1) + wCell 1 (lin2 x).1) ∧
        (∀ (i : ZMod 2) (x : C2.Carrier),
          x ∈ C2.part i ↔
            (lin2 x).1 ∈ envPart i ∧ (lin2 x).2.1 ∈ envPart (i + 1) ∧ (lin2 x).2.2 ∈ envPart i) ∧
        (∀ (w1 u0 w0 : EnvElem),
          lin2 (C2.d (lin2.symm (w1, u0, w0))) =
            (envD n w1,
             -(w1 * wEnv n) + -envD n u0,
             envInv w1 * eDiff + (u0 * deltaEnv + envD n w0))) := by
  obtain ⟨C1, hC1, j1, lin1, hj1_ap, hC1_part, hC1_d⟩ := truncC1 n
  let z2 : C1.Carrier := lin1.symm (-wEnv n, eDiff)
  have hz2_mem : z2 ∈ C1.part 1 := by
    rw [hC1_part, LinearEquiv.apply_symm_apply, zmod2_add_self]
    exact ⟨Submodule.neg_mem _ (polyEnv_mem _), eDiff_mem⟩
  have hz2_d : C1.d z2 = 0 := lin1.injective (by
    rw [hC1_d, map_zero, map_neg, show envD n (wEnv n) = 0 from d_polyEnv n _, neg_neg,
      neg_mul, d_eDiff, show wEnv n * deltaEnv = deltaEnv * wEnv n from polyEnv_comm _ _,
      neg_add_cancel]; rfl)
  have hf2_ex := cellAttach_odd n (N := C1) z2 hz2_mem hz2_d
  let f2 : shiftMod (regularDGMod (envDGA n)) ⟶ C1 := Classical.choose hf2_ex
  have hf2 : f2.toLinearMap ⟨(1 : EnvElem)⟩ = z2 := Classical.choose_spec hf2_ex
  let C2 := coneMod f2
  have hC2 : IsPerfectDGModule (envDGA n) C2 :=
    isPerfect_cone f2 (isPerfect_shift IsPerfectObj.base) hC1
  let S0 : Z2DGModule.{0, 0, 0} (envDGA n) := shiftMod (regularDGMod (envDGA n))
  let mkS0 : EnvElem → S0.Carrier := fun w => ⟨(toEnv n w : (regularDGMod (envDGA n)).Carrier)⟩
  have hf2_ap : ∀ a : S0.Carrier,
      f2.toLinearMap a = toEnv n (envInv a.val) • z2 := by
    intro (a : ShiftCarrier _)
    let a0 : EnvElem := a.val
    have ha : (a : S0.Carrier) = toEnv n (envInv a0) • mkS0 1 :=
      congrArg ShiftCarrier.mk (by
        let gr : EnvElem := gradeInv (envDGA n) (toEnv n (envInv a0))
        have hgr : gr = a0 :=
          (gradeInv_envElem (n := n) (toEnv n (envInv a0))).trans (gradeInv_invol a0)
        show a0 = gr * 1
        rw [hgr, mul_one])
    exact (congrArg f2.toLinearMap ha).trans
      ((f2.toLinearMap.map_smul (toEnv n (envInv a0)) (mkS0 1)).trans (congrArg _ hf2))
  let j2 : C2 ⟶ resMod n :=
    { toLinearMap :=
        { toFun := fun x => toRes (j1.toLinearMap x.snd) + wCell 1 x.fst.val
          map_add' := fun (x y : ConeCarrier S0.Carrier C1.Carrier) => by
            let a0 : EnvElem := x.fst.val
            let b0 : EnvElem := y.fst.val
            have h1 : toRes (j1.toLinearMap (x.snd + y.snd)) =
                toRes (j1.toLinearMap x.snd) + toRes (j1.toLinearMap y.snd) := by
              rw [j1.toLinearMap.map_add, toRes_add]
            show toRes (j1.toLinearMap (x.snd + y.snd)) + wCell 1 (a0 + b0) =
              (toRes (j1.toLinearMap x.snd) + wCell 1 a0) +
                (toRes (j1.toLinearMap y.snd) + wCell 1 b0)
            rw [h1, wCell_add]; abel
          map_smul' := fun r (x : ConeCarrier S0.Carrier C1.Carrier) => by
            let r0 : EnvElem := r
            let a0 : EnvElem := x.fst.val
            let gr : EnvElem := gradeInv (envDGA n) (gradeInv (envDGA n) r)
            have hgr : gr = r0 :=
              (gradeInv_envElem (n := n) (gradeInv (envDGA n) r)).trans
                ((congrArg envInv (gradeInv_envElem (n := n) r)).trans (gradeInv_invol r0))
            have hwc : wCell 1 (r0 * a0) = r0 • wCell 1 a0 := by
              symm; rw [wCell, res_smul_single, mul_zero]; rfl
            show toRes (j1.toLinearMap (r • x.snd)) + wCell 1 (gr * a0) =
              r0 • (toRes (j1.toLinearMap x.snd) + wCell 1 a0)
            rw [hgr, j1.toLinearMap.map_smul, toRes_smul, smul_add, hwc]; rfl }
      map_mem := fun {i} (x : ConeCarrier S0.Carrier C1.Carrier) hx => by
        have h1m : toRes (j1.toLinearMap x.snd) ∈ resPart i := j1.map_mem hx.2
        have hx1 : (x.fst.val : EnvElem) ∈ envPart (i + 1 + 1) := hx.1
        have ha : (x.fst.val : EnvElem) ∈ envPart i := by rwa [zmod2_add_one_add_one] at hx1
        have hwm : wCell 1 x.fst.val ∈ resPart i := fun k => by
          by_cases hk : 1 = k
          · subst hk; simp only [wCell, Finsupp.single_eq_same]; exact ⟨ha, Submodule.zero_mem _⟩
          · simp [wCell, hk]
        exact Submodule.add_mem (resPart i) h1m hwm
      comm_d := fun (x : ConeCarrier S0.Carrier C1.Carrier) => by
        let a0 : EnvElem := x.fst.val
        have h1 : toRes (j1.toLinearMap (f2.toLinearMap x.fst + C1.d x.snd)) =
            envInv a0 • toRes (j1.toLinearMap z2) + resD n (toRes (j1.toLinearMap x.snd)) := by
          rw [j1.toLinearMap.map_add, toRes_add, hf2_ap, j1.toLinearMap.map_smul, toRes_smul,
            j1.comm_d]; rfl
        have h2 : wCell 1 (-(-envD n a0)) = wCell 1 (envD n a0) := by rw [neg_neg]
        have h3 : resD n (toRes (j1.toLinearMap x.snd) + wCell 1 a0) =
            resD n (toRes (j1.toLinearMap x.snd)) +
              (wCell 1 (envD n a0) + wCell 0 (envInv a0 * eDiff) +
                uCell 0 (-(envInv a0 * wEnv n))) := by
          rw [(resD n).map_add, resD_wCell_succ]
        have hjz2 : envInv a0 • toRes (j1.toLinearMap z2) =
            wCell 0 (envInv a0 * eDiff) + uCell 0 (-(envInv a0 * wEnv n)) := by
          rw [hj1_ap, LinearEquiv.apply_symm_apply]
          dsimp only
          have hgw : envInv (wEnv n) = wEnv n := gradeInv_polyEnv _
          rw [envInv.map_neg, hgw, smul_add]
          have hw : envInv a0 • wCell 0 eDiff = wCell 0 (envInv a0 * eDiff) := by
            rw [wCell, res_smul_single, mul_zero]; rfl
          have hu : envInv a0 • uCell 0 (-wEnv n) = uCell 0 (-(envInv a0 * wEnv n)) := by
            rw [uCell, res_smul_single, mul_zero, mul_neg]; rfl
          rw [hw, hu]
        show toRes (j1.toLinearMap (f2.toLinearMap x.fst + C1.d x.snd)) +
            wCell 1 (-(-envD n a0)) =
          resD n (toRes (j1.toLinearMap x.snd) + wCell 1 a0)
        rw [h1, h2, h3, hjz2]; abel }
  have hlin1_z2 : ∀ r : EnvElem,
      lin1 (toEnv n r • z2) = (-(envInv r * wEnv n), r * eDiff) := fun r => by
    have h1 : toRes (j1.toLinearMap (toEnv n r • z2)) =
        r • wCell 0 eDiff + r • uCell 0 (envInv (-wEnv n)) := by
      rw [j1.toLinearMap.map_smul, toRes_smul, hj1_ap, LinearEquiv.apply_symm_apply]
      exact smul_add r (wCell 0 eDiff) (uCell 0 (envInv (-wEnv n)))
    have hw : r • wCell 0 eDiff = wCell 0 (r * eDiff) := by
      rw [wCell, res_smul_single, mul_zero]; rfl
    have hu : r • uCell 0 (envInv (-wEnv n)) = uCell 0 (envInv (-(envInv r * wEnv n))) := by
      have hgw : envInv (wEnv n) = wEnv n := gradeInv_polyEnv _
      rw [envInv.map_neg, hgw, envInv.map_neg, envInv_mul, gradeInv_invol, hgw,
        uCell, res_smul_single, mul_zero, mul_neg]; rfl
    have hj : toRes (j1.toLinearMap (toEnv n r • z2)) =
        wCell 0 (r * eDiff) + uCell 0 (envInv (-(envInv r * wEnv n))) := by
      rw [h1, hw, hu]
    rw [hj1_ap] at hj
    have h0 := congrArg (fun q : ResCarrier => q 0) hj
    simp only [wCell, uCell, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Prod.mk_add_mk, add_zero, zero_add] at h0
    have hfst : (lin1 (toEnv n r • z2)).1 = -(envInv r * wEnv n) :=
      (gradeInv_invol (lin1 (toEnv n r • z2)).1).symm.trans
        ((congrArg envInv (Prod.mk.inj h0).2).trans (gradeInv_invol (-(envInv r * wEnv n))))
    exact Prod.ext hfst (Prod.mk.inj h0).1
  let lin2 : C2.Carrier ≃ₗ[ℚ] EnvElem × EnvElem × EnvElem :=
    { toFun := fun x => (x.fst.val, lin1 x.snd)
      invFun := fun p => ⟨mkS0 p.1, lin1.symm p.2⟩
      left_inv := fun x => by cases x with | mk a b => cases a; simp [mkS0]; rfl
      right_inv := fun p => by rcases p with ⟨a, b, c⟩; simp [mkS0]; rfl
      map_add' := fun x y => by
        change ((x.fst.val : EnvElem) + y.fst.val, lin1 (x.snd + y.snd)) = _
        rw [lin1.map_add]; rfl
      map_smul' := fun q x => by
        change (q • (x.fst.val : EnvElem), lin1 (q • x.snd)) = _
        rw [lin1.map_smul]; rfl }
  refine ⟨C2, hC2, j2, lin2, fun x => ?_, fun i x => ?_, fun w1 u0 w0 => ?_⟩
  · change toRes (j1.toLinearMap x.snd) + wCell 1 x.fst.val = _
    rw [hj1_ap]; rfl
  · change (x.fst.val ∈ envPart (i + 1 + 1) ∧ x.snd ∈ C1.part i) ↔ _
    rw [zmod2_add_one_add_one, hC1_part]; rfl
  · have hf2w : f2.toLinearMap (mkS0 w1) = toEnv n (envInv w1) • z2 := hf2_ap (mkS0 w1)
    show (-(-envD n w1), lin1 (f2.toLinearMap (mkS0 w1) + C1.d (lin1.symm (u0, w0)))) = _
    rw [neg_neg, lin1.map_add, hf2w, hlin1_z2, gradeInv_invol, hC1_d]; rfl

lemma truncMod (n : ℕ) :
    ∃ T : Z2DGModule.{0, 0, 0} (envDGA n),
      IsPerfectDGModule (envDGA n) T ∧
      ∃ inc : T ⟶ resMod n,
        Function.Injective inc.toLinearMap ∧
        (∀ t : T.Carrier, shiftSq (toRes (inc.toLinearMap t)) = 0) ∧
        (∀ p : ResCarrier, shiftSq p = 0 →
          ∃ t : T.Carrier, toRes (inc.toLinearMap t) = p) ∧
        (∀ (i : ZMod 2) (t : T.Carrier),
          toRes (inc.toLinearMap t) ∈ resPart i → t ∈ T.part i) := by
  obtain ⟨C2, hC2, j2, lin2, hj2_ap, hC2_part, hC2_d⟩ := truncC2 n
  let C0 : Z2DGModule.{0, 0, 0} (envDGA n) := regularDGMod (envDGA n)
  let z3 : C2.Carrier := lin2.symm (deltaEnv, -eDiff, 0)
  have hz3_mem : z3 ∈ C2.part 0 := by
    rw [hC2_part, LinearEquiv.apply_symm_apply, zero_add]
    exact ⟨polyEnv_mem _, Submodule.neg_mem _ eDiff_mem, Submodule.zero_mem _⟩
  have hz3_d : C2.d z3 = 0 := lin2.injective (by
    rw [hC2_d, map_zero, show envD n deltaEnv = 0 from d_polyEnv n _,
      show envInv deltaEnv = deltaEnv from gradeInv_polyEnv _, map_neg, neg_neg, d_eDiff,
      map_zero, add_zero, neg_add_cancel, neg_mul,
      show eDiff * deltaEnv = deltaEnv * eDiff from (polyEnv_comm _ _).symm, add_neg_cancel]; rfl)
  have hf3_ex := cellAttach_even n (N := C2) z3 hz3_mem hz3_d
  let f3 : regularDGMod (envDGA n) ⟶ C2 := Classical.choose hf3_ex
  have hf3 : f3.toLinearMap (1 : (envDGA n).Carrier) = z3 := Classical.choose_spec hf3_ex
  let C3 := coneMod f3
  have hC3 : IsPerfectDGModule (envDGA n) C3 := isPerfect_cone f3 IsPerfectObj.base hC2
  have hf3_ap : ∀ b : (envDGA n).Carrier, f3.toLinearMap b = b • z3 := fun b => by
    let one0 : C0.Carrier := (1 : (envDGA n).Carrier)
    have hb : (b : C0.Carrier) = b • one0 := (mul_one b).symm
    exact (congrArg f3.toLinearMap hb).trans
      ((f3.toLinearMap.map_smul b one0).trans (congrArg (b • ·) hf3))
  let j3 : C3 ⟶ resMod n :=
    { toLinearMap :=
        { toFun := fun (x : ConeCarrier _ C2.Carrier) =>
            (toRes (j2.toLinearMap x.snd) + uCell 1 (envInv x.fst) : ResCarrier)
          map_add' := fun (x y : ConeCarrier _ C2.Carrier) => by
            let a0 : EnvElem := x.fst
            let b0 : EnvElem := y.fst
            have h1 : toRes (j2.toLinearMap (x.snd + y.snd)) =
                toRes (j2.toLinearMap x.snd) + toRes (j2.toLinearMap y.snd) := by
              rw [j2.toLinearMap.map_add, toRes_add]
            have h2 : uCell 1 (envInv (a0 + b0)) =
                uCell 1 (envInv a0) + uCell 1 (envInv b0) := by
              rw [envInv.map_add, uCell_add]
            show toRes (j2.toLinearMap (x.snd + y.snd)) + uCell 1 (envInv (a0 + b0)) =
              (toRes (j2.toLinearMap x.snd) + uCell 1 (envInv a0)) +
                (toRes (j2.toLinearMap y.snd) + uCell 1 (envInv b0))
            rw [h1, h2]; abel
          map_smul' := fun r (x : ConeCarrier _ C2.Carrier) => by
            let r0 : EnvElem := r
            let a0 : EnvElem := x.fst
            let gr : EnvElem := gradeInv (envDGA n) r
            have hgr : gr = envInv r0 := gradeInv_envElem (n := n) r
            have h1 : uCell 1 (envInv (gr * a0)) = uCell 1 (r0 * envInv a0) := by
              rw [hgr, envInv_mul, gradeInv_invol]
            show toRes (j2.toLinearMap (r • x.snd)) + uCell 1 (envInv (gr * a0)) =
              r0 • (toRes (j2.toLinearMap x.snd) + uCell 1 (envInv a0))
            rw [h1, j2.toLinearMap.map_smul, toRes_smul, smul_add]
            have huc : uCell 1 (r0 * envInv a0) = r0 • uCell 1 (envInv a0) := by
              symm; rw [uCell, res_smul_single, mul_zero]; rfl
            rw [huc]; rfl }
      map_mem := fun {i} (x : ConeCarrier _ C2.Carrier) hx => by
        have h2m : toRes (j2.toLinearMap x.snd) ∈ resPart i := j2.map_mem hx.2
        have hum : uCell 1 (envInv x.fst) ∈ resPart i := fun k => by
          have hg : envInv x.fst ∈ envPart (i + 1) := envInv_mem hx.1
          by_cases hk : 1 = k
          · subst hk; simp only [uCell, Finsupp.single_eq_same]; exact ⟨Submodule.zero_mem _, hg⟩
          · simp [uCell, hk]
        exact Submodule.add_mem (resPart i) h2m hum
      comm_d := fun (x : ConeCarrier _ C2.Carrier) => by
        let a0 : EnvElem := x.fst
        have hf3x : f3.toLinearMap x.fst = toEnv n a0 • z3 := hf3_ap (toEnv n a0)
        have h1 : toRes (j2.toLinearMap (f3.toLinearMap x.fst + C2.d x.snd)) =
            a0 • toRes (j2.toLinearMap z3) + resD n (toRes (j2.toLinearMap x.snd)) := by
          rw [j2.toLinearMap.map_add, toRes_add, hf3x, j2.toLinearMap.map_smul, toRes_smul,
            j2.comm_d]; rfl
        have h2 : uCell 1 (envInv (-envD n a0)) = uCell 1 (envD n (envInv a0)) := by
          rw [envInv.map_neg, gradeInv_envD, neg_neg]
        have h3 : resD n (toRes (j2.toLinearMap x.snd) + uCell 1 (envInv a0)) =
            resD n (toRes (j2.toLinearMap x.snd)) +
              (wCell 1 (a0 * deltaEnv) + uCell 1 (envD n (envInv a0)) +
                uCell 0 (a0 * eDiff)) := by
          rw [(resD n).map_add, resD_uCell_succ, gradeInv_invol]
        have hjz3 : a0 • toRes (j2.toLinearMap z3) =
            wCell 1 (a0 * deltaEnv) + uCell 0 (a0 * eDiff) := by
          rw [hj2_ap, LinearEquiv.apply_symm_apply]
          dsimp only
          rw [wCell_zero, zero_add, envInv.map_neg, gradeInv_eDiff, neg_neg, smul_add, add_comm]
          have hw : a0 • wCell 1 deltaEnv = wCell 1 (a0 * deltaEnv) := by
            rw [wCell, res_smul_single, mul_zero]; rfl
          have hu : a0 • uCell 0 eDiff = uCell 0 (a0 * eDiff) := by
            rw [uCell, res_smul_single, mul_zero]; rfl
          rw [hw, hu]
        show toRes (j2.toLinearMap (f3.toLinearMap x.fst + C2.d x.snd)) +
            uCell 1 (envInv (-envD n a0)) =
          resD n (toRes (j2.toLinearMap x.snd) + uCell 1 (envInv a0))
        rw [h1, h2, h3, hjz3]; abel }
  have hj3_ap : ∀ x : C3.Carrier, toRes (j3.toLinearMap x) =
      wCell 0 (lin2 x.snd).2.2 + uCell 0 (envInv (lin2 x.snd).2.1) +
        wCell 1 (lin2 x.snd).1 + uCell 1 (envInv x.fst) := fun x => by
    change toRes (j2.toLinearMap x.snd) + uCell 1 (envInv x.fst) = _
    rw [hj2_ap]
  have hj3_eval : ∀ x : C3.Carrier,
      toRes (j3.toLinearMap x) 0 = ((lin2 x.snd).2.2, envInv (lin2 x.snd).2.1) ∧
      toRes (j3.toLinearMap x) 1 = ((lin2 x.snd).1, envInv x.fst) := fun x => by
    rw [hj3_ap x]
    exact ⟨by ext <;> simp [wCell, uCell], by ext <;> simp [wCell, uCell]⟩
  have hj3_ker : ∀ x : C3.Carrier, shiftSq (toRes (j3.toLinearMap x)) = 0 := fun x => by
    rw [hj3_ap x]
    simp only [map_add]
    have hw0 : ∀ a, shiftSq (wCell 0 a) = 0 := fun _ => by simp [shiftSq, wCell]
    have hu0 : ∀ b, shiftSq (uCell 0 b) = 0 := fun _ => by simp [shiftSq, uCell]
    have hw1 : ∀ a, shiftSq (wCell 1 a) = 0 := fun _ => by simp [shiftSq, wCell]
    have hu1 : ∀ b, shiftSq (uCell 1 b) = 0 := fun _ => by simp [shiftSq, uCell]
    rw [hw0, hu0, hw1, hu1, add_zero, add_zero, add_zero]
  refine ⟨C3, hC3, j3, fun (x y : ConeCarrier _ C2.Carrier) hxy => ?_, hj3_ker,
    fun p hp => ?_, fun i (x : ConeCarrier _ C2.Carrier) hx => ?_⟩
  · have h0 := congrArg (fun q : (resMod n).Carrier => toRes q 0) hxy
    have h1 := congrArg (fun q : (resMod n).Carrier => toRes q 1) hxy
    rw [(hj3_eval x).1, (hj3_eval y).1] at h0
    rw [(hj3_eval x).2, (hj3_eval y).2] at h1
    have hu1 : x.fst = y.fst :=
      (gradeInv_invol x.fst).symm.trans
        ((congrArg envInv (Prod.mk.inj h1).2).trans (gradeInv_invol y.fst))
    have hw1 : (lin2 x.snd).1 = (lin2 y.snd).1 := (Prod.mk.inj h1).1
    have hu0 : (lin2 x.snd).2.1 = (lin2 y.snd).2.1 :=
      (gradeInv_invol (lin2 x.snd).2.1).symm.trans
        ((congrArg envInv (Prod.mk.inj h0).2).trans (gradeInv_invol (lin2 y.snd).2.1))
    have hw0 : (lin2 x.snd).2.2 = (lin2 y.snd).2.2 := (Prod.mk.inj h0).1
    have hsnd : x.snd = y.snd := lin2.injective (Prod.ext hw1 (Prod.ext hu0 hw0))
    exact ConeCarrier.ext hu1 hsnd
  · let t0 : C3.Carrier :=
      ⟨toEnv n (envInv (p 1).2), lin2.symm ((p 1).1, envInv (p 0).2, (p 0).1)⟩
    refine ⟨t0, ?_⟩
    have hge2 : ∀ m : ℕ, p (m + 2) = 0 := by
      intro m
      have hsh : ∀ q : ResCarrier, shiftSq q m = q (m + 2) := fun q => by
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ h1 h2 => simp [map_add, h1, h2]
        | single k ab =>
          rcases k with _ | _ | r
          · simp [shiftSq]
          · simp [shiftSq]
          · by_cases hr : r = m
            · subst hr; simp [shiftSq]
            · simp [shiftSq, hr]
      rw [← hsh p, hp]; rfl
    have he0 : toRes (j3.toLinearMap t0) 0 = p 0 := by
      rw [(hj3_eval t0).1]
      exact Prod.ext (by simp [t0]) (by simp [t0, gradeInv_invol])
    have he1 : toRes (j3.toLinearMap t0) 1 = p 1 := by
      rw [(hj3_eval t0).2]
      exact Prod.ext (by simp [t0]) (gradeInv_invol (p 1).2)
    ext k
    · rcases k with _ | _ | m
      · exact congrArg Prod.fst he0
      · exact congrArg Prod.fst he1
      · rw [hge2 m, hj3_ap]; simp [wCell, uCell]
    · rcases k with _ | _ | m
      · exact congrArg Prod.snd he0
      · exact congrArg Prod.snd he1
      · rw [hge2 m, hj3_ap]; simp [wCell, uCell]
  · have h0 := hx 0
    have h1 := hx 1
    rw [(hj3_eval x).1] at h0
    rw [(hj3_eval x).2] at h1
    refine ⟨?_, (hC2_part i x.snd).mpr ⟨h1.1, ?_, h0.1⟩⟩
    · have hm : envInv (envInv x.fst) ∈ envPart (i + 1) := envInv_mem h1.2
      exact (gradeInv_invol x.fst) ▸ hm
    · have hm : envInv (envInv (lin2 x.snd).2.1) ∈ envPart (i + 1) := envInv_mem h0.2
      exact (gradeInv_invol (lin2 x.snd).2.1) ▸ hm

lemma resMod_retract_data (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ST : Z2DGModule.{0, 0, 0} (envDGA n)) (deltaHom : resMod n ⟶ ST)
      (rhoHom : ST ⟶ resMod n),
      IsPerfectDGModule (envDGA n) ST ∧
      ∀ p : (resMod n).Carrier,
        toRes ((deltaHom ≫ rhoHom).toLinearMap p) =
          resH n (resD n (tauMap (toRes p)) - tauMap (resD n (toRes p))) := by
  obtain ⟨T, hTperf, inc, hinc_inj, hinc_ker, hinc_surj, hinc_mem⟩ := truncMod n
  let ST := shiftMod T
  have hST : IsPerfectDGModule (envDGA n) ST := isPerfect_shift hTperf
  -- Connecting map `δ_raw(p) = d(τ(p)) - τ(d(p))` lands in `ker(S²) = im(inc)`.
  let deltaRaw : ResCarrier → ResCarrier := fun p => resD n (tauMap p) - tauMap (resD n p)
  have hdelta_ker : ∀ p : ResCarrier, shiftSq (deltaRaw p) = 0 := fun p => by
    have hcomm : ∀ q : ResCarrier, shiftSq (resD n (tauMap q)) = resD n q := fun q => by
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q₁ q₂ h1 h2 => simp [map_add, h1, h2]
      | single k ab =>
        have hsp : Finsupp.single k ab = wCell k ab.1 + uCell k ab.2 := by
          rw [wCell, uCell, ← Finsupp.single_add]; simp
        have htw : ∀ m a, tauMap (wCell m a) = wCell (m + 2) a := fun _ _ => by simp [tauMap, wCell]
        have htu : ∀ m b, tauMap (uCell m b) = uCell (m + 2) b := fun _ _ => by simp [tauMap, uCell]
        have hsw : ∀ m a, shiftSq (wCell (m + 2) a) = wCell m a := fun _ _ => by
          simp [shiftSq, wCell]
        have hsu : ∀ m b, shiftSq (uCell (m + 2) b) = uCell m b := fun _ _ => by
          simp [shiftSq, uCell]
        rw [hsp, map_add, map_add, map_add, map_add, htw, htu]
        cases k with
        | zero =>
          simp [resD_wCell_succ, resD_uCell_succ, resD_wCell_zero, resD_uCell_zero, map_add,
            hsw, hsu, show ∀ a, shiftSq (wCell 1 a) = 0 from fun _ => by simp [shiftSq, wCell],
            show ∀ b, shiftSq (uCell 1 b) = 0 from fun _ => by simp [shiftSq, uCell]]
        | succ m =>
          simp [resD_wCell_succ, resD_uCell_succ, map_add, hsw, hsu]
    simp [deltaRaw, map_sub, hcomm, shiftSq_tau]
  have hdelta_ex : ∀ p : ResCarrier,
      ∃ t : T.Carrier, toRes (inc.toLinearMap t) = deltaRaw p :=
    fun p => hinc_surj (deltaRaw p) (hdelta_ker p)
  let liftT : ResCarrier → T.Carrier := fun p => Classical.choose (hdelta_ex p)
  have hlift : ∀ p : ResCarrier, toRes (inc.toLinearMap (liftT p)) = deltaRaw p :=
    fun p => Classical.choose_spec (hdelta_ex p)
  let deltaHom : resMod n ⟶ ST :=
    { toLinearMap :=
        { toFun := fun p : ResCarrier => ⟨liftT p⟩
          map_add' := fun (p q : ResCarrier) => congrArg ShiftCarrier.mk (hinc_inj (by
            have h1 : toRes (inc.toLinearMap (liftT (p + q))) =
                deltaRaw (p + q) := hlift (p + q)
            have h2 : toRes (inc.toLinearMap (liftT p + liftT q)) =
                deltaRaw p + deltaRaw q := by
              rw [map_add, toRes_add]
              exact congrArg₂ (fun a b : ResCarrier => a + b) (hlift p) (hlift q)
            have h3 : deltaRaw (p + q) = deltaRaw p + deltaRaw q := by
              simp only [deltaRaw, map_add]; abel
            exact h1.trans (h3.trans h2.symm)))
          map_smul' := fun r (p : ResCarrier) => congrArg ShiftCarrier.mk (hinc_inj (by
            let r0 : EnvElem := r
            have h1 : toRes (inc.toLinearMap (liftT (r0 • p))) =
                deltaRaw (r0 • p) := hlift (r0 • p)
            have h2 : toRes (inc.toLinearMap (gradeInv (envDGA n) r • liftT p)) =
                envInv r0 • deltaRaw p := by
              rw [inc.toLinearMap.map_smul, toRes_smul]
              have hgi : (gradeInv (envDGA n) r : EnvElem) = envInv r0 :=
                gradeInv_envElem (n := n) r
              rw [hgi]
              exact congrArg (fun z : ResCarrier => envInv r0 • z) (hlift p)
            have h3 : deltaRaw (r0 • p) = envInv r0 • deltaRaw p := by
              show resD n (tauMap (r0 • p)) - tauMap (resD n (r0 • p)) =
                envInv r0 • (resD n (tauMap p) - tauMap (resD n p))
              rw [tau_smul r0 p, resD_smul_gen n r0 (tauMap p), resD_smul_gen n r0 p,
                tauMap.map_add, tau_smul (envD n r0) p, tau_smul (envInv r0) (resD n p), smul_sub]
              abel
            exact h1.trans (h3.trans h2.symm))) }
      map_mem := fun {i} (p : ResCarrier) hp => hinc_mem (i + 1) (liftT p) (by
        rw [hlift p]
        have hp' : p ∈ resPart i := hp
        have h1 : resD n (tauMap p) ∈ resPart (i + 1) := (resMod n).d_mem (tau_deg hp')
        have hdp : resD n p ∈ resPart (i + 1) := (resMod n).d_mem hp'
        have h2 : tauMap (resD n p) ∈ resPart (i + 1) := tau_deg hdp
        exact Submodule.sub_mem _ h1 h2)
      comm_d := fun (p : ResCarrier) => congrArg ShiftCarrier.mk (hinc_inj (by
        have h1 : toRes (inc.toLinearMap (liftT (resD n p))) =
            deltaRaw (resD n p) := hlift (resD n p)
        have h2 : toRes (inc.toLinearMap (-T.d (liftT p))) =
            -resD n (deltaRaw p) := by
          rw [map_neg, toRes_neg, inc.comm_d]
          exact congrArg (fun z : ResCarrier => -resD n z) (hlift p)
        have h3 : deltaRaw (resD n p) = -resD n (deltaRaw p) := by
          simp [deltaRaw, resD_sq]
        exact h1.trans (h3.trans h2.symm))) }
  -- Retraction `ρ : ST ⟶ resMod n` given by `h ∘ inc`.
  have hrho_d : ∀ t : T.Carrier,
      resH n (toRes (inc.toLinearMap (-T.d t))) =
        resD n (resH n (toRes (inc.toLinearMap t))) := fun t => by
    have h1 : toRes (inc.toLinearMap (-T.d t)) = -resD n (toRes (inc.toLinearMap t)) := by
      rw [inc.toLinearMap.map_neg, toRes_neg, inc.comm_d]; rfl
    rw [h1, (resH n).map_neg]
    have h := dh_add_hd n hn (toRes (inc.toLinearMap t))
    rw [hinc_ker t] at h
    exact neg_eq_of_add_eq_zero_left h
  let rhoHom : ST ⟶ resMod n :=
    { toLinearMap :=
        { toFun := fun (x : ShiftCarrier T.Carrier) =>
            (resH n (toRes (inc.toLinearMap x.val)) : (resMod n).Carrier)
          map_add' := fun (x y : ShiftCarrier T.Carrier) => by
            show resH n (toRes (inc.toLinearMap (x.val + y.val))) =
              resH n (toRes (inc.toLinearMap x.val)) + resH n (toRes (inc.toLinearMap y.val))
            rw [inc.toLinearMap.map_add, toRes_add, (resH n).map_add]
          map_smul' := fun r (x : ShiftCarrier T.Carrier) => by
            show resH n (toRes (inc.toLinearMap (gradeInv (envDGA n) r • x.val))) =
              (r : EnvElem) • resH n (toRes (inc.toLinearMap x.val))
            rw [inc.toLinearMap.map_smul, toRes_smul]
            have hgi : envInv (gradeInv (envDGA n) r) = (r : EnvElem) := by
              rw [gradeInv_envElem (n := n) r]; exact gradeInv_invol r
            exact (resH_smul n (gradeInv (envDGA n) r) (toRes (inc.toLinearMap x.val))).trans
              (congrArg (· • resH n (toRes (inc.toLinearMap x.val))) hgi) }
      map_mem := fun {i} (x : ShiftCarrier T.Carrier) hx => by
        have ht : x.val ∈ T.part (i + 1) := hx
        have hh : resH n (toRes (inc.toLinearMap x.val)) ∈ resPart (i + 1 + 1) :=
          resH_deg n (inc.map_mem ht)
        rwa [zmod2_add_one_add_one] at hh
      comm_d := fun (x : ShiftCarrier T.Carrier) => hrho_d x.val }
  refine ⟨ST, deltaHom, rhoHom, hST, fun p => ?_⟩
  have h1 : toRes ((deltaHom ≫ rhoHom).toLinearMap p) =
      resH n (toRes (inc.toLinearMap (liftT (toRes p)))) := rfl
  rw [h1, hlift]

noncomputable def resRetractHomotopy (n : ℕ) :
    (resMod n).Carrier →ₗ[ℚ] (resMod n).Carrier where
  toFun p := (-(resH n (tauMap (toRes p))) : ResCarrier)
  map_add' p q := by
    have h1 : toRes (p + q) = toRes p + toRes q := rfl
    exact (congrArg (fun z => -(resH n (tauMap z))) h1).trans
      (by rw [map_add, map_add, neg_add]; rfl)
  map_smul' q p := by
    have h1 : toRes (q • p) = q • toRes p := rfl
    exact (congrArg (fun z => -(resH n (tauMap z))) h1).trans
      (by rw [map_smul, map_smul]; exact (smul_neg q (resH n (tauMap (toRes p)))).symm)

lemma diagMod_pos_isPerfect (n : ℕ) (hn : 1 ≤ n) :
    IsPerfectDGModule (envDGA n) (diagMod n) := by
  obtain ⟨ST, deltaHom, rhoHom, hST, hcomp_ap⟩ := resMod_retract_data n hn
  have toRes_inj : Function.Injective (@toRes n) := fun _ _ h => h
  have toRes_sub : ∀ p q : (resMod n).Carrier, toRes (p - q) = toRes p - toRes q :=
    fun _ _ => rfl
  have hK_ap : ∀ p : (resMod n).Carrier,
      toRes (resRetractHomotopy n p) = -(resH n (tauMap (toRes p))) := fun _ => rfl
  have hK_deg : ∀ {i : ZMod 2} {m : (resMod n).Carrier},
      m ∈ (resMod n).part i → resRetractHomotopy n m ∈ (resMod n).part (i + 1) :=
    fun hm => Submodule.neg_mem _ (resH_deg n (tau_deg hm))
  have hK_smul : ∀ {i : ZMod 2} {r : (envDGA n).Carrier} (m : (resMod n).Carrier),
      r ∈ (envDGA n).part i →
        resRetractHomotopy n (r • m) = koszulSign i • (r • resRetractHomotopy n m) := by
    intro i r m hr
    rcases zmod2_cases i with rfl | rfl
    · rw [koszulSign_zero, one_zsmul]
      apply toRes_inj
      let r0 : EnvElem := r
      have hgr : envInv r0 = r0 := by
        rw [← gradeInv_envElem (n := n) r, gradeInv_of_mem (envDGA n) hr,
          koszulSign_zero, one_zsmul]
      have h1 : toRes (resRetractHomotopy n (r • m)) =
          -(r0 • resH n (tauMap (toRes m))) := by
        rw [hK_ap, toRes_smul]
        exact congrArg Neg.neg ((congrArg (resH n) (tau_smul r0 (toRes m))).trans
          ((resH_smul n r0 (tauMap (toRes m))).trans
            (congrArg (· • resH n (tauMap (toRes m))) hgr)))
      have h2 : toRes (r • resRetractHomotopy n m) =
          r0 • -(resH n (tauMap (toRes m))) := by
        rw [toRes_smul, hK_ap]; rfl
      rw [h1, h2, smul_neg]
    · rw [koszulSign_one, neg_one_zsmul]
      apply toRes_inj
      let r0 : EnvElem := r
      have hgr : envInv r0 = -r0 := by
        rw [← gradeInv_envElem (n := n) r, gradeInv_of_mem (envDGA n) hr,
          koszulSign_one, neg_one_zsmul]; rfl
      have h1 : toRes (resRetractHomotopy n (r • m)) =
          -((-r0) • resH n (tauMap (toRes m))) := by
        rw [hK_ap, toRes_smul]
        exact congrArg Neg.neg ((congrArg (resH n) (tau_smul r0 (toRes m))).trans
          ((resH_smul n r0 (tauMap (toRes m))).trans
            (congrArg (· • resH n (tauMap (toRes m))) hgr)))
      have h2 : toRes (-(r • resRetractHomotopy n m)) =
          -(r0 • -(resH n (tauMap (toRes m)))) := by
        rw [toRes_neg, toRes_smul, hK_ap]; rfl
      rw [h1, h2, neg_smul, smul_neg]
  have hK_htp : ∀ m : (resMod n).Carrier,
      (deltaHom ≫ rhoHom).toLinearMap m - (𝟙 (resMod n) : resMod n ⟶ resMod n).toLinearMap m =
        (resMod n).d (resRetractHomotopy n m) + resRetractHomotopy n ((resMod n).d m) := by
    intro m
    apply toRes_inj
    have hd : ∀ x : (resMod n).Carrier, toRes ((resMod n).d x) = resD n (toRes x) :=
      fun _ => rfl
    have hid : toRes ((𝟙 (resMod n) : resMod n ⟶ resMod n).toLinearMap m) = toRes m := rfl
    have h := dh_add_hd n hn (tauMap (toRes m))
    rw [shiftSq_tau] at h
    have hcan : ∀ (a b c d : ResCarrier), d = c + a → a - b - d = -c + -b :=
      fun _ _ _ _ he => by rw [he]; abel
    rw [toRes_sub, toRes_add, hcomp_ap, hid, hd, hK_ap, hK_ap, hd, map_sub, map_neg]
    exact hcan _ _ _ _ h.symm
  have hret : (quasiIso (envDGA n)).Q.map (deltaHom ≫ rhoHom) =
      (quasiIso (envDGA n)).Q.map (𝟙 (resMod n)) :=
    qmap_eq_of_homotopy (deltaHom ≫ rhoHom) (𝟙 (resMod n))
      (resRetractHomotopy n) hK_deg hK_smul hK_htp
  have hcomp : (quasiIso (envDGA n)).Q.map deltaHom ≫ (quasiIso (envDGA n)).Q.map rhoHom =
      𝟙 ((quasiIso (envDGA n)).Q.obj (resMod n)) :=
    ((quasiIso (envDGA n)).Q.map_comp deltaHom rhoHom).symm.trans
      (hret.trans (CategoryTheory.Functor.map_id (quasiIso (envDGA n)).Q (resMod n)))
  have hres : IsPerfectDGModule (envDGA n) (resMod n) :=
    IsPerfectObj.retract _ _ hcomp hST
  exact isPerfect_of_qiso_to (augHom n) (isQuasiIso_augHom n) hres

lemma main_proof (n : ℕ) :
    (∃ (A : Z2DGAlgebra.{0, 0} ℚ) (x e : A.Carrier), IsTwistedCliffordPolyDGA n A x e) ∧
    ∀ (A : Z2DGAlgebra.{0, 0} ℚ) (x e : A.Carrier),
      IsTwistedCliffordPolyDGA n A x e → IsHomologicallySmooth A := by
  refine ⟨⟨algDGA n, xGen, eGen, isTwisted_algDGA n⟩, fun A x e hA => ?_⟩
  have hP : IsPerfectDGModule (envDGA n) (diagMod n) := by
    cases n with
    | zero => exact diagMod_zero_isPerfect
    | succ m => exact diagMod_pos_isPerfect (m + 1) (Nat.succ_pos m)
  exact isHomologicallySmooth_of_model (equivOfIsTwisted n A x e hA)
    (isEnveloping_envDGA n) (isDiagonal_diagMod n) hP

end MO33421Proof

/-- Affirmative solution to MathOverflow 33421 (Question 1): for every `n : ℕ`, the `ℤ/2ℤ`-graded
differential graded algebra over `ℚ` generated by an even element `x` and an odd element `e` with
relations `x * e = e * x` and `e ^ 2 = 1` and differential `d(x) = 0`, `d(e) = x ^ n` exists and
is homologically smooth. -/
theorem OMA.solution : type_of% @OMA.S_mo_33421.main :=
  MO33421Proof.main_proof
