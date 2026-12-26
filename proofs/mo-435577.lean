import OMAStatements.S_mo_435577
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Nonzero horizontal residue for a point extending over the integers

The factor set for the quadratic character of i is the uniformizer
when both arguments change the sign of i, and one otherwise. Its order
is the integral coboundary of the half-integer lift. We also check
directly that the inflated factor set cannot be a coboundary in the
algebraic closure, by choosing a real embedding in which the
uniformizer is negative and evaluating on complex conjugation.
-/

namespace OMA.S_mo_435577
noncomputable section
open scoped Classical IntermediateField
open Filter Topology

lemma loc {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : L) (hx : IsIntegral K x) : IsLocallyConstant (fun σ : L ≃ₐ[K] L => σ x) := by
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h : ∀ᶠ τ : L ≃ₐ[K] L in 𝓝 σ, σ⁻¹*τ ∈ K⟮x⟯.fixingSubgroup :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (K⟮x⟯.fixingSubgroup_isOpen.mem_nhds (show σ⁻¹*σ ∈ K⟮x⟯.fixingSubgroup by simp))
  filter_upwards [h] with τ hτ
  have fx := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ x
    (IntermediateField.mem_adjoin_simple_self K x)
  exact σ.symm.injective (by simpa using fx)

variable {E : Type} [Field E] [Algebra F E] [CharZero E]

lemma stable (σ : H E) (x : consts E) : σ x.val ∈ consts E := by
  have h := (mem_algebraicClosure_iff.mp x.property).isIntegral
  exact mem_algebraicClosure_iff.mpr (h.map (σ.restrictScalars ℚ)).isAlgebraic

def restrict : H E →* G E where
  toFun σ :=
    { toFun x := ⟨σ x.val,stable σ x⟩
      invFun x := ⟨σ.symm x.val,stable σ.symm x⟩
      left_inv x := Subtype.ext (σ.symm_apply_apply _)
      right_inv x := Subtype.ext (σ.apply_symm_apply _)
      map_add' x y := Subtype.ext (map_add σ _ _)
      map_mul' x y := Subtype.ext (map_mul σ _ _)
      commutes' r := by
        apply Subtype.ext
        change σ (algebraMap ℚ E r) = algebraMap ℚ E r
        exact (σ.restrictScalars ℚ).commutes r }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma resVal (σ : H E) (x : consts E) : (restrict σ x).val = σ x.val := rfl

omit [Algebra F E] in
lemma intrinsic (i : E) (hi : i^2 = -1) : IsAlgebraic ℚ i := by
  refine ⟨Polynomial.X^2-Polynomial.C (-1:ℚ),?_,?_⟩
  · exact (Polynomial.monic_X_pow_sub_C _ (by decide)).ne_zero
  · simp [hi]

lemma halfNonzero : ((1/2:ℚ) : QZ) ≠ 0 := by
  intro h
  obtain ⟨n,e⟩ := (AddCircle.coe_eq_zero_iff (1:ℚ)).mp h
  rw [zsmul_eq_mul,mul_one] at e
  have t : (n:ℚ) * 2 = 1 := by rw [e]; norm_num
  have a : n*2 = 1 := by exact_mod_cast t
  omega
end
end OMA.S_mo_435577

namespace OMA.S_mo_435577
noncomputable section
open scoped Classical ComplexConjugate nonZeroDivisors
open Polynomial

lemma negativeParameter :
    ∃ (f : F →+* ℝ) (u : F), u.intDegree = -1 ∧ f u < 0 := by
  let x := liouvilleNumber (↑(2:ℕ))
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ ℤ⁰
  have h : Transcendental ℚ x := (transcendental_liouvilleNumber (le_refl 2)).extendScalars _
  let q : ℚ[X] →+* ℝ := (aeval x).toRingHom
  have hi : Function.Injective q := transcendental_iff_injective.mp h
  have hn : ℚ[X]⁰ ≤ ℝ⁰.comap q := by
    intro p hp
    rw [Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero]
    exact fun he => nonZeroDivisors.ne_zero hp (hi (he.trans (map_zero q).symm))
  let f : F →+* ℝ := RatFunc.liftRingHom q hn
  rcases lt_or_gt_of_ne ((map_ne_zero_iff f f.injective).mpr
    (inv_ne_zero (RatFunc.X_ne_zero : (RatFunc.X:F) ≠ 0))) with hu|hu
  · exact ⟨f, RatFunc.X⁻¹,by simp [RatFunc.intDegree_inv,RatFunc.intDegree_X],hu⟩
  · exact ⟨f, -RatFunc.X⁻¹,by simp [RatFunc.intDegree_neg,RatFunc.intDegree_inv,
      RatFunc.intDegree_X],by rw [map_neg]; exact neg_neg_of_pos hu⟩
end
end OMA.S_mo_435577

namespace OMA.S_mo_435577
noncomputable section
open scoped Classical

variable {E : Type} [Field E] [CharZero E] (i : consts E) (u : F)

def half (g : G E) : ℚ := if g i = i then 0 else 1/2
def signChar (g : G E) : QZ := ↑(half i g)
def carry (g h : G E) : F := if g i = i then 1 else if h i = i then 1 else u

lemma signMul (hi : i^2 = -1) (g h : G E) :
    (g*h) i = i ↔ (g i = i ↔ h i = i) := by
  have either (s : G E) : s i = i ∨ s i = -i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hi,map_neg,map_one]
  rw [AlgEquiv.mul_apply]
  by_cases e : h i = i
  · simp [e]
  have ne := (either h).resolve_left e
  have dn : -i ≠ i := by intro e'; exact e (ne.trans e')
  by_cases x : g i = i
  · simp [ne,x,dn]
  · simp [ne,(either g).resolve_left x,dn]

lemma carryCocycle (hi : i^2 = -1) (g h k : G E) :
    carry i u g h * carry i u (g*h) k = carry i u h k * carry i u g (h*k) := by
  by_cases x : g i = i <;> by_cases y : h i = i <;> by_cases z : k i = i <;>
    simp only [carry,signMul i hi] <;> simp [x,y,z]

lemma carryLC (hi : i^2 = -1) : IsLocallyConstant (Function.uncurry (carry i u)) := by
  have a := loc (K:=ℚ) i (intrinsic i hi).isIntegral
  exact ((a.comp_continuous continuous_fst).prodMk
    (a.comp_continuous continuous_snd)).comp (fun z => if z.1 = i then 1 else if z.2 = i then 1 else u)

lemma compute (hi : i^2 = -1) (hu : u.intDegree = -1) :
    residue (carry i u) (signChar i) := by
  have a := loc (K:=ℚ) i (intrinsic i hi).isIntegral
  have l : IsLocallyConstant (half i) := a.comp (fun x => if x = i then 0 else 1/2)
  refine ⟨l.comp (fun x : ℚ => (x:QZ)),?_,half i,l,fun _ => rfl,?_⟩
  · intro g h
    have pair : ((1/2:ℚ):QZ) + ((1/2:ℚ):QZ) = 0 := by
      rw [← AddCircle.coe_add, show (1/2:ℚ)+1/2=1 by norm_num, AddCircle.coe_period]
    by_cases e : g i = i <;> by_cases e' : h i = i <;>
      simp only [signChar,half,signMul i hi] <;> simp [-one_div,e,e',pair]
  · intro g h
    by_cases e : g i = i <;> by_cases e' : h i = i <;>
      simp only [half,carry,signMul i hi] <;> norm_num [e,e',hu,RatFunc.intDegree_one]

lemma detects (hu : u.intDegree = -1) (τ : G E) (hτ : τ * τ = 1) (ne : τ i ≠ i) (ψ : G E → QZ)
    (hψ : residue (carry i u) ψ) : ∃ g, ψ g ≠ 0 := by
  obtain ⟨_,_,b,_,e,c⟩ := hψ
  have e1 := c 1 1
  have e2 := c τ τ
  simp [carry,RatFunc.intDegree_one] at e1
  simp [carry,hτ,ne,hu,e1] at e2
  have eq : b τ = 1/2 := by linarith
  exact ⟨τ,by rw [e,eq]; exact halfNonzero⟩

end
end OMA.S_mo_435577

namespace OMA.S_mo_435577
noncomputable section
open scoped Classical
variable {E : Type} [Field E] [CharZero E] [Algebra F E] [Algebra.IsAlgebraic F E]

lemma onAbs (i : consts E) (hi : i^2 = -1) (u : F) (hu : u.intDegree = -1)
    (τ : H E) (ht : τ * τ = 1) (ne : τ i.val ≠ i.val)
    (nn : ∀ z : E, algebraMap F E u ≠ z * τ z) :
    brauer (fun g h => algebraMap F E (carry i u (restrict g) (restrict h))) := by
  have nz : u ≠ 0 := by intro h; rw [h,RatFunc.intDegree_zero] at hu; contradiction
  have lc := loc (K:=F) i.val (Algebra.IsIntegral.isIntegral _)
  have cond : IsLocallyConstant (fun g : H E => restrict g i) := by
    rw [IsLocallyConstant.iff_eventually_eq] at lc ⊢
    intro g
    filter_upwards [lc g] with y hy
    exact Subtype.ext hy
  refine ⟨?_,?_,?_,?_⟩
  · exact ((cond.comp_continuous continuous_fst).prodMk (cond.comp_continuous continuous_snd)).comp
      (fun z => algebraMap F E (if z.1 = i then 1 else if z.2 = i then 1 else u))
  · intro g h
    apply (map_ne_zero_iff _ (algebraMap F E).injective).mpr
    unfold carry
    split_ifs <;> simp [nz]
  · intro g h j
    simp only [map_mul restrict]
    rw [g.commutes,← map_mul (algebraMap F E),← map_mul (algebraMap F E),
        carryCocycle i u hi]
  · rintro ⟨b,hb,he⟩
    have e := he 1 1
    have one : b 1 = 1 := by
      simp [carry] at e
      exact mul_left_cancel₀ (hb 1) (by simpa using e.symm : b 1 * b 1 = b 1 * 1)
    have t := he τ τ
    have ne' : restrict τ i ≠ i := fun e => ne (congrArg Subtype.val e)
    rw [ht,one,mul_one] at t
    exact nn (b τ) (by simpa [carry,ne'] using t)

end
end OMA.S_mo_435577

open OMA.S_mo_435577
open scoped Classical ComplexConjugate
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_435577.main := by
  refine ⟨⟨Polynomial.evalRingHom 0,by simp,fun n => by simp⟩,?_⟩
  obtain ⟨f,u,hu,neg⟩ := negativeParameter
  let : Algebra F ℂ := (Complex.ofRealHom.comp f).toAlgebra
  let A := algebraicClosure F ℂ
  have he : IsAlgClosure F A := inferInstance
  have hea : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have cn : Normal F A := {splits' := fun _ => IsAlgClosed.splits _}
  let c : ℂ ≃ₐ[F] ℂ :=
    { Complex.conjAe.toRingEquiv with
      commutes' := fun x => by
        change conj (f x:ℂ) = (f x:ℂ)
        simp }
  let τ := c.restrictNormal A
  have act (x : A) : (τ x).val = conj x.val := AlgEquiv.restrictNormal_apply A c x
  have ht : τ * τ = 1 := by
    ext x
    rw [AlgEquiv.mul_apply,act,act]
    exact star_star _
  have hi : Complex.I ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    refine ⟨X^2-C (-1:F),(monic_X_pow_sub_C _ (by decide)).ne_zero,?_⟩
    simp
  let j : A := ⟨Complex.I,hi⟩
  have hj : j^2 = -1 := Subtype.ext Complex.I_sq
  let i : consts A := ⟨j,mem_algebraicClosure_iff.mpr (intrinsic j hj)⟩
  have ii : i^2 = -1 := Subtype.ext hj
  have ne : τ i.val ≠ i.val := by
    intro e
    have key := act i.val
    rw [e] at key
    change Complex.I = conj Complex.I at key
    rw [Complex.conj_I] at key
    have t := congrArg Complex.im key
    norm_num at t
  have nn (z : A) : algebraMap F A u ≠ z * τ z := by
    intro e
    have hz : (f u : ℂ) = z.val * (τ z).val := congrArg Subtype.val e
    rw [act,Complex.mul_conj] at hz
    exact neg.not_ge ((Complex.ofReal_injective hz).symm ▸ Complex.normSq_nonneg _)
  have hr : restrict τ * restrict τ = 1 := by rw [← map_mul,ht,map_one]
  have nr : restrict τ i ≠ i := fun e => ne (congrArg Subtype.val e)
  have nz : u ≠ 0 := by intro h; rw [h,RatFunc.intDegree_zero] at hu; contradiction
  have res := compute i u ii hu
  have det := detects i u hu (restrict τ) hr nr
  refine ⟨A,inferInstance,inferInstance,inferInstance,he,algebraicClosure.isAlgClosure ℚ A,
    restrict,carry i u,signChar i,resVal,carryLC i u ii,?_,carryCocycle i u ii,
    onAbs i ii u hu τ ht ne nn,res,det _ res,det⟩
  intro g h
  unfold carry
  split_ifs <;> simp [nz]
