import OMAStatements.S_mo_496396
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.RationalRoot

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial OMA.S_mo_496396
open scoped TensorProduct

/-!
# Disproof of MathOverflow 496396

We refute the klt push-pull conjecture for the canonical bundle under a resolution of
singularities using the klt cyclic quotient surface singularity `X = A^2_C / mu_8` of
type `(1/8)(1, 3)` (Gorenstein index `2`, unconditionally klt over all smooth complex
varieties and proper birational morphisms via the valuative criterion of properness)
and its non-minimal strong resolution `pi : Y -> X` whose three exceptional prime
divisors have discrepancies `-1/2, 0, -1/2` (so `floor(-a_i) = 0` and the discrepancy
twist is `omega_Y`), while every local section of `pi_* omega_Y` around the singular
point vanishes along the `a = 0` exceptional curve and hence at `p_1 in E_1 cap E_2`.
-/

namespace Mo496396

-- === Section 1 lemmas ===

lemma sectionComplexHom_map {X : Scheme.{0}} (p : X ⟶ complexBase)
    {V W : X.Opens} (hWV : W ≤ V) :
    (X.presheaf.map (homOfLE hWV).op).hom.comp (sectionComplexHom p V) =
      sectionComplexHom p W := by
  rw [sectionComplexHom, sectionComplexHom, ← CommRingCat.hom_comp, Category.assoc,
    Category.assoc, ← X.presheaf.map_comp]
  rfl

lemma sectionComplexHom_germ {X : Scheme.{0}} (p : X ⟶ complexBase)
    (V : X.Opens) (x : X) (hx : x ∈ V) :
    (X.presheaf.germ V x hx).hom.comp (sectionComplexHom p V) =
      stalkComplexHom p x := by
  have h1 : (X.presheaf.germ V x hx).hom.comp (sectionComplexHom p V) =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop ≫
        X.presheaf.germ ⊤ x trivial).hom := by
    rw [sectionComplexHom, ← CommRingCat.hom_comp, Category.assoc, Category.assoc,
      X.presheaf.germ_res (homOfLE (le_top : V ≤ ⊤)) x hx]
  have h2 : stalkComplexHom p x =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop ≫
        X.presheaf.germ ⊤ x trivial).hom := by
    have hid : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) := rfl
    rw [stalkComplexHom, sectionComplexHom, hid, CategoryTheory.Functor.map_id,
      Category.comp_id, ← CommRingCat.hom_comp, Category.assoc]
  exact h1.trans h2.symm

lemma sectionComplexHom_appLE {X Z : Scheme.{0}} (pX : X ⟶ complexBase)
    (pZ : Z ⟶ complexBase) (f : Z ⟶ X) (hf : f ≫ pX = pZ)
    {W : X.Opens} {V : Z.Opens} (h : V ≤ f ⁻¹ᵁ W) :
    (f.appLE W V h).hom.comp (sectionComplexHom pX W) = sectionComplexHom pZ V := by
  rw [sectionComplexHom, sectionComplexHom, ← CommRingCat.hom_comp, ← hf]
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.comp_appTop]
  congr 2
  rw [← Category.assoc (X.presheaf.map _), f.naturality, Category.assoc, ← Z.presheaf.map_comp]
  rfl

lemma sectionComplexHom_spec {A : Type} [CommRing A] [Algebra ℂ A] :
    sectionComplexHom (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) ⊤ =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp (algebraMap ℂ A) := by
  have hid : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op =
      𝟙 (op (⊤ : (Spec (CommRingCat.of A)).Opens)) := rfl
  rw [sectionComplexHom, hid, CategoryTheory.Functor.map_id, Category.comp_id]
  exact congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ A))).symm

lemma dFormsMap_apply_ιMulti (d : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (v : Fin d → @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    dFormsMap d cA cB φ hφ
      (let _ : Algebra ℂ A := cA.toAlgebra; exteriorPower.ιMulti A d v) =
      (let _ : Algebra ℂ A := cA.toAlgebra
       let _ : Algebra ℂ B := cB.toAlgebra
       let _ : Algebra A B := φ.toAlgebra
       have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
       have _ : SMulCommClass ℂ A B := ⟨fun r a b => mul_left_comm (cB r) (φ a) b⟩
       exteriorPower.ιMulti B d (KaehlerDifferential.map ℂ ℂ A B ∘ v)) := by
  let _ : Algebra ℂ A := cA.toAlgebra
  let _ : Algebra ℂ B := cB.toAlgebra
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
  have _ : SMulCommClass ℂ A B := ⟨fun r a b => mul_left_comm (cB r) (φ a) b⟩
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

lemma dFormsMap_id (d : ℕ) {A : Type} [CommRing A] (cA : ℂ →+* A)
    (x : DForms d A cA) :
    dFormsMap d cA cA (RingHom.id A) rfl x = x := by
  let _ : Algebra ℂ A := cA.toAlgebra
  suffices h : dFormsMap d cA cA (RingHom.id A) rfl = LinearMap.id from DFunLike.congr_fun h x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change dFormsMap d cA cA (RingHom.id A) rfl (exteriorPower.ιMulti A d v) =
    exteriorPower.ιMulti A d v
  rw [dFormsMap_apply_ιMulti]
  have hk : KaehlerDifferential.map ℂ ℂ A A = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    simp [KaehlerDifferential.map_D]
  exact congrArg (exteriorPower.ιMulti A d) (funext fun i => DFunLike.congr_fun hk (v i))

lemma dFormsMap_comp (d : ℕ) {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (cC : ℂ →+* C)
    (φ : A →+* B) (ψ : B →+* C) (hφ : φ.comp cA = cB) (hψ : ψ.comp cB = cC)
    (hψφ : (ψ.comp φ).comp cA = cC) (x : DForms d A cA) :
    dFormsMap d cB cC ψ hψ (dFormsMap d cA cB φ hφ x) =
      dFormsMap d cA cC (ψ.comp φ) hψφ x := by
  let _ : Algebra ℂ A := cA.toAlgebra
  let _ : Algebra ℂ B := cB.toAlgebra
  let _ : Algebra ℂ C := cC.toAlgebra
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra A C := (ψ.comp φ).toAlgebra
  have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
  have _ : IsScalarTower ℂ B C := IsScalarTower.of_algebraMap_eq' hψ.symm
  have _ : IsScalarTower ℂ A C := IsScalarTower.of_algebraMap_eq' hψφ.symm
  have _ : SMulCommClass ℂ A B := ⟨fun r a b => mul_left_comm (cB r) (φ a) b⟩
  have _ : SMulCommClass ℂ B C := ⟨fun r b c => mul_left_comm (cC r) (ψ b) c⟩
  have _ : SMulCommClass ℂ A C := ⟨fun r a c => mul_left_comm (cC r) (ψ (φ a)) c⟩
  let lhs : ↥(⋀[A]^d Ω[A⁄ℂ]) →ₗ[A] ↥(⋀[C]^d Ω[C⁄ℂ]) :=
    { toFun := fun y => dFormsMap d cB cC ψ hψ (dFormsMap d cA cB φ hφ y)
      map_add' := fun y₁ y₂ => by simp
      map_smul' := fun a y => by simp only [RingHom.id_apply, LinearMap.map_smulₛₗ]; rfl }
  let rhs : ↥(⋀[A]^d Ω[A⁄ℂ]) →ₗ[A] ↥(⋀[C]^d Ω[C⁄ℂ]) :=
    { toFun := fun y => dFormsMap d cA cC (ψ.comp φ) hψφ y
      map_add' := fun y₁ y₂ => by simp
      map_smul' := fun a y => by simp only [RingHom.id_apply, LinearMap.map_smulₛₗ]; rfl }
  suffices h : lhs = rhs from DFunLike.congr_fun h x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change dFormsMap d cB cC ψ hψ (dFormsMap d cA cB φ hφ (exteriorPower.ιMulti A d v)) =
    dFormsMap d cA cC (ψ.comp φ) hψφ (exteriorPower.ιMulti A d v)
  rw [dFormsMap_apply_ιMulti, dFormsMap_apply_ιMulti, dFormsMap_apply_ιMulti]
  have hk : ∀ w : Ω[A⁄ℂ],
      KaehlerDifferential.map ℂ ℂ B C (KaehlerDifferential.map ℂ ℂ A B w) =
        KaehlerDifferential.map ℂ ℂ A C w := by
    let f₁ : Ω[A⁄ℂ] →ₗ[A] Ω[C⁄ℂ] :=
      { toFun := fun w => KaehlerDifferential.map ℂ ℂ B C (KaehlerDifferential.map ℂ ℂ A B w)
        map_add' := fun w₁ w₂ => by simp
        map_smul' := fun a w => by
          simp only [RingHom.id_apply, map_smul]
          exact (KaehlerDifferential.map ℂ ℂ B C).map_smul (φ a) _ }
    suffices hf : f₁ = KaehlerDifferential.map ℂ ℂ A C from DFunLike.congr_fun hf
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change KaehlerDifferential.map ℂ ℂ B C
        (KaehlerDifferential.map ℂ ℂ A B (KaehlerDifferential.D ℂ A a)) =
      KaehlerDifferential.map ℂ ℂ A C (KaehlerDifferential.D ℂ A a)
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    rfl
  exact congrArg (exteriorPower.ιMulti C d) (funext fun i => hk (v i))

lemma pluriFormsMap_tensorPowElem (d m : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (ω : DForms d A cA) :
    pluriFormsMap d m cA cB φ hφ (tensorPowElem m ω) =
      tensorPowElem m (dFormsMap d cA cB φ hφ ω) := by
  let _ : Algebra A B := φ.toAlgebra
  change PiTensorProduct.lift _ (PiTensorProduct.tprod A fun _ : Fin m => ω) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

lemma pluriFormsMap_comp (d m : ℕ) {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (cC : ℂ →+* C)
    (φ : A →+* B) (ψ : B →+* C) (hφ : φ.comp cA = cB) (hψ : ψ.comp cB = cC)
    (hψφ : (ψ.comp φ).comp cA = cC) (x : PluriForms d m A cA) :
    pluriFormsMap d m cB cC ψ hψ (pluriFormsMap d m cA cB φ hφ x) =
      pluriFormsMap d m cA cC (ψ.comp φ) hψφ x := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra A C := (ψ.comp φ).toAlgebra
  let lhs : PluriForms d m A cA →ₗ[A] PluriForms d m C cC :=
    { toFun := fun y => pluriFormsMap d m cB cC ψ hψ (pluriFormsMap d m cA cB φ hφ y)
      map_add' := fun y₁ y₂ => by simp
      map_smul' := fun a y => by simp only [RingHom.id_apply, LinearMap.map_smulₛₗ]; rfl }
  let rhs : PluriForms d m A cA →ₗ[A] PluriForms d m C cC :=
    { toFun := fun y => pluriFormsMap d m cA cC (ψ.comp φ) hψφ y
      map_add' := fun y₁ y₂ => by simp
      map_smul' := fun a y => by simp only [RingHom.id_apply, LinearMap.map_smulₛₗ]; rfl }
  suffices h : lhs = rhs from DFunLike.congr_fun h x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change pluriFormsMap d m cB cC ψ hψ
      (pluriFormsMap d m cA cB φ hφ (PiTensorProduct.tprod A v)) =
    pluriFormsMap d m cA cC (ψ.comp φ) hψφ (PiTensorProduct.tprod A v)
  change PiTensorProduct.lift _ (PiTensorProduct.lift _ (PiTensorProduct.tprod A v)) =
    PiTensorProduct.lift _ (PiTensorProduct.tprod A v)
  rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
  change PiTensorProduct.lift _ (PiTensorProduct.tprod B fun i => dFormsMap d cA cB φ hφ (v i)) =
    PiTensorProduct.tprod C fun i => dFormsMap d cA cC (ψ.comp φ) hψφ (v i)
  rw [PiTensorProduct.lift.tprod]
  exact congrArg (PiTensorProduct.tprod C)
    (funext fun i => dFormsMap_comp d cA cB cC φ ψ hφ hψ hψφ (v i))

lemma tensorPowElem_smul (m : ℕ) (R : Type) {M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (ω : M) :
    tensorPowElem (R := R) m (r • ω) = (r ^ m) • tensorPowElem (R := R) m ω := by
  simpa [tensorPowElem] using
    (PiTensorProduct.tprod R (s := fun _ : Fin m => M)).map_smul_univ (fun _ => r) (fun _ => ω)

lemma isFreeRankOneGenerator_of_span_and_dual {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (e : M)
    (hspan : ∀ x : M, ∃ r : R, r • e = x)
    (α : M →ₗ[R] R) (hα : α e = 1) :
    IsFreeRankOneGenerator R e := by
  intro x
  obtain ⟨r, hr⟩ := hspan x
  refine ⟨r, hr, fun s hs => ?_⟩
  have h1 : α (s • e) = α (r • e) := by rw [hs, hr]
  simpa [hα] using h1

lemma isFreeRankOneGenerator_smul_unit {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {e : M} (he : IsFreeRankOneGenerator R e) (u : Rˣ) :
    IsFreeRankOneGenerator R ((u : R) • e) := by
  intro x
  obtain ⟨r, hr, huniq⟩ := he x
  refine ⟨r * ↑u⁻¹, ?_, fun s hs => ?_⟩
  · change (r * (u⁻¹ : Rˣ)) • ((u : R) • e) = x
    rw [smul_smul, mul_assoc, Units.inv_mul, mul_one, hr]
  · have h1 : s * (u : R) = r := huniq (s * (u : R)) (by dsimp only at hs ⊢; rwa [mul_smul])
    rw [← h1, mul_assoc, Units.mul_inv, mul_one]

lemma isFreeRankOneGenerator_tensorPowElem (m : ℕ) (R : Type) {M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {e : M} (he : IsFreeRankOneGenerator R e) :
    IsFreeRankOneGenerator R (tensorPowElem (R := R) m e) := by
  let coord : M →ₗ[R] R :=
    { toFun := fun x => (he x).choose
      map_add' := fun x y => ((he (x + y)).choose_spec.2 ((he x).choose + (he y).choose)
        (by change ((he x).choose + (he y).choose) • e = x + y
            rw [add_smul, (he x).choose_spec.1, (he y).choose_spec.1])).symm
      map_smul' := fun r x => ((he (r • x)).choose_spec.2 (r * (he x).choose)
        (by change (r * (he x).choose) • e = r • x
            rw [mul_smul, (he x).choose_spec.1])).symm }
  have hcoord : coord e = 1 := ((he e).choose_spec.2 1 (one_smul R e)).symm
  let mult : MultilinearMap R (fun _ : Fin m => M) R :=
    (MultilinearMap.mkPiRing R (Fin m) (1 : R)).compLinearMap (fun _ => coord)
  let α : TensorPower R m M →ₗ[R] R := PiTensorProduct.lift mult
  refine isFreeRankOneGenerator_of_span_and_dual (tensorPowElem m e) (fun x => ?_) α ?_
  · refine PiTensorProduct.induction_on' x (fun r v => ?_) ?_
    · refine ⟨r * ∏ i : Fin m, coord (v i), ?_⟩
      have hv : v = fun i => coord (v i) • e := funext fun i => ((he (v i)).choose_spec.1).symm
      conv_rhs => rw [hv]
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod,
        (PiTensorProduct.tprod R (s := fun _ : Fin m => M)).map_smul_univ
          (fun i => coord (v i)) (fun _ => e), mul_smul]
      rfl
    · rintro y z ⟨ry, hry⟩ ⟨rz, hrz⟩
      exact ⟨ry + rz, by rw [add_smul, hry, hrz]⟩
  · simp [α, mult, tensorPowElem, hcoord]

noncomputable def wedge2 {A : Type} [CommRing A] (cA : ℂ →+* A)
    (ω₁ ω₂ : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) : DForms 2 A cA :=
  let _ : Algebra ℂ A := cA.toAlgebra
  exteriorPower.ιMulti A 2 ![ω₁, ω₂]

noncomputable def kD {A : Type} [CommRing A] (cA : ℂ →+* A) (a : A) :
    @KaehlerDifferential ℂ A _ _ cA.toAlgebra :=
  let _ : Algebra ℂ A := cA.toAlgebra
  KaehlerDifferential.D ℂ A a

lemma dFormsMap_wedge2_kD {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB) (x y : A) :
    dFormsMap 2 cA cB φ hφ (wedge2 cA (kD cA x) (kD cA y)) =
      wedge2 cB (kD cB (φ x)) (kD cB (φ y)) := by
  rw [wedge2, dFormsMap_apply_ιMulti]
  let _ : Algebra ℂ A := cA.toAlgebra
  let _ : Algebra ℂ B := cB.toAlgebra
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
  have _ : SMulCommClass ℂ A B := ⟨fun r a b => mul_left_comm (cB r) (φ a) b⟩
  change exteriorPower.ιMulti B 2 (KaehlerDifferential.map ℂ ℂ A B ∘ ![kD cA x, kD cA y]) =
    exteriorPower.ιMulti B 2 ![kD cB (φ x), kD cB (φ y)]
  congr 1
  ext i
  fin_cases i <;> exact KaehlerDifferential.map_D ℂ ℂ A B _

lemma wedge2_self {A : Type} [CommRing A] (cA : ℂ →+* A)
    (ω : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    wedge2 cA ω ω = 0 := by
  let _ : Algebra ℂ A := cA.toAlgebra
  exact (exteriorPower.ιMulti A 2).map_eq_zero_of_eq ![ω, ω] (i := 0) (j := 1) rfl Fin.zero_ne_one

lemma wedge2_swap {A : Type} [CommRing A] (cA : ℂ →+* A)
    (ω₁ ω₂ : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    wedge2 cA ω₂ ω₁ = -wedge2 cA ω₁ ω₂ := by
  let _ : Algebra ℂ A := cA.toAlgebra
  have h := (exteriorPower.ιMulti A 2).map_swap ![ω₁, ω₂] Fin.zero_ne_one
  have hsw : ![ω₁, ω₂] ∘ Equiv.swap (0 : Fin 2) 1 = ![ω₂, ω₁] := by
    ext i; fin_cases i <;> rfl
  rw [hsw] at h
  exact h

lemma wedge2_add_left {A : Type} [CommRing A] (cA : ℂ →+* A)
    (ω₁ ω₁' ω₂ : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    wedge2 cA (ω₁ + ω₁') ω₂ = wedge2 cA ω₁ ω₂ + wedge2 cA ω₁' ω₂ := by
  let _ : Algebra ℂ A := cA.toAlgebra
  have h := (exteriorPower.ιMulti A 2).map_update_add ![ω₁, ω₂] 0 ω₁ ω₁'
  have hu : ∀ z, Function.update ![ω₁, ω₂] 0 z = ![z, ω₂] := fun z => by
    ext i; fin_cases i <;> rfl
  simpa [wedge2, hu] using h

lemma wedge2_add_right {A : Type} [CommRing A] (cA : ℂ →+* A)
    (ω₁ ω₂ ω₂' : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    wedge2 cA ω₁ (ω₂ + ω₂') = wedge2 cA ω₁ ω₂ + wedge2 cA ω₁ ω₂' := by
  let _ : Algebra ℂ A := cA.toAlgebra
  have h := (exteriorPower.ιMulti A 2).map_update_add ![ω₁, ω₂] 1 ω₂ ω₂'
  have hu : ∀ z, Function.update ![ω₁, ω₂] 1 z = ![ω₁, z] := fun z => by
    ext i; fin_cases i <;> rfl
  simpa [wedge2, hu] using h

lemma wedge2_smul_left {A : Type} [CommRing A] (cA : ℂ →+* A) (a : A)
    (ω₁ ω₂ : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    wedge2 cA (a • ω₁) ω₂ = a • wedge2 cA ω₁ ω₂ := by
  let _ : Algebra ℂ A := cA.toAlgebra
  have h := (exteriorPower.ιMulti A 2).map_update_smul ![ω₁, ω₂] 0 a ω₁
  have hu : ∀ z, Function.update ![ω₁, ω₂] 0 z = ![z, ω₂] := fun z => by
    ext i; fin_cases i <;> rfl
  simpa [wedge2, hu] using h

lemma wedge2_smul_right {A : Type} [CommRing A] (cA : ℂ →+* A) (a : A)
    (ω₁ ω₂ : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    wedge2 cA ω₁ (a • ω₂) = a • wedge2 cA ω₁ ω₂ := by
  let _ : Algebra ℂ A := cA.toAlgebra
  have h := (exteriorPower.ιMulti A 2).map_update_smul ![ω₁, ω₂] 1 a ω₂
  have hu : ∀ z, Function.update ![ω₁, ω₂] 1 z = ![ω₁, z] := fun z => by
    ext i; fin_cases i <;> rfl
  simpa [wedge2, hu] using h

lemma wedge2_linear_comb {A : Type} [CommRing A] (cA : ℂ →+* A)
    (a₀ a₁ b₀ b₁ : A) (e₀ e₁ : @KaehlerDifferential ℂ A _ _ cA.toAlgebra) :
    wedge2 cA (a₀ • e₀ + a₁ • e₁) (b₀ • e₀ + b₁ • e₁) =
      (a₀ * b₁ - a₁ * b₀) • wedge2 cA e₀ e₁ := by
  let _ : Algebra ℂ A := cA.toAlgebra
  rw [wedge2_add_left, wedge2_add_right, wedge2_add_right,
    wedge2_smul_left, wedge2_smul_left, wedge2_smul_left, wedge2_smul_left,
    wedge2_smul_right, wedge2_smul_right, wedge2_smul_right, wedge2_smul_right,
    wedge2_self, wedge2_self, wedge2_swap cA e₁ e₀]
  simp only [smul_zero, zero_add, add_zero, smul_neg, smul_smul, sub_smul]
  abel

lemma isFreeRankOneGenerator_wedge2_of_basis {A : Type} [CommRing A] (cA : ℂ →+* A)
    (b : @Module.Basis (Fin 2) A (@KaehlerDifferential ℂ A _ _ cA.toAlgebra) _ _ _) :
    IsFreeRankOneGenerator A (wedge2 cA (b 0) (b 1)) := by
  let _ : Algebra ℂ A := cA.toAlgebra
  let α : ↥(⋀[A]^2 Ω[A⁄ℂ]) →ₗ[A] A :=
    exteriorPower.alternatingMapLinearEquiv b.det
  refine isFreeRankOneGenerator_of_span_and_dual (wedge2 cA (b 0) (b 1)) (fun x => ?_) α ?_
  · have hmem : x ∈ Submodule.span A {wedge2 cA (b 0) (b 1)} := by
      have htop : (⊤ : Submodule A ↥(⋀[A]^2 Ω[A⁄ℂ])) ≤
          Submodule.span A {wedge2 cA (b 0) (b 1)} := by
        rw [← exteriorPower.ιMulti_span]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, rfl⟩
        have hv : ∀ i : Fin 2, v i = (b.repr (v i) 0) • b 0 + (b.repr (v i) 1) • b 1 := by
          intro i
          conv_lhs => rw [← b.sum_repr (v i), Fin.sum_univ_two]
        have hveq : v = ![b.repr (v 0) 0 • b 0 + b.repr (v 0) 1 • b 1,
            b.repr (v 1) 0 • b 0 + b.repr (v 1) 1 • b 1] := by
          ext i; fin_cases i <;> exact hv _
        rw [hveq]
        change wedge2 cA _ _ ∈ _
        rw [wedge2_linear_comb]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact htop Submodule.mem_top
    exact Submodule.mem_span_singleton.mp hmem
  · change (exteriorPower.alternatingMapLinearEquiv b.det) (exteriorPower.ιMulti A 2 ![b 0, b 1]) =
      1
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    have hself : ![b 0, b 1] = ⇑b := by ext i; fin_cases i <;> rfl
    rw [hself, b.det_self]

/-- Localization of a rank-2 Kähler basis via `KaehlerDifferential.isLocalizedModule`. -/
noncomputable def basisKaehlerOfLocalization {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    (b : @Module.Basis (Fin 2) A (@KaehlerDifferential ℂ A _ _ cA.toAlgebra) _ _ _) :
    @Module.Basis (Fin 2) B (@KaehlerDifferential ℂ B _ _ cB.toAlgebra) _ _ _ :=
  let _ : Algebra ℂ A := cA.toAlgebra
  let _ : Algebra ℂ B := cB.toAlgebra
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
  have _ : SMulCommClass ℂ A B := ⟨fun r a x => mul_left_comm (cB r) (φ a) x⟩
  have _ : IsLocalization S B := hLoc
  have _ : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization S
  let e : B ⊗[A] Ω[A⁄ℂ] ≃ₗ[B] Ω[B⁄ℂ] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ A B
  (b.baseChange B).map e

lemma isFreeRankOneGenerator_dFormsMap_of_localization {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    (b : @Module.Basis (Fin 2) A (@KaehlerDifferential ℂ A _ _ cA.toAlgebra) _ _ _) :
    IsFreeRankOneGenerator B (dFormsMap 2 cA cB φ hφ (wedge2 cA (b 0) (b 1))) := by
  let bB := basisKaehlerOfLocalization cA cB φ hφ S hLoc b
  have heq : dFormsMap 2 cA cB φ hφ (wedge2 cA (b 0) (b 1)) = wedge2 cB (bB 0) (bB 1) := by
    rw [wedge2, dFormsMap_apply_ιMulti]
    let _ : Algebra ℂ A := cA.toAlgebra
    let _ : Algebra ℂ B := cB.toAlgebra
    let _ : Algebra A B := φ.toAlgebra
    have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
    have _ : SMulCommClass ℂ A B := ⟨fun r a x => mul_left_comm (cB r) (φ a) x⟩
    have _ : IsLocalization S B := hLoc
    change exteriorPower.ιMulti B 2 (KaehlerDifferential.map ℂ ℂ A B ∘ ![b 0, b 1]) =
      exteriorPower.ιMulti B 2 ![bB 0, bB 1]
    refine congrArg (exteriorPower.ιMulti B 2) (funext fun i => ?_)
    have hbc : ∀ j : Fin 2, bB j = KaehlerDifferential.map ℂ ℂ A B (b j) := fun j => by
      dsimp only [bB, basisKaehlerOfLocalization]
      rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
      exact (KaehlerDifferential.mapBaseChange_tmul ℂ A B 1 (b j)).trans (one_smul _ _)
    fin_cases i <;> simp [hbc]
  rw [heq]
  exact isFreeRankOneGenerator_wedge2_of_basis cB bB

/-- DVR valuation bound on `dx ∧ dy`. -/
lemma dvr_wedge2_val_bound {R : Type} [CommRing R] (cR : ℂ →+* R)
    (hD : IsDomain R) (hR : @IsDiscreteValuationRing R _ hD)
    {τ : DForms 2 R cR} (hτ : IsFreeRankOneGenerator R τ)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) {α β : ℕ}
    (hα : @IsDiscreteValuationRing.addVal R _ hD hR x = (α : ℕ∞))
    (hβ : @IsDiscreteValuationRing.addVal R _ hD hR y = (β : ℕ∞)) :
    ∃ J : R, wedge2 cR (kD cR x) (kD cR y) = J • τ ∧
      ((α + β - 1 : ℕ) : ℕ∞) ≤ @IsDiscreteValuationRing.addVal R _ hD hR J := by
  let _ : IsDomain R := hD
  let _ : IsDiscreteValuationRing R := hR
  let _ : Algebra ℂ R := cR.toAlgebra
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n₁, u₁, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  obtain ⟨n₂, u₂, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hϖ
  have hn₁ : n₁ = α := by
    rw [IsDiscreteValuationRing.addVal_def' u₁ hϖ n₁] at hα
    exact ENat.natCast_inj.mp hα
  have hn₂ : n₂ = β := by
    rw [IsDiscreteValuationRing.addVal_def' u₂ hϖ n₂] at hβ
    exact ENat.natCast_inj.mp hβ
  have dterm : ∀ (u : Rˣ) (n : ℕ), n ≠ 0 →
      kD cR ((u : R) * ϖ ^ n) =
        (ϖ ^ (n - 1)) • (ϖ • kD cR (u : R) + ((u : R) * (n : R)) • kD cR ϖ) := by
    intro u n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ k =>
      change KaehlerDifferential.D ℂ R ((u : R) * ϖ ^ (k + 1)) = _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_add, smul_smul, pow_succ]
      have h2 : (u : R) • (k + 1) • ϖ ^ k • KaehlerDifferential.D ℂ R ϖ =
          (ϖ ^ k * ((u : R) * ((k + 1 : ℕ) : R))) • kD cR ϖ := by
        rw [← Nat.cast_smul_eq_nsmul R (k + 1), smul_smul, smul_smul]
        change ((u : R) * ↑(k + 1) * ϖ ^ k) • kD cR ϖ = _
        congr 1; ring
      rw [add_comm, h2]; rfl
  have hdvd : ∃ ω : DForms 2 R cR,
      wedge2 cR (kD cR ((u₁ : R) * ϖ ^ n₁)) (kD cR ((u₂ : R) * ϖ ^ n₂)) =
        (ϖ ^ (n₁ + n₂ - 1)) • ω := by
    by_cases h10 : n₁ = 0
    · by_cases h20 : n₂ = 0
      · exact ⟨wedge2 cR (kD cR ((u₁ : R) * ϖ ^ n₁)) (kD cR ((u₂ : R) * ϖ ^ n₂)),
          by simp [h10, h20]⟩
      · refine ⟨wedge2 cR (kD cR ((u₁ : R) * ϖ ^ n₁))
            (ϖ • kD cR (u₂ : R) + ((u₂ : R) * (n₂ : R)) • kD cR ϖ), ?_⟩
        rw [dterm u₂ n₂ h20, wedge2_smul_right, h10, zero_add]
    · by_cases h20 : n₂ = 0
      · refine ⟨wedge2 cR (ϖ • kD cR (u₁ : R) + ((u₁ : R) * (n₁ : R)) • kD cR ϖ)
            (kD cR ((u₂ : R) * ϖ ^ n₂)), ?_⟩
        rw [dterm u₁ n₁ h10, wedge2_smul_left, h20, add_zero]
      · rw [dterm u₁ n₁ h10, dterm u₂ n₂ h20, wedge2_smul_left, wedge2_smul_right,
          wedge2_add_left, wedge2_add_right, wedge2_add_right,
          wedge2_smul_left, wedge2_smul_left, wedge2_smul_left, wedge2_smul_left,
          wedge2_smul_right, wedge2_smul_right, wedge2_smul_right, wedge2_smul_right,
          wedge2_self]
        simp only [smul_zero, add_zero, smul_add, smul_smul]
        have hpow : ϖ ^ (n₁ - 1) * (ϖ ^ (n₂ - 1) * ϖ) = ϖ ^ (n₁ + n₂ - 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have he1 : ϖ ^ (n₁ - 1) * (ϖ ^ (n₂ - 1) * (ϖ * ϖ)) = ϖ ^ (n₁ + n₂ - 1) * ϖ := by
          rw [← mul_assoc (ϖ ^ (n₂ - 1)), ← mul_assoc, hpow]
        have he2 : ϖ ^ (n₁ - 1) * (ϖ ^ (n₂ - 1) * (ϖ * ((u₂ : R) * (n₂ : R)))) =
            ϖ ^ (n₁ + n₂ - 1) * ((u₂ : R) * (n₂ : R)) := by
          rw [← mul_assoc (ϖ ^ (n₂ - 1)), ← mul_assoc, hpow]
        have he3 : ϖ ^ (n₁ - 1) * (ϖ ^ (n₂ - 1) * (((u₁ : R) * (n₁ : R)) * ϖ)) =
            ϖ ^ (n₁ + n₂ - 1) * ((u₁ : R) * (n₁ : R)) := by
          calc ϖ ^ (n₁ - 1) * (ϖ ^ (n₂ - 1) * (((u₁ : R) * (n₁ : R)) * ϖ))
              = (ϖ ^ (n₁ - 1) * (ϖ ^ (n₂ - 1) * ϖ)) * ((u₁ : R) * (n₁ : R)) := by ring
            _ = ϖ ^ (n₁ + n₂ - 1) * ((u₁ : R) * (n₁ : R)) := by rw [hpow]
        rw [he1, he2, he3]
        exact ⟨ϖ • wedge2 cR (kD cR (u₁ : R)) (kD cR (u₂ : R)) +
          ((u₂ : R) * (n₂ : R)) • wedge2 cR (kD cR (u₁ : R)) (kD cR ϖ) +
          ((u₁ : R) * (n₁ : R)) • wedge2 cR (kD cR ϖ) (kD cR (u₂ : R)),
          by simp only [smul_add, smul_smul, add_assoc]⟩
  obtain ⟨ω, hω⟩ := hdvd
  obtain ⟨J₀, hJ₀, _⟩ := hτ ω
  refine ⟨ϖ ^ (n₁ + n₂ - 1) * J₀, by rw [hω, ← hJ₀, mul_smul], ?_⟩
  rw [← hn₁, ← hn₂, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_uniformizer hϖ]
  simp only [nsmul_one]
  exact le_self_add

lemma mvPoly2_kD_expand_std (p : MvPolynomial (Fin 2) ℂ) :
    KaehlerDifferential.D ℂ (MvPolynomial (Fin 2) ℂ) p =
      MvPolynomial.pderiv 0 p •
        KaehlerDifferential.D ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial.X 0) +
      MvPolynomial.pderiv 1 p •
        KaehlerDifferential.D ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial.X 1) := by
  let b := KaehlerDifferential.mvPolynomialBasis ℂ (Fin 2)
  conv_lhs =>
    rw [← b.sum_repr (KaehlerDifferential.D ℂ (MvPolynomial (Fin 2) ℂ) p), Fin.sum_univ_two]
  simp [b, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]

lemma alg_kaehler_basis_of_equiv {A : Type} [CommRing A] (cA : ℂ →+* A)
    (e : @AlgEquiv ℂ (MvPolynomial (Fin 2) ℂ) A _ _ _ _ cA.toAlgebra) :
    Nonempty (@Module.Basis (Fin 2) A
      (@KaehlerDifferential ℂ A _ _ cA.toAlgebra) _ _ _) ∧
    IsFreeRankOneGenerator A
      (wedge2 cA (kD cA (e (MvPolynomial.X 0))) (kD cA (e (MvPolynomial.X 1)))) ∧
    ∀ f g : MvPolynomial (Fin 2) ℂ,
      wedge2 cA (kD cA (e f)) (kD cA (e g)) =
        e (MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g -
          MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g) •
        wedge2 cA (kD cA (e (MvPolynomial.X 0))) (kD cA (e (MvPolynomial.X 1))) := by
  let _ : Algebra ℂ A := cA.toAlgebra
  let P := MvPolynomial (Fin 2) ℂ
  let _ : Algebra P A := e.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
  have _ : SMulCommClass ℂ P A :=
    ⟨fun r p a => mul_left_comm (algebraMap ℂ A r) (e p) a⟩
  let bP : Module.Basis (Fin 2) P Ω[P⁄ℂ] := KaehlerDifferential.mvPolynomialBasis ℂ (Fin 2)
  let kFwd : Ω[P⁄ℂ] →ₗ[P] Ω[A⁄ℂ] := KaehlerDifferential.map ℂ ℂ P A
  let _ : Algebra A P := e.symm.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ A P :=
    IsScalarTower.of_algebraMap_eq' e.symm.toAlgHom.comp_algebraMap.symm
  have _ : SMulCommClass ℂ A P :=
    ⟨fun r a p => by
      change r • (e.symm a * p) = e.symm a * (r • p)
      rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩
  let kBack : Ω[A⁄ℂ] →ₗ[A] Ω[P⁄ℂ] := KaehlerDifferential.map ℂ ℂ A P
  have hFB : ∀ w : Ω[A⁄ℂ], kFwd (kBack w) = w := by
    let comp : Ω[A⁄ℂ] →ₗ[A] Ω[A⁄ℂ] :=
      { toFun := fun w => kFwd (kBack w)
        map_add' := fun x y => by simp
        map_smul' := fun a w => by
          simp only [RingHom.id_apply]
          have h1 : kBack (a • w) = e.symm a • kBack w := kBack.map_smul a w
          have h2 : kFwd (e.symm a • kBack w) = e (e.symm a) • kFwd (kBack w) :=
            kFwd.map_smul (e.symm a) (kBack w)
          rw [h1, h2, e.apply_symm_apply] }
    suffices hc : comp = LinearMap.id from DFunLike.congr_fun hc
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change kFwd (kBack (KaehlerDifferential.D ℂ A a)) = KaehlerDifferential.D ℂ A a
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    exact congrArg (KaehlerDifferential.D ℂ A) (e.apply_symm_apply a)
  have hBF : ∀ w : Ω[P⁄ℂ], kBack (kFwd w) = w := by
    let comp : Ω[P⁄ℂ] →ₗ[P] Ω[P⁄ℂ] :=
      { toFun := fun w => kBack (kFwd w)
        map_add' := fun x y => by simp
        map_smul' := fun p w => by
          simp only [RingHom.id_apply]
          have h1 : kFwd (p • w) = e p • kFwd w := kFwd.map_smul p w
          have h2 : kBack (e p • kFwd w) = e.symm (e p) • kBack (kFwd w) :=
            kBack.map_smul (e p) (kFwd w)
          rw [h1, h2, e.symm_apply_apply] }
    suffices hc : comp = LinearMap.id from DFunLike.congr_fun hc
    apply Derivation.liftKaehlerDifferential_unique
    refine Derivation.ext fun p => ?_
    change kBack (kFwd (KaehlerDifferential.D ℂ P p)) = KaehlerDifferential.D ℂ P p
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    exact congrArg (KaehlerDifferential.D ℂ P) (e.symm_apply_apply p)
  let reprA : Ω[A⁄ℂ] ≃ₗ[A] (Fin 2 →₀ A) :=
    { toFun := fun w => (bP.repr (kBack w)).mapRange e e.map_zero
      map_add' := fun x y => by
        rw [map_add, map_add]
        ext i; simp
      map_smul' := fun a w => by
        have h1 : kBack (a • w) = e.symm a • kBack w := kBack.map_smul a w
        rw [h1, bP.repr.map_smul]
        ext i
        change e (e.symm a * bP.repr (kBack w) i) = a * e (bP.repr (kBack w) i)
        rw [map_mul, e.apply_symm_apply]
      invFun := fun l => kFwd (bP.repr.symm (l.mapRange e.symm e.symm.map_zero))
      left_inv := fun w => by
        have hmap : ((bP.repr (kBack w)).mapRange e e.map_zero).mapRange e.symm e.symm.map_zero =
            bP.repr (kBack w) := by
          ext i; simp
        dsimp only
        rw [hmap, bP.repr.symm_apply_apply, hFB]
      right_inv := fun l => by
        dsimp only
        rw [hBF, bP.repr.apply_symm_apply]
        ext i; simp }
  let bA : Module.Basis (Fin 2) A Ω[A⁄ℂ] := Module.Basis.ofRepr reprA
  have hbA : ∀ i : Fin 2, bA i = kD cA (e (MvPolynomial.X i)) := fun i => by
    change kFwd (bP.repr.symm ((Finsupp.single i (1 : A)).mapRange e.symm e.symm.map_zero)) = _
    have hs : (Finsupp.single i (1 : A)).mapRange e.symm e.symm.map_zero =
        Finsupp.single i (1 : P) := by
      ext j; by_cases hij : i = j <;> simp [hij]
    rw [hs]
    change kFwd (bP i) = _
    rw [show bP i = KaehlerDifferential.D ℂ P (MvPolynomial.X i) from
      KaehlerDifferential.mvPolynomialBasis_apply ℂ (Fin 2) i]
    exact KaehlerDifferential.map_D ℂ ℂ P A (MvPolynomial.X i)
  have hexpA : ∀ f : P, kD cA (e f) =
      e (MvPolynomial.pderiv 0 f) • kD cA (e (MvPolynomial.X 0)) +
      e (MvPolynomial.pderiv 1 f) • kD cA (e (MvPolynomial.X 1)) := fun f => by
    have h1 : kD cA (e f) = kFwd (KaehlerDifferential.D ℂ P f) :=
      (KaehlerDifferential.map_D ℂ ℂ P A f).symm
    rw [h1, mvPoly2_kD_expand_std f, map_add, kFwd.map_smul, kFwd.map_smul,
      KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    rfl
  refine ⟨⟨bA⟩, ?_, fun f g => ?_⟩
  · rw [← hbA 0, ← hbA 1]
    exact isFreeRankOneGenerator_wedge2_of_basis cA bA
  · rw [hexpA f, hexpA g, wedge2_linear_comb, ← map_mul, ← map_mul, ← map_sub]

/-- Finite basic-open partition-of-unity criterion for `IsFreeRankOneGenerator`. -/
lemma isFreeRankOneGenerator_of_span_eq_top {A M : Type} [CommRing A]
    [AddCommGroup M] [Module A M] (e : M) (ι : Type) [Fintype ι] (f : ι → A)
    (hspan : Ideal.span (Set.range f) = ⊤)
    (N : ι → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    [∀ i, Module (B i) (N i)] [∀ i, IsScalarTower A (B i) (N i)]
    (hLocB : ∀ i, IsLocalization.Away (f i) (B i))
    (g : ∀ i, M →ₗ[A] N i)
    (hLocM : ∀ i, IsLocalizedModule (Submonoid.powers (f i)) (g i))
    (hGen : ∀ i, IsFreeRankOneGenerator (B i) (g i e)) :
    IsFreeRankOneGenerator A e := by
  have hrad_pow : ∀ K : ℕ, ∃ c : ι →₀ A, (c.sum fun i r => r * f i ^ K) = 1 := by
    intro K
    have htop : (Ideal.span (Set.range fun j => f j ^ K)).radical = ⊤ := by
      rw [eq_top_iff, ← hspan, Ideal.span_le]
      rintro _ ⟨i, rfl⟩; exact ⟨K, Ideal.subset_span ⟨i, rfl⟩⟩
    obtain ⟨k, hk⟩ := (by rw [htop]; trivial :
      (1 : A) ∈ (Ideal.span (Set.range fun j => f j ^ K)).radical)
    rw [one_pow] at hk
    exact Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hk
  have hinj : ∀ a : A, a • e = 0 → a = 0 := by
    intro a ha
    have hpow : ∀ i : ι, ∃ n : ℕ, f i ^ n * a = 0 := by
      intro i
      have _ := hLocB i
      have hgi : (algebraMap A (B i) a) • g i e = 0 := by
        rw [algebraMap_smul, ← map_smul, ha, map_zero]
      have ha0 : algebraMap A (B i) a = 0 := by
        have huniq := (hGen i 0).choose_spec.2
        exact (huniq _ hgi).trans (huniq 0 (zero_smul _ _)).symm
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (f i))
        (B i) a).mp ha0
      exact ⟨n, hn⟩
    choose n hn using hpow
    let K : ℕ := Finset.univ.sup n + 1
    obtain ⟨c, hc⟩ := hrad_pow K
    calc a = 1 * a := (one_mul a).symm
      _ = (c.sum fun i r => r * f i ^ K) * a := by rw [← hc]
      _ = c.sum fun i r => r * (f i ^ (K - n i) * (f i ^ n i * a)) := by
          rw [Finsupp.sum_mul]
          refine Finsupp.sum_congr fun i _ => ?_
          have hle : n i ≤ K := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))
          rw [← mul_assoc (f i ^ (K - n i)), ← pow_add, Nat.sub_add_cancel hle]
          ring
      _ = 0 := by simp [hn]
  intro x
  have hloc : ∀ i : ι, ∃ (m : ℕ) (a : A), (f i ^ m) • x = a • e := by
    intro i
    have _ := hLocB i
    have _ := hLocM i
    obtain ⟨b, hb, _⟩ := hGen i (g i x)
    obtain ⟨⟨a, ⟨_, m₁, rfl⟩⟩, hab⟩ := IsLocalization.surj (Submonoid.powers (f i)) b
    have hbeq : algebraMap A (B i) (f i ^ m₁) * b = algebraMap A (B i) a := by
      simpa [mul_comm] using hab
    have hgx : g i ((f i ^ m₁) • x) = g i (a • e) := by
      rw [map_smul, map_smul, ← IsScalarTower.algebraMap_smul (B i) (f i ^ m₁),
        ← IsScalarTower.algebraMap_smul (B i) a, ← hb, smul_smul, hbeq]
    obtain ⟨⟨_, m₂, rfl⟩, hm₂⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers (f i))
      (g i)).mp hgx
    refine ⟨m₂ + m₁, f i ^ m₂ * a, ?_⟩
    rw [pow_add, mul_smul, mul_smul]
    exact hm₂
  choose m a hma using hloc
  have hcompat : ∀ i j : ι, f i ^ m i * a j = f j ^ m j * a i := fun i j =>
    sub_eq_zero.mp (hinj _ (by
      rw [sub_smul, mul_smul, mul_smul, ← hma j, ← hma i, smul_smul, smul_smul,
        mul_comm, sub_self]))
  let K : ℕ := Finset.univ.sup m + 1
  have hle : ∀ i : ι, m i ≤ K := fun i => Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := hrad_pow K
  let r : A := c.sum fun i ci => ci * f i ^ (K - m i) * a i
  have hr_loc : ∀ j : ι, (f j ^ m j) • (r • e - x) = 0 := by
    intro j
    rw [smul_sub, ← mul_smul, hma j]
    have hmul : f j ^ m j * r = a j := by
      dsimp only [r]
      rw [Finsupp.mul_sum]
      calc (c.sum fun i ci => f j ^ m j * (ci * f i ^ (K - m i) * a i))
          = c.sum fun i ci => ci * f i ^ (K - m i) * (f j ^ m j * a i) :=
              Finsupp.sum_congr fun i _ => by ring
        _ = c.sum fun i ci => ci * f i ^ (K - m i) * (f i ^ m i * a j) :=
              Finsupp.sum_congr fun i _ => by rw [← hcompat i j]
        _ = (c.sum fun i ci => ci * f i ^ K) * a j := by
              rw [Finsupp.sum_mul]
              refine Finsupp.sum_congr fun i _ => ?_
              have hp : f i ^ (K - m i) * f i ^ m i = f i ^ K := by
                rw [← pow_add, Nat.sub_add_cancel (hle i)]
              calc c i * f i ^ (K - m i) * (f i ^ m i * a j)
                  = c i * (f i ^ (K - m i) * f i ^ m i) * a j := by ring
                _ = c i * f i ^ K * a j := by rw [hp]
        _ = a j := by rw [hc, one_mul]
    rw [hmul, sub_self]
  have hrx : r • e = x := by
    apply sub_eq_zero.mp
    calc r • e - x = (1 : A) • (r • e - x) := (one_smul A _).symm
      _ = (c.sum fun j cj => cj * f j ^ K) • (r • e - x) := by rw [← hc]
      _ = ∑ j ∈ c.support, (c j * f j ^ (K - m j)) • ((f j ^ m j) • (r • e - x)) := by
            rw [Finsupp.sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, mul_assoc, ← pow_add, Nat.sub_add_cancel (hle j)]
      _ = 0 := by simp [hr_loc]
  exact ⟨r, hrx, fun s hs => sub_eq_zero.mp (hinj (s - r) (by rw [sub_smul, hs, hrx, sub_self]))⟩

/-- Around any point `η` of a `ℂ`-scheme `Z` with `SmoothOfRelativeDimension 2 pZ`, there is an
affine open `V ∋ η` whose `Ω[Γ(Z, V)⁄ℂ]` admits a `Fin 2` free basis. -/
lemma exists_affine_kaehler_basis_of_smooth2 {Z : Scheme.{0}} (pZ : Z ⟶ complexBase)
    [SmoothOfRelativeDimension 2 pZ] (η : Z) :
    ∃ (V : Z.Opens) (_ : IsAffineOpen V) (_ : η ∈ V),
      Nonempty (@Module.Basis (Fin 2) Γ(Z, V)
        (@KaehlerDifferential ℂ Γ(Z, V) _ _ (sectionComplexHom pZ V).toAlgebra) _ _ _) := by
  obtain ⟨U, _, V, hVA, hηV, hVU, hStd⟩ :=
    (AlgebraicGeometry.smoothOfRelativeDimension_iff 2 pZ).mp inferInstance η
  let _ : Algebra ℂ Γ(Z, V) := (sectionComplexHom pZ V).toAlgebra
  have hUtop : U = ⊤ := by
    ext z
    change z ∈ U ↔ True; simp only [iff_true]
    have hsub : Subsingleton complexBase := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    exact hsub.elim z (pZ.base η) ▸ hVU hηV
  have hAlgEq : (pZ.appLE U V hVU).hom.comp (sectionComplexHom (𝟙 complexBase) U) =
      sectionComplexHom pZ V :=
    sectionComplexHom_appLE (𝟙 complexBase) pZ pZ (Category.comp_id pZ) hVU
  have hiso : Function.Bijective (sectionComplexHom (𝟙 complexBase) U) := by
    subst hUtop
    have hid : (homOfLE (le_top : (⊤ : complexBase.Opens) ≤ ⊤)).op =
        𝟙 (op (⊤ : complexBase.Opens)) := rfl
    rw [sectionComplexHom, Scheme.Hom.id_appTop, Category.id_comp, hid,
      CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.bijective
  let eC : ℂ ≃+* Γ(complexBase, U) := RingEquiv.ofBijective _ hiso
  have hStdC : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(Z, V) := by
    let _ : Algebra Γ(complexBase, U) Γ(Z, V) := (pZ.appLE U V hVU).hom.toAlgebra
    have _ : Algebra.IsStandardSmoothOfRelativeDimension 2 Γ(complexBase, U) Γ(Z, V) := hStd
    let _ : Algebra ℂ Γ(complexBase, U) := eC.toRingHom.toAlgebra
    have _ : IsScalarTower ℂ Γ(complexBase, U) Γ(Z, V) :=
      IsScalarTower.of_algebraMap_eq' hAlgEq.symm
    have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 ℂ Γ(complexBase, U) :=
      Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective eC.bijective
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans 0 2 ℂ Γ(complexBase, U) Γ(Z, V)
  classical
  obtain ⟨ι, σ, hι, hσ, ⟨P, hPdim⟩⟩ := hStdC
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite σ
  let bP := P.basisKaehler
  have hcard : Fintype.card ↑(Set.range P.map)ᶜ = 2 := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
    simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hPdim
  exact ⟨V, hVA, hηV, ⟨bP.reindex (Fintype.equivFinOfCardEq hcard)⟩⟩

abbrev Poly2 : Type := MvPolynomial (Fin 2) ℂ

noncomputable abbrev pU : Poly2 := MvPolynomial.X 0
noncomputable abbrev pV : Poly2 := MvPolynomial.X 1

def invExp (e : Fin 2 →₀ ℕ) : Prop :=
  (e 0 + 3 * e 1) % 8 = 0

noncomputable def rawGen : Fin 5 → Poly2
  | 0 => pU ^ 8
  | 1 => pU ^ 5 * pV
  | 2 => pU ^ 2 * pV ^ 2
  | 3 => pU * pV ^ 5
  | 4 => pV ^ 8

noncomputable def baseSubalg : Subalgebra ℂ Poly2 :=
  Algebra.adjoin ℂ (Set.range rawGen)

abbrev BaseRing : Type := ↥baseSubalg

noncomputable def genR (i : Fin 5) : BaseRing :=
  ⟨rawGen i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

noncomputable abbrev m0R : BaseRing := genR 0
noncomputable abbrev m1R : BaseRing := genR 1
noncomputable abbrev x2R : BaseRing := genR 2
noncomputable abbrev m2R : BaseRing := genR 3
noncomputable abbrev m3R : BaseRing := genR 4

noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

lemma exp2_apply_zero (a b : ℕ) : exp2 a b 0 = a := by simp [exp2]
lemma exp2_apply_one (a b : ℕ) : exp2 a b 1 = b := by simp [exp2]

lemma eq_exp2 (e : Fin 2 →₀ ℕ) : e = exp2 (e 0) (e 1) := by
  ext i; fin_cases i <;> simp [exp2]

lemma monomial_exp2_one (a b : ℕ) :
    (monomial (exp2 a b) (1 : ℂ) : Poly2) = pU ^ a * pV ^ b := by
  rw [pU, pV, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, exp2]

lemma monomial_mem_baseSubalg :
    ∀ (s a b : ℕ), a + b ≤ s → (a + 3 * b) % 8 = 0 → pU ^ a * pV ^ b ∈ baseSubalg := by
  intro s
  induction s with
  | zero =>
    intro a b hs _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, baseSubalg.one_mem]
  | succ s ih =>
    intro a b hs hmod
    by_cases h0 : a = 0 ∧ b = 0
    · simp [h0.1, h0.2, baseSubalg.one_mem]
    · by_cases ha8 : 8 ≤ a
      · have hsub : pU ^ (a - 8) * pV ^ b ∈ baseSubalg :=
          ih (a - 8) b (by omega) (by omega)
        have hmul : pU ^ 8 * (pU ^ (a - 8) * pV ^ b) = pU ^ a * pV ^ b := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha8]
        exact hmul ▸ baseSubalg.mul_mem (genR 0).2 hsub
      · by_cases hb8 : 8 ≤ b
        · have hsub : pU ^ a * pV ^ (b - 8) ∈ baseSubalg :=
            ih a (b - 8) (by omega) (by omega)
          have hmul : (pU ^ a * pV ^ (b - 8)) * pV ^ 8 = pU ^ a * pV ^ b := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hb8]
          exact hmul ▸ baseSubalg.mul_mem hsub (genR 4).2
        · by_cases h22 : 2 ≤ a ∧ 2 ≤ b
          · have hsub : pU ^ (a - 2) * pV ^ (b - 2) ∈ baseSubalg :=
              ih (a - 2) (b - 2) (by omega) (by omega)
            have hmul : (pU ^ 2 * pV ^ 2) * (pU ^ (a - 2) * pV ^ (b - 2)) =
                pU ^ a * pV ^ b := by
              have hu : pU ^ 2 * pU ^ (a - 2) = pU ^ a := by
                rw [← pow_add, Nat.add_sub_of_le h22.1]
              have hv : pV ^ 2 * pV ^ (b - 2) = pV ^ b := by
                rw [← pow_add, Nat.add_sub_of_le h22.2]
              calc (pU ^ 2 * pV ^ 2) * (pU ^ (a - 2) * pV ^ (b - 2))
                  = (pU ^ 2 * pU ^ (a - 2)) * (pV ^ 2 * pV ^ (b - 2)) := by ring
                _ = pU ^ a * pV ^ b := by rw [hu, hv]
            exact hmul ▸ baseSubalg.mul_mem (genR 2).2 hsub
          · have hcase : (a = 5 ∧ b = 1) ∨ (a = 1 ∧ b = 5) := by
                have ha : a < 8 := by omega
                have hb : b < 8 := by omega
                interval_cases a <;> interval_cases b <;> omega
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [pow_one]; exact (genR 1).2
            · rw [pow_one]; exact (genR 3).2

lemma mem_baseSubalg_iff (p : Poly2) :
    p ∈ baseSubalg ↔ ∀ e ∈ p.support, invExp e := by
  constructor
  · intro hp
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_)
      (fun x y _ _ hx hy => ?_) (fun x y _ _ hx hy => ?_) hp
    · rcases hx with ⟨i, rfl⟩
      intro e he
      have hgen : ∀ (a b : ℕ), (a + 3 * b) % 8 = 0 →
          e ∈ (pU ^ a * pV ^ b).support → invExp e := by
        intro a b hab hmem
        rw [← monomial_exp2_one] at hmem
        have heq : e = exp2 a b := Finset.mem_singleton.mp (support_monomial_subset hmem)
        subst heq
        simpa [invExp, exp2] using hab
      fin_cases i
      · exact hgen 8 0 (by omega) (by simpa [rawGen] using he)
      · exact hgen 5 1 (by omega) (by simpa [rawGen, pow_one] using he)
      · exact hgen 2 2 (by omega) (by simpa [rawGen] using he)
      · exact hgen 1 5 (by omega) (by simpa [rawGen, pow_one] using he)
      · exact hgen 0 8 (by omega) (by simpa [rawGen] using he)
    · intro e he
      rw [algebraMap_eq, ← monomial_zero'] at he
      have he0 : e = 0 := Finset.mem_singleton.mp (support_monomial_subset he)
      simp [he0, invExp]
    · intro e he
      rcases Finset.mem_union.mp (support_add he) with h | h
      · exact hx e h
      · exact hy e h
    · intro e he
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (support_mul x y he)
      have h1 : (e₁ 0 + 3 * e₁ 1) % 8 = 0 := hx e₁ he₁
      have h2 : (e₂ 0 + 3 * e₂ 1) % 8 = 0 := hy e₂ he₂
      change ((e₁ 0 + e₂ 0) + 3 * (e₁ 1 + e₂ 1)) % 8 = 0
      omega
  · intro hp
    rw [p.as_sum]
    refine baseSubalg.sum_mem fun e he => ?_
    have hm : monomial e (coeff e p) = coeff e p • (pU ^ (e 0) * pV ^ (e 1)) := by
      rw [← monomial_exp2_one, ← eq_exp2 e, smul_monomial, smul_eq_mul, mul_one]
    rw [hm]
    exact baseSubalg.smul_mem
      (monomial_mem_baseSubalg (e 0 + e 1) (e 0) (e 1) le_rfl (hp e he)) _

instance instFiniteTypeBaseRing : Algebra.FiniteType ℂ BaseRing :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range rawGen)

/-- Explicit primitive 8th root of unity `(1 + i) / √2 ∈ ℂ`. -/
noncomputable def zeta8 : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I)

lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsc : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by exact_mod_cast hs2
  have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, inv_pow, hsc]
  rw [zeta8, mul_pow, hinv]
  have h1i : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    rw [add_sq, Complex.I_sq]; ring
  rw [h1i, ← mul_assoc]; norm_num

lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  have : zeta8 ^ 4 = (zeta8 ^ 2) ^ 2 := by ring
  rw [this, zeta8_sq, Complex.I_sq]

lemma zeta8_pow_eight : zeta8 ^ 8 = 1 := by
  have : zeta8 ^ 8 = (zeta8 ^ 4) ^ 2 := by ring
  rw [this, zeta8_pow_four]; norm_num

lemma zeta8_ne_zero : zeta8 ≠ 0 := by
  intro h
  have h8 := zeta8_pow_eight
  rw [h, zero_pow (by omega)] at h8
  exact zero_ne_one h8

lemma zeta8_pow_mod (k : ℕ) : zeta8 ^ k = zeta8 ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, zeta8_pow_eight, one_pow, one_mul]

lemma zeta8_pow_eq_one_iff (k : ℕ) : zeta8 ^ k = 1 ↔ k % 8 = 0 := by
  rw [zeta8_pow_mod]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by omega)
  have hne1 : zeta8 ≠ 1 := fun h => by
    have := zeta8_sq; rw [h, one_pow] at this
    exact (by norm_num : (0 : ℝ) ≠ 1) (congrArg Complex.im this)
  have hnem1 : zeta8 ≠ -1 := fun h => by
    have := zeta8_sq; rw [h, neg_one_sq] at this
    exact (by norm_num : (0 : ℝ) ≠ 1) (congrArg Complex.im this)
  have hI : Complex.I ≠ (1 : ℂ) := fun h =>
    (by norm_num : (1 : ℝ) ≠ 0) (congrArg Complex.im h)
  have hmI : -Complex.I ≠ (1 : ℂ) := fun h =>
    (by norm_num : (-1 : ℝ) ≠ 0) (congrArg Complex.im h)
  set r := k % 8
  interval_cases r
  · simp
  · simpa using hne1
  · simp [zeta8_sq, hI]
  · simp only [Nat.reduceEqDiff, iff_false]
    intro h
    have : zeta8 = -Complex.I := by
      calc zeta8 = zeta8 ^ 3 * (zeta8 ^ 2)⁻¹ := by
            field_simp [zeta8_ne_zero]
        _ = 1 * Complex.I⁻¹ := by rw [h, zeta8_sq]
        _ = -Complex.I := by simp
    have h2 := zeta8_sq; rw [this] at h2; simp at h2
    have him : (-1 : ℂ).im = Complex.I.im := congrArg Complex.im h2
    norm_num at him
  · simp only [zeta8_pow_four, Nat.reduceEqDiff, iff_false]
    norm_num
  · simp only [Nat.reduceEqDiff, iff_false]
    intro h
    apply hnem1
    calc zeta8 = zeta8 ^ 5 * (zeta8 ^ 4)⁻¹ := by field_simp [zeta8_ne_zero]
      _ = 1 * (-1)⁻¹ := by rw [h, zeta8_pow_four]
      _ = -1 := by norm_num
  · simp only [show zeta8 ^ 6 = zeta8 ^ 4 * zeta8 ^ 2 by ring, zeta8_pow_four, zeta8_sq,
      neg_one_mul, hmI, Nat.reduceEqDiff]
  · simp only [Nat.reduceEqDiff, iff_false]
    intro h; apply hne1
    calc zeta8 = zeta8 ^ 8 * (zeta8 ^ 7)⁻¹ := by field_simp [zeta8_ne_zero]
      _ = 1 := by rw [zeta8_pow_eight, h]; norm_num

lemma zeta8_pow_eq_neg_one_iff (k : ℕ) : zeta8 ^ k = -1 ↔ k % 8 = 4 := by
  constructor
  · intro h
    have h4 : zeta8 ^ (k + 4) = 1 := by rw [pow_add, h, zeta8_pow_four]; norm_num
    have hm := (zeta8_pow_eq_one_iff (k + 4)).mp h4
    omega
  · intro h; rw [zeta8_pow_mod, h, zeta8_pow_four]

noncomputable def mu8Act : Poly2 →ₐ[ℂ] Poly2 :=
  MvPolynomial.aeval ![C zeta8 * pU, C (zeta8 ^ 3) * pV]

lemma mu8Act_monomial (e : Fin 2 →₀ ℕ) (c : ℂ) :
    mu8Act (monomial e c) = monomial e (c * zeta8 ^ (e 0 + 3 * e 1)) := by
  have h1 : monomial e c = C c * pU ^ e 0 * pV ^ e 1 := by
    rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 e]
  have h2 : monomial e (c * zeta8 ^ (e 0 + 3 * e 1)) =
      C (c * zeta8 ^ (e 0 + 3 * e 1)) * pU ^ e 0 * pV ^ e 1 := by
    rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 e]
  rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
  simp only [mu8Act, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_pow, ← map_pow, ← pow_mul, pow_add, map_mul]
  ring

lemma coeff_mu8Act (p : Poly2) (e : Fin 2 →₀ ℕ) :
    coeff e (mu8Act p) = coeff e p * zeta8 ^ (e 0 + 3 * e 1) := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [coeff_sum]
  simp_rw [mu8Act_monomial, coeff_monomial]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e (fun d _ hde => if_neg hde) (fun h => absurd he h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun h : d = e => he (h ▸ hd))),
      notMem_support_iff.mp he, zero_mul]

lemma mem_baseSubalg_iff_mu8Act (p : Poly2) :
    p ∈ baseSubalg ↔ mu8Act p = p := by
  rw [mem_baseSubalg_iff]
  constructor
  · intro hp
    ext e
    rw [coeff_mu8Act]
    by_cases he : e ∈ p.support
    · rw [(zeta8_pow_eq_one_iff _).mpr (hp e he), mul_one]
    · rw [notMem_support_iff.mp he, zero_mul]
  · intro hfix e he
    have hc := congrArg (coeff e) hfix
    rw [coeff_mu8Act] at hc
    have h1 : zeta8 ^ (e 0 + 3 * e 1) = 1 :=
      mul_left_cancel₀ (mem_support_iff.mp he) (hc.trans (mul_one _).symm)
    exact (zeta8_pow_eq_one_iff _).mp h1

instance instIsIntegrallyClosedBaseRing : IsIntegrallyClosed BaseRing := by
  rw [isIntegrallyClosed_iff (FractionRing BaseRing)]
  intro x hx
  have hinj : Function.Injective (algebraMap BaseRing Poly2) := Subtype.val_injective
  let liftFrac : FractionRing BaseRing →+* FractionRing Poly2 :=
    IsFractionRing.lift (g := (algebraMap Poly2 (FractionRing Poly2)).comp
      (algebraMap BaseRing Poly2))
      ((IsFractionRing.injective Poly2 (FractionRing Poly2)).comp hinj)
  have hlift_eq : ∀ r : BaseRing,
      liftFrac (algebraMap BaseRing (FractionRing BaseRing) r) =
        algebraMap Poly2 (FractionRing Poly2) (r : Poly2) := fun r =>
    IsLocalization.lift_eq _ r
  have hxP : IsIntegral Poly2 (liftFrac x) := by
    rcases hx with ⟨P, hPm, hPx⟩
    refine ⟨P.map (algebraMap BaseRing Poly2), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap Poly2 (FractionRing Poly2)).comp (algebraMap BaseRing Poly2) =
        liftFrac.comp (algebraMap BaseRing (FractionRing BaseRing)) :=
      RingHom.ext fun r => (hlift_eq r).symm
    rw [hcomp, ← Polynomial.hom_eval₂, hPx, map_zero]
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff (FractionRing Poly2)).mp inferInstance hxP
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors BaseRing) x
  have hb0 : (b : Poly2) ≠ 0 := fun h =>
    mem_nonZeroDivisors_iff_ne_zero.mp hb (Subtype.ext h)
  have hmul_frac : algebraMap Poly2 (FractionRing Poly2) (p * (b : Poly2)) =
      algebraMap Poly2 (FractionRing Poly2) (a : Poly2) := by
    rw [map_mul, hp, ← hlift_eq b, ← hlift_eq a, ← map_mul, hab]
  have hmul : p * (b : Poly2) = (a : Poly2) :=
    IsFractionRing.injective Poly2 (FractionRing Poly2) hmul_frac
  have hfix : mu8Act p = p := by
    have h1 := congrArg mu8Act hmul
    rw [map_mul, (mem_baseSubalg_iff_mu8Act b).mp b.2,
      (mem_baseSubalg_iff_mu8Act a).mp a.2, ← hmul] at h1
    exact mul_right_cancel₀ hb0 h1
  refine ⟨⟨p, (mem_baseSubalg_iff_mu8Act p).mpr hfix⟩, ?_⟩
  apply mul_right_cancel₀ (b := algebraMap BaseRing (FractionRing BaseRing) b)
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
  rw [← map_mul, hab]
  exact congrArg (algebraMap BaseRing (FractionRing BaseRing)) (Subtype.ext hmul)

-- === Smooth chart localization `R[m₀⁻¹] ≃ₐ[ℂ] ℂ[a, b][a⁻¹]` ===

noncomputable abbrev LocPolyU : Type := Localization.Away (pU : Poly2)

noncomputable def uInvLoc : LocPolyU :=
  IsLocalization.Away.invSelf (S := LocPolyU) pU

lemma u_mul_uInvLoc : algebraMap Poly2 LocPolyU pU * uInvLoc = 1 :=
  IsLocalization.Away.mul_invSelf (S := LocPolyU) pU

lemma u_pow_cancel_uInvLoc (n m : ℕ) (hmn : m ≤ n) :
    algebraMap Poly2 LocPolyU pU ^ n * uInvLoc ^ m =
      algebraMap Poly2 LocPolyU pU ^ (n - m) := by
  conv_lhs => rw [← Nat.sub_add_cancel hmn, pow_add, mul_assoc, ← mul_pow,
    u_mul_uInvLoc, one_pow, mul_one]

noncomputable def chart0PhiP : Poly2 →ₐ[ℂ] LocPolyU :=
  MvPolynomial.aeval ![algebraMap Poly2 LocPolyU pU ^ 8,
    uInvLoc ^ 3 * algebraMap Poly2 LocPolyU pV]

lemma chart0PhiP_pU_isUnit : IsUnit (chart0PhiP pU) := by
  change IsUnit (MvPolynomial.aeval _ (MvPolynomial.X 0))
  rw [aeval_X]
  exact IsUnit.pow 8 (IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU)

lemma chart0PhiP_injective_zero (p : Poly2) (hp : chart0PhiP p = 0) : p = 0 := by
  by_contra hp0
  obtain ⟨e, he⟩ := support_nonempty.mpr hp0
  let M : ℕ := p.support.sup (fun d => d 1) + 1
  let q : Poly2 := ∑ d ∈ p.support,
    monomial (exp2 (8 * d 0 + 3 * (M - d 1)) (d 1)) (coeff d p)
  have hshift : algebraMap Poly2 LocPolyU pU ^ (3 * M) * chart0PhiP p =
      algebraMap Poly2 LocPolyU q := by
    conv_lhs => rw [p.as_sum, map_sum, Finset.mul_sum]
    dsimp only [q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdM : d 1 ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) hd)
    have hmon : monomial d (coeff d p) = C (coeff d p) * pU ^ d 0 * pV ^ d 1 := by
      rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 d]
    have hrhs : monomial (exp2 (8 * d 0 + 3 * (M - d 1)) (d 1)) (coeff d p) =
        C (coeff d p) * pU ^ (8 * d 0 + 3 * (M - d 1)) * pV ^ d 1 := by
      rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one]
    rw [hmon, hrhs]
    simp only [map_mul, map_pow, chart0PhiP, aeval_C, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, ← pow_mul]
    have hc : algebraMap ℂ LocPolyU (coeff d p) = algebraMap Poly2 LocPolyU (C (coeff d p)) := rfl
    rw [hc]
    have hcan := u_pow_cancel_uInvLoc (3 * M) (3 * d 1) (by omega)
    have hsub : 3 * M - 3 * d 1 = 3 * (M - d 1) := by omega
    rw [hsub] at hcan
    calc algebraMap Poly2 LocPolyU pU ^ (3 * M) *
          (algebraMap Poly2 LocPolyU (C (coeff d p)) * algebraMap Poly2 LocPolyU pU ^ (8 * d 0) *
            (uInvLoc ^ (3 * d 1) * algebraMap Poly2 LocPolyU pV ^ d 1))
        = algebraMap Poly2 LocPolyU (C (coeff d p)) *
            (algebraMap Poly2 LocPolyU pU ^ (8 * d 0) *
              (algebraMap Poly2 LocPolyU pU ^ (3 * M) * uInvLoc ^ (3 * d 1))) *
            algebraMap Poly2 LocPolyU pV ^ d 1 := by ring
      _ = _ := by rw [hcan, ← pow_add]
  rw [hp, mul_zero] at hshift
  have hle_nzd : Submonoid.powers (pU : Poly2) ≤ nonZeroDivisors Poly2 := by
    rw [Submonoid.powers_le, mem_nonZeroDivisors_iff_ne_zero]
    exact MvPolynomial.X_ne_zero 0
  have hq0 : q = 0 := by
    apply IsLocalization.injective LocPolyU hle_nzd
    rw [map_zero, ← hshift]
  have hce := congrArg (coeff (exp2 (8 * e 0 + 3 * (M - e 1)) (e 1))) hq0
  dsimp only [q] at hce
  rw [coeff_sum, coeff_zero] at hce
  simp_rw [coeff_monomial] at hce
  have heM : e 1 ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) he)
  rw [Finset.sum_eq_single e] at hce
  · simp only [if_true] at hce
    exact mem_support_iff.mp he hce
  · intro d hd hde
    refine if_neg fun heq => hde ?_
    have h1 : d 1 = e 1 := by simpa [exp2] using congrArg (fun f => f 1) heq
    have h0eq : 8 * d 0 + 3 * (M - d 1) = 8 * e 0 + 3 * (M - e 1) := by
      simpa [exp2] using congrArg (fun f => f 0) heq
    have hdM : d 1 ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) hd)
    rw [eq_exp2 d, eq_exp2 e, show d 0 = e 0 by omega, h1]
  · intro hne; exact absurd he hne

noncomputable def chart0Emb : LocPolyU →ₐ[ℂ] LocPolyU :=
  { toRingHom := IsLocalization.Away.lift pU (g := chart0PhiP.toRingHom) chart0PhiP_pU_isUnit
    commutes' := fun c => by
      have : algebraMap ℂ LocPolyU c = algebraMap Poly2 LocPolyU (algebraMap ℂ Poly2 c) := rfl
      rw [this]
      exact (IsLocalization.Away.lift_eq pU chart0PhiP_pU_isUnit (algebraMap ℂ Poly2 c)).trans
        (chart0PhiP.commutes c) }

lemma chart0Emb_apply (p : Poly2) :
    chart0Emb (algebraMap Poly2 LocPolyU p) = chart0PhiP p :=
  IsLocalization.Away.lift_eq pU chart0PhiP_pU_isUnit p

lemma chart0Emb_injective : Function.Injective chart0Emb := by
  intro z₁ z₂ hz
  obtain ⟨⟨p₁, ⟨_, k₁, rfl⟩⟩, h₁⟩ := IsLocalization.surj (Submonoid.powers pU) z₁
  obtain ⟨⟨p₂, ⟨_, k₂, rfl⟩⟩, h₂⟩ := IsLocalization.surj (Submonoid.powers pU) z₂
  have he1 : chart0Emb z₁ * chart0PhiP (pU ^ k₁) = chart0PhiP p₁ := by
    rw [← chart0Emb_apply, ← chart0Emb_apply, ← map_mul, h₁]
  have he2 : chart0Emb z₂ * chart0PhiP (pU ^ k₂) = chart0PhiP p₂ := by
    rw [← chart0Emb_apply, ← chart0Emb_apply, ← map_mul, h₂]
  have hdiff : chart0PhiP (p₁ * pU ^ k₂ - p₂ * pU ^ k₁) = 0 := by
    rw [map_sub, map_mul, map_mul, ← he1, ← he2, hz]; ring
  have hpeq : p₁ * pU ^ k₂ = p₂ * pU ^ k₁ :=
    sub_eq_zero.mp (chart0PhiP_injective_zero _ hdiff)
  have _ : IsDomain LocPolyU :=
    IsLocalization.isDomain_of_le_nonZeroDivisors LocPolyU (M := Submonoid.powers pU)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero 0)))
  have hu1 : IsUnit (algebraMap Poly2 LocPolyU (pU ^ k₁)) := by
    rw [map_pow]; exact IsUnit.pow k₁ (IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU)
  have hu2 : IsUnit (algebraMap Poly2 LocPolyU (pU ^ k₂)) := by
    rw [map_pow]; exact IsUnit.pow k₂ (IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU)
  apply mul_right_cancel₀ hu1.ne_zero
  apply mul_right_cancel₀ hu2.ne_zero
  calc z₁ * algebraMap Poly2 LocPolyU (pU ^ k₁) * algebraMap Poly2 LocPolyU (pU ^ k₂)
      = algebraMap Poly2 LocPolyU (p₁ * pU ^ k₂) := by rw [h₁, map_mul]
    _ = algebraMap Poly2 LocPolyU (p₂ * pU ^ k₁) := by rw [hpeq]
    _ = z₂ * algebraMap Poly2 LocPolyU (pU ^ k₁) * algebraMap Poly2 LocPolyU (pU ^ k₂) := by
        rw [map_mul, ← h₂]; ring

lemma chart0_baseRing_in_range (r : BaseRing) :
    ∃ z : Poly2, chart0PhiP z = algebraMap Poly2 LocPolyU r.1 := by
  refine Algebra.adjoin_induction (fun x hx => ?_)
    (fun c => ⟨algebraMap ℂ Poly2 c, chart0PhiP.commutes c⟩)
    (fun _ _ _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩ => ⟨zx + zy, by rw [map_add, map_add, hzx, hzy]⟩)
    (fun _ _ _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩ => ⟨zx * zy, by rw [map_mul, map_mul, hzx, hzy]⟩) r.2
  rcases hx with ⟨i, rfl⟩
  have hmon : ∀ (k l : ℕ), 3 * l ≤ 8 * k →
      chart0PhiP (pU ^ k * pV ^ l) =
        algebraMap Poly2 LocPolyU (pU ^ (8 * k - 3 * l) * pV ^ l) := by
    intro k l hkl
    simp only [chart0PhiP, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_pow, ← pow_mul, ← mul_assoc, u_pow_cancel_uInvLoc (8 * k) (3 * l) hkl]
  fin_cases i
  · exact ⟨pU, by simpa [rawGen] using hmon 1 0 (by omega)⟩
  · exact ⟨pU * pV, by simpa [rawGen] using hmon 1 1 (by omega)⟩
  · exact ⟨pU * pV ^ 2, by simpa [rawGen] using hmon 1 2 (by omega)⟩
  · exact ⟨pU ^ 2 * pV ^ 5, by simpa [rawGen] using hmon 2 5 (by omega)⟩
  · exact ⟨pU ^ 3 * pV ^ 8, by simpa [rawGen] using hmon 3 8 (by omega)⟩

noncomputable def chart0FwdR : BaseRing →ₐ[ℂ] LocPolyU :=
  { toFun := fun r => algebraMap Poly2 LocPolyU (chart0_baseRing_in_range r).choose
    map_one' := chart0Emb_injective (by
      rw [chart0Emb_apply, (chart0_baseRing_in_range 1).choose_spec]; simp)
    map_mul' := fun x y => chart0Emb_injective (by
      rw [chart0Emb_apply, map_mul, chart0Emb_apply, chart0Emb_apply,
        (chart0_baseRing_in_range (x * y)).choose_spec,
        (chart0_baseRing_in_range x).choose_spec,
        (chart0_baseRing_in_range y).choose_spec]; simp)
    map_zero' := chart0Emb_injective (by
      rw [chart0Emb_apply, (chart0_baseRing_in_range 0).choose_spec]; simp)
    map_add' := fun x y => chart0Emb_injective (by
      rw [chart0Emb_apply, map_add, chart0Emb_apply, chart0Emb_apply,
        (chart0_baseRing_in_range (x + y)).choose_spec,
        (chart0_baseRing_in_range x).choose_spec,
        (chart0_baseRing_in_range y).choose_spec]; simp)
    commutes' := fun c => chart0Emb_injective (by
      rw [chart0Emb_apply, (chart0_baseRing_in_range _).choose_spec, AlgHom.commutes]; rfl) }

lemma chart0FwdR_eq {r : BaseRing} {k l : ℕ} (hkl : 3 * l ≤ 8 * k)
    (hr : r.1 = pU ^ (8 * k - 3 * l) * pV ^ l) :
    chart0FwdR r = algebraMap Poly2 LocPolyU (pU ^ k * pV ^ l) := by
  apply chart0Emb_injective
  change chart0Emb (algebraMap Poly2 LocPolyU (chart0_baseRing_in_range r).choose) = _
  rw [chart0Emb_apply, chart0Emb_apply, (chart0_baseRing_in_range r).choose_spec, hr]
  simp only [chart0PhiP, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_pow, ← pow_mul, ← mul_assoc, u_pow_cancel_uInvLoc (8 * k) (3 * l) hkl]

lemma chart0FwdR_m0 : chart0FwdR m0R = algebraMap Poly2 LocPolyU pU := by
  simpa using chart0FwdR_eq (k := 1) (l := 0) (by omega) (by simp [m0R, genR, rawGen])

lemma chart0FwdR_m1 : chart0FwdR m1R = algebraMap Poly2 LocPolyU (pU * pV) := by
  simpa using chart0FwdR_eq (k := 1) (l := 1) (by omega) (by simp [m1R, genR, rawGen])

lemma chart0FwdR_m0_isUnit : IsUnit (chart0FwdR m0R) := by
  rw [chart0FwdR_m0]; exact IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU

noncomputable def locM0Fwd : Localization.Away m0R →ₐ[ℂ] LocPolyU :=
  { toRingHom := IsLocalization.Away.lift m0R (g := chart0FwdR.toRingHom) chart0FwdR_m0_isUnit
    commutes' := fun c =>
      (IsLocalization.Away.lift_eq m0R chart0FwdR_m0_isUnit (algebraMap ℂ BaseRing c)).trans
        (chart0FwdR.commutes c) }

lemma locM0Fwd_of (r : BaseRing) :
    locM0Fwd (algebraMap BaseRing (Localization.Away m0R) r) = chart0FwdR r :=
  IsLocalization.Away.lift_eq m0R chart0FwdR_m0_isUnit r

noncomputable def locM0BackP : Poly2 →ₐ[ℂ] Localization.Away m0R :=
  MvPolynomial.aeval ![algebraMap BaseRing (Localization.Away m0R) m0R,
    algebraMap BaseRing (Localization.Away m0R) m1R *
      IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R]

lemma locM0BackP_pU_isUnit : IsUnit (locM0BackP pU) := by
  change IsUnit (MvPolynomial.aeval _ (MvPolynomial.X 0))
  rw [aeval_X]
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away m0R) m0R

noncomputable def locM0Back : LocPolyU →ₐ[ℂ] Localization.Away m0R :=
  { toRingHom := IsLocalization.Away.lift pU (g := locM0BackP.toRingHom) locM0BackP_pU_isUnit
    commutes' := fun c =>
      (IsLocalization.Away.lift_eq pU locM0BackP_pU_isUnit (algebraMap ℂ Poly2 c)).trans
        (locM0BackP.commutes c) }

lemma locM0Back_of (p : Poly2) :
    locM0Back (algebraMap Poly2 LocPolyU p) = locM0BackP p :=
  IsLocalization.Away.lift_eq pU locM0BackP_pU_isUnit p

lemma locM0_fwd_back : locM0Fwd.toRingHom.comp locM0Back.toRingHom = RingHom.id LocPolyU := by
  apply IsLocalization.ringHom_ext (Submonoid.powers pU)
  have halg : (locM0Fwd.comp locM0Back).comp (IsScalarTower.toAlgHom ℂ Poly2 LocPolyU) =
      IsScalarTower.toAlgHom ℂ Poly2 LocPolyU := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change locM0Fwd (locM0Back (algebraMap Poly2 LocPolyU (X i))) =
      algebraMap Poly2 LocPolyU (X i)
    rw [locM0Back_of]
    fin_cases i
    · change locM0Fwd (locM0BackP (X 0)) = algebraMap Poly2 LocPolyU pU
      rw [locM0BackP, aeval_X, Matrix.cons_val_zero, locM0Fwd_of, chart0FwdR_m0]
    · change locM0Fwd (locM0BackP (X 1)) = algebraMap Poly2 LocPolyU pV
      rw [locM0BackP, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
        locM0Fwd_of, chart0FwdR_m1, map_mul]
      have hinv : algebraMap Poly2 LocPolyU pU *
          locM0Fwd (IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R) = 1 := by
        rw [← chart0FwdR_m0, ← locM0Fwd_of, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      rw [mul_comm (algebraMap Poly2 LocPolyU pU), mul_assoc, hinv, mul_one]
  exact congrArg AlgHom.toRingHom halg

lemma locM0_back_fwd_gen (g : BaseRing) (k l : ℕ) (hkl : k ≤ l) (h38 : 3 * l ≤ 8 * k)
    (hg : g.1 = pU ^ (8 * k - 3 * l) * pV ^ l) :
    locM0Back (chart0FwdR g) = algebraMap BaseRing (Localization.Away m0R) g := by
  let L0 := Localization.Away m0R
  let m0Inv : L0 := IsLocalization.Away.invSelf (S := L0) m0R
  rw [chart0FwdR_eq h38 hg, locM0Back_of, map_mul, map_pow, map_pow]
  have hb0 : locM0BackP pU = algebraMap BaseRing L0 m0R := by
    change MvPolynomial.aeval _ (X 0) = _; rw [aeval_X]; rfl
  have hb1 : locM0BackP pV = algebraMap BaseRing L0 m1R * m0Inv := by
    change MvPolynomial.aeval _ (X 1) = _; rw [aeval_X]; rfl
  rw [hb0, hb1, mul_pow]
  have hm0u : algebraMap BaseRing L0 m0R * m0Inv = 1 :=
    IsLocalization.Away.mul_invSelf (S := L0) m0R
  have hmg : m0R ^ (l - k) * g = m1R ^ l := Subtype.ext (by
    change (pU ^ 8) ^ (l - k) * g.1 = (pU ^ 5 * pV) ^ l
    rw [hg, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_mul]
    congr 2; omega)
  have hm0_ne : m0R ≠ 0 := fun h =>
    pow_ne_zero 8 (MvPolynomial.X_ne_zero (R := ℂ) 0) (congrArg Subtype.val h)
  have _ : IsDomain L0 := IsLocalization.isDomain_of_le_nonZeroDivisors L0
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hm0_ne))
  have hnz : algebraMap BaseRing L0 m0R ^ (l - k) ≠ 0 :=
    (IsUnit.pow (l - k) (IsLocalization.Away.algebraMap_isUnit (S := L0) m0R)).ne_zero
  apply mul_left_cancel₀ hnz
  rw [← map_pow (algebraMap BaseRing L0) m0R (l - k), ← map_mul, hmg, map_pow, map_pow]
  calc algebraMap BaseRing L0 m0R ^ (l - k) *
        (algebraMap BaseRing L0 m0R ^ k * (algebraMap BaseRing L0 m1R ^ l * m0Inv ^ l))
      = algebraMap BaseRing L0 m1R ^ l *
          ((algebraMap BaseRing L0 m0R ^ (l - k) * algebraMap BaseRing L0 m0R ^ k) *
            m0Inv ^ l) := by ring
    _ = algebraMap BaseRing L0 m1R ^ l := by
        rw [← pow_add, Nat.sub_add_cancel hkl, ← mul_pow, hm0u, one_pow, mul_one]

lemma locM0_back_fwd :
    locM0Back.toRingHom.comp locM0Fwd.toRingHom = RingHom.id (Localization.Away m0R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers m0R)
  ext r
  change locM0Back (locM0Fwd (algebraMap BaseRing _ r)) = algebraMap BaseRing _ r
  rw [locM0Fwd_of]
  refine Algebra.adjoin_induction
    (p := fun x hx => locM0Back (chart0FwdR ⟨x, hx⟩) = algebraMap BaseRing _ ⟨x, hx⟩)
    (fun x hx => ?_)
    (fun c => by
      change locM0Back (chart0FwdR (algebraMap ℂ BaseRing c)) =
        algebraMap BaseRing _ (algebraMap ℂ BaseRing c)
      rw [AlgHom.commutes, AlgHom.commutes]; rfl)
    (fun x y hx hy ihx ihy => by
      change locM0Back (chart0FwdR (⟨x, hx⟩ + ⟨y, hy⟩)) =
        algebraMap BaseRing _ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, map_add, ihx, ihy])
    (fun x y hx hy ihx ihy => by
      change locM0Back (chart0FwdR (⟨x, hx⟩ * ⟨y, hy⟩)) =
        algebraMap BaseRing _ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, map_mul, map_mul, ihx, ihy]) r.2
  rcases hx with ⟨i, rfl⟩
  fin_cases i
  · change locM0Back (chart0FwdR m0R) = algebraMap BaseRing _ m0R
    rw [chart0FwdR_m0, locM0Back_of]; simp [locM0BackP]
  · exact locM0_back_fwd_gen m1R 1 1 (by omega) (by omega) (by simp [m1R, genR, rawGen, pow_one])
  · exact locM0_back_fwd_gen x2R 1 2 (by omega) (by omega) (by simp [x2R, genR, rawGen])
  · exact locM0_back_fwd_gen m2R 2 5 (by omega) (by omega) (by simp [m2R, genR, rawGen, pow_one])
  · exact locM0_back_fwd_gen m3R 3 8 (by omega) (by omega) (by simp [m3R, genR, rawGen])

/-- First smooth chart isomorphism `R[m₀⁻¹] ≃ₐ[ℂ] ℂ[a, b][a⁻¹]`. -/
noncomputable def locM0Equiv : Localization.Away m0R ≃ₐ[ℂ] LocPolyU :=
  AlgEquiv.ofAlgHom locM0Fwd locM0Back
    (AlgHom.ext fun z => DFunLike.congr_fun locM0_fwd_back z)
    (AlgHom.ext fun z => DFunLike.congr_fun locM0_back_fwd z)

/-- The `(u ↔ v)` involution of `BaseRing` swapping `m₀ ↔ m₃` and `m₁ ↔ m₂`. -/
noncomputable def swapPoly2 : Poly2 ≃ₐ[ℂ] Poly2 :=
  MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)

lemma swapPoly2_mem_baseSubalg (r : BaseRing) : swapPoly2 r.1 ∈ baseSubalg := by
  have hsw0 : swapPoly2 pU = pV := by simp [swapPoly2, pU, pV]
  have hsw1 : swapPoly2 pV = pU := by simp [swapPoly2, pU, pV]
  refine Algebra.adjoin_induction (fun x hx => ?_)
    (fun c => by rw [AlgEquiv.commutes]; exact baseSubalg.algebraMap_mem c)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact baseSubalg.add_mem hx hy)
    (fun _ _ _ _ hx hy => by rw [map_mul]; exact baseSubalg.mul_mem hx hy) r.2
  rcases hx with ⟨i, rfl⟩
  fin_cases i
  · change swapPoly2 (pU ^ 8) ∈ baseSubalg; rw [map_pow, hsw0]; exact m3R.2
  · change swapPoly2 (pU ^ 5 * pV) ∈ baseSubalg
    rw [map_mul, map_pow, hsw0, hsw1, mul_comm]; exact m2R.2
  · change swapPoly2 (pU ^ 2 * pV ^ 2) ∈ baseSubalg
    rw [map_mul, map_pow, map_pow, hsw0, hsw1, mul_comm]; exact x2R.2
  · change swapPoly2 (pU * pV ^ 5) ∈ baseSubalg
    rw [map_mul, map_pow, hsw0, hsw1, mul_comm]; exact m1R.2
  · change swapPoly2 (pV ^ 8) ∈ baseSubalg; rw [map_pow, hsw1]; exact m0R.2

noncomputable def swapBaseHom : BaseRing →ₐ[ℂ] BaseRing :=
  { toFun := fun r => ⟨swapPoly2 r.1, swapPoly2_mem_baseSubalg r⟩
    map_one' := Subtype.ext (map_one swapPoly2)
    map_mul' := fun x y => Subtype.ext (map_mul swapPoly2 x.1 y.1)
    map_zero' := Subtype.ext (map_zero swapPoly2)
    map_add' := fun x y => Subtype.ext (map_add swapPoly2 x.1 y.1)
    commutes' := fun c => Subtype.ext (swapPoly2.commutes c) }

lemma swapBaseHom_involutive (r : BaseRing) : swapBaseHom (swapBaseHom r) = r :=
  Subtype.ext (by
    change rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) r.1) = r.1
    rw [rename_rename]
    have hcomp : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1 = id := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, rename_id_apply])

/-- Second smooth chart isomorphism `R[m₃⁻¹] ≃ₐ[ℂ] ℂ[a', b'][a'⁻¹]`. -/
noncomputable def locM3Equiv : Localization.Away m3R ≃ₐ[ℂ] LocPolyU := by
  have hs30 : swapBaseHom m3R = m0R := Subtype.ext (by simp [swapBaseHom, swapPoly2, rawGen, genR])
  have hs03 : swapBaseHom m0R = m3R := Subtype.ext (by simp [swapBaseHom, swapPoly2, rawGen, genR])
  have hu3 : IsUnit (algebraMap BaseRing (Localization.Away m0R) (swapBaseHom m3R)) := by
    rw [hs30]; exact IsLocalization.Away.algebraMap_isUnit m0R
  have hu0 : IsUnit (algebraMap BaseRing (Localization.Away m3R) (swapBaseHom m0R)) := by
    rw [hs03]; exact IsLocalization.Away.algebraMap_isUnit m3R
  let f1 : Localization.Away m3R →ₐ[ℂ] Localization.Away m0R :=
    { toRingHom := IsLocalization.Away.lift m3R
        (g := (algebraMap BaseRing (Localization.Away m0R)).comp swapBaseHom.toRingHom) hu3
      commutes' := fun c =>
        (IsLocalization.Away.lift_eq m3R hu3 (algebraMap ℂ BaseRing c)).trans
          (by change algebraMap BaseRing _ (swapBaseHom (algebraMap ℂ _ c)) = _
              rw [AlgHom.commutes]; rfl) }
  let f2 : Localization.Away m0R →ₐ[ℂ] Localization.Away m3R :=
    { toRingHom := IsLocalization.Away.lift m0R
        (g := (algebraMap BaseRing (Localization.Away m3R)).comp swapBaseHom.toRingHom) hu0
      commutes' := fun c =>
        (IsLocalization.Away.lift_eq m0R hu0 (algebraMap ℂ BaseRing c)).trans
          (by change algebraMap BaseRing _ (swapBaseHom (algebraMap ℂ _ c)) = _
              rw [AlgHom.commutes]; rfl) }
  have h12 : f1.toRingHom.comp f2.toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m0R)
    ext r
    change f1 (f2 (algebraMap BaseRing _ r)) = algebraMap BaseRing _ r
    have h2 : f2 (algebraMap BaseRing _ r) = algebraMap BaseRing _ (swapBaseHom r) :=
      IsLocalization.Away.lift_eq m0R hu0 r
    have h1 : f1 (algebraMap BaseRing _ (swapBaseHom r)) =
        algebraMap BaseRing _ (swapBaseHom (swapBaseHom r)) :=
      IsLocalization.Away.lift_eq m3R hu3 (swapBaseHom r)
    rw [h2, h1, swapBaseHom_involutive]
  have h21 : f2.toRingHom.comp f1.toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m3R)
    ext r
    change f2 (f1 (algebraMap BaseRing _ r)) = algebraMap BaseRing _ r
    have h1 : f1 (algebraMap BaseRing _ r) = algebraMap BaseRing _ (swapBaseHom r) :=
      IsLocalization.Away.lift_eq m3R hu3 r
    have h2 : f2 (algebraMap BaseRing _ (swapBaseHom r)) =
        algebraMap BaseRing _ (swapBaseHom (swapBaseHom r)) :=
      IsLocalization.Away.lift_eq m0R hu0 (swapBaseHom r)
    rw [h1, h2, swapBaseHom_involutive]
  exact (AlgEquiv.ofAlgHom f1 f2
    (AlgHom.ext fun z => DFunLike.congr_fun h12 z)
    (AlgHom.ext fun z => DFunLike.congr_fun h21 z)).trans locM0Equiv

-- === Singular origin `pt₀` & Zariski tangent dimension 5 (non-smoothness) ===

noncomputable def eval0R : BaseRing →ₐ[ℂ] ℂ :=
  { toRingHom := MvPolynomial.constantCoeff.comp baseSubalg.val.toRingHom
    commutes' := fun c => by simp }

noncomputable def pt0Ideal : Ideal BaseRing :=
  RingHom.ker eval0R.toRingHom

lemma pt0Ideal_isMaximal : pt0Ideal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective eval0R.toRingHom fun c =>
    ⟨algebraMap ℂ BaseRing c, eval0R.commutes c⟩

instance instIsPrimePt0Ideal : pt0Ideal.IsPrime :=
  pt0Ideal_isMaximal.isPrime

lemma eq_pt0Ideal_of_m0_m3_mem {I : Ideal BaseRing} [I.IsPrime]
    (h0 : m0R ∈ I) (h3 : m3R ∈ I) : I = pt0Ideal := by
  have hprime : I.IsPrime := inferInstance
  have hm1 : m1R ∈ I := hprime.mem_of_pow_mem 8 (by
    have : m1R ^ 8 = m0R ^ 5 * m3R := Subtype.ext (by
      change (pU ^ 5 * pV) ^ 8 = (pU ^ 8) ^ 5 * pV ^ 8; ring)
    rw [this]; exact I.mul_mem_left _ h3)
  have hx2 : x2R ∈ I := hprime.mem_of_pow_mem 4 (by
    have : x2R ^ 4 = m0R * m3R := Subtype.ext (by
      change (pU ^ 2 * pV ^ 2) ^ 4 = pU ^ 8 * pV ^ 8; ring)
    rw [this]; exact I.mul_mem_right _ h0)
  have hm2 : m2R ∈ I := hprime.mem_of_pow_mem 8 (by
    have : m2R ^ 8 = m0R * m3R ^ 5 := Subtype.ext (by
      change (pU * pV ^ 5) ^ 8 = pU ^ 8 * (pV ^ 8) ^ 5; ring)
    rw [this]; exact I.mul_mem_right _ h0)
  have hmem : ∀ i : Fin 5, genR i ∈ I := fun i => by
    fin_cases i
    · exact h0
    · exact hm1
    · exact hx2
    · exact hm2
    · exact h3
  have hgen_ideal : ∀ s : BaseRing, s - algebraMap ℂ BaseRing (eval0R s) ∈
      Ideal.span (Set.range genR) := fun s =>
    Algebra.adjoin_induction
      (p := fun x hx => (⟨x, hx⟩ : BaseRing) -
        algebraMap ℂ BaseRing (eval0R ⟨x, hx⟩) ∈ Ideal.span (Set.range genR))
      (fun x hx => by
        rcases hx with ⟨i, rfl⟩
        have hgi0 : eval0R (genR i) = 0 := by
          fin_cases i <;> simp [eval0R, genR, rawGen, constantCoeff_X]
        change genR i - algebraMap ℂ BaseRing (eval0R (genR i)) ∈ _
        rw [hgi0, map_zero, sub_zero]
        exact Ideal.subset_span ⟨i, rfl⟩)
      (fun c => by
        change algebraMap ℂ BaseRing c -
          algebraMap ℂ BaseRing (eval0R (algebraMap ℂ BaseRing c)) ∈ _
        rw [eval0R.commutes]; simp)
      (fun x y hx hy ihx ihy => by
        change (⟨x, hx⟩ + ⟨y, hy⟩ : BaseRing) -
          algebraMap ℂ BaseRing (eval0R (⟨x, hx⟩ + ⟨y, hy⟩)) ∈ _
        have heq : (⟨x, hx⟩ + ⟨y, hy⟩ : BaseRing) -
            algebraMap ℂ BaseRing (eval0R (⟨x, hx⟩ + ⟨y, hy⟩)) =
          (⟨x, hx⟩ - algebraMap ℂ BaseRing (eval0R ⟨x, hx⟩)) +
          (⟨y, hy⟩ - algebraMap ℂ BaseRing (eval0R ⟨y, hy⟩)) := by
          simp only [map_add]; ring
        rw [heq]; exact Ideal.add_mem _ ihx ihy)
      (fun x y hx hy ihx ihy => by
        let rx : BaseRing := ⟨x, hx⟩
        let ry : BaseRing := ⟨y, hy⟩
        change rx * ry - algebraMap ℂ BaseRing (eval0R (rx * ry)) ∈ _
        have heq : rx * ry - algebraMap ℂ BaseRing (eval0R (rx * ry)) =
            (rx - algebraMap ℂ BaseRing (eval0R rx)) * ry +
            algebraMap ℂ BaseRing (eval0R rx) *
              (ry - algebraMap ℂ BaseRing (eval0R ry)) := by
          simp only [map_mul]; ring
        rw [heq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ihx) (Ideal.mul_mem_left _ _ ihy)) s.2
  have hle : pt0Ideal ≤ I := fun r hr => by
    have he0 : eval0R r = 0 := hr
    have h := hgen_ideal r
    rw [he0, map_zero, sub_zero] at h
    exact (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)) h
  exact (pt0Ideal_isMaximal.eq_of_le hprime.ne_top hle).symm

noncomputable def genExp : Fin 5 → (Fin 2 →₀ ℕ)
  | 0 => exp2 8 0
  | 1 => exp2 5 1
  | 2 => exp2 2 2
  | 3 => exp2 1 5
  | 4 => exp2 0 8

lemma tangent_leibniz (i : Fin 5) (x y : BaseRing) :
    coeff (genExp i) (x.1 * y.1) =
      eval0R x * coeff (genExp i) y.1 + eval0R y * coeff (genExp i) x.1 := by
  rw [coeff_mul]
  have hsub : ∀ p ∈ Finset.antidiagonal (genExp i),
      p.1 ≠ 0 → p.2 ≠ 0 → coeff p.1 x.1 * coeff p.2 y.1 = 0 := by
    intro p hp h1 h2
    by_contra hne
    have hx1 : p.1 ∈ x.1.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hy2 : p.2 ∈ y.1.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hm1 : (p.1 0 + 3 * p.1 1) % 8 = 0 := (mem_baseSubalg_iff x.1).mp x.2 p.1 hx1
    have hm2 : (p.2 0 + 3 * p.2 1) % 8 = 0 := (mem_baseSubalg_iff y.1).mp y.2 p.2 hy2
    have hnz1 : p.1 0 + p.1 1 ≠ 0 := fun h => h1 (by
      rw [eq_exp2 p.1, show p.1 0 = 0 by omega, show p.1 1 = 0 by omega]; simp [exp2])
    have hnz2 : p.2 0 + p.2 1 ≠ 0 := fun h => h2 (by
      rw [eq_exp2 p.2, show p.2 0 = 0 by omega, show p.2 1 = 0 by omega]; simp [exp2])
    have hsum0 : p.1 0 + p.2 0 = genExp i 0 := by
      simpa using congrArg (fun f => f 0) (Finset.mem_antidiagonal.mp hp)
    have hsum1 : p.1 1 + p.2 1 = genExp i 1 := by
      simpa using congrArg (fun f => f 1) (Finset.mem_antidiagonal.mp hp)
    have hmin : ∀ a b : ℕ, (a + 3 * b) % 8 = 0 → a + b ≠ 0 →
        (a = 2 ∧ b = 2) ∨ 6 ≤ a + b := fun a b hm hnz => by
      by_cases h6 : 6 ≤ a + b
      · exact Or.inr h6
      · left
        have ha : a < 6 := by omega
        have hb : b < 6 := by omega
        interval_cases a <;> interval_cases b <;> omega
    have hc1 := hmin (p.1 0) (p.1 1) hm1 hnz1
    have hc2 := hmin (p.2 0) (p.2 1) hm2 hnz2
    fin_cases i <;> simp only [genExp, exp2_apply_zero, exp2_apply_one] at hsum0 hsum1 <;> omega
  have hgi_ne : genExp i ≠ 0 := fun h => by
    fin_cases i <;> simpa [genExp, exp2] using congrArg (fun f => f 0 + f 1) h
  have hpair : ({(0, genExp i), (genExp i, 0)} : Finset _) ⊆
      Finset.antidiagonal (genExp i) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair (fun h => hgi_ne (Prod.mk.inj h).1.symm)]
    change coeff 0 x.1 * coeff (genExp i) y.1 + coeff (genExp i) x.1 * coeff 0 y.1 =
      coeff 0 x.1 * coeff (genExp i) y.1 + coeff 0 y.1 * coeff (genExp i) x.1
    ring
  · intro p hp hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h1 : p.1 ≠ 0 := fun h0 => hnot.1 (Prod.ext h0
      (by simpa [h0] using Finset.mem_antidiagonal.mp hp))
    have h2 : p.2 ≠ 0 := fun h0 => hnot.2 (Prod.ext
      (by simpa [h0] using Finset.mem_antidiagonal.mp hp) h0)
    exact hsub p hp h1 h2

lemma not_rank2_kaehler_at_pt0 (B : Type) [CommRing B] [Algebra ℂ B] [Algebra BaseRing B]
    [IsScalarTower ℂ BaseRing B] [IsLocalization.AtPrime B pt0Ideal]
    (b : Module.Basis (Fin 2) B Ω[B⁄ℂ]) : False := by
  have hunit : ∀ s : pt0Ideal.primeCompl, IsUnit (eval0R s.1) := fun s => Ne.isUnit s.2
  let evalB : B →+* ℂ := IsLocalization.lift (M := pt0Ideal.primeCompl) hunit
  let _ : Module BaseRing ℂ := Module.compHom ℂ eval0R.toRingHom
  let _ : Module B ℂ := Module.compHom ℂ evalB
  have _ : IsScalarTower ℂ BaseRing ℂ :=
    ⟨fun c r z => by
      change eval0R (c • r) * z = c * (eval0R r * z)
      rw [Algebra.smul_def, map_mul, eval0R.commutes, mul_assoc]; rfl⟩
  have _ : IsScalarTower BaseRing B ℂ :=
    ⟨fun r x z => by
      change evalB (r • x) * z = eval0R r * (evalB x * z)
      rw [Algebra.smul_def, map_mul, IsLocalization.lift_eq, mul_assoc]; rfl⟩
  let derR (i : Fin 5) : Derivation ℂ BaseRing ℂ :=
    { toFun := fun r => coeff (genExp i) r.1
      map_add' := fun x y => coeff_add (genExp i) x.1 y.1
      map_smul' := fun c x => by
        change coeff (genExp i) (c • x.1) = c * coeff (genExp i) x.1
        rw [coeff_smul, smul_eq_mul]
      map_one_eq_zero' := by
        change coeff (genExp i) 1 = 0
        have hne : (0 : Fin 2 →₀ ℕ) ≠ genExp i := fun h => by
          fin_cases i <;> simpa [genExp, exp2] using congrArg (fun f => f 0 + f 1) h.symm
        simp [coeff_one, hne]
      leibniz' := fun x y => tangent_leibniz i x y }
  let kMap : Ω[BaseRing⁄ℂ] →ₗ[BaseRing] Ω[B⁄ℂ] := KaehlerDifferential.map ℂ ℂ BaseRing B
  have _ : IsLocalizedModule pt0Ideal.primeCompl kMap := inferInstance
  have hbij : ∀ s : pt0Ideal.primeCompl,
      IsUnit ((algebraMap BaseRing (Module.End BaseRing ℂ)) s.1) := fun s => by
    let invEnd : Module.End BaseRing ℂ :=
      { toFun := fun z => (eval0R s.1)⁻¹ * z
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun r z => by
          change (eval0R s.1)⁻¹ * (eval0R r * z) = eval0R r * ((eval0R s.1)⁻¹ * z); ring }
    refine ⟨⟨algebraMap BaseRing (Module.End BaseRing ℂ) s.1, invEnd, ?_, ?_⟩, rfl⟩
    · ext z; exact mul_inv_cancel_left₀ s.2 z
    · ext z; exact inv_mul_cancel_left₀ s.2 z
  let φ (i : Fin 5) : Ω[B⁄ℂ] →ₗ[BaseRing] ℂ :=
    IsLocalizedModule.lift pt0Ideal.primeCompl kMap (derR i).liftKaehlerDifferential hbij
  have hφ_smul : ∀ (i : Fin 5) (x : B) (ω : Ω[B⁄ℂ]), φ i (x • ω) = evalB x * φ i ω := by
    intro i x ω
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj pt0Ideal.primeCompl x
    have hs0 : eval0R s.1 ≠ 0 := s.2
    have hevx : eval0R s.1 * evalB x = eval0R r := by
      have := congrArg evalB hrs
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
      rwa [mul_comm]
    apply mul_left_cancel₀ hs0
    have h1 : eval0R s.1 * φ i (x • ω) = φ i ((s.1 : BaseRing) • (x • ω)) :=
      ((φ i).map_smul s.1 (x • ω)).symm
    have h2 : (s.1 : BaseRing) • (x • ω) = (r : BaseRing) • ω := by
      rw [← IsScalarTower.algebraMap_smul B s.1, smul_smul, mul_comm, hrs,
        IsScalarTower.algebraMap_smul]
    rw [h1, h2, (φ i).map_smul, ← mul_assoc, hevx]
    rfl
  let Φ : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun c j => ∑ i : Fin 5, c i * φ i (b j)
      map_add' := fun c₁ c₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ hc
    ext k
    have hzero : ∀ j : Fin 2, ∑ i : Fin 5, (c₁ i - c₂ i) * φ i (b j) = 0 := fun j => by
      have := congrFun hc j
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
      simp [sub_mul, Finset.sum_sub_distrib, this]
    have hall : ∀ ω : Ω[B⁄ℂ], ∑ i : Fin 5, (c₁ i - c₂ i) * φ i ω = 0 := fun ω => by
      conv_lhs => rw [← b.sum_repr ω, Fin.sum_univ_two]
      simp only [map_add, hφ_smul]
      calc ∑ i : Fin 5, (c₁ i - c₂ i) *
              (evalB (b.repr ω 0) * φ i (b 0) + evalB (b.repr ω 1) * φ i (b 1))
          = evalB (b.repr ω 0) * (∑ i : Fin 5, (c₁ i - c₂ i) * φ i (b 0)) +
            evalB (b.repr ω 1) * (∑ i : Fin 5, (c₁ i - c₂ i) * φ i (b 1)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hzero 0, hzero 1]; simp
    have hgk := hall (kMap (KaehlerDifferential.D ℂ BaseRing (genR k)))
    have hφgk : ∀ i : Fin 5,
        φ i (kMap (KaehlerDifferential.D ℂ BaseRing (genR k))) =
          if i = k then 1 else 0 := fun i => by
      rw [IsLocalizedModule.lift_apply, Derivation.liftKaehlerDifferential_comp_D]
      change coeff (genExp i) (rawGen k) = if i = k then 1 else 0
      have hraw : rawGen k = monomial (genExp k) (1 : ℂ) := by
        fin_cases k <;> simp [rawGen, genExp, monomial_exp2_one]
      rw [hraw, coeff_monomial]
      by_cases hik : i = k
      · simp [hik]
      · rw [if_neg hik, if_neg]
        intro he; apply hik
        have h0 := congrArg (fun f => f 0) he
        have h1 := congrArg (fun f => f 1) he
        fin_cases i <;> fin_cases k <;> simp [genExp, exp2] at h0 h1 ⊢
    simp only [hφgk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hgk
    exact sub_eq_zero.mp hgk
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  simp at hle

/-- Local UFD Hartogs cancellation on `ℂ[u, v]`: `v^m ∣ u^n * P₃` cancels `u^n` from `r^b * P₀`. -/
lemma local_hartogs_poly2 (r P₀ P₃ : Poly2)
    (a b n m : ℕ) (heq : r ^ b * pV ^ m * P₀ = r ^ a * pU ^ n * P₃) :
    ∃ P : Poly2, r ^ b * P₀ = pU ^ n * P := by
  have hprimeU : Prime (pU : Poly2) := by
    refine ⟨MvPolynomial.X_ne_zero 0, fun hu => ?_, fun f g hfg => ?_⟩
    · obtain ⟨q, hq⟩ := hu.exists_right_inv
      have h := congrArg constantCoeff hq
      simp [pU, constantCoeff_X] at h
    · let ev0 : Poly2 →ₐ[ℂ] Poly2 := MvPolynomial.aeval ![0, pV]
      have hdvd_iff : ∀ h : Poly2, pU ∣ h ↔ ev0 h = 0 := fun h => by
        constructor
        · rintro ⟨q, rfl⟩; simp [ev0, pU]
        · intro hev
          have hsub : h - ev0 h =
              ∑ e ∈ h.support.filter (fun e => 1 ≤ e 0),
                coeff e h • (pU ^ (e 0 - 1) * pV ^ e 1) * pU := by
            have hterm : ∀ e : Fin 2 →₀ ℕ,
                monomial e (coeff e h) - ev0 (monomial e (coeff e h)) =
                  if 1 ≤ e 0 then coeff e h • (pU ^ (e 0 - 1) * pV ^ e 1) * pU else 0 := by
              intro e
              have hm : monomial e (coeff e h) = C (coeff e h) * pU ^ e 0 * pV ^ e 1 := by
                rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 e]
              by_cases he1 : 1 ≤ e 0
              · rw [if_pos he1, hm, map_mul, map_mul, map_pow]
                simp only [ev0, aeval_X, Matrix.cons_val_zero, zero_pow (show e 0 ≠ 0 by omega),
                  mul_zero, zero_mul, sub_zero, Algebra.smul_def, algebraMap_eq]
                calc C (coeff e h) * pU ^ e 0 * pV ^ e 1
                    = C (coeff e h) * (pU ^ (e 0 - 1) * pU) * pV ^ e 1 := by
                      rw [← pow_succ, Nat.sub_add_cancel he1]
                  _ = C (coeff e h) * (pU ^ (e 0 - 1) * pV ^ e 1) * pU := by ring
              · have he0 : e 0 = 0 := by omega
                rw [if_neg he1, hm, he0, pow_zero, mul_one, map_mul]
                simp [ev0, algebraMap_eq]
            conv_lhs => rw [h.as_sum, map_sum, ← Finset.sum_sub_distrib]
            simp_rw [hterm]
            rw [Finset.sum_filter]
          rw [hev, sub_zero, ← Finset.sum_mul] at hsub
          exact ⟨_, by rw [hsub, mul_comm]⟩
      rw [hdvd_iff, hdvd_iff]
      have h0 : ev0 f * ev0 g = 0 := by rw [← map_mul, (hdvd_iff _).mp hfg]
      exact mul_eq_zero.mp h0
  have hnotdvd_V : ¬ (pU ∣ pV) := by
    rintro ⟨q, hq⟩
    have h := congrArg (MvPolynomial.aeval ![(0 : ℂ), (1 : ℂ)]) hq
    simp [pU, pV] at h
  have hd1 : pU ^ n ∣ pV ^ m * (r ^ b * P₀) :=
    ⟨r ^ a * P₃, by linear_combination heq⟩
  clear heq
  induction n with
  | zero => exact ⟨r ^ b * P₀, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (dvd_trans (pow_dvd_pow pU (Nat.le_succ k)) hd1)
    rw [hw] at hd1
    have hmul : pU ^ k * pU ∣ pU ^ k * (pV ^ m * w) := by
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hd1
    have hu : pU ∣ pV ^ m * w :=
      (mul_dvd_mul_iff_left (pow_ne_zero k (MvPolynomial.X_ne_zero 0))).mp hmul
    obtain ⟨w', rfl⟩ := (hprimeU.dvd_or_dvd hu).resolve_left
      (fun h => hnotdvd_V (hprimeU.dvd_of_dvd_pow h))
    exact ⟨w', by rw [hw, pow_succ, mul_assoc]⟩

/-- Canonical module generators on `X`: any `P ∈ ℂ[u, v]` with `mu8Act P = -P`
(i.e. `a + 3b ≡ 4 (mod 8)`) lies in `R · u^4 + R · (u v) + R · v^4`. -/
lemma decompose_canonical_poly2 (P : Poly2) (hfix : mu8Act P = -P) :
    ∃ q₀ q₁ q₂ : BaseRing,
      P = q₀.1 * pU ^ 4 + q₁.1 * (pU * pV) + q₂.1 * pV ^ 4 := by
  have hmod : ∀ e ∈ P.support, (e 0 + 3 * e 1) % 8 = 4 := fun e he => by
    have hc := congrArg (coeff e) hfix
    rw [coeff_mu8Act, coeff_neg] at hc
    have hm1 : zeta8 ^ (e 0 + 3 * e 1) = -1 :=
      mul_left_cancel₀ (mem_support_iff.mp he) (by linear_combination hc)
    exact (zeta8_pow_eq_neg_one_iff _).mp hm1
  let S₀ := P.support.filter (fun e => 4 ≤ e 0)
  let S₁ := P.support.filter (fun e => ¬ (4 ≤ e 0) ∧ 1 ≤ e 0 ∧ 1 ≤ e 1)
  let S₂ := P.support.filter (fun e => ¬ (4 ≤ e 0) ∧ ¬ (1 ≤ e 0 ∧ 1 ≤ e 1))
  let r₀ : Poly2 := ∑ e ∈ S₀, coeff e P • (pU ^ (e 0 - 4) * pV ^ e 1)
  let r₁ : Poly2 := ∑ e ∈ S₁, coeff e P • (pU ^ (e 0 - 1) * pV ^ (e 1 - 1))
  let r₂ : Poly2 := ∑ e ∈ S₂, coeff e P • (pU ^ e 0 * pV ^ (e 1 - 4))
  have hr₀ : r₀ ∈ baseSubalg := baseSubalg.sum_mem fun e he => by
    have ⟨heP, h4⟩ := Finset.mem_filter.mp he
    have := hmod e heP
    exact baseSubalg.smul_mem (monomial_mem_baseSubalg _ _ _ le_rfl (by omega)) _
  have hr₁ : r₁ ∈ baseSubalg := baseSubalg.sum_mem fun e he => by
    have ⟨heP, _, h10, h11⟩ := Finset.mem_filter.mp he
    have := hmod e heP
    exact baseSubalg.smul_mem (monomial_mem_baseSubalg _ _ _ le_rfl (by omega)) _
  have hr₂ : r₂ ∈ baseSubalg := baseSubalg.sum_mem fun e he => by
    have ⟨heP, _, _⟩ := Finset.mem_filter.mp he
    have := hmod e heP
    exact baseSubalg.smul_mem (monomial_mem_baseSubalg _ _ _ le_rfl (by omega)) _
  refine ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ?_⟩
  dsimp only [r₀, r₁, r₂]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  have hs₀ : ∑ e ∈ S₀, coeff e P • (pU ^ (e 0 - 4) * pV ^ e 1) * pU ^ 4 =
      ∑ e ∈ S₀, monomial e (coeff e P) := Finset.sum_congr rfl fun e he => by
    have h4 := (Finset.mem_filter.mp he).2
    rw [smul_mul_assoc, show pU ^ (e 0 - 4) * pV ^ e 1 * pU ^ 4 =
        pU ^ (e 0 - 4) * pU ^ 4 * pV ^ e 1 by ring, ← pow_add, Nat.sub_add_cancel h4,
      ← monomial_exp2_one, ← eq_exp2 e, smul_monomial, smul_eq_mul, mul_one]
  have hs₁ : ∑ e ∈ S₁, coeff e P • (pU ^ (e 0 - 1) * pV ^ (e 1 - 1)) * (pU * pV) =
      ∑ e ∈ S₁, monomial e (coeff e P) := Finset.sum_congr rfl fun e he => by
    have ⟨_, h10, h11⟩ := (Finset.mem_filter.mp he).2
    rw [smul_mul_assoc, show pU ^ (e 0 - 1) * pV ^ (e 1 - 1) * (pU * pV) =
        (pU ^ (e 0 - 1) * pU) * (pV ^ (e 1 - 1) * pV) by ring,
      ← pow_succ, ← pow_succ, Nat.sub_add_cancel h10, Nat.sub_add_cancel h11,
      ← monomial_exp2_one, ← eq_exp2 e, smul_monomial, smul_eq_mul, mul_one]
  have hs₂ : ∑ e ∈ S₂, coeff e P • (pU ^ e 0 * pV ^ (e 1 - 4)) * pV ^ 4 =
      ∑ e ∈ S₂, monomial e (coeff e P) := Finset.sum_congr rfl fun e he => by
    have ⟨heP, _, _⟩ := Finset.mem_filter.mp he
    have := hmod e heP
    have hb4 : 4 ≤ e 1 := by omega
    rw [smul_mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hb4,
      ← monomial_exp2_one, ← eq_exp2 e, smul_monomial, smul_eq_mul, mul_one]
  rw [hs₀, hs₁, hs₂]
  have hd01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun _ h0 h1 =>
    (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h0).2
  have hd012 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.mpr fun _ h01 h2 => by
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h0).2
    · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  rw [← Finset.sum_union hd01, ← Finset.sum_union hd012]
  have hunion : S₀ ∪ S₁ ∪ S₂ = P.support := by
    ext e
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter]
    tauto
  rw [hunion, ← P.as_sum]

def rawGenA : Fin 5 → ℕ | 0 => 8 | 1 => 5 | 2 => 2 | 3 => 1 | 4 => 0
def rawGenB : Fin 5 → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 8

lemma rawGen_eq_pow (k : Fin 5) : rawGen k = pU ^ rawGenA k * pV ^ rawGenB k := by
  fin_cases k <;> simp [rawGen, rawGenA, rawGenB, pow_one]

-- === Section 3a: Graded Rees algebra `𝒜`, `Y = Proj 𝒜`, and 4 smooth charts `≅ 𝔸²_ℂ` ===

/-- Exponents of the 4 degree-1 Rees generators `T₀ = u^8 T, T₁ = u^5 v T, T₂ = u v^5 T, T₃ = v^8
T`. -/
def tExpA : Fin 4 → ℕ | 0 => 8 | 1 => 5 | 2 => 1 | 3 => 0
def tExpB : Fin 4 → ℕ | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 8
def tToGen : Fin 4 → Fin 5 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4

noncomputable def rawTPoly (i : Fin 4) : Poly2 :=
  rawGen (tToGen i)

lemma rawTPoly_eq_pow (i : Fin 4) : rawTPoly i = pU ^ tExpA i * pV ^ tExpB i := by
  fin_cases i <;> simp [rawTPoly, tToGen, rawGen, tExpA, tExpB, pow_one]

lemma rawTPoly_ne_zero (i : Fin 4) : rawTPoly i ≠ 0 := by
  rw [rawTPoly_eq_pow]
  exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero 1))

/-- The Rees subalgebra `ReesAlg ⊂ Poly2[T]` generated over `ℂ` by `R` (deg 0) and `T_i` (deg 1). -/
noncomputable def reesGenSet : Set (Polynomial Poly2) :=
  (Set.range fun k : Fin 5 => Polynomial.C (rawGen k)) ∪
    (Set.range fun i : Fin 4 => Polynomial.monomial 1 (rawTPoly i))

noncomputable def reesSubalg : Subalgebra ℂ (Polynomial Poly2) :=
  Algebra.adjoin ℂ reesGenSet

abbrev ReesAlg : Type := ↥reesSubalg

lemma rees_coeff_homogeneous (z : ReesAlg) (n : ℕ) :
    Polynomial.monomial n (z.1.coeff n) ∈ reesSubalg := by
  refine Algebra.adjoin_induction
    (p := fun f _ => ∀ m : ℕ, Polynomial.monomial m (f.coeff m) ∈ reesSubalg)
    (fun f hf m => ?_)
    (fun c m => ?_)
    (fun f g _ _ ihf ihg m => ?_)
    (fun f g _ _ ihf ihg m => ?_) z.2 n
  · rcases hf with ⟨k, rfl⟩ | ⟨i, rfl⟩
    · by_cases hm : m = 0
      · subst hm; rw [Polynomial.coeff_C_zero, Polynomial.monomial_zero_left]
        exact Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)
      · rw [Polynomial.coeff_C_of_ne_zero hm, map_zero]; exact reesSubalg.zero_mem
    · by_cases hm : m = 1
      · subst hm; rw [Polynomial.coeff_monomial_same]
        exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
      · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hm), map_zero]
        exact reesSubalg.zero_mem
  · change Polynomial.monomial m ((Polynomial.C (C c)).coeff m) ∈ reesSubalg
    by_cases hm : m = 0
    · subst hm; rw [Polynomial.coeff_C_zero, Polynomial.monomial_zero_left]
      exact reesSubalg.algebraMap_mem c
    · rw [Polynomial.coeff_C_of_ne_zero hm, map_zero]; exact reesSubalg.zero_mem
  · rw [Polynomial.coeff_add, map_add]; exact reesSubalg.add_mem (ihf m) (ihg m)
  · rw [Polynomial.coeff_mul, map_sum]
    refine reesSubalg.sum_mem fun p hp => ?_
    have hmul : Polynomial.monomial m (f.coeff p.1 * g.coeff p.2) =
        Polynomial.monomial p.1 (f.coeff p.1) * Polynomial.monomial p.2 (g.coeff p.2) := by
      rw [Polynomial.monomial_mul_monomial, Finset.mem_antidiagonal.mp hp]
    rw [hmul]; exact reesSubalg.mul_mem (ihf p.1) (ihg p.2)

/-- The `n`-th graded piece `reesGrad n` of `ReesAlg`: elements of `T`-degree `n`. -/
noncomputable def reesGrad (n : ℕ) : AddSubgroup ReesAlg where
  carrier := {z : ReesAlg | z.1 = Polynomial.monomial n (z.1.coeff n)}
  add_mem' := fun {x y} hx hy => by
    change x.1 + y.1 = Polynomial.monomial n ((x.1 + y.1).coeff n)
    rw [Polynomial.coeff_add, map_add, ← hx, ← hy]
  zero_mem' := by change (0 : Polynomial Poly2) = _; simp
  neg_mem' := fun {x} hx => by
    change -x.1 = Polynomial.monomial n ((-x.1).coeff n)
    rw [Polynomial.coeff_neg, map_neg, ← hx]

noncomputable def reesProj (n : ℕ) (z : ReesAlg) : reesGrad n :=
  ⟨⟨Polynomial.monomial n (z.1.coeff n), rees_coeff_homogeneous z n⟩,
    by change Polynomial.monomial n (z.1.coeff n) =
        Polynomial.monomial n ((Polynomial.monomial n (z.1.coeff n)).coeff n)
       rw [Polynomial.coeff_monomial_same]⟩

noncomputable def reesDecompose : ReesAlg → DirectSum ℕ (fun n => reesGrad n) := fun z =>
  DFinsupp.mk z.1.support fun n => reesProj n z

lemma reesDecompose_apply (z : ReesAlg) (n : ℕ) :
    reesDecompose z n = reesProj n z := by
  dsimp only [reesDecompose]
  rw [DFinsupp.mk_apply]
  split_ifs with h
  · rfl
  · apply Subtype.ext; apply Subtype.ext
    change (0 : Polynomial Poly2) = Polynomial.monomial n (z.1.coeff n)
    rw [Polynomial.notMem_support_iff.mp h, map_zero]

noncomputable instance instGradedMonoidRees : SetLike.GradedMonoid reesGrad where
  one_mem := by
    change (1 : Polynomial Poly2) = Polynomial.monomial 0 ((1 : Polynomial Poly2).coeff 0)
    simp [Polynomial.monomial_zero_left]
  mul_mem := fun i j x y hx hy => by
    change x.1 * y.1 = Polynomial.monomial (i + j) ((x.1 * y.1).coeff (i + j))
    have hmul : x.1 * y.1 = Polynomial.monomial (i + j) (x.1.coeff i * y.1.coeff j) := by
      conv_lhs => rw [hx, hy]
      rw [Polynomial.monomial_mul_monomial]
    rw [hmul, Polynomial.coeff_monomial_same]

noncomputable instance instDecompositionRees : DirectSum.Decomposition reesGrad where
  decompose' := reesDecompose
  left_inv := fun z => by
    apply Subtype.ext
    have hsupp : ∀ n, n ∉ z.1.support → reesDecompose z n = 0 := fun n hn => by
      rw [reesDecompose_apply]
      apply Subtype.ext; apply Subtype.ext
      change Polynomial.monomial n (z.1.coeff n) = 0
      rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, AddSubmonoidClass.coe_finsetSum]
    have hsub : (reesDecompose z).support ⊆ z.1.support := fun n hn =>
      Classical.byContradiction fun h => (DFinsupp.mem_support_toFun _ n).mp hn (hsupp n h)
    rw [Finset.sum_subset hsub (fun n _ hn => by
      have h0 : reesDecompose z n = 0 := DFinsupp.notMem_support_iff.mp hn
      rw [h0]; rfl)]
    simp only [reesDecompose_apply, reesProj]
    exact z.1.as_sum_support.symm
  right_inv := fun f => by
    refine DFinsupp.ext fun n => Subtype.ext (Subtype.ext ?_)
    rw [reesDecompose_apply]
    change Polynomial.monomial n ((DirectSum.coeAddMonoidHom reesGrad f).1.coeff n) = (f n).1.1
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    simp only [AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff]
    have hterm : ∀ m, ((f m).1.1).coeff n = if m = n then (f n).1.1.coeff n else 0 := fun m => by
      have hm : (f m).1.1 = Polynomial.monomial m ((f m).1.1.coeff m) := (f m).2
      conv_lhs => rw [hm]
      rw [Polynomial.coeff_monomial]
      split_ifs with hmn
      · subst hmn; rfl
      · rfl
    rw [Finset.sum_congr rfl fun m _ => hterm m]
    by_cases hn : n ∈ f.support
    · rw [Finset.sum_eq_single n (fun m _ hmn => if_neg hmn) (fun h => absurd hn h),
        if_pos rfl, ← (f n).2]
    · rw [Finset.sum_eq_zero (fun m hm => if_neg (fun h : m = n => hn (h ▸ hm))), map_zero]
      have hfn : f n = 0 := DFinsupp.notMem_support_iff.mp hn
      rw [hfn]; rfl

noncomputable instance instGradedRingRees : GradedRing reesGrad where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

lemma algebraMap_mem_reesGrad0 (c : ℂ) : algebraMap ℂ ReesAlg c ∈ reesGrad 0 := by
  change Polynomial.C (C c) = Polynomial.monomial 0 ((Polynomial.C (C c)).coeff 0)
  rw [Polynomial.coeff_C_zero, ← Polynomial.monomial_zero_left]

noncomputable def complexToRees0 : ℂ →+* ↥(reesGrad 0) where
  toFun := fun c => ⟨algebraMap ℂ ReesAlg c, algebraMap_mem_reesGrad0 c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y => Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y => Subtype.ext (map_add _ x y)

noncomputable instance instAlgebraComplexReesGrad0 : Algebra ℂ (↥(reesGrad 0)) :=
  RingHom.toAlgebra complexToRees0

noncomputable instance instAlgebraComplexHomogAway (f : ReesAlg) :
    Algebra ℂ (HomogeneousLocalization.Away reesGrad f) :=
  RingHom.toAlgebra ((HomogeneousLocalization.fromZeroRingHom reesGrad
    (Submonoid.powers f)).comp (algebraMap ℂ (↥(reesGrad 0))))

/-- Degree-0 generators `cGenR k ∈ reesGrad 0` and degree-1 generators `genT i ∈ reesGrad 1`. -/
noncomputable def reesFromBase (r : BaseRing) : ReesAlg :=
  ⟨Polynomial.C r.1, Algebra.adjoin_induction
    (fun _ ⟨k, hk⟩ => hk ▸ Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩))
    (fun c => by simpa using reesSubalg.algebraMap_mem c)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact reesSubalg.add_mem hx hy)
    (fun _ _ _ _ hx hy => by rw [map_mul]; exact reesSubalg.mul_mem hx hy) r.2⟩

lemma reesFromBase_mem_zero (r : BaseRing) : reesFromBase r ∈ reesGrad 0 := by
  change Polynomial.C r.1 = Polynomial.monomial 0 ((Polynomial.C r.1).coeff 0)
  rw [Polynomial.coeff_C_zero, ← Polynomial.monomial_zero_left]

lemma rees_deg0_coeff_mem (z : ReesAlg) : z.1.coeff 0 ∈ baseSubalg := by
  refine Algebra.adjoin_induction
    (fun f hf => ?_)
    (fun c => by
      change (Polynomial.C (C c)).coeff 0 ∈ baseSubalg
      rw [Polynomial.coeff_C_zero]; exact baseSubalg.algebraMap_mem c)
    (fun _ _ _ _ hx hy => by rw [Polynomial.coeff_add]; exact baseSubalg.add_mem hx hy)
    (fun _ _ _ _ hx hy => by rw [Polynomial.mul_coeff_zero]; exact baseSubalg.mul_mem hx hy) z.2
  rcases hf with ⟨k, rfl⟩ | ⟨i, rfl⟩
  · rw [Polynomial.coeff_C_zero]; exact (genR k).2
  · rw [Polynomial.coeff_monomial, if_neg (by omega)]; exact baseSubalg.zero_mem

/-- Canonical isomorphism `reesZeroEquiv : ↥(reesGrad 0) ≃ₐ[ℂ] BaseRing`. -/
noncomputable def reesZeroEquiv : ↥(reesGrad 0) ≃ₐ[ℂ] BaseRing :=
  AlgEquiv.ofAlgHom
    { toFun := fun z => ⟨z.1.1.coeff 0, rees_deg0_coeff_mem z.1⟩
      map_one' := Subtype.ext (by change (1 : Polynomial Poly2).coeff 0 = 1; simp)
      map_mul' := fun x y => Subtype.ext (Polynomial.mul_coeff_zero x.1.1 y.1.1)
      map_zero' := Subtype.ext (Polynomial.coeff_zero 0)
      map_add' := fun x y => Subtype.ext (Polynomial.coeff_add x.1.1 y.1.1 0)
      commutes' := fun c => Subtype.ext (by
        change (Polynomial.C (C c)).coeff 0 = C c; exact Polynomial.coeff_C_zero) }
    { toFun := fun r => ⟨reesFromBase r, reesFromBase_mem_zero r⟩
      map_one' := Subtype.ext (Subtype.ext (map_one Polynomial.C))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (map_mul Polynomial.C x.1 y.1))
      map_zero' := Subtype.ext (Subtype.ext (map_zero Polynomial.C))
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add Polynomial.C x.1 y.1))
      commutes' := fun c => Subtype.ext (Subtype.ext rfl) }
    (AlgHom.ext fun r => Subtype.ext Polynomial.coeff_C_zero)
    (AlgHom.ext fun z => Subtype.ext (Subtype.ext (by
      change Polynomial.C (z.1.1.coeff 0) = z.1.1
      rw [← Polynomial.monomial_zero_left]; exact z.2.symm)))

noncomputable def genT (i : Fin 4) : ReesAlg :=
  ⟨Polynomial.monomial 1 (rawTPoly i), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

lemma genT_mem_one (i : Fin 4) : genT i ∈ reesGrad 1 := by
  change Polynomial.monomial 1 (rawTPoly i) =
    Polynomial.monomial 1 ((Polynomial.monomial 1 (rawTPoly i)).coeff 1)
  rw [Polynomial.coeff_monomial_same]

lemma genT_ne_zero (i : Fin 4) : genT i ≠ 0 := fun h => by
  have hc := congrArg (fun z : ReesAlg => z.1.coeff 1) h
  change (Polynomial.monomial 1 (rawTPoly i)).coeff 1 = 0 at hc
  rw [Polynomial.coeff_monomial_same] at hc
  exact rawTPoly_ne_zero i hc

/-- `ReesAlg` is generated over `reesGrad 0` by `{genT 0, genT 1, genT 2, genT 3}`. -/
lemma reesProj_mem_adjoin_genT (z : ReesAlg) :
    ∀ n : ℕ, (reesProj n z).1 ∈ Algebra.adjoin (↥(reesGrad 0)) (Set.range genT) := by
  let S : Subalgebra (↥(reesGrad 0)) ReesAlg := Algebra.adjoin (↥(reesGrad 0)) (Set.range genT)
  have h0_mem : ∀ w : ReesAlg, w ∈ reesGrad 0 → w ∈ S := fun w hw => S.algebraMap_mem ⟨w, hw⟩
  refine Algebra.adjoin_induction
    (p := fun f hf => ∀ n : ℕ, (reesProj n ⟨f, hf⟩).1 ∈ S)
    (fun f hf n => ?_)
    (fun c n => ?_)
    (fun x y hx hy ihx ihy n => ?_)
    (fun x y hx hy ihx ihy n => ?_) z.2
  · by_cases hn0 : n = 0
    · subst hn0; exact h0_mem _ (reesProj 0 _).2
    · rcases hf with ⟨k, rfl⟩ | ⟨i, rfl⟩
      · have hzero : (reesProj n ⟨Polynomial.C (rawGen k),
            Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)⟩).1 = 0 := Subtype.ext (by
          change Polynomial.monomial n ((Polynomial.C (rawGen k)).coeff n) = 0
          rw [Polynomial.coeff_C_of_ne_zero hn0, map_zero])
        rw [hzero]; exact S.zero_mem
      · by_cases hn1 : n = 1
        · subst hn1
          have heq : (reesProj 1 (genT i)).1 = genT i := Subtype.ext (by
            change Polynomial.monomial 1 ((Polynomial.monomial 1 (rawTPoly i)).coeff 1) = _
            rw [Polynomial.coeff_monomial_same]; rfl)
          change (reesProj 1 (genT i)).1 ∈ S
          rw [heq]; exact Algebra.subset_adjoin ⟨i, rfl⟩
        · have hzero : (reesProj n (genT i)).1 = 0 := Subtype.ext (by
            change Polynomial.monomial n ((Polynomial.monomial 1 (rawTPoly i)).coeff n) = 0
            rw [Polynomial.coeff_monomial, if_neg (Ne.symm hn1), map_zero])
          change (reesProj n (genT i)).1 ∈ S
          rw [hzero]; exact S.zero_mem
  · by_cases hn0 : n = 0
    · subst hn0; exact h0_mem _ (reesProj 0 _).2
    · have hzero : (reesProj n (algebraMap ℂ ReesAlg c)).1 = 0 := Subtype.ext (by
        change Polynomial.monomial n ((Polynomial.C (C c)).coeff n) = 0
        rw [Polynomial.coeff_C_of_ne_zero hn0, map_zero])
      change (reesProj n (algebraMap ℂ ReesAlg c)).1 ∈ S
      rw [hzero]; exact S.zero_mem
  · have hadd : (reesProj n ⟨x + y, reesSubalg.add_mem hx hy⟩).1 =
        (reesProj n ⟨x, hx⟩).1 + (reesProj n ⟨y, hy⟩).1 := Subtype.ext (by
      change Polynomial.monomial n ((x + y).coeff n) = _
      rw [Polynomial.coeff_add, map_add]; rfl)
    rw [hadd]; exact S.add_mem (ihx n) (ihy n)
  · have hmul : (reesProj n ⟨x * y, reesSubalg.mul_mem hx hy⟩).1 =
        ∑ p ∈ Finset.antidiagonal n,
          (reesProj p.1 ⟨x, hx⟩).1 * (reesProj p.2 ⟨y, hy⟩).1 := Subtype.ext (by
      change Polynomial.monomial n ((x * y).coeff n) = _
      rw [Polynomial.coeff_mul, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun p hp => ?_
      change _ = Polynomial.monomial p.1 (x.coeff p.1) * Polynomial.monomial p.2 (y.coeff p.2)
      rw [Polynomial.monomial_mul_monomial, Finset.mem_antidiagonal.mp hp])
    rw [hmul]; exact S.sum_mem fun p _ => S.mul_mem (ihx p.1) (ihy p.2)

lemma adjoin_genT_eq_top :
    Algebra.adjoin (↥(reesGrad 0)) (Set.range genT) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  have hsum : z = ∑ n ∈ z.1.support, (reesProj n z).1 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]; exact z.1.as_sum_support)
  rw [hsum]
  exact Subalgebra.sum_mem _ fun n _ => reesProj_mem_adjoin_genT z n

instance instFiniteTypeRees : Algebra.FiniteType (↥(reesGrad 0)) ReesAlg :=
  ⟨⟨Finset.univ.image genT, by simpa using adjoin_genT_eq_top⟩⟩

-- === Laurent torus `Luv = ℂ[u±¹, v±¹]` embedding for all 4 charts simultaneously ===

noncomputable abbrev LaurentUV : Type := Localization.Away (pU * pV : Poly2)

lemma pUV_ne_zero : (pU * pV : Poly2) ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)

noncomputable instance instIsDomainLaurentUV : IsDomain LaurentUV :=
  IsLocalization.isDomain_of_le_nonZeroDivisors LaurentUV
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr pUV_ne_zero))

noncomputable def unitULuv : LaurentUVˣ :=
  let uvInv := IsLocalization.Away.invSelf (S := LaurentUV) (pU * pV)
  have huv : algebraMap Poly2 LaurentUV pU * (algebraMap Poly2 LaurentUV pV * uvInv) = 1 := by
    rw [← mul_assoc, ← map_mul]; exact IsLocalization.Away.mul_invSelf (pU * pV)
  ⟨algebraMap Poly2 LaurentUV pU, algebraMap Poly2 LaurentUV pV * uvInv,
    huv, by rw [mul_comm]; exact huv⟩

noncomputable def unitVLuv : LaurentUVˣ :=
  let uvInv := IsLocalization.Away.invSelf (S := LaurentUV) (pU * pV)
  have huv : algebraMap Poly2 LaurentUV pV * (algebraMap Poly2 LaurentUV pU * uvInv) = 1 := by
    rw [← mul_assoc, ← map_mul, mul_comm pV pU]; exact IsLocalization.Away.mul_invSelf (pU * pV)
  ⟨algebraMap Poly2 LaurentUV pV, algebraMap Poly2 LaurentUV pU * uvInv,
    huv, by rw [mul_comm]; exact huv⟩

noncomputable def monZ (a b : ℤ) : LaurentUV :=
  ((unitULuv ^ a : LaurentUVˣ) : LaurentUV) * ((unitVLuv ^ b : LaurentUVˣ) : LaurentUV)

lemma monZ_zero : monZ 0 0 = 1 := by simp [monZ]

lemma monZ_add (a₁ b₁ a₂ b₂ : ℤ) :
    monZ (a₁ + a₂) (b₁ + b₂) = monZ a₁ b₁ * monZ a₂ b₂ := by
  simp only [monZ, zpow_add, Units.val_mul]; ring

lemma monZ_pow (a b : ℤ) (n : ℕ) :
    monZ a b ^ n = monZ (n * a) (n * b) := by
  simp only [monZ, mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm a,
    mul_comm b]

lemma monZ_nat (a b : ℕ) :
    monZ (a : ℤ) (b : ℤ) = algebraMap Poly2 LaurentUV (pU ^ a * pV ^ b) := by
  simp only [monZ, zpow_natCast, Units.val_pow_eq_pow_val, map_mul, map_pow]; rfl

lemma monZ_aeval_injective (ea eb fa fb : ℤ) (hdet : ea * fb - eb * fa ≠ 0) :
    Function.Injective (MvPolynomial.aeval ![monZ ea eb, monZ fa fb] : Poly2 →ₐ[ℂ] LaurentUV) := by
  set ψ : Poly2 →ₐ[ℂ] LaurentUV := MvPolynomial.aeval ![monZ ea eb, monZ fa fb]
  suffices h0 : ∀ p : Poly2, ψ p = 0 → p = 0 from fun p₁ p₂ h =>
    sub_eq_zero.mp (h0 (p₁ - p₂) (by rw [map_sub, h, sub_self]))
  intro p hp
  by_contra hp0
  obtain ⟨e, he⟩ := support_nonempty.mpr hp0
  let B : ℕ := p.support.sup (fun d => (d 0 + d 1) * (ea.natAbs + eb.natAbs + fa.natAbs +
    fb.natAbs))
  have hnonneg : ∀ d ∈ p.support,
      0 ≤ (B : ℤ) + (d 0 * ea + d 1 * fa) ∧ 0 ≤ (B : ℤ) + (d 0 * eb + d 1 * fb) := by
    intro d hd
    have hle : (d 0 + d 1) * (ea.natAbs + eb.natAbs + fa.natAbs + fb.natAbs) ≤ B :=
      Finset.le_sup (f := fun d : Fin 2 →₀ ℕ =>
        (d 0 + d 1) * (ea.natAbs + eb.natAbs + fa.natAbs + fb.natAbs)) hd
    have hleZ : ((d 0 : ℤ) + d 1) * (ea.natAbs + eb.natAbs + fa.natAbs + fb.natAbs) ≤ B := by
      exact_mod_cast hle
    have h1 : -(d 0 * (ea.natAbs : ℤ)) ≤ d 0 * ea := by
      have : -(ea.natAbs : ℤ) ≤ ea := neg_le_of_abs_le (by simp)
      nlinarith
    have h2 : -(d 1 * (fa.natAbs : ℤ)) ≤ d 1 * fa := by
      have : -(fa.natAbs : ℤ) ≤ fa := neg_le_of_abs_le (by simp)
      nlinarith
    have h3 : -(d 0 * (eb.natAbs : ℤ)) ≤ d 0 * eb := by
      have : -(eb.natAbs : ℤ) ≤ eb := neg_le_of_abs_le (by simp)
      nlinarith
    have h4 : -(d 1 * (fb.natAbs : ℤ)) ≤ d 1 * fb := by
      have : -(fb.natAbs : ℤ) ≤ fb := neg_le_of_abs_le (by simp)
      nlinarith
    constructor <;> nlinarith
  let shA (d : Fin 2 →₀ ℕ) : ℕ := ((B : ℤ) + (d 0 * ea + d 1 * fa)).toNat
  let shB (d : Fin 2 →₀ ℕ) : ℕ := ((B : ℤ) + (d 0 * eb + d 1 * fb)).toNat
  let q : Poly2 := ∑ d ∈ p.support, monomial (exp2 (shA d) (shB d)) (coeff d p)
  have hshift : monZ B B * ψ p = algebraMap Poly2 LaurentUV q := by
    conv_lhs => rw [p.as_sum, map_sum, Finset.mul_sum]
    dsimp only [q]; rw [map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ⟨hA, hB⟩ := hnonneg d hd
    have hm : monomial d (coeff d p) = C (coeff d p) * pU ^ d 0 * pV ^ d 1 := by
      rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 d]
    have hr : monomial (exp2 (shA d) (shB d)) (coeff d p) =
        C (coeff d p) * (pU ^ shA d * pV ^ shB d) := by
      rw [← monomial_exp2_one, C_mul_monomial, mul_one]
    rw [hm, hr, map_mul, map_mul, map_pow, map_pow, map_mul]
    simp only [ψ, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, monZ_pow, ← monZ_nat]
    have hshA : ((shA d : ℕ) : ℤ) = (B : ℤ) + (d 0 * ea + d 1 * fa) := Int.toNat_of_nonneg hA
    have hshB : ((shB d : ℕ) : ℤ) = (B : ℤ) + (d 0 * eb + d 1 * fb) := Int.toNat_of_nonneg hB
    rw [hshA, hshB]
    have hc : algebraMap ℂ LaurentUV (coeff d p) =
        algebraMap Poly2 LaurentUV (C (coeff d p)) := rfl
    rw [hc, monZ_add (B : ℤ), monZ_add (↑(d 0) * ea)]; ring
  rw [hp, mul_zero] at hshift
  have hq0 : q = 0 := IsLocalization.injective LaurentUV
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr pUV_ne_zero))
    (by rw [map_zero, ← hshift])
  have hce := congrArg (coeff (exp2 (shA e) (shB e))) hq0
  dsimp only [q] at hce
  rw [coeff_sum, coeff_zero] at hce
  simp_rw [coeff_monomial] at hce
  rw [Finset.sum_eq_single e] at hce
  · simp only [if_true] at hce; exact mem_support_iff.mp he hce
  · intro d hd hde
    refine if_neg fun heq => hde ?_
    have ⟨hdA, hdB⟩ := hnonneg d hd
    have ⟨heA, heB⟩ := hnonneg e he
    have h0 : shA d = shA e := by simpa [exp2] using congrArg (fun f => f 0) heq
    have h1 : shB d = shB e := by simpa [exp2] using congrArg (fun f => f 1) heq
    have h0Z : (d 0 : ℤ) * ea + d 1 * fa = e 0 * ea + e 1 * fa := by
      have := congrArg (Int.ofNat) h0
      simp only [Int.ofNat_eq_natCast, shA, Int.toNat_of_nonneg hdA,
        Int.toNat_of_nonneg heA] at this
      linarith
    have h1Z : (d 0 : ℤ) * eb + d 1 * fb = e 0 * eb + e 1 * fb := by
      have := congrArg (Int.ofNat) h1
      simp only [Int.ofNat_eq_natCast, shB, Int.toNat_of_nonneg hdB,
        Int.toNat_of_nonneg heB] at this
      linarith
    have hd0Z : ((d 0 : ℤ) - e 0) * (ea * fb - eb * fa) = 0 := by
      linear_combination fb * h0Z - fa * h1Z
    have hd1Z : ((d 1 : ℤ) - e 1) * (ea * fb - eb * fa) = 0 := by
      linear_combination ea * h1Z - eb * h0Z
    have hd0 : d 0 = e 0 := by
      have := sub_eq_zero.mp ((mul_eq_zero.mp hd0Z).resolve_right hdet); omega
    have hd1 : d 1 = e 1 := by
      have := sub_eq_zero.mp ((mul_eq_zero.mp hd1Z).resolve_right hdet); omega
    rw [eq_exp2 d, eq_exp2 e, hd0, hd1]
  · intro hne; exact absurd he hne

/-- Evaluation of `ReesAlg` at `T = 1` into `LaurentUV`, inducing injective `ℂ`-algebra
embeddings `chartToLaurent i : HomogeneousLocalization.Away reesGrad (genT i) →ₐ[ℂ] LaurentUV`. -/
noncomputable def reesEval1 : ReesAlg →+* LaurentUV :=
  (algebraMap Poly2 LaurentUV).comp (Polynomial.evalRingHom 1 |>.comp reesSubalg.val.toRingHom)

lemma reesEval1_genT_isUnit (i : Fin 4) : IsUnit (reesEval1 (genT i)) := by
  change IsUnit (algebraMap Poly2 LaurentUV ((Polynomial.monomial 1 (rawTPoly i)).eval 1))
  simp only [Polynomial.eval_monomial, one_pow, mul_one, rawTPoly_eq_pow, ← monZ_nat]
  exact IsUnit.mul (Units.isUnit _) (Units.isUnit _)

lemma reesEval1_homog_injective {n : ℕ} {w : ReesAlg} (hw : w ∈ reesGrad n)
    (h0 : reesEval1 w = 0) : w = 0 := by
  apply Subtype.ext
  rw [hw]
  have hev : algebraMap Poly2 LaurentUV (w.1.coeff n) = 0 := by
    change algebraMap Poly2 LaurentUV (w.1.eval 1) = 0 at h0
    rw [hw, Polynomial.eval_monomial, one_pow, mul_one] at h0
    exact h0
  have hc : w.1.coeff n = 0 := IsLocalization.injective LaurentUV
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr pUV_ne_zero))
    (hev.trans (map_zero _).symm)
  rw [hc, map_zero]; rfl

noncomputable def reesEval1Lift (i : Fin 4) : Localization.Away (genT i) →+* LaurentUV :=
  IsLocalization.Away.lift (genT i) (reesEval1_genT_isUnit i)

lemma reesEval1Lift_of (i : Fin 4) (w : ReesAlg) :
    reesEval1Lift i (algebraMap ReesAlg (Localization.Away (genT i)) w) = reesEval1 w :=
  IsLocalization.Away.lift_eq (genT i) (reesEval1_genT_isUnit i) w

lemma reesEval1Lift_mk (i : Fin 4) (w : ReesAlg) (s : Submonoid.powers (genT i)) :
    reesEval1Lift i (Localization.mk w s) * reesEval1 s.1 = reesEval1 w := by
  rw [← reesEval1Lift_of i s.1, ← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec,
    reesEval1Lift_of]

noncomputable def chartToLaurent (i : Fin 4) :
    HomogeneousLocalization.Away reesGrad (genT i) →ₐ[ℂ] LaurentUV where
  toFun := fun z => reesEval1Lift i z.val
  map_one' := by rw [HomogeneousLocalization.val_one, map_one]
  map_mul' := fun x y => by rw [HomogeneousLocalization.val_mul, map_mul]
  map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
  map_add' := fun x y => by rw [HomogeneousLocalization.val_add, map_add]
  commutes' := fun c => by
    have hmul := reesEval1Lift_mk i (algebraMap ℂ ReesAlg c) 1
    simp only [Submonoid.coe_one, map_one, mul_one] at hmul
    exact hmul.trans (by
      change algebraMap Poly2 LaurentUV ((Polynomial.C (C c)).eval 1) = _
      rw [Polynomial.eval_C]; rfl)

lemma chartToLaurent_apply (i : Fin 4) (z : HomogeneousLocalization.Away reesGrad (genT i)) :
    chartToLaurent i z = reesEval1Lift i z.val := rfl

lemma chartToLaurent_fromBase (i : Fin 4) (r : BaseRing) :
    chartToLaurent i (HomogeneousLocalization.fromZeroRingHom reesGrad
      (Submonoid.powers (genT i)) ⟨reesFromBase r, reesFromBase_mem_zero r⟩) =
      algebraMap Poly2 LaurentUV r.1 := by
  rw [chartToLaurent_apply]
  have hmul := reesEval1Lift_mk i (reesFromBase r) 1
  simp only [Submonoid.coe_one, map_one, mul_one] at hmul
  exact hmul.trans (by
    change algebraMap Poly2 LaurentUV ((Polynomial.C r.1).eval 1) = _
    rw [Polynomial.eval_C])

lemma chartToLaurent_genR (i : Fin 4) (k : Fin 5) :
    chartToLaurent i (HomogeneousLocalization.fromZeroRingHom reesGrad
      (Submonoid.powers (genT i)) ⟨reesFromBase (genR k), reesFromBase_mem_zero _⟩) =
      monZ (rawGenA k : ℤ) (rawGenB k : ℤ) := by
  rw [chartToLaurent_fromBase, monZ_nat]
  exact congrArg (algebraMap Poly2 LaurentUV) (rawGen_eq_pow k)

noncomputable def ratioT (i j : Fin 4) : HomogeneousLocalization.Away reesGrad (genT i) :=
  HomogeneousLocalization.mk ⟨1, ⟨genT j, genT_mem_one j⟩,
    ⟨genT i, genT_mem_one i⟩, ⟨1, pow_one _⟩⟩

lemma chartToLaurent_ratioT (i j : Fin 4) :
    chartToLaurent i (ratioT i j) =
      monZ ((tExpA j : ℤ) - tExpA i) ((tExpB j : ℤ) - tExpB i) := by
  have hev : ∀ l : Fin 4, reesEval1 (genT l) = monZ (tExpA l : ℤ) (tExpB l : ℤ) := fun l => by
    change algebraMap Poly2 LaurentUV ((Polynomial.monomial 1 (rawTPoly l)).eval 1) = _
    rw [Polynomial.eval_monomial, one_pow, mul_one, rawTPoly_eq_pow, monZ_nat]
  apply mul_right_cancel₀ (reesEval1_genT_isUnit i).ne_zero
  have hmul := reesEval1Lift_mk i (genT j) ⟨genT i, 1, pow_one _⟩
  rw [chartToLaurent_apply, ratioT, HomogeneousLocalization.val_mk, hmul, hev i, hev j, ← monZ_add]
  congr 1 <;> omega

lemma chartToLaurent_injective (i : Fin 4) : Function.Injective (chartToLaurent i) := by
  suffices h0 : ∀ z, chartToLaurent i z = 0 → z = 0 from fun x y h =>
    sub_eq_zero.mp (h0 (x - y) (by rw [map_sub, h, sub_self]))
  intro z hz
  obtain ⟨n, w, hw, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (𝒜 := reesGrad) (genT_mem_one i) z
  change reesEval1Lift i (Localization.mk w (⟨genT i ^ n, n, rfl⟩ : Submonoid.powers (genT i))) =
    0 at hz
  have hnum : reesEval1 w = 0 := by
    have hmul := reesEval1Lift_mk i w ⟨genT i ^ n, n, rfl⟩
    rwa [hz, zero_mul, eq_comm] at hmul
  have hw0 : w = 0 := reesEval1_homog_injective (n := n) (by simpa using hw) hnum
  exact HomogeneousLocalization.mk_eq_zero_of_num _ (Subtype.ext hw0)

/-- Coordinates `(e_i, f_i)` of each of the 4 unimodular smooth charts `C_i ≅ Spec ℂ[e_i, f_i]`. -/
def cEA : Fin 4 → ℤ | 0 => -3 | 1 => -4 | 2 => -1 | 3 => 0
def cEB : Fin 4 → ℤ | 0 => 1  | 1 => 4  | 2 => 3  | 3 => 8
def cFA : Fin 4 → ℤ | 0 => 8  | 1 => 3  | 2 => 4  | 3 => 1
def cFB : Fin 4 → ℤ | 0 => 0  | 1 => -1 | 2 => -4 | 3 => -3

noncomputable def chartCoordE (i : Fin 4) : HomogeneousLocalization.Away reesGrad (genT i) :=
  match i with
  | 0 => ratioT 0 1
  | 1 => ratioT 1 2
  | 2 => ratioT 2 3
  | 3 => HomogeneousLocalization.fromZeroRingHom reesGrad (Submonoid.powers (genT 3))
      ⟨reesFromBase m3R, reesFromBase_mem_zero m3R⟩

noncomputable def chartCoordF (i : Fin 4) : HomogeneousLocalization.Away reesGrad (genT i) :=
  match i with
  | 0 => HomogeneousLocalization.fromZeroRingHom reesGrad (Submonoid.powers (genT 0))
      ⟨reesFromBase m0R, reesFromBase_mem_zero m0R⟩
  | 1 => ratioT 1 0
  | 2 => ratioT 2 1
  | 3 => ratioT 3 2

lemma chartToLaurent_coordE (i : Fin 4) :
    chartToLaurent i (chartCoordE i) = monZ (cEA i) (cEB i) := by
  fin_cases i
  · simpa [chartCoordE, cEA, cEB, tExpA, tExpB] using chartToLaurent_ratioT 0 1
  · simpa [chartCoordE, cEA, cEB, tExpA, tExpB] using chartToLaurent_ratioT 1 2
  · simpa [chartCoordE, cEA, cEB, tExpA, tExpB] using chartToLaurent_ratioT 2 3
  · simpa [chartCoordE, cEA, cEB, rawGenA, rawGenB] using chartToLaurent_genR 3 4

lemma chartToLaurent_coordF (i : Fin 4) :
    chartToLaurent i (chartCoordF i) = monZ (cFA i) (cFB i) := by
  fin_cases i
  · simpa [chartCoordF, cFA, cFB, rawGenA, rawGenB] using chartToLaurent_genR 0 0
  · simpa [chartCoordF, cFA, cFB, tExpA, tExpB] using chartToLaurent_ratioT 1 0
  · simpa [chartCoordF, cFA, cFB, tExpA, tExpB] using chartToLaurent_ratioT 2 1
  · simpa [chartCoordF, cFA, cFB, tExpA, tExpB] using chartToLaurent_ratioT 3 2

noncomputable def polyToChart (i : Fin 4) :
    Poly2 →ₐ[ℂ] HomogeneousLocalization.Away reesGrad (genT i) :=
  MvPolynomial.aeval ![chartCoordE i, chartCoordF i]

lemma chartToLaurent_polyToChart_mon (i : Fin 4) (α β : ℕ) :
    chartToLaurent i (polyToChart i (pU ^ α * pV ^ β)) =
      monZ (α * cEA i + β * cFA i) (α * cEB i + β * cFB i) := by
  simp only [polyToChart, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, chartToLaurent_coordE, chartToLaurent_coordF, monZ_pow, monZ_add]

lemma rees_coeff_in_adjoin (i : Fin 4)
    (S : Subring (HomogeneousLocalization.Away reesGrad (genT i)))
    (hR : ∀ k : Fin 5, HomogeneousLocalization.fromZeroRingHom reesGrad
      (Submonoid.powers (genT i)) ⟨reesFromBase (genR k), reesFromBase_mem_zero _⟩ ∈ S)
    (hC : ∀ c : ℂ, HomogeneousLocalization.fromZeroRingHom reesGrad (Submonoid.powers (genT i))
      (complexToRees0 c) ∈ S)
    (hT : ∀ j : Fin 4, ratioT i j ∈ S)
    (tInv : LaurentUV) (htInv : reesEval1 (genT i) * tInv = 1)
    (w : ReesAlg) :
    ∀ n : ℕ, ∃ s ∈ S, chartToLaurent i s =
      algebraMap Poly2 LaurentUV (w.1.coeff n) * tInv ^ n := by
  have h_one : ∀ n : ℕ, ∃ s ∈ S,
      chartToLaurent i s = algebraMap Poly2 LaurentUV ((1 : Polynomial Poly2).coeff n) *
        tInv ^ n := fun n => by
    by_cases hn : n = 0
    · subst hn
      exact ⟨1, S.one_mem, by
        rw [Polynomial.coeff_one_zero, map_one, pow_zero, mul_one, map_one]⟩
    · exact ⟨0, S.zero_mem, by
        rw [Polynomial.coeff_one, if_neg hn, map_zero, map_zero, zero_mul]⟩
  have h_zero : ∀ n : ℕ, ∃ s ∈ S,
      chartToLaurent i s = algebraMap Poly2 LaurentUV ((0 : Polynomial Poly2).coeff n) *
        tInv ^ n := fun n =>
    ⟨0, S.zero_mem, by rw [Polynomial.coeff_zero, map_zero, map_zero, zero_mul]⟩
  have h_add : ∀ {x y : Polynomial Poly2},
      (∀ n : ℕ, ∃ s ∈ S, chartToLaurent i s = algebraMap Poly2 LaurentUV (x.coeff n) * tInv ^ n) →
      (∀ n : ℕ, ∃ s ∈ S, chartToLaurent i s = algebraMap Poly2 LaurentUV (y.coeff n) * tInv ^ n) →
      ∀ n : ℕ, ∃ s ∈ S,
        chartToLaurent i s = algebraMap Poly2 LaurentUV ((x + y).coeff n) * tInv ^ n :=
    fun ihx ihy n => by
      obtain ⟨sx, hsx, hx'⟩ := ihx n
      obtain ⟨sy, hsy, hy'⟩ := ihy n
      exact ⟨sx + sy, S.add_mem hsx hsy, by
        rw [map_add, hx', hy', Polynomial.coeff_add, map_add, add_mul]⟩
  have h_mul : ∀ {x y : Polynomial Poly2},
      (∀ n : ℕ, ∃ s ∈ S, chartToLaurent i s = algebraMap Poly2 LaurentUV (x.coeff n) * tInv ^ n) →
      (∀ n : ℕ, ∃ s ∈ S, chartToLaurent i s = algebraMap Poly2 LaurentUV (y.coeff n) * tInv ^ n) →
      ∀ n : ℕ, ∃ s ∈ S,
        chartToLaurent i s = algebraMap Poly2 LaurentUV ((x * y).coeff n) * tInv ^ n :=
    fun ihx ihy n => by
      choose sx hsx hx' using ihx
      choose sy hsy hy' using ihy
      refine ⟨∑ p ∈ Finset.antidiagonal n, sx p.1 * sy p.2,
        S.sum_mem fun p _ => S.mul_mem (hsx p.1) (hsy p.2), ?_⟩
      rw [map_sum, Polynomial.coeff_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_mul, hx', hy', map_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  have h_alg : ∀ c : ℂ, ∀ n : ℕ, ∃ s ∈ S,
      chartToLaurent i s =
        algebraMap Poly2 LaurentUV ((algebraMap ℂ (Polynomial Poly2) c).coeff n) * tInv ^ n :=
    fun c n => by
      by_cases hn : n = 0
      · subst hn
        refine ⟨HomogeneousLocalization.fromZeroRingHom reesGrad (Submonoid.powers (genT i))
          (complexToRees0 c), hC c, ?_⟩
        have h1 : chartToLaurent i (HomogeneousLocalization.fromZeroRingHom reesGrad
            (Submonoid.powers (genT i)) (complexToRees0 c)) =
            algebraMap Poly2 LaurentUV (C c) :=
          chartToLaurent_fromBase i ⟨C c, baseSubalg.algebraMap_mem c⟩
        rw [h1, pow_zero, mul_one]
        exact congrArg (algebraMap Poly2 LaurentUV) (Polynomial.coeff_C_zero (a := C c)).symm
      · exact ⟨0, S.zero_mem, by
          change chartToLaurent i 0 =
            algebraMap Poly2 LaurentUV ((Polynomial.C (C c)).coeff n) * tInv ^ n
          rw [Polynomial.coeff_C_of_ne_zero hn, map_zero, map_zero, zero_mul]⟩
  let H : Subalgebra ℂ (Polynomial Poly2) :=
    { carrier := { f | ∀ n : ℕ, ∃ s ∈ S,
        chartToLaurent i s = algebraMap Poly2 LaurentUV (f.coeff n) * tInv ^ n }
      mul_mem' := h_mul
      one_mem' := h_one
      add_mem' := h_add
      zero_mem' := h_zero
      algebraMap_mem' := h_alg }
  have hle : reesSubalg ≤ H := Algebra.adjoin_le fun f hf n => by
    rcases hf with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · by_cases hn : n = 0
      · subst hn
        exact ⟨_, hR k, by
          rw [Polynomial.coeff_C_zero, pow_zero, mul_one, chartToLaurent_fromBase]; rfl⟩
      · exact ⟨0, S.zero_mem, by
          rw [Polynomial.coeff_C_of_ne_zero hn, map_zero, map_zero, zero_mul]⟩
    · by_cases hn : n = 1
      · subst hn
        refine ⟨ratioT i j, hT j, ?_⟩
        rw [Polynomial.coeff_monomial_same, pow_one]
        apply mul_right_cancel₀ (reesEval1_genT_isUnit i).ne_zero
        let s1 : Submonoid.powers (genT i) := ⟨genT i, 1, pow_one _⟩
        have hmul := reesEval1Lift_mk i (genT j) s1
        rw [mul_assoc, show tInv * reesEval1 (genT i) = 1 by rw [mul_comm, htInv],
          mul_one, chartToLaurent_apply, ratioT, HomogeneousLocalization.val_mk, hmul]
        change algebraMap Poly2 LaurentUV ((Polynomial.monomial 1 (rawTPoly j)).eval 1) = _
        rw [Polynomial.eval_monomial, one_pow, mul_one]
      · exact ⟨0, S.zero_mem, by
          rw [Polynomial.coeff_monomial, if_neg (Ne.symm hn), map_zero, map_zero, zero_mul]⟩
  exact hle w.2

lemma rees_mem_subalg_of_gens (i : Fin 4)
    (S : Subring (HomogeneousLocalization.Away reesGrad (genT i)))
    (hR : ∀ k : Fin 5, HomogeneousLocalization.fromZeroRingHom reesGrad
      (Submonoid.powers (genT i)) ⟨reesFromBase (genR k), reesFromBase_mem_zero _⟩ ∈ S)
    (hC : ∀ c : ℂ, HomogeneousLocalization.fromZeroRingHom reesGrad (Submonoid.powers (genT i))
      (complexToRees0 c) ∈ S)
    (hT : ∀ j : Fin 4, ratioT i j ∈ S)
    (z : HomogeneousLocalization.Away reesGrad (genT i)) : z ∈ S := by
  let tInv : LaurentUV := ↑(reesEval1_genT_isUnit i).unit⁻¹
  have htInv : reesEval1 (genT i) * tInv = 1 := (reesEval1_genT_isUnit i).mul_val_inv
  obtain ⟨n, w, hw, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (𝒜 := reesGrad) (genT_mem_one i) z
  obtain ⟨s, hs, hcs⟩ := rees_coeff_in_adjoin i S hR hC hT tInv htInv w n
  suffices h : s = HomogeneousLocalization.Away.mk reesGrad (genT_mem_one i) n w hw from h ▸ hs
  apply chartToLaurent_injective i
  apply mul_right_cancel₀ (IsUnit.pow n (reesEval1_genT_isUnit i)).ne_zero
  have htn : tInv ^ n * reesEval1 (genT i) ^ n = 1 := by
    rw [← mul_pow, mul_comm tInv, htInv, one_pow]
  rw [hcs, mul_assoc, htn, mul_one]
  let sn : Submonoid.powers (genT i) := ⟨genT i ^ n, n, rfl⟩
  have hmul : reesEval1Lift i (Localization.mk w sn) * reesEval1 (genT i) ^ n = reesEval1 w := by
    rw [← map_pow]; exact reesEval1Lift_mk i w sn
  have hw' : w.1 = Polynomial.monomial n (w.1.coeff n) := by
    have h : w ∈ reesGrad n := by rwa [nsmul_eq_mul, mul_one] at hw
    exact h
  have hevw : reesEval1 w = algebraMap Poly2 LaurentUV (w.1.coeff n) := by
    change algebraMap Poly2 LaurentUV (w.1.eval 1) = _
    conv_lhs => rw [hw']
    rw [Polynomial.eval_monomial, one_pow, mul_one]
  have hval : (HomogeneousLocalization.Away.mk reesGrad (genT_mem_one i) n w hw).val =
      Localization.mk w sn := rfl
  rw [chartToLaurent_apply, hval, hmul, hevw]

lemma polyToChart_bijective (i : Fin 4) : Function.Bijective (polyToChart i) := by
  have hcomp : (chartToLaurent i).comp (polyToChart i) =
      MvPolynomial.aeval ![monZ (cEA i) (cEB i), monZ (cFA i) (cFB i)] := by
    refine MvPolynomial.algHom_ext fun b => ?_
    fin_cases b
    · simp [polyToChart, chartToLaurent_coordE]
    · simp [polyToChart, chartToLaurent_coordF]
  have hdet : cEA i * cFB i - cEB i * cFA i ≠ 0 := by
    fin_cases i <;> simp [cEA, cEB, cFA, cFB]
  have hinj : Function.Injective (polyToChart i) :=
    Function.Injective.of_comp (f := chartToLaurent i) (by
      change Function.Injective ((chartToLaurent i).comp (polyToChart i))
      rw [hcomp]; exact monZ_aeval_injective _ _ _ _ hdet)
  refine ⟨hinj, fun z => ?_⟩
  change z ∈ (polyToChart i).range
  refine rees_mem_subalg_of_gens i (polyToChart i).range.toSubring (fun k => ?_) (fun c => ⟨C c,
    chartToLaurent_injective i (by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyToChart, aeval_C]
      exact ((chartToLaurent i).commutes c).trans
        (chartToLaurent_fromBase i ⟨C c, baseSubalg.algebraMap_mem c⟩).symm)⟩) (fun j => ?_) z
  · have hex : ∃ α β : ℕ,
        (α : ℤ) * cEA i + β * cFA i = rawGenA k ∧
        (α : ℤ) * cEB i + β * cFB i = rawGenB k := by
      fin_cases i <;> fin_cases k <;>
        simp only [cEA, cEB, cFA, cFB, rawGenA, rawGenB, Nat.cast_ofNat]
      · exact ⟨0, 1, by omega, by omega⟩
      · exact ⟨1, 1, by omega, by omega⟩
      · exact ⟨2, 1, by omega, by omega⟩
      · exact ⟨5, 2, by omega, by omega⟩
      · exact ⟨8, 3, by omega, by omega⟩
      · exact ⟨1, 4, by omega, by omega⟩
      · exact ⟨1, 3, by omega, by omega⟩
      · exact ⟨1, 2, by omega, by omega⟩
      · exact ⟨2, 3, by omega, by omega⟩
      · exact ⟨3, 4, by omega, by omega⟩
      · exact ⟨4, 3, by omega, by omega⟩
      · exact ⟨3, 2, by omega, by omega⟩
      · exact ⟨2, 1, by omega, by omega⟩
      · exact ⟨3, 1, by omega, by omega⟩
      · exact ⟨4, 1, by omega, by omega⟩
      · exact ⟨3, 8, by omega, by omega⟩
      · exact ⟨2, 5, by omega, by omega⟩
      · exact ⟨1, 2, by omega, by omega⟩
      · exact ⟨1, 1, by omega, by omega⟩
      · exact ⟨1, 0, by omega, by omega⟩
    obtain ⟨α, β, hA, hB⟩ := hex
    exact ⟨pU ^ α * pV ^ β, chartToLaurent_injective i
      (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, chartToLaurent_polyToChart_mon, hA, hB,
        chartToLaurent_genR])⟩
  · have hex : ∃ α β : ℕ,
        (α : ℤ) * cEA i + β * cFA i = (tExpA j : ℤ) - tExpA i ∧
        (α : ℤ) * cEB i + β * cFB i = (tExpB j : ℤ) - tExpB i := by
      fin_cases i <;> fin_cases j <;>
        simp only [cEA, cEB, cFA, cFB, tExpA, tExpB]
      · exact ⟨0, 0, by omega, by omega⟩
      · exact ⟨1, 0, by omega, by omega⟩
      · exact ⟨5, 1, by omega, by omega⟩
      · exact ⟨8, 2, by omega, by omega⟩
      · exact ⟨0, 1, by omega, by omega⟩
      · exact ⟨0, 0, by omega, by omega⟩
      · exact ⟨1, 0, by omega, by omega⟩
      · exact ⟨2, 1, by omega, by omega⟩
      · exact ⟨1, 2, by omega, by omega⟩
      · exact ⟨0, 1, by omega, by omega⟩
      · exact ⟨0, 0, by omega, by omega⟩
      · exact ⟨1, 0, by omega, by omega⟩
      · exact ⟨2, 8, by omega, by omega⟩
      · exact ⟨1, 5, by omega, by omega⟩
      · exact ⟨0, 1, by omega, by omega⟩
      · exact ⟨0, 0, by omega, by omega⟩
    obtain ⟨α, β, hA, hB⟩ := hex
    exact ⟨pU ^ α * pV ^ β, chartToLaurent_injective i
      (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, chartToLaurent_polyToChart_mon, hA, hB,
        chartToLaurent_ratioT])⟩

/-- Smooth affine chart isomorphism `Poly2 ≃ₐ[ℂ] Away reesGrad (genT i)` for all `i : Fin 4`! -/
noncomputable def polyToChartEquiv (i : Fin 4) :
    Poly2 ≃ₐ[ℂ] HomogeneousLocalization.Away reesGrad (genT i) :=
  AlgEquiv.ofBijective (polyToChart i) (polyToChart_bijective i)

-- === Sections 4 & 5 ===

/-- Pullback of `DForms d` along a localization `IsLocalization S B` satisfies `IsLocalizedModule
S`! -/
lemma isLocalizedModule_dFormsMap2 {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    (eA : DForms 2 A cA) (hgenA : IsFreeRankOneGenerator A eA)
    (hgenB : IsFreeRankOneGenerator B (dFormsMap 2 cA cB φ hφ eA)) :
    let _ : Algebra A B := φ.toAlgebra
    IsLocalizedModule S
      ({ toAddHom := (dFormsMap 2 cA cB φ hφ).toAddHom
         map_smul' := (dFormsMap 2 cA cB φ hφ).map_smul' } : DForms 2 A cA →ₗ[A] DForms 2 B
           cB) := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsLocalization S B := hLoc
  let df : DForms 2 A cA →ₗ[A] DForms 2 B cB :=
    { toAddHom := (dFormsMap 2 cA cB φ hφ).toAddHom
      map_smul' := (dFormsMap 2 cA cB φ hφ).map_smul' }
  change IsLocalizedModule S df
  let eB : DForms 2 B cB := df eA
  let eqA : A ≃ₗ[A] DForms 2 A cA :=
    { toFun := fun a => a • eA
      map_add' := fun x y => add_smul x y eA
      map_smul' := fun r x => by change (r * x) • eA = r • x • eA; rw [mul_smul]
      invFun := fun w => (hgenA w).choose
      left_inv := fun a => ((hgenA (a • eA)).choose_spec.2 a rfl).symm
      right_inv := fun w => (hgenA w).choose_spec.1 }
  constructor
  · intro s
    obtain ⟨u, hu⟩ := IsLocalization.map_units B s
    have hu' : (u : B) = φ s.1 := hu
    let invL : Module.End A (DForms 2 B cB) :=
      { toFun := fun w => (↑u⁻¹ : B) • w
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r w => by
          change (↑u⁻¹ : B) • (φ r • w) = φ r • ((↑u⁻¹ : B) • w)
          rw [smul_smul, smul_smul, mul_comm] }
    refine ⟨⟨DistribSMul.toLinearMap A (DForms 2 B cB) s, invL, ?_, ?_⟩, rfl⟩
    · refine LinearMap.ext fun w => ?_
      change φ s.1 • ((↑u⁻¹ : B) • w) = w
      rw [smul_smul, ← hu', Units.mul_inv, one_smul]
    · refine LinearMap.ext fun w => ?_
      change (↑u⁻¹ : B) • (φ s.1 • w) = w
      rw [smul_smul, ← hu', Units.inv_mul, one_smul]
  · intro y
    obtain ⟨b, hb, _⟩ := hgenB y
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S b
    refine ⟨⟨a • eA, s⟩, ?_⟩
    change φ s.1 • y = df (a • eA)
    have h1 : df (a • eA) = φ a • dFormsMap 2 cA cB φ hφ eA := df.map_smul a eA
    have h2 : φ s.1 * b = φ a := by rw [mul_comm]; exact has
    rw [h1, ← hb, smul_smul, h2]
  · intro x₁ x₂ h
    set a₁ : A := eqA.symm x₁
    set a₂ : A := eqA.symm x₂
    have hx₁ : a₁ • eA = x₁ := eqA.apply_symm_apply x₁
    have hx₂ : a₂ • eA = x₂ := eqA.apply_symm_apply x₂
    have hdf : φ a₁ • eB = φ a₂ • eB := by
      have m1 : df (a₁ • eA) = φ a₁ • eB := df.map_smul a₁ eA
      have m2 : df (a₂ • eA) = φ a₂ • eB := df.map_smul a₂ eA
      rw [← m1, ← m2, hx₁, hx₂, h]
    have hφeq : φ a₁ = φ a₂ := ((hgenB (φ a₂ • eB)).choose_spec.2 (φ a₁) hdf).trans
      ((hgenB (φ a₂ • eB)).choose_spec.2 (φ a₂) rfl).symm
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists S B).mp hφeq
    refine ⟨s, ?_⟩
    change s.1 • x₁ = s.1 • x₂
    rw [← hx₁, ← hx₂, smul_smul, smul_smul, hs]

/-- General Zariski module-gluing for ANY `A`-module `M` along a finite generating set
`Ideal.span (Set.range f) = ⊤`! If each `g i : M →ₗ[A] N i` satisfies
`IsLocalizedModule (Submonoid.powers (f i)) (g i)` and `g₂ i j : M →ₗ[A] N₂ i j` satisfies
`IsLocalizedModule (Submonoid.powers (f i * f j)) (g₂ i j)` with compatible restrictions
`resL i j : N i →ₗ[A] N₂ i j` and `resR i j : N j →ₗ[A] N₂ i j`, then `M` is in bijection
with compatible families `(y i : N i)` (`resL i j (y i) = resR i j (y j)`)! -/
lemma localizedModule_gluing {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {ι : Type} [Fintype ι] (f : ι → A) (hspan : Ideal.span (Set.range f) = ⊤)
    (N : ι → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    (g : ∀ i, M →ₗ[A] N i) (hLoc : ∀ i, IsLocalizedModule (Submonoid.powers (f i)) (g i))
    (N₂ : ι → ι → Type) [∀ i j, AddCommGroup (N₂ i j)] [∀ i j, Module A (N₂ i j)]
    (g₂ : ∀ i j, M →ₗ[A] N₂ i j)
    (hLoc₂ : ∀ i j, IsLocalizedModule (Submonoid.powers (f i * f j)) (g₂ i j))
    (resL : ∀ i j, N i →ₗ[A] N₂ i j) (resR : ∀ i j, N j →ₗ[A] N₂ i j)
    (hL : ∀ i j x, resL i j (g i x) = g₂ i j x)
    (hR : ∀ i j x, resR i j (g j x) = g₂ i j x) :
    (∀ x : M, (∀ i, g i x = 0) → x = 0) ∧
    (∀ (y : ∀ i, N i), (∀ i j, resL i j (y i) = resR i j (y j)) →
      ∃ x : M, ∀ i, g i x = y i) := by
  have hrad : ∀ K : ℕ, ∃ c : ι →₀ A, (c.sum fun i r => r * f i ^ K) = 1 := fun K => by
    have htop : (Ideal.span (Set.range fun j => f j ^ K)).radical = ⊤ := by
      rw [eq_top_iff, ← hspan, Ideal.span_le]
      rintro _ ⟨i, rfl⟩; exact ⟨K, Ideal.subset_span ⟨i, rfl⟩⟩
    obtain ⟨k, hk⟩ := (by rw [htop]; trivial :
      (1 : A) ∈ (Ideal.span (Set.range fun j => f j ^ K)).radical)
    rw [one_pow] at hk
    exact Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hk
  have hinj : ∀ x : M, (∀ i, g i x = 0) → x = 0 := fun x hx => by
    have hpow : ∀ i, ∃ n : ℕ, (f i ^ n) • x = 0 := fun i => by
      have _ := hLoc i
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers (f i))
        (g i)).mp ((hx i).trans (map_zero (g i)).symm)
      have hn' : (f i ^ n) • x = 0 := by simpa [Submonoid.smul_def] using hn
      exact ⟨n, hn'⟩
    choose n hn using hpow
    let K : ℕ := Finset.univ.sup n + 1
    obtain ⟨c, hc⟩ := hrad K
    calc x = (1 : A) • x := (one_smul A x).symm
      _ = (c.sum fun i r => r * f i ^ K) • x := by rw [← hc]
      _ = ∑ i ∈ c.support, (c i * f i ^ (K - n i)) • ((f i ^ n i) • x) := by
          rw [Finsupp.sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle : n i ≤ K := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))
          rw [smul_smul, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = 0 := by simp [hn]
  refine ⟨hinj, fun y hy => ?_⟩
  have hsurj : ∀ i, ∃ (n : ℕ) (x : M), (f i ^ n) • y i = g i x := fun i => by
    have _ := hLoc i
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hxn⟩ := IsLocalizedModule.surj (Submonoid.powers (f i)) (g i) (y i)
    exact ⟨n, x, hxn⟩
  choose n a hna using hsurj
  have hcomp : ∀ i j, ∃ k : ℕ, ((f i * f j) ^ k) • ((f j ^ n j) • a i - (f i ^ n i) • a j) = 0 := by
    intro i j
    have _ := hLoc₂ i j
    have heq : g₂ i j ((f j ^ n j) • a i) = g₂ i j ((f i ^ n i) • a j) := by
      rw [map_smul, map_smul, ← hL, ← hR, ← hna i, ← hna j, map_smul, map_smul,
        smul_comm, hy i j]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers (f i * f j))
      (g₂ i j)).mp heq
    exact ⟨k, by rw [smul_sub, sub_eq_zero]; exact hk⟩
  choose k hk using hcomp
  let K : ℕ := Finset.univ.sup (fun p : ι × ι => k p.1 p.2)
  let m (i : ι) : ℕ := n i + K
  let b (i : ι) : M := (f i ^ K) • a i
  have hcompat : ∀ i j, (f j ^ m j) • b i = (f i ^ m i) • b j := fun i j => by
    have hle : k i j ≤ K := Finset.le_sup (f := fun p : ι × ι => k p.1 p.2) (Finset.mem_univ (i, j))
    apply sub_eq_zero.mp
    dsimp only [m, b]
    have hrewrite : (f j ^ (n j + K)) • (f i ^ K) • a i - (f i ^ (n i + K)) • (f j ^ K) • a j =
        ((f i * f j) ^ (K - k i j)) •
          (((f i * f j) ^ k i j) • ((f j ^ n j) • a i - (f i ^ n i) • a j)) := by
      rw [smul_smul ((f i * f j) ^ (K - k i j)), ← pow_add, Nat.sub_add_cancel hle,
        smul_sub, mul_pow]
      simp only [smul_smul, pow_add]
      congr 2 <;> ring
    rw [hrewrite, hk i j, smul_zero]
  let L : ℕ := Finset.univ.sup m + 1
  have hmL : ∀ i, m i ≤ L := fun i => Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := hrad L
  let x : M := ∑ i ∈ c.support, (c i * f i ^ (L - m i)) • b i
  refine ⟨x, fun j => ?_⟩
  have hxm : (f j ^ m j) • x = b j := by
    dsimp only [x]
    rw [Finset.smul_sum]
    calc ∑ i ∈ c.support, (f j ^ m j) • (c i * f i ^ (L - m i)) • b i
        = ∑ i ∈ c.support, (c i * f i ^ (L - m i)) • ((f j ^ m j) • b i) :=
            Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      _ = ∑ i ∈ c.support, (c i * f i ^ (L - m i)) • ((f i ^ m i) • b j) :=
            Finset.sum_congr rfl fun i _ => by rw [hcompat i j]
      _ = (c.sum fun i r => r * f i ^ L) • b j := by
            rw [Finsupp.sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, mul_assoc, ← pow_add, Nat.sub_add_cancel (hmL i)]
      _ = b j := by rw [hc, one_smul]
  have hgj : (f j ^ m j) • g j x = (f j ^ m j) • y j := by
    rw [← map_smul, hxm]
    dsimp only [b, m]
    rw [map_smul, ← hna j, smul_smul, pow_add, mul_comm]
  have _ := hLoc j
  let sj : Submonoid.powers (f j) := ⟨f j ^ m j, m j, rfl⟩
  have hs : sj • g j x = sj • y j := hgj
  obtain ⟨u, hu⟩ := IsLocalizedModule.map_units (g j) sj
  have h1 : (u : Module.End A (N j)) (g j x) = (u : Module.End A (N j)) (y j) := by
    rw [hu]; exact hs
  have h2 := congrArg (↑u⁻¹ : Module.End A (N j)) h1
  change ((↑u⁻¹ * (u : Module.End A (N j))) (g j x)) =
    ((↑u⁻¹ * (u : Module.End A (N j))) (y j)) at h2
  rwa [Units.inv_mul, Module.End.one_apply, Module.End.one_apply] at h2

/-- Transition unit between two free rank-1 generators on chart overlap `C i ⊓ C j`. -/
lemma exists_transition_unit {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {e₁ e₂ : M} (h₁ : IsFreeRankOneGenerator R e₁) (h₂ : IsFreeRankOneGenerator R e₂) :
    ∃ u : Rˣ, e₁ = (u : R) • e₂ := by
  obtain ⟨a, ha, _⟩ := h₂ e₁
  obtain ⟨b, hb, _⟩ := h₁ e₂
  have hab : a * b = 1 := by
    have h : (b * a) • e₂ = (1 : R) • e₂ := by rw [mul_smul, ha, hb, one_smul]
    rw [mul_comm]
    exact ((h₂ e₂).choose_spec.2 (b * a) (by rwa [one_smul] at h)).trans
      ((h₂ e₂).choose_spec.2 1 (one_smul R e₂)).symm
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha.symm⟩

/-- Glued canonical line bundle `ω : Y.Modules` on a scheme `Y` covered by 4 open charts `C i`
with transition elements `J i j : Γ(Y, C i ⊓ C j)` (`τ_i = J_{ij} • τ_j`, so sections
`∑ g_i τ_i` transform as `g_j = J_{ij} * g_i`!). -/
def GluedSec (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) (U : Y.Opens) : Type :=
  { g : ∀ i : Fin 4, Γ(Y, U ⊓ C i) //
    ∀ i j : Fin 4,
      Y.presheaf.map (homOfLE (show U ⊓ (C i ⊓ C j) ≤ U ⊓ C j from
        inf_le_inf_left U inf_le_right)).op (g j) =
      Y.presheaf.map (homOfLE (inf_le_right : U ⊓ (C i ⊓ C j) ≤ C i ⊓ C j)).op (J i j) *
      Y.presheaf.map (homOfLE (show U ⊓ (C i ⊓ C j) ≤ U ⊓ C i from
        inf_le_inf_left U inf_le_left)).op (g i) }

noncomputable instance instAddCommGroupGluedSec (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) (U : Y.Opens) :
    AddCommGroup (GluedSec Y C J U) where
  zero := ⟨0, fun i j => by simp⟩
  add := fun x y => ⟨x.1 + y.1, fun i j => by
    simp only [Pi.add_apply, map_add, mul_add, x.2 i j, y.2 i j]⟩
  neg := fun x => ⟨-x.1, fun i j => by
    simp only [Pi.neg_apply, map_neg, mul_neg, x.2 i j]⟩
  sub := fun x y => ⟨x.1 - y.1, fun i j => by
    simp only [Pi.sub_apply, map_sub, mul_sub, x.2 i j, y.2 i j]⟩
  nsmul := fun n x => ⟨n • x.1, fun i j => by
    simp only [Pi.smul_apply, map_nsmul, x.2 i j, mul_smul_comm]⟩
  zsmul := fun n x => ⟨n • x.1, fun i j => by
    simp only [Pi.smul_apply, map_zsmul, x.2 i j, mul_smul_comm]⟩
  add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (zero_add _)
  add_zero := fun _ => Subtype.ext (add_zero _)
  neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
  add_comm := fun _ _ => Subtype.ext (add_comm _ _)
  sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero := fun _ => Subtype.ext (zero_smul ℕ _)
  nsmul_succ := fun n _ => Subtype.ext (succ_nsmul _ n)
  zsmul_zero' := fun _ => Subtype.ext (zero_smul ℤ _)
  zsmul_succ' := fun n x => Subtype.ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' := fun n x => Subtype.ext (SubNegMonoid.zsmul_neg' n x.1)

noncomputable instance instModuleGluedSec (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) (U : Y.Opens) :
    Module Γ(Y, U) (GluedSec Y C J U) where
  smul := fun r x =>
    ⟨fun i => Y.presheaf.map (homOfLE (inf_le_left : U ⊓ C i ≤ U)).op r * x.1 i,
      fun i j => by
        simp only [map_mul, x.2 i j]
        have hr : ∀ {W : Y.Opens} (h₁ : U ⊓ (C i ⊓ C j) ≤ W) (h₂ : W ≤ U),
            Y.presheaf.map (homOfLE h₁).op (Y.presheaf.map (homOfLE h₂).op r) =
              Y.presheaf.map (homOfLE (inf_le_left : U ⊓ (C i ⊓ C j) ≤ U)).op r :=
          fun h₁ h₂ => by rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
        rw [hr, hr]; ring⟩
  one_smul := fun x => Subtype.ext (funext fun i => by
    change Y.presheaf.map _ 1 * x.1 i = x.1 i; rw [map_one, one_mul])
  mul_smul := fun r s x => Subtype.ext (funext fun i => by
    change Y.presheaf.map _ (r * s) * x.1 i =
      Y.presheaf.map _ r * (Y.presheaf.map _ s * x.1 i)
    rw [map_mul, mul_assoc])
  smul_zero := fun r => Subtype.ext (funext fun i => mul_zero _)
  smul_add := fun r x y => Subtype.ext (funext fun i => mul_add _ _ _)
  add_smul := fun r s x => Subtype.ext (funext fun i => by
    change Y.presheaf.map _ (r + s) * x.1 i = _ * x.1 i + _ * x.1 i
    rw [map_add, add_mul])
  zero_smul := fun x => Subtype.ext (funext fun i => by
    change Y.presheaf.map _ 0 * x.1 i = 0; rw [map_zero, zero_mul])

noncomputable instance instModuleGluedSecRing (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) (U : Y.Opensᵒᵖ) :
    Module (Y.ringCatSheaf.obj.obj U) (GluedSec Y C J (unop U)) :=
  inferInstanceAs (Module Γ(Y, unop U) (GluedSec Y C J (unop U)))

noncomputable def gluedRes (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) {U V : Y.Opens} (hVU : V ≤ U)
    (x : GluedSec Y C J U) : GluedSec Y C J V :=
  ⟨fun i => Y.presheaf.map (homOfLE (inf_le_inf_right (C i) hVU)).op (x.1 i),
    fun i j => by
      have hmap : ∀ {A B D : Y.Opens} (h₁ : A ≤ B) (h₂ : B ≤ D) (s : Γ(Y, D)),
          Y.presheaf.map (homOfLE h₁).op (Y.presheaf.map (homOfLE h₂).op s) =
            Y.presheaf.map (homOfLE (h₁.trans h₂)).op s := fun h₁ h₂ s => by
        rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
      have hx := congrArg
        (Y.presheaf.map (homOfLE (inf_le_inf_right (C i ⊓ C j) hVU)).op) (x.2 i j)
      rw [map_mul, hmap, hmap, hmap] at hx
      rw [hmap, hmap]; exact hx⟩

noncomputable def gluedPresheaf (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) : PresheafOfModules Y.ringCatSheaf.obj :=
    { obj := fun U => ModuleCat.of (Y.ringCatSheaf.obj.obj U) (GluedSec Y C J (unop U))
      map := fun {U V} f => ModuleCat.ofHom
        (X := ModuleCat.of (Y.ringCatSheaf.obj.obj U) (GluedSec Y C J (unop U)))
        (Y := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map f).hom).obj
          (ModuleCat.of (Y.ringCatSheaf.obj.obj V) (GluedSec Y C J (unop V))))
        { toFun := gluedRes Y C J (leOfHom f.unop)
          map_add' := fun x y => Subtype.ext (funext fun i => map_add _ _ _)
          map_smul' := fun (r : Γ(Y, unop U)) x => Subtype.ext (funext fun i => by
            have h1 : Y.presheaf.map (homOfLE (inf_le_inf_right (C i) (leOfHom f.unop))).op
                (Y.presheaf.map (homOfLE (inf_le_left : unop U ⊓ C i ≤ unop U)).op r) =
              Y.presheaf.map (homOfLE ((inf_le_left : unop V ⊓ C i ≤ unop V).trans
                (leOfHom f.unop))).op r := by
              rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
            have h2 : Y.presheaf.map (homOfLE (inf_le_left : unop V ⊓ C i ≤ unop V)).op
                (Y.presheaf.map f r) =
              Y.presheaf.map (homOfLE ((inf_le_left : unop V ⊓ C i ≤ unop V).trans
                (leOfHom f.unop))).op r := by
              rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
            change Y.presheaf.map _ (Y.presheaf.map _ r * x.1 i) =
              Y.presheaf.map _ (Y.presheaf.map f r) * Y.presheaf.map _ (x.1 i)
            rw [map_mul, h1, h2]) }
      map_id := fun U => by
        ext x : 2
        refine Subtype.ext (funext fun i => ?_)
        change Y.presheaf.map (𝟙 (op (unop U ⊓ C i))) (x.1 i) = x.1 i
        rw [Y.presheaf.map_id]; rfl
      map_comp := fun {U V W} f g => by
        ext x : 2
        refine Subtype.ext (funext fun i => ?_)
        change Y.presheaf.map _ (x.1 i) = Y.presheaf.map _ (Y.presheaf.map _ (x.1 i))
        rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl }

lemma gluedPresheaf_isSheaf (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) :
    TopCat.Presheaf.IsSheaf (gluedPresheaf Y C J).presheaf := by
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    have hcomp_i : ∀ i : Fin 4,
        TopCat.Presheaf.IsCompatible (Y.presheaf ⋙ forget CommRingCat)
          (fun a : ι => U a ⊓ C i) (fun a => (sf a).1 i) := by
      intro i a b
      have hab := congrArg (fun z : GluedSec Y C J (U a ⊓ U b) => z.1 i) (hsf a b)
      have hle : (U a ⊓ C i) ⊓ (U b ⊓ C i) ≤ (U a ⊓ U b) ⊓ C i :=
        le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      have hres := congrArg (Y.presheaf.map (homOfLE hle).op) hab
      change Y.presheaf.map _ (Y.presheaf.map _ ((sf a).1 i)) =
        Y.presheaf.map _ (Y.presheaf.map _ ((sf b).1 i)) at hres
      rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp,
        ← CommRingCat.comp_apply, ← Y.presheaf.map_comp] at hres
      exact hres
    have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
      (Y.presheaf ⋙ forget CommRingCat)).mp
      ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) Y.presheaf).mp Y.sheaf.2)
    have hsup_eq : ∀ W : Y.Opens, (⨆ a : ι, U a ⊓ W) = (⨆ a : ι, U a) ⊓ W := fun W => by
      ext y; simp
    let gi (i : Fin 4) : Γ(Y, (⨆ a : ι, U a) ⊓ C i) :=
      Y.presheaf.map (homOfLE (le_of_eq (hsup_eq (C i)).symm)).op
        (hsh (fun a => U a ⊓ C i) (fun a => (sf a).1 i) (hcomp_i i)).choose
    have hgi_res : ∀ (i : Fin 4) (a : ι),
        Y.presheaf.map (homOfLE (inf_le_inf_right (C i) (le_iSup U a))).op (gi i) =
          (sf a).1 i := fun i a => by
      dsimp only [gi]
      rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
      exact (hsh (fun b => U b ⊓ C i) (fun b => (sf b).1 i) (hcomp_i i)).choose_spec.1 a
    have hmap : ∀ {A B D : Y.Opens} (h₁ : A ≤ B) (h₂ : B ≤ D) (s : Γ(Y, D)),
        Y.presheaf.map (homOfLE h₁).op (Y.presheaf.map (homOfLE h₂).op s) =
          Y.presheaf.map (homOfLE (h₁.trans h₂)).op s := fun h₁ h₂ s => by
      rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
    have hgi_coc : ∀ i j : Fin 4,
        Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_right)).op (gi j) =
        Y.presheaf.map (homOfLE inf_le_right).op (J i j) *
        Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_left)).op (gi i) := by
      intro i j
      let W : Y.Opens := (⨆ a, U a) ⊓ (C i ⊓ C j)
      let V : ι → Y.Opens := fun a => U a ⊓ (C i ⊓ C j)
      have hVW : ∀ a, V a ≤ W := fun a => inf_le_inf_right (C i ⊓ C j) (le_iSup U a)
      have hVsup : (⨆ a, V a) = W := hsup_eq (C i ⊓ C j)
      let lhs : Γ(Y, W) := Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_right)).op (gi j)
      let rhs : Γ(Y, W) := Y.presheaf.map (homOfLE inf_le_right).op (J i j) *
        Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_left)).op (gi i)
      have hloc : ∀ a : ι,
          Y.presheaf.map (homOfLE (hVW a)).op lhs =
            Y.presheaf.map (homOfLE (hVW a)).op rhs := fun a => by
        have h1 : Y.presheaf.map (homOfLE (hVW a)).op lhs =
            Y.presheaf.map (homOfLE (inf_le_inf_left (U a) inf_le_right)).op ((sf a).1 j) :=
          (hmap (hVW a) (inf_le_inf_left _ inf_le_right) (gi j)).trans
            (hmap (inf_le_inf_left (U a) inf_le_right)
              (inf_le_inf_right (C j) (le_iSup U a)) (gi j)).symm |>.trans
            (congrArg _ (hgi_res j a))
        have h2 : Y.presheaf.map (homOfLE (hVW a)).op
            (Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_left)).op (gi i)) =
            Y.presheaf.map (homOfLE (inf_le_inf_left (U a) inf_le_left)).op ((sf a).1 i) :=
          (hmap (hVW a) (inf_le_inf_left _ inf_le_left) (gi i)).trans
            (hmap (inf_le_inf_left (U a) inf_le_left)
              (inf_le_inf_right (C i) (le_iSup U a)) (gi i)).symm |>.trans
            (congrArg _ (hgi_res i a))
        have h3 : Y.presheaf.map (homOfLE (hVW a)).op
            (Y.presheaf.map (homOfLE (inf_le_right : W ≤ C i ⊓ C j)).op (J i j)) =
            Y.presheaf.map (homOfLE (inf_le_right : V a ≤ C i ⊓ C j)).op (J i j) :=
          hmap (hVW a) inf_le_right (J i j)
        have hrhs : Y.presheaf.map (homOfLE (hVW a)).op rhs =
            Y.presheaf.map (homOfLE (hVW a)).op (Y.presheaf.map (homOfLE inf_le_right).op (J i j)) *
            Y.presheaf.map (homOfLE (hVW a)).op
              (Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_left)).op (gi i)) :=
          map_mul _ _ _
        rw [h1, hrhs, h3, h2]
        exact (sf a).2 i j
      have hcompat : TopCat.Presheaf.IsCompatible (Y.presheaf ⋙ forget CommRingCat) V
          (fun a => Y.presheaf.map (homOfLE (hVW a)).op lhs) := fun a b => by
        exact (hmap (inf_le_left : V a ⊓ V b ≤ V a) (hVW a) lhs).trans
          (hmap (inf_le_right : V a ⊓ V b ≤ V b) (hVW b) lhs).symm
      have huniq := (hsh V _ hcompat).choose_spec.2
      have heq : Y.presheaf.map (homOfLE (le_of_eq hVsup)).op lhs =
          Y.presheaf.map (homOfLE (le_of_eq hVsup)).op rhs :=
        (huniq _ fun a => hmap (le_iSup V a) (le_of_eq hVsup) lhs).trans
          (huniq _ fun a => (hmap (le_iSup V a) (le_of_eq hVsup) rhs).trans (hloc a).symm).symm
      have hid : ∀ s : Γ(Y, W),
          Y.presheaf.map (homOfLE (le_of_eq hVsup.symm)).op
            (Y.presheaf.map (homOfLE (le_of_eq hVsup)).op s) = s := fun s => by
        rw [hmap (le_of_eq hVsup.symm) (le_of_eq hVsup) s]
        change Y.presheaf.map (𝟙 (op W)) s = s; rw [Y.presheaf.map_id]; rfl
      exact (hid lhs).symm.trans ((congrArg _ heq).trans (hid rhs))
    refine ⟨⟨gi, hgi_coc⟩, fun a => Subtype.ext (funext fun i => hgi_res i a), fun t ht => ?_⟩
    refine Subtype.ext (funext fun i => ?_)
    have huniq := (hsh (fun a => U a ⊓ C i) (fun a => (sf a).1 i) (hcomp_i i)).choose_spec.2
    have heq : Y.presheaf.map (homOfLE (le_of_eq (hsup_eq (C i)))).op (t.1 i) =
        (hsh (fun a => U a ⊓ C i) (fun a => (sf a).1 i) (hcomp_i i)).choose :=
      huniq _ fun a => by
        change Y.presheaf.map _ (Y.presheaf.map _ (t.1 i)) = (sf a).1 i
        rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
        exact congrArg (fun z : GluedSec Y C J (U a) => z.1 i) (ht a)
    dsimp only [gi]
    rw [← heq, hmap]
    change t.1 i = Y.presheaf.map (𝟙 _) (t.1 i)
    rw [Y.presheaf.map_id]; rfl

noncomputable def mkGluedModule (Y : Scheme.{0}) (C : Fin 4 → Y.Opens)
    (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j)) : Y.Modules where
  val := gluedPresheaf Y C J
  isSheaf := gluedPresheaf_isSheaf Y C J

/-- When `⌊-a(η)⌋ = 0` for all `π`-exceptional prime divisors `η`, `S = ⊤ : Subobject ω`
satisfies `IsFloorDiscrepancyTwist d pY π ω hω a ⊤`! -/
lemma isFloorDiscrepancyTwist_top (d : ℕ) {X Y : Scheme.{0}} (pY : Y ⟶ complexBase)
    (π : Y ⟶ X) (ω : Y.Modules) (hω : CanonicalSheafData d Y pY ω) (a : Y → ℚ)
    (ha : ∀ η : Y, IsExceptionalDivisor π η → Int.floor (-a η) = 0) :
    IsFloorDiscrepancyTwist d pY π ω hω a (⊤ : Subobject ω) := by
  refine ⟨fun η hη => le_of_eq (ha η hη), fun V hV s => ?_⟩
  constructor
  · intro _ η hη hφ hExc
    rw [ha η hExc]
    simp
  · intro _
    have hiso : IsIso ((⊤ : Subobject ω).arrow.app V) := inferInstance
    exact ⟨(inv ((⊤ : Subobject ω).arrow.app V)).hom s, by
      change ((inv ((⊤ : Subobject ω).arrow.app V)) ≫ (⊤ : Subobject ω).arrow.app V).hom s = s
      rw [IsIso.inv_hom_id]; rfl⟩

/-- Skyscraper sheaf `𝒬_p : Y.Modules` at a point `p ∈ Y` with stalk evaluation
`evP : Y.presheaf.stalk p →+* ℂ` (`Γ(𝒬_p, U) = (p ∈ U → ℂ)`). -/
structure SkySec {Y : Scheme.{0}} (p : Y) (_evP : Y.presheaf.stalk p →+* ℂ) (U : Y.Opens) where
  run : p ∈ U → ℂ

noncomputable instance instAddCommGroupSkySec {Y : Scheme.{0}} (p : Y)
    (evP : Y.presheaf.stalk p →+* ℂ) (U : Y.Opens) :
    AddCommGroup (SkySec p evP U) where
  zero := ⟨fun _ => 0⟩
  add := fun a b => ⟨fun h => a.run h + b.run h⟩
  neg := fun a => ⟨fun h => -a.run h⟩
  sub := fun a b => ⟨fun h => a.run h - b.run h⟩
  nsmul := fun n a => ⟨fun h => n • a.run h⟩
  zsmul := fun n a => ⟨fun h => n • a.run h⟩
  add_assoc := fun a b c => congrArg SkySec.mk (funext fun h => add_assoc (a.run h) (b.run h)
    (c.run h))
  zero_add := fun a => congrArg SkySec.mk (funext fun h => zero_add (a.run h))
  add_zero := fun a => congrArg SkySec.mk (funext fun h => add_zero (a.run h))
  neg_add_cancel := fun a => congrArg SkySec.mk (funext fun h => neg_add_cancel (a.run h))
  add_comm := fun a b => congrArg SkySec.mk (funext fun h => add_comm (a.run h) (b.run h))
  sub_eq_add_neg := fun a b => congrArg SkySec.mk (funext fun h => sub_eq_add_neg (a.run h)
    (b.run h))
  nsmul_zero := fun a => congrArg SkySec.mk (funext fun h => zero_nsmul (a.run h))
  nsmul_succ := fun n a => congrArg SkySec.mk (funext fun h => succ_nsmul (a.run h) n)
  zsmul_zero' := fun a => congrArg SkySec.mk (funext fun h => zero_zsmul (a.run h))
  zsmul_succ' := fun n a => congrArg SkySec.mk (funext fun h =>
    SubNegMonoid.zsmul_succ' n (a.run h))
  zsmul_neg' := fun n a => congrArg SkySec.mk (funext fun h => SubNegMonoid.zsmul_neg' n (a.run h))

noncomputable instance instModuleSkySec {Y : Scheme.{0}} (p : Y)
    (evP : Y.presheaf.stalk p →+* ℂ) (U : Y.Opens) :
    Module Γ(Y, U) (SkySec p evP U) where
  smul := fun r φ => ⟨fun hp => evP (Y.presheaf.germ U p hp r) * φ.run hp⟩
  one_smul := fun φ => congrArg SkySec.mk (funext fun hp => by
    change evP (Y.presheaf.germ U p hp 1) * φ.run hp = φ.run hp; rw [map_one, map_one, one_mul])
  mul_smul := fun r s φ => congrArg SkySec.mk (funext fun hp => by
    change evP (Y.presheaf.germ U p hp (r * s)) * φ.run hp =
      evP (Y.presheaf.germ U p hp r) * (evP (Y.presheaf.germ U p hp s) * φ.run hp)
    rw [map_mul, map_mul, mul_assoc])
  smul_zero := fun r => congrArg SkySec.mk (funext fun hp => mul_zero _)
  smul_add := fun r φ ψ => congrArg SkySec.mk (funext fun hp => mul_add _ _ _)
  add_smul := fun r s φ => congrArg SkySec.mk (funext fun hp => by
    change evP (Y.presheaf.germ U p hp (r + s)) * φ.run hp =
      evP (Y.presheaf.germ U p hp r) * φ.run hp + evP (Y.presheaf.germ U p hp s) * φ.run hp
    rw [map_add, map_add, add_mul])
  zero_smul := fun φ => congrArg SkySec.mk (funext fun hp => by
    change evP (Y.presheaf.germ U p hp 0) * φ.run hp = 0; rw [map_zero, map_zero, zero_mul])

noncomputable instance instModuleSkySecRing {Y : Scheme.{0}} (p : Y)
    (evP : Y.presheaf.stalk p →+* ℂ) (U : Y.Opensᵒᵖ) :
    Module (Y.ringCatSheaf.obj.obj U) (SkySec p evP (unop U)) :=
  inferInstanceAs (Module Γ(Y, unop U) (SkySec p evP (unop U)))

noncomputable def mkSkyscraper {Y : Scheme.{0}} (p : Y)
    (evP : Y.presheaf.stalk p →+* ℂ) : Y.Modules where
  val :=
    { obj := fun U => ModuleCat.of (Y.ringCatSheaf.obj.obj U) (SkySec p evP (unop U))
      map := fun {U V} f =>
        ModuleCat.ofHom
            (X := ModuleCat.of (Y.ringCatSheaf.obj.obj U) (SkySec p evP (unop U)))
            (Y := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map f).hom).obj
              (ModuleCat.of (Y.ringCatSheaf.obj.obj V) (SkySec p evP (unop V))))
            { toFun := fun φ => ⟨fun hp => φ.run (leOfHom f.unop hp)⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun (r : Γ(Y, unop U)) φ => congrArg SkySec.mk (funext fun hp => by
                have hg := Y.presheaf.germ_res_apply f.unop p hp r
                exact congrArg (fun z => evP z * φ.run (leOfHom f.unop hp)) hg.symm) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  isSheaf := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr ?_
    intro ι U sf hsf
    let g : SkySec p evP (⨆ a, U a) := ⟨fun hp =>
      let hex := TopologicalSpace.Opens.mem_iSup.mp hp
      (sf hex.choose).run hex.choose_spec⟩
    have hg : ∀ (a : ι) (hp : p ∈ U a),
        g.run (le_iSup U a hp) = (sf a).run hp := fun a hp => by
      dsimp only [g]
      set b := (TopologicalSpace.Opens.mem_iSup.mp (le_iSup U a hp)).choose
      have hpb : p ∈ U b := (TopologicalSpace.Opens.mem_iSup.mp (le_iSup U a hp)).choose_spec
      exact congrFun (congrArg SkySec.run (hsf b a)) ⟨hpb, hp⟩
    refine ⟨g, fun a => congrArg SkySec.mk (funext fun hp => hg a hp),
      fun t ht => congrArg SkySec.mk (funext fun hp => ?_)⟩
    obtain ⟨a, hpa⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    exact (congrFun (congrArg SkySec.run (ht a)) hpa).trans (hg a hpa).symm

/-- Section 5 refutation theorem: if `evP` vanishes on the chart-1 component of every section
of `ω = mkGluedModule Y C J` over every `π ⁻¹ᵁ U` (`π.base p ∈ U`), and `J 1 1 = 1`, then
`pushPullSubobject π ω ≠ (⊤ : Subobject ω)`!! -/
lemma pushPullSubobject_glued_ne_top {X Y : Scheme.{0}} (π : Y ⟶ X)
    (C : Fin 4 → Y.Opens) (J : ∀ i j : Fin 4, Γ(Y, C i ⊓ C j))
    (hJ_coc : ∀ i j k : Fin 4,
      Y.presheaf.map (homOfLE (show C i ⊓ C j ⊓ C k ≤ C i ⊓ C k from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (J i k) =
      Y.presheaf.map (homOfLE (show C i ⊓ C j ⊓ C k ≤ C j ⊓ C k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (J j k) *
      Y.presheaf.map (homOfLE (inf_le_left : C i ⊓ C j ⊓ C k ≤ C i ⊓ C j)).op (J i j))
    (hJ11 : J 1 1 = 1)
    (p : Y) (hp1 : p ∈ C 1) (evP : Y.presheaf.stalk p →+* ℂ)
    (hvanish : ∀ (U : X.Opens) (hp : π.base p ∈ U) (g : GluedSec Y C J (π ⁻¹ᵁ U)),
        evP (Y.presheaf.germ (π ⁻¹ᵁ U ⊓ C 1) p ⟨hp, hp1⟩ (g.1 1)) = 0) :
    pushPullSubobject π (mkGluedModule Y C J) ≠ (⊤ : Subobject (mkGluedModule Y C J)) := by
  let ω : Y.Modules := mkGluedModule Y C J
  let 𝒬 : Y.Modules := mkSkyscraper p evP
  let q : ω ⟶ 𝒬 :=
    { val :=
        { app := fun U =>
            ModuleCat.ofHom
              (X := ModuleCat.of (Y.ringCatSheaf.obj.obj U) (GluedSec Y C J (unop U)))
              (Y := ModuleCat.of (Y.ringCatSheaf.obj.obj U) (SkySec p evP (unop U)))
              { toFun := fun g => ⟨fun hp =>
                  evP (Y.presheaf.germ (unop U ⊓ C 1) p ⟨hp, hp1⟩ (g.1 1))⟩
                map_add' := fun g₁ g₂ => congrArg SkySec.mk (funext fun hp => by
                  have hp' : p ∈ unop U ⊓ C 1 := ⟨hp, hp1⟩
                  change evP (Y.presheaf.germ (unop U ⊓ C 1) p hp' (g₁.1 1 + g₂.1 1)) =
                    evP (Y.presheaf.germ (unop U ⊓ C 1) p hp' (g₁.1 1)) +
                    evP (Y.presheaf.germ (unop U ⊓ C 1) p hp' (g₂.1 1))
                  rw [map_add, map_add])
                map_smul' := fun (r : Γ(Y, unop U)) g => congrArg SkySec.mk (funext fun hp => by
                  have hp' : p ∈ unop U ⊓ C 1 := ⟨hp, hp1⟩
                  have hres := Y.presheaf.germ_res_apply
                    (homOfLE (inf_le_left : unop U ⊓ C 1 ≤ unop U)) p hp' r
                  change evP (Y.presheaf.germ (unop U ⊓ C 1) p hp' (_ * g.1 1)) =
                    evP (Y.presheaf.germ (unop U) p hp r) * _
                  rw [map_mul, map_mul, hres]) }
          naturality := fun {U V} f => by
            ext g : 2
            refine congrArg SkySec.mk (funext fun hp => ?_)
            have hp' : p ∈ unop V ⊓ C 1 := ⟨hp, hp1⟩
            exact congrArg evP (Y.presheaf.germ_res_apply
              (homOfLE (inf_le_inf_right (C 1) (leOfHom f.unop))) p hp' (g.1 1)) } }
  -- `q ≠ 0`: evaluate on the basis section `s₁ ∈ Γ(ω, C 1)` (`s₁ i = J 1 i`)
  have hq_ne : q ≠ 0 := by
    intro hq0
    let s₁ : GluedSec Y C J (C 1) :=
      ⟨fun i => J 1 i, fun i j => by
        have hmap : ∀ {A B D : Y.Opens} (h₁ : A ≤ B) (h₂ : B ≤ D) (s : Γ(Y, D)),
            Y.presheaf.map (homOfLE h₁).op (Y.presheaf.map (homOfLE h₂).op s) =
              Y.presheaf.map (homOfLE (h₁.trans h₂)).op s := fun h₁ h₂ s => by
          rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
        have hle : C 1 ⊓ (C i ⊓ C j) ≤ C 1 ⊓ C i ⊓ C j :=
          le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
            (inf_le_right.trans inf_le_right)
        have hc := congrArg (Y.presheaf.map (homOfLE hle).op) (hJ_coc 1 i j)
        rw [map_mul, hmap, hmap, hmap] at hc
        exact hc⟩
    have hval : ((q.val.app (op (C 1))).hom s₁).run hp1 = 1 := by
      change evP (Y.presheaf.germ (C 1 ⊓ C 1) p ⟨hp1, hp1⟩ (J 1 1)) = 1
      rw [hJ11, map_one, map_one]
    have hzero : ((q.val.app (op (C 1))).hom s₁).run hp1 = 0 := by rw [hq0]; rfl
    exact one_ne_zero (hval.symm.trans hzero)
  -- `counit.app ω ≫ q = 0` via adjunction transpose `(pushforward π).map q = 0`
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  let ε : (Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj ω) ⟶ ω :=
    adj.counit.app ω
  have hpush_zero : (Scheme.Modules.pushforward π).map q = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    rw [Scheme.Modules.pushforward_map_app]
    have hqU : q.val.app (op (π ⁻¹ᵁ U)) = 0 := by
      ext (g : GluedSec Y C J (π ⁻¹ᵁ U)) : 2
      exact congrArg SkySec.mk (funext fun (hp : p ∈ π ⁻¹ᵁ U) => hvanish U hp g)
    change AddCommGrpCat.ofHom (q.val.app (op (π ⁻¹ᵁ U))).hom.toAddMonoidHom = 0
    rw [hqU]; ext g; rfl
  have hεq : ε ≫ q = 0 := by
    apply (adj.homEquiv ((Scheme.Modules.pushforward π).obj ω) 𝒬).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero,
      Functor.map_comp, ← Category.assoc, adj.right_triangle_components, Category.id_comp,
      hpush_zero]
  -- If `pushPullSubobject π ω = ⊤`, then `ε` is epi, forcing `q = 0`!
  intro htop
  have hiso_arrow : IsIso (Limits.imageSubobject ε).arrow := by
    change IsIso (pushPullSubobject π ω).arrow
    rw [htop]
    infer_instance
  have hepi_ε : Epi ε := by
    rw [← Limits.imageSubobject_arrow_comp ε]
    exact epi_comp _ _
  exact hq_ne ((cancel_epi ε).mp (by rw [hεq, Limits.comp_zero]))

-- ============================================================================
-- Part A: The singular surface `X = Spec ℂ[u, v]^{μ_8}` (type `1/8(1, 3)`)
-- ============================================================================

noncomputable abbrev schemeX : Scheme.{0} :=
  Spec (CommRingCat.of BaseRing)

noncomputable def pX : schemeX ⟶ complexBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ BaseRing))

noncomputable def openU0 : schemeX.Opens :=
  PrimeSpectrum.basicOpen m0R

noncomputable def openU3 : schemeX.Opens :=
  PrimeSpectrum.basicOpen m3R

noncomputable def pt0X : schemeX :=
  ⟨pt0Ideal, instIsPrimePt0Ideal⟩

lemma m0R_ne_zero : m0R ≠ 0 := fun h =>
  pow_ne_zero 8 (MvPolynomial.X_ne_zero (R := ℂ) 0) (congrArg Subtype.val h)

lemma m3R_ne_zero : m3R ≠ 0 := fun h =>
  pow_ne_zero 8 (MvPolynomial.X_ne_zero (R := ℂ) 1) (congrArg Subtype.val h)

lemma isStandardSmooth2_poly2 :
    Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Poly2 := by
  let G : Algebra.Generators ℂ Poly2 (Fin 2) :=
    { val := MvPolynomial.X
      σ' := id
      aeval_val_σ' := fun p => by simp }
  have hker : G.ker = ⊥ := by
    ext p
    change MvPolynomial.aeval MvPolynomial.X p = 0 ↔ p ∈ (⊥ : Ideal Poly2)
    simp
  let P : Algebra.SubmersivePresentation ℂ Poly2 (Fin 2) Empty :=
    { toGenerators := G
      relation := Empty.elim
      span_range_relation_eq_ker := by simp [hker]
      map := Empty.elim
      map_inj := fun a => a.elim
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
        simp }
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

lemma isStandardSmooth2_locPolyU :
    Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ LocPolyU := by
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Poly2 := isStandardSmooth2_poly2
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 Poly2 LocPolyU :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := LocPolyU) pU
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 2) (m := 0) ℂ Poly2 LocPolyU

lemma smooth2_of_affine_std {Z : Scheme.{0}} (pZ : Z ⟶ complexBase)
    (hcov : ∀ z : Z, ∃ (V : Z.Opens) (_ : IsAffineOpen V) (_ : z ∈ V),
      @Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(Z, V) _ _
        (sectionComplexHom pZ V).toAlgebra) :
    SmoothOfRelativeDimension 2 pZ where
  exists_isStandardSmoothOfRelativeDimension z := by
    obtain ⟨V, hVA, hzV, hStd⟩ := hcov z
    refine ⟨⊤, isAffineOpen_top complexBase, V, hVA, hzV, fun _ _ => trivial, ?_⟩
    have heq : (pZ.appLE ⊤ V (fun _ _ => trivial)).hom =
        (sectionComplexHom pZ V).comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom := by
      ext r
      change (pZ.appLE ⊤ V (fun _ _ => trivial)).hom r =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ pZ.appTop ≫
          Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom r
      rw [Iso.hom_inv_id_assoc]
      rfl
    rw [heq]
    let _ : Algebra ℂ Γ(Z, V) := (sectionComplexHom pZ V).toAlgebra
    let eC : ℂ ≃+* Γ(complexBase, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
    let _ : Algebra Γ(complexBase, ⊤) ℂ := eC.symm.toRingHom.toAlgebra
    let _ : Algebra Γ(complexBase, ⊤) Γ(Z, V) :=
      ((sectionComplexHom pZ V).comp eC.symm.toRingHom).toAlgebra
    have _ : IsScalarTower Γ(complexBase, ⊤) ℂ Γ(Z, V) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(complexBase, ⊤) ℂ :=
      Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective eC.symm.bijective
    change Algebra.IsStandardSmoothOfRelativeDimension 2 Γ(complexBase, ⊤) Γ(Z, V)
    simpa using
      Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 0) (m := 2)
        (↑Γ(complexBase, ⊤)) ℂ (↑Γ(Z, V))

noncomputable def section_algEquiv_of_isLocalization_away {r : BaseRing} {A : Type} [CommRing A]
    (cA : ℂ →+* A) (φ : BaseRing →+* A) (hφ : φ.comp (algebraMap ℂ BaseRing) = cA)
    (hLoc : @IsLocalization.Away BaseRing _ r A _ φ.toAlgebra) :
    @AlgEquiv ℂ (Localization.Away r) A _ _ _ _ cA.toAlgebra := by
  let _ : Algebra ℂ A := cA.toAlgebra
  let _ : Algebra BaseRing A := φ.toAlgebra
  have _ : IsScalarTower ℂ BaseRing A := IsScalarTower.of_algebraMap_eq' hφ.symm
  let re : Localization.Away r ≃+* A :=
    (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) A).toRingEquiv
  refine AlgEquiv.ofRingEquiv (f := re) fun c => ?_
  change (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) A)
      (algebraMap BaseRing (Localization.Away r) (algebraMap ℂ BaseRing c)) = cA c
  rw [AlgEquiv.commutes]
  exact DFunLike.congr_fun hφ c

noncomputable def openDX (r : BaseRing) : schemeX.Opens :=
  PrimeSpectrum.basicOpen r

lemma basicOpen_X_eq (r : BaseRing) :
    openDX r = schemeX.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom r) :=
  (basicOpen_eq_of_affine (R := CommRingCat.of BaseRing) r).symm

lemma isAffineOpen_X_basicOpen (r : BaseRing) : IsAffineOpen (openDX r) := by
  rw [basicOpen_X_eq r]
  exact (isAffineOpen_top schemeX).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom r)

lemma sectionComplexHom_schemeX_basicOpen (r : BaseRing) :
    ((schemeX.presheaf.map (homOfLE (le_top : openDX r ≤ ⊤)).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom).comp (algebraMap ℂ BaseRing) =
    sectionComplexHom pX (openDX r) := by
  ext c
  rw [← sectionComplexHom_map pX (le_top : openDX r ≤ ⊤)]
  change (schemeX.presheaf.map (homOfLE (le_top : openDX r ≤ ⊤)).op).hom
      ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom (algebraMap ℂ BaseRing c)) =
    (schemeX.presheaf.map (homOfLE (le_top : openDX r ≤ ⊤)).op).hom (sectionComplexHom pX ⊤ c)
  congr 1
  exact (DFunLike.congr_fun (sectionComplexHom_spec (A := BaseRing)) c).symm

lemma isLocalization_schemeX_basicOpen (r : BaseRing) :
    @IsLocalization.Away BaseRing _ r Γ(schemeX, openDX r) _
      ((schemeX.presheaf.map (homOfLE (le_top : openDX r ≤ ⊤)).op).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom).toAlgebra := by
  let U : schemeX.Opens := openDX r
  let htop : IsAffineOpen (⊤ : schemeX.Opens) := isAffineOpen_top schemeX
  let eTop : BaseRing ≃+* Γ(schemeX, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).symm.commRingCatIsoToRingEquiv
  have hL : @IsLocalization.Away Γ(schemeX, ⊤) _ (eTop r) Γ(schemeX, U) _
      (schemeX.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra :=
    htop.isLocalization_of_eq_basicOpen (eTop r) (homOfLE le_top) (basicOpen_X_eq r)
  let _ : Algebra Γ(schemeX, ⊤) Γ(schemeX, U) :=
    (schemeX.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
  let _ : Algebra BaseRing Γ(schemeX, U) :=
    ((schemeX.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp eTop.toRingHom).toAlgebra
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, k, rfl⟩
    have hu : IsUnit (algebraMap Γ(schemeX, ⊤) Γ(schemeX, U) (eTop (r ^ k))) := by
      rw [map_pow]; exact IsLocalization.map_units Γ(schemeX, U)
        (⟨eTop r ^ k, k, rfl⟩ : Submonoid.powers (eTop r))
    exact hu
  · intro z
    obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (eTop r)) z
    refine ⟨⟨eTop.symm x, ⟨r ^ k, k, rfl⟩⟩, ?_⟩
    change z * algebraMap Γ(schemeX, ⊤) Γ(schemeX, U) (eTop (r ^ k)) =
      algebraMap Γ(schemeX, ⊤) Γ(schemeX, U) (eTop (eTop.symm x))
    rw [map_pow, eTop.apply_symm_apply]; exact hx
  · intro x y hxy
    have hxy' : algebraMap Γ(schemeX, ⊤) Γ(schemeX, U) (eTop x) =
        algebraMap Γ(schemeX, ⊤) Γ(schemeX, U) (eTop y) := hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (eTop r)) Γ(schemeX, U)).mp hxy'
    refine ⟨⟨r ^ k, k, rfl⟩, eTop.injective ?_⟩
    simpa [map_mul, map_pow] using hk

noncomputable def gammaU0Equiv :
    @AlgEquiv ℂ (Localization.Away m0R) Γ(schemeX, openU0) _ _ _ _
      (sectionComplexHom pX openU0).toAlgebra :=
  section_algEquiv_of_isLocalization_away (sectionComplexHom pX openU0) _
    (sectionComplexHom_schemeX_basicOpen m0R) (isLocalization_schemeX_basicOpen m0R)

noncomputable def gammaU3Equiv :
    @AlgEquiv ℂ (Localization.Away m3R) Γ(schemeX, openU3) _ _ _ _
      (sectionComplexHom pX openU3).toAlgebra :=
  section_algEquiv_of_isLocalization_away (sectionComplexHom pX openU3) _
    (sectionComplexHom_schemeX_basicOpen m3R) (isLocalization_schemeX_basicOpen m3R)

lemma smooth2_openU0 : SmoothOfRelativeDimension 2 (openU0.ι ≫ pX) := by
  have _ : IsAffine openU0.toScheme := isAffineOpen_X_basicOpen m0R
  refine smooth2_of_affine_std (openU0.ι ≫ pX) fun _ => ?_
  refine ⟨⊤, isAffineOpen_top openU0.toScheme, trivial, ?_⟩
  let eTop : Γ(schemeX, openU0) ≃+* Γ(openU0.toScheme, ⊤) :=
    openU0.topIso.symm.commRingCatIsoToRingEquiv
  let _ : Algebra ℂ Γ(schemeX, openU0) := (sectionComplexHom pX openU0).toAlgebra
  let _ : Algebra ℂ Γ(openU0.toScheme, ⊤) := (sectionComplexHom (openU0.ι ≫ pX) ⊤).toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ LocPolyU :=
    isStandardSmooth2_locPolyU
  have hle : (⊤ : openU0.toScheme.Opens) ≤ openU0.ι ⁻¹ᵁ openU0 := fun x _ => x.2
  have heTop : ∀ c : ℂ, eTop (sectionComplexHom pX openU0 c) =
      sectionComplexHom (openU0.ι ≫ pX) ⊤ c := fun c => by
    have h1 := DFunLike.congr_fun
      (sectionComplexHom_appLE pX (openU0.ι ≫ pX) openU0.ι rfl hle) c
    rw [← h1]
    change openU0.topIso.inv.hom _ = (openU0.ι.appLE openU0 ⊤ hle).hom _
    have happ : openU0.topIso.inv = openU0.ι.appLE openU0 ⊤ hle := by
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
    exact congrArg (fun (g : Γ(schemeX, openU0) ⟶ Γ(openU0.toScheme, ⊤)) =>
      g.hom (sectionComplexHom pX openU0 c)) happ
  let e1 : LocPolyU ≃ₐ[ℂ] Γ(openU0.toScheme, ⊤) :=
    (locM0Equiv.symm.trans gammaU0Equiv).trans (AlgEquiv.ofRingEquiv (f := eTop) heTop)
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 2) e1

lemma smooth2_openU3 : SmoothOfRelativeDimension 2 (openU3.ι ≫ pX) := by
  have _ : IsAffine openU3.toScheme := isAffineOpen_X_basicOpen m3R
  refine smooth2_of_affine_std (openU3.ι ≫ pX) fun _ => ?_
  refine ⟨⊤, isAffineOpen_top openU3.toScheme, trivial, ?_⟩
  let eTop : Γ(schemeX, openU3) ≃+* Γ(openU3.toScheme, ⊤) :=
    openU3.topIso.symm.commRingCatIsoToRingEquiv
  let _ : Algebra ℂ Γ(schemeX, openU3) := (sectionComplexHom pX openU3).toAlgebra
  let _ : Algebra ℂ Γ(openU3.toScheme, ⊤) := (sectionComplexHom (openU3.ι ≫ pX) ⊤).toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ LocPolyU :=
    isStandardSmooth2_locPolyU
  have hle : (⊤ : openU3.toScheme.Opens) ≤ openU3.ι ⁻¹ᵁ openU3 := fun x _ => x.2
  have heTop : ∀ c : ℂ, eTop (sectionComplexHom pX openU3 c) =
      sectionComplexHom (openU3.ι ≫ pX) ⊤ c := fun c => by
    have h1 := DFunLike.congr_fun
      (sectionComplexHom_appLE pX (openU3.ι ≫ pX) openU3.ι rfl hle) c
    rw [← h1]
    change openU3.topIso.inv.hom _ = (openU3.ι.appLE openU3 ⊤ hle).hom _
    have happ : openU3.topIso.inv = openU3.ι.appLE openU3 ⊤ hle := by
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
    exact congrArg (fun (g : Γ(schemeX, openU3) ⟶ Γ(openU3.toScheme, ⊤)) =>
      g.hom (sectionComplexHom pX openU3 c)) happ
  let e1 : LocPolyU ≃ₐ[ℂ] Γ(openU3.toScheme, ⊤) :=
    (locM3Equiv.symm.trans gammaU3Equiv).trans (AlgEquiv.ofRingEquiv (f := eTop) heTop)
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 2) e1

lemma openU0_nonempty : (openU0 : Set schemeX).Nonempty :=
  ⟨⟨⊥, Ideal.isPrime_bot⟩, by
    change m0R ∉ (⊥ : Ideal BaseRing)
    rw [Ideal.mem_bot]
    exact m0R_ne_zero⟩

lemma isNormalComplexVariety_X : IsNormalComplexVariety 2 schemeX pX := by
  have hInt : IsIntegral schemeX :=
    (affine_isIntegral_iff (CommRingCat.of BaseRing)).mpr inferInstance
  have hLFT : LocallyOfFiniteType pX := by
    unfold pX
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr instFiniteTypeBaseRing
  have hQC : QuasiCompact pX := inferInstance
  have hSep : IsSeparated pX := by unfold pX; infer_instance
  have hNorm : ∀ x : schemeX, IsIntegrallyClosed (schemeX.presheaf.stalk x) := fun x => by
    have _ : x.asIdeal.IsPrime := x.isPrime
    let _ : Algebra BaseRing (schemeX.presheaf.stalk x) :=
      (StructureSheaf.toStalk BaseRing x).hom.toAlgebra
    have _ : IsLocalization.AtPrime (schemeX.presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk BaseRing x
    have hle : x.asIdeal.primeCompl ≤ nonZeroDivisors BaseRing := fun s hs =>
      mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ x.asIdeal.zero_mem)
    exact isIntegrallyClosed_of_isLocalization (R := BaseRing) (S := schemeX.presheaf.stalk x)
      x.asIdeal.primeCompl hle
  exact ⟨hInt, hLFT, hQC, hSep, hNorm, openU0, openU0_nonempty, smooth2_openU0⟩

lemma smoothOpen_le_U0_sup_U3 (U : schemeX.Opens)
    (hU : SmoothOfRelativeDimension 2 (U.ι ≫ pX)) : U ≤ openU0 ⊔ openU3 := by
  intro x hxU
  by_contra hx
  have h0 : m0R ∈ x.asIdeal := by
    by_contra hm0; exact hx (Or.inl hm0)
  have h3 : m3R ∈ x.asIdeal := by
    by_contra hm3; exact hx (Or.inr hm3)
  have _ : x.asIdeal.IsPrime := x.isPrime
  have hxpt : x = pt0X := PrimeSpectrum.ext (eq_pt0Ideal_of_m0_m3_mem h0 h3)
  subst hxpt
  obtain ⟨V, hVA, hptV, ⟨bV⟩⟩ :=
    @exists_affine_kaehler_basis_of_smooth2 U.toScheme (U.ι ≫ pX) hU ⟨pt0X, hxU⟩
  let W : schemeX.Opens := U.ι ''ᵁ V
  have hWA : IsAffineOpen W := hVA.image_of_isOpenImmersion U.ι
  have hptW : pt0X ∈ W := ⟨⟨pt0X, hxU⟩, hptV, rfl⟩
  let eVW : Γ(schemeX, W) ≃+* Γ(U.toScheme, V) :=
    (U.ι.appIso V).commRingCatIsoToRingEquiv
  let cV := sectionComplexHom (U.ι ≫ pX) V
  let cW := sectionComplexHom pX W
  let cS := stalkComplexHom pX pt0X
  have heVW : eVW.toRingHom.comp cW = cV := by
    ext c
    have h1 := DFunLike.congr_fun
      (sectionComplexHom_appLE pX (U.ι ≫ pX) U.ι rfl (le_of_eq (U.ι.preimage_image_eq V).symm)) c
    rw [← h1]
    change (U.ι.appIso V).hom.hom (cW c) = (U.ι.appLE W V _).hom (cW c)
    rw [Scheme.Hom.appIso_hom']
  let φ : Γ(U.toScheme, V) →+* schemeX.presheaf.stalk pt0X :=
    (schemeX.presheaf.germ W pt0X hptW).hom.comp eVW.symm.toRingHom
  have hφ : φ.comp cV = cS := by
    ext c
    change (schemeX.presheaf.germ W pt0X hptW).hom (eVW.symm (cV c)) = cS c
    have hc : eVW.symm (cV c) = cW c :=
      eVW.injective (by simpa using (DFunLike.congr_fun heVW c).symm)
    rw [hc]
    exact DFunLike.congr_fun (sectionComplexHom_germ pX W pt0X hptW) c
  let pW : Ideal Γ(schemeX, W) := hWA.primeIdealOf ⟨pt0X, hptW⟩
  let pV : Ideal Γ(U.toScheme, V) := Ideal.map eVW.toRingHom pW
  have _ : pV.IsPrime := Ideal.map_isPrime_of_equiv eVW
  let _ : Algebra Γ(schemeX, W) (schemeX.presheaf.stalk pt0X) :=
    (schemeX.presheaf.germ W pt0X hptW).hom.toAlgebra
  have hLocW : IsLocalization pW.primeCompl (schemeX.presheaf.stalk pt0X) :=
    hWA.isLocalization_stalk ⟨pt0X, hptW⟩
  have hLocV : @IsLocalization Γ(U.toScheme, V) _ pV.primeCompl
      (schemeX.presheaf.stalk pt0X) _ φ.toAlgebra := by
    let _ : Algebra Γ(U.toScheme, V) (schemeX.presheaf.stalk pt0X) := φ.toAlgebra
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨s, hs⟩
      have hs' : eVW.symm s ∈ pW.primeCompl := fun hm =>
        hs (by
          have := Ideal.mem_map_of_mem eVW.toRingHom hm
          rwa [show eVW.toRingHom (eVW.symm s) = s from eVW.apply_symm_apply s] at this)
      exact IsLocalization.map_units (schemeX.presheaf.stalk pt0X) (⟨eVW.symm s, hs'⟩
        : pW.primeCompl)
    · intro z
      obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj pW.primeCompl z
      have hs' : eVW s.1 ∈ pV.primeCompl := fun hm => by
        obtain ⟨t, ht, hts⟩ := (Ideal.mem_map_iff_of_surjective eVW.toRingHom eVW.surjective).mp hm
        exact s.2 (eVW.injective hts ▸ ht)
      refine ⟨⟨eVW a, ⟨eVW s.1, hs'⟩⟩, ?_⟩
      change z * (schemeX.presheaf.germ W pt0X hptW).hom (eVW.symm (eVW s.1)) =
        (schemeX.presheaf.germ W pt0X hptW).hom (eVW.symm (eVW a))
      rw [eVW.symm_apply_apply, eVW.symm_apply_apply]
      exact hz
    · intro a₁ a₂ ha
      have ha' : (schemeX.presheaf.germ W pt0X hptW).hom (eVW.symm a₁) =
          (schemeX.presheaf.germ W pt0X hptW).hom (eVW.symm a₂) := ha
      obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := pW.primeCompl) ha'
      have hs' : eVW s.1 ∈ pV.primeCompl := fun hm => by
        obtain ⟨t, ht, hts⟩ := (Ideal.mem_map_iff_of_surjective eVW.toRingHom eVW.surjective).mp hm
        exact s.2 (eVW.injective hts ▸ ht)
      exact ⟨⟨eVW s.1, hs'⟩, eVW.symm.injective (by simpa [map_mul] using hs)⟩
  let bS := basisKaehlerOfLocalization cV cS φ hφ pV.primeCompl hLocV bV
  let _ : Algebra BaseRing (schemeX.presheaf.stalk pt0X) :=
    (StructureSheaf.toStalk BaseRing pt0X).hom.toAlgebra
  have _ : IsLocalization.AtPrime (schemeX.presheaf.stalk pt0X) pt0Ideal :=
    StructureSheaf.IsLocalization.to_stalk BaseRing pt0X
  have hst : (algebraMap BaseRing (schemeX.presheaf.stalk pt0X)).comp (algebraMap ℂ BaseRing) =
      cS := by
    ext c
    change (schemeX.presheaf.germ ⊤ pt0X trivial).hom
        ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom (algebraMap ℂ BaseRing c)) =
      (schemeX.presheaf.germ ⊤ pt0X trivial).hom (sectionComplexHom pX ⊤ c)
    congr 1
    exact (DFunLike.congr_fun (sectionComplexHom_spec (A := BaseRing)) c).symm
  let _ : Algebra ℂ (schemeX.presheaf.stalk pt0X) := cS.toAlgebra
  have _ : IsScalarTower ℂ BaseRing (schemeX.presheaf.stalk pt0X) :=
    IsScalarTower.of_algebraMap_eq' hst.symm
  exact not_rank2_kaehler_at_pt0 (schemeX.presheaf.stalk pt0X) bS

-- ============================================================================
-- Part B: Laurent torus differentials & global 2-pluricanonical generator
-- ============================================================================

noncomputable abbrev cLuv : ℂ →+* LaurentUV :=
  algebraMap ℂ LaurentUV

noncomputable def laurentOmega : DForms 2 LaurentUV cLuv :=
  wedge2 cLuv (kD cLuv (unitULuv : LaurentUV)) (kD cLuv (unitVLuv : LaurentUV))

noncomputable def laurentEta : PluriForms 2 2 LaurentUV cLuv :=
  tensorPowElem 2 laurentOmega

lemma poly2_omega_isGen :
    IsFreeRankOneGenerator Poly2
      (wedge2 (algebraMap ℂ Poly2) (kD (algebraMap ℂ Poly2) pU) (kD (algebraMap ℂ Poly2) pV)) := by
  let e : @AlgEquiv ℂ Poly2 Poly2 _ _ _ _ (algebraMap ℂ Poly2).toAlgebra :=
    @AlgEquiv.ofRingEquiv ℂ Poly2 Poly2 _ _ _ _ (algebraMap ℂ Poly2).toAlgebra
      (RingEquiv.refl Poly2) fun _ => rfl
  exact (alg_kaehler_basis_of_equiv (algebraMap ℂ Poly2) e).2.1

lemma kD_unit_zpow (u : LaurentUVˣ) (n : ℤ) :
    let _ : Algebra ℂ LaurentUV := cLuv.toAlgebra
    kD cLuv ((u ^ n : LaurentUVˣ) : LaurentUV) =
      (cLuv (n : ℂ) * ((u ^ (n - 1) : LaurentUVˣ) : LaurentUV)) • kD cLuv (u : LaurentUV) := by
  let _ : Algebra ℂ LaurentUV := cLuv.toAlgebra
  have hleib : ∀ x y : LaurentUV, kD cLuv (x * y) = x • kD cLuv y + y • kD cLuv x :=
    Derivation.leibniz (KaehlerDifferential.D ℂ LaurentUV)
  have hone : kD cLuv (1 : LaurentUV) = 0 :=
    Derivation.map_one_eq_zero (KaehlerDifferential.D ℂ LaurentUV)
  have hnat : ∀ k : ℕ, kD cLuv ((u ^ (k : ℤ) : LaurentUVˣ) : LaurentUV) =
      (cLuv (k : ℂ) * ((u ^ ((k : ℤ) - 1) : LaurentUVˣ) : LaurentUV)) •
        kD cLuv (u : LaurentUV) := fun k => by
    induction k with
    | zero => simpa using hone
    | succ k ih =>
      have hmul : ((u ^ ((k + 1 : ℕ) : ℤ) : LaurentUVˣ) : LaurentUV) =
          ((u ^ (k : ℤ) : LaurentUVˣ) : LaurentUV) * (u : LaurentUV) := by
        rw [Nat.cast_succ, zpow_add_one, Units.val_mul]
      rw [hmul, hleib, ih, smul_smul, ← add_smul]
      congr 1
      have hpow : (u : LaurentUV) * ((u ^ ((k : ℤ) - 1) : LaurentUVˣ) : LaurentUV) =
          ((u ^ (k : ℤ) : LaurentUVˣ) : LaurentUV) := by
        rw [mul_comm, ← Units.val_mul, ← zpow_add_one, sub_add_cancel]
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, Nat.cast_succ, map_add, map_one]
      calc ((u ^ (k : ℤ) : LaurentUVˣ) : LaurentUV) +
            (u : LaurentUV) * (cLuv (k : ℂ) * ((u ^ ((k : ℤ) - 1) : LaurentUVˣ) : LaurentUV))
          = ((u ^ (k : ℤ) : LaurentUVˣ) : LaurentUV) + cLuv (k : ℂ) *
            ((u : LaurentUV) * ((u ^ ((k : ℤ) - 1) : LaurentUVˣ) : LaurentUV)) := by ring
        _ = (cLuv (k : ℂ) + 1) * ((u ^ (k : ℤ) : LaurentUVˣ) : LaurentUV) := by rw [hpow]; ring
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [Int.negSucc_eq]
    set m : ℕ := k + 1
    have h1 : ((u ^ (m : ℤ) : LaurentUVˣ) : LaurentUV) *
        ((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have hd := congrArg (kD cLuv) h1
    rw [hleib, hone] at hd
    have heq : kD cLuv ((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) =
        (-(((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) *
            ((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV))) •
          kD cLuv ((u ^ (m : ℤ) : LaurentUVˣ) : LaurentUV) := by
      have h2 := congrArg (((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) • ·)
        (eq_neg_of_add_eq_zero_left hd)
      rw [smul_smul, mul_comm _ ((u ^ (m : ℤ) : LaurentUVˣ) : LaurentUV), h1, one_smul,
        smul_neg, smul_smul, ← neg_smul] at h2
      exact h2
    change kD cLuv ((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) = _
    rw [heq, hnat m, smul_smul, neg_mul]
    congr 1
    have hpow : ((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) *
        (((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) *
          ((u ^ ((m : ℤ) - 1) : LaurentUVˣ) : LaurentUV)) =
        ((u ^ (-(m : ℤ) - 1) : LaurentUVˣ) : LaurentUV) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2; omega
    rw [Int.cast_neg, map_neg, neg_mul]
    congr 1
    calc ((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) *
          ((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) *
            (cLuv (m : ℂ) * ((u ^ ((m : ℤ) - 1) : LaurentUVˣ) : LaurentUV))
        = cLuv (m : ℂ) * (((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) *
            (((u ^ (-(m : ℤ)) : LaurentUVˣ) : LaurentUV) *
              ((u ^ ((m : ℤ) - 1) : LaurentUVˣ) : LaurentUV))) := by ring
      _ = cLuv (m : ℂ) * ((u ^ (-(m : ℤ) - 1) : LaurentUVˣ) : LaurentUV) := by rw [hpow]

lemma kD_monZ (a b : ℤ) :
    let _ : Algebra ℂ LaurentUV := cLuv.toAlgebra
    kD cLuv (monZ a b) =
      (cLuv (a : ℂ) * monZ (a - 1) b) • kD cLuv (unitULuv : LaurentUV) +
      (cLuv (b : ℂ) * monZ a (b - 1)) • kD cLuv (unitVLuv : LaurentUV) := by
  let _ : Algebra ℂ LaurentUV := cLuv.toAlgebra
  have h := Derivation.leibniz (KaehlerDifferential.D ℂ LaurentUV)
    ((unitULuv ^ a : LaurentUVˣ) : LaurentUV) ((unitVLuv ^ b : LaurentUVˣ) : LaurentUV)
  change kD cLuv (monZ a b) =
    ((unitULuv ^ a : LaurentUVˣ) : LaurentUV) • kD cLuv ((unitVLuv ^ b : LaurentUVˣ) : LaurentUV) +
    ((unitVLuv ^ b : LaurentUVˣ) : LaurentUV) • kD cLuv ((unitULuv ^ a : LaurentUVˣ)
      : LaurentUV) at h
  rw [h, kD_unit_zpow unitULuv a, kD_unit_zpow unitVLuv b, smul_smul, smul_smul, add_comm]
  congr 2 <;> simp [monZ] <;> ring

lemma wedge2_kD_monZ (a b c d : ℤ) :
    wedge2 cLuv (kD cLuv (monZ a b)) (kD cLuv (monZ c d)) =
      (cLuv ((a * d - b * c : ℤ) : ℂ) * monZ (a + c - 1) (b + d - 1)) • laurentOmega := by
  let _ : Algebra ℂ LaurentUV := cLuv.toAlgebra
  rw [kD_monZ a b, kD_monZ c d, wedge2_linear_comb]
  change _ = _ • laurentOmega
  congr 1
  have h1 : monZ (a - 1) b * monZ c (d - 1) = monZ (a + c - 1) (b + d - 1) := by
    rw [← monZ_add]; congr 1 <;> omega
  have h2 : monZ a (b - 1) * monZ (c - 1) d = monZ (a + c - 1) (b + d - 1) := by
    rw [← monZ_add]; congr 1 <;> omega
  have hcast : cLuv ((a * d - b * c : ℤ) : ℂ) =
      cLuv (a : ℂ) * cLuv (d : ℂ) - cLuv (b : ℂ) * cLuv (c : ℂ) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, map_sub, map_mul, map_mul]
  rw [hcast]
  calc cLuv (a : ℂ) * monZ (a - 1) b * (cLuv (d : ℂ) * monZ c (d - 1)) -
        cLuv (b : ℂ) * monZ a (b - 1) * (cLuv (c : ℂ) * monZ (c - 1) d)
      = cLuv (a : ℂ) * cLuv (d : ℂ) * (monZ (a - 1) b * monZ c (d - 1)) -
        cLuv (b : ℂ) * cLuv (c : ℂ) * (monZ a (b - 1) * monZ (c - 1) d) := by ring
    _ = (cLuv (a : ℂ) * cLuv (d : ℂ) - cLuv (b : ℂ) * cLuv (c : ℂ)) *
        monZ (a + c - 1) (b + d - 1) := by rw [h1, h2]; ring

lemma monZ_isUnit (a b : ℤ) : IsUnit (monZ a b) :=
  ((unitULuv ^ a).isUnit).mul ((unitVLuv ^ b).isUnit)

lemma poly2_to_laurent_injective : Function.Injective (algebraMap Poly2 LaurentUV) :=
  IsLocalization.injective LaurentUV
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr pUV_ne_zero))

noncomputable def baseToLuv : BaseRing →ₐ[ℂ] LaurentUV :=
  (IsScalarTower.toAlgHom ℂ Poly2 LaurentUV).comp baseSubalg.val

lemma baseToLuv_m0_eq : baseToLuv m0R = monZ 8 0 := by
  simpa [baseToLuv, m0R, genR, rawGen] using (monZ_nat 8 0).symm

lemma baseToLuv_m1_eq : baseToLuv m1R = monZ 5 1 := by
  simpa [baseToLuv, m1R, genR, rawGen] using (monZ_nat 5 1).symm

lemma baseToLuv_m2_eq : baseToLuv m2R = monZ 1 5 := by
  simpa [baseToLuv, m2R, genR, rawGen] using (monZ_nat 1 5).symm

lemma baseToLuv_m3_eq : baseToLuv m3R = monZ 0 8 := by
  simpa [baseToLuv, m3R, genR, rawGen] using (monZ_nat 0 8).symm

lemma baseToLuv_m0_isUnit : IsUnit (baseToLuv m0R) :=
  baseToLuv_m0_eq ▸ monZ_isUnit 8 0

lemma baseToLuv_m3_isUnit : IsUnit (baseToLuv m3R) :=
  baseToLuv_m3_eq ▸ monZ_isUnit 0 8

noncomputable def locM0ToLuv : Localization.Away m0R →+* LaurentUV :=
  IsLocalization.Away.lift m0R (g := baseToLuv.toRingHom) baseToLuv_m0_isUnit

noncomputable def locM3ToLuv : Localization.Away m3R →+* LaurentUV :=
  IsLocalization.Away.lift m3R (g := baseToLuv.toRingHom) baseToLuv_m3_isUnit

lemma baseToLuv_m03_isUnit : IsUnit (baseToLuv (m0R * m3R)) := by
  rw [map_mul]; exact baseToLuv_m0_isUnit.mul baseToLuv_m3_isUnit

noncomputable def locM03ToLuv : Localization.Away (m0R * m3R) →+* LaurentUV :=
  IsLocalization.Away.lift (m0R * m3R) (g := baseToLuv.toRingHom) baseToLuv_m03_isUnit

noncomputable def cLoc0 : ℂ →+* Localization.Away m0R :=
  (algebraMap BaseRing (Localization.Away m0R)).comp (algebraMap ℂ BaseRing)

noncomputable def cLoc3 : ℂ →+* Localization.Away m3R :=
  (algebraMap BaseRing (Localization.Away m3R)).comp (algebraMap ℂ BaseRing)

noncomputable def cLoc03 : ℂ →+* Localization.Away (m0R * m3R) :=
  (algebraMap BaseRing (Localization.Away (m0R * m3R))).comp (algebraMap ℂ BaseRing)

lemma locM0ToLuv_of (r : BaseRing) :
    locM0ToLuv (algebraMap BaseRing (Localization.Away m0R) r) = baseToLuv r :=
  IsLocalization.Away.lift_eq m0R baseToLuv_m0_isUnit r

lemma locM3ToLuv_of (r : BaseRing) :
    locM3ToLuv (algebraMap BaseRing (Localization.Away m3R) r) = baseToLuv r :=
  IsLocalization.Away.lift_eq m3R baseToLuv_m3_isUnit r

lemma locM03ToLuv_of (r : BaseRing) :
    locM03ToLuv (algebraMap BaseRing (Localization.Away (m0R * m3R)) r) = baseToLuv r :=
  IsLocalization.Away.lift_eq (m0R * m3R) baseToLuv_m03_isUnit r

lemma locM0ToLuv_comp : locM0ToLuv.comp cLoc0 = cLuv := by
  ext c; exact (locM0ToLuv_of (algebraMap ℂ BaseRing c)).trans (baseToLuv.commutes c)

lemma locM3ToLuv_comp : locM3ToLuv.comp cLoc3 = cLuv := by
  ext c; exact (locM3ToLuv_of (algebraMap ℂ BaseRing c)).trans (baseToLuv.commutes c)

lemma locM03ToLuv_comp : locM03ToLuv.comp cLoc03 = cLuv := by
  ext c; exact (locM03ToLuv_of (algebraMap ℂ BaseRing c)).trans (baseToLuv.commutes c)

lemma locM03ToLuv_injective : Function.Injective locM03ToLuv := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.surj (Submonoid.powers (m0R * m3R)) z
  have hmul := congrArg locM03ToLuv hzs
  rw [map_mul, hz, zero_mul, locM03ToLuv_of] at hmul
  have hr : r = 0 := Subtype.ext (poly2_to_laurent_injective (by simpa [baseToLuv] using hmul.symm))
  apply (IsLocalization.map_units (Localization.Away (m0R * m3R)) s).mul_right_cancel
  rw [hzs, hr, map_zero, zero_mul]

noncomputable def omega0Loc :
    DForms 2 (Localization.Away m0R) (cLoc0) :=
  wedge2 (cLoc0)
    (kD (cLoc0) (algebraMap BaseRing _ m0R))
    (kD (cLoc0)
      (algebraMap BaseRing _ m1R * IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R))

noncomputable def sigma0Loc :
    PluriForms 2 2 (Localization.Away m0R) (cLoc0) :=
  (cLoc0 (64 : ℂ)⁻¹ *
      IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R) •
    tensorPowElem 2 omega0Loc

noncomputable def omega3Loc :
    DForms 2 (Localization.Away m3R) (cLoc3) :=
  wedge2 (cLoc3)
    (kD (cLoc3) (algebraMap BaseRing _ m3R))
    (kD (cLoc3)
      (algebraMap BaseRing _ m2R * IsLocalization.Away.invSelf (S := Localization.Away m3R) m3R))

noncomputable def sigma3Loc :
    PluriForms 2 2 (Localization.Away m3R) (cLoc3) :=
  (cLoc3 (64 : ℂ)⁻¹ *
      IsLocalization.Away.invSelf (S := Localization.Away m3R) m3R) •
    tensorPowElem 2 omega3Loc

lemma dFormsMap_congr_hom {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) {φ ψ : A →+* B} (h : φ = ψ)
    (hφ : φ.comp cA = cB) (hψ : ψ.comp cA = cB) (x : DForms 2 A cA) :
    dFormsMap 2 cA cB φ hφ x = dFormsMap 2 cA cB ψ hψ x := by
  subst h; rfl

lemma pluriFormsMap_congr_hom {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) {φ ψ : A →+* B} (h : φ = ψ)
    (hφ : φ.comp cA = cB) (hψ : ψ.comp cA = cB) (x : PluriForms 2 2 A cA) :
    pluriFormsMap 2 2 cA cB φ hφ x = pluriFormsMap 2 2 cA cB ψ hψ x := by
  subst h; rfl

lemma pluriFormsMap_id {C : Type} [CommRing C] (cC : ℂ →+* C) (z : PluriForms 2 2 C cC) :
    pluriFormsMap 2 2 cC cC (RingHom.id C) rfl z = z := by
  refine PiTensorProduct.induction_on' z (fun r v => ?_) (fun x y hx hy => by
    rw [map_add, hx, hy])
  rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, LinearMap.map_smulₛₗ, RingHom.id_apply]
  congr 1
  have ht : pluriFormsMap 2 2 cC cC (RingHom.id C) rfl (PiTensorProduct.tprod C v) =
      PiTensorProduct.tprod C (fun i => dFormsMap 2 cC cC (RingHom.id C) rfl (v i)) :=
    PiTensorProduct.lift.tprod v
  rw [ht]; simp_rw [dFormsMap_id]

lemma isFreeRankOneGenerator_of_isLocalizedModule {A B M N : Type} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module A N]
    [IsScalarTower A B N] (S : Submonoid A) [IsLocalization S B]
    (lin : M →ₗ[A] N) [hLM : IsLocalizedModule S lin]
    {e : M} (he : IsFreeRankOneGenerator A e) :
    IsFreeRankOneGenerator B (lin e) := by
  intro y
  obtain ⟨⟨m, s⟩, hms⟩ := hLM.surj y
  obtain ⟨r, hr, _⟩ := he m
  obtain ⟨us, hus⟩ := IsLocalization.map_units B s
  refine ⟨(us.inv : B) * algebraMap A B r, ?_, fun b hb => ?_⟩
  · apply (IsUnit.smul_left_cancel us.isUnit).mp
    dsimp only at hms
    have h1 : (us : B) • y = lin m := by rw [hus, algebraMap_smul]; exact hms
    have huv : (us : B) * (us.inv : B) = 1 := us.val_inv
    rw [h1, ← hr, map_smul, ← algebraMap_smul B r (lin e), smul_smul, ← mul_assoc, huv, one_mul]
  · obtain ⟨⟨a, sb⟩, hsb⟩ := IsLocalization.surj S b
    dsimp only at hms hsb
    have h1 : lin ((s.1 * a) • e) = lin ((sb.1 * r) • e) := by
      calc lin ((s.1 * a) • e)
          = (algebraMap A B s.1) • ((algebraMap A B a) • lin e) := by
              rw [mul_smul, map_smul, map_smul, ← algebraMap_smul B s.1, ← algebraMap_smul B a]
        _ = (algebraMap A B s.1) • ((algebraMap A B sb.1) • y) := by
              rw [← hsb, mul_comm b, mul_smul, hb]
        _ = (algebraMap A B sb.1) • lin (r • e) := by
              rw [smul_comm, algebraMap_smul B s.1 y, ← Submonoid.smul_def, hms, hr]
        _ = lin ((sb.1 * r) • e) := by
              rw [algebraMap_smul B sb.1, ← map_smul, ← mul_smul]
    obtain ⟨u, hu⟩ := hLM.exists_of_eq h1
    simp only [Submonoid.smul_def, smul_smul] at hu
    have hrc : u.1 * (s.1 * a) = u.1 * (sb.1 * r) :=
      ((he _).choose_spec.2 _ hu).trans ((he _).choose_spec.2 _ rfl).symm
    apply (IsLocalization.map_units B u).mul_left_cancel
    apply (IsLocalization.map_units B s).mul_left_cancel
    apply (IsLocalization.map_units B sb).mul_left_cancel
    have hmapc := congrArg (algebraMap A B) hrc
    simp only [map_mul] at hmapc
    calc algebraMap A B sb.1 * (algebraMap A B s.1 * (algebraMap A B u.1 * b))
        = algebraMap A B u.1 * (algebraMap A B s.1 * (b * algebraMap A B sb.1)) := by ring
      _ = algebraMap A B u.1 * (algebraMap A B sb.1 * algebraMap A B r) := by rw [hsb, hmapc]
      _ = algebraMap A B sb.1 * ((algebraMap A B s.1 * us.inv) *
          (algebraMap A B u.1 * algebraMap A B r)) := by
            have hsu : algebraMap A B s.1 * (us.inv : B) = 1 := by rw [← hus]; exact us.val_inv
            rw [hsu, one_mul]; ring
      _ = algebraMap A B sb.1 * (algebraMap A B s.1 *
          (algebraMap A B u.1 * (us.inv * algebraMap A B r))) := by ring

lemma isFreeRankOneGenerator_dFormsMap_equiv {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (e : A ≃+* B) (he : e.toRingHom.comp cA = cB)
    {ω : DForms 2 A cA} (hω : IsFreeRankOneGenerator A ω) :
    IsFreeRankOneGenerator B (dFormsMap 2 cA cB e.toRingHom he ω) := by
  have he' : e.symm.toRingHom.comp cB = cA := by
    ext c; exact e.injective (by simpa using (DFunLike.congr_fun he c).symm)
  intro y
  obtain ⟨r, hr, hru⟩ := hω (dFormsMap 2 cB cA e.symm.toRingHom he' y)
  refine ⟨e r, ?_, fun s hs => ?_⟩
  · have h1 := congrArg (dFormsMap 2 cA cB e.toRingHom he) hr
    rw [LinearMap.map_smulₛₗ, dFormsMap_comp 2 cB cA cB e.symm.toRingHom e.toRingHom he' he
      (by rw [RingHom.comp_assoc, he', he])] at h1
    have h2 : dFormsMap 2 cB cB (e.toRingHom.comp e.symm.toRingHom)
        (by rw [RingHom.comp_assoc, he', he]) y = y := by
      exact (dFormsMap_congr_hom cB cB (RingHom.ext e.apply_symm_apply)
        _ rfl y).trans (dFormsMap_id 2 cB y)
    rwa [h2] at h1
  · have h1 := congrArg (dFormsMap 2 cB cA e.symm.toRingHom he') hs
    rw [LinearMap.map_smulₛₗ, dFormsMap_comp 2 cA cB cA e.toRingHom e.symm.toRingHom he he'
      (by rw [RingHom.comp_assoc, he, he'])] at h1
    have h2 : dFormsMap 2 cA cA (e.symm.toRingHom.comp e.toRingHom)
        (by rw [RingHom.comp_assoc, he, he']) ω = ω := by
      exact (dFormsMap_congr_hom cA cA (RingHom.ext e.symm_apply_apply)
        _ rfl ω).trans (dFormsMap_id 2 cA ω)
    rw [h2] at h1
    exact e.symm.injective (by simpa using hru (e.symm s) h1)

lemma isFreeRankOneGenerator_pluriFormsMap_equiv {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (e : A ≃+* B) (he : e.toRingHom.comp cA = cB)
    {σ : PluriForms 2 2 A cA} (hσ : IsFreeRankOneGenerator A σ) :
    IsFreeRankOneGenerator B (pluriFormsMap 2 2 cA cB e.toRingHom he σ) := by
  have he' : e.symm.toRingHom.comp cB = cA := by
    ext c; exact e.injective (by simpa using (DFunLike.congr_fun he c).symm)
  intro y
  obtain ⟨r, hr, hru⟩ := hσ (pluriFormsMap 2 2 cB cA e.symm.toRingHom he' y)
  refine ⟨e r, ?_, fun s hs => ?_⟩
  · have h1 := congrArg (pluriFormsMap 2 2 cA cB e.toRingHom he) hr
    rw [LinearMap.map_smulₛₗ, pluriFormsMap_comp 2 2 cB cA cB e.symm.toRingHom e.toRingHom he' he
      (by rw [RingHom.comp_assoc, he', he])] at h1
    have h2 : pluriFormsMap 2 2 cB cB (e.toRingHom.comp e.symm.toRingHom)
        (by rw [RingHom.comp_assoc, he', he]) y = y := by
      exact (pluriFormsMap_congr_hom cB cB (RingHom.ext e.apply_symm_apply)
        _ rfl y).trans (pluriFormsMap_id cB y)
    rwa [h2] at h1
  · have h1 := congrArg (pluriFormsMap 2 2 cB cA e.symm.toRingHom he') hs
    rw [LinearMap.map_smulₛₗ, pluriFormsMap_comp 2 2 cA cB cA e.toRingHom e.symm.toRingHom he he'
      (by rw [RingHom.comp_assoc, he, he'])] at h1
    have h2 : pluriFormsMap 2 2 cA cA (e.symm.toRingHom.comp e.toRingHom)
        (by rw [RingHom.comp_assoc, he, he']) σ = σ := by
      exact (pluriFormsMap_congr_hom cA cA (RingHom.ext e.symm_apply_apply)
        _ rfl σ).trans (pluriFormsMap_id cA σ)
    rw [h2] at h1
    exact e.symm.injective (by simpa using hru (e.symm s) h1)

/-- General bilinear localization criterion: yields both `DForms 2` and `PluriForms 2 2`! -/
lemma isLocalizedModule_of_bilinear {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (S : Submonoid A) [hLoc : IsLocalization S B]
    {P Q M N : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q]
    [Module A Q] [IsScalarTower A B Q] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (f : P →ₗ[A] Q) [hF : IsLocalizedModule S f]
    (lin : M →ₗ[A] N) (hlinB : ∀ (a : A) (x : M), lin (a • x) = algebraMap A B a • lin x)
    (bilA : P → P → M)
    (hA_addL : ∀ x y z, bilA (x + y) z = bilA x z + bilA y z)
    (hA_addR : ∀ x y z, bilA x (y + z) = bilA x y + bilA x z)
    (hA_smulL : ∀ (a : A) x y, bilA (a • x) y = a • bilA x y)
    (hA_smulR : ∀ (a : A) x y, bilA x (a • y) = a • bilA x y)
    (bilB : Q → Q → N)
    (hB_smul : ∀ (b0 b1 : B) q0 q1, bilB (b0 • q0) (b1 • q1) = (b0 * b1) • bilB q0 q1)
    (hcompat : ∀ p0 p1, lin (bilA p0 p1) = bilB (f p0) (f p1))
    (hspanN : ∀ z : N, z ∈ Submodule.span B { n | ∃ q0 q1, bilB q0 q1 = n })
    (hspanM : ∀ x : M, x ∈ Submodule.span A { m | ∃ p0 p1, bilA p0 p1 = m })
    (hAlt : Prop) (hA_alt : hAlt → ∀ p, bilA p p = 0)
    (hliftB : ∀ (T : Type) [AddCommGroup T] [Module B T]
      (β : MultilinearMap B (fun _ : Fin 2 => Q) T),
      (hAlt → ∀ q, β ![q, q] = 0) →
      ∃ L : N →ₗ[B] T, ∀ q0 q1, L (bilB q0 q1) = β ![q0, q1]) :
    IsLocalizedModule S lin := by
  let mkL := LocalizedModule.mkLinearMap S M
  have hS : ∀ s : S, IsUnit (algebraMap A (Module.End A N) (s : A)) := fun s => by
    obtain ⟨u, hu⟩ := IsLocalization.map_units B s
    refine ⟨{ val := { toFun := fun y => (u.val : B) • y
                       map_add' := fun x y => smul_add _ x y
                       map_smul' := fun r x => by
                         change u.val • (r • x) = r • (u.val • x)
                         rw [← algebraMap_smul B r, ← algebraMap_smul B r, smul_smul, smul_smul,
                           mul_comm] }
              inv := { toFun := fun y => (u.inv : B) • y
                       map_add' := fun x y => smul_add _ x y
                       map_smul' := fun r x => by
                         change u.inv • (r • x) = r • (u.inv • x)
                         rw [← algebraMap_smul B r, ← algebraMap_smul B r, smul_smul, smul_smul,
                           mul_comm] }
              val_inv := by ext y; change u.val • (u.inv • y) = y; rw [smul_smul, u.val_inv,
                one_smul]
              inv_val := by ext y; change u.inv • (u.val • y) = y; rw [smul_smul, u.inv_val,
                one_smul] },
      ?_⟩
    ext y; change (u : B) • y = (s : A) • y; rw [← algebraMap_smul B (s : A) y, hu]
  let fwd : LocalizedModule S M →ₗ[A] N := IsLocalizedModule.lift S mkL lin hS
  have hfwd_mk : ∀ (x : M) (s : S), algebraMap A B s.1 • fwd (LocalizedModule.mk x s) = lin x :=
    fun x s => by
      rw [algebraMap_smul, ← map_smul, LocalizedModule.smul'_mk]
      have : LocalizedModule.mk (s.1 • x) s = mkL x := by
        rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def]⟩
      rw [this]; exact IsLocalizedModule.lift_apply S mkL lin hS x
  have hsurj : Function.Surjective fwd := fun z => by
    refine Submodule.span_induction (p := fun z _ => ∃ q, fwd q = z)
      (mem := fun _ h => by
        obtain ⟨q0, q1, rfl⟩ := h
        obtain ⟨⟨p0, s0⟩, h0⟩ := hF.surj q0
        obtain ⟨⟨p1, s1⟩, h1⟩ := hF.surj q1
        refine ⟨LocalizedModule.mk (bilA p0 p1) (s0 * s1), ?_⟩
        apply (IsUnit.smul_left_cancel (IsLocalization.map_units B (s0 * s1))).mp
        rw [hfwd_mk, hcompat, Submonoid.coe_mul, map_mul, ← hB_smul,
          algebraMap_smul, algebraMap_smul]
        rw [show s0.1 • q0 = f p0 from h0, show s1.1 • q1 = f p1 from h1])
      (zero := ⟨0, map_zero fwd⟩)
      (add := fun _ _ _ _ ⟨a, ha⟩ ⟨c, hc⟩ => ⟨a + c, by rw [map_add, ha, hc]⟩)
      (smul := fun b y _ ⟨q, hq⟩ => ?_) (hspanN z)
    induction q using LocalizedModule.induction_on with | h x sx =>
      obtain ⟨⟨a, sb⟩, hb⟩ := IsLocalization.surj S b
      refine ⟨LocalizedModule.mk (a • x) (sb * sx), ?_⟩
      apply (IsUnit.smul_left_cancel (IsLocalization.map_units B (sb * sx))).mp
      rw [hfwd_mk, hlinB, Submonoid.coe_mul, map_mul, ← hq, smul_smul]
      rw [show (algebraMap A B sb.1 * algebraMap A B sx.1) * b =
          (b * algebraMap A B sb.1) * algebraMap A B sx.1 by ring, hb, mul_smul, hfwd_mk]
  let T := LocalizedModule S M
  let eBL : B ≃ₐ[A] Localization S := IsLocalization.algEquiv S B (Localization S)
  let _ : Module B T := Module.compHom T eBL.toRingHom
  have hsmulT : ∀ (a : A) (t : S) (b : B) (x : M) (sx : S),
      b * algebraMap A B t.1 = algebraMap A B a →
      b • (LocalizedModule.mk x sx : T) = LocalizedModule.mk (a • x) (t * sx) :=
    fun a t b x sx hbt => by
      have he : eBL b = IsLocalization.mk' (Localization S) a t :=
        IsLocalization.eq_mk'_iff_mul_eq.mpr (by
          rw [← eBL.commutes, ← eBL.commutes, ← map_mul, hbt])
      change eBL b • LocalizedModule.mk x sx = _
      rw [he, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
  let iso1 : LocalizedModule S P ≃ₗ[A] Q := IsLocalizedModule.iso S f
  have hiso_mk : ∀ (p : P) (sp : S), algebraMap A B sp.1 • iso1 (LocalizedModule.mk p sp) = f p :=
    fun p sp => by
      rw [algebraMap_smul, ← map_smul, LocalizedModule.smul'_mk]
      have : LocalizedModule.mk (sp.1 • p) sp = LocalizedModule.mkLinearMap S P p := by
        rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def]⟩
      rw [this]; exact IsLocalizedModule.iso_mk_one S f p
  have hiso_smul : ∀ (a : A) (t : S) (b : B) (p : P) (sp : S),
      b * algebraMap A B t.1 = algebraMap A B a →
      b • iso1 (LocalizedModule.mk p sp) = iso1 (LocalizedModule.mk (a • p) (t * sp)) :=
    fun a t b p sp hbt => by
      apply (IsUnit.smul_left_cancel (IsLocalization.map_units B (t * sp))).mp
      rw [hiso_mk, map_smul, Submonoid.coe_mul, map_mul, smul_smul]
      calc (algebraMap A B t.1 * algebraMap A B sp.1 * b) • iso1 (LocalizedModule.mk p sp)
          = ((b * algebraMap A B t.1) * algebraMap A B sp.1) •
              iso1 (LocalizedModule.mk p sp) := by congr 1; ring
        _ = a • f p := by rw [hbt, ← smul_smul, hiso_mk, algebraMap_smul]
  let pairFn : Q → Q → T := fun q0 q1 =>
    LocalizedModule.liftOn₂ (iso1.symm q0) (iso1.symm q1)
      (fun u v => LocalizedModule.mk (bilA u.1 v.1) (u.2 * v.2))
      (fun u1 v1 u2 v2 h1 h2 => by
        obtain ⟨c1, hc1⟩ := h1
        obtain ⟨c2, hc2⟩ := h2
        simp only [Submonoid.smul_def] at hc1 hc2
        rw [LocalizedModule.mk_eq]
        refine ⟨c1 * c2, ?_⟩
        simp only [Submonoid.smul_def, Submonoid.coe_mul]
        calc (c1.1 * c2.1) • ((u2.2.1 * v2.2.1) • bilA u1.1 v1.1)
            = bilA (c1.1 • (u2.2.1 • u1.1)) (c2.1 • (v2.2.1 • v1.1)) := by
                rw [hA_smulL, hA_smulL, hA_smulR, hA_smulR, smul_smul, smul_smul,
                  smul_smul, smul_smul]; congr 1; ring
          _ = bilA (c1.1 • (u1.2.1 • u2.1)) (c2.1 • (v1.2.1 • v2.1)) := by rw [hc1, hc2]
          _ = (c1.1 * c2.1) • ((u1.2.1 * v1.2.1) • bilA u2.1 v2.1) := by
                rw [hA_smulL, hA_smulL, hA_smulR, hA_smulR, smul_smul, smul_smul,
                  smul_smul, smul_smul]; congr 1; ring)
  have hpair_mk : ∀ p0 p1 s0 s1,
      pairFn (iso1 (LocalizedModule.mk p0 s0)) (iso1 (LocalizedModule.mk p1 s1)) =
        LocalizedModule.mk (bilA p0 p1) (s0 * s1) := fun p0 p1 s0 s1 => by
    simp only [pairFn, LinearEquiv.symm_apply_apply]; rfl
  have hrep : ∀ q : Q, ∃ (p : P) (s : S), iso1 (LocalizedModule.mk p s) = q := fun q => by
    obtain ⟨w, rfl⟩ := iso1.surjective q
    induction w using LocalizedModule.induction_on with | h p s => exact ⟨p, s, rfl⟩
  let β : MultilinearMap B (fun _ : Fin 2 => Q) T :=
    { toFun := fun v => pairFn (v 0) (v 1)
      map_update_add' := fun v i x y => by
        fin_cases i
        · obtain ⟨p1, s1, hv1⟩ := hrep (v 1)
          have h0 : ∀ z, Function.update v 0 z 0 = z := fun z => Function.update_self 0 z v
          have h1v : ∀ z, Function.update v 0 z 1 = v 1 := fun z => Function.update_of_ne (by omega)
            z v
          change pairFn (Function.update v 0 (x + y) 0) (Function.update v 0 (x + y) 1) =
            pairFn (Function.update v 0 x 0) (Function.update v 0 x 1) +
            pairFn (Function.update v 0 y 0) (Function.update v 0 y 1)
          rw [h0, h0, h0, h1v, h1v, h1v]
          obtain ⟨px, sx, rfl⟩ := hrep x
          obtain ⟨py, sy, rfl⟩ := hrep y
          rw [← hv1, ← map_add, LocalizedModule.mk_add_mk, hpair_mk, hpair_mk, hpair_mk,
            LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, hA_addL, hA_smulL,
            smul_add, smul_smul]
          congr 2 <;> ring
        · obtain ⟨p0, s0, hv0⟩ := hrep (v 0)
          have h0v : ∀ z, Function.update v 1 z 0 = v 0 := fun z => Function.update_of_ne (by omega)
            z v
          have h1 : ∀ z, Function.update v 1 z 1 = z := fun z => Function.update_self 1 z v
          change pairFn (Function.update v 1 (x + y) 0) (Function.update v 1 (x + y) 1) =
            pairFn (Function.update v 1 x 0) (Function.update v 1 x 1) +
            pairFn (Function.update v 1 y 0) (Function.update v 1 y 1)
          rw [h0v, h0v, h0v, h1, h1, h1]
          obtain ⟨px, sx, rfl⟩ := hrep x
          obtain ⟨py, sy, rfl⟩ := hrep y
          rw [← hv0, ← map_add, LocalizedModule.mk_add_mk, hpair_mk, hpair_mk, hpair_mk,
            LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, hA_addR, hA_smulR,
            smul_add, smul_smul]
          congr 2 <;> ring
      map_update_smul' := fun v i b x => by
        obtain ⟨⟨a, t⟩, hbt⟩ := IsLocalization.surj S b
        fin_cases i
        · obtain ⟨p1, s1, hv1⟩ := hrep (v 1)
          have h0 : ∀ z, Function.update v 0 z 0 = z := fun z => Function.update_self 0 z v
          have h1v : ∀ z, Function.update v 0 z 1 = v 1 := fun z => Function.update_of_ne (by omega)
            z v
          change pairFn (Function.update v 0 (b • x) 0) (Function.update v 0 (b • x) 1) =
            b • pairFn (Function.update v 0 x 0) (Function.update v 0 x 1)
          rw [h0, h0, h1v, h1v]
          obtain ⟨px, sx, rfl⟩ := hrep x
          rw [← hv1, hiso_smul a t b px sx hbt, hpair_mk, hpair_mk,
            hsmulT a t b _ _ hbt, hA_smulL, mul_assoc]
        · obtain ⟨p0, s0, hv0⟩ := hrep (v 0)
          have h0v : ∀ z, Function.update v 1 z 0 = v 0 := fun z => Function.update_of_ne (by omega)
            z v
          have h1 : ∀ z, Function.update v 1 z 1 = z := fun z => Function.update_self 1 z v
          change pairFn (Function.update v 1 (b • x) 0) (Function.update v 1 (b • x) 1) =
            b • pairFn (Function.update v 1 x 0) (Function.update v 1 x 1)
          rw [h0v, h0v, h1, h1]
          obtain ⟨px, sx, rfl⟩ := hrep x
          rw [← hv0, hiso_smul a t b px sx hbt, hpair_mk, hpair_mk,
            hsmulT a t b _ _ hbt, hA_smulR, LocalizedModule.mk_eq]
          exact ⟨1, by simp [Submonoid.smul_def, mul_left_comm]⟩ }
  obtain ⟨L, hL⟩ := hliftB T β fun ha q => by
    obtain ⟨p, sp, rfl⟩ := hrep q
    change pairFn (iso1 (LocalizedModule.mk p sp)) (iso1 (LocalizedModule.mk p sp)) = 0
    rw [hpair_mk, hA_alt ha p, LocalizedModule.zero_mk]
  have hL_lin : ∀ x : M, L (lin x) = mkL x := fun x => by
    refine Submodule.span_induction (p := fun x _ => L (lin x) = mkL x)
      (mem := fun _ hm => by
        obtain ⟨p0, p1, rfl⟩ := hm
        rw [hcompat, hL]
        change pairFn (f p0) (f p1) = LocalizedModule.mk (bilA p0 p1) 1
        rw [← IsLocalizedModule.iso_mk_one S f p0, ← IsLocalizedModule.iso_mk_one S f p1,
          hpair_mk, mul_one]) (zero := by rw [map_zero, map_zero, map_zero])
      (add := fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy, map_add])
      (smul := fun a y _ hy => by
        rw [hlinB, L.map_smul, hy, map_smul]
        change eBL (algebraMap A B a) • mkL y = a • mkL y
        rw [eBL.commutes, algebraMap_smul]) (hspanM x)
  have hinj : Function.Injective fwd := fun q1 q2 hq => by
    induction q1 using LocalizedModule.induction_on with | h x1 s1 =>
    induction q2 using LocalizedModule.induction_on with | h x2 s2 =>
    have h1 : lin (s2.1 • x1) = lin (s1.1 • x2) := by
      rw [hlinB, hlinB, ← hfwd_mk x1 s1, ← hfwd_mk x2 s2, smul_smul, smul_smul,
        mul_comm (algebraMap A B s2.1), hq]
    have h2 := congrArg L h1
    rw [hL_lin, hL_lin] at h2
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h2
    rw [LocalizedModule.mk_eq]
    exact ⟨u, by simpa [Submonoid.smul_def] using hu⟩
  let eqv : LocalizedModule S M ≃ₗ[A] N := LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩
  have hcomp : lin = eqv.toLinearMap.comp mkL := by
    ext x; exact (IsLocalizedModule.lift_apply S mkL lin hS x).symm
  rw [hcomp]
  exact IsLocalizedModule.of_linearEquiv S mkL eqv

/-- Unconditional localization for `DForms 2`! -/
lemma isLocalizedModule_dFormsMap2_any {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    {mB : Module A (DForms 2 B cB)}
    (hmB : mB = Module.compHom (DForms 2 B cB) φ)
    (lin : @LinearMap A A _ _ (RingHom.id A) (DForms 2 A cA) (DForms 2 B cB) _ _ _ mB)
    (hlin : ∀ x, lin x = dFormsMap 2 cA cB φ hφ x) :
    @IsLocalizedModule A _ (DForms 2 A cA) (DForms 2 B cB) _ _ _ mB S lin := by
  subst hmB
  let _ : Algebra ℂ A := cA.toAlgebra
  let _ : Algebra ℂ B := cB.toAlgebra
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
  have _ : SMulCommClass ℂ A B := ⟨fun r a b => mul_left_comm (cB r) (φ a) b⟩
  have _ : IsLocalization S B := hLoc
  have _ : IsScalarTower A B Ω[B⁄ℂ] :=
    ⟨fun a b w => by change (φ a * b) • w = φ a • (b • w); rw [mul_smul]⟩
  let mAB : Module A (DForms 2 B cB) := Module.compHom (DForms 2 B cB) φ
  have _ : @IsScalarTower A B (DForms 2 B cB) _ _ mAB.toSMul :=
    ⟨fun a b w => by change (φ a * b) • w = φ a • (b • w); rw [mul_smul]⟩
  have _ : IsLocalizedModule S (KaehlerDifferential.map ℂ ℂ A B) := by
    have _ : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization S
    exact (isLocalizedModule_iff_isBaseChange S B _).mpr
      (IsBaseChange.of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ A B)
        fun w => by simp)
  refine isLocalizedModule_of_bilinear (A := A) (B := B) S
    (KaehlerDifferential.map ℂ ℂ A B) lin
    (fun a x => by rw [hlin, hlin, LinearMap.map_smulₛₗ]; rfl)
    (wedge2 cA) (wedge2_add_left cA) (wedge2_add_right cA)
    (wedge2_smul_left cA) (wedge2_smul_right cA)
    (wedge2 cB) (fun b0 b1 q0 q1 => by
      rw [wedge2_smul_left, wedge2_smul_right, smul_smul])
    (fun p0 p1 => by
      rw [hlin]
      have h := dFormsMap_apply_ιMulti 2 cA cB φ hφ ![p0, p1]
      exact h)
    (fun z => by
      have hz : z ∈ (⊤ : Submodule B (DForms 2 B cB)) := trivial
      rw [← exteriorPower.ιMulti_span] at hz
      exact Submodule.span_induction (p := fun w _ =>
          w ∈ Submodule.span B { n | ∃ q0 q1, wedge2 cB q0 q1 = n })
        (mem := fun _ hm => by
          obtain ⟨v, rfl⟩ := hm
          refine Submodule.subset_span ⟨v 0, v 1, ?_⟩
          change exteriorPower.ιMulti B 2 ![v 0, v 1] = exteriorPower.ιMulti B 2 v
          congr 1; ext i; fin_cases i <;> rfl)
        (zero := Submodule.zero_mem _)
        (add := fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
        (smul := fun b _ _ hx => Submodule.smul_mem _ b hx) hz)
    (fun x => by
      have hx : x ∈ (⊤ : Submodule A (DForms 2 A cA)) := trivial
      rw [← exteriorPower.ιMulti_span] at hx
      exact Submodule.span_induction (p := fun w _ =>
          w ∈ Submodule.span A { m | ∃ p0 p1, wedge2 cA p0 p1 = m })
        (mem := fun _ hm => by
          obtain ⟨v, rfl⟩ := hm
          refine Submodule.subset_span ⟨v 0, v 1, ?_⟩
          change exteriorPower.ιMulti A 2 ![v 0, v 1] = exteriorPower.ιMulti A 2 v
          congr 1; ext i; fin_cases i <;> rfl)
        (zero := Submodule.zero_mem _)
        (add := fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
        (smul := fun a _ _ hx => Submodule.smul_mem _ a hx) hx)
    True (fun _ p => wedge2_self cA p)
    (fun T _ _ β hβ => by
      let alt : Ω[B⁄ℂ] [⋀^Fin 2]→ₗ[B] T :=
        { toMultilinearMap := β
          map_eq_zero_of_eq' := fun v i j hv hij => by
            have hv10 : v 1 = v 0 := by
              fin_cases i <;> fin_cases j
              · exact (hij rfl).elim
              · exact hv.symm
              · exact hv
              · exact (hij rfl).elim
            have heq : v = ![v 0, v 0] := by
              ext k; fin_cases k <;> simp [hv10]
            rw [heq]; exact hβ trivial (v 0) }
      refine ⟨exteriorPower.alternatingMapLinearEquiv alt, fun q0 q1 => ?_⟩
      exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt ![q0, q1])

/-- Unconditional localization for `PluriForms 2 2`! -/
lemma isLocalizedModule_pluriFormsMap22 {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    {mB : Module A (PluriForms 2 2 B cB)}
    (hmB : mB = Module.compHom (PluriForms 2 2 B cB) φ)
    (lin : @LinearMap A A _ _ (RingHom.id A) (PluriForms 2 2 A cA) (PluriForms 2 2 B cB) _ _ _ mB)
    (hlin : ∀ x, lin x = pluriFormsMap 2 2 cA cB φ hφ x) :
    @IsLocalizedModule A _ (PluriForms 2 2 A cA) (PluriForms 2 2 B cB) _ _ _ mB S lin := by
  subst hmB
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsLocalization S B := hLoc
  have _ : IsScalarTower A B (DForms 2 B cB) :=
    ⟨fun a b w => by change (φ a * b) • w = φ a • (b • w); rw [mul_smul]⟩
  let _ : Module A (PluriForms 2 2 B cB) := Module.compHom (PluriForms 2 2 B cB) φ
  have _ : IsScalarTower A B (PluriForms 2 2 B cB) :=
    ⟨fun a b w => by change (φ a * b) • w = φ a • (b • w); rw [mul_smul]⟩
  let df : DForms 2 A cA →ₗ[A] DForms 2 B cB :=
    { toAddHom := (dFormsMap 2 cA cB φ hφ).toAddHom
      map_smul' := fun r x => (dFormsMap 2 cA cB φ hφ).map_smul' r x }
  have _ : IsLocalizedModule S df :=
    isLocalizedModule_dFormsMap2_any cA cB φ hφ S hLoc rfl df fun _ => rfl
  have hup0 : ∀ {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] (x y z : X),
      Function.update (![x, y] : Fin 2 → X) 0 z = ![z, y] := fun _ _ _ => by
    ext i; fin_cases i <;> rfl
  have hup1 : ∀ {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] (x y z : X),
      Function.update (![x, y] : Fin 2 → X) 1 z = ![x, z] := fun _ _ _ => by
    ext i; fin_cases i <;> rfl
  refine isLocalizedModule_of_bilinear (A := A) (B := B) S df lin
    (fun a x => by rw [hlin, hlin, LinearMap.map_smulₛₗ]; rfl)
    (fun p0 p1 => PiTensorProduct.tprod A ![p0, p1])
    (fun x y z => by
      simpa [hup0 (R := A)] using (PiTensorProduct.tprod A).map_update_add ![x, z] 0 x y)
    (fun x y z => by
      simpa [hup1 (R := A)] using (PiTensorProduct.tprod A).map_update_add ![x, y] 1 y z)
    (fun a x y => by
      simpa [hup0 (R := A)] using (PiTensorProduct.tprod A).map_update_smul ![x, y] 0 a x)
    (fun a x y => by
      simpa [hup1 (R := A)] using (PiTensorProduct.tprod A).map_update_smul ![x, y] 1 a y)
    (fun q0 q1 => PiTensorProduct.tprod B ![q0, q1])
    (fun b0 b1 q0 q1 => by
      have h1 := (PiTensorProduct.tprod B).map_update_smul ![q0, b1 • q1] 0 b0 q0
      have h2 := (PiTensorProduct.tprod B).map_update_smul ![q0, q1] 1 b1 q1
      rw [hup0 (R := B), hup0 (R := B)] at h1
      rw [hup1 (R := B), hup1 (R := B)] at h2
      rw [h1, h2, smul_smul])
    (fun p0 p1 => by
      rw [hlin]
      have h : pluriFormsMap 2 2 cA cB φ hφ (PiTensorProduct.tprod A ![p0, p1]) =
          PiTensorProduct.tprod B (fun i => df (![p0, p1] i)) :=
        PiTensorProduct.lift.tprod ![p0, p1]
      rw [h]; congr 1; ext i; fin_cases i <;> rfl)
    (fun z => PiTensorProduct.induction_on' z
      (fun b v => by
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
        exact Submodule.smul_mem _ b (Submodule.subset_span
          ⟨v 0, v 1, congrArg (PiTensorProduct.tprod B) (funext fun i => by fin_cases i <;> rfl)⟩))
      (fun _ _ hx hy => Submodule.add_mem _ hx hy))
    (fun x => PiTensorProduct.induction_on' x
      (fun a v => by
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
        exact Submodule.smul_mem _ a (Submodule.subset_span
          ⟨v 0, v 1, congrArg (PiTensorProduct.tprod A) (funext fun i => by fin_cases i <;> rfl)⟩))
      (fun _ _ hx hy => Submodule.add_mem _ hx hy))
    False (fun h => h.elim)
    (fun T _ _ β _ => ⟨PiTensorProduct.lift β, fun q0 q1 => PiTensorProduct.lift.tprod ![q0, q1]⟩)

lemma isLocalizedModule_pluriFormsMap22_of_smul {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    [mB : Module A (PluriForms 2 2 B cB)]
    (hsm : ∀ (r : A) (y : PluriForms 2 2 B cB), r • y = φ r • y)
    (lin : PluriForms 2 2 A cA →ₗ[A] PluriForms 2 2 B cB)
    (hlin : ∀ x, lin x = pluriFormsMap 2 2 cA cB φ hφ x) :
    IsLocalizedModule S lin := by
  have hsurj_eq : (∀ y : PluriForms 2 2 B cB, ∃ p : PluriForms 2 2 A cA × S,
        φ p.2.1 • y = pluriFormsMap 2 2 cA cB φ hφ p.1) ∧
      (∀ x₁ x₂ : PluriForms 2 2 A cA,
        pluriFormsMap 2 2 cA cB φ hφ x₁ = pluriFormsMap 2 2 cA cB φ hφ x₂ →
        ∃ c : S, c • x₁ = c • x₂) := by
    let m0 : Module A (PluriForms 2 2 B cB) := Module.compHom (PluriForms 2 2 B cB) φ
    let lin0 : @LinearMap A A _ _ (RingHom.id A)
        (PluriForms 2 2 A cA) (PluriForms 2 2 B cB) _ _ _ m0 :=
      @LinearMap.mk A A _ _ (RingHom.id A) (PluriForms 2 2 A cA) (PluriForms 2 2 B cB) _ _ _ m0
        (pluriFormsMap 2 2 cA cB φ hφ).toAddHom
        (fun r x => (pluriFormsMap 2 2 cA cB φ hφ).map_smulₛₗ r x)
    have h0 := isLocalizedModule_pluriFormsMap22 cA cB φ hφ S hLoc rfl lin0 (fun _ => rfl)
    exact ⟨fun y => h0.surj y, fun _ _ hx => h0.exists_of_eq hx⟩
  refine ⟨fun s => ?_, fun y => ?_, fun {x₁ x₂} hx => ?_⟩
  · obtain ⟨us, hus⟩ := @IsLocalization.map_units A _ S B _ φ.toAlgebra hLoc s
    let fwdE : Module.End A (PluriForms 2 2 B cB) :=
      { toFun := fun y => (us : B) • y
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r y => by
          change (us : B) • (r • y) = r • ((us : B) • y)
          rw [hsm, hsm, smul_comm] }
    let invE : Module.End A (PluriForms 2 2 B cB) :=
      { toFun := fun y => (us.inv : B) • y
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r y => by
          change (us.inv : B) • (r • y) = r • ((us.inv : B) • y)
          rw [hsm, hsm, smul_comm] }
    refine ⟨⟨fwdE, invE, LinearMap.ext fun y => ?_, LinearMap.ext fun y => ?_⟩,
      LinearMap.ext fun y => ?_⟩
    · change (us : B) • ((us.inv : B) • y) = y; rw [smul_smul, us.val_inv, one_smul]
    · change (us.inv : B) • ((us : B) • y) = y; rw [smul_smul, us.inv_val, one_smul]
    · change (us : B) • y = s.1 • y; rw [hsm, hus]; rfl
  · obtain ⟨⟨m, s⟩, hms⟩ := hsurj_eq.1 y
    refine ⟨⟨m, s⟩, ?_⟩
    dsimp only at hms ⊢
    rw [Submonoid.smul_def, hsm, hlin]; exact hms
  · rw [hlin, hlin] at hx
    exact hsurj_eq.2 _ _ hx

lemma isFreeRankOneGenerator_pluriFormsMap_loc {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    {σ : PluriForms 2 2 A cA} (hσ : IsFreeRankOneGenerator A σ) :
    IsFreeRankOneGenerator B (pluriFormsMap 2 2 cA cB φ hφ σ) := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsLocalization S B := hLoc
  let lin : PluriForms 2 2 A cA →ₗ[A] PluriForms 2 2 B cB :=
    { toAddHom := (pluriFormsMap 2 2 cA cB φ hφ).toAddHom
      map_smul' := fun r m =>
        ((pluriFormsMap 2 2 cA cB φ hφ).map_smulₛₗ r m).trans (algebraMap_smul B r _).symm }
  have _ : IsLocalizedModule S lin :=
    isLocalizedModule_pluriFormsMap22_of_smul cA cB φ hφ S hLoc
      (fun r y => algebraMap_smul B r y) lin (fun _ => rfl)
  exact @isFreeRankOneGenerator_of_isLocalizedModule A B
    (PluriForms 2 2 A cA) (PluriForms 2 2 B cB) _ _ _ _ _ _ _ _ _ S _ lin _ σ hσ

lemma isFreeRankOneGenerator_dFormsMap_loc {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB)
    (S : Submonoid A) (hLoc : @IsLocalization A _ S B _ φ.toAlgebra)
    {ω : DForms 2 A cA} (hω : IsFreeRankOneGenerator A ω) :
    IsFreeRankOneGenerator B (dFormsMap 2 cA cB φ hφ ω) := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsLocalization S B := hLoc
  let mAB : Module A (DForms 2 B cB) := Module.compHom (DForms 2 B cB) φ
  have _ : @IsScalarTower A B (DForms 2 B cB) _ _ mAB.toSMul :=
    ⟨fun a b w => by change (φ a * b) • w = φ a • (b • w); rw [mul_smul]⟩
  let df : DForms 2 A cA →ₗ[A] DForms 2 B cB :=
    { toAddHom := (dFormsMap 2 cA cB φ hφ).toAddHom
      map_smul' := fun r m => (dFormsMap 2 cA cB φ hφ).map_smul' r m }
  have _ : IsLocalizedModule S df :=
    isLocalizedModule_dFormsMap2_any cA cB φ hφ S hLoc rfl df fun _ => rfl
  exact isFreeRankOneGenerator_of_isLocalizedModule S df hω

lemma laurentOmega_isGen : IsFreeRankOneGenerator LaurentUV laurentOmega := by
  have hLoc : @IsLocalization Poly2 _ (Submonoid.powers (pU * pV : Poly2)) LaurentUV _
      (algebraMap Poly2 LaurentUV).toAlgebra := by
    convert (inferInstance : IsLocalization.Away (pU * pV : Poly2) LaurentUV)
    exact Algebra.algebra_ext _ _ fun _ => rfl
  have hL := isFreeRankOneGenerator_dFormsMap_loc (algebraMap ℂ Poly2) cLuv
    (algebraMap Poly2 LaurentUV) rfl (Submonoid.powers (pU * pV : Poly2)) hLoc poly2_omega_isGen
  rwa [dFormsMap_wedge2_kD] at hL

lemma laurentEta_isGen : IsFreeRankOneGenerator LaurentUV laurentEta :=
  isFreeRankOneGenerator_tensorPowElem 2 LaurentUV laurentOmega_isGen

lemma isGen_locPolyU :
    IsFreeRankOneGenerator LocPolyU
      (wedge2 (algebraMap ℂ LocPolyU)
        (kD (algebraMap ℂ LocPolyU) (algebraMap Poly2 LocPolyU pU))
        (kD (algebraMap ℂ LocPolyU) (algebraMap Poly2 LocPolyU pV))) := by
  have hLoc : @IsLocalization Poly2 _ (Submonoid.powers (pU : Poly2)) LocPolyU _
      (algebraMap Poly2 LocPolyU).toAlgebra := by
    convert (inferInstance : IsLocalization.Away (pU : Poly2) LocPolyU)
    exact Algebra.algebra_ext _ _ fun _ => rfl
  have hL := isFreeRankOneGenerator_dFormsMap_loc (algebraMap ℂ Poly2) (algebraMap ℂ LocPolyU)
    (algebraMap Poly2 LocPolyU) rfl (Submonoid.powers (pU : Poly2)) hLoc poly2_omega_isGen
  rwa [dFormsMap_wedge2_kD] at hL

lemma omega0Loc_isGen : IsFreeRankOneGenerator (Localization.Away m0R) omega0Loc := by
  have h := isFreeRankOneGenerator_dFormsMap_equiv (algebraMap ℂ LocPolyU)
    (cLoc0) locM0Equiv.symm.toRingEquiv
    (by ext c; exact locM0Equiv.symm.commutes c) isGen_locPolyU
  rw [dFormsMap_wedge2_kD] at h
  have hu : locM0Equiv.symm (algebraMap Poly2 LocPolyU pU) =
      algebraMap BaseRing (Localization.Away m0R) m0R :=
    (IsLocalization.Away.lift_eq pU locM0BackP_pU_isUnit pU).trans (by simp [locM0BackP, pU])
  have hv : locM0Equiv.symm (algebraMap Poly2 LocPolyU pV) =
      algebraMap BaseRing (Localization.Away m0R) m1R *
        IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R :=
    (IsLocalization.Away.lift_eq pU locM0BackP_pU_isUnit pV).trans (by simp [locM0BackP, pV])
  simpa [omega0Loc, hu, hv] using h

lemma omega3Loc_isGen : IsFreeRankOneGenerator (Localization.Away m3R) omega3Loc := by
  have h := isFreeRankOneGenerator_dFormsMap_equiv (algebraMap ℂ LocPolyU)
    (cLoc3) locM3Equiv.symm.toRingEquiv
    (by ext c; exact locM3Equiv.symm.commutes c) isGen_locPolyU
  rw [dFormsMap_wedge2_kD] at h
  have hsw3 : swapBaseHom m3R = m0R :=
    Subtype.ext (by simp [swapBaseHom, swapPoly2, m0R, m3R, genR, rawGen])
  have hu3s : IsUnit (algebraMap BaseRing (Localization.Away m0R) (swapBaseHom m3R)) :=
    hsw3 ▸ IsLocalization.Away.algebraMap_isUnit (S := Localization.Away m0R) m0R
  have hof3 : ∀ r : BaseRing, locM3Equiv (algebraMap BaseRing (Localization.Away m3R) r) =
      chart0FwdR (swapBaseHom r) := fun r =>
    (congrArg locM0Fwd (IsLocalization.Away.lift_eq m3R
      (g := (algebraMap BaseRing (Localization.Away m0R)).comp swapBaseHom.toRingHom)
      hu3s r)).trans (locM0Fwd_of (swapBaseHom r))
  have hu : locM3Equiv.symm (algebraMap Poly2 LocPolyU pU) =
      algebraMap BaseRing (Localization.Away m3R) m3R := by
    apply locM3Equiv.injective
    rw [AlgEquiv.apply_symm_apply, hof3 m3R]
    have hsw : swapBaseHom m3R = m0R :=
      Subtype.ext (by simp [swapBaseHom, swapPoly2, m0R, m3R, genR, rawGen])
    rw [hsw, chart0FwdR_m0]
  have hv : locM3Equiv.symm (algebraMap Poly2 LocPolyU pV) =
      algebraMap BaseRing (Localization.Away m3R) m2R *
        IsLocalization.Away.invSelf (S := Localization.Away m3R) m3R := by
    apply locM3Equiv.injective
    have _ : IsDomain LocPolyU := IsLocalization.isDomain_of_le_nonZeroDivisors LocPolyU
      (M := Submonoid.powers (pU : Poly2))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)))
    apply mul_left_cancel₀ (IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU).ne_zero
    have hmul : algebraMap BaseRing (Localization.Away m3R) m3R *
        (algebraMap BaseRing (Localization.Away m3R) m2R *
          IsLocalization.Away.invSelf (S := Localization.Away m3R) m3R) =
        algebraMap BaseRing (Localization.Away m3R) m2R := by
      rw [mul_left_comm, IsLocalization.Away.mul_invSelf (S := Localization.Away m3R) m3R, mul_one]
    have hu' : algebraMap Poly2 LocPolyU pU = locM3Equiv (algebraMap BaseRing _ m3R) := by
      rw [← hu, AlgEquiv.apply_symm_apply]
    conv_rhs => arg 1; rw [hu']
    rw [← map_mul, hmul, AlgEquiv.apply_symm_apply, hof3 m2R]
    have hsw : swapBaseHom m2R = m1R :=
      Subtype.ext (by simp [swapBaseHom, swapPoly2, m1R, m2R, genR, rawGen, mul_comm])
    rw [hsw, chart0FwdR_m1, map_mul]
  simpa [omega3Loc, hu, hv] using h

lemma sigma0Loc_isGen : IsFreeRankOneGenerator (Localization.Away m0R) sigma0Loc := by
  have hu1 : IsUnit (cLoc0 (64 : ℂ)⁻¹) :=
    (Ne.isUnit (inv_ne_zero (by norm_num : (64 : ℂ) ≠ 0))).map _
  have hu2 : IsUnit (IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R) :=
    IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf (S := Localization.Away m0R) m0R)
  exact isFreeRankOneGenerator_smul_unit
    (isFreeRankOneGenerator_tensorPowElem 2 _ omega0Loc_isGen) (hu1.mul hu2).unit

lemma sigma3Loc_isGen : IsFreeRankOneGenerator (Localization.Away m3R) sigma3Loc := by
  have hu1 : IsUnit (cLoc3 (64 : ℂ)⁻¹) :=
    (Ne.isUnit (inv_ne_zero (by norm_num : (64 : ℂ) ≠ 0))).map _
  have hu2 : IsUnit (IsLocalization.Away.invSelf (S := Localization.Away m3R) m3R) :=
    IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf (S := Localization.Away m3R) m3R)
  exact isFreeRankOneGenerator_smul_unit
    (isFreeRankOneGenerator_tensorPowElem 2 _ omega3Loc_isGen) (hu1.mul hu2).unit

lemma locM0ToLuv_invSelf :
    locM0ToLuv (IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R) = monZ (-8) 0 := by
  apply mul_left_cancel₀ baseToLuv_m0_isUnit.ne_zero
  have h1 : baseToLuv m0R *
      locM0ToLuv (IsLocalization.Away.invSelf (S := Localization.Away m0R) m0R) = 1 := by
    rw [← locM0ToLuv_of m0R, ← map_mul,
      IsLocalization.Away.mul_invSelf (S := Localization.Away m0R) m0R, map_one]
  rw [h1, baseToLuv_m0_eq, ← monZ_add]
  simp [monZ_zero]

lemma locM3ToLuv_invSelf :
    locM3ToLuv (IsLocalization.Away.invSelf (S := Localization.Away m3R) m3R) = monZ 0 (-8) := by
  apply mul_left_cancel₀ baseToLuv_m3_isUnit.ne_zero
  have h1 : baseToLuv m3R *
      locM3ToLuv (IsLocalization.Away.invSelf (S := Localization.Away m3R) m3R) = 1 := by
    rw [← locM3ToLuv_of m3R, ← map_mul,
      IsLocalization.Away.mul_invSelf (S := Localization.Away m3R) m3R, map_one]
  rw [h1, baseToLuv_m3_eq, ← monZ_add]
  simp [monZ_zero]

lemma sigma0Loc_to_laurent :
    pluriFormsMap 2 2 (cLoc0) cLuv
      locM0ToLuv locM0ToLuv_comp sigma0Loc = laurentEta := by
  unfold sigma0Loc
  rw [LinearMap.map_smulₛₗ, pluriFormsMap_tensorPowElem]
  have hw : dFormsMap 2 cLoc0 cLuv locM0ToLuv locM0ToLuv_comp omega0Loc =
      (cLuv 8 * monZ 4 0) • laurentOmega := by
    unfold omega0Loc
    rw [dFormsMap_wedge2_kD]
    have ha : locM0ToLuv (algebraMap BaseRing _ m0R) = monZ 8 0 :=
      (IsLocalization.Away.lift_eq m0R _ m0R).trans baseToLuv_m0_eq
    have hb : locM0ToLuv (algebraMap BaseRing _ m1R * IsLocalization.Away.invSelf m0R) =
        monZ (-3) 1 := by
      rw [map_mul, show locM0ToLuv (algebraMap BaseRing _ m1R) = baseToLuv m1R from
        IsLocalization.Away.lift_eq m0R baseToLuv_m0_isUnit m1R, baseToLuv_m1_eq,
          locM0ToLuv_invSelf, ← monZ_add]
      norm_num
    rw [ha, hb, wedge2_kD_monZ]
    norm_num
  rw [hw, tensorPowElem_smul, smul_smul]
  have hc : locM0ToLuv (cLoc0 (64 : ℂ)⁻¹ * IsLocalization.Away.invSelf m0R) *
      (cLuv 8 * monZ 4 0) ^ 2 = 1 := by
    rw [map_mul, show locM0ToLuv (cLoc0 (64 : ℂ)⁻¹) = cLuv (64 : ℂ)⁻¹ from
      DFunLike.congr_fun locM0ToLuv_comp (64 : ℂ)⁻¹, locM0ToLuv_invSelf, mul_pow, monZ_pow]
    have hm : monZ (-8) 0 * monZ (4 * (2 : ℕ)) (0 * (2 : ℕ)) = 1 := by
      rw [← monZ_add]; norm_num [monZ_zero]
    have h64 : cLuv (64 : ℂ)⁻¹ * cLuv 8 ^ 2 = 1 := by
      rw [← map_pow, ← map_mul]; convert cLuv.map_one; norm_num
    calc cLuv (64 : ℂ)⁻¹ * monZ (-8) 0 * (cLuv 8 ^ 2 * monZ (4 * (2 : ℕ)) (0 * (2 : ℕ)))
        = (cLuv (64 : ℂ)⁻¹ * cLuv 8 ^ 2) *
          (monZ (-8) 0 * monZ (4 * (2 : ℕ)) (0 * (2 : ℕ))) := by ring
      _ = 1 := by rw [h64, hm, mul_one]
  rw [hc, one_smul]; rfl

lemma sigma3Loc_to_laurent :
    pluriFormsMap 2 2 (cLoc3) cLuv
      locM3ToLuv locM3ToLuv_comp sigma3Loc = laurentEta := by
  unfold sigma3Loc
  rw [LinearMap.map_smulₛₗ, pluriFormsMap_tensorPowElem]
  have hw : dFormsMap 2 cLoc3 cLuv locM3ToLuv locM3ToLuv_comp omega3Loc =
      (cLuv (-8) * monZ 0 4) • laurentOmega := by
    unfold omega3Loc
    rw [dFormsMap_wedge2_kD]
    have ha : locM3ToLuv (algebraMap BaseRing _ m3R) = monZ 0 8 :=
      (IsLocalization.Away.lift_eq m3R _ m3R).trans baseToLuv_m3_eq
    have hb : locM3ToLuv (algebraMap BaseRing _ m2R * IsLocalization.Away.invSelf m3R) =
        monZ 1 (-3) := by
      rw [map_mul, show locM3ToLuv (algebraMap BaseRing _ m2R) = baseToLuv m2R from
        IsLocalization.Away.lift_eq m3R baseToLuv_m3_isUnit m2R, baseToLuv_m2_eq,
          locM3ToLuv_invSelf, ← monZ_add]
      norm_num
    rw [ha, hb, wedge2_kD_monZ]
    norm_num
  rw [hw, tensorPowElem_smul, smul_smul]
  have hc : locM3ToLuv (cLoc3 (64 : ℂ)⁻¹ * IsLocalization.Away.invSelf m3R) *
      (cLuv (-8) * monZ 0 4) ^ 2 = 1 := by
    rw [map_mul, show locM3ToLuv (cLoc3 (64 : ℂ)⁻¹) = cLuv (64 : ℂ)⁻¹ from
      DFunLike.congr_fun locM3ToLuv_comp (64 : ℂ)⁻¹, locM3ToLuv_invSelf, mul_pow, monZ_pow]
    have hm : monZ 0 (-8) * monZ (0 * (2 : ℕ)) (4 * (2 : ℕ)) = 1 := by
      rw [← monZ_add]; norm_num [monZ_zero]
    have h64 : cLuv (64 : ℂ)⁻¹ * cLuv (-8) ^ 2 = 1 := by
      rw [← map_pow, ← map_mul]; convert cLuv.map_one; norm_num
    calc cLuv (64 : ℂ)⁻¹ * monZ 0 (-8) * (cLuv (-8) ^ 2 * monZ (0 * (2 : ℕ)) (4 * (2 : ℕ)))
        = (cLuv (64 : ℂ)⁻¹ * cLuv (-8) ^ 2) *
          (monZ 0 (-8) * monZ (0 * (2 : ℕ)) (4 * (2 : ℕ))) := by ring
      _ = 1 := by rw [h64, hm, mul_one]
  rw [hc, one_smul]; rfl

noncomputable def j0To03 : Localization.Away m0R →+* Localization.Away (m0R * m3R) :=
  IsLocalization.Away.lift m0R (by
    have h := IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (m0R * m3R)) (m0R * m3R)
    rw [map_mul] at h; exact isUnit_of_mul_isUnit_left h)

noncomputable def j3To03 : Localization.Away m3R →+* Localization.Away (m0R * m3R) :=
  IsLocalization.Away.lift m3R (by
    have h := IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (m0R * m3R)) (m0R * m3R)
    rw [map_mul] at h; exact isUnit_of_mul_isUnit_right h)

lemma j0To03_comp :
    j0To03.comp (cLoc0) =
      cLoc03 := by
  ext c
  change j0To03 (algebraMap BaseRing _ (algebraMap ℂ BaseRing c)) =
    algebraMap BaseRing _ (algebraMap ℂ BaseRing c)
  exact IsLocalization.Away.lift_eq m0R _ _

lemma j3To03_comp :
    j3To03.comp (cLoc3) =
      cLoc03 := by
  ext c
  change j3To03 (algebraMap BaseRing _ (algebraMap ℂ BaseRing c)) =
    algebraMap BaseRing _ (algebraMap ℂ BaseRing c)
  exact IsLocalization.Away.lift_eq m3R _ _

lemma isLocalization_j0To03 : @IsLocalization (Localization.Away m0R) _
    (Submonoid.powers (algebraMap BaseRing (Localization.Away m0R) m3R))
    (Localization.Away (m0R * m3R)) _ j0To03.toAlgebra := by
  have hj0 : ∀ r : BaseRing, j0To03 (algebraMap BaseRing _ r) = algebraMap BaseRing _ r :=
    IsLocalization.Away.lift_eq m0R _
  have hloc0 : @IsLocalization (Localization.Away m0R) _
      (Submonoid.powers (algebraMap BaseRing (Localization.Away m0R) m3R))
      (Localization.Away (m0R * m3R)) _ j0To03.toAlgebra := by
    let _ : Algebra (Localization.Away m0R) (Localization.Away (m0R * m3R)) := j0To03.toAlgebra
    exact
    { map_units := fun y => by
        rcases y with ⟨_, k, rfl⟩
        change IsUnit (j0To03 (algebraMap BaseRing _ m3R ^ k))
        rw [map_pow, hj0]
        refine IsUnit.pow k (IsUnit.of_mul_eq_one
          (algebraMap BaseRing _ m0R * IsLocalization.Away.invSelf (m0R * m3R)) ?_)
        rw [← mul_assoc, mul_comm _ (algebraMap BaseRing _ m0R), ← map_mul,
          IsLocalization.Away.mul_invSelf]
      surj := fun z => by
        obtain ⟨⟨a, _, k, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (m0R * m3R)) z
        dsimp only at hz
        refine ⟨⟨algebraMap BaseRing _ a * IsLocalization.Away.invSelf m0R ^ k,
          ⟨algebraMap BaseRing _ m3R ^ k, k, rfl⟩⟩, ?_⟩
        change z * j0To03 (algebraMap BaseRing _ m3R ^ k) =
          j0To03 (algebraMap BaseRing _ a * IsLocalization.Away.invSelf m0R ^ k)
        apply (IsLocalization.map_units (Localization.Away (m0R * m3R))
          (⟨(m0R * m3R) ^ k, k, rfl⟩ : Submonoid.powers (m0R * m3R))).mul_left_cancel
        have h1 : j0To03 (algebraMap BaseRing _ m0R) * j0To03 (IsLocalization.Away.invSelf m0R) =
            1 := by rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        have h1k : algebraMap BaseRing (Localization.Away (m0R * m3R)) m0R ^ k *
            j0To03 (IsLocalization.Away.invSelf m0R) ^ k = 1 := by
          rw [← hj0, ← mul_pow, h1, one_pow]
        simp only [map_mul, map_pow, mul_pow, hj0] at hz ⊢
        calc algebraMap BaseRing _ m0R ^ k * algebraMap BaseRing _ m3R ^ k *
              (z * algebraMap BaseRing _ m3R ^ k)
            = z * (algebraMap BaseRing _ m0R ^ k * algebraMap BaseRing _ m3R ^ k) *
              algebraMap BaseRing _ m3R ^ k := by ring
          _ = algebraMap BaseRing _ a * algebraMap BaseRing _ m3R ^ k * 1 := by rw [hz, mul_one]
          _ = algebraMap BaseRing _ m0R ^ k * algebraMap BaseRing _ m3R ^ k *
              (algebraMap BaseRing _ a * j0To03 (IsLocalization.Away.invSelf m0R) ^ k) := by
                rw [← h1k]; ring
      exists_of_eq := fun {x₁ x₂} hx => by
        change j0To03 x₁ = j0To03 x₂ at hx
        obtain ⟨⟨a₁, _, k₁, rfl⟩, h₁⟩ := IsLocalization.surj (Submonoid.powers m0R) x₁
        obtain ⟨⟨a₂, _, k₂, rfl⟩, h₂⟩ := IsLocalization.surj (Submonoid.powers m0R) x₂
        dsimp only at h₁ h₂
        have heq03 : algebraMap BaseRing (Localization.Away (m0R * m3R))
            (a₁ * m0R ^ k₂) = algebraMap BaseRing _ (a₂ * m0R ^ k₁) := by
          simp only [map_mul, map_pow, ← hj0, ← h₁, ← h₂, hx]; ring
        obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
          (IsLocalization.eq_iff_exists (Submonoid.powers (m0R * m3R))
            (Localization.Away (m0R * m3R))).mp heq03
        refine ⟨⟨algebraMap BaseRing _ m3R ^ n, n, rfl⟩, ?_⟩
        dsimp only
        apply (IsLocalization.map_units (Localization.Away m0R)
          (⟨m0R ^ (n + k₁ + k₂), n + k₁ + k₂, rfl⟩ : Submonoid.powers m0R)).mul_left_cancel
        have hmn := congrArg (algebraMap BaseRing (Localization.Away m0R)) hn
        simp only [map_mul, map_pow, pow_add] at hmn h₁ h₂ ⊢
        calc algebraMap BaseRing _ m0R ^ n * algebraMap BaseRing _ m0R ^ k₁ *
              algebraMap BaseRing _ m0R ^ k₂ * (algebraMap BaseRing _ m3R ^ n * x₁)
            = algebraMap BaseRing _ m0R ^ n * algebraMap BaseRing _ m3R ^ n *
              ((x₁ * algebraMap BaseRing _ m0R ^ k₁) * algebraMap BaseRing _ m0R ^ k₂) := by ring
          _ = algebraMap BaseRing _ m0R ^ n * algebraMap BaseRing _ m3R ^ n *
              ((x₂ * algebraMap BaseRing _ m0R ^ k₂) * algebraMap BaseRing _ m0R ^ k₁) := by
                rw [h₁, h₂]; linear_combination hmn
          _ = algebraMap BaseRing _ m0R ^ n * algebraMap BaseRing _ m0R ^ k₁ *
              algebraMap BaseRing _ m0R ^ k₂ * (algebraMap BaseRing _ m3R ^ n * x₂) := by ring }
  exact hloc0

lemma sigma0_eq_sigma3_on_overlap :
    pluriFormsMap 2 2 cLoc0 cLoc03 j0To03 j0To03_comp sigma0Loc =
      pluriFormsMap 2 2 cLoc3 cLoc03 j3To03 j3To03_comp sigma3Loc := by
  let s0 := pluriFormsMap 2 2 cLoc0 cLoc03 j0To03 j0To03_comp sigma0Loc
  let s3 := pluriFormsMap 2 2 cLoc3 cLoc03 j3To03 j3To03_comp sigma3Loc
  have hs0_gen : IsFreeRankOneGenerator (Localization.Away (m0R * m3R)) s0 :=
    isFreeRankOneGenerator_pluriFormsMap_loc cLoc0 cLoc03 j0To03 j0To03_comp _
      isLocalization_j0To03
      sigma0Loc_isGen
  obtain ⟨r, hr, _⟩ := hs0_gen s3
  have hc0 : locM03ToLuv.comp j0To03 = locM0ToLuv := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m0R)
    ext x
    change locM03ToLuv (j0To03 (algebraMap BaseRing _ x)) = locM0ToLuv (algebraMap BaseRing _ x)
    rw [show j0To03 (algebraMap BaseRing _ x) = algebraMap BaseRing _ x from
      IsLocalization.Away.lift_eq m0R _ x, locM03ToLuv_of, locM0ToLuv_of]
  have hc3 : locM03ToLuv.comp j3To03 = locM3ToLuv := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m3R)
    ext x
    change locM03ToLuv (j3To03 (algebraMap BaseRing _ x)) = locM3ToLuv (algebraMap BaseRing _ x)
    rw [show j3To03 (algebraMap BaseRing _ x) = algebraMap BaseRing _ x from
      IsLocalization.Away.lift_eq m3R _ x, locM03ToLuv_of, locM3ToLuv_of]
  have hmap0 : pluriFormsMap 2 2 cLoc03 cLuv locM03ToLuv locM03ToLuv_comp s0 = laurentEta :=
    (pluriFormsMap_comp 2 2 cLoc0 cLoc03 cLuv j0To03 locM03ToLuv j0To03_comp locM03ToLuv_comp
      (by rw [hc0]; exact locM0ToLuv_comp) sigma0Loc).trans
      ((pluriFormsMap_congr_hom cLoc0 cLuv hc0 _ locM0ToLuv_comp sigma0Loc).trans
        sigma0Loc_to_laurent)
  have hmap3 : pluriFormsMap 2 2 cLoc03 cLuv locM03ToLuv locM03ToLuv_comp s3 = laurentEta :=
    (pluriFormsMap_comp 2 2 cLoc3 cLoc03 cLuv j3To03 locM03ToLuv j3To03_comp locM03ToLuv_comp
      (by rw [hc3]; exact locM3ToLuv_comp) sigma3Loc).trans
      ((pluriFormsMap_congr_hom cLoc3 cLuv hc3 _ locM3ToLuv_comp sigma3Loc).trans
        sigma3Loc_to_laurent)
  have hrel := congrArg (pluriFormsMap 2 2 cLoc03 cLuv locM03ToLuv locM03ToLuv_comp) hr
  rw [LinearMap.map_smulₛₗ, hmap0, hmap3] at hrel
  have hr1 : locM03ToLuv r = 1 :=
    ((laurentEta_isGen laurentEta).choose_spec.2 (locM03ToLuv r) hrel).trans
      ((laurentEta_isGen laurentEta).choose_spec.2 1 (one_smul _ _)).symm
  have hr_eq : r = 1 := locM03ToLuv_injective (hr1.trans locM03ToLuv.map_one.symm)
  change s0 = s3
  rw [← hr, hr_eq, one_smul]

noncomputable def baseToSecX (W : schemeX.Opens) : BaseRing →+* Γ(schemeX, W) :=
  (schemeX.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom

lemma affine_basicOpen_eq_inf_basicOpen (W : schemeX.Opens) (r : BaseRing) :
    schemeX.basicOpen (baseToSecX W r) = W ⊓ PrimeSpectrum.basicOpen r := by
  have h1 : schemeX.basicOpen (baseToSecX W r) =
      W ⊓ schemeX.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom r) :=
    schemeX.basicOpen_res _ (homOfLE (le_top : W ≤ ⊤)).op
  rw [h1, ← basicOpen_X_eq r]; rfl

lemma span_m0_m3_eq_top_of_le (W : schemeX.Opens) (hWA : IsAffineOpen W)
    (hW : W ≤ openU0 ⊔ openU3) :
    Ideal.span (Set.range (![baseToSecX W m0R, baseToSecX W m3R] : Fin 2 → Γ(schemeX, W))) =
      ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have _ : M.IsPrime := hM.isPrime
  let y : schemeX := hWA.fromSpec.base ⟨M, hM.isPrime⟩
  have hyW : y ∈ W := by
    rw [← hWA.opensRange_fromSpec]; exact ⟨⟨M, hM.isPrime⟩, rfl⟩
  have hn0 : y ∉ openU0 := by
    intro h0
    have hyb : y ∈ schemeX.basicOpen (baseToSecX W m0R) := by
      rw [affine_basicOpen_eq_inf_basicOpen]; exact ⟨hyW, h0⟩
    have hmem : (⟨M, hM.isPrime⟩ : PrimeSpectrum Γ(schemeX, W)) ∈
        PrimeSpectrum.basicOpen (baseToSecX W m0R) := by
      rwa [← hWA.fromSpec_preimage_basicOpen]
    exact hmem (hle (Ideal.subset_span ⟨0, rfl⟩))
  have hn3 : y ∉ openU3 := by
    intro h3
    have hyb : y ∈ schemeX.basicOpen (baseToSecX W m3R) := by
      rw [affine_basicOpen_eq_inf_basicOpen]; exact ⟨hyW, h3⟩
    have hmem : (⟨M, hM.isPrime⟩ : PrimeSpectrum Γ(schemeX, W)) ∈
        PrimeSpectrum.basicOpen (baseToSecX W m3R) := by
      rwa [← hWA.fromSpec_preimage_basicOpen]
    exact hmem (hle (Ideal.subset_span ⟨1, rfl⟩))
  rcases hW hyW with h0 | h3
  · exact hn0 h0
  · exact hn3 h3

noncomputable def gammaU0RingEquiv : Localization.Away m0R ≃+* Γ(schemeX, openU0) :=
  let _ : Algebra ℂ Γ(schemeX, openU0) := (sectionComplexHom pX openU0).toAlgebra
  gammaU0Equiv.toRingEquiv

noncomputable def gammaU3RingEquiv : Localization.Away m3R ≃+* Γ(schemeX, openU3) :=
  let _ : Algebra ℂ Γ(schemeX, openU3) := (sectionComplexHom pX openU3).toAlgebra
  gammaU3Equiv.toRingEquiv

lemma gammaU0_comp : gammaU0RingEquiv.toRingHom.comp cLoc0 = sectionComplexHom pX openU0 := by
  ext c
  let _ : Algebra ℂ Γ(schemeX, openU0) := (sectionComplexHom pX openU0).toAlgebra
  exact gammaU0Equiv.commutes c

lemma gammaU3_comp : gammaU3RingEquiv.toRingHom.comp cLoc3 = sectionComplexHom pX openU3 := by
  ext c
  let _ : Algebra ℂ Γ(schemeX, openU3) := (sectionComplexHom pX openU3).toAlgebra
  exact gammaU3Equiv.commutes c

lemma gammaU0_of (x : BaseRing) :
    gammaU0RingEquiv (algebraMap BaseRing (Localization.Away m0R) x) = baseToSecX openU0 x := by
  let _ : Algebra ℂ Γ(schemeX, openU0) := (sectionComplexHom pX openU0).toAlgebra
  let _ : Algebra BaseRing Γ(schemeX, openU0) := (baseToSecX openU0).toAlgebra
  have _ : IsLocalization.Away m0R Γ(schemeX, openU0) := isLocalization_schemeX_basicOpen m0R
  exact (IsLocalization.algEquiv (Submonoid.powers m0R)
    (Localization.Away m0R) Γ(schemeX, openU0)).commutes x

lemma gammaU3_of (x : BaseRing) :
    gammaU3RingEquiv (algebraMap BaseRing (Localization.Away m3R) x) = baseToSecX openU3 x := by
  let _ : Algebra ℂ Γ(schemeX, openU3) := (sectionComplexHom pX openU3).toAlgebra
  let _ : Algebra BaseRing Γ(schemeX, openU3) := (baseToSecX openU3).toAlgebra
  have _ : IsLocalization.Away m3R Γ(schemeX, openU3) := isLocalization_schemeX_basicOpen m3R
  exact (IsLocalization.algEquiv (Submonoid.powers m3R)
    (Localization.Away m3R) Γ(schemeX, openU3)).commutes x

noncomputable def sigmaU0 : PluriForms 2 2 Γ(schemeX, openU0) (sectionComplexHom pX openU0) :=
  pluriFormsMap 2 2 cLoc0 (sectionComplexHom pX openU0)
    gammaU0RingEquiv.toRingHom gammaU0_comp sigma0Loc

noncomputable def sigmaU3 : PluriForms 2 2 Γ(schemeX, openU3) (sectionComplexHom pX openU3) :=
  pluriFormsMap 2 2 cLoc3 (sectionComplexHom pX openU3)
    gammaU3RingEquiv.toRingHom gammaU3_comp sigma3Loc

lemma sigmaU0_isGen : IsFreeRankOneGenerator Γ(schemeX, openU0) sigmaU0 :=
  isFreeRankOneGenerator_pluriFormsMap_equiv cLoc0 _ gammaU0RingEquiv gammaU0_comp sigma0Loc_isGen

lemma sigmaU3_isGen : IsFreeRankOneGenerator Γ(schemeX, openU3) sigmaU3 :=
  isFreeRankOneGenerator_pluriFormsMap_equiv cLoc3 _ gammaU3RingEquiv gammaU3_comp sigma3Loc_isGen

lemma sigmaU0_eq_sigmaU3_on_inter :
    pluriFormsMap 2 2 (sectionComplexHom pX openU0) (sectionComplexHom pX (openU0 ⊓ openU3))
        (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
        (sectionComplexHom_map pX inf_le_left) sigmaU0 =
      pluriFormsMap 2 2 (sectionComplexHom pX openU3) (sectionComplexHom pX (openU0 ⊓ openU3))
        (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map pX inf_le_right) sigmaU3 := by
  have hbo : openU0 ⊓ openU3 = PrimeSpectrum.basicOpen (m0R * m3R) :=
    (PrimeSpectrum.basicOpen_mul m0R m3R).symm
  let _ : Algebra ℂ Γ(schemeX, openDX (m0R * m3R)) :=
    (sectionComplexHom pX (openDX (m0R * m3R))).toAlgebra
  let e03 : Localization.Away (m0R * m3R) ≃ₐ[ℂ] Γ(schemeX, openDX (m0R * m3R)) :=
    section_algEquiv_of_isLocalization_away
      (sectionComplexHom pX (openDX (m0R * m3R))) _
      (sectionComplexHom_schemeX_basicOpen (m0R * m3R))
      (isLocalization_schemeX_basicOpen (m0R * m3R))
  have he03_of : ∀ x : BaseRing, e03 (algebraMap BaseRing _ x) =
      baseToSecX (openDX (m0R * m3R)) x := fun x => by
    let _ : Algebra BaseRing Γ(schemeX, openDX (m0R * m3R)) :=
      (baseToSecX (openDX (m0R * m3R))).toAlgebra
    have _ : IsLocalization.Away (m0R * m3R) Γ(schemeX, openDX (m0R * m3R)) :=
      isLocalization_schemeX_basicOpen (m0R * m3R)
    exact (IsLocalization.algEquiv (Submonoid.powers (m0R * m3R)) (Localization.Away (m0R * m3R))
      Γ(schemeX, openDX (m0R * m3R))).commutes x
  let r03 : Localization.Away (m0R * m3R) →+* Γ(schemeX, openU0 ⊓ openU3) :=
    (schemeX.presheaf.map (homOfLE (le_of_eq hbo : openU0 ⊓ openU3 ≤ openDX (m0R * m3R))).op
      ).hom.comp e03.toRingEquiv.toRingHom
  have hr03 : r03.comp cLoc03 = sectionComplexHom pX (openU0 ⊓ openU3) := by
    ext c
    change (schemeX.presheaf.map (homOfLE (le_of_eq hbo :
      openU0 ⊓ openU3 ≤ openDX (m0R * m3R))).op).hom (e03 (algebraMap ℂ _ c)) = _
    rw [e03.commutes]
    exact DFunLike.congr_fun (sectionComplexHom_map pX (le_of_eq hbo)) c
  let j0 := j0To03
  let j3 := j3To03
  have hc0 : (schemeX.presheaf.map (homOfLE inf_le_left).op).hom.comp gammaU0RingEquiv.toRingHom =
      r03.comp j0 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m0R)
    ext x
    change (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
        (gammaU0RingEquiv (algebraMap BaseRing _ x)) =
      (schemeX.presheaf.map (homOfLE (le_of_eq hbo :
        openU0 ⊓ openU3 ≤ openDX (m0R * m3R))).op).hom (e03 (j0 (algebraMap BaseRing _ x)))
    rw [gammaU0_of, show j0 (algebraMap BaseRing _ x) = algebraMap BaseRing _ x from
      IsLocalization.Away.lift_eq m0R _ x, he03_of]
    simp only [baseToSecX, RingHom.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hc3 : (schemeX.presheaf.map (homOfLE inf_le_right).op).hom.comp gammaU3RingEquiv.toRingHom =
      r03.comp j3 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m3R)
    ext x
    change (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
        (gammaU3RingEquiv (algebraMap BaseRing _ x)) =
      (schemeX.presheaf.map (homOfLE (le_of_eq hbo :
        openU0 ⊓ openU3 ≤ openDX (m0R * m3R))).op).hom (e03 (j3 (algebraMap BaseRing _ x)))
    rw [gammaU3_of, show j3 (algebraMap BaseRing _ x) = algebraMap BaseRing _ x from
      IsLocalization.Away.lift_eq m3R _ x, he03_of]
    simp only [baseToSecX, RingHom.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have h1 := congrArg (pluriFormsMap 2 2 cLoc03 _ r03 hr03) sigma0_eq_sigma3_on_overlap
  have hL1 := pluriFormsMap_comp 2 2 cLoc0 _ _ gammaU0RingEquiv.toRingHom (schemeX.presheaf.map
    (homOfLE inf_le_left).op).hom gammaU0_comp (sectionComplexHom_map pX inf_le_left) (by rw [hc0,
      RingHom.comp_assoc, j0To03_comp, hr03]) sigma0Loc
  have hR1 := pluriFormsMap_comp 2 2 cLoc3 _ _ gammaU3RingEquiv.toRingHom (schemeX.presheaf.map
    (homOfLE inf_le_right).op).hom gammaU3_comp (sectionComplexHom_map pX inf_le_right) (by rw [hc3,
      RingHom.comp_assoc, j3To03_comp, hr03]) sigma3Loc
  have hL2 := pluriFormsMap_comp 2 2 cLoc0 cLoc03 _ j0 r03 j0To03_comp hr03 (by rw
    [RingHom.comp_assoc, j0To03_comp, hr03]) sigma0Loc
  have hR2 := pluriFormsMap_comp 2 2 cLoc3 cLoc03 _ j3 r03 j3To03_comp hr03 (by rw
    [RingHom.comp_assoc, j3To03_comp, hr03]) sigma3Loc
  rw [hL2, hR2] at h1
  unfold sigmaU0 sigmaU3; rw [hL1, hR1]
  exact (pluriFormsMap_congr_hom cLoc0 _ hc0 _ _ sigma0Loc).trans
    (h1.trans (pluriFormsMap_congr_hom cLoc3 _ hc3.symm _ _ sigma3Loc))

lemma pluriFormsMap_comp' {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (cC : ℂ →+* C)
    (φ : A →+* B) (ψ : B →+* C) (hφ : φ.comp cA = cB) (hψ : ψ.comp cB = cC)
    (x : PluriForms 2 2 A cA) :
    pluriFormsMap 2 2 cB cC ψ hψ (pluriFormsMap 2 2 cA cB φ hφ x) =
      pluriFormsMap 2 2 cA cC (ψ.comp φ) (by rw [RingHom.comp_assoc, hφ, hψ]) x :=
  pluriFormsMap_comp 2 2 cA cB cC φ ψ hφ hψ _ x

lemma dFormsMap_comp' {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (cC : ℂ →+* C)
    (φ : A →+* B) (ψ : B →+* C) (hφ : φ.comp cA = cB) (hψ : ψ.comp cB = cC)
    (x : DForms 2 A cA) :
    dFormsMap 2 cB cC ψ hψ (dFormsMap 2 cA cB φ hφ x) =
      dFormsMap 2 cA cC (ψ.comp φ) (by rw [RingHom.comp_assoc, hφ, hψ]) x :=
  dFormsMap_comp 2 cA cB cC φ ψ hφ hψ _ x

lemma isFreeRankOneGenerator_on_sub_affine {Z : Scheme.{0}} (pZ : Z ⟶ complexBase)
    {U W : Z.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hWU : W ≤ U)
    {σ : PluriForms 2 2 Γ(Z, U) (sectionComplexHom pZ U)}
    (hσ : IsFreeRankOneGenerator Γ(Z, U) σ) :
    IsFreeRankOneGenerator Γ(Z, W)
      (pluriFormsMap 2 2 (sectionComplexHom pZ U) (sectionComplexHom pZ W)
        (Z.presheaf.map (homOfLE hWU).op).hom (sectionComplexHom_map pZ hWU) σ) := by
  have hcov : ∀ x : W, ∃ (s : Γ(Z, W)) (t : Γ(Z, U)),
      x.1 ∈ Z.basicOpen s ∧ Z.basicOpen s = Z.basicOpen t := fun x => by
    obtain ⟨t, s, hst, hxt⟩ :=
      exists_basicOpen_le_affine_inter hU hW x.1 ⟨hWU x.2, x.2⟩
    exact ⟨s, t, hst ▸ hxt, hst.symm⟩
  choose sFn tFn hxs hst using hcov
  have hWqc : IsCompact (W : Set Z) := hW.isCompact
  obtain ⟨F, hF⟩ := hWqc.elim_finite_subcover (fun x : W => (Z.basicOpen (sFn x) : Set Z))
    (fun x => (Z.basicOpen (sFn x)).isOpen)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hxs ⟨z, hz⟩⟩)
  have hspan : Ideal.span (Set.range fun x : F => sFn x.1) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have _ : M.IsPrime := hM.isPrime
    let y : Z := hW.fromSpec.base ⟨M, hM.isPrime⟩
    have hyW : y ∈ W := by rw [← hW.opensRange_fromSpec]; exact ⟨⟨M, hM.isPrime⟩, rfl⟩
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF hyW)
    have hmem : (⟨M, hM.isPrime⟩ : PrimeSpectrum Γ(Z, W)) ∈
        PrimeSpectrum.basicOpen (sFn x) := by
      rwa [← hW.fromSpec_preimage_basicOpen]
    exact hmem (hle (Ideal.subset_span ⟨⟨x, hxF⟩, rfl⟩))
  let B : F → Type := fun x => Γ(Z, Z.basicOpen (sFn x.1))
  let N : F → Type := fun x => PluriForms 2 2 (B x) (sectionComplexHom pZ (Z.basicOpen (sFn x.1)))
  let _ : ∀ x : F, Algebra Γ(Z, W) (B x) := fun x =>
    (Z.presheaf.map (homOfLE (Z.basicOpen_le (sFn x.1))).op).hom.toAlgebra
  let g : ∀ x : F, PluriForms 2 2 Γ(Z, W) (sectionComplexHom pZ W) →ₗ[Γ(Z, W)] N x := fun x =>
    { toAddHom := (pluriFormsMap 2 2 (sectionComplexHom pZ W)
        (sectionComplexHom pZ (Z.basicOpen (sFn x.1)))
        (Z.presheaf.map (homOfLE (Z.basicOpen_le (sFn x.1))).op).hom
        (sectionComplexHom_map pZ _)).toAddHom
      map_smul' := fun r m =>
        ((pluriFormsMap 2 2 _ _ _ _).map_smulₛₗ r m).trans (algebraMap_smul (B x) r _).symm }
  refine @isFreeRankOneGenerator_of_span_eq_top Γ(Z, W)
    (PluriForms 2 2 Γ(Z, W) (sectionComplexHom pZ W)) _ _ _ _ F _ (fun x => sFn x.1) hspan
    N _ _ B _ _ _ _
    (fun x => hW.isLocalization_basicOpen (sFn x.1)) g
    (fun x => isLocalizedModule_pluriFormsMap22_of_smul (sectionComplexHom pZ W)
      (sectionComplexHom pZ (Z.basicOpen (sFn x.1)))
      (Z.presheaf.map (homOfLE (Z.basicOpen_le (sFn x.1))).op).hom
      (sectionComplexHom_map pZ _) (Submonoid.powers (sFn x.1))
      (hW.isLocalization_basicOpen (sFn x.1)) (fun r y => algebraMap_smul (B x) r y)
      (g x) (fun _ => rfl))
    (fun x => ?_)
  have hleU : Z.basicOpen (sFn x.1) ≤ U := (hst x.1).le.trans (Z.basicOpen_le (tFn x.1))
  have hcomp_s : ((Z.presheaf.map (homOfLE (Z.basicOpen_le (sFn x.1))).op).hom.comp
      (Z.presheaf.map (homOfLE hWU).op).hom).comp (sectionComplexHom pZ U) =
      sectionComplexHom pZ (Z.basicOpen (sFn x.1)) := by
    rw [RingHom.comp_assoc, sectionComplexHom_map pZ hWU, sectionComplexHom_map pZ _]
  change IsFreeRankOneGenerator (B x)
    (pluriFormsMap 2 2 _ _ (Z.presheaf.map (homOfLE (Z.basicOpen_le (sFn x.1))).op).hom _
      (pluriFormsMap 2 2 _ _ (Z.presheaf.map (homOfLE hWU).op).hom _ σ))
  rw [pluriFormsMap_comp 2 2 _ _ _ _ _ (sectionComplexHom_map pZ hWU)
    (sectionComplexHom_map pZ _) hcomp_s]
  have hmap : (Z.presheaf.map (homOfLE (Z.basicOpen_le (sFn x.1))).op).hom.comp
      (Z.presheaf.map (homOfLE hWU).op).hom =
      (Z.presheaf.map (homOfLE hleU).op).hom := by
    ext a; change (Z.presheaf.map _ ≫ Z.presheaf.map _).hom a = _
    rw [← Functor.map_comp]; rfl
  have hlocU : @IsLocalization.Away Γ(Z, U) _ (tFn x.1) (B x) _
      (Z.presheaf.map (homOfLE hleU).op).hom.toAlgebra :=
    hU.isLocalization_of_eq_basicOpen (tFn x.1) (homOfLE hleU) (hst x.1)
  rw [pluriFormsMap_congr_hom _ _ hmap _ (sectionComplexHom_map pZ hleU) σ]
  exact isFreeRankOneGenerator_pluriFormsMap_loc (sectionComplexHom pZ U)
    (sectionComplexHom pZ (Z.basicOpen (sFn x.1)))
    (Z.presheaf.map (homOfLE hleU).op).hom (sectionComplexHom_map pZ hleU)
    (Submonoid.powers (tFn x.1)) hlocU hσ

lemma pluriForms_gluing_pair {A B₀ B₁ B₀₁ : Type} [CommRing A] [CommRing B₀] [CommRing B₁]
    [CommRing B₀₁] {cA : ℂ →+* A} {c₀ : ℂ →+* B₀} {c₁ : ℂ →+* B₁} {c₀₁ : ℂ →+* B₀₁}
    (f₀ f₁ : A) (hspan : Ideal.span (Set.range ![f₀, f₁]) = ⊤)
    (φ₀ : A →+* B₀) (hφ₀ : φ₀.comp cA = c₀)
    (hLoc₀ : @IsLocalization.Away A _ f₀ B₀ _ φ₀.toAlgebra)
    (φ₁ : A →+* B₁) (hφ₁ : φ₁.comp cA = c₁)
    (hLoc₁ : @IsLocalization.Away A _ f₁ B₁ _ φ₁.toAlgebra)
    (φ₀₁ : A →+* B₀₁) (hφ₀₁ : φ₀₁.comp cA = c₀₁)
    (hLoc₀₁ : @IsLocalization.Away A _ (f₀ * f₁) B₀₁ _ φ₀₁.toAlgebra)
    (ψ₀ : B₀ →+* B₀₁) (hψ₀ : ψ₀.comp c₀ = c₀₁) (hc₀ : ψ₀.comp φ₀ = φ₀₁)
    (ψ₁ : B₁ →+* B₀₁) (hψ₁ : ψ₁.comp c₁ = c₀₁) (hc₁ : ψ₁.comp φ₁ = φ₀₁)
    (y₀ : PluriForms 2 2 B₀ c₀) (y₁ : PluriForms 2 2 B₁ c₁)
    (hy : pluriFormsMap 2 2 c₀ c₀₁ ψ₀ hψ₀ y₀ = pluriFormsMap 2 2 c₁ c₀₁ ψ₁ hψ₁ y₁) :
    ∃! x : PluriForms 2 2 A cA,
      pluriFormsMap 2 2 cA c₀ φ₀ hφ₀ x = y₀ ∧ pluriFormsMap 2 2 cA c₁ φ₁ hφ₁ x = y₁ := by
  let f : Bool → A | false => f₀ | true => f₁
  have hsp : Ideal.span (Set.range f) = ⊤ := by
    have hr : Set.range f = Set.range ![f₀, f₁] := by
      ext a; constructor
      · rintro ⟨b, rfl⟩; cases b; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩
    rwa [hr]
  have hLoc00 : @IsLocalization.Away A _ (f₀ * f₀) B₀ _ φ₀.toAlgebra := by
    let _ : Algebra A B₀ := φ₀.toAlgebra
    have _ : IsLocalization.Away f₀ B₀ := hLoc₀
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨_, k, rfl⟩; rw [map_pow, map_mul]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := B₀) f₀).mul
        (IsLocalization.Away.algebraMap_isUnit f₀)).pow k
    · intro z; obtain ⟨⟨a, _, k, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f₀) z
      refine ⟨⟨a * f₀ ^ k, ⟨(f₀ * f₀) ^ k, k, rfl⟩⟩, ?_⟩
      dsimp only at hz ⊢; simp only [map_mul, map_pow, mul_pow] at hz ⊢
      linear_combination hz * algebraMap A B₀ f₀ ^ k
    · intro x₁ x₂ hx
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f₀) B₀).mp hx
      refine ⟨⟨(f₀ * f₀) ^ k, k, rfl⟩, ?_⟩; dsimp only at hk ⊢
      rw [mul_pow]; linear_combination f₀ ^ k * hk
  have hLoc11 : @IsLocalization.Away A _ (f₁ * f₁) B₁ _ φ₁.toAlgebra := by
    let _ : Algebra A B₁ := φ₁.toAlgebra
    have _ : IsLocalization.Away f₁ B₁ := hLoc₁
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨_, k, rfl⟩; rw [map_pow, map_mul]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := B₁) f₁).mul
        (IsLocalization.Away.algebraMap_isUnit f₁)).pow k
    · intro z; obtain ⟨⟨a, _, k, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f₁) z
      refine ⟨⟨a * f₁ ^ k, ⟨(f₁ * f₁) ^ k, k, rfl⟩⟩, ?_⟩
      dsimp only at hz ⊢; simp only [map_mul, map_pow, mul_pow] at hz ⊢
      linear_combination hz * algebraMap A B₁ f₁ ^ k
    · intro x₁ x₂ hx
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f₁) B₁).mp hx
      refine ⟨⟨(f₁ * f₁) ^ k, k, rfl⟩, ?_⟩; dsimp only at hk ⊢
      rw [mul_pow]; linear_combination f₁ ^ k * hk
  have hLoc10 : @IsLocalization.Away A _ (f₁ * f₀) B₀₁ _ φ₀₁.toAlgebra := by
    rwa [mul_comm f₁ f₀]
  let B : Bool → Type | false => B₀ | true => B₁
  let _ : ∀ i, CommRing (B i) | false => inferInstance | true => inferInstance
  let cB : ∀ i, ℂ →+* B i | false => c₀ | true => c₁
  let φ : ∀ i, A →+* B i | false => φ₀ | true => φ₁
  have hφ : ∀ i, (φ i).comp cA = cB i | false => hφ₀ | true => hφ₁
  let N : Bool → Type := fun i => PluriForms 2 2 (B i) (cB i)
  let _ : ∀ i, Module A (N i) := fun i => Module.compHom (N i) (φ i)
  let g : ∀ i, PluriForms 2 2 A cA →ₗ[A] N i := fun i =>
    { toAddHom := (pluriFormsMap 2 2 cA (cB i) (φ i) (hφ i)).toAddHom
      map_smul' := fun r m => (pluriFormsMap 2 2 cA (cB i) (φ i) (hφ i)).map_smulₛₗ r m }
  have hLM : ∀ i, IsLocalizedModule (Submonoid.powers (f i)) (g i)
    | false => isLocalizedModule_pluriFormsMap22 cA c₀ φ₀ hφ₀ _ hLoc₀ rfl (g false) fun _ => rfl
    | true => isLocalizedModule_pluriFormsMap22 cA c₁ φ₁ hφ₁ _ hLoc₁ rfl (g true) fun _ => rfl
  let B₂ : Bool → Bool → Type
    | false, false => B₀ | false, true => B₀₁ | true, false => B₀₁ | true, true => B₁
  let _ : ∀ i j, CommRing (B₂ i j)
    | false, false => inferInstance | false, true => inferInstance
    | true, false => inferInstance | true, true => inferInstance
  let cB₂ : ∀ i j, ℂ →+* B₂ i j
    | false, false => c₀ | false, true => c₀₁ | true, false => c₀₁ | true, true => c₁
  let φ₂ : ∀ i j, A →+* B₂ i j
    | false, false => φ₀ | false, true => φ₀₁ | true, false => φ₀₁ | true, true => φ₁
  have hφ₂ : ∀ i j, (φ₂ i j).comp cA = cB₂ i j
    | false, false => hφ₀ | false, true => hφ₀₁ | true, false => hφ₀₁ | true, true => hφ₁
  let N₂ : Bool → Bool → Type := fun i j => PluriForms 2 2 (B₂ i j) (cB₂ i j)
  let _ : ∀ i j, Module A (N₂ i j) := fun i j => Module.compHom (N₂ i j) (φ₂ i j)
  let g₂ : ∀ i j, PluriForms 2 2 A cA →ₗ[A] N₂ i j := fun i j =>
    { toAddHom := (pluriFormsMap 2 2 cA (cB₂ i j) (φ₂ i j) (hφ₂ i j)).toAddHom
      map_smul' := fun r m => (pluriFormsMap 2 2 _ _ _ _).map_smulₛₗ r m }
  have hLM₂ : ∀ i j, IsLocalizedModule (Submonoid.powers (f i * f j)) (g₂ i j)
    | false, false => isLocalizedModule_pluriFormsMap22 _ _ _ _ _ hLoc00 rfl _ fun _ => rfl
    | false, true => isLocalizedModule_pluriFormsMap22 _ _ _ _ _ hLoc₀₁ rfl _ fun _ => rfl
    | true, false => isLocalizedModule_pluriFormsMap22 _ _ _ _ _ hLoc10 rfl _ fun _ => rfl
    | true, true => isLocalizedModule_pluriFormsMap22 _ _ _ _ _ hLoc11 rfl _ fun _ => rfl
  let rL : ∀ i j, B i →+* B₂ i j
    | false, false => RingHom.id B₀ | false, true => ψ₀
    | true, false => ψ₁ | true, true => RingHom.id B₁
  have hrL : ∀ i j, (rL i j).comp (cB i) = cB₂ i j
    | false, false => rfl | false, true => hψ₀ | true, false => hψ₁ | true, true => rfl
  have hcL : ∀ i j, (rL i j).comp (φ i) = φ₂ i j
    | false, false => rfl | false, true => hc₀ | true, false => hc₁ | true, true => rfl
  let rR : ∀ i j, B j →+* B₂ i j
    | false, false => RingHom.id B₀ | false, true => ψ₁
    | true, false => ψ₀ | true, true => RingHom.id B₁
  have hrR : ∀ i j, (rR i j).comp (cB j) = cB₂ i j
    | false, false => rfl | false, true => hψ₁ | true, false => hψ₀ | true, true => rfl
  have hcR : ∀ i j, (rR i j).comp (φ j) = φ₂ i j
    | false, false => rfl | false, true => hc₁ | true, false => hc₀ | true, true => rfl
  let resL : ∀ i j, N i →ₗ[A] N₂ i j := fun i j =>
    { toAddHom := (pluriFormsMap 2 2 (cB i) (cB₂ i j) (rL i j) (hrL i j)).toAddHom
      map_smul' := fun r m =>
        ((pluriFormsMap 2 2 _ _ (rL i j) (hrL i j)).map_smulₛₗ (φ i r) m).trans
          (congrArg (· • _) (DFunLike.congr_fun (hcL i j) r)) }
  let resR : ∀ i j, N j →ₗ[A] N₂ i j := fun i j =>
    { toAddHom := (pluriFormsMap 2 2 (cB j) (cB₂ i j) (rR i j) (hrR i j)).toAddHom
      map_smul' := fun r m =>
        ((pluriFormsMap 2 2 _ _ (rR i j) (hrR i j)).map_smulₛₗ (φ j r) m).trans
          (congrArg (· • _) (DFunLike.congr_fun (hcR i j) r)) }
  have hgl := @localizedModule_gluing A (PluriForms 2 2 A cA) _ _ _ Bool _ f hsp
    N _ _ g hLM N₂ _ _ g₂ hLM₂ resL resR
    (fun i j x => (pluriFormsMap_comp' cA (cB i) (cB₂ i j) (φ i) (rL i j)
      (hφ i) (hrL i j) x).trans (pluriFormsMap_congr_hom _ _ (hcL i j) _ _ x))
    (fun i j x => (pluriFormsMap_comp' cA (cB j) (cB₂ i j) (φ j) (rR i j)
      (hφ j) (hrR i j) x).trans (pluriFormsMap_congr_hom _ _ (hcR i j) _ _ x))
  let y : ∀ i, N i | false => y₀ | true => y₁
  obtain ⟨x, hx⟩ := hgl.2 y fun i j => by
    cases i <;> cases j
    · rfl
    · exact hy
    · exact hy.symm
    · rfl
  refine ⟨x, ⟨hx false, hx true⟩, fun x' ⟨h0', h1'⟩ =>
    sub_eq_zero.mp (hgl.1 (x' - x) fun i => ?_)⟩
  rw [map_sub, sub_eq_zero]
  cases i
  · exact h0'.trans (hx false).symm
  · exact h1'.trans (hx true).symm

lemma pluriForms_isGen_pair {A B₀ B₁ : Type} [CommRing A] [CommRing B₀] [CommRing B₁]
    {cA : ℂ →+* A} {c₀ : ℂ →+* B₀} {c₁ : ℂ →+* B₁}
    (f₀ f₁ : A) (hspan : Ideal.span (Set.range ![f₀, f₁]) = ⊤)
    (φ₀ : A →+* B₀) (hφ₀ : φ₀.comp cA = c₀)
    (hLoc₀ : @IsLocalization.Away A _ f₀ B₀ _ φ₀.toAlgebra)
    (φ₁ : A →+* B₁) (hφ₁ : φ₁.comp cA = c₁)
    (hLoc₁ : @IsLocalization.Away A _ f₁ B₁ _ φ₁.toAlgebra)
    (σ : PluriForms 2 2 A cA)
    (hG₀ : IsFreeRankOneGenerator B₀ (pluriFormsMap 2 2 cA c₀ φ₀ hφ₀ σ))
    (hG₁ : IsFreeRankOneGenerator B₁ (pluriFormsMap 2 2 cA c₁ φ₁ hφ₁ σ)) :
    IsFreeRankOneGenerator A σ := by
  let f : Bool → A | false => f₀ | true => f₁
  have hsp : Ideal.span (Set.range f) = ⊤ := by
    have hr : Set.range f = Set.range ![f₀, f₁] := by
      ext a; constructor
      · rintro ⟨b, rfl⟩; cases b; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩
    rwa [hr]
  let B : Bool → Type | false => B₀ | true => B₁
  let _ : ∀ i, CommRing (B i) | false => inferInstance | true => inferInstance
  let cB : ∀ i, ℂ →+* B i | false => c₀ | true => c₁
  let φ : ∀ i, A →+* B i | false => φ₀ | true => φ₁
  have hφ : ∀ i, (φ i).comp cA = cB i | false => hφ₀ | true => hφ₁
  let _ : ∀ i, Algebra A (B i) := fun i => (φ i).toAlgebra
  have hLB : ∀ i, IsLocalization.Away (f i) (B i) | false => hLoc₀ | true => hLoc₁
  let N : Bool → Type := fun i => PluriForms 2 2 (B i) (cB i)
  let g : ∀ i, PluriForms 2 2 A cA →ₗ[A] N i := fun i =>
    { toAddHom := (pluriFormsMap 2 2 cA (cB i) (φ i) (hφ i)).toAddHom
      map_smul' := fun r m =>
        ((pluriFormsMap 2 2 _ _ _ _).map_smulₛₗ r m).trans (algebraMap_smul (B i) r _).symm }
  have hLM : ∀ i, IsLocalizedModule (Submonoid.powers (f i)) (g i) := fun i =>
    isLocalizedModule_pluriFormsMap22_of_smul cA (cB i) (φ i) (hφ i)
      (Submonoid.powers (f i)) (hLB i) (fun r y => algebraMap_smul (B i) r y) (g i) fun _ => rfl
  have hG : ∀ i, IsFreeRankOneGenerator (B i) (g i σ) | false => hG₀ | true => hG₁
  exact @isFreeRankOneGenerator_of_span_eq_top A (PluriForms 2 2 A cA) _ _ _ σ
    Bool _ f hsp N _ _ B _ _ _ _ hLB g hLM hG

lemma exists_unique_glued_sigmaX (W : schemeX.Opens) (hWA : IsAffineOpen W)
    (hWS : SmoothOfRelativeDimension 2 (W.ι ≫ pX)) :
    ∃! σ : PluriForms 2 2 Γ(schemeX, W) (sectionComplexHom pX W),
      pluriFormsMap 2 2 (sectionComplexHom pX W) (sectionComplexHom pX (W ⊓ openU0))
          (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
          (sectionComplexHom_map pX inf_le_left) σ =
        pluriFormsMap 2 2 (sectionComplexHom pX openU0) (sectionComplexHom pX (W ⊓ openU0))
          (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
          (sectionComplexHom_map pX inf_le_right) sigmaU0 ∧
      pluriFormsMap 2 2 (sectionComplexHom pX W) (sectionComplexHom pX (W ⊓ openU3))
          (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
          (sectionComplexHom_map pX inf_le_left) σ =
        pluriFormsMap 2 2 (sectionComplexHom pX openU3) (sectionComplexHom pX (W ⊓ openU3))
          (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
          (sectionComplexHom_map pX inf_le_right) sigmaU3 := by
  have hcr : ∀ {U1 U2 U3 : schemeX.Opens} (a : U1 ≤ U2) (b : U2 ≤ U3),
      (schemeX.presheaf.map (homOfLE a).op).hom.comp
        (schemeX.presheaf.map (homOfLE b).op).hom =
      (schemeX.presheaf.map (homOfLE (a.trans b)).op).hom := fun _ _ => by
    ext z; change (schemeX.presheaf.map _ ≫ schemeX.presheaf.map _).hom z = _
    rw [← Functor.map_comp]; rfl
  have hbo0 : W ⊓ openU0 = schemeX.basicOpen (baseToSecX W m0R) :=
    (affine_basicOpen_eq_inf_basicOpen W m0R).symm
  have hbo3 : W ⊓ openU3 = schemeX.basicOpen (baseToSecX W m3R) :=
    (affine_basicOpen_eq_inf_basicOpen W m3R).symm
  have hbo03 : W ⊓ openU0 ⊓ openU3 =
      schemeX.basicOpen (baseToSecX W m0R * baseToSecX W m3R) := by
    rw [schemeX.basicOpen_mul, ← hbo0, ← hbo3]
    ext x; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, ⟨a, c⟩⟩, fun ⟨⟨a, b⟩, ⟨_, c⟩⟩ => ⟨⟨a, b⟩, c⟩⟩
  have hle3 : W ⊓ openU0 ⊓ openU3 ≤ W ⊓ openU3 :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hle03 : W ⊓ openU0 ⊓ openU3 ≤ openU0 ⊓ openU3 :=
    le_inf (inf_le_left.trans inf_le_right) inf_le_right
  refine pluriForms_gluing_pair (baseToSecX W m0R) (baseToSecX W m3R)
    (span_m0_m3_eq_top_of_le W hWA (smoothOpen_le_U0_sup_U3 W hWS))
    _ (sectionComplexHom_map pX inf_le_left)
      (hWA.isLocalization_of_eq_basicOpen _ (homOfLE inf_le_left) hbo0)
    _ (sectionComplexHom_map pX inf_le_left)
      (hWA.isLocalization_of_eq_basicOpen _ (homOfLE inf_le_left) hbo3)
    _ (sectionComplexHom_map pX (inf_le_left.trans inf_le_left))
      (hWA.isLocalization_of_eq_basicOpen _ (homOfLE (inf_le_left.trans inf_le_left)) hbo03)
    _ (sectionComplexHom_map pX inf_le_left) (hcr _ _)
    _ (sectionComplexHom_map pX hle3) (hcr _ _)
    _ _ ?_
  have h1 := congrArg (pluriFormsMap 2 2 (sectionComplexHom pX (openU0 ⊓ openU3))
    (sectionComplexHom pX (W ⊓ openU0 ⊓ openU3))
    (schemeX.presheaf.map (homOfLE hle03).op).hom (sectionComplexHom_map pX hle03))
    sigmaU0_eq_sigmaU3_on_inter
  simp only [pluriFormsMap_comp'] at h1 ⊢
  exact (pluriFormsMap_congr_hom _ _ ((hcr _ _).trans (hcr _ _).symm) _ _ sigmaU0).trans
    (h1.trans (pluriFormsMap_congr_hom _ _ ((hcr _ _).trans (hcr _ _).symm) _ _ sigmaU3))

lemma isGen_glued_sigmaX (W : schemeX.Opens) (hWA : IsAffineOpen W)
    (hWS : SmoothOfRelativeDimension 2 (W.ι ≫ pX))
    (σ : PluriForms 2 2 Γ(schemeX, W) (sectionComplexHom pX W))
    (h0 : pluriFormsMap 2 2 (sectionComplexHom pX W) (sectionComplexHom pX (W ⊓ openU0))
      (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
      (sectionComplexHom_map pX inf_le_left) σ =
      pluriFormsMap 2 2 (sectionComplexHom pX openU0) (sectionComplexHom pX (W ⊓ openU0))
        (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map pX inf_le_right) sigmaU0)
    (h1 : pluriFormsMap 2 2 (sectionComplexHom pX W) (sectionComplexHom pX (W ⊓ openU3))
      (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
      (sectionComplexHom_map pX inf_le_left) σ =
      pluriFormsMap 2 2 (sectionComplexHom pX openU3) (sectionComplexHom pX (W ⊓ openU3))
        (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map pX inf_le_right) sigmaU3) :
    IsFreeRankOneGenerator Γ(schemeX, W) σ := by
  have hbo0 : W ⊓ openU0 = schemeX.basicOpen (baseToSecX W m0R) :=
    (affine_basicOpen_eq_inf_basicOpen W m0R).symm
  have hbo3 : W ⊓ openU3 = schemeX.basicOpen (baseToSecX W m3R) :=
    (affine_basicOpen_eq_inf_basicOpen W m3R).symm
  have hA0 : IsAffineOpen (W ⊓ openU0) := hbo0 ▸ hWA.basicOpen (baseToSecX W m0R)
  have hA3 : IsAffineOpen (W ⊓ openU3) := hbo3 ▸ hWA.basicOpen (baseToSecX W m3R)
  exact pluriForms_isGen_pair (baseToSecX W m0R) (baseToSecX W m3R)
    (span_m0_m3_eq_top_of_le W hWA (smoothOpen_le_U0_sup_U3 W hWS))
    _ (sectionComplexHom_map pX inf_le_left)
      (hWA.isLocalization_of_eq_basicOpen _ (homOfLE inf_le_left) hbo0)
    _ (sectionComplexHom_map pX inf_le_left)
      (hWA.isLocalization_of_eq_basicOpen _ (homOfLE inf_le_left) hbo3)
    σ
    (h0 ▸ isFreeRankOneGenerator_on_sub_affine pX
      (isAffineOpen_X_basicOpen m0R) hA0 inf_le_right sigmaU0_isGen)
    (h1 ▸ isFreeRankOneGenerator_on_sub_affine pX
      (isAffineOpen_X_basicOpen m3R) hA3 inf_le_right sigmaU3_isGen)

lemma map_glued_sigmaX (W₁ W₂ : schemeX.Opens) (hA₁ : IsAffineOpen W₁)
    (hA₂ : IsAffineOpen W₂) (hS₁ : SmoothOfRelativeDimension 2 (W₁.ι ≫ pX))
    (hS₂ : SmoothOfRelativeDimension 2 (W₂.ι ≫ pX)) (h₂₁ : W₂ ≤ W₁)
    (hφ : (schemeX.presheaf.map (homOfLE h₂₁).op).hom.comp (sectionComplexHom pX W₁) =
      sectionComplexHom pX W₂) :
    (exists_unique_glued_sigmaX W₂ hA₂ hS₂).choose =
      pluriFormsMap 2 2 (sectionComplexHom pX W₁) (sectionComplexHom pX W₂)
        (schemeX.presheaf.map (homOfLE h₂₁).op).hom hφ
        (exists_unique_glued_sigmaX W₁ hA₁ hS₁).choose := by
    have hcr : ∀ {U1 U2 U3 : schemeX.Opens} (a : U1 ≤ U2) (b : U2 ≤ U3),
        (schemeX.presheaf.map (homOfLE a).op).hom.comp
          (schemeX.presheaf.map (homOfLE b).op).hom =
        (schemeX.presheaf.map (homOfLE (a.trans b)).op).hom := fun _ _ => by
      ext z; change (schemeX.presheaf.map _ ≫ schemeX.presheaf.map _).hom z = _
      rw [← Functor.map_comp]; rfl
    have hres : ∀ (U : schemeX.Opens)
        (σ₁ : PluriForms 2 2 Γ(schemeX, W₁) (sectionComplexHom pX W₁))
        (σU : PluriForms 2 2 Γ(schemeX, U) (sectionComplexHom pX U)),
        pluriFormsMap 2 2 (sectionComplexHom pX W₁) (sectionComplexHom pX (W₁ ⊓ U))
          (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
          (sectionComplexHom_map pX inf_le_left) σ₁ =
          pluriFormsMap 2 2 (sectionComplexHom pX U) (sectionComplexHom pX (W₁ ⊓ U))
            (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
            (sectionComplexHom_map pX inf_le_right) σU →
        pluriFormsMap 2 2 (sectionComplexHom pX W₂) (sectionComplexHom pX (W₂ ⊓ U))
          (schemeX.presheaf.map (homOfLE inf_le_left).op).hom
          (sectionComplexHom_map pX inf_le_left)
          (pluriFormsMap 2 2 (sectionComplexHom pX W₁) (sectionComplexHom pX W₂)
            (schemeX.presheaf.map (homOfLE h₂₁).op).hom hφ σ₁) =
          pluriFormsMap 2 2 (sectionComplexHom pX U) (sectionComplexHom pX (W₂ ⊓ U))
            (schemeX.presheaf.map (homOfLE inf_le_right).op).hom
            (sectionComplexHom_map pX inf_le_right) σU := fun U σ₁ σU h => by
      have hle : W₂ ⊓ U ≤ W₁ ⊓ U := inf_le_inf_right U h₂₁
      have hc := congrArg (pluriFormsMap 2 2 (sectionComplexHom pX (W₁ ⊓ U))
        (sectionComplexHom pX (W₂ ⊓ U))
        (schemeX.presheaf.map (homOfLE hle).op).hom (sectionComplexHom_map pX hle)) h
      simp only [pluriFormsMap_comp'] at hc ⊢
      exact (pluriFormsMap_congr_hom _ _ ((hcr _ _).trans (hcr _ _).symm) _ _ σ₁).trans
        (hc.trans (pluriFormsMap_congr_hom _ _ (hcr _ _) _ _ σU))
    exact ((exists_unique_glued_sigmaX W₂ hA₂ hS₂).choose_spec.2 _
      ⟨hres openU0 _ sigmaU0 (exists_unique_glued_sigmaX W₁ hA₁ hS₁).choose_spec.1.1,
       hres openU3 _ sigmaU3 (exists_unique_glued_sigmaX W₁ hA₁ hS₁).choose_spec.1.2⟩).symm

noncomputable def globalPluriGen : LocalPluriCanonicalGen 2 2 schemeX pX ⊤ where
  hm := Nat.zero_lt_two
  sec W _ hWA hWS := (exists_unique_glued_sigmaX W hWA hWS).choose
  isGen W _ hWA hWS :=
    isGen_glued_sigmaX W hWA hWS _
      (exists_unique_glued_sigmaX W hWA hWS).choose_spec.1.1
      (exists_unique_glued_sigmaX W hWA hWS).choose_spec.1.2
  map_sec W₁ W₂ _ _ hA₁ hA₂ hS₁ hS₂ h₂₁ hφ :=
    map_glued_sigmaX W₁ W₂ hA₁ hA₂ hS₁ hS₂ h₂₁ hφ
lemma globalPluriGen_openU0 :
    globalPluriGen.sec openU0 le_top (isAffineOpen_X_basicOpen m0R) smooth2_openU0 = sigmaU0 := by
  have hu := (exists_unique_glued_sigmaX openU0 (isAffineOpen_X_basicOpen m0R)
    smooth2_openU0).choose_spec.1.1
  have hle : openU0 ≤ openU0 ⊓ openU0 := le_inf le_rfl le_rfl
  have hc := congrArg (pluriFormsMap 2 2 (sectionComplexHom pX (openU0 ⊓ openU0))
    (sectionComplexHom pX openU0)
    (schemeX.presheaf.map (homOfLE hle).op).hom (sectionComplexHom_map pX hle)) hu
  have hid : ∀ (a : openU0 ⊓ openU0 ≤ openU0),
      (schemeX.presheaf.map (homOfLE hle).op).hom.comp
        (schemeX.presheaf.map (homOfLE a).op).hom = RingHom.id Γ(schemeX, openU0) := fun _ => by
    ext z; change (schemeX.presheaf.map _ ≫ schemeX.presheaf.map _).hom z = z
    rw [← Functor.map_comp,
      show (homOfLE _).op ≫ (homOfLE hle).op = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]; rfl
  have hsimp : ∀ (a : openU0 ⊓ openU0 ≤ openU0)
      (s : PluriForms 2 2 Γ(schemeX, openU0) (sectionComplexHom pX openU0)),
      pluriFormsMap 2 2 (sectionComplexHom pX (openU0 ⊓ openU0)) (sectionComplexHom pX openU0)
        (schemeX.presheaf.map (homOfLE hle).op).hom (sectionComplexHom_map pX hle)
        (pluriFormsMap 2 2 (sectionComplexHom pX openU0) (sectionComplexHom pX (openU0 ⊓ openU0))
          (schemeX.presheaf.map (homOfLE a).op).hom (sectionComplexHom_map pX a) s) = s :=
    fun a s => (pluriFormsMap_comp' (sectionComplexHom pX _) (sectionComplexHom pX _)
      (sectionComplexHom pX _) _ _ _ _ s).trans
      ((pluriFormsMap_congr_hom _ _ (hid a) _ rfl s).trans
        (pluriFormsMap_id (sectionComplexHom pX openU0) s))
  exact (hsimp inf_le_left _).symm.trans (hc.trans (hsimp inf_le_right sigmaU0))
lemma isQGorenstein_X : IsQGorenstein 2 schemeX pX :=
  fun _ => ⟨⊤, 2, trivial, ⟨globalPluriGen⟩⟩

-- ============================================================================
-- Part C: The non-minimal resolution `π : Y = Proj reesGrad ⟶ X`
-- ============================================================================

noncomputable abbrev schemeY : Scheme.{0} :=
  Proj reesGrad

noncomputable def zeroSpecIso : Spec (CommRingCat.of (↥(reesGrad 0))) ≅ schemeX :=
  Scheme.Spec.mapIso reesZeroEquiv.symm.toRingEquiv.toCommRingCatIso.op

noncomputable def piHom : schemeY ⟶ schemeX :=
  Proj.toSpecZero reesGrad ≫ zeroSpecIso.hom

noncomputable def pY : schemeY ⟶ complexBase :=
  piHom ≫ pX

noncomputable def chartOpen (i : Fin 4) : schemeY.Opens :=
  Proj.basicOpen reesGrad (genT i)

lemma iSup_chartOpen : (⨆ i : Fin 4, chartOpen i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' reesGrad genT (fun i => ⟨1, genT_mem_one i⟩) adjoin_genT_eq_top

lemma isAffineOpen_chartOpen (i : Fin 4) : IsAffineOpen (chartOpen i) :=
  Proj.isAffineOpen_basicOpen reesGrad (genT i) (genT_mem_one i) Nat.one_pos

noncomputable def chartAwayRingEquiv (i : Fin 4) :
    HomogeneousLocalization.Away reesGrad (genT i) ≃+* Γ(schemeY, chartOpen i) :=
  (Proj.basicOpenIsoAway reesGrad (genT i) (genT_mem_one i) Nat.one_pos).commRingCatIsoToRingEquiv

lemma awayToSection_fromBase (i : Fin 4) (r : BaseRing) :
    chartAwayRingEquiv i (HomogeneousLocalization.fromZeroRingHom reesGrad
      (Submonoid.powers (genT i)) (reesZeroEquiv.symm r)) =
    (piHom.appLE ⊤ (chartOpen i) (fun _ _ => trivial)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom r) := by
  have hcomm := Proj.awayι_toSpecZero reesGrad (genT i) (genT_mem_one i) Nat.one_pos
  have hpi : Proj.awayι reesGrad (genT i) (genT_mem_one i) Nat.one_pos ≫ piHom =
      Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom reesGrad
        (Submonoid.powers (genT i))).comp
        reesZeroEquiv.symm.toRingHom)) := by
    change (Proj.awayι reesGrad (genT i) (genT_mem_one i) Nat.one_pos ≫
      Proj.toSpecZero reesGrad) ≫ Spec.map (CommRingCat.ofHom reesZeroEquiv.symm.toRingHom) = _
    rw [hcomm, ← Spec.map_comp]; rfl
  have happ := congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv ≫ f.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away reesGrad (genT i)))).hom) hpi
  have hR : ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv ≫
      (Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom reesGrad
        (Submonoid.powers (genT i))).comp reesZeroEquiv.symm.toRingHom))).appTop ≫
      (Scheme.ΓSpecIso _).hom).hom r =
      HomogeneousLocalization.fromZeroRingHom reesGrad
        (Submonoid.powers (genT i)) (reesZeroEquiv.symm r) := by
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]; rfl
  have h1 := congrArg (fun g => chartAwayRingEquiv i (g.hom r)) happ.symm
  rw [hR] at h1
  rw [h1]
  have hbs := Proj.basicOpenToSpec_app_top reesGrad (genT i)
  change (Proj.awayToSection reesGrad (genT i)).hom
      (((Scheme.ΓSpecIso _).inv ≫ piHom.appTop ≫
        (Proj.awayι reesGrad (genT i) (genT_mem_one i) Nat.one_pos).appTop ≫
        (Scheme.ΓSpecIso _).hom).hom r) = _
  simp only [Proj.awayι, Scheme.Hom.comp_appTop, Category.assoc]
  change (((Scheme.ΓSpecIso _).inv ≫ piHom.appTop ≫ (chartOpen i).ι.appTop ≫
    (Proj.basicOpenIsoSpec reesGrad (genT i) (genT_mem_one i) Nat.one_pos).inv.appTop ≫
    (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection reesGrad (genT i)).hom) r = _
  let U0 := Proj.basicOpen reesGrad (genT i)
  have hinv : (Proj.basicOpenIsoSpec reesGrad (genT i) (genT_mem_one i) Nat.one_pos).inv.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away reesGrad (genT i)))).hom ≫
      Proj.awayToSection reesGrad (genT i) = U0.topIso.hom := by
    let bIso := Proj.basicOpenIsoSpec reesGrad (genT i) (genT_mem_one i) Nat.one_pos
    have h2 : bIso.hom.appTop = (Scheme.ΓSpecIso _).hom ≫
        Proj.awayToSection reesGrad (genT i) ≫ U0.topIso.inv := hbs
    have h3 : bIso.inv.appTop ≫ bIso.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    calc bIso.inv.appTop ≫ (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection reesGrad (genT i)
        = bIso.inv.appTop ≫ ((Scheme.ΓSpecIso _).hom ≫
            Proj.awayToSection reesGrad (genT i) ≫ U0.topIso.inv) ≫ U0.topIso.hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (bIso.inv.appTop ≫ bIso.hom.appTop) ≫ U0.topIso.hom := by rw [← h2, Category.assoc]
      _ = U0.topIso.hom := by rw [h3, Category.id_comp]
  have hinv_a : ∀ x : Γ(U0, ⊤), (Proj.awayToSection reesGrad (genT i)).hom
      ((Scheme.ΓSpecIso _).hom.hom
        ((Proj.basicOpenIsoSpec reesGrad (genT i) (genT_mem_one i) Nat.one_pos).inv.appTop.hom x)) =
      U0.topIso.hom.hom x := fun x => congrArg (fun g => g.hom x) hinv
  refine (hinv_a (U0.ι.appTop.hom (piHom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom r)))).trans ?_
  change (U0.ι.appTop ≫ U0.topIso.hom).hom (piHom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom r)) =
    (piHom.app ⊤ ≫ schemeY.presheaf.map (homOfLE _).op).hom ((Scheme.ΓSpecIso _).inv.hom r)
  have htop : ∀ {Z : Scheme} (V : Z.Opens),
      V.ι.appTop ≫ V.topIso.hom = Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op :=
    fun {Z} V => by
    change V.ι.app ⊤ ≫ Z.presheaf.map (eqToHom V.ι_image_top.symm).op = _
    exact (Z.presheaf.map_comp _ _).symm
  rw [htop U0]; rfl

lemma chartAwayRingEquiv_complex (i : Fin 4) :
    (chartAwayRingEquiv i).toRingHom.comp
      (algebraMap ℂ (HomogeneousLocalization.Away reesGrad (genT i))) =
    sectionComplexHom pY (chartOpen i) := by
  ext c
  have h1 := awayToSection_fromBase i (algebraMap ℂ BaseRing c)
  have h0 : reesZeroEquiv.symm (algebraMap ℂ BaseRing c) = complexToRees0 c :=
    reesZeroEquiv.symm.commutes c
  rw [h0] at h1
  change (chartAwayRingEquiv i)
    ((HomogeneousLocalization.fromZeroRingHom reesGrad (Submonoid.powers (genT i)))
      (complexToRees0 c)) = _
  rw [h1]
  have h2 := DFunLike.congr_fun (sectionComplexHom_appLE pX pY piHom rfl
    (show chartOpen i ≤ piHom ⁻¹ᵁ ⊤ from fun _ _ => trivial)) c
  rw [← h2]
  exact congrArg (piHom.appLE ⊤ (chartOpen i) _).hom
    (DFunLike.congr_fun (sectionComplexHom_spec (A := BaseRing)) c).symm

noncomputable def chartPolyAlgEquiv (i : Fin 4) :
    @AlgEquiv ℂ Poly2 Γ(schemeY, chartOpen i) _ _ _ _
      (sectionComplexHom pY (chartOpen i)).toAlgebra := by
  let _ : Algebra ℂ Γ(schemeY, chartOpen i) := (sectionComplexHom pY (chartOpen i)).toAlgebra
  exact AlgEquiv.ofRingEquiv
    (f := (polyToChartEquiv i).toRingEquiv.trans (chartAwayRingEquiv i)) fun c => by
      change chartAwayRingEquiv i (polyToChartEquiv i (algebraMap ℂ Poly2 c)) =
        sectionComplexHom pY (chartOpen i) c
      rw [(polyToChartEquiv i).commutes]
      exact DFunLike.congr_fun (chartAwayRingEquiv_complex i) c

noncomputable def chartPolyRingEquiv (i : Fin 4) : Poly2 ≃+* Γ(schemeY, chartOpen i) :=
  (polyToChartEquiv i).toRingEquiv.trans (chartAwayRingEquiv i)

lemma chartPolyRingEquiv_complex (i : Fin 4) (c : ℂ) :
    chartPolyRingEquiv i (algebraMap ℂ Poly2 c) = sectionComplexHom pY (chartOpen i) c := by
  change chartAwayRingEquiv i (polyToChartEquiv i (algebraMap ℂ Poly2 c)) = _
  rw [(polyToChartEquiv i).commutes]
  exact DFunLike.congr_fun (chartAwayRingEquiv_complex i) c

lemma isProper_piHom : IsProper piHom := by
  unfold piHom
  infer_instance

lemma isSmooth2_pY : SmoothOfRelativeDimension 2 pY := by
  refine smooth2_of_affine_std pY fun y => ?_
  have hy : y ∈ (⨆ i : Fin 4, chartOpen i) := by rw [iSup_chartOpen]; trivial
  obtain ⟨i, hyi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  refine ⟨chartOpen i, isAffineOpen_chartOpen i, hyi, ?_⟩
  let _ : Algebra ℂ Γ(schemeY, chartOpen i) := (sectionComplexHom pY (chartOpen i)).toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Poly2 := isStandardSmooth2_poly2
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 2) (chartPolyAlgEquiv i)

lemma chartOverlap_nonempty (i j : Fin 4) :
    ((chartOpen i ⊓ chartOpen j : schemeY.Opens) : Set schemeY).Nonempty := by
  let ev1 : Poly2 →+* ℂ := (MvPolynomial.aeval (R := ℂ) ![(1 : ℂ), (1 : ℂ)]).toRingHom
  let I : Ideal (HomogeneousLocalization.Away reesGrad (genT i)) :=
    RingHom.ker (ev1.comp (polyToChartEquiv i).symm.toRingHom)
  have hMax : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c =>
    ⟨polyToChartEquiv i (MvPolynomial.C c), by simp [ev1]⟩
  let pt : Spec (CommRingCat.of (HomogeneousLocalization.Away reesGrad (genT i))) :=
    ⟨I, hMax.isPrime⟩
  let y : schemeY := (Proj.awayι reesGrad (genT i) (genT_mem_one i) Nat.one_pos).base pt
  have hyi : y ∈ chartOpen i := by
    have hr := Proj.opensRange_awayι reesGrad (genT i) (genT_mem_one i) Nat.one_pos
    exact hr.le ⟨pt, rfl⟩
  have hyj : y ∈ chartOpen j := by
    have hmem : pt ∈ (Proj.awayι reesGrad (genT i) (genT_mem_one i) Nat.one_pos) ⁻¹ᵁ
        chartOpen j := by
      have hpre := Proj.awayι_preimage_basicOpen reesGrad (genT_mem_one i) Nat.one_pos
        (genT_mem_one j) Nat.one_pos
      have helem : HomogeneousLocalization.Away.isLocalizationElem
          (genT_mem_one i) (genT_mem_one j) = ratioT i j :=
        HomogeneousLocalization.val_injective _ (by
          change Localization.mk (genT j ^ 1)
              (⟨genT i ^ 1, 1, rfl⟩ : Submonoid.powers (genT i)) =
            Localization.mk (genT j) (⟨genT i, 1, pow_one _⟩ : Submonoid.powers (genT i))
          simp only [pow_one])
      refine (SetLike.ext_iff.mp hpre pt).mpr ?_
      change HomogeneousLocalization.Away.isLocalizationElem
        (genT_mem_one i) (genT_mem_one j) ∉ I
      rw [helem]
      exact (by
      change ev1 ((polyToChartEquiv i).symm (ratioT i j)) ≠ 0
      -- Every `ratioT i j` is a monomial `e_i^α f_i^β`, which evaluates to `1` under `ev1`!
      have hmon : ∃ α β : ℕ, ratioT i j = polyToChartEquiv i (pU ^ α * pV ^ β) := by
        have h : ∀ (α β : ℕ),
            (α : ℤ) * cEA i + (β : ℤ) * cFA i = (tExpA j : ℤ) - (tExpA i : ℤ) →
            (α : ℤ) * cEB i + (β : ℤ) * cFB i = (tExpB j : ℤ) - (tExpB i : ℤ) →
            ratioT i j = polyToChartEquiv i (pU ^ α * pV ^ β) := fun α β ha hb =>
          chartToLaurent_injective i (by
            change chartToLaurent i (ratioT i j) =
              chartToLaurent i (polyToChart i (pU ^ α * pV ^ β))
            rw [chartToLaurent_ratioT, chartToLaurent_polyToChart_mon, ha, hb])
        fin_cases i <;> fin_cases j
        · exact ⟨0, 0, h 0 0 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨1, 0, h 1 0 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨5, 1, h 5 1 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨8, 2, h 8 2 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨0, 1, h 0 1 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨0, 0, h 0 0 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨1, 0, h 1 0 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨2, 1, h 2 1 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨1, 2, h 1 2 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨0, 1, h 0 1 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨0, 0, h 0 0 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨1, 0, h 1 0 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨2, 8, h 2 8 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨1, 5, h 1 5 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨0, 1, h 0 1 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
        · exact ⟨0, 0, h 0 0 (by norm_num [cEA, cEB, cFA, cFB, tExpA, tExpB]) (by norm_num [cEA,
            cEB, cFA, cFB, tExpA, tExpB])⟩
      obtain ⟨α, β, hαβ⟩ := hmon
      rw [hαβ, AlgEquiv.symm_apply_apply]
      simp [ev1, pU, pV])
    exact hmem
  exact ⟨y, hyi, hyj⟩

lemma isIntegral_schemeY : IsIntegral schemeY := by
  have hIntC : ∀ i : Fin 4, IsIntegral (chartOpen i).toScheme := fun i => by
    have _ : IsAffine (chartOpen i).toScheme := isAffineOpen_chartOpen i
    have _ : Nonempty (chartOpen i).toScheme := (chartOverlap_nonempty i i).elim fun y hy => ⟨⟨y,
      hy.1⟩⟩
    have _ : IsDomain Γ((chartOpen i).toScheme, ⊤) :=
      ((chartPolyRingEquiv i).trans
        (chartOpen i).topIso.symm.commRingCatIsoToRingEquiv).symm.toMulEquiv.isDomain Poly2
    exact isIntegral_of_isAffine_of_isDomain (X := (chartOpen i).toScheme)
  have hIrrC : ∀ i : Fin 4, IsIrreducible ((chartOpen i : schemeY.Opens) : Set schemeY) :=
    fun i => by
      have h : IrreducibleSpace (chartOpen i).toScheme := inferInstance
      have himg : ((chartOpen i : schemeY.Opens) : Set schemeY) =
          Set.range (chartOpen i).ι.base := by
        ext x; exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩
      rw [himg, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (chartOpen i).toScheme).image
        (chartOpen i).ι.base (chartOpen i).ι.continuous.continuousOn
  have hIrr : IrreducibleSpace schemeY :=
    { isPreirreducible_univ := fun U V hUo hVo ⟨u, _, huU⟩ ⟨v, _, hvV⟩ => by
        obtain ⟨i, hui⟩ := TopologicalSpace.Opens.mem_iSup.mp
          (show u ∈ ⨆ k, chartOpen k by rw [iSup_chartOpen]; trivial)
        obtain ⟨j, hvj⟩ := TopologicalSpace.Opens.mem_iSup.mp
          (show v ∈ ⨆ k, chartOpen k by rw [iSup_chartOpen]; trivial)
        have hUiC : ((chartOpen i : Set schemeY) ∩ (U ∩ chartOpen j)).Nonempty :=
          (hIrrC i).2 U (chartOpen j) hUo (chartOpen j).isOpen ⟨u, hui, huU⟩
            (chartOverlap_nonempty i j)
        have hVjC : ((chartOpen j : Set schemeY) ∩ (V ∩ chartOpen i)).Nonempty :=
          (hIrrC j).2 V (chartOpen i) hVo (chartOpen i).isOpen ⟨v, hvj, hvV⟩
            (chartOverlap_nonempty j i)
        obtain ⟨w, hwi, hwU, hwj⟩ := hUiC
        obtain ⟨z, hzj, hzV, hzi⟩ := hVjC
        obtain ⟨q, hqi, ⟨hqU, _⟩, ⟨hqV, _⟩⟩ :=
          (hIrrC i).2 (U ∩ chartOpen j) (V ∩ chartOpen j)
            (hUo.inter (chartOpen j).isOpen) (hVo.inter (chartOpen j).isOpen)
            ⟨w, hwi, hwU, hwj⟩ ⟨z, hzi, hzV, hzj⟩
        exact ⟨q, trivial, hqU, hqV⟩
      toNonempty := (chartOverlap_nonempty 0 0).nonempty }
  have hRedStalk : ∀ y : schemeY, IsReduced (schemeY.presheaf.stalk y) := fun y => by
    obtain ⟨i, hyi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show y ∈ ⨆ k, chartOpen k by rw [iSup_chartOpen]; trivial)
    let hA := isAffineOpen_chartOpen i
    let _ : Algebra ℂ Γ(schemeY, chartOpen i) := (sectionComplexHom pY (chartOpen i)).toAlgebra
    have _ : IsDomain Γ(schemeY, chartOpen i) :=
      (chartPolyAlgEquiv i).symm.toRingEquiv.toMulEquiv.isDomain Poly2
    let _ : Algebra Γ(schemeY, chartOpen i) (schemeY.presheaf.stalk y) :=
      (schemeY.presheaf.germ (chartOpen i) y hyi).hom.toAlgebra
    have _ : IsLocalization.AtPrime (schemeY.presheaf.stalk y)
        (hA.primeIdealOf ⟨y, hyi⟩).asIdeal := hA.isLocalization_stalk ⟨y, hyi⟩
    have _ : IsDomain (schemeY.presheaf.stalk y) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (schemeY.presheaf.stalk y)
        (M := (hA.primeIdealOf ⟨y, hyi⟩).asIdeal.primeCompl)
        fun s hs => mem_nonZeroDivisors_of_ne_zero fun h0 =>
          hs (h0 ▸ (hA.primeIdealOf ⟨y, hyi⟩).asIdeal.zero_mem)
    infer_instance
  have _ : IsReduced schemeY := isReduced_of_isReduced_stalk schemeY
  exact isIntegral_of_irreducibleSpace_of_isReduced schemeY

lemma isSmoothComplexVariety_Y : IsSmoothComplexVariety 2 schemeY pY := by
  have _ : IsProper piHom := isProper_piHom
  have ⟨_, hLFTX, hQCX, hSepX, _, _⟩ := isNormalComplexVariety_X
  unfold pY
  exact ⟨isIntegral_schemeY, inferInstance, inferInstance, inferInstance, isSmooth2_pY⟩

lemma mem_piHom_of_reesFromBase_mem {y : schemeY} {r : BaseRing}
    (hr : reesFromBase r ∈ y.asHomogeneousIdeal) : r ∈ (piHom.base y).asIdeal := by
  obtain ⟨k, hyk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show y ∈ ⨆ l, chartOpen l by rw [iSup_chartOpen]; trivial)
  obtain ⟨pt, hpt_eq⟩ :=
    (Proj.opensRange_awayι reesGrad (genT k) (genT_mem_one k) Nat.one_pos).ge hyk
  have hrk_deg : reesFromBase r * genT k ∈ reesGrad 1 := by
    simpa using SetLike.mul_mem_graded (reesFromBase_mem_zero r) (genT_mem_one k)
  have hpre := Proj.awayι_preimage_basicOpen reesGrad (genT_mem_one k) Nat.one_pos
    hrk_deg Nat.one_pos
  have hnot : pt ∉ (Proj.awayι reesGrad (genT k) (genT_mem_one k) Nat.one_pos) ⁻¹ᵁ
      Proj.basicOpen reesGrad (reesFromBase r * genT k) := fun hmem => by
    have hmem' : (Proj.awayι reesGrad (genT k) (genT_mem_one k) Nat.one_pos).base pt ∈
        Proj.basicOpen reesGrad (reesFromBase r * genT k) := hmem
    rw [hpt_eq] at hmem'
    exact hmem' (y.asHomogeneousIdeal.toIdeal.mul_mem_right (genT k) hr)
  rw [hpre] at hnot
  have hin : HomogeneousLocalization.Away.isLocalizationElem (genT_mem_one k) hrk_deg ∈
      pt.asIdeal := by
    by_contra hc; exact hnot hc
  have hmk : HomogeneousLocalization.Away.isLocalizationElem (genT_mem_one k) hrk_deg =
      HomogeneousLocalization.fromZeroRingHom reesGrad (Submonoid.powers (genT k))
        ⟨reesFromBase r, reesFromBase_mem_zero r⟩ := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk ((reesFromBase r * genT k) ^ 1)
        (⟨genT k ^ 1, 1, rfl⟩ : Submonoid.powers (genT k)) =
      Localization.mk (reesFromBase r) (1 : Submonoid.powers (genT k))
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  rw [hmk] at hin
  rw [← hpt_eq]
  have hcomm := congrArg (fun f => f.base pt)
    (Proj.awayι_toSpecZero reesGrad (genT k) (genT_mem_one k) Nat.one_pos)
  have h1 : (⟨reesFromBase r, reesFromBase_mem_zero r⟩ : ↥(reesGrad 0)) ∈
      ((Proj.awayι reesGrad (genT k) (genT_mem_one k) Nat.one_pos ≫
        Proj.toSpecZero reesGrad).base pt).asIdeal := by
    rw [hcomm]; exact hin
  exact h1

lemma preimage_openU0_le_chart0 : piHom ⁻¹ᵁ openU0 ≤ chartOpen 0 := by
  intro y hy
  by_contra hy0
  have hT0 : genT 0 ∈ y.asHomogeneousIdeal.toIdeal := by by_contra h; exact hy0 h
  have hm0_not : reesFromBase m0R ∉ y.asHomogeneousIdeal.toIdeal :=
    fun hm0 => hy (mem_piHom_of_reesFromBase_mem hm0)
  have hall : ∀ j : Fin 4, genT j ∈ y.asHomogeneousIdeal.toIdeal := fun j => by
    have hmk : ∀ k : Fin 5, rawGen 0 * rawTPoly j = rawGen k * rawTPoly 0 →
        reesFromBase m0R * genT j = reesFromBase (genR k) * genT 0 := fun k hk =>
      Subtype.ext (by
        change Polynomial.C (rawGen 0) * Polynomial.monomial 1 (rawTPoly j) =
          Polynomial.C (rawGen k) * Polynomial.monomial 1 (rawTPoly 0)
        rw [Polynomial.C_mul_monomial, Polynomial.C_mul_monomial, hk])
    have ⟨k, hk⟩ : ∃ k : Fin 5, reesFromBase m0R * genT j = reesFromBase (genR k) * genT 0 := by
      fin_cases j
      · exact ⟨0, hmk 0 rfl⟩
      · exact ⟨1, hmk 1 (by dsimp only [rawGen, rawTPoly, tToGen]; ring)⟩
      · exact ⟨3, hmk 3 (by dsimp only [rawGen, rawTPoly, tToGen]; ring)⟩
      · exact ⟨4, hmk 4 (by dsimp only [rawGen, rawTPoly, tToGen]; ring)⟩
    have hmem : reesFromBase m0R * genT j ∈ y.asHomogeneousIdeal.toIdeal :=
      hk ▸ y.asHomogeneousIdeal.toIdeal.mul_mem_left _ hT0
    exact (y.isPrime.mem_or_mem hmem).resolve_left hm0_not
  obtain ⟨j, hyj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show y ∈ ⨆ k, chartOpen k by rw [iSup_chartOpen]; trivial)
  exact hyj (hall j)

lemma preimage_openU3_le_chart3 : piHom ⁻¹ᵁ openU3 ≤ chartOpen 3 := by
  intro y hy
  by_contra hy3
  have hT3 : genT 3 ∈ y.asHomogeneousIdeal.toIdeal := by by_contra h; exact hy3 h
  have hm3_not : reesFromBase m3R ∉ y.asHomogeneousIdeal.toIdeal :=
    fun hm3 => hy (mem_piHom_of_reesFromBase_mem hm3)
  have hall : ∀ j : Fin 4, genT j ∈ y.asHomogeneousIdeal.toIdeal := fun j => by
    have hmk : ∀ k : Fin 5, rawGen 4 * rawTPoly j = rawGen k * rawTPoly 3 →
        reesFromBase m3R * genT j = reesFromBase (genR k) * genT 3 := fun k hk =>
      Subtype.ext (by
        change Polynomial.C (rawGen 4) * Polynomial.monomial 1 (rawTPoly j) =
          Polynomial.C (rawGen k) * Polynomial.monomial 1 (rawTPoly 3)
        rw [Polynomial.C_mul_monomial, Polynomial.C_mul_monomial, hk])
    have ⟨k, hk⟩ : ∃ k : Fin 5, reesFromBase m3R * genT j = reesFromBase (genR k) * genT 3 := by
      fin_cases j
      · exact ⟨0, hmk 0 (by dsimp only [rawGen, rawTPoly, tToGen]; ring)⟩
      · exact ⟨1, hmk 1 (by dsimp only [rawGen, rawTPoly, tToGen]; ring)⟩
      · exact ⟨3, hmk 3 (by dsimp only [rawGen, rawTPoly, tToGen]; ring)⟩
      · exact ⟨4, hmk 4 rfl⟩
    have hmem : reesFromBase m3R * genT j ∈ y.asHomogeneousIdeal.toIdeal :=
      hk ▸ y.asHomogeneousIdeal.toIdeal.mul_mem_left _ hT3
    exact (y.isPrime.mem_or_mem hmem).resolve_left hm3_not
  obtain ⟨j, hyj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show y ∈ ⨆ k, chartOpen k by rw [iSup_chartOpen]; trivial)
  exact hyj (hall j)

noncomputable def fromBaseChart (i : Fin 4) (r : BaseRing) : Γ(schemeY, chartOpen i) :=
  chartAwayRingEquiv i (HomogeneousLocalization.fromZeroRingHom reesGrad
    (Submonoid.powers (genT i)) (reesZeroEquiv.symm r))

lemma basicOpen_fromBaseChart (i : Fin 4) (r : BaseRing) :
    schemeY.basicOpen (fromBaseChart i r) = chartOpen i ⊓ piHom ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
  let eTop : BaseRing ≃+* Γ(schemeX, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).symm.commRingCatIsoToRingEquiv
  have hfb : fromBaseChart i r =
      (piHom.appLE ⊤ (chartOpen i) (fun _ _ => trivial)).hom (eTop r) :=
    awayToSection_fromBase i r
  have hfb' : fromBaseChart i r =
      (schemeY.presheaf.map (homOfLE (fun _ _ => trivial : chartOpen i ≤ piHom ⁻¹ᵁ ⊤)).op).hom
        ((piHom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom r)) :=
    awayToSection_fromBase i r
  rw [hfb', schemeY.basicOpen_res, ← piHom.preimage_basicOpen, ← basicOpen_X_eq r]; rfl

lemma isIso_morphismRestrict_of_affine_bij {U : schemeX.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (piHom ⁻¹ᵁ U))
    (hbij : Function.Bijective (piHom.app U).hom) :
    IsIso (piHom ∣_ U) := by
  have _ : IsAffine (piHom ⁻¹ᵁ U).toScheme := hV
  have _ : IsAffine U.toScheme := hU
  have _ : IsIso (piHom.app U) :=
    (ConcreteCategory.isIso_iff_bijective (piHom.app U)).mpr hbij
  have _ : IsIso (piHom ∣_ U).appTop := by
    change IsIso ((piHom ∣_ U).app ⊤)
    rw [morphismRestrict_app]
    have hpre : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
      ext x; exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
    have hI : IsIso (piHom.app (U.ι ''ᵁ ⊤)) :=
      hpre.symm ▸ (inferInstance : IsIso (piHom.app U))
    have hE : ∀ {V₁ V₂ : schemeY.Opens} (h : V₁ = V₂),
        IsIso (schemeY.presheaf.map (eqToHom h).op) :=
      fun h => (schemeY.presheaf.mapIso (eqToIso h).op).isIso_hom
    exact IsIso.comp_isIso' hI (hE _)
  have hfac : piHom ∣_ U =
      (piHom ⁻¹ᵁ U).toScheme.isoSpec.hom ≫ Spec.map (piHom ∣_ U).appTop ≫
        U.toScheme.isoSpec.inv := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr (Scheme.isoSpec_hom_naturality (piHom ∣_ U)).symm
  rw [hfac]
  have _ : IsIso (Spec.map (piHom ∣_ U).appTop) :=
    (Scheme.Spec.mapIso (asIso (piHom ∣_ U).appTop).op).isIso_hom
  infer_instance

lemma isIso_piHom_openU0 : IsIso (piHom ∣_ openU0) := by
  have heq : piHom ⁻¹ᵁ openU0 = schemeY.basicOpen (fromBaseChart 0 m0R) := by
    rw [basicOpen_fromBaseChart]
    exact (inf_eq_right.mpr preimage_openU0_le_chart0).symm
  have hVA : IsAffineOpen (piHom ⁻¹ᵁ openU0) :=
    heq ▸ (isAffineOpen_chartOpen 0).basicOpen (fromBaseChart 0 m0R)
  refine isIso_morphismRestrict_of_affine_bij (isAffineOpen_X_basicOpen m0R) hVA ?_
  -- `fromBaseChart 0 m0R = chartPolyRingEquiv 0 pV`, and `chartOpen 0 ≅ Spec Poly2`!
  let A := Γ(schemeY, chartOpen 0)
  let B := Γ(schemeY, piHom ⁻¹ᵁ openU0)
  let resAB : A →+* B := (schemeY.presheaf.map (homOfLE preimage_openU0_le_chart0).op).hom
  have hLocB : @IsLocalization.Away A _ (fromBaseChart 0 m0R) B _ resAB.toAlgebra :=
    (isAffineOpen_chartOpen 0).isLocalization_of_eq_basicOpen (fromBaseChart 0 m0R)
      (homOfLE preimage_openU0_le_chart0) heq
  let _ : Algebra A B := resAB.toAlgebra
  let φ : BaseRing →+* B := (piHom.app openU0).hom.comp (baseToSecX openU0)
  have hφ : ∀ r : BaseRing, φ r = resAB (fromBaseChart 0 r) := fun r => by
    have h1 := awayToSection_fromBase 0 r
    change (piHom.app openU0).hom
      ((schemeX.presheaf.map (homOfLE (le_top : openU0 ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso _).inv.hom r)) = resAB (fromBaseChart 0 r)
    rw [show fromBaseChart 0 r = _ from h1]
    simp only [resAB, Scheme.Hom.appLE, ← CommRingCat.comp_apply, Category.assoc]
    have hn := piHom.naturality (homOfLE (le_top : openU0 ≤ ⊤)).op
    have hmap : schemeY.presheaf.map (homOfLE (show chartOpen 0 ≤ piHom ⁻¹ᵁ ⊤ from
          fun _ _ => trivial)).op ≫
        schemeY.presheaf.map (homOfLE preimage_openU0_le_chart0).op =
        schemeY.presheaf.map ((TopologicalSpace.Opens.map piHom.base).map
          (homOfLE (le_top : openU0 ≤ ⊤))).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg (fun g => g.hom ((Scheme.ΓSpecIso _).inv.hom r))
      (hn.trans (by
        have h' : piHom.app ⊤ ≫ schemeY.presheaf.map
            ((TopologicalSpace.Opens.map piHom.base).map (homOfLE (le_top : openU0 ≤ ⊤))).op =
          (piHom.app ⊤ ≫ schemeY.presheaf.map (homOfLE
            (show chartOpen 0 ≤ piHom ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op) ≫
            schemeY.presheaf.map (homOfLE preimage_openU0_le_chart0).op := by
          rw [Category.assoc, hmap]
        exact h'))
  let f0 : Localization.Away m0R →+* B := (piHom.app openU0).hom.comp gammaU0RingEquiv.toRingHom
  have hf0 : ∀ r : BaseRing, f0 (algebraMap BaseRing _ r) = resAB (fromBaseChart 0 r) := fun r => by
    change (piHom.app openU0).hom (gammaU0RingEquiv (algebraMap BaseRing _ r)) = _
    rw [gammaU0_of r]
    exact hφ r
  have hm0_eq : fromBaseChart 0 m0R = chartPolyRingEquiv 0 pV :=
    congrArg (chartAwayRingEquiv 0) (chartToLaurent_injective 0 (by
      have hR : chartToLaurent 0 (polyToChartEquiv 0 pV) = monZ 8 0 := by
        simpa [polyToChartEquiv, polyToChart, pV, cFA, cFB] using chartToLaurent_coordF 0
      have hM : chartToLaurent 0 (HomogeneousLocalization.fromZeroRingHom reesGrad
          (Submonoid.powers (genT 0)) (reesZeroEquiv.symm m0R)) = monZ 8 0 :=
        (chartToLaurent_fromBase 0 m0R).trans
          (by simpa [m0R, genR, rawGen] using (monZ_nat 8 0).symm)
      exact hM.trans hR.symm))
  have hm1_eq : fromBaseChart 0 m1R = chartPolyRingEquiv 0 (pU * pV) :=
    congrArg (chartAwayRingEquiv 0) (chartToLaurent_injective 0 (by
      have hR : chartToLaurent 0 (polyToChartEquiv 0 (pU * pV)) = monZ 5 1 := by
        simpa [polyToChartEquiv, cEA, cEB, cFA, cFB] using chartToLaurent_polyToChart_mon 0 1 1
      have hM : chartToLaurent 0 (HomogeneousLocalization.fromZeroRingHom reesGrad
          (Submonoid.powers (genT 0)) (reesZeroEquiv.symm m1R)) = monZ 5 1 :=
        (chartToLaurent_fromBase 0 m1R).trans
          (by simpa [m1R, genR, rawGen] using (monZ_nat 5 1).symm)
      exact hM.trans hR.symm))
  have hfu : f0 (locM0Equiv.symm (algebraMap Poly2 LocPolyU pU)) =
      resAB (chartPolyRingEquiv 0 pV) := by
    have : locM0Equiv.symm (algebraMap Poly2 LocPolyU pU) = algebraMap BaseRing _ m0R := by
      exact (IsLocalization.Away.lift_eq pU locM0BackP_pU_isUnit pU).trans (by simp [locM0BackP,
        pU])
    rw [this, hf0, hm0_eq]
  have hfv : f0 (locM0Equiv.symm (algebraMap Poly2 LocPolyU pV)) =
      resAB (chartPolyRingEquiv 0 pU) := by
    have : locM0Equiv.symm (algebraMap Poly2 LocPolyU pV) =
        algebraMap BaseRing _ m1R * IsLocalization.Away.invSelf m0R := by
      exact (IsLocalization.Away.lift_eq pU locM0BackP_pU_isUnit pV).trans (by simp [locM0BackP,
        pV])
    rw [this, map_mul, hf0, hm1_eq, map_mul, map_mul]
    apply (IsLocalization.map_units B (⟨fromBaseChart 0 m0R, 1, pow_one _⟩
      : Submonoid.powers (fromBaseChart 0 m0R))).mul_left_cancel
    have hinv : resAB (fromBaseChart 0 m0R) * f0 (IsLocalization.Away.invSelf m0R) = 1 := by
      rw [← hf0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc resAB (fromBaseChart 0 m0R) *
          (resAB (chartPolyRingEquiv 0 pU) * resAB (chartPolyRingEquiv 0 pV) *
            f0 (IsLocalization.Away.invSelf m0R))
        = resAB (chartPolyRingEquiv 0 pU) * resAB (chartPolyRingEquiv 0 pV) *
          (resAB (fromBaseChart 0 m0R) * f0 (IsLocalization.Away.invSelf m0R)) := by ring
      _ = resAB (fromBaseChart 0 m0R) * resAB (chartPolyRingEquiv 0 pU) := by
          rw [hinv, mul_one, hm0_eq, mul_comm]
  -- Build explicit inverse `g0 : B →+* LocPolyU` via `hLocB`!
  let swapP : Poly2 →ₐ[ℂ] LocPolyU :=
    MvPolynomial.aeval ![algebraMap Poly2 LocPolyU pV, algebraMap Poly2 LocPolyU pU]
  let gA : A →+* LocPolyU := swapP.toRingHom.comp (chartPolyRingEquiv 0).symm.toRingHom
  have hgA_u : IsUnit (gA (fromBaseChart 0 m0R)) := by
    rw [hm0_eq]
    change IsUnit (swapP ((chartPolyRingEquiv 0).symm (chartPolyRingEquiv 0 pV)))
    rw [RingEquiv.symm_apply_apply]
    simpa [swapP, pV] using IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU
  let g0 : B →+* LocPolyU := IsLocalization.Away.lift (S := B) (fromBaseChart 0 m0R) hgA_u
  have hg0 : ∀ a : A, g0 (resAB a) = gA a :=
    IsLocalization.Away.lift_eq (S := B) (fromBaseChart 0 m0R) hgA_u
  let fwd : LocPolyU →+* B := f0.comp locM0Equiv.symm.toRingHom
  have hgf : g0.comp fwd = RingHom.id LocPolyU := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pU : Poly2))
    apply MvPolynomial.ringHom_ext'
    · ext c
      change g0 (f0 (locM0Equiv.symm (algebraMap ℂ LocPolyU c))) = algebraMap ℂ LocPolyU c
      rw [locM0Equiv.symm.commutes,
        show f0 (algebraMap ℂ (Localization.Away m0R) c) =
          resAB (fromBaseChart 0 (algebraMap ℂ BaseRing c)) from hf0 (algebraMap ℂ BaseRing c),
        hg0]
      have hfc : fromBaseChart 0 (algebraMap ℂ BaseRing c) =
          sectionComplexHom pY (chartOpen 0) c :=
        DFunLike.congr_fun (chartAwayRingEquiv_complex 0) c
      change swapP ((chartPolyRingEquiv 0).symm (fromBaseChart 0 (algebraMap ℂ BaseRing c))) = _
      rw [hfc]
      have : (chartPolyRingEquiv 0).symm (sectionComplexHom pY (chartOpen 0) c) =
          algebraMap ℂ Poly2 c :=
            (chartPolyRingEquiv 0).injective (by rw [RingEquiv.apply_symm_apply,
              chartPolyRingEquiv_complex 0])
      rw [this, swapP.commutes]
    · intro k; fin_cases k
      · change g0 (fwd (algebraMap Poly2 LocPolyU pU)) = algebraMap Poly2 LocPolyU pU
        rw [show fwd (algebraMap Poly2 LocPolyU pU) = resAB (chartPolyRingEquiv 0 pV) from hfu,
          hg0]
        change swapP ((chartPolyRingEquiv 0).symm (chartPolyRingEquiv 0 pV)) = _
        rw [RingEquiv.symm_apply_apply]; simp [swapP, pV]
      · change g0 (fwd (algebraMap Poly2 LocPolyU pV)) = algebraMap Poly2 LocPolyU pV
        rw [show fwd (algebraMap Poly2 LocPolyU pV) = resAB (chartPolyRingEquiv 0 pU) from hfv,
          hg0]
        change swapP ((chartPolyRingEquiv 0).symm (chartPolyRingEquiv 0 pU)) = _
        rw [RingEquiv.symm_apply_apply]; simp [swapP, pU]
  have hfg : fwd.comp g0 = RingHom.id B := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (fromBaseChart 0 m0R)) (S := B)
    have hP : (fwd.comp g0).comp (resAB.comp (chartPolyRingEquiv 0).toRingHom) =
        resAB.comp (chartPolyRingEquiv 0).toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · ext c
        change fwd (g0 (resAB (chartPolyRingEquiv 0 (algebraMap ℂ Poly2 c)))) =
          resAB (chartPolyRingEquiv 0 (algebraMap ℂ Poly2 c))
        rw [hg0]
        change fwd (swapP ((chartPolyRingEquiv 0).symm (chartPolyRingEquiv 0 (algebraMap ℂ Poly2
          c)))) = _
        rw [RingEquiv.symm_apply_apply, swapP.commutes]
        change f0 (locM0Equiv.symm (algebraMap ℂ LocPolyU c)) = _
        rw [locM0Equiv.symm.commutes,
          show f0 (algebraMap ℂ (Localization.Away m0R) c) =
            resAB (fromBaseChart 0 (algebraMap ℂ BaseRing c)) from hf0 (algebraMap ℂ BaseRing c),
          chartPolyRingEquiv_complex 0]
        congr 1
        exact DFunLike.congr_fun (chartAwayRingEquiv_complex 0) c
      · intro k; fin_cases k
        · change fwd (g0 (resAB (chartPolyRingEquiv 0 pU))) = resAB (chartPolyRingEquiv 0 pU)
          rw [hg0]
          change fwd (swapP ((chartPolyRingEquiv 0).symm (chartPolyRingEquiv 0 pU))) = _
          rw [RingEquiv.symm_apply_apply]; simpa [swapP, pU, fwd] using hfv
        · change fwd (g0 (resAB (chartPolyRingEquiv 0 pV))) = resAB (chartPolyRingEquiv 0 pV)
          rw [hg0]
          change fwd (swapP ((chartPolyRingEquiv 0).symm (chartPolyRingEquiv 0 pV))) = _
          rw [RingEquiv.symm_apply_apply]; simpa [swapP, pV, fwd] using hfu
    ext a
    change fwd (g0 (resAB a)) = resAB a
    have ha := DFunLike.congr_fun hP ((chartPolyRingEquiv 0).symm a)
    dsimp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at ha
    rwa [RingEquiv.apply_symm_apply] at ha
  have hfwd_bij : Function.Bijective fwd :=
    ⟨fun x y h => by
        have hx : g0 (fwd x) = x := DFunLike.congr_fun hgf x
        have hy : g0 (fwd y) = y := DFunLike.congr_fun hgf y
        rw [← hx, ← hy, h],
     fun b => ⟨g0 b, DFunLike.congr_fun hfg b⟩⟩
  have heq_app : (piHom.app openU0).hom =
      (fwd.comp locM0Equiv.toRingHom).comp gammaU0RingEquiv.symm.toRingHom := by
    ext x; simp [fwd, f0]
  rw [heq_app]
  exact (hfwd_bij.comp locM0Equiv.bijective).comp gammaU0RingEquiv.symm.bijective

lemma isIso_piHom_openU3 : IsIso (piHom ∣_ openU3) := by
  have heq : piHom ⁻¹ᵁ openU3 = schemeY.basicOpen (fromBaseChart 3 m3R) := by
    rw [basicOpen_fromBaseChart]
    exact (inf_eq_right.mpr preimage_openU3_le_chart3).symm
  have hVA : IsAffineOpen (piHom ⁻¹ᵁ openU3) :=
    heq ▸ (isAffineOpen_chartOpen 3).basicOpen (fromBaseChart 3 m3R)
  refine isIso_morphismRestrict_of_affine_bij (isAffineOpen_X_basicOpen m3R) hVA ?_
  let A := Γ(schemeY, chartOpen 3)
  let B := Γ(schemeY, piHom ⁻¹ᵁ openU3)
  let resAB : A →+* B := (schemeY.presheaf.map (homOfLE preimage_openU3_le_chart3).op).hom
  have hLocB : @IsLocalization.Away A _ (fromBaseChart 3 m3R) B _ resAB.toAlgebra :=
    (isAffineOpen_chartOpen 3).isLocalization_of_eq_basicOpen (fromBaseChart 3 m3R)
      (homOfLE preimage_openU3_le_chart3) heq
  let _ : Algebra A B := resAB.toAlgebra
  let f3 : Localization.Away m3R →+* B := (piHom.app openU3).hom.comp gammaU3RingEquiv.toRingHom
  have hf3 : ∀ r : BaseRing, f3 (algebraMap BaseRing _ r) = resAB (fromBaseChart 3 r) := fun r => by
    change (piHom.app openU3).hom (gammaU3RingEquiv (algebraMap BaseRing _ r)) = _
    rw [gammaU3_of r, show fromBaseChart 3 r = _ from awayToSection_fromBase 3 r]
    simp only [baseToSecX, resAB, Scheme.Hom.appLE, RingHom.comp_apply,
      ← CommRingCat.comp_apply, Category.assoc]
    have hn := piHom.naturality (homOfLE (le_top : openU3 ≤ ⊤)).op
    have hmap : schemeY.presheaf.map (homOfLE (show chartOpen 3 ≤ piHom ⁻¹ᵁ ⊤ from
          fun _ _ => trivial)).op ≫
        schemeY.presheaf.map (homOfLE preimage_openU3_le_chart3).op =
        schemeY.presheaf.map ((TopologicalSpace.Opens.map piHom.base).map
          (homOfLE (le_top : openU3 ≤ ⊤))).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg (fun g => g.hom ((Scheme.ΓSpecIso _).inv.hom r))
      (hn.trans (by
        have h' : piHom.app ⊤ ≫ schemeY.presheaf.map
            ((TopologicalSpace.Opens.map piHom.base).map (homOfLE (le_top : openU3 ≤ ⊤))).op =
          (piHom.app ⊤ ≫ schemeY.presheaf.map (homOfLE
            (show chartOpen 3 ≤ piHom ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op) ≫
            schemeY.presheaf.map (homOfLE preimage_openU3_le_chart3).op := by
          rw [Category.assoc, hmap]
        exact h'))
  have hm3_eq : fromBaseChart 3 m3R = chartPolyRingEquiv 3 pU :=
    congrArg (chartAwayRingEquiv 3) (chartToLaurent_injective 3 (by
      have hR : chartToLaurent 3 (polyToChartEquiv 3 pU) = monZ 0 8 := by
        simpa [polyToChartEquiv, polyToChart, pU, cEA, cEB] using chartToLaurent_coordE 3
      have hM : chartToLaurent 3 (HomogeneousLocalization.fromZeroRingHom reesGrad
          (Submonoid.powers (genT 3)) (reesZeroEquiv.symm m3R)) = monZ 0 8 :=
        (chartToLaurent_fromBase 3 m3R).trans
          (by simpa [m3R, genR, rawGen] using (monZ_nat 0 8).symm)
      exact hM.trans hR.symm))
  have hm2_eq : fromBaseChart 3 m2R = chartPolyRingEquiv 3 (pU * pV) :=
    congrArg (chartAwayRingEquiv 3) (chartToLaurent_injective 3 (by
      have hR : chartToLaurent 3 (polyToChartEquiv 3 (pU * pV)) = monZ 1 5 := by
        simpa [polyToChartEquiv, cEA, cEB, cFA, cFB] using chartToLaurent_polyToChart_mon 3 1 1
      have hM : chartToLaurent 3 (HomogeneousLocalization.fromZeroRingHom reesGrad
          (Submonoid.powers (genT 3)) (reesZeroEquiv.symm m2R)) = monZ 1 5 :=
        (chartToLaurent_fromBase 3 m2R).trans
          (by simpa [m2R, genR, rawGen] using (monZ_nat 1 5).symm)
      exact hM.trans hR.symm))
  have hs30 : swapBaseHom m3R = m0R :=
    Subtype.ext (by simp [swapBaseHom, swapPoly2, m3R, m0R, rawGen, genR])
  have hu3s : IsUnit (algebraMap BaseRing (Localization.Away m0R) (swapBaseHom m3R)) := by
    rw [hs30]; exact IsLocalization.Away.algebraMap_isUnit m0R
  have hof3 : ∀ r : BaseRing, locM3Equiv (algebraMap BaseRing (Localization.Away m3R) r) =
      chart0FwdR (swapBaseHom r) := fun r =>
    (congrArg locM0Fwd (IsLocalization.Away.lift_eq m3R
      (g := (algebraMap BaseRing (Localization.Away m0R)).comp swapBaseHom.toRingHom)
      hu3s r)).trans (locM0Fwd_of (swapBaseHom r))
  have hfu : f3 (locM3Equiv.symm (algebraMap Poly2 LocPolyU pU)) =
      resAB (chartPolyRingEquiv 3 pU) := by
    have hu : locM3Equiv.symm (algebraMap Poly2 LocPolyU pU) = algebraMap BaseRing _ m3R :=
      locM3Equiv.injective (by rw [AlgEquiv.apply_symm_apply, hof3 m3R, hs30, chart0FwdR_m0])
    rw [hu, hf3, hm3_eq]
  have hfv : f3 (locM3Equiv.symm (algebraMap Poly2 LocPolyU pV)) =
      resAB (chartPolyRingEquiv 3 pV) := by
    have hv : locM3Equiv.symm (algebraMap Poly2 LocPolyU pV) =
        algebraMap BaseRing _ m2R * IsLocalization.Away.invSelf m3R := by
      apply locM3Equiv.injective
      have _ : IsDomain LocPolyU := IsLocalization.isDomain_of_le_nonZeroDivisors LocPolyU
        (M := Submonoid.powers (pU : Poly2))
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)))
      apply mul_left_cancel₀ (IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU).ne_zero
      rw [AlgEquiv.apply_symm_apply, show algebraMap Poly2 LocPolyU pU =
        locM3Equiv (algebraMap BaseRing _ m3R) from by rw [hof3 m3R, hs30, chart0FwdR_m0]]
      rw [← map_mul, show algebraMap BaseRing _ m3R *
        (algebraMap BaseRing _ m2R * IsLocalization.Away.invSelf m3R) =
        algebraMap BaseRing _ m2R from by
          rw [← mul_assoc, mul_comm _ (algebraMap BaseRing _ m2R), mul_assoc,
            IsLocalization.Away.mul_invSelf, mul_one],
        hof3 m2R, show swapBaseHom m2R = m1R from
          Subtype.ext (by simp [swapBaseHom, swapPoly2, m2R, m1R, rawGen, genR, pU, pV, mul_comm]),
        chart0FwdR_m1, map_mul, hof3 m3R, hs30, chart0FwdR_m0]
    rw [hv, map_mul, hf3, hm2_eq, map_mul, map_mul]
    apply (IsLocalization.map_units B (⟨fromBaseChart 3 m3R, 1, pow_one _⟩ :
      Submonoid.powers (fromBaseChart 3 m3R))).mul_left_cancel
    have hinv : resAB (fromBaseChart 3 m3R) * f3 (IsLocalization.Away.invSelf m3R) = 1 := by
      rw [← hf3, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc resAB (fromBaseChart 3 m3R) *
          (resAB (chartPolyRingEquiv 3 pU) * resAB (chartPolyRingEquiv 3 pV) *
            f3 (IsLocalization.Away.invSelf m3R))
        = resAB (chartPolyRingEquiv 3 pU) * resAB (chartPolyRingEquiv 3 pV) *
          (resAB (fromBaseChart 3 m3R) * f3 (IsLocalization.Away.invSelf m3R)) := by ring
      _ = resAB (fromBaseChart 3 m3R) * resAB (chartPolyRingEquiv 3 pV) := by
          rw [hinv, mul_one, hm3_eq]
  let idP : Poly2 →ₐ[ℂ] LocPolyU := IsScalarTower.toAlgHom ℂ Poly2 LocPolyU
  let gA : A →+* LocPolyU := idP.toRingHom.comp (chartPolyRingEquiv 3).symm.toRingHom
  have hgA_u : IsUnit (gA (fromBaseChart 3 m3R)) := by
    rw [hm3_eq]
    change IsUnit (idP ((chartPolyRingEquiv 3).symm (chartPolyRingEquiv 3 pU)))
    rw [RingEquiv.symm_apply_apply]
    exact IsLocalization.Away.algebraMap_isUnit (S := LocPolyU) pU
  let g3 : B →+* LocPolyU := IsLocalization.Away.lift (S := B) (fromBaseChart 3 m3R) hgA_u
  have hg3 : ∀ a : A, g3 (resAB a) = gA a :=
    IsLocalization.Away.lift_eq (S := B) (fromBaseChart 3 m3R) hgA_u
  let fwd : LocPolyU →+* B := f3.comp locM3Equiv.symm.toRingHom
  have hgf : g3.comp fwd = RingHom.id LocPolyU := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pU : Poly2))
    apply MvPolynomial.ringHom_ext'
    · ext c
      change g3 (f3 (locM3Equiv.symm (algebraMap ℂ LocPolyU c))) = algebraMap ℂ LocPolyU c
      rw [locM3Equiv.symm.commutes,
        show f3 (algebraMap ℂ (Localization.Away m3R) c) =
          resAB (fromBaseChart 3 (algebraMap ℂ BaseRing c)) from hf3 (algebraMap ℂ BaseRing c),
        hg3]
      have hfc : fromBaseChart 3 (algebraMap ℂ BaseRing c) =
          sectionComplexHom pY (chartOpen 3) c :=
        DFunLike.congr_fun (chartAwayRingEquiv_complex 3) c
      change idP ((chartPolyRingEquiv 3).symm (fromBaseChart 3 (algebraMap ℂ BaseRing c))) = _
      rw [hfc]
      have hcs : (chartPolyRingEquiv 3).symm (sectionComplexHom pY (chartOpen 3) c) =
          algebraMap ℂ Poly2 c :=
        (chartPolyRingEquiv 3).injective
          (by rw [RingEquiv.apply_symm_apply, chartPolyRingEquiv_complex 3])
      rw [hcs, idP.commutes]
    · intro k; fin_cases k
      · change g3 (fwd (algebraMap Poly2 LocPolyU pU)) = algebraMap Poly2 LocPolyU pU
        rw [show fwd (algebraMap Poly2 LocPolyU pU) = resAB (chartPolyRingEquiv 3 pU) from hfu,
          hg3]
        change idP ((chartPolyRingEquiv 3).symm (chartPolyRingEquiv 3 pU)) = _
        rw [RingEquiv.symm_apply_apply]; rfl
      · change g3 (fwd (algebraMap Poly2 LocPolyU pV)) = algebraMap Poly2 LocPolyU pV
        rw [show fwd (algebraMap Poly2 LocPolyU pV) = resAB (chartPolyRingEquiv 3 pV) from hfv,
          hg3]
        change idP ((chartPolyRingEquiv 3).symm (chartPolyRingEquiv 3 pV)) = _
        rw [RingEquiv.symm_apply_apply]; rfl
  have hfg : fwd.comp g3 = RingHom.id B := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers (fromBaseChart 3 m3R)) (S := B)
    have hP : (fwd.comp g3).comp (resAB.comp (chartPolyRingEquiv 3).toRingHom) =
        resAB.comp (chartPolyRingEquiv 3).toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · ext c
        change fwd (g3 (resAB (chartPolyRingEquiv 3 (algebraMap ℂ Poly2 c)))) =
          resAB (chartPolyRingEquiv 3 (algebraMap ℂ Poly2 c))
        rw [hg3]
        change fwd (idP ((chartPolyRingEquiv 3).symm
          (chartPolyRingEquiv 3 (algebraMap ℂ Poly2 c)))) = _
        rw [RingEquiv.symm_apply_apply, idP.commutes]
        change f3 (locM3Equiv.symm (algebraMap ℂ LocPolyU c)) = _
        rw [locM3Equiv.symm.commutes,
          show f3 (algebraMap ℂ (Localization.Away m3R) c) =
            resAB (fromBaseChart 3 (algebraMap ℂ BaseRing c)) from hf3 (algebraMap ℂ BaseRing c),
          chartPolyRingEquiv_complex 3]
        exact congrArg resAB (DFunLike.congr_fun (chartAwayRingEquiv_complex 3) c)
      · intro k; fin_cases k
        · change fwd (g3 (resAB (chartPolyRingEquiv 3 pU))) = resAB (chartPolyRingEquiv 3 pU)
          rw [hg3]
          change fwd (idP ((chartPolyRingEquiv 3).symm (chartPolyRingEquiv 3 pU))) = _
          rw [RingEquiv.symm_apply_apply]; exact hfu
        · change fwd (g3 (resAB (chartPolyRingEquiv 3 pV))) = resAB (chartPolyRingEquiv 3 pV)
          rw [hg3]
          change fwd (idP ((chartPolyRingEquiv 3).symm (chartPolyRingEquiv 3 pV))) = _
          rw [RingEquiv.symm_apply_apply]; exact hfv
    ext a
    change fwd (g3 (resAB a)) = resAB a
    have ha := DFunLike.congr_fun hP ((chartPolyRingEquiv 3).symm a)
    dsimp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at ha
    rwa [RingEquiv.apply_symm_apply] at ha
  have hfwd_bij : Function.Bijective fwd :=
    ⟨fun x y h => by
        have hx : g3 (fwd x) = x := DFunLike.congr_fun hgf x
        have hy : g3 (fwd y) = y := DFunLike.congr_fun hgf y
        rw [← hx, ← hy, h],
     fun b => ⟨g3 b, DFunLike.congr_fun hfg b⟩⟩
  have heq_app : (piHom.app openU3).hom =
      (fwd.comp locM3Equiv.toRingHom).comp gammaU3RingEquiv.symm.toRingHom := by
    ext x; simp [fwd, f3]
  rw [heq_app]
  exact (hfwd_bij.comp locM3Equiv.bijective).comp gammaU3RingEquiv.symm.bijective
lemma isIso_piHom_of_le (U : schemeX.Opens) (hU : U ≤ openU0 ⊔ openU3) :
    IsIso (piHom ∣_ U) := by
  have _ : IsIso (piHom ∣_ openU0) := isIso_piHom_openU0
  have _ : IsIso (piHom ∣_ openU3) := isIso_piHom_openU3
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (f := piHom ∣_ U)
    (U := fun i : Fin 2 => U.ι ⁻¹ᵁ (![openU0, openU3] i)) ?_).mpr fun i => ?_
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    refine TopologicalSpace.Opens.mem_iSup.mpr ?_
    rcases hU hx with h0 | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h3⟩
  · have hmem : ∀ W : schemeX.Opens, IsIso (piHom ∣_ W) →
        IsIso ((piHom ∣_ U) ∣_ (U.ι ⁻¹ᵁ W)) := fun W hW => by
      have hsub : IsIso ((piHom ∣_ W) ∣_ (W.ι ⁻¹ᵁ U)) :=
        IsZariskiLocalAtTarget.restrict hW (W.ι ⁻¹ᵁ U)
      have himgW : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U ⊓ W := by
        ext x; exact ⟨fun ⟨y, hyU, hy⟩ => hy ▸ ⟨hyU, y.2⟩, fun ⟨hxU, hxW⟩ => ⟨⟨x, hxW⟩, hxU, rfl⟩⟩
      have h1' : IsIso (piHom ∣_ (W.ι ''ᵁ (W.ι ⁻¹ᵁ U))) :=
        (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
          (morphismRestrictRestrict piHom W (W.ι ⁻¹ᵁ U))).mp hsub
      have h1 : IsIso (piHom ∣_ (U ⊓ W)) := himgW ▸ h1'
      have himg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = U ⊓ W := by
        ext x; constructor
        · rintro ⟨⟨y, hyU⟩, hyW, rfl⟩; exact ⟨hyU, hyW⟩
        · rintro ⟨hxU, hxW⟩; exact ⟨⟨x, hxU⟩, hxW, rfl⟩
      have h2 : IsIso (piHom ∣_ (U.ι ''ᵁ (U.ι ⁻¹ᵁ W))) := himg ▸ h1
      exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
        (morphismRestrictRestrict piHom U (U.ι ⁻¹ᵁ W))).mpr h2
    fin_cases i
    · exact hmem openU0 isIso_piHom_openU0
    · exact hmem openU3 isIso_piHom_openU3

lemma isResolution_pi : IsResolutionOfSingularities 2 schemeX pX schemeY pY piHom :=
  ⟨isNormalComplexVariety_X, isSmoothComplexVariety_Y,
    ⟨rfl, isProper_piHom, openU0, openU0_nonempty, isIso_piHom_openU0⟩,
    fun U hU => isIso_piHom_of_le U (smoothOpen_le_U0_sup_U3 U hU)⟩

-- ============================================================================
-- Part D: Chart Jacobians, unconditional `IsKlt 2 schemeX pX`, & discrepancies
-- ============================================================================

def epsE : Fin 4 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

def epsF : Fin 4 → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0

noncomputable def coordEY (i : Fin 4) : Γ(schemeY, chartOpen i) :=
  chartPolyRingEquiv i pU

noncomputable def coordFY (i : Fin 4) : Γ(schemeY, chartOpen i) :=
  chartPolyRingEquiv i pV

noncomputable def omegaChart (i : Fin 4) :
    DForms 2 Γ(schemeY, chartOpen i) (sectionComplexHom pY (chartOpen i)) :=
  wedge2 (sectionComplexHom pY (chartOpen i))
    (kD (sectionComplexHom pY (chartOpen i)) (coordEY i))
    (kD (sectionComplexHom pY (chartOpen i)) (coordFY i))

lemma omegaChart_isGen (i : Fin 4) :
    IsFreeRankOneGenerator Γ(schemeY, chartOpen i) (omegaChart i) :=
  (alg_kaehler_basis_of_equiv (sectionComplexHom pY (chartOpen i)) (chartPolyAlgEquiv i)).2.1

noncomputable def chartSecToLuv (i : Fin 4) : Γ(schemeY, chartOpen i) →+* LaurentUV :=
  (chartToLaurent i).toRingHom.comp (chartAwayRingEquiv i).symm.toRingHom

lemma chartSecToLuv_injective (i : Fin 4) : Function.Injective (chartSecToLuv i) :=
  (chartToLaurent_injective i).comp (chartAwayRingEquiv i).symm.injective

lemma chartSecToLuv_comp (i : Fin 4) :
    (chartSecToLuv i).comp (sectionComplexHom pY (chartOpen i)) = cLuv := by
  ext c
  change chartToLaurent i ((chartAwayRingEquiv i).symm
    (sectionComplexHom pY (chartOpen i) c)) = cLuv c
  have h : (chartAwayRingEquiv i).symm (sectionComplexHom pY (chartOpen i) c) =
      algebraMap ℂ (HomogeneousLocalization.Away reesGrad (genT i)) c :=
    (chartAwayRingEquiv i).injective (by
      simpa using (DFunLike.congr_fun (chartAwayRingEquiv_complex i) c).symm)
  rw [h, (chartToLaurent i).commutes]

lemma chartSecToLuv_coordEY (i : Fin 4) :
    chartSecToLuv i (coordEY i) = monZ (cEA i) (cEB i) := by
  change chartToLaurent i ((chartAwayRingEquiv i).symm
    (chartAwayRingEquiv i (polyToChart i pU))) = _
  rw [RingEquiv.symm_apply_apply]
  simpa [polyToChart, pU] using chartToLaurent_coordE i

lemma chartSecToLuv_coordFY (i : Fin 4) :
    chartSecToLuv i (coordFY i) = monZ (cFA i) (cFB i) := by
  change chartToLaurent i ((chartAwayRingEquiv i).symm
    (chartAwayRingEquiv i (polyToChart i pV))) = _
  rw [RingEquiv.symm_apply_apply]
  simpa [polyToChart, pV] using chartToLaurent_coordF i

lemma chartSecToLuv_fromBase (i : Fin 4) (r : BaseRing) :
    chartSecToLuv i (fromBaseChart i r) = baseToLuv r := by
  change chartToLaurent i ((chartAwayRingEquiv i).symm (fromBaseChart i r)) = _
  unfold fromBaseChart
  rw [RingEquiv.symm_apply_apply]
  exact chartToLaurent_fromBase i r

lemma omegaChart_to_laurent (i : Fin 4) :
    dFormsMap 2 (sectionComplexHom pY (chartOpen i)) cLuv
      (chartSecToLuv i) (chartSecToLuv_comp i) (omegaChart i) =
    (cLuv (-8) * monZ (cEA i + cFA i - 1) (cEB i + cFB i - 1)) • laurentOmega := by
  unfold omegaChart
  rw [dFormsMap_wedge2_kD, chartSecToLuv_coordEY, chartSecToLuv_coordFY, wedge2_kD_monZ]
  have hdet : cEA i * cFB i - cEB i * cFA i = -8 := by
    fin_cases i <;> norm_num [cEA, cEB, cFA, cFB]
  rw [hdet]; push_cast; rfl

lemma chart_pluri_factor_to_laurent (i : Fin 4) :
    chartSecToLuv i (coordEY i ^ epsE i * coordFY i ^ epsF i) =
      monZ (2 * (cEA i + cFA i - 1)) (2 * (cEB i + cFB i - 1)) := by
  rw [map_mul, map_pow, map_pow, chartSecToLuv_coordEY, chartSecToLuv_coordFY,
    monZ_pow, monZ_pow, ← monZ_add]
  fin_cases i <;> norm_num [epsE, epsF, cEA, cEB, cFA, cFB]

lemma fromBase_m0_chart (i : Fin 4) :
    ∃ a b : ℕ, epsE i ≤ a ∧ epsF i ≤ b ∧
      fromBaseChart i m0R = coordEY i ^ a * coordFY i ^ b := by
  have h : ∀ a b : ℕ, (a : ℤ) * cEA i + (b : ℤ) * cFA i = 8 →
      (a : ℤ) * cEB i + (b : ℤ) * cFB i = 0 →
      fromBaseChart i m0R = coordEY i ^ a * coordFY i ^ b := fun a b ha hb =>
    chartSecToLuv_injective i (by
      rw [chartSecToLuv_fromBase, baseToLuv_m0_eq, map_mul, map_pow, map_pow,
        chartSecToLuv_coordEY, chartSecToLuv_coordFY, monZ_pow, monZ_pow, ← monZ_add, ha, hb])
  fin_cases i
  · exact ⟨0, 1, by simp [epsE], by simp [epsF], h 0 1 (by norm_num [cEA, cFA]) (by norm_num [cEB,
      cFB])⟩
  · exact ⟨1, 4, by simp [epsE], by simp [epsF], h 1 4 (by norm_num [cEA, cFA]) (by norm_num [cEB,
      cFB])⟩
  · exact ⟨4, 3, by simp [epsE], by simp [epsF], h 4 3 (by norm_num [cEA, cFA]) (by norm_num [cEB,
      cFB])⟩
  · exact ⟨3, 8, by simp [epsE], by simp [epsF], h 3 8 (by norm_num [cEA, cFA]) (by norm_num [cEB,
      cFB])⟩

lemma fromBase_m3_chart (i : Fin 4) :
    ∃ a b : ℕ, fromBaseChart i m3R = coordEY i ^ a * coordFY i ^ b ∧
      (i = 0 → a = 8 ∧ b = 3) ∧ (i = 1 → a = 3 ∧ b = 4) ∧
      (i = 2 → a = 4 ∧ b = 1) ∧ (i = 3 → a = 1 ∧ b = 0) := by
  have h : ∀ a b : ℕ, (a : ℤ) * cEA i + (b : ℤ) * cFA i = 0 →
      (a : ℤ) * cEB i + (b : ℤ) * cFB i = 8 →
      fromBaseChart i m3R = coordEY i ^ a * coordFY i ^ b := fun a b ha hb =>
    chartSecToLuv_injective i (by
      rw [chartSecToLuv_fromBase, baseToLuv_m3_eq, map_mul, map_pow, map_pow,
        chartSecToLuv_coordEY, chartSecToLuv_coordFY, monZ_pow, monZ_pow, ← monZ_add, ha, hb])
  fin_cases i
  · exact ⟨8, 3, h 8 3 (by norm_num [cEA, cFA]) (by norm_num [cEB, cFB]), by simp⟩
  · exact ⟨3, 4, h 3 4 (by norm_num [cEA, cFA]) (by norm_num [cEB, cFB]), by simp⟩
  · exact ⟨4, 1, h 4 1 (by norm_num [cEA, cFA]) (by norm_num [cEB, cFB]), by simp⟩
  · exact ⟨1, 0, h 1 0 (by norm_num [cEA, cFA]) (by norm_num [cEB, cFB]), by simp⟩

lemma fromBase_m0_mul_m3_pos (i : Fin 4) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      fromBaseChart i m0R * fromBaseChart i m3R = coordEY i ^ a * coordFY i ^ b := by
  obtain ⟨a0, b0, _, _, h0⟩ := fromBase_m0_chart i
  obtain ⟨a3, b3, h3, hi0, hi1, hi2, hi3⟩ := fromBase_m3_chart i
  refine ⟨a0 + a3, b0 + b3, ?_, ?_, by rw [h0, h3, pow_add, pow_add]; ring⟩
  · fin_cases i
    · have := (hi0 rfl).1; omega
    · have := (hi1 rfl).1; omega
    · have := (hi2 rfl).1; omega
    · have := (hi3 rfl).1; omega
  · have hpos : 1 ≤ b0 ∨ 1 ≤ b3 := by
      fin_cases i
      · exact Or.inr (by have := (hi0 rfl).2; omega)
      · exact Or.inr (by have := (hi1 rfl).2; omega)
      · exact Or.inr (by have := (hi2 rfl).2; omega)
      · by_cases hb : b0 = 0
        · exfalso
          rw [hb, pow_zero, mul_one] at h0
          have hc : chartSecToLuv 3 (fromBaseChart 3 m0R) =
              chartSecToLuv 3 (coordEY 3 ^ a0) := congrArg (chartSecToLuv 3) h0
          rw [chartSecToLuv_fromBase, baseToLuv_m0_eq, map_pow, chartSecToLuv_coordEY,
            monZ_pow] at hc
          simp only [cEA, cEB, mul_zero, mul_comm _ (8 : ℤ)] at hc
          have hmv : monZ 8 0 ≠ monZ 0 (8 * (a0 : ℤ)) := fun he => by
            have hinj := monZ_aeval_injective 1 0 0 1 (by norm_num)
            have h1 : MvPolynomial.aeval ![monZ 1 0, monZ 0 1] (pU ^ 8) =
                MvPolynomial.aeval ![monZ 1 0, monZ 0 1] (pV ^ (8 * a0)) := by
              simpa [pU, pV, monZ_pow, mul_comm (8 : ℤ)] using he
            have hp := congrArg (MvPolynomial.aeval ![(0 : ℂ), (1 : ℂ)]) (hinj h1)
            simp [pU, pV] at hp
          exact hmv hc
        · exact Or.inl (by omega)
    omega

noncomputable abbrev chartU0 (i : Fin 4) : schemeY.Opens :=
  chartOpen i ⊓ piHom ⁻¹ᵁ openU0

lemma chartU0_eq_basicOpen (i : Fin 4) :
    chartU0 i = schemeY.basicOpen (fromBaseChart i m0R) :=
  (basicOpen_fromBaseChart i m0R).symm

lemma chartU0_nonempty (i : Fin 4) : Nonempty (chartU0 i) := by
  obtain ⟨y, hyi, hy0⟩ := chartOverlap_nonempty i 0
  have _ : IsIntegral schemeY := isIntegral_schemeY
  have hopen : ((chartOpen i ⊓ schemeY.basicOpen (fromBaseChart i m0R) : schemeY.Opens) :
      Set schemeY).Nonempty := by
    have _ : Nonempty (chartOpen i) := ⟨⟨y, hyi⟩⟩
    have hne : fromBaseChart i m0R ≠ 0 := fun h =>
      (baseToLuv_m0_isUnit.ne_zero) (by rw [← chartSecToLuv_fromBase i, h, map_zero])
    obtain ⟨z, hzb⟩ : (schemeY.basicOpen (fromBaseChart i m0R) : Set schemeY).Nonempty := by
      by_contra hem
      have hbot : PrimeSpectrum.basicOpen (fromBaseChart i m0R) = ⊥ := by
        ext p
        refine ⟨fun hp => False.elim ?_, False.elim⟩
        apply hem
        refine ⟨(isAffineOpen_chartOpen i).fromSpec.base p, ?_⟩
        have hpre := (isAffineOpen_chartOpen i).fromSpec_preimage_basicOpen (fromBaseChart i m0R)
        exact (SetLike.ext_iff.mp hpre p).mpr hp
      have hnil : IsNilpotent (fromBaseChart i m0R) := by
        rw [← PrimeSpectrum.basicOpen_eq_bot_iff]; exact hbot
      have _ : IsDomain Γ(schemeY, chartOpen i) :=
        (chartPolyRingEquiv i).symm.toMulEquiv.isDomain Poly2
      exact hne hnil.eq_zero
    exact ⟨z, schemeY.basicOpen_le _ hzb, hzb⟩
  obtain ⟨z, _, hzb⟩ := hopen
  exact ⟨⟨z, (chartU0_eq_basicOpen i).symm ▸ hzb⟩⟩

lemma isUnit_chart_factor_on_chartU0 (i : Fin 4) :
    IsUnit ((schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom
      (coordEY i ^ epsE i * coordFY i ^ epsF i)) := by
  have hLoc : @IsLocalization.Away Γ(schemeY, chartOpen i) _ (fromBaseChart i m0R)
      Γ(schemeY, chartU0 i) _
      (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom.toAlgebra :=
    (isAffineOpen_chartOpen i).isLocalization_of_eq_basicOpen (fromBaseChart i m0R)
      (homOfLE inf_le_left) (chartU0_eq_basicOpen i)
  have hu : IsUnit ((schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom
      (fromBaseChart i m0R)) :=
    let _ : Algebra Γ(schemeY, chartOpen i) Γ(schemeY, chartU0 i) :=
      (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom.toAlgebra
    @IsLocalization.map_units _ _ (Submonoid.powers (fromBaseChart i m0R)) _ _ _ hLoc
      ⟨fromBaseChart i m0R, 1, pow_one _⟩
  obtain ⟨a, b, ha, hb, heq⟩ := fromBase_m0_chart i
  have hdvd : coordEY i ^ epsE i * coordFY i ^ epsF i ∣ fromBaseChart i m0R := by
    refine ⟨coordEY i ^ (a - epsE i) * coordFY i ^ (b - epsF i), ?_⟩
    rw [heq]
    calc coordEY i ^ a * coordFY i ^ b
        = (coordEY i ^ epsE i * coordEY i ^ (a - epsE i)) *
          (coordFY i ^ epsF i * coordFY i ^ (b - epsF i)) := by
            rw [← pow_add, ← pow_add, Nat.add_sub_cancel' ha, Nat.add_sub_cancel' hb]
      _ = coordEY i ^ epsE i * coordFY i ^ epsF i *
          (coordEY i ^ (a - epsE i) * coordFY i ^ (b - epsF i)) := by ring
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

noncomputable def gChartU0 (i : Fin 4) : Γ(schemeY, chartU0 i) :=
  sectionComplexHom pY (chartU0 i) (64 : ℂ)⁻¹ *
    ↑((isUnit_chart_factor_on_chartU0 i).unit⁻¹)

lemma gChartU0_mul_den (i : Fin 4) :
    (sectionComplexHom pY (chartU0 i) 64 *
      (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom
        (coordEY i ^ epsE i * coordFY i ^ epsF i)) *
      gChartU0 i = 1 := by
  unfold gChartU0
  have hu := (isUnit_chart_factor_on_chartU0 i).mul_val_inv
  have h64 : sectionComplexHom pY (chartU0 i) 64 *
      sectionComplexHom pY (chartU0 i) (64 : ℂ)⁻¹ = 1 := by
    rw [← map_mul]; norm_num
  calc (sectionComplexHom pY (chartU0 i) 64 *
        (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
          (coordEY i ^ epsE i * coordFY i ^ epsF i)) *
        (sectionComplexHom pY (chartU0 i) (64 : ℂ)⁻¹ *
          ↑((isUnit_chart_factor_on_chartU0 i).unit⁻¹))
      = (sectionComplexHom pY (chartU0 i) 64 * sectionComplexHom pY (chartU0 i) (64 : ℂ)⁻¹) *
        ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom
          (coordEY i ^ epsE i * coordFY i ^ epsF i) *
          ↑((isUnit_chart_factor_on_chartU0 i).unit⁻¹)) := by ring
    _ = 1 := by rw [h64, hu, mul_one]

lemma exists_away_lift_hom {A B L : Type} [CommRing A] [CommRing B] [CommRing L]
    (φ : A →+* B) (s : A) (hLoc : @IsLocalization.Away A _ s B _ φ.toAlgebra)
    (ψ : A →+* L) (hu : IsUnit (ψ s)) (hinj : Function.Injective ψ) :
    ∃ f : B →+* L, (∀ a, f (φ a) = ψ a) ∧ Function.Injective f := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsLocalization.Away s B := hLoc
  let f : B →+* L := IsLocalization.Away.lift (S := B) s hu
  have hfeq : ∀ a, f (φ a) = ψ a := IsLocalization.Away.lift_eq s hu
  refine ⟨f, hfeq, (injective_iff_map_eq_zero f).mpr fun z hz => ?_⟩
  obtain ⟨⟨a, t⟩, hzt⟩ := IsLocalization.surj (Submonoid.powers s) z
  have hmul := congrArg f hzt
  rw [map_mul, hz, zero_mul] at hmul; change 0 = f (φ a) at hmul; rw [hfeq a] at hmul
  have ha : a = 0 := hinj (hmul.symm.trans (map_zero ψ).symm)
  apply (IsLocalization.map_units B t).mul_right_cancel
  rw [hzt, ha, map_zero, zero_mul]

lemma away_surj_pow_hom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (s : A)
    (hLoc : @IsLocalization.Away A _ s B _ φ.toAlgebra) (g : B) :
    ∃ (a : A) (k : ℕ), g * φ s ^ k = φ a := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsLocalization.Away s B := hLoc
  obtain ⟨⟨a, _, k, rfl⟩, hk⟩ := IsLocalization.surj (Submonoid.powers s) g
  dsimp only at hk; rw [map_pow] at hk; exact ⟨a, k, hk⟩

lemma away_eq_pow_hom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (s : A)
    (hLoc : @IsLocalization.Away A _ s B _ φ.toAlgebra) {x y : A} (h : φ x = φ y) :
    ∃ N : ℕ, s ^ N * x = s ^ N * y := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsLocalization.Away s B := hLoc
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) B).mp h
  exact ⟨N, hN⟩

lemma chart_pullback_sigmaU0 (i : Fin 4) :
    pluriFormsMap 2 2 (sectionComplexHom pX openU0) (sectionComplexHom pY (chartU0 i))
      (piHom.appLE openU0 (chartU0 i) inf_le_right).hom
      (sectionComplexHom_appLE pX pY piHom rfl inf_le_right) sigmaU0 =
    gChartU0 i • tensorPowElem 2
      (dFormsMap 2 (sectionComplexHom pY (chartOpen i)) (sectionComplexHom pY (chartU0 i))
        (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom
        (sectionComplexHom_map pY inf_le_left) (omegaChart i)) := by
  have hLoc : @IsLocalization.Away Γ(schemeY, chartOpen i) _ (fromBaseChart i m0R)
      Γ(schemeY, chartU0 i) _
      (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom.toAlgebra :=
    (isAffineOpen_chartOpen i).isLocalization_of_eq_basicOpen (fromBaseChart i m0R)
      (homOfLE inf_le_left) (chartU0_eq_basicOpen i)
  obtain ⟨toL, htoL_eq, htoL_inj⟩ := exists_away_lift_hom
    (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom
    (fromBaseChart i m0R) hLoc (chartSecToLuv i)
    (by rw [chartSecToLuv_fromBase]; exact baseToLuv_m0_isUnit) (chartSecToLuv_injective i)
  have htoL_comp : toL.comp (sectionComplexHom pY (chartU0 i)) = cLuv := by
    ext c
    change toL (sectionComplexHom pY (chartU0 i) c) = cLuv c
    rw [← sectionComplexHom_map pY (inf_le_left : chartU0 i ≤ chartOpen i), RingHom.comp_apply,
      htoL_eq]
    exact DFunLike.congr_fun (chartSecToLuv_comp i) c
  let τ0 := dFormsMap 2 (sectionComplexHom pY (chartOpen i)) (sectionComplexHom pY (chartU0 i))
    (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
    (sectionComplexHom_map pY inf_le_left) (omegaChart i)
  have hτ0_gen : IsFreeRankOneGenerator Γ(schemeY, chartU0 i) (tensorPowElem 2 τ0) :=
    isFreeRankOneGenerator_tensorPowElem 2 _
      (isFreeRankOneGenerator_dFormsMap_loc _ _ _ _
        (Submonoid.powers (fromBaseChart i m0R)) hLoc (omegaChart_isGen i))
  obtain ⟨r, hr, _⟩ := hτ0_gen (pluriFormsMap 2 2 _ _
    (piHom.appLE openU0 (chartU0 i) inf_le_right).hom
    (sectionComplexHom_appLE pX pY piHom rfl inf_le_right) sigmaU0)
  suffices hreq : r = gChartU0 i by rw [← hr, hreq]
  apply htoL_inj
  -- Apply `pluriFormsMap ... toL` to `hr`: LHS = `r * 64 * factor • laurentEta`,
  -- RHS = `laurentEta`!
  have hpi_comm : toL.comp ((piHom.appLE openU0 (chartU0 i) inf_le_right).hom.comp
      gammaU0RingEquiv.toRingHom) = locM0ToLuv := by
    apply IsLocalization.ringHom_ext (Submonoid.powers m0R)
    ext x
    change toL ((piHom.appLE openU0 (chartU0 i) inf_le_right).hom
      (gammaU0RingEquiv (algebraMap BaseRing _ x))) = locM0ToLuv (algebraMap BaseRing _ x)
    rw [gammaU0_of x, locM0ToLuv_of]
    have hx : (piHom.appLE openU0 (chartU0 i) inf_le_right).hom (baseToSecX openU0 x) =
        (schemeY.presheaf.map (homOfLE inf_le_left).op).hom (fromBaseChart i x) := by
      simp only [baseToSecX, fromBaseChart, awayToSection_fromBase, Scheme.Hom.appLE,
        RingHom.comp_apply, ← CommRingCat.comp_apply]
      congr 1
      simp only [Category.assoc, Scheme.Hom.naturality_assoc, ← Functor.map_comp]
      rfl
    rw [hx, htoL_eq, chartSecToLuv_fromBase]
  have hRHS : pluriFormsMap 2 2 _ cLuv toL htoL_comp
      (pluriFormsMap 2 2 _ _ (piHom.appLE openU0 (chartU0 i) inf_le_right).hom
        (sectionComplexHom_appLE pX pY piHom rfl inf_le_right) sigmaU0) = laurentEta := by
    have hc1 : (toL.comp (piHom.appLE openU0 (chartU0 i) inf_le_right).hom).comp
        (sectionComplexHom pX openU0) = cLuv := by
      rw [RingHom.comp_assoc, sectionComplexHom_appLE pX pY piHom rfl inf_le_right, htoL_comp]
    have hc2 : ((toL.comp (piHom.appLE openU0 (chartU0 i) inf_le_right).hom).comp
        gammaU0RingEquiv.toRingHom).comp cLoc0 = cLuv := by
      rw [RingHom.comp_assoc, gammaU0_comp, hc1]
    refine (pluriFormsMap_comp 2 2 _ _ _ _ _ _ _ hc1 sigmaU0).trans ?_
    unfold sigmaU0
    refine (pluriFormsMap_comp 2 2 _ _ _ _ _ _ _ hc2 sigma0Loc).trans ?_
    exact (pluriFormsMap_congr_hom _ _ hpi_comm _ _ sigma0Loc).trans sigma0Loc_to_laurent
  have hτL : dFormsMap 2 _ cLuv toL htoL_comp τ0 =
      (cLuv (-8) * monZ (cEA i + cFA i - 1) (cEB i + cFB i - 1)) • laurentOmega := by
    unfold τ0
    rw [dFormsMap_comp']
    exact (dFormsMap_congr_hom _ _ (RingHom.ext htoL_eq) _ _ (omegaChart i)).trans
      (omegaChart_to_laurent i)
  have hrel := congrArg (pluriFormsMap 2 2 _ cLuv toL htoL_comp) hr
  rw [hRHS, LinearMap.map_smulₛₗ, pluriFormsMap_tensorPowElem, hτL, tensorPowElem_smul,
    smul_smul] at hrel
  have hsq : (cLuv (-8) * monZ (cEA i + cFA i - 1) (cEB i + cFB i - 1)) ^ 2 =
      toL (sectionComplexHom pY (chartU0 i) 64 *
        (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
          (coordEY i ^ epsE i * coordFY i ^ epsF i)) := by
    rw [map_mul, show toL (sectionComplexHom pY (chartU0 i) 64) = cLuv 64 from
      DFunLike.congr_fun htoL_comp 64, htoL_eq, chart_pluri_factor_to_laurent,
      mul_pow, monZ_pow]
    refine congrArg₂ (· * ·) (by rw [← map_pow]; congr 1; norm_num) ?_
    fin_cases i <;> simp [cEA, cEB, cFA, cFB]
  rw [hsq, ← map_mul] at hrel
  have h1 : toL (r * (sectionComplexHom pY (chartU0 i) 64 *
      (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
        (coordEY i ^ epsE i * coordFY i ^ epsF i))) = 1 :=
    (laurentEta_isGen laurentEta).choose_spec.2 _ hrel |>.trans
      ((laurentEta_isGen laurentEta).choose_spec.2 1 (one_smul _ _)).symm
  let den0 := sectionComplexHom pY (chartU0 i) 64 *
    (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
      (coordEY i ^ epsE i * coordFY i ^ epsF i)
  have h1' : toL r * toL den0 = 1 := by rw [← map_mul]; exact h1
  have h2' : toL (gChartU0 i) * toL den0 = 1 := by
    have h2 := congrArg toL (gChartU0_mul_den i)
    rw [map_mul, map_one, mul_comm] at h2; exact h2
  exact (IsUnit.of_mul_eq_one_right (toL r) h1').mul_right_cancel (h1'.trans h2'.symm)

lemma isFractionRing_stalk_functionField (Z : Scheme.{0}) [IsIntegral Z] (η : Z) :
    IsFractionRing (Z.presheaf.stalk η) Z.functionField := by
  obtain ⟨_, ⟨V, hVA, rfl⟩, hηV, _⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have _ : Nonempty V := ⟨⟨η, hηV⟩⟩
  have _ : IsDomain Γ(Z, V) :=
    Function.Injective.isDomain (Z.germToFunctionField V).hom (Z.germToFunctionField_injective V)
  let _ : Algebra Γ(Z, V) (Z.presheaf.stalk η) := (Z.presheaf.germ V η hηV).hom.toAlgebra
  have _ : IsLocalization.AtPrime (Z.presheaf.stalk η) (hVA.primeIdealOf ⟨η, hηV⟩).asIdeal :=
    hVA.isLocalization_stalk ⟨η, hηV⟩
  have _ : IsScalarTower Γ(Z, V) (Z.presheaf.stalk η) Z.functionField :=
    functionField_isScalarTower Z V ⟨η, hηV⟩
  have _ : IsFractionRing Γ(Z, V) Z.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z V hVA
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (hVA.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl (Z.presheaf.stalk η) Z.functionField

lemma birational_genericPoint_eq {Z : Scheme.{0}} [IsIntegral Z] [IsIntegral schemeX]
    (f : Z ⟶ schemeX) {Uf : schemeX.Opens} (hUf : (Uf : Set schemeX).Nonempty)
    (hIso : IsIso (f ∣_ Uf)) :
    f.base (genericPoint Z) = genericPoint schemeX := by
  have _ : Nonempty Uf := hUf.to_subtype
  have hpre_ne : Nonempty (f ⁻¹ᵁ Uf) :=
    ⟨(inv (f ∣_ Uf)).base ⟨hUf.some, hUf.choose_spec⟩⟩
  have h1 : (f ⁻¹ᵁ Uf).ι.base (genericPoint (f ⁻¹ᵁ Uf).toScheme) = genericPoint Z :=
    genericPoint_eq_of_isOpenImmersion (f ⁻¹ᵁ Uf).ι
  have h2 : Uf.ι.base (genericPoint Uf.toScheme) = genericPoint schemeX :=
    genericPoint_eq_of_isOpenImmersion Uf.ι
  have h3 : (f ∣_ Uf).base (genericPoint (f ⁻¹ᵁ Uf).toScheme) = genericPoint Uf.toScheme :=
    genericPoint_eq_of_isOpenImmersion (f ∣_ Uf)
  rw [← h1, ← h2, ← h3]
  exact congrArg (fun g => g.base (genericPoint (f ⁻¹ᵁ Uf).toScheme))
    (morphismRestrict_ι f Uf).symm

/-- Unconditional Kawamata log terminality of `X = Spec ℂ[u, v]^{μ_8}`! -/
lemma isIso_restrict_of_le {Z W : Scheme.{0}} (g : Z ⟶ W) {U V : W.Opens}
    (hVU : V ≤ U) (hU : IsIso (g ∣_ U)) : IsIso (g ∣_ V) := by
  have _ : IsIso (g ∣_ U) := hU
  let V0 : U.toScheme.Opens := U.ι ⁻¹ᵁ V
  have himg : U.ι ''ᵁ V0 = V := by
    ext x; exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hVU hx⟩, hx, rfl⟩⟩
  have h1 : IsIso ((g ∣_ U) ∣_ V0) := inferInstance
  have h2 : IsIso (g ∣_ (U.ι ''ᵁ V0)) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict g U V0)).mp h1
  exact himg ▸ h2

lemma isIso_app_of_isIso_restrict {Z W : Scheme.{0}} (g : Z ⟶ W) (U : W.Opens)
    [IsIso (g ∣_ U)] : IsIso (g.app U) := by
  have heqZ : ∀ {A B : Z.Opens} (h : A = B), IsIso (Z.presheaf.map (eqToHom h).op) := fun h => by
    subst h; exact (Z.presheaf.mapIso (Iso.refl _)).isIso_hom
  have heqW : ∀ {A B : W.Opens} (h : A = B), IsIso (W.presheaf.map (eqToHom h).op) := fun h => by
    subst h; exact (W.presheaf.mapIso (Iso.refl _)).isIso_hom
  have h1 : IsIso (g ∣_ U).appTop := (Scheme.Γ.mapIso (asIso (g ∣_ U)).op).isIso_hom
  rw [morphismRestrict_appTop g U] at h1
  have _ : IsIso (g.app (U.ι ''ᵁ ⊤)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (g.app (U.ι ''ᵁ ⊤)) _ (heqZ _) h1
  have heq : U.ι ''ᵁ ⊤ = U := Scheme.Opens.ι_image_top U
  have _ : IsIso (W.presheaf.map (eqToHom heq).op) := heqW heq
  have h2 : IsIso (g.app U ≫ Z.presheaf.map (eqToHom (congrArg (fun V => g ⁻¹ᵁ V) heq)).op) := by
    have hnat : ∀ (U1 : W.Opens) (h : U1 = U),
        g.app U ≫ Z.presheaf.map (eqToHom (congrArg (fun V => g ⁻¹ᵁ V) h)).op =
          W.presheaf.map (eqToHom h).op ≫ g.app U1 := by
      rintro U1 rfl; simp [eqToHom_refl]
    rw [hnat _ heq]; infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (g.app U) _ (heqZ _) h2

lemma valuative_chart_pullback {Z : Scheme.{0}} [hIntZ : IsIntegral Z]
    (pZ : Z ⟶ complexBase) (f : Z ⟶ schemeX) (hfpZ : f ≫ pX = pZ)
    {Uf : schemeX.Opens} (hUf_ne : (Uf : Set schemeX).Nonempty) (hIsoF : IsIso (f ∣_ Uf))
    (η : Z) (hD : IsDomain (Z.presheaf.stalk η))
    (hR : IsDiscreteValuationRing (Z.presheaf.stalk η)) (V : Z.Opens) (hηV : η ∈ V) :
    ∃ (i : Fin 4) (ρ : Γ(schemeY, chartOpen i) →+* Z.presheaf.stalk η)
      (V0 : Z.Opens) (_ : V0 ≤ V) (hV0W : V0 ≤ f ⁻¹ᵁ openU0)
      (hξZV0 : genericPoint Z ∈ V0) (ρ0 : Γ(schemeY, chartU0 i) →+* Γ(Z, V0)),
      ρ.comp (sectionComplexHom pY (chartOpen i)) = stalkComplexHom pZ η ∧
      ρ0.comp (piHom.appLE openU0 (chartU0 i) inf_le_right).hom =
        (f.appLE openU0 V0 hV0W).hom ∧
      ρ0.comp (sectionComplexHom pY (chartU0 i)) = sectionComplexHom pZ V0 ∧
      (∀ a : Γ(schemeY, chartOpen i),
        have _ : Nonempty V0 := ⟨⟨genericPoint Z, hξZV0⟩⟩
        (Z.germToFunctionField V0).hom
          (ρ0 ((schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom a)) =
        (Z.presheaf.stalkSpecializes (genericPoint_specializes η)).hom (ρ a)) ∧
      (ρ (coordEY i) ≠ 0 ∧ ρ (coordFY i) ≠ 0) := by
  have _ : IsIntegral schemeX := isNormalComplexVariety_X.choose
  have _ : IsIntegral schemeY := isIntegral_schemeY
  have _ : IsDomain (Z.presheaf.stalk η) := hD
  have _ : IsDiscreteValuationRing (Z.presheaf.stalk η) := hR
  have _ : IsProper piHom := isProper_piHom
  have _ : IsIso (piHom ∣_ openU0) := isIso_piHom_openU0
  let R := Z.presheaf.stalk η
  let K := Z.functionField
  have _ : IsFractionRing R K := isFractionRing_stalk_functionField Z η
  let ξZ := genericPoint Z
  let ξX := genericPoint schemeX
  have hfξ : f.base ξZ = ξX := birational_genericPoint_eq f hUf_ne hIsoF
  have hξU0 : ξX ∈ openU0 :=
    ((genericPoint_spec schemeX).mem_open_set_iff openU0.isOpen).mpr
      (let ⟨x, hx⟩ := openU0_nonempty; ⟨x, trivial, hx⟩)
  have hξZU0 : ξZ ∈ f ⁻¹ᵁ openU0 := by change f.base ξZ ∈ openU0; rwa [hfξ]
  -- Construct the valuative commutative square over `piHom : schemeY ⟶ schemeX`!
  let iK_Z : Spec (CommRingCat.of K) ⟶ Z := Z.fromSpecStalk ξZ
  let iR_Z : Spec (CommRingCat.of R) ⟶ Z := Z.fromSpecStalk η
  have hiK_U0 : iK_Z ≫ f =
      Scheme.Opens.fromSpecStalkOfMem (f ⁻¹ᵁ openU0) ξZ hξZU0 ≫ (f ∣_ openU0) ≫ openU0.ι := by
    rw [morphismRestrict_ι, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  let i1 : Spec (CommRingCat.of K) ⟶ schemeY :=
    Scheme.Opens.fromSpecStalkOfMem (f ⁻¹ᵁ openU0) ξZ hξZU0 ≫ (f ∣_ openU0) ≫
      inv (piHom ∣_ openU0) ≫ (piHom ⁻¹ᵁ openU0).ι
  let i2 : Spec (CommRingCat.of R) ⟶ schemeX := iR_Z ≫ f
  have hcomm : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i2 = i1 ≫ piHom := by
    have hsp : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ iR_Z = iK_Z :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes η)
    have hpi1 : i1 ≫ piHom = iK_Z ≫ f := by
      have hinv : inv (piHom ∣_ openU0) ≫ (piHom ⁻¹ᵁ openU0).ι ≫ piHom = openU0.ι := by
        rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      dsimp only [i1]
      rw [Category.assoc, Category.assoc, Category.assoc, hinv, hiK_U0]
    rw [hpi1, ← Category.assoc, hsp]
  let S : ValuativeCommSq piHom :=
    { R := R
      K := K
      i₁ := i1
      i₂ := i2
      commSq := ⟨hcomm.symm⟩ }
  have hVC : ValuativeCriterion piHom := by
    have hP : IsProper piHom := isProper_piHom
    have hEq := congrFun (congrFun (congrFun IsProper.eq_valuativeCriterion _) _) piHom
    exact ((hEq.mp hP).1.1).1
  obtain ⟨ℓ, hℓ1, hℓ2⟩ := (hVC S).some.default
  -- Choose chart `chartOpen i` containing `ℓ(closedPoint R)`!
  let mR : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R
  obtain ⟨i, hyi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show ℓ.base mR ∈ ⨆ k, chartOpen k by rw [iSup_chartOpen]; trivial)
  have hℓ_le : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ ℓ ⁻¹ᵁ chartOpen i := by
    intro p _
    have hsp : p ⤳ mR := IsLocalRing.specializes_closedPoint p
    exact (hsp.map ℓ.base.hom.continuous).mem_open (chartOpen i).isOpen hyi
  -- `ρ : Γ(schemeY, chartOpen i) →+* R` and rational pullback on a nonempty open `V₀`!
  let ρ : Γ(schemeY, chartOpen i) →+* R :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp (ℓ.appLE (chartOpen i) ⊤ hℓ_le).hom
  have hρ_comp : ρ.comp (sectionComplexHom pY (chartOpen i)) = stalkComplexHom pZ η := by
    ext c
    have hℓp : ℓ ≫ pY = iR_Z ≫ pZ := by
      rw [pY, ← Category.assoc, hℓ2]; change (iR_Z ≫ f) ≫ pX = _; rw [Category.assoc, hfpZ]
    have h1 := DFunLike.congr_fun (sectionComplexHom_appLE pY (ℓ ≫ pY) ℓ rfl hℓ_le) c
    dsimp only [RingHom.comp_apply] at h1
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      ((ℓ.appLE (chartOpen i) ⊤ hℓ_le).hom (sectionComplexHom pY (chartOpen i) c)) = _
    rw [h1, hℓp]
    change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (iR_Z ≫ pZ).appTop ≫
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom c = _
    have hst : (Z.fromSpecStalk η).appTop ≫
        (Spec (Z.presheaf.stalk η)).presheaf.map (homOfLE le_top).op ≫
        (Scheme.ΓSpecIso (Z.presheaf.stalk η)).hom = Z.presheaf.germ ⊤ η trivial := by
      rw [Scheme.fromSpecStalk_appTop]
      have hid : ∀ (h : (⊤ : (Spec (Z.presheaf.stalk η)).Opens) ≤ ⊤),
          (Spec (Z.presheaf.stalk η)).presheaf.map (homOfLE h).op = 𝟙 _ := fun h => by
        have he : (homOfLE h).op = 𝟙 _ := rfl
        rw [he, CategoryTheory.Functor.map_id]
      simp only [Category.assoc, hid, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    have hrw : (iR_Z ≫ pZ).appTop ≫
        (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom =
        pZ.appTop ≫ Z.presheaf.germ ⊤ η trivial := by
      rw [Scheme.Hom.comp_appTop, Category.assoc]; exact congrArg (pZ.appTop ≫ ·) hst
    rw [hrw]
    have hid : ∀ h : (⊤ : Z.Opens) ≤ ⊤, Z.presheaf.map (homOfLE h).op = 𝟙 _ := fun h => by
      have : (homOfLE h).op = 𝟙 _ := rfl
      rw [this, CategoryTheory.Functor.map_id]
    simp only [stalkComplexHom, sectionComplexHom, Scheme.Hom.appTop, RingHom.comp_apply, hid]
    rfl

  -- Nonempty open `V₀ := V ⊓ (f ⁻¹ᵁ openU0 ⊓ f ⁻¹ᵁ ((inv (piHom ∣_ openU0)) ⁻¹ᵁ chartU0 i))`!
  let gRat : (f ⁻¹ᵁ openU0).toScheme ⟶ schemeY :=
    (f ∣_ openU0) ≫ inv (piHom ∣_ openU0) ≫ (piHom ⁻¹ᵁ openU0).ι
  have hgRat_pi : gRat ≫ piHom = (f ⁻¹ᵁ openU0).ι ≫ f := by
    have hinv : inv (piHom ∣_ openU0) ≫ (piHom ⁻¹ᵁ openU0).ι ≫ piHom = openU0.ι := by
      rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    dsimp only [gRat]
    rw [Category.assoc, Category.assoc, hinv, morphismRestrict_ι]
  let W0 : Z.Opens := (f ⁻¹ᵁ openU0).ι ''ᵁ (gRat ⁻¹ᵁ chartU0 i)
  let V0 : Z.Opens := V ⊓ W0
  have hV0V : V0 ≤ V := inf_le_left
  have hV0W : V0 ≤ f ⁻¹ᵁ openU0 :=
    inf_le_right.trans fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  have hξZV0 : ξZ ∈ V0 := by
    refine ⟨(((genericPoint_spec Z).mem_open_set_iff V.isOpen).mpr ⟨η, trivial, hηV⟩),
      ⟨ξZ, hξZU0⟩, ?_, rfl⟩
    change gRat.base ⟨ξZ, hξZU0⟩ ∈ chartU0 i
    have hcb : (Scheme.Opens.fromSpecStalkOfMem (f ⁻¹ᵁ openU0) ξZ hξZU0).base
        (IsLocalRing.closedPoint K) = ⟨ξZ, hξZU0⟩ := by
      apply Subtype.ext
      change (Scheme.Opens.fromSpecStalkOfMem (f ⁻¹ᵁ openU0) ξZ hξZU0 ≫ (f ⁻¹ᵁ openU0).ι).base _ =
        ξZ
      rw [Scheme.Opens.fromSpecStalkOfMem_ι]
      exact Scheme.fromSpecStalk_closedPoint
    have hpt' : gRat.base ⟨ξZ, hξZU0⟩ = i1.base (IsLocalRing.closedPoint K) := by
      rw [← hcb]; rfl
    rw [hpt']
    refine ⟨?_, ?_⟩
    · have hl : i1.base (IsLocalRing.closedPoint K) =
          ℓ.base ((Spec.map (CommRingCat.ofHom (algebraMap R K))).base
            (IsLocalRing.closedPoint K)) := by
        exact congrArg (fun g => g.base (IsLocalRing.closedPoint K)) hℓ1.symm
      rw [hl]; exact hℓ_le trivial
    · have hpi_pt : piHom.base (i1.base (IsLocalRing.closedPoint K)) = ξX := by
        change (i1 ≫ piHom).base _ = ξX
        rw [← hcomm]
        change (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ iR_Z ≫ f).base _ = ξX
        rw [← Category.assoc,
          show Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ iR_Z = iK_Z from
            Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes η)]
        change f.base (iK_Z.base (IsLocalRing.closedPoint K)) = ξX
        rw [Scheme.fromSpecStalk_closedPoint, hfξ]
      change piHom.base _ ∈ openU0; rwa [hpi_pt]
  have hV0_ne : Nonempty V0 := ⟨⟨ξZ, hξZV0⟩⟩
  -- Pullback ring hom `ρ0 : Γ(schemeY, chartU0 i) →+* Γ(Z, V0)` agreeing with `ρ` in `K`!
  let subV0 : (f ⁻¹ᵁ openU0).toScheme.Opens := (f ⁻¹ᵁ openU0).ι ⁻¹ᵁ V0
  have hsub_le : subV0 ≤ gRat ⁻¹ᵁ chartU0 i := by
    rintro ⟨z, hz⟩ ⟨_, ⟨w, hw, hwz⟩⟩
    have : w = ⟨z, hz⟩ := Subtype.ext hwz
    rwa [← this]
  have himg_sub : (f ⁻¹ᵁ openU0).ι ''ᵁ subV0 = V0 := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz; exact ⟨⟨z, hV0W hz⟩, hz, rfl⟩
  let eSub : Γ((f ⁻¹ᵁ openU0).toScheme, subV0) ≃+* Γ(Z, V0) :=
    (((f ⁻¹ᵁ openU0).ι.appIso subV0).symm.trans
      (Z.presheaf.mapIso (eqToIso himg_sub).op.symm)).commRingCatIsoToRingEquiv
  let ρ0 : Γ(schemeY, chartU0 i) →+* Γ(Z, V0) :=
    eSub.toRingHom.comp (gRat.appLE (chartU0 i) subV0 hsub_le).hom
  have hρ0_pi : ρ0.comp (piHom.appLE openU0 (chartU0 i) inf_le_right).hom =
      (f.appLE openU0 V0 hV0W).hom := by
    ext s
    have h1 : (gRat.appLE (chartU0 i) subV0 hsub_le).hom
        ((piHom.appLE openU0 (chartU0 i) inf_le_right).hom s) =
        ((gRat ≫ piHom).appLE openU0 subV0 (hsub_le.trans (by
          intro x hx; exact hx.2))).hom s := by
      exact congrArg (fun g => g.hom s)
        (Scheme.Hom.appLE_comp_appLE gRat piHom openU0 (chartU0 i) subV0 inf_le_right hsub_le)
    change eSub ((gRat.appLE (chartU0 i) subV0 hsub_le).hom
      ((piHom.appLE openU0 (chartU0 i) inf_le_right).hom s)) = _
    rw [h1]
    have h2 : ((gRat ≫ piHom).appLE openU0 subV0 (hsub_le.trans (fun _ hx => hx.2))).hom s =
        (((f ⁻¹ᵁ openU0).ι ≫ f).appLE openU0 subV0 (fun x _ => x.2)).hom s := by
      have hc : ∀ (g : (f ⁻¹ᵁ openU0).toScheme ⟶ schemeX)
          (hg : g = (f ⁻¹ᵁ openU0).ι ≫ f) (hle : subV0 ≤ g ⁻¹ᵁ openU0),
          g.appLE openU0 subV0 hle =
            ((f ⁻¹ᵁ openU0).ι ≫ f).appLE openU0 subV0 (fun x _ => x.2) := by
        rintro _ rfl _; rfl
      rw [hc _ hgRat_pi]
    rw [h2]
    have hsub : ((f ⁻¹ᵁ openU0).ι ≫ f).appLE openU0 subV0 (fun x _ => x.2) ≫
        ((f ⁻¹ᵁ openU0).ι.appIso subV0).inv ≫
        Z.presheaf.map (eqToHom himg_sub.symm).op = f.appLE openU0 V0 hV0W := by
      have hai := Scheme.Hom.appLE_appIso_inv (f ⁻¹ᵁ openU0).ι
        (U := f ⁻¹ᵁ openU0) (V := subV0) (fun x _ => x.2)
      have hmid : (f ⁻¹ᵁ openU0).ι.appLE (f ⁻¹ᵁ openU0) subV0 (fun x _ => x.2) ≫
          ((f ⁻¹ᵁ openU0).ι.appIso subV0).inv ≫ Z.presheaf.map (eqToHom himg_sub.symm).op =
          Z.presheaf.map (homOfLE hV0W).op := by
        rw [← Category.assoc, hai, ← Z.presheaf.map_comp]; rfl
      rw [← Scheme.Hom.appLE_comp_appLE (f ⁻¹ᵁ openU0).ι f openU0 (f ⁻¹ᵁ openU0) subV0
        le_rfl (fun x _ => x.2), Category.assoc, hmid, Scheme.Hom.appLE_map]
    exact congrArg (fun g => g.hom s) hsub
  have hρ0_comp : ρ0.comp (sectionComplexHom pY (chartU0 i)) = sectionComplexHom pZ V0 := by
    ext c
    change ρ0 (sectionComplexHom pY (chartU0 i) c) = sectionComplexHom pZ V0 c
    have hp1 := DFunLike.congr_fun (sectionComplexHom_appLE pX pY piHom rfl
      (inf_le_right : chartU0 i ≤ piHom ⁻¹ᵁ openU0)) c
    dsimp only [RingHom.comp_apply] at hp1
    rw [← hp1, show ρ0 ((piHom.appLE openU0 (chartU0 i) inf_le_right).hom _) =
      (f.appLE openU0 V0 hV0W).hom _ from DFunLike.congr_fun hρ0_pi _]
    exact DFunLike.congr_fun (sectionComplexHom_appLE pX pZ f hfpZ hV0W) c
  have hρ0_K : ∀ a : Γ(schemeY, chartOpen i),
      (Z.germToFunctionField V0).hom
        (ρ0 ((schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom a)) =
      algebraMap R K (ρ a) := by
    intro a
    -- Both sides equal `(Scheme.ΓSpecIso (.of K)).hom ((i1.appLE (chartOpen i) ⊤ _).hom a)`!
    have hi1_le : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ i1 ⁻¹ᵁ chartOpen i := fun p _ => by
      have hp : i1.base p = ℓ.base ((Spec.map (CommRingCat.ofHom (algebraMap R K))).base p) :=
        congrArg (fun g => g.base p) hℓ1.symm
      change i1.base p ∈ chartOpen i; rw [hp]; exact hℓ_le trivial
    have hR_side : algebraMap R K (ρ a) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
          ((i1.appLE (chartOpen i) ⊤ hi1_le).hom a) := by
      have hnat' : (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
          CommRingCat.ofHom (algebraMap R K) =
          (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of K)).hom :=
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))).symm
      change ((ℓ.appLE (chartOpen i) ⊤ hℓ_le) ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R K)).hom a = _
      rw [hnat', ← Category.assoc]
      let spRK := Spec.map (CommRingCat.ofHom (algebraMap R K))
      have h3 : ℓ.appLE (chartOpen i) ⊤ hℓ_le ≫ spRK.appTop =
          (spRK ≫ ℓ).appLE (chartOpen i) ⊤ (fun p _ => hℓ_le trivial) := by
        change ℓ.appLE (chartOpen i) ⊤ hℓ_le ≫ spRK.app ⊤ = _
        rw [spRK.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
        rfl
      have h4 : ∀ (g : Spec (CommRingCat.of K) ⟶ schemeY) (hg : g = i1)
          (hle : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ g ⁻¹ᵁ chartOpen i),
          g.appLE (chartOpen i) ⊤ hle = i1.appLE (chartOpen i) ⊤ hi1_le := by
        rintro _ rfl _; rfl
      exact congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom a)
        (h3.trans (h4 _ hℓ1 _))
    rw [hR_side]
    have hL1 : (gRat.appLE (chartU0 i) subV0 hsub_le).hom
        ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom a) =
        (gRat.appLE (chartOpen i) subV0 (hsub_le.trans fun _ hx => hx.1)).hom a := by
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    let kSub := Scheme.Opens.fromSpecStalkOfMem (f ⁻¹ᵁ openU0) ξZ hξZU0
    have hξsub : (⟨ξZ, hξZU0⟩ : (f ⁻¹ᵁ openU0).toScheme) ∈ subV0 := hξZV0
    have hk_le : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ kSub ⁻¹ᵁ subV0 := by
      intro p _
      have hsp := (IsLocalRing.specializes_closedPoint p).map kSub.base.hom.continuous
      have hcl : kSub.base (IsLocalRing.closedPoint K) = ⟨ξZ, hξZU0⟩ := by
        apply Subtype.ext
        change (kSub ≫ (f ⁻¹ᵁ openU0).ι).base _ = ξZ
        rw [Scheme.Opens.fromSpecStalkOfMem_ι]; exact Scheme.fromSpecStalk_closedPoint
      rw [hcl] at hsp
      exact hsp.mem_open subV0.isOpen hξsub
    have hi1_app : (i1.appLE (chartOpen i) ⊤ hi1_le).hom a =
        (kSub.appLE subV0 ⊤ hk_le).hom
          ((gRat.appLE (chartOpen i) subV0 (hsub_le.trans fun _ hx => hx.1)).hom a) := by
      change ((kSub ≫ gRat).appLE (chartOpen i) ⊤ hi1_le).hom a = _
      exact congrArg (fun g => g.hom a) (Scheme.Hom.appLE_comp_appLE kSub gRat
        (chartOpen i) subV0 ⊤ (hsub_le.trans fun _ hx => hx.1) hk_le).symm
    rw [hi1_app]
    change (Z.presheaf.germ V0 ξZ hξZV0).hom
        (eSub ((gRat.appLE (chartU0 i) subV0 hsub_le).hom _)) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((kSub.appLE subV0 ⊤ hk_le).hom _)
    rw [hL1]
    set t := (gRat.appLE (chartOpen i) subV0 (hsub_le.trans fun _ hx => hx.1)).hom a
    have hk_eq : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom ((kSub.appLE subV0 ⊤ hk_le).hom t) =
        (Z.presheaf.germ V0 ξZ hξZV0).hom (eSub t) := by
      have hki : kSub ≫ (f ⁻¹ᵁ openU0).ι = iK_Z := Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
      have hiK_le : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ iK_Z ⁻¹ᵁ V0 := fun p _ => by
        have hp : iK_Z.base p = (kSub.base p).1 := congrArg (fun g => g.base p) hki.symm
        change iK_Z.base p ∈ V0; rw [hp]; exact hk_le trivial
      let eSubHom : Γ((f ⁻¹ᵁ openU0).toScheme, subV0) ⟶ Γ(Z, V0) :=
        ((f ⁻¹ᵁ openU0).ι.appIso subV0).inv ≫ Z.presheaf.map (eqToHom himg_sub.symm).op
      have hke : kSub.appLE subV0 ⊤ hk_le = eSubHom ≫ iK_Z.appLE V0 ⊤ hiK_le := by
        have hnat : iK_Z.appLE V0 ⊤ hiK_le =
            (f ⁻¹ᵁ openU0).ι.appLE V0 subV0 le_rfl ≫ kSub.appLE subV0 ⊤ hk_le := by
          rw [Scheme.Hom.appLE_comp_appLE]
          exact (by rintro _ rfl _; rfl : ∀ (g : Spec (CommRingCat.of K) ⟶ Z)
            (hg : g = kSub ≫ (f ⁻¹ᵁ openU0).ι)
            (hle : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ g ⁻¹ᵁ V0),
            g.appLE V0 ⊤ hle = (kSub ≫ (f ⁻¹ᵁ openU0).ι).appLE V0 ⊤ _) iK_Z hki.symm hiK_le
        rw [hnat]; dsimp only [eSubHom]
        rw [Category.assoc, ← Category.assoc (Z.presheaf.map _), Scheme.Hom.map_appLE,
          ← Category.assoc, Scheme.Hom.appIso_inv_appLE]
        have he0 : ∀ h : subV0 ≤ subV0,
            (f ⁻¹ᵁ openU0).toScheme.presheaf.map (homOfLE h).op = 𝟙 _ := fun h => by
          have : (homOfLE h).op = 𝟙 _ := rfl
          rw [this, CategoryTheory.Functor.map_id]
        rw [he0, Category.id_comp]
      change (kSub.appLE subV0 ⊤ hk_le ≫ (Scheme.ΓSpecIso _).hom).hom t = _
      rw [hke]
      have happ' : iK_Z.appLE V0 ⊤ hiK_le ≫ (Scheme.ΓSpecIso Z.functionField).hom =
          Z.presheaf.germ V0 ξZ hξZV0 := by
        change (Z.fromSpecStalk ξZ).app V0 ≫
          (Spec Z.functionField).presheaf.map (homOfLE hiK_le).op ≫
          (Scheme.ΓSpecIso Z.functionField).hom = _
        rw [Scheme.fromSpecStalk_app hξZV0]
        simp only [Category.assoc]
        rw [← Category.assoc ((Spec Z.functionField).presheaf.map _),
          ← (Spec Z.functionField).presheaf.map_comp]
        have hid : ∀ (g : op (⊤ : (Spec Z.functionField).Opens) ⟶
            op (⊤ : (Spec Z.functionField).Opens)),
            (Spec Z.functionField).presheaf.map g = 𝟙 _ := fun g => by
          rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
        rw [hid, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
      rw [Category.assoc]
      exact congrArg (fun g => g.hom (eSub t)) happ'
    exact hk_eq.symm
  -- Verify `xR := ρ (coordEY i) ≠ 0` and `yR := ρ (coordFY i) ≠ 0`!
  let xR : R := ρ (coordEY i)
  let yR : R := ρ (coordFY i)
  have hxy_ne : xR ≠ 0 ∧ yR ≠ 0 := by
    obtain ⟨a, b, ha, hb, hprod⟩ := fromBase_m0_mul_m3_pos i
    have hnz : ρ (fromBaseChart i m0R * fromBaseChart i m3R) ≠ 0 := by
      intro hz
      have hK := (hρ0_K (fromBaseChart i m0R * fromBaseChart i m3R)).symm
      rw [hz, map_zero] at hK
      have h0 : (Z.germToFunctionField V0).hom
          (ρ0 ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom
            (fromBaseChart i m0R * fromBaseChart i m3R))) =
          (Z.germToFunctionField V0).hom
            ((f.appLE openU0 V0 hV0W).hom (baseToSecX openU0 (m0R * m3R))) := by
        congr 1
        have hfb : (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
            (fromBaseChart i (m0R * m3R)) =
            (piHom.appLE openU0 (chartU0 i) inf_le_right).hom
              (baseToSecX openU0 (m0R * m3R)) := by
          simp only [baseToSecX, fromBaseChart, awayToSection_fromBase, Scheme.Hom.appLE,
            RingHom.comp_apply, ← CommRingCat.comp_apply]
          congr 1
          simp only [Category.assoc, Scheme.Hom.naturality_assoc, ← Functor.map_comp]
          rfl
        have hmul : fromBaseChart i m0R * fromBaseChart i m3R = fromBaseChart i (m0R * m3R) := by
          simp [fromBaseChart, map_mul]
        rw [hmul, hfb, ← RingHom.comp_apply ρ0, hρ0_pi]
      rw [h0] at hK
      have hs0 : (f.appLE openU0 V0 hV0W).hom (baseToSecX openU0 (m0R * m3R)) = 0 := by
        have _ : Nonempty V0 := ⟨⟨ξZ, hξZV0⟩⟩
        exact (Z.germToFunctionField_injective V0) (hK.symm.trans (map_zero _).symm)
      -- Restrict to nonempty `V0 ⊓ f ⁻¹ᵁ Uf` where `f` is an isomorphism!
      have hξUf : ξZ ∈ V0 ⊓ f ⁻¹ᵁ Uf :=
        ⟨hξZV0, by
          change f.base ξZ ∈ Uf; rw [hfξ]
          exact ((genericPoint_spec schemeX).mem_open_set_iff Uf.isOpen).mpr (let ⟨x, hx⟩ :=
            hUf_ne; ⟨x, trivial, hx⟩)⟩
      have _ : IsIso (f ∣_ Uf) := hIsoF
      have hU0f_ne : Nonempty (openU0 ⊓ Uf : schemeX.Opens) :=
        ⟨⟨ξX, hξU0, ((genericPoint_spec schemeX).mem_open_set_iff Uf.isOpen).mpr (let ⟨x, hx⟩ :=
          hUf_ne; ⟨x, trivial, hx⟩)⟩⟩
      have hV0f : (Z.presheaf.map (homOfLE (inf_le_left : V0 ⊓ f ⁻¹ᵁ Uf ≤ V0)).op).hom
          ((f.appLE openU0 V0 hV0W).hom (baseToSecX openU0 (m0R * m3R))) =
          (f.appLE (openU0 ⊓ Uf) (V0 ⊓ f ⁻¹ᵁ Uf)
            (fun z hz => ⟨hV0W hz.1, hz.2⟩)).hom
            (baseToSecX (openU0 ⊓ Uf) (m0R * m3R)) := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
        have hm : (schemeX.presheaf.map (homOfLE (inf_le_left : openU0 ⊓ Uf ≤ openU0)).op ≫
            f.appLE (openU0 ⊓ Uf) (V0 ⊓ f ⁻¹ᵁ Uf) (fun z hz => ⟨hV0W hz.1, hz.2⟩)).hom
              (baseToSecX openU0 (m0R * m3R)) =
            (f.appLE openU0 (V0 ⊓ f ⁻¹ᵁ Uf) (fun z hz => hV0W hz.1)).hom
              (baseToSecX openU0 (m0R * m3R)) := by
          exact congrArg (fun g => g.hom (baseToSecX openU0 (m0R * m3R)))
            (Scheme.Hom.map_appLE f (show V0 ⊓ f ⁻¹ᵁ Uf ≤ f ⁻¹ᵁ (openU0 ⊓ Uf) from
              fun z hz => ⟨hV0W hz.1, hz.2⟩)
              (homOfLE (inf_le_left : openU0 ⊓ Uf ≤ openU0)).op)
        refine hm.symm.trans (congrArg
          (f.appLE (openU0 ⊓ Uf) (V0 ⊓ f ⁻¹ᵁ Uf) (fun z hz => ⟨hV0W hz.1, hz.2⟩)).hom ?_)
        exact (congrArg (fun g => g.hom
            ((Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom (m0R * m3R)))
          (schemeX.presheaf.map_comp (homOfLE (le_top : openU0 ≤ ⊤)).op
            (homOfLE (inf_le_left : openU0 ⊓ Uf ≤ openU0)).op)).symm
      rw [hs0, map_zero] at hV0f
      -- `f ∣_ (openU0 ⊓ Uf)` is an iso, so `f.app (openU0 ⊓ Uf)` is an iso, and restriction
      -- on integral `Z` is injective!
      have hIso0f : IsIso (f ∣_ (openU0 ⊓ Uf)) :=
        isIso_restrict_of_le f inf_le_right hIsoF
      have hle_pre : V0 ⊓ f ⁻¹ᵁ Uf ≤ f ⁻¹ᵁ (openU0 ⊓ Uf) := fun z hz => ⟨hV0W hz.1, hz.2⟩
      have _ : Nonempty (V0 ⊓ f ⁻¹ᵁ Uf : Z.Opens) := ⟨⟨ξZ, hξUf⟩⟩
      have happ0 : (f.app (openU0 ⊓ Uf)).hom (baseToSecX (openU0 ⊓ Uf) (m0R * m3R)) = 0 :=
        map_injective_of_isIntegral (X := Z) (homOfLE hle_pre) (by
          rw [map_zero]; simpa [Scheme.Hom.appLE] using hV0f)
      have _ : IsIso (f.app (openU0 ⊓ Uf)) := isIso_app_of_isIso_restrict f (openU0 ⊓ Uf)
      have hb0 : baseToSecX (openU0 ⊓ Uf) (m0R * m3R) = 0 :=
        ((ConcreteCategory.isIso_iff_bijective (f.app (openU0 ⊓ Uf))).mp inferInstance).1
          (happ0.trans (map_zero _).symm)
      have hm0 : (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).inv.hom (m0R * m3R) = 0 :=
        map_injective_of_isIntegral (X := schemeX) (homOfLE (le_top : openU0 ⊓ Uf ≤ ⊤))
          (by rw [map_zero]; simpa [baseToSecX] using hb0)
      have : m0R * m3R = 0 :=
        (Scheme.ΓSpecIso (CommRingCat.of BaseRing)).symm.commRingCatIsoToRingEquiv.injective
          (hm0.trans (map_zero _).symm)
      exact mul_ne_zero m0R_ne_zero m3R_ne_zero this
    rw [hprod, map_mul, map_pow, map_pow] at hnz
    exact ⟨fun hx => hnz (by change xR ^ a * yR ^ b = 0; rw [hx, zero_pow (by omega), zero_mul]),
      fun hy => hnz (by change xR ^ a * yR ^ b = 0; rw [hy, zero_pow (by omega), mul_zero])⟩
  exact ⟨i, ρ, V0, hV0V, hV0W, hξZV0, ρ0, hρ_comp, hρ0_pi, hρ0_comp, hρ0_K, hxy_ne⟩

lemma isKlt_X : IsKlt 2 schemeX pX := by
  refine ⟨isNormalComplexVariety_X, isQGorenstein_X, ?_⟩
  intro Z pZ f hSZ hPB η hExc
  obtain ⟨hIntZ, _, _, _, hSmZ⟩ := hSZ
  obtain ⟨hfpZ, _, Uf, hUf_ne, hIsoF⟩ := hPB
  obtain ⟨⟨hD, hR⟩, _⟩ := hExc
  have _ : IsIntegral schemeX := isNormalComplexVariety_X.choose
  have _ : IsDomain (Z.presheaf.stalk η) := hD
  have _ : IsDiscreteValuationRing (Z.presheaf.stalk η) := hR
  obtain ⟨V, hVA, hηV, ⟨bV⟩⟩ := exists_affine_kaehler_basis_of_smooth2 pZ η
  let cV := sectionComplexHom pZ V
  let τ : DForms 2 Γ(Z, V) cV := wedge2 cV (bV 0) (bV 1)
  have hτ_gen : IsFreeRankOneGenerator Γ(Z, V) τ :=
    isFreeRankOneGenerator_wedge2_of_basis cV bV
  obtain ⟨i, ρ, V0, hV0V, hV0W, hξZV0, ρ0, hρ_comp, hρ0_pi, hρ0_comp, hρ0_K, hxy_ne⟩ :=
    valuative_chart_pullback pZ f hfpZ hUf_ne hIsoF η hD hR V hηV
  let R := Z.presheaf.stalk η
  let K := Z.functionField
  let ξZ := genericPoint Z
  let ξX := genericPoint schemeX
  have hfξ : f.base ξZ = ξX := birational_genericPoint_eq f hUf_ne hIsoF
  let xR : R := ρ (coordEY i)
  let yR : R := ρ (coordFY i)
  have _ : Nonempty V0 := ⟨⟨ξZ, hξZV0⟩⟩
  -- Apply `dvr_wedge2_val_bound` in the DVR `R = Z.presheaf.stalk η`!
  have hα_top : IsDiscreteValuationRing.addVal R xR ≠ ⊤ :=
    (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hxy_ne.1
  have hβ_top : IsDiscreteValuationRing.addVal R yR ≠ ⊤ :=
    (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hxy_ne.2
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp hα_top
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hβ_top
  let cR := stalkComplexHom pZ η
  let τR : DForms 2 R cR := dFormsMap 2 cV cR (Z.presheaf.germ V η hηV).hom
    (sectionComplexHom_germ pZ V η hηV) τ
  have hτR_gen : IsFreeRankOneGenerator R τR :=
    isFreeRankOneGenerator_dFormsMap_loc cV cR (Z.presheaf.germ V η hηV).hom
      (sectionComplexHom_germ pZ V η hηV) (hVA.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl
      (hVA.isLocalization_stalk ⟨η, hηV⟩) hτ_gen
  obtain ⟨J, hJ, hJ_val⟩ := dvr_wedge2_val_bound cR hD hR hτR_gen hxy_ne.1 hxy_ne.2 hα.symm hβ.symm
  -- Express `ρ0^*(omegaChart i) = J0 • τ|_{V0}` on `V0` (shrinking to a basic open of `V` in `V0`)!
  obtain ⟨sV, hsV_le, hξsV⟩ := hVA.exists_basicOpen_le (⟨ξZ, hξZV0⟩ : V0) (hV0V hξZV0)
  let V1 : Z.Opens := Z.basicOpen sV
  have hV1_ne : Nonempty V1 := ⟨⟨ξZ, hξsV⟩⟩
  have hV1V0 : V1 ≤ V0 := hsV_le
  have hV1V : V1 ≤ V := Z.basicOpen_le sV
  have hV1W : V1 ≤ f ⁻¹ᵁ openU0 := hV1V0.trans hV0W
  let cV1 := sectionComplexHom pZ V1
  let τV1 : DForms 2 Γ(Z, V1) cV1 := dFormsMap 2 cV cV1
    (Z.presheaf.map (homOfLE hV1V).op).hom (sectionComplexHom_map pZ hV1V) τ
  have hτV1_gen : IsFreeRankOneGenerator Γ(Z, V1) τV1 :=
    isFreeRankOneGenerator_dFormsMap_loc cV cV1
      (Z.presheaf.map (homOfLE hV1V).op).hom (sectionComplexHom_map pZ hV1V)
      (Submonoid.powers sV) (hVA.isLocalization_basicOpen sV) hτ_gen
  let ρ1 : Γ(schemeY, chartU0 i) →+* Γ(Z, V1) :=
    (Z.presheaf.map (homOfLE hV1V0).op).hom.comp ρ0
  have hρ1_comp : ρ1.comp (sectionComplexHom pY (chartU0 i)) = cV1 := by
    ext c
    change (Z.presheaf.map (homOfLE hV1V0).op).hom (ρ0 (sectionComplexHom pY (chartU0 i) c)) = _
    rw [show ρ0 (sectionComplexHom pY (chartU0 i) c) = sectionComplexHom pZ V0 c from
      DFunLike.congr_fun hρ0_comp c]
    exact DFunLike.congr_fun (sectionComplexHom_map pZ hV1V0) c
  let ωV1 : DForms 2 Γ(Z, V1) cV1 :=
    dFormsMap 2 (sectionComplexHom pY (chartU0 i)) cV1 ρ1 hρ1_comp
      (dFormsMap 2 (sectionComplexHom pY (chartOpen i)) (sectionComplexHom pY (chartU0 i))
        (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
        (sectionComplexHom_map pY inf_le_left) (omegaChart i))
  obtain ⟨J1, hJ1, _⟩ := hτV1_gen ωV1
  -- Show `(Z.germToFunctionField V1) J1 = algebraMap R K J` in `K`!
  let cK := stalkComplexHom pZ ξZ
  have hξZV : ξZ ∈ V := hV1V hξsV
  have hτK_gen : IsFreeRankOneGenerator K
      (dFormsMap 2 cV cK (Z.presheaf.germ V ξZ hξZV).hom
        (sectionComplexHom_germ pZ V ξZ hξZV) τ) := by
    have _ : Nonempty V := ⟨⟨η, hηV⟩⟩
    have _ : IsDomain Γ(Z, V) :=
      Function.Injective.isDomain (Z.germToFunctionField V).hom (Z.germToFunctionField_injective V)
    have _ : IsFractionRing Γ(Z, V) K := functionField_isFractionRing_of_isAffineOpen Z V hVA
    have hFR : @IsLocalization Γ(Z, V) _ (nonZeroDivisors Γ(Z, V)) K _
        (Z.presheaf.germ V ξZ hξZV).hom.toAlgebra :=
      functionField_isFractionRing_of_isAffineOpen Z V hVA
    exact isFreeRankOneGenerator_dFormsMap_loc cV cK
      (Z.presheaf.germ V ξZ hξZV).hom (sectionComplexHom_germ pZ V ξZ hξZV)
      (nonZeroDivisors Γ(Z, V)) hFR hτ_gen
  have hJ1_eq_J : (Z.germToFunctionField V1).hom J1 = algebraMap R K J := by
    have hcRK : (algebraMap R K).comp cR = cK := by
      ext c
      change (Z.presheaf.stalkSpecializes (genericPoint_specializes η)).hom
        ((Z.presheaf.germ ⊤ η trivial).hom (sectionComplexHom pZ ⊤ c)) = _
      have hgs := TopCat.Presheaf.germ_stalkSpecializes Z.presheaf (U := ⊤) (show η ∈ (⊤ : Z.Opens)
        from trivial)
        (genericPoint_specializes η)
      exact congrArg (fun g => g.hom (sectionComplexHom pZ ⊤ c)) hgs
    have hcV1K : (Z.germToFunctionField V1).hom.comp cV1 = cK :=
      sectionComplexHom_germ pZ V1 ξZ hξsV
    have hL := congrArg (dFormsMap 2 cV1 cK (Z.germToFunctionField V1).hom hcV1K) hJ1
    have hR' := congrArg (dFormsMap 2 cR cK (algebraMap R K) hcRK) hJ
    rw [LinearMap.map_smulₛₗ] at hL hR'
    have hτL : dFormsMap 2 cV1 cK (Z.germToFunctionField V1).hom hcV1K τV1 =
        dFormsMap 2 cV cK (Z.presheaf.germ V ξZ hξZV).hom
          (sectionComplexHom_germ pZ V ξZ hξZV) τ := by
      unfold τV1; rw [dFormsMap_comp']
      refine dFormsMap_congr_hom _ _ ?_ _ _ τ; ext a
      change (Z.presheaf.map (homOfLE hV1V).op ≫ Z.presheaf.germ V1 ξZ hξsV).hom a = _
      rw [Z.presheaf.germ_res]
    have hτR : dFormsMap 2 cR cK (algebraMap R K) hcRK τR =
        dFormsMap 2 cV cK (Z.presheaf.germ V ξZ hξZV).hom
          (sectionComplexHom_germ pZ V ξZ hξZV) τ := by
      unfold τR; rw [dFormsMap_comp']
      refine dFormsMap_congr_hom _ _ ?_ _ _ τ; ext a
      change (Z.presheaf.germ V η hηV ≫
        Z.presheaf.stalkSpecializes (genericPoint_specializes η)).hom a = _
      rw [TopCat.Presheaf.germ_stalkSpecializes]
    have hωEq : dFormsMap 2 cV1 cK (Z.germToFunctionField V1).hom hcV1K ωV1 =
        dFormsMap 2 cR cK (algebraMap R K) hcRK (wedge2 cR (kD cR xR) (kD cR yR)) := by
      rw [dFormsMap_wedge2_kD]
      unfold ωV1 omegaChart
      rw [dFormsMap_comp', dFormsMap_comp', dFormsMap_wedge2_kD]
      have hg1 : ∀ a : Γ(schemeY, chartOpen i),
          (Z.germToFunctionField V1).hom
            (ρ1 ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom a)) =
          algebraMap R K (ρ a) := fun a => by
        refine Eq.trans ?_ (hρ0_K a)
        change (Z.presheaf.map (homOfLE hV1V0).op ≫ Z.presheaf.germ V1 ξZ hξsV).hom _ = _
        rw [Z.presheaf.germ_res]
      dsimp only [RingHom.comp_apply]; rw [hg1 (coordEY i), hg1 (coordFY i)]
    rw [hτL] at hL
    rw [hτR, ← hωEq, ← hL] at hR'
    let ωK := algebraMap R K J • dFormsMap 2 cV cK (Z.presheaf.germ V ξZ hξZV).hom
      (sectionComplexHom_germ pZ V ξZ hξZV) τ
    exact ((hτK_gen ωK).choose_spec.2 _ hR').trans
      ((hτK_gen ωK).choose_spec.2 _ rfl).symm
  -- Pullback relation on `V1`: `f^*(sigmaU0) = g1 • τV1^{⊗ 2}` with `g1 = ρ1(gChartU0 i) * J1^2`!
  let g1 : Γ(Z, V1) := ρ1 (gChartU0 i) * J1 ^ 2
  have hpull : pluriFormsMap 2 2 (sectionComplexHom pX openU0) cV1
      (f.appLE openU0 V1 hV1W).hom (sectionComplexHom_appLE pX pZ f hfpZ hV1W)
      (globalPluriGen.sec openU0 le_top (isAffineOpen_X_basicOpen m0R) smooth2_openU0) =
      g1 • tensorPowElem 2 τV1 := by
    rw [globalPluriGen_openU0]
    have h1 := congrArg (pluriFormsMap 2 2 (sectionComplexHom pY (chartU0 i)) cV1 ρ1 hρ1_comp)
      (chart_pullback_sigmaU0 i)
    have hcomp1 : pluriFormsMap 2 2 (sectionComplexHom pY (chartU0 i)) cV1 ρ1 hρ1_comp
        (pluriFormsMap 2 2 (sectionComplexHom pX openU0) (sectionComplexHom pY (chartU0 i))
          (piHom.appLE openU0 (chartU0 i) inf_le_right).hom
          (sectionComplexHom_appLE pX pY piHom rfl inf_le_right) sigmaU0) =
        pluriFormsMap 2 2 (sectionComplexHom pX openU0) cV1
          (ρ1.comp (piHom.appLE openU0 (chartU0 i) inf_le_right).hom)
          (by rw [RingHom.comp_assoc, sectionComplexHom_appLE pX pY piHom rfl inf_le_right,
                hρ1_comp]) sigmaU0 :=
      pluriFormsMap_comp 2 2 _ _ _ _ _ _ _ _ sigmaU0
    have hrhs1 : pluriFormsMap 2 2 (sectionComplexHom pY (chartU0 i)) cV1 ρ1 hρ1_comp
        (gChartU0 i • tensorPowElem 2
          (dFormsMap 2 (sectionComplexHom pY (chartOpen i)) (sectionComplexHom pY (chartU0 i))
            (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
            (sectionComplexHom_map pY inf_le_left) (omegaChart i))) =
        g1 • tensorPowElem 2 τV1 := by
      rw [LinearMap.map_smulₛₗ, pluriFormsMap_tensorPowElem]
      change ρ1 (gChartU0 i) • tensorPowElem 2 ωV1 = _
      rw [← hJ1, tensorPowElem_smul, smul_smul]
    refine (pluriFormsMap_congr_hom _ _ ?_ _ _ sigmaU0).trans
      (hcomp1.symm.trans (h1.trans hrhs1))
    ext s
    change (f.appLE openU0 V1 hV1W).hom s =
      (Z.presheaf.map (homOfLE hV1V0).op).hom
        (ρ0 ((piHom.appLE openU0 (chartU0 i) inf_le_right).hom s))
    rw [← RingHom.comp_apply ρ0, hρ0_pi, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  -- Prove `J ≠ 0` (since `f^*(sigmaU0) ≠ 0` on nonempty `V1 ⊓ f ⁻¹ᵁ Uf` where `f` is an iso)!
  have hJ_ne : J ≠ 0 := by
    intro hJ0
    have hJ10 : J1 = 0 := (Z.germToFunctionField_injective V1) (by
      rw [hJ1_eq_J, hJ0, map_zero]; exact (map_zero _).symm)
    have hg10 : g1 = 0 := by simp [g1, hJ10]
    rw [hg10, zero_smul, globalPluriGen_openU0] at hpull
    -- Restrict `hpull` to an affine open `W' ≤ V1 ⊓ f ⁻¹ᵁ Uf` containing `ξZ`; on `openU0 ⊓ Uf`,
    -- `f ∣_ (openU0 ⊓ Uf)` is an iso, so `f^*(sigmaU0)` is a free rank-1 generator of nonzero ring!
    have hξ1f : ξZ ∈ V1 ⊓ f ⁻¹ᵁ Uf :=
      ⟨hξsV, by
        change f.base ξZ ∈ Uf; rw [hfξ]
        exact ((genericPoint_spec schemeX).mem_open_set_iff Uf.isOpen).mpr (let ⟨x, hx⟩ :=
          hUf_ne; ⟨x, trivial, hx⟩)⟩
    obtain ⟨_, ⟨W', hW'A, rfl⟩, hξW', hW'le⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open hξ1f (V1 ⊓ f ⁻¹ᵁ Uf).isOpen
    have hW'1 : W' ≤ V1 := fun z hz => (hW'le hz).1
    have hW'0f : W' ≤ f ⁻¹ᵁ (openU0 ⊓ Uf) := fun z hz => ⟨hV1W (hW'le hz).1, (hW'le hz).2⟩
    have hIso0f : IsIso (f ∣_ (openU0 ⊓ Uf)) :=
      isIso_restrict_of_le f inf_le_right hIsoF
    let U' : schemeX.Opens :=
      (openU0 ⊓ Uf).ι ''ᵁ ((inv (f ∣_ (openU0 ⊓ Uf))) ⁻¹ᵁ ((f ⁻¹ᵁ (openU0 ⊓ Uf)).ι ⁻¹ᵁ W'))
    have hU'le : U' ≤ openU0 := fun _ ⟨u, _, hu⟩ => hu ▸ u.2.1
    have hpreU' : f ⁻¹ᵁ U' = W' := by
      ext z; constructor
      · rintro ⟨u, hu, huf⟩
        have hzu : z ∈ f ⁻¹ᵁ (openU0 ⊓ Uf) := by
          change f.base z ∈ openU0 ⊓ Uf; rw [← huf]; exact u.2
        have hfeq : (f ∣_ (openU0 ⊓ Uf)).base ⟨z, hzu⟩ = u :=
          Subtype.ext (by
            change ((f ∣_ (openU0 ⊓ Uf)) ≫ (openU0 ⊓ Uf).ι).base ⟨z, hzu⟩ = u.1
            rw [morphismRestrict_ι]; exact huf.symm)
        have hinveq : (inv (f ∣_ (openU0 ⊓ Uf))).base u = ⟨z, hzu⟩ := by
          rw [← hfeq]
          change ((f ∣_ (openU0 ⊓ Uf)) ≫ inv (f ∣_ (openU0 ⊓ Uf))).base ⟨z, hzu⟩ = ⟨z, hzu⟩
          rw [IsIso.hom_inv_id]; rfl
        have hu' : ((inv (f ∣_ (openU0 ⊓ Uf))).base u).1 ∈ W' := hu
        rwa [hinveq] at hu'
      · intro hz
        let z0 : (f ⁻¹ᵁ (openU0 ⊓ Uf)).toScheme := ⟨z, hW'0f hz⟩
        have hfz : ((f ∣_ (openU0 ⊓ Uf)).base z0).1 = f.base z := by
          change ((f ∣_ (openU0 ⊓ Uf)) ≫ (openU0 ⊓ Uf).ι).base z0 = f.base z
          rw [morphismRestrict_ι]; rfl
        refine ⟨(f ∣_ (openU0 ⊓ Uf)).base z0, ?_, hfz⟩
        change (((f ∣_ (openU0 ⊓ Uf)) ≫ inv (f ∣_ (openU0 ⊓ Uf))).base z0).1 ∈ W'
        rw [IsIso.hom_inv_id]; exact hz
    have hIsoU' : IsIso (f ∣_ U') :=
      isIso_restrict_of_le f (fun _ ⟨u, _, hu⟩ => hu ▸ u.2) hIso0f
    have hU'A : IsAffineOpen U' := by
      have _ : IsAffine (f ⁻¹ᵁ U').toScheme := hpreU' ▸ hW'A
      exact IsAffine.of_isIso (inv (f ∣_ U'))
    have _ : IsIso (f.app U') := isIso_app_of_isIso_restrict f U'
    let eUW : Γ(schemeX, U') ≃+* Γ(Z, W') :=
      ((asIso (f.app U')).trans
        (Z.presheaf.mapIso (eqToIso hpreU').op.symm)).commRingCatIsoToRingEquiv
    have hgenU' : IsFreeRankOneGenerator Γ(schemeX, U')
        (pluriFormsMap 2 2 (sectionComplexHom pX openU0) (sectionComplexHom pX U')
          (schemeX.presheaf.map (homOfLE hU'le).op).hom
          (sectionComplexHom_map pX hU'le) sigmaU0) :=
      isFreeRankOneGenerator_on_sub_affine pX (isAffineOpen_X_basicOpen m0R)
        hU'A hU'le sigmaU0_isGen
    have heUW_c : eUW.toRingHom.comp (sectionComplexHom pX U') = sectionComplexHom pZ W' :=
      sectionComplexHom_appLE pX pZ f hfpZ (le_of_eq hpreU'.symm)
    have hgenW' := isFreeRankOneGenerator_pluriFormsMap_equiv _ _ eUW heUW_c hgenU'
    have hzeroW' : pluriFormsMap 2 2 _ _ eUW.toRingHom heUW_c
        (pluriFormsMap 2 2 _ _ (schemeX.presheaf.map (homOfLE hU'le).op).hom
          (sectionComplexHom_map pX hU'le) sigmaU0) = 0 := by
      have h0 := congrArg (pluriFormsMap 2 2 cV1 (sectionComplexHom pZ W')
        (Z.presheaf.map (homOfLE hW'1).op).hom (sectionComplexHom_map pZ hW'1)) hpull
      rw [map_zero, pluriFormsMap_comp'] at h0
      rw [pluriFormsMap_comp']
      refine (pluriFormsMap_congr_hom _ _ ?_ _ _ sigmaU0).trans h0
      ext s
      change (schemeX.presheaf.map (homOfLE hU'le).op ≫ f.app U' ≫
          Z.presheaf.map (eqToIso hpreU').inv.op).hom s =
        (f.appLE openU0 V1 hV1W ≫ Z.presheaf.map (homOfLE hW'1).op).hom s
      congr 1
      rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE, f.naturality_assoc, ← Z.presheaf.map_comp]
      rfl
    rw [hzeroW'] at hgenW'
    have h10 : (1 : Γ(Z, W')) = 0 :=
      ((hgenW' 0).choose_spec.2 1 (smul_zero 1)).trans
        ((hgenW' 0).choose_spec.2 0 (smul_zero 0)).symm
    have _ : Nonempty W' := ⟨⟨ξZ, hξW'⟩⟩
    have _ : Nontrivial Γ(Z, W') :=
      ⟨⟨1, 0, fun h => one_ne_zero (α := K) (by
        simpa using congrArg (Z.germToFunctionField W').hom h)⟩⟩
    exact one_ne_zero h10
  -- Finish the DVR order computation & strict inequality `a > -1`!
  obtain ⟨vJ, hvJ⟩ := WithTop.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hJ_ne)
  have hvJ_ge : α + β - 1 ≤ vJ := by
    rw [← hvJ] at hJ_val
    exact WithTop.coe_le_coe.mp hJ_val
  let num : R := J ^ 2
  let den : R := cR 64 * (xR ^ epsE i * yR ^ epsF i)
  let u : ℕ := 2 * vJ
  let v : ℕ := epsE i * α + epsF i * β
  let k : ℤ := (u : ℤ) - (v : ℤ)
  have hc64_u : IsUnit (cR 64) :=
    (Ne.isUnit (by norm_num : (64 : ℂ) ≠ 0)).map cR
  have hnum_ne : num ≠ 0 := pow_ne_zero 2 hJ_ne
  have hden_ne : den ≠ 0 :=
    mul_ne_zero hc64_u.ne_zero (mul_ne_zero (pow_ne_zero _ hxy_ne.1) (pow_ne_zero _ hxy_ne.2))
  have hnum_val : IsDiscreteValuationRing.addVal R num = (u : ℕ∞) := by
    change IsDiscreteValuationRing.addVal R (J ^ 2) = ((2 * vJ : ℕ) : ℕ∞)
    rw [IsDiscreteValuationRing.addVal_pow, ← hvJ]; norm_cast
  have hden_val : IsDiscreteValuationRing.addVal R den = (v : ℕ∞) := by
    change IsDiscreteValuationRing.addVal R (cR 64 * (xR ^ epsE i * yR ^ epsF i)) = _
    rw [IsDiscreteValuationRing.addVal_mul,
      show IsDiscreteValuationRing.addVal R (cR 64) = 0 from
        IsDiscreteValuationRing.addVal_eq_zero_of_unit hc64_u.unit, zero_add,
      IsDiscreteValuationRing.addVal_mul]
    have hcases : (epsE i = 0 ∧ epsF i = 1) ∨ (epsE i = 1 ∧ epsF i = 0) := by
      fin_cases i <;> simp [epsE, epsF]
    rcases hcases with ⟨he, hf⟩ | ⟨he, hf⟩
    · rw [he, hf, pow_zero, pow_one, IsDiscreteValuationRing.addVal_one, zero_add, ← hβ]
      simp only [v, he, hf, zero_mul, one_mul, zero_add]; rfl
    · rw [he, hf, pow_one, pow_zero, IsDiscreteValuationRing.addVal_one, add_zero, ← hα]
      simp only [v, he, hf, zero_mul, one_mul, add_zero]; rfl
  have hmul_K : algebraMap R K den * (Z.germToFunctionField V1).hom g1 = algebraMap R K num := by
    change algebraMap R K den *
      (Z.germToFunctionField V1).hom (ρ1 (gChartU0 i) * J1 ^ 2) = algebraMap R K (J ^ 2)
    rw [map_mul (Z.germToFunctionField V1).hom, map_pow, hJ1_eq_J, ← map_pow, ← mul_assoc]
    suffices h1 : algebraMap R K den * (Z.germToFunctionField V1).hom (ρ1 (gChartU0 i)) = 1 by
      rw [h1, one_mul]
    have hdenK : algebraMap R K den =
        (Z.germToFunctionField V1).hom (ρ1 (sectionComplexHom pY (chartU0 i) 64 *
          (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
            (coordEY i ^ epsE i * coordFY i ^ epsF i))) := by
      have hg1 : ∀ a : Γ(schemeY, chartOpen i),
          (Z.germToFunctionField V1).hom
            (ρ1 ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom a)) =
          algebraMap R K (ρ a) := fun a => by
        refine Eq.trans ?_ (hρ0_K a)
        change (Z.presheaf.map (homOfLE hV1V0).op ≫ Z.presheaf.germ V1 ξZ hξsV).hom _ = _
        rw [Z.presheaf.germ_res]
      rw [map_mul ρ1, map_mul (Z.germToFunctionField V1).hom, hg1]
      have h64 : (Z.germToFunctionField V1).hom (ρ1 (sectionComplexHom pY (chartU0 i) 64)) =
          algebraMap R K (cR 64) := by
        have hcm : sectionComplexHom pY (chartU0 i) 64 =
            (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom
              (sectionComplexHom pY (chartOpen i) 64) :=
          (DFunLike.congr_fun
            (sectionComplexHom_map pY (inf_le_left : chartU0 i ≤ chartOpen i)) 64).symm
        rw [hcm, hg1]
        congr 1; exact DFunLike.congr_fun hρ_comp 64
      rw [h64]; simp [den, xR, yR, map_mul, map_pow]
    rw [hdenK, ← map_mul, ← map_mul, gChartU0_mul_den, map_one, map_one]
  have hk_ge : (-1 : ℤ) ≤ k := by
    have heps : epsE i + epsF i = 1 := by fin_cases i <;> rfl
    have hv_le : v ≤ α + β := by
      fin_cases i <;> simp [v, epsE, epsF]
    change (-1 : ℤ) ≤ (2 * vJ : ℕ) - (v : ℕ)
    omega
  refine ⟨(k : ℚ) / 2, ?_, by
    have : (-1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk_ge
    linarith⟩
  exact ⟨hIntZ, hD, hR, ⊤, trivial, 2, globalPluriGen, openU0, le_top,
    isAffineOpen_X_basicOpen m0R, smooth2_openU0, V, hVA, hηV, τ, hτ_gen, V1, hV1_ne,
    hV1V, hV1W, sectionComplexHom_appLE pX pZ f hfpZ hV1W, sectionComplexHom_map pZ hV1V,
    g1, k, hpull, ⟨num, den, u, v, hnum_ne, hden_ne, hmul_K, hnum_val, hden_val, rfl⟩,
    by ring⟩

/-- In a DVR `R` which is the localization of `Poly2` at a prime `P`, if `X 0 ∈ P` or `X 1 ∈ P`
then `addVal R (X 0) + addVal R (X 1) = 1`! -/
lemma poly2_dvr_coord_val {A R : Type} [CommRing A] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (e : Poly2 ≃+* A) (P : Ideal A) [P.IsPrime]
    [Algebra A R] [IsLocalization.AtPrime R P]
    (hmem : e pU ∈ P ∨ e pV ∈ P) :
    (IsDiscreteValuationRing.addVal R (algebraMap A R (e pU)) = 1 ∧
      IsDiscreteValuationRing.addVal R (algebraMap A R (e pV)) = 0) ∨
    (IsDiscreteValuationRing.addVal R (algebraMap A R (e pU)) = 0 ∧
      IsDiscreteValuationRing.addVal R (algebraMap A R (e pV)) = 1) := by
  have _ : IsDomain A := e.symm.toMulEquiv.isDomain Poly2
  have hinj : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R (le_nonZeroDivisors_of_noZeroDivisors (fun h0 : (0 : A)
      ∈ P.primeCompl => h0 P.zero_mem))
  -- Helper: if `j : Fin 2` has `e (X j) ∈ P`, then `P = Ideal.span {e (X j)}`!
  have hprime_coord : ∀ j : Fin 2, e (MvPolynomial.X j) ∈ P →
      IsDiscreteValuationRing.addVal R (algebraMap A R (e (MvPolynomial.X j))) = 1 ∧
      IsDiscreteValuationRing.addVal R (algebraMap A R (e (MvPolynomial.X (1 - j)))) = 0 := by
    intro j hj
    let q : A := e (MvPolynomial.X j)
    let q' : A := e (MvPolynomial.X (1 - j))
    let Q : Ideal A := Ideal.span {q}
    have hQprime : Q.IsPrime := by
      let ev : Poly2 →+* Polynomial ℂ :=
        (MvPolynomial.aeval (fun k : Fin 2 => if k = j then (0 : Polynomial ℂ) else
          Polynomial.X)).toRingHom
      have hker : Ideal.comap e.toRingHom Q = RingHom.ker ev := by
        ext p
        simp only [Ideal.mem_comap, RingHom.mem_ker, Q, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨a, ha⟩
          have hp : p = MvPolynomial.X j * e.symm a :=
            e.injective (by simpa [q, map_mul] using ha)
          rw [hp, map_mul]; simp [ev]
        · intro hev
          have hsub : p - MvPolynomial.aeval
              (fun k : Fin 2 => if k = j then (0 : Poly2) else MvPolynomial.X k) p =
              ∑ d ∈ p.support.filter (fun d => 1 ≤ d j),
                MvPolynomial.X j * (MvPolynomial.C (coeff d p) *
                  MvPolynomial.X j ^ (d j - 1) * MvPolynomial.X (1 - j) ^ d (1 - j)) := by
            have hterm : ∀ d : Fin 2 →₀ ℕ,
                monomial d (coeff d p) - MvPolynomial.aeval
                  (fun k : Fin 2 => if k = j then (0 : Poly2) else MvPolynomial.X k)
                  (monomial d (coeff d p)) =
                if 1 ≤ d j then MvPolynomial.X j * (MvPolynomial.C (coeff d p) *
                  MvPolynomial.X j ^ (d j - 1) * MvPolynomial.X (1 - j) ^ d (1 - j)) else 0 := by
              intro d
              have hm : monomial d (coeff d p) = MvPolynomial.C (coeff d p) *
                  MvPolynomial.X j ^ d j * MvPolynomial.X (1 - j) ^ d (1 - j) := by
                fin_cases j
                · change _ = MvPolynomial.C (coeff d p) * pU ^ d 0 * pV ^ d 1
                  rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 d]
                · change _ = MvPolynomial.C (coeff d p) * pV ^ d 1 * pU ^ d 0
                  rw [show MvPolynomial.C (coeff d p) * pV ^ d 1 * pU ^ d 0 =
                    MvPolynomial.C (coeff d p) * (pU ^ d 0 * pV ^ d 1) by ring,
                    ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 d]
              by_cases hd : 1 ≤ d j
              · rw [if_pos hd, hm]
                have hne : 1 - j ≠ j := by fin_cases j <;> omega
                simp only [map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X, if_true,
                  if_neg hne, zero_pow (show d j ≠ 0 by omega), mul_zero, zero_mul, sub_zero]
                have hpow : MvPolynomial.X (R := ℂ) j ^ d j =
                    MvPolynomial.X j * MvPolynomial.X j ^ (d j - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
                rw [hpow]; ring
              · have hd0 : d j = 0 := by omega
                have hne : 1 - j ≠ j := by fin_cases j <;> omega
                rw [if_neg hd, hm, hd0, pow_zero, mul_one]
                simp [hne, algebraMap_eq]
            conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
            simp_rw [hterm, Finset.sum_filter]
          have hev0 : MvPolynomial.aeval
              (fun k : Fin 2 => if k = j then (0 : Poly2) else MvPolynomial.X k) p = 0 := by
            let lift : Polynomial ℂ →+* Poly2 :=
              (Polynomial.aeval (MvPolynomial.X (1 - j))).toRingHom
            have hcomp : lift.comp ev = (MvPolynomial.aeval
                (fun k : Fin 2 => if k = j then (0 : Poly2) else MvPolynomial.X k)).toRingHom := by
              apply MvPolynomial.ringHom_ext'
              · ext c; simp [lift, ev]
              · intro k; fin_cases j <;> fin_cases k <;> simp [lift, ev]
            have hc := DFunLike.congr_fun hcomp p
            dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hc
            rw [← hc, hev, map_zero]
          rw [hev0, sub_zero, ← Finset.mul_sum] at hsub
          obtain ⟨q0, hq0⟩ : ∃ q0 : Poly2, p = MvPolynomial.X j * q0 := ⟨_, hsub⟩
          refine ⟨e q0, ?_⟩
          change e p = e (MvPolynomial.X j) * e q0
          rw [← map_mul, ← hq0]
      have hkerP : (RingHom.ker ev).IsPrime :=
        RingHom.ker_isPrime ev
      refine ⟨fun htop => hkerP.ne_top (by rw [← hker, htop]; rfl), fun {x y} hxy => ?_⟩
      have hxy' : e.symm x * e.symm y ∈ RingHom.ker ev := by
        rw [← hker]; simpa [map_mul] using hxy
      rcases hkerP.mem_or_mem hxy' with hx | hy
      · rw [← hker] at hx
        have hx' : e (e.symm x) ∈ Q := hx
        rw [e.apply_symm_apply] at hx'; exact Or.inl hx'
      · rw [← hker] at hy
        have hy' : e (e.symm y) ∈ Q := hy
        rw [e.apply_symm_apply] at hy'; exact Or.inr hy'
    have hQle : Q ≤ P := (Ideal.span_le).mpr (Set.singleton_subset_iff.mpr hj)
    -- Map `Q` to `QR := Ideal.map (algebraMap A R) Q` in the DVR `R`: nonzero prime ⇒ maximal!
    let QR : Ideal R := Ideal.map (algebraMap A R) Q
    have hcomap : Ideal.comap (algebraMap A R) QR = Q :=
      IsLocalization.under_map_of_isPrime_disjoint P.primeCompl R hQprime
        (Set.disjoint_left.mpr fun _ (hpa : _ ∉ P) (ha : _ ∈ Q) => hpa (hQle ha))
    have hQR_prime : QR.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl R Q hQprime
        (Set.disjoint_left.mpr fun _ (hpa : _ ∉ P) (ha : _ ∈ Q) => hpa (hQle ha))
    have hqR_ne : algebraMap A R q ≠ 0 := fun h0 =>
      MvPolynomial.X_ne_zero (R := ℂ) j (e.injective (by
        simpa [q] using hinj (h0.trans (map_zero _).symm)))
    have hQR_ne : QR ≠ ⊥ := fun hb =>
      hqR_ne (Ideal.mem_bot.mp (hb ▸ Ideal.mem_map_of_mem (algebraMap A R)
        (Ideal.subset_span rfl)))
    -- In a DVR, `QR = span {ϖ ^ n}` with `n ≥ 1` and prime ⇒ `QR = maximalIdeal R`!
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, hqu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hqR_ne hϖ
    have hQR_eq : QR = Ideal.span {algebraMap A R q} := by
      simp [QR, Q, Ideal.map_span]
    have hn1 : n = 1 := by
      have hn0 : n ≠ 0 := by
        intro h0; subst h0
        have hu : IsUnit (algebraMap A R q) := by simp [hqu]
        exact hQR_prime.ne_top (by rw [hQR_eq, Ideal.span_singleton_eq_top.mpr hu])
      have hmemϖ : ϖ ∈ QR := hQR_prime.mem_of_pow_mem n (by
        rw [hQR_eq, Ideal.mem_span_singleton]
        exact ⟨↑(u⁻¹), by rw [hqu, mul_comm _ (↑u⁻¹ : R), ← mul_assoc, Units.inv_mul, one_mul]⟩)
      rw [hQR_eq, Ideal.mem_span_singleton] at hmemϖ
      obtain ⟨c, hc⟩ := hmemϖ
      have hv := congrArg (IsDiscreteValuationRing.addVal R) hc
      rw [IsDiscreteValuationRing.addVal_uniformizer hϖ, IsDiscreteValuationRing.addVal_mul,
        hqu, IsDiscreteValuationRing.addVal_def' u hϖ n] at hv
      have hle : (n : ℕ∞) ≤ 1 := le_self_add.trans hv.symm.le
      have : n ≤ 1 := WithTop.coe_le_coe.mp hle
      omega
    have hv1 : IsDiscreteValuationRing.addVal R (algebraMap A R q) = 1 := by
      rw [hqu, IsDiscreteValuationRing.addVal_def' u hϖ n, hn1]; rfl
    have hP_eq : P = Q := by
      refine le_antisymm (fun a ha => ?_) hQle
      have haM : algebraMap A R a ∈ IsLocalRing.maximalIdeal R := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R]
        exact Ideal.mem_map_of_mem _ ha
      have hM_eq : IsLocalRing.maximalIdeal R = QR := by
        rw [hϖ.maximalIdeal_eq, hQR_eq, hqu, hn1, pow_one]
        apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        · exact ⟨↑(u⁻¹), by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩
        · exact ⟨↑u, mul_comm _ _⟩
      rw [hM_eq] at haM
      rwa [← hcomap]
    have hq'_not : q' ∉ P := by
      rw [hP_eq, Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      have hp : MvPolynomial.X (1 - j) = MvPolynomial.X j * e.symm c :=
        e.injective (by simpa [q, q', map_mul] using hc)
      have hev := congrArg (MvPolynomial.aeval (fun k : Fin 2 => if k = j then (0 : ℂ) else 1)) hp
      have hne : 1 - j ≠ j := by fin_cases j <;> omega
      simp [hne] at hev
    have hq'_u : IsUnit (algebraMap A R q') :=
      IsLocalization.map_units R (⟨q', hq'_not⟩ : P.primeCompl)
    exact ⟨hv1, IsDiscreteValuationRing.addVal_eq_zero_of_unit hq'_u.unit⟩
  rcases hmem with hu | hv
  · exact Or.inl (hprime_coord 0 hu)
  · obtain ⟨h1, h0⟩ := hprime_coord 1 hv
    exact Or.inr ⟨h0, h1⟩

lemma exists_discrepancy_pi (η : schemeY) (hExc : IsExceptionalDivisor piHom η) :
    ∃ a : ℚ, IsDiscrepancy 2 pX pY piHom η a ∧ Int.floor (-a) = 0 := by
  obtain ⟨⟨hD, hR⟩, hNotIso⟩ := hExc
  have _ : IsDomain (schemeY.presheaf.stalk η) := hD
  have _ : IsDiscreteValuationRing (schemeY.presheaf.stalk η) := hR
  have _ : IsIntegral schemeY := isIntegral_schemeY
  obtain ⟨i, hηi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show η ∈ ⨆ k, chartOpen k by rw [iSup_chartOpen]; trivial)
  let hCA := isAffineOpen_chartOpen i
  let P : Ideal Γ(schemeY, chartOpen i) := hCA.primeIdealOf ⟨η, hηi⟩
  let R := schemeY.presheaf.stalk η
  let _ : Algebra Γ(schemeY, chartOpen i) R :=
    (schemeY.presheaf.germ (chartOpen i) η hηi).hom.toAlgebra
  have _ : IsLocalization.AtPrime R P := hCA.isLocalization_stalk ⟨η, hηi⟩
  have hn0 : piHom.base η ∉ openU0 := fun h0 => hNotIso ⟨openU0, h0, isIso_piHom_openU0⟩
  have hfb_mem : fromBaseChart i m0R ∈ P := by
    by_contra hnot
    have hmem : η ∈ schemeY.basicOpen (fromBaseChart i m0R) := by
      have hp : (⟨P, inferInstance⟩ : PrimeSpectrum Γ(schemeY, chartOpen i)) ∈
          PrimeSpectrum.basicOpen (fromBaseChart i m0R) := hnot
      rw [← hCA.fromSpec_preimage_basicOpen] at hp
      have hfp : hCA.fromSpec.base ⟨P, inferInstance⟩ = η :=
        hCA.fromSpec_primeIdealOf ⟨η, hηi⟩
      rwa [← hfp]
    rw [basicOpen_fromBaseChart] at hmem
    exact hn0 hmem.2
  obtain ⟨a0, b0, _, _, hm0_eq⟩ := fromBase_m0_chart i
  rw [hm0_eq] at hfb_mem
  have hcoord_mem : coordEY i ∈ P ∨ coordFY i ∈ P := by
    have hPp : P.IsPrime := ((isAffineOpen_chartOpen i).primeIdealOf ⟨η, hηi⟩).isPrime
    rcases hPp.mem_or_mem hfb_mem with he | hf
    · exact Or.inl (hPp.mem_of_pow_mem a0 he)
    · exact Or.inr (hPp.mem_of_pow_mem b0 hf)
  have hval := poly2_dvr_coord_val (R := R) (chartPolyRingEquiv i) P hcoord_mem
  let cR := stalkComplexHom pY η
  let fac : Γ(schemeY, chartOpen i) := coordEY i ^ epsE i * coordFY i ^ epsF i
  have hfac_val : ∃ v : ℕ, v ≤ 1 ∧
      IsDiscreteValuationRing.addVal R (algebraMap _ R fac) = (v : ℕ∞) := by
    rcases hval with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · refine ⟨epsE i, by fin_cases i <;> simp [epsE], ?_⟩
      dsimp only [fac]
      rw [map_mul, map_pow, map_pow, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow]
      change epsE i • IsDiscreteValuationRing.addVal R (algebraMap _ R (chartPolyRingEquiv i pU)) +
        epsF i • IsDiscreteValuationRing.addVal R (algebraMap _ R (chartPolyRingEquiv i pV)) = _
      rw [h1, h0]; fin_cases i <;> simp [epsE, epsF]
    · refine ⟨epsF i, by fin_cases i <;> simp [epsF], ?_⟩
      dsimp only [fac]
      rw [map_mul, map_pow, map_pow, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow]
      change epsE i • IsDiscreteValuationRing.addVal R (algebraMap _ R (chartPolyRingEquiv i pU)) +
        epsF i • IsDiscreteValuationRing.addVal R (algebraMap _ R (chartPolyRingEquiv i pV)) = _
      rw [h0, h1]; fin_cases i <;> simp [epsE, epsF]
  obtain ⟨v, hv1, hfv⟩ := hfac_val
  let den : R := cR 64 * algebraMap _ R fac
  have hc64_u : IsUnit (cR 64) := (Ne.isUnit (by norm_num : (64 : ℂ) ≠ 0)).map cR
  have hden_val : IsDiscreteValuationRing.addVal R den = (v : ℕ∞) := by
    change IsDiscreteValuationRing.addVal R (cR 64 * algebraMap _ R fac) = _
    rw [IsDiscreteValuationRing.addVal_mul,
      show IsDiscreteValuationRing.addVal R (cR 64) = 0 from
        IsDiscreteValuationRing.addVal_eq_zero_of_unit hc64_u.unit, zero_add, hfv]
  have hden_ne : den ≠ 0 := fun h0 => by
    rw [h0, IsDiscreteValuationRing.addVal_zero] at hden_val
    exact WithTop.top_ne_coe hden_val
  have _ : Nonempty (chartU0 i) := chartU0_nonempty i
  have hmul : (schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom den *
      (schemeY.germToFunctionField (chartU0 i)).hom (gChartU0 i) =
      (schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom 1 := by
    have hdenK : (schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom den =
        (schemeY.germToFunctionField (chartU0 i)).hom
          (sectionComplexHom pY (chartU0 i) 64 *
            (schemeY.presheaf.map (homOfLE inf_le_left).op).hom fac) := by
      have hgK : ∀ s : Γ(schemeY, chartOpen i),
          (schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom
            ((schemeY.presheaf.germ (chartOpen i) η hηi).hom s) =
          (schemeY.germToFunctionField (chartU0 i)).hom
            ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom s) := fun s => by
        change (schemeY.presheaf.germ (chartOpen i) η hηi ≫
          schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom s =
          (schemeY.presheaf.map (homOfLE inf_le_left).op ≫
            schemeY.presheaf.germ (chartU0 i) (genericPoint schemeY) _).hom s
        rw [TopCat.Presheaf.germ_stalkSpecializes, schemeY.presheaf.germ_res]
      have hfacK : (schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom
          (algebraMap _ R fac) =
          (schemeY.germToFunctionField (chartU0 i)).hom
            ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom fac) := hgK fac
      have h64K : (schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom (cR 64) =
          (schemeY.germToFunctionField (chartU0 i)).hom (sectionComplexHom pY (chartU0 i) 64) := by
        have hc1 : cR 64 = (schemeY.presheaf.germ (chartOpen i) η hηi).hom
            (sectionComplexHom pY (chartOpen i) 64) :=
          (DFunLike.congr_fun (sectionComplexHom_germ pY (chartOpen i) η hηi) 64).symm
        have hc2 : sectionComplexHom pY (chartU0 i) 64 =
            (schemeY.presheaf.map (homOfLE (inf_le_left : chartU0 i ≤ chartOpen i)).op).hom
              (sectionComplexHom pY (chartOpen i) 64) :=
          (DFunLike.congr_fun
            (sectionComplexHom_map pY (inf_le_left : chartU0 i ≤ chartOpen i)) 64).symm
        rw [hc1, hc2]; exact hgK _
      have hm1 := map_mul (schemeY.presheaf.stalkSpecializes (genericPoint_specializes η)).hom
        (cR 64) (algebraMap Γ(schemeY, chartOpen i) R fac)
      have hm2 := map_mul (schemeY.germToFunctionField (chartU0 i)).hom
        (sectionComplexHom pY (chartU0 i) 64)
        ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom fac)
      exact hm1.trans (by rw [h64K, hfacK, ← hm2])
    rw [hdenK, ← map_mul, gChartU0_mul_den, map_one, map_one]
  let k : ℤ := -(v : ℤ)
  let a : ℚ := (k : ℚ) / 2
  have hfl : Int.floor (-a) = 0 := by
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · simp [a, k]
    · simp only [a, k, Nat.cast_one, Int.cast_neg, Int.cast_one]
      norm_num
  refine ⟨a, ⟨isIntegral_schemeY, hD, hR, ⊤, trivial, 2, globalPluriGen, openU0, le_top,
    isAffineOpen_X_basicOpen m0R, smooth2_openU0, chartOpen i, hCA, hηi, omegaChart i,
    omegaChart_isGen i, chartU0 i, inferInstance, inf_le_left, inf_le_right,
    sectionComplexHom_appLE pX pY piHom rfl inf_le_right,
    sectionComplexHom_map pY inf_le_left, gChartU0 i, k,
    by rw [globalPluriGen_openU0]; exact chart_pullback_sigmaU0 i,
    ⟨1, den, 0, v, one_ne_zero, hden_ne, hmul,
      by simp, hden_val, by simp [k]⟩,
    by dsimp only [a]; ring⟩, hfl⟩

noncomputable def discY (η : schemeY) : ℚ :=
  @dite _ (IsExceptionalDivisor piHom η) (Classical.propDecidable _)
    (fun h => (exists_discrepancy_pi η h).choose) (fun _ => 0)

lemma isDiscrepancy_pi (η : schemeY) (h : IsExceptionalDivisor piHom η) :
    IsDiscrepancy 2 pX pY piHom η (discY η) := by
  unfold discY; rw [dif_pos h]; exact (exists_discrepancy_pi η h).choose_spec.1

lemma floor_neg_discY (η : schemeY) (h : IsExceptionalDivisor piHom η) :
    Int.floor (-discY η) = 0 := by
  unfold discY; rw [dif_pos h]; exact (exists_discrepancy_pi η h).choose_spec.2

-- ============================================================================
-- Part E: Glued canonical sheaf `ω_Y`, `CanonicalSheafData`, and `S = ⊤`
-- ============================================================================

lemma isFreeRankOneGenerator_dForms_sub_affine {U W : schemeY.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hWU : W ≤ U)
    {τ : DForms 2 Γ(schemeY, U) (sectionComplexHom pY U)}
    (hτ : IsFreeRankOneGenerator Γ(schemeY, U) τ) :
    IsFreeRankOneGenerator Γ(schemeY, W)
      (dFormsMap 2 (sectionComplexHom pY U) (sectionComplexHom pY W)
        (schemeY.presheaf.map (homOfLE hWU).op).hom (sectionComplexHom_map pY hWU) τ) := by
  have hcov : ∀ x : W, ∃ (s : Γ(schemeY, W)) (t : Γ(schemeY, U)),
      x.1 ∈ schemeY.basicOpen s ∧ schemeY.basicOpen s = schemeY.basicOpen t := fun x => by
    obtain ⟨t, s, hst, hxt⟩ := exists_basicOpen_le_affine_inter hU hW x.1 ⟨hWU x.2, x.2⟩
    exact ⟨s, t, hst ▸ hxt, hst.symm⟩
  choose sFn tFn hxs hst using hcov
  obtain ⟨F, hF⟩ := hW.isCompact.elim_finite_subcover
    (fun x : W => (schemeY.basicOpen (sFn x) : Set schemeY))
    (fun x => (schemeY.basicOpen (sFn x)).isOpen)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hxs ⟨z, hz⟩⟩)
  have hspan : Ideal.span (Set.range fun x : F => sFn x.1) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have _ : M.IsPrime := hM.isPrime
    let y : schemeY := hW.fromSpec.base ⟨M, hM.isPrime⟩
    have hyW : y ∈ W := by rw [← hW.opensRange_fromSpec]; exact ⟨⟨M, hM.isPrime⟩, rfl⟩
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF hyW)
    have hmem : (⟨M, hM.isPrime⟩ : PrimeSpectrum Γ(schemeY, W)) ∈
        PrimeSpectrum.basicOpen (sFn x) := by rwa [← hW.fromSpec_preimage_basicOpen]
    exact hmem (hle (Ideal.subset_span ⟨⟨x, hxF⟩, rfl⟩))
  let B : F → Type := fun x => Γ(schemeY, schemeY.basicOpen (sFn x.1))
  let N : F → Type := fun x => DForms 2 (B x) (sectionComplexHom pY (schemeY.basicOpen (sFn x.1)))
  let _ : ∀ x : F, Module (B x) (N x) := fun _ => inferInstance
  let _ : ∀ x : F, Algebra Γ(schemeY, W) (B x) := fun x =>
    (schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom.toAlgebra
  let mWN : ∀ x : F, Module Γ(schemeY, W) (N x) := fun x =>
    Module.compHom (N x) (schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom
  have _ : ∀ x : F, @IsScalarTower Γ(schemeY, W) (B x) (N x) _ _ (mWN x).toSMul := fun x =>
    ⟨fun r b m => by
      change ((schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom r * b) • m =
        (schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom r • (b • m)
      rw [mul_smul]⟩
  let g : ∀ x : F, DForms 2 Γ(schemeY, W) (sectionComplexHom pY W) →ₗ[Γ(schemeY, W)] N x :=
    fun x =>
      { toAddHom := (dFormsMap 2 (sectionComplexHom pY W)
          (sectionComplexHom pY (schemeY.basicOpen (sFn x.1)))
          (schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom
          (sectionComplexHom_map pY _)).toAddHom
        map_smul' := fun r m => (dFormsMap 2 _ _ _ _).map_smul' r m }
  refine isFreeRankOneGenerator_of_span_eq_top _ F (fun x => sFn x.1) hspan N B
    (fun x => hW.isLocalization_basicOpen (sFn x.1)) g
    (fun x => isLocalizedModule_dFormsMap2_any (sectionComplexHom pY W)
      (sectionComplexHom pY (schemeY.basicOpen (sFn x.1)))
      (schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom
      (sectionComplexHom_map pY _) (Submonoid.powers (sFn x.1))
      (hW.isLocalization_basicOpen (sFn x.1)) rfl (g x) fun _ => rfl)
    (fun x => ?_)
  have hleU : schemeY.basicOpen (sFn x.1) ≤ U :=
    (hst x.1).le.trans (schemeY.basicOpen_le (tFn x.1))
  change IsFreeRankOneGenerator (B x)
    (dFormsMap 2 (sectionComplexHom pY W) (sectionComplexHom pY (schemeY.basicOpen (sFn x.1)))
      (schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom
      (sectionComplexHom_map pY _)
      (dFormsMap 2 (sectionComplexHom pY U) (sectionComplexHom pY W)
        (schemeY.presheaf.map (homOfLE hWU).op).hom (sectionComplexHom_map pY hWU) τ))
  rw [dFormsMap_comp']
  have hlocU : @IsLocalization.Away Γ(schemeY, U) _ (tFn x.1) (B x) _
      (schemeY.presheaf.map (homOfLE hleU).op).hom.toAlgebra :=
    hU.isLocalization_of_eq_basicOpen (tFn x.1)
      (homOfLE hleU) (hst x.1)
  have hmap : (schemeY.presheaf.map (homOfLE (schemeY.basicOpen_le (sFn x.1))).op).hom.comp
      (schemeY.presheaf.map (homOfLE hWU).op).hom =
      (schemeY.presheaf.map (homOfLE hleU).op).hom := by
    ext a; change (schemeY.presheaf.map _ ≫ schemeY.presheaf.map _).hom a = _
    rw [← schemeY.presheaf.map_comp]; rfl
  rw [dFormsMap_congr_hom _ _ hmap _ (sectionComplexHom_map pY hleU) τ]
  exact isFreeRankOneGenerator_dFormsMap_loc (sectionComplexHom pY U)
    (sectionComplexHom pY (schemeY.basicOpen (sFn x.1)))
    (schemeY.presheaf.map (homOfLE hleU).op).hom (sectionComplexHom_map pY hleU)
    (Submonoid.powers (tFn x.1)) hlocU hτ

lemma isAffineOpen_chartInter (i j : Fin 4) : IsAffineOpen (chartOpen i ⊓ chartOpen j) :=
  (isAffineOpen_chartOpen i).inf (isAffineOpen_chartOpen j)

lemma omegaChart_res_isGen (i : Fin 4) {W : schemeY.Opens} (hW : IsAffineOpen W)
    (hWi : W ≤ chartOpen i) :
    IsFreeRankOneGenerator Γ(schemeY, W)
      (dFormsMap 2 (sectionComplexHom pY (chartOpen i)) (sectionComplexHom pY W)
        (schemeY.presheaf.map (homOfLE hWi).op).hom (sectionComplexHom_map pY hWi)
        (omegaChart i)) :=
  isFreeRankOneGenerator_dForms_sub_affine (isAffineOpen_chartOpen i) hW hWi (omegaChart_isGen i)

noncomputable def transJ (i j : Fin 4) : Γ(schemeY, chartOpen i ⊓ chartOpen j) :=
  ((exists_transition_unit
    (omegaChart_res_isGen i (isAffineOpen_chartInter i j) inf_le_left)
    (omegaChart_res_isGen j (isAffineOpen_chartInter i j) inf_le_right)).choose :
    Γ(schemeY, chartOpen i ⊓ chartOpen j))

lemma transJ_spec (i j : Fin 4) :
    dFormsMap 2 (sectionComplexHom pY (chartOpen i))
        (sectionComplexHom pY (chartOpen i ⊓ chartOpen j))
        (schemeY.presheaf.map (homOfLE inf_le_left).op).hom
        (sectionComplexHom_map pY inf_le_left) (omegaChart i) =
      transJ i j • dFormsMap 2 (sectionComplexHom pY (chartOpen j))
        (sectionComplexHom pY (chartOpen i ⊓ chartOpen j))
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map pY inf_le_right) (omegaChart j) :=
  (exists_transition_unit
    (omegaChart_res_isGen i (isAffineOpen_chartInter i j) inf_le_left)
    (omegaChart_res_isGen j (isAffineOpen_chartInter i j) inf_le_right)).choose_spec

lemma transJ_self (i : Fin 4) : transJ i i = 1 := by
  have hgen := omegaChart_res_isGen i (isAffineOpen_chartInter i i) inf_le_right
  have hsp := transJ_spec i i
  have hlr : (homOfLE (inf_le_left : chartOpen i ⊓ chartOpen i ≤ chartOpen i)) =
      homOfLE inf_le_right := rfl
  exact ((hgen _).choose_spec.2 (transJ i i) hsp.symm).trans
    ((hgen _).choose_spec.2 1 (one_smul _ _)).symm

lemma transJ_cocycle (i j k : Fin 4) :
    (schemeY.presheaf.map (homOfLE (show chartOpen i ⊓ chartOpen j ⊓ chartOpen k ≤
        chartOpen i ⊓ chartOpen k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op).hom (transJ i k) =
    (schemeY.presheaf.map (homOfLE (show chartOpen i ⊓ chartOpen j ⊓ chartOpen k ≤
        chartOpen j ⊓ chartOpen k from
      le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op).hom (transJ j k) *
    (schemeY.presheaf.map (homOfLE (inf_le_left :
        chartOpen i ⊓ chartOpen j ⊓ chartOpen k ≤ chartOpen i ⊓ chartOpen j)).op).hom
      (transJ i j) := by
  let W := chartOpen i ⊓ chartOpen j ⊓ chartOpen k
  have hWA : IsAffineOpen W := (isAffineOpen_chartInter i j).inf (isAffineOpen_chartOpen k)
  have hgen := omegaChart_res_isGen k hWA inf_le_right
  have hik := congrArg (dFormsMap 2 _ (sectionComplexHom pY W)
    (schemeY.presheaf.map (homOfLE (show W ≤ chartOpen i ⊓ chartOpen k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op).hom
    (sectionComplexHom_map pY _)) (transJ_spec i k)
  have hij := congrArg (dFormsMap 2 _ (sectionComplexHom pY W)
    (schemeY.presheaf.map (homOfLE (inf_le_left : W ≤ chartOpen i ⊓ chartOpen j)).op).hom
    (sectionComplexHom_map pY _)) (transJ_spec i j)
  have hjk := congrArg (dFormsMap 2 _ (sectionComplexHom pY W)
    (schemeY.presheaf.map (homOfLE (show W ≤ chartOpen j ⊓ chartOpen k from
      le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op).hom
    (sectionComplexHom_map pY _)) (transJ_spec j k)
  simp only [LinearMap.map_smulₛₗ, dFormsMap_comp'] at hik hij hjk
  have hres : ∀ {l : Fin 4} (h1 h2 : W ≤ chartOpen l) (c1 c2),
      dFormsMap 2 (sectionComplexHom pY (chartOpen l)) (sectionComplexHom pY W)
        ((schemeY.presheaf.map (homOfLE h1).op).hom) c1 (omegaChart l) =
      dFormsMap 2 (sectionComplexHom pY (chartOpen l)) (sectionComplexHom pY W)
        ((schemeY.presheaf.map (homOfLE h2).op).hom) c2 (omegaChart l) :=
    fun _ _ _ _ => rfl
  have hcomp : ∀ {U1 U2 : schemeY.Opens} (a : W ≤ U1) (b : U1 ≤ U2),
      (schemeY.presheaf.map (homOfLE a).op).hom.comp
        (schemeY.presheaf.map (homOfLE b).op).hom =
      (schemeY.presheaf.map (homOfLE (a.trans b)).op).hom := fun _ _ => by
    ext x; change (schemeY.presheaf.map _ ≫ schemeY.presheaf.map _).hom x =
      _; rw [← schemeY.presheaf.map_comp]; rfl
  have hmapW : ∀ {U1 U2 : schemeY.Opens} (a : W ≤ U1) (b : U1 ≤ U2)
      (ω : DForms 2 Γ(schemeY, U2) (sectionComplexHom pY U2)),
      dFormsMap 2 (sectionComplexHom pY U2) (sectionComplexHom pY W)
        ((schemeY.presheaf.map (homOfLE a).op).hom.comp
          (schemeY.presheaf.map (homOfLE b).op).hom)
        (by rw [RingHom.comp_assoc, sectionComplexHom_map pY b, sectionComplexHom_map pY a]) ω =
      dFormsMap 2 (sectionComplexHom pY U2) (sectionComplexHom pY W)
        (schemeY.presheaf.map (homOfLE (a.trans b)).op).hom
        (sectionComplexHom_map pY (a.trans b)) ω := fun a b ω =>
    dFormsMap_congr_hom _ _ (hcomp a b) _ _ ω
  simp only [hmapW] at hik hij hjk
  rw [hjk, smul_smul, mul_comm] at hij
  exact ((hgen _).choose_spec.2 _ hik.symm).trans ((hgen _).choose_spec.2 _ hij.symm).symm
noncomputable def omegaY : schemeY.Modules :=
  mkGluedModule schemeY chartOpen transJ

lemma affine_zero_of_basicOpen_zero {Y : Scheme.{0}} {ι : Type} [Fintype ι] {U : Y.Opens}
    (hU : IsAffineOpen U) (fi : ι → Γ(Y, U)) (hsp : Ideal.span (Set.range fi) = ⊤)
    (d : Γ(Y, U))
    (hd : ∀ x : ι, (Y.presheaf.map (homOfLE (Y.basicOpen_le (fi x))).op).hom d = 0) :
    d = 0 := by
  have hpow : ∀ x : ι, ∃ n : ℕ, fi x ^ n * d = 0 := fun x => by
    let _ : Algebra Γ(Y, U) Γ(Y, Y.basicOpen (fi x)) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le (fi x))).op).hom.toAlgebra
    have _ : IsLocalization.Away (fi x) Γ(Y, Y.basicOpen (fi x)) :=
      hU.isLocalization_basicOpen (fi x)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (fi x)) Γ(Y, Y.basicOpen (fi x)) d).mp (hd x)
    exact ⟨n, hn⟩
  choose nFn hnFn using hpow
  let Nmax : ℕ := Finset.univ.sup nFn
  have htop : (Ideal.span (Set.range fun x : ι => fi x ^ Nmax)).radical = ⊤ := by
    rw [eq_top_iff, ← hsp, Ideal.span_le]
    rintro _ ⟨x, rfl⟩; exact ⟨Nmax, Ideal.subset_span ⟨x, rfl⟩⟩
  obtain ⟨m, hm⟩ := (by rw [htop]; trivial : (1 : Γ(Y, U)) ∈ (Ideal.span _).radical)
  rw [one_pow, Ideal.mem_span_range_iff_exists_fun] at hm
  calc d = 1 * d := (one_mul d).symm
    _ = (∑ x : ι, hm.choose x * fi x ^ Nmax) * d := by rw [hm.choose_spec]
    _ = ∑ x : ι, hm.choose x * fi x ^ (Nmax - nFn x) * (fi x ^ nFn x * d) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        have hle : nFn x ≤ Nmax := Finset.le_sup (Finset.mem_univ x)
        calc hm.choose x * fi x ^ Nmax * d
            = hm.choose x * (fi x ^ (Nmax - nFn x) * fi x ^ nFn x) * d := by
                rw [← pow_add, Nat.sub_add_cancel hle]
          _ = hm.choose x * fi x ^ (Nmax - nFn x) * (fi x ^ nFn x * d) := by ring
    _ = 0 := Finset.sum_eq_zero fun x _ => by rw [hnFn x, mul_zero]

lemma presheaf_map_comp_hom {Y : Scheme.{0}} {U1 U2 U3 : Y.Opens} (a : U1 ≤ U2) (b : U2 ≤ U3) :
    (Y.presheaf.map (homOfLE a).op).hom.comp (Y.presheaf.map (homOfLE b).op).hom =
      (Y.presheaf.map (homOfLE (a.trans b)).op).hom := by
  ext z
  exact (congrArg (fun g => g.hom z) (Y.presheaf.map_comp (homOfLE b).op (homOfLE a).op)).symm

lemma dFormsMap_res_res {Y : Scheme.{0}} (p : Y ⟶ complexBase) {U1 U2 U3 : Y.Opens}
    (a : U1 ≤ U2) (b : U2 ≤ U3) (η : DForms 2 Γ(Y, U3) (sectionComplexHom p U3)) :
    dFormsMap 2 (sectionComplexHom p U2) (sectionComplexHom p U1)
      (Y.presheaf.map (homOfLE a).op).hom (sectionComplexHom_map p a)
      (dFormsMap 2 (sectionComplexHom p U3) (sectionComplexHom p U2)
        (Y.presheaf.map (homOfLE b).op).hom (sectionComplexHom_map p b) η) =
    dFormsMap 2 (sectionComplexHom p U3) (sectionComplexHom p U1)
      (Y.presheaf.map (homOfLE (a.trans b)).op).hom (sectionComplexHom_map p (a.trans b)) η := by
  have hc : ((Y.presheaf.map (homOfLE a).op).hom.comp
      (Y.presheaf.map (homOfLE b).op).hom).comp (sectionComplexHom p U3) =
      sectionComplexHom p U1 := by
    rw [presheaf_map_comp_hom a b, sectionComplexHom_map p (a.trans b)]
  exact (dFormsMap_comp 2 _ _ _ _ _ _ _ hc η).trans
    (dFormsMap_congr_hom _ _ (presheaf_map_comp_hom a b) _ _ η)

lemma dFormsMap_j_res {Y : Scheme.{0}} (p : Y ⟶ complexBase) (C : Fin 4 → Y.Opens)
    (ω : ∀ i, DForms 2 Γ(Y, C i) (sectionComplexHom p (C i)))
    (J : ∀ i j, Γ(Y, C i ⊓ C j))
    (hJ : ∀ i j, dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_left).op).hom (sectionComplexHom_map p inf_le_left) (ω i) =
      J i j • dFormsMap 2 (sectionComplexHom p (C j)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map p inf_le_right) (ω j))
    {W : Y.Opens} (i j : Fin 4) (h : W ≤ C i ⊓ C j) :
    dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p W)
      (Y.presheaf.map (homOfLE (h.trans inf_le_left)).op).hom
      (sectionComplexHom_map p _) (ω i) =
    (Y.presheaf.map (homOfLE h).op).hom (J i j) •
      dFormsMap 2 (sectionComplexHom p (C j)) (sectionComplexHom p W)
        (Y.presheaf.map (homOfLE (h.trans inf_le_right)).op).hom
        (sectionComplexHom_map p _) (ω j) := by
  have h1 := congrArg (dFormsMap 2 _ (sectionComplexHom p W)
    (Y.presheaf.map (homOfLE h).op).hom (sectionComplexHom_map p h)) (hJ i j)
  exact (dFormsMap_res_res p h inf_le_left (ω i)).symm.trans
    (h1.trans (((dFormsMap 2 _ (sectionComplexHom p W)
      (Y.presheaf.map (homOfLE h).op).hom (sectionComplexHom_map p h)).map_smulₛₗ _ _).trans
      (congrArg (_ • ·) (dFormsMap_res_res p h inf_le_right (ω j)))))

noncomputable def dFormsCoordGen {Y : Scheme.{0}} [Scheme.IsSeparated Y] (p : Y ⟶ complexBase)
    (C : Fin 4 → Y.Opens) (hCA : ∀ i, IsAffineOpen (C i))
    (ω : ∀ i, DForms 2 Γ(Y, C i) (sectionComplexHom p (C i)))
    (hω : ∀ (i : Fin 4) {W : Y.Opens}, IsAffineOpen W → ∀ (h : W ≤ C i),
      IsFreeRankOneGenerator Γ(Y, W)
        (dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p W)
          (Y.presheaf.map (homOfLE h).op).hom (sectionComplexHom_map p h) (ω i)))
    (V : Y.Opens) (hV : IsAffineOpen V) (α : DForms 2 Γ(Y, V) (sectionComplexHom p V))
    (i : Fin 4) : Γ(Y, V ⊓ C i) :=
  (hω i (hV.inf (hCA i)) inf_le_right
    (dFormsMap 2 (sectionComplexHom p V) (sectionComplexHom p (V ⊓ C i))
      (Y.presheaf.map (homOfLE inf_le_left).op).hom
      (sectionComplexHom_map p inf_le_left) α)).choose

lemma dFormsCoordGen_spec {Y : Scheme.{0}} [Scheme.IsSeparated Y] (p : Y ⟶ complexBase)
    (C : Fin 4 → Y.Opens) (hCA : ∀ i, IsAffineOpen (C i))
    (ω : ∀ i, DForms 2 Γ(Y, C i) (sectionComplexHom p (C i)))
    (hω : ∀ (i : Fin 4) {W : Y.Opens}, IsAffineOpen W → ∀ (h : W ≤ C i),
      IsFreeRankOneGenerator Γ(Y, W)
        (dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p W)
          (Y.presheaf.map (homOfLE h).op).hom (sectionComplexHom_map p h) (ω i)))
    (V : Y.Opens) (hV : IsAffineOpen V) (α : DForms 2 Γ(Y, V) (sectionComplexHom p V))
    (i : Fin 4) :
    dFormsCoordGen p C hCA ω hω V hV α i •
      dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p (V ⊓ C i))
        (Y.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map p inf_le_right) (ω i) =
    dFormsMap 2 (sectionComplexHom p V) (sectionComplexHom p (V ⊓ C i))
      (Y.presheaf.map (homOfLE inf_le_left).op).hom
      (sectionComplexHom_map p inf_le_left) α :=
  (hω i (hV.inf (hCA i)) inf_le_right
    _).choose_spec.1

noncomputable def dFormsToGluedGen {Y : Scheme.{0}} [Scheme.IsSeparated Y] (p : Y ⟶ complexBase)
    (C : Fin 4 → Y.Opens) (hCA : ∀ i, IsAffineOpen (C i))
    (ω : ∀ i, DForms 2 Γ(Y, C i) (sectionComplexHom p (C i)))
    (hω : ∀ (i : Fin 4) {W : Y.Opens}, IsAffineOpen W → ∀ (h : W ≤ C i),
      IsFreeRankOneGenerator Γ(Y, W)
        (dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p W)
          (Y.presheaf.map (homOfLE h).op).hom (sectionComplexHom_map p h) (ω i)))
    (J : ∀ i j, Γ(Y, C i ⊓ C j))
    (hJ : ∀ i j, dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_left).op).hom (sectionComplexHom_map p inf_le_left) (ω i) =
      J i j • dFormsMap 2 (sectionComplexHom p (C j)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map p inf_le_right) (ω j))
    (V : Y.Opens) (hV : IsAffineOpen V) :
    DForms 2 Γ(Y, V) (sectionComplexHom p V) →ₗ[Γ(Y, V)] GluedSec Y C J V where
  toFun α := ⟨dFormsCoordGen p C hCA ω hω V hV α, fun i j => by
    let W : Y.Opens := V ⊓ (C i ⊓ C j)
    have hgen := hω j (hV.inf ((hCA i).inf (hCA j))) (inf_le_right.trans inf_le_right)
    have hLi : W ≤ V ⊓ C i := le_inf inf_le_left (inf_le_right.trans inf_le_left)
    have hLj : W ≤ V ⊓ C j := le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have hiW := congrArg (dFormsMap 2 _ (sectionComplexHom p W)
      (Y.presheaf.map (homOfLE hLi).op).hom (sectionComplexHom_map p hLi))
      (dFormsCoordGen_spec p C hCA ω hω V hV α i)
    have hjW := congrArg (dFormsMap 2 _ (sectionComplexHom p W)
      (Y.presheaf.map (homOfLE hLj).op).hom (sectionComplexHom_map p hLj))
      (dFormsCoordGen_spec p C hCA ω hω V hV α j)
    have hJW := congrArg (dFormsMap 2 _ (sectionComplexHom p W)
      (Y.presheaf.map (homOfLE (inf_le_right : W ≤ C i ⊓ C j)).op).hom
      (sectionComplexHom_map p inf_le_right)) (hJ i j)
    rw [LinearMap.map_smulₛₗ, dFormsMap_res_res, dFormsMap_res_res] at hiW hjW
    rw [dFormsMap_res_res, LinearMap.map_smulₛₗ, dFormsMap_res_res] at hJW
    rw [hJW, smul_smul, mul_comm] at hiW
    let αW := dFormsMap 2 (sectionComplexHom p V) (sectionComplexHom p W)
      (Y.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op).hom
      (sectionComplexHom_map p inf_le_left) α
    exact ((hgen αW).choose_spec.2 _ hjW).trans ((hgen αW).choose_spec.2 _ hiW).symm⟩
  map_add' α β := Subtype.ext (funext fun i => by
    have hgen := hω i (hV.inf (hCA i)) inf_le_right
    refine ((hgen _).choose_spec.2
      (dFormsCoordGen p C hCA ω hω V hV α i + dFormsCoordGen p C hCA ω hω V hV β i) ?_).symm
    dsimp only
    rw [add_smul, dFormsCoordGen_spec, dFormsCoordGen_spec, ← map_add])
  map_smul' r α := Subtype.ext (funext fun i => by
    have hgen := hω i (hV.inf (hCA i)) inf_le_right
    refine ((hgen _).choose_spec.2
      ((Y.presheaf.map (homOfLE inf_le_left).op).hom r *
        dFormsCoordGen p C hCA ω hω V hV α i) ?_).symm
    dsimp only
    rw [mul_smul, dFormsCoordGen_spec, LinearMap.map_smulₛₗ])

lemma dFormsToGluedGen_bijective {Y : Scheme.{0}} [Scheme.IsSeparated Y] (p : Y ⟶ complexBase)
    (C : Fin 4 → Y.Opens) (hU : (⨆ i, C i) = ⊤) (hCA : ∀ i, IsAffineOpen (C i))
    (ω : ∀ i, DForms 2 Γ(Y, C i) (sectionComplexHom p (C i)))
    (hω : ∀ (i : Fin 4) {W : Y.Opens}, IsAffineOpen W → ∀ (h : W ≤ C i),
      IsFreeRankOneGenerator Γ(Y, W)
        (dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p W)
          (Y.presheaf.map (homOfLE h).op).hom (sectionComplexHom_map p h) (ω i)))
    (J : ∀ i j, Γ(Y, C i ⊓ C j))
    (hJ : ∀ i j, dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_left).op).hom (sectionComplexHom_map p inf_le_left) (ω i) =
      J i j • dFormsMap 2 (sectionComplexHom p (C j)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map p inf_le_right) (ω j))
    (V : Y.Opens) (hV : IsAffineOpen V) :
    Function.Bijective (dFormsToGluedGen p C hCA ω hω J hJ V hV) := by
  have hcov : ∀ x : V, ∃ (i : Fin 4) (s : Γ(Y, V)),
      x.1 ∈ Y.basicOpen s ∧ Y.basicOpen s ≤ V ⊓ C i := fun x => by
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x.1 ∈ ⨆ k, C k by rw [hU]; trivial)
    obtain ⟨s, hsle, hxs⟩ := hV.exists_basicOpen_le (⟨x.1, x.2, hxi⟩ : ↥(V ⊓ C i)) x.2
    exact ⟨i, s, hxs, hsle⟩
  choose iFn sFn hxs hsle using hcov
  obtain ⟨F, hF⟩ := hV.isCompact.elim_finite_subcover
    (fun x : V => (Y.basicOpen (sFn x) : Set Y))
    (fun x => (Y.basicOpen (sFn x)).isOpen)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hxs ⟨z, hz⟩⟩)
  let f : F → Γ(Y, V) := fun x => sFn x.1
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have _ : M.IsPrime := hM.isPrime
    let y : Y := hV.fromSpec.base ⟨M, hM.isPrime⟩
    have hyV : y ∈ V := by rw [← hV.opensRange_fromSpec]; exact ⟨⟨M, hM.isPrime⟩, rfl⟩
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF hyV)
    have hmem : (⟨M, hM.isPrime⟩ : PrimeSpectrum Γ(Y, V)) ∈
        PrimeSpectrum.basicOpen (sFn x) := by rwa [← hV.fromSpec_preimage_basicOpen]
    exact hmem (hle (Ideal.subset_span ⟨⟨x, hxF⟩, rfl⟩))
  let A := Γ(Y, V)
  let N : F → Type := fun x =>
    DForms 2 Γ(Y, Y.basicOpen (f x)) (sectionComplexHom p (Y.basicOpen (f x)))
  let N₂ : F → F → Type := fun x y =>
    DForms 2 Γ(Y, Y.basicOpen (f x * f y)) (sectionComplexHom p (Y.basicOpen (f x * f y)))
  let _ : ∀ x, Module A (N x) := fun x =>
    Module.compHom (N x) (Y.presheaf.map (homOfLE (Y.basicOpen_le (f x))).op).hom
  let _ : ∀ x y, Module A (N₂ x y) := fun x y =>
    Module.compHom (N₂ x y) (Y.presheaf.map (homOfLE (Y.basicOpen_le (f x * f y))).op).hom
  let res1 : ∀ x, DForms 2 A (sectionComplexHom p V) →ₗ[A] N x := fun x =>
    { toAddHom := (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (Y.basicOpen_le (f x))).op).hom
        (sectionComplexHom_map p _)).toAddHom
      map_smul' := fun r m => (dFormsMap 2 _ _ _ _).map_smul' r m }
  let res2 : ∀ x y, DForms 2 A (sectionComplexHom p V) →ₗ[A] N₂ x y := fun x y =>
    { toAddHom := (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (Y.basicOpen_le (f x * f y))).op).hom
        (sectionComplexHom_map p _)).toAddHom
      map_smul' := fun r m => (dFormsMap 2 _ _ _ _).map_smul' r m }
  have hleL : ∀ x y : F, Y.basicOpen (f x * f y) ≤ Y.basicOpen (f x) := fun x y => by
    rw [Y.basicOpen_mul]; exact inf_le_left
  have hleR : ∀ x y : F, Y.basicOpen (f x * f y) ≤ Y.basicOpen (f y) := fun x y => by
    rw [Y.basicOpen_mul]; exact inf_le_right
  let resL : ∀ x y, N x →ₗ[A] N₂ x y := fun x y =>
    { toAddHom := (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (hleL x y)).op).hom
        (sectionComplexHom_map p _)).toAddHom
      map_smul' := fun r m =>
        ((dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (hleL x y)).op).hom
          (sectionComplexHom_map p _)).map_smulₛₗ
          ((Y.presheaf.map (homOfLE (Y.basicOpen_le (f x))).op).hom r) m).trans
          (congrArg (· • _)
            (DFunLike.congr_fun (presheaf_map_comp_hom (hleL x y) (Y.basicOpen_le (f x))) r)) }
  let resR : ∀ x y, N y →ₗ[A] N₂ x y := fun x y =>
    { toAddHom := (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (hleR x y)).op).hom
        (sectionComplexHom_map p _)).toAddHom
      map_smul' := fun r m =>
        ((dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (hleR x y)).op).hom
          (sectionComplexHom_map p _)).map_smulₛₗ
          ((Y.presheaf.map (homOfLE (Y.basicOpen_le (f y))).op).hom r) m).trans
          (congrArg (· • _)
            (DFunLike.congr_fun (presheaf_map_comp_hom (hleR x y) (Y.basicOpen_le (f y))) r)) }
  have hgl := localizedModule_gluing f hspan N res1
    (fun x => isLocalizedModule_dFormsMap2_any _ _ _
      (sectionComplexHom_map p (Y.basicOpen_le (f x))) _
      (hV.isLocalization_basicOpen (f x)) rfl (res1 x) fun _ => rfl)
    N₂ res2
    (fun x y => isLocalizedModule_dFormsMap2_any _ _ _
      (sectionComplexHom_map p (Y.basicOpen_le (f x * f y))) _
      (hV.isLocalization_basicOpen (f x * f y)) rfl (res2 x y) fun _ => rfl)
    resL resR
    (fun x y m => dFormsMap_res_res p (hleL x y) (Y.basicOpen_le (f x)) m)
    (fun x y m => dFormsMap_res_res p (hleR x y) (Y.basicOpen_le (f y)) m)
  refine ⟨fun α β hαβ => sub_eq_zero.mp (hgl.1 (α - β) fun x => ?_), fun g => ?_⟩
  · have h0 : dFormsCoordGen p C hCA ω hω V hV (α - β) (iFn x.1) = 0 := by
      change (dFormsToGluedGen p C hCA ω hω J hJ V hV (α - β)).1 (iFn x.1) = 0
      rw [map_sub, hαβ, sub_self]; rfl
    have hsp := dFormsCoordGen_spec p C hCA ω hω V hV (α - β) (iFn x.1)
    rw [h0, zero_smul] at hsp
    have hr := congrArg (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (hsle x.1)).op).hom
      (sectionComplexHom_map p (hsle x.1))) hsp.symm
    rw [map_zero, dFormsMap_res_res] at hr; exact hr
  · let y : ∀ x : F, N x := fun x =>
      (Y.presheaf.map (homOfLE (hsle x.1)).op).hom (g.1 (iFn x.1)) •
        dFormsMap 2 _ _ (Y.presheaf.map (homOfLE ((hsle x.1).trans inf_le_right)).op).hom
          (sectionComplexHom_map p _) (ω (iFn x.1))
    have hy : ∀ x z : F, resL x z (y x) = resR x z (y z) := fun x z => by
      let W := Y.basicOpen (f x * f z)
      have hWij : W ≤ V ⊓ (C (iFn x.1) ⊓ C (iFn z.1)) :=
        le_inf (Y.basicOpen_le _)
          (le_inf ((hleL x z).trans ((hsle x.1).trans inf_le_right))
            ((hleR x z).trans ((hsle z.1).trans inf_le_right)))
      have hJW := dFormsMap_j_res p C ω J hJ (iFn x.1) (iFn z.1) (hWij.trans inf_le_right)
      let sL := (Y.presheaf.map (homOfLE (hleL x z)).op).hom
        ((Y.presheaf.map (homOfLE (hsle x.1)).op).hom (g.1 (iFn x.1)))
      let sR := (Y.presheaf.map (homOfLE (hleR x z)).op).hom
        ((Y.presheaf.map (homOfLE (hsle z.1)).op).hom (g.1 (iFn z.1)))
      let sJ := (Y.presheaf.map (homOfLE (hWij.trans inf_le_right)).op).hom
        (J (iFn x.1) (iFn z.1))
      let ωzW := dFormsMap 2 _ (sectionComplexHom p W)
        (Y.presheaf.map (homOfLE ((hleR x z).trans ((hsle z.1).trans inf_le_right))).op).hom
        (sectionComplexHom_map p _) (ω (iFn z.1))
      have hL0 : resL x z (y x) = (sL * sJ) • ωzW :=
        ((dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (hleL x z)).op).hom
          (sectionComplexHom_map p (hleL x z))).map_smulₛₗ _ _).trans
          ((congrArg (sL • ·) ((dFormsMap_res_res p (hleL x z)
            ((hsle x.1).trans inf_le_right) (ω (iFn x.1))).trans hJW)).trans
            (smul_smul sL sJ ωzW))
      have hR0 : resR x z (y z) = sR • ωzW :=
        ((dFormsMap 2 _ _ (Y.presheaf.map (homOfLE (hleR x z)).op).hom
          (sectionComplexHom_map p (hleR x z))).map_smulₛₗ _ _).trans
          (congrArg (sR • ·) (dFormsMap_res_res p (hleR x z)
            ((hsle z.1).trans inf_le_right) (ω (iFn z.1))))
      rw [hL0, hR0]
      refine congrArg (· • _) ?_
      have hgxz := congrArg (Y.presheaf.map (homOfLE hWij).op).hom (g.2 (iFn x.1) (iFn z.1))
      rw [map_mul] at hgxz
      have h1 := DFunLike.congr_fun (presheaf_map_comp_hom (hleL x z) (hsle x.1)) (g.1 (iFn x.1))
      have h2 := DFunLike.congr_fun (presheaf_map_comp_hom (hleR x z) (hsle z.1)) (g.1 (iFn z.1))
      have h3 := DFunLike.congr_fun (presheaf_map_comp_hom hWij
        (le_inf inf_le_left (inf_le_right.trans inf_le_left))) (g.1 (iFn x.1))
      have h4 := DFunLike.congr_fun (presheaf_map_comp_hom hWij
        (le_inf inf_le_left (inf_le_right.trans inf_le_right))) (g.1 (iFn z.1))
      dsimp only [RingHom.comp_apply] at h1 h2 h3 h4
      have h5 := DFunLike.congr_fun (presheaf_map_comp_hom hWij inf_le_right)
        (J (iFn x.1) (iFn z.1))
      dsimp only [RingHom.comp_apply] at h5
      dsimp only [sL, sR, sJ]
      rw [h3, h4, h5] at hgxz; exact (congrArg (· * sJ)
        h1).trans ((mul_comm _ _).trans (hgxz.symm.trans h2.symm))
    obtain ⟨α, hα⟩ := hgl.2 y hy
    refine ⟨α, Subtype.ext (funext fun i => sub_eq_zero.mp <|
      affine_zero_of_basicOpen_zero (hV.inf (hCA i))
        (fun x : F => (Y.presheaf.map (homOfLE inf_le_left).op).hom (f x))
        (by
          have h1 := congrArg (Ideal.map
            (Y.presheaf.map (homOfLE (inf_le_left : V ⊓ C i ≤ V)).op).hom) hspan
          rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at h1; exact h1)
        (dFormsCoordGen p C hCA ω hω V hV α i - g.1 i) fun x => ?_)⟩
    let si := (Y.presheaf.map (homOfLE (inf_le_left : V ⊓ C i ≤ V)).op).hom (f x)
    let Wx := Y.basicOpen si
    have hWx_fx : Wx ≤ Y.basicOpen (f x) :=
      (Y.basicOpen_res (f x) (homOfLE inf_le_left).op).le.trans inf_le_right
    have hWx_ij : Wx ≤ V ⊓ (C (iFn x.1) ⊓ C i) :=
      le_inf ((Y.basicOpen_le si).trans inf_le_left)
        (le_inf (hWx_fx.trans ((hsle x.1).trans inf_le_right))
          ((Y.basicOpen_le si).trans inf_le_right))
    have hgen := hω i ((hV.inf (hCA i)).basicOpen si) ((Y.basicOpen_le si).trans inf_le_right)
    have hsp1 := congrArg (dFormsMap 2 _ (sectionComplexHom p Wx)
      (Y.presheaf.map (homOfLE (Y.basicOpen_le si)).op).hom (sectionComplexHom_map p _))
      (dFormsCoordGen_spec p C hCA ω hω V hV α i)
    have hsp2 := congrArg (dFormsMap 2 _ (sectionComplexHom p Wx)
      (Y.presheaf.map (homOfLE hWx_fx).op).hom (sectionComplexHom_map p _)) (hα x)
    have hJW := dFormsMap_j_res p C ω J hJ (iFn x.1) i (hWx_ij.trans inf_le_right)
    have hgi := congrArg (Y.presheaf.map (homOfLE hWx_ij).op).hom (g.2 (iFn x.1) i)
    have hsp1' : (Y.presheaf.map (homOfLE (Y.basicOpen_le si)).op).hom
        (dFormsCoordGen p C hCA ω hω V hV α i) •
        dFormsMap 2 _ (sectionComplexHom p Wx)
          (Y.presheaf.map (homOfLE ((Y.basicOpen_le si).trans inf_le_right)).op).hom
          (sectionComplexHom_map p _) (ω i) =
        dFormsMap 2 _ (sectionComplexHom p Wx)
          (Y.presheaf.map (homOfLE ((Y.basicOpen_le si).trans inf_le_left)).op).hom
          (sectionComplexHom_map p _) α :=
      (congrArg (_ • ·) (dFormsMap_res_res p (Y.basicOpen_le si) inf_le_right (ω i))).symm.trans
        ((((dFormsMap 2 _ (sectionComplexHom p Wx)
          (Y.presheaf.map (homOfLE (Y.basicOpen_le si)).op).hom
          (sectionComplexHom_map p _)).map_smulₛₗ _ _).symm.trans hsp1).trans
          (dFormsMap_res_res p (Y.basicOpen_le si) inf_le_left α))
    have hsp2' : dFormsMap 2 _ (sectionComplexHom p Wx)
        (Y.presheaf.map (homOfLE ((Y.basicOpen_le si).trans inf_le_left)).op).hom
        (sectionComplexHom_map p _) α =
        (Y.presheaf.map (homOfLE hWx_fx).op).hom
          ((Y.presheaf.map (homOfLE (hsle x.1)).op).hom (g.1 (iFn x.1))) •
        dFormsMap 2 _ (sectionComplexHom p Wx)
          (Y.presheaf.map (homOfLE (hWx_fx.trans ((hsle x.1).trans inf_le_right))).op).hom
          (sectionComplexHom_map p _) (ω (iFn x.1)) :=
      (dFormsMap_res_res p hWx_fx (Y.basicOpen_le (f x)) α).symm.trans
        (hsp2.trans (((dFormsMap 2 _ (sectionComplexHom p Wx)
          (Y.presheaf.map (homOfLE hWx_fx).op).hom
          (sectionComplexHom_map p _)).map_smulₛₗ _ _).trans
          (congrArg (_ • ·) (dFormsMap_res_res p hWx_fx
            ((hsle x.1).trans inf_le_right) (ω (iFn x.1))))))
    rw [map_mul] at hgi
    have hsp1'' := hsp1'.trans (hsp2'.trans ((congrArg (_ • ·) hJW).trans (smul_smul _ _ _)))
    have hcoef : (Y.presheaf.map (homOfLE hWx_fx).op).hom
        ((Y.presheaf.map (homOfLE (hsle x.1)).op).hom (g.1 (iFn x.1))) *
        (Y.presheaf.map (homOfLE (hWx_ij.trans inf_le_right)).op).hom (J (iFn x.1) i) =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le si)).op).hom (g.1 i) := by
      have h1 := DFunLike.congr_fun (presheaf_map_comp_hom hWx_fx (hsle x.1)) (g.1 (iFn x.1))
      have h2 := DFunLike.congr_fun (presheaf_map_comp_hom hWx_ij
        (le_inf inf_le_left (inf_le_right.trans inf_le_left))) (g.1 (iFn x.1))
      have h3 := DFunLike.congr_fun (presheaf_map_comp_hom hWx_ij
        (le_inf inf_le_left (inf_le_right.trans inf_le_right))) (g.1 i)
      dsimp only [RingHom.comp_apply] at h1 h2 h3
      have h4 := DFunLike.congr_fun (presheaf_map_comp_hom hWx_ij inf_le_right) (J (iFn x.1) i)
      dsimp only [RingHom.comp_apply] at h4
      rw [h2, h3, h4] at hgi; exact (congrArg (· * _) h1).trans ((mul_comm _ _).trans hgi.symm)
    rw [hcoef] at hsp1''
    rw [map_sub, sub_eq_zero]
    let ωx := (Y.presheaf.map (homOfLE (Y.basicOpen_le si)).op).hom (g.1 i) •
      dFormsMap 2 _ (sectionComplexHom p Wx)
        (Y.presheaf.map (homOfLE ((Y.basicOpen_le si).trans inf_le_right)).op).hom
        (sectionComplexHom_map p _) (ω i)
    exact ((hgen ωx).choose_spec.2 _ hsp1'').trans ((hgen ωx).choose_spec.2 _ rfl).symm

noncomputable def canonicalDataGen {Y : Scheme.{0}} [Scheme.IsSeparated Y] (p : Y ⟶ complexBase)
    (C : Fin 4 → Y.Opens) (hU : (⨆ i, C i) = ⊤) (hCA : ∀ i, IsAffineOpen (C i))
    (ω : ∀ i, DForms 2 Γ(Y, C i) (sectionComplexHom p (C i)))
    (hω : ∀ (i : Fin 4) {W : Y.Opens}, IsAffineOpen W → ∀ (h : W ≤ C i),
      IsFreeRankOneGenerator Γ(Y, W)
        (dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p W)
          (Y.presheaf.map (homOfLE h).op).hom (sectionComplexHom_map p h) (ω i)))
    (J : ∀ i j, Γ(Y, C i ⊓ C j))
    (hJ : ∀ i j, dFormsMap 2 (sectionComplexHom p (C i)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_left).op).hom (sectionComplexHom_map p inf_le_left) (ω i) =
      J i j • dFormsMap 2 (sectionComplexHom p (C j)) (sectionComplexHom p (C i ⊓ C j))
        (Y.presheaf.map (homOfLE inf_le_right).op).hom
        (sectionComplexHom_map p inf_le_right) (ω j)) :
    CanonicalSheafData 2 Y p (mkGluedModule Y C J) where
  affineEquiv V hV := (LinearEquiv.ofBijective (dFormsToGluedGen p C hCA ω hω J hJ V hV)
    (dFormsToGluedGen_bijective p C hU hCA ω hω J hJ V hV)).symm
  affineEquiv_restrict V W hV hW hWV hφ s := by
    let eW := LinearEquiv.ofBijective (dFormsToGluedGen p C hCA ω hω J hJ W hW)
      (dFormsToGluedGen_bijective p C hU hCA ω hω J hJ W hW)
    let eV := LinearEquiv.ofBijective (dFormsToGluedGen p C hCA ω hω J hJ V hV)
      (dFormsToGluedGen_bijective p C hU hCA ω hω J hJ V hV)
    apply eW.injective
    refine (eW.apply_symm_apply _).trans ?_
    obtain ⟨α, rfl⟩ := eV.surjective s
    change (mkGluedModule Y C J).val.map (homOfLE hWV).op (eV α) =
      eW (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE hWV).op).hom hφ (eV.symm (eV α)))
    rw [eV.symm_apply_apply]
    refine Subtype.ext (funext fun i => ?_)
    have hWi : W ⊓ C i ≤ V ⊓ C i := inf_le_inf_right (C i) hWV
    change (Y.presheaf.map (homOfLE hWi).op).hom (dFormsCoordGen p C hCA ω hω V hV α i) =
      dFormsCoordGen p C hCA ω hω W hW
        (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE hWV).op).hom hφ α) i
    have hgen := hω i (hW.inf (hCA i)) inf_le_right
    have hsp := congrArg (dFormsMap 2 _ (sectionComplexHom p (W ⊓ C i))
      (Y.presheaf.map (homOfLE hWi).op).hom (sectionComplexHom_map p hWi))
      (dFormsCoordGen_spec p C hCA ω hω V hV α i)
    rw [LinearMap.map_smulₛₗ, dFormsMap_res_res, dFormsMap_res_res] at hsp
    have hRHS : dFormsMap 2 _ (sectionComplexHom p (W ⊓ C i))
        (Y.presheaf.map (homOfLE inf_le_left).op).hom (sectionComplexHom_map p inf_le_left)
        (dFormsMap 2 _ _ (Y.presheaf.map (homOfLE hWV).op).hom hφ α) =
        dFormsMap 2 _ (sectionComplexHom p (W ⊓ C i))
          (Y.presheaf.map (homOfLE (hWi.trans inf_le_left)).op).hom
          (sectionComplexHom_map p _) α :=
      dFormsMap_res_res p (inf_le_left : W ⊓ C i ≤ W) hWV α
    rw [← hRHS] at hsp
    exact (hgen _).choose_spec.2 _ hsp

noncomputable def canonicalDataY : CanonicalSheafData 2 schemeY pY omegaY :=
  canonicalDataGen pY chartOpen iSup_chartOpen isAffineOpen_chartOpen
    omegaChart (fun i _ hW h => omegaChart_res_isGen i hW h) transJ transJ_spec

lemma isTwist_top :
    IsFloorDiscrepancyTwist 2 pY piHom omegaY canonicalDataY discY (⊤ : Subobject omegaY) :=
  isFloorDiscrepancyTwist_top 2 pY piHom omegaY canonicalDataY discY floor_neg_discY

-- ============================================================================
-- Part F: Vanishing of `π_* ω_Y` at `p₁ ∈ chartOpen 1` & `OMA.disproof`!
-- ============================================================================

noncomputable def chartInterToLuv (i j : Fin 4) :
    Γ(schemeY, chartOpen i ⊓ chartOpen j) →+* LaurentUV := by
  have hmem : genT i * genT j ∈ reesGrad 2 := by
    simpa using SetLike.mul_mem_graded (genT_mem_one i) (genT_mem_one j)
  have hu : IsUnit (reesEval1 (genT i * genT j)) := by
    rw [map_mul]; exact (reesEval1_genT_isUnit i).mul (reesEval1_genT_isUnit j)
  let lift : Localization.Away (genT i * genT j) →+* LaurentUV :=
    IsLocalization.Away.lift (genT i * genT j) hu
  let hLift : HomogeneousLocalization.Away reesGrad (genT i * genT j) →+* LaurentUV :=
    { toFun := fun z => lift z.val
      map_one' := by rw [HomogeneousLocalization.val_one, map_one]
      map_mul' := fun x y => by rw [HomogeneousLocalization.val_mul, map_mul]
      map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
      map_add' := fun x y => by rw [HomogeneousLocalization.val_add, map_add] }
  let eij : HomogeneousLocalization.Away reesGrad (genT i * genT j) ≃+*
      Γ(schemeY, Proj.basicOpen reesGrad (genT i * genT j)) :=
    (Proj.basicOpenIsoAway reesGrad (genT i * genT j) hmem Nat.zero_lt_two
      ).commRingCatIsoToRingEquiv
  have hbo : Proj.basicOpen reesGrad (genT i * genT j) = chartOpen i ⊓ chartOpen j :=
    Proj.basicOpen_mul reesGrad (genT i) (genT j)
  exact hLift.comp (eij.symm.toRingHom.comp
    (schemeY.presheaf.map (homOfLE (le_of_eq hbo)).op).hom)

lemma chartInterToLuv_left (i j : Fin 4) (a : Γ(schemeY, chartOpen i)) :
    chartInterToLuv i j ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom a) =
      chartSecToLuv i a := by
  obtain ⟨z, rfl⟩ := (chartAwayRingEquiv i).surjective a
  have hnat := Proj.awayMap_awayToSection reesGrad (genT_mem_one j)
    (f := genT i) (x := genT i * genT j) rfl
  have hbo : Proj.basicOpen reesGrad (genT i * genT j) = chartOpen i ⊓ chartOpen j :=
    Proj.basicOpen_mul reesGrad (genT i) (genT j)
  have hres : (schemeY.presheaf.map (homOfLE (le_of_eq hbo)).op).hom
      ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom (chartAwayRingEquiv i z)) =
      (Proj.awayToSection reesGrad (genT i * genT j)).hom
        (HomogeneousLocalization.awayMap reesGrad (genT_mem_one j) rfl z) := by
    have h1 := congrArg (fun f => f.hom z) hnat.symm
    have hmc := (schemeY.presheaf.map_comp (homOfLE (inf_le_left :
        chartOpen i ⊓ chartOpen j ≤ chartOpen i)).op (homOfLE (le_of_eq hbo)).op).symm
    exact (congrArg (fun g => (Proj.awayToSection reesGrad (genT i) ≫ g).hom z) hmc).trans h1
  unfold chartInterToLuv
  simp only [RingHom.comp_apply, hres]
  have hsymm : ((Proj.basicOpenIsoAway reesGrad (genT i * genT j)
      (by simpa using SetLike.mul_mem_graded (genT_mem_one i) (genT_mem_one j))
      Nat.zero_lt_two).commRingCatIsoToRingEquiv.symm)
      ((Proj.awayToSection reesGrad (genT i * genT j)).hom
        (HomogeneousLocalization.awayMap reesGrad (genT_mem_one j) rfl z)) =
      HomogeneousLocalization.awayMap reesGrad (genT_mem_one j) rfl z :=
    (Proj.basicOpenIsoAway reesGrad (genT i * genT j) _ Nat.zero_lt_two
      ).commRingCatIsoToRingEquiv.symm_apply_apply _
  dsimp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [hsymm]
  have hsec : chartSecToLuv i (chartAwayRingEquiv i z) = chartToLaurent i z := by
    simp [chartSecToLuv]
  rw [hsec]
  have hu : IsUnit (reesEval1 (genT i * genT j)) := by
    rw [map_mul]; exact (reesEval1_genT_isUnit i).mul (reesEval1_genT_isUnit j)
  change IsLocalization.Away.lift (genT i * genT j) hu
      (HomogeneousLocalization.awayMap reesGrad (genT_mem_one j) rfl z).val =
    reesEval1Lift i z.val
  rw [HomogeneousLocalization.val_awayMap]
  let aw : Localization.Away (genT i) →+* Localization.Away (genT i * genT j) :=
    Localization.awayLift (algebraMap ReesAlg _) _
      (isUnit_of_dvd_unit (map_dvd _ ⟨_, rfl⟩)
        (IsLocalization.Away.algebraMap_isUnit (genT i * genT j)))
  have hcomp : (IsLocalization.Away.lift (genT i * genT j) hu).comp aw = reesEval1Lift i := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (genT i))
    ext y
    change IsLocalization.Away.lift (genT i * genT j) hu (aw (algebraMap ReesAlg _ y)) =
      reesEval1Lift i (algebraMap ReesAlg _ y)
    simp only [aw, IsLocalization.Away.lift_eq, reesEval1Lift_of]
  exact DFunLike.congr_fun hcomp z.val

lemma chartInterToLuv_right (i j : Fin 4) (a : Γ(schemeY, chartOpen j)) :
    chartInterToLuv i j ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom a) =
      chartSecToLuv j a := by
  obtain ⟨z, rfl⟩ := (chartAwayRingEquiv j).surjective a
  have hnat := Proj.awayMap_awayToSection reesGrad (genT_mem_one i)
    (f := genT j) (x := genT i * genT j) (mul_comm _ _)
  have hbo : Proj.basicOpen reesGrad (genT i * genT j) = chartOpen i ⊓ chartOpen j :=
    Proj.basicOpen_mul reesGrad (genT i) (genT j)
  have hres : (schemeY.presheaf.map (homOfLE (le_of_eq hbo)).op).hom
      ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom (chartAwayRingEquiv j z)) =
      (Proj.awayToSection reesGrad (genT i * genT j)).hom
        (HomogeneousLocalization.awayMap reesGrad (genT_mem_one i) (mul_comm _ _) z) := by
    have h1 := congrArg (fun f => f.hom z) hnat.symm
    have hmc := (schemeY.presheaf.map_comp (homOfLE (inf_le_right :
        chartOpen i ⊓ chartOpen j ≤ chartOpen j)).op (homOfLE (le_of_eq hbo)).op).symm
    exact (congrArg (fun g => (Proj.awayToSection reesGrad (genT j) ≫ g).hom z) hmc).trans h1
  unfold chartInterToLuv
  simp only [RingHom.comp_apply, hres]
  have hsymm : ((Proj.basicOpenIsoAway reesGrad (genT i * genT j)
      (by simpa using SetLike.mul_mem_graded (genT_mem_one i) (genT_mem_one j))
      Nat.zero_lt_two).commRingCatIsoToRingEquiv.symm)
      ((Proj.awayToSection reesGrad (genT i * genT j)).hom
        (HomogeneousLocalization.awayMap reesGrad (genT_mem_one i) (mul_comm _ _) z)) =
      HomogeneousLocalization.awayMap reesGrad (genT_mem_one i) (mul_comm _ _) z :=
    (Proj.basicOpenIsoAway reesGrad (genT i * genT j) _ Nat.zero_lt_two
      ).commRingCatIsoToRingEquiv.symm_apply_apply _
  dsimp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [hsymm, show chartSecToLuv j (chartAwayRingEquiv j z) = chartToLaurent j z by
    simp [chartSecToLuv]]
  have hu : IsUnit (reesEval1 (genT i * genT j)) := by
    rw [map_mul]; exact (reesEval1_genT_isUnit i).mul (reesEval1_genT_isUnit j)
  change IsLocalization.Away.lift (genT i * genT j) hu
      (HomogeneousLocalization.awayMap reesGrad (genT_mem_one i) (mul_comm _ _) z).val =
    reesEval1Lift j z.val
  rw [HomogeneousLocalization.val_awayMap]
  let aw : Localization.Away (genT j) →+* Localization.Away (genT i * genT j) :=
    Localization.awayLift (algebraMap ReesAlg _) _
      (isUnit_of_dvd_unit (map_dvd _ ⟨_, mul_comm _ _⟩)
        (IsLocalization.Away.algebraMap_isUnit (genT i * genT j)))
  have hcomp : (IsLocalization.Away.lift (genT i * genT j) hu).comp aw = reesEval1Lift j := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (genT j))
    ext y
    change IsLocalization.Away.lift (genT i * genT j) hu (aw (algebraMap ReesAlg _ y)) =
      reesEval1Lift j (algebraMap ReesAlg _ y)
    simp only [aw, IsLocalization.Away.lift_eq, reesEval1Lift_of]
  exact DFunLike.congr_fun hcomp z.val

lemma transJ_to_laurent (i j : Fin 4) :
    chartInterToLuv i j (transJ i j) =
      monZ ((cEA i + cFA i - 1) - (cEA j + cFA j - 1))
        ((cEB i + cFB i - 1) - (cEB j + cFB j - 1)) := by
  have hc : (chartInterToLuv i j).comp (sectionComplexHom pY (chartOpen i ⊓ chartOpen j)) =
      cLuv := by
    ext c
    change chartInterToLuv i j (sectionComplexHom pY _ c) = cLuv c
    rw [← sectionComplexHom_map pY (inf_le_left : chartOpen i ⊓ chartOpen j ≤ chartOpen i),
      RingHom.comp_apply, chartInterToLuv_left]
    exact DFunLike.congr_fun (chartSecToLuv_comp i) c
  have h := congrArg (dFormsMap 2 _ cLuv (chartInterToLuv i j) hc) (transJ_spec i j)
  rw [LinearMap.map_smulₛₗ, dFormsMap_comp', dFormsMap_comp'] at h
  have hL : dFormsMap 2 _ cLuv ((chartInterToLuv i j).comp
      (schemeY.presheaf.map (homOfLE inf_le_left).op).hom)
      (by rw [show (chartInterToLuv i j).comp _ = chartSecToLuv i from
        RingHom.ext (chartInterToLuv_left i j)]; exact chartSecToLuv_comp i) (omegaChart i) =
      (cLuv (-8) * monZ (cEA i + cFA i - 1) (cEB i + cFB i - 1)) • laurentOmega := by
    exact (dFormsMap_congr_hom _ _ (RingHom.ext (chartInterToLuv_left i j)) _ _ _).trans
      (omegaChart_to_laurent i)
  have hR : dFormsMap 2 _ cLuv ((chartInterToLuv i j).comp
      (schemeY.presheaf.map (homOfLE inf_le_right).op).hom)
      (by rw [show (chartInterToLuv i j).comp _ = chartSecToLuv j from
        RingHom.ext (chartInterToLuv_right i j)]; exact chartSecToLuv_comp j) (omegaChart j) =
      (cLuv (-8) * monZ (cEA j + cFA j - 1) (cEB j + cFB j - 1)) • laurentOmega := by
    exact (dFormsMap_congr_hom _ _ (RingHom.ext (chartInterToLuv_right i j)) _ _ _).trans
      (omegaChart_to_laurent j)
  rw [hL, hR, smul_smul] at h
  have heq : cLuv (-8) * monZ (cEA i + cFA i - 1) (cEB i + cFB i - 1) =
      chartInterToLuv i j (transJ i j) *
        (cLuv (-8) * monZ (cEA j + cFA j - 1) (cEB j + cFB j - 1)) :=
    ((laurentOmega_isGen _).choose_spec.2 _ rfl).trans
      ((laurentOmega_isGen _).choose_spec.2 _ h.symm).symm
  have hu : IsUnit (cLuv (-8) * monZ (cEA j + cFA j - 1) (cEB j + cFB j - 1)) :=
    ((Ne.isUnit (by norm_num : (-8 : ℂ) ≠ 0)).map cLuv).mul (monZ_isUnit _ _)
  apply hu.mul_right_cancel
  symm
  calc monZ (cEA i + cFA i - 1 - (cEA j + cFA j - 1))
          (cEB i + cFB i - 1 - (cEB j + cFB j - 1)) *
        (cLuv (-8) * monZ (cEA j + cFA j - 1) (cEB j + cFB j - 1))
      = cLuv (-8) * (monZ (cEA i + cFA i - 1 - (cEA j + cFA j - 1))
          (cEB i + cFB i - 1 - (cEB j + cFB j - 1)) *
          monZ (cEA j + cFA j - 1) (cEB j + cFB j - 1)) := by ring
    _ = cLuv (-8) * monZ (cEA i + cFA i - 1) (cEB i + cFB i - 1) := by
        rw [← monZ_add]; congr 2 <;> omega
    _ = _ := heq

/-- Clearing negative powers of `u` on chart `0` with `μ_8`-anti-invariance! -/
lemma clear_denom_chart0 (Q : Poly2) :
    ∃ (n : ℕ) (P : Poly2), mu8Act P = -P ∧
      monZ (8 * (n : ℤ) + 4) 0 * chartSecToLuv 0 (chartPolyRingEquiv 0 Q) =
        algebraMap Poly2 LaurentUV P := by
  let n : ℕ := Q.totalDegree
  let P : Poly2 := ∑ d ∈ Q.support,
    MvPolynomial.C (coeff d Q) * (pU ^ (8 * (n + d 1) + 4 - 3 * d 0) * pV ^ d 0)
  refine ⟨n, P, ?_, ?_⟩
  · simp only [P, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d 0 ≤ n :=
      by have hle := MvPolynomial.le_totalDegree hd; rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_two] at hle; omega
    rw [← monomial_exp2_one, C_mul_monomial, mul_one, mu8Act_monomial]
    have hζ : zeta8 ^ (exp2 (8 * (n + d 1) + 4 - 3 * d 0) (d 0) 0 +
        3 * exp2 (8 * (n + d 1) + 4 - 3 * d 0) (d 0) 1) = -1 := by
      rw [exp2_apply_zero, exp2_apply_one, zeta8_pow_eq_neg_one_iff]
      omega
    rw [hζ]; simp
  · have hQsum : Q = ∑ d ∈ Q.support, monomial d (coeff d Q) := Q.as_sum
    nth_rw 1 [hQsum]
    simp only [P, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d 0 ≤ n :=
      by have hle := MvPolynomial.le_totalDegree hd; rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_two] at hle; omega
    have hm : monomial d (coeff d Q) = MvPolynomial.C (coeff d Q) * pU ^ d 0 * pV ^ d 1 := by
      rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 d]
    rw [hm, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
    simp only [map_mul, map_pow]
    change monZ (8 * (n : ℤ) + 4) 0 *
      (chartSecToLuv 0 (chartPolyRingEquiv 0 (algebraMap ℂ Poly2 (coeff d Q))) *
        chartSecToLuv 0 (coordEY 0) ^ d 0 * chartSecToLuv 0 (coordFY 0) ^ d 1) =
      cLuv (coeff d Q) * (algebraMap Poly2 LaurentUV pU ^ (8 * (n + d 1) + 4 - 3 * d 0) *
        algebraMap Poly2 LaurentUV pV ^ d 0)
    rw [chartPolyRingEquiv_complex 0,
      show chartSecToLuv 0 (sectionComplexHom pY (chartOpen 0) (coeff d Q)) = cLuv (coeff d Q)
        from DFunLike.congr_fun (chartSecToLuv_comp 0) _,
      chartSecToLuv_coordEY, chartSecToLuv_coordFY, monZ_pow, monZ_pow,
      ← map_pow, ← map_pow, ← map_mul, ← monZ_nat]
    have hmon : monZ (8 * (n : ℤ) + 4) 0 *
        (monZ ((d 0 : ℤ) * cEA 0) ((d 0 : ℤ) * cEB 0) *
          monZ ((d 1 : ℤ) * cFA 0) ((d 1 : ℤ) * cFB 0)) =
        monZ ((8 * (n + d 1) + 4 - 3 * d 0 : ℕ) : ℤ) (d 0 : ℤ) := by
      rw [← monZ_add, ← monZ_add]
      exact congrArg₂ monZ (by simp [cEA, cFA]; omega) (by simp [cEB, cFB])
    rw [← hmon]; ring

/-- Clearing negative powers of `v` on chart `3`! -/
lemma clear_denom_chart3 (Q : Poly2) :
    ∃ (m : ℕ) (P : Poly2),
      monZ 0 (8 * (m : ℤ) + 4) * chartSecToLuv 3 (chartPolyRingEquiv 3 Q) =
        algebraMap Poly2 LaurentUV P := by
  let m : ℕ := Q.totalDegree
  let P : Poly2 := ∑ d ∈ Q.support,
    MvPolynomial.C (coeff d Q) * (pU ^ d 1 * pV ^ (8 * (m + d 0) + 4 - 3 * d 1))
  refine ⟨m, P, ?_⟩
  have hQsum : Q = ∑ d ∈ Q.support, monomial d (coeff d Q) := Q.as_sum
  nth_rw 1 [hQsum]
  simp only [P, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : d 1 ≤ m :=
    by have hle := MvPolynomial.le_totalDegree hd; rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_two] at hle; omega
  have hm : monomial d (coeff d Q) = MvPolynomial.C (coeff d Q) * pU ^ d 0 * pV ^ d 1 := by
    rw [mul_assoc, ← monomial_exp2_one, C_mul_monomial, mul_one, ← eq_exp2 d]
  rw [hm]; simp only [map_mul, map_pow]
  change monZ 0 (8 * (m : ℤ) + 4) *
    (chartSecToLuv 3 (chartPolyRingEquiv 3 (algebraMap ℂ Poly2 (coeff d Q))) *
      chartSecToLuv 3 (coordEY 3) ^ d 0 * chartSecToLuv 3 (coordFY 3) ^ d 1) =
    cLuv (coeff d Q) * (algebraMap Poly2 LaurentUV pU ^ d 1 *
      algebraMap Poly2 LaurentUV pV ^ (8 * (m + d 0) + 4 - 3 * d 1))
  rw [chartPolyRingEquiv_complex 3,
    show chartSecToLuv 3 (sectionComplexHom pY (chartOpen 3) (coeff d Q)) = cLuv (coeff d Q)
      from DFunLike.congr_fun (chartSecToLuv_comp 3) _,
    chartSecToLuv_coordEY, chartSecToLuv_coordFY, monZ_pow, monZ_pow,
    ← map_pow, ← map_pow, ← map_mul, ← monZ_nat]
  have hmon : monZ 0 (8 * (m : ℤ) + 4) *
      (monZ ((d 0 : ℤ) * cEA 3) ((d 0 : ℤ) * cEB 3) *
        monZ ((d 1 : ℤ) * cFA 3) ((d 1 : ℤ) * cFB 3)) =
      monZ (d 1 : ℤ) ((8 * (m + d 0) + 4 - 3 * d 1 : ℕ) : ℤ) := by
    rw [← monZ_add, ← monZ_add]
    exact congrArg₂ monZ (by simp [cEA, cFA]) (by simp [cEB, cFB]; omega)
  rw [← hmon]; ring

noncomputable def evChart1 : Γ(schemeY, chartOpen 1) →+* ℂ :=
  (MvPolynomial.constantCoeff (R := ℂ) (σ := Fin 2)).comp (chartPolyRingEquiv 1).symm.toRingHom

lemma evChart1_coordE : evChart1 (coordEY 1) = 0 := by
  simp [evChart1, coordEY, pU]

lemma evChart1_coordF : evChart1 (coordFY 1) = 0 := by
  simp [evChart1, coordFY, pV]

lemma evChart1_fromBase (r : BaseRing) : evChart1 (fromBaseChart 1 r) = eval0R r := by
  refine Algebra.adjoin_induction
    (p := fun x hx => evChart1 (fromBaseChart 1 ⟨x, hx⟩) = eval0R ⟨x, hx⟩)
    (fun x hx => ?_)
    (fun c => by
      change evChart1 (fromBaseChart 1 (algebraMap ℂ BaseRing c)) = eval0R (algebraMap ℂ BaseRing c)
      rw [eval0R.commutes]
      have h1 : fromBaseChart 1 (algebraMap ℂ BaseRing c) =
          chartPolyRingEquiv 1 (algebraMap ℂ Poly2 c) := by
        rw [chartPolyRingEquiv_complex 1]
        exact DFunLike.congr_fun (chartAwayRingEquiv_complex 1) c
      rw [h1]; simp [evChart1])
    (fun x y hx hy ihx ihy => by
      have h1 : (⟨x + y, add_mem hx hy⟩ : BaseRing) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      have h2 : fromBaseChart 1 (⟨x, hx⟩ + ⟨y, hy⟩) =
          fromBaseChart 1 ⟨x, hx⟩ + fromBaseChart 1 ⟨y, hy⟩ := by simp [fromBaseChart, map_add]
      rw [h1, h2, map_add, map_add, ihx, ihy])
    (fun x y hx hy ihx ihy => by
      have h1 : (⟨x * y, mul_mem hx hy⟩ : BaseRing) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      have h2 : fromBaseChart 1 (⟨x, hx⟩ * ⟨y, hy⟩) =
          fromBaseChart 1 ⟨x, hx⟩ * fromBaseChart 1 ⟨y, hy⟩ := by simp [fromBaseChart, map_mul]
      rw [h1, h2, map_mul, map_mul, ihx, ihy]) r.2
  rcases hx with ⟨k, rfl⟩
  let rawGenExpA : Fin 5 → ℤ := ![8, 5, 2, 1, 0]
  let rawGenExpB : Fin 5 → ℤ := ![0, 1, 2, 5, 8]
  have hmon : ∀ a b : ℕ, 1 ≤ a →
      (a : ℤ) * cEA 1 + (b : ℤ) * cFA 1 = rawGenExpA k →
      (a : ℤ) * cEB 1 + (b : ℤ) * cFB 1 = rawGenExpB k →
      fromBaseChart 1 (genR k) = coordEY 1 ^ a * coordFY 1 ^ b := fun a b _ h1 h2 =>
    chartSecToLuv_injective 1 (by
      rw [chartSecToLuv_fromBase, map_mul, map_pow, map_pow, chartSecToLuv_coordEY,
        chartSecToLuv_coordFY, monZ_pow, monZ_pow, ← monZ_add, h1, h2]
      fin_cases k
      · simpa [baseToLuv, genR, rawGen, rawGenExpA, rawGenExpB] using (monZ_nat 8 0).symm
      · simpa [baseToLuv, genR, rawGen, rawGenExpA, rawGenExpB] using (monZ_nat 5 1).symm
      · simpa [baseToLuv, genR, rawGen, rawGenExpA, rawGenExpB] using (monZ_nat 2 2).symm
      · simpa [baseToLuv, genR, rawGen, rawGenExpA, rawGenExpB] using (monZ_nat 1 5).symm
      · simpa [baseToLuv, genR, rawGen, rawGenExpA, rawGenExpB] using (monZ_nat 0 8).symm)
  have hdone : ∀ a b : ℕ, 1 ≤ a →
      (a : ℤ) * cEA 1 + (b : ℤ) * cFA 1 = rawGenExpA k →
      (a : ℤ) * cEB 1 + (b : ℤ) * cFB 1 = rawGenExpB k →
      evChart1 (fromBaseChart 1 (genR k)) = eval0R (genR k) := fun a b ha h1 h2 => by
    rw [hmon a b ha h1 h2, map_mul, map_pow, evChart1_coordE, zero_pow (by omega), zero_mul]
    fin_cases k <;> simp [eval0R, genR, rawGen]
  fin_cases k
  · exact hdone 1 4 (by omega) (by norm_num [cEA, cFA, rawGenExpA])
      (by norm_num [cEB, cFB, rawGenExpB])
  · exact hdone 1 3 (by omega) (by norm_num [cEA, cFA, rawGenExpA])
      (by norm_num [cEB, cFB, rawGenExpB])
  · exact hdone 1 2 (by omega) (by norm_num [cEA, cFA, rawGenExpA])
      (by norm_num [cEB, cFB, rawGenExpB])
  · exact hdone 2 3 (by omega) (by norm_num [cEA, cFA, rawGenExpA])
      (by norm_num [cEB, cFB, rawGenExpB])
  · exact hdone 3 4 (by omega) (by norm_num [cEA, cFA, rawGenExpA])
      (by norm_num [cEB, cFB, rawGenExpB])

noncomputable def p1Prime : PrimeSpectrum Γ(schemeY, chartOpen 1) :=
  ⟨RingHom.ker evChart1, (RingHom.ker_isMaximal_of_surjective evChart1 fun c =>
    ⟨chartPolyRingEquiv 1 (MvPolynomial.C c), by simp [evChart1]⟩).isPrime⟩

noncomputable def p1Y : schemeY :=
  (isAffineOpen_chartOpen 1).fromSpec.base p1Prime

lemma p1Y_mem_chart1 : p1Y ∈ chartOpen 1 := by
  rw [← (isAffineOpen_chartOpen 1).opensRange_fromSpec]; exact ⟨p1Prime, rfl⟩

lemma p1Y_primeIdeal :
    (isAffineOpen_chartOpen 1).primeIdealOf ⟨p1Y, p1Y_mem_chart1⟩ = p1Prime.asIdeal := by
  have hinj : Function.Injective (isAffineOpen_chartOpen 1).fromSpec.base :=
    (isAffineOpen_chartOpen 1).fromSpec.isOpenEmbedding.injective
  exact congrArg PrimeSpectrum.asIdeal
    (hinj ((isAffineOpen_chartOpen 1).fromSpec_primeIdealOf ⟨p1Y, p1Y_mem_chart1⟩))

lemma piHom_p1Y : piHom.base p1Y = pt0X := by
  apply PrimeSpectrum.ext
  ext r
  change r ∈ (piHom.base p1Y).asIdeal ↔ eval0R r = 0
  rw [← evChart1_fromBase r]
  have h1 : r ∉ (piHom.base p1Y).asIdeal ↔ p1Y ∈ schemeY.basicOpen (fromBaseChart 1 r) := by
    rw [basicOpen_fromBaseChart]
    exact ⟨fun hr => ⟨p1Y_mem_chart1, hr⟩, fun h => h.2⟩
  have h2 : p1Y ∈ schemeY.basicOpen (fromBaseChart 1 r) ↔ evChart1 (fromBaseChart 1 r) ≠ 0 := by
    change p1Prime ∈ (isAffineOpen_chartOpen 1).fromSpec ⁻¹ᵁ
      schemeY.basicOpen (fromBaseChart 1 r) ↔ _
    rw [(isAffineOpen_chartOpen 1).fromSpec_preimage_basicOpen]
    rfl
  exact not_iff_not.mp (h1.trans h2)

noncomputable def evP1 : schemeY.presheaf.stalk p1Y →+* ℂ := by
  let _ : Algebra Γ(schemeY, chartOpen 1) (schemeY.presheaf.stalk p1Y) :=
    (schemeY.presheaf.germ (chartOpen 1) p1Y p1Y_mem_chart1).hom.toAlgebra
  have _ : IsLocalization.AtPrime (schemeY.presheaf.stalk p1Y)
      ((isAffineOpen_chartOpen 1).primeIdealOf ⟨p1Y, p1Y_mem_chart1⟩).asIdeal :=
    (isAffineOpen_chartOpen 1).isLocalization_stalk ⟨p1Y, p1Y_mem_chart1⟩
  exact IsLocalization.lift (M := ((isAffineOpen_chartOpen 1).primeIdealOf
    ⟨p1Y, p1Y_mem_chart1⟩).asIdeal.primeCompl) (g := evChart1) fun s => by
      have hs : s.1 ∉ p1Prime.asIdeal := p1Y_primeIdeal ▸ s.2
      exact Ne.isUnit hs

lemma evP1_germ (a : Γ(schemeY, chartOpen 1)) :
    evP1 ((schemeY.presheaf.germ (chartOpen 1) p1Y p1Y_mem_chart1).hom a) = evChart1 a := by
  let _ : Algebra Γ(schemeY, chartOpen 1) (schemeY.presheaf.stalk p1Y) :=
    (schemeY.presheaf.germ (chartOpen 1) p1Y p1Y_mem_chart1).hom.toAlgebra
  have _ : IsLocalization.AtPrime (schemeY.presheaf.stalk p1Y)
      ((isAffineOpen_chartOpen 1).primeIdealOf ⟨p1Y, p1Y_mem_chart1⟩).asIdeal :=
    (isAffineOpen_chartOpen 1).isLocalization_stalk ⟨p1Y, p1Y_mem_chart1⟩
  exact IsLocalization.lift_eq (M := ((isAffineOpen_chartOpen 1).primeIdealOf
    ⟨p1Y, p1Y_mem_chart1⟩).asIdeal.primeCompl) _ a

lemma vanish_at_p1 (U : schemeX.Opens) (hp : piHom.base p1Y ∈ U)
    (g : GluedSec schemeY chartOpen transJ (piHom ⁻¹ᵁ U)) :
    evP1 ((schemeY.presheaf.germ (piHom ⁻¹ᵁ U ⊓ chartOpen 1) p1Y ⟨hp, p1Y_mem_chart1⟩).hom
      (g.1 1)) = 0 := by
  rw [piHom_p1Y] at hp
  obtain ⟨r, hptr, hrU⟩ : ∃ r : BaseRing, pt0X ∈ PrimeSpectrum.basicOpen r ∧
      PrimeSpectrum.basicOpen r ≤ U := by
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hptr, hrU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp U.isOpen
    exact ⟨r, hptr, hrU⟩
  have hevr : eval0R r ≠ 0 := hptr
  have hr_ne : r ≠ 0 := fun h => hevr (by rw [h, map_zero])
  have hrL_u : ∀ i : Fin 4,
      @IsLocalization.Away Γ(schemeY, chartOpen i) _ (fromBaseChart i r)
        Γ(schemeY, piHom ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ chartOpen i) _
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom.toAlgebra := fun i =>
    (isAffineOpen_chartOpen i).isLocalization_of_eq_basicOpen (fromBaseChart i r)
      (homOfLE inf_le_right) (by rw [basicOpen_fromBaseChart, inf_comm])
  let gi : ∀ i : Fin 4, Γ(schemeY, piHom ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ chartOpen i) :=
    fun i => (schemeY.presheaf.map (homOfLE (inf_le_inf_right (chartOpen i)
      (piHom.preimage_mono hrU))).op).hom (g.1 i)
  -- Write `gi i * (fromBaseChart i r)^{k_i} = a_i` for `i = 0, 1, 3`!
  have hsurj_i : ∀ i : Fin 4, ∃ (ai : Γ(schemeY, chartOpen i)) (ki : ℕ),
      gi i * (schemeY.presheaf.map (homOfLE inf_le_right).op).hom (fromBaseChart i r) ^ ki =
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom ai := fun i => by
    let _ : Algebra Γ(schemeY, chartOpen i)
        Γ(schemeY, piHom ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ chartOpen i) :=
      (schemeY.presheaf.map (homOfLE inf_le_right).op).hom.toAlgebra
    have _ : IsLocalization.Away (fromBaseChart i r)
        Γ(schemeY, piHom ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ chartOpen i) := hrL_u i
    obtain ⟨⟨ai, _, ki, rfl⟩, hki⟩ :=
      IsLocalization.surj (Submonoid.powers (fromBaseChart i r)) (gi i)
    dsimp only at hki
    rw [map_pow] at hki
    exact ⟨ai, ki, hki⟩
  obtain ⟨a0, k0, hk0⟩ := hsurj_i 0
  obtain ⟨a1, k1, hk1⟩ := hsurj_i 1
  obtain ⟨a3, k3, hk3⟩ := hsurj_i 3
  -- Relate `a0, a3` and `a0, a1` in `LaurentUV` via transition law `g.2`!
  have hrel_Luv : ∀ (i j : Fin 4) (ai : Γ(schemeY, chartOpen i))
      (aj : Γ(schemeY, chartOpen j)) (ki kj : ℕ),
      gi i * (schemeY.presheaf.map (homOfLE inf_le_right).op).hom (fromBaseChart i r) ^ ki =
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom ai →
      gi j * (schemeY.presheaf.map (homOfLE inf_le_right).op).hom (fromBaseChart j r) ^ kj =
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom aj →
      baseToLuv r ^ ki * chartSecToLuv j aj =
        baseToLuv r ^ kj * chartInterToLuv i j (transJ i j) * chartSecToLuv i ai := by
    intro i j ai aj ki kj hi hj
    let Dr := PrimeSpectrum.basicOpen r
    let W := piHom ⁻¹ᵁ Dr ⊓ (chartOpen i ⊓ chartOpen j)
    let fbr : Γ(schemeY, chartOpen i ⊓ chartOpen j) :=
      (schemeY.presheaf.map (homOfLE inf_le_left).op).hom (fromBaseChart i r)
    have hfbr_r : fbr =
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom (fromBaseChart j r) := by
      simp only [fbr, fromBaseChart, awayToSection_fromBase, Scheme.Hom.appLE,
        ← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp]
      rfl
    have hWbo : W = schemeY.basicOpen fbr := by
      change _ = schemeY.basicOpen ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom
        (fromBaseChart i r))
      rw [schemeY.basicOpen_res, basicOpen_fromBaseChart]
      ext y; exact ⟨fun ⟨ha, hb, hc⟩ => ⟨⟨hb, hc⟩, hb, ha⟩,
        fun ⟨⟨hb, hc⟩, _, ha⟩ => ⟨ha, hb, hc⟩⟩
    have hLocW : @IsLocalization.Away Γ(schemeY, chartOpen i ⊓ chartOpen j) _ fbr
        Γ(schemeY, W) _ (schemeY.presheaf.map (homOfLE inf_le_right).op).hom.toAlgebra :=
      (isAffineOpen_chartInter i j).isLocalization_of_eq_basicOpen fbr
        (homOfLE inf_le_right) hWbo
    have hgij : (schemeY.presheaf.map (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen j from
          le_inf inf_le_left (inf_le_right.trans inf_le_right))).op).hom (gi j) =
        (schemeY.presheaf.map (homOfLE (inf_le_right : W ≤ chartOpen i ⊓ chartOpen j)).op).hom
          (transJ i j) *
        (schemeY.presheaf.map (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen i from
          le_inf inf_le_left (inf_le_right.trans inf_le_left))).op).hom (gi i) := by
      have h := congrArg (schemeY.presheaf.map (homOfLE
        (inf_le_inf_right (chartOpen i ⊓ chartOpen j) (piHom.preimage_mono hrU))).op).hom
        (g.2 i j)
      rw [map_mul] at h
      have hmc : ∀ {U1 U2 U3 : schemeY.Opens} (a : U1 ≤ U2) (b : U2 ≤ U3)
          (x : Γ(schemeY, U3)),
          (schemeY.presheaf.map (homOfLE a).op).hom
            ((schemeY.presheaf.map (homOfLE b).op).hom x) =
          (schemeY.presheaf.map (homOfLE (a.trans b)).op).hom x := fun _ _ x => by
        change (schemeY.presheaf.map _ ≫ schemeY.presheaf.map _).hom x = _
        rw [← schemeY.presheaf.map_comp]; rfl
      simpa only [gi, hmc] using h
    have hiW := congrArg (schemeY.presheaf.map (homOfLE
      (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen i from
        le_inf inf_le_left (inf_le_right.trans inf_le_left))).op).hom hi
    have hjW := congrArg (schemeY.presheaf.map (homOfLE
      (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen j from
        le_inf inf_le_left (inf_le_right.trans inf_le_right))).op).hom hj
    simp only [map_mul, map_pow] at hiW hjW
    have hfbL : (schemeY.presheaf.map (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen i from
        le_inf inf_le_left (inf_le_right.trans inf_le_left))).op).hom
        ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom (fromBaseChart i r)) =
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom fbr := by
      have h1 := congrArg (fun g => g.hom (fromBaseChart i r))
        (schemeY.presheaf.map_comp (homOfLE (inf_le_right : piHom ⁻¹ᵁ Dr ⊓ chartOpen i ≤ chartOpen
          i)).op
          (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen i from
            le_inf inf_le_left (inf_le_right.trans inf_le_left))).op)
      have h2 := congrArg (fun g => g.hom (fromBaseChart i r))
        (schemeY.presheaf.map_comp (homOfLE (inf_le_left : chartOpen i ⊓ chartOpen j ≤ chartOpen
          i)).op
          (homOfLE (inf_le_right : W ≤ chartOpen i ⊓ chartOpen j)).op)
      exact h1.symm.trans h2
    have hfbR : (schemeY.presheaf.map (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen j from
        le_inf inf_le_left (inf_le_right.trans inf_le_right))).op).hom
        ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom (fromBaseChart j r)) =
        (schemeY.presheaf.map (homOfLE inf_le_right).op).hom fbr := by
      rw [hfbr_r]
      have h1 := congrArg (fun g => g.hom (fromBaseChart j r))
        (schemeY.presheaf.map_comp (homOfLE (inf_le_right : piHom ⁻¹ᵁ Dr ⊓ chartOpen j ≤ chartOpen
          j)).op
          (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen j from
            le_inf inf_le_left (inf_le_right.trans inf_le_right))).op)
      have h2 := congrArg (fun g => g.hom (fromBaseChart j r))
        (schemeY.presheaf.map_comp (homOfLE (inf_le_right : chartOpen i ⊓ chartOpen j ≤ chartOpen
          j)).op
          (homOfLE (inf_le_right : W ≤ chartOpen i ⊓ chartOpen j)).op)
      exact h1.symm.trans h2
    rw [hfbL] at hiW
    rw [hfbR] at hjW
    let resIJ := (schemeY.presheaf.map (homOfLE (inf_le_right :
      W ≤ chartOpen i ⊓ chartOpen j)).op).hom
    have hW_eq : resIJ (fbr ^ ki * (schemeY.presheaf.map (homOfLE inf_le_right).op).hom aj) =
        resIJ (fbr ^ kj * transJ i j *
          (schemeY.presheaf.map (homOfLE inf_le_left).op).hom ai) := by
      simp only [map_mul, map_pow]
      have haR : resIJ ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom aj) =
          (schemeY.presheaf.map (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen j from
            le_inf inf_le_left (inf_le_right.trans inf_le_right))).op).hom
            ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom aj) :=
        (DFunLike.congr_fun (presheaf_map_comp_hom (inf_le_right : W ≤ chartOpen i ⊓ chartOpen j)
          inf_le_right) aj).trans
          (DFunLike.congr_fun (presheaf_map_comp_hom (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen j from
            le_inf inf_le_left (inf_le_right.trans inf_le_right)) inf_le_right) aj).symm
      have haL : resIJ ((schemeY.presheaf.map (homOfLE inf_le_left).op).hom ai) =
          (schemeY.presheaf.map (homOfLE (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen i from
            le_inf inf_le_left (inf_le_right.trans inf_le_left))).op).hom
            ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom ai) :=
        (DFunLike.congr_fun (presheaf_map_comp_hom (inf_le_right : W ≤ chartOpen i ⊓ chartOpen j)
          inf_le_left) ai).trans
          (DFunLike.congr_fun (presheaf_map_comp_hom (show W ≤ piHom ⁻¹ᵁ Dr ⊓ chartOpen i from
            le_inf inf_le_left (inf_le_right.trans inf_le_left)) inf_le_right) ai).symm
      rw [haR, ← hjW, hgij, haL, ← hiW]; ring
    obtain ⟨N, hN⟩ := away_eq_pow_hom resIJ fbr hLocW hW_eq
    have hL := congrArg (chartInterToLuv i j) hN
    simp only [map_mul, map_pow, chartInterToLuv_left, chartInterToLuv_right, fbr,
      chartSecToLuv_fromBase] at hL
    have hrL_ne : baseToLuv r ^ N ≠ 0 :=
      pow_ne_zero N fun h0 => hr_ne (Subtype.ext (poly2_to_laurent_injective
        (by simpa [baseToLuv] using h0)))
    exact mul_left_cancel₀ hrL_ne hL
  have h03 := hrel_Luv 0 3 a0 a3 k0 k3 hk0 hk3
  have h01 := hrel_Luv 0 1 a0 a1 k0 k1 hk0 hk1
  rw [transJ_to_laurent 0 3, show cEA 0 + cFA 0 - 1 - (cEA 3 + cFA 3 - 1) = 4 by
    norm_num [cEA, cFA], show cEB 0 + cFB 0 - 1 - (cEB 3 + cFB 3 - 1) = -4 by
    norm_num [cEB, cFB]] at h03
  rw [transJ_to_laurent 0 1, show cEA 0 + cFA 0 - 1 - (cEA 1 + cFA 1 - 1) = 6 by
    norm_num [cEA, cFA], show cEB 0 + cFB 0 - 1 - (cEB 1 + cFB 1 - 1) = -2 by
    norm_num [cEB, cFB]] at h01
  -- Clear denominators on charts `0` and `3`, apply `local_hartogs_poly2` +
  -- `decompose_canonical_poly2`!
  obtain ⟨n, P0, hP0_mu, hP0⟩ := clear_denom_chart0 ((chartPolyRingEquiv 0).symm a0)
  rw [RingEquiv.apply_symm_apply] at hP0
  obtain ⟨m, P3, hP3⟩ := clear_denom_chart3 ((chartPolyRingEquiv 3).symm a3)
  rw [RingEquiv.apply_symm_apply] at hP3
  have hpoly : r.1 ^ k3 * pV ^ (8 * m) * P0 = r.1 ^ k0 * pU ^ (8 * n) * P3 := by
    apply poly2_to_laurent_injective
    simp only [map_mul, map_pow]
    have h8n : algebraMap Poly2 LaurentUV pU ^ (8 * n) = monZ (8 * (n : ℤ)) 0 := by
      rw [← map_pow]; simpa using (monZ_nat (8 * n) 0).symm
    have h8m : algebraMap Poly2 LaurentUV pV ^ (8 * m) = monZ 0 (8 * (m : ℤ)) := by
      rw [← map_pow]; simpa using (monZ_nat 0 (8 * m)).symm
    rw [← hP0, ← hP3, h8n, h8m]
    change baseToLuv r ^ k3 * monZ 0 (8 * (m : ℤ)) *
        (monZ (8 * (n : ℤ) + 4) 0 * chartSecToLuv 0 a0) =
      baseToLuv r ^ k0 * monZ (8 * (n : ℤ)) 0 *
        (monZ 0 (8 * (m : ℤ) + 4) * chartSecToLuv 3 a3)
    have hsplit3 : monZ 0 (8 * (m : ℤ) + 4) = monZ 0 (8 * (m : ℤ)) * monZ 0 4 := by
      rw [← monZ_add, add_zero]
    have hs0 : monZ (8 * (n : ℤ) + 4) 0 = monZ (8 * (n : ℤ)) 0 * monZ 4 0 := by
      rw [← monZ_add, add_zero]
    have hm4 : monZ 0 4 * monZ 4 (-4) = monZ 4 0 := by rw [← monZ_add]; norm_num
    calc baseToLuv r ^ k3 * monZ 0 (8 * (m : ℤ)) *
          (monZ (8 * (n : ℤ) + 4) 0 * chartSecToLuv 0 a0)
        = monZ (8 * (n : ℤ)) 0 * monZ 0 (8 * (m : ℤ)) *
          (monZ 0 4 * (baseToLuv r ^ k3 * monZ 4 (-4) * chartSecToLuv 0 a0)) := by
            rw [hs0, ← hm4]; ring
      _ = monZ (8 * (n : ℤ)) 0 * monZ 0 (8 * (m : ℤ)) *
          (monZ 0 4 * (baseToLuv r ^ k0 * chartSecToLuv 3 a3)) := by rw [← h03]
      _ = baseToLuv r ^ k0 * monZ (8 * (n : ℤ)) 0 *
          (monZ 0 (8 * (m : ℤ) + 4) * chartSecToLuv 3 a3) := by rw [hsplit3]; ring
  obtain ⟨P, hP⟩ := local_hartogs_poly2 r.1 P0 P3 k0 k3 (8 * n) (8 * m) hpoly
  have hP_mu : mu8Act P = -P := by
    have h1 := congrArg mu8Act hP
    have hr_mu : mu8Act r.1 = r.1 := (mem_baseSubalg_iff_mu8Act r.1).mp r.2
    have hu_mu : mu8Act (pU ^ (8 * n)) = pU ^ (8 * n) :=
      (mem_baseSubalg_iff_mu8Act (pU ^ (8 * n))).mp (by
        rw [show pU ^ (8 * n) = (pU ^ 8) ^ n by ring]
        exact baseSubalg.pow_mem m0R.2 n)
    rw [map_mul, map_pow, hr_mu, hP0_mu, mul_neg, map_mul, hu_mu, hP, ← mul_neg] at h1
    exact mul_left_cancel₀ (pow_ne_zero (8 * n) (MvPolynomial.X_ne_zero 0)) h1.symm
  obtain ⟨q0, q1, q2, hP_dec⟩ := decompose_canonical_poly2 P hP_mu
  -- Substitute `P` into `h01` to get chart-1 identity `r^(k0+k3) * a1 = r^k1 * (q0 f₁² + q1 f₁ + q2
  -- e₁ f₁²)`!
  have ha1_eq : fromBaseChart 1 r ^ (k0 + k3) * a1 =
      fromBaseChart 1 r ^ k1 *
        (fromBaseChart 1 q0 * coordFY 1 ^ 2 + fromBaseChart 1 q1 * coordFY 1 +
          fromBaseChart 1 q2 * (coordEY 1 * coordFY 1 ^ 2)) := by
    apply chartSecToLuv_injective 1
    simp only [map_mul, map_add, map_pow, chartSecToLuv_fromBase, chartSecToLuv_coordEY,
      chartSecToLuv_coordFY, monZ_pow, ← monZ_add, cEA, cEB, cFA, cFB]
    have hP_luv : baseToLuv r ^ k3 * (monZ 4 0 * chartSecToLuv 0 a0) =
        algebraMap Poly2 LaurentUV P := by
      apply (monZ_isUnit (8 * (n : ℤ)) 0).mul_left_cancel
      have hs0 : monZ (8 * (n : ℤ)) 0 * monZ 4 0 = monZ (8 * (n : ℤ) + 4) 0 := by rw [← monZ_add,
        add_zero]
      calc monZ (8 * (n : ℤ)) 0 * (baseToLuv r ^ k3 * (monZ 4 0 * chartSecToLuv 0 a0))
          = baseToLuv r ^ k3 * (monZ (8 * (n : ℤ) + 4) 0 * chartSecToLuv 0 a0) := by
              rw [← hs0]; ring
        _ = algebraMap Poly2 LaurentUV (r.1 ^ k3 * P0) := by rw [hP0, map_mul, map_pow]; rfl
        _ = monZ (8 * (n : ℤ)) 0 * algebraMap Poly2 LaurentUV P := by
              rw [hP, map_mul, show algebraMap Poly2 LaurentUV (pU ^ (8 * n)) =
                monZ (8 * (n : ℤ)) 0 by simpa using (monZ_nat (8 * n) 0).symm]
    have hsplit : monZ 6 (-2) = monZ 2 (-2) * monZ 4 0 := by rw [← monZ_add]; norm_num
    calc baseToLuv r ^ (k0 + k3) * chartSecToLuv 1 a1
        = baseToLuv r ^ k3 * (baseToLuv r ^ k0 * chartSecToLuv 1 a1) := by rw [pow_add]; ring
      _ = baseToLuv r ^ k1 * monZ 2 (-2) *
          (baseToLuv r ^ k3 * (monZ 4 0 * chartSecToLuv 0 a0)) := by
            rw [h01, hsplit]; ring
      _ = baseToLuv r ^ k1 * (monZ 2 (-2) * algebraMap Poly2 LaurentUV P) := by
            rw [hP_luv]; ring
      _ = _ := by
            rw [hP_dec]
            simp only [map_add, map_mul]
            have h40 : algebraMap Poly2 LaurentUV (pU ^ 4) = monZ 4 0 := by
              simpa using (monZ_nat 4 0).symm
            have h11 : algebraMap Poly2 LaurentUV (pU * pV) = monZ 1 1 := by
              simpa using (monZ_nat 1 1).symm
            have h04 : algebraMap Poly2 LaurentUV (pV ^ 4) = monZ 0 4 := by
              simpa using (monZ_nat 0 4).symm
            rw [show algebraMap Poly2 LaurentUV pU * algebraMap Poly2 LaurentUV pV =
              algebraMap Poly2 LaurentUV (pU * pV) from (map_mul _ _ _).symm, h40, h11, h04]
            change baseToLuv r ^ k1 * (monZ 2 (-2) *
              (baseToLuv q0 * monZ 4 0 + baseToLuv q1 * monZ 1 1 + baseToLuv q2 * monZ 0 4)) = _
            have hq : ∀ (q : BaseRing) (a b : ℤ),
                monZ 2 (-2) * (baseToLuv q * monZ a b) = baseToLuv q * monZ (2 + a) (-2 + b) :=
              fun q a b => by
                rw [← mul_assoc, mul_comm (monZ 2 (-2)), mul_assoc, ← monZ_add]
            rw [mul_add (monZ 2 (-2)), mul_add (monZ 2 (-2)), hq, hq, hq]
            norm_num
  -- Evaluate `ha1_eq` under `evChart1`!
  have hev1 := congrArg evChart1 ha1_eq
  simp only [map_mul, map_add, map_pow, evChart1_fromBase, evChart1_coordE, evChart1_coordF] at hev1
  have ha1_zero : evChart1 a1 = 0 :=
    mul_left_cancel₀ (pow_ne_zero (k0 + k3) hevr) (by simpa using hev1)
  -- Conclude `evP1 (germ (g.1 1)) = 0`!
  have hpDr : p1Y ∈ piHom ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ chartOpen 1 :=
    ⟨show piHom.base p1Y ∈ PrimeSpectrum.basicOpen r by rw [piHom_p1Y]; exact hptr, p1Y_mem_chart1⟩
  have hgerm := congrArg (fun x =>
    evP1 ((schemeY.presheaf.germ _ p1Y hpDr).hom x)) hk1
  rw [map_mul, map_mul, map_pow, map_pow] at hgerm
  have hg_res : ∀ b : Γ(schemeY, chartOpen 1),
      evP1 ((schemeY.presheaf.germ _ p1Y hpDr).hom
        ((schemeY.presheaf.map (homOfLE inf_le_right).op).hom b)) = evChart1 b := fun b => by
    have : (schemeY.presheaf.map (homOfLE inf_le_right).op ≫
        schemeY.presheaf.germ _ p1Y hpDr).hom b =
        (schemeY.presheaf.germ (chartOpen 1) p1Y p1Y_mem_chart1).hom b := by
      rw [schemeY.presheaf.germ_res]
    rw [← evP1_germ b]; congr 1
  rw [hg_res (fromBaseChart 1 r), hg_res a1, evChart1_fromBase, ha1_zero] at hgerm
  have hgi1 : (schemeY.presheaf.germ _ p1Y hpDr).hom (gi 1) =
      (schemeY.presheaf.germ (piHom ⁻¹ᵁ U ⊓ chartOpen 1) p1Y
        ⟨show piHom.base p1Y ∈ U by rw [piHom_p1Y]; exact hp, p1Y_mem_chart1⟩).hom (g.1 1) := by
    change (schemeY.presheaf.map
      (homOfLE (inf_le_inf_right (chartOpen 1) (piHom.preimage_mono hrU))).op ≫
      schemeY.presheaf.germ _ p1Y hpDr).hom _ = _
    rw [schemeY.presheaf.germ_res]
  rw [hgi1] at hgerm
  exact mul_right_cancel₀ (pow_ne_zero k1 hevr) (hgerm.trans (zero_mul _).symm)

lemma pushPull_omegaY_ne_top :
    pushPullSubobject piHom omegaY ≠ (⊤ : Subobject omegaY) :=
  pushPullSubobject_glued_ne_top piHom chartOpen transJ transJ_cocycle (transJ_self 1)
    p1Y p1Y_mem_chart1 evP1 vanish_at_p1

end Mo496396

/-- Disproof of the klt push-pull canonical bundle conjecture (MathOverflow 496396). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496396.main) := fun h =>
  Mo496396.pushPull_omegaY_ne_top
    (h 2 Mo496396.schemeX Mo496396.pX Mo496396.schemeY Mo496396.pY Mo496396.piHom
      Mo496396.omegaY Mo496396.canonicalDataY Mo496396.discY (⊤ : Subobject Mo496396.omegaY)
      Mo496396.isKlt_X Mo496396.isResolution_pi Mo496396.isDiscrepancy_pi Mo496396.isTwist_top)
