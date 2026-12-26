import OMAStatements.S_mo_256060
import Mathlib

open OMA.S_mo_256060
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_256060.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ V0 V1 _ _ _ _ _ _ d
    have hrn := LinearMap.finrank_range_add_finrank_ker d
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
    omega
  · intro K _
    let : Algebra (Polynomial K) K := eval0Alg K
    have halg_X : algebraMap (Polynomial K) K Polynomial.X = 0 := by
      change Polynomial.eval (0 : K) Polynomial.X = 0
      simp
    have hker : LinearMap.ker (mulX K) = ⊥ := by
      ext p
      simp only [LinearMap.mem_ker, mulX, LinearMap.lsmul_apply, smul_eq_mul, Submodule.mem_bot]
      constructor
      · intro h
        exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
      · rintro rfl; simp
    have hsub : Subsingleton (LinearMap.ker (mulX K) ⊗[Polynomial K] K) := by
      have hz : ∀ z : LinearMap.ker (mulX K) ⊗[Polynomial K] K, z = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => rfl
        | tmul x c =>
          have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot (R := Polynomial K)).mp (hker.le x.property))
          rw [hx0, TensorProduct.zero_tmul]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact ⟨fun a b => (hz a).trans (hz b).symm⟩
    have hbase0 : mulXBase K K = 0 := by
      ext : 1
      simp [mulXBase, halg_X]
    have hker0 : LinearMap.ker (mulXBase K K) = ⊤ := by
      rw [hbase0, LinearMap.ker_zero]
    have hfr0 : Module.finrank K (LinearMap.ker (mulXBase K K)) = 1 := by
      rw [hker0, finrank_top, Module.finrank_self]
    have hne : ¬ Nonempty ((LinearMap.ker (mulX K) ⊗[Polynomial K] K) ≃ₗ[K]
        LinearMap.ker (mulXBase K K)) := by
      rintro ⟨e⟩
      have h1 : (1 : K) ∈ LinearMap.ker (mulXBase K K) := by rw [hker0]; trivial
      have h0 : (0 : K) ∈ LinearMap.ker (mulXBase K K) := by rw [hker0]; trivial
      have heq : e.symm ⟨1, h1⟩ = e.symm ⟨0, h0⟩ := Subsingleton.elim _ _
      have := congrArg (fun x => (e x).val) heq
      simp at this
    -- Top-degree base change: (K[X] / (X)) ⊗[K[X]] K ≃ₗ[K] K / range 0
    have hcoker : Nonempty (((Polynomial K ⧸ LinearMap.range (mulX K)) ⊗[Polynomial K] K) ≃ₗ[K]
        (K ⧸ LinearMap.range (mulXBase K K))) := by
      -- Map p̅ ⊗ c ↦ (p.eval 0 * c)̅
      let ev0 : Polynomial K →ₗ[Polynomial K] K :=
        { toFun := fun p => Polynomial.eval 0 p
          map_add' := fun p q => by simp
          map_smul' := fun r p => by
            change Polynomial.eval 0 (r * p) = Polynomial.eval 0 r * Polynomial.eval 0 p
            simp }
      have hev0_van : ∀ p ∈ LinearMap.range (mulX K), ev0 p = 0 := by
        rintro _ ⟨q, rfl⟩
        change Polynomial.eval 0 (Polynomial.X * q) = 0
        simp
      let qev : (Polynomial K ⧸ LinearMap.range (mulX K)) →ₗ[Polynomial K] K :=
        Submodule.liftQ (LinearMap.range (mulX K)) ev0 hev0_van
      let mulBil : (Polynomial K ⧸ LinearMap.range (mulX K)) →ₗ[Polynomial K]
          K →ₗ[Polynomial K] K :=
        { toFun := fun x =>
            { toFun := fun c => qev x * c
              map_add' := fun c1 c2 => mul_add _ _ _
              map_smul' := fun r c => by
                change qev x * (Polynomial.eval 0 r * c) = Polynomial.eval 0 r * (qev x * c)
                ring }
          map_add' := fun x1 x2 => by
            apply LinearMap.ext; intro c
            change qev (x1 + x2) * c = qev x1 * c + qev x2 * c
            rw [map_add, add_mul]
          map_smul' := fun r x => by
            apply LinearMap.ext; intro c
            change qev (r • x) * c = Polynomial.eval 0 r * (qev x * c)
            rw [map_smul]
            change (Polynomial.eval 0 r * qev x) * c = _
            ring }
      let liftMap : ((Polynomial K ⧸ LinearMap.range (mulX K)) ⊗[Polynomial K] K) →ₗ[K] K :=
        { toFun := TensorProduct.lift mulBil
          map_add' := fun a b => map_add _ a b
          map_smul' := fun k a => by
            induction a using TensorProduct.induction_on with
            | zero => simp
            | tmul x c =>
              obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
              change qev (k • Submodule.Quotient.mk p) * c =
                k * (qev (Submodule.Quotient.mk p) * c)
              have hksmul : k • (Submodule.Quotient.mk p : Polynomial K ⧸ LinearMap.range (mulX K)) =
                  Polynomial.C k • Submodule.Quotient.mk p := by
                rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
                    Algebra.smul_def, Polynomial.algebraMap_eq, smul_eq_mul]
              rw [hksmul, map_smul]
              change (Polynomial.eval 0 (Polynomial.C k) * Polynomial.eval 0 p) * c =
                k * (Polynomial.eval 0 p * c)
              simp [mul_assoc]
            | add u v hu hv =>
              rw [smul_add, map_add, map_add, smul_add, hu, hv] }
      let φ : ((Polynomial K ⧸ LinearMap.range (mulX K)) ⊗[Polynomial K] K) →ₗ[K]
          (K ⧸ LinearMap.range (mulXBase K K)) :=
        (Submodule.mkQ (LinearMap.range (mulXBase K K))).comp liftMap
      let ψ : (K ⧸ LinearMap.range (mulXBase K K)) →ₗ[K]
          ((Polynomial K ⧸ LinearMap.range (mulX K)) ⊗[Polynomial K] K) :=
        Submodule.liftQ (LinearMap.range (mulXBase K K))
          { toFun := fun c => (Submodule.Quotient.mk (1 : Polynomial K)) ⊗ₜ[Polynomial K] c
            map_add' := fun c1 c2 => TensorProduct.tmul_add _ _ _
            map_smul' := fun k c => by
              change (Submodule.Quotient.mk (1 : Polynomial K)) ⊗ₜ[Polynomial K] (k * c) =
                k • ((Submodule.Quotient.mk (1 : Polynomial K)) ⊗ₜ[Polynomial K] c)
              have hkc : k * c = (Polynomial.C k : Polynomial K) • c := by
                change k * c = Polynomial.eval 0 (Polynomial.C k) * c; simp
              rw [hkc, TensorProduct.tmul_smul]
              change (Polynomial.C k : Polynomial K) • ((Submodule.Quotient.mk (1 : Polynomial K)) ⊗ₜ[Polynomial K] c) =
                k • ((Submodule.Quotient.mk (1 : Polynomial K)) ⊗ₜ[Polynomial K] c)
              rw [show (Polynomial.C k : Polynomial K) = algebraMap K (Polynomial K) k from rfl,
                IsScalarTower.algebraMap_smul] }
          (by
            rw [hbase0, LinearMap.range_zero]
            intro c hc
            rw [Submodule.mem_bot] at hc
            subst hc; simp)
      refine ⟨LinearEquiv.ofLinearMap φ ψ ?_ ?_⟩
      · apply LinearMap.ext; intro x
        obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
        change Submodule.mkQ _ (qev (Submodule.Quotient.mk 1) * c) = Submodule.mkQ _ c
        have h1 : qev (Submodule.Quotient.mk (1 : Polynomial K)) = 1 := by
          change Polynomial.eval 0 (1 : Polynomial K) = 1; simp
        rw [h1, one_mul]
      · apply LinearMap.ext
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x c =>
          obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          change (Submodule.Quotient.mk (1 : Polynomial K)) ⊗ₜ[Polynomial K] (Polynomial.eval 0 p * c) =
            (Submodule.Quotient.mk p) ⊗ₜ[Polynomial K] c
          have hp_eq : (Submodule.Quotient.mk p : Polynomial K ⧸ LinearMap.range (mulX K)) =
              p • Submodule.Quotient.mk 1 := by
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
          rw [hp_eq, TensorProduct.smul_tmul]
          congr 1
        | add u v hu hv =>
          dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hu hv ⊢
          rw [map_add, map_add, hu, hv]
    -- Generic fiber over RatFunc K
    have hXne : algebraMap (Polynomial K) (RatFunc K) Polynomial.X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
        Polynomial.X_ne_zero
    have hkerG : LinearMap.ker (mulXBase K (RatFunc K)) = ⊥ := by
      ext x
      simp only [LinearMap.mem_ker, mulXBase, LinearMap.lsmul_apply, smul_eq_mul, Submodule.mem_bot]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hXne, fun h => by rw [h, mul_zero]⟩
    have hranG : LinearMap.range (mulXBase K (RatFunc K)) = ⊤ := by
      ext y
      simp only [LinearMap.mem_range, mulXBase, LinearMap.lsmul_apply, smul_eq_mul,
        Submodule.mem_top, iff_true]
      exact ⟨(algebraMap (Polynomial K) (RatFunc K) Polynomial.X)⁻¹ * y, by field_simp [hXne]⟩
    exact ⟨hker, hsub, hbase0, hker0, hfr0, hne, hcoker, hkerG, hranG⟩
  · intro d hd
    constructor <;> omega
