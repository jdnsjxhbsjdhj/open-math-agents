import OMAStatements.S_mo_462523
import Mathlib

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped TensorProduct

namespace OMA.P_mo_462523

open OMA.S_mo_462523

universe u

/-! ## Section 1: Cusp normalization, non-flatness, and base change -/

/-- The cusp subalgebra `k[T^2, T^3] = {P ∈ k[T] | coeff P 1 = 0}` of `k[T]`. -/
noncomputable def cuspAlg (k : Type u) [Field k] : Subalgebra k (Polynomial k) where
  carrier := {P : Polynomial k | P.coeff 1 = 0}
  mul_mem' {P Q} hP hQ := by
    change (P * Q).coeff 1 = 0
    have hP1 : P.coeff 1 = 0 := hP
    have hQ1 : Q.coeff 1 = 0 := hQ
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [hP1, hQ1]
  one_mem' := by
    change (1 : Polynomial k).coeff 1 = 0
    rw [Polynomial.coeff_one]; exact if_neg one_ne_zero
  add_mem' {P Q} hP hQ := by
    change (P + Q).coeff 1 = 0
    rw [Polynomial.coeff_add, hP, hQ, add_zero]
  zero_mem' := Polynomial.coeff_zero 1
  algebraMap_mem' c := Polynomial.coeff_C_succ

lemma mem_cuspAlg_iff {k : Type u} [Field k] (P : Polynomial k) :
    P ∈ cuspAlg k ↔ P.coeff 1 = 0 := Iff.rfl

lemma X_pow_mem_cuspAlg {k : Type u} [Field k] {n : ℕ} (hn : n ≠ 1) :
    (Polynomial.X : Polynomial k) ^ n ∈ cuspAlg k := by
  rw [mem_cuspAlg_iff, Polynomial.coeff_X_pow]
  exact if_neg hn.symm

/-- Monomial `T^n` (`n ≠ 1`) viewed in `cuspAlg k`. -/
noncomputable def cuspMon (k : Type u) [Field k] (n : ℕ) (hn : n ≠ 1) : cuspAlg k :=
  ⟨Polynomial.X ^ n, X_pow_mem_cuspAlg hn⟩

noncomputable def cuspX2 (k : Type u) [Field k] : cuspAlg k :=
  cuspMon k 2 (by omega)

noncomputable def cuspX3 (k : Type u) [Field k] : cuspAlg k :=
  cuspMon k 3 (by omega)

lemma cuspMon_zero (k : Type u) [Field k] : cuspMon k 0 (by omega) = 1 := by
  ext
  simp [cuspMon]

lemma cuspMon_add (k : Type u) [Field k] {m n : ℕ} (hm : m ≠ 1) (hn : n ≠ 1)
    (hmn : m + n ≠ 1) :
    cuspMon k (m + n) hmn = cuspMon k m hm * cuspMon k n hn :=
  Subtype.ext (pow_add (Polynomial.X : Polynomial k) m n)

lemma cuspX3_sq (k : Type u) [Field k] : (cuspX3 k) ^ 2 = (cuspX2 k) ^ 3 :=
  Subtype.ext (by
    change ((Polynomial.X : Polynomial k) ^ 3) ^ 2 = (Polynomial.X ^ 2) ^ 3
    ring)

lemma cuspMon_mem_adjoin (k : Type u) [Field k] :
    ∀ n : ℕ, ∀ hn : n ≠ 1,
      cuspMon k n hn ∈ Algebra.adjoin k ({cuspX2 k, cuspX3 k} : Set (cuspAlg k))
  | 0, _ => by
      rw [cuspMon_zero]
      exact Subalgebra.one_mem _
  | 1, hn => (hn rfl).elim
  | 2, _ => Algebra.subset_adjoin (by simp [cuspX2])
  | 3, _ => Algebra.subset_adjoin (by simp [cuspX3])
  | n + 4, _ => by
      have hrec := cuspMon_mem_adjoin k (n + 2) (by omega)
      have h2 : cuspX2 k ∈ Algebra.adjoin k ({cuspX2 k, cuspX3 k} : Set (cuspAlg k)) :=
        Algebra.subset_adjoin (by simp)
      have heq : cuspMon k (n + 4) (by omega) = cuspMon k (n + 2) (by omega) * cuspX2 k :=
        cuspMon_add k (m := n + 2) (n := 2) (by omega) (by omega) (by omega)
      rw [heq]
      exact Subalgebra.mul_mem _ hrec h2

lemma cuspAlg_eq_sum {k : Type u} [Field k] (a : cuspAlg k) :
    a = ∑ n ∈ (Finset.range (a.1.natDegree + 1)).erase 1,
      if hn : n ≠ 1 then algebraMap k (cuspAlg k) (a.1.coeff n) * cuspMon k n hn else 0 := by
  apply Subtype.ext
  have hlhs : a.1 = ∑ n ∈ Finset.range (a.1.natDegree + 1),
      Polynomial.C (a.1.coeff n) * Polynomial.X ^ n :=
    a.1.as_sum_range_C_mul_X_pow
  have hsplit : a.1 = ∑ n ∈ (Finset.range (a.1.natDegree + 1)).erase 1,
      Polynomial.C (a.1.coeff n) * Polynomial.X ^ n := by
    conv_lhs => rw [hlhs]
    symm
    refine Finset.sum_subset (Finset.erase_subset _ _) ?_
    intro n hn hne
    have hn1 : n = 1 := by
      by_contra h1
      exact hne (Finset.mem_erase.mpr ⟨h1, hn⟩)
    subst hn1
    rw [a.2, map_zero, zero_mul]
  have hval : ((∑ n ∈ (Finset.range (a.1.natDegree + 1)).erase 1,
      if hn : n ≠ 1 then algebraMap k (cuspAlg k) (a.1.coeff n) * cuspMon k n hn else 0 :
        cuspAlg k) : Polynomial k) =
      ∑ n ∈ (Finset.range (a.1.natDegree + 1)).erase 1,
        Polynomial.C (a.1.coeff n) * Polynomial.X ^ n := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    rw [dif_pos hn1]
    rfl
  rw [hval, ← hsplit]

instance instFiniteTypeCuspAlg (k : Type u) [Field k] : Algebra.FiniteType k (cuspAlg k) := by
  classical
  refine ⟨⟨{cuspX2 k, cuspX3 k}, top_unique fun a _ => ?_⟩⟩
  rw [Finset.coe_insert, Finset.coe_singleton, cuspAlg_eq_sum a]
  refine Subalgebra.sum_mem _ fun n hn => ?_
  have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
  rw [dif_pos hn1]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (cuspMon_mem_adjoin k n hn1)

/-- Decomposition `P = a₀ + c₁ * T` with `a₀ ∈ cuspAlg k` and `c₁ = P.coeff 1 ∈ k`. -/
noncomputable def polyCuspPart {k : Type u} [Field k] (P : Polynomial k) : cuspAlg k :=
  ⟨P - Polynomial.C (P.coeff 1) * Polynomial.X, by
    rw [mem_cuspAlg_iff, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, sub_self]⟩

lemma poly_eq_cuspPart_add {k : Type u} [Field k] (P : Polynomial k) :
    P = (polyCuspPart P).1 +
      (algebraMap k (cuspAlg k) (P.coeff 1)).1 * Polynomial.X := by
  change P = (P - Polynomial.C (P.coeff 1) * Polynomial.X) +
    Polynomial.C (P.coeff 1) * Polynomial.X
  ring

/-- Scheme setup: `X = 𝔸¹_k`, `S = Spec(k[T^2, T^3])`, `f : X ⟶ S` normalization. -/
noncomputable def cuspSource (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (Polynomial k))

noncomputable def cuspTarget (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (cuspAlg k))

noncomputable def cuspSourceProj (k : Type u) [Field k] :
    cuspSource k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))

noncomputable def cuspTargetProj (k : Type u) [Field k] :
    cuspTarget k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (cuspAlg k)))

noncomputable def cuspMor (k : Type u) [Field k] :
    cuspSource k ⟶ cuspTarget k :=
  Spec.map (CommRingCat.ofHom (cuspAlg k).val.toRingHom)

lemma cuspMor_comp (k : Type u) [Field k] :
    cuspMor k ≫ cuspTargetProj k = cuspSourceProj k :=
  (Spec.map_comp (CommRingCat.ofHom (algebraMap k (cuspAlg k)))
    (CommRingCat.ofHom (cuspAlg k).val.toRingHom)).symm

lemma isVarietyOver_of_spec (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    IsVarietyOver k (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  refine ⟨inferInstance, ?_, inferInstance, inferInstance⟩
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change RingHom.FiniteType (algebraMap k A)
  rwa [RingHom.finiteType_algebraMap]

lemma cuspSource_isVariety (k : Type u) [Field k] :
    IsVarietyOver k (cuspSourceProj k) :=
  isVarietyOver_of_spec k (Polynomial k)

lemma cuspTarget_isVariety (k : Type u) [Field k] :
    IsVarietyOver k (cuspTargetProj k) :=
  isVarietyOver_of_spec k (cuspAlg k)

/-- Wrapper giving `k` its `cuspAlg k`-module structure via evaluation at `0`. -/
structure CuspRes (k : Type u) where
  val : k

instance instAddCommGroupCuspRes (k : Type u) [Field k] : AddCommGroup (CuspRes k) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congr_arg CuspRes.mk (add_assoc _ _ _)
  zero_add _ := congr_arg CuspRes.mk (zero_add _)
  add_zero _ := congr_arg CuspRes.mk (add_zero _)
  neg_add_cancel _ := congr_arg CuspRes.mk (neg_add_cancel _)
  add_comm _ _ := congr_arg CuspRes.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congr_arg CuspRes.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congr_arg CuspRes.mk (zero_nsmul _)
  nsmul_succ n x := congr_arg CuspRes.mk (succ_nsmul x.val n)
  zsmul_zero' _ := congr_arg CuspRes.mk (zero_zsmul _)
  zsmul_succ' n x := congr_arg CuspRes.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congr_arg CuspRes.mk (SubNegMonoid.zsmul_neg' n x.val)

noncomputable def cuspEval0 (k : Type u) [Field k] : cuspAlg k →+* k :=
  (Polynomial.evalRingHom 0).comp (cuspAlg k).val.toRingHom

lemma cuspEval0_apply {k : Type u} [Field k] (a : cuspAlg k) :
    cuspEval0 k a = a.1.coeff 0 :=
  (Polynomial.coeff_zero_eq_eval_zero a.1).symm

noncomputable instance instModuleCuspRes (k : Type u) [Field k] :
    Module (cuspAlg k) (CuspRes k) where
  smul a x := ⟨cuspEval0 k a * x.val⟩
  one_smul x := congr_arg CuspRes.mk ((congr_arg (· * x.val) (map_one _)).trans (one_mul x.val))
  mul_smul a b x := congr_arg CuspRes.mk ((congr_arg (· * x.val) (map_mul _ a b)).trans (mul_assoc _ _ _))
  smul_zero _ := congr_arg CuspRes.mk (mul_zero _)
  smul_add _ _ _ := congr_arg CuspRes.mk (mul_add _ _ _)
  add_smul a b x := congr_arg CuspRes.mk ((congr_arg (· * x.val) (map_add _ a b)).trans (add_mul _ _ _))
  zero_smul x := congr_arg CuspRes.mk ((congr_arg (· * x.val) (map_zero _)).trans (zero_mul x.val))

/-- The normalization `f : 𝔸¹_k ⟶ Spec(k[T^2, T^3])` is not flat. -/
lemma cuspMor_not_flat (k : Type u) [Field k] : ¬ Flat (cuspMor k) := by
  intro hf
  have hrf : RingHom.Flat (cuspAlg k).val.toRingHom :=
    (AlgebraicGeometry.Flat.SpecMap_iff (f := CommRingCat.ofHom (cuspAlg k).val.toRingHom)).mp hf
  have : Module.Flat (cuspAlg k) (Polynomial k) := hrf
  let I : Ideal (cuspAlg k) := RingHom.ker (cuspEval0 k)
  have hx2 : cuspX2 k ∈ I := by
    change cuspEval0 k (cuspX2 k) = 0
    simp [cuspEval0_apply, cuspX2, cuspMon]
  have hx3 : cuspX3 k ∈ I := by
    change cuspEval0 k (cuspX3 k) = 0
    simp [cuspEval0_apply, cuspX3, cuspMon]
  have hinj : Function.Injective (I.subtype.lTensor (Polynomial k)) :=
    Module.Flat.lTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
  let z : Polynomial k ⊗[cuspAlg k] I :=
    (1 : Polynomial k) ⊗ₜ[cuspAlg k] (⟨cuspX3 k, hx3⟩ : I) -
      Polynomial.X ⊗ₜ[cuspAlg k] (⟨cuspX2 k, hx2⟩ : I)
  have hz0 : I.subtype.lTensor (Polynomial k) z = 0 := by
    simp only [z, map_sub, LinearMap.lTensor_tmul, Submodule.coe_subtype]
    have h1 : (1 : Polynomial k) ⊗ₜ[cuspAlg k] cuspX3 k =
        (cuspX3 k • (1 : Polynomial k)) ⊗ₜ[cuspAlg k] (1 : cuspAlg k) := by
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    have h2 : (Polynomial.X : Polynomial k) ⊗ₜ[cuspAlg k] cuspX2 k =
        (cuspX2 k • (Polynomial.X : Polynomial k)) ⊗ₜ[cuspAlg k] (1 : cuspAlg k) := by
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rw [h1, h2]
    have h3 : cuspX3 k • (1 : Polynomial k) = cuspX2 k • (Polynomial.X : Polynomial k) := by
      change (Polynomial.X : Polynomial k) ^ 3 * 1 = Polynomial.X ^ 2 * Polynomial.X
      ring
    rw [h3, sub_self]
  have hz : z = 0 := hinj (hz0.trans (map_zero _).symm)
  let B : Polynomial k →ₗ[cuspAlg k] I →ₗ[cuspAlg k] CuspRes k :=
    { toFun := fun P =>
        { toFun := fun a => ⟨P.coeff 0 * a.1.1.coeff 3⟩
          map_add' := fun a b => congr_arg CuspRes.mk (by
            change P.coeff 0 * (a.1.1 + b.1.1).coeff 3 = _
            rw [Polynomial.coeff_add, mul_add])
          map_smul' := fun r a => congr_arg CuspRes.mk (by
            change P.coeff 0 * (r.1 * a.1.1).coeff 3 = cuspEval0 k r * (P.coeff 0 * a.1.1.coeff 3)
            have ha0 : a.1.1.coeff 0 = 0 := by
              have h := a.2
              rwa [RingHom.mem_ker, cuspEval0_apply] at h
            have hc3 : (r.1 * a.1.1).coeff 3 = r.1.coeff 0 * a.1.1.coeff 3 := by
              have hr1 : r.1.coeff 1 = 0 := r.2
              have ha1 : a.1.1.coeff 1 = 0 := a.1.2
              rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
                Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
              simp [hr1, ha1, ha0]
            rw [hc3, cuspEval0_apply]
            ring) }
      map_add' := fun P Q => LinearMap.ext fun a => congr_arg CuspRes.mk
        ((congr_arg (· * a.1.1.coeff 3) (Polynomial.coeff_add P Q 0)).trans (add_mul _ _ _))
      map_smul' := fun r P => LinearMap.ext fun a => congr_arg CuspRes.mk (by
        change (r.1 * P).coeff 0 * a.1.1.coeff 3 = cuspEval0 k r * (P.coeff 0 * a.1.1.coeff 3)
        rw [Polynomial.mul_coeff_zero, cuspEval0_apply, mul_assoc]) }
  have hval : (TensorProduct.lift B z).val = 1 := by
    have hsub : TensorProduct.lift B z = B 1 ⟨cuspX3 k, hx3⟩ - B Polynomial.X ⟨cuspX2 k, hx2⟩ := by
      simp [z]
    rw [hsub]
    change (1 : Polynomial k).coeff 0 * (Polynomial.X ^ 3 : Polynomial k).coeff 3 -
      (Polynomial.X : Polynomial k).coeff 0 * (Polynomial.X ^ 2 : Polynomial k).coeff 3 = 1
    simp [Polynomial.coeff_X_pow]
  rw [hz, map_zero] at hval
  exact zero_ne_one hval

/-- Base change of `cuspAlg k → k[T]` along `R` when `algebraMap (cuspAlg k) R (cuspX2 k)` is a
unit gives an `R`-algebra isomorphism `R ⊗[cuspAlg k] k[T] ≃ₐ[R] R`. -/
lemma cuspBaseChange_span {k : Type u} [Field k] (R : Type u) [CommRing R]
    [Algebra (cuspAlg k) R] (z : R ⊗[cuspAlg k] Polynomial k) :
    ∃ a b : R, z = algebraMap R (R ⊗[cuspAlg k] Polynomial k) a +
      algebraMap R (R ⊗[cuspAlg k] Polynomial k) b *
        ((1 : R) ⊗ₜ[cuspAlg k] Polynomial.X) := by
  refine TensorProduct.induction_on z ⟨0, 0, by simp⟩ ?_ ?_
  · intro r P
    refine ⟨r * algebraMap (cuspAlg k) R (polyCuspPart P),
      r * algebraMap (cuspAlg k) R (algebraMap k (cuspAlg k) (P.coeff 1)), ?_⟩
    conv_lhs => rw [poly_eq_cuspPart_add P]
    have h1 : r ⊗ₜ[cuspAlg k] (polyCuspPart P).1 =
        (r * algebraMap (cuspAlg k) R (polyCuspPart P)) ⊗ₜ[cuspAlg k] (1 : Polynomial k) := by
      have : (polyCuspPart P).1 = polyCuspPart P • (1 : Polynomial k) := by
        change (polyCuspPart P).1 = (polyCuspPart P).1 * 1
        rw [mul_one]
      rw [this, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm r]
    have h2 : r ⊗ₜ[cuspAlg k]
          ((algebraMap k (cuspAlg k) (P.coeff 1)).1 * Polynomial.X) =
        (r * algebraMap (cuspAlg k) R (algebraMap k (cuspAlg k) (P.coeff 1))) ⊗ₜ[cuspAlg k]
          Polynomial.X := by
      have : (algebraMap k (cuspAlg k) (P.coeff 1)).1 * Polynomial.X =
          algebraMap k (cuspAlg k) (P.coeff 1) • Polynomial.X := rfl
      rw [this, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm r]
    rw [TensorProduct.tmul_add, h1, h2]
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  · rintro z₁ z₂ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [map_add]
    ring

noncomputable def cuspBaseChangeEquivOfIsUnit {k : Type u} [Field k] (R : Type u) [CommRing R]
    [Algebra (cuspAlg k) R] (hu : IsUnit (algebraMap (cuspAlg k) R (cuspX2 k))) :
    R ⊗[cuspAlg k] Polynomial k ≃ₐ[R] R := by
  let u : Rˣ := hu.unit
  have hu_val : (u : R) = algebraMap (cuspAlg k) R (cuspX2 k) := IsUnit.unit_spec hu
  let w : R := algebraMap (cuspAlg k) R (cuspX3 k) * (↑u⁻¹ : R)
  have hw2 : w ^ 2 = algebraMap (cuspAlg k) R (cuspX2 k) := by
    have h32 : (algebraMap (cuspAlg k) R (cuspX3 k)) ^ 2 = (u : R) ^ 3 := by
      rw [hu_val, ← map_pow, ← map_pow, cuspX3_sq]
    calc w ^ 2 = (algebraMap (cuspAlg k) R (cuspX3 k)) ^ 2 * (↑u⁻¹ : R) ^ 2 := by ring
      _ = (u : R) * ((u : R) * ↑u⁻¹) ^ 2 := by rw [h32]; ring
      _ = algebraMap (cuspAlg k) R (cuspX2 k) := by rw [u.mul_inv, one_pow, mul_one, hu_val]
  have hw3 : w ^ 3 = algebraMap (cuspAlg k) R (cuspX3 k) := by
    calc w ^ 3 = w ^ 2 * (algebraMap (cuspAlg k) R (cuspX3 k) * ↑u⁻¹) := by ring
      _ = algebraMap (cuspAlg k) R (cuspX3 k) * ((u : R) * ↑u⁻¹) := by rw [hw2, ← hu_val]; ring
      _ = algebraMap (cuspAlg k) R (cuspX3 k) := by rw [u.mul_inv, mul_one]
  have hmon : ∀ n : ℕ, ∀ hn : n ≠ 1, algebraMap (cuspAlg k) R (cuspMon k n hn) = w ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 0 => rw [cuspMon_zero, map_one, pow_zero]
      | 1 => exact (hn rfl).elim
      | 2 => exact hw2.symm
      | 3 => exact hw3.symm
      | m + 4 =>
        rw [cuspMon_add k (m := m + 2) (n := 2) (by omega) (by omega) (by omega), map_mul,
          ih (m + 2) (by omega) (by omega), ih 2 (by omega) (by omega), ← pow_add]
  let ψr : Polynomial k →+* R :=
    Polynomial.eval₂RingHom ((algebraMap (cuspAlg k) R).comp (algebraMap k (cuspAlg k))) w
  have hψ : ∀ a : cuspAlg k, ψr a.1 = algebraMap (cuspAlg k) R a := by
    intro a
    conv_rhs => rw [cuspAlg_eq_sum a]
    have hlhs : a.1 = ∑ n ∈ (Finset.range (a.1.natDegree + 1)).erase 1,
        if hn : n ≠ 1 then (algebraMap k (cuspAlg k) (a.1.coeff n) * cuspMon k n hn).1 else 0 := by
      have h := congr_arg Subtype.val (cuspAlg_eq_sum a)
      rw [AddSubmonoidClass.coe_finsetSum] at h
      refine h.trans (Finset.sum_congr rfl fun n _ => ?_)
      by_cases hn : n ≠ 1 <;> simp [hn]
    conv_lhs => rw [hlhs]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    rw [dif_pos hn1, dif_pos hn1, map_mul]
    change Polynomial.eval₂ _ w (Polynomial.C (a.1.coeff n) * Polynomial.X ^ n) = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hmon n hn1]
    rfl
  let ψ : Polynomial k →ₐ[cuspAlg k] R := ⟨ψr, hψ⟩
  let fwd : R ⊗[cuspAlg k] Polynomial k →ₐ[R] R :=
    Algebra.TensorProduct.lift (AlgHom.id R R) ψ (fun _ _ => mul_comm _ _)
  let bwd : R →ₐ[R] R ⊗[cuspAlg k] Polynomial k := Algebra.ofId R _
  have hX : bwd (fwd ((1 : R) ⊗ₜ[cuspAlg k] Polynomial.X)) =
      (1 : R) ⊗ₜ[cuspAlg k] Polynomial.X := by
    have hfw : fwd ((1 : R) ⊗ₜ[cuspAlg k] Polynomial.X) = w := by
      change (1 : R) * Polynomial.eval₂ _ w Polynomial.X = w
      rw [one_mul, Polynomial.eval₂_X]
    rw [hfw]
    change (algebraMap (cuspAlg k) R (cuspX3 k) * (↑u⁻¹ : R)) ⊗ₜ[cuspAlg k] (1 : Polynomial k) = _
    have hstep : (algebraMap (cuspAlg k) R (cuspX3 k) * (↑u⁻¹ : R)) ⊗ₜ[cuspAlg k]
          (1 : Polynomial k) =
        (↑u⁻¹ : R) ⊗ₜ[cuspAlg k] (cuspX3 k • (1 : Polynomial k)) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    have h32x : cuspX3 k • (1 : Polynomial k) = cuspX2 k • (Polynomial.X : Polynomial k) := by
      change (Polynomial.X : Polynomial k) ^ 3 * 1 = Polynomial.X ^ 2 * Polynomial.X
      ring
    rw [hstep, h32x, ← TensorProduct.smul_tmul, Algebra.smul_def, ← hu_val, u.mul_inv]
  refine AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun r => by change r * ψ 1 = r; rw [map_one, mul_one])
    (AlgHom.ext fun z => ?_)
  obtain ⟨a, b, rfl⟩ := cuspBaseChange_span R z
  simp only [map_add, map_mul, AlgHom.commutes, AlgHom.comp_apply, AlgHom.id_apply, hX]

/-- Augmentation `R ⊗[cuspAlg k] k[T] →+* F` whenever `g : R →+* F` kills `cuspX2 k` in a reduced
ring `F`. -/
lemma cuspMon_map_eq_zero {k : Type u} [Field k] {F : Type u} [CommRing F] [IsReduced F]
    (β : cuspAlg k →+* F) (h2 : β (cuspX2 k) = 0) :
    ∀ n : ℕ, ∀ hn : n ≠ 1, n ≠ 0 → β (cuspMon k n hn) = 0 := by
  have h3 : β (cuspX3 k) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [← map_pow, cuspX3_sq, map_pow, h2, zero_pow (by omega)]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn0
    match n with
    | 0 => exact (hn0 rfl).elim
    | 1 => exact (hn rfl).elim
    | 2 => exact h2
    | 3 => exact h3
    | m + 4 =>
      rw [cuspMon_add k (m := m + 2) (n := 2) (by omega) (by omega) (by omega), map_mul]
      change β (cuspMon k (m + 2) _) * β (cuspX2 k) = 0
      rw [h2, mul_zero]

noncomputable def cuspBaseChangeAug {k : Type u} [Field k] (R : Type u) [CommRing R]
    [Algebra (cuspAlg k) R] {F : Type u} [CommRing F] [IsReduced F]
    (π : R →+* F) (h2 : π (algebraMap (cuspAlg k) R (cuspX2 k)) = 0) :
    R ⊗[cuspAlg k] Polynomial k →+* F := by
  letI : Algebra (cuspAlg k) F := (π.comp (algebraMap (cuspAlg k) R)).toAlgebra
  let πa : R →ₐ[cuspAlg k] F := ⟨π, fun _ => rfl⟩
  let ev0r : Polynomial k →+* F :=
    ((π.comp (algebraMap (cuspAlg k) R)).comp (algebraMap k (cuspAlg k))).comp
      (Polynomial.evalRingHom 0)
  have hev : ∀ a : cuspAlg k, ev0r a.1 = π (algebraMap (cuspAlg k) R a) := by
    intro a
    conv_rhs => rw [cuspAlg_eq_sum a]
    rw [map_sum, map_sum]
    have hsum : ∑ x ∈ (Finset.range (a.1.natDegree + 1)).erase 1,
        π (algebraMap (cuspAlg k) R
          (if hn : x ≠ 1 then algebraMap k (cuspAlg k) (a.1.coeff x) * cuspMon k x hn else 0)) =
        π (algebraMap (cuspAlg k) R (algebraMap k (cuspAlg k) (a.1.coeff 0))) := by
      have hmem : (0 : ℕ) ∈ (Finset.range (a.1.natDegree + 1)).erase 1 := by
        simp
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ x ∈ ((Finset.range (a.1.natDegree + 1)).erase 1).erase 0,
          π (algebraMap (cuspAlg k) R
            (if hn : x ≠ 1 then algebraMap k (cuspAlg k) (a.1.coeff x) * cuspMon k x hn else 0)) =
          0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
        have hn1 : n ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        rw [dif_pos hn1, map_mul, map_mul,
          show π (algebraMap (cuspAlg k) R (cuspMon k n hn1)) = 0 from
            cuspMon_map_eq_zero (π.comp (algebraMap (cuspAlg k) R)) h2 n hn1 hn0, mul_zero]
      rw [hrest, add_zero, dif_pos (by omega), cuspMon_zero, mul_one]
    rw [hsum]
    change π (algebraMap (cuspAlg k) R (algebraMap k (cuspAlg k) (a.1.eval 0))) = _
    rw [← Polynomial.coeff_zero_eq_eval_zero]
  let ev0 : Polynomial k →ₐ[cuspAlg k] F := ⟨ev0r, hev⟩
  exact (Algebra.TensorProduct.lift πa ev0 (fun _ _ => mul_comm _ _)).toRingHom

lemma cuspBaseChangeAug_algebraMap {k : Type u} [Field k] (R : Type u) [CommRing R]
    [Algebra (cuspAlg k) R] {F : Type u} [CommRing F] [IsReduced F]
    (π : R →+* F) (h2 : π (algebraMap (cuspAlg k) R (cuspX2 k)) = 0) (r : R) :
    cuspBaseChangeAug R π h2 (algebraMap R (R ⊗[cuspAlg k] Polynomial k) r) = π r := by
  change π (algebraMap R R r) * _ = π r
  simp

lemma cuspBaseChangeAug_X {k : Type u} [Field k] (R : Type u) [CommRing R]
    [Algebra (cuspAlg k) R] {F : Type u} [CommRing F] [IsReduced F]
    (π : R →+* F) (h2 : π (algebraMap (cuspAlg k) R (cuspX2 k)) = 0) :
    cuspBaseChangeAug R π h2 ((1 : R) ⊗ₜ[cuspAlg k] Polynomial.X) = 0 := by
  change π 1 * π (algebraMap (cuspAlg k) R (algebraMap k (cuspAlg k) (Polynomial.X.eval 0))) = 0
  simp

/-- Square-zero quotient equivalence for the field fiber when `algebraMap (cuspAlg k) F (cuspX2 k)`
is `0`. -/
lemma cuspFieldFiber_sqZero {k : Type u} [Field k] (F : Type u) [Field F]
    [Algebra (cuspAlg k) F] (h2 : algebraMap (cuspAlg k) F (cuspX2 k) = 0) :
    ∃ J : Ideal (F ⊗[cuspAlg k] Polynomial k),
      J ^ 2 = ⊥ ∧ Nonempty ((F ⊗[cuspAlg k] Polynomial k) ⧸ J ≃+* F) := by
  let aug := cuspBaseChangeAug F (RingHom.id F) h2
  let u : F ⊗[cuspAlg k] Polynomial k := (1 : F) ⊗ₜ[cuspAlg k] Polynomial.X
  refine ⟨RingHom.ker aug, ?_, ?_⟩
  · have hker : RingHom.ker aug = Ideal.span {u} := by
      apply le_antisymm
      · intro z hz
        obtain ⟨a, b, rfl⟩ := cuspBaseChange_span F z
        have hza : aug (algebraMap F _ a + algebraMap F _ b * u) = a := by
          rw [map_add, map_mul, cuspBaseChangeAug_algebraMap, cuspBaseChangeAug_X,
            mul_zero, add_zero, RingHom.id_apply]
        rw [RingHom.mem_ker, hza] at hz
        subst hz
        rw [map_zero, zero_add]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton u))
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
        exact cuspBaseChangeAug_X F (RingHom.id F) h2
    have hu2 : u ^ 2 = 0 := by
      have : u ^ 2 = (1 : F) ⊗ₜ[cuspAlg k] (cuspX2 k • (1 : Polynomial k)) := by
        simp only [u, sq, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        congr 1
        change Polynomial.X * Polynomial.X = Polynomial.X ^ 2 * 1
        ring
      rw [this, ← TensorProduct.smul_tmul, Algebra.smul_def, h2, mul_one, TensorProduct.zero_tmul]
    rw [hker, Ideal.span_singleton_pow, hu2, Ideal.span_singleton_eq_bot]
  · refine ⟨RingHom.quotientKerEquivOfSurjective fun c => ⟨algebraMap F _ c, ?_⟩⟩
    exact cuspBaseChangeAug_algebraMap F (RingHom.id F) h2 c

/-! ## Section 2: Small étale acyclicity of square-zero thickenings of separably closed fields -/

/-- Every separable field extension of a separably closed field is trivial. -/
noncomputable def algEquivOfSepClosed (K : Type u) [Field K] [IsSepClosed K]
    (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L] :
    L ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K L)
    ⟨(algebraMap K L).injective, fun x => by
      have hsep : IsSeparable K x := Algebra.IsSeparable.isSeparable K x
      have hdeg : (minpoly K x).natDegree = 1 :=
        Polynomial.natDegree_eq_of_degree_eq_some
          (IsSepClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hsep.isIntegral) hsep)
      have hmon : (minpoly K x).Monic := minpoly.monic hsep.isIntegral
      have hform : minpoly K x = Polynomial.X - Polynomial.C (-(minpoly K x).coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero]
          change (minpoly K x).coeff 1 = 1
          rw [← hdeg]
          exact hmon.leadingCoeff
        · rw [Polynomial.coeff_sub, Polynomial.coeff_X, if_neg (by omega),
            Polynomial.coeff_C_succ, sub_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine ⟨-(minpoly K x).coeff 0, ?_⟩
      have hev := minpoly.aeval K x
      rw [hform, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hev
      exact hev.symm⟩).symm

/-- Every étale algebra over a separably closed field `K` is `K`-isomorphic to a finite product
of copies of `K`. -/
lemma etale_field_equiv_pi (K : Type u) [Field K] [IsSepClosed K]
    (A : Type u) [CommRing A] [Algebra K A] [Algebra.Etale K A] :
    ∃ m : ℕ, Nonempty (A ≃ₐ[K] (ULift.{u} (Fin m) → K)) := by
  have : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
  let er : A ≃+* ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal := IsArtinianRing.equivPi A
  let ea : A ≃ₐ[K] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal :=
    { er with
      commutes' := fun c => by
        funext M
        change Ideal.Quotient.mk M.asIdeal (algebraMap K A c) = algebraMap K (A ⧸ M.asIdeal) c
        rfl }
  have hcomp : ∀ M : MaximalSpectrum A, Nonempty ((A ⧸ M.asIdeal) ≃ₐ[K] K) := fun M => by
    have : M.asIdeal.IsMaximal := M.isMaximal
    let _ : Field (A ⧸ M.asIdeal) := Ideal.Quotient.field M.asIdeal
    have : M.asIdeal.IsPrime := M.isMaximal.isPrime
    exact ⟨algEquivOfSepClosed K (A ⧸ M.asIdeal)⟩
  let eM : ∀ M : MaximalSpectrum A, (A ⧸ M.asIdeal) ≃ₐ[K] K := fun M => (hcomp M).some
  have : Finite (MaximalSpectrum A) := inferInstance
  cases nonempty_fintype (MaximalSpectrum A)
  let m := Fintype.card (MaximalSpectrum A)
  let idx : ULift.{u} (Fin m) ≃ MaximalSpectrum A :=
    Equiv.ulift.trans (Fintype.equivFin (MaximalSpectrum A)).symm
  refine ⟨m, ⟨?_⟩⟩
  exact
    { toFun := fun a i => eM (idx i) (ea a (idx i))
      invFun := fun g => ea.symm (fun M => (eM M).symm (g (idx.symm M)))
      left_inv := fun a => by
        dsimp only
        have : (fun M => (eM M).symm (eM (idx (idx.symm M)) (ea a (idx (idx.symm M))))) = ea a := by
          funext M
          rw [idx.apply_symm_apply, AlgEquiv.symm_apply_apply]
        rw [this, ea.symm_apply_apply]
      right_inv := fun g => by
        funext i
        simp
      map_mul' := fun a b => by funext i; simp
      map_add' := fun a b => by funext i; simp
      commutes' := fun c => by funext i; simp [Pi.algebraMap_apply] }

/-- Topological invariance for square-zero thickening of a separably closed field: if `J ^ 2 = ⊥`
and `C ⧸ J ≃+* K` with `K` a separably closed field, then every étale `C`-algebra `D` is
`C`-isomorphic to `ULift (Fin m) → C` for some `m : ℕ`. -/
lemma etale_sqZero_equiv_pi {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] [IsSepClosed K] (eK : C ⧸ J ≃+* K)
    (D : Type u) [CommRing D] [Algebra C D] [Algebra.Etale C D] :
    ∃ m : ℕ, Nonempty (D ≃ₐ[C] (ULift.{u} (Fin m) → C)) := by
  let πK : C →+* K := eK.toRingHom.comp (Ideal.Quotient.mk J)
  let _ : Algebra C K := πK.toAlgebra
  have hπK_surj : Function.Surjective πK :=
    eK.surjective.comp Ideal.Quotient.mk_surjective
  have hπK_ker : ∀ c : C, πK c = 0 ↔ c ∈ J := fun c => by
    change eK (Ideal.Quotient.mk J c) = 0 ↔ c ∈ J
    rw [map_eq_zero_iff eK eK.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨m, ⟨e₀⟩⟩ := etale_field_equiv_pi K (K ⊗[C] D)
  let P := ULift.{u} (Fin m) → C
  let ID : Ideal D := J.map (algebraMap C D)
  have hID : ID ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  let IP : Ideal P :=
    { carrier := {g : P | ∀ i, g i ∈ J}
      add_mem' := fun ha hb i => J.add_mem (ha i) (hb i)
      zero_mem' := fun _ => J.zero_mem
      smul_mem' := fun r g hg i => J.mul_mem_left (r i) (hg i) }
  have hIP : IP ^ 2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [pow_two] at hf
    refine Submodule.smul_induction_on hf (fun a ha b hb => ?_)
      (fun x y hx hy => by rw [hx, hy, add_zero])
    funext i
    change a i * b i = 0
    have hm : a i * b i ∈ J ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul (ha i) (hb i)
    rwa [hJ, Ideal.mem_bot] at hm
  let qP : P →ₐ[C] (ULift.{u} (Fin m) → K) :=
    { toFun := fun g i => πK (g i)
      map_one' := by funext i; exact map_one πK
      map_mul' := fun a b => by funext i; exact map_mul πK _ _
      map_zero' := by funext i; exact map_zero πK
      map_add' := fun a b => by funext i; exact map_add πK _ _
      commutes' := fun c => rfl }
  have hqP_surj : Function.Surjective qP := fun h =>
    ⟨fun i => (hπK_surj (h i)).choose, funext fun i => (hπK_surj (h i)).choose_spec⟩
  have hqP_ker : RingHom.ker qP.toRingHom = IP := by
    ext g
    rw [RingHom.mem_ker, funext_iff]
    exact forall_congr' fun i => hπK_ker (g i)
  let eP : (P ⧸ IP) ≃ₐ[C] (ULift.{u} (Fin m) → K) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ IP qP (fun g hg => RingHom.mem_ker.mp (hqP_ker.symm ▸ hg)))
      ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        rw [← hqP_ker, RingHom.mem_ker, map_sub, sub_eq_zero]
        exact hxy,
       fun h => by
        obtain ⟨g, rfl⟩ := hqP_surj h
        exact ⟨Ideal.Quotient.mk IP g, rfl⟩⟩
  let qD : D →ₐ[C] K ⊗[C] D := Algebra.TensorProduct.includeRight
  let kToDq : C ⧸ J →+* D ⧸ ID :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk ID).comp (algebraMap C D))
      (fun c hc => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hc))
  let toDquot : K ⊗[C] D →ₐ[C] D ⧸ ID :=
    Algebra.TensorProduct.lift
      ⟨kToDq.comp eK.symm.toRingHom,
       fun c => by
        change kToDq (eK.symm (eK (Ideal.Quotient.mk J c))) =
          Ideal.Quotient.mk ID (algebraMap C D c)
        rw [eK.symm_apply_apply]
        rfl⟩
      (Ideal.Quotient.mkₐ C ID)
      (fun _ _ => mul_comm _ _)
  let fromDquot : (D ⧸ ID) →ₐ[C] K ⊗[C] D :=
    Ideal.Quotient.liftₐ ID qD (fun d hd => by
      change (1 : K) ⊗ₜ[C] d = 0
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [TensorProduct.tmul_add, hx, hy, add_zero])
        (fun r x _ hx => by
          change (1 : K) ⊗ₜ[C] (r * x) = 0
          have : (1 : K) ⊗ₜ[C] (r * x) = ((1 : K) ⊗ₜ[C] r) * ((1 : K) ⊗ₜ[C] x) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [this, hx, mul_zero]) hd
      rintro _ ⟨c, hc, rfl⟩
      have : (1 : K) ⊗ₜ[C] algebraMap C D c = (πK c) ⊗ₜ[C] (1 : D) := by
        have h1 : algebraMap C D c = c • (1 : D) := by rw [Algebra.smul_def, mul_one]
        rw [h1, ← TensorProduct.smul_tmul]
        change (πK c * 1) ⊗ₜ[C] (1 : D) = (πK c) ⊗ₜ[C] (1 : D)
        rw [mul_one]
      rw [this, (hπK_ker c).mpr hc, TensorProduct.zero_tmul])
  let eD : (D ⧸ ID) ≃ₐ[C] K ⊗[C] D :=
    AlgEquiv.ofAlgHom fromDquot toDquot
      (AlgHom.ext fun z => by
        refine TensorProduct.induction_on z (by simp) (fun a d => ?_)
          (fun x y hx hy => by simp [map_add, hx, hy])
        obtain ⟨c, rfl⟩ := hπK_surj a
        have hcd : πK c ⊗ₜ[C] d = (1 : K) ⊗ₜ[C] (algebraMap C D c * d) := by
          rw [← Algebra.smul_def, ← TensorProduct.smul_tmul]
          change πK c ⊗ₜ[C] d = (πK c * 1) ⊗ₜ[C] d
          rw [mul_one]
        rw [hcd]
        change fromDquot (toDquot ((1 : K) ⊗ₜ[C] (algebraMap C D c * d))) = _
        have ht : toDquot ((1 : K) ⊗ₜ[C] (algebraMap C D c * d)) =
            Ideal.Quotient.mk ID (algebraMap C D c * d) := by
          change kToDq (eK.symm 1) *
            Ideal.Quotient.mk ID (algebraMap C D c * d) = _
          rw [map_one, map_one, one_mul]
        rw [ht]
        rfl)
      (AlgHom.ext fun x => by
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
        change toDquot ((1 : K) ⊗ₜ[C] d) = Ideal.Quotient.mk ID d
        change kToDq (eK.symm 1) * Ideal.Quotient.mk ID d = Ideal.Quotient.mk ID d
        rw [map_one, map_one, one_mul])
  let e₀C : K ⊗[C] D ≃ₐ[C] (ULift.{u} (Fin m) → K) :=
    { e₀.toRingEquiv with
      commutes' := fun c => e₀.commutes (algebraMap C K c) }
  let mkD : D →ₐ[C] D ⧸ ID := Ideal.Quotient.mkₐ C ID
  let mkP : P →ₐ[C] P ⧸ IP := Ideal.Quotient.mkₐ C IP
  have hbijP := Algebra.FormallyEtale.comp_bijective (R := C) (A := P) ID hID
  have hbijD := Algebra.FormallyEtale.comp_bijective (R := C) (A := D) IP hIP
  let α₀ : P →ₐ[C] D ⧸ ID := eD.symm.toAlgHom.comp (e₀C.symm.toAlgHom.comp qP)
  let β₀ : D →ₐ[C] P ⧸ IP := eP.symm.toAlgHom.comp (e₀C.toAlgHom.comp qD)
  obtain ⟨α, hα⟩ := hbijP.2 α₀
  obtain ⟨β, hβ⟩ := hbijD.2 β₀
  have hmkP_eq : ∀ g : P, eP (mkP g) = qP g := fun _ => rfl
  have hmkD_eq : ∀ d : D, eD (mkD d) = qD d := fun _ => rfl
  have hαβ : α.comp β = AlgHom.id C D := by
    apply (Algebra.FormallyEtale.comp_bijective (R := C) (A := D) ID hID).1
    ext d
    change mkD (α (β d)) = mkD d
    have h1 : mkD (α (β d)) = α₀ (β d) := AlgHom.congr_fun hα (β d)
    have h2 : mkP (β d) = β₀ d := AlgHom.congr_fun hβ d
    rw [h1]
    apply eD.injective
    change eD (eD.symm (e₀C.symm (qP (β d)))) = eD (mkD d)
    rw [eD.apply_symm_apply, ← hmkP_eq, h2]
    change e₀C.symm (eP (eP.symm (e₀C (qD d)))) = qD d
    rw [eP.apply_symm_apply, e₀C.symm_apply_apply]
  have hβα : β.comp α = AlgHom.id C P := by
    apply (Algebra.FormallyEtale.comp_bijective (R := C) (A := P) IP hIP).1
    ext g
    change mkP (β (α g)) = mkP g
    have h1 : mkP (β (α g)) = β₀ (α g) := AlgHom.congr_fun hβ (α g)
    have h2 : mkD (α g) = α₀ g := AlgHom.congr_fun hα g
    rw [h1]
    apply eP.injective
    change eP (eP.symm (e₀C (qD (α g)))) = eP (mkP g)
    rw [eP.apply_symm_apply, ← hmkD_eq, h2]
    change e₀C (eD (eD.symm (e₀C.symm (qP g)))) = qP g
    rw [eD.apply_symm_apply, e₀C.apply_symm_apply]
  exact ⟨m, ⟨AlgEquiv.ofAlgHom β α hβα hαβ⟩⟩

/-- Every `C`-algebra hom `(ULift (Fin m) → C) →ₐ[C] C` for local `C` (here `J ^ 2 = ⊥` and
`C ⧸ J` a field) is evaluation at a unique index `i`. -/
lemma pi_algHom_equiv {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] (eK : C ⧸ J ≃+* K) (m : ℕ) :
    Function.Bijective
      (fun i : ULift.{u} (Fin m) => Pi.evalAlgHom C (fun _ : ULift.{u} (Fin m) => C) i) := by
  let πK : C →+* K := eK.toRingHom.comp (Ideal.Quotient.mk J)
  have h10 : (1 : C) ≠ 0 := fun h =>
    one_ne_zero ((map_one πK).symm.trans ((congr_arg πK h).trans (map_zero πK)))
  classical
  let delta : ULift.{u} (Fin m) → (ULift.{u} (Fin m) → C) :=
    fun i j => if j = i then 1 else 0
  refine ⟨fun i j hij => ?_, fun φ => ?_⟩
  · by_contra hne
    have h := AlgHom.congr_fun hij (delta i)
    change delta i i = delta i j at h
    simp only [delta, if_pos rfl, if_neg (Ne.symm hne)] at h
    exact h10 h
  · have hsum : ∑ i : ULift.{u} (Fin m), πK (φ (delta i)) = 1 := by
      rw [← map_sum, ← map_sum]
      have : ∑ i : ULift.{u} (Fin m), delta i = 1 := by
        funext j
        simp [delta]
      rw [this, map_one, map_one]
    obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (ULift.{u} (Fin m))),
        πK (φ (delta i)) ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      rw [Finset.sum_eq_zero hall] at hsum
      exact zero_ne_one hsum
    have hne_zero : ∀ j : ULift.{u} (Fin m), j ≠ i → φ (delta j) = 0 := fun j hji => by
      have hmul : delta i * delta j = 0 := by
        funext r
        by_cases hr : r = i
        · subst hr; simp [delta, hji.symm]
        · simp [delta, hr]
      have h0 : φ (delta i) * φ (delta j) = 0 := by rw [← map_mul, hmul, map_zero]
      have hK : πK (φ (delta j)) = 0 :=
        (mul_eq_zero.mp ((map_mul πK _ _).symm.trans ((congr_arg πK h0).trans (map_zero πK)))).resolve_left hi
      have hmem : φ (delta i) - 1 ∈ J := by
        have hidem : delta i * delta i = delta i := by
          funext r; by_cases hr : r = i <;> simp [delta, hr]
        have hK1 : πK (φ (delta i)) * (πK (φ (delta i)) - 1) = 0 := by
          rw [mul_sub, mul_one, ← map_mul, ← map_mul, hidem, sub_self]
        have hsub0 : πK (φ (delta i) - 1) = 0 := by
          rw [map_sub, map_one]
          exact (mul_eq_zero.mp hK1).resolve_left hi
        have hq : eK (Ideal.Quotient.mk J (φ (delta i) - 1)) = eK 0 :=
          hsub0.trans (map_zero eK).symm
        exact Ideal.Quotient.eq_zero_iff_mem.mp (eK.injective hq)
      have hu : IsUnit (φ (delta i)) := by
        let t := 1 - φ (delta i)
        have ht : t ∈ J := by simpa [t] using J.neg_mem hmem
        have ht2 : t ^ 2 = 0 := by
          have hmem2 : t ^ 2 ∈ J ^ 2 := by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul ht ht
          rwa [hJ, Ideal.mem_bot] at hmem2
        refine IsUnit.of_mul_eq_one (1 + t) ?_
        have : φ (delta i) * (1 + t) = 1 - t ^ 2 := by simp only [t]; ring
        rw [this, ht2, sub_zero]
      exact hu.mul_left_cancel (h0.trans (mul_zero _).symm)
    refine ⟨i, AlgHom.ext fun g => ?_⟩
    have hg : g = ∑ j : ULift.{u} (Fin m), algebraMap C _ (g j) * delta j := by
      funext r
      simp [delta, Pi.algebraMap_apply]
    have h1 : φ (delta i) = 1 := by
      have hone : (1 : ULift.{u} (Fin m) → C) = ∑ j : ULift.{u} (Fin m), delta j := by
        funext r; simp [delta]
      have := congr_arg φ hone
      rw [map_one, map_sum, Finset.sum_eq_single i (fun j _ hj => hne_zero j hj)
        (fun h => (h (Finset.mem_univ i)).elim)] at this
      exact this.symm
    have hlhs := congr_arg φ hg
    rw [map_sum, Finset.sum_eq_single i
      (fun j _ hj => by rw [map_mul, hne_zero j hj, mul_zero])
      (fun h => (h (Finset.mem_univ i)).elim),
      map_mul, AlgHom.commutes, h1, mul_one] at hlhs
    exact hlhs.symm

/-- For `Y ≅ Spec C` with `J ^ 2 = ⊥` and `C ⧸ J ≃+* K` separably closed:
(1) `Y` is nonempty and every covering sieve of `T = etaleTopObj Y` is `⊤`.
(2) For every sheaf `F` on `Y_ét` and every `U ∈ Y.AffineEtale`, the evaluation map
`F(U) → ((T ⟶ U) → F(T))` is bijective. -/
lemma sqZero_isMaximal {C : Type u} [CommRing C] {J : Ideal C}
    {K : Type u} [Field K] (eK : C ⧸ J ≃+* K) : J.IsMaximal :=
  Ideal.Quotient.maximal_of_isField J (eK.toMulEquiv.isField (Field.toIsField K))

lemma unique_prime_of_sqZero {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] (eK : C ⧸ J ≃+* K) (P : PrimeSpectrum C) :
    P.asIdeal = J := by
  have hJm : J.IsMaximal := sqZero_isMaximal eK
  have hle : J ≤ P.asIdeal := fun c hc =>
    P.isPrime.mem_of_pow_mem 2 (by
      have : c ^ 2 = 0 := by
        have hm2 : c ^ 2 ∈ J ^ 2 := by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hc hc
        rwa [hJ, Ideal.mem_bot] at hm2
      rw [this]; exact P.asIdeal.zero_mem)
  exact (hJm.eq_of_le P.isPrime.ne_top hle).symm

lemma top_mem_of_covering_etaleTop {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] [IsSepClosed K] (eK : C ⧸ J ≃+* K)
    {Y : Scheme.{u}} (hY : Y ≅ Spec (.of C))
    (S : Sieve (etaleTopObj Y)) (hS : S ∈ Y.smallEtaleTopology (etaleTopObj Y)) :
    S = ⊤ := by
  rw [← Sieve.id_mem_iff_eq_top]
  have hJp : J.IsPrime := (sqZero_isMaximal eK).isPrime
  let y₀ : Y := hY.inv ⟨J, hJp⟩
  let Idx := { p : Σ W : Y.Etale, (W ⟶ etaleTopObj Y) // S.arrows p.2 }
  have hSeq : S = Sieve.ofArrows (fun q : Idx => q.1.1) (fun q => q.1.2) := by
    ext W g
    constructor
    · intro hg
      exact ⟨W, 𝟙 W, g, Presieve.ofArrows.mk (⟨⟨W, g⟩, hg⟩ : Idx), (Category.id_comp g).symm⟩
    · rintro ⟨Z, a, b, hb, rfl⟩
      induction hb with
      | mk q => exact S.downward_closed q.2 a
  have hU : (⋃ q : Idx, Set.range (q.1.2).left) = Set.univ :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun q : Idx => q.1.2)).mp (hSeq ▸ hS)
  have hy₀ : (y₀ : (etaleTopObj Y).left) ∈ ⋃ q : Idx, Set.range (q.1.2).left :=
    hU.symm ▸ Set.mem_univ (y₀ : (etaleTopObj Y).left)
  rcases Set.mem_iUnion.mp hy₀ with ⟨q, hq⟩
  rcases hq with ⟨z, _⟩
  let W : Y.Etale := q.1.1
  let fW : W ⟶ etaleTopObj Y := q.1.2
  have hfS : S.arrows fW := q.2
  have hfw : fW.left = W.hom :=
    (Category.comp_id fW.left).symm.trans (MorphismProperty.Over.w fW)
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hVz, _⟩ :=
    W.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have : IsAffineOpen V := hVaff
  let D : CommRingCat.{u} := Γ(W.left, V)
  let gV : Spec D ⟶ W.left := hVaff.fromSpec
  have : IsOpenImmersion gV := IsOpenImmersion.comp hVaff.isoSpec.inv (Scheme.Opens.ι V)
  have : Etale W.hom := W.prop
  have : Etale hY.hom := inferInstance
  have hEt_fWY : Etale (fW.left ≫ hY.hom) := hfw.symm ▸ (inferInstance : Etale (W.hom ≫ hY.hom))
  have : Etale (gV ≫ fW.left ≫ hY.hom) := by
    have : Etale (fW.left ≫ hY.hom) := hEt_fWY
    exact inferInstance
  have hSpec : Nonempty (Spec D) := ⟨hVaff.isoSpec.hom ⟨z, hVz⟩⟩
  let φ : CommRingCat.of C ⟶ D :=
    (Scheme.Spec.preimage (gV ≫ fW.left ≫ hY.hom)).unop
  have hφ : Spec.map φ = gV ≫ fW.left ≫ hY.hom :=
    Scheme.Spec.map_preimage (gV ≫ fW.left ≫ hY.hom)
  have : Etale (Spec.map φ) := hφ.symm ▸ (inferInstance : Etale (gV ≫ fW.left ≫ hY.hom))
  let _ : Algebra C D := φ.hom.toAlgebra
  have : Algebra.Etale C D :=
    RingHom.etale_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ‹Etale (Spec.map φ)›)
  obtain ⟨m, ⟨eD⟩⟩ := etale_sqZero_equiv_pi hJ eK D
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    have : Subsingleton D := eD.toEquiv.subsingleton
    obtain ⟨p⟩ := hSpec
    exact p.isPrime.ne_top (Subsingleton.elim _ _)
  let ev0 : D →ₐ[C] C := (Pi.evalAlgHom C (fun _ => C) ⟨⟨0, hm⟩⟩).comp eD.toAlgHom
  let s : Y ⟶ Spec D := hY.hom ≫ Spec.map (CommRingCat.ofHom ev0.toRingHom)
  have hs : (s ≫ gV) ≫ fW.left = 𝟙 Y := by
    have hcomp : φ ≫ CommRingCat.ofHom ev0.toRingHom = 𝟙 (CommRingCat.of C) := by
      ext c; exact ev0.commutes c
    have h1 : Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ (gV ≫ fW.left ≫ hY.hom) = 𝟙 _ := by
      rw [← hφ, ← Spec.map_comp, hcomp, Spec.map_id]
    have h2 : Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ gV ≫ fW.left = hY.inv := by
      apply (cancel_mono hY.hom).mp
      have ha1 : (Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ gV ≫ fW.left) ≫ hY.hom =
          Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ (gV ≫ fW.left ≫ hY.hom) :=
        (Category.assoc _ _ hY.hom).trans
          (congr_arg (Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ ·) (Category.assoc gV fW.left hY.hom))
      exact (ha1.trans h1).trans hY.inv_hom_id.symm
    have ha2 : (s ≫ gV) ≫ fW.left =
        hY.hom ≫ (Spec.map (CommRingCat.ofHom ev0.toRingHom) ≫ gV ≫ fW.left) :=
      (Category.assoc s gV fW.left).trans (Category.assoc hY.hom _ (gV ≫ fW.left))
    exact (ha2.trans (congr_arg (hY.hom ≫ ·) h2)).trans hY.hom_inv_id
  let bEt : etaleTopObj Y ⟶ W :=
    MorphismProperty.Over.homMk (s ≫ gV) (hfw ▸ hs)
  have hbf : bEt ≫ fW = 𝟙 (etaleTopObj Y) := MorphismProperty.Over.Hom.ext hs
  exact hbf ▸ S.downward_closed hfS bEt

/-- For an affine étale `U : Y.Etale` (`U.left = Spec D`) over `Y ≅ Spec C` (with `J ^ 2 = ⊥` and
`C ⧸ J ≃+* K` separably closed), the family of all `h : etaleTopObj Y ⟶ U` is finite, constitutes
an étale covering of `U`, and satisfies:
- each `h.left` is a monomorphism, and
- for `h₁ ≠ h₂`, `pullback h₁.left h₂.left` is empty.
Consequently, for every sheaf `F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}`, evaluation
`F(U) → ((etaleTopObj Y ⟶ U) → F(T))` is bijective. -/
lemma empty_of_covering_subsingleton {Y : Scheme.{u}}
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (W : Y.Etale) [IsEmpty W.left] :
    Subsingleton (F.obj.obj (op W)) := by
  have hbot : (⊥ : Sieve W) ∈ Y.smallEtaleTopology W := by
    have hcov0 : Sieve.ofArrows (fun _ : PEmpty.{u + 1} => W) (fun i => PEmpty.elim i) ∈
        Y.smallEtaleTopology W := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact Set.eq_univ_of_forall fun w => (IsEmpty.false w).elim
    refine Y.smallEtaleTopology.superset_covering ?_ hcov0
    intro Z g hg; rcases hg with ⟨_, _, _, ⟨i⟩, _⟩; exact PEmpty.elim i
  have hshF : Presieve.IsSheaf Y.smallEtaleTopology (F.obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type Y.smallEtaleTopology _).mp
      (Presheaf.isSheaf_comp_of_isSheaf Y.smallEtaleTopology F.obj
        (forget AddCommGrpCat.{u}) F.property)
  have hsh : Presieve.IsSheafFor (F.obj ⋙ forget AddCommGrpCat.{u}) ((⊥ : Sieve W) : Presieve W) :=
    hshF _ hbot
  refine Subsingleton.intro fun s₁ s₂ => ?_
  exact hsh.isSeparatedFor.ext (fun _ _ hf => False.elim hf)

lemma affineEtale_sections_bijective {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] [IsSepClosed K] (eK : C ⧸ J ≃+* K)
    {Y : Scheme.{u}} (hY : Y ≅ Spec (.of C))
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (U : Y.AffineEtale) :
    Function.Bijective
      (fun (s : F.obj.obj (op ((Scheme.AffineEtale.Spec Y).obj U)))
        (h : etaleTopObj Y ⟶ (Scheme.AffineEtale.Spec Y).obj U) =>
          F.obj.map h.op s) := by
  let Uet : Y.Etale := (Scheme.AffineEtale.Spec Y).obj U
  let D : CommRingCat.{u} := U.left.unop
  have hUleft : Uet.left = Spec D := rfl
  let φ : CommRingCat.of C ⟶ D := (Scheme.Spec.preimage (Uet.hom ≫ hY.hom)).unop
  have hφ : Spec.map φ = Uet.hom ≫ hY.hom := Scheme.Spec.map_preimage (Uet.hom ≫ hY.hom)
  have : Etale Uet.hom := Uet.prop
  have : Etale hY.hom := inferInstance
  have : Etale (Uet.hom ≫ hY.hom) := inferInstance
  have : Etale (Spec.map φ) := by rw [hφ]; assumption
  let _ : Algebra C D := φ.hom.toAlgebra
  have : Algebra.Etale C D := by
    have hre : RingHom.Etale (algebraMap C D) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mp ‹Etale (Spec.map φ)›
    exact RingHom.etale_algebraMap.mp hre
  obtain ⟨m, ⟨eD⟩⟩ := etale_sqZero_equiv_pi hJ eK D
  let idx := ULift.{u} (Fin m)
  let P := idx → C
  let evAlg : idx → (D →ₐ[C] C) := fun i => (Pi.evalAlgHom C (fun _ => C) i).comp eD.toAlgHom
  have hev_bij : Function.Bijective evAlg := by
    have hcomp_bij : Function.Bijective
        (fun ψ : (idx → C) →ₐ[C] C => ψ.comp eD.toAlgHom) :=
      ⟨fun a b h => AlgHom.ext fun g => by
          have := AlgHom.congr_fun h (eD.symm g)
          simpa using this,
       fun ψ => ⟨ψ.comp eD.symm.toAlgHom, AlgHom.ext fun d =>
          congr_arg ψ (eD.symm_apply_apply d)⟩⟩
    exact hcomp_bij.comp (pi_algHom_equiv hJ eK m)
  let morOf : idx → (etaleTopObj Y ⟶ Uet) := fun i =>
    MorphismProperty.Over.homMk
      (hY.hom ≫ Spec.map (CommRingCat.ofHom (evAlg i).toRingHom))
      (by
        have hcomp : φ ≫ CommRingCat.ofHom (evAlg i).toRingHom = 𝟙 (CommRingCat.of C) := by
          ext c; exact (evAlg i).commutes c
        have h1 : Spec.map (CommRingCat.ofHom (evAlg i).toRingHom) ≫ Spec.map φ = 𝟙 _ := by
          rw [← Spec.map_comp, hcomp, Spec.map_id]
        rw [hφ] at h1
        have h2 : Spec.map (CommRingCat.ofHom (evAlg i).toRingHom) ≫ Uet.hom = hY.inv := by
          apply (cancel_mono hY.hom).mp
          exact (Category.assoc _ _ _).trans (h1.trans hY.inv_hom_id.symm)
        exact (Category.assoc hY.hom _ Uet.hom).trans ((congr_arg (hY.hom ≫ ·) h2).trans hY.hom_inv_id))
  have hmor_bij : Function.Bijective morOf := by
    refine ⟨fun i j hij => ?_, fun h => ?_⟩
    · have hl : hY.hom ≫ Spec.map (CommRingCat.ofHom (evAlg i).toRingHom) =
          hY.hom ≫ Spec.map (CommRingCat.ofHom (evAlg j).toRingHom) :=
        congr_arg (fun m : etaleTopObj Y ⟶ Uet => m.left) hij
      have hsp := (cancel_epi hY.hom).mp hl
      have hrh : CommRingCat.ofHom (evAlg i).toRingHom = CommRingCat.ofHom (evAlg j).toRingHom :=
        Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp)
      refine hev_bij.1 (AlgHom.ext fun d => ?_)
      exact ConcreteCategory.congr_hom hrh d
    · let ψr : D ⟶ CommRingCat.of C := (Scheme.Spec.preimage (hY.inv ≫ h.left)).unop
      have hψr : Spec.map ψr = hY.inv ≫ h.left := Scheme.Spec.map_preimage _
      have hcomm : φ ≫ ψr = 𝟙 (CommRingCat.of C) := by
        apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
        change Spec.map (φ ≫ ψr) = Spec.map (𝟙 (CommRingCat.of C))
        rw [Spec.map_comp, hψr, hφ, Spec.map_id]
        calc hY.inv ≫ (h.left ≫ Uet.hom) ≫ hY.hom
            = hY.inv ≫ 𝟙 Y ≫ hY.hom := by
              have hw : h.left ≫ Uet.hom = 𝟙 Y := MorphismProperty.Over.w h
              exact congr_arg (fun f => hY.inv ≫ f ≫ hY.hom) hw
          _ = 𝟙 _ := by rw [Category.id_comp, hY.inv_hom_id]
      let ψ : D →ₐ[C] C := ⟨ψr.hom, fun c => ConcreteCategory.congr_hom hcomm c⟩
      obtain ⟨i, hi⟩ := hev_bij.2 ψ
      refine ⟨i, MorphismProperty.Over.Hom.ext ?_⟩
      change hY.hom ≫ Spec.map (CommRingCat.ofHom (evAlg i).toRingHom) = h.left
      have heq : CommRingCat.ofHom (evAlg i).toRingHom = ψr := by
        ext d; exact AlgHom.congr_fun hi d
      exact ((congr_arg (fun f => hY.hom ≫ Spec.map f) heq).trans
        (congr_arg (hY.hom ≫ ·) hψr)).trans
        (((Category.assoc hY.hom hY.inv h.left).symm.trans
          (congr_arg (· ≫ h.left) hY.hom_inv_id)).trans (Category.id_comp h.left))
  have hev_surj : ∀ i : idx, Function.Surjective (evAlg i) := fun i c =>
    ⟨eD.symm (fun _ => c), by simp [evAlg]⟩
  have hmono : ∀ i : idx, Mono (morOf i).left := fun i => by
    change Mono (hY.hom ≫ Spec.map (CommRingCat.ofHom (evAlg i).toRingHom))
    have hpi : Epi (CommRingCat.ofHom (evAlg i).toRingHom) :=
      ConcreteCategory.epi_of_surjective _ (hev_surj i)
    have hms : Mono (Spec.map (CommRingCat.ofHom (evAlg i).toRingHom)) := by
      refine ⟨fun g₁ g₂ hg => ?_⟩
      have hopen : IsClosedImmersion (Spec.map (CommRingCat.ofHom (evAlg i).toRingHom)) :=
        IsClosedImmersion.spec_of_surjective _ (hev_surj i)
      exact (cancel_mono (Spec.map (CommRingCat.ofHom (evAlg i).toRingHom))).mp hg
    exact mono_comp _ _
  have hdisj : ∀ i j : idx, i ≠ j →
      ∀ (W : Y.Etale) (g₁ g₂ : W ⟶ etaleTopObj Y),
        g₁ ≫ morOf i = g₂ ≫ morOf j → IsEmpty W.left := by
    intro i j hij W g₁ g₂ hgg
    classical
    let d : D := eD.symm (fun r => if r = i then 1 else 0)
    have hdi : evAlg i d = 1 := by simp [evAlg, d]
    have hdj : evAlg j d = 0 := by simp [evAlg, d, hij.symm]
    have hl : g₁.left ≫ hY.hom ≫ Spec.map (CommRingCat.ofHom (evAlg i).toRingHom) =
        g₂.left ≫ hY.hom ≫ Spec.map (CommRingCat.ofHom (evAlg j).toRingHom) :=
      congr_arg (fun m : W ⟶ Uet => m.left) hgg
    refine ⟨fun w => ?_⟩
    obtain ⟨_, ⟨V, hVaff, rfl⟩, hVw, _⟩ :=
      W.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
    let B : CommRingCat.{u} := Γ(W.left, V)
    have hBne : Nonempty (Spec B) := ⟨hVaff.isoSpec.hom ⟨w, hVw⟩⟩
    let α₁ : CommRingCat.of C ⟶ B := (Scheme.Spec.preimage (hVaff.fromSpec ≫ g₁.left ≫ hY.hom)).unop
    let α₂ : CommRingCat.of C ⟶ B := (Scheme.Spec.preimage (hVaff.fromSpec ≫ g₂.left ≫ hY.hom)).unop
    have hcomp_eq : CommRingCat.ofHom (evAlg i).toRingHom ≫ α₁ =
        CommRingCat.ofHom (evAlg j).toRingHom ≫ α₂ := by
      apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
      change Spec.map (CommRingCat.ofHom (evAlg i).toRingHom ≫ α₁) =
        Spec.map (CommRingCat.ofHom (evAlg j).toRingHom ≫ α₂)
      have hα₁ : Spec.map α₁ = hVaff.fromSpec ≫ g₁.left ≫ hY.hom := Scheme.Spec.map_preimage _
      have hα₂ : Spec.map α₂ = hVaff.fromSpec ≫ g₂.left ≫ hY.hom := Scheme.Spec.map_preimage _
      rw [Spec.map_comp, Spec.map_comp, hα₁, hα₂]
      have hl' := congr_arg (hVaff.fromSpec ≫ ·) hl
      simp only [Category.assoc] at hl' ⊢; exact hl'
    have hd10 := ConcreteCategory.congr_hom hcomp_eq d
    change α₁.hom (evAlg i d) = α₂.hom (evAlg j d) at hd10
    rw [hdi, hdj, map_one, map_zero] at hd10
    obtain ⟨q⟩ := hBne
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ q.asIdeal.zero_mem
      (hd10 ▸ isUnit_one))
  let R : Presieve Uet := Presieve.ofArrows (fun _ : idx => etaleTopObj Y) morOf
  have hcov : Sieve.ofArrows (fun _ : idx => etaleTopObj Y) morOf ∈
      Y.smallEtaleTopology Uet := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun u => ?_
    have hsurj : ∃ (i : idx) (y : Y), (morOf i).left y = u := by
      have hJp : J.IsPrime := (sqZero_isMaximal eK).isPrime
      let p : PrimeSpectrum D := u
      let pP : PrimeSpectrum P := PrimeSpectrum.comap eD.symm.toRingHom p
      classical
      let delta : idx → P := fun i r => if r = i then 1 else 0
      have hsum : ∑ i : idx, delta i = 1 := by
        funext r; rw [Finset.sum_apply, Pi.one_apply]
        change (∑ i : idx, if r = i then (1 : C) else 0) = 1
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ r)]
      obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset idx), delta i ∉ pP.asIdeal := by
        by_contra hall
        simp only [not_exists, not_and, not_not] at hall
        have h1 : (1 : P) ∈ pP.asIdeal := hsum ▸ Submodule.sum_mem pP.asIdeal hall
        exact pP.isPrime.ne_top (pP.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)
      have hqi : (PrimeSpectrum.comap (Pi.evalRingHom (fun _ : idx => C) i) ⟨J, hJp⟩).asIdeal = pP.asIdeal := by
        have hinc : ∀ g : P, g i ∈ J → g ∈ pP.asIdeal := fun g hgi => by
          have hdec : g * delta i = algebraMap C P (g i) * delta i := by
            funext r
            change g r * (if r = i then 1 else 0) = g i * (if r = i then 1 else 0)
            by_cases hr : r = i
            · subst hr; rfl
            · simp [hr]
          have hsq : (g * delta i) ^ 2 = 0 := by
            rw [hdec, mul_pow, ← map_pow]
            have : (g i) ^ 2 = 0 := by
              have hm2 : (g i) ^ 2 ∈ J ^ 2 := by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hgi hgi
              rwa [hJ, Ideal.mem_bot] at hm2
            rw [this, map_zero, zero_mul]
          have hmem : g * delta i ∈ pP.asIdeal :=
            pP.isPrime.mem_of_pow_mem 2 (hsq ▸ pP.asIdeal.zero_mem)
          exact (pP.isPrime.mem_or_mem hmem).resolve_right hi
        let qC : PrimeSpectrum C :=
          ⟨Ideal.comap (algebraMap C P) pP.asIdeal, inferInstance⟩
        have hqC : qC.asIdeal = J := unique_prime_of_sqZero hJ eK qC
        ext g
        refine ⟨fun hgi => hinc g hgi, fun hg => ?_⟩
        have hother : ∀ j : idx, j ≠ i → delta j ∈ pP.asIdeal := fun j hji => by
          have : delta j * delta i = 0 := by
            funext r
            change (if r = j then (1 : C) else 0) * (if r = i then 1 else 0) = 0
            by_cases hr : r = i
            · subst hr; simp [Ne.symm hji]
            · simp [hr]
          exact (pP.isPrime.mem_or_mem (this ▸ pP.asIdeal.zero_mem)).resolve_right hi
        have hgiP : algebraMap C P (g i) ∈ pP.asIdeal := by
          have : algebraMap C P (g i) =
              g * delta i + ∑ j ∈ Finset.univ.erase i, algebraMap C P (g i) * delta j := by
            funext r
            rw [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.algebraMap_apply]
            by_cases hr : r = i
            · subst hr
              rw [Finset.sum_eq_zero (fun j hj => by
                have hne : r ≠ j := (Finset.mem_erase.mp hj).1.symm
                change g r * (if r = j then (1 : C) else 0) = 0
                simp [hne])]
              simp [delta]
            · rw [Finset.sum_eq_single r
                (fun j _ hj => by
                  change g i * (if r = j then (1 : C) else 0) = 0
                  simp [Ne.symm hj])
                (fun h => (h (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)).elim)]
              change g i = g r * (if r = i then 1 else 0) + g i * (if r = r then 1 else 0)
              simp [hr]
          rw [this]
          exact pP.asIdeal.add_mem (pP.asIdeal.mul_mem_right _ hg)
            (Submodule.sum_mem _ fun j hj =>
              pP.asIdeal.mul_mem_left _ (hother j (Finset.mem_erase.mp hj).1))
        change g i ∈ J; rw [← hqC]; exact hgiP
      refine ⟨i, hY.inv ⟨J, hJp⟩, ?_⟩
      have heval : Spec.map (CommRingCat.ofHom (evAlg i).toRingHom) ⟨J, hJp⟩ = p := by
        apply PrimeSpectrum.ext; ext d
        have hmem := SetLike.ext_iff.mp hqi (eD d)
        change evAlg i d ∈ J ↔ d ∈ p.asIdeal
        have h1 : eD d i ∈ J ↔ eD.symm (eD d) ∈ p.asIdeal := hmem
        rw [eD.symm_apply_apply] at h1; exact h1
      change Spec.map (CommRingCat.ofHom (evAlg i).toRingHom) (hY.hom (hY.inv ⟨J, hJp⟩)) = u
      have hinv : hY.hom (hY.inv ⟨J, hJp⟩) = ⟨J, hJp⟩ := by
        change (hY.inv ≫ hY.hom) ⟨J, hJp⟩ = ⟨J, hJp⟩
        rw [hY.inv_hom_id]; rfl
      rw [hinv]
      exact heval
    obtain ⟨i, y, hy⟩ := hsurj
    exact Set.mem_iUnion.mpr ⟨i, ⟨y, hy⟩⟩
  have hshF : Presieve.IsSheaf Y.smallEtaleTopology (F.obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type Y.smallEtaleTopology _).mp
      (Presheaf.isSheaf_comp_of_isSheaf Y.smallEtaleTopology F.obj
        (forget AddCommGrpCat.{u}) F.property)
  have hsh : Presieve.IsSheafFor (F.obj ⋙ forget AddCommGrpCat.{u}) R :=
    (Presieve.isSheafFor_iff_generate R).mpr (hshF _ hcov)
  refine ⟨fun s₁ s₂ hs => hsh.isSeparatedFor.ext fun Z g hg => ?_, fun fam => ?_⟩
  · rcases hg with ⟨i⟩
    exact congr_fun hs (morOf i)
  · let x : R.FamilyOfElements (F.obj ⋙ forget AddCommGrpCat.{u}) := fun Z g hg =>
      have hex : ∃ i : idx, Z = etaleTopObj Y ∧ HEq g (morOf i) := by
        rcases hg with ⟨i⟩; exact ⟨i, rfl, HEq.rfl⟩
      (F.obj.map (eqToHom hex.choose_spec.1).op).hom (fam (morOf hex.choose))
    have hx_val : ∀ i : idx, x (morOf i) (Presieve.ofArrows.mk i) = fam (morOf i) := fun i => by
      have hex : ∃ j : idx, etaleTopObj Y = etaleTopObj Y ∧ HEq (morOf i) (morOf j) :=
        ⟨i, rfl, HEq.rfl⟩
      change (F.obj.map (eqToHom rfl).op).hom (fam (morOf hex.choose)) = fam (morOf i)
      have hj : morOf hex.choose = morOf i := (eq_of_heq hex.choose_spec.2).symm
      rw [hj, eqToHom_refl, op_id, F.obj.map_id]
      rfl
    have hx_comp : x.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      rcases hf₁ with ⟨i⟩
      rcases hf₂ with ⟨j⟩
      rw [hx_val i, hx_val j]
      by_cases hij : i = j
      · subst hij
        have hg : g₁ = g₂ := by
          apply MorphismProperty.Over.Hom.ext
          exact (cancel_mono (morOf i).left).mp (congr_arg (fun m : Z ⟶ Uet => m.left) hcomm)
        rw [hg]
      · have : IsEmpty Z.left := hdisj i j hij Z g₁ g₂ hcomm
        have : Subsingleton (F.obj.obj (op Z)) := empty_of_covering_subsingleton F Z
        exact Subsingleton.elim _ _
    let t := hsh.amalgamate x hx_comp
    refine ⟨t, funext fun h => ?_⟩
    obtain ⟨i, rfl⟩ := hmor_bij.2 h
    exact (hsh.valid_glue hx_comp (morOf i) (Presieve.ofArrows.mk i)).trans (hx_val i)

/-- Explicit constant-sections sheaf functor `A ↦ (U ↦ ((T ⟶ U) → A))` on `Y_ét`. -/
noncomputable def pointSectionsPresheaf (Y : Scheme.{u}) (A : AddCommGrpCat.{u}) :
    Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of ((etaleTopObj Y ⟶ U.unop) → A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s h => s (h ≫ f.unop)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := by ext s h; simp
  map_comp _ _ := by ext s h; simp [Category.assoc]

lemma pointSections_isSheaf {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] [IsSepClosed K] (eK : C ⧸ J ≃+* K)
    {Y : Scheme.{u}} (hY : Y ≅ Spec (.of C)) (A : AddCommGrpCat.{u}) :
    Presheaf.IsSheaf Y.smallEtaleTopology (pointSectionsPresheaf Y A) := by
  intro E U S hS x hx
  have hmem : ∀ h : etaleTopObj Y ⟶ U, S.arrows h := fun h => by
    have htop := top_mem_of_covering_etaleTop hJ eK hY (S.pullback h)
      (Y.smallEtaleTopology.pullback_stable h hS)
    have hid : (S.pullback h).arrows (𝟙 (etaleTopObj Y)) := by rw [htop]; trivial
    simpa [Sieve.pullback_apply] using hid
  let val : E ⟶ (pointSectionsPresheaf Y A).obj (op U) :=
    AddCommGrpCat.ofHom
      { toFun := fun e h => (x h (hmem h)).hom e (𝟙 (etaleTopObj Y))
        map_zero' := by funext h; exact congr_fun (map_zero (x h (hmem h)).hom) _
        map_add' := fun e₁ e₂ => by funext h; exact congr_fun (map_add (x h (hmem h)).hom e₁ e₂) _ }
  refine ⟨val, fun W g hg => ?_, fun y hy => ?_⟩
  · apply AddCommGrpCat.ext; intro e; funext k
    have hcomp := hx (𝟙 (etaleTopObj Y)) k (hmem (k ≫ g)) hg (Category.id_comp _)
    have happ := congr_fun (ConcreteCategory.congr_hom hcomp e) (𝟙 (etaleTopObj Y))
    change (x (k ≫ g) (hmem (k ≫ g))).hom e (𝟙 (etaleTopObj Y)) = (x g hg).hom e k
    have hl : (x (k ≫ g) (hmem (k ≫ g))).hom e (𝟙 (etaleTopObj Y) ≫ 𝟙 (etaleTopObj Y)) =
        (x g hg).hom e (𝟙 (etaleTopObj Y) ≫ k) := happ
    simpa only [Category.id_comp] using hl
  · apply AddCommGrpCat.ext; intro e; funext h
    have happ := congr_fun (ConcreteCategory.congr_hom (hy h (hmem h)) e) (𝟙 (etaleTopObj Y))
    have hl : y.hom e (𝟙 (etaleTopObj Y) ≫ h) = (x h (hmem h)).hom e (𝟙 (etaleTopObj Y)) := happ
    exact (congr_arg (y.hom e) (Category.id_comp h)).symm.trans hl

noncomputable def pointSectionsFunctor {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] [IsSepClosed K] (eK : C ⧸ J ≃+* K)
    {Y : Scheme.{u}} (hY : Y ≅ Spec (.of C)) :
    AddCommGrpCat.{u} ⥤ Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} where
  obj A := ⟨pointSectionsPresheaf Y A, pointSections_isSheaf hJ eK hY A⟩
  map φ :=
    { hom :=
        { app := fun U => AddCommGrpCat.ofHom
            { toFun := fun s h => φ.hom (s h)
              map_zero' := by funext h; exact map_zero φ.hom
              map_add' := fun s₁ s₂ => by funext h; exact map_add φ.hom (s₁ h) (s₂ h) }
          naturality := fun _ _ _ => rfl } }
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def pointSectionsEquiv {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] [IsSepClosed K] (eK : C ⧸ J ≃+* K)
    {Y : Scheme.{u}} (hY : Y ≅ Spec (.of C)) :
    AddCommGrpCat.{u} ≌ Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  CategoryTheory.Equivalence.mk
    (pointSectionsFunctor hJ eK hY)
    ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op (etaleTopObj Y)))
    (NatIso.ofComponents
      (fun A =>
        { hom := AddCommGrpCat.ofHom { toFun := fun a _ => a, map_zero' := rfl, map_add' := fun _ _ => rfl }
          inv := AddCommGrpCat.ofHom { toFun := fun (s : (etaleTopObj Y ⟶ etaleTopObj Y) → A) => s (𝟙 (etaleTopObj Y)), map_zero' := rfl, map_add' := fun _ _ => rfl }
          hom_inv_id := rfl
          inv_hom_id := by
            ext s; funext h
            exact congr_arg s ((etaleTopIsTerminal Y).hom_ext _ _) })
      (fun _ => rfl))
    (by
  let L := pointSectionsFunctor hJ eK hY
  let R : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    (sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op (etaleTopObj Y))
  let L := pointSectionsFunctor hJ eK hY
  let R := (sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op (etaleTopObj Y))
  let eqAff := (Scheme.AffineEtale.sheafEquiv Y (A := AddCommGrpCat.{u}))
  have hcounit_aff : ∀ F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u},
      ∃ α : eqAff.inverse.obj (L.obj (R.obj F)) ≅ eqAff.inverse.obj F,
        ∀ U : Y.AffineEtale, ∀ s : (etaleTopObj Y ⟶ (Scheme.AffineEtale.Spec Y).obj U) →
          F.obj.obj (op (etaleTopObj Y)),
          ∀ h : etaleTopObj Y ⟶ (Scheme.AffineEtale.Spec Y).obj U,
            F.obj.map h.op ((α.hom.hom.app (op U)) s) = s h := by
    intro F
    have hbij : ∀ U : Y.AffineEtale, _ := affineEtale_sections_bijective hJ eK hY F
    let evIso : ∀ U : Y.AffineEtale,
        (eqAff.inverse.obj F).obj.obj (op U) ≅
          (eqAff.inverse.obj (L.obj (R.obj F))).obj.obj (op U) := fun U =>
      (AddEquiv.ofBijective
        (show (F.obj.obj (op ((Scheme.AffineEtale.Spec Y).obj U))) →+
            ((etaleTopObj Y ⟶ (Scheme.AffineEtale.Spec Y).obj U) →
              F.obj.obj (op (etaleTopObj Y))) from
          { toFun := fun s h => F.obj.map h.op s
            map_zero' := by funext h; exact map_zero _
            map_add' := fun a b => by funext h; exact map_add _ a b })
        (hbij U)).toAddCommGrpIso
    let β : eqAff.inverse.obj F ≅ eqAff.inverse.obj (L.obj (R.obj F)) :=
      (sheafToPresheaf (Scheme.AffineEtale.topology Y) AddCommGrpCat.{u}).preimageIso
        (NatIso.ofComponents (fun U => evIso U.unop) (fun {U₁ U₂} g => by
        ext s; funext h
        change (F.obj.map ((Scheme.AffineEtale.Spec Y).map g.unop).op ≫ F.obj.map h.op).hom s =
          (F.obj.map (h ≫ (Scheme.AffineEtale.Spec Y).map g.unop).op).hom s
        rw [op_comp, F.obj.map_comp]))
    refine ⟨β.symm, fun U s h => ?_⟩
    have hβ : β.symm.hom.hom.app (op U) = (evIso U).inv := by
      have hmap : (sheafToPresheaf (Scheme.AffineEtale.topology Y) AddCommGrpCat.{u}).map β.hom =
          (NatIso.ofComponents (fun U => evIso U.unop) _).hom := Functor.map_preimage _ _
      have hhom : β.hom.hom.app (op U) = (evIso U).hom := NatTrans.congr_app hmap (op U)
      apply (cancel_mono (evIso U).hom).mp
      rw [Iso.inv_hom_id, ← hhom]
      exact NatTrans.congr_app (congr_arg InducedCategory.Hom.hom β.inv_hom_id) (op U)
    rw [hβ]
    have hih : ((evIso U).inv ≫ (evIso U).hom).hom s = s :=
      ConcreteCategory.congr_hom (evIso U).inv_hom_id s
    exact congr_fun hih h
  let counitApp : ∀ F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u},
      L.obj (R.obj F) ≅ F := fun F =>
    (eqAff.counitIso.app (L.obj (R.obj F))).symm.trans
      ((eqAff.functor.mapIso (hcounit_aff F).choose).trans (eqAff.counitIso.app F))
  have hcounit_nat : ∀ {F₁ F₂ : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (φ : F₁ ⟶ F₂),
      L.map (R.map φ) ≫ (counitApp F₂).hom = (counitApp F₁).hom ≫ φ := by
    intro F₁ F₂ φ
    apply Functor.map_injective eqAff.inverse
    have hsimpl : ∀ F, eqAff.inverse.map (counitApp F).hom = (hcounit_aff F).choose.hom := by
      intro F
      simp only [counitApp, Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
      have h1 : eqAff.unitIso.hom.app (eqAff.inverse.obj (L.obj (R.obj F))) ≫
          eqAff.inverse.map (eqAff.functor.map (hcounit_aff F).choose.hom) =
          (hcounit_aff F).choose.hom ≫ eqAff.unitIso.hom.app (eqAff.inverse.obj F) :=
        (eqAff.unitIso.hom.naturality (hcounit_aff F).choose.hom).symm
      have hc1 : eqAff.unitIso.hom.app (eqAff.inverse.obj (L.obj (R.obj F))) ≫
          eqAff.inverse.map (eqAff.counitIso.hom.app (L.obj (R.obj F))) = 𝟙 _ :=
        eqAff.unit_inverse_comp (L.obj (R.obj F))
      have hc2 : eqAff.unitIso.hom.app (eqAff.inverse.obj F) ≫
          eqAff.inverse.map (eqAff.counitIso.hom.app F) = 𝟙 _ :=
        eqAff.unit_inverse_comp F
      have hi1 : eqAff.inverse.map (eqAff.counitIso.inv.app (L.obj (R.obj F))) =
          eqAff.unitIso.hom.app (eqAff.inverse.obj (L.obj (R.obj F))) := by
        have hmul : eqAff.inverse.map (eqAff.counitIso.hom.app (L.obj (R.obj F))) ≫
            eqAff.inverse.map (eqAff.counitIso.inv.app (L.obj (R.obj F))) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
        have hmul2 : eqAff.inverse.map (eqAff.counitIso.hom.app (L.obj (R.obj F))) ≫
            eqAff.unitIso.hom.app (eqAff.inverse.obj (L.obj (R.obj F))) = 𝟙 _ := by
          apply (cancel_epi (eqAff.unitIso.hom.app (eqAff.inverse.obj (L.obj (R.obj F))))).mp
          exact ((Category.assoc _ _ _).symm.trans
            ((congr_arg (· ≫ _) hc1).trans (Category.id_comp _))).trans
            (Category.comp_id _).symm
        exact (cancel_epi (eqAff.inverse.map (eqAff.counitIso.hom.app (L.obj (R.obj F))))).mp
          (hmul.trans hmul2.symm)
      calc eqAff.inverse.map (eqAff.counitIso.inv.app (L.obj (R.obj F))) ≫
            eqAff.inverse.map (eqAff.functor.map (hcounit_aff F).choose.hom) ≫
            eqAff.inverse.map (eqAff.counitIso.hom.app F)
          = (eqAff.unitIso.hom.app _ ≫
              eqAff.inverse.map (eqAff.functor.map (hcounit_aff F).choose.hom)) ≫
              eqAff.inverse.map (eqAff.counitIso.hom.app F) := by rw [hi1, Category.assoc]
        _ = (hcounit_aff F).choose.hom ≫
              (eqAff.unitIso.hom.app (eqAff.inverse.obj F) ≫
                eqAff.inverse.map (eqAff.counitIso.hom.app F)) :=
              (congr_arg (· ≫ _) h1).trans (Category.assoc _ _ _)
        _ = (hcounit_aff F).choose.hom :=
              (congr_arg (_ ≫ ·) hc2).trans (Category.comp_id _)
    rw [Functor.map_comp, Functor.map_comp, hsimpl F₁, hsimpl F₂]
    apply Sheaf.hom_ext; ext U s
    apply (affineEtale_sections_bijective hJ eK hY F₂ U.unop).1
    funext h
    have hl := (hcounit_aff F₂).choose_spec U.unop
      ((eqAff.inverse.map (L.map (R.map φ))).hom.app U s) h
    have hr_nat := ConcreteCategory.congr_hom (φ.hom.naturality h.op)
      (((hcounit_aff F₁).choose.hom.hom.app U) s)
    change F₂.obj.map h.op (((hcounit_aff F₂).choose.hom.hom.app U)
      ((eqAff.inverse.map (L.map (R.map φ))).hom.app U s)) =
      F₂.obj.map h.op (φ.hom.app (op ((Scheme.AffineEtale.Spec Y).obj U.unop))
        (((hcounit_aff F₁).choose.hom.hom.app U) s))
    rw [hl]
    change φ.hom.app (op (etaleTopObj Y)) (s h) = _
    rw [← (hcounit_aff F₁).choose_spec U.unop s h]
    exact hr_nat
  exact NatIso.ofComponents counitApp (fun φ => hcounit_nat φ))

lemma projective_ulift_int : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) where
  factors f p hp := by
    have hsurj : Function.Surjective p :=
      (AddCommGrpCat.epi_iff_surjective p).mp hp
    obtain ⟨e, he⟩ := hsurj (f ⟨1⟩)
    refine ⟨AddCommGrpCat.ofHom
      { toFun := fun n => n.down • e
        map_zero' := zero_zsmul e
        map_add' := fun a b => add_zsmul e a.down b.down }, ?_⟩
    ext ⟨n⟩
    change p (n • e) = f ⟨n⟩
    have hn : (⟨n⟩ : ULift.{u} ℤ) = n • (⟨1⟩ : ULift.{u} ℤ) := by
      ext; change n = n * 1; ring
    rw [map_zsmul, he, hn, map_zsmul]

/-- Small étale acyclicity of any scheme `Y ≅ Spec C` where `C` has a square-zero ideal `J` with
`C ⧸ J` isomorphic to a separably closed field `K` (in particular, `Spec K` itself for `J = ⊥` and
`Spec (K[U] / (U^2))` for `J = (U)`). -/
lemma isEtaleAcyclic_of_sqZero {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    {K : Type u} [Field K] [IsSepClosed K] (eK : C ⧸ J ≃+* K)
    {Y : Scheme.{u}} (hY : Y ≅ Spec (.of C)) (ℓ : ℕ) :
    IsEtaleAcyclic Y ℓ := by
  let eqv := pointSectionsEquiv hJ eK hY
  have heqvR : eqv.inverse =
      (sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op (etaleTopObj Y)) := rfl
  let adj₁ : eqv.functor ⊣
      (sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op (etaleTopObj Y)) :=
    eqv.toAdjunction
  let adj₂ := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} (etaleTopIsTerminal Y)
  let isoL : constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u} ≅ eqv.functor :=
    adj₂.leftAdjointUniq adj₁
  have hunit : ∀ A : AddCommGrpCat.{u},
      adj₂.unit.app A = adj₁.unit.app A ≫
        ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op (etaleTopObj Y))).map
          (isoL.inv.app A) := by
    intro A
    let R0 := (sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op (etaleTopObj Y))
    have h := Adjunction.unit_leftAdjointUniq_hom_app adj₂ adj₁ A
    rw [← cancel_mono (R0.map (isoL.hom.app A)), Category.assoc,
      ← R0.map_comp, Iso.inv_hom_id_app, R0.map_id]
    exact h.trans (Category.comp_id _).symm
  have : IsIso (adj₂.unit.app (AddCommGrpCat.of (ULift.{u} (ZMod ℓ)))) := by
    rw [hunit]
    infer_instance
  refine ⟨?_, fun n => ?_⟩
  · refine (Sheaf.H.equiv₀ (etaleConstSheaf Y ℓ) (etaleTopIsTerminal Y)).symm.bijective.comp ?_
    exact (ConcreteCategory.isIso_iff_bijective
      (adj₂.unit.app (AddCommGrpCat.of (ULift.{u} (ZMod ℓ))))).mp inferInstance
  · have : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) := projective_ulift_int
    have : Projective (eqv.functor.obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
      ⟨fun f p hp => by
        have : Epi (eqv.inverse.map p) := inferInstance
        obtain ⟨g, hg⟩ := Projective.factors
          (eqv.unitIso.hom.app _ ≫ eqv.inverse.map f) (eqv.inverse.map p)
        refine ⟨eqv.functor.map g ≫ eqv.counitIso.hom.app _, ?_⟩
        have hnatp : eqv.functor.map (eqv.inverse.map p) ≫ eqv.counitIso.hom.app _ =
            eqv.counitIso.hom.app _ ≫ p := eqv.counitIso.hom.naturality p
        let PZ := eqv.functor.obj (AddCommGrpCat.of (ULift.{u} ℤ))
        have hnatf : eqv.functor.map (eqv.inverse.map f) ≫ eqv.counitIso.hom.app _ =
            eqv.counitIso.hom.app PZ ≫ f := eqv.counitIso.hom.naturality f
        have htri : eqv.functor.map (eqv.unitIso.hom.app (AddCommGrpCat.of (ULift.{u} ℤ))) ≫
            eqv.counitIso.hom.app (eqv.functor.obj (AddCommGrpCat.of (ULift.{u} ℤ))) = 𝟙 _ :=
          eqv.functor_unitIso_comp _
        calc (eqv.functor.map g ≫ eqv.counitIso.hom.app _) ≫ p
            = eqv.functor.map g ≫ eqv.functor.map (eqv.inverse.map p) ≫ eqv.counitIso.hom.app _ := by
                rw [Category.assoc, hnatp]
          _ = (eqv.functor.map (g ≫ eqv.inverse.map p)) ≫ eqv.counitIso.hom.app _ := by
                rw [Functor.map_comp, Category.assoc]
          _ = eqv.functor.map (eqv.unitIso.hom.app _) ≫
                (eqv.functor.map (eqv.inverse.map f) ≫ eqv.counitIso.hom.app _) := by
                rw [hg, Functor.map_comp, Category.assoc]
          _ = (eqv.functor.map (eqv.unitIso.hom.app _) ≫ eqv.counitIso.hom.app PZ) ≫ f := by
                rw [hnatf, ← Category.assoc]
          _ = f := by rw [htri, Category.id_comp]⟩
    have : Projective
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) :=
      Projective.of_iso (isoL.app (AddCommGrpCat.of (ULift.{u} ℤ))).symm inferInstance
    exact Abelian.Ext.subsingleton_of_projective _ (etaleConstSheaf Y ℓ) n

/-! ## Section 3: Strictly henselian stalks and two-variable Hensel lifting -/

/-- 1. Unique lifting of étale algebras along `L → ResidueField L` for a Henselian local ring. -/
lemma isUnit_of_residue_ne_zero {L : Type u} [CommRing L] [IsLocalRing L] {r : L}
    (hr : IsLocalRing.residue L r ≠ 0) : IsUnit r := by
  by_contra hnu
  have hmem : r ∈ IsLocalRing.maximalIdeal L := mem_nonunits_iff.mpr hnu
  exact hr ((IsLocalRing.residue_eq_zero_iff r).mpr hmem)

lemma henselian_lift_etale {L : Type u} [CommRing L] [HenselianLocalRing L]
    (D : Type u) [CommRing D] [Algebra L D] [Algebra.Etale L D]
    (τ : D →ₐ[L] IsLocalRing.ResidueField L) :
    ∃! σ : D →ₐ[L] L,
      (IsLocalRing.residue L).comp σ.toRingHom = τ.toRingHom := by
  let F := IsLocalRing.ResidueField L
  let Q : Ideal D := RingHom.ker τ.toRingHom
  have hτ_surj : Function.Surjective τ := fun y => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := L) y
    exact ⟨algebraMap L D r, τ.commutes r⟩
  have hQmax : Q.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective τ.toRingHom hτ_surj
  have : Q.IsPrime := hQmax.isPrime
  obtain ⟨g, hgQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := L) Q
  obtain ⟨⟨P⟩⟩ := hstd
  let pair : StandardEtalePair L := P.1
  let eLoc : Localization.Away g ≃ₐ[L] pair.Ring := P.equivRing
  have hτg : IsUnit (τ g) := IsUnit.mk0 (τ g) hgQ
  let τLocR : Localization.Away g →+* F := IsLocalization.Away.lift g hτg
  let τLoc : Localization.Away g →ₐ[L] F :=
    { τLocR with
      commutes' := fun r => by
        change IsLocalization.Away.lift g hτg (algebraMap D (Localization.Away g) (algebraMap L D r)) = _
        rw [IsLocalization.Away.lift_eq]
        exact τ.commutes r }
  let τP : pair.Ring →ₐ[L] F := τLoc.comp eLoc.symm.toAlgHom
  let hMapF : pair.HasMap (τP pair.X) := pair.hasMap_X.map τP
  have hfF : Polynomial.aeval (τP pair.X) pair.f = 0 := hMapF.1
  have hgF : IsUnit (Polynomial.aeval (τP pair.X) pair.g) := hMapF.2
  have hdfF : IsUnit (Polynomial.aeval (τP pair.X) pair.f.derivative) :=
    hMapF.isUnit_derivative_f
  obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective (R := L) (τP pair.X)
  have res_aeval : ∀ (q : Polynomial L) (c : L),
      IsLocalRing.residue L (q.eval c) = Polynomial.aeval (IsLocalRing.residue L c) q := fun q c => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.eval_map_apply (IsLocalRing.residue L) c).symm
  have hf0 : pair.f.eval a₀ ∈ IsLocalRing.maximalIdeal L := by
    rw [← IsLocalRing.residue_eq_zero_iff, res_aeval, ha₀]
    exact hfF
  have hdf0 : IsUnit (pair.f.derivative.eval a₀) := by
    apply isUnit_of_residue_ne_zero
    rw [res_aeval, ha₀]
    exact hdfF.ne_zero
  obtain ⟨a, hfa, ha_mem⟩ :=
    HenselianLocalRing.is_henselian pair.f pair.monic_f a₀ hf0 hdf0
  have ha_res : IsLocalRing.residue L a = τP pair.X := by
    have h0 : IsLocalRing.residue L (a - a₀) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ha_mem
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans ha₀
  have hga : IsUnit (pair.g.eval a) := by
    apply isUnit_of_residue_ne_zero
    rw [res_aeval, ha_res]
    exact hgF.ne_zero
  have hMapL : pair.HasMap a := ⟨by simpa using hfa, by simpa using hga⟩
  let σP : pair.Ring →ₐ[L] L := pair.lift a hMapL
  let toLoc : D →ₐ[L] Localization.Away g := IsScalarTower.toAlgHom L D (Localization.Away g)
  let σ : D →ₐ[L] L := (σP.comp eLoc.toAlgHom).comp toLoc
  let resAlg : L →ₐ[L] F := Algebra.ofId L F
  have hres_σP : resAlg.comp σP = τP := by
    apply pair.homEquiv.injective
    apply Subtype.ext
    change IsLocalRing.residue L (σP pair.X) = τP pair.X
    rw [pair.lift_X]
    exact ha_res
  refine ⟨σ, ?_, ?_⟩
  · ext d
    change (resAlg.comp σP) (eLoc (toLoc d)) = τ d
    rw [hres_σP]
    change τLoc (eLoc.symm (eLoc (algebraMap D (Localization.Away g) d))) = τ d
    rw [eLoc.symm_apply_apply]
    exact IsLocalization.Away.lift_eq g hτg d
  · intro σ' hσ'
    have hσ'g : IsUnit (σ' g) := by
      apply isUnit_of_residue_ne_zero
      change ((IsLocalRing.residue L).comp σ'.toRingHom) g ≠ 0
      rw [hσ']
      exact hgQ
    let σ'Loc : Localization.Away g →ₐ[L] L :=
      { IsLocalization.Away.lift g hσ'g with
        commutes' := fun r => by
          change IsLocalization.Away.lift g hσ'g
            (algebraMap D (Localization.Away g) (algebraMap L D r)) = _
          rw [IsLocalization.Away.lift_eq]
          exact σ'.commutes r }
    let σ'P : pair.Ring →ₐ[L] L := σ'Loc.comp eLoc.symm.toAlgHom
    have hres_σ'P : resAlg.comp σ'P = τP := by
      apply AlgHom.ext
      intro z
      have hlocR : (IsLocalRing.residue L).comp σ'Loc.toRingHom = τLoc.toRingHom := by
        refine IsLocalization.ringHom_ext (M := Submonoid.powers g) (S := Localization.Away g) ?_
        ext d
        have h1 : σ'Loc.toRingHom (algebraMap D (Localization.Away g) d) = σ' d :=
          IsLocalization.Away.lift_eq g hσ'g d
        have h2 : τLoc.toRingHom (algebraMap D (Localization.Away g) d) = τ d :=
          IsLocalization.Away.lift_eq g hτg d
        change IsLocalRing.residue L (σ'Loc.toRingHom (algebraMap D (Localization.Away g) d)) =
          τLoc.toRingHom (algebraMap D (Localization.Away g) d)
        rw [h1, h2]
        exact RingHom.congr_fun hσ' d
      have hloc : resAlg.comp σ'Loc = τLoc := AlgHom.ext fun w => RingHom.congr_fun hlocR w
      change (resAlg.comp σ'Loc) (eLoc.symm z) = τLoc (eLoc.symm z)
      rw [hloc]
    let a' : L := σ'P pair.X
    have hMapL' : pair.HasMap a' := pair.hasMap_X.map σ'P
    have ha'_res : IsLocalRing.residue L a' = IsLocalRing.residue L a := by
      change (resAlg.comp σ'P) pair.X = IsLocalRing.residue L a
      rw [hres_σ'P, ha_res]
    have hnotunit : ¬ IsUnit (a - a') := by
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_sub, ha'_res,
        sub_self]
    have hdfa : IsUnit (pair.f.derivative.eval a) := by
      simpa using hMapL.isUnit_derivative_f
    have haeq : a = a' :=
      IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
        (by simpa using hMapL.1) (by simpa using hMapL'.1) hnotunit hdfa
    have hPeq : σ'P = σP := by
      apply pair.homEquiv.injective
      apply Subtype.ext
      change a' = σP pair.X
      rw [pair.lift_X, haeq]
    ext d
    change σ' d = σP (eLoc (algebraMap D (Localization.Away g) d))
    rw [← hPeq]
    change σ' d = σ'Loc (eLoc.symm (eLoc (algebraMap D (Localization.Away g) d)))
    rw [eLoc.symm_apply_apply]
    exact (IsLocalization.Away.lift_eq g hσ'g d).symm

/-- Lifting an étale `A`-algebra `D` to a strictly henselian local `A`-algebra `L` compatibly with
an embedding `ι : ResidueField L →+* Ω`. -/
lemma factor_etale_through_sepClosed {F Ω : Type u} [Field F] [IsSepClosed F] [Field Ω]
    (ι : F →+* Ω) (B : Type u) [CommRing B] [Algebra F B] [Algebra.Etale F B]
    (hprod : ∃ m : ℕ, Nonempty (B ≃ₐ[F] (ULift.{u} (Fin m) → F)))
    (v : B →+* Ω) (hv : v.comp (algebraMap F B) = ι) :
    ∃ τ : B →ₐ[F] F, ι.comp τ.toRingHom = v := by
  obtain ⟨m, ⟨eB⟩⟩ := hprod
  let _ : Algebra F Ω := ι.toAlgebra
  let idx := ULift.{u} (Fin m)
  let w : (idx → F) →+* Ω := v.comp eB.symm.toRingHom
  classical
  let delta : idx → (idx → F) := fun i r => if r = i then 1 else 0
  have hsum : ∑ i : idx, w (delta i) = 1 := by
    rw [← map_sum]
    have : ∑ i : idx, delta i = 1 := by
      funext r
      rw [Finset.sum_apply, Pi.one_apply]
      change (∑ i : idx, if r = i then (1 : F) else 0) = 1
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ r)]
    rw [this, map_one]
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset idx), w (delta i) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    rw [Finset.sum_eq_zero hall] at hsum
    exact zero_ne_one hsum
  have hne : ∀ j : idx, j ≠ i → w (delta j) = 0 := fun j hji => by
    have hmul : delta i * delta j = 0 := by
      funext r; by_cases hr : r = i <;> simp [delta, hr, Ne.symm hji]
    have h0 : w (delta i) * w (delta j) = 0 := by rw [← map_mul, hmul, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left hi
  have h1 : w (delta i) = 1 := by
    rw [← hsum, Finset.sum_eq_single i (fun j _ hj => hne j hj)
      (fun h => (h (Finset.mem_univ i)).elim)]
  refine ⟨(Pi.evalAlgHom F (fun _ : idx => F) i).comp eB.toAlgHom, RingHom.ext fun b => ?_⟩
  have hbv : v b = w (eB b) := congr_arg v (eB.symm_apply_apply b).symm
  rw [hbv]
  change ι (eB b i) = w (eB b)
  have hg : eB b = ∑ j : idx, algebraMap F (idx → F) (eB b j) * delta j := by
    funext r
    rw [Finset.sum_apply]
    change eB b r = ∑ j : idx, eB b j * (if r = j then (1 : F) else 0)
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ r)]
  have hw := congr_arg w hg
  rw [map_sum, Finset.sum_eq_single i (fun j _ hj => by rw [map_mul, hne j hj, mul_zero])
    (fun h => (h (Finset.mem_univ i)).elim), map_mul, h1, mul_one] at hw
  have hwc : w (algebraMap F (idx → F) (eB b i)) = ι (eB b i) := by
    change v (eB.symm (algebraMap F (idx → F) (eB b i))) = ι (eB b i)
    rw [eB.symm.commutes]
    exact RingHom.congr_fun hv (eB b i)
  rw [hw, hwc]

lemma henselian_lift_etale_over {A L Ω : Type u} [CommRing A] [CommRing L]
    [HenselianLocalRing L] [IsSepClosed (IsLocalRing.ResidueField L)]
    [Field Ω] [Algebra A L]
    (hprod_all : ∀ (B : Type u) [CommRing B] [Algebra (IsLocalRing.ResidueField L) B]
      [Algebra.Etale (IsLocalRing.ResidueField L) B],
      ∃ m : ℕ, Nonempty (B ≃ₐ[IsLocalRing.ResidueField L]
        (ULift.{u} (Fin m) → IsLocalRing.ResidueField L)))
    (ι : IsLocalRing.ResidueField L →+* Ω)
    (D : Type u) [CommRing D] [Algebra A D] [Algebra.Etale A D]
    (v : D →+* Ω)
    (hv : v.comp (algebraMap A D) =
      ι.comp ((IsLocalRing.residue L).comp (algebraMap A L))) :
    ∃! σ : D →ₐ[A] L,
      ι.comp ((IsLocalRing.residue L).comp σ.toRingHom) = v := by
  let F := IsLocalRing.ResidueField L
  let _ : Algebra A Ω := (ι.comp ((IsLocalRing.residue L).comp (algebraMap A L))).toAlgebra
  let _ : Algebra A F := ((IsLocalRing.residue L).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let DL := L ⊗[A] D
  let DF := F ⊗[L] DL
  let ιLA : L →ₐ[A] Ω := ⟨ι.comp (IsLocalRing.residue L), fun _ => rfl⟩
  let vA : D →ₐ[A] Ω := ⟨v, fun a => RingHom.congr_fun hv a⟩
  let vL : DL →ₐ[A] Ω := Algebra.TensorProduct.lift ιLA vA (fun _ _ => mul_comm _ _)
  let _ : Algebra L Ω := (ι.comp (IsLocalRing.residue L)).toAlgebra
  let vLa : DL →ₐ[L] Ω :=
    { vL.toRingHom with
      commutes' := fun r => by
        change ι (IsLocalRing.residue L r) * v 1 = ι (IsLocalRing.residue L r)
        rw [map_one, mul_one] }
  let ιFA : F →ₐ[L] Ω := ⟨ι, fun _ => rfl⟩
  let vF : DF →ₐ[L] Ω := Algebra.TensorProduct.lift ιFA vLa (fun _ _ => mul_comm _ _)
  obtain ⟨τF, hτF⟩ := factor_etale_through_sepClosed ι DF (hprod_all DF) vF.toRingHom
    (RingHom.ext fun c => by
      change ι c * vLa 1 = ι c
      rw [map_one, mul_one])
  let τL : DL →ₐ[L] F :=
    { τF.toRingHom.comp (Algebra.TensorProduct.includeRight (R := L) (A := F) (B := DL)).toRingHom with
      commutes' := fun r => by
        have h1 : ((1 : F) ⊗ₜ[L] algebraMap L DL r : DF) = algebraMap F DF (IsLocalRing.residue L r) := by
          have : algebraMap L DL r = r • (1 : DL) := by rw [Algebra.smul_def, mul_one]
          rw [this, ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply]
          congr 1
          rw [Algebra.smul_def, mul_one]
          rfl
        change τF ((1 : F) ⊗ₜ[L] algebraMap L DL r) = IsLocalRing.residue L r
        rw [h1, τF.commutes]
        rfl }
  have hτL : ι.comp τL.toRingHom = vLa.toRingHom := by
    apply RingHom.ext; intro z
    change (ι.comp τF.toRingHom) ((1 : F) ⊗ₜ[L] z) = vLa z
    rw [hτF]
    change ι 1 * vLa z = vLa z
    rw [map_one, one_mul]
  obtain ⟨σL, hσL, hσL_uniq⟩ := henselian_lift_etale DL τL
  let incD : D →ₐ[A] DL := Algebra.TensorProduct.includeRight
  let σ : D →ₐ[A] L :=
    { σL.toRingHom.comp incD.toRingHom with
      commutes' := fun a => by
        change σL ((1 : L) ⊗ₜ[A] algebraMap A D a) = algebraMap A L a
        have : ((1 : L) ⊗ₜ[A] algebraMap A D a : DL) = algebraMap L DL (algebraMap A L a) := by
          have h1 : algebraMap A D a = a • (1 : D) := by rw [Algebra.smul_def, mul_one]
          rw [h1, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          rfl
        rw [this, σL.commutes]; rfl }
  refine ⟨σ, ?_, ?_⟩
  · ext d
    change ι (((IsLocalRing.residue L).comp σL.toRingHom) ((1 : L) ⊗ₜ[A] d)) = v d
    rw [hσL]
    change (ι.comp τL.toRingHom) ((1 : L) ⊗ₜ[A] d) = v d
    rw [hτL]
    change ι (IsLocalRing.residue L 1) * v d = v d
    rw [map_one, map_one, one_mul]
  · intro σ' hσ'
    let σ'LA : DL →ₐ[A] L := Algebra.TensorProduct.lift (AlgHom.id A L) σ' (fun _ _ => mul_comm _ _)
    let σ'L : DL →ₐ[L] L :=
      { σ'LA.toRingHom with
        commutes' := fun r => by
          change r * σ' 1 = r
          rw [map_one, mul_one] }
    have hσ'L : (IsLocalRing.residue L).comp σ'L.toRingHom = τL.toRingHom := by
      apply RingHom.ext; intro z
      apply ι.injective
      change ι (IsLocalRing.residue L (σ'LA z)) = (ι.comp τL.toRingHom) z
      rw [hτL]
      refine TensorProduct.induction_on z (by simp) (fun r d => ?_)
        (fun x y hx hy => by simp [map_add, hx, hy])
      change ι (IsLocalRing.residue L (r * σ' d)) = ι (IsLocalRing.residue L r) * v d
      rw [map_mul, map_mul]
      congr 1
      exact RingHom.congr_fun hσ' d
    have heq := hσL_uniq σ'L hσ'L
    ext d
    have h1 : σ' d = σ'L ((1 : L) ⊗ₜ[A] d) := by
      change σ' d = (1 : L) * σ' d
      rw [one_mul]
    rw [h1, heq]
    rfl

/-- 2. `strictHenselStalk z` is a strictly henselian local ring. -/
noncomputable def strictHenselEvalCocone {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) : Cocone (etaleNbhdRings z) where
  pt := CommRingCat.of Ω
  ι :=
    { app := fun W => W.unop.2.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom
      naturality := fun W₁ W₂ g => by
        dsimp [etaleNbhdRings]
        have h1 : g.unop.1.left.appTop ≫ W₂.unop.2.left.appTop = (W₂.unop.2.left ≫ g.unop.1.left).appTop :=
          (Scheme.Hom.comp_appTop W₂.unop.2.left g.unop.1.left).symm
        exact ((Category.assoc _ _ _).symm.trans
          (congr_arg (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom)
            (h1.trans (congr_arg Scheme.Hom.appTop
              (congr_arg CommaMorphism.left g.unop.2))))).trans
          (Category.comp_id _).symm }

noncomputable def strictHenselEval {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) : strictHenselStalk z →+* Ω :=
  (colimit.desc (etaleNbhdRings z) (strictHenselEvalCocone z)).hom

lemma strictHenselEval_ι {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) (W : EtaleNbhd z) (a : Γ(W.unop.1.left, ⊤)) :
    strictHenselEval z ((colimit.ι (etaleNbhdRings z) W).hom a) =
      (Scheme.ΓSpecIso (.of Ω)).hom.hom (W.unop.2.left.appTop.hom a) := by
  change (colimit.ι (etaleNbhdRings z) W ≫
    colimit.desc (etaleNbhdRings z) (strictHenselEvalCocone z)).hom a = _
  rw [colimit.ι_desc]
  rfl

lemma specField_mem_basicOpen {U : Scheme.{u}} {Ω : Type u} [Field Ω]
    (u : Spec (.of Ω) ⟶ U) (a : Γ(U, ⊤))
    (ha : (Scheme.ΓSpecIso (.of Ω)).hom.hom (u.appTop.hom a) ≠ 0) (pt : Spec (.of Ω)) :
    u pt ∈ U.basicOpen a := by
  have hpre : u ⁻¹ᵁ U.basicOpen a = (Spec (.of Ω)).basicOpen (u.appTop.hom a) :=
    Scheme.preimage_basicOpen u a
  change pt ∈ u ⁻¹ᵁ U.basicOpen a
  rw [hpre]
  let c : Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom (u.appTop.hom a)
  have hu : IsUnit (u.appTop.hom a) := by
    have hc : IsUnit c := IsUnit.mk0 c ha
    have := hc.map (Scheme.ΓSpecIso (.of Ω)).inv.hom
    simpa [c, ← CommRingCat.comp_apply] using this
  rw [Scheme.basicOpen_of_isUnit _ hu]
  trivial

lemma hom_poly_eval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Polynomial R) (x : R) :
    φ (p.eval x) = (p.map φ).eval (φ x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n a => rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial, map_mul, map_pow]

lemma spec_ΓSpecIso_nat {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso B).hom = φ := by
  have hspec : Spec.map ((Spec.map φ).appTop ≫ (Scheme.ΓSpecIso B).hom) =
      Spec.map ((Scheme.ΓSpecIso A).hom ≫ φ) := by
    rw [Spec.map_comp, Spec.map_comp, AlgebraicGeometry.SpecMap_ΓSpecIso_hom, AlgebraicGeometry.SpecMap_ΓSpecIso_hom]
    exact (Scheme.toSpecΓ_naturality (Spec.map φ)).symm
  have h : (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso B).hom = (Scheme.ΓSpecIso A).hom ≫ φ :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective hspec)
  rw [h, ← Category.assoc, (Scheme.ΓSpecIso A).inv_hom_id, Category.id_comp]

lemma spec_ΓSpecIso_inv_nat {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    φ ≫ (Scheme.ΓSpecIso B).inv = (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appTop := by
  rw [← cancel_mono (Scheme.ΓSpecIso B).hom, Category.assoc, Category.assoc,
    (Scheme.ΓSpecIso B).inv_hom_id, Category.comp_id, spec_ΓSpecIso_nat]

lemma spec_preimage_comp {A B C : CommRingCat.{u}} (f : Spec C ⟶ Spec B) (g : Spec B ⟶ Spec A) :
    (Scheme.Spec.preimage g).unop ≫ (Scheme.Spec.preimage f).unop =
      (Scheme.Spec.preimage (f ≫ g)).unop := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  have hf : Spec.map (Scheme.Spec.preimage f).unop = f := Scheme.Spec.map_preimage f
  have hg : Spec.map (Scheme.Spec.preimage g).unop = g := Scheme.Spec.map_preimage g
  have hfg : Spec.map (Scheme.Spec.preimage (f ≫ g)).unop = f ≫ g :=
    Scheme.Spec.map_preimage (f ≫ g)
  exact ((Spec.map_comp _ _).trans (by rw [hf, hg])).trans hfg.symm

lemma spec_preimage_map {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (Scheme.Spec.preimage (Spec.map φ)).unop = φ :=
  Quiver.Hom.op_inj (Scheme.Spec.map_injective (Scheme.Spec.map_preimage (Spec.map φ)))

lemma strictHensel_jointly_surj {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) (r : strictHenselStalk z) :
    ∃ (W : EtaleNbhd z) (a : (etaleNbhdRings z).obj W),
      (colimit.ι (etaleNbhdRings z) W).hom a = r := by
  have : InitiallySmall.{u} (Scheme.Etale.forget Z ⋙ coyoneda.obj (op (Over.mk z))).Elements :=
    (Scheme.pointSmallEtale z).initiallySmall
  have : IsCofiltered (Scheme.Etale.forget Z ⋙ coyoneda.obj (op (Over.mk z))).Elements :=
    inferInstance
  have : IsFiltered (EtaleNbhd z) := isFiltered_op_of_isCofiltered _
  let M := FinallySmall.fromFilteredFinalModel.{u} (EtaleNbhd z)
  let hc : IsColimit ((colimit.cocone (etaleNbhdRings z)).whisker M) :=
    (Functor.Final.isColimitWhiskerEquiv M _).symm (colimit.isColimit (etaleNbhdRings z))
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget CommRingCat.{u}) hc) r
  exact ⟨M.obj j, a, ha⟩

lemma range_sub_affine {U : Scheme.{u}} {Ω : Type u} [Field Ω] (u : Spec (.of Ω) ⟶ U)
    (pt : Spec (.of Ω)) {V : U.Opens} (hV : IsAffineOpen V) (hpt : u pt ∈ V) :
    Set.range u ⊆ Set.range hV.fromSpec := by
  rw [hV.range_fromSpec]
  rintro _ ⟨q, rfl⟩
  have hqp : q = pt := Subsingleton.elim q pt
  rw [hqp]
  exact hpt

lemma strictHenselStalk_isUnit_iff {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) (r : strictHenselStalk z) :
    IsUnit r ↔ strictHenselEval z r ≠ 0 := by
  refine ⟨fun hr h0 => (hr.map (strictHenselEval z)).ne_zero h0, fun hne => ?_⟩
  obtain ⟨W, a, rfl⟩ := strictHensel_jointly_surj z r
  change IsUnit ((colimit.ι (etaleNbhdRings z) W).hom a)
  rw [show strictHenselEval z ((colimit.ι (etaleNbhdRings z) W).hom a) = _ from
    strictHenselEval_ι z W a] at hne
  let U := W.unop.1.left
  let V : U.Opens := U.basicOpen a
  have hrange : Set.range W.unop.2.left ⊆ Set.range V.ι := by
    rintro _ ⟨pt, rfl⟩
    exact V.range_ι.symm ▸ specField_mem_basicOpen W.unop.2.left a hne pt
  let uV : Spec (.of Ω) ⟶ V.toScheme := IsOpenImmersion.lift V.ι W.unop.2.left hrange
  have huV : uV ≫ V.ι = W.unop.2.left := IsOpenImmersion.lift_fac V.ι W.unop.2.left hrange
  have : Etale W.unop.1.hom := W.unop.1.prop
  have : Etale (V.ι ≫ W.unop.1.hom) := inferInstance
  let WV : EtaleNbhd z :=
    op ⟨MorphismProperty.Over.mk ⊤ (V.ι ≫ W.unop.1.hom) inferInstance,
        Over.homMk uV ((Category.assoc uV V.ι W.unop.1.hom).symm.trans
          ((congr_arg (· ≫ W.unop.1.hom) huV).trans W.unop.2.w))⟩
  let g : W ⟶ WV :=
    op (CategoryOfElements.homMk WV.unop W.unop
      (MorphismProperty.Over.homMk V.ι rfl)
      (Over.OverMorphism.ext huV))
  have haV : IsUnit (V.ι.appTop.hom a) := by
    have hr : IsUnit ((U.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom a) :=
      RingedSpace.isUnit_res_basicOpen U.toRingedSpace a
    have hcomp : U.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ V.topIso.inv = V.ι.appTop :=
      (congr_arg (U.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ ·)
        (Scheme.Opens.topIso_inv V)).trans
        ((U.presheaf.map_comp _ _).symm.trans
          ((congr_arg U.presheaf.map (Subsingleton.elim _ _)).trans V.ι_appTop.symm))
    exact (congr_arg (fun k : Γ(U, ⊤) ⟶ Γ(V.toScheme, ⊤) => IsUnit (k.hom a)) hcomp).mp
      (hr.map V.topIso.inv.hom)
  have hw : (colimit.ι (etaleNbhdRings z) W).hom a =
      (colimit.ι (etaleNbhdRings z) WV).hom (V.ι.appTop.hom a) := by
    have := ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings z) g) a
    exact this.symm
  rw [hw]
  exact haV.map (colimit.ι (etaleNbhdRings z) WV).hom

instance instIsLocalRingStrictHenselStalk {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) : IsLocalRing (strictHenselStalk z) :=
  have : Nontrivial (strictHenselStalk z) := ⟨⟨0, 1, fun h => one_ne_zero
    ((map_one (strictHenselEval z)).symm.trans
      ((congr_arg (strictHenselEval z) h.symm).trans (map_zero _)))⟩⟩
  IsLocalRing.of_nonunits_add
    (fun a b ha hb hab => by
      have ha0 : strictHenselEval z a = 0 :=
        Classical.not_not.mp (mt (strictHenselStalk_isUnit_iff z a).mpr ha)
      have hb0 : strictHenselEval z b = 0 :=
        Classical.not_not.mp (mt (strictHenselStalk_isUnit_iff z b).mpr hb)
      exact (strictHenselStalk_isUnit_iff z (a + b)).mp hab (by rw [map_add, ha0, hb0, add_zero]))

lemma strictHenselStalk_mem_maxIdeal {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) (r : strictHenselStalk z) :
    r ∈ IsLocalRing.maximalIdeal (strictHenselStalk z) ↔ strictHenselEval z r = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, strictHenselStalk_isUnit_iff,
    Classical.not_not]

noncomputable def strictHenselResToOmega {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) : IsLocalRing.ResidueField (strictHenselStalk z) →+* Ω :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (strictHenselStalk z)) (strictHenselEval z)
    (fun r hr => (strictHenselStalk_mem_maxIdeal z r).mp hr)

lemma strictHenselResToOmega_comp {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) :
    (strictHenselResToOmega z).comp (IsLocalRing.residue (strictHenselStalk z)) =
      strictHenselEval z := rfl

/-- Refine any étale neighborhood `W` of `z` to an affine étale neighborhood `W'` with `W ⟶ W'`. -/
lemma exists_affine_refinement {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) (W : EtaleNbhd z) :
    ∃ (A : CommRingCat.{u}) (fA : Spec A ⟶ Z) (hEt : Etale fA)
      (uA : Spec (.of Ω) ⟶ Spec A) (huA : uA ≫ fA = z),
      Nonempty (W ⟶ op ⟨MorphismProperty.Over.mk ⊤ fA hEt, Over.homMk uA huA⟩) := by
  let pt : Spec (.of Ω) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hVpt, _⟩ :=
    W.unop.1.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (W.unop.2.left pt)) isOpen_univ
  let A : CommRingCat.{u} := Γ(W.unop.1.left, V)
  let j : Spec A ⟶ W.unop.1.left := hVaff.fromSpec
  have : IsAffineOpen V := hVaff
  have : IsOpenImmersion j := IsOpenImmersion.comp hVaff.isoSpec.inv (Scheme.Opens.ι V)
  have : Etale W.unop.1.hom := W.unop.1.prop
  have : Etale (j ≫ W.unop.1.hom) := inferInstance
  have hrange : Set.range W.unop.2.left ⊆ Set.range j :=
    range_sub_affine W.unop.2.left pt hVaff hVpt
  let uA : Spec (.of Ω) ⟶ Spec A := IsOpenImmersion.lift j W.unop.2.left hrange
  have huA_j : uA ≫ j = W.unop.2.left := IsOpenImmersion.lift_fac j W.unop.2.left hrange
  have huA : uA ≫ j ≫ W.unop.1.hom = z :=
    ((Category.assoc uA j W.unop.1.hom).symm.trans (congr_arg (· ≫ _) huA_j)).trans W.unop.2.w
  refine ⟨A, j ≫ W.unop.1.hom, inferInstance, uA, huA, ?_⟩
  exact ⟨op (CategoryOfElements.homMk _ W.unop
    (MorphismProperty.Over.homMk j rfl) (Over.OverMorphism.ext huA_j))⟩

/-- Lift finitely many elements of `strictHenselStalk z` simultaneously to a single étale
neighborhood. -/
lemma lift_fin_to_etaleNbhd {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) :
    ∀ (d : ℕ) (c : Fin d → strictHenselStalk z),
      ∃ (W : EtaleNbhd z) (a : Fin d → (etaleNbhdRings z).obj W),
        ∀ i : Fin d, (colimit.ι (etaleNbhdRings z) W).hom (a i) = c i
  | 0, _ =>
      let W₀ : EtaleNbhd z :=
        op ⟨MorphismProperty.Over.mk ⊤ (𝟙 Z) inferInstance,
            Over.homMk z (Category.comp_id z)⟩
      ⟨W₀, Fin.elim0, fun i => Fin.elim0 i⟩
  | d + 1, c => by
      obtain ⟨W₁, a₁, ha₁⟩ := lift_fin_to_etaleNbhd z d (fun i => c i.castSucc)
      have : IsCofiltered (Scheme.Etale.forget Z ⋙ coyoneda.obj (op (Over.mk z))).Elements := inferInstance
      have : IsFiltered (EtaleNbhd z) := isFiltered_op_of_isCofiltered _
      obtain ⟨W₂, a₂, ha₂⟩ := strictHensel_jointly_surj z (c (Fin.last d))
      let W₃ : EtaleNbhd z := IsFiltered.max W₁ W₂
      let g₁ : W₁ ⟶ W₃ := IsFiltered.leftToMax W₁ W₂
      let g₂ : W₂ ⟶ W₃ := IsFiltered.rightToMax W₁ W₂
      refine ⟨W₃, Fin.snoc (fun i => ((etaleNbhdRings z).map g₁).hom (a₁ i))
        (((etaleNbhdRings z).map g₂).hom a₂), fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        have hw := ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings z) g₂) a₂
        exact hw.trans ha₂
      · rw [Fin.snoc_castSucc]
        have hw := ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings z) g₁) (a₁ j)
        exact hw.trans (ha₁ j)

/-- Any monic polynomial over `strictHenselStalk z` with a simple root `ω ∈ Ω` lifts to a root in
`strictHenselStalk z` mapping to `ω`. -/
lemma strictHenselStalk_lift_simple_root {Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Z) (q : Polynomial (strictHenselStalk z)) (hq : q.Monic)
    (ω : Ω) (hω0 : (q.map (strictHenselEval z)).eval ω = 0)
    (hω1 : (q.map (strictHenselEval z)).derivative.eval ω ≠ 0) :
    ∃ r : strictHenselStalk z, q.eval r = 0 ∧ strictHenselEval z r = ω := by
  let d := q.natDegree
  obtain ⟨W₀, a₀, ha₀⟩ := lift_fin_to_etaleNbhd z d (fun i => q.coeff i.1)
  obtain ⟨A, fA, hEtA, uA, huA, ⟨g₀⟩⟩ := exists_affine_refinement z W₀
  let WA : EtaleNbhd z := op ⟨MorphismProperty.Over.mk ⊤ fA hEtA, Over.homMk uA huA⟩
  let a : Fin d → A := fun i =>
    (Scheme.ΓSpecIso A).hom.hom (((etaleNbhdRings z).map g₀).hom (a₀ i))
  let ιA : A →+* strictHenselStalk z :=
    ((Scheme.ΓSpecIso A).inv ≫ colimit.ι (etaleNbhdRings z) WA).hom
  have ha : ∀ i : Fin d, ιA (a i) = q.coeff i.1 := fun i => by
    change (colimit.ι (etaleNbhdRings z) WA).hom
      ((Scheme.ΓSpecIso A).inv.hom ((Scheme.ΓSpecIso A).hom.hom
        (((etaleNbhdRings z).map g₀).hom (a₀ i)))) = q.coeff i.1
    have hinv : (Scheme.ΓSpecIso A).inv.hom ((Scheme.ΓSpecIso A).hom.hom
        (((etaleNbhdRings z).map g₀).hom (a₀ i))) = ((etaleNbhdRings z).map g₀).hom (a₀ i) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).hom_inv_id _
    rw [hinv]
    exact (ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings z) g₀) (a₀ i)).trans (ha₀ i)
  let qA : Polynomial A :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ i.1
  have hqA_mon : qA.Monic := by
    cases subsingleton_or_nontrivial A
    · exact Polynomial.monic_of_subsingleton _
    refine Polynomial.monic_X_pow_add ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (a i)) (WithBot.coe_lt_coe.mpr i.2)
  have hqA_map : qA.map ιA = q := by
    ext n
    simp only [qA, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    by_cases hlt : n < d
    · rw [if_neg (by omega), zero_add, Finset.sum_eq_single ⟨n, hlt⟩
        (fun i _ hi => by
          have hne : n ≠ i.1 := fun h => hi (Fin.ext h.symm)
          rw [if_neg hne, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, mul_one, ha ⟨n, hlt⟩]
    · rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega), mul_zero]), add_zero]
      by_cases heq : n = d
      · subst heq; rw [if_pos rfl]; exact hq.leadingCoeff.symm
      · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let uA_hom : A ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage uA).unop
  have huA_map : Spec.map uA_hom = uA := Scheme.Spec.map_preimage uA
  have hev_ιA : (strictHenselEval z).comp ιA = uA_hom.hom := by
    ext r
    change strictHenselEval z ((colimit.ι (etaleNbhdRings z) WA).hom
      ((Scheme.ΓSpecIso A).inv.hom r)) = uA_hom.hom r
    refine (strictHenselEval_ι z WA _).trans ?_
    have hnat : (Scheme.ΓSpecIso A).inv ≫ uA.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = uA_hom := by
      rw [← huA_map]; exact spec_ΓSpecIso_nat uA_hom
    exact ConcreteCategory.congr_hom hnat r
  let _ : Algebra A Ω := uA_hom.hom.toAlgebra
  let pair : StandardEtalePair A :=
    { f := qA
      monic_f := hqA_mon
      g := qA.derivative
      cond := ⟨1, 0, 1, by simp⟩ }
  have hmap_qA : qA.map (algebraMap A Ω) = q.map (strictHenselEval z) := by
    rw [← hqA_map, Polynomial.map_map, hev_ιA]
    rfl
  have hpair_ω : pair.HasMap ω := by
    refine ⟨?_, ?_⟩
    · change Polynomial.aeval ω qA = 0
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap_qA]
      exact hω0
    · change IsUnit (Polynomial.aeval ω qA.derivative)
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hmap_qA]
      exact IsUnit.mk0 _ hω1
  let B : CommRingCat.{u} := CommRingCat.of pair.Ring
  let jB : Spec B ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A pair.Ring))
  have : Etale jB := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr inferInstance
  let liftB : B ⟶ CommRingCat.of Ω := CommRingCat.ofHom (pair.lift ω hpair_ω).toRingHom
  let uB : Spec (.of Ω) ⟶ Spec B := Spec.map liftB
  have huB_j : uB ≫ jB = uA := by
    change Spec.map liftB ≫ Spec.map (CommRingCat.ofHom (algebraMap A pair.Ring)) = uA
    rw [← Spec.map_comp, ← huA_map]
    congr 1
    ext r
    exact (pair.lift ω hpair_ω).commutes r
  have huB : uB ≫ jB ≫ fA = z := by rw [← Category.assoc, huB_j, huA]
  let WB : EtaleNbhd z :=
    op ⟨MorphismProperty.Over.mk ⊤ (jB ≫ fA) inferInstance, Over.homMk uB huB⟩
  let gB : WA ⟶ WB :=
    op (CategoryOfElements.homMk WB.unop WA.unop
      (MorphismProperty.Over.homMk jB rfl) (Over.OverMorphism.ext huB_j))
  let ιB : pair.Ring →+* strictHenselStalk z :=
    ((Scheme.ΓSpecIso B).inv ≫ colimit.ι (etaleNbhdRings z) WB).hom
  have hιBA : ιB.comp (algebraMap A pair.Ring) = ιA := by
    ext r
    have hnat : CommRingCat.ofHom (algebraMap A pair.Ring) ≫ (Scheme.ΓSpecIso B).inv =
        (Scheme.ΓSpecIso A).inv ≫ jB.appTop := spec_ΓSpecIso_inv_nat _
    have h1 := ConcreteCategory.congr_hom
      (hnat =≫ colimit.ι (etaleNbhdRings z) WB) r
    have h2 := ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings z) gB)
      ((Scheme.ΓSpecIso A).inv.hom r)
    exact h1.trans h2
  refine ⟨ιB pair.X, ?_, ?_⟩
  · have hpx : (qA.map (algebraMap A pair.Ring)).eval pair.X = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact pair.hasMap_X.1
    rw [← hqA_map, ← hιBA, ← Polynomial.map_map, ← hom_poly_eval ιB _ pair.X, hpx, map_zero]
  · change strictHenselEval z ((colimit.ι (etaleNbhdRings z) WB).hom
      ((Scheme.ΓSpecIso B).inv.hom pair.X)) = ω
    refine (strictHenselEval_ι z WB _).trans ?_
    have hnat : (Scheme.ΓSpecIso B).inv ≫ uB.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = liftB :=
      spec_ΓSpecIso_nat liftB
    have := ConcreteCategory.congr_hom hnat pair.X
    exact this.trans (pair.lift_X ω hpair_ω)

instance instHenselianLocalRingStrictHenselStalk {Z : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    HenselianLocalRing (strictHenselStalk z) where
  is_henselian q hq a₀ h0 h1 := by
    have hω0 : (q.map (strictHenselEval z)).eval (strictHenselEval z a₀) = 0 := by
      rw [← hom_poly_eval (strictHenselEval z) q a₀]
      exact (strictHenselStalk_mem_maxIdeal z _).mp h0
    have hω1 : (q.map (strictHenselEval z)).derivative.eval (strictHenselEval z a₀) ≠ 0 := by
      rw [Polynomial.derivative_map, ← hom_poly_eval (strictHenselEval z) q.derivative a₀]
      exact (strictHenselStalk_isUnit_iff z _).mp h1
    obtain ⟨r, hr0, hrev⟩ :=
      strictHenselStalk_lift_simple_root z q hq (strictHenselEval z a₀) hω0 hω1
    refine ⟨r, hr0, ?_⟩
    rw [strictHenselStalk_mem_maxIdeal, map_sub, hrev, sub_self]

instance instIsSepClosedStrictHenselRes {Z : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    IsSepClosed (IsLocalRing.ResidueField (strictHenselStalk z)) := by
  refine IsSepClosed.of_exists_root _ fun p hp_mon hp_irr hp_sep => ?_
  let R := strictHenselStalk z
  let d := p.natDegree
  have hd_pos : 0 < d := hp_irr.natDegree_pos
  have hlift : ∀ i : Fin d, ∃ c : R, IsLocalRing.residue R c = p.coeff i.1 :=
    fun i => IsLocalRing.residue_surjective (p.coeff i.1)
  let q : Polynomial R :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (hlift i).choose * Polynomial.X ^ i.1
  have hq_mon : q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (hlift i).choose)
        (WithBot.coe_lt_coe.mpr i.2)
  have hq_res : q.map (IsLocalRing.residue R) = p := by
    ext n
    simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    by_cases hlt : n < d
    · rw [if_neg (by omega), zero_add, Finset.sum_eq_single ⟨n, hlt⟩
        (fun i _ hi => by
          have hne : n ≠ i.1 := fun h => hi (Fin.ext h.symm)
          rw [if_neg hne, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, mul_one,
        (hlift ⟨n, hlt⟩).choose_spec]
    · rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega), mul_zero]), add_zero]
      by_cases heq : n = d
      · subst heq; rw [if_pos rfl]; exact hp_mon.leadingCoeff.symm
      · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let pΩ : Polynomial Ω := q.map (strictHenselEval z)
  have hpΩ_eq : pΩ = p.map (strictHenselResToOmega z) := by
    rw [← hq_res, Polynomial.map_map, strictHenselResToOmega_comp]
  have hpΩ_sep : pΩ.Separable := by
    rw [hpΩ_eq]
    exact hp_sep.map
  have hpΩ_deg : 0 < pΩ.natDegree := by
    rw [hpΩ_eq, hp_mon.natDegree_map]
    exact hd_pos
  obtain ⟨qΩ, hqΩ_irr, hqΩ_dvd⟩ :=
    Polynomial.exists_irreducible_of_natDegree_pos hpΩ_deg
  have hqΩ_sep : qΩ.Separable := hpΩ_sep.of_dvd hqΩ_dvd
  have hqΩ_deg1 : qΩ.degree = 1 :=
    IsSepClosed.degree_eq_one_of_irreducible Ω hqΩ_irr hqΩ_sep
  obtain ⟨ω, hωq⟩ := Polynomial.exists_root_of_degree_eq_one hqΩ_deg1
  have hω0 : pΩ.eval ω = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hqΩ_dvd hωq
  have hω1 : pΩ.derivative.eval ω ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hpΩ_sep
    intro hd0
    have := congr_arg (Polynomial.eval ω) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      hω0, hd0, mul_zero, add_zero] at this
    exact zero_ne_one this
  obtain ⟨r, hr0, _⟩ := strictHenselStalk_lift_simple_root z q hq_mon ω hω0 hω1
  refine ⟨IsLocalRing.residue R r, ?_⟩
  rw [← hq_res, ← hom_poly_eval (IsLocalRing.residue R) q r, hr0, map_zero]

/-- 3. Universal morphism `strictHenselStalk x →+* L` from `X = Spec A` into any strictly henselian
local `A`-algebra `L` equipped with an embedding `ι : ResidueField L →+* Ω`. -/
lemma strictHenselStalk_desc {A L Ω : Type u} [CommRing A] [CommRing L]
    [HenselianLocalRing L] [IsSepClosed (IsLocalRing.ResidueField L)]
    [Field Ω] [IsSepClosed Ω] [Algebra A L]
    (hprod_all : ∀ (K : Type u) [Field K] [IsSepClosed K]
      (B : Type u) [CommRing B] [Algebra K B] [Algebra.Etale K B],
      ∃ m : ℕ, Nonempty (B ≃ₐ[K] (ULift.{u} (Fin m) → K)))
    (ι : IsLocalRing.ResidueField L →+* Ω)
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    (hx : (Scheme.Spec.preimage x).unop.hom =
      ι.comp ((IsLocalRing.residue L).comp (algebraMap A L))) :
    ∃ Ξ : strictHenselStalk x →+* L,
      (∀ (W : EtaleNbhd x) (s : (etaleNbhdRings x).obj W),
        ι (IsLocalRing.residue L (Ξ ((colimit.ι (etaleNbhdRings x) W).hom s))) =
          strictHenselEval x ((colimit.ι (etaleNbhdRings x) W).hom s)) ∧
      (let W₀ : EtaleNbhd x :=
          op ⟨MorphismProperty.Over.mk ⊤ (𝟙 (Spec (.of A))) inferInstance,
              Over.homMk x (Category.comp_id x)⟩
        ∀ a : A,
          Ξ ((colimit.ι (etaleNbhdRings x) W₀).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) =
            algebraMap A L a) ∧
      (∀ (Θ : L →+* strictHenselStalk x),
        Θ.comp (algebraMap A L) =
          ((Scheme.ΓSpecIso (.of A)).inv ≫
            colimit.ι (etaleNbhdRings x)
              (op ⟨MorphismProperty.Over.mk ⊤ (𝟙 (Spec (.of A))) inferInstance,
                   Over.homMk x (Category.comp_id x)⟩)).hom →
        (strictHenselEval x).comp Θ = ι.comp (IsLocalRing.residue L) →
        Θ.comp Ξ = RingHom.id (strictHenselStalk x)) := by
  let pt : Spec (.of Ω) := ⟨⊥, Ideal.isPrime_bot⟩
  let xhom : CommRingCat.of A ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage x).unop
  have liftAffine : ∀ (D : CommRingCat.{u}) (fD : Spec D ⟶ Spec (.of A)) (hEt : Etale fD)
      (uD : Spec (.of Ω) ⟶ Spec D) (huD : uD ≫ fD = x),
      ∃! σ : D ⟶ CommRingCat.of L,
        (Scheme.Spec.preimage fD).unop ≫ σ = CommRingCat.ofHom (algebraMap A L) ∧
        ι.comp ((IsLocalRing.residue L).comp σ.hom) = (Scheme.Spec.preimage uD).unop.hom := by
    intro D fD hEt uD huD
    let φ : CommRingCat.of A ⟶ D := (Scheme.Spec.preimage fD).unop
    have hφ : Spec.map φ = fD := Scheme.Spec.map_preimage fD
    have : Etale (Spec.map φ) := by rw [hφ]; exact hEt
    let _ : Algebra A D := φ.hom.toAlgebra
    have : Algebra.Etale A D :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
    let v : D ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage uD).unop
    have hv_comp : φ ≫ v = xhom := by
      apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
      change Spec.map (φ ≫ v) = Spec.map xhom
      have hv_map : Spec.map v = uD := Scheme.Spec.map_preimage uD
      have hx_map : Spec.map xhom = x := Scheme.Spec.map_preimage x
      rw [Spec.map_comp, hφ, hv_map, hx_map, huD]
    have hv : v.hom.comp (algebraMap A D) =
        ι.comp ((IsLocalRing.residue L).comp (algebraMap A L)) := by
      rw [← hx]
      ext a
      exact ConcreteCategory.congr_hom hv_comp a
    obtain ⟨σa, hσa, hσa_uniq⟩ :=
      henselian_lift_etale_over (hprod_all (IsLocalRing.ResidueField L)) ι D v.hom hv
    refine ⟨CommRingCat.ofHom σa.toRingHom, ⟨?_, hσa⟩, fun σ' ⟨h1, h2⟩ => ?_⟩
    · ext a; exact σa.commutes a
    · let σ'a : D →ₐ[A] L := ⟨σ'.hom, fun a => ConcreteCategory.congr_hom h1 a⟩
      have heq := hσa_uniq σ'a h2
      ext d; exact AlgHom.congr_fun heq d
  have hchoice : ∀ W : EtaleNbhd x,
      ∃ (V : W.unop.1.left.Opens), IsAffineOpen V ∧ W.unop.2.left pt ∈ V := fun W => by
    obtain ⟨_, ⟨V, hVaff, rfl⟩, hVpt, _⟩ :=
      W.unop.1.left.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (W.unop.2.left pt)) isOpen_univ
    exact ⟨V, hVaff, hVpt⟩
  let appOf : ∀ (W : EtaleNbhd x) (V : W.unop.1.left.Opens) (hVaff : IsAffineOpen V)
      (hVpt : W.unop.2.left pt ∈ V),
      (etaleNbhdRings x).obj W ⟶ CommRingCat.of L := fun W V hVaff hVpt =>
    have : Etale W.unop.1.hom := W.unop.1.prop
    have : IsAffineOpen V := hVaff
    have hrange := range_sub_affine W.unop.2.left pt hVaff hVpt
    let uV := IsOpenImmersion.lift hVaff.fromSpec W.unop.2.left hrange
    have huV : uV ≫ hVaff.fromSpec ≫ W.unop.1.hom = x := by
      exact ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _))).trans W.unop.2.w
    W.unop.1.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫
      (liftAffine Γ(W.unop.1.left, V) (hVaff.fromSpec ≫ W.unop.1.hom) inferInstance uV huV).choose
  have happ_nat : ∀ {W₁ W₂ : EtaleNbhd x} (g : W₁ ⟶ W₂)
      (V₁ : W₁.unop.1.left.Opens) (hV₁ : IsAffineOpen V₁) (hp₁ : W₁.unop.2.left pt ∈ V₁)
      (V₂ : W₂.unop.1.left.Opens) (hV₂ : IsAffineOpen V₂) (hp₂ : W₂.unop.2.left pt ∈ V₂),
      (etaleNbhdRings x).map g ≫ appOf W₂ V₂ hV₂ hp₂ = appOf W₁ V₁ hV₁ hp₁ := by
    intro W₁ W₂ g V₁ hV₁ hp₁ V₂ hV₂ hp₂
    have hg_pt : g.unop.1.left (W₂.unop.2.left pt) = W₁.unop.2.left pt := by
      change (W₂.unop.2.left ≫ g.unop.1.left) pt = W₁.unop.2.left pt
      exact congr_arg (fun h : Spec (.of Ω) ⟶ W₁.unop.1.left => h pt)
        (congr_arg CommaMorphism.left g.unop.2)
    let Ucap : W₂.unop.1.left.Opens := V₂ ⊓ (g.unop.1.left ⁻¹ᵁ V₁)
    have hp_cap : W₂.unop.2.left pt ∈ Ucap := ⟨hp₂, by change g.unop.1.left _ ∈ V₁; rwa [hg_pt]⟩
    obtain ⟨_, ⟨V₃, hV₃, rfl⟩, hp₃, hle₃⟩ :=
      W₂.unop.1.left.isBasis_affineOpens.exists_subset_of_mem_open
        hp_cap Ucap.isOpen
    have hle₂ : V₃ ≤ V₂ := fun z hz => (hle₃ hz).1
    have hle₁ : V₃ ≤ g.unop.1.left ⁻¹ᵁ V₁ := fun z hz => (hle₃ hz).2
    have : IsAffineOpen V₁ := hV₁
    have : IsAffineOpen V₂ := hV₂
    have : IsAffineOpen V₃ := hV₃
    have : Etale W₁.unop.1.hom := W₁.unop.1.prop
    have : Etale W₂.unop.1.hom := W₂.unop.1.prop
    have : IsOpenImmersion hV₁.fromSpec := IsOpenImmersion.comp hV₁.isoSpec.inv (Scheme.Opens.ι V₁)
    have : IsOpenImmersion hV₂.fromSpec := IsOpenImmersion.comp hV₂.isoSpec.inv (Scheme.Opens.ι V₂)
    have : IsOpenImmersion hV₃.fromSpec := IsOpenImmersion.comp hV₃.isoSpec.inv (Scheme.Opens.ι V₃)
    have hr1 := range_sub_affine W₁.unop.2.left pt hV₁ hp₁
    have hr2 := range_sub_affine W₂.unop.2.left pt hV₂ hp₂
    have hr3 := range_sub_affine W₂.unop.2.left pt hV₃ hp₃
    let u₁ := IsOpenImmersion.lift hV₁.fromSpec W₁.unop.2.left hr1
    let u₂ := IsOpenImmersion.lift hV₂.fromSpec W₂.unop.2.left hr2
    let u₃ := IsOpenImmersion.lift hV₃.fromSpec W₂.unop.2.left hr3
    have hu₁ : u₁ ≫ hV₁.fromSpec ≫ W₁.unop.1.hom = x := by
      exact ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _))).trans W₁.unop.2.w
    have hu₂ : u₂ ≫ hV₂.fromSpec ≫ W₂.unop.1.hom = x := by
      exact ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _))).trans W₂.unop.2.w
    have hu₃ : u₃ ≫ hV₃.fromSpec ≫ W₂.unop.1.hom = x := by
      exact ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _))).trans W₂.unop.2.w
    let σ₁ := (liftAffine Γ(W₁.unop.1.left, V₁) _ inferInstance u₁ hu₁).choose
    let hσ₁ := (liftAffine Γ(W₁.unop.1.left, V₁) _ inferInstance u₁ hu₁).choose_spec
    let σ₂ := (liftAffine Γ(W₂.unop.1.left, V₂) _ inferInstance u₂ hu₂).choose
    let hσ₂ := (liftAffine Γ(W₂.unop.1.left, V₂) _ inferInstance u₂ hu₂).choose_spec
    let σ₃ := (liftAffine Γ(W₂.unop.1.left, V₃) _ inferInstance u₃ hu₃).choose
    let hσ₃ := (liftAffine Γ(W₂.unop.1.left, V₃) _ inferInstance u₃ hu₃).choose_spec
    let r₂₃ : Γ(W₂.unop.1.left, V₂) ⟶ Γ(W₂.unop.1.left, V₃) :=
      W₂.unop.1.left.presheaf.map (homOfLE hle₂).op
    have hSpec₂₃ : Spec.map r₂₃ ≫ hV₂.fromSpec = hV₃.fromSpec :=
      hV₂.map_fromSpec hV₃ (homOfLE hle₂).op
    have hu₂₃ : u₃ ≫ Spec.map r₂₃ = u₂ := by
      have hI2 : IsOpenImmersion hV₂.fromSpec := IsOpenImmersion.comp hV₂.isoSpec.inv (Scheme.Opens.ι V₂)
      apply (@cancel_mono _ _ _ _ _ hV₂.fromSpec inferInstance).mp
      have hf3 : u₃ ≫ hV₃.fromSpec = W₂.unop.2.left :=
        IsOpenImmersion.lift_fac hV₃.fromSpec W₂.unop.2.left hr3
      have hf2 : u₂ ≫ hV₂.fromSpec = W₂.unop.2.left :=
        @IsOpenImmersion.lift_fac _ _ _ hV₂.fromSpec W₂.unop.2.left ‹_› hr2
      exact ((Category.assoc _ _ _).trans (congr_arg (u₃ ≫ ·) hSpec₂₃)).trans (hf3.trans hf2.symm)
    have hσ₂₃ : r₂₃ ≫ σ₃ = σ₂ := by
      apply hσ₂.2
      refine ⟨?_, ?_⟩
      · have hpre : (Scheme.Spec.preimage (hV₂.fromSpec ≫ W₂.unop.1.hom)).unop ≫ r₂₃ =
            (Scheme.Spec.preimage (hV₃.fromSpec ≫ W₂.unop.1.hom)).unop := by
          apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
          exact (Spec.map_comp _ r₂₃).trans
            (((congr_arg (Spec.map r₂₃ ≫ ·) (Scheme.Spec.map_preimage _)).trans
              ((Category.assoc _ _ _).symm.trans
                (congr_arg (· ≫ W₂.unop.1.hom) hSpec₂₃))).trans
              (Scheme.Spec.map_preimage _).symm)
        rw [← Category.assoc, hpre, hσ₃.1.1]
      · have hpre : r₂₃ ≫ (Scheme.Spec.preimage u₃).unop = (Scheme.Spec.preimage u₂).unop := by
          apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
          exact (Spec.map_comp r₂₃ _).trans
            (((congr_arg (· ≫ Spec.map r₂₃) (Scheme.Spec.map_preimage u₃)).trans hu₂₃).trans
              (Scheme.Spec.map_preimage u₂).symm)
        ext d
        change (ι.comp ((IsLocalRing.residue L).comp σ₃.hom)) (r₂₃.hom d) = _
        rw [hσ₃.1.2]
        exact ConcreteCategory.congr_hom hpre d
    let r₁₃ : Γ(W₁.unop.1.left, V₁) ⟶ Γ(W₂.unop.1.left, V₃) :=
      g.unop.1.left.app V₁ ≫ W₂.unop.1.left.presheaf.map (homOfLE hle₁).op
    have hSpec₁₃' : Spec.map r₁₃ ≫ hV₁.fromSpec = hV₃.fromSpec ≫ g.unop.1.left := by
      have h1 : hV₃.fromSpec ≫ g.unop.1.left =
          Spec.map r₁₃ ≫ hV₁.fromSpec :=
        (IsAffineOpen.SpecMap_appLE_fromSpec g.unop.1.left hV₁ hV₃ hle₁).symm
      exact h1.symm
    have hu₁₃ : u₃ ≫ Spec.map r₁₃ = u₁ := by
      have hI1 : IsOpenImmersion hV₁.fromSpec := IsOpenImmersion.comp hV₁.isoSpec.inv (Scheme.Opens.ι V₁)
      apply (@cancel_mono _ _ _ _ _ hV₁.fromSpec inferInstance).mp
      have sA : (u₃ ≫ Spec.map r₁₃) ≫ hV₁.fromSpec = u₃ ≫ hV₃.fromSpec ≫ g.unop.1.left :=
        (Category.assoc _ _ _).trans (congr_arg (u₃ ≫ ·) hSpec₁₃')
      have sB : u₃ ≫ hV₃.fromSpec ≫ g.unop.1.left = (u₃ ≫ hV₃.fromSpec) ≫ g.unop.1.left :=
        (Category.assoc _ _ _).symm
      have hf3 : u₃ ≫ hV₃.fromSpec = W₂.unop.2.left :=
        IsOpenImmersion.lift_fac hV₃.fromSpec W₂.unop.2.left hr3
      have hf1 : u₁ ≫ hV₁.fromSpec = W₁.unop.2.left :=
        @IsOpenImmersion.lift_fac _ _ _ hV₁.fromSpec W₁.unop.2.left ‹_› hr1
      have sC : (u₃ ≫ hV₃.fromSpec) ≫ g.unop.1.left = u₁ ≫ hV₁.fromSpec :=
        ((congr_arg (· ≫ g.unop.1.left) hf3).trans
          (congr_arg CommaMorphism.left g.unop.2)).trans hf1.symm
      exact (sA.trans sB).trans sC
    have hσ₁₃ : r₁₃ ≫ σ₃ = σ₁ := by
      apply hσ₁.2
      refine ⟨?_, ?_⟩
      · have hpre : (Scheme.Spec.preimage (hV₁.fromSpec ≫ W₁.unop.1.hom)).unop ≫ r₁₃ =
            (Scheme.Spec.preimage (hV₃.fromSpec ≫ W₂.unop.1.hom)).unop := by
          apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
          exact (Spec.map_comp _ r₁₃).trans
            (((congr_arg (Spec.map r₁₃ ≫ ·) (Scheme.Spec.map_preimage _)).trans
              (((Category.assoc _ _ _).symm.trans
                (congr_arg (· ≫ W₁.unop.1.hom) hSpec₁₃')).trans
                ((Category.assoc _ _ _).trans
                  (congr_arg (hV₃.fromSpec ≫ ·) (MorphismProperty.Over.w g.unop.1))))).trans
              (Scheme.Spec.map_preimage _).symm)
        rw [← Category.assoc, hpre, hσ₃.1.1]
      · have hpre : r₁₃ ≫ (Scheme.Spec.preimage u₃).unop = (Scheme.Spec.preimage u₁).unop := by
          apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
          exact (Spec.map_comp r₁₃ _).trans
            (((congr_arg (· ≫ Spec.map r₁₃) (Scheme.Spec.map_preimage u₃)).trans hu₁₃).trans
              (Scheme.Spec.map_preimage u₁).symm)
        ext d
        change (ι.comp ((IsLocalRing.residue L).comp σ₃.hom)) (r₁₃.hom d) = _
        rw [hσ₃.1.2]
        exact ConcreteCategory.congr_hom hpre d
    change g.unop.1.left.appTop ≫ W₂.unop.1.left.presheaf.map (homOfLE le_top).op ≫ σ₂ =
      W₁.unop.1.left.presheaf.map (homOfLE le_top).op ≫ σ₁
    rw [← hσ₂₃, ← hσ₁₃, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc, ← Functor.map_comp]
    change g.unop.1.left.appTop ≫ W₂.unop.1.left.presheaf.map (homOfLE (le_top : V₃ ≤ ⊤)).op =
      (W₁.unop.1.left.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op ≫ g.unop.1.left.app V₁) ≫
        W₂.unop.1.left.presheaf.map (homOfLE hle₁).op
    have hnat : W₁.unop.1.left.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op ≫
        g.unop.1.left.app V₁ =
        g.unop.1.left.appTop ≫ W₂.unop.1.left.presheaf.map (homOfLE (le_top : g.unop.1.left ⁻¹ᵁ V₁ ≤ ⊤)).op :=
      g.unop.1.left.naturality (homOfLE (le_top : V₁ ≤ ⊤)).op
    rw [hnat, Category.assoc, ← Functor.map_comp]
    rfl
  let coc : Cocone (etaleNbhdRings x) :=
    { pt := CommRingCat.of L
      ι :=
        { app := fun W =>
            appOf W (hchoice W).choose (hchoice W).choose_spec.1 (hchoice W).choose_spec.2
          naturality := fun W₁ W₂ g =>
            (happ_nat g (hchoice W₁).choose (hchoice W₁).choose_spec.1 (hchoice W₁).choose_spec.2
              (hchoice W₂).choose (hchoice W₂).choose_spec.1 (hchoice W₂).choose_spec.2).trans
              (Category.comp_id _).symm } }
  let Ξc : strictHenselStalk x ⟶ CommRingCat.of L := colimit.desc (etaleNbhdRings x) coc
  refine ⟨Ξc.hom, ?_, ?_, ?_⟩
  · intro W s
    let V := (hchoice W).choose
    have hV : IsAffineOpen V := (hchoice W).choose_spec.1
    have hp : W.unop.2.left pt ∈ V := (hchoice W).choose_spec.2
    have : IsAffineOpen V := hV
    have : Etale W.unop.1.hom := W.unop.1.prop
    have hr := range_sub_affine W.unop.2.left pt hV hp
    let uV := IsOpenImmersion.lift hV.fromSpec W.unop.2.left hr
    have huV : uV ≫ hV.fromSpec ≫ W.unop.1.hom = x := by
      exact ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _))).trans W.unop.2.w
    have hspec := (liftAffine Γ(W.unop.1.left, V) _ inferInstance uV huV).choose_spec.1.2
    have hval : Ξc.hom ((colimit.ι (etaleNbhdRings x) W).hom s) = (appOf W V hV hp).hom s :=
      ConcreteCategory.congr_hom (colimit.ι_desc coc W) s
    refine (congr_arg (fun z => ι (IsLocalRing.residue L z)) hval).trans ?_
    refine ((RingHom.congr_fun hspec ((W.unop.1.left.presheaf.map (homOfLE le_top).op).hom s)).trans ?_).trans
      (strictHenselEval_ι x W s).symm
    have hfac : uV ≫ hV.fromSpec = W.unop.2.left := IsOpenImmersion.lift_fac _ _ _
    have hmap : W.unop.1.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫
        (Scheme.Spec.preimage uV).unop =
        W.unop.2.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom := by
      let rV := W.unop.1.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      let vU := (Scheme.Spec.preimage uV).unop
      have hfrom : hV.fromSpec.appTop =
          rV ≫ (Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv := hV.fromSpec_app_of_le ⊤ le_top
      have hnat : (Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv ≫
          (uV.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) = vU := by
        have h1 := spec_ΓSpecIso_nat vU
        have h2 : (Spec.map vU).appTop = uV.appTop :=
          congr_arg Scheme.Hom.appTop (Scheme.Spec.map_preimage uV)
        exact (congr_arg ((Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv ≫ ·)
          (congr_arg (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom) h2.symm)).trans h1
      have hs1 : rV ≫ vU = hV.fromSpec.appTop ≫ (uV.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) :=
        (congr_arg (rV ≫ ·) hnat.symm).trans
          ((Category.assoc rV _ _).symm.trans (congr_arg (· ≫ _) hfrom.symm))
      have hs2 : hV.fromSpec.appTop ≫ (uV.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) =
          W.unop.2.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom :=
        (Category.assoc hV.fromSpec.appTop uV.appTop _).symm.trans
          (congr_arg (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom)
            ((Scheme.Hom.comp_appTop uV hV.fromSpec).symm.trans
              (congr_arg Scheme.Hom.appTop hfac)))
      exact hs1.trans hs2
    exact ConcreteCategory.congr_hom hmap s
  · intro W₀ a
    have htop : IsAffineOpen (⊤ : (Spec (.of A)).Opens) := isAffineOpen_top (Spec (.of A))
    have hpt : W₀.unop.2.left pt ∈ (⊤ : (Spec (.of A)).Opens) := trivial
    have heq : coc.ι.app W₀ = appOf W₀ ⊤ htop hpt := by
      have hn := happ_nat (𝟙 W₀) (hchoice W₀).choose (hchoice W₀).choose_spec.1
        (hchoice W₀).choose_spec.2 ⊤ htop hpt
      have hid : (etaleNbhdRings x).map (𝟙 W₀) = 𝟙 _ := (etaleNbhdRings x).map_id W₀
      exact hn.symm.trans ((congr_arg (· ≫ appOf W₀ ⊤ htop hpt) hid).trans (Category.id_comp _))
    have hval : Ξc.hom ((colimit.ι (etaleNbhdRings x) W₀).hom
        ((Scheme.ΓSpecIso (.of A)).inv.hom a)) =
        ((Scheme.ΓSpecIso (.of A)).inv ≫ appOf W₀ ⊤ htop hpt).hom a := by
      rw [← heq]
      exact ConcreteCategory.congr_hom
        ((Scheme.ΓSpecIso (.of A)).inv ≫= colimit.ι_desc coc W₀) a
    rw [hval]
    let T : (Spec (.of A)).Opens := ⊤
    have : IsAffineOpen T := htop
    have hr := range_sub_affine x pt htop trivial
    let uT := IsOpenImmersion.lift htop.fromSpec x hr
    have huT : uT ≫ htop.fromSpec ≫ 𝟙 (Spec (.of A)) = x := by
      rw [Category.comp_id]; exact IsOpenImmersion.lift_fac _ _ _
    have hspec1 := (liftAffine Γ(Spec (.of A), T) _ inferInstance uT huT).choose_spec.1.1
    have hpre : (Scheme.Spec.preimage (htop.fromSpec ≫ 𝟙 (Spec (.of A)))).unop =
        (Scheme.ΓSpecIso (.of A)).inv := by
      apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
      refine (Scheme.Spec.map_preimage _).trans ((Category.comp_id _).trans ?_)
      have htop_eq : htop.fromSpec = (Spec (.of A)).isoSpec.inv := IsAffineOpen.fromSpec_top
      have hiso_inv : (Spec (.of A)).isoSpec.inv = Spec.map (Scheme.ΓSpecIso (.of A)).inv :=
        (cancel_epi (Spec (.of A)).isoSpec.hom).mp
          ((Spec (.of A)).isoSpec.hom_inv_id.trans
            (toSpecΓ_SpecMap_ΓSpecIso_inv (.of A)).symm)
      exact htop_eq.trans hiso_inv
    have hcomp : (Scheme.ΓSpecIso (.of A)).inv ≫ appOf W₀ ⊤ htop hpt =
        CommRingCat.ofHom (algebraMap A L) := by
      let σT := (liftAffine Γ(Spec (.of A), T) (htop.fromSpec ≫ 𝟙 (Spec (.of A)))
        inferInstance uT huT).choose
      have hid : (Spec (.of A)).presheaf.map (homOfLE (le_top : T ≤ ⊤)).op = 𝟙 _ :=
        (Spec (.of A)).presheaf.map_id (op T)
      have ha1 : (Spec (.of A)).presheaf.map (homOfLE (le_top : T ≤ ⊤)).op ≫ σT = σT :=
        (congr_arg (· ≫ σT) hid).trans (Category.id_comp σT)
      exact (congr_arg ((Scheme.ΓSpecIso (.of A)).inv ≫ ·) ha1).trans
        ((congr_arg (· ≫ σT) hpre.symm).trans hspec1)
    exact ConcreteCategory.congr_hom hcomp a
  · intro Θ hΘA hΘev
    let W₀ : EtaleNbhd x :=
      op ⟨MorphismProperty.Over.mk ⊤ (𝟙 (Spec (.of A))) inferInstance,
          Over.homMk x (Category.comp_id x)⟩
    let ιRX : A →+* strictHenselStalk x :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ colimit.ι (etaleNbhdRings x) W₀).hom
    let _ : Algebra A (strictHenselStalk x) := ιRX.toAlgebra
    have hcomp_id : Ξc ≫ CommRingCat.ofHom Θ = 𝟙 (strictHenselStalk x) := by
      apply colimit.hom_ext
      intro W
      refine (((Category.assoc (colimit.ι (etaleNbhdRings x) W) Ξc (CommRingCat.ofHom Θ)).symm.trans
        (congr_arg (· ≫ CommRingCat.ofHom Θ) (colimit.ι_desc coc W))).trans
        (?_ : coc.ι.app W ≫ CommRingCat.ofHom Θ = colimit.ι (etaleNbhdRings x) W)).trans
        (Category.comp_id _).symm
      let V := (hchoice W).choose
      have hV : IsAffineOpen V := (hchoice W).choose_spec.1
      have hp : W.unop.2.left pt ∈ V := (hchoice W).choose_spec.2
      have : IsAffineOpen V := hV
      have : IsOpenImmersion hV.fromSpec := IsOpenImmersion.comp hV.isoSpec.inv (Scheme.Opens.ι V)
      have : Etale W.unop.1.hom := W.unop.1.prop
      have hr : Set.range W.unop.2.left ⊆ Set.range hV.fromSpec :=
        range_sub_affine W.unop.2.left pt hV hp
      let uV := IsOpenImmersion.lift hV.fromSpec W.unop.2.left hr
      have hfacV : uV ≫ hV.fromSpec = W.unop.2.left :=
        IsOpenImmersion.lift_fac hV.fromSpec W.unop.2.left hr
      have huV : uV ≫ hV.fromSpec ≫ W.unop.1.hom = x :=
        ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) hfacV)).trans W.unop.2.w
      let fV : Spec Γ(W.unop.1.left, V) ⟶ Spec (.of A) := hV.fromSpec ≫ W.unop.1.hom
      let WV : EtaleNbhd x :=
        op ⟨MorphismProperty.Over.mk ⊤ fV inferInstance, Over.homMk uV huV⟩
      let gV : W ⟶ WV :=
        op (CategoryOfElements.homMk WV.unop W.unop
          (MorphismProperty.Over.homMk hV.fromSpec rfl)
          (Over.OverMorphism.ext hfacV))
      let g₀ : W₀ ⟶ WV :=
        op (CategoryOfElements.homMk WV.unop W₀.unop
          (MorphismProperty.Over.homMk fV (Category.comp_id fV))
          (Over.OverMorphism.ext huV))
      let σV := (liftAffine Γ(W.unop.1.left, V) fV inferInstance uV huV).choose
      have hσV := (liftAffine Γ(W.unop.1.left, V) fV inferInstance uV huV).choose_spec.1
      let φV : CommRingCat.of A ⟶ Γ(W.unop.1.left, V) := (Scheme.Spec.preimage fV).unop
      have hφV : Spec.map φV = fV := Scheme.Spec.map_preimage fV
      have : Etale (Spec.map φV) := by rw [hφV]; infer_instance
      let _ : Algebra A Γ(W.unop.1.left, V) := φV.hom.toAlgebra
      have : Algebra.Etale A Γ(W.unop.1.left, V) :=
        RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
      let vV : Γ(W.unop.1.left, V) ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage uV).unop
      have hvV : vV.hom.comp (algebraMap A Γ(W.unop.1.left, V)) =
          (strictHenselResToOmega x).comp
            ((IsLocalRing.residue (strictHenselStalk x)).comp
              (algebraMap A (strictHenselStalk x))) := by
        ext a
        have hcomp : φV ≫ vV = xhom := (spec_preimage_comp uV fV).trans
          (congr_arg (fun g => (Scheme.Spec.preimage g).unop) huV)
        have h1 : vV.hom (φV.hom a) = xhom.hom a := ConcreteCategory.congr_hom hcomp a
        have h2 : xhom.hom a = ((strictHenselEval x).comp Θ) (algebraMap A L a) :=
          (RingHom.congr_fun hx a).trans (RingHom.congr_fun hΘev.symm (algebraMap A L a))
        have h3 : strictHenselEval x (Θ (algebraMap A L a)) = strictHenselEval x (ιRX a) :=
          congr_arg (strictHenselEval x) (RingHom.congr_fun hΘA a)
        exact (h1.trans h2).trans h3
      obtain ⟨_, _, huniqRX⟩ :=
        henselian_lift_etale_over
          (hprod_all (IsLocalRing.ResidueField (strictHenselStalk x)))
          (strictHenselResToOmega x) Γ(W.unop.1.left, V) vV.hom hvV
      let α₁ : Γ(W.unop.1.left, V) →ₐ[A] strictHenselStalk x :=
        ⟨Θ.comp σV.hom, fun a => by
          change Θ ((φV ≫ σV).hom a) = ιRX a
          rw [hσV.1]
          exact RingHom.congr_fun hΘA a⟩
      let κV : Γ(W.unop.1.left, V) ⟶ strictHenselStalk x :=
        (Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv ≫ colimit.ι (etaleNbhdRings x) WV
      let α₂ : Γ(W.unop.1.left, V) →ₐ[A] strictHenselStalk x :=
        ⟨κV.hom, fun a => by
          have hnat : φV ≫ (Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv =
              (Scheme.ΓSpecIso (.of A)).inv ≫ fV.appTop := by
            rw [← hφV]; exact spec_ΓSpecIso_inv_nat φV
          have h1 := ConcreteCategory.congr_hom (hnat =≫ colimit.ι (etaleNbhdRings x) WV) a
          have h2 := ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings x) g₀)
            ((Scheme.ΓSpecIso (.of A)).inv.hom a)
          exact h1.trans h2⟩
      have hα₁ : (strictHenselResToOmega x).comp
          ((IsLocalRing.residue (strictHenselStalk x)).comp α₁.toRingHom) = vV.hom := by
        change ((strictHenselEval x).comp Θ).comp σV.hom = vV.hom
        rw [hΘev]
        exact hσV.2
      have hα₂ : (strictHenselResToOmega x).comp
          ((IsLocalRing.residue (strictHenselStalk x)).comp α₂.toRingHom) = vV.hom := by
        ext d
        change strictHenselEval x ((colimit.ι (etaleNbhdRings x) WV).hom
          ((Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv.hom d)) = vV.hom d
        refine (strictHenselEval_ι x WV _).trans ?_
        have hnat : (Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv ≫
            uV.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = vV := by
          have hvVm : Spec.map vV = uV := Scheme.Spec.map_preimage uV
          rw [← hvVm]; exact spec_ΓSpecIso_nat vV
        exact ConcreteCategory.congr_hom hnat d
      have hαeq : α₁ = α₂ := (huniqRX α₁ hα₁).trans (huniqRX α₂ hα₂).symm
      have hσeq : σV ≫ CommRingCat.ofHom Θ = κV := by
        ext d; exact AlgHom.congr_fun hαeq d
      change (W.unop.1.left.presheaf.map (homOfLE le_top).op ≫ σV) ≫ CommRingCat.ofHom Θ =
        colimit.ι (etaleNbhdRings x) W
      rw [Category.assoc, hσeq]
      have hfrom : hV.fromSpec.appTop =
          W.unop.1.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫
            (Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv := hV.fromSpec_app_of_le ⊤ le_top
      exact ((Category.assoc (W.unop.1.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op)
        (Scheme.ΓSpecIso Γ(W.unop.1.left, V)).inv (colimit.ι (etaleNbhdRings x) WV)).symm.trans
        (congr_arg (· ≫ colimit.ι (etaleNbhdRings x) WV) hfrom.symm)).trans
        (colimit.w (etaleNbhdRings x) gV)
    ext r
    exact ConcreteCategory.congr_hom hcomp_id r

lemma isLocalRing_of_ringEquiv {C R : Type u} [CommRing C] [CommRing R] [IsLocalRing R]
    (e : C ≃+* R) : IsLocalRing C :=
  have : Nontrivial C := e.toEquiv.nontrivial
  IsLocalRing.of_nonunits_add
    (fun a b ha hb hab => by
      have ha' : ¬ IsUnit (e a) := fun h => ha (by simpa using h.map e.symm.toRingHom)
      have hb' : ¬ IsUnit (e b) := fun h => hb (by simpa using h.map e.symm.toRingHom)
      have hab' : ¬ IsUnit (e a + e b) :=
        mem_nonunits_iff.mp ((IsLocalRing.maximalIdeal R).add_mem
          (mem_nonunits_iff.mpr ha') (mem_nonunits_iff.mpr hb'))
      exact hab' (by rw [← map_add]; exact hab.map e.toRingHom))

lemma henselianLocalRing_of_ringEquiv {C R : Type u} [CommRing C] [CommRing R]
    [HenselianLocalRing R] (e : C ≃+* R) : HenselianLocalRing C := by
  let _ : IsLocalRing C := isLocalRing_of_ringEquiv e
  refine { is_henselian := fun f hf a₀ h0 h1 => ?_ }
  have h0' : (f.map e.toRingHom).eval (e a₀) ∈ IsLocalRing.maximalIdeal R := by
    have hpe : e (f.eval a₀) = (f.map e.toRingHom).eval (e a₀) := hom_poly_eval e.toRingHom f a₀
    rw [← hpe]
    refine mem_nonunits_iff.mpr fun hu => ?_
    have : IsUnit (f.eval a₀) := by simpa using hu.map e.symm.toRingHom
    exact mem_nonunits_iff.mp h0 this
  have h1' : IsUnit ((f.map e.toRingHom).derivative.eval (e a₀)) := by
    have hpe : e (f.derivative.eval a₀) = (f.derivative.map e.toRingHom).eval (e a₀) :=
      hom_poly_eval e.toRingHom f.derivative a₀
    rw [Polynomial.derivative_map, ← hpe]
    exact h1.map e.toRingHom
  obtain ⟨r, hr0, hrm⟩ :=
    HenselianLocalRing.is_henselian (f.map e.toRingHom) (hf.map e.toRingHom) (e a₀) h0' h1'
  refine ⟨e.symm r, ?_, ?_⟩
  · apply e.injective
    have hpe : e (f.eval (e.symm r)) = (f.map e.toRingHom).eval r := by
      simpa using hom_poly_eval e.toRingHom f (e.symm r)
    rw [map_zero, hpe]; exact hr0
  · refine mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp hrm ?_
    have := hu.map e.toRingHom
    have heq : e (e.symm r - a₀) = r - e a₀ := by rw [map_sub, e.apply_symm_apply]
    exact heq ▸ this

/-- Residue field equivalence induced by a surjective ring hom `aug : C →+* F` into a field `F`
whose kernel equals the nonunits of `C`. -/
lemma isLocalRing_of_aug {C F : Type u} [CommRing C] [Field F] (aug : C →+* F)
    (hunit : ∀ c : C, IsUnit c ↔ aug c ≠ 0) : IsLocalRing C :=
  have : Nontrivial C := ⟨⟨0, 1, fun h =>
    one_ne_zero ((map_one aug).symm.trans ((congr_arg aug h.symm).trans (map_zero aug)))⟩⟩
  IsLocalRing.of_nonunits_add fun a b ha hb hab => by
    have ha0 : aug a = 0 := Classical.not_not.mp (mt (hunit a).mpr ha)
    have hb0 : aug b = 0 := Classical.not_not.mp (mt (hunit b).mpr hb)
    exact (hunit (a + b)).mp hab (by rw [map_add, ha0, hb0, add_zero])

noncomputable def residueFieldEquivOfAug {C F : Type u} [CommRing C] [IsLocalRing C] [Field F]
    (aug : C →+* F) (hsurj : Function.Surjective aug)
    (hunit : ∀ c : C, IsUnit c ↔ aug c ≠ 0) :
    IsLocalRing.ResidueField C ≃+* F := by
  have hker : RingHom.ker aug = IsLocalRing.maximalIdeal C := by
    ext c
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit, Classical.not_not]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

lemma isSepClosed_of_ringEquiv {F K : Type u} [Field F] [Field K] [IsSepClosed K]
    (e : F ≃+* K) : IsSepClosed F := by
  refine IsSepClosed.of_exists_root _ fun p _ hp_irr hp_sep => ?_
  have hdeg : 0 < (p.map e.toRingHom).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective e.injective]
    exact hp_irr.natDegree_pos
  have hsep : (p.map e.toRingHom).Separable := hp_sep.map
  obtain ⟨q, hq_irr, hq_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdeg
  obtain ⟨ω, hω⟩ := Polynomial.exists_root_of_degree_eq_one
    (IsSepClosed.degree_eq_one_of_irreducible K hq_irr (hsep.of_dvd hq_dvd))
  have hpω : (p.map e.toRingHom).eval ω = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hq_dvd hω
  refine ⟨e.symm ω, e.injective ?_⟩
  have hpe : e (p.eval (e.symm ω)) = (p.map e.toRingHom).eval ω := by
    simpa using hom_poly_eval e.toRingHom p (e.symm ω)
  rw [map_zero, hpe]; exact hpω

/-- Two-variable Hensel lifting over any `HenselianLocalRing R` via `SubmersivePresentation`
(`IsStandardSmoothOfRelativeDimension 0` ⇒ `Algebra.Etale`). -/
lemma hom_mv_eval {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : σ → R) (H : MvPolynomial σ R) :
    φ (MvPolynomial.eval x H) = MvPolynomial.eval (φ ∘ x) (MvPolynomial.map φ H) := by
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp]

lemma pderiv_X_zero_pow {F : Type u} [CommRing F] :
    ∀ n : ℕ, MvPolynomial.pderiv (0 : Fin 2) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ n) =
      (n : MvPolynomial (Fin 2) F) * MvPolynomial.X 0 ^ (n - 1)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Derivation.leibniz, pderiv_X_zero_pow n, MvPolynomial.pderiv_X_self,
        smul_eq_mul, smul_eq_mul, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]
        have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ (n + 1) =
            MvPolynomial.X 0 ^ n * MvPolynomial.X 0 := pow_succ _ n
        rw [hpow]; ring

lemma pderiv_one_C_mul_X0_pow {F : Type u} [CommRing F] (c : F) :
    ∀ n : ℕ, MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ n) = 0
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, ← mul_assoc, Derivation.leibniz, pderiv_one_C_mul_X0_pow c n,
        show MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) = 0
          by simp [MvPolynomial.pderiv_X],
        smul_zero, smul_zero, add_zero]

lemma mvPoly_lift_2x2_henselian {R : Type u} [CommRing R] [HenselianLocalRing R]
    (hlift : ∀ (E : Type u) [CommRing E] [Algebra R E] [Algebra.Etale R E]
      (τ : E →ₐ[R] IsLocalRing.ResidueField R),
      ∃ σ : E →ₐ[R] R, (IsLocalRing.residue R).comp σ.toRingHom = τ.toRingHom)
    (G₀ G₁ : MvPolynomial (Fin 2) R) (r₀ b₀ : R)
    (hG₀ : IsLocalRing.residue R (MvPolynomial.eval ![r₀, b₀] G₀) = 0)
    (hG₁ : IsLocalRing.residue R (MvPolynomial.eval ![r₀, b₀] G₁) = 0)
    (hdet : IsLocalRing.residue R
      (MvPolynomial.eval ![r₀, b₀]
        (MvPolynomial.pderiv 0 G₀ * MvPolynomial.pderiv 1 G₁ -
          MvPolynomial.pderiv 1 G₀ * MvPolynomial.pderiv 0 G₁)) ≠ 0) :
    ∃ a b : R,
      MvPolynomial.eval ![a, b] G₀ = 0 ∧
      MvPolynomial.eval ![a, b] G₁ = 0 ∧
      IsLocalRing.residue R a = IsLocalRing.residue R r₀ := by
  let emb : Fin 2 → Fin 3 := fun i => ⟨i.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h => Fin.ext (Fin.mk.inj h)
  let det₂ : MvPolynomial (Fin 2) R :=
    MvPolynomial.pderiv 0 G₀ * MvPolynomial.pderiv 1 G₁ -
      MvPolynomial.pderiv 1 G₀ * MvPolynomial.pderiv 0 G₁
  let G₀' : MvPolynomial (Fin 3) R := MvPolynomial.rename emb G₀
  let G₁' : MvPolynomial (Fin 3) R := MvPolynomial.rename emb G₁
  let det' : MvPolynomial (Fin 3) R := MvPolynomial.rename emb det₂
  let G₂' : MvPolynomial (Fin 3) R := MvPolynomial.X 2 * det' - 1
  let rel : Fin 3 → MvPolynomial (Fin 3) R := ![G₀', G₁', G₂']
  let I : Ideal (MvPolynomial (Fin 3) R) := Ideal.span (Set.range rel)
  let E : Type u := MvPolynomial (Fin 3) R ⧸ I
  let mkE : MvPolynomial (Fin 3) R →ₐ[R] E := Ideal.Quotient.mkₐ R I
  have hpderiv_emb : ∀ (H : MvPolynomial (Fin 2) R) (i : Fin 2),
      MvPolynomial.pderiv (emb i) (MvPolynomial.rename emb H) =
        MvPolynomial.rename emb (MvPolynomial.pderiv i H) :=
    fun H i => MvPolynomial.pderiv_rename hemb_inj i H
  have hpderiv_two : ∀ H : MvPolynomial (Fin 2) R,
      MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.rename emb H) = 0 := fun H => by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hmem
    have hsub := MvPolynomial.vars_rename emb H hmem
    rw [Finset.mem_image] at hsub
    rcases hsub with ⟨i, _, hi⟩
    have : i.1 = 2 := congr_arg Fin.val hi
    omega
  have hrel_mem : ∀ j : Fin 3, mkE (rel j) = 0 := fun j =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hdet_unit : IsUnit (mkE det') := by
    refine IsUnit.of_mul_eq_one (mkE (MvPolynomial.X 2)) ?_
    have h0 : mkE.toRingHom (MvPolynomial.X 2 * det' - 1) = 0 := hrel_mem 2
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_one, sub_eq_zero] at h0
    exact (mul_comm _ _).trans h0
  let prePres : Algebra.PreSubmersivePresentation R E (Fin 3) (Fin 3) :=
    { __ := Algebra.Generators.ofAlgHom mkE Ideal.Quotient.mk_surjective
      relation := rel
      span_range_relation_eq_ker := by
        have hk : (Algebra.Generators.ofAlgHom mkE Ideal.Quotient.mk_surjective).ker =
            RingHom.ker mkE.toRingHom := Algebra.Generators.ker_ofAlgHom _ _
        rw [hk]
        exact (Ideal.mk_ker (I := I)).symm
      map := id
      map_inj := Function.injective_id }
  have hjac : IsUnit prePres.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have haev : ∀ q : MvPolynomial (Fin 3) R, MvPolynomial.aeval prePres.val q = mkE q := fun q =>
      AlgHom.congr_fun (MvPolynomial.algHom_ext fun r => MvPolynomial.aeval_X prePres.val r) q
    let JM : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) := prePres.jacobiMatrix
    have hcell : ∀ i j : Fin 3, JM i j = MvPolynomial.pderiv i (rel j) :=
      fun i j => prePres.jacobiMatrix_apply i j
    have h20 : JM 2 0 = 0 := (hcell 2 0).trans (hpderiv_two G₀)
    have h21 : JM 2 1 = 0 := (hcell 2 1).trans (hpderiv_two G₁)
    have h22 : JM 2 2 = det' := (hcell 2 2).trans (by
      change MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X 2 * det' - 1) = det'
      have hd0 : MvPolynomial.pderiv (2 : Fin 3) det' = 0 := hpderiv_two det₂
      rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz,
        MvPolynomial.pderiv_X_self, hd0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one])
    have h00 : JM 0 0 = MvPolynomial.rename emb (MvPolynomial.pderiv 0 G₀) :=
      (hcell 0 0).trans (hpderiv_emb G₀ 0)
    have h01 : JM 0 1 = MvPolynomial.rename emb (MvPolynomial.pderiv 0 G₁) :=
      (hcell 0 1).trans (hpderiv_emb G₁ 0)
    have h10 : JM 1 0 = MvPolynomial.rename emb (MvPolynomial.pderiv 1 G₀) :=
      (hcell 1 0).trans (hpderiv_emb G₀ 1)
    have h11 : JM 1 1 = MvPolynomial.rename emb (MvPolynomial.pderiv 1 G₁) :=
      (hcell 1 1).trans (hpderiv_emb G₁ 1)
    have hdetJM : JM.det = det' * det' := by
      rw [Matrix.det_fin_three, h00, h01, h10, h11, h20, h21, h22]
      have hd' : det' =
          MvPolynomial.rename emb (MvPolynomial.pderiv 0 G₀) *
            MvPolynomial.rename emb (MvPolynomial.pderiv 1 G₁) -
          MvPolynomial.rename emb (MvPolynomial.pderiv 1 G₀) *
            MvPolynomial.rename emb (MvPolynomial.pderiv 0 G₁) := by
        simp only [det', det₂, map_sub, map_mul]
      rw [hd']; ring
    have hjval : MvPolynomial.aeval prePres.val JM.det = mkE JM.det := haev JM.det
    exact (congr_arg IsUnit ((hjval.trans (congr_arg mkE hdetJM)).trans
      (map_mul mkE det' det'))).mpr (hdet_unit.mul hdet_unit)
  let pres : Algebra.SubmersivePresentation R E (Fin 3) (Fin 3) :=
    { __ := prePres
      jacobian_isUnit := hjac }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R E :=
    pres.isStandardSmoothOfRelativeDimension (by
      simp [Algebra.Presentation.dimension])
  have : Algebra.Etale R E := inferInstance
  let F := IsLocalRing.ResidueField R
  let dF : F := IsLocalRing.residue R (MvPolynomial.eval ![r₀, b₀] det₂)
  let ptF : Fin 3 → F := ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀, dF⁻¹]
  have haeval_emb : ∀ H : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval ptF (MvPolynomial.rename emb H) =
        IsLocalRing.residue R (MvPolynomial.eval ![r₀, b₀] H) := fun H => by
    rw [MvPolynomial.aeval_rename]
    have hfun : ptF ∘ emb = IsLocalRing.residue R ∘ ![r₀, b₀] := by
      funext i; fin_cases i <;> rfl
    rw [hfun, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (hom_mv_eval (IsLocalRing.residue R) ![r₀, b₀] H).symm
  let τ : E →ₐ[R] F :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval ptF) (by
      intro p hp
      have hle : I ≤ RingHom.ker (MvPolynomial.aeval ptF).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        fin_cases j
        · change MvPolynomial.aeval ptF G₀' = 0
          rw [haeval_emb G₀, hG₀]
        · change MvPolynomial.aeval ptF G₁' = 0
          rw [haeval_emb G₁, hG₁]
        · change MvPolynomial.aeval ptF G₂' = 0
          simp only [G₂', map_sub, map_mul, map_one, MvPolynomial.aeval_X]
          change dF⁻¹ * MvPolynomial.aeval ptF det' - 1 = 0
          rw [haeval_emb det₂]
          change dF⁻¹ * dF - 1 = 0
          rw [inv_mul_cancel₀ hdet, sub_self]
      exact hle hp)
  obtain ⟨σ, hσ⟩ := hlift E τ
  let a : R := σ (mkE (MvPolynomial.X 0))
  let b : R := σ (mkE (MvPolynomial.X 1))
  have heval_ab : ∀ H : MvPolynomial (Fin 2) R,
      MvPolynomial.eval ![a, b] H = σ (mkE (MvPolynomial.rename emb H)) := fun H => by
    have hcomp : MvPolynomial.eval ![a, b] H =
        ((σ.comp mkE).comp (MvPolynomial.rename emb)) H := by
      have heq : MvPolynomial.aeval ![a, b] =
          (σ.comp mkE).comp (MvPolynomial.rename emb) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [MvPolynomial.aeval_X, MvPolynomial.rename_X, emb, a, b]
      exact AlgHom.congr_fun heq H
    exact hcomp
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [heval_ab G₀, show mkE G₀' = 0 from hrel_mem 0, map_zero]
  · rw [heval_ab G₁, show mkE G₁' = 0 from hrel_mem 1, map_zero]
  · change ((IsLocalRing.residue R).comp σ.toRingHom) (mkE (MvPolynomial.X 0)) = _
    rw [hσ]
    change MvPolynomial.aeval ptF (MvPolynomial.X 0) = _
    rw [MvPolynomial.aeval_X]
    rfl

/-- Henselianness of a two-generator local `R`-algebra `C = ι(R) + ι(R) · u` over a Henselian
local ring `R` where `u ^ m = ι (rm m)` with `rm m ∈ maximalIdeal R` for every `m ≥ 2` and an
augmentation `aug : C →+* ResidueField R` satisfies `aug (ι r) = residue R r`, `aug u = 0`. -/
lemma henselian_of_cusp_ext {R C : Type u} [CommRing R] [HenselianLocalRing R]
    [CommRing C] [Algebra R C]
    (hlift : ∀ (E : Type u) [CommRing E] [Algebra R E] [Algebra.Etale R E]
      (τ : E →ₐ[R] IsLocalRing.ResidueField R),
      ∃ σ : E →ₐ[R] R, (IsLocalRing.residue R).comp σ.toRingHom = τ.toRingHom)
    (u : C) (rm : ℕ → R)
    (hspan : ∀ z : C, ∃ a b : R, z = algebraMap R C a + algebraMap R C b * u)
    (hum : ∀ m : ℕ, 2 ≤ m → u ^ m = algebraMap R C (rm m))
    (hrm : ∀ m : ℕ, 2 ≤ m → IsLocalRing.residue R (rm m) = 0)
    (aug : C →+* IsLocalRing.ResidueField R)
    (haug_alg : ∀ r : R, aug (algebraMap R C r) = IsLocalRing.residue R r)
    (haug_u : aug u = 0) :
    ∃ _ : HenselianLocalRing C,
      IsLocalRing.maximalIdeal C = RingHom.ker aug := by
  have hunit : ∀ z : C, IsUnit z ↔ aug z ≠ 0 := fun z => by
    refine ⟨fun hz h0 => (hz.map aug).ne_zero h0, fun hne => ?_⟩
    obtain ⟨a, b, rfl⟩ := hspan z
    have hza : IsLocalRing.residue R a ≠ 0 := by
      rwa [map_add, map_mul, haug_alg, haug_u, mul_zero, add_zero] at hne
    have hprod_res : IsLocalRing.residue R (a ^ 2 - b ^ 2 * rm 2) ≠ 0 := by
      rw [map_sub, map_mul, hrm 2 (by omega), mul_zero, sub_zero, map_pow]
      exact pow_ne_zero 2 hza
    have hprod_unit : IsUnit (a ^ 2 - b ^ 2 * rm 2) := by
      by_contra hnu
      exact hprod_res ((IsLocalRing.residue_eq_zero_iff _).mpr (mem_nonunits_iff.mpr hnu))
    have hmul : (algebraMap R C a + algebraMap R C b * u) *
        (algebraMap R C a - algebraMap R C b * u) =
        algebraMap R C (a ^ 2 - b ^ 2 * rm 2) := by
      have hu2 : u ^ 2 = algebraMap R C (rm 2) := hum 2 (by omega)
      calc (algebraMap R C a + algebraMap R C b * u) *
            (algebraMap R C a - algebraMap R C b * u)
          = (algebraMap R C a) ^ 2 - (algebraMap R C b) ^ 2 * u ^ 2 := by ring
        _ = algebraMap R C (a ^ 2 - b ^ 2 * rm 2) := by
            rw [hu2, map_sub, map_mul, map_pow, map_pow]
    obtain ⟨v, hv⟩ := hprod_unit.map (algebraMap R C)
    exact IsUnit.of_mul_eq_one ((algebraMap R C a - algebraMap R C b * u) * ↑v⁻¹)
      (by
        rw [← mul_assoc, hmul, ← hv]
        exact v.mul_inv)
  let hloc : IsLocalRing C := isLocalRing_of_aug aug hunit
  have hmax : IsLocalRing.maximalIdeal C = RingHom.ker aug := by
    ext z
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker, hunit, Classical.not_not]
  let powA : ℕ → MvPolynomial (Fin 2) R := fun m =>
    MvPolynomial.X 0 ^ m +
      ∑ j ∈ (Finset.range (m + 1)).filter (2 ≤ ·),
        MvPolynomial.C (rm j) * (m.choose j : MvPolynomial (Fin 2) R) *
          MvPolynomial.X 0 ^ (m - j) * MvPolynomial.X 1 ^ j
  let powB : ℕ → MvPolynomial (Fin 2) R := fun m =>
    (m : MvPolynomial (Fin 2) R) * MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1
  have hpow_eval : ∀ (m : ℕ) (a b : R),
      (algebraMap R C a + algebraMap R C b * u) ^ m =
        algebraMap R C (MvPolynomial.eval ![a, b] (powA m)) +
          algebraMap R C (MvPolynomial.eval ![a, b] (powB m)) * u := fun m a b => by
    rcases m with _ | m
    · have hA0 : powA 0 = 1 := by
        have hem : (Finset.range 1).filter (2 ≤ ·) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        change MvPolynomial.X 0 ^ 0 + ∑ j ∈ (Finset.range 1).filter (2 ≤ ·), _ = 1
        rw [hem, Finset.sum_empty, add_zero, pow_zero]
      have hB0 : powB 0 = 0 := by simp [powB]
      rw [pow_zero, hA0, hB0, map_one, map_one, map_zero, map_zero, zero_mul, add_zero]
    · rw [add_comm (algebraMap R C a), add_pow]
      have h0 : (0 : ℕ) ∈ Finset.range (m + 1 + 1) := by simp
      have h1 : (1 : ℕ) ∈ (Finset.range (m + 1 + 1)).erase 0 := by simp
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hfilt : ((Finset.range (m + 1 + 1)).erase 0).erase 1 =
          (Finset.range (m + 1 + 1)).filter (2 ≤ ·) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
        omega
      rw [hfilt]
      have ht0 : (algebraMap R C b * u) ^ 0 * (algebraMap R C a) ^ (m + 1 - 0) *
          ((m + 1).choose 0 : C) = algebraMap R C (a ^ (m + 1)) := by
        simp [map_pow]
      have ht1 : (algebraMap R C b * u) ^ 1 * (algebraMap R C a) ^ (m + 1 - 1) *
          ((m + 1).choose 1 : C) =
          algebraMap R C (((m + 1 : ℕ) : R) * a ^ m * b) * u := by
        rw [Nat.choose_one_right, Nat.add_sub_cancel, pow_one, map_mul, map_mul, map_pow,
          map_natCast]
        ring
      have hrest : ∑ j ∈ (Finset.range (m + 1 + 1)).filter (2 ≤ ·),
          (algebraMap R C b * u) ^ j * (algebraMap R C a) ^ (m + 1 - j) *
            ((m + 1).choose j : C) =
          algebraMap R C (∑ j ∈ (Finset.range (m + 1 + 1)).filter (2 ≤ ·),
            rm j * ((m + 1).choose j : R) * a ^ (m + 1 - j) * b ^ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
        rw [mul_pow, hum j hj2, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast]
        ring
      rw [ht0, ht1, hrest]
      have hevA : MvPolynomial.eval ![a, b] (powA (m + 1)) =
          a ^ (m + 1) + ∑ j ∈ (Finset.range (m + 1 + 1)).filter (2 ≤ ·),
            rm j * ((m + 1).choose j : R) * a ^ (m + 1 - j) * b ^ j := by
        simp [powA, map_sum]
      have hevB : MvPolynomial.eval ![a, b] (powB (m + 1)) =
          ((m + 1 : ℕ) : R) * a ^ m * b := by
        simp [powB]
      rw [hevA, hevB, map_add]
      ring
  have hpowA_res : ∀ m : ℕ,
      MvPolynomial.map (IsLocalRing.residue R) (powA m) = MvPolynomial.X 0 ^ m := fun m => by
    simp only [powA, map_add, map_pow, MvPolynomial.map_X, map_sum]
    have hz : ∑ j ∈ (Finset.range (m + 1)).filter (2 ≤ ·),
        MvPolynomial.map (IsLocalRing.residue R)
          (MvPolynomial.C (rm j) * (m.choose j : MvPolynomial (Fin 2) R) *
            MvPolynomial.X 0 ^ (m - j) * MvPolynomial.X 1 ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      rw [map_mul, map_mul, map_mul, MvPolynomial.map_C, hrm j hj2, map_zero, zero_mul, zero_mul, zero_mul]
    rw [hz, add_zero]
  have hpowB_res : ∀ m : ℕ,
      MvPolynomial.map (IsLocalRing.residue R) (powB m) =
        (m : MvPolynomial (Fin 2) (IsLocalRing.ResidueField R)) *
          MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1 := fun m => by
    simp [powB]
  refine ⟨{ is_henselian := fun f _ a₀ hf0 hdf0 => ?_ }, hmax⟩
  let F := IsLocalRing.ResidueField R
  let d := f.natDegree
  have hcoeff : ∀ i : ℕ, ∃ p₀ p₁ : R,
      f.coeff i = algebraMap R C p₀ + algebraMap R C p₁ * u := fun i => hspan (f.coeff i)
  let p₀ : ℕ → R := fun i => (hcoeff i).choose
  let p₁ : ℕ → R := fun i => (hcoeff i).choose_spec.choose
  have hp : ∀ i : ℕ, f.coeff i = algebraMap R C (p₀ i) + algebraMap R C (p₁ i) * u :=
    fun i => (hcoeff i).choose_spec.choose_spec
  let G₀ : MvPolynomial (Fin 2) R :=
    ∑ i ∈ Finset.range (d + 1),
      (MvPolynomial.C (p₀ i) * powA i + MvPolynomial.C (p₁ i * rm 2) * powB i)
  let G₁ : MvPolynomial (Fin 2) R :=
    ∑ i ∈ Finset.range (d + 1),
      (MvPolynomial.C (p₀ i) * powB i + MvPolynomial.C (p₁ i) * powA i)
  have hf_eval : ∀ a b : R,
      f.eval (algebraMap R C a + algebraMap R C b * u) =
        algebraMap R C (MvPolynomial.eval ![a, b] G₀) +
          algebraMap R C (MvPolynomial.eval ![a, b] G₁) * u := fun a b => by
    rw [Polynomial.eval_eq_sum_range]
    have hu2 : u ^ 2 = algebraMap R C (rm 2) := hum 2 (by omega)
    calc ∑ i ∈ Finset.range (d + 1),
          f.coeff i * (algebraMap R C a + algebraMap R C b * u) ^ i
        = ∑ i ∈ Finset.range (d + 1),
            (algebraMap R C
              (p₀ i * MvPolynomial.eval ![a, b] (powA i) +
                p₁ i * rm 2 * MvPolynomial.eval ![a, b] (powB i)) +
             algebraMap R C
              (p₀ i * MvPolynomial.eval ![a, b] (powB i) +
                p₁ i * MvPolynomial.eval ![a, b] (powA i)) * u) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hp i, hpow_eval i a b]
          have h1 : (algebraMap R C (p₀ i) + algebraMap R C (p₁ i) * u) *
              (algebraMap R C (MvPolynomial.eval ![a, b] (powA i)) +
                algebraMap R C (MvPolynomial.eval ![a, b] (powB i)) * u) =
              (algebraMap R C (p₀ i) * algebraMap R C (MvPolynomial.eval ![a, b] (powA i)) +
                algebraMap R C (p₁ i) * algebraMap R C (MvPolynomial.eval ![a, b] (powB i)) *
                  u ^ 2) +
              (algebraMap R C (p₀ i) * algebraMap R C (MvPolynomial.eval ![a, b] (powB i)) +
                algebraMap R C (p₁ i) * algebraMap R C (MvPolynomial.eval ![a, b] (powA i))) *
                u := by ring
          rw [h1, hu2]
          simp only [map_add, map_mul]
          ring
      _ = algebraMap R C (MvPolynomial.eval ![a, b] G₀) +
            algebraMap R C (MvPolynomial.eval ![a, b] G₁) * u := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          simp only [G₀, G₁, map_sum, map_add, map_mul, MvPolynomial.eval_C]
  have hf_aug_coeff : ∀ i : ℕ, aug (f.coeff i) = IsLocalRing.residue R (p₀ i) := fun i => by
    rw [hp i, map_add, map_mul, haug_alg, haug_u, mul_zero, add_zero]
  let P₀F : Polynomial F := f.map aug
  have hG₀_map : MvPolynomial.map (IsLocalRing.residue R) G₀ =
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.C (IsLocalRing.residue R (p₀ i)) * MvPolynomial.X 0 ^ i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, hpowA_res,
      map_mul, hrm 2 (by omega), mul_zero, map_zero, zero_mul, add_zero]
  have hG₁_map : MvPolynomial.map (IsLocalRing.residue R) G₁ =
      (∑ i ∈ Finset.range (d + 1),
        MvPolynomial.C (IsLocalRing.residue R (p₀ i)) *
          ((i : MvPolynomial (Fin 2) F) * MvPolynomial.X 0 ^ (i - 1))) * MvPolynomial.X 1 +
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.C (IsLocalRing.residue R (p₁ i)) * MvPolynomial.X 0 ^ i := by
    simp only [G₁, map_sum, map_add, map_mul, MvPolynomial.map_C, hpowA_res, hpowB_res,
      Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  obtain ⟨r₀, hr₀⟩ := IsLocalRing.residue_surjective (R := R) (aug a₀)
  have hP₀_r₀ : P₀F.eval (IsLocalRing.residue R r₀) = 0 := by
    change (f.map aug).eval (IsLocalRing.residue R r₀) = 0
    rw [hr₀, ← hom_poly_eval aug f a₀]
    exact RingHom.mem_ker.mp (hmax ▸ hf0)
  have hdP₀_val : P₀F.derivative.eval (IsLocalRing.residue R r₀) =
      ∑ i ∈ Finset.range (d + 1),
        IsLocalRing.residue R (p₀ i) * ((i : F) * (IsLocalRing.residue R r₀) ^ (i - 1)) := by
    have hP₀_sum : P₀F = ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (IsLocalRing.residue R (p₀ i)) * Polynomial.X ^ i := by
      ext n
      rw [Polynomial.coeff_map, hf_aug_coeff, Polynomial.finsetSum_coeff]
      by_cases hle : n < d + 1
      · rw [Finset.sum_eq_single n
          (fun i _ hi => by simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hi])
          (fun h => (h (Finset.mem_range.mpr hle)).elim)]
        simp [Polynomial.coeff_C_mul]
      · rw [Finset.sum_eq_zero (fun i hi => by
          have hne : n ≠ i := by have := Finset.mem_range.mp hi; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne])]
        have hgt : f.natDegree < n := by omega
        have hc0 : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        rw [← hf_aug_coeff, hc0, map_zero]
    rw [hP₀_sum, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with _ | i
    · simp
    · simp
  have hdP₀_ne : P₀F.derivative.eval (IsLocalRing.residue R r₀) ≠ 0 := by
    change (f.map aug).derivative.eval (IsLocalRing.residue R r₀) ≠ 0
    rw [hr₀, Polynomial.derivative_map, ← hom_poly_eval aug f.derivative a₀]
    exact (hunit _).mp hdf0
  let s₁F : F := ∑ i ∈ Finset.range (d + 1),
    IsLocalRing.residue R (p₁ i) * (IsLocalRing.residue R r₀) ^ i
  obtain ⟨b₀, hb₀⟩ := IsLocalRing.residue_surjective (R := R)
    (-s₁F * (P₀F.derivative.eval (IsLocalRing.residue R r₀))⁻¹)
  have res_mv : ∀ H : MvPolynomial (Fin 2) R,
      IsLocalRing.residue R (MvPolynomial.eval ![r₀, b₀] H) =
        MvPolynomial.eval ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀]
          (MvPolynomial.map (IsLocalRing.residue R) H) := fun H => by
    have hfun : IsLocalRing.residue R ∘ ![r₀, b₀] =
        ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀] := by
      funext i; fin_cases i <;> rfl
    rw [← hfun]
    exact hom_mv_eval (IsLocalRing.residue R) ![r₀, b₀] H
  have hG₀_0 : IsLocalRing.residue R (MvPolynomial.eval ![r₀, b₀] G₀) = 0 := by
    rw [res_mv, hG₀_map]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, ← hf_aug_coeff]
    rw [← hP₀_r₀, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  have hG₁_0' : IsLocalRing.residue R (MvPolynomial.eval ![r₀, b₀] G₁) = 0 := by
    rw [res_mv, hG₁_map, map_add, map_mul]
    have h1 : MvPolynomial.eval ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀]
        (∑ i ∈ Finset.range (d + 1),
          MvPolynomial.C (IsLocalRing.residue R (p₀ i)) *
            ((i : MvPolynomial (Fin 2) F) * MvPolynomial.X 0 ^ (i - 1))) =
        P₀F.derivative.eval (IsLocalRing.residue R r₀) := by
      rw [hdP₀_val, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have h2 : MvPolynomial.eval ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀]
        (∑ i ∈ Finset.range (d + 1),
          MvPolynomial.C (IsLocalRing.residue R (p₁ i)) * MvPolynomial.X 0 ^ i) = s₁F := by
      simp [s₁F, map_sum]
    have hx1 : MvPolynomial.eval ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀]
        (MvPolynomial.X 1) = IsLocalRing.residue R b₀ := by simp
    rw [h1, h2, hx1, hb₀, mul_comm (-s₁F), ← mul_assoc, mul_inv_cancel₀ hdP₀_ne, one_mul,
      neg_add_cancel]
  have hdet_ne : IsLocalRing.residue R
      (MvPolynomial.eval ![r₀, b₀]
        (MvPolynomial.pderiv 0 G₀ * MvPolynomial.pderiv 1 G₁ -
          MvPolynomial.pderiv 1 G₀ * MvPolynomial.pderiv 0 G₁)) ≠ 0 := by
    rw [res_mv, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
    have hpd : ∀ (j : Fin 2) (H : MvPolynomial (Fin 2) R),
        MvPolynomial.map (IsLocalRing.residue R) (MvPolynomial.pderiv j H) =
          MvPolynomial.pderiv j (MvPolynomial.map (IsLocalRing.residue R) H) :=
      fun j H => by
        ext m; simp [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
    simp only [hpd, hG₀_map, hG₁_map]
    have hp01 : MvPolynomial.pderiv (1 : Fin 2)
        (∑ i ∈ Finset.range (d + 1),
          MvPolynomial.C (IsLocalRing.residue R (p₀ i)) * MvPolynomial.X 0 ^ i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => pderiv_one_C_mul_X0_pow _ i
    have hp11_rest : MvPolynomial.pderiv (1 : Fin 2)
        (∑ i ∈ Finset.range (d + 1),
          MvPolynomial.C (IsLocalRing.residue R (p₁ i)) * MvPolynomial.X 0 ^ i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => pderiv_one_C_mul_X0_pow _ i
    have hp11_coef : MvPolynomial.pderiv (1 : Fin 2)
        (∑ i ∈ Finset.range (d + 1),
          MvPolynomial.C (IsLocalRing.residue R (p₀ i)) *
            ((i : MvPolynomial (Fin 2) F) * MvPolynomial.X 0 ^ (i - 1))) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hci : MvPolynomial.C (IsLocalRing.residue R (p₀ i)) *
          ((i : MvPolynomial (Fin 2) F) * MvPolynomial.X 0 ^ (i - 1)) =
          MvPolynomial.C (IsLocalRing.residue R (p₀ i) * (i : F)) * MvPolynomial.X 0 ^ (i - 1) := by
        rw [map_mul, MvPolynomial.C_eq_coe_nat, mul_assoc]
      rw [hci]
      exact pderiv_one_C_mul_X0_pow _ (i - 1)
    have hp00 : MvPolynomial.eval ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀]
        (MvPolynomial.pderiv (0 : Fin 2)
          (∑ i ∈ Finset.range (d + 1),
            MvPolynomial.C (IsLocalRing.residue R (p₀ i)) * MvPolynomial.X 0 ^ i)) =
        P₀F.derivative.eval (IsLocalRing.residue R r₀) := by
      rw [hdP₀_val, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, pderiv_X_zero_pow i,
        smul_eq_mul, smul_zero, add_zero]
      simp
    have hp11 : MvPolynomial.eval ![IsLocalRing.residue R r₀, IsLocalRing.residue R b₀]
        (MvPolynomial.pderiv (1 : Fin 2)
          ((∑ i ∈ Finset.range (d + 1),
            MvPolynomial.C (IsLocalRing.residue R (p₀ i)) *
              ((i : MvPolynomial (Fin 2) F) * MvPolynomial.X 0 ^ (i - 1))) *
            MvPolynomial.X 1 +
          ∑ i ∈ Finset.range (d + 1),
            MvPolynomial.C (IsLocalRing.residue R (p₁ i)) * MvPolynomial.X 0 ^ i)) =
        P₀F.derivative.eval (IsLocalRing.residue R r₀) := by
      rw [map_add, hp11_rest, add_zero, Derivation.leibniz, hp11_coef,
        MvPolynomial.pderiv_X_self, smul_eq_mul, smul_zero, add_zero, mul_one,
        hdP₀_val, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hp01, map_zero, zero_mul, sub_zero, hp00, hp11]
    exact mul_ne_zero hdP₀_ne hdP₀_ne
  obtain ⟨a, b, haG₀, haG₁, ha_res⟩ :=
    mvPoly_lift_2x2_henselian hlift G₀ G₁ r₀ b₀ hG₀_0 hG₁_0' hdet_ne
  refine ⟨algebraMap R C a + algebraMap R C b * u, ?_, ?_⟩
  · change f.eval _ = 0
    rw [hf_eval, haG₀, haG₁, map_zero, zero_mul, add_zero]
  · rw [hmax, RingHom.mem_ker, map_sub, map_add, map_mul, haug_alg, haug_u, mul_zero,
      add_zero, ha_res, hr₀, sub_self]

/-! ## Section 4: Strict henselization isomorphism and main theorem -/

/-- Canonical ring map `A →+* strictHenselStalk z` for a geometric point `z : Spec Ω ⟶ Spec A`. -/
noncomputable def strictHenselTopNbhd {A Ω : Type u} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of A)) : EtaleNbhd z :=
  op ⟨MorphismProperty.Over.mk ⊤ (𝟙 (Spec (.of A))) inferInstance,
      Over.homMk z (Category.comp_id z)⟩

noncomputable def strictHenselFromBase {A Ω : Type u} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of A)) : A →+* strictHenselStalk z :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫
    colimit.ι (etaleNbhdRings z) (strictHenselTopNbhd z)).hom

lemma strictHenselEval_fromBase {A Ω : Type u} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of A)) :
    (strictHenselEval z).comp (strictHenselFromBase z) =
      (Scheme.Spec.preimage z).unop.hom := by
  ext a
  change strictHenselEval z ((colimit.ι (etaleNbhdRings z) (strictHenselTopNbhd z)).hom
    ((Scheme.ΓSpecIso (.of A)).inv.hom a)) = _
  refine (strictHenselEval_ι z (strictHenselTopNbhd z) _).trans ?_
  have hz : Spec.map (Scheme.Spec.preimage z).unop = z := Scheme.Spec.map_preimage z
  have hnat : (Scheme.ΓSpecIso (.of A)).inv ≫ z.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
      (Scheme.Spec.preimage z).unop := by
    conv_lhs => rw [← hz]
    exact spec_ΓSpecIso_nat _
  exact ConcreteCategory.congr_hom hnat a

lemma strictHenselStalkMap_fromBase {A B Ω : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of B)) :
    (strictHenselStalkMap (Spec.map (CommRingCat.ofHom φ)) x).hom.comp
        (strictHenselFromBase (x ≫ Spec.map (CommRingCat.ofHom φ))) =
      (strictHenselFromBase x).comp φ := by
  let f : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom φ)
  let Ws := strictHenselTopNbhd (x ≫ f)
  let Wx := strictHenselTopNbhd x
  let Wpb := pullbackEtaleNbhdObj f x Ws
  have hdesc : colimit.ι (etaleNbhdRings (x ≫ f)) Ws ≫ strictHenselStalkMap f x =
      (pullback.fst (𝟙 (Spec (.of A))) f).appTop ≫ colimit.ι (etaleNbhdRings x) Wpb :=
    colimit.ι_desc (strictHenselStalkCocone f x) Ws
  let sndMap : pullback (𝟙 (Spec (.of A))) f ⟶ Spec (.of B) := pullback.snd (𝟙 (Spec (.of A))) f
  have hfst : sndMap ≫ f = pullback.fst (𝟙 (Spec (.of A))) f := by
    exact (pullback.condition (f := 𝟙 (Spec (.of A))) (g := f)).symm.trans (Category.comp_id _)
  let gpb : Wx ⟶ Wpb :=
    op (CategoryOfElements.homMk Wpb.unop Wx.unop
      (MorphismProperty.Over.homMk sndMap (Category.comp_id sndMap))
      (Over.OverMorphism.ext (pullback.lift_snd (x ≫ f) x (Category.comp_id _))))
  have hw : f.appTop ≫ colimit.ι (etaleNbhdRings x) Wx =
      (pullback.fst (𝟙 (Spec (.of A))) f).appTop ≫ colimit.ι (etaleNbhdRings x) Wpb := by
    have hca : (sndMap ≫ f).appTop = f.appTop ≫ sndMap.appTop := Scheme.Hom.comp_appTop sndMap f
    have h1 : f.appTop ≫ colimit.ι (etaleNbhdRings x) Wx =
        f.appTop ≫ sndMap.appTop ≫ colimit.ι (etaleNbhdRings x) Wpb :=
      congr_arg (f.appTop ≫ ·) (colimit.w (etaleNbhdRings x) gpb).symm
    exact h1.trans ((Category.assoc f.appTop sndMap.appTop (colimit.ι (etaleNbhdRings x) Wpb)).symm.trans
      (congr_arg (· ≫ colimit.ι (etaleNbhdRings x) Wpb)
        (hca.symm.trans (congr_arg Scheme.Hom.appTop hfst))))
  have hcomm : (Scheme.ΓSpecIso (.of A)).inv ≫
        (colimit.ι (etaleNbhdRings (x ≫ f)) Ws ≫ strictHenselStalkMap f x) =
      CommRingCat.ofHom φ ≫
        ((Scheme.ΓSpecIso (.of B)).inv ≫ colimit.ι (etaleNbhdRings x) Wx) :=
    ((congr_arg ((Scheme.ΓSpecIso (.of A)).inv ≫ ·) (hdesc.trans hw.symm)).trans
      (Category.assoc (Scheme.ΓSpecIso (.of A)).inv f.appTop
        (colimit.ι (etaleNbhdRings x) Wx)).symm).trans
      ((congr_arg (· ≫ colimit.ι (etaleNbhdRings x) Wx)
        (spec_ΓSpecIso_inv_nat (CommRingCat.ofHom φ)).symm).trans
        (Category.assoc (CommRingCat.ofHom φ) (Scheme.ΓSpecIso (.of B)).inv
          (colimit.ι (etaleNbhdRings x) Wx)))
  ext a
  exact ConcreteCategory.congr_hom hcomm a

lemma strictHenselEval_stalkMap {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    (strictHenselEval x).comp (strictHenselStalkMap f x).hom =
      strictHenselEval (x ≫ f) := by
  have hc : strictHenselStalkMap f x ≫
        colimit.desc (etaleNbhdRings x) (strictHenselEvalCocone x) =
      colimit.desc (etaleNbhdRings (x ≫ f)) (strictHenselEvalCocone (x ≫ f)) := by
    apply colimit.hom_ext
    intro W
    have hL1 : colimit.ι (etaleNbhdRings (x ≫ f)) W ≫
          (strictHenselStalkMap f x ≫ colimit.desc (etaleNbhdRings x) (strictHenselEvalCocone x)) =
        (pullback.fst W.unop.1.hom f).appTop ≫
          ((pullback.lift W.unop.2.left x W.unop.2.w).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) :=
      ((Category.assoc (colimit.ι (etaleNbhdRings (x ≫ f)) W) (strictHenselStalkMap f x)
          (colimit.desc (etaleNbhdRings x) (strictHenselEvalCocone x))).symm.trans
        (congr_arg (· ≫ colimit.desc (etaleNbhdRings x) (strictHenselEvalCocone x))
          (colimit.ι_desc (strictHenselStalkCocone f x) W))).trans
        ((Category.assoc _ _ _).trans
          (congr_arg ((pullback.fst W.unop.1.hom f).appTop ≫ ·)
            (colimit.ι_desc (strictHenselEvalCocone x) (pullbackEtaleNbhdObj f x W))))
    have hmid : (pullback.fst W.unop.1.hom f).appTop ≫
          ((pullback.lift W.unop.2.left x W.unop.2.w).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) =
        W.unop.2.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom :=
      (Category.assoc (pullback.fst W.unop.1.hom f).appTop
        (pullback.lift W.unop.2.left x W.unop.2.w).appTop
        (Scheme.ΓSpecIso (.of Ω)).hom).symm.trans
        (congr_arg (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom)
          ((Scheme.Hom.comp_appTop (pullback.lift W.unop.2.left x W.unop.2.w)
            (pullback.fst W.unop.1.hom f)).symm.trans
            (congr_arg Scheme.Hom.appTop (pullback.lift_fst W.unop.2.left x W.unop.2.w))))
    exact (hL1.trans hmid).trans (colimit.ι_desc (strictHenselEvalCocone (x ≫ f)) W).symm
  ext r
  exact ConcreteCategory.congr_hom hc r

/-- For the cusp normalization `f = cuspMor k` and any geometric point `x : Spec Ω ⟶ 𝔸¹_k`, the
canonical `R_S`-algebra map `R_S ⊗[cuspAlg k] k[T] →+* R_X` is a ring isomorphism. -/
lemma cuspStrictHenselIso (k : Type u) [Field k] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of (Polynomial k))) :
    let RS : Type u := strictHenselStalk (x ≫ cuspMor k)
    let _ : Algebra (cuspAlg k) RS :=
      (strictHenselFromBase (x ≫ cuspMor k)).toAlgebra
    let RX : Type u := strictHenselStalk x
    let _ : Algebra RS RX := (strictHenselStalkMap (cuspMor k) x).hom.toAlgebra
    Nonempty (RS ⊗[cuspAlg k] Polynomial k ≃ₐ[RS] RX) := by
  intro RS _ RX _
  let L : Type u := RS ⊗[cuspAlg k] Polynomial k
  let ιS : cuspAlg k →+* RS := strictHenselFromBase (x ≫ cuspMor k)
  let ιX : Polynomial k →+* RX := strictHenselFromBase x
  let mapSX : RS →+* RX := (strictHenselStalkMap (cuspMor k) x).hom
  have hcompSX : mapSX.comp ιS = ιX.comp (cuspAlg k).val.toRingHom :=
    strictHenselStalkMap_fromBase (cuspAlg k).val.toRingHom x
  let _ : Algebra (cuspAlg k) RX := (mapSX.comp ιS).toAlgebra
  let mapSXa : RS →ₐ[cuspAlg k] RX := ⟨mapSX, fun _ => rfl⟩
  let ιXa : Polynomial k →ₐ[cuspAlg k] RX :=
    ⟨ιX, fun a => (RingHom.congr_fun hcompSX a).symm⟩
  let Θ : L →ₐ[RS] RX :=
    { (Algebra.TensorProduct.lift mapSXa ιXa (fun _ _ => mul_comm _ _)).toRingHom with
      commutes' := fun r => by
        change mapSX r * ιX 1 = mapSX r
        rw [map_one, mul_one] }
  let _ : Algebra (Polynomial k) L :=
    (Algebra.TensorProduct.includeRight (R := cuspAlg k) (A := RS) (B := Polynomial k)).toRingHom.toAlgebra
  have hL_sh : ∃ (_ : HenselianLocalRing L) (_ : IsSepClosed (IsLocalRing.ResidueField L))
      (ιL : IsLocalRing.ResidueField L →+* Ω),
      (strictHenselEval x).comp Θ.toRingHom = ιL.comp (IsLocalRing.residue L) := by
    by_cases hu : IsUnit (algebraMap (cuspAlg k) RS (cuspX2 k))
    · let eLR : L ≃ₐ[RS] RS := cuspBaseChangeEquivOfIsUnit RS hu
      let hHens : HenselianLocalRing L := henselianLocalRing_of_ringEquiv eLR.toRingEquiv
      let aug : L →+* IsLocalRing.ResidueField RS :=
        (IsLocalRing.residue RS).comp eLR.toRingEquiv.toRingHom
      have haug_surj : Function.Surjective aug :=
        (IsLocalRing.residue_surjective (R := RS)).comp eLR.surjective
      have haug_unit : ∀ c : L, IsUnit c ↔ aug c ≠ 0 := fun c => by
        change IsUnit c ↔ IsLocalRing.residue RS (eLR c) ≠ 0
        have heu : IsUnit c ↔ IsUnit (eLR c) :=
          ⟨fun h => h.map eLR.toRingHom, fun h => by
            simpa using h.map eLR.symm.toRingHom⟩
        rw [heu, ← not_iff_not, Classical.not_not, ← mem_nonunits_iff,
          ← IsLocalRing.mem_maximalIdeal, IsLocalRing.residue_eq_zero_iff]
      let eRes : IsLocalRing.ResidueField L ≃+* IsLocalRing.ResidueField RS :=
        residueFieldEquivOfAug aug haug_surj haug_unit
      have hSep : IsSepClosed (IsLocalRing.ResidueField L) :=
        isSepClosed_of_ringEquiv eRes
      let ιL : IsLocalRing.ResidueField L →+* Ω :=
        (strictHenselResToOmega (x ≫ cuspMor k)).comp eRes.toRingHom
      refine ⟨hHens, hSep, ιL, RingHom.ext fun z => ?_⟩
      have hz : z = algebraMap RS L (eLR z) := by
        change z = eLR.symm (eLR z); exact (eLR.symm_apply_apply z).symm
      conv_lhs => rw [hz]
      change strictHenselEval x (Θ (algebraMap RS L (eLR z))) =
        strictHenselResToOmega (x ≫ cuspMor k) (eRes (IsLocalRing.residue L z))
      have heRes : eRes (IsLocalRing.residue L z) = IsLocalRing.residue RS (eLR z) := rfl
      rw [Θ.commutes, heRes]
      exact RingHom.congr_fun (strictHenselEval_stalkMap (cuspMor k) x) (eLR z)
    · have h2mem : algebraMap (cuspAlg k) RS (cuspX2 k) ∈ IsLocalRing.maximalIdeal RS :=
        mem_nonunits_iff.mpr hu
      have h2res : IsLocalRing.residue RS (algebraMap (cuspAlg k) RS (cuspX2 k)) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr h2mem
      let uL : L := (1 : RS) ⊗ₜ[cuspAlg k] Polynomial.X
      let rm : ℕ → RS := fun m =>
        if hm : m ≠ 1 then algebraMap (cuspAlg k) RS (cuspMon k m hm) else 0
      have hum : ∀ m : ℕ, 2 ≤ m → uL ^ m = algebraMap RS L (rm m) := fun m hm => by
        have hm1 : m ≠ 1 := by omega
        have hupow : ∀ q : ℕ, uL ^ q = (1 : RS) ⊗ₜ[cuspAlg k] (Polynomial.X ^ q : Polynomial k) := by
          intro q; induction q with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ n ih =>
            rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_succ]
        have hsm : (Polynomial.X ^ m : Polynomial k) = cuspMon k m hm1 • (1 : Polynomial k) := by
          change Polynomial.X ^ m = Polynomial.X ^ m * 1; rw [mul_one]
        rw [hupow m, hsm, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        simp [rm, hm1]; rfl
      have hrm : ∀ m : ℕ, 2 ≤ m → IsLocalRing.residue RS (rm m) = 0 := fun m hm => by
        have hm1 : m ≠ 1 := by omega
        simp only [rm, dif_pos hm1]
        exact cuspMon_map_eq_zero
          ((IsLocalRing.residue RS).comp (algebraMap (cuspAlg k) RS)) h2res m hm1 (by omega)
      let aug : L →+* IsLocalRing.ResidueField RS :=
        cuspBaseChangeAug RS (IsLocalRing.residue RS) h2res
      have haug_alg : ∀ r : RS, aug (algebraMap RS L r) = IsLocalRing.residue RS r :=
        cuspBaseChangeAug_algebraMap RS (IsLocalRing.residue RS) h2res
      have haug_u : aug uL = 0 :=
        cuspBaseChangeAug_X RS (IsLocalRing.residue RS) h2res
      have hliftRS : ∀ (E : Type u) [CommRing E] [Algebra RS E] [Algebra.Etale RS E]
          (τ : E →ₐ[RS] IsLocalRing.ResidueField RS),
          ∃ σ : E →ₐ[RS] RS, (IsLocalRing.residue RS).comp σ.toRingHom = τ.toRingHom :=
        fun E _ _ _ τ => let ⟨σ, hσ, _⟩ := henselian_lift_etale E τ; ⟨σ, hσ⟩
      obtain ⟨hHens, hmax⟩ := henselian_of_cusp_ext hliftRS uL rm
        (cuspBaseChange_span RS) hum hrm aug haug_alg haug_u
      have haug_surj : Function.Surjective aug := fun y => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := RS) y
        exact ⟨algebraMap RS L r, haug_alg r⟩
      have haug_unit : ∀ c : L, IsUnit c ↔ aug c ≠ 0 := fun c => by
        rw [← not_iff_not, Classical.not_not, ← mem_nonunits_iff,
          ← IsLocalRing.mem_maximalIdeal, hmax, RingHom.mem_ker]
      let eRes : IsLocalRing.ResidueField L ≃+* IsLocalRing.ResidueField RS :=
        residueFieldEquivOfAug aug haug_surj haug_unit
      have hSep : IsSepClosed (IsLocalRing.ResidueField L) :=
        isSepClosed_of_ringEquiv eRes
      let ιL : IsLocalRing.ResidueField L →+* Ω :=
        (strictHenselResToOmega (x ≫ cuspMor k)).comp eRes.toRingHom
      have hX_zero : strictHenselEval x (Θ uL) = 0 := by
        have hsq : (strictHenselEval x (Θ uL)) ^ 2 = 0 := by
          rw [← map_pow, ← map_pow, hum 2 (by omega), Θ.commutes]
          refine (RingHom.congr_fun (strictHenselEval_stalkMap (cuspMor k) x) (rm 2)).trans ?_
          change strictHenselResToOmega (x ≫ cuspMor k) (IsLocalRing.residue RS (rm 2)) = 0
          rw [hrm 2 (by omega), map_zero]
        exact eq_zero_of_pow_eq_zero hsq
      refine ⟨hHens, hSep, ιL, RingHom.ext fun z => ?_⟩
      obtain ⟨a, b, rfl⟩ := cuspBaseChange_span RS z
      change strictHenselEval x (Θ (algebraMap RS L a + algebraMap RS L b * uL)) =
        strictHenselResToOmega (x ≫ cuspMor k) (aug (algebraMap RS L a + algebraMap RS L b * uL))
      rw [map_add, map_mul, map_add, map_mul, map_add, map_mul, Θ.commutes, Θ.commutes,
        hX_zero, mul_zero, add_zero, haug_alg, haug_u, mul_zero, add_zero]
      exact RingHom.congr_fun (strictHenselEval_stalkMap (cuspMor k) x) a
  rcases hL_sh with ⟨hHensL, hSepL, ιL, hΘev⟩
  have hΘA : Θ.toRingHom.comp (algebraMap (Polynomial k) L) = ιX := by
    apply RingHom.ext; intro P
    change mapSX 1 * ιX P = ιX P; rw [map_one, one_mul]
  have hxL : (Scheme.Spec.preimage x).unop.hom =
      ιL.comp ((IsLocalRing.residue L).comp (algebraMap (Polynomial k) L)) := by
    refine (strictHenselEval_fromBase x).symm.trans (RingHom.ext fun P => ?_)
    have h1 := RingHom.congr_fun hΘev (algebraMap (Polynomial k) L P)
    have h2 := RingHom.congr_fun hΘA P
    exact (congr_arg (strictHenselEval x) h2.symm).trans h1
  have halgSL : ∀ a : cuspAlg k, algebraMap (cuspAlg k) L a = algebraMap RS L (ιS a) := fun a => by
    change (1 : RS) ⊗ₜ[cuspAlg k] a.1 = ιS a ⊗ₜ[cuspAlg k] (1 : Polynomial k)
    have ha1 : a.1 = a • (1 : Polynomial k) := by change a.1 = a.1 * 1; rw [mul_one]
    rw [ha1, ← TensorProduct.smul_tmul]
    change (algebraMap (cuspAlg k) RS a * 1) ⊗ₜ[cuspAlg k] (1 : Polynomial k) = _
    rw [mul_one]; rfl
  obtain ⟨Ξ, hΞev, hΞA, hΘΞ⟩ := strictHenselStalk_desc
    (fun K _ _ B _ _ _ => etale_field_equiv_pi K B) ιL x hxL
  have hright : Θ.toRingHom.comp Ξ = RingHom.id RX := hΘΞ Θ.toRingHom hΘA hΘev
  have hsL : (Scheme.Spec.preimage (x ≫ cuspMor k)).unop.hom =
      ιL.comp ((IsLocalRing.residue L).comp (algebraMap (cuspAlg k) L)) := by
    refine (strictHenselEval_fromBase (x ≫ cuspMor k)).symm.trans (RingHom.ext fun a => ?_)
    have h1 : strictHenselEval (x ≫ cuspMor k) (ιS a) = strictHenselEval x (mapSX (ιS a)) :=
      (RingHom.congr_fun (strictHenselEval_stalkMap (cuspMor k) x) (ιS a)).symm
    have h2 : strictHenselEval x (mapSX (ιS a)) =
        strictHenselEval x (Θ (algebraMap RS L (ιS a))) :=
      congr_arg (strictHenselEval x) (Θ.commutes (ιS a)).symm
    have h3 : strictHenselEval x (Θ (algebraMap RS L (ιS a))) =
        ιL (IsLocalRing.residue L (algebraMap (cuspAlg k) L a)) :=
      (RingHom.congr_fun hΘev (algebraMap RS L (ιS a))).trans
        (congr_arg (fun z => ιL (IsLocalRing.residue L z)) (halgSL a).symm)
    exact (h1.trans h2).trans h3
  have hΞ_mapSX : Ξ.comp mapSX = algebraMap RS L := by
    apply RingHom.ext
    intro r
    obtain ⟨W, s, rfl⟩ := strictHensel_jointly_surj (x ≫ cuspMor k) r
    obtain ⟨D, fD, hEtD, uD, huD, ⟨gD⟩⟩ := exists_affine_refinement (x ≫ cuspMor k) W
    let WD : EtaleNbhd (x ≫ cuspMor k) :=
      op ⟨MorphismProperty.Over.mk ⊤ fD hEtD, Over.homMk uD huD⟩
    have hwD : (colimit.ι (etaleNbhdRings (x ≫ cuspMor k)) W).hom s =
        (colimit.ι (etaleNbhdRings (x ≫ cuspMor k)) WD).hom
          (((etaleNbhdRings (x ≫ cuspMor k)).map gD).hom s) :=
      (ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings (x ≫ cuspMor k)) gD) s).symm
    rw [hwD]
    let d : D := (Scheme.ΓSpecIso D).hom.hom (((etaleNbhdRings (x ≫ cuspMor k)).map gD).hom s)
    have hd : ((etaleNbhdRings (x ≫ cuspMor k)).map gD).hom s =
        (Scheme.ΓSpecIso D).inv.hom d :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso D).hom_inv_id _).symm
    rw [hd]
    let φD : CommRingCat.of (cuspAlg k) ⟶ D := (Scheme.Spec.preimage fD).unop
    have hφD : Spec.map φD = fD := Scheme.Spec.map_preimage fD
    have : Etale (Spec.map φD) := by rw [hφD]; exact hEtD
    let _ : Algebra (cuspAlg k) D := φD.hom.toAlgebra
    have : Algebra.Etale (cuspAlg k) D :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
    let vD : D ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage uD).unop
    have hvD : vD.hom.comp (algebraMap (cuspAlg k) D) =
        ιL.comp ((IsLocalRing.residue L).comp (algebraMap (cuspAlg k) L)) := by
      rw [← hsL]
      have hpre := (spec_preimage_comp uD fD).trans
        (congr_arg (fun h => (Scheme.Spec.preimage h).unop) huD)
      ext a; exact ConcreteCategory.congr_hom hpre a
    obtain ⟨_, _, huniqD⟩ := henselian_lift_etale_over
      (etale_field_equiv_pi (IsLocalRing.ResidueField L)) ιL D vD.hom hvD
    let κD : D →+* RS :=
      ((Scheme.ΓSpecIso D).inv ≫ colimit.ι (etaleNbhdRings (x ≫ cuspMor k)) WD).hom
    have hκD_alg : ∀ a : cuspAlg k, κD (algebraMap (cuspAlg k) D a) = ιS a := fun a => by
      let g₀ : strictHenselTopNbhd (x ≫ cuspMor k) ⟶ WD :=
        op (CategoryOfElements.homMk WD.unop (strictHenselTopNbhd (x ≫ cuspMor k)).unop
          (MorphismProperty.Over.homMk fD (Category.comp_id fD))
          (Over.OverMorphism.ext huD))
      have hnat : φD ≫ (Scheme.ΓSpecIso D).inv =
          (Scheme.ΓSpecIso (.of (cuspAlg k))).inv ≫ fD.appTop := by
        rw [← hφD]; exact spec_ΓSpecIso_inv_nat φD
      exact (ConcreteCategory.congr_hom
        (hnat =≫ colimit.ι (etaleNbhdRings (x ≫ cuspMor k)) WD) a).trans
        (ConcreteCategory.congr_hom (colimit.w (etaleNbhdRings (x ≫ cuspMor k)) g₀)
          ((Scheme.ΓSpecIso (.of (cuspAlg k))).inv.hom a))
    have hκD_ev : (strictHenselEval (x ≫ cuspMor k)).comp κD = vD.hom := by
      ext y
      refine (strictHenselEval_ι (x ≫ cuspMor k) WD _).trans ?_
      have hvDm : Spec.map vD = uD := Scheme.Spec.map_preimage uD
      have hnat : (Scheme.ΓSpecIso D).inv ≫ uD.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = vD := by
        rw [← hvDm]; exact spec_ΓSpecIso_nat vD
      exact ConcreteCategory.congr_hom hnat y
    let σ₁ : D →ₐ[cuspAlg k] L :=
      ⟨Ξ.comp (mapSX.comp κD), fun a => by
        have hca : mapSX (ιS a) = ιX a.1 := RingHom.congr_fun hcompSX a
        have hxa : Ξ (ιX a.1) = algebraMap (cuspAlg k) L a := hΞA a.1
        exact ((congr_arg (fun z => Ξ (mapSX z)) (hκD_alg a)).trans
          (congr_arg Ξ hca)).trans hxa⟩
    let σ₂ : D →ₐ[cuspAlg k] L :=
      ⟨(algebraMap RS L).comp κD, fun a =>
        (congr_arg (algebraMap RS L) (hκD_alg a)).trans (halgSL a).symm⟩
    have hσ₁ : ιL.comp ((IsLocalRing.residue L).comp σ₁.toRingHom) = vD.hom := by
      ext y
      have hmy : mapSX (κD y) =
          (colimit.ι (etaleNbhdRings x) (pullbackEtaleNbhdObj (cuspMor k) x WD)).hom
            ((pullback.fst fD (cuspMor k)).appTop.hom ((Scheme.ΓSpecIso D).inv.hom y)) :=
        ConcreteCategory.congr_hom
          ((Scheme.ΓSpecIso D).inv ≫= colimit.ι_desc (strictHenselStalkCocone (cuspMor k) x) WD) y
      change ιL (IsLocalRing.residue L (Ξ (mapSX (κD y)))) = vD.hom y
      have hξ := hΞev (pullbackEtaleNbhdObj (cuspMor k) x WD)
        ((pullback.fst fD (cuspMor k)).appTop.hom ((Scheme.ΓSpecIso D).inv.hom y))
      exact ((congr_arg (fun t => ιL (IsLocalRing.residue L (Ξ t))) hmy).trans hξ).trans
        ((congr_arg (strictHenselEval x) hmy.symm).trans (by
      change ((strictHenselEval x).comp mapSX) (κD y) = vD.hom y
      exact (RingHom.congr_fun (strictHenselEval_stalkMap (cuspMor k) x) (κD y)).trans
        (RingHom.congr_fun hκD_ev y)))
    have hσ₂ : ιL.comp ((IsLocalRing.residue L).comp σ₂.toRingHom) = vD.hom := by
      ext y
      change (ιL.comp (IsLocalRing.residue L)) (algebraMap RS L (κD y)) = vD.hom y
      rw [← hΘev]
      change strictHenselEval x (Θ (algebraMap RS L (κD y))) = vD.hom y
      rw [Θ.commutes]
      exact (RingHom.congr_fun (strictHenselEval_stalkMap (cuspMor k) x) (κD y)).trans
        (RingHom.congr_fun hκD_ev y)
    have hσeq : σ₁ = σ₂ := (huniqD σ₁ hσ₁).trans (huniqD σ₂ hσ₂).symm
    exact AlgHom.congr_fun hσeq d
  let Ξa : RX →ₐ[RS] L := ⟨Ξ, fun r => RingHom.congr_fun hΞ_mapSX r⟩
  have hleft : Ξa.comp Θ = AlgHom.id RS L := by
    apply AlgHom.ext
    intro z
    refine TensorProduct.induction_on z (by simp) (fun r P => ?_)
      (fun z₁ z₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    change Ξ (mapSX r * ιX P) = r ⊗ₜ[cuspAlg k] P
    have hxr : Ξ (mapSX r) = algebraMap RS L r := RingHom.congr_fun hΞ_mapSX r
    have hxp : Ξ (ιX P) = (1 : RS) ⊗ₜ[cuspAlg k] P := hΞA P
    rw [map_mul, hxr, hxp]
    change (r ⊗ₜ[cuspAlg k] (1 : Polynomial k)) * ((1 : RS) ⊗ₜ[cuspAlg k] P) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact ⟨AlgEquiv.ofAlgHom Θ Ξa (AlgHom.ext fun r => RingHom.congr_fun hright r) hleft⟩

/-- Tensor cancellation `(Ω' ⊗[RS] (RS ⊗[A] B)) ≃+* (Ω' ⊗[A] B)`. -/
noncomputable def cancelTensorRingEquiv (A RS B Ω' : Type u)
    [CommRing A] [CommRing RS] [CommRing B] [CommRing Ω']
    [Algebra A RS] [Algebra A B] [Algebra RS Ω'] [Algebra A Ω']
    [IsScalarTower A RS Ω'] :
    Ω' ⊗[RS] (RS ⊗[A] B) ≃+* Ω' ⊗[A] B := by
  let toBC : RS ⊗[A] B →ₐ[RS] Ω' ⊗[A] B :=
    { (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A RS Ω') (AlgHom.id A B)).toRingHom with
      commutes' := fun r => by
        change (algebraMap RS Ω' r) ⊗ₜ[A] (1 : B) = (algebraMap RS Ω' r) ⊗ₜ[A] (1 : B); rfl }
  let incΩ' : Ω' →ₐ[RS] Ω' ⊗[A] B :=
    { (algebraMap Ω' (Ω' ⊗[A] B)) with
      commutes' := fun r => rfl }
  let fwd : Ω' ⊗[RS] (RS ⊗[A] B) →ₐ[RS] Ω' ⊗[A] B :=
    Algebra.TensorProduct.lift incΩ' toBC (fun _ _ => mul_comm _ _)
  let incB : B →ₐ[A] Ω' ⊗[RS] (RS ⊗[A] B) :=
    { ((Algebra.TensorProduct.includeRight (R := RS) (A := Ω') (B := RS ⊗[A] B)).toRingHom).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := RS) (B := B)).toRingHom with
      commutes' := fun a => by
        change (1 : Ω') ⊗ₜ[RS] ((1 : RS) ⊗ₜ[A] algebraMap A B a) =
          (algebraMap A Ω' a) ⊗ₜ[RS] (1 : RS ⊗[A] B)
        have h1 : (1 : RS) ⊗ₜ[A] algebraMap A B a = algebraMap A RS a • (1 : RS ⊗[A] B) := by
          have : algebraMap A B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
          rw [this, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          rw [Algebra.smul_def, mul_one]; rfl
        rw [h1, ← TensorProduct.smul_tmul, IsScalarTower.algebraMap_apply A RS Ω',
          Algebra.smul_def, mul_one] }
  let incΩ : Ω' →ₐ[A] Ω' ⊗[RS] (RS ⊗[A] B) :=
    { (algebraMap Ω' (Ω' ⊗[RS] (RS ⊗[A] B))) with
      commutes' := fun a => rfl }
  let bwd : Ω' ⊗[A] B →ₐ[A] Ω' ⊗[RS] (RS ⊗[A] B) :=
    Algebra.TensorProduct.lift incΩ incB (fun _ _ => mul_comm _ _)
  have hfb : bwd.toRingHom.comp fwd.toRingHom = RingHom.id _ := by
    apply RingHom.ext; intro z
    refine TensorProduct.induction_on z (by simp) (fun c w => ?_)
      (fun x y hx hy => by
        change bwd (fwd (x + y)) = x + y
        rw [map_add, map_add]; exact congr_arg₂ (· + ·) hx hy)
    refine TensorProduct.induction_on w (by simp [TensorProduct.tmul_zero]) (fun r b => ?_)
      (fun x y hx hy => by
        change bwd (fwd (c ⊗ₜ[RS] (x + y))) = c ⊗ₜ[RS] (x + y)
        rw [TensorProduct.tmul_add, map_add, map_add]; exact congr_arg₂ (· + ·) hx hy)
    change bwd (incΩ' c * ((algebraMap RS Ω' r) ⊗ₜ[A] b)) = c ⊗ₜ[RS] (r ⊗ₜ[A] b)
    have hmul : incΩ' c * ((algebraMap RS Ω' r) ⊗ₜ[A] b) = (c * algebraMap RS Ω' r) ⊗ₜ[A] b := by
      change (c ⊗ₜ[A] (1 : B)) * ((algebraMap RS Ω' r) ⊗ₜ[A] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hmul]
    change ((c * algebraMap RS Ω' r) ⊗ₜ[RS] (1 : RS ⊗[A] B)) *
      ((1 : Ω') ⊗ₜ[RS] ((1 : RS) ⊗ₜ[A] b)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hsr : r ⊗ₜ[A] b = r • ((1 : RS) ⊗ₜ[A] b) := by
      rw [Algebra.smul_def]
      change r ⊗ₜ[A] b = (r ⊗ₜ[A] 1) * (1 ⊗ₜ[A] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsr, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm (algebraMap RS Ω' r)]
  have hbf : fwd.toRingHom.comp bwd.toRingHom = RingHom.id _ := by
    apply RingHom.ext; intro z
    refine TensorProduct.induction_on z (by simp) (fun c b => ?_)
      (fun x y hx hy => by
        change fwd (bwd (x + y)) = x + y
        rw [map_add, map_add]; exact congr_arg₂ (· + ·) hx hy)
    change fwd ((c ⊗ₜ[RS] (1 : RS ⊗[A] B)) * ((1 : Ω') ⊗ₜ[RS] ((1 : RS) ⊗ₜ[A] b))) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change incΩ' c * ((algebraMap RS Ω' 1) ⊗ₜ[A] b) = c ⊗ₜ[A] b
    rw [map_one]
    change (c ⊗ₜ[A] (1 : B)) * ((1 : Ω') ⊗ₜ[A] b) = c ⊗ₜ[A] b
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact
    { fwd.toRingHom with
      invFun := bwd.toRingHom
      left_inv := fun z => RingHom.congr_fun hfb z
      right_inv := fun z => RingHom.congr_fun hbf z }

/-- The cusp normalization `cuspMor k : 𝔸¹_k ⟶ Spec(k[T^2, T^3])` is locally acyclic for every
`ℓ : ℕ`. -/
lemma cuspMor_isLocallyAcyclic (k : Type u) [Field k] (ℓ : ℕ) :
    IsLocallyAcyclic (cuspMor k) ℓ := by
  intro Ω _ _ x Ω' _ _ t
  let RS : Type u := strictHenselStalk (x ≫ cuspMor k)
  let _ : Algebra (cuspAlg k) RS := (strictHenselFromBase (x ≫ cuspMor k)).toAlgebra
  let RX : Type u := strictHenselStalk x
  let _ : Algebra RS RX := (strictHenselStalkMap (cuspMor k) x).hom.toAlgebra
  let tSpec : Scheme.Spec.obj (op (CommRingCat.of Ω')) ⟶
      Scheme.Spec.obj (op (strictHenselStalk (x ≫ cuspMor k))) := t
  let thom : strictHenselStalk (x ≫ cuspMor k) ⟶ CommRingCat.of Ω' :=
    (Scheme.Spec.preimage tSpec).unop
  have ht : Spec.map thom = t := Scheme.Spec.map_preimage tSpec
  let _ : Algebra RS Ω' := thom.hom.toAlgebra
  let _ : Algebra (cuspAlg k) Ω' := (thom.hom.comp (algebraMap (cuspAlg k) RS)).toAlgebra
  have : IsScalarTower (cuspAlg k) RS Ω' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨eSH⟩ := cuspStrictHenselIso k x
  let eSH' : (RS ⊗[cuspAlg k] Polynomial k) ≃ₐ[RS] RX := eSH
  let eTensor : (Ω' ⊗[RS] RX) ≃+* (Ω' ⊗[cuspAlg k] Polynomial k) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω' ≃ₐ[RS] Ω') eSH'.symm).toRingEquiv.trans
      (cancelTensorRingEquiv (cuspAlg k) RS (Polynomial k) Ω')
  have hpbIso : Nonempty (vanishingCycles (cuspMor k) x t ≅
      Spec (.of (Ω' ⊗[cuspAlg k] Polynomial k))) := by
    let iso1 : pullback (Spec.map (CommRingCat.ofHom (algebraMap RS RX)))
        (Spec.map (CommRingCat.ofHom (algebraMap RS Ω'))) ≅
        Spec (.of (RX ⊗[RS] Ω')) :=
      pullbackSpecIso RS RX Ω'
    let iso0 : vanishingCycles (cuspMor k) x t ≅
        pullback (Spec.map (CommRingCat.ofHom (algebraMap RS RX)))
          (Spec.map (CommRingCat.ofHom (algebraMap RS Ω'))) :=
      pullback.congrHom rfl ht.symm
    let eComm : (RX ⊗[RS] Ω') ≃+* (Ω' ⊗[cuspAlg k] Polynomial k) :=
      (Algebra.TensorProduct.comm RS RX Ω').toRingEquiv.trans eTensor
    let iso2 : Spec (.of (RX ⊗[RS] Ω')) ≅ Spec (.of (Ω' ⊗[cuspAlg k] Polynomial k)) :=
      Scheme.Spec.mapIso (eComm.symm.toCommRingCatIso).op
    exact ⟨iso0.trans (iso1.trans iso2)⟩
  obtain ⟨hY⟩ := hpbIso
  by_cases h2 : algebraMap (cuspAlg k) Ω' (cuspX2 k) = 0
  · obtain ⟨J, hJ, ⟨eK⟩⟩ := cuspFieldFiber_sqZero Ω' h2
    exact isEtaleAcyclic_of_sqZero hJ eK hY ℓ
  · have hu : IsUnit (algebraMap (cuspAlg k) Ω' (cuspX2 k)) := IsUnit.mk0 _ h2
    let eF : (Ω' ⊗[cuspAlg k] Polynomial k) ≃ₐ[Ω'] Ω' := cuspBaseChangeEquivOfIsUnit Ω' hu
    let isoF : Spec (.of (Ω' ⊗[cuspAlg k] Polynomial k)) ≅ Spec (.of Ω') :=
      Scheme.Spec.mapIso (eF.toRingEquiv.symm.toCommRingCatIso).op
    have hbot2 : (⊥ : Ideal Ω') ^ 2 = ⊥ := by rw [pow_two, Ideal.mul_bot]
    let eBot : (Ω' ⧸ (⊥ : Ideal Ω')) ≃+* Ω' := RingEquiv.quotientBot Ω'
    exact isEtaleAcyclic_of_sqZero hbot2 eBot (hY.trans isoF) ℓ

end OMA.P_mo_462523

/-- Positive resolution of MathOverflow 462523: for every algebraically closed field `k` of
characteristic `p ≥ 0` and every prime `ℓ ≠ p`, the normalization
`f : 𝔸¹_k ⟶ Spec(k[T^2, T^3])` of the plane cuspidal cubic is a locally acyclic morphism of
integral `k`-varieties with respect to `Λ = ℤ/ℓ` that is not flat. -/
theorem OMA.solution : type_of% @OMA.S_mo_462523.main := by
  intro k _ _ ℓ _ _
  exact ⟨OMA.P_mo_462523.cuspSource k, OMA.P_mo_462523.cuspTarget k,
    OMA.P_mo_462523.cuspSourceProj k, OMA.P_mo_462523.cuspTargetProj k,
    OMA.P_mo_462523.cuspMor k, OMA.P_mo_462523.cuspMor_comp k,
    OMA.P_mo_462523.cuspSource_isVariety k, OMA.P_mo_462523.cuspTarget_isVariety k,
    OMA.P_mo_462523.cuspMor_isLocallyAcyclic k ℓ, OMA.P_mo_462523.cuspMor_not_flat k⟩
