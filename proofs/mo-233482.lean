import OMAStatements.S_mo_233482
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

-- Disproof of MathOverflow 233482 (Jeremy Berquist):
-- Over any algebraically closed field k of characteristic zero, X = A^4_k is smooth hence log
-- canonical, and Z = V(x^5 + y^5 + z^5, x^5 + 2 y^5 + t^5) is a proper closed 2-dimensional
-- subvariety of X. The blowup B = Bl_Z X is covered by two normal affine hypersurface charts
-- W_0 and W_1, so B is already normal (its normalization is X' = B), yet B is not log canonical:
-- blowing up the fiber V(x, y, z, t) in W_0 produces an exceptional prime divisor E with
-- discrepancy a(E, B) = -2 < -1.

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace MO233482

universe u

/-! ### Section 1. DVR valuations, exterior/tensor powers, and Kaehler differential bases -/

section DVROrder

lemma addVal_eq_zero_of_isUnit {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {u : R} (hu : IsUnit u) :
    IsDiscreteValuationRing.addVal R u = (0 : ℕ∞) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime R
  simpa using IsDiscreteValuationRing.addVal_def' hu.unit hϖ.irreducible 0

lemma isUnit_of_addVal_eq_zero {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {r : R} (hr : r ≠ 0)
    (hv : IsDiscreteValuationRing.addVal R r = (0 : ℕ∞)) : IsUnit r := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ.irreducible
  rw [IsDiscreteValuationRing.addVal_def' u hϖ.irreducible n] at hv
  have hn : n = 0 := Nat.cast_injective (R := ℕ∞) hv
  subst hn
  simp

lemma addVal_ne_top {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {r : R} (hr : r ≠ 0) :
    ∃ a : ℕ, IsDiscreteValuationRing.addVal R r = (a : ℕ∞) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ.irreducible
  exact ⟨n, IsDiscreteValuationRing.addVal_def' u hϖ.irreducible n⟩

lemma hasDVRVal_unique {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] {f : R →+* K} (hf : Function.Injective f) {c : K} {n₁ n₂ : ℤ}
    (h₁ : OMA.S_mo_233482.HasDVRVal f c n₁) (h₂ : OMA.S_mo_233482.HasDVRVal f c n₂) :
    n₁ = n₂ := by
  rcases h₁ with ⟨r₁, s₁, a₁, b₁, _, _, hc₁, hr₁, hs₁, hn₁⟩
  rcases h₂ with ⟨r₂, s₂, a₂, b₂, _, _, hc₂, hr₂, hs₂, hn₂⟩
  have hmul : f (r₁ * s₂) = f (r₂ * s₁) := by
    rw [map_mul, map_mul, ← hc₁, ← hc₂]; ring
  have heq : r₁ * s₂ = r₂ * s₁ := hf hmul
  have hv := congrArg (IsDiscreteValuationRing.addVal R) heq
  rw [AddValuation.map_mul, AddValuation.map_mul, hr₁, hs₂, hr₂, hs₁,
    ← Nat.cast_add, ← Nat.cast_add] at hv
  have hab : a₁ + b₂ = a₂ + b₁ := Nat.cast_injective (R := ℕ∞) hv
  omega

lemma hasDVRVal_of_map {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] (f : R →+* K) {r : R} (hr : r ≠ 0) :
    ∃ a : ℕ, OMA.S_mo_233482.HasDVRVal f (f r) (a : ℤ) := by
  obtain ⟨a, ha⟩ := addVal_ne_top hr
  exact ⟨a, r, 1, a, 0, hr, one_ne_zero, by simp, ha,
    addVal_eq_zero_of_isUnit isUnit_one, by omega⟩

lemma hasDVRVal_of_isUnit {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] (f : R →+* K) {u : R} (hu : IsUnit u) :
    OMA.S_mo_233482.HasDVRVal f (f u) 0 :=
  ⟨u, 1, 0, 0, hu.ne_zero, one_ne_zero, by simp,
    addVal_eq_zero_of_isUnit hu, addVal_eq_zero_of_isUnit isUnit_one, by simp⟩

lemma hasDVRVal_mul_unit {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] (f : R →+* K) {c : K} {u : R} (hu : IsUnit u) {n : ℤ}
    (h : OMA.S_mo_233482.HasDVRVal f (c * f u) n) :
    OMA.S_mo_233482.HasDVRVal f c n := by
  rcases h with ⟨r, s, a, b, hr, hs, hc, hra, hsb, hn⟩
  refine ⟨r, u * s, a, b, hr, mul_ne_zero hu.ne_zero hs, ?_, hra, ?_, hn⟩
  · rw [map_mul, ← mul_assoc, mul_comm c, mul_comm (f u), hc]
  · rw [AddValuation.map_mul, addVal_eq_zero_of_isUnit hu, hsb, zero_add]

lemma mem_range_of_hasDVRVal_zero {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] {f : R →+* K} (hf : Function.Injective f)
    {c : K} (h : OMA.S_mo_233482.HasDVRVal f c 0) :
    c ∈ Set.range f ∧ c⁻¹ ∈ Set.range f := by
  rcases h with ⟨r, s, a, b, hr, hs, hc, hra, hsb, hn⟩
  have hab : a = b := by omega
  subst hab
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime R
  obtain ⟨nr, ur, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ.irreducible
  obtain ⟨ns, us, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hϖ.irreducible
  rw [IsDiscreteValuationRing.addVal_def' ur hϖ.irreducible nr] at hra
  rw [IsDiscreteValuationRing.addVal_def' us hϖ.irreducible ns] at hsb
  have hnr : nr = a := Nat.cast_injective (R := ℕ∞) hra
  have hns : ns = a := Nat.cast_injective (R := ℕ∞) hsb
  subst hnr; subst hns
  have hpow_ne : f (ϖ ^ ns) ≠ 0 := fun h0 =>
    pow_ne_zero ns hϖ.ne_zero (hf (h0.trans (map_zero f).symm))
  have hus_ne : f (us : R) ≠ 0 := fun h0 =>
    Units.ne_zero us (hf (h0.trans (map_zero f).symm))
  have hur_ne : f (ur : R) ≠ 0 := fun h0 =>
    Units.ne_zero ur (hf (h0.trans (map_zero f).symm))
  have hceq : c = f ((ur * us⁻¹ : Rˣ) : R) := by
    rw [Units.val_mul, map_mul]
    have hinv : f ((us⁻¹ : Rˣ) : R) = (f (us : R))⁻¹ := by
      apply mul_left_cancel₀ hus_ne
      rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ hus_ne]
    rw [hinv]
    apply mul_right_cancel₀ hus_ne
    rw [inv_mul_cancel_right₀ hus_ne]
    apply mul_right_cancel₀ hpow_ne
    calc
      c * f (us : R) * f (ϖ ^ ns) = c * f ((us : R) * ϖ ^ ns) := by rw [map_mul]; ring
      _ = f ((ur : R) * ϖ ^ ns) := hc
      _ = f (ur : R) * f (ϖ ^ ns) := by rw [map_mul]
  refine ⟨⟨((ur * us⁻¹ : Rˣ) : R), hceq.symm⟩, ⟨((us * ur⁻¹ : Rˣ) : R), ?_⟩⟩
  apply mul_left_cancel₀ (a := c)
  · rw [hceq]
    intro h0
    exact Units.ne_zero (ur * us⁻¹) (hf (h0.trans (map_zero f).symm))
  · rw [hceq, ← map_mul, ← Units.val_mul, mul_inv_cancel₀]
    · group; simp
    · intro h0
      exact Units.ne_zero (ur * us⁻¹) (hf (h0.trans (map_zero f).symm))

lemma hasDVRVal_ringEquiv {R R' K K' : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Field K'] (eR : R ≃+* R') (eK : K ≃+* K')
    {f : R →+* K} {f' : R' →+* K'} (hcomm : ∀ x, eK (f x) = f' (eR x))
    {c : K} {n : ℤ} :
    OMA.S_mo_233482.HasDVRVal f c n ↔ OMA.S_mo_233482.HasDVRVal f' (eK c) n := by
  have hval : ∀ x : R, x ≠ 0 →
      IsDiscreteValuationRing.addVal R' (eR x) = IsDiscreteValuationRing.addVal R x := by
    intro x hx
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime R
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ.irreducible
    have hϖ' : Irreducible (eR ϖ) :=
      (MulEquiv.irreducible_iff eR.toMulEquiv).mpr hϖ.irreducible
    let u' : R'ˣ := Units.map eR.toMonoidHom u
    have hL : IsDiscreteValuationRing.addVal R' (eR ((u : R) * ϖ ^ m)) = (m : ℕ∞) := by
      rw [map_mul, map_pow]
      exact IsDiscreteValuationRing.addVal_def' u' hϖ' m
    have hR : IsDiscreteValuationRing.addVal R ((u : R) * ϖ ^ m) = (m : ℕ∞) :=
      IsDiscreteValuationRing.addVal_def' u hϖ.irreducible m
    exact hL.trans hR.symm
  constructor
  · rintro ⟨r, s, a, b, hr, hs, hc, hra, hsb, hn⟩
    have hr' : eR r ≠ 0 := fun h0 => hr (eR.injective (h0.trans (map_zero eR).symm))
    have hs' : eR s ≠ 0 := fun h0 => hs (eR.injective (h0.trans (map_zero eR).symm))
    refine ⟨eR r, eR s, a, b, hr', hs', ?_, (hval r hr).trans hra, (hval s hs).trans hsb, hn⟩
    rw [← hcomm, ← hcomm, ← map_mul, hc]
  · rintro ⟨r', s', a, b, hr', hs', hc, hra, hsb, hn⟩
    have hr : eR.symm r' ≠ 0 := fun h0 => hr' (eR.symm.injective (h0.trans (map_zero _).symm))
    have hs : eR.symm s' ≠ 0 := fun h0 => hs' (eR.symm.injective (h0.trans (map_zero _).symm))
    refine ⟨eR.symm r', eR.symm s', a, b, hr, hs, ?_, ?_, ?_, hn⟩
    · apply eK.injective
      rw [map_mul, hcomm, hcomm, eR.apply_symm_apply, eR.apply_symm_apply, hc]
    · rw [← hval _ hr, eR.apply_symm_apply, hra]
    · rw [← hval _ hs, eR.apply_symm_apply, hsb]

end DVROrder

section ExteriorAndTensor

lemma ιMulti_linearCombination {K : Type u} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] {d : ℕ} (v : Fin d → V) (M : Matrix (Fin d) (Fin d) K) :
    exteriorPower.ιMulti K d (fun i => ∑ j : Fin d, M i j • v j) =
      M.det • exteriorPower.ιMulti K d v := by
  let f : V [⋀^Fin d]→ₗ[K] (⋀[K]^d V) := exteriorPower.ιMulti K d
  change f.toMultilinearMap (fun i => ∑ j : Fin d, M i j • v j) = M.det • f v
  rw [MultilinearMap.map_sum_finset]
  have hsmul : ∀ g : Fin d → Fin d,
      f.toMultilinearMap (fun i => M i (g i) • v (g i)) =
        (∏ i : Fin d, M i (g i)) • f (fun i => v (g i)) := fun g =>
    f.toMultilinearMap.map_smul_univ (fun i => M i (g i)) (fun i => v (g i))
  simp_rw [hsmul]
  rw [Matrix.det_apply, Finset.sum_smul]
  symm
  refine Finset.sum_bij_ne_zero (fun σ _ _ => (σ.symm : Fin d → Fin d))
    (fun _ _ _ => Finset.mem_univ _)
    (fun σ₁ _ _ σ₂ _ _ h => Equiv.symm_bijective.injective (Equiv.ext (congrFun h)))
    (fun g _ hg => by
      have hbij : Function.Bijective g := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun i j hij => ?_, rfl⟩
        by_contra hne
        have h0 : f (fun l => v (g l)) = 0 := f.map_eq_zero_of_eq _ (by simp [hij]) hne
        exact hg (by rw [h0, smul_zero])
      let σ := (Equiv.ofBijective g hbij).symm
      have hprod : ∏ i : Fin d, M (σ i) i = ∏ i : Fin d, M i (g i) := by
        rw [← Equiv.prod_comp σ (fun i => M i (g i))]
        exact Finset.prod_congr rfl fun i _ => by
          change M (σ i) i = M (σ i) (Equiv.ofBijective g hbij (σ i)); simp [σ]
      refine ⟨σ, Finset.mem_univ _, ?_, funext fun _ => rfl⟩
      intro h0; apply hg
      change (∏ i, M i (g i)) • f (v ∘ σ.symm) = 0
      have hsgn : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
      rw [← hprod, f.map_perm, hsgn, smul_comm, ← smul_assoc]
      exact h0)
    (fun σ _ _ => by
      have hprod : ∏ i : Fin d, M (σ i) i = ∏ i : Fin d, M i (σ.symm i) := by
        rw [← Equiv.prod_comp σ (fun i => M i (σ.symm i))]
        exact Finset.prod_congr rfl fun i _ => by simp
      have hsgn : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
      change (Equiv.Perm.sign σ • ∏ i, M (σ i) i) • f v =
        (∏ i, M i (σ.symm i)) • f (v ∘ σ.symm)
      rw [← hprod, f.map_perm, hsgn, smul_assoc, smul_comm])

lemma ιMulti_basis_ne_zero {K : Type u} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] {d : ℕ} (b : Module.Basis (Fin d) K V) :
    exteriorPower.ιMulti K d b ≠ 0 := by
  let s : {s : Finset (Fin d) // s.card = d} := ⟨Finset.univ, by simp⟩
  have hfam : exteriorPower.ιMulti_family K d b s = exteriorPower.ιMulti K d b := by
    unfold exteriorPower.ιMulti_family
    congr 1; funext i
    let emb : Fin d ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm s
    have hge : ∀ m : ℕ, (hm : m < d) → m ≤ (emb ⟨m, hm⟩).1 := fun m => by
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : (emb ⟨n, Nat.lt_of_succ_lt hn⟩).1 < (emb ⟨n + 1, hn⟩).1 :=
          emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn)) hlt)
    have hle : ∀ l : ℕ, ∀ m : ℕ, d - 1 - m = l → (hm : m < d) → (emb ⟨m, hm⟩).1 ≤ m := by
      intro l
      induction l with
      | zero =>
        intro m _ hm; have := (emb ⟨m, hm⟩).2; omega
      | succ l' ih =>
        intro m _ hm
        have hm1 : m + 1 < d := by omega
        have hlt : (emb ⟨m, hm⟩).1 < (emb ⟨m + 1, hm1⟩).1 :=
          emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        have := ih (m + 1) (by omega) hm1; omega
    exact congrArg b (Fin.ext (le_antisymm (hle (d - 1 - i.1) i.1 rfl i.2) (hge i.1 i.2)))
  have h1 : exteriorPower.ιMultiDual K d b s (exteriorPower.ιMulti K d b) = 1 := by
    rw [← hfam]; exact exteriorPower.ιMultiDual_apply_diag K d b s
  intro h0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

lemma ιMulti_basis_span {K : Type u} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] {d : ℕ} (b : Module.Basis (Fin d) K V)
    (ω : ⋀[K]^d V) :
    ∃ c : K, ω = c • exteriorPower.ιMulti K d b := by
  have hmem : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K d)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hmem
  · rintro _ ⟨w, rfl⟩
    let M : Matrix (Fin d) (Fin d) K := fun i j => b.repr (w i) j
    refine ⟨M.det, ?_⟩
    have hw : w = fun i => ∑ j : Fin d, M i j • b j := by
      funext i
      simp [M, b.sum_repr (w i)]
    conv_lhs => rw [hw]
    exact ιMulti_linearCombination b M
  · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨cx + cy, by rw [add_smul]⟩
  · rintro a x _ ⟨cx, rfl⟩
    exact ⟨a * cx, by rw [mul_smul]⟩

noncomputable def oneDimDual {K : Type u} [Field K] {L : Type u}
    [AddCommGroup L] [Module K L] {ω₀ : L} (hω₀ : ω₀ ≠ 0)
    (hspan : ∀ ω : L, ∃ c : K, ω = c • ω₀) : L →ₗ[K] K where
  toFun ω := Classical.choose (hspan ω)
  map_add' x y := by
    have hx := Classical.choose_spec (hspan x)
    have hy := Classical.choose_spec (hspan y)
    have hxy := Classical.choose_spec (hspan (x + y))
    have h : Classical.choose (hspan (x + y)) • ω₀ =
        (Classical.choose (hspan x) + Classical.choose (hspan y)) • ω₀ := by
      rw [add_smul, ← hx, ← hy, ← hxy]
    exact smul_left_injective K hω₀ h
  map_smul' a x := by
    have hx := Classical.choose_spec (hspan x)
    have hax := Classical.choose_spec (hspan (a • x))
    have h : Classical.choose (hspan (a • x)) • ω₀ =
        (a * Classical.choose (hspan x)) • ω₀ := by
      rw [mul_smul, ← hx, ← hax]
    simpa using smul_left_injective K hω₀ h

lemma oneDimDual_self {K : Type u} [Field K] {L : Type u}
    [AddCommGroup L] [Module K L] {ω₀ : L} (hω₀ : ω₀ ≠ 0)
    (hspan : ∀ ω : L, ∃ c : K, ω = c • ω₀) :
    oneDimDual hω₀ hspan ω₀ = 1 :=
  smul_left_injective K hω₀ <| by
    simpa [oneDimDual] using (Classical.choose_spec (hspan ω₀)).symm

lemma oneDimDual_spec {K : Type u} [Field K] {L : Type u}
    [AddCommGroup L] [Module K L] {ω₀ : L} (hω₀ : ω₀ ≠ 0)
    (hspan : ∀ ω : L, ∃ c : K, ω = c • ω₀) (ω : L) :
    ω = (oneDimDual hω₀ hspan ω) • ω₀ :=
  Classical.choose_spec (hspan ω)

lemma tprod_const_smul {K : Type u} [Field K] {L : Type u}
    [AddCommGroup L] [Module K L] (m : ℕ) (c : K) (ω : L) :
    PiTensorProduct.tprod K (fun _ : Fin m => c • ω) =
      (c ^ m) • PiTensorProduct.tprod K (fun _ : Fin m => ω) := by
  simpa using (PiTensorProduct.tprod K (s := fun _ : Fin m => L)).map_smul_univ
    (fun _ : Fin m => c) (fun _ : Fin m => ω)

lemma tprod_const_ne_zero {K : Type u} [Field K] {L : Type u}
    [AddCommGroup L] [Module K L] (m : ℕ) {ω₀ : L} (hω₀ : ω₀ ≠ 0)
    (hspan : ∀ ω : L, ∃ c : K, ω = c • ω₀) :
    PiTensorProduct.tprod K (fun _ : Fin m => ω₀) ≠ 0 := by
  let φ := oneDimDual hω₀ hspan
  let μ : MultilinearMap K (fun _ : Fin m => L) K :=
    (MultilinearMap.mkPiRing K (Fin m) (1 : K)).compLinearMap (fun _ => φ)
  let ε : (⨂[K]^m L) →ₗ[K] K := PiTensorProduct.lift μ
  have h1 : ε (PiTensorProduct.tprod K (fun _ : Fin m => ω₀)) = 1 := by
    simp [ε, μ, φ, oneDimDual_self hω₀ hspan]
  intro h0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

lemma tprod_const_span {K : Type u} [Field K] {L : Type u}
    [AddCommGroup L] [Module K L] (m : ℕ) {ω₀ : L} (hω₀ : ω₀ ≠ 0)
    (hspan : ∀ ω : L, ∃ c : K, ω = c • ω₀) (η : ⨂[K]^m L) :
    ∃ c : K, η = c • PiTensorProduct.tprod K (fun _ : Fin m => ω₀) := by
  let φ := oneDimDual hω₀ hspan
  refine PiTensorProduct.induction_on' η ?_ ?_
  · intro r f
    refine ⟨r * ∏ i : Fin m, φ (f i), ?_⟩
    have hf : f = fun i => φ (f i) • ω₀ :=
      funext fun i => oneDimDual_spec hω₀ hspan (f i)
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
    conv_lhs => rw [hf]
    rw [(PiTensorProduct.tprod K (s := fun _ : Fin m => L)).map_smul_univ
      (fun i => φ (f i)) (fun _ => ω₀), mul_smul]
  · rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨cx + cy, by rw [add_smul]⟩

/-- Universal extension of a `k`-derivation `R → S` across any localization `IsLocalization p S`. -/
noncomputable def derivationLocalizationExtend {k R S : Type u} [CommRing k] [CommRing R]
    [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (p : Submonoid R) [IsLocalization p S] (δ : Derivation k R S) : Derivation k S S := by
  let invP : p → S := fun s => ↑(IsLocalization.map_units S s).unit⁻¹
  have hinvP : ∀ s : p, algebraMap R S (s : R) * invP s = 1 := fun s =>
    (IsLocalization.map_units S s).unit.mul_inv
  have hinvMul : ∀ s₁ s₂ : p, invP (s₁ * s₂) = invP s₁ * invP s₂ := fun s₁ s₂ => by
    have h12 := hinvP (s₁ * s₂)
    simp only [Submonoid.coe_mul, map_mul] at h12
    calc
      invP (s₁ * s₂) = (algebraMap R S (s₁ : R) * invP s₁) *
          (algebraMap R S (s₂ : R) * invP s₂) * invP (s₁ * s₂) := by
        rw [hinvP s₁, hinvP s₂, one_mul, one_mul]
      _ = (invP s₁ * invP s₂) *
          ((algebraMap R S (s₁ : R) * algebraMap R S (s₂ : R)) * invP (s₁ * s₂)) := by ring
      _ = invP s₁ * invP s₂ := by rw [h12, mul_one]
  have hwell : ∀ (a₁ a₂ : R) (s₁ s₂ : p),
      IsLocalization.mk' S a₁ s₁ = IsLocalization.mk' S a₂ s₂ →
      (δ a₁ * algebraMap R S (s₁ : R) - algebraMap R S a₁ * δ (s₁ : R)) * invP s₁ ^ 2 =
        (δ a₂ * algebraMap R S (s₂ : R) - algebraMap R S a₂ * δ (s₂ : R)) * invP s₂ ^ 2 := by
    intro a₁ a₂ s₁ s₂ heq
    obtain ⟨t, ht⟩ := IsLocalization.eq.mp heq
    have ht' : (t : R) * (a₁ * (s₂ : R)) = (t : R) * (a₂ * (s₁ : R)) := by
      linear_combination ht
    have hmap : algebraMap R S a₁ * algebraMap R S (s₂ : R) =
        algebraMap R S a₂ * algebraMap R S (s₁ : R) := by
      have := congrArg (algebraMap R S) ht'
      simp only [map_mul] at this
      calc
        algebraMap R S a₁ * algebraMap R S (s₂ : R)
            = invP t * (algebraMap R S (t : R) *
                (algebraMap R S a₁ * algebraMap R S (s₂ : R))) := by
              rw [← mul_assoc, mul_comm (invP t), hinvP t, one_mul]
        _ = invP t * (algebraMap R S (t : R) *
                (algebraMap R S a₂ * algebraMap R S (s₁ : R))) := by rw [this]
        _ = algebraMap R S a₂ * algebraMap R S (s₁ : R) := by
              rw [← mul_assoc, mul_comm (invP t), hinvP t, one_mul]
    have hd := congrArg δ ht'
    simp only [Derivation.leibniz, Algebra.smul_def, map_mul] at hd
    have hd' : algebraMap R S (a₁ : R) * δ (s₂ : R) + algebraMap R S (s₂ : R) * δ a₁ =
        algebraMap R S a₂ * δ (s₁ : R) + algebraMap R S (s₁ : R) * δ a₂ := by
      have hsub : algebraMap R S (t : R) *
          ((algebraMap R S a₁ * δ (s₂ : R) + algebraMap R S (s₂ : R) * δ a₁) -
            (algebraMap R S a₂ * δ (s₁ : R) + algebraMap R S (s₁ : R) * δ a₂)) = 0 := by
        linear_combination hd - δ (t : R) * hmap
      refine sub_eq_zero.mp ?_
      calc
        _ = invP t * (algebraMap R S (t : R) * _) := by
          rw [← mul_assoc, mul_comm (invP t), hinvP t, one_mul]
        _ = 0 := by rw [hsub, mul_zero]
    have h1 : algebraMap R S (s₂ : R) * δ a₁ =
        algebraMap R S a₂ * δ (s₁ : R) + algebraMap R S (s₁ : R) * δ a₂ -
          algebraMap R S a₁ * δ (s₂ : R) := by linear_combination hd'
    have hs₁2 : algebraMap R S (s₁ : R) ^ 2 * invP s₁ ^ 2 = 1 := by
      rw [← mul_pow, hinvP s₁, one_pow]
    have hs₂2 : algebraMap R S (s₂ : R) ^ 2 * invP s₂ ^ 2 = 1 := by
      rw [← mul_pow, hinvP s₂, one_pow]
    calc
      (δ a₁ * algebraMap R S (s₁ : R) - algebraMap R S a₁ * δ (s₁ : R)) * invP s₁ ^ 2
          = ((δ a₁ * algebraMap R S (s₁ : R) - algebraMap R S a₁ * δ (s₁ : R)) *
              algebraMap R S (s₂ : R) ^ 2) * (invP s₁ ^ 2 * invP s₂ ^ 2) := by
            linear_combination
              (δ a₁ * algebraMap R S (s₁ : R) - algebraMap R S a₁ * δ (s₁ : R)) *
                invP s₁ ^ 2 * (-hs₂2)
      _ = ((δ a₂ * algebraMap R S (s₂ : R) - algebraMap R S a₂ * δ (s₂ : R)) *
              algebraMap R S (s₁ : R) ^ 2) * (invP s₁ ^ 2 * invP s₂ ^ 2) := by
            congr 1
            calc
              (δ a₁ * algebraMap R S (s₁ : R) - algebraMap R S a₁ * δ (s₁ : R)) *
                  algebraMap R S (s₂ : R) ^ 2
                  = (algebraMap R S (s₂ : R) * δ a₁) *
                      (algebraMap R S (s₁ : R) * algebraMap R S (s₂ : R)) -
                    (algebraMap R S a₁ * algebraMap R S (s₂ : R)) *
                      (δ (s₁ : R) * algebraMap R S (s₂ : R)) := by ring
              _ = (algebraMap R S a₂ * δ (s₁ : R) + algebraMap R S (s₁ : R) * δ a₂ -
                      algebraMap R S a₁ * δ (s₂ : R)) *
                      (algebraMap R S (s₁ : R) * algebraMap R S (s₂ : R)) -
                    (algebraMap R S a₂ * algebraMap R S (s₁ : R)) *
                      (δ (s₁ : R) * algebraMap R S (s₂ : R)) := by rw [h1, hmap]
              _ = δ a₂ * algebraMap R S (s₂ : R) * algebraMap R S (s₁ : R) ^ 2 -
                    (algebraMap R S a₁ * algebraMap R S (s₂ : R)) *
                      (δ (s₂ : R) * algebraMap R S (s₁ : R)) := by ring
              _ = (δ a₂ * algebraMap R S (s₂ : R) - algebraMap R S a₂ * δ (s₂ : R)) *
                    algebraMap R S (s₁ : R) ^ 2 := by rw [hmap]; ring
      _ = (δ a₂ * algebraMap R S (s₂ : R) - algebraMap R S a₂ * δ (s₂ : R)) * invP s₂ ^ 2 := by
            linear_combination
              (δ a₂ * algebraMap R S (s₂ : R) - algebraMap R S a₂ * δ (s₂ : R)) *
                invP s₂ ^ 2 * hs₁2
  let dFun : S → S := fun z =>
    let q := Classical.choose (IsLocalization.mk'_surjective p z)
    (δ q.1 * algebraMap R S (q.2 : R) - algebraMap R S q.1 * δ (q.2 : R)) * invP q.2 ^ 2
  have hdMk : ∀ (a : R) (s : p),
      dFun (IsLocalization.mk' S a s) =
        (δ a * algebraMap R S (s : R) - algebraMap R S a * δ (s : R)) * invP s ^ 2 := fun a s =>
    hwell _ a _ s (Classical.choose_spec
      (IsLocalization.mk'_surjective p (IsLocalization.mk' S a s)))
  have hmkEq : ∀ (a : R) (s : p),
      IsLocalization.mk' S a s = algebraMap R S a * invP s := fun a s => by
    calc
      IsLocalization.mk' S a s
          = invP s * (algebraMap R S (s : R) * IsLocalization.mk' S a s) := by
            rw [← mul_assoc, mul_comm (invP s), hinvP s, one_mul]
      _ = algebraMap R S a * invP s := by rw [IsLocalization.mk'_spec', mul_comm]
  exact
    { toFun := dFun
      map_add' := fun z₁ z₂ => by
        obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective p z₁
        obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective p z₂
        have hadd : IsLocalization.mk' S a₁ s₁ + IsLocalization.mk' S a₂ s₂ =
            IsLocalization.mk' S (a₁ * (s₂ : R) + a₂ * (s₁ : R)) (s₁ * s₂) := by
          rw [IsLocalization.mk'_add]
        rw [hadd, hdMk, hdMk, hdMk, Submonoid.coe_mul, map_add, Derivation.leibniz,
          Derivation.leibniz, Derivation.leibniz, hinvMul]
        simp only [Algebra.smul_def, map_add, map_mul]
        calc
          _ = (δ a₁ * algebraMap R S (s₁ : R) - algebraMap R S a₁ * δ (s₁ : R)) *
                invP s₁ ^ 2 * (algebraMap R S (s₂ : R) * invP s₂) ^ 2 +
              (δ a₂ * algebraMap R S (s₂ : R) - algebraMap R S a₂ * δ (s₂ : R)) *
                invP s₂ ^ 2 * (algebraMap R S (s₁ : R) * invP s₁) ^ 2 := by ring
          _ = _ := by rw [hinvP s₁, hinvP s₂]; ring
      map_smul' := fun c z => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p z
        simp only [Algebra.smul_def, RingHom.id_apply, IsScalarTower.algebraMap_apply k R S c]
        have hmul : algebraMap R S (algebraMap k R c) * IsLocalization.mk' S a s =
            IsLocalization.mk' S (algebraMap k R c * a) s := by
          rw [← IsLocalization.mk'_one (M := p) S (algebraMap k R c),
            ← IsLocalization.mk'_mul, one_mul]
        rw [hmul, hdMk, hdMk, Derivation.leibniz, Derivation.map_algebraMap]
        simp only [Algebra.smul_def, map_mul, mul_zero, add_zero]; ring
      map_one_eq_zero' := by
        change dFun 1 = 0
        rw [← (algebraMap R S).map_one, ← IsLocalization.mk'_one (M := p) S 1, hdMk]
        simp [Derivation.map_one_eq_zero]
      leibniz' := fun z₁ z₂ => by
        obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective p z₁
        obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective p z₂
        change dFun (IsLocalization.mk' S a₁ s₁ * IsLocalization.mk' S a₂ s₂) =
          IsLocalization.mk' S a₁ s₁ * dFun (IsLocalization.mk' S a₂ s₂) +
          IsLocalization.mk' S a₂ s₂ * dFun (IsLocalization.mk' S a₁ s₁)
        rw [← IsLocalization.mk'_mul, hdMk, hdMk, hdMk,
          Submonoid.coe_mul, Derivation.leibniz, Derivation.leibniz, hinvMul,
          hmkEq a₁ s₁, hmkEq a₂ s₂]
        simp only [Algebra.smul_def, map_mul]
        calc
          _ = (algebraMap R S a₁ * invP s₁) *
                ((δ a₂ * algebraMap R S (s₂ : R) - algebraMap R S a₂ * δ (s₂ : R)) *
                  invP s₂ ^ 2) * (algebraMap R S (s₁ : R) * invP s₁) +
              (algebraMap R S a₂ * invP s₂) *
                ((δ a₁ * algebraMap R S (s₁ : R) - algebraMap R S a₁ * δ (s₁ : R)) *
                  invP s₁ ^ 2) * (algebraMap R S (s₂ : R) * invP s₂) := by ring
          _ = _ := by rw [hinvP s₁, hinvP s₂]; ring }

lemma derivationLocalizationExtend_algebraMap {k R S : Type u} [CommRing k] [CommRing R]
    [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (p : Submonoid R) [IsLocalization p S] (δ : Derivation k R S) (a : R) :
    derivationLocalizationExtend p δ (algebraMap R S a) = δ a := by
  have hmk : IsLocalization.mk' S a (1 : p) = algebraMap R S a := IsLocalization.mk'_one S a
  let q := Classical.choose (IsLocalization.mk'_surjective p (algebraMap R S a))
  change (δ q.1 * algebraMap R S (q.2 : R) - algebraMap R S q.1 * δ (q.2 : R)) *
      (↑(IsLocalization.map_units S q.2).unit⁻¹ : S) ^ 2 = δ a
  have hq : IsLocalization.mk' S q.1 q.2 = algebraMap R S a :=
    Classical.choose_spec (IsLocalization.mk'_surjective p (algebraMap R S a))
  have hqa : algebraMap R S q.1 = algebraMap R S a * algebraMap R S (q.2 : R) := by
    rw [← IsLocalization.mk'_spec' S q.1 q.2, hq, mul_comm]
  obtain ⟨t, ht⟩ := IsLocalization.eq.mp (hq.trans hmk.symm)
  have ht' : (t : R) * q.1 = (t : R) * (a * (q.2 : R)) := by
    simp only [Submonoid.coe_one, one_mul] at ht; linear_combination ht
  have hd := congrArg δ ht'
  simp only [Derivation.leibniz, Algebra.smul_def, map_mul] at hd
  have htu : IsUnit (algebraMap R S (t : R)) := IsLocalization.map_units S t
  have hdq : δ q.1 = algebraMap R S a * δ (q.2 : R) + algebraMap R S (q.2 : R) * δ a :=
    htu.mul_left_cancel (by linear_combination hd - δ (t : R) * hqa)
  have hqs : algebraMap R S (q.2 : R) * (↑(IsLocalization.map_units S q.2).unit⁻¹ : S) = 1 :=
    (IsLocalization.map_units S q.2).unit.mul_inv
  rw [hdq, hqa]
  calc
    ((algebraMap R S a * δ (q.2 : R) + algebraMap R S (q.2 : R) * δ a) *
        algebraMap R S (q.2 : R) -
      algebraMap R S a * algebraMap R S (q.2 : R) * δ (q.2 : R)) *
        (↑(IsLocalization.map_units S q.2).unit⁻¹ : S) ^ 2
        = δ a * (algebraMap R S (q.2 : R) *
            (↑(IsLocalization.map_units S q.2).unit⁻¹ : S)) ^ 2 := by ring
    _ = δ a := by rw [hqs, one_pow, mul_one]

/-- Any `R`-basis of `Ω[R⁄k]` pushes forward along any localization `IsLocalization p S` to a free
`S`-basis of `Ω[S⁄k]`. -/
lemma kaehlerMap_basis_of_isLocalization {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (p : Submonoid R) [IsLocalization p S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R Ω[R⁄k]) :
    LinearIndependent S (fun i : ι => KaehlerDifferential.map k k R S (b i)) ∧
      Submodule.span S (Set.range (fun i : ι => KaehlerDifferential.map k k R S (b i))) = ⊤ := by
  let v : ι → Ω[S⁄k] := fun i => KaehlerDifferential.map k k R S (b i)
  have hDR : ∀ a : R, KaehlerDifferential.D k S (algebraMap R S a) ∈
      Submodule.span S (Set.range v) := fun a => by
    rw [← KaehlerDifferential.map_D k k R S a, ← b.sum_repr (KaehlerDifferential.D k R a),
      map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul S]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : Submodule.span S (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation k S, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj p z
    have hsu : IsUnit (algebraMap R S (s : R)) := IsLocalization.map_units S s
    have hD := congrArg (KaehlerDifferential.D k S) hzs
    rw [Derivation.leibniz] at hD
    have hDz : KaehlerDifferential.D k S z =
        (↑hsu.unit⁻¹ : S) • (KaehlerDifferential.D k S (algebraMap R S a) -
          z • KaehlerDifferential.D k S (algebraMap R S (s : R))) := by
      have h1 : algebraMap R S (s : R) • KaehlerDifferential.D k S z =
          KaehlerDifferential.D k S (algebraMap R S a) -
            z • KaehlerDifferential.D k S (algebraMap R S (s : R)) :=
        eq_sub_of_add_eq' hD
      have h2 := congrArg ((↑hsu.unit⁻¹ : S) • ·) h1
      have hinv : (↑hsu.unit⁻¹ : S) * algebraMap R S (s : R) = 1 := hsu.unit.inv_mul
      rwa [← mul_smul, hinv, one_smul] at h2
    rw [hDz]
    exact Submodule.smul_mem _ _ (sub_mem (hDR a) (Submodule.smul_mem _ _ (hDR s)))
  have hli : LinearIndependent S v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i₀
    let coordS : Ω[R⁄k] →ₗ[R] S := (Algebra.linearMap R S).comp (b.coord i₀)
    let δR : Derivation k R S := coordS.compDer (KaehlerDifferential.D k R)
    let δS : Derivation k S S := derivationLocalizationExtend p δR
    let φ : Ω[S⁄k] →ₗ[S] S := Derivation.liftKaehlerDifferential δS
    have hφ_map : ∀ ω : Ω[R⁄k], φ (KaehlerDifferential.map k k R S ω) = coordS ω := fun ω => by
      have hmem : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
        rw [KaehlerDifferential.span_range_derivation k R]; trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
        (fun r x _ hx => by
          rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul S, LinearMap.map_smul, hx,
            LinearMap.map_smul, smul_eq_mul, Algebra.smul_def]) hmem
      rintro _ ⟨a, rfl⟩
      simp [φ, δS, KaehlerDifferential.map_D, derivationLocalizationExtend_algebraMap, δR]
    have h0 := congrArg φ hg
    simp only [map_sum, LinearMap.map_smul, map_zero, v, hφ_map, coordS, LinearMap.comp_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Algebra.linearMap_apply, smul_eq_mul] at h0
    have h0' : ∑ i : ι, (if i = i₀ then g i else 0) = 0 := by
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
      by_cases h : i = i₀
      · rw [if_pos h, if_pos h, map_one, mul_one]
      · rw [if_neg h, if_neg h, map_zero, mul_zero]
    rwa [Finset.sum_ite_eq' Finset.univ i₀ g, if_pos (Finset.mem_univ i₀)] at h0'
  exact ⟨hli, hspan⟩

lemma kaehlerMap_basis {k : Type u} [Field k] {R K : Type u}
    [CommRing R] [IsDomain R] [Field K] [Algebra k R] [Algebra k K]
    [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R Ω[R⁄k]) :
    Nonempty (Module.Basis ι K Ω[K⁄k]) ∧
      LinearIndependent K (fun i : ι => KaehlerDifferential.map k k R K (b i)) ∧
      Submodule.span K (Set.range (fun i : ι => KaehlerDifferential.map k k R K (b i))) = ⊤ := by
  obtain ⟨hli, hspan⟩ := kaehlerMap_basis_of_isLocalization (nonZeroDivisors R) (S := K) b
  exact ⟨⟨Module.Basis.mk hli hspan.ge⟩, hli, hspan⟩

lemma pluriBasisForm_ne_zero (k : Type u) [Field k] {R K : Type u}
    [CommRing R] [IsDomain R] [Field K] [Algebra k R] [Algebra k K]
    (ι : R →ₐ[k] K) (m : ℕ)
    (hfrac : letI : Algebra R K := ι.toRingHom.toAlgebra; IsFractionRing R K)
    (b : Module.Basis (Fin (Module.finrank K Ω[K⁄k])) R Ω[R⁄k]) :
    OMA.S_mo_233482.pluriBasisForm k ι m b ≠ 0 := by
  let : Algebra R K := ι.toRingHom.toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  have : IsFractionRing R K := hfrac
  obtain ⟨-, hli, hspan⟩ := kaehlerMap_basis (k := k) (R := R) (K := K) b
  let bK : Module.Basis (Fin (Module.finrank K Ω[K⁄k])) K Ω[K⁄k] :=
    Module.Basis.mk hli hspan.ge
  have hbK : (bK : _ → Ω[K⁄k]) = fun i => KaehlerDifferential.map k k R K (b i) := by
    funext i; simp [bK]
  have hω : exteriorPower.ιMulti K (Module.finrank K Ω[K⁄k]) bK ≠ 0 :=
    ιMulti_basis_ne_zero bK
  have hne := tprod_const_ne_zero m hω (ιMulti_basis_span bK)
  rw [hbK] at hne
  exact hne

lemma pluriBasisForm_change (k : Type u) [Field k] {R K : Type u}
    [CommRing R] [IsDomain R] [Field K] [Algebra k R] [Algebra k K]
    (ι : R →ₐ[k] K) (m : ℕ) (hι : Function.Injective ι)
    (b₁ b₂ : Module.Basis (Fin (Module.finrank K Ω[K⁄k])) R Ω[R⁄k]) :
    ∃ u : R, IsUnit u ∧
      OMA.S_mo_233482.pluriBasisForm k ι m b₂ =
        ι u • OMA.S_mo_233482.pluriBasisForm k ι m b₁ := by
  let : Algebra R K := ι.toRingHom.toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  let d := Module.finrank K Ω[K⁄k]
  let M : Matrix (Fin d) (Fin d) R := fun i j => b₁.repr (b₂ i) j
  let N : Matrix (Fin d) (Fin d) R := fun i j => b₂.repr (b₁ i) j
  have hMN : N * M = 1 := by
    ext i j
    simp only [Matrix.one_apply, M, N]
    have hsum : b₁ i = ∑ l : Fin d, b₂.repr (b₁ i) l • b₂ l := (b₂.sum_repr (b₁ i)).symm
    have h1 : (b₁.repr (b₁ i)) j = ∑ l : Fin d, b₂.repr (b₁ i) l * b₁.repr (b₂ l) j := by
      conv_lhs => rw [hsum]
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => by simp [smul_eq_mul]
    change ∑ l : Fin d, b₂.repr (b₁ i) l * b₁.repr (b₂ l) j = if i = j then 1 else 0
    rw [← h1, b₁.repr_self, Finsupp.single_apply]
  have hdet : IsUnit M.det :=
    IsUnit.of_mul_eq_one_right N.det (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
  refine ⟨M.det ^ m, hdet.pow m, ?_⟩
  have hvec : (fun i : Fin d => KaehlerDifferential.map k k R K (b₂ i)) =
      fun i : Fin d => ∑ j : Fin d,
        (M.map ι.toRingHom) i j • KaehlerDifferential.map k k R K (b₁ j) := by
    funext i
    conv_lhs => rw [← b₁.sum_repr (b₂ i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul K]
    rfl
  have hdet_map : (M.map ι.toRingHom).det = ι M.det :=
    (RingHom.map_det ι.toRingHom M).symm
  have hω : exteriorPower.ιMulti K d (fun i => KaehlerDifferential.map k k R K (b₂ i)) =
      ι M.det • exteriorPower.ιMulti K d (fun i => KaehlerDifferential.map k k R K (b₁ i)) := by
    rw [hvec, ιMulti_linearCombination, hdet_map]
  have _ := hι
  change PiTensorProduct.tprod K
      (fun _ : Fin m => exteriorPower.ιMulti K d
        (fun i => KaehlerDifferential.map k k R K (b₂ i))) = _
  rw [hω, tprod_const_smul, map_pow]
  rfl

lemma hasPluriOrder_unique (k : Type u) [Field k] {R K : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra k R] [Algebra k K]
    (ι : R →ₐ[k] K) (m : ℕ)
    (hfrac : letI : Algebra R K := ι.toRingHom.toAlgebra; IsFractionRing R K)
    {η : ⨂[K]^m (⋀[K]^(Module.finrank K Ω[K⁄k]) Ω[K⁄k])} {n₁ n₂ : ℤ}
    (h₁ : OMA.S_mo_233482.HasPluriOrder k ι m η n₁)
    (h₂ : OMA.S_mo_233482.HasPluriOrder k ι m η n₂) :
    n₁ = n₂ := by
  let : Algebra R K := ι.toRingHom.toAlgebra
  have : IsFractionRing R K := hfrac
  have hι : Function.Injective ι := IsFractionRing.injective R K
  rcases h₁ with ⟨b₁, c₁, hη₁, hv₁⟩
  rcases h₂ with ⟨b₂, c₂, hη₂, hv₂⟩
  obtain ⟨u, hu, hch⟩ := pluriBasisForm_change k ι m hι b₁ b₂
  have hne := pluriBasisForm_ne_zero k ι m hfrac b₁
  have heq : c₁ • OMA.S_mo_233482.pluriBasisForm k ι m b₁ =
      (c₂ * ι u) • OMA.S_mo_233482.pluriBasisForm k ι m b₁ := by
    rw [mul_smul, ← hch, ← hη₂, ← hη₁]
  have hc : c₁ = c₂ * ι u := smul_left_injective K hne heq
  rw [hc] at hv₁
  exact hasDVRVal_unique hι (hasDVRVal_mul_unit ι.toRingHom hu hv₁) hv₂

lemma hasPluriOrder_of_ringEquiv (k : Type u) [Field k] {R R' K : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Algebra k R] [Algebra k R'] [Algebra k K]
    (eR : R ≃ₐ[k] R') (ι : R →ₐ[k] K) (ι' : R' →ₐ[k] K)
    (hcomm : ∀ x, ι' (eR x) = ι x) (m : ℕ)
    {η : ⨂[K]^m (⋀[K]^(Module.finrank K Ω[K⁄k]) Ω[K⁄k])} {n : ℤ}
    (h : OMA.S_mo_233482.HasPluriOrder k ι m η n) :
    OMA.S_mo_233482.HasPluriOrder k ι' m η n := by
  rcases h with ⟨b, c, hη, hv⟩
  let : Algebra R R' := eR.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k R R' :=
    IsScalarTower.of_algebraMap_eq' eR.toAlgHom.comp_algebraMap.symm
  let : Algebra R' R := eR.symm.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k R' R :=
    IsScalarTower.of_algebraMap_eq' eR.symm.toAlgHom.comp_algebraMap.symm
  let f₁ := KaehlerDifferential.map k k R R'
  let f₂ := KaehlerDifferential.map k k R' R
  have hf₂₁ : ∀ ω : Ω[R⁄k], f₂ (f₁ ω) = ω := by
    have hmem : ∀ ω : Ω[R⁄k], ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
      intro ω; rw [KaehlerDifferential.span_range_derivation]; trivial
    intro ω
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
      (fun r x _ hx => ?_) (hmem ω)
    · rintro _ ⟨a, rfl⟩
      simp [f₁, f₂, KaehlerDifferential.map_D]
      change KaehlerDifferential.D k R (eR.symm (eR a)) = _
      simp
    · have h1 : f₁ (r • x) = eR r • f₁ x := LinearMap.map_smul f₁ r x
      have h2 : f₂ (eR r • f₁ x) = eR.symm (eR r) • f₂ (f₁ x) :=
        LinearMap.map_smul f₂ (eR r) (f₁ x)
      rw [h1, h2, eR.symm_apply_apply, hx]
  have hf₁₂ : ∀ ω : Ω[R'⁄k], f₁ (f₂ ω) = ω := by
    have hmem : ∀ ω : Ω[R'⁄k],
        ω ∈ Submodule.span R' (Set.range (KaehlerDifferential.D k R')) := by
      intro ω; rw [KaehlerDifferential.span_range_derivation]; trivial
    intro ω
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
      (fun r x _ hx => ?_) (hmem ω)
    · rintro _ ⟨a, rfl⟩
      simp [f₁, f₂, KaehlerDifferential.map_D]
      change KaehlerDifferential.D k R' (eR (eR.symm a)) = _
      simp
    · have h1 : f₂ (r • x) = eR.symm r • f₂ x := LinearMap.map_smul f₂ r x
      have h2 : f₁ (eR.symm r • f₂ x) = eR (eR.symm r) • f₁ (f₂ x) :=
        LinearMap.map_smul f₁ (eR.symm r) (f₂ x)
      rw [h1, h2, eR.apply_symm_apply, hx]
  let d := Module.finrank K Ω[K⁄k]
  have hli' : LinearIndependent R' (fun i : Fin d => f₁ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : f₂ (∑ i : Fin d, g i • f₁ (b i)) = 0 := by rw [hg, map_zero]
    rw [map_sum] at h0
    have h0' : ∑ i : Fin d, eR.symm (g i) • b i = 0 := by
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : f₂ (g i • f₁ (b i)) = eR.symm (g i) • f₂ (f₁ (b i)) :=
        LinearMap.map_smul f₂ (g i) (f₁ (b i))
      rw [h2, hf₂₁]
    intro i
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ h0' i
    exact eR.symm.injective (hi.trans (map_zero _).symm)
  have hsp' : ⊤ ≤ Submodule.span R' (Set.range (fun i : Fin d => f₁ (b i))) := by
    rintro ω -
    rw [← hf₁₂ ω, ← b.sum_repr (f₂ ω), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 : f₁ ((b.repr (f₂ ω) i) • b i) = eR (b.repr (f₂ ω) i) • f₁ (b i) :=
      LinearMap.map_smul f₁ _ _
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin d) R' Ω[R'⁄k] := Module.Basis.mk hli' hsp'
  refine ⟨b', c, ?_, ?_⟩
  · rw [hη]; congr 1
    let mapRK : Ω[R⁄k] → Ω[K⁄k] :=
      letI : Algebra R K := ι.toRingHom.toAlgebra
      have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
      fun w => KaehlerDifferential.map k k R K w
    let mapR'K : Ω[R'⁄k] → Ω[K⁄k] :=
      letI : Algebra R' K := ι'.toRingHom.toAlgebra
      have : IsScalarTower k R' K := IsScalarTower.of_algebraMap_eq' ι'.comp_algebraMap.symm
      fun w => KaehlerDifferential.map k k R' K w
    have hmapRK_zero : mapRK 0 = 0 := by
      let : Algebra R K := ι.toRingHom.toAlgebra
      have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
      exact map_zero (KaehlerDifferential.map k k R K)
    have hmapR'K_zero : mapR'K 0 = 0 := by
      let : Algebra R' K := ι'.toRingHom.toAlgebra
      have : IsScalarTower k R' K := IsScalarTower.of_algebraMap_eq' ι'.comp_algebraMap.symm
      exact map_zero (KaehlerDifferential.map k k R' K)
    have hmapRK_add : ∀ x y, mapRK (x + y) = mapRK x + mapRK y := fun x y => by
      let : Algebra R K := ι.toRingHom.toAlgebra
      have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
      exact map_add (KaehlerDifferential.map k k R K) x y
    have hmapR'K_add : ∀ x y, mapR'K (x + y) = mapR'K x + mapR'K y := fun x y => by
      let : Algebra R' K := ι'.toRingHom.toAlgebra
      have : IsScalarTower k R' K := IsScalarTower.of_algebraMap_eq' ι'.comp_algebraMap.symm
      exact map_add (KaehlerDifferential.map k k R' K) x y
    have hmapRK_D : ∀ a : R, mapRK (KaehlerDifferential.D k R a) =
        KaehlerDifferential.D k K (ι a) := fun a => by
      let : Algebra R K := ι.toRingHom.toAlgebra
      have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
      exact KaehlerDifferential.map_D k k R K a
    have hmapR'K_D : ∀ a : R', mapR'K (KaehlerDifferential.D k R' a) =
        KaehlerDifferential.D k K (ι' a) := fun a => by
      let : Algebra R' K := ι'.toRingHom.toAlgebra
      have : IsScalarTower k R' K := IsScalarTower.of_algebraMap_eq' ι'.comp_algebraMap.symm
      exact KaehlerDifferential.map_D k k R' K a
    have hmapRK_smul : ∀ (r : R) (x : Ω[R⁄k]), mapRK (r • x) = ι r • mapRK x := fun r x => by
      let : Algebra R K := ι.toRingHom.toAlgebra
      have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
      exact LinearMap.map_smul (KaehlerDifferential.map k k R K) r x
    have hmapR'K_smul : ∀ (r : R') (x : Ω[R'⁄k]), mapR'K (r • x) = ι' r • mapR'K x := fun r x => by
      let : Algebra R' K := ι'.toRingHom.toAlgebra
      have : IsScalarTower k R' K := IsScalarTower.of_algebraMap_eq' ι'.comp_algebraMap.symm
      exact LinearMap.map_smul (KaehlerDifferential.map k k R' K) r x
    have hcomp : ∀ ω : Ω[R⁄k], mapR'K (f₁ ω) = mapRK ω := by
      intro ω
      have hmem : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
        rw [KaehlerDifferential.span_range_derivation k R]; trivial
      refine Submodule.span_induction ?_ (by rw [map_zero, hmapR'K_zero, hmapRK_zero])
        (fun _ _ _ _ hx hy => by rw [map_add, hmapR'K_add, hmapRK_add, hx, hy])
        (fun r x _ hx => ?_) hmem
      · rintro _ ⟨a, rfl⟩
        simp only [f₁, KaehlerDifferential.map_D, hmapR'K_D, hmapRK_D]
        exact congrArg (KaehlerDifferential.D k K) (hcomm a)
      · have h1 : f₁ (r • x) = eR r • f₁ x := LinearMap.map_smul f₁ r x
        rw [h1, hmapR'K_smul, hmapRK_smul, hx, hcomm]
    change PiTensorProduct.tprod K (fun _ : Fin m =>
        exteriorPower.ιMulti K d (fun i => mapRK (b i))) =
      PiTensorProduct.tprod K (fun _ : Fin m =>
        exteriorPower.ιMulti K d (fun i => mapR'K (b' i)))
    congr 1; funext _; congr 1; funext i
    simp only [b', Module.Basis.mk_apply]
    exact (hcomp (b i)).symm
  · exact (hasDVRVal_ringEquiv eR.toRingEquiv (RingEquiv.refl K)
      (fun x => (hcomm x).symm)).mp hv

end ExteriorAndTensor

section KaehlerBases

/-- Extension of a `k`-derivation from a subfield `L ≤ K` to all of `K` in characteristic zero. -/
lemma exists_derivation_extend {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    (L : Subfield K) (hkL : ∀ a : k, algebraMap k K a ∈ L)
    (δ₀ : L → K) (hadd₀ : ∀ x y, δ₀ (x + y) = δ₀ x + δ₀ y)
    (hmul₀ : ∀ x y, δ₀ (x * y) = (x : K) * δ₀ y + (y : K) * δ₀ x)
    (hk₀ : ∀ a : k, δ₀ ⟨algebraMap k K a, hkL a⟩ = 0) :
    ∃ δ : Derivation k K K, ∀ x : L, δ (x : K) = δ₀ x := by
  let Ext : Type u :=
    { p : Σ F : Subfield K, F → K //
      ∃ hLF : L ≤ p.1,
      (∀ x y : p.1, p.2 (x + y) = p.2 x + p.2 y) ∧
      (∀ x y : p.1, p.2 (x * y) = (x : K) * p.2 y + (y : K) * p.2 x) ∧
      (∀ x : L, p.2 ⟨x.1, hLF x.2⟩ = δ₀ x) }
  let : Preorder Ext :=
    { le := fun p q => ∃ h : p.1.1 ≤ q.1.1, ∀ x : p.1.1, q.1.2 ⟨x.1, h x.2⟩ = p.1.2 x
      le_refl := fun p => ⟨le_rfl, fun _ => rfl⟩
      le_trans := fun _ _ _ ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
        ⟨h₁.trans h₂, fun x => (e₂ ⟨x.1, h₁ x.2⟩).trans (e₁ x)⟩ }
  have hantisymm : ∀ p q : Ext, p ≤ q → q ≤ p → p = q := by
    intro p q ⟨h₁, e₁⟩ ⟨h₂, _⟩
    have hF : p.1.1 = q.1.1 := le_antisymm h₁ h₂
    rcases p with ⟨⟨Fp, dp⟩, hp⟩
    rcases q with ⟨⟨Fq, dq⟩, hq⟩
    dsimp at hF e₁
    subst hF
    have hd : dp = dq := funext fun x => (e₁ x).symm
    subst hd; rfl
  let : PartialOrder Ext := { ‹Preorder Ext› with le_antisymm := hantisymm }
  have hzorn : ∀ c : Set Ext, IsChain (· ≤ ·) c → ∃ ub : Ext, ∀ p ∈ c, p ≤ ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
      let Fc : Subfield K :=
        { carrier := {x : K | ∃ p ∈ c, x ∈ p.1.1}
          mul_mem' := by
            rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
            obtain ⟨r, hr, ⟨hpr, _⟩, ⟨hqr, _⟩⟩ := hdir p hp q hq
            exact ⟨r, hr, r.1.1.mul_mem (hpr hx) (hqr hy)⟩
          one_mem' := ⟨p₀, hp₀, p₀.1.1.one_mem⟩
          add_mem' := by
            rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
            obtain ⟨r, hr, ⟨hpr, _⟩, ⟨hqr, _⟩⟩ := hdir p hp q hq
            exact ⟨r, hr, r.1.1.add_mem (hpr hx) (hqr hy)⟩
          zero_mem' := ⟨p₀, hp₀, p₀.1.1.zero_mem⟩
          neg_mem' := by rintro x ⟨p, hp, hx⟩; exact ⟨p, hp, p.1.1.neg_mem hx⟩
          inv_mem' := by rintro x ⟨p, hp, hx⟩; exact ⟨p, hp, p.1.1.inv_mem hx⟩ }
      let dc : Fc → K := fun x =>
        let p := Classical.choose x.2
        p.1.2 ⟨x.1, (Classical.choose_spec x.2).2⟩
      have hdc : ∀ (p : Ext) (hp : p ∈ c) (x : p.1.1), dc ⟨x.1, ⟨p, hp, x.2⟩⟩ = p.1.2 x := by
        intro p hp x
        have hx : ∃ q ∈ c, x.1 ∈ q.1.1 := ⟨p, hp, x.2⟩
        let q := Classical.choose hx
        obtain ⟨hq, hxq⟩ := Classical.choose_spec hx
        obtain ⟨r, _, ⟨hpr, epr⟩, ⟨hqr, eqr⟩⟩ := hdir p hp q hq
        change q.1.2 ⟨x.1, hxq⟩ = p.1.2 x
        rw [← eqr ⟨x.1, hxq⟩, ← epr x]
      have hLFc : L ≤ Fc := fun x hx => ⟨p₀, hp₀, p₀.2.1 hx⟩
      refine ⟨⟨⟨Fc, dc⟩, hLFc, ?_, ?_, ?_⟩, ?_⟩
      · rintro ⟨x, p, hp, hx⟩ ⟨y, q, hq, hy⟩
        obtain ⟨r, hr, ⟨hpr, _⟩, ⟨hqr, _⟩⟩ := hdir p hp q hq
        change dc ⟨x + y, _⟩ = dc ⟨x, _⟩ + dc ⟨y, _⟩
        have h1 := hdc r hr ⟨x, hpr hx⟩
        have h2 := hdc r hr ⟨y, hqr hy⟩
        have h3 := hdc r hr ⟨x + y, r.1.1.add_mem (hpr hx) (hqr hy)⟩
        rw [h3, h1, h2]
        exact r.2.2.1 ⟨x, hpr hx⟩ ⟨y, hqr hy⟩
      · rintro ⟨x, p, hp, hx⟩ ⟨y, q, hq, hy⟩
        obtain ⟨r, hr, ⟨hpr, _⟩, ⟨hqr, _⟩⟩ := hdir p hp q hq
        change dc ⟨x * y, _⟩ = x * dc ⟨y, _⟩ + y * dc ⟨x, _⟩
        have h1 := hdc r hr ⟨x, hpr hx⟩
        have h2 := hdc r hr ⟨y, hqr hy⟩
        have h3 := hdc r hr ⟨x * y, r.1.1.mul_mem (hpr hx) (hqr hy)⟩
        rw [h3, h1, h2]
        exact r.2.2.2.1 ⟨x, hpr hx⟩ ⟨y, hqr hy⟩
      · intro x
        change dc ⟨x.1, _⟩ = δ₀ x
        rw [hdc p₀ hp₀ ⟨x.1, p₀.2.1 x.2⟩]
        exact p₀.2.2.2.2 x
      · intro p hp
        exact ⟨fun x hx => ⟨p, hp, hx⟩, fun x => hdc p hp x⟩
    · refine ⟨⟨⟨L, δ₀⟩, le_rfl, hadd₀, hmul₀, fun _ => rfl⟩, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨M, hMmax⟩ := zorn_le hzorn
  let F := M.1.1
  let dF := M.1.2
  obtain ⟨hLF, haddF, hmulF, hresF⟩ := M.2
  have : CharZero K :=
    ⟨fun a b h => Nat.cast_injective (R := k) ((algebraMap k K).injective (by simpa using h))⟩
  have : CharZero F :=
    ⟨fun a b h => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val h)⟩
  have hdF_zero : dF 0 = 0 := by
    have := haddF 0 0; rw [add_zero] at this; exact left_eq_add.mp this
  have hdF_one : dF 1 = 0 := by
    have := hmulF 1 1; simp at this; exact this
  have hpoly : ∀ (α : K) (w : K),
      (∀ P Q : Polynomial F,
        ((P + Q).sum (fun n a => dF a * α ^ n) +
          (Polynomial.aeval α (Polynomial.derivative (P + Q))) * w) =
        (P.sum (fun n a => dF a * α ^ n) +
          (Polynomial.aeval α (Polynomial.derivative P)) * w) +
        (Q.sum (fun n a => dF a * α ^ n) +
          (Polynomial.aeval α (Polynomial.derivative Q)) * w)) ∧
      (∀ P Q : Polynomial F,
        ((P * Q).sum (fun n a => dF a * α ^ n) +
          (Polynomial.aeval α (Polynomial.derivative (P * Q))) * w) =
        Polynomial.aeval α P * (Q.sum (fun n a => dF a * α ^ n) +
          (Polynomial.aeval α (Polynomial.derivative Q)) * w) +
        Polynomial.aeval α Q * (P.sum (fun n a => dF a * α ^ n) +
          (Polynomial.aeval α (Polynomial.derivative P)) * w)) ∧
      (∀ a : F, (Polynomial.C a).sum (fun n b => dF b * α ^ n) +
        (Polynomial.aeval α (Polynomial.derivative (Polynomial.C a))) * w = dF a) := by
    intro α w
    let cD : Polynomial F →+ K :=
      { toFun := fun P => P.sum (fun n a => dF a * α ^ n)
        map_zero' := by simp
        map_add' := fun P Q =>
          Polynomial.sum_add_index P Q (fun n a => dF a * α ^ n)
            (fun _ => by rw [hdF_zero, zero_mul])
            (fun _ a b => by rw [show dF (a + b) = dF a + dF b from haddF a b, add_mul]) }
    have hcD_mon : ∀ (n : ℕ) (a : F), cD (Polynomial.monomial n a) = dF a * α ^ n := fun n a =>
      Polynomial.sum_monomial_index a (fun m b => dF b * α ^ m) (by rw [hdF_zero, zero_mul])
    have hcD_mul : ∀ P Q : Polynomial F,
        cD (P * Q) = Polynomial.aeval α P * cD Q + Polynomial.aeval α Q * cD P := by
      intro P Q
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [add_mul, cD.map_add (p₁ * Q) (p₂ * Q), cD.map_add p₁ p₂, h₁, h₂,
          map_add (Polynomial.aeval α)]; ring
      | monomial m a =>
        induction Q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ =>
          rw [mul_add, cD.map_add _ _, cD.map_add q₁ q₂, h₁, h₂,
            map_add (Polynomial.aeval α)]; ring
        | monomial n b =>
          have hab : dF (a * b) = (a : K) * dF b + (b : K) * dF a := hmulF a b
          have halg : ∀ x : F, algebraMap F K x = (x : K) := fun _ => rfl
          rw [Polynomial.monomial_mul_monomial, hcD_mon, hcD_mon, hcD_mon,
            Polynomial.aeval_monomial, Polynomial.aeval_monomial, hab, halg, halg, pow_add]
          ring
    refine ⟨fun P Q => ?_, fun P Q => ?_, fun a => ?_⟩
    · change cD (P + Q) + _ = (cD P + _) + (cD Q + _)
      rw [map_add, Polynomial.derivative_add, map_add]; ring
    · change cD (P * Q) + _ = _ * (cD Q + _) + _ * (cD P + _)
      rw [hcD_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul]; ring
    · change cD (Polynomial.C a) + _ = dF a
      rw [← Polynomial.monomial_zero_left, hcD_mon, Polynomial.monomial_zero_left,
        Polynomial.derivative_C, map_zero, zero_mul, add_zero, pow_zero, mul_one]
  have hFtop : F = ⊤ := by
    by_contra hne
    have hex : ∃ α : K, α ∉ F := by
      by_contra hall; push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨α, hαF⟩ := hex
    have hw_exists : ∃ w : K, ∀ P : Polynomial F, Polynomial.aeval α P = 0 →
        P.sum (fun n a => dF a * α ^ n) +
          (Polynomial.aeval α (Polynomial.derivative P)) * w = 0 := by
      by_cases halg : IsIntegral F α
      · let μ := minpoly F α
        have hμ_irr : Irreducible μ := minpoly.irreducible halg
        have hμ'_ne : Polynomial.aeval α (Polynomial.derivative μ) ≠ 0 := by
          intro h0
          have hdvd : μ ∣ Polynomial.derivative μ := minpoly.dvd F α h0
          have hdeg_pos : 0 < μ.natDegree := minpoly.natDegree_pos halg
          have hμ'_nz : Polynomial.derivative μ ≠ 0 :=
            Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hdeg_pos)
          exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hμ'_nz)
            (Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg_pos))
        let w₀ : K := -(μ.sum (fun n a => dF a * α ^ n)) /
          Polynomial.aeval α (Polynomial.derivative μ)
        refine ⟨w₀, ?_⟩
        intro P hP
        obtain ⟨Q, rfl⟩ := minpoly.dvd F α hP
        obtain ⟨_, hmulP, _⟩ := hpoly α w₀
        rw [hmulP, minpoly.aeval F α, zero_mul, zero_add]
        have hμ0 : μ.sum (fun n a => dF a * α ^ n) +
            Polynomial.aeval α (Polynomial.derivative μ) * w₀ = 0 := by
          simp only [w₀]; rw [mul_div_cancel₀ _ hμ'_ne, add_neg_cancel]
        rw [hμ0, mul_zero]
      · refine ⟨0, fun P hP => ?_⟩
        have hP0 : P = 0 := by
          by_contra hP0
          exact halg (isAlgebraic_iff_isIntegral.mp ⟨P, hP0, hP⟩)
        subst hP0; simp
    obtain ⟨w, hw⟩ := hw_exists
    let Dp : Polynomial F → K := fun P =>
      P.sum (fun n a => dF a * α ^ n) + (Polynomial.aeval α (Polynomial.derivative P)) * w
    have hDp_add : ∀ P Q, Dp (P + Q) = Dp P + Dp Q := (hpoly α w).1
    have hDp_mul : ∀ P Q,
        Dp (P * Q) = Polynomial.aeval α P * Dp Q + Polynomial.aeval α Q * Dp P := (hpoly α w).2.1
    have hDp_C : ∀ a : F, Dp (Polynomial.C a) = dF a := (hpoly α w).2.2
    have hDp_sub : ∀ P Q, Dp (P - Q) = Dp P - Dp Q := by
      intro P Q
      have := hDp_add (P - Q) Q
      rw [sub_add_cancel] at this
      exact eq_sub_of_add_eq this.symm
    have hDp_eq : ∀ P Q, Polynomial.aeval α P = Polynomial.aeval α Q → Dp P = Dp Q := by
      intro P Q h
      refine sub_eq_zero.mp ?_
      rw [← hDp_sub]
      exact hw (P - Q) (by rw [map_sub, h, sub_self])
    let ev : Polynomial F →+* K := (Polynomial.aeval α).toRingHom
    let F' : Subfield K := Subfield.closure (Set.range ev)
    have hmemF' : ∀ z ∈ F', ∃ P Q : Polynomial F, ev Q ≠ 0 ∧ z = ev P / ev Q := by
      intro z hz
      let S : Subfield K :=
        { carrier := {z | ∃ P Q : Polynomial F, ev Q ≠ 0 ∧ z = ev P / ev Q}
          one_mem' := ⟨1, 1, by simp, by simp⟩
          zero_mem' := ⟨0, 1, by simp, by simp⟩
          add_mem' := by
            rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
            refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
            rw [div_add_div _ _ hQ₁ hQ₂, map_add, map_mul, map_mul, map_mul]; congr 1; ring
          neg_mem' := by
            rintro _ ⟨P, Q, hQ, rfl⟩
            exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
          mul_mem' := by
            rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
            exact ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂,
              by rw [map_mul, map_mul, div_mul_div_comm]⟩
          inv_mem' := by
            rintro _ ⟨P, Q, hQ, rfl⟩
            by_cases hP : ev P = 0
            · exact ⟨0, 1, by simp, by simp [hP]⟩
            · exact ⟨Q, P, hP, by rw [inv_div]⟩ }
      have hle : F' ≤ S := Subfield.closure_le.mpr fun _ ⟨P, hP⟩ =>
        ⟨P, 1, by simp, by simp [← hP]⟩
      exact hle hz
    have hquot : ∀ P₁ Q₁ P₂ Q₂ : Polynomial F, ev Q₁ ≠ 0 → ev Q₂ ≠ 0 →
        ev P₁ / ev Q₁ = ev P₂ / ev Q₂ →
        (Dp P₁ * ev Q₁ - ev P₁ * Dp Q₁) / (ev Q₁ ^ 2) =
          (Dp P₂ * ev Q₂ - ev P₂ * Dp Q₂) / (ev Q₂ ^ 2) := by
      intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
      have hmul : ev (P₁ * Q₂) = ev (P₂ * Q₁) := by
        simp only [map_mul]
        exact (div_eq_div_iff hQ₁ hQ₂).mp heq
      have hD : ev P₁ * Dp Q₂ + ev Q₂ * Dp P₁ = ev P₂ * Dp Q₁ + ev Q₁ * Dp P₂ := by
        have := hDp_eq _ _ hmul
        rw [hDp_mul, hDp_mul] at this
        exact this
      have hD1 : ev Q₂ * Dp P₁ = ev P₂ * Dp Q₁ + ev Q₁ * Dp P₂ - ev P₁ * Dp Q₂ := by
        linear_combination hD
      have hmul' : ev P₁ * ev Q₂ = ev P₂ * ev Q₁ := (div_eq_div_iff hQ₁ hQ₂).mp heq
      rw [div_eq_div_iff (pow_ne_zero 2 hQ₁) (pow_ne_zero 2 hQ₂)]
      calc
        (Dp P₁ * ev Q₁ - ev P₁ * Dp Q₁) * ev Q₂ ^ 2
            = (ev Q₂ * Dp P₁) * (ev Q₁ * ev Q₂) - (ev P₁ * ev Q₂) * (Dp Q₁ * ev Q₂) := by ring
        _ = (ev P₂ * Dp Q₁ + ev Q₁ * Dp P₂ - ev P₁ * Dp Q₂) * (ev Q₁ * ev Q₂) -
            (ev P₂ * ev Q₁) * (Dp Q₁ * ev Q₂) := by rw [hD1, hmul']
        _ = Dp P₂ * ev Q₂ * ev Q₁ ^ 2 - (ev P₁ * ev Q₂) * (Dp Q₂ * ev Q₁) := by ring
        _ = (Dp P₂ * ev Q₂ - ev P₂ * Dp Q₂) * ev Q₁ ^ 2 := by rw [hmul']; ring
    let dF' : F' → K := fun z =>
      let P := Classical.choose (hmemF' z.1 z.2)
      let Q := Classical.choose (Classical.choose_spec (hmemF' z.1 z.2))
      (Dp P * ev Q - ev P * Dp Q) / (ev Q ^ 2)
    have hdF'_spec : ∀ (z : F') (P Q : Polynomial F) (hQ : ev Q ≠ 0),
        z.1 = ev P / ev Q → dF' z = (Dp P * ev Q - ev P * Dp Q) / (ev Q ^ 2) := by
      intro z P Q hQ hz
      let h := hmemF' z.1 z.2
      let P₀ := Classical.choose h
      let Q₀ := Classical.choose (Classical.choose_spec h)
      obtain ⟨hQ₀, hz₀⟩ := Classical.choose_spec (Classical.choose_spec h)
      exact hquot P₀ Q₀ P Q hQ₀ hQ (hz₀.symm.trans hz)
    have hFF' : F ≤ F' := fun x hx =>
      Subfield.subset_closure ⟨Polynomial.C ⟨x, hx⟩, by
        simp [ev, Algebra.algebraMap_eq_smul_one, Subfield.smul_def]⟩
    have hdF'_ext : ∀ x : F, dF' ⟨x.1, hFF' x.2⟩ = dF x := by
      intro x
      have hx : x.1 = ev (Polynomial.C x) / ev 1 := by
        simp [ev, Algebra.algebraMap_eq_smul_one, Subfield.smul_def]
      rw [hdF'_spec ⟨x.1, hFF' x.2⟩ (Polynomial.C x) 1 (by simp) hx]
      have hD1 : Dp 1 = 0 := by rw [← Polynomial.C_1, hDp_C, hdF_one]
      rw [hDp_C, hD1, map_one]; ring
    have hdF'_add : ∀ x y : F', dF' (x + y) = dF' x + dF' y := by
      intro x y
      obtain ⟨P₁, Q₁, hQ₁, hx⟩ := hmemF' x.1 x.2
      obtain ⟨P₂, Q₂, hQ₂, hy⟩ := hmemF' y.1 y.2
      have hQ12 : ev (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      rw [hdF'_spec x P₁ Q₁ hQ₁ hx, hdF'_spec y P₂ Q₂ hQ₂ hy,
        hdF'_spec (x + y) (P₁ * Q₂ + P₂ * Q₁) (Q₁ * Q₂) hQ12
          (by change x.1 + y.1 = _; rw [hx, hy, div_add_div _ _ hQ₁ hQ₂, map_add, map_mul, map_mul,
            map_mul]; congr 1; ring)]
      have hm1 : Dp (P₁ * Q₂) = ev P₁ * Dp Q₂ + ev Q₂ * Dp P₁ := hDp_mul P₁ Q₂
      have hm2 : Dp (P₂ * Q₁) = ev P₂ * Dp Q₁ + ev Q₁ * Dp P₂ := hDp_mul P₂ Q₁
      have hm3 : Dp (Q₁ * Q₂) = ev Q₁ * Dp Q₂ + ev Q₂ * Dp Q₁ := hDp_mul Q₁ Q₂
      rw [hDp_add, hm1, hm2, hm3, map_add, map_mul, map_mul, map_mul]
      field_simp [hQ₁, hQ₂]; ring
    have hdF'_mul : ∀ x y : F', dF' (x * y) = (x : K) * dF' y + (y : K) * dF' x := by
      intro x y
      obtain ⟨P₁, Q₁, hQ₁, hx⟩ := hmemF' x.1 x.2
      obtain ⟨P₂, Q₂, hQ₂, hy⟩ := hmemF' y.1 y.2
      have hQ12 : ev (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      have hm1 : Dp (P₁ * P₂) = ev P₁ * Dp P₂ + ev P₂ * Dp P₁ := hDp_mul P₁ P₂
      have hm2 : Dp (Q₁ * Q₂) = ev Q₁ * Dp Q₂ + ev Q₂ * Dp Q₁ := hDp_mul Q₁ Q₂
      rw [hdF'_spec x P₁ Q₁ hQ₁ hx, hdF'_spec y P₂ Q₂ hQ₂ hy,
        hdF'_spec (x * y) (P₁ * P₂) (Q₁ * Q₂) hQ12
          (by change x.1 * y.1 = _; rw [hx, hy, map_mul, map_mul, div_mul_div_comm]),
        show (x : K) = ev P₁ / ev Q₁ from hx, show (y : K) = ev P₂ / ev Q₂ from hy,
        hm1, hm2, map_mul, map_mul]
      field_simp [hQ₁, hQ₂]; ring
    let M' : Ext := ⟨⟨F', dF'⟩, hLF.trans hFF', hdF'_add, hdF'_mul,
      fun x => (hdF'_ext ⟨x.1, hLF x.2⟩).trans (hresF x)⟩
    have hMM' : M ≤ M' := ⟨hFF', hdF'_ext⟩
    have hM'M : M' ≤ M := hMmax hMM'
    have hαF' : α ∈ F' := Subfield.subset_closure ⟨Polynomial.X, by simp [ev]⟩
    exact hαF (hM'M.1 hαF')
  have hmem : ∀ x : K, x ∈ F := fun x => by rw [hFtop]; trivial
  have hsmul : ∀ (a : k) (x : K),
      dF ⟨algebraMap k K a * x, hmem _⟩ = algebraMap k K a * dF ⟨x, hmem x⟩ := by
    intro a x
    have hm := hmulF ⟨algebraMap k K a, hLF (hkL a)⟩ ⟨x, hmem x⟩
    have hka : dF ⟨algebraMap k K a, hLF (hkL a)⟩ = 0 := (hresF ⟨_, hkL a⟩).trans (hk₀ a)
    change dF ⟨algebraMap k K a * x, hmem _⟩ =
      algebraMap k K a * dF ⟨x, hmem x⟩ + x * dF ⟨algebraMap k K a, hLF (hkL a)⟩ at hm
    rw [hka, mul_zero, add_zero] at hm
    exact hm
  refine ⟨{
    toFun := fun x => dF ⟨x, hmem x⟩
    map_add' := fun x y => haddF ⟨x, hmem x⟩ ⟨y, hmem y⟩
    map_smul' := fun a x => by
      simp only [Algebra.smul_def, RingHom.id_apply]
      exact hsmul a x
    map_one_eq_zero' := hdF_one
    leibniz' := fun x y => by
      simpa [smul_eq_mul, add_comm] using hmulF ⟨x, hmem x⟩ ⟨y, hmem y⟩ }, fun x => hresF x⟩

/-- Algebraic independence implies `K`-linear independence of Kaehler differentials in char 0. -/
lemma kaehler_linearIndependent_of_algIndep {k K : Type u} [Field k] [CharZero k]
    [Field K] [Algebra k K] {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (hind : ∀ P : MvPolynomial ι k, MvPolynomial.aeval y P = 0 → P = 0) :
    LinearIndependent K (fun i : ι => KaehlerDifferential.D k K (y i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let ev : MvPolynomial ι k →+* K := (MvPolynomial.aeval y).toRingHom
  let L : Subfield K := Subfield.closure (Set.range ev)
  have hmemL : ∀ z ∈ L, ∃ P Q : MvPolynomial ι k, ev Q ≠ 0 ∧ z = ev P / ev Q := by
    intro z hz
    let S : Subfield K :=
      { carrier := {z | ∃ P Q : MvPolynomial ι k, ev Q ≠ 0 ∧ z = ev P / ev Q}
        one_mem' := ⟨1, 1, by simp, by simp⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          exact ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂,
            by rw [div_add_div _ _ hQ₁ hQ₂, map_add, map_mul, map_mul, map_mul]; congr 1; ring⟩
        neg_mem' := by rintro _ ⟨P, Q, hQ, rfl⟩; exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
        mul_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          exact ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂,
            by rw [map_mul, map_mul, div_mul_div_comm]⟩
        inv_mem' := by
          rintro _ ⟨P, Q, hQ, rfl⟩
          by_cases hP : ev P = 0
          · exact ⟨0, 1, by simp, by simp [hP]⟩
          · exact ⟨Q, P, hP, by rw [inv_div]⟩ }
    have hle : L ≤ S := Subfield.closure_le.mpr fun _ ⟨P, hP⟩ =>
      ⟨P, 1, by simp, by simp [← hP]⟩
    exact hle hz
  let dp : MvPolynomial ι k → K := fun P => ev (MvPolynomial.pderiv i P)
  have hdp_add : ∀ P Q, dp (P + Q) = dp P + dp Q := fun P Q => by simp [dp]
  have hdp_mul : ∀ P Q, dp (P * Q) = ev P * dp Q + ev Q * dp P := fun P Q => by
    simp only [dp, Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  have hquot : ∀ P₁ Q₁ P₂ Q₂ : MvPolynomial ι k, ev Q₁ ≠ 0 → ev Q₂ ≠ 0 →
      ev P₁ / ev Q₁ = ev P₂ / ev Q₂ →
      (dp P₁ * ev Q₁ - ev P₁ * dp Q₁) / (ev Q₁ ^ 2) =
        (dp P₂ * ev Q₂ - ev P₂ * dp Q₂) / (ev Q₂ ^ 2) := by
    intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
    have hmul : ev P₁ * ev Q₂ = ev P₂ * ev Q₁ := (div_eq_div_iff hQ₁ hQ₂).mp heq
    have hPQ : P₁ * Q₂ = P₂ * Q₁ := by
      refine sub_eq_zero.mp (hind _ ?_)
      change ev (P₁ * Q₂ - P₂ * Q₁) = 0
      rw [map_sub, map_mul, map_mul, hmul, sub_self]
    have hD : ev Q₂ * dp P₁ = ev P₂ * dp Q₁ + ev Q₁ * dp P₂ - ev P₁ * dp Q₂ := by
      have : ev P₁ * dp Q₂ + ev Q₂ * dp P₁ = ev P₂ * dp Q₁ + ev Q₁ * dp P₂ := by
        rw [← hdp_mul, ← hdp_mul, hPQ]
      linear_combination this
    rw [div_eq_div_iff (pow_ne_zero 2 hQ₁) (pow_ne_zero 2 hQ₂)]
    calc
      (dp P₁ * ev Q₁ - ev P₁ * dp Q₁) * ev Q₂ ^ 2
          = (ev Q₂ * dp P₁) * (ev Q₁ * ev Q₂) - (ev P₁ * ev Q₂) * (dp Q₁ * ev Q₂) := by ring
      _ = (ev P₂ * dp Q₁ + ev Q₁ * dp P₂ - ev P₁ * dp Q₂) * (ev Q₁ * ev Q₂) -
          (ev P₂ * ev Q₁) * (dp Q₁ * ev Q₂) := by rw [hD, hmul]
      _ = dp P₂ * ev Q₂ * ev Q₁ ^ 2 - (ev P₁ * ev Q₂) * (dp Q₂ * ev Q₁) := by ring
      _ = (dp P₂ * ev Q₂ - ev P₂ * dp Q₂) * ev Q₁ ^ 2 := by rw [hmul]; ring
  let δ₀ : L → K := fun z =>
    let P := Classical.choose (hmemL z.1 z.2)
    let Q := Classical.choose (Classical.choose_spec (hmemL z.1 z.2))
    (dp P * ev Q - ev P * dp Q) / (ev Q ^ 2)
  have hδ₀ : ∀ (z : L) (P Q : MvPolynomial ι k) (hQ : ev Q ≠ 0),
      z.1 = ev P / ev Q → δ₀ z = (dp P * ev Q - ev P * dp Q) / (ev Q ^ 2) := by
    intro z P Q hQ hz
    let h := hmemL z.1 z.2
    obtain ⟨hQ₀, hz₀⟩ := Classical.choose_spec (Classical.choose_spec h)
    exact hquot _ _ P Q hQ₀ hQ (hz₀.symm.trans hz)
  have hkL : ∀ a : k, algebraMap k K a ∈ L := fun a =>
    Subfield.subset_closure ⟨MvPolynomial.C a, by simp [ev]⟩
  obtain ⟨δ, hδ⟩ := exists_derivation_extend L hkL δ₀
    (fun x y => by
      obtain ⟨P₁, Q₁, hQ₁, hx⟩ := hmemL x.1 x.2
      obtain ⟨P₂, Q₂, hQ₂, hy⟩ := hmemL y.1 y.2
      have hQ12 : ev (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      rw [hδ₀ x P₁ Q₁ hQ₁ hx, hδ₀ y P₂ Q₂ hQ₂ hy,
        hδ₀ (x + y) (P₁ * Q₂ + P₂ * Q₁) (Q₁ * Q₂) hQ12
          (by change x.1 + y.1 = _; rw [hx, hy, div_add_div _ _ hQ₁ hQ₂, map_add, map_mul, map_mul,
            map_mul]; congr 1; ring),
        hdp_add, hdp_mul, hdp_mul, hdp_mul, map_add, map_mul, map_mul, map_mul]
      field_simp [hQ₁, hQ₂]; ring)
    (fun x y => by
      obtain ⟨P₁, Q₁, hQ₁, hx⟩ := hmemL x.1 x.2
      obtain ⟨P₂, Q₂, hQ₂, hy⟩ := hmemL y.1 y.2
      have hQ12 : ev (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      rw [hδ₀ x P₁ Q₁ hQ₁ hx, hδ₀ y P₂ Q₂ hQ₂ hy,
        hδ₀ (x * y) (P₁ * P₂) (Q₁ * Q₂) hQ12
          (by change x.1 * y.1 = _; rw [hx, hy, map_mul, map_mul, div_mul_div_comm]),
        show (x : K) = ev P₁ / ev Q₁ from hx, show (y : K) = ev P₂ / ev Q₂ from hy,
        hdp_mul, hdp_mul, map_mul, map_mul]
      field_simp [hQ₁, hQ₂]; ring)
    (fun a => by
      rw [hδ₀ ⟨algebraMap k K a, hkL a⟩ (MvPolynomial.C a) 1 (by simp) (by simp [ev])]
      simp [dp])
  have hδy : ∀ j : ι, δ (y j) = if j = i then 1 else 0 := by
    intro j
    have hyL : y j ∈ L := Subfield.subset_closure ⟨MvPolynomial.X j, by simp [ev]⟩
    rw [show δ (y j) = δ (⟨y j, hyL⟩ : L) from rfl, hδ,
      hδ₀ ⟨y j, hyL⟩ (MvPolynomial.X j) 1 (by simp) (by simp [ev])]
    simp [dp, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  let φ : Ω[K⁄k] →ₗ[K] K := Derivation.liftKaehlerDifferential δ
  have hφ := congrArg φ hg
  simp only [map_sum, LinearMap.map_smul, map_zero, smul_eq_mul, φ,
    Derivation.liftKaehlerDifferential_comp_D, hδy, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hφ
  exact hφ

/-- Chain rule for `MvPolynomial` under any `k`-derivation. -/
lemma derivation_mvPolynomial_aeval {k S M : Type u} [CommRing k] [CommRing S] [Algebra k S]
    [AddCommGroup M] [Module S M] [Module k M] [IsScalarTower k S M]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (δ : Derivation k S M) (x : σ → S) (P : MvPolynomial σ k) :
    δ (MvPolynomial.aeval x P) =
      ∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i P) • δ (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X,
      Finset.smul_sum, smul_smul, Pi.single_apply]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, add_smul,
      Finset.sum_add_distrib]
    congr 1
    · symm
      have hterm : ∀ i : σ, (MvPolynomial.aeval x p *
          MvPolynomial.aeval x (if j = i then (1 : MvPolynomial σ k) else 0)) • δ (x i) =
          if j = i then MvPolynomial.aeval x p • δ (x i) else 0 := fun i => by
        by_cases h : j = i <;> simp [h]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- In characteristic zero, elements of a field whose differentials are linearly independent are
algebraically independent over `k`. -/
lemma algIndep_of_kaehler_linearIndependent {k κ : Type u} [Field k] [CharZero k]
    [Field κ] [Algebra k κ] {r : ℕ} (u : Fin r → κ)
    (hli : LinearIndependent κ (fun i : Fin r => KaehlerDifferential.D k κ (u i))) :
    ∀ P : MvPolynomial (Fin r) k, MvPolynomial.aeval u P = 0 → P = 0 := by
  have hdeg : ∀ (n : ℕ) (P : MvPolynomial (Fin r) k), P.totalDegree ≤ n →
      MvPolynomial.aeval u P = 0 → P = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hPn hP0
      by_cases h0 : P = 0
      · exact h0
      by_cases htd : P.totalDegree = 0
      · have hC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        rw [hC, MvPolynomial.aeval_C] at hP0
        rw [hC, (algebraMap k κ).injective (hP0.trans (map_zero _).symm), map_zero]
      · have hpos : 0 < P.totalDegree := Nat.pos_of_ne_zero htd
        have hD : KaehlerDifferential.D k κ (MvPolynomial.aeval u P) = 0 := by
          rw [hP0, map_zero]
        rw [derivation_mvPolynomial_aeval (KaehlerDifferential.D k κ) u P] at hD
        have hp0 : ∀ i : Fin r, MvPolynomial.pderiv i P = 0 := by
          intro i
          have hev := Fintype.linearIndependent_iff.mp hli _ hD i
          have hlt : (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
            refine (Finset.sup_lt_iff (α := ℕ) hpos).mpr fun s hs => ?_
            have hs' := MvPolynomial.coeff_pderiv (i := i) P s
            have hne : MvPolynomial.coeff (s + Finsupp.single i 1) P ≠ 0 := by
              intro h
              rw [MvPolynomial.mem_support_iff, hs', h, zero_mul] at hs
              exact hs rfl
            have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
              MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            have hadd : (s + Finsupp.single i 1).sum (fun _ e => e) =
                s.sum (fun _ e => e) + 1 := by
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
            change s.sum (fun _ e => e) < P.totalDegree
            omega
          exact ih (MvPolynomial.pderiv i P).totalDegree (lt_of_lt_of_le hlt hPn)
            (MvPolynomial.pderiv i P) le_rfl hev
        exfalso
        apply htd
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
        change s.sum (fun _ e => e) ≤ 0
        suffices hs0 : s = 0 by rw [hs0]; simp
        ext i
        by_contra hsi
        let s' : Fin r →₀ ℕ := s - Finsupp.single i 1
        have hss' : s' + Finsupp.single i 1 = s := by
          ext j
          simp only [s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hij
          · subst hij; have := Nat.pos_of_ne_zero hsi; omega
          · omega
        have hc := congrArg (MvPolynomial.coeff s') (hp0 i)
        rw [MvPolynomial.coeff_pderiv, hss', MvPolynomial.coeff_zero] at hc
        have hcast : (s' i : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s' i)
        exact (MvPolynomial.mem_support_iff.mp hs) ((mul_eq_zero.mp hc).resolve_right hcast)
  exact fun P hP => hdeg P.totalDegree P le_rfl hP

/-- For any DVR `R` essentially of finite type over a char-0 field `k` with fraction field `K`
having finite-dimensional `Ω[K⁄k]`, `Ω[R⁄k]` has a free `R`-basis of rank `finrank_K Ω[K⁄k]`. -/
lemma exists_dvr_kaehler_basis (k : Type u) [Field k] [CharZero k] {R K : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra k R] [Algebra k K] [Algebra.EssFiniteType k R]
    (ι : R →ₐ[k] K)
    (hfrac : letI : Algebra R K := ι.toRingHom.toAlgebra; IsFractionRing R K)
    (hfin : Module.Finite K Ω[K⁄k]) :
    Nonempty (Module.Basis (Fin (Module.finrank K Ω[K⁄k])) R Ω[R⁄k]) := by
  let : Algebra R K := ι.toRingHom.toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  have : IsFractionRing R K := hfrac
  have : Module.Finite K Ω[K⁄k] := hfin
  have : Module.Finite R Ω[R⁄k] := inferInstance
  let d := Module.finrank K Ω[K⁄k]
  let mR := IsLocalRing.maximalIdeal R
  let κ := R ⧸ mR
  have : Ideal.IsMaximal mR := IsLocalRing.maximalIdeal.isMaximal R
  let : Field κ := Ideal.Quotient.field mR
  have : Algebra.EssFiniteType k κ := Algebra.EssFiniteType.comp k R κ
  have : Module.Finite κ Ω[κ⁄k] := inferInstance
  let r := Module.finrank κ Ω[κ⁄k]
  -- Extract r elements of R whose images have linearly independent differentials in Ω[κ⁄k]
  have hgen_κ : Submodule.span κ (Set.range (KaehlerDifferential.D k κ)) = ⊤ :=
    KaehlerDifferential.span_range_derivation k κ
  obtain ⟨sκ, hsκ_sub, hsκ_span0, hsκ_li⟩ :=
    exists_linearIndependent κ (Set.range (KaehlerDifferential.D k κ))
  have hsκ_top : ⊤ ≤ Submodule.span κ (Set.range ((↑) : sκ → Ω[κ⁄k])) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsκ_span0, hgen_κ]
  let bκ₀ : Module.Basis sκ κ Ω[κ⁄k] := Module.Basis.mk hsκ_li hsκ_top
  have : Finite sκ := Module.Finite.finite_basis bκ₀
  let : Fintype sκ := Fintype.ofFinite sκ
  have hcard_r : Fintype.card sκ = r := (Module.finrank_eq_card_basis bκ₀).symm
  let er : Fin r ≃ sκ := (Fintype.equivFinOfCardEq hcard_r).symm
  let bu : Module.Basis (Fin r) κ Ω[κ⁄k] := bκ₀.reindex er.symm
  have hex_u : ∀ i : Fin r, ∃ u : R,
      KaehlerDifferential.D k κ (Ideal.Quotient.mk mR u) = bu i := by
    intro i
    have hmem : bu i ∈ Set.range (KaehlerDifferential.D k κ) := by
      simpa [bu, bκ₀] using hsκ_sub (er i).2
    obtain ⟨x, hx⟩ := hmem
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨u, hx⟩
  choose u hu using hex_u
  have hli_u : LinearIndependent κ
      (fun i : Fin r => KaehlerDifferential.D k κ (Ideal.Quotient.mk mR (u i))) := by
    have heq : (fun i : Fin r => KaehlerDifferential.D k κ (Ideal.Quotient.mk mR (u i))) =
        (bu : Fin r → Ω[κ⁄k]) := funext hu
    rw [heq]; exact bu.linearIndependent
  have halg_u := algIndep_of_kaehler_linearIndependent
    (fun i : Fin r => Ideal.Quotient.mk mR (u i)) hli_u
  -- Lift (ϖ, u) to algebraically independent elements of K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime R
  have hmR : mR = Ideal.span {ϖ} := hϖ.irreducible.maximalIdeal_eq
  let yR : Option (Fin r) → R := Option.elim' ϖ u
  have hmk_aeval : ∀ Q : MvPolynomial (Fin r) k,
      Ideal.Quotient.mk mR (MvPolynomial.aeval u Q) =
        MvPolynomial.aeval (fun i => Ideal.Quotient.mk mR (u i)) Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have halg_y : ∀ P : MvPolynomial (Option (Fin r)) k,
      MvPolynomial.aeval (fun j => ι (yR j)) P = 0 → P = 0 := by
    intro P hP
    have hPR : MvPolynomial.aeval yR P = 0 := by
      refine IsFractionRing.injective R K ?_
      have hmap : ∀ F : MvPolynomial (Option (Fin r)) k,
          ι (MvPolynomial.aeval yR F) = MvPolynomial.aeval (fun j => ι (yR j)) F := fun F =>
        MvPolynomial.induction_on
          (motive := fun F => ι (MvPolynomial.aeval yR F) =
            MvPolynomial.aeval (fun j => ι (yR j)) F) F
          (fun a => by rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ι.commutes])
          (fun p q hp hq => by simp only [map_add, hp, hq])
          (fun p j hp => by simp only [map_mul, hp, MvPolynomial.aeval_X])
      change ι (MvPolynomial.aeval yR P) = ι 0
      rw [hmap P, hP, map_zero]
    let ePoly : MvPolynomial (Option (Fin r)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin r) k) :=
      MvPolynomial.optionEquivLeft k (Fin r)
    let Q := ePoly P
    suffices hQ : Q = 0 from ePoly.injective (hQ.trans (map_zero ePoly).symm)
    by_contra hQ0
    have hQev : ∀ (n : ℕ) (S : Polynomial (MvPolynomial (Fin r) k)),
        S.natDegree ≤ n → S ≠ 0 →
        Polynomial.eval₂ (MvPolynomial.aeval u).toRingHom ϖ S ≠ 0 := by
      intro n
      induction n with
      | zero =>
        intro S hSn hS0 hSev
        have hSC : S = Polynomial.C (S.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hSn)
        have hc0 : S.coeff 0 ≠ 0 := fun h => hS0 (by rw [hSC, h, map_zero])
        rw [hSC, Polynomial.eval₂_C] at hSev
        have hmod : MvPolynomial.aeval (fun i => Ideal.Quotient.mk mR (u i)) (S.coeff 0) = 0 := by
          rw [← hmk_aeval]; change Ideal.Quotient.mk mR ((MvPolynomial.aeval u).toRingHom _) = 0
          rw [hSev, map_zero]
        exact hc0 (halg_u _ hmod)
      | succ n ih =>
        intro S hSn hS0 hSev
        by_cases hc0 : S.coeff 0 = 0
        · obtain ⟨T, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
          have hT0 : T ≠ 0 := right_ne_zero_of_mul hS0
          have hTn : T.natDegree ≤ n := by have := Polynomial.natDegree_X_mul hT0; omega
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_X] at hSev
          exact ih T hTn hT0 ((mul_eq_zero.mp hSev).resolve_left hϖ.ne_zero)
        · have hsplit : S = S.divX * Polynomial.X + Polynomial.C (S.coeff 0) :=
            (Polynomial.divX_mul_X_add S).symm
          have hmem : MvPolynomial.aeval u (S.coeff 0) ∈ mR := by
            rw [hmR, Ideal.mem_span_singleton]
            refine ⟨-Polynomial.eval₂ (MvPolynomial.aeval u).toRingHom ϖ S.divX, ?_⟩
            rw [hsplit, Polynomial.eval₂_add, Polynomial.eval₂_C,
              Polynomial.eval₂_mul, Polynomial.eval₂_X] at hSev
            change (MvPolynomial.aeval u).toRingHom (S.coeff 0) = _
            linear_combination hSev
          have hmod : MvPolynomial.aeval (fun i => Ideal.Quotient.mk mR (u i)) (S.coeff 0) = 0 := by
            rw [← hmk_aeval]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          exact hc0 (halg_u _ hmod)
    refine hQev Q.natDegree Q le_rfl hQ0 ?_
    have heval : Polynomial.eval₂ (MvPolynomial.aeval u).toRingHom ϖ (ePoly P) =
        MvPolynomial.aeval yR P :=
      MvPolynomial.induction_on
        (motive := fun F => Polynomial.eval₂ (MvPolynomial.aeval u).toRingHom ϖ (ePoly F) =
          MvPolynomial.aeval yR F) P
        (fun a => by
          have hC : ePoly (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
            change ePoly (algebraMap k _ a) = _; rw [ePoly.commutes]; rfl
          rw [MvPolynomial.aeval_C, hC, Polynomial.eval₂_C]
          exact MvPolynomial.aeval_C u a)
        (fun p q hp hq => by simp only [map_add, Polynomial.eval₂_add, hp, hq])
        (fun p j hp => by
          simp only [map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]; congr 1
          cases j with
          | none =>
            rw [show ePoly (MvPolynomial.X none) = Polynomial.X from
              MvPolynomial.optionEquivLeft_X_none k (Fin r), Polynomial.eval₂_X]; rfl
          | some i =>
            rw [show ePoly (MvPolynomial.X (some i)) = Polynomial.C (MvPolynomial.X i) from
              MvPolynomial.optionEquivLeft_X_some k (Fin r) i, Polynomial.eval₂_C]
            exact MvPolynomial.aeval_X u i)
    rw [heval, hPR]
  have hli_K := kaehler_linearIndependent_of_algIndep (fun j => ι (yR j)) halg_y
  -- Show Ω[R⁄k] is spanned by r + 1 elements via Nakayama: (u 0, ..., u (r-1), ϖ)
  let ωgen : Fin (r + 1) → Ω[R⁄k] :=
    Fin.snoc (fun i : Fin r => KaehlerDifferential.D k R (u i))
      (KaehlerDifferential.D k R ϖ)
  let N : Submodule R Ω[R⁄k] := Submodule.span R (Set.range ωgen)
  have hNtop : N = ⊤ := by
    suffices hNak : ⊤ ≤ N ⊔ mR • (⊤ : Submodule R Ω[R⁄k]) by
      have htop_eq : (⊤ : Submodule R Ω[R⁄k]) = N ⊔ mR • ⊤ := (top_le_iff.mp hNak).symm
      have hsub : (⊤ : Submodule R (Ω[R⁄k] ⧸ N)) ≤ mR • (⊤ : Submodule R (Ω[R⁄k] ⧸ N)) := by
        have hmap_top : Submodule.map N.mkQ ⊤ = (⊤ : Submodule R (Ω[R⁄k] ⧸ N)) :=
          Submodule.map_top N.mkQ |> fun h => by
            rw [h, LinearMap.range_eq_top.mpr N.mkQ_surjective]
        rw [← hmap_top]
        conv_lhs => rw [htop_eq]
        rw [Submodule.map_sup, N.mkQ_map_self, bot_sup_eq, Submodule.map_smul'']
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mR
        (⊤ : Submodule R (Ω[R⁄k] ⧸ N)) Module.Finite.fg_top hsub
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
      rw [eq_top_iff]
      rintro ω -
      have hmem : N.mkQ ω ∈ (⊤ : Submodule R (Ω[R⁄k] ⧸ N)) := trivial
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.Quotient.mk_eq_zero N).mp hmem
    rw [← KaehlerDifferential.span_range_derivation k R, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    let da_κ : Ω[κ⁄k] := KaehlerDifferential.D k κ (Ideal.Quotient.mk mR a)
    have hbu : ∀ i : Fin r, bu i = KaehlerDifferential.D k κ (Ideal.Quotient.mk mR (u i)) :=
      fun i => (hu i).symm
    choose c hc using fun i : Fin r => Ideal.Quotient.mk_surjective (bu.repr da_κ i)
    let ω' : Ω[R⁄k] :=
      KaehlerDifferential.D k R a - ∑ i : Fin r, c i • KaehlerDifferential.D k R (u i)
    have hmap0 : KaehlerDifferential.mapBaseChange k R κ (1 ⊗ₜ[R] ω') = 0 := by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
      simp only [ω', map_sub, map_sum, LinearMap.map_smul, KaehlerDifferential.map_D]
      change da_κ - ∑ i : Fin r, Ideal.Quotient.mk mR (c i) •
        KaehlerDifferential.D k κ (Ideal.Quotient.mk mR (u i)) = 0
      simp only [hc, ← hbu, bu.sum_repr, sub_self]
    obtain ⟨q, hq⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k R κ
      Ideal.Quotient.mk_surjective _).mp hmap0
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective (RingHom.ker (algebraMap R κ)) q
    have hx_mem : x.1 ∈ mR := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp x.2)
    have hdiff0 : (1 : κ) ⊗ₜ[R] (ω' - KaehlerDifferential.D k R x.1) = 0 := by
      rw [TensorProduct.tmul_sub, ← hq]
      change KaehlerDifferential.kerCotangentToTensor k R κ (Ideal.toCotangent _ x) -
        (1 : κ) ⊗ₜ[R] KaehlerDifferential.D k R x.1 = 0
      simp [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    have hdiff_mem : ω' - KaehlerDifferential.D k R x.1 ∈ mR • (⊤ : Submodule R Ω[R⁄k]) := by
      let Qm := Ω[R⁄k] ⧸ (mR • (⊤ : Submodule R Ω[R⁄k]))
      have hann : ∀ (m : R), m ∈ mR → ∀ z : Qm, m • z = 0 := by
        intro m hm z
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change Submodule.Quotient.mk (m • w) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul hm trivial
      let blin : κ →ₗ[R] Ω[R⁄k] →ₗ[R] Qm :=
        { toFun := fun qκ =>
            { toFun := fun w =>
                Quotient.liftOn' qκ
                  (fun s => s • Submodule.Quotient.mk (p := mR • ⊤) w)
                  (fun s₁ s₂ hs => by
                    have hsub : s₁ - s₂ ∈ mR :=
                      Ideal.Quotient.eq.mp (Quotient.sound' hs)
                    have := hann (s₁ - s₂) hsub (Submodule.Quotient.mk w)
                    rwa [sub_smul, sub_eq_zero] at this)
              map_add' := fun w₁ w₂ => by
                refine Quotient.inductionOn' qκ fun s => ?_
                simp [smul_add]
              map_smul' := fun s₀ w => by
                refine Quotient.inductionOn' qκ fun s => ?_
                simp [smul_smul, mul_comm] }
          map_add' := fun q₁ q₂ => by
            refine Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ => LinearMap.ext fun w => ?_
            exact add_smul s₁ s₂ (Submodule.Quotient.mk (p := mR • ⊤) w)
          map_smul' := fun s₀ q₁ => by
            refine Quotient.inductionOn' q₁ fun s₁ => LinearMap.ext fun w => ?_
            exact mul_smul s₀ s₁ (Submodule.Quotient.mk (p := mR • ⊤) w) }
      have hz := congrArg (TensorProduct.lift blin) hdiff0
      simp only [TensorProduct.lift.tmul, map_zero] at hz
      have hz' : Submodule.Quotient.mk (p := mR • (⊤ : Submodule R Ω[R⁄k]))
          (ω' - KaehlerDifferential.D k R x.1) = 0 := by
        change (1 : R) • (Submodule.Quotient.mk (p := mR • (⊤ : Submodule R Ω[R⁄k])) ω' -
          Submodule.Quotient.mk (p := mR • (⊤ : Submodule R Ω[R⁄k]))
            (KaehlerDifferential.D k R x.1)) = 0 at hz
        rwa [one_smul, ← Submodule.Quotient.mk_sub] at hz
      exact (Submodule.Quotient.mk_eq_zero _).mp hz'
    have hDx : KaehlerDifferential.D k R x.1 ∈ N ⊔ mR • (⊤ : Submodule R Ω[R⁄k]) := by
      have hx_sp : x.1 ∈ Ideal.span ({ϖ} : Set R) := hmR ▸ hx_mem
      obtain ⟨s, hxs⟩ := Ideal.mem_span_singleton.mp hx_sp
      have hϖm : ϖ ∈ mR := hmR.symm ▸ Ideal.subset_span rfl
      rw [hxs, Derivation.leibniz]
      refine add_mem ?_ ?_
      · exact Submodule.mem_sup_right (Submodule.smul_mem_smul hϖm trivial)
      · refine Submodule.mem_sup_left (Submodule.smul_mem _ s (Submodule.subset_span ?_))
        exact ⟨Fin.last r, by simp [ωgen]⟩
    have hω' : ω' ∈ N ⊔ mR • (⊤ : Submodule R Ω[R⁄k]) := by
      have : ω' = (ω' - KaehlerDifferential.D k R x.1) + KaehlerDifferential.D k R x.1 := by
        abel
      rw [this]
      exact add_mem (Submodule.mem_sup_right hdiff_mem) hDx
    have hsum_mem : ∑ i : Fin r, c i • KaehlerDifferential.D k R (u i) ∈
        N ⊔ mR • (⊤ : Submodule R Ω[R⁄k]) :=
      Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, by simp [ωgen]⟩))
    have ha_eq : KaehlerDifferential.D k R a =
        ω' + ∑ i : Fin r, c i • KaehlerDifferential.D k R (u i) := by simp [ω']
    have hmem : KaehlerDifferential.D k R a ∈ N ⊔ mR • (⊤ : Submodule R Ω[R⁄k]) := by
      rw [ha_eq]; exact add_mem hω' hsum_mem
    rwa [KaehlerDifferential.span_range_derivation]
  -- ωgen is R-linearly independent since its image in Ω[K⁄k] is K-linearly independent
  let eIdx : Fin (r + 1) ≃ Option (Fin r) :=
    { toFun := Fin.lastCases none some
      invFun := Option.elim' (Fin.last r) Fin.castSucc
      left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
      right_inv := fun o => by cases o <;> simp }
  have hωgen_map : ∀ i : Fin (r + 1),
      KaehlerDifferential.map k k R K (ωgen i) = KaehlerDifferential.D k K (ι (yR (eIdx i))) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ωgen, eIdx, yR, KaehlerDifferential.map_D]; rfl
    · simp [ωgen, eIdx, yR, KaehlerDifferential.map_D]; rfl
  have hli_R : LinearIndependent R ωgen := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hmap : ∑ j : Fin (r + 1), ι (g j) • KaehlerDifferential.D k K (ι (yR (eIdx j))) = 0 := by
      have := congrArg (KaehlerDifferential.map k k R K) hg
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul, hωgen_map j]; rfl
    have hli_K' : LinearIndependent K
        (fun j : Fin (r + 1) => KaehlerDifferential.D k K (ι (yR (eIdx j)))) :=
      hli_K.comp eIdx eIdx.injective
    have hgi := Fintype.linearIndependent_iff.mp hli_K' (fun j => ι (g j)) hmap i
    exact (IsFractionRing.injective R K) (hgi.trans (map_zero ι).symm)
  let bR : Module.Basis (Fin (r + 1)) R Ω[R⁄k] := Module.Basis.mk hli_R hNtop.ge
  obtain ⟨⟨bK⟩, -, -⟩ := kaehlerMap_basis (k := k) (R := R) (K := K) bR
  have hd_eq : r + 1 = d := by
    have := Module.finrank_eq_card_basis bK
    simpa [d] using this.symm
  exact ⟨bR.reindex (finCongr hd_eq)⟩

/-- Explicit free rank-4 `R`-basis of `Ω[R⁄k]` for any localization `R` of a hypersurface
`MvPolynomial (Fin 5) k ⧸ (g)` where `pderiv j g` is invertible in `R`. -/
noncomputable def hypersurfaceKaehlerBasis (k : Type u) [Field k]
    (g : MvPolynomial (Fin 5) k)
    {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
    [Algebra A R] [IsScalarTower k A R]
    (S : Submonoid A) [IsLocalization S R]
    (eA : (MvPolynomial (Fin 5) k ⧸ Ideal.span {g}) ≃ₐ[k] A)
    (j : Fin 5)
    (hunit : IsUnit (algebraMap A R (eA (Ideal.Quotient.mk (Ideal.span {g})
      (MvPolynomial.pderiv j g))))) :
    Module.Basis (Fin 4) R Ω[R⁄k] := by
  let Q := MvPolynomial (Fin 5) k
  let qA : Q →ₐ[k] A := eA.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {g}))
  let qR : Q →ₐ[k] R := (IsScalarTower.toAlgHom k A R).comp qA
  let xR : Fin 5 → R := fun l => qR (MvPolynomial.X l)
  have hqR_aeval : ∀ P : Q, MvPolynomial.aeval xR P = qR P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C]; exact (qR.commutes a).symm
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p l hp => simp [hp, xR]
  have hgR : qR g = 0 := by simp [qR, qA]
  let uj : Rˣ := hunit.unit
  have huj : (uj : R) = qR (MvPolynomial.pderiv j g) := rfl
  let b : Fin 4 → Ω[R⁄k] := fun i => KaehlerDifferential.D k R (xR (j.succAbove i))
  have hspan : ⊤ ≤ Submodule.span R (Set.range b) := by
    have hDj : KaehlerDifferential.D k R (xR j) =
        -(↑uj⁻¹ : R) • ∑ i : Fin 4, qR (MvPolynomial.pderiv (j.succAbove i) g) • b i := by
      have h0 : KaehlerDifferential.D k R (MvPolynomial.aeval xR g) = 0 := by
        rw [hqR_aeval, hgR, map_zero]
      rw [derivation_mvPolynomial_aeval, Fin.sum_univ_succAbove _ j] at h0
      simp only [hqR_aeval, ← huj] at h0
      have h1 : (uj : R) • KaehlerDifferential.D k R (xR j) =
          -∑ i : Fin 4, qR (MvPolynomial.pderiv (j.succAbove i) g) • b i :=
        eq_neg_of_add_eq_zero_left h0
      have := congrArg ((↑uj⁻¹ : R) • ·) h1
      simpa [smul_smul] using this
    have hDx : ∀ l : Fin 5, KaehlerDifferential.D k R (xR l) ∈ Submodule.span R (Set.range b) := by
      intro l
      by_cases hlj : l = j
      · subst hlj; rw [hDj]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj
        exact Submodule.subset_span ⟨i, rfl⟩
    have hDA : ∀ a : A, KaehlerDifferential.D k R (algebraMap A R a) ∈
        Submodule.span R (Set.range b) := by
      intro a
      obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (eA.symm a)
      have ha : algebraMap A R a = MvPolynomial.aeval xR P := by
        rw [hqR_aeval]; simp [qR, qA, hP]
      rw [ha, derivation_mvPolynomial_aeval]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hDx l)
    rw [← KaehlerDifferential.span_range_derivation k R, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj S z
    have hsu : IsUnit (algebraMap A R (s : A)) := IsLocalization.map_units R s
    have hD := congrArg (KaehlerDifferential.D k R) hzs
    rw [Derivation.leibniz] at hD
    have hDz : KaehlerDifferential.D k R z =
        (↑hsu.unit⁻¹ : R) • (KaehlerDifferential.D k R (algebraMap A R a) -
          z • KaehlerDifferential.D k R (algebraMap A R (s : A))) := by
      have h1 : algebraMap A R (s : A) • KaehlerDifferential.D k R z =
          KaehlerDifferential.D k R (algebraMap A R a) -
            z • KaehlerDifferential.D k R (algebraMap A R (s : A)) :=
        eq_sub_of_add_eq' hD
      have h2 := congrArg ((↑hsu.unit⁻¹ : R) • ·) h1
      have hinv : (↑hsu.unit⁻¹ : R) * algebraMap A R (s : A) = 1 := hsu.unit.inv_mul
      rwa [← mul_smul, hinv, one_smul] at h2
    rw [hDz]
    exact Submodule.smul_mem _ _ (sub_mem (hDA a) (Submodule.smul_mem _ _ (hDA s)))
  have hli : LinearIndependent R b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    let v : Fin 5 → R := fun l =>
      if l = j then -(↑uj⁻¹ : R) * qR (MvPolynomial.pderiv (j.succAbove i₀) g)
      else if l = j.succAbove i₀ then 1 else 0
    have hv_succ : ∀ i : Fin 4, v (j.succAbove i) = if i = i₀ then 1 else 0 := fun i => by
      have hne : j.succAbove i ≠ j := Fin.succAbove_ne j i
      simp [v, hne, (Fin.succAbove_right_injective (p := j)).eq_iff]
    let dQ : Q → R := fun P => ∑ l : Fin 5, qR (MvPolynomial.pderiv l P) * v l
    have hdQ_add : ∀ P₁ P₂, dQ (P₁ + P₂) = dQ P₁ + dQ P₂ := fun P₁ P₂ => by
      simp only [dQ, map_add, add_mul, Finset.sum_add_distrib]
    have hdQ_mul : ∀ P₁ P₂, dQ (P₁ * P₂) = qR P₁ * dQ P₂ + qR P₂ * dQ P₁ := fun P₁ P₂ => by
      simp only [dQ, Derivation.leibniz, map_add, Algebra.smul_def, map_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
      · change qR P₁ * qR (MvPolynomial.pderiv l P₂) * v l = _; ring
      · change qR P₂ * qR (MvPolynomial.pderiv l P₁) * v l = _; ring
    have hdQ_g : dQ g = 0 := by
      simp only [dQ]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [v, ↓reduceIte, hv_succ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ← huj]
      have hmul : (uj : R) * (-(↑uj⁻¹ : R) * qR (MvPolynomial.pderiv (j.succAbove i₀) g)) =
          -qR (MvPolynomial.pderiv (j.succAbove i₀) g) := by
        calc
          (uj : R) * (-(↑uj⁻¹ : R) * qR (MvPolynomial.pderiv (j.succAbove i₀) g))
              = -((uj : R) * (↑uj⁻¹ : R)) * qR (MvPolynomial.pderiv (j.succAbove i₀) g) := by ring
          _ = -qR (MvPolynomial.pderiv (j.succAbove i₀) g) := by simp
      rw [hmul, neg_add_cancel]
    have hdQ_ideal : ∀ P ∈ Ideal.span {g}, dQ P = 0 := by
      intro P hP
      obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp hP
      rw [hdQ_mul, hgR, hdQ_g, mul_zero, zero_mul, add_zero]
    let dA : A → R := fun a =>
      Quotient.liftOn' (eA.symm a) dQ (fun P₁ P₂ h => by
        have hmem : P₁ - P₂ ∈ Ideal.span {g} :=
          Ideal.Quotient.eq.mp (Quotient.sound' h)
        have h0 := hdQ_ideal (P₁ - P₂) hmem
        have hadd := hdQ_add (P₁ - P₂) P₂
        rw [sub_add_cancel, h0, zero_add] at hadd
        exact hadd)
    have hdA_mk : ∀ P : Q, dA (qA P) = dQ P := fun P => by
      change Quotient.liftOn' (eA.symm (eA (Ideal.Quotient.mk _ P))) dQ _ = dQ P
      rw [eA.symm_apply_apply]; rfl
    let δA : Derivation k A R :=
      { toFun := dA
        map_add' := fun a₁ a₂ => by
          obtain ⟨P₁, h₁⟩ := Ideal.Quotient.mk_surjective (eA.symm a₁)
          obtain ⟨P₂, h₂⟩ := Ideal.Quotient.mk_surjective (eA.symm a₂)
          have ha₁ : a₁ = qA P₁ := by simp [qA, h₁]
          have ha₂ : a₂ = qA P₂ := by simp [qA, h₂]
          rw [ha₁, ha₂, ← map_add, hdA_mk, hdA_mk, hdA_mk, hdQ_add]
        map_smul' := fun r a => by
          obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (eA.symm a)
          have ha : a = qA P := by simp [qA, hP]
          have hr : algebraMap k A r = qA (MvPolynomial.C r) := (qA.commutes r).symm
          simp only [Algebra.smul_def, RingHom.id_apply, IsScalarTower.algebraMap_apply k A R r]
          have hL : dA (algebraMap k A r * a) = dQ (MvPolynomial.C r * P) := by
            rw [hr, ha, ← map_mul, hdA_mk]
          rw [hL, hdQ_mul, ha, hdA_mk]
          have hC : dQ (MvPolynomial.C r) = 0 := by simp [dQ]
          rw [hC, mul_zero, add_zero]
          simp only [qR, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ← hr]
        map_one_eq_zero' := by
          change dA 1 = 0
          rw [show (1 : A) = qA 1 from (map_one qA).symm, hdA_mk]; simp [dQ]
        leibniz' := fun a₁ a₂ => by
          obtain ⟨P₁, h₁⟩ := Ideal.Quotient.mk_surjective (eA.symm a₁)
          obtain ⟨P₂, h₂⟩ := Ideal.Quotient.mk_surjective (eA.symm a₂)
          have ha₁ : a₁ = qA P₁ := by simp [qA, h₁]
          have ha₂ : a₂ = qA P₂ := by simp [qA, h₂]
          simp only [Algebra.smul_def]
          change dA (a₁ * a₂) = algebraMap A R a₁ * dA a₂ + algebraMap A R a₂ * dA a₁
          have hL : dA (a₁ * a₂) = dQ (P₁ * P₂) := by rw [ha₁, ha₂, ← map_mul, hdA_mk]
          rw [hL, hdQ_mul, ha₁, ha₂, hdA_mk, hdA_mk]; rfl }
    let δR : Derivation k R R := derivationLocalizationExtend S δA
    let φ : Ω[R⁄k] →ₗ[R] R := Derivation.liftKaehlerDifferential δR
    have hφb : ∀ i : Fin 4, φ (b i) = if i = i₀ then 1 else 0 := fun i => by
      simp only [φ, b, xR, qR, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        Derivation.liftKaehlerDifferential_comp_D, δR, derivationLocalizationExtend_algebraMap]
      change dA (qA (MvPolynomial.X (j.succAbove i))) = _
      rw [hdA_mk]; simp [dQ, MvPolynomial.pderiv_X, Pi.single_apply, hv_succ]
    have h0 := congrArg φ hc
    simp only [map_sum, LinearMap.map_smul, map_zero, smul_eq_mul, hφb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  exact Module.Basis.mk hli hspan

lemma hypersurfaceKaehlerBasis_apply (k : Type u) [Field k]
    (g : MvPolynomial (Fin 5) k)
    {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
    [Algebra A R] [IsScalarTower k A R]
    (S : Submonoid A) [IsLocalization S R]
    (eA : (MvPolynomial (Fin 5) k ⧸ Ideal.span {g}) ≃ₐ[k] A)
    (j : Fin 5)
    (hunit : IsUnit (algebraMap A R (eA (Ideal.Quotient.mk (Ideal.span {g})
      (MvPolynomial.pderiv j g))))) (i : Fin 4) :
    hypersurfaceKaehlerBasis k g S eA j hunit i =
      KaehlerDifferential.D k R (algebraMap A R
        (eA (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X (j.succAbove i))))) := by
  simp [hypersurfaceKaehlerBasis]

/-- Gorenstein Cramer identity on a hypersurface `MvPolynomial (Fin 5) k ⧸ (g)`: for any `j : Fin 5`
with both `pderiv 4 g` and `pderiv j g` nonzero in `K`, the local 4-form
`(pderiv 4 g)⁻¹ • (dX_0 ∧ dX_1 ∧ dX_2 ∧
  dX_3)` equals `± (pderiv j g)⁻¹ • ⋀_i dX_{j.succAbove i}`. -/
lemma hypersurface_cramer (k : Type u) [Field k] (g : MvPolynomial (Fin 5) k)
    {K : Type u} [Field K] [Algebra k K] (qK : MvPolynomial (Fin 5) k →ₐ[k] K)
    (hg : qK g = 0) (j : Fin 5)
    (h4 : qK (MvPolynomial.pderiv 4 g) ≠ 0) (hj : qK (MvPolynomial.pderiv j g) ≠ 0) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      (qK (MvPolynomial.pderiv 4 g))⁻¹ •
          exteriorPower.ιMulti K 4
            (fun i : Fin 4 => KaehlerDifferential.D k K (qK (MvPolynomial.X i.castSucc))) =
        (ε * (qK (MvPolynomial.pderiv j g))⁻¹) •
          exteriorPower.ιMulti K 4
            (fun i : Fin 4 => KaehlerDifferential.D k K (qK (MvPolynomial.X (j.succAbove i)))) := by
  let dx : Fin 5 → Ω[K⁄k] := fun l => KaehlerDifferential.D k K (qK (MvPolynomial.X l))
  let pd : Fin 5 → K := fun l => qK (MvPolynomial.pderiv l g)
  have hrel : dx 4 = -(pd 4)⁻¹ • ∑ i : Fin 4, pd i.castSucc • dx i.castSucc := by
    have haev : ∀ P : MvPolynomial (Fin 5) k,
        MvPolynomial.aeval (fun l => qK (MvPolynomial.X l)) P = qK P := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p l hp => simp [map_mul, hp]
    have h0 : KaehlerDifferential.D k K
        (MvPolynomial.aeval (fun l => qK (MvPolynomial.X l)) g) = 0 := by
      rw [haev g, hg, map_zero]
    rw [derivation_mvPolynomial_aeval, Fin.sum_univ_castSucc] at h0
    simp only [haev] at h0
    have h1 : pd 4 • dx 4 = -∑ i : Fin 4, pd i.castSucc • dx i.castSucc :=
      eq_neg_of_add_eq_zero_left (by rw [add_comm] at h0; exact h0)
    have h2 := congrArg ((pd 4)⁻¹ • ·) h1
    rwa [inv_smul_smul₀ h4, smul_neg, ← neg_smul] at h2
  let v₀ : Fin 4 → Ω[K⁄k] := fun i => dx i.castSucc
  have hlt_sa : ∀ (j₀ i : Fin 4), i ≠ 3 → (j₀.castSucc.succAbove i).1 < 4 := by
    intro j₀ i hi
    have hj := j₀.2; have hii := i.2
    have hne : i.1 ≠ 3 := fun h => hi (Fin.ext h)
    by_cases h : i.castSucc < j₀.castSucc
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]; omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]; simp; omega
  have hterm : ∀ (j₀ : Fin 4),
      ∃ sgn : K, (sgn = 1 ∨ sgn = -1) ∧
        exteriorPower.ιMulti K 4 (fun i => dx (j₀.castSucc.succAbove i)) =
          (sgn * (pd 4)⁻¹ * pd j₀.castSucc) • exteriorPower.ιMulti K 4 v₀ := by
    intro j₀
    let M : Matrix (Fin 4) (Fin 4) K := fun i m =>
      if i = 3 then -(pd 4)⁻¹ * pd m.castSucc
      else if j₀.castSucc.succAbove i = m.castSucc then 1 else 0
    have hw : (fun i : Fin 4 => dx (j₀.castSucc.succAbove i)) =
        fun i => ∑ m : Fin 4, M i m • v₀ m := by
      funext i
      by_cases hi : i = 3
      · subst hi
        have h3 : j₀.castSucc.succAbove 3 = 4 := by fin_cases j₀ <;> rfl
        rw [h3, hrel, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => by simp [M, v₀, mul_smul]
      · let m₀ : Fin 4 := ⟨(j₀.castSucc.succAbove i).1, hlt_sa j₀ i hi⟩
        have hm₀ : j₀.castSucc.succAbove i = m₀.castSucc := Fin.ext rfl
        have hsum : ∑ m : Fin 4, M i m • v₀ m = v₀ m₀ := by
          simp only [M, hi, ↓reduceIte, hm₀, Fin.castSucc_inj, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ]
        rw [hsum, hm₀]
    have hMdet : ∃ sgn : K, (sgn = 1 ∨ sgn = -1) ∧
        M.det = sgn * (pd 4)⁻¹ * pd j₀.castSucc := by
      let σ : Equiv.Perm (Fin 4) :=
        { toFun := fun i =>
            if hi : i = 3 then j₀ else ⟨(j₀.castSucc.succAbove i).1, hlt_sa j₀ i hi⟩
          invFun := fun m =>
            if m = j₀ then 3
            else if m.1 < j₀.1 then ⟨m.1, m.2⟩ else ⟨m.1 - 1, by omega⟩
          left_inv := fun i => by fin_cases j₀ <;> fin_cases i <;> rfl
          right_inv := fun m => by fin_cases j₀ <;> fin_cases m <;> rfl }
      have hsingle : ∀ τ : Equiv.Perm (Fin 4), τ ≠ σ →
          Equiv.Perm.sign τ • ∏ i : Fin 4, M i (τ i) = 0 := by
        intro τ hτ
        suffices ∃ i : Fin 4, i ≠ 3 ∧ M i (τ i) = 0 by
          rcases this with ⟨i, _, hi0⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0, smul_zero]
        by_contra hall; push Not at hall
        apply hτ; ext i
        have heq_ne : ∀ l : Fin 4, l ≠ 3 → τ l = σ l := fun l hl => by
          have hMl := hall l hl
          simp only [M, hl, ↓reduceIte] at hMl
          split_ifs at hMl with heq
          · exact Fin.ext (by simp [σ, hl, heq])
          · exact (hMl rfl).elim
        by_cases hi : i = 3
        · subst hi
          by_contra hne
          obtain ⟨l, hl⟩ := σ.surjective (τ 3)
          have hl3 : l ≠ 3 := fun h => hne (by rw [← hl, h])
          have hτl : τ l = τ 3 := (heq_ne l hl3).trans hl
          exact (hl3 (τ.injective hτl)).elim
        · exact congrArg Fin.val (heq_ne i hi)
      have hdet_eq : M.det = Equiv.Perm.sign σ • ∏ i : Fin 4, M i (σ i) := by
        rw [Matrix.det_apply]
        change ∑ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ • ∏ i : Fin 4, M (τ i) i = _
        have htr : M.det = ∑ τ : Equiv.Perm (Fin 4),
            Equiv.Perm.sign τ • ∏ i : Fin 4, M i (τ i) := by
          rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
        rw [← Matrix.det_apply, htr]
        exact Finset.sum_eq_single_of_mem σ (Finset.mem_univ σ) (fun τ _ hτ => hsingle τ hτ)
      have hprod : ∏ i : Fin 4, M i (σ i) = -(pd 4)⁻¹ * pd j₀.castSucc := by
        rw [Fin.prod_univ_four]
        have h0 : M 0 (σ 0) = 1 := by fin_cases j₀ <;> simp [M, σ]
        have h1 : M 1 (σ 1) = 1 := by fin_cases j₀ <;> simp [M, σ]
        have h2 : M 2 (σ 2) = 1 := by fin_cases j₀ <;> simp [M, σ]
        have h3 : M 3 (σ 3) = -(pd 4)⁻¹ * pd j₀.castSucc := by simp [M, σ]
        rw [h0, h1, h2, h3]; ring
      refine ⟨-((Equiv.Perm.sign σ : ℤ) : K), ?_, ?_⟩
      · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      · rw [hdet_eq, hprod, Units.smul_def, zsmul_eq_mul]; ring
    rcases hMdet with ⟨sgn, hsgn, hdet⟩
    exact ⟨sgn, hsgn, by rw [hw, ιMulti_linearCombination, hdet]⟩
  have hcase : ∀ j₀ : Fin 4, pd j₀.castSucc ≠ 0 →
      ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
        (pd 4)⁻¹ • exteriorPower.ιMulti K 4 v₀ =
          (ε * (pd j₀.castSucc)⁻¹) •
            exteriorPower.ιMulti K 4 (fun i => dx (j₀.castSucc.succAbove i)) := by
    intro j₀ hj₀
    obtain ⟨sgn, hsgn, h⟩ := hterm j₀
    refine ⟨sgn, hsgn, ?_⟩
    have hs2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
    rw [h, smul_smul]; congr 1
    have h4i : (pd 4)⁻¹ * pd 4 = 1 := inv_mul_cancel₀ h4
    have hji : (pd j₀.castSucc)⁻¹ * pd j₀.castSucc = 1 := inv_mul_cancel₀ hj₀
    calc
      (pd 4)⁻¹ = (sgn * sgn) * (pd 4)⁻¹ * ((pd j₀.castSucc)⁻¹ * pd j₀.castSucc) := by
          rw [hs2, hji, one_mul, mul_one]
      _ = sgn * (pd j₀.castSucc)⁻¹ * (sgn * (pd 4)⁻¹ * pd j₀.castSucc) := by ring
  fin_cases j
  · exact hcase 0 hj
  · exact hcase 1 hj
  · exact hcase 2 hj
  · exact hcase 3 hj
  · exact ⟨1, Or.inl rfl, by
      rw [one_mul]
      congr 2; funext i; fin_cases i <;> rfl⟩

end KaehlerBases

/-! ### Section 2. Normal domains at height-1 primes and Kummer degree-5 normality -/

section NormalHeightOne

/-- Localization of an integrally closed domain at a submonoid of nonzerodivisors is integrally
closed. -/
lemma isIntegrallyClosed_of_isLocalization {A B : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B]
    (S : Submonoid A) (hS : S ≤ nonZeroDivisors A) [IsLocalization S B] :
    IsIntegrallyClosed B := by
  let K := FractionRing A
  let fBK : B →+* K := IsLocalization.lift (M := S) (g := algebraMap A K) fun s =>
    IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hS s.2))
  let : Algebra B K := fBK.toAlgebra
  have : IsScalarTower A B K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  have : IsFractionRing B K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S B K
  rw [isIntegrallyClosed_iff K]
  intro x hx
  rcases hx with ⟨p, hpm, hpx⟩
  -- Clear denominators of coefficients of p using a common element s ∈ S
  have hex : ∀ i : Fin p.natDegree, ∃ (a : A) (s : S),
      p.coeff i.1 = IsLocalization.mk' B a s := fun i =>
    ⟨(Classical.choose (IsLocalization.mk'_surjective S (p.coeff i.1))).1,
     (Classical.choose (IsLocalization.mk'_surjective S (p.coeff i.1))).2,
     (Classical.choose_spec (IsLocalization.mk'_surjective S (p.coeff i.1))).symm⟩
  choose num den hcoeff using hex
  let s : S := ∏ i : Fin p.natDegree, den i
  let c : Fin p.natDegree → A := fun i =>
    num i * (∏ j ∈ Finset.univ.erase i, (den j : A)) * (s : A) ^ (p.natDegree - 1 - i.1)
  have hc : ∀ i : Fin p.natDegree,
      algebraMap A B (c i) = p.coeff i.1 * algebraMap A B ((s : A) ^ (p.natDegree - i.1)) := by
    intro i
    have hs : (s : A) = (den i : A) * ∏ j ∈ Finset.univ.erase i, (den j : A) := by
      simpa [s] using (Finset.mul_prod_erase Finset.univ (fun j => (den j : A))
        (Finset.mem_univ i)).symm
    have hpow : (s : A) ^ (p.natDegree - i.1) =
        (s : A) * (s : A) ^ (p.natDegree - 1 - i.1) := by
      rw [← pow_succ']
      congr 1; have := i.2; omega
    have hnum : algebraMap A B (num i) = p.coeff i.1 * algebraMap A B (den i : A) := by
      rw [← IsLocalization.mk'_spec' B (num i) (den i), ← hcoeff i, mul_comm]
    dsimp only [c]
    rw [hpow, hs, map_mul, map_mul, map_mul, map_mul, map_pow, hnum]; ring
  let q : Polynomial A :=
    Polynomial.X ^ p.natDegree +
      ∑ i : Fin p.natDegree, Polynomial.C (c i) * Polynomial.X ^ i.1
  have hqm : q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe p.natDegree)).mpr fun i _ => ?_
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (c i)) ?_
    exact WithBot.coe_lt_coe.mpr i.2
  have hqeval : Polynomial.eval₂ (algebraMap A K) (algebraMap A K (s : A) * x) q = 0 := by
    rw [show Polynomial.eval₂ (algebraMap A K) (algebraMap A K (s : A) * x) q =
      (Polynomial.eval₂RingHom (algebraMap A K) (algebraMap A K (s : A) * x)) q from rfl]
    simp only [q, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hpeval : x ^ p.natDegree +
        ∑ i : Fin p.natDegree, algebraMap B K (p.coeff i.1) * x ^ i.1 = 0 := by
      rw [← hpx, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        hpm.coeff_natDegree, map_one, one_mul, add_comm, ← Fin.sum_univ_eq_sum_range]
    have hmul := congrArg (fun z => (algebraMap A K (s : A)) ^ p.natDegree * z) hpeval
    simp only [mul_zero, mul_add] at hmul
    rw [← hmul, mul_pow]
    have hms := (Finset.mul_sum (Finset.univ : Finset (Fin p.natDegree))
      (fun i : Fin p.natDegree => algebraMap B K (p.coeff i.1) * x ^ i.1)
      (algebraMap A K (s : A) ^ p.natDegree)).symm
    refine congrArg ((algebraMap A K (s : A) ^ p.natDegree * x ^ p.natDegree) + ·)
      ((Finset.sum_congr rfl fun i _ => ?_).trans hms)
    rw [mul_pow, IsScalarTower.algebraMap_apply A B K (c i), hc i, map_mul, map_pow, map_pow,
      ← IsScalarTower.algebraMap_apply A B K (s : A)]
    have he : p.natDegree = (p.natDegree - i.1) + i.1 := by have := i.2; omega
    have hspow : algebraMap A K (s : A) ^ p.natDegree =
        algebraMap A K (s : A) ^ (p.natDegree - i.1) * algebraMap A K (s : A) ^ i.1 := by
      conv_lhs => rw [he]
      exact pow_add _ _ _
    rw [hspow]; ring
  have hint : IsIntegral A (algebraMap A K (s : A) * x) := ⟨q, hqm, hqeval⟩
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).mp ‹_› hint
  refine ⟨IsLocalization.mk' B a s, ?_⟩
  have hs0 : algebraMap A K (s : A) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hS s.2)
  apply mul_left_cancel₀ hs0
  rw [IsScalarTower.algebraMap_apply A B K (s : A), ← map_mul,
    IsLocalization.mk'_spec' B a s, ← IsScalarTower.algebraMap_apply A B K a, ha,
    IsScalarTower.algebraMap_apply A B K (s : A)]

/-- Transfer `IsIntegrallyClosed` along any `RingEquiv`. -/
lemma isIntegrallyClosed_of_ringEquiv {A B : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] (e : A ≃+* B) :
    IsIntegrallyClosed B := by
  let K := FractionRing A
  let fBK : B →+* K := (algebraMap A K).comp e.symm.toRingHom
  let : Algebra B K := fBK.toAlgebra
  have hfrac : IsFractionRing B K :=
    ⟨fun s => IsUnit.mk0 _ (fun h0 =>
        nonZeroDivisors.ne_zero s.2 (e.symm.injective
          ((IsFractionRing.injective A K (h0.trans (map_zero _).symm)).trans (map_zero _).symm))),
      fun z => by
        obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors A) z
        have hsb : e (s : A) ∈ nonZeroDivisors B := mem_nonZeroDivisors_of_ne_zero fun h0 =>
          nonZeroDivisors.ne_zero s.2 (e.injective (h0.trans (map_zero e).symm))
        refine ⟨⟨e a, ⟨e (s : A), hsb⟩⟩, ?_⟩
        change z * algebraMap A K (e.symm (e (s : A))) = algebraMap A K (e.symm (e a))
        simpa using hzs,
      fun hab => ⟨1, by
        simp only [Submonoid.coe_one, one_mul]
        exact e.symm.injective (IsFractionRing.injective A K hab)⟩⟩
  have : IsFractionRing B K := hfrac
  rw [isIntegrallyClosed_iff K]
  rintro x ⟨p, hpm, hpx⟩
  let q : Polynomial A := p.map e.symm.toRingHom
  have hqm : q.Monic := hpm.map _
  have hqx : Polynomial.eval₂ (algebraMap A K) x q = 0 := by
    rw [Polynomial.eval₂_map]; exact hpx
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).mp ‹_› ⟨q, hqm, hqx⟩
  exact ⟨e a, by change algebraMap A K (e.symm (e a)) = x; simpa using ha⟩

/-- A predicate for height-1 prime ideals in an integral domain. -/
def IsHeightOnePrime {A : Type u} [CommRing A] (P : Ideal A) : Prop :=
  P.IsPrime ∧ P ≠ ⊥ ∧ ∀ Q : Ideal A, Q.IsPrime → Q < P → Q = ⊥

/-- Localization of a Noetherian integrally closed domain at a height-1 prime is a DVR. -/
lemma isDVR_of_isHeightOnePrime {A R : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A]
    (P : Ideal A) [P.IsPrime] (hP : IsHeightOnePrime P)
    [CommRing R] [IsDomain R] [Algebra A R] [IsLocalization.AtPrime R P] :
    IsDiscreteValuationRing R := by
  obtain ⟨hPprime, hPne, hPmin⟩ := hP
  have : Ideal.IsPrime P := hPprime
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  have : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization P.primeCompl P.primeCompl_le_nonZeroDivisors
  have hm_ne : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    obtain ⟨a, haP, ha0⟩ : ∃ a ∈ P, a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hPne (eq_bot_iff.mpr fun x hx => hall x hx)
    intro hbot
    have hmem : algebraMap A R a ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R]
      exact Ideal.mem_map_of_mem _ haP
    rw [hbot, Ideal.mem_bot] at hmem
    exact ha0 (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
      (hmem.trans (map_zero _).symm))
  have hnf : ¬ IsField R := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hm_ne
  have h3 : IsIntegrallyClosed R ∧ ∃! Q : Ideal R, Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨inferInstance, IsLocalRing.maximalIdeal R, ⟨hm_ne, inferInstance⟩, ?_⟩
    rintro Q ⟨hQne, hQprime⟩
    have : Q.IsPrime := hQprime
    have hQle : Q ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hQprime.ne_top
    by_contra hQlt_ne
    have hQlt : Q < IsLocalRing.maximalIdeal R := lt_of_le_of_ne hQle hQlt_ne
    let Q₀ : Ideal A := Ideal.comap (algebraMap A R) Q
    have hQ₀_prime : Q₀.IsPrime := hQprime.comap (algebraMap A R)
    have hQ₀_lt : Q₀ < P := by
      have hle : Q₀ ≤ P := by
        intro a ha
        have : algebraMap A R a ∈ IsLocalRing.maximalIdeal R := hQle ha
        rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff R P] at this
      refine lt_of_le_of_ne hle fun heq => hQlt_ne ?_
      refine le_antisymm hQle ?_
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R, ← heq]
      exact Ideal.map_comap_le
    have hQ₀_bot : Q₀ = ⊥ := hPmin Q₀ hQ₀_prime hQ₀_lt
    apply hQne
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
    have ha : a ∈ Q₀ := by
      change algebraMap A R a ∈ Q
      rw [← hzs]; exact Q.mul_mem_right _ hz
    rw [hQ₀_bot, Ideal.mem_bot] at ha
    rw [ha, map_zero] at hzs
    have hs0 : algebraMap A R (s : A) ≠ 0 := (IsLocalization.map_units R s).ne_zero
    exact (mul_eq_zero.mp hzs).resolve_right hs0
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 3 0 rfl rfl).mp h3

/-- A Noetherian integrally closed domain equals the intersection of its localizations at
height-1 primes (Matsumura, Theorem 11.5). -/
lemma mem_range_of_forall_heightOne {A K : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] (φ : K)
    (hφ : ∀ P : Ideal A, IsHeightOnePrime P →
      ∃ (a s : A), s ∉ P ∧ φ * algebraMap A K s = algebraMap A K a) :
    φ ∈ Set.range (algebraMap A K) := by
  let J : Ideal A :=
    { carrier := {b : A | φ * algebraMap A K b ∈ Set.range (algebraMap A K)}
      add_mem' := by
        rintro b₁ b₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
        exact ⟨a₁ + a₂, by rw [map_add, map_add, mul_add, ← h₁, ← h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r b ⟨a, h⟩
        exact ⟨r * a, by
          change algebraMap A K (r * a) = φ * algebraMap A K (r * b)
          rw [map_mul, map_mul, h]; ring⟩ }
  suffices h1 : (1 : A) ∈ J by
    rcases h1 with ⟨a, ha⟩
    exact ⟨a, by simpa using ha⟩
  by_contra h1
  have hJne : J ≠ ⊤ := fun ht => h1 (ht ▸ trivial)
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJne
  obtain ⟨P, hPassoc⟩ := associatedPrimes.nonempty A (A ⧸ J)
  have hPprime : P.IsPrime := hPassoc.isPrime
  have : P.IsPrime := hPprime
  obtain ⟨-, q, hPq⟩ := (isAssociatedPrime_iff (R := A) (M := A ⧸ J)).mp hPassoc
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmemP : ∀ r : A, r ∈ P ↔ r * c ∈ J := by
    intro r
    rw [hPq, Submodule.mem_colon_singleton]
    change Ideal.Quotient.mk J (r * c) = 0 ↔ r * c ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem
  have hcJ : c ∉ J := by
    intro hc
    have : (1 : A) ∈ P := (hmemP 1).mpr (by simpa using hc)
    exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P this isUnit_one)
  have hJleP : J ≤ P := fun r hr => (hmemP r).mpr (J.mul_mem_right c hr)
  have hPne : P ≠ ⊥ := by
    obtain ⟨⟨a₀, s₀⟩, hφ₀⟩ := IsLocalization.surj (nonZeroDivisors A) φ
    have hs₀J : (s₀ : A) ∈ J := ⟨a₀, hφ₀.symm⟩
    intro hbot
    exact nonZeroDivisors.ne_zero s₀.2 (Ideal.mem_bot.mp (hbot ▸ hJleP hs₀J))
  -- Show P must have height 1 by localizing at P
  let R := Localization.AtPrime P
  have : IsDomain R :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  have : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization P.primeCompl P.primeCompl_le_nonZeroDivisors
  let fRK : R →+* K := IsLocalization.lift (M := P.primeCompl) (g := algebraMap A K) fun s =>
    IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (P.primeCompl_le_nonZeroDivisors s.2))
  let : Algebra R K := fRK.toAlgebra
  have : IsScalarTower A R K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  have : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R K
  let z : K := φ * algebraMap A K c
  have hz_not : z ∉ Set.range (algebraMap R K) := by
    rintro ⟨w, hw⟩
    obtain ⟨⟨a, s⟩, hws⟩ := IsLocalization.surj P.primeCompl w
    have hsc : (s : A) * c ∈ J := by
      refine ⟨a, ?_⟩
      symm
      calc
        φ * algebraMap A K ((s : A) * c) = z * algebraMap A K (s : A) := by
          simp only [z, map_mul]; ring
        _ = algebraMap R K (w * algebraMap A R (s : A)) := by
          rw [map_mul, hw, ← IsScalarTower.algebraMap_apply A R K (s : A)]
        _ = algebraMap A K a := by
          rw [hws, ← IsScalarTower.algebraMap_apply A R K a]
    exact s.2 ((hmemP (s : A)).mpr hsc)
  let mR := IsLocalRing.maximalIdeal R
  have hzm : ∀ x ∈ mR, z * algebraMap R K x ∈ Set.range (algebraMap R K) := by
    intro x hx
    obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.surj P.primeCompl x
    have hrP : r ∈ P := by
      have : algebraMap A R r ∈ mR := by rw [← hxs]; exact mR.mul_mem_right _ hx
      rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff R P] at this
    obtain ⟨a, ha⟩ := (hmemP r).mp hrP
    refine ⟨IsLocalization.mk' R a s, ?_⟩
    have hs0 : algebraMap R K (algebraMap A R (s : A)) ≠ 0 :=
      (IsLocalization.map_units R s).map (algebraMap R K) |>.ne_zero
    apply mul_right_cancel₀ hs0
    rw [← map_mul, mul_comm (IsLocalization.mk' R a s), IsLocalization.mk'_spec' R a s,
      mul_assoc, ← map_mul, hxs,
      ← IsScalarTower.algebraMap_apply A R K a, ← IsScalarTower.algebraMap_apply A R K r, ha]
    simp only [z, map_mul]; ring
  have hprinc : mR.IsPrincipal := by
    by_cases hsub : ∀ x ∈ mR, ∃ y ∈ mR, z * algebraMap R K x = algebraMap R K y
    · exfalso; apply hz_not
      let Msub : Submodule R K := Submodule.map (Algebra.linearMap R K) mR
      have hfg : Msub.FG := Submodule.FG.map (Algebra.linearMap R K) (IsNoetherian.noetherian mR)
      have hne_m : Msub ≠ ⊥ := by
        obtain ⟨a, haP, ha0⟩ : ∃ a ∈ P, a ≠ 0 := by
          by_contra hall; push Not at hall
          exact hPne (eq_bot_iff.mpr fun x hx => hall x hx)
        intro hbot
        have hm : algebraMap A R a ∈ mR :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff R P a).mpr haP
        have hM : algebraMap R K (algebraMap A R a) ∈ Msub := ⟨_, hm, rfl⟩
        rw [hbot, Submodule.mem_bot, ← IsScalarTower.algebraMap_apply A R K a] at hM
        exact ha0 (IsFractionRing.injective A K (hM.trans (map_zero _).symm))
      have hsmul : ∀ w ∈ Msub, z • w ∈ Msub := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hxy⟩ := hsub x hx
        exact ⟨y, hy, hxy.symm⟩
      have hint : IsIntegral R z := isIntegral_of_smul_mem_submodule Msub hne_m hfg z hsmul
      exact (isIntegrallyClosed_iff K).mp inferInstance hint
    · push Not at hsub
      obtain ⟨x₀, hx₀, hx₀_not⟩ := hsub
      obtain ⟨u, hu⟩ := hzm x₀ hx₀
      have hu_unit : IsUnit u := by
        by_contra hnu
        have hum : u ∈ mR := (IsLocalRing.mem_maximalIdeal u).mpr (mem_nonunits_iff.mpr hnu)
        exact hx₀_not u hum hu.symm
      refine ⟨⟨x₀, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx₀))⟩⟩
      intro y hy
      obtain ⟨v, hv⟩ := hzm y hy
      rw [Ideal.mem_span_singleton]
      refine ⟨↑hu_unit.unit⁻¹ * v, ?_⟩
      apply IsFractionRing.injective R K
      have huK : algebraMap R K u * algebraMap R K (↑hu_unit.unit⁻¹ : R) = 1 := by
        rw [← map_mul]; simp
      calc
        algebraMap R K y = algebraMap R K y *
            (algebraMap R K u * algebraMap R K (↑hu_unit.unit⁻¹ : R)) := by rw [huK, mul_one]
        _ = (z * algebraMap R K x₀) * algebraMap R K y *
            algebraMap R K (↑hu_unit.unit⁻¹ : R) := by rw [hu]; ring
        _ = algebraMap R K x₀ * (z * algebraMap R K y) *
            algebraMap R K (↑hu_unit.unit⁻¹ : R) := by ring
        _ = algebraMap R K (x₀ * (↑hu_unit.unit⁻¹ * v)) := by
            rw [← hv, map_mul, map_mul]; ring
  have hnf : ¬ IsField R := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    obtain ⟨a, haP, ha0⟩ : ∃ a ∈ P, a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hPne (eq_bot_iff.mpr fun x hx => hall x hx)
    intro hbot
    have hm : algebraMap A R a ∈ mR :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R P a).mpr haP
    change mR = ⊥ at hbot; rw [hbot, Ideal.mem_bot] at hm
    exact ha0 (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
      (hm.trans (map_zero _).symm))
  have h43 : IsIntegrallyClosed R ∧ ∃! Q : Ideal R, Q ≠ ⊥ ∧ Q.IsPrime :=
    ((IsDiscreteValuationRing.TFAE R hnf).out 4 3 rfl rfl).mp hprinc
  obtain ⟨_, Quniq, -, hQuniq⟩ := h43
  have huniq : ∀ Q : Ideal R, Q ≠ ⊥ → Q.IsPrime → Q = mR := fun Q h1 h2 =>
    (hQuniq Q ⟨h1, h2⟩).trans (hQuniq mR ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf,
      inferInstance⟩).symm
  have hht1 : IsHeightOnePrime P := by
    refine ⟨hPprime, hPne, fun Q hQ hQlt => ?_⟩
    by_contra hQne
    have : Q.IsPrime := hQ
    have hdisj : Disjoint (P.primeCompl : Set A) (Q : Set A) :=
      Set.disjoint_left.mpr fun _ hxP hxQ => hxP (hQlt.le hxQ)
    let QR : Ideal R := Ideal.map (algebraMap A R) Q
    have hQR_prime : QR.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl R Q hQ hdisj
    have hQR_comap : Ideal.comap (algebraMap A R) QR = Q :=
      IsLocalization.under_map_of_isPrime_disjoint P.primeCompl R hQ hdisj
    have hQR_ne : QR ≠ ⊥ := by
      obtain ⟨a, haQ, ha0⟩ : ∃ a ∈ Q, a ≠ 0 := by
        by_contra hall; push Not at hall
        exact hQne (eq_bot_iff.mpr fun x hx => hall x hx)
      intro hbot
      have : algebraMap A R a ∈ QR := Ideal.mem_map_of_mem _ haQ
      rw [hbot, Ideal.mem_bot] at this
      exact ha0 (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
        (this.trans (map_zero _).symm))
    have hQR_eq : QR = mR := huniq QR hQR_ne hQR_prime
    have hQP : Q = P := by
      rw [← hQR_comap, hQR_eq]
      ext a
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff R P a
    exact hQlt.ne hQP
  obtain ⟨a, s, hsP, has⟩ := hφ P hht1
  have hsJ : s ∈ J := ⟨a, has.symm⟩
  exact hsP (hJleP hsJ)

end NormalHeightOne

/-! ### Section 3. Degree-5 Kummer irreducibility, normality, and counterexample rings -/

section KummerNormality

lemma exists_fifth_root {k : Type u} [Field k] [IsAlgClosed k] (c : k) :
    ∃ α : k, α ^ 5 = c := by
  let p : Polynomial k := Polynomial.X ^ 5 - Polynomial.C c
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]
    norm_num
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
  exact ⟨α, sub_eq_zero.mp (by simpa [p] using hα)⟩

lemma exists_prim_fifth_root {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ ζ : k, ζ ^ 5 = 1 ∧ ζ ≠ 1 := by
  let p : Polynomial k := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
    Polynomial.X + 1
  have hdeg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 4 := by
      simp only [p]; compute_degree!
    rw [Polynomial.degree_eq_natDegree (fun h => by simp [h] at hnat), hnat]
    norm_num
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root p hdeg
  have hp0 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by simpa [p] using hζ
  refine ⟨ζ, ?_, ?_⟩
  · have : ζ ^ 5 - 1 = (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by ring
    rw [hp0, mul_zero] at this
    exact sub_eq_zero.mp this
  · rintro rfl
    norm_num at hp0

lemma sum_prim_fifth_root {k : Type u} [Field k] [CharZero k] {ζ : k}
    (hζ5 : ζ ^ 5 = 1) (hζ1 : ζ ≠ 1) (d : ℕ) :
    ∑ m : Fin 5, (ζ ^ d) ^ m.1 = if 5 ∣ d then (5 : k) else 0 := by
  by_cases hd : 5 ∣ d
  · rcases hd with ⟨q, rfl⟩
    have hd' : 5 ∣ 5 * q := ⟨q, rfl⟩; simp [hd', pow_mul, hζ5]
  · simp only [hd, ↓reduceIte]
    have hne : ζ ^ d ≠ 1 := by
      intro h1
      have hmod : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
      have hrem : ζ ^ (d % 5) = 1 := by
        have hdiv : d = 5 * (d / 5) + d % 5 := (Nat.div_add_mod d 5).symm
        rw [hdiv, pow_add, pow_mul, hζ5, one_pow, one_mul] at h1
        exact h1
      apply hζ1
      rcases hmod with h | h | h | h
      · simpa [h] using hrem
      · have h2 : ζ ^ 2 = 1 := by rwa [← h]
        calc ζ = ζ * ζ ^ 5 := by rw [hζ5, mul_one]
          _ = (ζ ^ 2) ^ 3 := by ring
          _ = 1 := by rw [h2]; norm_num
      · have h3 : ζ ^ 3 = 1 := by rwa [← h]
        calc ζ = ζ * ζ ^ 5 := by rw [hζ5, mul_one]
          _ = (ζ ^ 3) ^ 2 := by ring
          _ = 1 := by rw [h3]; norm_num
      · have h4 : ζ ^ 4 = 1 := by rwa [← h]
        calc ζ = ζ * ζ ^ 4 * (ζ ^ 4)⁻¹ := by
              rw [mul_inv_cancel_right₀ (by rw [h4]; exact one_ne_zero)]
          _ = ζ ^ 5 * (ζ ^ 4)⁻¹ := by ring
          _ = 1 := by rw [hζ5, h4]; norm_num
    have h5 : (ζ ^ d) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ5, one_pow]
    have hfac : (ζ ^ d - 1) * ∑ m : Fin 5, (ζ ^ d) ^ m.1 = (ζ ^ d) ^ 5 - 1 := by
      rw [Fin.sum_univ_five]
      change (ζ ^ d - 1) * ((ζ ^ d) ^ 0 + (ζ ^ d) ^ 1 + (ζ ^ d) ^ 2 + (ζ ^ d) ^ 3 + (ζ ^ d) ^ 4) = _
      ring
    rw [h5, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- Over a field `F` containing a primitive 5th root of unity, `X^5 - C h` is irreducible iff `h`
is not a 5th power in `F`. -/
lemma irreducible_X_pow_five_sub_C {k F : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] (h : F) (hnot : ∀ c : F, c ^ 5 ≠ h) :
    Irreducible (Polynomial.X ^ 5 - Polynomial.C h) := by
  have hh0 : h ≠ 0 := fun h0 => hnot 0 (by simp [h0])
  obtain ⟨ζ, hζ5, hζ1⟩ := exists_prim_fifth_root (k := k)
  let ζF : F := algebraMap k F ζ
  have hζF5 : ζF ^ 5 = 1 := by rw [← map_pow, hζ5, map_one]
  let P : Polynomial F := Polynomial.X ^ 5 - Polynomial.C h
  have hPmon : P.Monic := Polynomial.monic_X_pow_sub_C h (by norm_num)
  have hPdeg : P.natDegree = 5 := Polynomial.natDegree_X_pow_sub_C
  refine ⟨fun hu => by
    have h0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  by_contra hboth; push Not at hboth
  obtain ⟨hna, hnb⟩ := hboth
  have habP : P = a * b := hab
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (habP ▸ hPmon.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (habP ▸ hPmon.ne_zero)
  have hadeg_pos : 0 < a.natDegree := by
    by_contra h0
    have hd : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at ha0 hna
    exact hna (IsUnit.map Polynomial.C (IsUnit.mk0 _ (fun hc => ha0 (by simp [hc]))))
  have hbdeg_pos : 0 < b.natDegree := by
    by_contra h0
    have hd : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hb0 hnb
    exact hnb (IsUnit.map Polynomial.C (IsUnit.mk0 _ (fun hc => hb0 (by simp [hc]))))
  have hsum_deg : a.natDegree + b.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hPdeg]
  let a₁ : Polynomial F := Polynomial.C a.leadingCoeff⁻¹ * a
  have ha₁_mon : a₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0)]
  have ha₁_dvd : a₁ ∣ P := ⟨Polynomial.C a.leadingCoeff * b, by
    have hlc0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
    calc
      P = 1 * (a * b) := by rw [habP, one_mul]
      _ = Polynomial.C (a.leadingCoeff⁻¹ * a.leadingCoeff) * (a * b) := by
            rw [inv_mul_cancel₀ hlc0, map_one]
      _ = a₁ * (Polynomial.C a.leadingCoeff * b) := by simp only [a₁, Polynomial.C_mul]; ring⟩
  have ha₁_deg : a₁.natDegree = a.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0))
  let Fbar := AlgebraicClosure F
  let pFbar : Polynomial Fbar := Polynomial.map (algebraMap F Fbar) P
  have hpFbar_deg : pFbar.degree ≠ 0 := by
    have h5 : (0 : ℕ) < 5 := by norm_num
    simp only [pFbar, P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.degree_X_pow_sub_C h5]
    norm_num
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root pFbar hpFbar_deg
  have hα5 : α ^ 5 = algebraMap F Fbar h :=
    sub_eq_zero.mp (by simpa [pFbar, P] using hα)
  have hα0 : α ≠ 0 := fun h0 => hh0 <| (algebraMap F Fbar).injective <| by
    rw [← hα5, h0]; simp
  let ζbar : Fbar := algebraMap F Fbar ζF
  have hζbar5 : ζbar ^ 5 = 1 := by rw [← map_pow, hζF5, map_one]
  have hζbar_ne : ∀ i j : Fin 5, i ≠ j → ζbar ^ i.1 * α ≠ ζbar ^ j.1 * α := by
    intro i j hij heq
    have hpow : ζ ^ i.1 = ζ ^ j.1 :=
      (algebraMap k F).injective <| (algebraMap F Fbar).injective <| by
        simpa [ζbar, ζF] using mul_right_cancel₀ hα0 heq
    have hne : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ζ ^ d ≠ 1 := by
      intro d hd1 hd4 h1
      have hsum := sum_prim_fifth_root hζ5 hζ1 d
      have hnd : ¬ (5 ∣ d) := by omega
      simp [hnd, h1] at hsum
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ5
    by_cases hlt : i.1 < j.1
    · refine hne (j.1 - i.1) (by omega) (by omega) ?_
      apply mul_left_cancel₀ (pow_ne_zero i.1 hζ0)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow]
    · refine hne (i.1 - j.1) (by omega) (by omega) ?_
      apply mul_left_cancel₀ (pow_ne_zero j.1 hζ0)
      rw [← pow_add, Nat.add_sub_of_le (by omega), mul_one, hpow]
  have hsplit : pFbar = ∏ m : Fin 5, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α)) := by
    have hmon_r : (∏ m : Fin 5, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
    have hmon_l : pFbar.Monic := hPmon.map _
    have hdvd : (∏ m : Fin 5, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α))) ∣ pFbar := by
      refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) (fun m _ => ?_)
      · exact Polynomial.pairwise_coprime_X_sub_C
          (fun a b hab => by by_contra hne; exact hζbar_ne a b hne hab) hij
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [pFbar, P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, mul_pow, ← pow_mul, mul_comm m.1 5, hα5]; rw [pow_mul, hζbar5, one_pow,
          one_mul, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by rintro rfl; simp [hmon_l.ne_zero] at hq
    have hqdeg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [hPmon.natDegree_map, hPdeg, Polynomial.natDegree_mul hmon_r.ne_zero hq0,
        Polynomial.natDegree_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)] at h1
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at h1
      omega
    have hq1 : q = 1 := by
      have hqC := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
      rw [hqC] at hq ⊢
      have := congrArg Polynomial.leadingCoeff hq
      rw [hmon_l.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_r.leadingCoeff,
        one_mul, Polynomial.leadingCoeff_C] at this
      rw [← this, map_one]
    rw [hq, hq1, mul_one]
  have ha₁_dvd_bar : a₁.map (algebraMap F Fbar) ∣
      ∏ m : Fin 5, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α)) := by
    rw [← hsplit]; exact Polynomial.map_dvd (algebraMap F Fbar) ha₁_dvd
  have hsub : ∀ (t : Finset (Fin 5)) (q : Polynomial Fbar), q.Monic →
      q ∣ ∏ m ∈ t, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α)) →
      ∃ s ⊆ t, q = ∏ m ∈ s, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro q hqm hqd
      simp only [Finset.prod_empty] at hqd
      refine ⟨∅, Finset.Subset.refl _, ?_⟩
      have hd := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hqd)
      have hlc : q.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hd] using hqm.leadingCoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hlc]; simp
    | @insert m₀ t hm₀ ih =>
      intro q hqm hqd
      rw [Finset.prod_insert hm₀] at hqd
      have hprime : Prime (Polynomial.X - Polynomial.C (ζbar ^ m₀.1 * α)) :=
        Polynomial.prime_X_sub_C _
      by_cases hdvd0 : (Polynomial.X - Polynomial.C (ζbar ^ m₀.1 * α)) ∣ q
      · obtain ⟨q', rfl⟩ := hdvd0
        have hq'm : q'.Monic :=
          (Polynomial.monic_X_sub_C (ζbar ^ m₀.1 * α)).of_mul_monic_left hqm
        have hq'd : q' ∣ ∏ m ∈ t, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α)) :=
          (mul_dvd_mul_iff_left hprime.ne_zero).mp hqd
        obtain ⟨s, hst, rfl⟩ := ih q' hq'm hq'd
        exact ⟨insert m₀ s, Finset.insert_subset_insert m₀ hst,
          (Finset.prod_insert (fun hs => hm₀ (hst hs))).symm⟩
      · have hcop : IsCoprime q (Polynomial.X - Polynomial.C (ζbar ^ m₀.1 * α)) :=
          (hprime.irreducible.coprime_iff_not_dvd.mpr hdvd0).symm
        have hqd' : q ∣ ∏ m ∈ t, (Polynomial.X - Polynomial.C (ζbar ^ m.1 * α)) :=
          hcop.dvd_of_dvd_mul_left hqd
        obtain ⟨s, hst, hs⟩ := ih q hqm hqd'
        exact ⟨s, hst.trans (Finset.subset_insert m₀ t), hs⟩
  obtain ⟨s, -, hs⟩ := hsub Finset.univ (a₁.map (algebraMap F Fbar)) (ha₁_mon.map _) ha₁_dvd_bar
  let r := s.card
  have hr_eq : r = a.natDegree := by
    have h1 := congrArg Polynomial.natDegree hs
    rw [ha₁_mon.natDegree_map, ha₁_deg,
      Polynomial.natDegree_prod_of_monic s _ (fun m _ => Polynomial.monic_X_sub_C _)] at h1
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hr_range : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have hconst : Polynomial.eval 0 (a₁.map (algebraMap F Fbar)) =
      (-1 : Fbar) ^ r * (ζbar ^ (∑ m ∈ s, m.1)) * α ^ r := by
    rw [hs, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    calc
      ∏ m ∈ s, -(ζbar ^ m.1 * α)
          = ∏ m ∈ s, (((-1 : Fbar) * ζbar ^ m.1) * α) :=
            Finset.prod_congr rfl fun m _ => by ring
      _ = (∏ m ∈ s, ((-1 : Fbar) * ζbar ^ m.1)) * ∏ _m ∈ s, α := Finset.prod_mul_distrib
      _ = ((-1 : Fbar) ^ r * ∏ m ∈ s, ζbar ^ m.1) * α ^ r := by
            simp [Finset.prod_mul_distrib, r]
      _ = (-1 : Fbar) ^ r * (ζbar ^ (∑ m ∈ s, m.1)) * α ^ r := by rw [Finset.prod_pow_eq_pow_sum]
  let c₀ : F := (-1 : F) ^ r * (ζF ^ (∑ m ∈ s, m.1))⁻¹ * a₁.coeff 0
  have hαr : α ^ r = algebraMap F Fbar c₀ := by
    have hev : Polynomial.eval 0 (a₁.map (algebraMap F Fbar)) = algebraMap F Fbar (a₁.coeff 0) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rw [hev] at hconst
    have hζ0 : ζbar ^ (∑ m ∈ s, m.1) ≠ 0 :=
      pow_ne_zero _ (fun h0 => by rw [h0] at hζbar5; norm_num at hζbar5)
    have hm1 : (-1 : Fbar) ^ r * (-1 : Fbar) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      α ^ r = ((-1 : Fbar) ^ r * (-1 : Fbar) ^ r) *
          ((ζbar ^ ∑ m ∈ s, m.1)⁻¹ * ζbar ^ ∑ m ∈ s, m.1) * α ^ r := by
            rw [hm1, inv_mul_cancel₀ hζ0, one_mul, one_mul]
      _ = (-1 : Fbar) ^ r * (ζbar ^ (∑ m ∈ s, m.1))⁻¹ *
          ((-1 : Fbar) ^ r * (ζbar ^ (∑ m ∈ s, m.1)) * α ^ r) := by ring
      _ = (-1 : Fbar) ^ r * (ζbar ^ (∑ m ∈ s, m.1))⁻¹ * algebraMap F Fbar (a₁.coeff 0) := by
            rw [← hconst]
      _ = algebraMap F Fbar c₀ := by simp [c₀, ζbar]
  have hα_in : ∃ c : F, α = algebraMap F Fbar c := by
    rcases hr_range with hr | hr | hr | hr
    · exact ⟨c₀, by simpa [hr] using hαr⟩
    · refine ⟨c₀ ^ 3 * h⁻¹, ?_⟩
      rw [map_mul, map_pow, map_inv₀, ← hαr, ← hα5, hr]
      have h5 : α ^ 5 ≠ 0 := pow_ne_zero 5 hα0
      calc α = (α ^ 2) ^ 3 * (α ^ 5)⁻¹ := by
              rw [show (α ^ 2) ^ 3 = α * α ^ 5 by ring, mul_inv_cancel_right₀ h5]
        _ = _ := rfl
    · refine ⟨c₀ ^ 2 * h⁻¹, ?_⟩
      rw [map_mul, map_pow, map_inv₀, ← hαr, ← hα5, hr]
      have h5 : α ^ 5 ≠ 0 := pow_ne_zero 5 hα0
      rw [show (α ^ 3) ^ 2 = α * α ^ 5 by ring, mul_inv_cancel_right₀ h5]
    · refine ⟨h * c₀⁻¹, ?_⟩
      rw [map_mul, map_inv₀, ← hαr, ← hα5, hr]
      have h4 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα0
      rw [show α ^ 5 = α * α ^ 4 by ring, mul_inv_cancel_right₀ h4]
  rcases hα_in with ⟨c, hc⟩
  apply hnot c
  apply (algebraMap F Fbar).injective
  rw [map_pow, ← hc, hα5]

/-- If `A` is an integral domain and `X^5 - C h` is irreducible over `FractionRing A`, then
`Polynomial A ⧸ Ideal.span {X^5 - C h}` is an integral domain. -/
lemma isDomain_kummer_five {k A : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] (h : A)
    (hnot : ∀ c : FractionRing A, c ^ 5 ≠ algebraMap A (FractionRing A) h) :
    IsDomain (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h)) := by
  let F := FractionRing A
  let : Algebra k F := ((algebraMap A F).comp (algebraMap k A)).toAlgebra
  let pA : Polynomial A := Polynomial.X ^ 5 - Polynomial.C h
  let pF : Polynomial F := Polynomial.X ^ 5 - Polynomial.C (algebraMap A F h)
  have hirr : Irreducible pF := irreducible_X_pow_five_sub_C (k := k) _ hnot
  have : Fact (Irreducible pF) := ⟨hirr⟩
  have hpmA : pA.Monic := Polynomial.monic_X_pow_sub_C h (by norm_num)
  have hpmF : pF.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  let pbA := AdjoinRoot.powerBasis' hpmA
  let pbF := AdjoinRoot.powerBasis' hpmF
  have hdegA : pbA.dim = 5 := by simp [pbA, pA]
  have hdegF : pbF.dim = 5 := by simp [pbF, pF]
  let φ : AdjoinRoot pA →+* AdjoinRoot pF :=
    AdjoinRoot.lift ((algebraMap F (AdjoinRoot pF)).comp (algebraMap A F))
      (AdjoinRoot.root pF) (by simpa [pA, pF] using AdjoinRoot.eval₂_root pF)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum := (pbA.basis.sum_repr x).symm
    have hφx := congrArg φ hsum
    rw [hx, map_sum] at hφx
    have hφx' : ∑ i : Fin pbF.dim,
        algebraMap A F (pbA.basis.repr x (i.cast (hdegF.trans hdegA.symm))) •
          pbF.basis i = 0 := by
      rw [hφx]
      refine (Fintype.sum_equiv (finCongr (hdegF.trans hdegA.symm)) _ _ fun i => ?_)
      simp only [φ, pbA, pbF,
        PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def, map_mul, map_pow,
        AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingHom.comp_apply,
        finCongr_apply, Fin.val_cast]
    have h0 : ∀ j : Fin pbA.dim, pbA.basis.repr x j = 0 := by
      intro j
      let i : Fin pbF.dim := j.cast (hdegA.trans hdegF.symm)
      have hi := Fintype.linearIndependent_iff.mp pbF.basis.linearIndependent _ hφx' i
      exact IsFractionRing.injective A F (by simpa [i] using hi)
    rw [hsum]
    simp [h0]
  exact hinj.isDomain φ

/-- Master degree-5 Kummer normality lemma: if `A` is a UFD over an algebraically closed char-0
field `k` and `h : A` is irreducible, then `AdjoinRoot (X^5 - C h)` is an integrally closed
integral domain. -/
lemma isDomain_and_integrallyClosed_kummer_five {k A : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Algebra k A]
    {h : A} (hh : Irreducible h) :
    IsDomain (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h)) ∧
      IsIntegrallyClosed (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h)) := by
  let F := FractionRing A
  have hh_prime : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
  -- Show h is not a 5th power in F
  have hnot5 : ∀ c : F, c ^ 5 ≠ algebraMap A F h := by
    intro c hc
    obtain ⟨⟨p, q⟩, hcq⟩ := IsLocalization.surj (nonZeroDivisors A) c
    have hq0 : (q : A) ≠ 0 := nonZeroDivisors.ne_zero q.2
    have heq : p ^ 5 = h * (q : A) ^ 5 := IsFractionRing.injective A F <| by
      have h1 := congrArg (· ^ 5) hcq
      rw [mul_pow, hc] at h1
      simp only [map_pow, map_mul]
      exact h1.symm
    have hp0 : p ≠ 0 := fun hp => by
      simp [hp, hh.ne_zero, hq0] at heq
    have hmul := congrArg (emultiplicity h) heq
    have hself : emultiplicity h h = 1 := by simpa using emultiplicity_pow_self_of_prime hh_prime 1
    rw [emultiplicity_pow hh_prime, emultiplicity_mul hh_prime,
      emultiplicity_pow hh_prime, hself] at hmul
    let mp : ℕ := multiplicity h p
    let mq : ℕ := multiplicity h (q : A)
    have hmp : emultiplicity h p = mp :=
      (FiniteMultiplicity.of_prime_left hh_prime hp0).emultiplicity_eq_multiplicity
    have hmq : emultiplicity h (q : A) = mq :=
      (FiniteMultiplicity.of_prime_left hh_prime hq0).emultiplicity_eq_multiplicity
    rw [hmp, hmq] at hmul
    change ((5 * mp : ℕ) : ℕ∞) = ((1 + 5 * mq : ℕ) : ℕ∞) at hmul
    have := Nat.cast_injective (R := ℕ∞) hmul
    omega
  have : IsDomain (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h)) :=
    isDomain_kummer_five (k := k) h hnot5
  refine ⟨inferInstance, ?_⟩
  let pA : Polynomial A := Polynomial.X ^ 5 - Polynomial.C h
  let pF : Polynomial F := Polynomial.X ^ 5 - Polynomial.C (algebraMap A F h)
  have hirr : Irreducible pF := irreducible_X_pow_five_sub_C (k := k) _ hnot5
  have : Fact (Irreducible pF) := ⟨hirr⟩
  let S := AdjoinRoot pA
  let L := AdjoinRoot pF
  have hpmA : pA.Monic := Polynomial.monic_X_pow_sub_C h (by norm_num)
  have hpmF : pF.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  let pbA := AdjoinRoot.powerBasis' hpmA
  let pbF := AdjoinRoot.powerBasis' hpmF
  have hdegA : pbA.dim = 5 := by simp [pbA, pA]
  have hdegF : pbF.dim = 5 := by simp [pbF, pF]
  let φ : S →+* L :=
    AdjoinRoot.lift ((algebraMap F L).comp (algebraMap A F)) (AdjoinRoot.root pF) (by
      have h0 := AdjoinRoot.eval₂_root pF
      simp only [pF, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
      simp only [pA, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        RingHom.comp_apply]
      exact h0)
  let : Algebra S L := φ.toAlgebra
  have : IsScalarTower A S L :=
    IsScalarTower.of_algebraMap_eq fun a => (AdjoinRoot.lift_of _).symm
  have hφ_inj : Function.Injective (algebraMap S L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum := (pbA.basis.sum_repr x).symm
    have hφx := congrArg φ hsum
    rw [show φ x = 0 from hx, map_sum] at hφx
    have hφx' : ∑ i : Fin pbF.dim,
        algebraMap A F (pbA.basis.repr x (i.cast (hdegF.trans hdegA.symm))) •
          pbF.basis i = 0 := by
      rw [hφx]
      refine Fintype.sum_equiv (finCongr (hdegF.trans hdegA.symm)) _ _ fun i => ?_
      have hφA : ∀ r : A, φ (AdjoinRoot.of pA r) = AdjoinRoot.of pF (algebraMap A F r) :=
        fun r => (AdjoinRoot.lift_of _).trans (by rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq])
      have hφr : φ (AdjoinRoot.root pA) = AdjoinRoot.root pF := AdjoinRoot.lift_root _
      simp only [pbA, pbF,
        PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def, map_mul, map_pow,
        AdjoinRoot.algebraMap_eq, hφA, hφr, finCongr_apply, Fin.val_cast]
    have h0 : ∀ j : Fin pbA.dim, pbA.basis.repr x j = 0 := by
      intro j
      let i : Fin pbF.dim := j.cast (hdegA.trans hdegF.symm)
      have hi := Fintype.linearIndependent_iff.mp pbF.basis.linearIndependent _ hφx' i
      exact IsFractionRing.injective A F (by simpa [i] using hi)
    rw [hsum]; simp [h0]
  have hsurj_SL : ∀ z : L,
      ∃ v : S × nonZeroDivisors S, z * algebraMap S L v.2 = algebraMap S L v.1 := by
    intro z
    have hsum := (pbF.basis.sum_repr z).symm
    have hex_i : ∀ i : Fin pbF.dim, ∃ (a : A) (s : nonZeroDivisors A),
        pbF.basis.repr z i * algebraMap A F s = algebraMap A F a := fun i => by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) (pbF.basis.repr z i)
      exact ⟨a, s, hs⟩
    choose num den hfd using hex_i
    let D : nonZeroDivisors A := ∏ i : Fin pbF.dim, den i
    have hD_nzd : algebraMap A S (D : A) ∈ nonZeroDivisors S := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hFL : algebraMap F L (algebraMap A F (D : A)) = 0 := by
        have h1 := congrArg φ h0
        rwa [map_zero, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, RingHom.comp_apply] at h1
      have hAF : algebraMap A F (D : A) = 0 :=
        (algebraMap F L).injective (hFL.trans (map_zero (algebraMap F L)).symm)
      exact nonZeroDivisors.ne_zero D.2
        (IsFractionRing.injective A F (hAF.trans (map_zero (algebraMap A F)).symm))
    let xS : S := ∑ i : Fin pbF.dim,
      algebraMap A S (num i * ∏ j ∈ Finset.univ.erase i, (den j : A)) *
        (AdjoinRoot.root pA) ^ i.1
    refine ⟨⟨xS, ⟨algebraMap A S (D : A), hD_nzd⟩⟩, ?_⟩
    change z * φ (algebraMap A S (D : A)) = φ xS
    conv_lhs => rw [hsum]
    have hφA : ∀ r : A, φ (algebraMap A S r) = AdjoinRoot.of pF (algebraMap A F r) := fun r => by
      rw [AdjoinRoot.algebraMap_eq]
      exact (AdjoinRoot.lift_of _).trans (by rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq])
    have hφr : φ (AdjoinRoot.root pA) = AdjoinRoot.root pF := AdjoinRoot.lift_root _
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow, hφA, hφr, Algebra.smul_def, pbF, PowerBasis.coe_basis,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.algebraMap_eq]
    have hD_eq : (D : A) = (den i : A) * ∏ j ∈ Finset.univ.erase i, (den j : A) := by
      simpa [D] using (Finset.mul_prod_erase Finset.univ (fun j => (den j : A))
        (Finset.mem_univ i)).symm
    have hfd' : AdjoinRoot.of pF (pbF.basis.repr z i) *
        AdjoinRoot.of pF (algebraMap A F (den i : A)) =
        AdjoinRoot.of pF (algebraMap A F (num i)) := by
      rw [← map_mul, hfd i]
    rw [hD_eq, map_mul, map_mul]
    linear_combination
      AdjoinRoot.root pF ^ i.1 *
        AdjoinRoot.of pF (algebraMap A F (∏ j ∈ Finset.univ.erase i, (den j : A))) * hfd'
  have : IsFractionRing S L :=
    { map_units := fun s => IsUnit.mk0 _ (fun h0 => nonZeroDivisors.ne_zero s.2
        (hφ_inj (h0.trans (map_zero _).symm)))
      exists_of_eq := fun h => ⟨1, by simpa using hφ_inj h⟩
      surj := hsurj_SL }
  have : Algebra.IsIntegral A S := ⟨fun x => by
    have hrt : IsIntegral A (AdjoinRoot.root pA) :=
      ⟨pA, hpmA, AdjoinRoot.eval₂_root pA⟩
    rw [← pbA.basis.sum_repr x]
    exact IsIntegral.sum _ fun i _ => by
      simp only [pbA, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
      exact IsIntegral.mul isIntegral_algebraMap (hrt.pow i.1)⟩
  rw [isIntegrallyClosed_iff L]
  intro α hαS
  have hαA : IsIntegral A α := isIntegral_trans (R := A) (A := S) α hαS
  obtain ⟨ζ, hζ5, hζ1⟩ := exists_prim_fifth_root (k := k)
  let ζF : F := algebraMap k F ζ
  have hζF5 : ζF ^ 5 = 1 := by rw [← map_pow, hζ5, map_one]
  let tL : L := AdjoinRoot.root pF
  have htL5 : tL ^ 5 = algebraMap F L (algebraMap A F h) := by
    have : tL ^ 5 - algebraMap F L (algebraMap A F h) = 0 := by
      have h0 := AdjoinRoot.eval₂_root pF
      simp only [pF, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
      exact h0
    exact sub_eq_zero.mp this
  let σ : Fin 5 → (L →ₐ[F] L) := fun m =>
    AdjoinRoot.liftAlgHom pF (Algebra.ofId F L) (algebraMap F L (ζF ^ m.1) * tL) (by
      have hζm : (ζF ^ m.1) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζF5, one_pow]
      simp only [pF, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        mul_pow, ← map_pow, hζm, map_one, one_mul, htL5]
      exact sub_self _)
  have hσt : ∀ m : Fin 5, σ m tL = algebraMap F L (ζF ^ m.1) * tL := fun m =>
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hα_sum : α = ∑ j : Fin 5,
      algebraMap F L (pbF.basis.repr α (j.cast hdegF.symm)) * tL ^ j.1 := by
    conv_lhs => rw [← pbF.basis.sum_repr α]
    refine Fintype.sum_equiv (finCongr hdegF) _ _ fun i => ?_
    simp only [pbF, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def, tL,
      finCongr_apply, Fin.val_cast]; rfl
  have hcoeff_in : ∀ j : Fin 5,
      ∃ a : A, pbF.basis.repr α (j.cast hdegF.symm) = algebraMap A F a := by
    intro j
    let cj : F := pbF.basis.repr α (j.cast hdegF.symm)
    have hσ_int : ∀ m : Fin 5, IsIntegral A (σ m α) := fun m => by
      rcases hαA with ⟨q, hqm, hq⟩
      refine ⟨q, hqm, ?_⟩
      have : σ m (Polynomial.eval₂ (algebraMap A L) α q) =
          Polynomial.eval₂ (algebraMap A L) (σ m α) q := by
        have hcomp : (σ m).toRingHom.comp (algebraMap A L) = algebraMap A L := by
          ext a
          change σ m (algebraMap F L (algebraMap A F a)) = algebraMap F L (algebraMap A F a)
          exact (σ m).commutes (algebraMap A F a)
        change (σ m).toRingHom (Polynomial.eval₂ (algebraMap A L) α q) =
          Polynomial.eval₂ (algebraMap A L) ((σ m).toRingHom α) q
        rw [Polynomial.hom_eval₂, hcomp]
      rw [← this, hq, map_zero]
    let w : Fin 5 → k := fun m => ζ ^ ((5 - j.1 % 5) * m.1)
    let β : L := ∑ m : Fin 5, algebraMap A L (algebraMap k A (w m)) * σ m α
    have hβ_int : IsIntegral A β :=
      IsIntegral.sum _ fun m _ => isIntegral_algebraMap.mul (hσ_int m)
    have hβ_eq : β = algebraMap A L (algebraMap k A (5 : k)) * (algebraMap F L cj * tL ^ j.1) := by
      simp only [β]
      conv_lhs => arg 2; ext m; rw [hα_sum, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin 5,
          (∑ m : Fin 5, algebraMap A L (algebraMap k A (w m)) *
            σ m (algebraMap F L (pbF.basis.repr α (l.cast hdegF.symm)) * tL ^ l.1)) =
          if l = j then algebraMap A L (algebraMap k A (5 : k)) *
            (algebraMap F L cj * tL ^ j.1) else 0 := by
        intro l
        have h1 : ∀ m : Fin 5,
            algebraMap A L (algebraMap k A (w m)) *
              σ m (algebraMap F L (pbF.basis.repr α (l.cast hdegF.symm)) * tL ^ l.1) =
            algebraMap A L (algebraMap k A ((ζ ^ (5 - j.1 % 5 + l.1)) ^ m.1)) *
              (algebraMap F L (pbF.basis.repr α (l.cast hdegF.symm)) * tL ^ l.1) := by
          intro m
          rw [map_mul, (σ m).commutes, map_pow (σ m) tL, hσt m, mul_pow, ← map_pow]
          have hk : algebraMap A L (algebraMap k A (w m)) =
              algebraMap F L (algebraMap k F (w m)) := rfl
          have hk' : algebraMap A L (algebraMap k A ((ζ ^ (5 - j.1 % 5 + l.1)) ^ m.1)) =
              algebraMap F L (algebraMap k F ((ζ ^ (5 - j.1 % 5 + l.1)) ^ m.1)) := rfl
          rw [hk, hk']
          have hpow : w m * ζ ^ (m.1 * l.1) = (ζ ^ (5 - j.1 % 5 + l.1)) ^ m.1 := by
            simp only [w, ← pow_mul, ← pow_add]; congr 1; ring
          have hz : algebraMap k F (w m) * (ζF ^ m.1) ^ l.1 =
              algebraMap k F ((ζ ^ (5 - j.1 % 5 + l.1)) ^ m.1) := by
            simp only [ζF, ← map_pow, ← pow_mul, ← map_mul, hpow]
          rw [← hz, map_mul]; ring
        simp_rw [h1, ← Finset.sum_mul, ← map_sum,
          sum_prim_fifth_root hζ5 hζ1 (5 - j.1 % 5 + l.1)]
        have hdvd : (5 ∣ 5 - j.1 % 5 + l.1) ↔ l = j := by
          have hj5 := j.2; have hl5 := l.2
          rw [Fin.ext_iff]; omega
        by_cases hlj : l = j
        · subst hlj; simp [hdvd, cj]
        · simp [hdvd.not.mpr hlj, hlj]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h5ne : (5 : k) ≠ 0 := by norm_num
    have hterm_int : IsIntegral A (algebraMap F L cj * tL ^ j.1) := by
      have := isIntegral_algebraMap (x := algebraMap k A (5 : k)⁻¹) |>.mul hβ_int
      rwa [hβ_eq, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ h5ne,
        map_one, map_one, one_mul] at this
    have hpow_int : IsIntegral A (algebraMap F L (cj ^ 5 * (algebraMap A F h) ^ j.1)) := by
      have := hterm_int.pow 5
      have h1 : (algebraMap F L cj) ^ 5 = algebraMap F L (cj ^ 5) := (map_pow _ cj 5).symm
      have h2 : (tL ^ j.1) ^ 5 = algebraMap F L ((algebraMap A F h) ^ j.1) := by
        rw [← pow_mul, mul_comm j.1 5, pow_mul, htL5, map_pow]
      rwa [mul_pow, h1, h2, ← map_mul] at this
    have hpow_intF : IsIntegral A (cj ^ 5 * (algebraMap A F h) ^ j.1) := by
      rcases hpow_int with ⟨q, hqm, hq⟩
      refine ⟨q, hqm, (algebraMap F L).injective ?_⟩
      rw [map_zero, Polynomial.hom_eval₂]; exact hq
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff F).mp inferInstance hpow_intF
    obtain ⟨⟨p, q⟩, hcq⟩ := IsLocalization.surj (nonZeroDivisors A) cj
    have hq0 : (q : A) ≠ 0 := nonZeroDivisors.ne_zero q.2
    have heq : p ^ 5 * h ^ j.1 = a * (q : A) ^ 5 := IsFractionRing.injective A F <| by
      have h1 := congrArg (fun z => z ^ 5 * (algebraMap A F h) ^ j.1) hcq
      rw [mul_pow, mul_right_comm, ← ha] at h1
      simp only [map_mul, map_pow]
      exact h1.symm
    by_cases hp0 : p = 0
    · refine ⟨0, ?_⟩
      rw [map_zero]
      apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2)
      rw [hcq, hp0, map_zero, zero_mul]
    · have ha0 : a ≠ 0 := fun ha0 => by
        simp [ha0, hp0, hh.ne_zero] at heq
      have hdvd : (q : A) ∣ p := by
        rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hq0]
        intro π hπ
        let mp : ℕ := multiplicity π p
        let mq : ℕ := multiplicity π (q : A)
        let ma : ℕ := multiplicity π a
        let mh : ℕ := multiplicity π h
        have hmp : emultiplicity π p = mp :=
          (FiniteMultiplicity.of_prime_left hπ hp0).emultiplicity_eq_multiplicity
        have hmq : emultiplicity π (q : A) = mq :=
          (FiniteMultiplicity.of_prime_left hπ hq0).emultiplicity_eq_multiplicity
        have hma : emultiplicity π a = ma :=
          (FiniteMultiplicity.of_prime_left hπ ha0).emultiplicity_eq_multiplicity
        have hmh : emultiplicity π h = mh :=
          (FiniteMultiplicity.of_prime_left hπ hh.ne_zero).emultiplicity_eq_multiplicity
        have hmh_le : mh ≤ 1 := by
          by_contra hgt
          have h2 : (2 : ℕ∞) ≤ emultiplicity π h := by
            rw [hmh]; exact_mod_cast (show 2 ≤ mh by omega)
          obtain ⟨c, hc⟩ := pow_dvd_of_le_emultiplicity h2
          rw [sq, mul_assoc] at hc
          rcases hh.isUnit_or_isUnit hc with hu | hu
          · exact hπ.not_isUnit hu
          · exact hπ.not_isUnit (isUnit_of_mul_isUnit_left hu)
        have hm := congrArg (emultiplicity π) heq
        rw [emultiplicity_mul hπ, emultiplicity_mul hπ, emultiplicity_pow hπ,
          emultiplicity_pow hπ, emultiplicity_pow hπ, hmp, hmq, hma, hmh] at hm
        change ((5 * mp + j.1 * mh : ℕ) : ℕ∞) = ((ma + 5 * mq : ℕ) : ℕ∞) at hm
        have hnat := Nat.cast_injective (R := ℕ∞) hm
        have hj5 : j.1 < 5 := j.2
        have hjm : j.1 * mh ≤ 4 := by
          calc j.1 * mh ≤ j.1 * 1 := Nat.mul_le_mul_left _ hmh_le
            _ ≤ 4 := by omega
        rw [hmq, hmp]
        exact_mod_cast (show mq ≤ mp by omega)
      rcases hdvd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2)
      rw [hcq, hr, map_mul, mul_comm]
  choose a ha using hcoeff_in
  refine ⟨∑ j : Fin 5, algebraMap A S (a j) * (AdjoinRoot.root pA) ^ j.1, ?_⟩
  rw [hα_sum]
  change φ (∑ j : Fin 5, algebraMap A S (a j) * (AdjoinRoot.root pA) ^ j.1) = _
  have hφA : ∀ r : A, φ (algebraMap A S r) = algebraMap F L (algebraMap A F r) := fun r => by
    rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.lift_of _
  have hφr : φ (AdjoinRoot.root pA) = tL := AdjoinRoot.lift_root _
  simp only [map_sum, map_mul, map_pow, hφA, hφr, ha]

/-- A linear polynomial `C p * X - C q` over a UFD is irreducible when `p, q ≠ 0` and no prime
divides both `p` and `q`. -/
lemma irreducible_C_mul_X_sub_C {A : Type u} [CommRing A] [IsDomain A]
    {p q : A} (hp : p ≠ 0) (hcop : ∀ d : A, d ∣ p → d ∣ q → IsUnit d) :
    Irreducible (Polynomial.C p * Polynomial.X - Polynomial.C q) := by
  let L : Polynomial A := Polynomial.C p * Polynomial.X - Polynomial.C q
  have hdeg : L.natDegree = 1 := by
    have heq : L = Polynomial.C p * Polynomial.X + Polynomial.C (-q) := by
      simp [L, sub_eq_add_neg]
    rw [heq]; compute_degree!
  refine ⟨fun hu => by
    have h0 : L.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have hab' : L = a * b := hab
  have hL0 : L ≠ 0 := fun h0 => by rw [h0] at hdeg; simp at hdeg
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab' ▸ hL0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab' ▸ hL0)
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hC1 : ∀ (c : A) (P : Polynomial A), (Polynomial.C c * P).coeff 1 = c * P.coeff 1 :=
    fun c P => Polynomial.coeff_C_mul P
  have hC0 : ∀ (c : A) (P : Polynomial A), (Polynomial.C c * P).coeff 0 = c * P.coeff 0 :=
    fun c P => Polynomial.coeff_C_mul P
  have hL1 : L.coeff 1 = p := by simp [L]
  have hL0c : L.coeff 0 = -q := by simp [L]
  rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha | hb
  · left
    have haC := Polynomial.eq_C_of_natDegree_eq_zero ha
    rw [haC] at hab ⊢
    have h1 : p = a.coeff 0 * b.coeff 1 := by rw [← hL1, show L = _ from hab, hC1]
    have h0 : -q = a.coeff 0 * b.coeff 0 := by rw [← hL0c, show L = _ from hab, hC0]
    exact IsUnit.map Polynomial.C (hcop (a.coeff 0) ⟨b.coeff 1, h1⟩
      ⟨-b.coeff 0, by linear_combination -h0⟩)
  · right
    have hbC := Polynomial.eq_C_of_natDegree_eq_zero hb
    rw [hbC] at hab ⊢
    have hab' : L = Polynomial.C (b.coeff 0) * a := by rw [mul_comm]; exact hab
    have h1 : p = b.coeff 0 * a.coeff 1 := by rw [← hL1, hab', hC1]
    have h0 : -q = b.coeff 0 * a.coeff 0 := by rw [← hL0c, hab', hC0]
    exact IsUnit.map Polynomial.C (hcop (b.coeff 0) ⟨a.coeff 1, h1⟩
      ⟨-a.coeff 0, by linear_combination -h0⟩)

/-- A monic polynomial over an integral domain `A` that is irreducible over `FractionRing A` is
irreducible over `A`. -/
lemma irreducible_of_monic_of_irreducible_map {A : Type u} [CommRing A] [IsDomain A]
    {P : Polynomial A} (hP : P.Monic)
    (hirr : Irreducible (P.map (algebraMap A (FractionRing A)))) :
    Irreducible P := by
  refine ⟨fun hu => hirr.not_isUnit (hu.map (Polynomial.mapRingHom _)), fun a b hab => ?_⟩
  have hmap : P.map (algebraMap A (FractionRing A)) =
      a.map (algebraMap A (FractionRing A)) * b.map (algebraMap A (FractionRing A)) := by
    rw [hab, Polynomial.map_mul]
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hP.leadingCoeff]
  have hau : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one b.leadingCoeff hlc
  have hbu : IsUnit b.leadingCoeff := IsUnit.of_mul_eq_one_right a.leadingCoeff hlc
  rcases hirr.isUnit_or_isUnit hmap with hu | hu
  · left
    have hd : a.natDegree = 0 := by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A _)] at this
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    exact IsUnit.map Polynomial.C (by rwa [Polynomial.leadingCoeff, hd] at hau)
  · right
    have hd : b.natDegree = 0 := by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A _)] at this
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    exact IsUnit.map Polynomial.C (by rwa [Polynomial.leadingCoeff, hd] at hbu)

/-- Helper: if `h : A` belongs to a prime `P` whose localization is a DVR with uniformizer `ϖ` and
`h = u * ϖ` with `u ∉ P`, then `h` is not a 5th power in `FractionRing A`. -/
lemma not_fifth_pow_of_dvr_uniformizer {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] {ϖ u h : A} (hϖ0 : ϖ ≠ 0) (hϖP : ϖ ∈ P) (huP : u ∉ P)
    (hmax : ∀ x ∈ P, ∃ (a s : A), s ∉ P ∧ s * x = a * ϖ)
    (hh : h = u * ϖ) :
    ∀ c : FractionRing A, c ^ 5 ≠ algebraMap A (FractionRing A) h := by
  let R := Localization.AtPrime P
  have : IsDomain R :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  intro c hc
  let ϖR : R := algebraMap A R ϖ
  have hϖR0 : ϖR ≠ 0 := fun h0 =>
    hϖ0 (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
      (h0.trans (map_zero _).symm))
  have hmR : IsLocalRing.maximalIdeal R = Ideal.span {ϖR} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff R P ϖ).mpr hϖP)))
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R, Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨a, s, hsP, hsx⟩ := hmax x hx
    change algebraMap A R x ∈ Ideal.span {ϖR}
    rw [Ideal.mem_span_singleton]
    refine ⟨IsLocalization.mk' R a (⟨s, hsP⟩ : P.primeCompl), ?_⟩
    have hs0 : algebraMap A R s ≠ 0 :=
      (IsLocalization.map_units R (⟨s, hsP⟩ : P.primeCompl)).ne_zero
    apply mul_left_cancel₀ hs0
    have hmk := IsLocalization.mk'_spec' R a (⟨s, hsP⟩ : P.primeCompl)
    calc
      algebraMap A R s * algebraMap A R x = algebraMap A R (a * ϖ) := by rw [← map_mul, hsx]
      _ = algebraMap A R a * ϖR := map_mul _ _ _
      _ = algebraMap A R s * (ϖR * IsLocalization.mk' R a (⟨s, hsP⟩ : P.primeCompl)) := by
        linear_combination ϖR * hmk.symm
  have hnf : ¬ IsField R := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmR]
    intro hbot
    exact hϖR0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  have hmp : (IsLocalRing.maximalIdeal R).IsPrincipal := ⟨⟨ϖR, hmR⟩⟩
  have : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R hnf).out 4 0).mp hmp
  have hϖR_irr : Irreducible ϖR :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖR).mpr hmR
  let uR : Rˣ := (IsLocalization.map_units R (⟨u, huP⟩ : P.primeCompl)).unit
  let K := FractionRing A
  let fRK : R →+* K := IsLocalization.lift (M := P.primeCompl) (g := algebraMap A K) fun s =>
    IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (P.primeCompl_le_nonZeroDivisors s.2))
  let : Algebra R K := fRK.toAlgebra
  have : IsScalarTower A R K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  have : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R K
  obtain ⟨⟨p, q⟩, hcq⟩ := IsLocalization.surj (nonZeroDivisors R) c
  have hq0 : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have heq : p ^ 5 = ((uR : R) * ϖR ^ 1) * (q : R) ^ 5 :=
    IsFractionRing.injective R K <| by
      have h1 := congrArg (· ^ 5) hcq
      simp only [mul_pow, hc, pow_one, map_mul, map_pow] at h1 ⊢
      have huw : algebraMap R K (uR : R) * algebraMap R K ϖR = algebraMap A K h := by
        have hu' : (uR : R) = algebraMap A R u := rfl
        have hw' : ϖR = algebraMap A R ϖ := rfl
        rw [hu', hw', ← IsScalarTower.algebraMap_apply A R K u,
          ← IsScalarTower.algebraMap_apply A R K ϖ, hh, map_mul]
      rw [huw]; exact h1.symm
  have hp0 : p ≠ 0 := fun hp => by simp [hp, Units.ne_zero uR, hϖR0, hq0] at heq
  obtain ⟨ap, hap⟩ := addVal_ne_top hp0
  obtain ⟨aq, haq⟩ := addVal_ne_top hq0
  have hv := congrArg (IsDiscreteValuationRing.addVal R) heq
  rw [AddValuation.map_pow, AddValuation.map_mul, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_def' uR hϖR_irr 1, hap, haq] at hv
  change ((5 * ap : ℕ) : ℕ∞) = ((1 + 5 * aq : ℕ) : ℕ∞) at hv
  have := Nat.cast_injective (R := ℕ∞) hv
  omega

end KummerNormality

section ConcreteRings

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

abbrev P4 := MvPolynomial (Fin 4) k

noncomputable def f1Poly : P4 k :=
  MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5

noncomputable def f2Poly : P4 k :=
  MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 + MvPolynomial.X 3 ^ 5

noncomputable def ZIdeal : Ideal (P4 k) :=
  Ideal.span {f1Poly k, f2Poly k}

abbrev ZRing := P4 k ⧸ ZIdeal k

/-- Defining polynomial of the first blowup chart `W_0`: `u f_1 - f_2 = 0`, presented in
`MvPolynomial (Fin 5) k` with coordinates `(0, 1, 2, 3, 4) = (x, y, z, u, t)`. -/
noncomputable def g0Poly : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 4 ^ 5 -
    (MvPolynomial.X 3 * (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5) -
      (MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5))

/-- Defining polynomial of the second blowup chart `W_1`: `v f_2 - f_1 = 0`, presented in
`MvPolynomial (Fin 5) k` with coordinates `(0, 1, 2, 3, 4) = (x, y, t, v, z)`. -/
noncomputable def g1Poly : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 4 ^ 5 -
    (MvPolynomial.X 3 *
      (MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 +
        MvPolynomial.X 2 ^ 5) -
      (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5))

/-- Defining polynomial of the exceptional divisor model `Y = Spec(B_0[X])` in
`MvPolynomial (Fin 5) k` with coordinates `(0, 1, 2, 3, 4) = (X, y_1, z_1, u, t_1)`. -/
noncomputable def gEPoly : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 4 ^ 5 -
    (MvPolynomial.X 3 * (1 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5) -
      (1 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5))

abbrev R0Ring := MvPolynomial (Fin 5) k ⧸ Ideal.span {g0Poly k}
abbrev R1Ring := MvPolynomial (Fin 5) k ⧸ Ideal.span {g1Poly k}

/-- Auxiliary `h_E` in `Polynomial (MvPolynomial (Fin 2) k)` (variables `y_1, z_1` and `u`). -/
noncomputable def hEPoly : Polynomial (MvPolynomial (Fin 2) k) :=
  Polynomial.C (1 + MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5) * Polynomial.X -
    Polynomial.C (1 + MvPolynomial.C (2 : k) * MvPolynomial.X 0 ^ 5)

abbrev B0Ring := AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C (hEPoly k))
abbrev YRing := Polynomial (B0Ring k)

/-- For nonzero `c : k`, `-(X 0 ^ 5 + C c * X 1 ^ 5)` is not a 5th power in
`FractionRing (MvPolynomial (Fin 2) k)`. -/
lemma not_fifth_pow_binary (c : k) (hc : c ≠ 0) :
    ∀ w : FractionRing (MvPolynomial (Fin 2) k),
      w ^ 5 ≠ algebraMap _ _
        (-(MvPolynomial.X 0 ^ 5 + MvPolynomial.C c * MvPolynomial.X 1 ^ 5 :
          MvPolynomial (Fin 2) k)) := by
  obtain ⟨α, hα⟩ := exists_fifth_root (-c)
  have hα0 : α ≠ 0 := fun h0 => hc (by rw [h0] at hα; norm_num at hα; exact hα)
  let A := MvPolynomial (Fin 2) k
  let ϖ : A := MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 1
  let ev : A →ₐ[k] Polynomial k :=
    MvPolynomial.aeval ![Polynomial.C α * Polynomial.X, Polynomial.X]
  let P : Ideal A := RingHom.ker ev.toRingHom
  have hPprime : P.IsPrime := RingHom.ker_isPrime ev.toRingHom
  have : P.IsPrime := hPprime
  have hϖP : ϖ ∈ P := by
    change ev ϖ = 0
    have hCα : ev (MvPolynomial.C α) = Polynomial.C α := by rw [MvPolynomial.aeval_C]; rfl
    have hx0 : ev (MvPolynomial.X 0) = Polynomial.C α * Polynomial.X := MvPolynomial.aeval_X _ 0
    have hx1 : ev (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.aeval_X _ 1
    rw [show ϖ = MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 1 from rfl,
      map_sub, map_mul, hCα, hx0, hx1, sub_self]
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp [ϖ] at this
  let u : A := -(MvPolynomial.X 0 ^ 4 +
    MvPolynomial.X 0 ^ 3 * (MvPolynomial.C α * MvPolynomial.X 1) +
    MvPolynomial.X 0 ^ 2 * (MvPolynomial.C α * MvPolynomial.X 1) ^ 2 +
    MvPolynomial.X 0 * (MvPolynomial.C α * MvPolynomial.X 1) ^ 3 +
    (MvPolynomial.C α * MvPolynomial.X 1) ^ 4)
  have huP : u ∉ P := by
    change ev u ≠ 0
    have hev : ev u = Polynomial.C (-(5 : k) * α ^ 4) * Polynomial.X ^ 4 := by
      have hCα : ev (MvPolynomial.C α) = Polynomial.C α := by rw [MvPolynomial.aeval_C]; rfl
      have hx0 : ev (MvPolynomial.X 0) = Polynomial.C α * Polynomial.X := MvPolynomial.aeval_X _ 0
      have hx1 : ev (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.aeval_X _ 1
      have h5c : Polynomial.C (5 : k) = 5 := map_ofNat Polynomial.C 5
      simp only [u, map_neg, map_add, map_mul, map_pow, hCα, hx0, hx1, h5c]; ring
    rw [hev]
    intro h0
    have hc4 := congrArg (fun q => q.coeff 4) h0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
      Polynomial.coeff_zero] at hc4
    have h5 : (-(5 : k)) ≠ 0 := by norm_num
    exact mul_ne_zero h5 (pow_ne_zero 4 hα0) hc4
  have hker : ∀ x ∈ P, ∃ a : A, x = a * ϖ := by
    intro x hx
    -- Write x(X_0, X_1) = x((X_0 - α X_1) + α X_1, X_1)
    let sh : A →ₐ[k] Polynomial (Polynomial k) :=
      MvPolynomial.aeval ![Polynomial.X + Polynomial.C (Polynomial.C α * Polynomial.X),
        Polynomial.C Polynomial.X]
    let unsh : Polynomial (Polynomial k) →+* A :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) ϖ
    have hid : ∀ q : A, unsh (sh q) = q := fun q => by
      refine MvPolynomial.induction_on (motive := fun q => unsh (sh q) = q) q
        (fun r => by
          have : sh (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
            rw [MvPolynomial.aeval_C]; rfl
          rw [this]; simp [unsh])
        (fun p₁ p₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
        (fun p i hp => by
          rw [map_mul, map_mul, hp]; congr 1
          fin_cases i
          · dsimp only; rw [Fin.zero_eta]
            rw [show sh (MvPolynomial.X 0) = _ from MvPolynomial.aeval_X _ 0]; simp [unsh, ϖ]
          · dsimp only; rw [Fin.mk_one]
            rw [show sh (MvPolynomial.X 1) = _ from MvPolynomial.aeval_X _ 1]; simp [unsh])
    have hc0 : (sh x).coeff 0 = ev x := by
      let c0 : Polynomial (Polynomial k) →+* Polynomial k := Polynomial.constantCoeff
      change c0 (sh x) = ev x
      refine MvPolynomial.induction_on (motive := fun q => c0 (sh q) = ev q) x
        (fun r => by
          have h1 : sh (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
            rw [MvPolynomial.aeval_C]; rfl
          have h2 : ev (MvPolynomial.C r) = Polynomial.C r := by rw [MvPolynomial.aeval_C]; rfl
          rw [h1, h2]; simp [c0])
        (fun p₁ p₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
        (fun p i hp => by
          rw [map_mul, map_mul, map_mul, hp]; congr 1
          fin_cases i
          · dsimp only; rw [Fin.zero_eta]
            rw [show sh (MvPolynomial.X 0) = _ from MvPolynomial.aeval_X _ 0,
              show ev (MvPolynomial.X 0) = _ from MvPolynomial.aeval_X _ 0]; simp [c0]
          · dsimp only; rw [Fin.mk_one]
            rw [show sh (MvPolynomial.X 1) = _ from MvPolynomial.aeval_X _ 1,
              show ev (MvPolynomial.X 1) = _ from MvPolynomial.aeval_X _ 1]; simp [c0])
    have h0 : (sh x).coeff 0 = 0 := hc0.trans hx
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
    refine ⟨unsh Q, ?_⟩
    rw [← hid x, hQ, map_mul, mul_comm]
    congr 1
    simp [unsh]
  have hfac : -(MvPolynomial.X 0 ^ 5 + MvPolynomial.C c * MvPolynomial.X 1 ^ 5 : A) = u * ϖ := by
    have hcα : (MvPolynomial.C c : A) = -MvPolynomial.C α ^ 5 := by
      rw [← map_pow, hα, map_neg, neg_neg]
    rw [hcα]; simp only [u, ϖ]; ring
  exact not_fifth_pow_of_dvr_uniformizer P hϖ0 hϖP huP
    (fun x hx => let ⟨a, ha⟩ := hker x hx; ⟨a, 1, P.primeCompl.one_mem, by rw [one_mul, ha]⟩)
    hfac

/-- `X^5 - C (-(X 0^5 + C c * X 1^5))` is irreducible in `Polynomial (MvPolynomial (Fin 2) k)`
for any nonzero `c : k`. -/
lemma irreducible_fermat_three (c : k) (hc : c ≠ 0) :
    Irreducible (Polynomial.X ^ 5 +
      Polynomial.C (MvPolynomial.X 0 ^ 5 + MvPolynomial.C c * MvPolynomial.X 1 ^ 5 :
        MvPolynomial (Fin 2) k)) := by
  have heq : (Polynomial.X ^ 5 +
      Polynomial.C (MvPolynomial.X 0 ^ 5 + MvPolynomial.C c * MvPolynomial.X 1 ^ 5 :
        MvPolynomial (Fin 2) k)) =
      Polynomial.X ^ 5 -
        Polynomial.C (-(MvPolynomial.X 0 ^ 5 + MvPolynomial.C c * MvPolynomial.X 1 ^ 5)) := by
    simp [sub_eq_add_neg]
  rw [heq]
  refine irreducible_of_monic_of_irreducible_map
    (Polynomial.monic_X_pow_sub_C _ (by norm_num : (5 : ℕ) ≠ 0)) ?_
  simpa using irreducible_X_pow_five_sub_C (k := k) _ (not_fifth_pow_binary k c hc)

/-- `X^5 + C (1 + X 0^5)` is irreducible in `Polynomial (MvPolynomial (Fin 1) k)`. -/
lemma irreducible_inhomog_fermat :
    Irreducible (Polynomial.X ^ 5 +
      Polynomial.C (1 + MvPolynomial.X 0 ^ 5 : MvPolynomial (Fin 1) k)) := by
  obtain ⟨α, hα⟩ := exists_fifth_root (-1 : k)
  have hα0 : α ≠ 0 := fun h0 => by rw [h0] at hα; norm_num at hα
  let A := Polynomial k
  have hnot : ∀ w : FractionRing A,
      w ^ 5 ≠ algebraMap A _ (-(1 + Polynomial.X ^ 5 : A)) := by
    let ϖ : A := Polynomial.X - Polynomial.C α
    let P : Ideal A := Ideal.span {ϖ}
    have hϖ_irr : Irreducible ϖ := Polynomial.irreducible_X_sub_C α
    have : P.IsPrime := Ideal.span_singleton_prime hϖ_irr.ne_zero |>.mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ_irr)
    let u : A := -(Polynomial.X ^ 4 + Polynomial.X ^ 3 * Polynomial.C α +
      Polynomial.X ^ 2 * Polynomial.C α ^ 2 + Polynomial.X * Polynomial.C α ^ 3 +
      Polynomial.C α ^ 4)
    have huP : u ∉ P := by
      rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hev : Polynomial.eval α u = -(5 : k) * α ^ 4 := by
        change (Polynomial.evalRingHom α) u = -(5 : k) * α ^ 4
        simp only [u, map_neg, map_add, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [hev]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hα0)
    have hfac : -(1 + Polynomial.X ^ 5 : A) = u * ϖ := by
      have h1 : (1 : A) = -Polynomial.C α ^ 5 := by rw [← map_pow, hα, map_neg, neg_neg, map_one]
      conv_lhs => rw [h1]
      simp only [u, ϖ]; ring
    refine not_fifth_pow_of_dvr_uniformizer P hϖ_irr.ne_zero (Ideal.subset_span rfl) huP ?_ hfac
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    exact ⟨a, 1, P.primeCompl.one_mem, by ring⟩
  have hirrA : Irreducible (Polynomial.X ^ 5 - Polynomial.C (-(1 + Polynomial.X ^ 5 : A))) := by
    refine irreducible_of_monic_of_irreducible_map
      (Polynomial.monic_X_pow_sub_C _ (by norm_num : (5 : ℕ) ≠ 0)) ?_
    simpa using irreducible_X_pow_five_sub_C (k := k) _ hnot
  let e : A ≃ₐ[k] MvPolynomial (Fin 1) k :=
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  have heX : e Polynomial.X = MvPolynomial.X 0 :=
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).injective (by simp [e])
  let eP : Polynomial A ≃+* Polynomial (MvPolynomial (Fin 1) k) :=
    Polynomial.mapEquiv e.toRingEquiv
  have himg : eP (Polynomial.X ^ 5 - Polynomial.C (-(1 + Polynomial.X ^ 5 : A))) =
      Polynomial.X ^ 5 + Polynomial.C (1 + MvPolynomial.X 0 ^ 5) := by
    simp [eP, Polynomial.map_pow, heX, sub_eq_add_neg]
  rw [← himg]
  exact (MulEquiv.irreducible_iff eP.toMulEquiv).mpr hirrA

/-- Canonical ring isomorphism `k[x_0, x_1, x_2][u][t] ≃+* k[X_0, X_1, X_2, X_3, X_4]`. -/
noncomputable def polyPolyMv3EquivMv5 :
    Polynomial (Polynomial (MvPolynomial (Fin 3) k)) ≃+* MvPolynomial (Fin 5) k := by
  let toQ5 : Polynomial (Polynomial (MvPolynomial (Fin 3) k)) →+* MvPolynomial (Fin 5) k :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom
        (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 3 => MvPolynomial.X (Fin.castAdd 2 i)))
        (MvPolynomial.X 3))
      (MvPolynomial.X 4)
  let v5 : Fin 5 → Polynomial (Polynomial (MvPolynomial (Fin 3) k)) :=
    ![Polynomial.C (Polynomial.C (MvPolynomial.X 0)),
      Polynomial.C (Polynomial.C (MvPolynomial.X 1)),
      Polynomial.C (Polynomial.C (MvPolynomial.X 2)),
      Polynomial.C Polynomial.X,
      Polynomial.X]
  let fromQ5 : MvPolynomial (Fin 5) k →+* Polynomial (Polynomial (MvPolynomial (Fin 3) k)) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C)) v5
  let toQ5_inner : Polynomial (MvPolynomial (Fin 3) k) →+* MvPolynomial (Fin 5) k :=
    Polynomial.eval₂RingHom
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 3 => MvPolynomial.X (Fin.castAdd 2 i)))
      (MvPolynomial.X 3)
  have htCC : ∀ M : MvPolynomial (Fin 3) k, toQ5 (Polynomial.C (Polynomial.C M)) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin 3 => MvPolynomial.X (Fin.castAdd 2 i)) M := fun M =>
    (Polynomial.eval₂_C toQ5_inner (MvPolynomial.X 4)).trans
      (Polynomial.eval₂_C _ (MvPolynomial.X 3))
  have ht3 : toQ5 (Polynomial.C Polynomial.X) = MvPolynomial.X 3 :=
    (Polynomial.eval₂_C toQ5_inner (MvPolynomial.X 4)).trans
      (Polynomial.eval₂_X _ (MvPolynomial.X 3))
  have ht4 : toQ5 Polynomial.X = MvPolynomial.X 4 := Polynomial.eval₂_X _ _
  have hcomp1 : fromQ5.comp toQ5 = RingHom.id _ := by
    refine Polynomial.ringHom_ext' ?_ (by
      change fromQ5 (toQ5 Polynomial.X) = Polynomial.X
      rw [ht4, show fromQ5 (MvPolynomial.X 4) = v5 4 from MvPolynomial.eval₂Hom_X' _ _ 4]; rfl)
    refine Polynomial.ringHom_ext' ?_ (by
      change fromQ5 (toQ5 (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
      rw [ht3, show fromQ5 (MvPolynomial.X 3) = v5 3 from MvPolynomial.eval₂Hom_X' _ _ 3]; rfl)
    refine MvPolynomial.ringHom_ext (fun r => by
      change fromQ5 (toQ5 (Polynomial.C (Polynomial.C (MvPolynomial.C r)))) =
        Polynomial.C (Polynomial.C (MvPolynomial.C r))
      rw [htCC, show (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin 3 => MvPolynomial.X (Fin.castAdd 2 i))) (MvPolynomial.C r) =
        MvPolynomial.C r from MvPolynomial.eval₂_C _ _ r]
      exact MvPolynomial.eval₂_C _ _ r) fun i => by
      change fromQ5 (toQ5 (Polynomial.C (Polynomial.C (MvPolynomial.X i)))) =
        Polynomial.C (Polynomial.C (MvPolynomial.X i))
      rw [htCC, MvPolynomial.eval₂Hom_X',
        show fromQ5 (MvPolynomial.X (Fin.castAdd 2 i)) = v5 (Fin.castAdd 2 i) from
          MvPolynomial.eval₂Hom_X' _ _ _]
      fin_cases i <;> rfl
  have hcomp2 : toQ5.comp fromQ5 = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => by
      change toQ5 (fromQ5 (MvPolynomial.C r)) = MvPolynomial.C r
      rw [show fromQ5 (MvPolynomial.C r) = Polynomial.C (Polynomial.C (MvPolynomial.C r)) from
        MvPolynomial.eval₂_C _ _ r, htCC]
      exact MvPolynomial.eval₂_C _ _ r) fun i => by
      change toQ5 (fromQ5 (MvPolynomial.X i)) = MvPolynomial.X i
      rw [show fromQ5 (MvPolynomial.X i) = v5 i from MvPolynomial.eval₂Hom_X' _ _ i]
      fin_cases i
      · exact (htCC _).trans (MvPolynomial.eval₂Hom_X' _ _ 0)
      · exact (htCC _).trans (MvPolynomial.eval₂Hom_X' _ _ 1)
      · exact (htCC _).trans (MvPolynomial.eval₂Hom_X' _ _ 2)
      · exact ht3
      · exact ht4
  exact
    { toFun := toQ5
      invFun := fromQ5
      left_inv := fun P => congrFun (congrArg DFunLike.coe hcomp1) P
      right_inv := fun P => congrFun (congrArg DFunLike.coe hcomp2) P
      map_mul' := map_mul toQ5
      map_add' := map_add toQ5 }

/-- `R0Ring k`, `R1Ring k`, and `B0Ring k` are integrally closed domains (and `YRing k` too). -/
lemma isDomain_and_normal_charts :
    (IsDomain (R0Ring k) ∧ IsIntegrallyClosed (R0Ring k)) ∧
    (IsDomain (R1Ring k) ∧ IsIntegrallyClosed (R1Ring k)) ∧
    (IsDomain (B0Ring k) ∧ IsIntegrallyClosed (B0Ring k)) := by
  let e23 : Polynomial (MvPolynomial (Fin 2) k) ≃ₐ[k] MvPolynomial (Fin 3) k :=
    (MvPolynomial.finSuccEquiv k 2).symm.trans
      (MvPolynomial.renameEquiv k (finRotate 3).symm)
  let ePoly5 : Polynomial (Polynomial (MvPolynomial (Fin 3) k)) ≃+* MvPolynomial (Fin 5) k :=
    polyPolyMv3EquivMv5 k
  have hePoly5_X : ePoly5 Polynomial.X = MvPolynomial.X 4 := Polynomial.eval₂_X _ _
  have hePoly5_CX : ePoly5 (Polynomial.C Polynomial.X) = MvPolynomial.X 3 :=
    (Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_X _ _)
  have hePoly5_CCX : ∀ i : Fin 3, ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.X i))) =
      MvPolynomial.X (Fin.castAdd 2 i) := fun i =>
    ((Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_C _ _)).trans
      (MvPolynomial.eval₂Hom_X' _ _ i)
  have hePoly5_CCC : ∀ r : k, ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.C r))) =
      MvPolynomial.C r := fun r =>
    ((Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_C _ _)).trans
      (MvPolynomial.eval₂_C _ _ r)
  have he23_X : ∀ i : Fin 2, e23 (Polynomial.C (MvPolynomial.X i)) =
      MvPolynomial.X i.castSucc := fun i => by
    have hc : (MvPolynomial.finSuccEquiv k 2).symm (Polynomial.C (MvPolynomial.X i)) =
        MvPolynomial.X i.succ :=
      (MvPolynomial.finSuccEquiv k 2).injective (by simp [MvPolynomial.finSuccEquiv_X_succ])
    simp only [e23, AlgEquiv.trans_apply, hc, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X]
    refine congrArg MvPolynomial.X ((finRotate 3).injective ?_)
    rw [Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  have he23_t : e23 Polynomial.X = MvPolynomial.X 2 := by
    simp only [e23, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
    have h0 : (MvPolynomial.finSuccEquiv k 2).symm Polynomial.X = MvPolynomial.X 0 :=
      (MvPolynomial.finSuccEquiv k 2).injective (by simp [MvPolynomial.finSuccEquiv_X_zero])
    rw [h0, MvPolynomial.rename_X]
    refine congrArg MvPolynomial.X ((finRotate 3).injective ?_)
    rw [Equiv.apply_symm_apply]; rfl
  have he23_C : ∀ r : k, e23 (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r :=
    fun r => e23.commutes r
  -- 1. h0 = C p0 * X - C q0 in Polynomial (MvPolynomial (Fin 3) k)
  have hR0 : IsDomain (R0Ring k) ∧ IsIntegrallyClosed (R0Ring k) := by
    let p0P : Polynomial (MvPolynomial (Fin 2) k) :=
      Polynomial.X ^ 5 + Polynomial.C (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5)
    let q0P : Polynomial (MvPolynomial (Fin 2) k) :=
      Polynomial.C (MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5)
    have hp0_irr : Irreducible p0P := by
      simpa [p0P] using irreducible_fermat_three k 1 one_ne_zero
    have hq0_ne : q0P ≠ 0 := by
      intro h0
      have := congrArg (fun Q => MvPolynomial.eval ![1, 0] (Q.coeff 0)) h0
      have hq : q0P.coeff 0 =
          MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 :=
        Polynomial.coeff_C_zero
      rw [hq, Polynomial.coeff_zero, map_zero] at this
      exact one_ne_zero (by
        simpa only [map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
          zero_pow (by norm_num : 5 ≠ 0), mul_zero, add_zero] using this)
    have hp0_ndvd : ¬ (p0P ∣ q0P) := by
      intro hd
      have hle := Polynomial.natDegree_le_of_dvd hd hq0_ne
      have hd1 : p0P.natDegree = 5 := by
        have heq : p0P = Polynomial.X ^ 5 - Polynomial.C (-(MvPolynomial.X 0 ^ 5 +
          MvPolynomial.X 1 ^ 5 : MvPolynomial (Fin 2) k)) := by
          simp [p0P, map_neg, sub_eq_add_neg]
        rw [heq]
        exact Polynomial.natDegree_X_pow_sub_C (n := 5) (r := -(MvPolynomial.X 0 ^ 5 +
          MvPolynomial.X 1 ^ 5 : MvPolynomial (Fin 2) k))
      have hd2 : q0P.natDegree = 0 := Polynomial.natDegree_C _
      omega
    let p0 : MvPolynomial (Fin 3) k := e23 p0P
    let q0 : MvPolynomial (Fin 3) k := e23 q0P
    have hp0_irr' : Irreducible p0 := (MulEquiv.irreducible_iff e23.toMulEquiv).mpr hp0_irr
    have hh0_irr : Irreducible (Polynomial.C p0 * Polynomial.X - Polynomial.C q0) := by
      refine irreducible_C_mul_X_sub_C hp0_irr'.ne_zero fun d hdp hdq => ?_
      rcases hp0_irr'.isUnit_or_isUnit (Exists.choose_spec hdp) with hu | hu
      · exact hu
      · exfalso; apply hp0_ndvd
        have hpd : p0 ∣ d := by
          have hc := Exists.choose_spec hdp
          refine ⟨↑hu.unit⁻¹, ?_⟩
          calc _ = _ * (Exists.choose hdp * ↑hu.unit⁻¹) := by rw [hu.mul_val_inv, mul_one]
            _ = _ := by rw [← mul_assoc, ← hc]
        have hpq : p0 ∣ q0 := hpd.trans hdq
        rcases hpq with ⟨c, hc⟩
        exact ⟨e23.symm c, e23.injective (by simp [map_mul, p0, q0, hc])⟩
    let h0 := Polynomial.C p0 * Polynomial.X - Polynomial.C q0
    obtain ⟨hdom, hic⟩ := isDomain_and_integrallyClosed_kummer_five (k := k) hh0_irr
    -- AlgEquiv between AdjoinRoot (X^5 - C h0) and R0Ring k
    have hgen : ePoly5 (Polynomial.X ^ 5 - Polynomial.C h0) = g0Poly k := by
      have hp0' : p0 = MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5 := by
        have hx0 : e23 (Polynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0 := he23_X 0
        have hx1 : e23 (Polynomial.C (MvPolynomial.X 1)) = MvPolynomial.X 1 := he23_X 1
        simp only [p0, p0P, map_add, map_pow,
          he23_t, hx0, hx1]; ring
      have hq0' : q0 = MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 := by
        have hx0 : e23 (Polynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0 := he23_X 0
        have hx1 : e23 (Polynomial.C (MvPolynomial.X 1)) = MvPolynomial.X 1 := he23_X 1
        simp only [q0, q0P,
          map_add, map_mul, map_pow, hx0, hx1, he23_C]
      have hcc0 : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.X 0))) = MvPolynomial.X 0 :=
        hePoly5_CCX 0
      have hcc1 : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.X 1))) = MvPolynomial.X 1 :=
        hePoly5_CCX 1
      have hcc2 : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.X 2))) = MvPolynomial.X 2 :=
        hePoly5_CCX 2
      have hccC : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.C (2 : k)))) =
          MvPolynomial.C (2 : k) := hePoly5_CCC 2
      have hCp : ePoly5 (Polynomial.C (Polynomial.C p0)) =
          MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5 := by
        rw [hp0']
        simp only [map_add, map_pow, hcc0, hcc1, hcc2]
      have hCq : ePoly5 (Polynomial.C (Polynomial.C q0)) =
          MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 := by
        rw [hq0']
        simp only [map_add, map_mul,
          map_pow, hcc0, hcc1, hccC]
      have hCh : ePoly5 (Polynomial.C h0) =
          ePoly5 (Polynomial.C (Polynomial.C p0)) * ePoly5 (Polynomial.C Polynomial.X) -
            ePoly5 (Polynomial.C (Polynomial.C q0)) := by
        dsimp only [h0]; rw [Polynomial.C_sub, Polynomial.C_mul]
        exact (map_sub ePoly5 _ _).trans (congrArg (· - _) (map_mul ePoly5 _ _))
      refine (map_sub ePoly5 _ _).trans ?_
      rw [map_pow ePoly5, hePoly5_X, hCh, hCp, hCq, hePoly5_CX, g0Poly]; ring
    let eQuot : AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h0) ≃+* R0Ring k :=
      Ideal.quotientEquiv _ _ ePoly5 (by rw [← hgen, Ideal.map_span, Set.image_singleton]; rfl)
    have : IsDomain (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h0)) := hdom
    have : IsIntegrallyClosed (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h0)) := hic
    have hdom0 : IsDomain (R0Ring k) := eQuot.symm.toMulEquiv.isDomain _
    exact ⟨hdom0, isIntegrallyClosed_of_ringEquiv eQuot⟩
  -- 2. h1 = C p1 * X - C q1 in Polynomial (MvPolynomial (Fin 3) k)
  have hR1 : IsDomain (R1Ring k) ∧ IsIntegrallyClosed (R1Ring k) := by
    let p1P : Polynomial (MvPolynomial (Fin 2) k) :=
      Polynomial.X ^ 5 +
        Polynomial.C (MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5)
    let q1P : Polynomial (MvPolynomial (Fin 2) k) :=
      Polynomial.C (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5)
    have hp1_irr : Irreducible p1P := irreducible_fermat_three k 2 (by norm_num)
    have hq1_ne : q1P ≠ 0 := fun h0 => by
      have := congrArg (fun Q => MvPolynomial.eval ![1, 0] (Q.coeff 0)) h0
      have hq : q1P.coeff 0 = MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 :=
        Polynomial.coeff_C_zero
      rw [hq, Polynomial.coeff_zero, map_zero] at this
      exact one_ne_zero (by
        simpa only [map_add, map_pow, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
          zero_pow (by norm_num : 5 ≠ 0), add_zero] using this)
    have hp1_ndvd : ¬ (p1P ∣ q1P) := fun hd => by
      have hle := Polynomial.natDegree_le_of_dvd hd hq1_ne
      have hd1 : p1P.natDegree = 5 := by
        have heq : p1P = Polynomial.X ^ 5 - Polynomial.C (-(MvPolynomial.X 0 ^ 5 +
          MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 : MvPolynomial (Fin 2) k)) := by
          simp [p1P, map_neg, sub_eq_add_neg]
        rw [heq]
        exact Polynomial.natDegree_X_pow_sub_C (n := 5) (r := -(MvPolynomial.X 0 ^ 5 +
          MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 : MvPolynomial (Fin 2) k))
      have hd2 : q1P.natDegree = 0 := Polynomial.natDegree_C _
      omega
    let p1 : MvPolynomial (Fin 3) k := e23 p1P
    let q1 : MvPolynomial (Fin 3) k := e23 q1P
    have hp1_irr' : Irreducible p1 := (MulEquiv.irreducible_iff e23.toMulEquiv).mpr hp1_irr
    let h1 := Polynomial.C p1 * Polynomial.X - Polynomial.C q1
    have hh1_irr : Irreducible h1 := by
      refine irreducible_C_mul_X_sub_C hp1_irr'.ne_zero fun d hdp hdq => ?_
      rcases hp1_irr'.isUnit_or_isUnit (Exists.choose_spec hdp) with hu | hu
      · exact hu
      · exfalso; apply hp1_ndvd
        have hpd : p1 ∣ d := by
          have hc := Exists.choose_spec hdp
          refine ⟨↑hu.unit⁻¹, ?_⟩
          calc _ = _ * (Exists.choose hdp * ↑hu.unit⁻¹) := by rw [hu.mul_val_inv, mul_one]
            _ = _ := by rw [← mul_assoc, ← hc]
        rcases hpd.trans hdq with ⟨c, hc⟩
        exact ⟨e23.symm c, e23.injective (by simp [map_mul, p1, q1, hc])⟩
    obtain ⟨hdom, hic⟩ := isDomain_and_integrallyClosed_kummer_five (k := k) hh1_irr
    have hgen : ePoly5 (Polynomial.X ^ 5 - Polynomial.C h1) = g1Poly k := by
      have hp1' : p1 = MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 +
          MvPolynomial.X 2 ^ 5 := by
        have hx0 : e23 (Polynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0 := he23_X 0
        have hx1 : e23 (Polynomial.C (MvPolynomial.X 1)) = MvPolynomial.X 1 := he23_X 1
        simp only [p1, p1P,
          map_add, map_mul, map_pow, he23_t, hx0, hx1, he23_C]; ring
      have hq1' : q1 = MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 := by
        have hx0 : e23 (Polynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0 := he23_X 0
        have hx1 : e23 (Polynomial.C (MvPolynomial.X 1)) = MvPolynomial.X 1 := he23_X 1
        simp only [q1, q1P, map_add, map_pow, hx0, hx1]
      have hcc0 : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.X 0))) = MvPolynomial.X 0 :=
        hePoly5_CCX 0
      have hcc1 : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.X 1))) = MvPolynomial.X 1 :=
        hePoly5_CCX 1
      have hcc2 : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.X 2))) = MvPolynomial.X 2 :=
        hePoly5_CCX 2
      have hccC : ePoly5 (Polynomial.C (Polynomial.C (MvPolynomial.C (2 : k)))) =
          MvPolynomial.C (2 : k) := hePoly5_CCC 2
      have hCp : ePoly5 (Polynomial.C (Polynomial.C p1)) =
          MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 +
            MvPolynomial.X 2 ^ 5 := by
        rw [hp1']
        simp only [map_add, map_mul,
          map_pow, hcc0, hcc1, hcc2, hccC]
      have hCq : ePoly5 (Polynomial.C (Polynomial.C q1)) =
          MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 := by
        rw [hq1']
        simp only [map_add, map_pow, hcc0, hcc1]
      have hCh : ePoly5 (Polynomial.C h1) =
          ePoly5 (Polynomial.C (Polynomial.C p1)) * ePoly5 (Polynomial.C Polynomial.X) -
            ePoly5 (Polynomial.C (Polynomial.C q1)) := by
        dsimp only [h1]; rw [Polynomial.C_sub, Polynomial.C_mul]
        exact (map_sub ePoly5 _ _).trans (congrArg (· - _) (map_mul ePoly5 _ _))
      refine (map_sub ePoly5 _ _).trans ?_
      rw [map_pow ePoly5, hePoly5_X, hCh, hCp, hCq, hePoly5_CX, g1Poly]; ring
    let eQuot : AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h1) ≃+* R1Ring k :=
      Ideal.quotientEquiv _ _ ePoly5 (by rw [← hgen, Ideal.map_span, Set.image_singleton]; rfl)
    have : IsDomain (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h1)) := hdom
    have : IsIntegrallyClosed (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C h1)) := hic
    have hdom1 : IsDomain (R1Ring k) := eQuot.symm.toMulEquiv.isDomain _
    exact ⟨hdom1, isIntegrallyClosed_of_ringEquiv eQuot⟩
  -- 3. hEPoly in Polynomial (MvPolynomial (Fin 2) k)
  have hB0 : IsDomain (B0Ring k) ∧ IsIntegrallyClosed (B0Ring k) := by
    let e12 : Polynomial (MvPolynomial (Fin 1) k) ≃+* MvPolynomial (Fin 2) k :=
      { toFun := Polynomial.eval₂RingHom
          (MvPolynomial.rename (Fin.castSucc : Fin 1 → Fin 2)).toRingHom (MvPolynomial.X 1)
        invFun := MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
          ![Polynomial.C (MvPolynomial.X 0), Polynomial.X]
        left_inv := fun P => by
          induction P using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add, ha, hb]
          | monomial n a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
              map_mul, map_pow, MvPolynomial.eval₂Hom_X']
            change _ * Polynomial.X ^ n = Polynomial.C a * Polynomial.X ^ n
            congr 1
            induction a using MvPolynomial.induction_on with
            | C r => simp
            | add p q hp hq => simp only [map_add, hp, hq]
            | mul_X p i hp => simp only [map_mul, hp]; congr 1; fin_cases i; simp
        right_inv := fun P => by
          induction P using MvPolynomial.induction_on with
          | C r => simp
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p i hp => simp only [map_mul, hp]; congr 1; fin_cases i <;> simp
        map_mul' := map_mul _
        map_add' := map_add _ }
    let pEP : Polynomial (MvPolynomial (Fin 1) k) :=
      Polynomial.X ^ 5 + Polynomial.C (1 + MvPolynomial.X 0 ^ 5)
    let qEP : Polynomial (MvPolynomial (Fin 1) k) :=
      Polynomial.C (1 + MvPolynomial.C (2 : k) * MvPolynomial.X 0 ^ 5)
    have hpE_irr : Irreducible pEP := irreducible_inhomog_fermat k
    have hqE_ne : qEP ≠ 0 := fun h0 => by
      have := congrArg (fun Q => MvPolynomial.eval ![0] (Q.coeff 0)) h0
      have hq : qEP.coeff 0 = 1 + MvPolynomial.C (2 : k) * MvPolynomial.X 0 ^ 5 :=
        Polynomial.coeff_C_zero
      rw [hq, Polynomial.coeff_zero, map_zero] at this
      exact one_ne_zero (by
        simpa only [map_add, map_mul, map_pow, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Matrix.cons_val_zero, zero_pow (by norm_num : 5 ≠ 0), mul_zero, add_zero] using this)
    have hpE_ndvd : ¬ (pEP ∣ qEP) := fun hd => by
      have hle := Polynomial.natDegree_le_of_dvd hd hqE_ne
      have hd1 : pEP.natDegree = 5 := by
        have heq : pEP = Polynomial.X ^ 5 - Polynomial.C (-(1 +
          MvPolynomial.X 0 ^ 5 : MvPolynomial (Fin 1) k)) := by
          simp [pEP, map_neg, sub_eq_add_neg]
        rw [heq]
        exact Polynomial.natDegree_X_pow_sub_C (n := 5) (r := -(1 +
          MvPolynomial.X 0 ^ 5 : MvPolynomial (Fin 1) k))
      have hd2 : qEP.natDegree = 0 := Polynomial.natDegree_C _
      omega
    have he12_X : e12 Polynomial.X = MvPolynomial.X 1 := Polynomial.eval₂_X _ _
    have he12_CX : e12 (Polynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0 :=
      (Polynomial.eval₂_C _ _).trans (MvPolynomial.rename_X Fin.castSucc 0)
    have he12_CC : ∀ r : k, e12 (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r :=
      fun r => (Polynomial.eval₂_C _ _).trans (MvPolynomial.rename_C Fin.castSucc r)
    have hpE_img : e12 pEP = 1 + MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 := by
      simp only [pEP, map_add, map_pow, map_one, he12_X, he12_CX]; ring
    have hqE_img : e12 qEP = 1 + MvPolynomial.C (2 : k) * MvPolynomial.X 0 ^ 5 := by
      simp only [qEP, map_add, map_mul, map_pow, map_one, he12_CX, he12_CC]
    have hpE_irr' : Irreducible (1 + MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 :
        MvPolynomial (Fin 2) k) := by
      rw [← hpE_img]; exact (MulEquiv.irreducible_iff e12.toMulEquiv).mpr hpE_irr
    have hhE_irr : Irreducible (hEPoly k) := by
      refine irreducible_C_mul_X_sub_C hpE_irr'.ne_zero fun d hdp hdq => ?_
      rcases hdp with ⟨c, hc⟩
      rcases hpE_irr'.isUnit_or_isUnit hc with hu | hu
      · exact hu
      · exfalso; apply hpE_ndvd
        have hpd : e12 pEP ∣ d := by
          rw [hpE_img]
          exact ⟨↑hu.unit⁻¹, by
            have hcu : (↑hu.unit⁻¹ : MvPolynomial (Fin 2) k) * c = 1 := hu.unit.inv_val
            apply mul_right_cancel₀ hu.ne_zero
            rw [mul_assoc, hcu, mul_one, ← hc]⟩
        rw [← hqE_img] at hdq
        rcases hpd.trans hdq with ⟨c, hc⟩
        exact ⟨e12.symm c, e12.injective (by simp [map_mul, hc])⟩
    exact isDomain_and_integrallyClosed_kummer_five (k := k) hhE_irr
  exact ⟨hR0, hR1, hB0⟩

instance instIsDomainR0 : IsDomain (R0Ring k) := (isDomain_and_normal_charts k).1.1
instance instIsIntegrallyClosedR0 : IsIntegrallyClosed (R0Ring k) :=
  (isDomain_and_normal_charts k).1.2
instance instIsDomainR1 : IsDomain (R1Ring k) := (isDomain_and_normal_charts k).2.1.1
instance instIsIntegrallyClosedR1 : IsIntegrallyClosed (R1Ring k) :=
  (isDomain_and_normal_charts k).2.1.2
instance instIsDomainB0 : IsDomain (B0Ring k) := (isDomain_and_normal_charts k).2.2.1
instance instIsIntegrallyClosedB0 : IsIntegrallyClosed (B0Ring k) :=
  (isDomain_and_normal_charts k).2.2.2
instance instIsDomainY : IsDomain (YRing k) := inferInstance
instance instIsIntegrallyClosedY : IsIntegrallyClosed (YRing k) := inferInstance

/-- `ZRing k = k[x,y,z,t] ⧸ (x^5+y^5+z^5, x^5+2y^5+t^5)` is an integral domain. -/
instance instIsDomainZ : IsDomain (ZRing k) := by
  let A2 := MvPolynomial (Fin 2) k
  let hD : A2 := -(MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5)
  let D := AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C hD)
  have : IsDomain D := isDomain_kummer_five (k := k) hD (by
    simpa [hD] using not_fifth_pow_binary k 1 one_ne_zero)
  have : IsNoetherianRing D := Ideal.Quotient.isNoetherianRing _
  let xD : D := AdjoinRoot.of _ (MvPolynomial.X 0)
  let yD : D := AdjoinRoot.of _ (MvPolynomial.X 1)
  let zD : D := AdjoinRoot.root _
  have hzD5 : zD ^ 5 = -(xD ^ 5 + yD ^ 5) := by
    have : zD ^ 5 - AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C hD) hD = 0 := by
      have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 5 - Polynomial.C hD)
      rwa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    simpa [hD, xD, yD, map_neg, map_add, map_pow] using sub_eq_zero.mp this
  obtain ⟨β, hβ⟩ := exists_fifth_root (-2 : k)
  have hβ0 : β ≠ 0 := fun h0 => by rw [h0] at hβ; norm_num at hβ
  -- Smooth height-1 prime P = ker(x ↦ β Y, y ↦ Y, z ↦ Y) of D
  let ev2 : A2 →+* Polynomial k :=
    (MvPolynomial.aeval ![Polynomial.C β * Polynomial.X, Polynomial.X]).toRingHom
  let evD : D →+* Polynomial k := AdjoinRoot.lift ev2 Polynomial.X (by
    have hCβ : (Polynomial.C β : Polynomial k) ^ 5 = Polynomial.C (-2 : k) := by
      rw [← map_pow, hβ]
    have hx0 : ev2 (MvPolynomial.X 0) = Polynomial.C β * Polynomial.X := MvPolynomial.aeval_X _ 0
    have hx1 : ev2 (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.aeval_X _ 1
    have hC2 : Polynomial.C (-2 : k) = (-2 : Polynomial k) := by rw [map_neg, map_ofNat]
    have hev : ev2 hD = -(Polynomial.C β ^ 5 * Polynomial.X ^ 5 + Polynomial.X ^ 5) := by
      simp only [hD, map_neg, map_add, map_pow, hx0, hx1, mul_pow]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hev, hCβ, hC2]
    ring)
  let P : Ideal D := RingHom.ker evD
  have : P.IsPrime := RingHom.ker_isPrime evD
  let ϖ : D := xD - algebraMap k D β * yD
  have hϖ0 : ϖ ≠ 0 := by
    let pbD := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C hD (by norm_num : (5 : ℕ) ≠ 0))
    intro h0
    let f0 : A2 := MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 1
    have hβD : algebraMap k D β = AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C hD)
        (MvPolynomial.C β) := rfl
    have hmap : AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C hD) f0 = 0 := by
      simpa only [f0, ϖ, xD, yD, hβD, map_sub, map_mul] using h0
    have h0' : f0 = 0 := by
      have hrepr := congrArg (fun w => pbD.basis.repr w ⟨0, by
        simp [pbD]⟩) hmap
      have h1 : AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C hD) f0 =
          f0 • pbD.basis ⟨0, by simp [pbD]⟩ := by
        simp [pbD, Algebra.smul_def]
      rw [h1] at hrepr
      simpa only [map_smul, map_zero, pbD.basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.coe_zero, Pi.zero_apply] using hrepr
    have := congrArg (MvPolynomial.eval ![1, 0]) h0'
    simp [f0] at this
  have hevD_x : evD xD = Polynomial.C β * Polynomial.X :=
    (AdjoinRoot.lift_of _).trans (MvPolynomial.aeval_X _ 0)
  have hevD_y : evD yD = Polynomial.X :=
    (AdjoinRoot.lift_of _).trans (MvPolynomial.aeval_X _ 1)
  have hevD_z : evD zD = Polynomial.X := AdjoinRoot.lift_root _
  have hevD_k : ∀ r : k, evD (algebraMap k D r) = Polynomial.C r := fun r => by
    have h1 : evD (AdjoinRoot.of _ (MvPolynomial.C r)) = ev2 (MvPolynomial.C r) :=
      AdjoinRoot.lift_of _
    exact h1.trans (by change MvPolynomial.aeval _ _ = _; rw [MvPolynomial.aeval_C]; rfl)
  have hϖP : ϖ ∈ P := by
    change evD ϖ = 0
    rw [show ϖ = xD - algebraMap k D β * yD from rfl, map_sub, map_mul,
      hevD_x, hevD_y, hevD_k, sub_self]
  let qx : D := xD ^ 4 + xD ^ 3 * (algebraMap k D β * yD) +
    xD ^ 2 * (algebraMap k D β * yD) ^ 2 + xD * (algebraMap k D β * yD) ^ 3 +
    (algebraMap k D β * yD) ^ 4
  let qz : D := zD ^ 4 + zD ^ 3 * yD + zD ^ 2 * yD ^ 2 + zD * yD ^ 3 + yD ^ 4
  have hqxP : -qx ∉ P := by
    change evD (-qx) ≠ 0
    intro h0
    have hc := congrArg (fun Q => Q.coeff 4) h0
    have hev : evD (-qx) = Polynomial.C (-(5 : k) * β ^ 4) * Polynomial.X ^ 4 := by
      have h5c : Polynomial.C (5 : k) = 5 := map_ofNat Polynomial.C 5
      simp only [qx, map_neg, map_add, map_mul, map_pow, hevD_x, hevD_y, hevD_k, h5c]; ring
    rw [hev] at hc
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
      Polynomial.coeff_zero] at hc
    exact mul_ne_zero (show -(5 : k) ≠ 0 by norm_num) (pow_ne_zero 4 hβ0) hc
  have hqzP : qz ∉ P := by
    change evD qz ≠ 0
    intro h0
    have hc := congrArg (fun Q => Q.coeff 4) h0
    have hev : evD qz = Polynomial.C (5 : k) * Polynomial.X ^ 4 := by
      have h5c : Polynomial.C (5 : k) = 5 := map_ofNat Polynomial.C 5
      simp only [qz, map_add, map_mul, map_pow, hevD_z, hevD_y, h5c]; ring
    rw [hev] at hc
    simp at hc
  have hfac_x : -(xD ^ 5 + algebraMap k D (2 : k) * yD ^ 5) = (-qx) * ϖ := by
    have h2 : algebraMap k D (2 : k) = -(algebraMap k D β) ^ 5 := by
      rw [← (algebraMap k D).map_pow, hβ, (algebraMap k D).map_neg, neg_neg]
    rw [h2]; simp only [qx, ϖ]; ring
  have hfac_z : qz * (zD - yD) = (-qx) * ϖ := by
    calc
      qz * (zD - yD) = zD ^ 5 - yD ^ 5 := by simp only [qz]; ring
      _ = -(xD ^ 5 + algebraMap k D (2 : k) * yD ^ 5) := by rw [hzD5, map_ofNat]; ring
      _ = (-qx) * ϖ := hfac_x
  have hPgen : ∀ w ∈ P, ∃ (a s : D), s ∉ P ∧ s * w = a * ϖ := by
    -- Every w ∈ D is ∑ c_j(x,y) z^j = ∑ c_j(x,y)(z^j - y^j) + (∑ c_j(x,y) y^j);
    -- (z - y) divides the first part, and the second lies in P ∩ A2 = (x - β y)!
    have hA2 : ∀ p : A2, ev2 p = 0 → ∃ q : A2,
        p = q * (MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 1) := by
      intro p hp
      let sh : A2 →ₐ[k] Polynomial (Polynomial k) :=
        MvPolynomial.aeval ![Polynomial.X + Polynomial.C (Polynomial.C β * Polynomial.X),
          Polynomial.C Polynomial.X]
      let unsh : Polynomial (Polynomial k) →+* A2 :=
        Polynomial.eval₂RingHom
          (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
          (MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 1)
      have hid : ∀ q : A2, unsh (sh q) = q := fun q => by
        induction q using MvPolynomial.induction_on with
        | C r =>
          rw [MvPolynomial.aeval_C]; change unsh (Polynomial.C (Polynomial.C r)) = _; simp [unsh]
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X p₁ i hi =>
          rw [map_mul, map_mul, hi]; congr 1
          fin_cases i
          · dsimp only; rw [Fin.zero_eta]
            rw [show sh (MvPolynomial.X 0) = _ from MvPolynomial.aeval_X _ 0]; simp [unsh]
          · dsimp only; rw [Fin.mk_one]
            rw [show sh (MvPolynomial.X 1) = _ from MvPolynomial.aeval_X _ 1]; simp [unsh]
      have hc0 : (sh p).coeff 0 = ev2 p := by
        let c0 : Polynomial (Polynomial k) →+* Polynomial k := Polynomial.constantCoeff
        have : c0 (sh p) = ev2 p :=
          MvPolynomial.induction_on (motive := fun q => c0 (sh q) = ev2 q) p
            (fun r => by
              rw [MvPolynomial.aeval_C]
              change Polynomial.coeff (Polynomial.C (Polynomial.C r)) 0 =
                MvPolynomial.aeval _ (MvPolynomial.C r)
              rw [MvPolynomial.aeval_C]; simp)
            (fun p₁ p₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
            (fun p₁ i hi => by
              simp only [map_mul, hi]; congr 1
              fin_cases i
              · dsimp only; rw [Fin.zero_eta]
                rw [show sh (MvPolynomial.X 0) = _ from MvPolynomial.aeval_X _ 0,
                  show ev2 (MvPolynomial.X 0) = _ from MvPolynomial.aeval_X _ 0]; simp [c0]
              · dsimp only; rw [Fin.mk_one]
                rw [show sh (MvPolynomial.X 1) = _ from MvPolynomial.aeval_X _ 1,
                  show ev2 (MvPolynomial.X 1) = _ from MvPolynomial.aeval_X _ 1]; simp [c0])
        exact this
      obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr (hc0.trans hp)
      exact ⟨unsh Q, by rw [← hid p, hQ, map_mul, mul_comm]; simp [unsh]⟩
    intro w hw
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective w
    have hsplit : ∃ (b : D) (p : A2),
        AdjoinRoot.mk (Polynomial.X ^ 5 - Polynomial.C hD) Q =
          b * (zD - yD) + AdjoinRoot.of _ p := by
      refine Polynomial.induction_on' Q ?_ ?_
      · rintro Q₁ Q₂ ⟨b₁, p₁, h₁⟩ ⟨b₂, p₂, h₂⟩
        exact ⟨b₁ + b₂, p₁ + p₂, by rw [map_add, h₁, h₂, map_add]; ring⟩
      · intro n a
        have hzn : ∃ c : D, zD ^ n - yD ^ n = c * (zD - yD) := by
          induction n with
          | zero => exact ⟨0, by simp⟩
          | succ m ihm =>
            rcases ihm with ⟨c, hc⟩
            refine ⟨zD * c + yD ^ m, ?_⟩
            calc
              zD ^ (m + 1) - yD ^ (m + 1) = zD * (zD ^ m - yD ^ m) + yD ^ m * (zD - yD) := by ring
              _ = (zD * c + yD ^ m) * (zD - yD) := by rw [hc]; ring
        rcases hzn with ⟨c, hc⟩
        refine ⟨AdjoinRoot.of _ a * c, a * MvPolynomial.X 1 ^ n, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X, map_mul, map_pow]
        change AdjoinRoot.of _ a * zD ^ n =
          AdjoinRoot.of _ a * c * (zD - yD) + AdjoinRoot.of _ a * yD ^ n
        linear_combination AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C hD) a * hc
    rcases hsplit with ⟨b, p, hbp⟩
    have hevp : ev2 p = 0 := by
      have : evD (b * (zD - yD) + AdjoinRoot.of _ p) = 0 := hbp ▸ hw
      have hzy : evD (zD - yD) = 0 := by
        rw [map_sub, hevD_z, hevD_y, sub_self]
      have hof : evD (AdjoinRoot.of _ p) = ev2 p := AdjoinRoot.lift_of _
      rwa [map_add, map_mul, hzy, mul_zero, zero_add, hof] at this
    obtain ⟨q, hq⟩ := hA2 p hevp
    have hofp : AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C hD) p =
        AdjoinRoot.of _ q * ϖ := by
      rw [hq, map_mul]; congr 1; rw [map_sub, map_mul]; rfl
    refine ⟨b * (-qx) + qz * AdjoinRoot.of _ q, qz, hqzP, ?_⟩
    rw [hbp, hofp, mul_add]
    calc
      qz * (b * (zD - yD)) + qz * (AdjoinRoot.of _ q * ϖ)
          = b * (qz * (zD - yD)) + qz * AdjoinRoot.of _ q * ϖ := by ring
      _ = (b * -qx + qz * AdjoinRoot.of _ q) * ϖ := by rw [hfac_z]; ring
  let hZ : D := -(xD ^ 5 + algebraMap k D (2 : k) * yD ^ 5)
  have hnotZ := not_fifth_pow_of_dvr_uniformizer P hϖ0 hϖP hqxP hPgen hfac_x
  let : Algebra k D := ((AdjoinRoot.of _).comp MvPolynomial.C).toAlgebra
  have : IsDomain (AdjoinRoot (Polynomial.X ^ 5 - Polynomial.C hZ)) :=
    isDomain_kummer_five (k := k) hZ hnotZ
  -- Build RingEquiv between ZRing k and AdjoinRoot (X^5 - C hZ)
  let pZ : Polynomial D := Polynomial.X ^ 5 - Polynomial.C hZ
  let RZ : Type u := AdjoinRoot pZ
  let ofZ : D →+* RZ := AdjoinRoot.of pZ
  let tZ : RZ := AdjoinRoot.root pZ
  let toZ : P4 k →+* RZ :=
    MvPolynomial.eval₂Hom (ofZ.comp (algebraMap k D)) ![ofZ xD, ofZ yD, ofZ zD, tZ]
  have htoZ_ker : ZIdeal k ≤ RingHom.ker toZ := by
    rw [ZIdeal, Ideal.span_le]
    rintro _ (h | h) <;> rw [Set.mem_singleton_iff.mp h]
    · change toZ (f1Poly k) = 0
      have hx : toZ (MvPolynomial.X 0) = ofZ xD := MvPolynomial.eval₂Hom_X' _ _ 0
      have hy : toZ (MvPolynomial.X 1) = ofZ yD := MvPolynomial.eval₂Hom_X' _ _ 1
      have hz : toZ (MvPolynomial.X 2) = ofZ zD := MvPolynomial.eval₂Hom_X' _ _ 2
      rw [f1Poly, map_add, map_add, map_pow, map_pow, map_pow, hx, hy, hz,
        ← ofZ.map_pow, ← ofZ.map_pow, ← ofZ.map_pow, ← ofZ.map_add, ← ofZ.map_add,
        hzD5, add_neg_cancel, ofZ.map_zero]
    · change toZ (f2Poly k) = 0
      have ht5 : tZ ^ 5 = ofZ hZ := sub_eq_zero.mp (by
        have hr := AdjoinRoot.eval₂_root pZ
        rwa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr)
      have hx : toZ (MvPolynomial.X 0) = ofZ xD := MvPolynomial.eval₂Hom_X' _ _ 0
      have hy : toZ (MvPolynomial.X 1) = ofZ yD := MvPolynomial.eval₂Hom_X' _ _ 1
      have ht : toZ (MvPolynomial.X 3) = tZ := MvPolynomial.eval₂Hom_X' _ _ 3
      have h2z : toZ (MvPolynomial.C (2 : k)) = ofZ (algebraMap k D (2 : k)) :=
        MvPolynomial.eval₂_C _ _ (2 : k)
      rw [f2Poly, map_add, map_add, map_mul, map_pow, map_pow, map_pow, hx, hy, ht, h2z, ht5,
        ← ofZ.map_pow, ← ofZ.map_pow, ← ofZ.map_mul, ← ofZ.map_add, ← ofZ.map_add,
        show xD ^ 5 + algebraMap k D 2 * yD ^ 5 + hZ = 0 from add_neg_cancel _,
        ofZ.map_zero]
  let φZ : ZRing k →+* RZ := Ideal.Quotient.lift (ZIdeal k) toZ htoZ_ker
  let qZ : P4 k →+* ZRing k := Ideal.Quotient.mk (ZIdeal k)
  let fromA2 : A2 →+* ZRing k :=
    MvPolynomial.eval₂Hom (qZ.comp MvPolynomial.C) ![qZ (MvPolynomial.X 0), qZ (MvPolynomial.X 1)]
  let fromD : D →+* ZRing k := AdjoinRoot.lift fromA2 (qZ (MvPolynomial.X 2)) (by
    have hf1 : qZ (f1Poly k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hfA : fromA2 hD = -(qZ (MvPolynomial.X 0) ^ 5 + qZ (MvPolynomial.X 1) ^ 5) := by
      have h0 : fromA2 (MvPolynomial.X 0) = qZ (MvPolynomial.X 0) :=
        MvPolynomial.eval₂Hom_X' _ _ 0
      have h1 : fromA2 (MvPolynomial.X 1) = qZ (MvPolynomial.X 1) :=
        MvPolynomial.eval₂Hom_X' _ _ 1
      rw [show hD = -(MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5) from rfl,
        map_neg, map_add, map_pow, map_pow, h0, h1]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hfA]
    simp only [f1Poly, map_add, map_pow] at hf1; linear_combination hf1)
  let ψZ : RZ →+* ZRing k := AdjoinRoot.lift fromD (qZ (MvPolynomial.X 3)) (by
    have hf2 : qZ (f2Poly k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hx : fromD xD = qZ (MvPolynomial.X 0) :=
      (AdjoinRoot.lift_of _).trans (MvPolynomial.eval₂Hom_X' _ _ 0)
    have hy : fromD yD = qZ (MvPolynomial.X 1) :=
      (AdjoinRoot.lift_of _).trans (MvPolynomial.eval₂Hom_X' _ _ 1)
    have h2 : fromD (algebraMap k D (2 : k)) = 2 := by
      rw [map_ofNat, map_ofNat]
    have hfD : fromD hZ = -(qZ (MvPolynomial.X 0) ^ 5 + 2 * qZ (MvPolynomial.X 1) ^ 5) := by
      rw [show hZ = -(xD ^ 5 + algebraMap k D 2 * yD ^ 5) from rfl,
        map_neg, map_add, map_mul, map_pow, map_pow, hx, hy, h2]
    rw [show pZ = Polynomial.X ^ 5 - Polynomial.C hZ from rfl,
      Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hfD]
    have hq2 : qZ (MvPolynomial.C (2 : k)) = 2 := map_ofNat qZ 2
    simp only [f2Poly, map_add, map_mul, map_pow, map_ofNat] at hf2
    linear_combination hf2)
  have hcompZ : ψZ.comp toZ = qZ := by
    have hψ_of : ∀ d : D, ψZ (ofZ d) = fromD d := fun _ => AdjoinRoot.lift_of _
    have hfD_of : ∀ a : A2, fromD (AdjoinRoot.of _ a) = fromA2 a := fun _ => AdjoinRoot.lift_of _
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change ψZ (toZ (MvPolynomial.C r)) = qZ (MvPolynomial.C r)
      have ht : toZ (MvPolynomial.C r) = ofZ (AdjoinRoot.of _ (MvPolynomial.C r)) :=
        MvPolynomial.eval₂_C _ _ r
      rw [ht, hψ_of, hfD_of]
      exact MvPolynomial.eval₂_C _ _ r
    · change ψZ (toZ (MvPolynomial.X i)) = qZ (MvPolynomial.X i)
      have h0 : ψZ (toZ (MvPolynomial.X 0)) = qZ (MvPolynomial.X 0) :=
        (congrArg ψZ (MvPolynomial.eval₂Hom_X' _ _ 0)).trans
          ((hψ_of xD).trans ((hfD_of _).trans (MvPolynomial.eval₂Hom_X' _ _ 0)))
      have h1 : ψZ (toZ (MvPolynomial.X 1)) = qZ (MvPolynomial.X 1) :=
        (congrArg ψZ (MvPolynomial.eval₂Hom_X' _ _ 1)).trans
          ((hψ_of yD).trans ((hfD_of _).trans (MvPolynomial.eval₂Hom_X' _ _ 1)))
      have h2 : ψZ (toZ (MvPolynomial.X 2)) = qZ (MvPolynomial.X 2) :=
        (congrArg ψZ (MvPolynomial.eval₂Hom_X' _ _ 2)).trans
          ((hψ_of zD).trans (AdjoinRoot.lift_root _))
      have h3 : ψZ (toZ (MvPolynomial.X 3)) = qZ (MvPolynomial.X 3) :=
        (congrArg ψZ (MvPolynomial.eval₂Hom_X' _ _ 3)).trans (AdjoinRoot.lift_root _)
      rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  have hid : ∀ z : ZRing k, ψZ (φZ z) = z := fun z => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrFun (congrArg DFunLike.coe hcompZ) Q
  have hinj : Function.Injective φZ := fun z₁ z₂ h => by rw [← hid z₁, ← hid z₂, h]
  exact hinj.isDomain φZ

end ConcreteRings

/-! ### Section 4. `X = A^4_k` is log canonical and `Z ⊂ X` is a proper closed subvariety -/

section AffineHelpers

lemma spec_map_appTop_inv {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B)).inv :=
  (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

noncomputable instance instAlgebraSpecStalk (A : Type u) [CommRing A] (x : Spec (.of A)) :
    Algebra A ((Spec (.of A)).presheaf.stalk x) :=
  (StructureSheaf.toStalk A x).hom.toAlgebra

noncomputable instance instAlgebraSpecFuncField (A : Type u) [CommRing A] [IsDomain A] :
    have : IsIntegral (Spec (.of A)) := isIntegral_of_isAffine_of_isDomain _
    Algebra A (Spec (.of A)).functionField :=
  inferInstanceAs (Algebra (CommRingCat.of A) (Spec (CommRingCat.of A)).functionField)

lemma spec_isLocalization_stalk (A : Type u) [CommRing A] (x : Spec (.of A)) :
    haveI : x.asIdeal.IsPrime := x.isPrime
    IsLocalization.AtPrime ((Spec (.of A)).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk A x

lemma isNormalScheme_spec {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    OMA.S_mo_233482.IsNormalScheme (Spec (.of A)) := by
  intro x
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsLocalization.AtPrime ((Spec (.of A)).presheaf.stalk x) x.asIdeal :=
    spec_isLocalization_stalk A x
  have : IsDomain ((Spec (.of A)).presheaf.stalk x) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors ((Spec (.of A)).presheaf.stalk x)
      x.asIdeal.primeCompl_le_nonZeroDivisors
  exact isIntegrallyClosed_of_isLocalization (A := A) (B := (Spec (.of A)).presheaf.stalk x)
    x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors

lemma spec_toStalk_eq {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (x : Spec (.of A)) :
    OMA.S_mo_233482.toStalk k (Spec.map (CommRingCat.ofHom (algebraMap k A))) x =
      (algebraMap A ((Spec (.of A)).presheaf.stalk x)).comp (algebraMap k A) := by
  ext r
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop ≫
    (Spec (.of A)).presheaf.germ ⊤ x trivial) r = _
  rw [← Category.assoc, spec_map_appTop_inv, Category.assoc]
  rfl

lemma spec_toFunctionField_eq {k A : Type u} [CommRing k] [CommRing A] [IsDomain A]
    [Algebra k A] :
    have : IsIntegral (Spec (.of A)) := isIntegral_of_isAffine_of_isDomain _
    OMA.S_mo_233482.toFunctionField k (Spec.map (CommRingCat.ofHom (algebraMap k A))) =
      (algebraMap A (Spec (.of A)).functionField).comp (algebraMap k A) := by
  have : IsIntegral (Spec (.of A)) := isIntegral_of_isAffine_of_isDomain _
  have : Nonempty (⊤ : (Spec (.of A)).Opens) := ⟨⟨genericPoint (Spec (.of A)), trivial⟩⟩
  ext r
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop ≫
    (Spec (.of A)).germToFunctionField ⊤) r = _
  rw [← Category.assoc, spec_map_appTop_inv, Category.assoc]
  rfl

lemma locallyOfFiniteType_spec_of_finiteType {k A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] [h : Algebra.FiniteType k A] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change RingHom.FiniteType (algebraMap k A)
  rwa [RingHom.finiteType_algebraMap]

lemma essFiniteType_stalk_of_locallyOfFiniteType {k : Type u} [Field k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] (e : Y) :
    letI : Algebra k (Y.presheaf.stalk e) := (OMA.S_mo_233482.toStalk k sY e).toAlgebra
    Algebra.EssFiniteType k (Y.presheaf.stalk e) := by
  let : Algebra k (Y.presheaf.stalk e) := (OMA.S_mo_233482.toStalk k sY e).toAlgebra
  obtain ⟨V, hVaff, heV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show e ∈ (⊤ : Y.Opens) from trivial)
  have hleV : V ≤ sY ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hft : RingHom.FiniteType (sY.appLE ⊤ V hleV).hom :=
    LocallyOfFiniteType.finiteType_appLE sY (isAffineOpen_top _) hVaff hleV
  let fkV : k →+* Γ(Y, V) := ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appLE ⊤ V hleV).hom
  let : Algebra k Γ(Y, V) := fkV.toAlgebra
  have hft_kV : Algebra.FiniteType k Γ(Y, V) := by
    rw [← RingHom.finiteType_algebraMap]
    have hiso : RingHom.FiniteType (Scheme.ΓSpecIso (.of k)).inv.hom :=
      RingHom.FiniteType.of_surjective _
        ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of k)).inv).mp inferInstance).2
    exact hft.comp hiso
  have : Algebra.FiniteType k Γ(Y, V) := hft_kV
  let : Algebra Γ(Y, V) (Y.presheaf.stalk e) := (Y.presheaf.germ V e heV).hom.toAlgebra
  have : IsScalarTower k Γ(Y, V) (Y.presheaf.stalk e) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    have hcomp : sY.appLE ⊤ V hleV ≫ Y.presheaf.germ V e heV =
        sY.appTop ≫ Y.presheaf.germ ⊤ e trivial := by
      rw [Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res]; rfl
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.presheaf.germ ⊤ e trivial) r =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (sY.appLE ⊤ V hleV ≫ Y.presheaf.germ V e heV)) r
    rw [hcomp]
  let P : Ideal Γ(Y, V) := (hVaff.primeIdealOf ⟨e, heV⟩).asIdeal
  have : P.IsPrime := (hVaff.primeIdealOf ⟨e, heV⟩).isPrime
  have : IsLocalization.AtPrime (Y.presheaf.stalk e) P := hVaff.isLocalization_stalk ⟨e, heV⟩
  have : Algebra.EssFiniteType Γ(Y, V) (Y.presheaf.stalk e) :=
    Algebra.EssFiniteType.of_isLocalization (Y.presheaf.stalk e) P.primeCompl
  exact Algebra.EssFiniteType.comp k Γ(Y, V) (Y.presheaf.stalk e)

lemma isFractionRing_stalk_functionField {Y : Scheme.{u}} [IsIntegral Y] (e : Y) :
    IsFractionRing (Y.presheaf.stalk e) Y.functionField := by
  obtain ⟨V, hVaff, heV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show e ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty V := ⟨⟨e, heV⟩⟩
  have : IsDomain Γ(Y, V) :=
    (Y.germToFunctionField_injective V).isDomain (Y.germToFunctionField V).hom
  let : Algebra Γ(Y, V) (Y.presheaf.stalk e) := (Y.presheaf.germ V e heV).hom.toAlgebra
  have : IsScalarTower Γ(Y, V) (Y.presheaf.stalk e) Y.functionField :=
    functionField_isScalarTower Y V ⟨e, heV⟩
  have hfrV : IsFractionRing Γ(Y, V) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y V hVaff
  let P : Ideal Γ(Y, V) := (hVaff.primeIdealOf ⟨e, heV⟩).asIdeal
  have : P.IsPrime := (hVaff.primeIdealOf ⟨e, heV⟩).isPrime
  have : IsLocalization.AtPrime (Y.presheaf.stalk e) P := hVaff.isLocalization_stalk ⟨e, heV⟩
  have : IsDomain (Y.presheaf.stalk e) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Y.presheaf.stalk e)
      P.primeCompl_le_nonZeroDivisors
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    P.primeCompl (Y.presheaf.stalk e) Y.functionField

lemma isFractionRing_comp_algEquiv {k R K K' : Type u} [Field k] [CommRing R] [IsDomain R]
    [Field K] [Field K'] [Algebra k R] [Algebra k K] [Algebra k K']
    (ι : R →ₐ[k] K')
    (hfrac : letI : Algebra R K' := ι.toRingHom.toAlgebra; IsFractionRing R K')
    (e : K' ≃ₐ[k] K) :
    letI : Algebra R K := (e.toAlgHom.comp ι).toRingHom.toAlgebra
    IsFractionRing R K := by
  let algRK' : Algebra R K' := ι.toRingHom.toAlgebra
  have : @IsFractionRing R _ K' _ algRK' := hfrac
  let algRK : Algebra R K := (e.toAlgHom.comp ι).toRingHom.toAlgebra
  have hinj : Function.Injective (e.toAlgHom.comp ι) :=
    e.injective.comp (@IsFractionRing.injective R _ K' _ algRK' hfrac)
  exact
    { map_units := fun s => IsUnit.mk0 _ fun h0 =>
        nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero _).symm))
      surj := fun z => by
        obtain ⟨⟨a, s⟩, hzs⟩ :=
          @IsLocalization.surj R _ (nonZeroDivisors R) K' _ algRK' hfrac (e.symm z)
        refine ⟨⟨a, s⟩, ?_⟩
        have h1 := congrArg e hzs; rw [map_mul, e.apply_symm_apply] at h1; exact h1
      exists_of_eq := fun hab => ⟨1, by
        simp only [Submonoid.coe_one, one_mul]; exact hinj hab⟩ }

lemma spec_isLocalization_away_basicOpen {R : Type u} [CommRing R] (r : R) :
    let X : Scheme.{u} := Spec (.of R)
    let sr : Γ(X, ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
    let U : X.Opens := X.basicOpen sr
    let res : R →+* Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ X.presheaf.map (homOfLE (X.basicOpen_le sr)).op).hom
    @IsLocalization.Away R _ r Γ(X, U) _ res.toAlgebra := by
  intro X sr U res
  let : Algebra R Γ(X, U) := res.toAlgebra
  have h1 : IsLocalization.Away sr Γ(X, U) :=
    (isAffineOpen_top X).isLocalization_basicOpen sr
  have hres : res r = algebraMap Γ(X, ⊤) Γ(X, U) sr := rfl
  have hhom : ∀ t : R, (Scheme.ΓSpecIso (.of R)).hom
      ((Scheme.ΓSpecIso (.of R)).inv t) = t := fun t => by
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) t = t
    rw [Iso.inv_hom_id]; rfl
  have hinv_hom : ∀ a : Γ(X, ⊤), (Scheme.ΓSpecIso (.of R)).inv
      ((Scheme.ΓSpecIso (.of R)).hom a) = a := fun a => by
    change ((Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv) a = a
    rw [Iso.hom_inv_id]; rfl
  exact
    { map_units := by
        rintro ⟨_, n, rfl⟩
        change IsUnit (res (r ^ n))
        rw [res.map_pow, hres, ← map_pow]
        exact IsLocalization.map_units (M := Submonoid.powers sr) Γ(X, U) ⟨sr ^ n, n, rfl⟩
      surj := fun z => by
        obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, haz⟩ :=
          @IsLocalization.surj _ _ (Submonoid.powers sr) Γ(X, U) _ _ h1 z
        refine ⟨⟨(Scheme.ΓSpecIso (.of R)).hom a, ⟨r ^ n, n, rfl⟩⟩, ?_⟩
        have hinv : res ((Scheme.ΓSpecIso (.of R)).hom a) =
            algebraMap Γ(X, ⊤) Γ(X, U) a := by
          change X.presheaf.map _ ((Scheme.ΓSpecIso (.of R)).inv _) = _
          rw [hinv_hom a]; rfl
        change z * res (r ^ n) = res ((Scheme.ΓSpecIso (.of R)).hom a)
        rw [res.map_pow, hres, ← map_pow, hinv]; exact haz
      exists_of_eq := fun {a b} hab => by
        obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
          (@IsLocalization.eq_iff_exists _ _ (Submonoid.powers sr)
            Γ(X, U) _ _ h1 _ _).mp hab
        refine ⟨⟨r ^ n, n, rfl⟩, ?_⟩
        let g : Γ(X, ⊤) →+* R := (Scheme.ΓSpecIso (.of R)).hom.hom
        have h2 : g (sr ^ n * (Scheme.ΓSpecIso (.of R)).inv a) =
            g (sr ^ n * (Scheme.ΓSpecIso (.of R)).inv b) := congrArg g hn
        have hg : ∀ t : R, g (sr ^ n * (Scheme.ΓSpecIso (.of R)).inv t) = r ^ n * t :=
          fun t => by
            rw [g.map_mul, g.map_pow]
            exact congrArg₂ (· * ·) (congrArg (· ^ n) (hhom r)) (hhom t)
        exact (hg a).symm.trans (h2.trans (hg b)) }

lemma isIso_spec_map_resLE_basicOpen {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) (s : S)
    (hrsu : IsUnit (((algebraMap S (Localization.Away s)).comp φ) r))
    (hbij : Function.Bijective (IsLocalization.Away.lift (S := Localization.Away r) r hrsu))
    (hle : (Spec (.of S)).basicOpen ((Scheme.ΓSpecIso (.of S)).inv s) ≤
      (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ
        (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r)) :
    IsIso ((Spec.map (CommRingCat.ofHom φ)).resLE
      ((Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r))
      ((Spec (.of S)).basicOpen ((Scheme.ΓSpecIso (.of S)).inv s)) hle) := by
  let X : Scheme.{u} := Spec (.of R)
  let Y : Scheme.{u} := Spec (.of S)
  let f0 : Y ⟶ X := Spec.map (CommRingCat.ofHom φ)
  let sr : Γ(X, ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
  let ss : Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of S)).inv s
  let UW : X.Opens := X.basicOpen sr
  let VY : Y.Opens := Y.basicOpen ss
  let αLoc : Localization.Away r →+* Localization.Away s :=
    IsLocalization.Away.lift (S := Localization.Away r) r hrsu
  let resW : R →+* Γ(X, UW) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ X.presheaf.map (homOfLE (X.basicOpen_le sr)).op).hom
  let : Algebra R Γ(X, UW) := resW.toAlgebra
  have : IsLocalization.Away r Γ(X, UW) := spec_isLocalization_away_basicOpen r
  let resY : S →+* Γ(Y, VY) :=
    ((Scheme.ΓSpecIso (.of S)).inv ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le ss)).op).hom
  let : Algebra S Γ(Y, VY) := resY.toAlgebra
  have : IsLocalization.Away s Γ(Y, VY) := spec_isLocalization_away_basicOpen s
  let eW : Localization.Away r ≃+* Γ(X, UW) :=
    (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) Γ(X, UW)).toRingEquiv
  let eY : Localization.Away s ≃+* Γ(Y, VY) :=
    (IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) Γ(Y, VY)).toRingEquiv
  let m : VY.toScheme ⟶ UW.toScheme := f0.resLE UW VY hle
  have happ_iso : Function.Bijective m.appTop.hom := by
    let gTop : Γ(X, UW) →+* Γ(Y, VY) := (UW.topIso.inv ≫ m.appTop ≫ VY.topIso.hom).hom
    have hcomm : gTop.comp eW.toRingHom = eY.toRingHom.comp αLoc := by
      refine IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext fun x => ?_)
      have heW : eW (algebraMap R (Localization.Away r) x) = resW x :=
        (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) Γ(X, UW)).commutes x
      have heY : ∀ y : S, eY (algebraMap S (Localization.Away s) y) = resY y :=
        (IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) Γ(Y, VY)).commutes
      have hα : αLoc (algebraMap R (Localization.Away r) x) =
          algebraMap S (Localization.Away s) (φ x) :=
        IsLocalization.Away.lift_eq (S := Localization.Away r) r hrsu x
      change gTop (eW (algebraMap R (Localization.Away r) x)) =
        eY (αLoc (algebraMap R (Localization.Away r) x))
      rw [heW, hα, heY]
      have hres_ι : X.presheaf.map (homOfLE (le_top : UW ≤ ⊤)).op ≫ UW.topIso.inv =
          UW.ι.appTop := by
        apply (cancel_mono UW.topIso.hom).mp
        have hι : UW.ι.appTop ≫ UW.topIso.hom =
            X.presheaf.map (homOfLE (le_top : UW ≤ ⊤)).op := by
          rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
          exact (X.presheaf.map_comp _ _).symm
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hι]
      have hVY_ι : VY.ι.appTop ≫ VY.topIso.hom =
          Y.presheaf.map (homOfLE (le_top : VY ≤ ⊤)).op := by
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        exact (Y.presheaf.map_comp _ _).symm
      have hmid : X.presheaf.map (homOfLE (le_top : UW ≤ ⊤)).op ≫
          UW.topIso.inv ≫ m.appTop ≫ VY.topIso.hom =
          f0.appTop ≫ Y.presheaf.map (homOfLE (le_top : VY ≤ ⊤)).op := by
        calc
          _ = (UW.ι.appTop ≫ m.appTop) ≫ VY.topIso.hom := by
                rw [← hres_ι]; simp only [Category.assoc]
          _ = (m ≫ UW.ι).appTop ≫ VY.topIso.hom := by rw [Scheme.Hom.comp_appTop]
          _ = (VY.ι ≫ f0).appTop ≫ VY.topIso.hom := by rw [f0.resLE_comp_ι]
          _ = f0.appTop ≫ (VY.ι.appTop ≫ VY.topIso.hom) := by
                rw [Scheme.Hom.comp_appTop, Category.assoc]
          _ = f0.appTop ≫ Y.presheaf.map (homOfLE (le_top : VY ≤ ⊤)).op := by rw [hVY_ι]
      have hf0_sp := spec_map_appTop_inv φ
      have h2 : (Scheme.ΓSpecIso (.of R)).inv ≫
          X.presheaf.map (homOfLE (le_top : UW ≤ ⊤)).op ≫
          UW.topIso.inv ≫ m.appTop ≫ VY.topIso.hom =
          CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
            Y.presheaf.map (homOfLE (le_top : VY ≤ ⊤)).op :=
        (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) hmid).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ Y.presheaf.map (homOfLE (le_top : VY ≤ ⊤)).op) hf0_sp).trans
              (Category.assoc _ _ _)))
      exact congrArg (fun q => q x) h2
    have hgTop_bij : Function.Bijective gTop := by
      have hge : gTop = (eY.toRingHom.comp αLoc).comp eW.symm.toRingHom := by
        refine RingHom.ext fun x => ?_
        have := congrFun (congrArg DFunLike.coe hcomm) (eW.symm x)
        simpa using this
      rw [hge]; exact eY.bijective.comp (hbij.comp eW.symm.bijective)
    have hbi1 : Function.Bijective UW.topIso.hom.hom :=
      (ConcreteCategory.isIso_iff_bijective UW.topIso.hom).mp inferInstance
    have hbi2 : Function.Bijective VY.topIso.inv.hom :=
      (ConcreteCategory.isIso_iff_bijective VY.topIso.inv).mp inferInstance
    have hfac : m.appTop.hom = VY.topIso.inv.hom.comp (gTop.comp UW.topIso.hom.hom) := by
      refine RingHom.ext fun x => ?_
      change _ = (UW.topIso.hom ≫ (UW.topIso.inv ≫ m.appTop ≫ VY.topIso.hom) ≫ VY.topIso.inv) x
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac]; exact hbi2.comp (hgTop_bij.comp hbi1)
  have : IsIso m.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr happ_iso
  have : IsAffine UW.toScheme := (isAffineOpen_top X).basicOpen sr
  have : IsAffine VY.toScheme := (isAffineOpen_top Y).basicOpen ss
  have hff : m = VY.toScheme.isoSpec.hom ≫ Spec.map m.appTop ≫ UW.toScheme.isoSpec.inv := by
    apply (cancel_mono UW.toScheme.isoSpec.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Scheme.toSpecΓ_naturality m
  change IsIso m; rw [hff]; infer_instance

lemma isAffineOpen_isoSpec_comp_spec_map_eq {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {R S : Type u} [CommRing R] [CommRing S]
    (α : R →+* S) (ψ : S →+* Γ(X, U)) (m : U.toScheme ⟶ Spec (.of R))
    (hα : ∀ r : R, ψ (α r) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ m.appTop ≫ U.topIso.hom) r) :
    (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)) ≫
      Spec.map (CommRingCat.ofHom α) = m := by
  have : IsAffine U.toScheme := hU
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).mp
  apply (cancel_mono U.topIso.hom).mp
  let θ : R →+* Γ(X, U) := ψ.comp α
  have hm_eq : (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)) ≫
      Spec.map (CommRingCat.ofHom α) =
      hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom θ) := by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h1 := spec_map_appTop_inv θ
  have h2 : hU.isoSpec.hom.appTop ≫ U.topIso.hom = (Scheme.ΓSpecIso Γ(X, U)).hom := by
    rw [IsAffineOpen.isoSpec_hom_appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hmid : (Scheme.ΓSpecIso (.of R)).inv ≫
      ((hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)) ≫
        Spec.map (CommRingCat.ofHom α)).appTop ≫ U.topIso.hom =
      (Scheme.ΓSpecIso (.of R)).inv ≫ m.appTop ≫ U.topIso.hom := by
    calc
      _ = ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom θ)).appTop) ≫
            (hU.isoSpec.hom.appTop ≫ U.topIso.hom) := by
            rw [hm_eq, Scheme.Hom.comp_appTop]; simp only [Category.assoc]
      _ = CommRingCat.ofHom θ := by
            have hinv : (Scheme.ΓSpecIso (.of Γ(X, U))).inv ≫
                (Scheme.ΓSpecIso Γ(X, U)).hom = 𝟙 _ :=
              (Scheme.ΓSpecIso Γ(X, U)).inv_hom_id
            rw [h1, h2, Category.assoc, hinv, Category.comp_id]
      _ = _ := CommRingCat.hom_ext (RingHom.ext hα)
  exact (Category.assoc _ _ _).trans (hmid.trans (Category.assoc _ _ _).symm)

lemma isAffineOpen_isoSpec_spec_map_appTop {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {R : Type u} [CommRing R] (θ : R →+* Γ(X, U)) :
    (Scheme.ΓSpecIso (.of R)).inv ≫
      (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom θ)).appTop ≫ U.topIso.hom =
    CommRingCat.ofHom θ := by
  have h1 := spec_map_appTop_inv θ
  have h2 : hU.isoSpec.hom.appTop ≫ U.topIso.hom = (Scheme.ΓSpecIso Γ(X, U)).hom := by
    rw [IsAffineOpen.isoSpec_hom_appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hinv : (Scheme.ΓSpecIso (.of Γ(X, U))).inv ≫ (Scheme.ΓSpecIso Γ(X, U)).hom = 𝟙 _ :=
    (Scheme.ΓSpecIso Γ(X, U)).inv_hom_id
  calc
    _ = ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom θ)).appTop) ≫
          (hU.isoSpec.hom.appTop ≫ U.topIso.hom) := by
          rw [Scheme.Hom.comp_appTop]; simp only [Category.assoc]
    _ = CommRingCat.ofHom θ := by rw [h1, h2, Category.assoc, hinv, Category.comp_id]

lemma isAffineOpen_homOfLE_isoSpec_spec_map_eq {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ V)
    {R : Type u} [CommRing R] (φ : R →+* Γ(X, V)) (ψ : R →+* Γ(X, U))
    (h : ∀ r : R, X.presheaf.map (homOfLE hUV).op (φ r) = ψ r) :
    X.homOfLE hUV ≫ hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) =
    hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) := by
  have : IsAffine U.toScheme := hU
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).mp
  apply (cancel_mono U.topIso.hom).mp
  have hL : (Scheme.ΓSpecIso (.of R)).inv ≫
      (X.homOfLE hUV ≫ hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)).appTop ≫ U.topIso.hom =
      CommRingCat.ofHom ((X.presheaf.map (homOfLE hUV).op).hom.comp φ) := by
    have hVtop := isAffineOpen_isoSpec_spec_map_appTop hV φ
    have hle : (X.homOfLE hUV).appTop ≫ U.topIso.hom =
        V.topIso.hom ≫ X.presheaf.map (homOfLE hUV).op := by
      rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
      exact (X.presheaf.map_comp _ _).symm.trans
        ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _))
    calc
      _ = ((Scheme.ΓSpecIso (.of R)).inv ≫
            (hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)).appTop ≫ V.topIso.hom) ≫
            X.presheaf.map (homOfLE hUV).op := by
          rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, hle]
          simp only [Category.assoc]
      _ = _ := by rw [hVtop]; rfl
  have hR := isAffineOpen_isoSpec_spec_map_appTop hU ψ
  exact (Category.assoc _ _ _).trans (hL.trans
    ((CommRingCat.hom_ext (RingHom.ext h)).trans
      (hR.symm.trans (Category.assoc _ _ _).symm)))

lemma isAffineOpen_homOfLE_spec_map_comp₂ {T : Scheme.{u}} {U V : T.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ V)
    {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* Γ(T, V)) (φ : A →+* B) (χ : B →+* Γ(T, U))
    (h : ∀ a : A, T.presheaf.map (homOfLE hUV).op (g a) = χ (φ a)) :
    T.homOfLE hUV ≫ hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) =
      (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom χ)) ≫
        Spec.map (CommRingCat.ofHom φ) := by
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact isAffineOpen_homOfLE_isoSpec_spec_map_eq hU hV hUV g (χ.comp φ) h

lemma isAffineOpen_homOfLE_spec_map_comp₃ {T : Scheme.{u}} {U V : T.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ V)
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (g : A →+* Γ(T, V)) (φ : A →+* B) (ψ : B →+* C) (χ : C →+* Γ(T, U))
    (h : ∀ a : A, T.presheaf.map (homOfLE hUV).op (g a) = χ (ψ (φ a))) :
    T.homOfLE hUV ≫ hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) =
      (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom χ)) ≫
        (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact isAffineOpen_homOfLE_spec_map_comp₂ hU hV hUV g (ψ.comp φ) χ h

lemma scheme_glue_whisker {X₁ X₂ X₃ X₄ X₅ X₆ X₇ V₁ V₂ B : Scheme.{u}}
    (a₁ : X₁ ⟶ X₂) (b₁ : X₂ ⟶ X₃) (c₁ : X₃ ⟶ X₄) (ι₁ : X₄ ⟶ B)
    (a₂ : X₁ ⟶ X₅) (b₂ : X₅ ⟶ X₆) (c₂ : X₆ ⟶ X₇) (ι₂ : X₇ ⟶ B)
    (m : X₁ ⟶ V₁) (f₁ : V₁ ⟶ X₄) (t : V₁ ⟶ V₂) (f₂ : V₂ ⟶ X₇)
    (h₁ : a₁ ≫ b₁ ≫ c₁ = m ≫ f₁)
    (h₂ : a₂ ≫ b₂ ≫ c₂ = m ≫ t ≫ f₂)
    (hgc : t ≫ f₂ ≫ ι₂ = f₁ ≫ ι₁) :
    a₁ ≫ b₁ ≫ c₁ ≫ ι₁ = a₂ ≫ b₂ ≫ c₂ ≫ ι₂ := by
  have hL : a₁ ≫ b₁ ≫ c₁ ≫ ι₁ = m ≫ f₁ ≫ ι₁ := by
    simpa only [Category.assoc] using congrArg (· ≫ ι₁) h₁
  have hR : a₂ ≫ b₂ ≫ c₂ ≫ ι₂ = m ≫ t ≫ f₂ ≫ ι₂ := by
    simpa only [Category.assoc] using congrArg (· ≫ ι₂) h₂
  rw [hL, hR, hgc]

lemma opens_inf_glue_agree {T B : Scheme.{u}} (U V : T.Opens)
    (lU : U.toScheme ⟶ B) (lV : V.toScheme ⟶ B)
    (hagree : T.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ lU =
      T.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ lV) :
    pullback.fst U.ι V.ι ≫ lU = pullback.snd U.ι V.ι ≫ lV := by
  have hrng : Set.range (pullback.fst U.ι V.ι ≫ U.ι).base ⊆ Set.range (U ⊓ V).ι.base := by
    rintro _ ⟨z, rfl⟩
    have h1 : (pullback.fst U.ι V.ι ≫ U.ι).base z ∈ U := ((pullback.fst U.ι V.ι).base z).2
    have h2 : (pullback.fst U.ι V.ι ≫ U.ι).base z ∈ V := by
      rw [pullback.condition]; exact ((pullback.snd U.ι V.ι).base z).2
    exact ⟨⟨_, h1, h2⟩, rfl⟩
  let p1 : pullback U.ι V.ι ⟶ (U ⊓ V).toScheme :=
    IsOpenImmersion.lift (U ⊓ V).ι (pullback.fst U.ι V.ι ≫ U.ι) hrng
  have hp1L : p1 ≫ T.homOfLE inf_le_left = pullback.fst U.ι V.ι := by
    rw [← cancel_mono U.ι, Category.assoc, T.homOfLE_ι]
    exact IsOpenImmersion.lift_fac _ _ _
  have hp1R : p1 ≫ T.homOfLE inf_le_right = pullback.snd U.ι V.ι := by
    rw [← cancel_mono V.ι, Category.assoc, T.homOfLE_ι]
    exact (IsOpenImmersion.lift_fac _ _ _).trans pullback.condition
  have h := congrArg (p1 ≫ ·) hagree
  rwa [← Category.assoc, ← Category.assoc, hp1L, hp1R] at h

lemma spec_stalkToFunctionField_algebraMap {k A : Type u} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] (e : Spec (.of A)) (y : A) :
    let X : Scheme.{u} := Spec (.of A)
    have : IsIntegral X := isIntegral_of_isAffine_of_isDomain X
    (OMA.S_mo_233482.stalkToFunctionField k
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) e)
      (algebraMap A (X.presheaf.stalk e) y) =
    algebraMap A X.functionField y := by
  intro X _
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := e) trivial
    ((Scheme.ΓSpecIso (.of A)).inv y)

lemma away_mem_nonZeroDivisors {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] {a : R} (ha : a ∈ nonZeroDivisors R) :
    algebraMap R S a ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff]
  have hright : ∀ z : S, z * algebraMap R S a = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hxz⟩ := IsLocalization.surj (Submonoid.powers r) z
    have h0 : algebraMap R S (x * a) = 0 := by
      rw [map_mul, ← hxz, mul_right_comm, hz, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) S _).mp h0
    have hmx : r ^ m * x = 0 := (mem_nonZeroDivisors_iff.mp ha).2 _ (by linear_combination hm)
    have hxS : algebraMap R S x = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers r) S x).mpr ⟨⟨r ^ m, m, rfl⟩, hmx⟩
    rw [hxS] at hxz
    have hru : IsUnit (algebraMap R S (r ^ n)) :=
      IsLocalization.map_units S (⟨r ^ n, n, rfl⟩ : Submonoid.powers r)
    exact hru.mul_left_cancel (by rw [mul_comm, mul_zero]; exact hxz)
  exact ⟨fun z hz => hright z (mul_comm z _ ▸ hz), hright⟩

lemma spec_map_stalk_functionField_comm {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (α : R →+* S) (e : Spec (.of S))
    [IsIntegral (Spec (.of R))] [IsIntegral (Spec (.of S))]
    (g : (Spec (.of R)).functionField →+* (Spec (.of S)).functionField)
    (hg : ∀ x : R, g (algebraMap R (Spec (.of R)).functionField x) =
      algebraMap S (Spec (.of S)).functionField (α x))
    (w : (Spec (.of R)).presheaf.stalk ((Spec.map (CommRingCat.ofHom α)).base e)) :
    g (algebraMap _ (Spec (.of R)).functionField w) =
    algebraMap _ (Spec (.of S)).functionField
      ((Spec.map (CommRingCat.ofHom α)).stalkMap e w) := by
  let W : Scheme.{u} := Spec (.of R)
  let Y : Scheme.{u} := Spec (.of S)
  let f0 : Y ⟶ W := Spec.map (CommRingCat.ofHom α)
  let p : Spec (.of R) := f0.base e
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime (W.presheaf.stalk p) p.asIdeal := spec_isLocalization_stalk R p
  obtain ⟨⟨r, t⟩, hwt⟩ := IsLocalization.surj (R := R) p.asIdeal.primeCompl w
  have hmap_r : ∀ x : R,
      f0.stalkMap e (algebraMap R (W.presheaf.stalk p) x) =
        algebraMap S (Y.presheaf.stalk e) (α x) := fun x => by
    have hsp := spec_map_appTop_inv α
    have hgs : W.presheaf.germ ⊤ p trivial ≫ f0.stalkMap e =
        f0.appTop ≫ Y.presheaf.germ ⊤ e trivial := f0.germ_stalkMap ⊤ e trivial
    have hcomp : (Scheme.ΓSpecIso (.of R)).inv ≫ W.presheaf.germ ⊤ p trivial ≫ f0.stalkMap e =
        CommRingCat.ofHom α ≫ (Scheme.ΓSpecIso (.of S)).inv ≫ Y.presheaf.germ ⊤ e trivial :=
      (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) hgs).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Y.presheaf.germ ⊤ e trivial) hsp).trans (Category.assoc _ _ _)))
    exact congrArg (fun q => q x) hcomp
  have : Nonempty (⊤ : W.Opens) := ⟨⟨genericPoint W, trivial⟩⟩
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  have halgW : ∀ x : R,
      algebraMap (W.presheaf.stalk p) W.functionField (algebraMap R (W.presheaf.stalk p) x) =
        algebraMap R W.functionField x := fun x =>
    W.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := p) trivial
      ((Scheme.ΓSpecIso (.of R)).inv x)
  have halgY : ∀ y : S,
      algebraMap (Y.presheaf.stalk e) Y.functionField (algebraMap S (Y.presheaf.stalk e) y) =
        algebraMap S Y.functionField y := fun y =>
    Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := e) trivial
      ((Scheme.ΓSpecIso (.of S)).inv y)
  have htW : algebraMap R W.functionField (t : R) ≠ 0 := by
    have : IsFractionRing R W.functionField := functionField_isFractionRing_of_affine (.of R)
    exact fun h0 => nonZeroDivisors.ne_zero (p.asIdeal.primeCompl_le_nonZeroDivisors t.2)
      (IsFractionRing.injective R W.functionField (h0.trans (map_zero _).symm))
  have ht0 : algebraMap S Y.functionField (α (t : R)) ≠ 0 := by
    rw [← hg (t : R)]
    exact fun h0 => htW (g.injective (h0.trans (map_zero g).symm))
  apply mul_right_cancel₀ ht0
  have hL : g (algebraMap (W.presheaf.stalk p) W.functionField w) *
      algebraMap S Y.functionField (α (t : R)) = algebraMap S Y.functionField (α r) := by
    rw [← hg (t : R), ← halgW (t : R), ← map_mul, ← map_mul, hwt, halgW r, hg r]
  have hR : algebraMap (Y.presheaf.stalk e) Y.functionField (f0.stalkMap e w) *
      algebraMap S Y.functionField (α (t : R)) = algebraMap S Y.functionField (α r) := by
    rw [← halgY (α (t : R)), ← hmap_r (t : R), ← map_mul, ← map_mul, hwt, hmap_r r, halgY (α r)]
  exact hL.trans hR.symm

private lemma exists_frac_outside_prime {A K : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    {P0 : Ideal A} [hP0p : P0.IsPrime] {s0 : A} (hs0_not : s0 ∉ P0) {φ : K} (hφ_ne : φ ≠ 0)
    (hφ_ht1 : ∀ P : Ideal A, IsHeightOnePrime P → s0 ∉ P →
      (∃ a t : A, t ∉ P ∧ φ * algebraMap A K t = algebraMap A K a) ∧
      (∃ a t : A, t ∉ P ∧ φ⁻¹ * algebraMap A K t = algebraMap A K a)) :
    ∃ aφ dφ : A, aφ ∉ P0 ∧ dφ ∉ P0 ∧ φ * algebraMap A K dφ = algebraMap A K aφ := by
  let As := Localization.Away s0
  have hs0_ne : s0 ≠ 0 := fun h => hs0_not (h ▸ P0.zero_mem)
  have hs0_nzd : Submonoid.powers s0 ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs0_ne)
  have : IsDomain As := IsLocalization.isDomain_localization hs0_nzd
  have : IsIntegrallyClosed As :=
    isIntegrallyClosed_of_isLocalization (Submonoid.powers s0) hs0_nzd
  have : IsNoetherianRing As := IsLocalization.isNoetherianRing (Submonoid.powers s0) As ‹_›
  let asToK : As →+* K := IsLocalization.Away.lift s0
    (IsUnit.mk0 (algebraMap A K s0) (fun h =>
      hs0_ne (IsFractionRing.injective A K (h.trans (map_zero _).symm))))
  let : Algebra As K := asToK.toAlgebra
  have : IsScalarTower A As K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq s0 _ r).symm
  have : IsFractionRing As K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers s0) As K
  have hht1_As : ∀ Ps : Ideal As, IsHeightOnePrime Ps →
      IsHeightOnePrime (Ideal.comap (algebraMap A As) Ps) ∧
        s0 ∉ Ideal.comap (algebraMap A As) Ps := by
    intro Ps ⟨hPsp, hPs0, hPsmin⟩
    have := hPsp
    let P : Ideal A := Ideal.comap (algebraMap A As) Ps
    have hPp : P.IsPrime := hPsp.comap _
    have hs0_out : s0 ∉ P := fun h => hPsp.ne_top
      (Ideal.eq_top_of_isUnit_mem Ps h (IsLocalization.Away.algebraMap_isUnit s0))
    refine ⟨⟨hPp, ?_, ?_⟩, hs0_out⟩
    · intro hPbot
      refine hPs0 (eq_bot_iff.mpr fun z hz => ?_)
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, haz⟩ := IsLocalization.surj (Submonoid.powers s0) z
      have haP : a ∈ P := by
        change algebraMap A As a ∈ Ps; rw [← haz]; exact Ps.mul_mem_right _ hz
      have ha0 : a = 0 := Ideal.mem_bot.mp (hPbot ▸ haP)
      have hu : IsUnit (algebraMap A As (s0 ^ n)) :=
        IsLocalization.map_units (M := Submonoid.powers s0) As ⟨s0 ^ n, n, rfl⟩
      exact hu.mul_right_cancel (by rw [haz, ha0, map_zero, zero_mul])
    · intro Q0 hQ0 hQ0lt
      have hdisj : Disjoint ((Submonoid.powers s0 : Set A)) (Q0 : Set A) := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hmem
        exact hs0_out (hQ0lt.le (hQ0.mem_of_pow_mem n hmem))
      let Qs : Ideal As := Ideal.map (algebraMap A As) Q0
      have hQsp : Qs.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s0) As Q0 hQ0 hdisj
      have hQs_comap : Ideal.comap (algebraMap A As) Qs = Q0 :=
        IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s0) As hQ0 hdisj
      have hQslt : Qs < Ps := lt_of_le_of_ne
        (Ideal.map_le_iff_le_comap.mpr hQ0lt.le)
        (fun heq => hQ0lt.ne (by rw [← hQs_comap, heq]))
      have hQsbot : Qs = ⊥ := hPsmin Qs hQsp hQslt
      rw [← hQs_comap, hQsbot, eq_bot_iff]
      intro a ha
      exact IsLocalization.injective As hs0_nzd
        ((Ideal.mem_bot.mp ha).trans (map_zero _).symm)
  obtain ⟨u1, hu1⟩ := mem_range_of_forall_heightOne (A := As) (K := K) φ (fun Ps hPs => by
    obtain ⟨hP, hs0_out⟩ := hht1_As Ps hPs
    obtain ⟨⟨a, t, htP, hat⟩, -⟩ := hφ_ht1 _ hP hs0_out
    exact ⟨algebraMap A As a, algebraMap A As t, htP, by
      rw [← IsScalarTower.algebraMap_apply A As K,
        ← IsScalarTower.algebraMap_apply A As K]; exact hat⟩)
  obtain ⟨u2, hu2⟩ := mem_range_of_forall_heightOne (A := As) (K := K) φ⁻¹ (fun Ps hPs => by
    obtain ⟨hP, hs0_out⟩ := hht1_As Ps hPs
    obtain ⟨-, ⟨a, t, htP, hat⟩⟩ := hφ_ht1 _ hP hs0_out
    exact ⟨algebraMap A As a, algebraMap A As t, htP, by
      rw [← IsScalarTower.algebraMap_apply A As K,
        ← IsScalarTower.algebraMap_apply A As K]; exact hat⟩)
  obtain ⟨⟨aφ, ⟨_, n1, rfl⟩⟩, hu1s⟩ := IsLocalization.surj (Submonoid.powers s0) u1
  obtain ⟨⟨bφ, ⟨_, n2, rfl⟩⟩, hu2s⟩ := IsLocalization.surj (Submonoid.powers s0) u2
  have hdφ_not : s0 ^ n1 ∉ P0 := fun h => hs0_not (hP0p.mem_of_pow_mem n1 h)
  have h1 : φ * algebraMap A K (s0 ^ n1) = algebraMap A K aφ := by
    rw [← hu1]
    have hc := congrArg (algebraMap As K) hu1s
    rwa [map_mul, ← IsScalarTower.algebraMap_apply A As K,
      ← IsScalarTower.algebraMap_apply A As K] at hc
  have haφ_not : aφ ∉ P0 := by
    have h2 : φ⁻¹ * algebraMap A K (s0 ^ n2) = algebraMap A K bφ := by
      rw [← hu2]
      have hc := congrArg (algebraMap As K) hu2s
      rwa [map_mul, ← IsScalarTower.algebraMap_apply A As K,
        ← IsScalarTower.algebraMap_apply A As K] at hc
    have hprod : aφ * bφ = s0 ^ (n1 + n2) := IsFractionRing.injective A K <| by
      rw [map_mul, ← h1, ← h2, pow_add, map_mul]
      calc
        φ * algebraMap A K (s0 ^ n1) * (φ⁻¹ * algebraMap A K (s0 ^ n2))
            = (φ * φ⁻¹) * (algebraMap A K (s0 ^ n1) * algebraMap A K (s0 ^ n2)) := by ring
        _ = algebraMap A K (s0 ^ n1) * algebraMap A K (s0 ^ n2) := by
            rw [mul_inv_cancel₀ hφ_ne, one_mul]
    exact fun ha => hs0_not (hP0p.mem_of_pow_mem (n1 + n2) (hprod ▸ P0.mul_mem_right bφ ha))
  exact ⟨aφ, s0 ^ n1, haφ_not, hdφ_not, h1⟩

private lemma wedge_blowup_jacobian {k0 K : Type u} [Field k0] [Field K] [Algebra k0 K]
    {d : ℕ} (hd : d = 4) (b v : Fin d → Ω[K⁄k0]) (x y1 z1 u : K)
    (hv : ∀ i : Fin d, v i = KaehlerDifferential.D k0 K (![x, y1, z1, u] (i.cast hd)))
    (hb : ∀ i : Fin d, b i = KaehlerDifferential.D k0 K (![x, x * y1, x * z1, u] (i.cast hd))) :
    exteriorPower.ιMulti K d b = x ^ 2 • exteriorPower.ιMulti K d v := by
  let M : Matrix (Fin 4) (Fin 4) K :=
    !![1, 0, 0, 0;
       y1, x, 0, 0;
       z1, 0, x, 0;
       0, 0, 0, 1]
  have hMdet : M.det = x ^ 2 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [M, Matrix.submatrix, Matrix.det_fin_three]; ring
  let Md : Matrix (Fin d) (Fin d) K := fun i j => M (i.cast hd) (j.cast hd)
  have hre : Md.det = M.det := Matrix.det_reindex_self (finCongr hd).symm M
  have hMddet : Md.det = x ^ 2 := hre.trans hMdet
  have hb_lin : b = fun i => ∑ j : Fin d, Md i j • v j := by
    funext i
    have hsum : ∑ j : Fin d, Md i j • v j =
        ∑ j : Fin 4, M (i.cast hd) j • KaehlerDifferential.D k0 K (![x, y1, z1, u] j) :=
      Fintype.sum_equiv (finCongr hd) _ _ fun j => by simp [Md, hv, finCongr_apply]
    rw [hsum, Fin.sum_univ_four, hb i]
    generalize i.cast hd = j
    fin_cases j
    · simp [M]
    · simp [M, Derivation.leibniz, add_comm]
    · simp [M, Derivation.leibniz, add_comm]
    · simp [M]
  rw [hb_lin, ιMulti_linearCombination, hMddet]

end AffineHelpers

section AffineFourfoldAndCenter

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

noncomputable abbrev XScheme : Scheme.{u} := Spec (.of (P4 k))

noncomputable abbrev sXMorph : XScheme k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (P4 k)))

instance instIsIntegralX : IsIntegral (XScheme k) :=
  isIntegral_of_isAffine_of_isDomain _

instance instIsSeparatedSX : IsSeparated (sXMorph k) := inferInstance
instance instQuasiCompactSX : QuasiCompact (sXMorph k) := inferInstance
instance instLocallyOfFiniteTypeSX : LocallyOfFiniteType (sXMorph k) :=
  locallyOfFiniteType_spec_of_finiteType

omit [IsAlgClosed k] in
/-- `X = A^4_k` is log canonical (smooth of dimension 4, `m = 1`, `η = dx_0 ∧ dx_1 ∧ dx_2 ∧
  dx_3`). -/
lemma isLogCanonical_X : OMA.S_mo_233482.IsLogCanonical k (sXMorph k) := by
  refine ⟨isNormalScheme_spec (A := P4 k), 1, Nat.one_pos, ?_⟩
  let K : Type u := (XScheme k).functionField
  let algKK : Algebra k K := (OMA.S_mo_233482.toFunctionField k (sXMorph k)).toAlgebra
  have : IsScalarTower k (P4 k) K :=
    IsScalarTower.of_algebraMap_eq (congrFun (congrArg DFunLike.coe
      (spec_toFunctionField_eq (k := k) (A := P4 k))))
  have : IsFractionRing (P4 k) K :=
    functionField_isFractionRing_of_affine (.of (P4 k))
  -- Free basis of Ω[P4 k ⁄ k] and Ω[K ⁄ k] of rank 4
  let bP : Module.Basis (Fin 4) (P4 k) Ω[P4 k⁄k] :=
    KaehlerDifferential.mvPolynomialBasis k (Fin 4)
  have hbP : ∀ i : Fin 4, bP i = KaehlerDifferential.D k (P4 k) (MvPolynomial.X i) := fun i =>
    KaehlerDifferential.mvPolynomialBasis_apply k (Fin 4) i
  obtain ⟨-, hliK, hspanK⟩ := kaehlerMap_basis (k := k) (R := P4 k) (K := K) bP
  let bK : Module.Basis (Fin 4) K Ω[K⁄k] := Module.Basis.mk hliK hspanK.ge
  have hbK : ∀ i : Fin 4,
      bK i = KaehlerDifferential.D k K (algebraMap (P4 k) K (MvPolynomial.X i)) := fun i => by
    simp [bK, hbP, KaehlerDifferential.map_D]
  have : Module.Finite K Ω[K⁄k] := Module.Finite.of_basis bK
  have hd : Module.finrank K Ω[K⁄k] = 4 := by
    simpa using Module.finrank_eq_card_basis bK
  let d := Module.finrank K Ω[K⁄k]
  let bKd : Module.Basis (Fin d) K Ω[K⁄k] := bK.reindex (finCongr hd.symm)
  let ωX : ⋀[K]^d Ω[K⁄k] := exteriorPower.ιMulti K d bKd
  have hωX_ne : ωX ≠ 0 := ιMulti_basis_ne_zero bKd
  let ηX : ⨂[K]^1 (⋀[K]^d Ω[K⁄k]) := PiTensorProduct.tprod K (fun _ : Fin 1 => ωX)
  have hηX_ne : ηX ≠ 0 := tprod_const_ne_zero 1 hωX_ne (ιMulti_basis_span bKd)
  intro x
  refine ⟨⊤, ηX, trivial, hηX_ne, ?_, ?_⟩
  · -- Clause 1: every DVR stalk z of X has order 0
    intro z _ hDVRz
    let Rz : Type u := (XScheme k).presheaf.stalk z
    let : Algebra k Rz := (OMA.S_mo_233482.toStalk k (sXMorph k) z).toAlgebra
    have : IsScalarTower k (P4 k) Rz :=
      IsScalarTower.of_algebraMap_eq (congrFun (congrArg DFunLike.coe
        (spec_toStalk_eq (k := k) (A := P4 k) z)))
    have : z.asIdeal.IsPrime := z.isPrime
    have : IsLocalization.AtPrime Rz z.asIdeal :=
      spec_isLocalization_stalk (P4 k) z
    have hfinz : Module.Finite K Ω[K⁄k] := inferInstance
    have hfracz := isFractionRing_stalk_functionField (Y := XScheme k) z
    -- Explicit basis D(X_i) of Ω[Rz⁄k]
    let vz : Fin d → Ω[Rz⁄k] := fun i =>
      KaehlerDifferential.D k Rz (algebraMap (P4 k) Rz (MvPolynomial.X (i.cast hd)))
    have hbas_z := kaehlerMap_basis_of_isLocalization (k := k) (R := P4 k) (S := Rz)
      z.asIdeal.primeCompl bP
    have hsp_z : ⊤ ≤ Submodule.span Rz (Set.range vz) := by
      rw [← hbas_z.2]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.cast hd.symm, by simp [vz, hbP, KaehlerDifferential.map_D]⟩
    let ιz := OMA.S_mo_233482.stalkToFunctionField k (sXMorph k) z
    have hvz_map : ∀ i : Fin d,
        (letI : Algebra Rz K := ιz.toRingHom.toAlgebra
         have : IsScalarTower k Rz K :=
           IsScalarTower.of_algebraMap_eq' ιz.comp_algebraMap.symm
         KaehlerDifferential.map k k Rz K (vz i)) = bKd i := by
      intro i
      let : Algebra Rz K := ιz.toRingHom.toAlgebra
      have : IsScalarTower k Rz K := IsScalarTower.of_algebraMap_eq' ιz.comp_algebraMap.symm
      simp only [vz, KaehlerDifferential.map_D, bKd, Module.Basis.reindex_apply, finCongr_symm,
        finCongr_apply, hbK]
      congr 1
      have : Nonempty (⊤ : (XScheme k).Opens) := ⟨⟨z, trivial⟩⟩
      have hst := functionField_isScalarTower (XScheme k) ⊤ ⟨z, trivial⟩
      change algebraMap Rz K (algebraMap (P4 k) Rz _) =
        (XScheme k).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (P4 k))).inv _)
      rw [← (XScheme k).algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := z) trivial]; rfl
    have hli_z : LinearIndependent Rz vz := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      let : Algebra Rz K := ιz.toRingHom.toAlgebra
      have : IsScalarTower k Rz K := IsScalarTower.of_algebraMap_eq' ιz.comp_algebraMap.symm
      have h0 := congrArg (KaehlerDifferential.map k k Rz K) hg
      rw [map_sum, map_zero] at h0
      have h0' : ∑ j : Fin d, ιz (g j) • bKd j = 0 := by
        rw [← h0]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul, hvz_map j]; rfl
      have hgi := Fintype.linearIndependent_iff.mp bKd.linearIndependent _ h0' i
      exact (@IsFractionRing.injective Rz _ K _ _ hfracz) (hgi.trans (map_zero ιz).symm)
    let bz : Module.Basis (Fin d) Rz Ω[Rz⁄k] := Module.Basis.mk hli_z hsp_z
    refine ⟨bz, 1, ?_, by
      simpa only [map_one] using hasDVRVal_of_isUnit ιz.toRingHom isUnit_one⟩
    rw [one_smul]
    simp only [ηX, ωX, OMA.S_mo_233482.pluriBasisForm, bz, Module.Basis.mk_apply]
    congr 1; funext _; congr 1; funext i
    exact (hvz_map i).symm
  · -- Clause 2: every normal birational model (Y, sY), f : Y ⟶ X, DVR stalk e has order ≥ 0 ≥ -1
    intro Y sY hIntY hSepY hLftY hQcY _ f hf _ e _ hDVRe
    let Re : Type u := Y.presheaf.stalk e
    let : Algebra k Re := (OMA.S_mo_233482.toStalk k sY e).toAlgebra
    let : Algebra k Y.functionField := (OMA.S_mo_233482.toFunctionField k sY).toAlgebra
    intro φ hφ
    let ι : Re →ₐ[k] K := φ.symm.toAlgHom.comp (OMA.S_mo_233482.stalkToFunctionField k sY e)
    have hfrac : (letI : Algebra Re K := ι.toRingHom.toAlgebra; IsFractionRing Re K) :=
      isFractionRing_comp_algEquiv (OMA.S_mo_233482.stalkToFunctionField k sY e)
        (isFractionRing_stalk_functionField e) φ.symm
    have : Algebra.EssFiniteType k Re := essFiniteType_stalk_of_locallyOfFiniteType sY e
    obtain ⟨be⟩ := exists_dvr_kaehler_basis k ι hfrac inferInstance
    let algReK : Algebra Re K := ι.toRingHom.toAlgebra
    have : IsScalarTower k Re K :=
      IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
    -- Each coordinate X_i pulls back into Re
    let rCoord : Fin d → Re := fun i =>
      f.stalkMap e ((XScheme k).presheaf.germ ⊤ (f.base e) trivial
        ((Scheme.ΓSpecIso (.of (P4 k))).inv (MvPolynomial.X (i.cast hd))))
    have hrCoord : ∀ i : Fin d,
        ι (rCoord i) = algebraMap (P4 k) K (MvPolynomial.X (i.cast hd)) := by
      intro i
      change φ.symm (algebraMap Re Y.functionField (rCoord i)) = _
      rw [← hφ, AlgEquiv.symm_apply_apply]
      have : Nonempty (⊤ : (XScheme k).Opens) := ⟨⟨genericPoint (XScheme k), trivial⟩⟩
      rw [(XScheme k).algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := f.base e) trivial]
      rfl
    let M : Matrix (Fin d) (Fin d) Re :=
      fun i j => be.repr (KaehlerDifferential.D k Re (rCoord i)) j
    have hbKd_eq : (bKd : Fin d → Ω[K⁄k]) =
        fun i => ∑ j : Fin d, (M.map ι.toRingHom) i j •
          KaehlerDifferential.map k k Re K (be j) := by
      funext i
      have hi : bKd i = KaehlerDifferential.D k K (ι (rCoord i)) := by
        rw [hrCoord i]; simp [bKd, hbK]
      change bKd i = _
      rw [hi, show ι (rCoord i) = algebraMap Re K (rCoord i) from rfl,
        ← KaehlerDifferential.map_D k k Re K (rCoord i),
        ← be.sum_repr (KaehlerDifferential.D k Re (rCoord i)), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul]; rfl
    have hη_eq : ηX = ι M.det • OMA.S_mo_233482.pluriBasisForm k ι 1 be := by
      have hω : ωX = ι M.det • exteriorPower.ιMulti K d
          (fun j => KaehlerDifferential.map k k Re K (be j)) := by
        change exteriorPower.ιMulti K d bKd = _
        rw [hbKd_eq, ιMulti_linearCombination]
        congr 1; exact (RingHom.map_det ι.toRingHom M).symm
      change PiTensorProduct.tprod K (fun _ : Fin 1 => ωX) = _
      rw [hω, tprod_const_smul, pow_one]; rfl
    have hdet_ne : M.det ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_smul] at hη_eq; exact hηX_ne hη_eq
    obtain ⟨a, ha⟩ := hasDVRVal_of_map ι.toRingHom hdet_ne
    exact ⟨(a : ℤ), by omega, be, ι M.det, hη_eq, ha⟩

/-- The proper closed subvariety `Z = V(f_1, f_2) ⊂ A^4_k`. -/
noncomputable abbrev ZScheme : Scheme.{u} := Spec (.of (ZRing k))

noncomputable abbrev iZMorph : ZScheme k ⟶ XScheme k :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ZIdeal k)))

instance instIsIntegralZ : IsIntegral (ZScheme k) :=
  isIntegral_of_isAffine_of_isDomain _

instance instIsClosedImmersionIZ : IsClosedImmersion (iZMorph k) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

omit [IsAlgClosed k] [CharZero k] in
lemma not_surjective_iZ : ¬ Function.Surjective (iZMorph k).base := by
  intro hsurj
  let ev : P4 k →+* k := MvPolynomial.eval ![1, 0, 0, 0]
  let p : PrimeSpectrum (P4 k) := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  obtain ⟨q, hq⟩ := hsurj p
  have hf1_in : f1Poly k ∈ p.asIdeal := by
    rw [← hq]
    change Ideal.Quotient.mk (ZIdeal k) (f1Poly k) ∈ q.asIdeal
    have : Ideal.Quotient.mk (ZIdeal k) (f1Poly k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [this]; exact q.asIdeal.zero_mem
  have hf1_ev : ev (f1Poly k) = 1 := by simp [ev, f1Poly]
  have hf1_0 : ev (f1Poly k) = 0 := hf1_in
  exact zero_ne_one (hf1_0.symm.trans hf1_ev)

omit [IsAlgClosed k] [CharZero k] in
/-- For the top affine open `⊤` of `X`, `(iZ).ker.ideal ⟨⊤,
  _⟩` matches `ZIdeal k` under `ΓSpecIso`. -/
lemma iZ_ker_top :
    (iZMorph k).ker.ideal ⟨⊤, isAffineOpen_top (XScheme k)⟩ =
      Ideal.map (Scheme.ΓSpecIso (.of (P4 k))).inv.hom (ZIdeal k) := by
  rw [Scheme.Hom.ker_apply]
  ext s
  simp only [RingHom.mem_ker]
  obtain ⟨p, rfl⟩ : ∃ p : P4 k, (Scheme.ΓSpecIso (.of (P4 k))).inv p = s :=
    ⟨(Scheme.ΓSpecIso (.of (P4 k))).hom s, by simp⟩
  have happ : (iZMorph k).appTop.hom ((Scheme.ΓSpecIso (.of (P4 k))).inv p) =
      (Scheme.ΓSpecIso (.of (ZRing k))).inv (Ideal.Quotient.mk (ZIdeal k) p) := by
    change ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (iZMorph k).appTop) p = _
    rw [spec_map_appTop_inv]; rfl
  change (iZMorph k).appTop.hom ((Scheme.ΓSpecIso (.of (P4 k))).inv p) = 0 ↔ _
  rw [happ]
  constructor
  · intro h0
    have hq0 : Ideal.Quotient.mk (ZIdeal k) p = 0 := by
      have := congrArg (Scheme.ΓSpecIso (.of (ZRing k))).hom h0
      simpa using this
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  · intro hmem
    have hmap : Ideal.map (Scheme.ΓSpecIso (.of (P4 k))).hom.hom
        (Ideal.map (Scheme.ΓSpecIso (.of (P4 k))).inv.hom (ZIdeal k)) = ZIdeal k := by
      rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
    have hp : p ∈ ZIdeal k := by
      rw [← hmap]
      simpa using Ideal.mem_map_of_mem (Scheme.ΓSpecIso (.of (P4 k))).hom.hom hmem
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

end AffineFourfoldAndCenter

/-! ### Section 5. Two-chart gluing of `B = Bl_Z(A^4_k)`, universal property, and normality -/

section BlowupConstruction

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- Structure map `P4 k →ₐ[k] R0Ring k` (`x,y,z ↦ X 0,1,2`, `t ↦ X 4`). -/
noncomputable def p4ToR0 : P4 k →ₐ[k] R0Ring k :=
  (Ideal.Quotient.mkₐ k (Ideal.span {g0Poly k})).comp
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 4])

/-- Ratio coordinate `u_0 = f_2 / f_1 ∈ R0Ring k`. -/
noncomputable def u0Elem : R0Ring k :=
  Ideal.Quotient.mk (Ideal.span {g0Poly k}) (MvPolynomial.X 3)

omit [IsAlgClosed k] [CharZero k] in
lemma u0_mul_f1 : u0Elem k * p4ToR0 k (f1Poly k) = p4ToR0 k (f2Poly k) := by
  change Ideal.Quotient.mk (Ideal.span {g0Poly k}) _ =
    Ideal.Quotient.mk (Ideal.span {g0Poly k}) _
  rw [Ideal.Quotient.eq]
  refine Ideal.mem_span_singleton.mpr ⟨-1, ?_⟩
  let ev : P4 k →ₐ[k] MvPolynomial (Fin 5) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 4]
  have he1 : ev (f1Poly k) =
      MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5 := by
    simp only [ev, f1Poly, map_add, map_pow, MvPolynomial.aeval_X]; rfl
  have he2 : ev (f2Poly k) =
      MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 +
        MvPolynomial.X 4 ^ 5 := by
    rw [f2Poly, map_add, map_add, map_mul, map_pow, map_pow, map_pow,
      show ev (MvPolynomial.C (2 : k)) = MvPolynomial.C (2 : k) from ev.commutes 2]
    simp only [ev, MvPolynomial.aeval_X]; rfl
  change MvPolynomial.X 3 * ev (f1Poly k) - ev (f2Poly k) = g0Poly k * (-1)
  rw [he1, he2, g0Poly]; ring

/-- Universal property of `R0Ring k`: any `φ : P4 k →+* S` and `u : S` with `u * φ f_1 = φ f_2`
factors uniquely through `R0Ring k`. -/
noncomputable def r0Lift {S : Type u} [CommRing S] (φ : P4 k →+* S) (u : S)
    (hrel : u * φ (f1Poly k) = φ (f2Poly k)) : R0Ring k →+* S :=
  Ideal.Quotient.lift (Ideal.span {g0Poly k})
    (MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C)
      ![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), φ (MvPolynomial.X 2), u,
        φ (MvPolynomial.X 3)])
    (by
      intro _ ha; obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp ha; rw [map_mul]
      refine mul_eq_zero_of_left ?_ _
      have h3 : (![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), φ (MvPolynomial.X 2), u,
          φ (MvPolynomial.X 3)] : Fin 5 → S) 3 = u := rfl
      have h4 : (![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), φ (MvPolynomial.X 2), u,
          φ (MvPolynomial.X 3)] : Fin 5 → S) 4 = φ (MvPolynomial.X 3) := rfl
      simp only [g0Poly, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X', h3, h4,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
      have hf1 : φ (f1Poly k) =
          φ (MvPolynomial.X 0) ^ 5 + φ (MvPolynomial.X 1) ^ 5 + φ (MvPolynomial.X 2) ^ 5 := by
        simp [f1Poly]
      have hf2 : φ (f2Poly k) =
          φ (MvPolynomial.X 0) ^ 5 + φ (MvPolynomial.C 2) * φ (MvPolynomial.X 1) ^ 5 +
            φ (MvPolynomial.X 3) ^ 5 := by
        simp [f2Poly]
      linear_combination -hrel + u * hf1 - hf2)

omit [IsAlgClosed k] [CharZero k] in
lemma r0Lift_comp_p4 {S : Type u} [CommRing S] (φ : P4 k →+* S) (u : S)
    (hrel : u * φ (f1Poly k) = φ (f2Poly k)) :
    (r0Lift k φ u hrel).comp (p4ToR0 k).toRingHom = φ := by
  refine RingHom.ext fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, p4ToR0,
      AlgHom.comp_apply, MvPolynomial.aeval_C, Ideal.Quotient.mkₐ_eq_mk]
    change r0Lift k φ u hrel (Ideal.Quotient.mk _ (MvPolynomial.C r)) = φ (MvPolynomial.C r)
    simp [r0Lift]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, ha]; congr 1
    fin_cases i <;> simp [r0Lift, p4ToR0]

omit [IsAlgClosed k] [CharZero k] in
lemma r0Lift_p4 {S : Type u} [CommRing S] (φ : P4 k →+* S) (u : S)
    (hrel : u * φ (f1Poly k) = φ (f2Poly k)) (p : P4 k) :
    r0Lift k φ u hrel (p4ToR0 k p) = φ p :=
  congrFun (congrArg DFunLike.coe (r0Lift_comp_p4 k φ u hrel)) p

omit [IsAlgClosed k] [CharZero k] in
lemma r0Lift_u0 {S : Type u} [CommRing S] (φ : P4 k →+* S) (u : S)
    (hrel : u * φ (f1Poly k) = φ (f2Poly k)) :
    r0Lift k φ u hrel (u0Elem k) = u := by
  simp [r0Lift, u0Elem]

omit [IsAlgClosed k] [CharZero k] in
lemma r0_hom_ext {S : Type u} [CommRing S] {ψ₁ ψ₂ : R0Ring k →+* S}
    (hp : ψ₁.comp (p4ToR0 k).toRingHom = ψ₂.comp (p4ToR0 k).toRingHom)
    (hu : ψ₁ (u0Elem k) = ψ₂ (u0Elem k)) : ψ₁ = ψ₂ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine MvPolynomial.induction_on (motive := fun Q =>
    ψ₁ (Ideal.Quotient.mk _ Q) = ψ₂ (Ideal.Quotient.mk _ Q)) Q
    (fun r => by
      simpa [p4ToR0, MvPolynomial.aeval_C] using
        congrFun (congrArg DFunLike.coe hp) (MvPolynomial.C r))
    (fun a b ha hb => by simp [map_add, ha, hb])
    (fun a i ha => by
      simp only [map_mul, ha]; congr 1
      fin_cases i
      · simpa [p4ToR0] using congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 0)
      · simpa [p4ToR0] using congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 1)
      · simpa [p4ToR0] using congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 2)
      · exact hu
      · have h := congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 3)
        have h3 : p4ToR0 k (MvPolynomial.X 3) = Ideal.Quotient.mk _ (MvPolynomial.X 4) := by
          simp [p4ToR0]
        simpa [h3] using h)

/-- Structure map `P4 k →ₐ[k] R1Ring k` (`x,y,t ↦ X 0,1,2`, `z ↦ X 4`). -/
noncomputable def p4ToR1 : P4 k →ₐ[k] R1Ring k :=
  (Ideal.Quotient.mkₐ k (Ideal.span {g1Poly k})).comp
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 4, MvPolynomial.X 2])

/-- Ratio coordinate `v_1 = f_1 / f_2 ∈ R1Ring k`. -/
noncomputable def v1Elem : R1Ring k :=
  Ideal.Quotient.mk (Ideal.span {g1Poly k}) (MvPolynomial.X 3)

omit [IsAlgClosed k] [CharZero k] in
lemma v1_mul_f2 : v1Elem k * p4ToR1 k (f2Poly k) = p4ToR1 k (f1Poly k) := by
  change Ideal.Quotient.mk (Ideal.span {g1Poly k}) _ =
    Ideal.Quotient.mk (Ideal.span {g1Poly k}) _
  rw [Ideal.Quotient.eq]
  refine Ideal.mem_span_singleton.mpr ⟨-1, ?_⟩
  let ev : P4 k →ₐ[k] MvPolynomial (Fin 5) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 4, MvPolynomial.X 2]
  have he1 : ev (f1Poly k) =
      MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 4 ^ 5 := by
    simp only [ev, f1Poly, map_add, map_pow, MvPolynomial.aeval_X]; rfl
  have he2 : ev (f2Poly k) =
      MvPolynomial.X 0 ^ 5 + MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 5 +
        MvPolynomial.X 2 ^ 5 := by
    rw [f2Poly, map_add, map_add, map_mul, map_pow, map_pow, map_pow,
      show ev (MvPolynomial.C (2 : k)) = MvPolynomial.C (2 : k) from ev.commutes 2]
    simp only [ev, MvPolynomial.aeval_X]; rfl
  change MvPolynomial.X 3 * ev (f2Poly k) - ev (f1Poly k) = g1Poly k * (-1)
  rw [he1, he2, g1Poly]; ring

noncomputable def r1Lift {S : Type u} [CommRing S] (φ : P4 k →+* S) (v : S)
    (hrel : v * φ (f2Poly k) = φ (f1Poly k)) : R1Ring k →+* S :=
  Ideal.Quotient.lift (Ideal.span {g1Poly k})
    (MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C)
      ![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), φ (MvPolynomial.X 3), v,
        φ (MvPolynomial.X 2)])
    (by
      intro _ ha; obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp ha; rw [map_mul]
      refine mul_eq_zero_of_left ?_ _
      have h3 : (![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), φ (MvPolynomial.X 3), v,
          φ (MvPolynomial.X 2)] : Fin 5 → S) 3 = v := rfl
      have h4 : (![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), φ (MvPolynomial.X 3), v,
          φ (MvPolynomial.X 2)] : Fin 5 → S) 4 = φ (MvPolynomial.X 2) := rfl
      simp only [g1Poly, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X', h3, h4,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
      have hf1 : φ (f1Poly k) =
          φ (MvPolynomial.X 0) ^ 5 + φ (MvPolynomial.X 1) ^ 5 + φ (MvPolynomial.X 2) ^ 5 := by
        simp [f1Poly]
      have hf2 : φ (f2Poly k) =
          φ (MvPolynomial.X 0) ^ 5 + φ (MvPolynomial.C 2) * φ (MvPolynomial.X 1) ^ 5 +
            φ (MvPolynomial.X 3) ^ 5 := by
        simp [f2Poly]
      linear_combination -hrel + v * hf2 - hf1)

omit [IsAlgClosed k] [CharZero k] in
lemma r1Lift_comp_p4 {S : Type u} [CommRing S] (φ : P4 k →+* S) (v : S)
    (hrel : v * φ (f2Poly k) = φ (f1Poly k)) :
    (r1Lift k φ v hrel).comp (p4ToR1 k).toRingHom = φ := by
  refine RingHom.ext fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, p4ToR1,
      AlgHom.comp_apply, MvPolynomial.aeval_C, Ideal.Quotient.mkₐ_eq_mk]
    change r1Lift k φ v hrel (Ideal.Quotient.mk _ (MvPolynomial.C r)) = φ (MvPolynomial.C r)
    simp [r1Lift]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, ha]; congr 1
    fin_cases i <;> simp [r1Lift, p4ToR1]

omit [IsAlgClosed k] [CharZero k] in
lemma r1Lift_p4 {S : Type u} [CommRing S] (φ : P4 k →+* S) (v : S)
    (hrel : v * φ (f2Poly k) = φ (f1Poly k)) (p : P4 k) :
    r1Lift k φ v hrel (p4ToR1 k p) = φ p :=
  congrFun (congrArg DFunLike.coe (r1Lift_comp_p4 k φ v hrel)) p

omit [IsAlgClosed k] [CharZero k] in
lemma r1Lift_v1 {S : Type u} [CommRing S] (φ : P4 k →+* S) (v : S)
    (hrel : v * φ (f2Poly k) = φ (f1Poly k)) :
    r1Lift k φ v hrel (v1Elem k) = v := by
  simp [r1Lift, v1Elem]

omit [IsAlgClosed k] [CharZero k] in
lemma r1_hom_ext {S : Type u} [CommRing S] {ψ₁ ψ₂ : R1Ring k →+* S}
    (hp : ψ₁.comp (p4ToR1 k).toRingHom = ψ₂.comp (p4ToR1 k).toRingHom)
    (hv : ψ₁ (v1Elem k) = ψ₂ (v1Elem k)) : ψ₁ = ψ₂ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine MvPolynomial.induction_on (motive := fun Q =>
    ψ₁ (Ideal.Quotient.mk _ Q) = ψ₂ (Ideal.Quotient.mk _ Q)) Q
    (fun r => by
      simpa [p4ToR1, MvPolynomial.aeval_C] using
        congrFun (congrArg DFunLike.coe hp) (MvPolynomial.C r))
    (fun a b ha hb => by simp [map_add, ha, hb])
    (fun a i ha => by
      simp only [map_mul, ha]; congr 1
      fin_cases i
      · simpa [p4ToR1] using congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 0)
      · simpa [p4ToR1] using congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 1)
      · have h := congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 3)
        have h3 : p4ToR1 k (MvPolynomial.X 3) = Ideal.Quotient.mk _ (MvPolynomial.X 2) := by
          simp [p4ToR1]
        simpa [h3] using h
      · exact hv
      · simpa [p4ToR1] using congrFun (congrArg DFunLike.coe hp) (MvPolynomial.X 2))

omit [IsAlgClosed k] [CharZero k] in
lemma u0_ne_zero : u0Elem k ≠ 0 := by
  intro h0
  let φ : R0Ring k →+* k := r0Lift k (MvPolynomial.eval ![1, 0, 0, 0]) 1 (by simp [f1Poly, f2Poly])
  have : φ (u0Elem k) = 1 := r0Lift_u0 k _ 1 _
  rw [h0, map_zero] at this
  exact zero_ne_one this

omit [IsAlgClosed k] [CharZero k] in
lemma v1_ne_zero : v1Elem k ≠ 0 := by
  intro h0
  let φ : R1Ring k →+* k := r1Lift k (MvPolynomial.eval ![1, 0, 0, 0]) 1 (by simp [f1Poly, f2Poly])
  have : φ (v1Elem k) = 1 := r1Lift_v1 k _ 1 _
  rw [h0, map_zero] at this
  exact zero_ne_one this

omit [IsAlgClosed k] [CharZero k] in
lemma p4ToR0_f1_ne_zero : p4ToR0 k (f1Poly k) ≠ 0 := by
  intro h0
  let φ : R0Ring k →+* k := r0Lift k (MvPolynomial.eval ![1, 0, 0, 0]) 1 (by simp [f1Poly, f2Poly])
  have : φ (p4ToR0 k (f1Poly k)) = 1 := by
    have hc := congrFun (congrArg DFunLike.coe (r0Lift_comp_p4 k (MvPolynomial.eval ![1, 0, 0, 0])
      1 (by simp [f1Poly, f2Poly]))) (f1Poly k)
    simpa [φ, f1Poly] using hc
  rw [h0, map_zero] at this
  exact zero_ne_one this

omit [IsAlgClosed k] [CharZero k] in
lemma p4ToR1_f2_ne_zero : p4ToR1 k (f2Poly k) ≠ 0 := by
  intro h0
  let φ : R1Ring k →+* k := r1Lift k (MvPolynomial.eval ![1, 0, 0, 0]) 1 (by simp [f1Poly, f2Poly])
  have : φ (p4ToR1 k (f2Poly k)) = 1 := by
    have hc := congrFun (congrArg DFunLike.coe (r1Lift_comp_p4 k (MvPolynomial.eval ![1, 0, 0, 0])
      1 (by simp [f1Poly, f2Poly]))) (f2Poly k)
    simpa [φ, f2Poly] using hc

  rw [h0, map_zero] at this
  exact zero_ne_one this

/-- Overlap localizations `R01 = (R0)_{u_0}` and `R10 = (R1)_{v_1}` and transition `R01 ≃+* R10`. -/
abbrev R01Ring := Localization.Away (u0Elem k)
abbrev R10Ring := Localization.Away (v1Elem k)

noncomputable def r01ToR10 : R01Ring k →+* R10Ring k :=
  let f01 : R0Ring k →+* R10Ring k :=
    r0Lift k ((algebraMap (R1Ring k) (R10Ring k)).comp (p4ToR1 k).toRingHom)
      (IsLocalization.Away.invSelf (v1Elem k)) (by
        simp only [RingHom.comp_apply]
        have hv := congrArg (algebraMap (R1Ring k) (R10Ring k)) (v1_mul_f2 k)
        rw [map_mul] at hv
        have hu := IsLocalization.Away.mul_invSelf (S := R10Ring k) (v1Elem k)
        calc
          IsLocalization.Away.invSelf (v1Elem k) *
              algebraMap (R1Ring k) (R10Ring k) (p4ToR1 k (f1Poly k))
              = (algebraMap (R1Ring k) (R10Ring k) (v1Elem k) *
                  IsLocalization.Away.invSelf (v1Elem k)) *
                algebraMap (R1Ring k) (R10Ring k) (p4ToR1 k (f2Poly k)) := by
                rw [← hv]; ring
          _ = algebraMap (R1Ring k) (R10Ring k) (p4ToR1 k (f2Poly k)) := by rw [hu, one_mul])
  IsLocalization.Away.lift (g := f01) (u0Elem k) (by
    change IsUnit (f01 (u0Elem k))
    simp only [f01, r0Lift_u0]
    exact IsUnit.of_mul_eq_one_right _
      (IsLocalization.Away.mul_invSelf (S := R10Ring k) (v1Elem k)))

noncomputable def r10ToR01 : R10Ring k →+* R01Ring k :=
  let f10 : R1Ring k →+* R01Ring k :=
    r1Lift k ((algebraMap (R0Ring k) (R01Ring k)).comp (p4ToR0 k).toRingHom)
      (IsLocalization.Away.invSelf (u0Elem k)) (by
        simp only [RingHom.comp_apply]
        have hu := congrArg (algebraMap (R0Ring k) (R01Ring k)) (u0_mul_f1 k)
        rw [map_mul] at hu
        have hmul := IsLocalization.Away.mul_invSelf (S := R01Ring k) (u0Elem k)
        calc
          IsLocalization.Away.invSelf (u0Elem k) *
              algebraMap (R0Ring k) (R01Ring k) (p4ToR0 k (f2Poly k))
              = (algebraMap (R0Ring k) (R01Ring k) (u0Elem k) *
                  IsLocalization.Away.invSelf (u0Elem k)) *
                algebraMap (R0Ring k) (R01Ring k) (p4ToR0 k (f1Poly k)) := by
                rw [← hu]; ring
          _ = algebraMap (R0Ring k) (R01Ring k) (p4ToR0 k (f1Poly k)) := by rw [hmul, one_mul])
  IsLocalization.Away.lift (g := f10) (v1Elem k) (by
    change IsUnit (f10 (v1Elem k))
    simp only [f10, r1Lift_v1]
    exact IsUnit.of_mul_eq_one_right _
      (IsLocalization.Away.mul_invSelf (S := R01Ring k) (u0Elem k)))

omit [IsAlgClosed k] [CharZero k] in
lemma r10ToR01_comp_r01ToR10 : (r10ToR01 k).comp (r01ToR10 k) = RingHom.id (R01Ring k) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (u0Elem k)) ?_
  refine r0_hom_ext k ?_ ?_
  · refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_assoc, RingHom.comp_apply, RingHom.id_comp,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, r01ToR10,
      IsLocalization.Away.lift_eq, r0Lift_p4, r10ToR01, r1Lift_p4]
  · simp only [RingHom.comp_apply, RingHom.id_comp, r01ToR10, IsLocalization.Away.lift_eq,
      r0Lift_u0]
    have hv := IsLocalization.Away.mul_invSelf (S := R10Ring k) (v1Elem k)
    have hmap := congrArg (r10ToR01 k) hv
    rw [map_mul, map_one, show r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) (v1Elem k)) =
      IsLocalization.Away.invSelf (u0Elem k) by
        simp [r10ToR01, IsLocalization.Away.lift_eq, r1Lift_v1]] at hmap
    have hu := IsLocalization.Away.mul_invSelf (S := R01Ring k) (u0Elem k)
    calc
      r10ToR01 k (IsLocalization.Away.invSelf (v1Elem k))
          = (algebraMap (R0Ring k) (R01Ring k) (u0Elem k) *
              IsLocalization.Away.invSelf (u0Elem k)) *
            r10ToR01 k (IsLocalization.Away.invSelf (v1Elem k)) := by rw [hu, one_mul]
      _ = algebraMap (R0Ring k) (R01Ring k) (u0Elem k) *
            (IsLocalization.Away.invSelf (u0Elem k) *
              r10ToR01 k (IsLocalization.Away.invSelf (v1Elem k))) := by ring
      _ = algebraMap (R0Ring k) (R01Ring k) (u0Elem k) := by rw [hmap, mul_one]

omit [IsAlgClosed k] [CharZero k] in
lemma r01ToR10_comp_r10ToR01 : (r01ToR10 k).comp (r10ToR01 k) = RingHom.id (R10Ring k) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (v1Elem k)) ?_
  refine r1_hom_ext k ?_ ?_
  · refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_assoc, RingHom.comp_apply, RingHom.id_comp,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, r10ToR01,
      IsLocalization.Away.lift_eq, r1Lift_p4, r01ToR10, r0Lift_p4]
  · simp only [RingHom.comp_apply, RingHom.id_comp, r10ToR01, IsLocalization.Away.lift_eq,
      r1Lift_v1]
    have hu := IsLocalization.Away.mul_invSelf (S := R01Ring k) (u0Elem k)
    have hmap := congrArg (r01ToR10 k) hu
    rw [map_mul, map_one, show r01ToR10 k (algebraMap (R0Ring k) (R01Ring k) (u0Elem k)) =
      IsLocalization.Away.invSelf (v1Elem k) by
        simp [r01ToR10, IsLocalization.Away.lift_eq, r0Lift_u0]] at hmap
    have hv := IsLocalization.Away.mul_invSelf (S := R10Ring k) (v1Elem k)
    calc
      r01ToR10 k (IsLocalization.Away.invSelf (u0Elem k))
          = (algebraMap (R1Ring k) (R10Ring k) (v1Elem k) *
              IsLocalization.Away.invSelf (v1Elem k)) *
            r01ToR10 k (IsLocalization.Away.invSelf (u0Elem k)) := by rw [hv, one_mul]
      _ = algebraMap (R1Ring k) (R10Ring k) (v1Elem k) *
            (IsLocalization.Away.invSelf (v1Elem k) *
              r01ToR10 k (IsLocalization.Away.invSelf (u0Elem k))) := by ring
      _ = algebraMap (R1Ring k) (R10Ring k) (v1Elem k) := by rw [hmap, mul_one]

/-- Two-chart `Scheme.GlueData` for the blowup `B = W_0 ∪ W_1`. -/
noncomputable def blowupU : Bool → Scheme.{u}
  | false => Spec (.of (R0Ring k))
  | true => Spec (.of (R1Ring k))

noncomputable def blowupV : Bool × Bool → Scheme.{u}
  | (false, false) => Spec (.of (R0Ring k))
  | (true, true) => Spec (.of (R1Ring k))
  | (false, true) => Spec (.of (R01Ring k))
  | (true, false) => Spec (.of (R10Ring k))

noncomputable def blowupF : ∀ i j : Bool, blowupV k (i, j) ⟶ blowupU k i
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => Spec.map (CommRingCat.ofHom (algebraMap (R0Ring k) (R01Ring k)))
  | true, false => Spec.map (CommRingCat.ofHom (algebraMap (R1Ring k) (R10Ring k)))

omit [IsAlgClosed k] [CharZero k] in
lemma blowupF_open : ∀ i j : Bool, IsOpenImmersion (blowupF k i j)
  | false, false => show IsOpenImmersion (𝟙 (Spec (.of (R0Ring k)))) from inferInstance
  | true, true => show IsOpenImmersion (𝟙 (Spec (.of (R1Ring k)))) from inferInstance
  | false, true => IsOpenImmersion.of_isLocalization (u0Elem k)
  | true, false => IsOpenImmersion.of_isLocalization (v1Elem k)

noncomputable def blowupT : ∀ i j : Bool, blowupV k (i, j) ⟶ blowupV k (j, i)
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => Spec.map (CommRingCat.ofHom (r10ToR01 k))
  | true, false => Spec.map (CommRingCat.ofHom (r01ToR10 k))

omit [IsAlgClosed k] [CharZero k] in
lemma blowupT_inv : ∀ i j : Bool, blowupT k i j ≫ blowupT k j i = 𝟙 _
  | false, false => Category.id_comp _
  | true, true => Category.id_comp _
  | false, true => by
    change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (.of (R01Ring k)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, r10ToR01_comp_r01ToR10,
      CommRingCat.ofHom_id, Spec.map_id]
  | true, false => by
    change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (.of (R10Ring k)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, r01ToR10_comp_r10ToR01,
      CommRingCat.ofHom_id, Spec.map_id]

omit [IsAlgClosed k] [CharZero k] in
lemma blowupF_ff : blowupF k false false = 𝟙 (blowupU k false) := rfl

omit [IsAlgClosed k] [CharZero k] in
lemma blowupF_tt : blowupF k true true = 𝟙 (blowupU k true) := rfl

omit [IsAlgClosed k] [CharZero k] in
lemma blowupT_diag (i : Bool) : blowupT k i i = 𝟙 (blowupV k (i, i)) := by cases i <;> rfl

omit [IsAlgClosed k] [CharZero k] in
lemma blowupF_comp_id_false {Z : Scheme.{u}} (h : Z ⟶ blowupV k (false, false)) :
    h ≫ blowupF k false false = h := by
  rw [blowupF_ff]; exact Category.comp_id h

omit [IsAlgClosed k] [CharZero k] in
lemma blowupF_comp_id_true {Z : Scheme.{u}} (h : Z ⟶ blowupV k (true, true)) :
    h ≫ blowupF k true true = h := by
  rw [blowupF_tt]; exact Category.comp_id h

omit [IsAlgClosed k] [CharZero k] in
lemma blowupTPrime_aux_ftt :
    (pullback.fst (blowupF k false true) (blowupF k false true) ≫
        blowupT k false true ≫ blowupF k true false) ≫ blowupF k true true =
      (pullback.fst (blowupF k false true) (blowupF k false true) ≫
        blowupT k false true) ≫ blowupF k true false := by
  rw [blowupF_tt, Category.comp_id, Category.assoc]

omit [IsAlgClosed k] [CharZero k] in
lemma blowupTPrime_aux_tff :
    (pullback.fst (blowupF k true false) (blowupF k true false) ≫
        blowupT k true false ≫ blowupF k false true) ≫ blowupF k false false =
      (pullback.fst (blowupF k true false) (blowupF k true false) ≫
        blowupT k true false) ≫ blowupF k false true := by
  rw [blowupF_ff, Category.comp_id, Category.assoc]

noncomputable def blowupTPrime : ∀ i j l : Bool,
    pullback (blowupF k i j) (blowupF k i l) ⟶ pullback (blowupF k j l) (blowupF k j i)
  | false, false, false => 𝟙 _
  | false, false, true => (pullbackSymmetry _ _).hom
  | true, true, false => (pullbackSymmetry _ _).hom
  | true, true, true => 𝟙 _
  | false, true, true =>
      pullback.lift (pullback.fst _ _ ≫ blowupT k false true ≫ blowupF k true false)
        (pullback.fst _ _ ≫ blowupT k false true) (blowupTPrime_aux_ftt k)
  | true, false, false =>
      pullback.lift (pullback.fst _ _ ≫ blowupT k true false ≫ blowupF k false true)
        (pullback.fst _ _ ≫ blowupT k true false) (blowupTPrime_aux_tff k)
  | false, true, false =>
      pullback.lift (pullback.fst _ _ ≫ blowupT k false true)
        (pullback.fst _ _ ≫ blowupT k false true) rfl
  | true, false, true =>
      pullback.lift (pullback.fst _ _ ≫ blowupT k true false)
        (pullback.fst _ _ ≫ blowupT k true false) rfl

omit [IsAlgClosed k] [CharZero k] in
lemma blowupTPrime_fac (i j l : Bool) :
    blowupTPrime k i j l ≫ pullback.snd _ _ = pullback.fst _ _ ≫ blowupT k i j := by
  have hf0 : pullback.snd (blowupF k false false) (blowupF k false false) = pullback.fst _ _ := by
    have h := (pullback.condition (f := blowupF k false false) (g := blowupF k false false)).symm
    rwa [blowupF_comp_id_false k, blowupF_comp_id_false k] at h
  have hf1 : pullback.snd (blowupF k true true) (blowupF k true true) = pullback.fst _ _ := by
    have h := (pullback.condition (f := blowupF k true true) (g := blowupF k true true)).symm
    rwa [blowupF_comp_id_true k, blowupF_comp_id_true k] at h
  cases i <;> cases j <;> cases l
  · rw [blowupTPrime, Category.id_comp, hf0]; exact (Category.comp_id _).symm
  · rw [blowupTPrime, pullbackSymmetry_hom_comp_snd]; exact (Category.comp_id _).symm
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_snd _ _ _
  · rw [blowupTPrime, pullbackSymmetry_hom_comp_snd]; exact (Category.comp_id _).symm
  · rw [blowupTPrime, Category.id_comp, hf1]; exact (Category.comp_id _).symm

omit [IsAlgClosed k] [CharZero k] in
lemma blowupTPrime_cocycle (i j l : Bool) :
    blowupTPrime k i j l ≫ blowupTPrime k j l i ≫ blowupTPrime k l i j = 𝟙 _ := by
  have hmono01 : Mono (blowupF k false true) :=
    letI := blowupF_open k false true; inferInstance
  have hmono10 : Mono (blowupF k true false) :=
    letI := blowupF_open k true false; inferInstance
  have hinv01 : ∀ {Z : Scheme.{u}} (h : blowupV k (false, true) ⟶ Z),
      blowupT k false true ≫ blowupT k true false ≫ h = h := fun {_} h => by
    rw [← Category.assoc, blowupT_inv, Category.id_comp]
  have hinv10 : ∀ {Z : Scheme.{u}} (h : blowupV k (true, false) ⟶ Z),
      blowupT k true false ≫ blowupT k false true ≫ h = h := fun {_} h => by
    rw [← Category.assoc, blowupT_inv, Category.id_comp]
  have h01 : blowupT k false true ≫ blowupT k true false = 𝟙 _ := blowupT_inv k false true
  have h10 : blowupT k true false ≫ blowupT k false true = 𝟙 _ := blowupT_inv k true false
  have hcond0 : pullback.fst (blowupF k false false) (blowupF k false true) =
      pullback.snd _ _ ≫ blowupF k false true := by
    have h := pullback.condition (f := blowupF k false false) (g := blowupF k false true)
    rwa [blowupF_comp_id_false k] at h
  have hcond0' : pullback.snd (blowupF k false true) (blowupF k false false) =
      pullback.fst _ _ ≫ blowupF k false true := by
    have h := (pullback.condition (f := blowupF k false true) (g := blowupF k false false)).symm
    rwa [blowupF_comp_id_false k] at h
  have hcond1 : pullback.fst (blowupF k true true) (blowupF k true false) =
      pullback.snd _ _ ≫ blowupF k true false := by
    have h := pullback.condition (f := blowupF k true true) (g := blowupF k true false)
    rwa [blowupF_comp_id_true k] at h
  have hcond1' : pullback.snd (blowupF k true false) (blowupF k true true) =
      pullback.fst _ _ ≫ blowupF k true false := by
    have h := (pullback.condition (f := blowupF k true false) (g := blowupF k true true)).symm
    rwa [blowupF_comp_id_true k] at h
  have hdiag01 : pullback.fst (blowupF k false true) (blowupF k false true) =
      pullback.snd _ _ := hmono01.right_cancellation _ _ pullback.condition
  have hdiag10 : pullback.fst (blowupF k true false) (blowupF k true false) =
      pullback.snd _ _ := hmono10.right_cancellation _ _ pullback.condition
  have comp3 : ∀ {A B C E : Scheme.{u}} {r1 : C ⟶ E} {r2 : B ⟶ E} {r3 : A ⟶ E}
      (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ A) (p : A ⟶ E),
      c ≫ p = r1 → b ≫ r1 = r2 → a ≫ r2 = r3 → r3 = p → (a ≫ b ≫ c) ≫ p = 𝟙 A ≫ p :=
    fun a b c p h1 h2 h3 h4 =>
      (Category.assoc a (b ≫ c) p).trans
        ((congrArg (a ≫ ·) ((Category.assoc b c p).trans ((congrArg (b ≫ ·) h1).trans h2))).trans
          (h3.trans (h4.trans (Category.id_comp p).symm)))
  have htff_fst : blowupTPrime k true false false ≫
      pullback.fst (blowupF k false false) (blowupF k false true) =
      pullback.fst _ _ ≫ blowupT k true false ≫ blowupF k false true :=
    pullback.lift_fst _ _ _
  have htff_snd : blowupTPrime k true false false ≫
      pullback.snd (blowupF k false false) (blowupF k false true) =
      pullback.fst _ _ ≫ blowupT k true false :=
    pullback.lift_snd _ _ _
  have hftt_fst : blowupTPrime k false true true ≫
      pullback.fst (blowupF k true true) (blowupF k true false) =
      pullback.fst _ _ ≫ blowupT k false true ≫ blowupF k true false :=
    pullback.lift_fst _ _ _
  have hftt_snd : blowupTPrime k false true true ≫
      pullback.snd (blowupF k true true) (blowupF k true false) =
      pullback.fst _ _ ≫ blowupT k false true :=
    pullback.lift_snd _ _ _
  have hftf : ∀ {Z : Scheme.{u}} (h : blowupV k (true, false) ⟶ Z),
      blowupTPrime k false true false ≫
        (pullback.fst (blowupF k true false) (blowupF k true false) ≫ h) =
      pullback.fst _ _ ≫ blowupT k false true ≫ h := fun h =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))
  have htft : ∀ {Z : Scheme.{u}} (h : blowupV k (false, true) ⟶ Z),
      blowupTPrime k true false true ≫
        (pullback.fst (blowupF k false true) (blowupF k false true) ≫ h) =
      pullback.fst _ _ ≫ blowupT k true false ≫ h := fun h =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))
  have hftt_s : ∀ {Z : Scheme.{u}} (h : blowupV k (true, false) ⟶ Z),
      blowupTPrime k false true true ≫
        (pullback.snd (blowupF k true true) (blowupF k true false) ≫ h) =
      pullback.fst _ _ ≫ blowupT k false true ≫ h := fun h =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) hftt_snd).trans (Category.assoc _ _ _))
  have htff_s : ∀ {Z : Scheme.{u}} (h : blowupV k (false, true) ⟶ Z),
      blowupTPrime k true false false ≫
        (pullback.snd (blowupF k false false) (blowupF k false true) ≫ h) =
      pullback.fst _ _ ≫ blowupT k true false ≫ h := fun h =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) htff_snd).trans (Category.assoc _ _ _))
  have hfft : ∀ {Z : Scheme.{u}} (h : blowupV k (false, true) ⟶ Z),
      blowupTPrime k false false true ≫
        (pullback.fst (blowupF k false true) (blowupF k false false) ≫ h) =
      pullback.snd _ _ ≫ h := fun h => pullbackSymmetry_hom_comp_fst_assoc _ _ h
  have httf : ∀ {Z : Scheme.{u}} (h : blowupV k (true, false) ⟶ Z),
      blowupTPrime k true true false ≫
        (pullback.fst (blowupF k true false) (blowupF k true true) ≫ h) =
      pullback.snd _ _ ≫ h := fun h => pullbackSymmetry_hom_comp_fst_assoc _ _ h
  cases i <;> cases j <;> cases l
  · dsimp only [blowupTPrime]; simp only [Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · exact comp3 _ _ _ _ htff_fst
        ((hftf _).trans (congrArg _ (hinv01 _))) (hfft _) hcond0.symm
    · exact comp3 _ _ _ _ htff_snd
        ((hftf _).trans ((congrArg _ h01).trans (Category.comp_id _)))
        (pullbackSymmetry_hom_comp_fst _ _) rfl
  · refine pullback.hom_ext ?_ ?_
    · exact comp3 _ _ _ _ (pullbackSymmetry_hom_comp_fst _ _) htff_snd
        ((hftf _).trans ((congrArg _ h01).trans (Category.comp_id _))) rfl
    · exact comp3 _ _ _ _ (pullbackSymmetry_hom_comp_snd _ _) htff_fst
        ((hftf _).trans (congrArg _ (hinv01 _))) hcond0'.symm
  · refine pullback.hom_ext ?_ ?_
    · exact comp3 _ _ _ _ (pullback.lift_fst _ _ _) (httf _)
        ((hftt_s _).trans ((congrArg _ h01).trans (Category.comp_id _))) rfl
    · exact comp3 _ _ _ _ (pullback.lift_snd _ _ _) (httf _)
        ((hftt_s _).trans ((congrArg _ h01).trans (Category.comp_id _))) hdiag01
  · refine pullback.hom_ext ?_ ?_
    · exact comp3 _ _ _ _ (pullback.lift_fst _ _ _) (hfft _)
        ((htff_s _).trans ((congrArg _ h10).trans (Category.comp_id _))) rfl
    · exact comp3 _ _ _ _ (pullback.lift_snd _ _ _) (hfft _)
        ((htff_s _).trans ((congrArg _ h10).trans (Category.comp_id _))) hdiag10
  · refine pullback.hom_ext ?_ ?_
    · exact comp3 _ _ _ _ (pullbackSymmetry_hom_comp_fst _ _) hftt_snd
        ((htft _).trans ((congrArg _ h10).trans (Category.comp_id _))) rfl
    · exact comp3 _ _ _ _ (pullbackSymmetry_hom_comp_snd _ _) hftt_fst
        ((htft _).trans (congrArg _ (hinv10 _))) hcond1'.symm
  · refine pullback.hom_ext ?_ ?_
    · exact comp3 _ _ _ _ hftt_fst
        ((htft _).trans (congrArg _ (hinv10 _))) (httf _) hcond1.symm
    · exact comp3 _ _ _ _ hftt_snd
        ((htft _).trans ((congrArg _ h10).trans (Category.comp_id _)))
        (pullbackSymmetry_hom_comp_fst _ _) rfl
  · dsimp only [blowupTPrime]; simp only [Category.id_comp]

noncomputable def blowupGlueData : Scheme.GlueData.{u} where
  J := ULift.{u} Bool
  U i := blowupU k i.down
  V p := blowupV k (p.1.down, p.2.down)
  f i j := blowupF k i.down j.down
  f_mono i j := by have := blowupF_open k i.down j.down; infer_instance
  f_hasPullback _ _ _ := inferInstance
  f_id
    | ⟨false⟩ => show IsIso (𝟙 (Spec (.of (R0Ring k)))) from inferInstance
    | ⟨true⟩ => show IsIso (𝟙 (Spec (.of (R1Ring k)))) from inferInstance
  f_open i j := blowupF_open k i.down j.down
  t i j := blowupT k i.down j.down
  t_id i := blowupT_diag k i.down
  t' i j l := blowupTPrime k i.down j.down l.down
  t_fac i j l := blowupTPrime_fac k i.down j.down l.down
  cocycle i j l := blowupTPrime_cocycle k i.down j.down l.down
noncomputable def BScheme : Scheme.{u} := (blowupGlueData k).glued

noncomputable abbrev ιChart (i : Bool) : blowupU k i ⟶ BScheme k :=
  (blowupGlueData k).ι ⟨i⟩

instance instIsOpenImmersionIChart (i : Bool) : IsOpenImmersion (ιChart k i) :=
  (blowupGlueData k).ι_isOpenImmersion ⟨i⟩

instance instIsAffineBlowupU (i : Bool) : IsAffine (blowupU k i) := by
  cases i <;> (dsimp [blowupU]; infer_instance)

/-- Chart projections `π_i : W_i ⟶ X` and the glued blowup projection `π : B ⟶ X`. -/
noncomputable def πChart : ∀ i : Bool, blowupU k i ⟶ XScheme k
  | false => Spec.map (CommRingCat.ofHom (p4ToR0 k).toRingHom)
  | true => Spec.map (CommRingCat.ofHom (p4ToR1 k).toRingHom)

omit [IsAlgClosed k] [CharZero k] in
lemma πChart_glue (i j : Bool) :
    blowupT k i j ≫ blowupF k j i ≫ πChart k j = blowupF k i j ≫ πChart k i := by
  cases i <;> cases j
  · simp [blowupT, blowupF]
  · change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map; refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, r10ToR01, IsLocalization.Away.lift_eq, r1Lift_p4]
  · change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map; refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, r01ToR10, IsLocalization.Away.lift_eq, r0Lift_p4]
  · simp [blowupT, blowupF]

noncomputable def πMorph : BScheme k ⟶ XScheme k :=
  (blowupGlueData k).openCover.glueMorphisms (fun i => πChart k i.down) (fun i j => by
    let cLim := limit.isLimit (cospan ((blowupGlueData k).openCover.f i)
      ((blowupGlueData k).openCover.f j))
    let vIso := ((blowupGlueData k).vPullbackConeIsLimit i j).conePointUniqueUpToIso cLim
    rw [← cancel_epi vIso.hom]
    have hL : vIso.hom ≫ pullback.fst ((blowupGlueData k).openCover.f i)
        ((blowupGlueData k).openCover.f j) = blowupF k i.down j.down :=
      ((blowupGlueData k).vPullbackConeIsLimit i j).conePointUniqueUpToIso_hom_comp
        cLim WalkingCospan.left
    have hR : vIso.hom ≫ pullback.snd ((blowupGlueData k).openCover.f i)
        ((blowupGlueData k).openCover.f j) = blowupT k i.down j.down ≫ blowupF k j.down i.down :=
      ((blowupGlueData k).vPullbackConeIsLimit i j).conePointUniqueUpToIso_hom_comp
        cLim WalkingCospan.right
    have h1 : vIso.hom ≫ pullback.fst ((blowupGlueData k).openCover.f i)
        ((blowupGlueData k).openCover.f j) ≫ πChart k i.down =
        blowupF k i.down j.down ≫ πChart k i.down :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ πChart k i.down) hL)
    have h2 : vIso.hom ≫ pullback.snd ((blowupGlueData k).openCover.f i)
        ((blowupGlueData k).openCover.f j) ≫ πChart k j.down =
        blowupT k i.down j.down ≫ blowupF k j.down i.down ≫ πChart k j.down :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ πChart k j.down) hR)).trans
        (Category.assoc _ _ _)
    rw [h1, h2, πChart_glue])

omit [IsAlgClosed k] [CharZero k] in
lemma πChart_false_appTop :
    (Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (πChart k false).appTop =
      CommRingCat.ofHom (p4ToR0 k).toRingHom ≫ (Scheme.ΓSpecIso (.of (R0Ring k))).inv :=
  spec_map_appTop_inv (p4ToR0 k).toRingHom

omit [IsAlgClosed k] [CharZero k] in
lemma πChart_true_appTop :
    (Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (πChart k true).appTop =
      CommRingCat.ofHom (p4ToR1 k).toRingHom ≫ (Scheme.ΓSpecIso (.of (R1Ring k))).inv :=
  spec_map_appTop_inv (p4ToR1 k).toRingHom

omit [IsAlgClosed k] [CharZero k] in
lemma ιChart_π (i : Bool) : ιChart k i ≫ πMorph k = πChart k i :=
  (blowupGlueData k).openCover.ι_glueMorphisms (fun j => πChart k j.down) _ ⟨i⟩

noncomputable def sBMorph : BScheme k ⟶ Spec (.of k) := πMorph k ≫ sXMorph k

omit [IsAlgClosed k] [CharZero k] in
lemma ιChart_sB_false :
    ιChart k false ≫ sBMorph k = Spec.map (CommRingCat.ofHom (algebraMap k (R0Ring k))) := by
  rw [sBMorph, ← Category.assoc, ιChart_π]
  change Spec.map (CommRingCat.ofHom (p4ToR0 k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (P4 k))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map; exact CommRingCat.hom_ext (RingHom.ext fun r => (p4ToR0 k).commutes r)

omit [IsAlgClosed k] [CharZero k] in
lemma ιChart_sB_true :
    ιChart k true ≫ sBMorph k = Spec.map (CommRingCat.ofHom (algebraMap k (R1Ring k))) := by
  rw [sBMorph, ← Category.assoc, ιChart_π]
  change Spec.map (CommRingCat.ofHom (p4ToR1 k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (P4 k))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map; exact CommRingCat.hom_ext (RingHom.ext fun r => (p4ToR1 k).commutes r)

omit [IsAlgClosed k] [CharZero k] in
lemma chart_covers (x : BScheme k) : ∃ (i : Bool) (y : blowupU k i), (ιChart k i).base y = x := by
  let 𝒰 := (blowupGlueData k).openCover
  obtain ⟨y, hy⟩ := 𝒰.covers x
  exact ⟨(𝒰.idx x).down, y, hy⟩

/-- `B` is an integral scheme. -/
instance instIsIntegralB : IsIntegral (BScheme k) := by
  have hInt0 : IsIntegral (blowupU k false) := by
    dsimp [blowupU]; exact isIntegral_of_isAffine_of_isDomain _
  have hInt1 : IsIntegral (blowupU k true) := by
    dsimp [blowupU]; exact isIntegral_of_isAffine_of_isDomain _
  have h0not : (0 : R0Ring k) ∉ Submonoid.powers (u0Elem k) := by
    rintro ⟨n, hn⟩; exact pow_ne_zero n (u0_ne_zero k) hn
  have hNontriv01 : Nontrivial (R01Ring k) :=
    ⟨⟨0, 1, fun h01 => h0not (by
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (u0Elem k)) (R01Ring k) 1).mp
          ((map_one (algebraMap (R0Ring k) (R01Ring k))).trans h01.symm)
      exact ⟨n, by simpa using hn⟩)⟩⟩
  have hNonempty01 : Nonempty (blowupV k (false, true)) := by
    dsimp [blowupV]; infer_instance
  -- Irreducibility: union of two irreducible open subsets with nonempty intersection
  have hU0_open : IsOpen (Set.range (ιChart k false).base) :=
    (ιChart k false).isOpenEmbedding.isOpen_range
  have hU1_open : IsOpen (Set.range (ιChart k true).base) :=
    (ιChart k true).isOpenEmbedding.isOpen_range
  have hU0_irr : IsIrreducible (Set.range (ιChart k false).base) :=
    (IrreducibleSpace.isIrreducible_univ (blowupU k false)).image _
      (ιChart k false).base.hom.continuous.continuousOn |> fun h => by simpa using h
  have hU1_irr : IsIrreducible (Set.range (ιChart k true).base) :=
    (IrreducibleSpace.isIrreducible_univ (blowupU k true)).image _
      (ιChart k true).base.hom.continuous.continuousOn |> fun h => by simpa using h
  obtain ⟨z01⟩ := hNonempty01
  let zB : BScheme k := (blowupF k false true ≫ ιChart k false).base z01
  have hzB0 : zB ∈ Set.range (ιChart k false).base := ⟨(blowupF k false true).base z01, rfl⟩
  have hzB1 : zB ∈ Set.range (ιChart k true).base := by
    refine ⟨(blowupT k false true ≫ blowupF k true false).base z01, ?_⟩
    change ((blowupT k false true ≫ blowupF k true false) ≫ ιChart k true).base z01 =
      (blowupF k false true ≫ ιChart k false).base z01
    exact congrFun (congrArg (fun h => h.base) ((blowupGlueData k).glue_condition ⟨false⟩ ⟨true⟩))
      z01
  have : IrreducibleSpace (BScheme k) :=
    { toNonempty := ⟨zB⟩
      isPreirreducible_univ := fun u v hu hv ⟨xu, _, hxu⟩ ⟨xv, _, hxv⟩ => by
        -- Wait: IsPreirreducible Set.univ means ∀ u v open, u ∩ v nonempty when u, v meet univ
        have hcov : ∀ y : BScheme k,
            y ∈ Set.range (ιChart k false).base ∨ y ∈ Set.range (ιChart k true).base := fun y => by
          obtain ⟨i, w, rfl⟩ := chart_covers k y
          cases i
          · exact Or.inl ⟨w, rfl⟩
          · exact Or.inr ⟨w, rfl⟩
        have h0u_or : ∀ w : BScheme k, w ∈ Set.range (ιChart k false).base → w ∈ u →
            zB ∈ closure u := fun w hw0 hwu => by
          by_contra hnot
          have hopen : IsOpen (closure u)ᶜ := isClosed_closure.isOpen_compl
          obtain ⟨q, _, hqu, hqc⟩ := hU0_irr.2 u (closure u)ᶜ hu hopen ⟨w, hw0, hwu⟩ ⟨zB, hzB0,
            hnot⟩
          exact hqc (subset_closure hqu)
        have h1u_or : ∀ w : BScheme k, w ∈ Set.range (ιChart k true).base → w ∈ u →
            zB ∈ closure u := fun w hw1 hwu => by
          by_contra hnot
          obtain ⟨q, _, hqu, hqc⟩ :=
            hU1_irr.2 u (closure u)ᶜ hu isClosed_closure.isOpen_compl ⟨w, hw1, hwu⟩ ⟨zB, hzB1, hnot⟩
          exact hqc (subset_closure hqu)
        have hzcl : zB ∈ closure u := by
          rcases hcov xu with h0 | h1
          · exact h0u_or xu h0 hxu
          · exact h1u_or xu h1 hxu
        rcases hcov xv with hxv0 | hxv1
        · have h0u : (Set.range (ιChart k false).base ∩ u).Nonempty := by
            obtain ⟨q, hqu, hq0⟩ := mem_closure_iff.mp hzcl _ hU0_open hzB0
            exact ⟨q, hqu, hq0⟩
          obtain ⟨q, _, hqu, hqv⟩ := hU0_irr.2 u v hu hv h0u ⟨xv, hxv0, hxv⟩
          exact ⟨q, trivial, hqu, hqv⟩
        · have h1u : (Set.range (ιChart k true).base ∩ u).Nonempty := by
            obtain ⟨q, hqu, hq1⟩ := mem_closure_iff.mp hzcl _ hU1_open hzB1
            exact ⟨q, hqu, hq1⟩
          obtain ⟨q, _, hqu, hqv⟩ := hU1_irr.2 u v hu hv h1u ⟨xv, hxv1, hxv⟩
          exact ⟨q, trivial, hqu, hqv⟩ }
  have : ∀ x : BScheme k, _root_.IsReduced ((BScheme k).presheaf.stalk x) := fun x => by
    obtain ⟨i, y, rfl⟩ := chart_covers k x
    have : IsIso ((ιChart k i).stalkMap y) := inferInstance
    let e : (BScheme k).presheaf.stalk ((ιChart k i).base y) ≃+* (blowupU k i).presheaf.stalk y :=
      ((ιChart k i).stalkMap y).hom |> fun _ => (asIso ((ιChart k i).stalkMap
        y)).commRingCatIsoToRingEquiv
    have : IsReduced ((blowupU k i).presheaf.stalk y) := by
      cases i
      · change IsReduced ((Spec (.of (R0Ring k))).presheaf.stalk y)
        let := instAlgebraSpecStalk (R0Ring k) y
        have := y.isPrime; have := spec_isLocalization_stalk (R0Ring k) y
        have : IsDomain ((Spec (.of (R0Ring k))).presheaf.stalk y) :=
          IsLocalization.isDomain_of_le_nonZeroDivisors _ y.asIdeal.primeCompl_le_nonZeroDivisors
        infer_instance
      · change IsReduced ((Spec (.of (R1Ring k))).presheaf.stalk y)
        let := instAlgebraSpecStalk (R1Ring k) y
        have := y.isPrime; have := spec_isLocalization_stalk (R1Ring k) y
        have : IsDomain ((Spec (.of (R1Ring k))).presheaf.stalk y) :=
          IsLocalization.isDomain_of_le_nonZeroDivisors _ y.asIdeal.primeCompl_le_nonZeroDivisors
        infer_instance
    exact ⟨fun a ⟨n, ha⟩ => e.injective <| by
      rw [map_zero]
      exact eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, ha, map_zero])⟩
  have : IsReduced (BScheme k) := isReduced_of_isReduced_stalk (BScheme k)
  exact isIntegral_of_irreducibleSpace_of_isReduced (BScheme k)

lemma isNormalScheme_B : OMA.S_mo_233482.IsNormalScheme (BScheme k) := by
  intro x
  obtain ⟨i, y, rfl⟩ := chart_covers k x
  let e : (BScheme k).presheaf.stalk ((ιChart k i).base y) ≃+* (blowupU k i).presheaf.stalk y :=
    (asIso ((ιChart k i).stalkMap y)).commRingCatIsoToRingEquiv
  have hic : IsIntegrallyClosed ((blowupU k i).presheaf.stalk y) := by
    cases i
    · exact isNormalScheme_spec (A := R0Ring k) y
    · exact isNormalScheme_spec (A := R1Ring k) y
  have : IsDomain ((blowupU k i).presheaf.stalk y) := by
    cases i
    · change IsDomain ((Spec (.of (R0Ring k))).presheaf.stalk y)
      let := instAlgebraSpecStalk (R0Ring k) y
      have := y.isPrime; have := spec_isLocalization_stalk (R0Ring k) y
      exact IsLocalization.isDomain_of_le_nonZeroDivisors _ y.asIdeal.primeCompl_le_nonZeroDivisors
    · change IsDomain ((Spec (.of (R1Ring k))).presheaf.stalk y)
      let := instAlgebraSpecStalk (R1Ring k) y
      have := y.isPrime; have := spec_isLocalization_stalk (R1Ring k) y
      exact IsLocalization.isDomain_of_le_nonZeroDivisors _ y.asIdeal.primeCompl_le_nonZeroDivisors
  have := hic
  exact isIntegrallyClosed_of_ringEquiv e.symm

instance instQuasiCompactSB : QuasiCompact (sBMorph k) := by
  have h0 : CompactSpace (blowupU k false) :=
    PrimeSpectrum.compactSpace (R := R0Ring k)
  have h1 : CompactSpace (blowupU k true) :=
    PrimeSpectrum.compactSpace (R := R1Ring k)
  have huniv : (Set.univ : Set (BScheme k)) =
      Set.range (ιChart k false).base ∪ Set.range (ιChart k true).base := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    obtain ⟨i, y, rfl⟩ := chart_covers k x
    cases i
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  have : CompactSpace (BScheme k) := ⟨by
    rw [huniv]
    exact (isCompact_range (ιChart k false).base.hom.continuous).union
      (isCompact_range (ιChart k true).base.hom.continuous)⟩
  exact ⟨fun U _ hUc => by
    by_cases hne : (U : Set (Spec (.of k))).Nonempty
    · have hUtop : (U : Set (Spec (.of k))) = Set.univ :=
        by
          ext p; simp only [Set.mem_univ, iff_true]
          rcases hne with ⟨q, hq⟩
          rwa [Subsingleton.elim p q]
      have hpre : ((sBMorph k).base ⁻¹' (U : Set (Spec (.of k)))) = Set.univ := by
        rw [hUtop]; rfl
      rw [hpre]; exact CompactSpace.isCompact_univ
    · have hUemp : (U : Set (Spec (.of k))) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hUemp, Set.preimage_empty]; exact isCompact_empty⟩

instance instLocallyOfFiniteTypeSB : LocallyOfFiniteType (sBMorph k) := by
  have hAff : ∀ i : (blowupGlueData k).openCover.I₀,
      IsAffine ((blowupGlueData k).openCover.X i) := by
    rintro ⟨i⟩
    cases i
    · change IsAffine (Spec (.of (R0Ring k))); infer_instance
    · change IsAffine (Spec (.of (R1Ring k))); infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType)
    (blowupGlueData k).openCover ?_
  rintro ⟨i⟩
  cases i
  · have hft : LocallyOfFiniteType (ιChart k false ≫ sBMorph k) := by
      rw [ιChart_sB_false]
      have : Algebra.FiniteType k (R0Ring k) :=
        Algebra.FiniteType.of_surjective
          (Ideal.Quotient.mkₐ k (Ideal.span {g0Poly k})) Ideal.Quotient.mk_surjective
      exact locallyOfFiniteType_spec_of_finiteType
    exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (ιChart k false ≫ sBMorph k) hft
  · have hft : LocallyOfFiniteType (ιChart k true ≫ sBMorph k) := by
      rw [ιChart_sB_true]
      have : Algebra.FiniteType k (R1Ring k) :=
        Algebra.FiniteType.of_surjective
          (Ideal.Quotient.mkₐ k (Ideal.span {g1Poly k})) Ideal.Quotient.mk_surjective
      exact locallyOfFiniteType_spec_of_finiteType
    exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (ιChart k true ≫ sBMorph k) hft

omit [IsAlgClosed k] [CharZero k] in
private lemma isClosedImmersion_offdiag_lift {R S V : Type u} [CommRing R] [CommRing S]
    [CommRing V] [Algebra k R] [Algebra k S] [Algebra k V]
    (i1 : Spec (.of R) ⟶ BScheme k) (i2 : Spec (.of S) ⟶ BScheme k)
    (hi1 : i1 ≫ sBMorph k = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (hi2 : i2 ≫ sBMorph k = Spec.map (CommRingCat.ofHom (algebraMap k S)))
    (α : R →ₐ[k] V) (β : S →ₐ[k] V)
    (hsurj : Function.Surjective (Algebra.TensorProduct.lift α β (fun _ _ => mul_comm _ _)))
    (f1 : Spec (.of V) ⟶ Spec (.of R)) (f2 : Spec (.of V) ⟶ Spec (.of S))
    (hf1 : f1 = Spec.map (CommRingCat.ofHom α.toRingHom))
    (hf2 : f2 = Spec.map (CommRingCat.ofHom β.toRingHom))
    (hw : f1 ≫ i1 ≫ sBMorph k = f2 ≫ i2 ≫ sBMorph k) :
    IsClosedImmersion (pullback.lift f1 f2 hw) := by
  let mult : TensorProduct k R S →ₐ[k] V :=
    Algebra.TensorProduct.lift α β (fun _ _ => mul_comm _ _)
  let isoL : pullback (i1 ≫ sBMorph k) (i2 ≫ sBMorph k) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))
        (Spec.map (CommRingCat.ofHom (algebraMap k S))) :=
    pullback.congrHom hi1 hi2
  let isoT : pullback (i1 ≫ sBMorph k) (i2 ≫ sBMorph k) ≅
      Spec (.of (TensorProduct k R S)) :=
    isoL ≪≫ pullbackSpecIso k R S
  have hiso_fst : isoT.inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft
        (R := k) (S := k) (A := R) (B := S)).toRingHom) := by
    change ((pullbackSpecIso k R S).inv ≫ isoL.inv) ≫ pullback.fst _ _ = _
    have hL : isoL.inv ≫ pullback.fst _ _ = pullback.fst _ _ :=
      (Iso.inv_comp_eq isoL).mpr ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm
    rw [Category.assoc, hL]; exact pullbackSpecIso_inv_fst k R S
  have hiso_snd : isoT.inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := S)).toRingHom) := by
    change ((pullbackSpecIso k R S).inv ≫ isoL.inv) ≫ pullback.snd _ _ = _
    have hL : isoL.inv ≫ pullback.snd _ _ = pullback.snd _ _ :=
      (Iso.inv_comp_eq isoL).mpr ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
    rw [Category.assoc, hL]; exact pullbackSpecIso_inv_snd k R S
  let v : Spec (.of V) ⟶ pullback (i1 ≫ sBMorph k) (i2 ≫ sBMorph k) := pullback.lift f1 f2 hw
  have hfac : v ≫ isoT.hom = Spec.map (CommRingCat.ofHom mult.toRingHom) := by
    apply (cancel_mono isoT.inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans
        (Eq.trans ?_ (Category.assoc (Spec.map (CommRingCat.ofHom mult.toRingHom)) isoT.inv _).symm)
      rw [hiso_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf1]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => by
        let hc : ∀ x y, Commute (α x) (β y) := fun _ _ => mul_comm _ _
        change α a = (Algebra.TensorProduct.lift α β hc) (a ⊗ₜ[k] 1)
        exact ((Algebra.TensorProduct.lift_tmul α β hc a 1).trans
          (by rw [map_one, mul_one])).symm))
    · refine (pullback.lift_snd _ _ _).trans
        (Eq.trans ?_ (Category.assoc (Spec.map (CommRingCat.ofHom mult.toRingHom)) isoT.inv _).symm)
      rw [hiso_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf2]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => by
        let hc : ∀ x y, Commute (α x) (β y) := fun _ _ => mul_comm _ _
        change β b = (Algebra.TensorProduct.lift α β hc) (1 ⊗ₜ[k] b)
        exact ((Algebra.TensorProduct.lift_tmul α β hc 1 b).trans
          (by rw [map_one, one_mul])).symm))
  have : IsClosedImmersion (v ≫ isoT.hom) := by
    rw [hfac]; exact IsClosedImmersion.spec_of_surjective _ hsurj
  have hv : v = (v ≫ isoT.hom) ≫ isoT.inv := by simp
  change IsClosedImmersion v; rw [hv]; infer_instance

instance instIsSeparatedSB : IsSeparated (sBMorph k) := by
  constructor
  let Pprod := pullback (sBMorph k) (sBMorph k)
  let gChart : ∀ p : Bool × Bool,
      pullback (ιChart k p.1 ≫ sBMorph k) (ιChart k p.2 ≫ sBMorph k) ⟶ Pprod :=
    fun p => pullback.map _ _ _ _ (ιChart k p.1) (ιChart k p.2) (𝟙 _)
      (by simp) (by simp)
  have hgOpen : ∀ p : Bool × Bool, IsOpenImmersion (gChart p) := fun p => by
    dsimp [gChart]; infer_instance
  let Wopen : Bool × Bool → Pprod.Opens := fun p => (gChart p).opensRange
  have hWtop : ⨆ p : Bool × Bool, Wopen p = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [TopologicalSpace.Opens.mem_iSup]
    let 𝒞 := Scheme.Pullback.openCoverOfLeftRight
      (blowupGlueData k).openCover (blowupGlueData k).openCover (sBMorph k) (sBMorph k)
    let idx := 𝒞.idx z
    refine ⟨(idx.1.down, idx.2.down), ?_⟩
    obtain ⟨w, hw⟩ := 𝒞.covers z
    exact ⟨w, hw⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _ hWtop]
  intro p
  -- Check that pullback of Δ_{sB} along gChart p is a closed immersion
  suffices hpb : IsClosedImmersion (pullback.snd (pullback.diagonal (sBMorph k)) (gChart p)) by
    have hiso := morphismRestrictOpensRange (pullback.diagonal (sBMorph k)) (gChart p)
    exact (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion) hiso).mpr hpb
  -- Identify pullback of Δ_{sB} along gChart p with intersection V(p.1, p.2) ⟶ W_{p.1} ×_k W_{p.2}
  have hgc : blowupF k p.1 p.2 ≫ ιChart k p.1 =
      blowupT k p.1 p.2 ≫ blowupF k p.2 p.1 ≫ ιChart k p.2 :=
    ((blowupGlueData k).glue_condition ⟨p.1⟩ ⟨p.2⟩).symm
  let vToChart : blowupV k p ⟶ pullback (ιChart k p.1 ≫ sBMorph k) (ιChart k p.2 ≫ sBMorph k) :=
    pullback.lift (blowupF k p.1 p.2) (blowupT k p.1 p.2 ≫ blowupF k p.2 p.1) (by
      simp only [← Category.assoc]; rw [Category.assoc (blowupT k p.1 p.2), ← hgc])
  have hsq : IsPullback
      (blowupF k p.1 p.2 ≫ ιChart k p.1) vToChart
      (pullback.diagonal (sBMorph k)) (gChart p) := by
    refine ⟨⟨by
      apply pullback.hom_ext
      · simp only [vToChart, gChart, Category.assoc, pullback.diagonal_fst,
          pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
      · simp only [vToChart, gChart, Category.assoc, pullback.diagonal_snd,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, hgc]⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s =>
          -- s.fst : T ⟶ B, s.snd : T ⟶ W_{p.1} ×_k W_{p.2} with s.snd ≫ fst ≫ ι_{p.1} = s.fst
          -- and s.snd ≫ snd ≫ ι_{p.2} = s.fst, so factors through pullback (ι p.1) (ι p.2) = V p!
          let l0 : s.pt ⟶ pullback (ιChart k p.1) (ιChart k p.2) :=
            pullback.lift (s.snd ≫ pullback.fst _ _) (s.snd ≫ pullback.snd _ _) (by
              have h1 := s.condition =≫ pullback.fst (sBMorph k) (sBMorph k)
              have h2 := s.condition =≫ pullback.snd (sBMorph k) (sBMorph k)
              simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
                gChart, pullback.lift_fst, pullback.lift_snd] at h1 h2
              exact h1.symm.trans h2)
          l0 ≫ ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).lift
            (PullbackCone.mk (pullback.fst _ _) (pullback.snd _ _) pullback.condition))
        (fun s => by
          have h1 := s.condition =≫ pullback.fst (sBMorph k) (sBMorph k)
          simp only [Category.assoc, pullback.diagonal_fst, gChart, pullback.lift_fst] at h1
          let cMk := PullbackCone.mk (pullback.fst (ιChart k p.1) (ιChart k p.2))
            (pullback.snd _ _) pullback.condition
          let liftV : pullback (ιChart k p.1) (ιChart k p.2) ⟶ blowupV k p :=
            ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).lift cMk
          have hfac : liftV ≫ blowupF k p.1 p.2 = pullback.fst (ιChart k p.1) (ιChart k p.2) :=
            ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).fac cMk WalkingCospan.left
          have hfac' : ∀ {W : Scheme.{u}} (q : W ⟶ pullback (ιChart k p.1) (ιChart k p.2)),
              (q ≫ liftV) ≫ blowupF k p.1 p.2 ≫ ιChart k p.1 =
                q ≫ pullback.fst (ιChart k p.1) (ιChart k p.2) ≫ ιChart k p.1 := fun q => by
            rw [Category.assoc, ← Category.assoc liftV, hfac]
          refine (hfac' _).trans ?_
          have h2 := s.condition =≫ pullback.snd (sBMorph k) (sBMorph k)
          simp only [Category.assoc, pullback.diagonal_snd, gChart, pullback.lift_snd] at h2
          have hl : pullback.lift (s.snd ≫ pullback.fst _ _) (s.snd ≫ pullback.snd _ _)
              (by simp only [Category.assoc]; exact h1.symm.trans h2) ≫
              pullback.fst (ιChart k p.1) (ιChart k p.2) =
              s.snd ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
          rw [← Category.assoc, hl]; exact h1.symm)
        (fun s => by
          let cMk := PullbackCone.mk (pullback.fst (ιChart k p.1) (ιChart k p.2))
            (pullback.snd _ _) pullback.condition
          let liftV : pullback (ιChart k p.1) (ιChart k p.2) ⟶ blowupV k p :=
            ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).lift cMk
          have hfacL : liftV ≫ blowupF k p.1 p.2 = pullback.fst (ιChart k p.1) (ιChart k p.2) :=
            ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).fac cMk WalkingCospan.left
          have hfacR : liftV ≫ blowupT k p.1 p.2 ≫ blowupF k p.2 p.1 =
              pullback.snd (ιChart k p.1) (ιChart k p.2) :=
            ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).fac cMk WalkingCospan.right
          have hL' : ∀ {W : Scheme.{u}} (q : W ⟶ pullback (ιChart k p.1) (ιChart k p.2)),
              (q ≫ liftV) ≫ vToChart ≫ pullback.fst _ _ = q ≫ pullback.fst _ _ := fun q => by
            rw [pullback.lift_fst, Category.assoc, hfacL]
          have hR' : ∀ {W : Scheme.{u}} (q : W ⟶ pullback (ιChart k p.1) (ιChart k p.2)),
              (q ≫ liftV) ≫ vToChart ≫ pullback.snd _ _ = q ≫ pullback.snd _ _ := fun q => by
            rw [pullback.lift_snd, Category.assoc, hfacR]
          apply pullback.hom_ext
          · rw [Category.assoc]; exact (hL' _).trans (pullback.lift_fst _ _ _)
          · rw [Category.assoc]; exact (hR' _).trans (pullback.lift_snd _ _ _))
        (fun s m _ hm2 => by
          have : IsOpenImmersion (blowupF k p.1 p.2) := (blowupGlueData k).f_open ⟨p.1⟩ ⟨p.2⟩
          rw [← cancel_mono (blowupF k p.1 p.2)]
          have h2 := hm2 =≫ pullback.fst (ιChart k p.1 ≫ sBMorph k) (ιChart k p.2 ≫ sBMorph k)
          simp only [vToChart, Category.assoc, pullback.lift_fst] at h2
          let cMk := PullbackCone.mk (pullback.fst (ιChart k p.1) (ιChart k p.2))
            (pullback.snd _ _) pullback.condition
          let liftV : pullback (ιChart k p.1) (ιChart k p.2) ⟶ blowupV k p :=
            ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).lift cMk
          have hfacL : liftV ≫ blowupF k p.1 p.2 = pullback.fst (ιChart k p.1) (ιChart k p.2) :=
            ((blowupGlueData k).vPullbackConeIsLimit ⟨p.1⟩ ⟨p.2⟩).fac cMk WalkingCospan.left
          have hL' : ∀ {W : Scheme.{u}} (q : W ⟶ pullback (ιChart k p.1) (ιChart k p.2)),
              (q ≫ liftV) ≫ blowupF k p.1 p.2 = q ≫ pullback.fst _ _ := fun q => by
            rw [Category.assoc, hfacL]
          rw [h2]; exact ((hL' _).trans (pullback.lift_fst _ _ _)).symm)⟩⟩
  suffices hv : IsClosedImmersion vToChart by
    let iso : pullback (pullback.diagonal (sBMorph k)) (gChart p) ≅ blowupV k p :=
      hsq.isoPullback.symm
    have hcomp : iso.hom ≫ vToChart = pullback.snd _ _ := hsq.isoPullback_inv_snd
    rw [← hcomp]
    have : IsClosedImmersion vToChart := hv; infer_instance
  rcases p with ⟨i, j⟩
  cases i <;> cases j
  · -- (false, false): diagonal of affine morphism Spec R0 ⟶ Spec k
    have heq : vToChart = pullback.diagonal (ιChart k false ≫ sBMorph k) := by
      apply pullback.hom_ext
      · refine (pullback.lift_fst _ _ _).trans ?_
        exact (pullback.diagonal_fst (ιChart k false ≫ sBMorph k)).symm
      · refine (pullback.lift_snd _ _ _).trans ?_
        exact (blowupF_comp_id_false k _).trans
          (pullback.diagonal_snd (ιChart k false ≫ sBMorph k)).symm
    rw [heq, ιChart_sB_false]
    exact IsSeparated.isClosedImmersion_diagonal (f :=
      Spec.map (CommRingCat.ofHom (algebraMap k (R0Ring k))))
  · -- (false, true): Spec R01 ⟶ Spec R0 ×_k Spec R1 from surjective R0 ⊗_k R1 → R01
    let α0 : R0Ring k →ₐ[k] R01Ring k := IsScalarTower.toAlgHom k (R0Ring k) (R01Ring k)
    let α1 : R1Ring k →ₐ[k] R01Ring k :=
      { toRingHom := (r10ToR01 k).comp (algebraMap (R1Ring k) (R10Ring k))
        commutes' := fun r => by
          change r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) (algebraMap k (R1Ring k) r)) =
            algebraMap k (R01Ring k) r
          rw [IsScalarTower.algebraMap_apply k (R0Ring k) (R01Ring k),
            ← (p4ToR1 k).commutes r, ← (p4ToR0 k).commutes r]
          dsimp only [r10ToR01]; rw [IsLocalization.Away.lift_eq, r1Lift_p4]; rfl }
    have hsurj : Function.Surjective
        (Algebra.TensorProduct.lift α0 α1 (fun _ _ => mul_comm _ _)) := fun x => by
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hax⟩ :=
        IsLocalization.surj (Submonoid.powers (u0Elem k)) x
      refine ⟨a ⊗ₜ[k] (v1Elem k ^ n), ?_⟩
      have hv : α1 (v1Elem k) = IsLocalization.Away.invSelf (u0Elem k) := by
        change r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) (v1Elem k)) = _
        dsimp only [r10ToR01]; rw [IsLocalization.Away.lift_eq, r1Lift_v1]
      have hu : IsUnit (algebraMap (R0Ring k) (R01Ring k) (u0Elem k ^ n)) :=
        IsLocalization.map_units (M := Submonoid.powers (u0Elem k))
          (R01Ring k) ⟨u0Elem k ^ n, n, rfl⟩
      apply hu.mul_right_cancel
      have htm : (Algebra.TensorProduct.lift α0 α1 (fun _ _ => mul_comm _ _))
          (a ⊗ₜ[k] (v1Elem k ^ n)) = α0 a * α1 (v1Elem k ^ n) :=
        Algebra.TensorProduct.lift_tmul α0 α1 (fun _ _ => mul_comm _ _) a (v1Elem k ^ n)
      rw [htm, map_pow, hv, mul_assoc, map_pow, ← mul_pow]
      have hmul : IsLocalization.Away.invSelf (u0Elem k) *
          algebraMap (R0Ring k) (R01Ring k) (u0Elem k) = 1 := by
        rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (u0Elem k)
      rw [hmul, one_pow, mul_one, ← map_pow]; exact hax.symm
    have hmap1 : blowupT k false true ≫ blowupF k true false =
        Spec.map (CommRingCat.ofHom α1.toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom (algebraMap (R1Ring k) (R10Ring k)))
        (CommRingCat.ofHom (r10ToR01 k))).symm
    exact isClosedImmersion_offdiag_lift k (ιChart k false) (ιChart k true)
      (ιChart_sB_false k) (ιChart_sB_true k) α0 α1 hsurj
      (blowupF k false true) (blowupT k false true ≫ blowupF k true false) rfl hmap1 _
  · -- (true, false): symmetric Spec R10 ⟶ Spec R1 ×_k Spec R0 from surjective R1 ⊗_k R0 → R10
    let α1 : R1Ring k →ₐ[k] R10Ring k := IsScalarTower.toAlgHom k (R1Ring k) (R10Ring k)
    let α0 : R0Ring k →ₐ[k] R10Ring k :=
      { toRingHom := (r01ToR10 k).comp (algebraMap (R0Ring k) (R01Ring k))
        commutes' := fun r => by
          change r01ToR10 k (algebraMap (R0Ring k) (R01Ring k) (algebraMap k (R0Ring k) r)) =
            algebraMap k (R10Ring k) r
          rw [IsScalarTower.algebraMap_apply k (R1Ring k) (R10Ring k),
            ← (p4ToR0 k).commutes r, ← (p4ToR1 k).commutes r]
          dsimp only [r01ToR10]; rw [IsLocalization.Away.lift_eq, r0Lift_p4]; rfl }
    have hsurj : Function.Surjective
        (Algebra.TensorProduct.lift α1 α0 (fun _ _ => mul_comm _ _)) := fun x => by
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hax⟩ :=
        IsLocalization.surj (Submonoid.powers (v1Elem k)) x
      refine ⟨a ⊗ₜ[k] (u0Elem k ^ n), ?_⟩
      have hu0 : α0 (u0Elem k) = IsLocalization.Away.invSelf (v1Elem k) := by
        change r01ToR10 k (algebraMap (R0Ring k) (R01Ring k) (u0Elem k)) = _
        dsimp only [r01ToR10]; rw [IsLocalization.Away.lift_eq, r0Lift_u0]
      have hv : IsUnit (algebraMap (R1Ring k) (R10Ring k) (v1Elem k ^ n)) :=
        IsLocalization.map_units (M := Submonoid.powers (v1Elem k))
          (R10Ring k) ⟨v1Elem k ^ n, n, rfl⟩
      apply hv.mul_right_cancel
      have htm : (Algebra.TensorProduct.lift α1 α0 (fun _ _ => mul_comm _ _))
          (a ⊗ₜ[k] (u0Elem k ^ n)) = α1 a * α0 (u0Elem k ^ n) :=
        Algebra.TensorProduct.lift_tmul α1 α0 (fun _ _ => mul_comm _ _) a (u0Elem k ^ n)
      rw [htm, map_pow, hu0, mul_assoc, map_pow, ← mul_pow]
      have hmul : IsLocalization.Away.invSelf (v1Elem k) *
          algebraMap (R1Ring k) (R10Ring k) (v1Elem k) = 1 := by
        rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (v1Elem k)
      rw [hmul, one_pow, mul_one, ← map_pow]; exact hax.symm
    have hmap0 : blowupT k true false ≫ blowupF k false true =
        Spec.map (CommRingCat.ofHom α0.toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom (algebraMap (R0Ring k) (R01Ring k)))
        (CommRingCat.ofHom (r01ToR10 k))).symm
    exact isClosedImmersion_offdiag_lift k (ιChart k true) (ιChart k false)
      (ιChart_sB_true k) (ιChart_sB_false k) α1 α0 hsurj
      (blowupF k true false) (blowupT k true false ≫ blowupF k false true) rfl hmap0 _
  · -- (true, true): diagonal of affine morphism Spec R1 ⟶ Spec k
    have heq : vToChart = pullback.diagonal (ιChart k true ≫ sBMorph k) := by
      apply pullback.hom_ext
      · refine (pullback.lift_fst _ _ _).trans ?_
        exact (pullback.diagonal_fst (ιChart k true ≫ sBMorph k)).symm
      · refine (pullback.lift_snd _ _ _).trans ?_
        exact (blowupF_comp_id_true k _).trans
          (pullback.diagonal_snd (ιChart k true ≫ sBMorph k)).symm
    rw [heq, ιChart_sB_true]
    exact IsSeparated.isClosedImmersion_diagonal (f :=
      Spec.map (CommRingCat.ofHom (algebraMap k (R1Ring k))))

private lemma isEffectiveCartierPullback_π :
    OMA.S_mo_233482.IsEffectiveCartierPullback (iZMorph k) (πMorph k) := by
  let Utop : (XScheme k).affineOpens := ⟨⊤, isAffineOpen_top (XScheme k)⟩
  intro b
  obtain ⟨i, y, rfl⟩ := chart_covers k b
  let Vi : (BScheme k).affineOpens :=
    ⟨(ιChart k i).opensRange, isAffineOpen_opensRange (ιChart k i)⟩
  have haffU : IsAffine (blowupU k i) := by cases i <;> (dsimp [blowupU]; infer_instance)
  have := haffU
  have hres : (πMorph k).appLE Utop.1 Vi.1 (fun _ _ => trivial) ≫
      (ιChart k i).appLE Vi.1 ⊤ (fun z _ => ⟨z, rfl⟩) = (πChart k i).appTop := by
    exact (Scheme.Hom.appLE_comp_appLE (ιChart k i) (πMorph k) Utop.1 Vi.1 ⊤
      (fun _ _ => trivial) (fun z _ => ⟨z, rfl⟩)).trans
      (by rw [ιChart_π]; exact (πChart k i).app_eq_appLE.symm)
  have : IsIso ((ιChart k i).appLE Vi.1 ⊤ (fun z _ => ⟨z, rfl⟩)) := by
    have : (ιChart k i).appLE Vi.1 ⊤ (fun z _ => ⟨z, rfl⟩) =
        (BScheme k).presheaf.map (eqToHom (ιChart k i).image_top_eq_opensRange).op ≫
          ((ιChart k i).appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rw [this]; exact IsIso.comp_isIso
  let eRing : Γ(BScheme k, Vi.1) ≃+* Γ(blowupU k i, ⊤) :=
    (asIso ((ιChart k i).appLE Vi.1 ⊤ (fun z _ => ⟨z, rfl⟩))).commRingCatIsoToRingEquiv
  cases i
  · let e0 : Γ(BScheme k, Vi.1) ≃+* R0Ring k :=
      eRing.trans (Scheme.ΓSpecIso (.of (R0Ring k))).commRingCatIsoToRingEquiv
    let a : Γ(BScheme k, Vi.1) := e0.symm (p4ToR0 k (f1Poly k))
    have han : a ∈ nonZeroDivisors Γ(BScheme k, Vi.1) := by
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun x hx => e0.injective ?_, fun x hx => e0.injective ?_⟩
      · have : e0 a * e0 x = 0 := by rw [← map_mul, hx, map_zero]
        simp only [a, e0.apply_symm_apply] at this
        exact ((mul_eq_zero.mp this).resolve_left (p4ToR0_f1_ne_zero k)).trans (map_zero e0).symm
      · have : e0 x * e0 a = 0 := by rw [← map_mul, hx, map_zero]
        simp only [a, e0.apply_symm_apply] at this
        exact ((mul_eq_zero.mp this).resolve_right (p4ToR0_f1_ne_zero k)).trans (map_zero e0).symm
    refine ⟨Utop, Vi, fun _ _ => trivial, a, ⟨y, rfl⟩, han, ?_⟩
    have hinj : ∀ I J : Ideal Γ(BScheme k, Vi.1),
        Ideal.map e0.toRingHom I = Ideal.map e0.toRingHom J → I = J := fun I J h => by
      have := congrArg (Ideal.map e0.symm.toRingHom) h
      simpa [Ideal.map_map] using this
    apply hinj
    rw [iZ_ker_top, Ideal.map_map, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      show e0.toRingHom a = p4ToR0 k (f1Poly k) from e0.apply_symm_apply _]
    have hcomp : ((e0.toRingHom.comp ((πMorph k).appLE Utop.1 Vi.1 (fun _ _ => trivial)).hom).comp
        (Scheme.ΓSpecIso (.of (P4 k))).inv.hom) = (p4ToR0 k).toRingHom := by
      refine RingHom.ext fun p => ?_
      change (Scheme.ΓSpecIso (.of (R0Ring k))).hom
        (((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
          ((πMorph k).appLE Utop.1 Vi.1 (fun _ _ => trivial) ≫
            (ιChart k false).appLE Vi.1 ⊤ (fun z _ => ⟨z, rfl⟩))) p) = p4ToR0 k p
      have h1 :=
        congrArg (fun q => (Scheme.ΓSpecIso (.of (R0Ring k))).hom (((Scheme.ΓSpecIso (.of (P4
        k))).inv ≫ q) p)) hres
      have h2 := congrArg (fun q => (Scheme.ΓSpecIso (.of (R0Ring k))).hom (q p))
        (πChart_false_appTop k)
      exact h1.trans (h2.trans (by
        change ((Scheme.ΓSpecIso (.of (R0Ring k))).inv ≫
          (Scheme.ΓSpecIso (.of (R0Ring k))).hom) (p4ToR0 k p) = _
        rw [Iso.inv_hom_id]; rfl))
    rw [hcomp, ZIdeal, Ideal.map_span, Set.image_pair]
    refine le_antisymm ?_ (Ideal.span_mono (by simp))
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.subset_span rfl
    · change p4ToR0 k (f2Poly k) ∈ Ideal.span {p4ToR0 k (f1Poly k)}
      rw [← u0_mul_f1 k]; exact Ideal.mem_span_singleton.mpr ⟨u0Elem k, mul_comm _ _⟩
  · let e1 : Γ(BScheme k, Vi.1) ≃+* R1Ring k :=
      eRing.trans (Scheme.ΓSpecIso (.of (R1Ring k))).commRingCatIsoToRingEquiv
    let a : Γ(BScheme k, Vi.1) := e1.symm (p4ToR1 k (f2Poly k))
    have han : a ∈ nonZeroDivisors Γ(BScheme k, Vi.1) := by
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun x hx => e1.injective ?_, fun x hx => e1.injective ?_⟩
      · have : e1 a * e1 x = 0 := by rw [← map_mul, hx, map_zero]
        simp only [a, e1.apply_symm_apply] at this
        exact ((mul_eq_zero.mp this).resolve_left (p4ToR1_f2_ne_zero k)).trans (map_zero e1).symm
      · have : e1 x * e1 a = 0 := by rw [← map_mul, hx, map_zero]
        simp only [a, e1.apply_symm_apply] at this
        exact ((mul_eq_zero.mp this).resolve_right (p4ToR1_f2_ne_zero k)).trans (map_zero e1).symm
    refine ⟨Utop, Vi, fun _ _ => trivial, a, ⟨y, rfl⟩, han, ?_⟩
    have hinj : ∀ I J : Ideal Γ(BScheme k, Vi.1),
        Ideal.map e1.toRingHom I = Ideal.map e1.toRingHom J → I = J := fun I J h => by
      have := congrArg (Ideal.map e1.symm.toRingHom) h
      simpa [Ideal.map_map] using this
    apply hinj
    rw [iZ_ker_top, Ideal.map_map, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      show e1.toRingHom a = p4ToR1 k (f2Poly k) from e1.apply_symm_apply _]
    have hcomp : ((e1.toRingHom.comp ((πMorph k).appLE Utop.1 Vi.1 (fun _ _ => trivial)).hom).comp
        (Scheme.ΓSpecIso (.of (P4 k))).inv.hom) = (p4ToR1 k).toRingHom := by
      refine RingHom.ext fun p => ?_
      change (Scheme.ΓSpecIso (.of (R1Ring k))).hom
        (((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
          ((πMorph k).appLE Utop.1 Vi.1 (fun _ _ => trivial) ≫
            (ιChart k true).appLE Vi.1 ⊤ (fun z _ => ⟨z, rfl⟩))) p) = p4ToR1 k p
      have h1 :=
        congrArg (fun q => (Scheme.ΓSpecIso (.of (R1Ring k))).hom (((Scheme.ΓSpecIso (.of (P4
        k))).inv ≫ q) p)) hres
      have h2 := congrArg (fun q => (Scheme.ΓSpecIso (.of (R1Ring k))).hom (q p))
        (πChart_true_appTop k)
      exact h1.trans (h2.trans (by
        change ((Scheme.ΓSpecIso (.of (R1Ring k))).inv ≫
          (Scheme.ΓSpecIso (.of (R1Ring k))).hom) (p4ToR1 k p) = _
        rw [Iso.inv_hom_id]; rfl))
    rw [hcomp, ZIdeal, Ideal.map_span, Set.image_pair]
    refine le_antisymm ?_ (Ideal.span_mono (by simp))
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · change p4ToR1 k (f1Poly k) ∈ Ideal.span {p4ToR1 k (f2Poly k)}
      rw [← v1_mul_f2 k]; exact Ideal.mem_span_singleton.mpr ⟨v1Elem k, mul_comm _ _⟩
    · exact Ideal.subset_span rfl

omit [IsAlgClosed k] [CharZero k] in
private lemma isBlowup_affine_uniq {T : Scheme.{u}} (g : T ⟶ XScheme k)
    (W : T.affineOpens) (b c1 c2 r1 r2 : Γ(T, W.1))
    (hbn : b ∈ nonZeroDivisors Γ(T, W.1))
    (hc1 : ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
      g.appLE ⊤ W.1 (fun _ _ => trivial)).hom (f1Poly k) = b * c1)
    (hc2 : ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
      g.appLE ⊤ W.1 (fun _ _ => trivial)).hom (f2Poly k) = b * c2)
    (hrc1 : r1 * c1 + r2 * c2 = 1) :
    ∀ l₁ l₂ : W.1.toScheme ⟶ BScheme k,
      l₁ ≫ πMorph k = W.1.ι ≫ g → l₂ ≫ πMorph k = W.1.ι ≫ g → l₁ = l₂ := by
  let S := Γ(T, W.1)
  let φ : P4 k →+* S := ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
    g.appLE ⊤ W.1 (fun _ _ => trivial)).hom
  intro l₁ l₂ hl₁ hl₂
  -- Work on W.2.isoSpec : W.1.toScheme ≅ Spec (.of S), and cover by basic opens D(c_1), D(c_2)
  let D : Bool → W.1.toScheme.Opens
    | false => W.1.ι ⁻¹ᵁ T.basicOpen c1
    | true => W.1.ι ⁻¹ᵁ T.basicOpen c2
  have hD_cov : ∀ i : Bool, ∀ l : W.1.toScheme ⟶ BScheme k,
      l ≫ πMorph k = W.1.ι ≫ g → l ⁻¹ᵁ (ιChart k i).opensRange ≤ D i := by
    intro i l hl z hz
    let Uli := l ⁻¹ᵁ (ιChart k i).opensRange
    have : IsAffine W.1.toScheme := W.2
    obtain ⟨f0, hf0_sub, hzf0⟩ : ∃ f0 : S,
        W.1.ι ⁻¹ᵁ T.basicOpen f0 ≤ Uli ∧ z ∈ W.1.ι ⁻¹ᵁ T.basicOpen f0 := by
      obtain ⟨B, ⟨f', rfl⟩, hzB', hB'⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen W.1.toScheme) hz
      let f0 : S := W.1.topIso.hom f'
      have hf' : f' = W.1.topIso.inv f0 := (Iso.hom_inv_id_apply W.1.topIso f').symm
      have heq : W.1.toScheme.basicOpen f' = W.1.ι ⁻¹ᵁ T.basicOpen f0 := by
        rw [hf', ← W.1.ι.preimage_image_eq (W.1.toScheme.basicOpen (W.1.topIso.inv f0)),
          Scheme.Opens.ι_image_basicOpen_topIso_inv W.1 f0]
      exact ⟨f0, heq ▸ hB', heq ▸ hzB'⟩
    let Df0 : T.Opens := T.basicOpen f0
    have hDf0_le : Df0 ≤ W.1 := T.basicOpen_le f0
    let Af := Γ(T, Df0)
    let ρf : S →+* Af := (T.presheaf.map (homOfLE hDf0_le).op).hom
    let : Algebra S Af := ρf.toAlgebra
    have : IsLocalization.Away f0 Af := W.2.isLocalization_basicOpen f0
    have hbf : ρf b ∈ nonZeroDivisors Af := away_mem_nonZeroDivisors f0 hbn
    let Df0W : W.1.toScheme.Opens := W.1.ι ⁻¹ᵁ Df0
    have hDf0W_U : Df0W ≤ l ⁻¹ᵁ (ιChart k i).opensRange := hf0_sub
    let gTop : Γ(blowupU k i, ⊤) ≅ Γ(BScheme k, (ιChart k i).opensRange) :=
      IsOpenImmersion.ΓIsoTop (ιChart k i)
    have hgTop_inv : gTop.inv =
        (ιChart k i).appLE (ιChart k i).opensRange ⊤ (fun y _ => ⟨y, rfl⟩) := by
      change (BScheme k).presheaf.map (eqToHom (ιChart k i).image_top_eq_opensRange).op ≫
        ((ιChart k i).appIso ⊤).hom = _
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    have hgTop_π : (πChart k i).appTop ≫ gTop.hom =
        (πMorph k).appLE ⊤ (ιChart k i).opensRange (fun _ _ => trivial) := by
      apply (cancel_mono gTop.inv).mp
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, hgTop_inv]
      exact ((Scheme.Hom.appLE_comp_appLE (ιChart k i) (πMorph k) ⊤
        (ιChart k i).opensRange ⊤ (fun _ _ => trivial) (fun z _ => ⟨z, rfl⟩)).trans
        (by rw [ιChart_π]; exact (πChart k i).app_eq_appLE.symm)).symm
    have hιDf0 : W.1.ι.appLE Df0 Df0W (fun _ h => h) =
        T.presheaf.map (homOfLE (inf_le_right : W.1.ι.opensRange ⊓ Df0 ≤ Df0)).op ≫
          (IsOpenImmersion.ΓIso W.1.ι Df0).inv := by
      rw [IsOpenImmersion.ΓIso_inv, Scheme.Hom.map_appLE]
    have heq_inf : W.1.ι.opensRange ⊓ Df0 = Df0 :=
      inf_eq_right.mpr (by rw [Scheme.Opens.opensRange_ι]; exact hDf0_le)
    have : IsIso (W.1.ι.appLE Df0 Df0W (fun _ h => h)) := by
      rw [hιDf0]
      have : IsIso (T.presheaf.map (homOfLE (inf_le_right : W.1.ι.opensRange ⊓ Df0 ≤ Df0)).op)
        := by
        rw [show homOfLE (inf_le_right : W.1.ι.opensRange ⊓ Df0 ≤ Df0) = eqToHom heq_inf from
          rfl]
        infer_instance
      exact IsIso.comp_isIso
    let mapUi : Γ(blowupU k i, ⊤) →+* Af :=
      (gTop.hom ≫ l.appLE (ιChart k i).opensRange Df0W hDf0W_U ≫
        inv (W.1.ι.appLE Df0 Df0W (fun _ h => h))).hom
    have hmapP : mapUi.comp (πChart k i).appTop.hom ∘
        (Scheme.ΓSpecIso (.of (P4 k))).inv.hom = ρf.comp φ := by
      have hchain : (πChart k i).appTop ≫ gTop.hom ≫
          l.appLE (ιChart k i).opensRange Df0W hDf0W_U ≫
          inv (W.1.ι.appLE Df0 Df0W (fun _ h => h)) =
          g.appLE ⊤ W.1 (fun _ _ => trivial) ≫
            T.presheaf.map (homOfLE (T.basicOpen_le f0)).op := by
        have hpl := Scheme.Hom.appLE_comp_appLE l (πMorph k) ⊤
          (ιChart k i).opensRange Df0W (fun _ _ => trivial) hDf0W_U
        rw [← Category.assoc, hgTop_π, ← Category.assoc, hpl, hl,
          ← Scheme.Hom.appLE_comp_appLE W.1.ι g ⊤ Df0 Df0W (fun _ _ => trivial) (fun _ h => h),
          Category.assoc, IsIso.hom_inv_id, Category.comp_id,
          ← Scheme.Hom.appLE_map (U := ⊤) (V := W.1) (e := fun _ _ => trivial) g
            (homOfLE hDf0_le).op]
      funext p
      exact congrArg (fun q => q ((Scheme.ΓSpecIso (.of (P4 k))).inv p)) hchain
    cases i
    · let ψ0 : R0Ring k →+* Af :=
        mapUi.comp (Scheme.ΓSpecIso (.of (R0Ring k))).inv.hom
      have hψp : ∀ p : P4 k, ψ0 (p4ToR0 k p) = ρf (φ p) := fun p => by
        have h := congrFun hmapP p
        change mapUi (((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (πChart k false).appTop) p) = _ at h
        rw [πChart_false_appTop] at h
        exact h
      have hrel := congrArg ψ0 (u0_mul_f1 k)
      rw [map_mul, hψp, hψp, hc1, hc2, map_mul, map_mul] at hrel
      have hcu : ψ0 (u0Elem k) * ρf c1 = ρf c2 := by
        exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hbf).2 _ (by linear_combination hrel))
      have hunit : IsUnit (ρf c1) := by
        refine IsUnit.of_mul_eq_one_right (ρf r1 + ρf r2 * ψ0 (u0Elem k)) ?_
        calc
          (ρf r1 + ρf r2 * ψ0 (u0Elem k)) * ρf c1
              = ρf r1 * ρf c1 + ρf r2 * (ψ0 (u0Elem k) * ρf c1) := by ring
          _ = ρf (r1 * c1 + r2 * c2) := by rw [hcu]; simp
          _ = 1 := by rw [hrc1, map_one]
      have hsub_c1 : Df0 ≤ T.basicOpen c1 := by
        have : T.basicOpen (ρf c1) = Df0 := T.basicOpen_of_isUnit hunit
        rw [T.basicOpen_res] at this
        exact le_of_inf_eq this
      exact hsub_c1 hzf0
    · let ψ1 : R1Ring k →+* Af :=
        mapUi.comp (Scheme.ΓSpecIso (.of (R1Ring k))).inv.hom
      have hψp : ∀ p : P4 k, ψ1 (p4ToR1 k p) = ρf (φ p) := fun p => by
        have h := congrFun hmapP p
        change mapUi (((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (πChart k true).appTop) p) = _ at h
        rw [πChart_true_appTop] at h
        exact h
      have hrel := congrArg ψ1 (v1_mul_f2 k)
      rw [map_mul, hψp, hψp, hc1, hc2, map_mul, map_mul] at hrel
      have hcv : ψ1 (v1Elem k) * ρf c2 = ρf c1 := by
        exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hbf).2 _ (by linear_combination hrel))
      have hunit : IsUnit (ρf c2) := by
        refine IsUnit.of_mul_eq_one_right (ρf r1 * ψ1 (v1Elem k) + ρf r2) ?_
        calc
          (ρf r1 * ψ1 (v1Elem k) + ρf r2) * ρf c2
              = ρf r1 * (ψ1 (v1Elem k) * ρf c2) + ρf r2 * ρf c2 := by ring
          _ = ρf (r1 * c1 + r2 * c2) := by rw [hcv]; simp
          _ = 1 := by rw [hrc1, map_one]
      have hsub_c2 : Df0 ≤ T.basicOpen c2 := by
        have : T.basicOpen (ρf c2) = Df0 := T.basicOpen_of_isUnit hunit
        rw [T.basicOpen_res] at this
        exact le_of_inf_eq this
      exact hsub_c2 hzf0
  -- Exact uniqueness on each open T.basicOpen c_i ⊆ W.1
  have huniq_Di : ∀ i : Bool,
      let ci : S := if i = false then c1 else c2
      let Uci : W.1.toScheme.Opens := D i
      ∀ (m₁ m₂ : Uci.toScheme ⟶ blowupU k i),
        m₁ ≫ πChart k i = Uci.ι ≫ W.1.ι ≫ g →
        m₂ ≫ πChart k i = Uci.ι ≫ W.1.ι ≫ g → m₁ = m₂ := by
    intro i ci Uci m₁ m₂ hm₁ hm₂
    have hDci_le : T.basicOpen ci ≤ W.1 := T.basicOpen_le ci
    let Aci := Γ(T, T.basicOpen ci)
    let ρci : S →+* Aci := (T.presheaf.map (homOfLE hDci_le).op).hom
    let : Algebra S Aci := ρci.toAlgebra
    have : IsLocalization.Away ci Aci := W.2.isLocalization_basicOpen ci
    have hbci : ρci b ∈ nonZeroDivisors Aci := away_mem_nonZeroDivisors ci hbn
    have hciu : IsUnit (ρci ci) :=
      IsLocalization.map_units Aci (⟨ci, 1, pow_one ci⟩ : Submonoid.powers ci)
    let jIso : Uci.toScheme ≅ (T.basicOpen ci).toScheme :=
      IsOpenImmersion.isoOfRangeEq (Uci.ι ≫ W.1.ι) (T.basicOpen ci).ι (by
        ext w; rw [Scheme.Opens.range_ι]
        refine ⟨by rintro ⟨u, rfl⟩; cases i <;> exact u.2,
          fun hw => ⟨⟨⟨w, hDci_le hw⟩, ?_⟩, rfl⟩⟩
        cases i <;> exact hw)
    have haffU : IsAffine (blowupU k i) := by cases i <;> (dsimp [blowupU]; infer_instance)
    have := haffU
    rw [← cancel_epi jIso.inv]
    -- Two morphisms into an affine scheme are equal iff their appTop maps are equal!
    suffices happ : (jIso.inv ≫ m₁).appTop = (jIso.inv ≫ m₂).appTop by
      have haff_src : IsAffine (T.basicOpen ci).toScheme :=
        W.2.basicOpen ci
      exact ext_of_isAffine happ
    have hcomp_eq : ∀ m : Uci.toScheme ⟶ blowupU k i,
        m ≫ πChart k i = Uci.ι ≫ W.1.ι ≫ g →
        (Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (πChart k i).appTop ≫ (jIso.inv ≫ m).appTop ≫
          (T.basicOpen ci).topIso.hom = CommRingCat.ofHom (ρci.comp φ) := by
      intro m hm
      rw [← Category.assoc (πChart k i).appTop, ← Scheme.Hom.comp_appTop,
        Category.assoc jIso.inv, hm,
        show jIso.inv ≫ Uci.ι ≫ W.1.ι ≫ g = (T.basicOpen ci).ι ≫ g by
          rw [← Category.assoc Uci.ι, ← Category.assoc jIso.inv,
            IsOpenImmersion.isoOfRangeEq_inv_fac]]
      have hι_ci : (T.basicOpen ci).ι.appTop ≫ (T.basicOpen ci).topIso.hom =
          T.presheaf.map (homOfLE (le_top : T.basicOpen ci ≤ ⊤)).op := by
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        exact (T.presheaf.map_comp _ _).symm
      rw [Scheme.Hom.comp_appTop, Category.assoc, hι_ci]
      have happ : g.appTop ≫ T.presheaf.map (homOfLE (le_top : T.basicOpen ci ≤ ⊤)).op =
          g.appLE ⊤ W.1 (fun _ _ => trivial) ≫
            T.presheaf.map (homOfLE (T.basicOpen_le ci : T.basicOpen ci ≤ W.1)).op := by
        rw [Scheme.Hom.appTop, g.app_eq_appLE]
        exact (g.appLE_map _ _).trans (g.appLE_map _ _).symm
      change (Scheme.ΓSpecIso (.of (P4 k))).inv ≫
        (g.appTop ≫ T.presheaf.map (homOfLE _).op) = _
      rw [happ, ← Category.assoc]; rfl
    have hc_m1 := hcomp_eq m₁ hm₁
    have hc_m2 := hcomp_eq m₂ hm₂
    cases i
    · have hci_eq : ci = c1 := rfl
      let e0 := Scheme.ΓSpecIso (.of (R0Ring k))
      let ψm1 : R0Ring k →+* Aci :=
        (e0.inv ≫ (jIso.inv ≫ m₁).appTop ≫ (T.basicOpen ci).topIso.hom).hom
      let ψm2 : R0Ring k →+* Aci :=
        (e0.inv ≫ (jIso.inv ≫ m₂).appTop ≫ (T.basicOpen ci).topIso.hom).hom
      suffices hr : ψm1 = ψm2 by
        apply (cancel_epi e0.inv).mp
        apply (cancel_mono (T.basicOpen ci).topIso.hom).mp
        exact (Category.assoc _ _ _).trans
          ((CommRingCat.hom_ext hr).trans (Category.assoc _ _ _).symm)
      have hp1 : ψm1.comp (p4ToR0 k).toRingHom = ρci.comp φ :=
        RingHom.ext fun p => by
          have h := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hc_m1)) p
          rw [← Category.assoc, πChart_false_appTop] at h
          exact h
      have hp2 : ψm2.comp (p4ToR0 k).toRingHom = ρci.comp φ :=
        RingHom.ext fun p => by
          have h := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hc_m2)) p
          rw [← Category.assoc, πChart_false_appTop] at h
          exact h
      refine r0_hom_ext k (hp1.trans hp2.symm) ?_
      have h1 := congrArg ψm1 (u0_mul_f1 k)
      have h2 := congrArg ψm2 (u0_mul_f1 k)
      simp only [map_mul] at h1 h2
      have hf1_eq : ∀ ψ : R0Ring k →+* Aci, ψ.comp (p4ToR0 k).toRingHom = ρci.comp φ →
          ψ (p4ToR0 k (f1Poly k)) = ρci b * ρci ci := fun ψ hψ => by
        have := congrFun (congrArg DFunLike.coe hψ) (f1Poly k)
        exact this.trans (by change ρci (φ (f1Poly k)) = _; rw [hc1, hci_eq, map_mul])
      have hf2_eq : ∀ ψ : R0Ring k →+* Aci, ψ.comp (p4ToR0 k).toRingHom = ρci.comp φ →
          ψ (p4ToR0 k (f2Poly k)) = ρci b * ρci c2 := fun ψ hψ => by
        have := congrFun (congrArg DFunLike.coe hψ) (f2Poly k)
        exact this.trans (by change ρci (φ (f2Poly k)) = _; rw [hc2, map_mul])
      rw [hf1_eq _ hp1, hf2_eq _ hp1] at h1
      rw [hf1_eq _ hp2, hf2_eq _ hp2] at h2
      have hdiff : (ψm1 (u0Elem k) - ψm2 (u0Elem k)) * ρci ci * ρci b = 0 := by
        linear_combination h1 - h2
      have hdiff' := mem_nonZeroDivisors_iff.mp hbci |>.2 _ hdiff
      refine sub_eq_zero.mp ?_
      calc
        ψm1 (u0Elem k) - ψm2 (u0Elem k) =
            ((ψm1 (u0Elem k) - ψm2 (u0Elem k)) * ρci ci) * (↑hciu.unit⁻¹ : Aci) := by
          rw [mul_assoc]; simp
        _ = 0 := by rw [hdiff', zero_mul]
    · have hci_eq : ci = c2 := rfl
      let e1 := Scheme.ΓSpecIso (.of (R1Ring k))
      let ψm1 : R1Ring k →+* Aci :=
        (e1.inv ≫ (jIso.inv ≫ m₁).appTop ≫ (T.basicOpen ci).topIso.hom).hom
      let ψm2 : R1Ring k →+* Aci :=
        (e1.inv ≫ (jIso.inv ≫ m₂).appTop ≫ (T.basicOpen ci).topIso.hom).hom
      suffices hr : ψm1 = ψm2 by
        apply (cancel_epi e1.inv).mp
        apply (cancel_mono (T.basicOpen ci).topIso.hom).mp
        exact (Category.assoc _ _ _).trans
          ((CommRingCat.hom_ext hr).trans (Category.assoc _ _ _).symm)
      have hp1 : ψm1.comp (p4ToR1 k).toRingHom = ρci.comp φ :=
        RingHom.ext fun p => by
          have h := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hc_m1)) p
          rw [← Category.assoc, πChart_true_appTop] at h
          exact h
      have hp2 : ψm2.comp (p4ToR1 k).toRingHom = ρci.comp φ :=
        RingHom.ext fun p => by
          have h := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hc_m2)) p
          rw [← Category.assoc, πChart_true_appTop] at h
          exact h
      refine r1_hom_ext k (hp1.trans hp2.symm) ?_
      have h1 := congrArg ψm1 (v1_mul_f2 k)
      have h2 := congrArg ψm2 (v1_mul_f2 k)
      simp only [map_mul] at h1 h2
      have hf1_eq : ∀ ψ : R1Ring k →+* Aci, ψ.comp (p4ToR1 k).toRingHom = ρci.comp φ →
          ψ (p4ToR1 k (f1Poly k)) = ρci b * ρci c1 := fun ψ hψ => by
        have := congrFun (congrArg DFunLike.coe hψ) (f1Poly k)
        exact this.trans (by change ρci (φ (f1Poly k)) = _; rw [hc1, map_mul])
      have hf2_eq : ∀ ψ : R1Ring k →+* Aci, ψ.comp (p4ToR1 k).toRingHom = ρci.comp φ →
          ψ (p4ToR1 k (f2Poly k)) = ρci b * ρci ci := fun ψ hψ => by
        have := congrFun (congrArg DFunLike.coe hψ) (f2Poly k)
        exact this.trans (by change ρci (φ (f2Poly k)) = _; rw [hc2, hci_eq, map_mul])
      rw [hf1_eq _ hp1, hf2_eq _ hp1] at h1
      rw [hf1_eq _ hp2, hf2_eq _ hp2] at h2
      have hdiff : (ψm1 (v1Elem k) - ψm2 (v1Elem k)) * ρci ci * ρci b = 0 := by
        linear_combination h1 - h2
      have hdiff' := mem_nonZeroDivisors_iff.mp hbci |>.2 _ hdiff
      refine sub_eq_zero.mp ?_
      calc
        ψm1 (v1Elem k) - ψm2 (v1Elem k) =
            ((ψm1 (v1Elem k) - ψm2 (v1Elem k)) * ρci ci) * (↑hciu.unit⁻¹ : Aci) :=
              by rw [mul_assoc]; simp
        _ = 0 := by rw [hdiff', zero_mul]
  -- Show D false ⊔ D true = ⊤ and l_1, l_2 both map D i into opensRange (ιChart i)
  -- First construct canonical morphisms m_i : (D i).toScheme ⟶ blowupU k i!
  have hD_sup : ⨆ i : Bool, D i = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [TopologicalSpace.Opens.mem_iSup]
    by_contra hall; push Not at hall
    have h1 : z.1 ∉ T.basicOpen c1 := hall false
    have h2 : z.1 ∉ T.basicOpen c2 := hall true
    let pW := (W.2.primeIdealOf z).asIdeal
    have hnotB : ∀ c : S, z.1 ∉ T.basicOpen c → c ∈ pW := fun c hc => by
      by_contra hcp
      let : Algebra S (T.presheaf.stalk z.1) := (T.presheaf.germ W.1 z.1 z.2).hom.toAlgebra
      have := (W.2.primeIdealOf z).isPrime
      have : IsLocalization.AtPrime (T.presheaf.stalk z.1) pW := W.2.isLocalization_stalk z
      have hu : IsUnit (T.presheaf.germ W.1 z.1 z.2 c) :=
        IsLocalization.map_units (T.presheaf.stalk z.1) (⟨c, hcp⟩ : pW.primeCompl)
      exact hc ((T.mem_basicOpen c z.1 z.2).mpr hu)
    have hc1p : c1 ∈ pW := hnotB c1 h1
    have hc2p : c2 ∈ pW := hnotB c2 h2
    have h1p : (1 : S) ∈ pW := by
      rw [← hrc1]
      exact pW.add_mem (pW.mul_mem_left r1 hc1p) (pW.mul_mem_left r2 hc2p)
    exact (W.2.primeIdealOf z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem pW h1p isUnit_one)
  have : IsAffine W.1.toScheme := W.2
  have hsub_both : ∀ i : Bool, D i ≤ l₁ ⁻¹ᵁ (ιChart k i).opensRange ∧
      D i ≤ l₂ ⁻¹ᵁ (ιChart k i).opensRange := by
    -- Prove for any l with l ≫ π = W.ι ≫ g: take i = false (symmetric for true)
    intro i
    have hfor : ∀ l : W.1.toScheme ⟶ BScheme k, l ≫ πMorph k = W.1.ι ≫ g →
        D i ≤ l ⁻¹ᵁ (ιChart k i).opensRange := by
      intro l hl z hz
      obtain ⟨j, yj, hyj⟩ := chart_covers k (l.base z)
      by_cases hij : j = i
      · subst hij; exact ⟨yj, hyj⟩
      · -- z ∈ l ⁻¹ᵁ opensRange (ι j) and z ∈ D i, forcing yj ∈ V(j, i)
        have hzUj : z ∈ l ⁻¹ᵁ (ιChart k j).opensRange := ⟨yj, hyj⟩
        let ci : S := if i = false then c1 else c2
        let cj : S := if j = false then c1 else c2
        have hzDj : z ∈ D j := hD_cov j l hl hzUj
        -- On basic open T.basicOpen (ci * cj) containing z.1, both c1 and c2 are units!
        have hz12 : z.1 ∈ T.basicOpen (c1 * c2) := by
          rw [T.basicOpen_mul]
          cases i <;> cases j
          · exact (hij rfl).elim
          · exact ⟨hz, hzDj⟩
          · exact ⟨hzDj, hz⟩
          · exact (hij rfl).elim
        obtain ⟨f0, hf0_sub, hzf0⟩ : ∃ f0 : S,
            W.1.ι ⁻¹ᵁ T.basicOpen f0 ≤ l ⁻¹ᵁ (ιChart k j).opensRange ⊓
              W.1.ι ⁻¹ᵁ T.basicOpen (c1 * c2) ∧
            z ∈ W.1.ι ⁻¹ᵁ T.basicOpen f0 := by
          obtain ⟨B, ⟨f', rfl⟩, hzB', hB'⟩ :=
            TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen W.1.toScheme)
              (show z ∈ l ⁻¹ᵁ (ιChart k j).opensRange ⊓
                W.1.ι ⁻¹ᵁ T.basicOpen (c1 * c2) from ⟨hzUj, hz12⟩)
          let f0 : S := W.1.topIso.hom f'
          have heq : W.1.toScheme.basicOpen f' = W.1.ι ⁻¹ᵁ T.basicOpen f0 := by
            have hf' : f' = W.1.topIso.inv f0 := (Iso.hom_inv_id_apply W.1.topIso f').symm
            rw [hf', ← W.1.ι.preimage_image_eq (W.1.toScheme.basicOpen (W.1.topIso.inv f0)),
              Scheme.Opens.ι_image_basicOpen_topIso_inv W.1 f0]
          exact ⟨f0, heq ▸ hB', heq ▸ hzB'⟩
        let Df0 := T.basicOpen f0
        let Df0W : W.1.toScheme.Opens := W.1.ι ⁻¹ᵁ Df0
        let Af := Γ(T, Df0)
        let ρf : S →+* Af := (T.presheaf.map (homOfLE (T.basicOpen_le f0)).op).hom
        let : Algebra S Af := ρf.toAlgebra
        have : IsLocalization.Away f0 Af := W.2.isLocalization_basicOpen f0
        have hbf : ρf b ∈ nonZeroDivisors Af := away_mem_nonZeroDivisors f0 hbn
        have h12u : IsUnit (ρf (c1 * c2)) := by
          have hle : Df0 ≤ T.basicOpen (c1 * c2) := fun w hw =>
            (@hf0_sub ⟨w, T.basicOpen_le f0 hw⟩ hw).2
          have hu0 : IsUnit (T.presheaf.map (homOfLE (T.basicOpen_le (c1 * c2))).op (c1 * c2))
            :=
            T.toLocallyRingedSpace.toRingedSpace.isUnit_res_basicOpen (c1 * c2)
          have hu1 := hu0.map (T.presheaf.map (homOfLE hle).op).hom
          change IsUnit ((T.presheaf.map _ ≫ T.presheaf.map _) (c1 * c2)) at hu1
          rwa [← Functor.map_comp, ← op_comp, homOfLE_comp] at hu1
        rw [map_mul] at h12u
        have hc1u : IsUnit (ρf c1) := isUnit_of_mul_isUnit_left h12u
        have hc2u : IsUnit (ρf c2) := isUnit_of_mul_isUnit_right h12u
        -- Pull l|_{Df0W} back to mj : Df0.toScheme ⟶ blowupU k j
        let jIso : Df0W.toScheme ≅ Df0.toScheme :=
          IsOpenImmersion.isoOfRangeEq (Df0W.ι ≫ W.1.ι) Df0.ι (by
            ext w
            rw [Scheme.Opens.range_ι]
            exact ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hw => ⟨⟨⟨w, T.basicOpen_le f0 hw⟩, hw⟩,
              rfl⟩⟩)
        let mj : Df0.toScheme ⟶ blowupU k j :=
          jIso.inv ≫ IsOpenImmersion.lift (ιChart k j) (Df0W.ι ≫ l) (by
            rintro _ ⟨w, rfl⟩; exact (hf0_sub w.2).1)
        have hmj_eq : mj ≫ ιChart k j = jIso.inv ≫ Df0W.ι ≫ l :=
          (Category.assoc _ _ _).trans
            (congrArg (jIso.inv ≫ ·) (IsOpenImmersion.lift_fac _ _ _))
        have hmj_comp : mj ≫ πChart k j = Df0.ι ≫ g := by
          rw [← ιChart_π, ← Category.assoc, hmj_eq, Category.assoc, Category.assoc, hl,
            ← Category.assoc Df0W.ι, ← Category.assoc jIso.inv,
            IsOpenImmersion.isoOfRangeEq_inv_fac]
        have hmj_z : (ιChart k j).base (mj.base ⟨z.1, hzf0⟩) = l.base z := by
          have : (mj ≫ ιChart k j).base ⟨z.1, hzf0⟩ = (jIso.inv ≫ Df0W.ι ≫ l).base ⟨z.1,
            hzf0⟩ :=
            congrArg (fun h : Df0.toScheme ⟶ BScheme k => h.base ⟨z.1, hzf0⟩) hmj_eq
          change (ιChart k j).base (mj.base ⟨z.1, hzf0⟩) = _ at this
          rw [this]
          have hz_eq : (jIso.inv ≫ Df0W.ι).base ⟨z.1, hzf0⟩ = z := by
            apply Subtype.ext
            change ((jIso.inv ≫ Df0W.ι) ≫ W.1.ι).base ⟨z.1, hzf0⟩ = z.1
            rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac]; rfl
          exact congrArg l.base hz_eq
        -- Show mj factors through blowupF k j i : blowupV k (j, i) ⟶ blowupU k j!
        cases i <;> cases j
        · exact (hij rfl).elim
        · -- i = false, j = true: show ψ1 (v1Elem k) is a unit in Af, so mj factors through R10!
          let ψ1 : R1Ring k →+* Af :=
            ((Scheme.ΓSpecIso (.of (R1Ring k))).inv ≫ mj.appTop ≫ Df0.topIso.hom).hom
          have hψp : ∀ p : P4 k, ψ1 (p4ToR1 k p) = ρf (φ p) := fun p => by
            have h := congrArg (fun q => (Scheme.ΓSpecIso (.of (P4 k))).inv ≫
              q.appTop ≫ Df0.topIso.hom) hmj_comp
            have hL : ψ1 (p4ToR1 k p) =
                ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (mj ≫ πChart k true).appTop ≫
                  Df0.topIso.hom) p := by
              change (CommRingCat.ofHom (p4ToR1 k).toRingHom ≫
                (Scheme.ΓSpecIso (.of (R1Ring k))).inv ≫ mj.appTop ≫ Df0.topIso.hom) p = _
              rw [← Category.assoc (CommRingCat.ofHom _), ← πChart_true_appTop,
                Scheme.Hom.comp_appTop]
              rfl
            have hR : ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (Df0.ι ≫ g).appTop ≫
                Df0.topIso.hom) p = ρf (φ p) := by
              have hι_df : Df0.ι.appTop ≫ Df0.topIso.hom =
                  T.presheaf.map (homOfLE (le_top : Df0 ≤ ⊤)).op := by
                rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
                exact (T.presheaf.map_comp _ _).symm
              rw [Scheme.Hom.comp_appTop, Category.assoc, hι_df]
              have happ : g.appTop ≫ T.presheaf.map (homOfLE (le_top : Df0 ≤ ⊤)).op =
                  g.appLE ⊤ W.1 (fun _ _ => trivial) ≫
                    T.presheaf.map (homOfLE (T.basicOpen_le f0)).op := by
                rw [Scheme.Hom.appTop, g.app_eq_appLE]
                exact (g.appLE_map _ _).trans (g.appLE_map _ _).symm
              rw [happ]; rfl
            exact hL.trans ((congrArg (fun q => q p) h).trans hR)
          have hrel := congrArg ψ1 (v1_mul_f2 k)
          rw [map_mul, hψp, hψp, hc1, hc2, map_mul, map_mul] at hrel
          have hcv : ψ1 (v1Elem k) * ρf c2 = ρf c1 :=
            sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hbf).2 _ (by linear_combination hrel))
          have hvu : IsUnit (ψ1 (v1Elem k)) := by
            rw [show ψ1 (v1Elem k) = ρf c1 * ↑hc2u.unit⁻¹ by
              rw [← hcv, mul_assoc]; simp]
            exact hc1u.mul (Units.isUnit _)
          let ψ10 : R10Ring k →+* Af := IsLocalization.Away.lift (v1Elem k) hvu
          let m10 : Df0.toScheme ⟶ blowupV k (true, false) :=
            (W.2.basicOpen f0).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ10)
          have hm10 : m10 ≫ blowupF k true false = mj :=
            isAffineOpen_isoSpec_comp_spec_map_eq (W.2.basicOpen f0)
              (algebraMap (R1Ring k) (R10Ring k)) ψ10 mj
              (fun r => IsLocalization.Away.lift_eq (v1Elem k) hvu r)
          refine ⟨(m10 ≫ blowupT k true false ≫ blowupF k false true).base ⟨z.1, hzf0⟩, ?_⟩
          change ((m10 ≫ blowupT k true false ≫ blowupF k false true) ≫
            ιChart k false).base ⟨z.1, hzf0⟩ = l.base z
          have h10 : (m10 ≫ blowupT k true false ≫ blowupF k false true) ≫ ιChart k false =
              mj ≫ ιChart k true := by
            simp only [Category.assoc]
            rw [show blowupT k true false ≫ blowupF k false true ≫ ιChart k false =
              blowupF k true false ≫ ιChart k true from
              (blowupGlueData k).glue_condition ⟨true⟩ ⟨false⟩, ← Category.assoc, hm10]
          rw [h10]
          exact hmj_z
        · -- i = true, j = false: show ψ0 (u0Elem k) is a unit in Af, so mj factors through R01!
          let ψ0 : R0Ring k →+* Af :=
            ((Scheme.ΓSpecIso (.of (R0Ring k))).inv ≫ mj.appTop ≫ Df0.topIso.hom).hom
          have hψp : ∀ p : P4 k, ψ0 (p4ToR0 k p) = ρf (φ p) := fun p => by
            have h := congrArg (fun q => (Scheme.ΓSpecIso (.of (P4 k))).inv ≫
              q.appTop ≫ Df0.topIso.hom) hmj_comp
            have hL : ψ0 (p4ToR0 k p) =
                ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (mj ≫ πChart k false).appTop ≫
                  Df0.topIso.hom) p := by
              change (CommRingCat.ofHom (p4ToR0 k).toRingHom ≫
                (Scheme.ΓSpecIso (.of (R0Ring k))).inv ≫ mj.appTop ≫ Df0.topIso.hom) p = _
              rw [← Category.assoc (CommRingCat.ofHom _), ← πChart_false_appTop,
                Scheme.Hom.comp_appTop]
              rfl
            have hR : ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ (Df0.ι ≫ g).appTop ≫
                Df0.topIso.hom) p = ρf (φ p) := by
              have hι_df : Df0.ι.appTop ≫ Df0.topIso.hom =
                  T.presheaf.map (homOfLE (le_top : Df0 ≤ ⊤)).op := by
                rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
                exact (T.presheaf.map_comp _ _).symm
              rw [Scheme.Hom.comp_appTop, Category.assoc, hι_df]
              have happ : g.appTop ≫ T.presheaf.map (homOfLE (le_top : Df0 ≤ ⊤)).op =
                  g.appLE ⊤ W.1 (fun _ _ => trivial) ≫
                    T.presheaf.map (homOfLE (T.basicOpen_le f0)).op := by
                rw [Scheme.Hom.appTop, g.app_eq_appLE]
                exact (g.appLE_map _ _).trans (g.appLE_map _ _).symm
              rw [happ]; rfl
            exact hL.trans ((congrArg (fun q => q p) h).trans hR)
          have hrel := congrArg ψ0 (u0_mul_f1 k)
          rw [map_mul, hψp, hψp, hc1, hc2, map_mul, map_mul] at hrel
          have hcu : ψ0 (u0Elem k) * ρf c1 = ρf c2 :=
            sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hbf).2 _ (by linear_combination hrel))
          have huu : IsUnit (ψ0 (u0Elem k)) := by
            rw [show ψ0 (u0Elem k) = ρf c2 * ↑hc1u.unit⁻¹ by
              rw [← hcu, mul_assoc]; simp]
            exact hc2u.mul (Units.isUnit _)
          let ψ01 : R01Ring k →+* Af := IsLocalization.Away.lift (u0Elem k) huu
          let m01 : Df0.toScheme ⟶ blowupV k (false, true) :=
            (W.2.basicOpen f0).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ01)
          have hm01 : m01 ≫ blowupF k false true = mj :=
            isAffineOpen_isoSpec_comp_spec_map_eq (W.2.basicOpen f0)
              (algebraMap (R0Ring k) (R01Ring k)) ψ01 mj
              (fun r => IsLocalization.Away.lift_eq (u0Elem k) huu r)
          refine ⟨(m01 ≫ blowupT k false true ≫ blowupF k true false).base ⟨z.1, hzf0⟩, ?_⟩
          change ((m01 ≫ blowupT k false true ≫ blowupF k true false) ≫
            ιChart k true).base ⟨z.1, hzf0⟩ = l.base z
          have h01 : (m01 ≫ blowupT k false true ≫ blowupF k true false) ≫ ιChart k true =
              mj ≫ ιChart k false := by
            simp only [Category.assoc]
            rw [show blowupT k false true ≫ blowupF k true false ≫ ιChart k true =
              blowupF k false true ≫ ιChart k false from
              (blowupGlueData k).glue_condition ⟨false⟩ ⟨true⟩, ← Category.assoc, hm01]
          rw [h01]
          exact hmj_z
        · exact (hij rfl).elim
    exact ⟨hfor l₁ hl₁, hfor l₂ hl₂⟩
  -- Re-use hsub for l₂ as well and deduce (D i).ι ≫ l₁ = (D i).ι ≫ l₂ for both i : Bool
  let 𝒰D := W.1.toScheme.openCoverOfIsOpenCover D hD_sup
  refine Scheme.Cover.hom_ext 𝒰D l₁ l₂ fun i => ?_
  have hOpenI : IsOpenImmersion (ιChart k i) := instIsOpenImmersionIChart k i
  have hsub1 : D i ≤ l₁ ⁻¹ᵁ (ιChart k i).opensRange := (hsub_both i).1
  -- Obtain hsub2 symmetrically by calling huniq on (D i)
  let m1 : (D i).toScheme ⟶ blowupU k i :=
    IsOpenImmersion.lift (ιChart k i) ((D i).ι ≫ l₁) (by rintro _ ⟨w, rfl⟩; exact hsub1 w.2)
  have hsub2 : D i ≤ l₂ ⁻¹ᵁ (ιChart k i).opensRange := (hsub_both i).2
  let m2 : (D i).toScheme ⟶ blowupU k i :=
    IsOpenImmersion.lift (ιChart k i) ((D i).ι ≫ l₂) (by rintro _ ⟨w, rfl⟩; exact hsub2 w.2)
  have hm1_fac : m1 ≫ ιChart k i = (D i).ι ≫ l₁ := IsOpenImmersion.lift_fac _ _ _
  have hm2_fac : m2 ≫ ιChart k i = (D i).ι ≫ l₂ := IsOpenImmersion.lift_fac _ _ _
  have hm12 : m1 = m2 := huniq_Di i m1 m2
    (by rw [← ιChart_π k i, ← Category.assoc, hm1_fac, Category.assoc, hl₁])
    (by rw [← ιChart_π k i, ← Category.assoc, hm2_fac, Category.assoc, hl₂])
  exact hm1_fac.symm.trans ((congrArg (· ≫ ιChart k i) hm12).trans hm2_fac)

omit [IsAlgClosed k] [CharZero k] in
private lemma r10ToR01_awayLift_comp {A1 A2 A12 : Type u}
    [CommRing A1] [CommRing A2] [CommRing A12]
    (res1 : A1 →+* A12) (res2 : A2 →+* A12)
    (φ1 : P4 k →+* A1) (φ2 : P4 k →+* A2)
    (hφ : ∀ p : P4 k, res1 (φ1 p) = res2 (φ2 p))
    (u1 : A1) (v2 : A2)
    (hu1 : u1 * φ1 (f1Poly k) = φ1 (f2Poly k))
    (hv2 : v2 * φ2 (f2Poly k) = φ2 (f1Poly k))
    (hprod : res1 u1 * res2 v2 = 1)
    (hu0 : IsUnit ((res1.comp (r0Lift k φ1 u1 hu1)) (u0Elem k))) :
    ((IsLocalization.Away.lift (S := R01Ring k) (g := res1.comp (r0Lift k φ1 u1 hu1))
        (u0Elem k) hu0).comp (r10ToR01 k)).comp (algebraMap (R1Ring k) (R10Ring k)) =
      res2.comp (r1Lift k φ2 v2 hv2) := by
  let lift0 := r0Lift k φ1 u1 hu1
  let lift1 := r1Lift k φ2 v2 hv2
  let lift01 : R01Ring k →+* A12 :=
    IsLocalization.Away.lift (S := R01Ring k) (g := res1.comp lift0) (u0Elem k) hu0
  refine r1_hom_ext k (RingHom.ext fun p => ?_) ?_
  · change lift01 (r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) (p4ToR1 k p))) =
      res2 (lift1 (p4ToR1 k p))
    have hA : r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) (p4ToR1 k p)) =
        algebraMap (R0Ring k) (R01Ring k) (p4ToR0 k p) := by
      dsimp only [r10ToR01]; rw [IsLocalization.Away.lift_eq, r1Lift_p4]; rfl
    have hB : lift01 (algebraMap (R0Ring k) (R01Ring k) (p4ToR0 k p)) =
        res1 (lift0 (p4ToR0 k p)) :=
      IsLocalization.Away.lift_eq (S := R01Ring k) (u0Elem k) hu0 (p4ToR0 k p)
    rw [hA, hB, r0Lift_p4 k φ1 u1 hu1 p, r1Lift_p4 k φ2 v2 hv2 p, hφ p]
  · change lift01 (r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) (v1Elem k))) =
      res2 (lift1 (v1Elem k))
    have hA : r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) (v1Elem k)) =
        IsLocalization.Away.invSelf (u0Elem k) := by
      dsimp only [r10ToR01]; rw [IsLocalization.Away.lift_eq, r1Lift_v1]
    rw [hA]
    have hmul : res1 (lift0 (u0Elem k)) *
        lift01 (IsLocalization.Away.invSelf (u0Elem k)) = 1 := by
      have hm := congrArg lift01 (IsLocalization.Away.mul_invSelf (S := R01Ring k) (u0Elem k))
      rw [map_mul, map_one,
        IsLocalization.Away.lift_eq (S := R01Ring k) (u0Elem k) hu0 (u0Elem k)] at hm
      exact hm
    have hl0 : res1 (lift0 (u0Elem k)) = res1 u1 := by
      change res1 (r0Lift k φ1 u1 hu1 (u0Elem k)) = res1 u1; rw [r0Lift_u0]
    have hl1 : res2 (lift1 (v1Elem k)) = res2 v2 := by
      change res2 (r1Lift k φ2 v2 hv2 (v1Elem k)) = res2 v2; rw [r1Lift_v1]
    rw [hl1]
    rcases hu0 with ⟨u0u, hu0u⟩
    have h1 : (u0u : A12) * lift01 (IsLocalization.Away.invSelf (u0Elem k)) =
        (u0u : A12) * res2 v2 := by
      have hu0_eq : (u0u : A12) = res1 (lift0 (u0Elem k)) := hu0u
      rw [hu0_eq, hmul, hl0, hprod]
    exact u0u.isUnit.mul_left_cancel h1

omit [IsAlgClosed k] [CharZero k] in
private lemma isBlowup_basicOpen_glue {T : Scheme.{u}} (W : T.affineOpens)
    (c1 c2 : Γ(T, W.1))
    (lift0 : R0Ring k →+* Γ(T, T.basicOpen c1))
    (lift1 : R1Ring k →+* Γ(T, T.basicOpen c2))
    (h12_1 : T.basicOpen (c1 * c2) ≤ T.basicOpen c1)
    (h12_2 : T.basicOpen (c1 * c2) ≤ T.basicOpen c2)
    (lift01 : R01Ring k →+* Γ(T, T.basicOpen (c1 * c2)))
    (hl0 : ∀ r : R0Ring k, T.presheaf.map (homOfLE h12_1).op (lift0 r) =
      lift01 (algebraMap (R0Ring k) (R01Ring k) r))
    (h01 : ∀ r : R1Ring k, T.presheaf.map (homOfLE h12_2).op (lift1 r) =
      lift01 (r10ToR01 k (algebraMap (R1Ring k) (R10Ring k) r))) :
    T.homOfLE h12_1 ≫ (W.2.basicOpen c1).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom lift0) ≫ ιChart k false =
      T.homOfLE h12_2 ≫ (W.2.basicOpen c2).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom lift1) ≫ ιChart k true := by
  exact scheme_glue_whisker
    (T.homOfLE h12_1) (W.2.basicOpen c1).isoSpec.hom
    (Spec.map (CommRingCat.ofHom lift0)) (ιChart k false)
    (T.homOfLE h12_2) (W.2.basicOpen c2).isoSpec.hom
    (Spec.map (CommRingCat.ofHom lift1)) (ιChart k true)
    ((W.2.basicOpen (c1 * c2)).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift01))
    (blowupF k false true) (blowupT k false true) (blowupF k true false)
    (isAffineOpen_homOfLE_spec_map_comp₂ (W.2.basicOpen (c1 * c2)) (W.2.basicOpen c1)
      h12_1 lift0 (algebraMap (R0Ring k) (R01Ring k)) lift01 hl0)
    (isAffineOpen_homOfLE_spec_map_comp₃ (W.2.basicOpen (c1 * c2)) (W.2.basicOpen c2)
      h12_2 lift1 (algebraMap (R1Ring k) (R10Ring k)) (r10ToR01 k) lift01 h01)
    ((blowupGlueData k).glue_condition ⟨false⟩ ⟨true⟩)

omit [IsAlgClosed k] [CharZero k] in
private lemma isBlowup_affine_exists {T : Scheme.{u}} (g : T ⟶ XScheme k)
    (W : T.affineOpens) (b c1 c2 r1 r2 : Γ(T, W.1))
    (hc1 : ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
      g.appLE ⊤ W.1 (fun _ _ => trivial)).hom (f1Poly k) = b * c1)
    (hc2 : ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
      g.appLE ⊤ W.1 (fun _ _ => trivial)).hom (f2Poly k) = b * c2)
    (hrc1 : r1 * c1 + r2 * c2 = 1) :
    ∃ lW : W.1.toScheme ⟶ BScheme k, lW ≫ πMorph k = W.1.ι ≫ g := by
  let S := Γ(T, W.1)
  let φ : P4 k →+* S := ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
    g.appLE ⊤ W.1 (fun _ _ => trivial)).hom
  -- Construct lW : W.1.toScheme ⟶ BScheme k by gluing f_false on D(c1) and f_true on D(c2)
  let D : Bool → W.1.toScheme.Opens
    | false => W.1.ι ⁻¹ᵁ T.basicOpen c1
    | true => W.1.ι ⁻¹ᵁ T.basicOpen c2
  have hD_sup : ⨆ i : Bool, D i = ⊤ := by
    rw [eq_top_iff]; intro z _; rw [TopologicalSpace.Opens.mem_iSup]
    by_contra hall; push Not at hall
    let pW := (W.2.primeIdealOf z).asIdeal
    have hnotB : ∀ c : S, z.1 ∉ T.basicOpen c → c ∈ pW := fun c hc => by
      by_contra hcp
      have : z.1 ∈ T.basicOpen c := by
        rw [← W.2.fromSpec_image_basicOpen c]
        exact ⟨W.2.primeIdealOf z, hcp, W.2.fromSpec_primeIdealOf z⟩
      exact hc this
    have hc1p : c1 ∈ pW := hnotB c1 (hall false)
    have hc2p : c2 ∈ pW := hnotB c2 (hall true)
    have h1p : (1 : S) ∈ pW :=
      hrc1 ▸ pW.add_mem (pW.mul_mem_left r1 hc1p) (pW.mul_mem_left r2 hc2p)
    exact (W.2.primeIdealOf z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem pW h1p isUnit_one)
  -- Build fD false : (D false).toScheme ⟶ BScheme k
  let ρ1 : S →+* Γ(T, T.basicOpen c1) := (T.presheaf.map (homOfLE (T.basicOpen_le c1)).op).hom
  let : Algebra S Γ(T, T.basicOpen c1) := ρ1.toAlgebra
  have : IsLocalization.Away c1 Γ(T, T.basicOpen c1) := W.2.isLocalization_basicOpen c1
  have hc1u : IsUnit (ρ1 c1) := IsLocalization.map_units Γ(T, T.basicOpen c1) (⟨c1, 1,
    pow_one c1⟩ : Submonoid.powers c1)
  have hlift0_w : ρ1 c2 * ↑hc1u.unit⁻¹ * (ρ1.comp φ) (f1Poly k) = (ρ1.comp φ) (f2Poly k) := by
    simp only [φ, RingHom.comp_apply, hc1, hc2, map_mul]
    calc
      ρ1 c2 * ↑hc1u.unit⁻¹ * (ρ1 b * ρ1 c1)
          = ρ1 b * ρ1 c2 * (ρ1 c1 * ↑hc1u.unit⁻¹) := by ring
      _ = ρ1 b * ρ1 c2 := by simp
  let lift0 : R0Ring k →+* Γ(T, T.basicOpen c1) :=
    r0Lift k (ρ1.comp φ) (ρ1 c2 * ↑hc1u.unit⁻¹) hlift0_w
  let j1 : (D false).toScheme ≅ (T.basicOpen c1).toScheme :=
    IsOpenImmersion.isoOfRangeEq ((D false).ι ≫ W.1.ι) (T.basicOpen c1).ι (by
      ext w
      rw [Scheme.Opens.range_ι]
      exact ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hw => ⟨⟨⟨w, T.basicOpen_le c1 hw⟩, hw⟩, rfl⟩⟩)
  let fD0 : (D false).toScheme ⟶ BScheme k :=
    j1.hom ≫ (W.2.basicOpen c1).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift0) ≫ ιChart k false
  have hfD0_π : fD0 ≫ πMorph k = (D false).ι ≫ W.1.ι ≫ g := by
    have hsc : Spec.map (CommRingCat.ofHom lift0) ≫ πChart k false =
        Spec.map (CommRingCat.ofHom (ρ1.comp φ)) := by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (p4ToR0 k).toRingHom) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, r0Lift_comp_p4]
    have heq1 : (Spec.map (CommRingCat.ofHom lift0) ≫ ιChart k false) ≫ πMorph k =
        Spec.map (CommRingCat.ofHom (ρ1.comp φ)) :=
      (Category.assoc _ _ _).trans
        ((congrArg (Spec.map (CommRingCat.ofHom lift0) ≫ ·) (ιChart_π k false)).trans hsc)
    change j1.hom ≫ (W.2.basicOpen c1).isoSpec.hom ≫
      ((Spec.map (CommRingCat.ofHom lift0) ≫ ιChart k false) ≫ πMorph k) = _
    rw [heq1]
    have hspec : (W.2.basicOpen c1).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (ρ1.comp φ)) =
        (T.basicOpen c1).ι ≫ g := by
      have : IsAffine (T.basicOpen c1).toScheme := W.2.basicOpen c1
      have : IsAffine (XScheme k) := by dsimp [XScheme]; infer_instance
      apply ext_of_isAffine
      apply (cancel_epi (Scheme.ΓSpecIso (.of (P4 k))).inv).mp
      apply (cancel_mono (T.basicOpen c1).topIso.hom).mp
      have hleft := isAffineOpen_isoSpec_spec_map_appTop (W.2.basicOpen c1) (ρ1.comp φ)
      have hιc : (T.basicOpen c1).ι.appTop ≫ (T.basicOpen c1).topIso.hom =
          T.presheaf.map (homOfLE (le_top : T.basicOpen c1 ≤ ⊤)).op := by
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        exact (T.presheaf.map_comp _ _).symm
      rw [Category.assoc, hleft, Category.assoc, Scheme.Hom.comp_appTop, Category.assoc, hιc]
      have happ : g.appTop ≫ T.presheaf.map (homOfLE (le_top : T.basicOpen c1 ≤ ⊤)).op =
          g.appLE ⊤ W.1 (fun _ _ => trivial) ≫
            T.presheaf.map (homOfLE (T.basicOpen_le c1)).op := by
        rw [Scheme.Hom.appTop, g.app_eq_appLE]
        exact (g.appLE_map _ _).trans (g.appLE_map _ _).symm
      rw [happ, ← Category.assoc]; rfl
    rw [show j1.hom ≫ ((W.2.basicOpen c1).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (ρ1.comp φ))) =
        j1.hom ≫ (T.basicOpen c1).ι ≫ g from congrArg (j1.hom ≫ ·) hspec,
      ← Category.assoc j1.hom, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc]
  -- Build fD true : (D true).toScheme ⟶ BScheme k
  let ρ2 : S →+* Γ(T, T.basicOpen c2) := (T.presheaf.map (homOfLE (T.basicOpen_le c2)).op).hom
  let : Algebra S Γ(T, T.basicOpen c2) := ρ2.toAlgebra
  have : IsLocalization.Away c2 Γ(T, T.basicOpen c2) := W.2.isLocalization_basicOpen c2
  have hc2u : IsUnit (ρ2 c2) := IsLocalization.map_units Γ(T, T.basicOpen c2) (⟨c2, 1,
    pow_one c2⟩ : Submonoid.powers c2)
  have hlift1_w : ρ2 c1 * ↑hc2u.unit⁻¹ * (ρ2.comp φ) (f2Poly k) = (ρ2.comp φ) (f1Poly k) := by
    simp only [φ, RingHom.comp_apply, hc1, hc2, map_mul]
    calc
      ρ2 c1 * ↑hc2u.unit⁻¹ * (ρ2 b * ρ2 c2)
          = ρ2 b * ρ2 c1 * (ρ2 c2 * ↑hc2u.unit⁻¹) := by ring
      _ = ρ2 b * ρ2 c1 := by simp
  let lift1 : R1Ring k →+* Γ(T, T.basicOpen c2) :=
    r1Lift k (ρ2.comp φ) (ρ2 c1 * ↑hc2u.unit⁻¹) hlift1_w
  let j2 : (D true).toScheme ≅ (T.basicOpen c2).toScheme :=
    IsOpenImmersion.isoOfRangeEq ((D true).ι ≫ W.1.ι) (T.basicOpen c2).ι (by
      ext w
      rw [Scheme.Opens.range_ι]
      exact ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hw => ⟨⟨⟨w, T.basicOpen_le c2 hw⟩, hw⟩, rfl⟩⟩)
  let fD1 : (D true).toScheme ⟶ BScheme k :=
    j2.hom ≫ (W.2.basicOpen c2).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift1) ≫ ιChart k true
  have hfD1_π : fD1 ≫ πMorph k = (D true).ι ≫ W.1.ι ≫ g := by
    have hsc : Spec.map (CommRingCat.ofHom lift1) ≫ πChart k true =
        Spec.map (CommRingCat.ofHom (ρ2.comp φ)) := by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (p4ToR1 k).toRingHom) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, r1Lift_comp_p4]
    have heq2 : (Spec.map (CommRingCat.ofHom lift1) ≫ ιChart k true) ≫ πMorph k =
        Spec.map (CommRingCat.ofHom (ρ2.comp φ)) :=
      (Category.assoc _ _ _).trans
        ((congrArg (Spec.map (CommRingCat.ofHom lift1) ≫ ·) (ιChart_π k true)).trans hsc)
    change j2.hom ≫ (W.2.basicOpen c2).isoSpec.hom ≫
      ((Spec.map (CommRingCat.ofHom lift1) ≫ ιChart k true) ≫ πMorph k) = _
    rw [heq2]
    have hspec : (W.2.basicOpen c2).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (ρ2.comp φ)) =
        (T.basicOpen c2).ι ≫ g := by
      have : IsAffine (T.basicOpen c2).toScheme := W.2.basicOpen c2
      have : IsAffine (XScheme k) := by dsimp [XScheme]; infer_instance
      apply ext_of_isAffine
      apply (cancel_epi (Scheme.ΓSpecIso (.of (P4 k))).inv).mp
      apply (cancel_mono (T.basicOpen c2).topIso.hom).mp
      have hleft := isAffineOpen_isoSpec_spec_map_appTop (W.2.basicOpen c2) (ρ2.comp φ)
      have hιc : (T.basicOpen c2).ι.appTop ≫ (T.basicOpen c2).topIso.hom =
          T.presheaf.map (homOfLE (le_top : T.basicOpen c2 ≤ ⊤)).op := by
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        exact (T.presheaf.map_comp _ _).symm
      rw [Category.assoc, hleft, Category.assoc, Scheme.Hom.comp_appTop, Category.assoc, hιc]
      have happ : g.appTop ≫ T.presheaf.map (homOfLE (le_top : T.basicOpen c2 ≤ ⊤)).op =
          g.appLE ⊤ W.1 (fun _ _ => trivial) ≫
            T.presheaf.map (homOfLE (T.basicOpen_le c2)).op := by
        rw [Scheme.Hom.appTop, g.app_eq_appLE]
        exact (g.appLE_map _ _).trans (g.appLE_map _ _).symm
      rw [happ, ← Category.assoc]; rfl
    rw [show j2.hom ≫ ((W.2.basicOpen c2).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (ρ2.comp φ))) =
        j2.hom ≫ (T.basicOpen c2).ι ≫ g from congrArg (j2.hom ≫ ·) hspec,
      ← Category.assoc j2.hom, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc]
  -- Agreement on D false ⊓ D true = W.1.ι ⁻¹ᵁ T.basicOpen (c1 * c2)
  have hagree01 : Scheme.homOfLE _ inf_le_left ≫ fD0 =
      Scheme.homOfLE _ inf_le_right ≫ fD1 := by
    let D12 := T.basicOpen (c1 * c2)
    have h12_1 : D12 ≤ T.basicOpen c1 := by
      change T.basicOpen (c1 * c2) ≤ _; rw [T.basicOpen_mul]; exact inf_le_left
    have h12_2 : D12 ≤ T.basicOpen c2 := by
      change T.basicOpen (c1 * c2) ≤ _; rw [T.basicOpen_mul]; exact inf_le_right
    let j12 : (D false ⊓ D true).toScheme ≅ D12.toScheme :=
      IsOpenImmersion.isoOfRangeEq ((D false ⊓ D true).ι ≫ W.1.ι) D12.ι (by
        ext w; rw [Scheme.Opens.range_ι]
        change _ ↔ w ∈ T.basicOpen (c1 * c2); rw [T.basicOpen_mul]
        exact ⟨by rintro ⟨u, rfl⟩; exact u.2,
          fun ⟨h1, h2⟩ => ⟨⟨⟨w, T.basicOpen_le c1 h1⟩, h1, h2⟩, rfl⟩⟩)
    rw [← cancel_epi j12.inv]
    let ρ12 : S →+* Γ(T, D12) := (T.presheaf.map (homOfLE (T.basicOpen_le (c1 * c2))).op).hom
    let res1 : Γ(T, T.basicOpen c1) →+* Γ(T, D12) := (T.presheaf.map (homOfLE h12_1).op).hom
    let res2 : Γ(T, T.basicOpen c2) →+* Γ(T, D12) := (T.presheaf.map (homOfLE h12_2).op).hom
    have hres1_ρ1 : ∀ x : S, res1 (ρ1 x) = ρ12 x := fun x => by
      change (T.presheaf.map _ ≫ T.presheaf.map _) x = _
      rw [← Functor.map_comp, ← op_comp, homOfLE_comp]
    have hres2_ρ2 : ∀ x : S, res2 (ρ2 x) = ρ12 x := fun x => by
      change (T.presheaf.map _ ≫ T.presheaf.map _) x = _
      rw [← Functor.map_comp, ← op_comp, homOfLE_comp]
    have hc2u12 : IsUnit (ρ12 c2) := hres2_ρ2 c2 ▸ hc2u.map res2
    have hu0_unit : IsUnit ((res1.comp lift0) (u0Elem k)) := by
      simp only [RingHom.comp_apply, lift0, r0Lift_u0, map_mul, hres1_ρ1]
      exact hc2u12.mul (hc1u.unit⁻¹.isUnit.map res1)
    have hprod : res1 (ρ1 c2 * ↑hc1u.unit⁻¹) * res2 (ρ2 c1 * ↑hc2u.unit⁻¹) = 1 := by
      have h1 : ρ12 c1 * res1 (↑hc1u.unit⁻¹) = 1 := by
        rw [← hres1_ρ1 c1, ← map_mul, IsUnit.mul_val_inv, map_one]
      have h2 : ρ12 c2 * res2 (↑hc2u.unit⁻¹) = 1 := by
        rw [← hres2_ρ2 c2, ← map_mul, IsUnit.mul_val_inv, map_one]
      rw [map_mul, map_mul, hres1_ρ1 c2, hres2_ρ2 c1]
      calc
        (ρ12 c2 * res1 ↑hc1u.unit⁻¹) * (ρ12 c1 * res2 ↑hc2u.unit⁻¹)
            = (ρ12 c1 * res1 ↑hc1u.unit⁻¹) * (ρ12 c2 * res2 ↑hc2u.unit⁻¹) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    have h01 := r10ToR01_awayLift_comp k res1 res2 (ρ1.comp φ) (ρ2.comp φ)
      (fun p => (hres1_ρ1 (φ p)).trans (hres2_ρ2 (φ p)).symm)
      (ρ1 c2 * ↑hc1u.unit⁻¹) (ρ2 c1 * ↑hc2u.unit⁻¹) hlift0_w hlift1_w hprod hu0_unit
    have hj1 : j12.inv ≫ Scheme.homOfLE _ inf_le_left ≫ j1.hom = T.homOfLE h12_1 := by
      rw [← cancel_mono (T.basicOpen c1).ι, T.homOfLE_ι, Category.assoc, Category.assoc,
        IsOpenImmersion.isoOfRangeEq_hom_fac, ← Category.assoc (Scheme.homOfLE _ _),
        Scheme.homOfLE_ι]
      exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    have hj2 : j12.inv ≫ Scheme.homOfLE _ inf_le_right ≫ j2.hom = T.homOfLE h12_2 := by
      rw [← cancel_mono (T.basicOpen c2).ι, T.homOfLE_ι, Category.assoc, Category.assoc,
        IsOpenImmersion.isoOfRangeEq_hom_fac, ← Category.assoc (Scheme.homOfLE _ _),
        Scheme.homOfLE_ι]
      exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    have hbg := isBlowup_basicOpen_glue k W c1 c2 lift0 lift1 h12_1 h12_2
      (IsLocalization.Away.lift (S := R01Ring k) (g := res1.comp lift0) (u0Elem k) hu0_unit)
      (fun r => (IsLocalization.Away.lift_eq (S := R01Ring k) (u0Elem k) hu0_unit r).symm)
      (fun r => (congrArg (fun q => q r) h01).symm)
    have hL : j12.inv ≫ Scheme.homOfLE _ inf_le_left ≫ fD0 =
        T.homOfLE h12_1 ≫ (W.2.basicOpen c1).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom lift0) ≫ ιChart k false := by
      rw [← hj1, Category.assoc, Category.assoc]
    have hR : j12.inv ≫ Scheme.homOfLE _ inf_le_right ≫ fD1 =
        T.homOfLE h12_2 ≫ (W.2.basicOpen c2).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom lift1) ≫ ιChart k true := by
      rw [← hj2, Category.assoc, Category.assoc]
    exact hL.trans (hbg.trans hR.symm)
  let fD : ∀ i : Bool, (D i).toScheme ⟶ BScheme k
    | false => fD0
    | true => fD1
  let 𝒰DW := W.1.toScheme.openCoverOfIsOpenCover D hD_sup
  have hagreeD : ∀ i j : Bool,
      W.1.toScheme.homOfLE (inf_le_left : D i ⊓ D j ≤ D i) ≫ fD i =
        W.1.toScheme.homOfLE (inf_le_right : D i ⊓ D j ≤ D j) ≫ fD j := fun i j => by
    cases i <;> cases j
    · rfl
    · exact hagree01
    · have hsym : Scheme.homOfLE _ inf_le_left ≫ fD1 =
          Scheme.homOfLE _ inf_le_right ≫ fD0 := by
        have h := congrArg
          (W.1.toScheme.homOfLE (le_of_eq (inf_comm (D true) (D false))) ≫ ·) hagree01.symm
        simpa only [← Category.assoc, Scheme.homOfLE_homOfLE] using h
      exact hsym
    · rfl
  let lW : W.1.toScheme ⟶ BScheme k := 𝒰DW.glueMorphisms fD (fun i j =>
    opens_inf_glue_agree (D i) (D j) (fD i) (fD j) (hagreeD i j))
  have hlW : ∀ i : Bool, (D i).ι ≫ lW = fD i := fun i => 𝒰DW.ι_glueMorphisms fD _ i
  refine ⟨lW, ?_⟩
  let 𝒰D := W.1.toScheme.openCoverOfIsOpenCover D hD_sup
  refine 𝒰D.hom_ext _ _ fun i => ?_
  change (D i).ι ≫ lW ≫ πMorph k = (D i).ι ≫ W.1.ι ≫ g
  rw [← Category.assoc, hlW i]
  cases i
  · exact hfD0_π
  · exact hfD1_π

omit [IsAlgClosed k] [CharZero k] in
private lemma isBlowup_on_affine {T : Scheme.{u}} (g : T ⟶ XScheme k)
    (W : T.affineOpens) (b : Γ(T, W.1))
    (hbn : b ∈ nonZeroDivisors Γ(T, W.1))
    (hspan : Ideal.map (((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
      g.appLE ⊤ W.1 (fun _ _ => trivial)).hom) (ZIdeal k) = Ideal.span {b}) :
    (∃ lW : W.1.toScheme ⟶ BScheme k, lW ≫ πMorph k = W.1.ι ≫ g) ∧
    (∀ l₁ l₂ : W.1.toScheme ⟶ BScheme k,
      l₁ ≫ πMorph k = W.1.ι ≫ g → l₂ ≫ πMorph k = W.1.ι ≫ g → l₁ = l₂) := by
  let S := Γ(T, W.1)
  let φ : P4 k →+* S := ((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
    g.appLE ⊤ W.1 (fun _ _ => trivial)).hom
  have hsp' : Ideal.span {φ (f1Poly k), φ (f2Poly k)} = Ideal.span {b} := by
    rw [ZIdeal, Ideal.map_span, Set.image_pair] at hspan; exact hspan
  have hf1_mem : φ (f1Poly k) ∈ Ideal.span {b} :=
    hsp' ▸ Ideal.subset_span (by simp)
  have hf2_mem : φ (f2Poly k) ∈ Ideal.span {b} :=
    hsp' ▸ Ideal.subset_span (by simp)
  obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton.mp hf1_mem
  obtain ⟨c2, hc2⟩ := Ideal.mem_span_singleton.mp hf2_mem
  -- hc1 : φ f1 = b * c1, hc2 : φ f2 = b * c2
  have hb_mem : b ∈ Ideal.span {φ (f1Poly k), φ (f2Poly k)} :=
    hsp'.symm ▸ Ideal.subset_span rfl
  obtain ⟨r1, r2, hbr⟩ : ∃ r1 r2 : S, r1 * φ (f1Poly k) + r2 * φ (f2Poly k) = b := by
    rw [Ideal.mem_span_pair] at hb_mem
    rcases hb_mem with ⟨r1, r2, h⟩
    exact ⟨r1, r2, h⟩
  have hrc1 : r1 * c1 + r2 * c2 = 1 := by
    have : (r1 * c1 + r2 * c2) * b = 1 * b := by
      calc
        (r1 * c1 + r2 * c2) * b = r1 * (b * c1) + r2 * (b * c2) := by ring
        _ = b := by rw [← hc1, ← hc2, hbr]
        _ = 1 * b := (one_mul b).symm
    refine sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hbn).2 (r1 * c1 + r2 * c2 - 1) ?_)
    rw [sub_mul, this, sub_self]
  -- Helper: lift from any affine scheme Spec A with ring hom ρ : S →+* A where ρ c_i is a unit
  exact ⟨isBlowup_affine_exists k g W b c1 c2 r1 r2 hc1 hc2 hrc1,
    isBlowup_affine_uniq k g W b c1 c2 r1 r2 hbn hc1 hc2 hrc1⟩

/-- Verify the universal property `IsBlowup (iZMorph k) (πMorph k)`. -/
lemma isBlowup_B : OMA.S_mo_233482.IsBlowup (iZMorph k) (πMorph k) := by
  refine ⟨isEffectiveCartierPullback_π k, fun T g hg => ?_⟩
  let Utop : (XScheme k).affineOpens := ⟨⊤, isAffineOpen_top (XScheme k)⟩
  have hlocal_top : ∀ t : T, ∃ (W : T.affineOpens) (b : Γ(T, W.1)),
      t ∈ W.1 ∧ b ∈ nonZeroDivisors Γ(T, W.1) ∧
        Ideal.map (((Scheme.ΓSpecIso (.of (P4 k))).inv ≫ g.appLE ⊤ W.1 (fun _ _ => trivial)).hom)
          (ZIdeal k) = Ideal.span {b} := by
    intro t
    obtain ⟨U, V, hVU, a, htV, han, hmap⟩ := hg t
    -- Pick a basic open D(h) ⊆ U.1 containing g.base t
    have hgt : g.base t ∈ U.1 := hVU htV
    obtain ⟨h, hh_sub, hgt_h⟩ : ∃ h : Γ(XScheme k, ⊤),
        (XScheme k).basicOpen h ≤ U.1 ∧ g.base t ∈ (XScheme k).basicOpen h := by
      have hbas := isBasis_basicOpen (XScheme k)
      obtain ⟨B, ⟨h, rfl⟩, hgtB, hBU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hbas hgt
      exact ⟨h, hBU, hgtB⟩
    let Dh : (XScheme k).affineOpens :=
      ⟨(XScheme k).basicOpen h, (isAffineOpen_top (XScheme k)).basicOpen h⟩
    have hker_Dh : (iZMorph k).ker.ideal Dh =
        Ideal.map ((XScheme k).presheaf.map (homOfLE hh_sub).op).hom ((iZMorph k).ker.ideal U) :=
      ((iZMorph k).ker.map_ideal (U := Dh) (V := U) hh_sub).symm
    let hV : Γ(T, V.1) := g.appLE ⊤ V.1 (fun _ _ => trivial) h
    let W : T.affineOpens := ⟨T.basicOpen hV, V.2.basicOpen hV⟩
    have hpre : T.basicOpen hV = V.1 ⊓ g ⁻¹ᵁ (XScheme k).basicOpen h := by
      have hhV : hV = T.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (g.appTop h) := rfl
      rw [hhV, T.basicOpen_res, ← Scheme.preimage_basicOpen_top]
    have htW : t ∈ W.1 := by change t ∈ T.basicOpen hV; rw [hpre]; exact ⟨htV, hgt_h⟩
    have hWDh : W.1 ≤ g ⁻¹ᵁ Dh.1 := fun z hz =>
      ((by change z ∈ T.basicOpen hV at hz; rw [hpre] at hz; exact hz) : z ∈ V.1 ∧ _).2
    let resVW : Γ(T, V.1) ⟶ Γ(T, W.1) := T.presheaf.map (homOfLE (T.basicOpen_le hV)).op
    let : Algebra Γ(T, V.1) Γ(T, W.1) := resVW.hom.toAlgebra
    have : IsLocalization.Away hV Γ(T, W.1) := V.2.isLocalization_basicOpen hV
    let b : Γ(T, W.1) := resVW a
    have hbn : b ∈ nonZeroDivisors Γ(T, W.1) := away_mem_nonZeroDivisors hV han
    refine ⟨W, b, htW, hbn, ?_⟩
    have h1 := congrArg (Ideal.map resVW.hom) hmap
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_map, ← CommRingCat.hom_comp,
      Scheme.Hom.appLE_map] at h1
    have h2 : g.appLE U.1 W.1 ((T.basicOpen_le hV).trans hVU) =
        (XScheme k).presheaf.map (homOfLE hh_sub).op ≫ g.appLE Dh.1 W.1 hWDh :=
      (Scheme.Hom.map_appLE g hWDh (homOfLE hh_sub).op).symm
    rw [h2, CommRingCat.hom_comp, ← Ideal.map_map, ← hker_Dh] at h1
    have hDh_top : (iZMorph k).ker.ideal Dh =
        Ideal.map ((XScheme k).presheaf.map (homOfLE ((XScheme k).basicOpen_le h)).op).hom
          ((iZMorph k).ker.ideal Utop) := ((iZMorph k).ker.map_ideal (U := Dh) (V :=
            Utop) ((XScheme k).basicOpen_le h)).symm
    rw [hDh_top, iZ_ker_top, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp,
      Scheme.Hom.map_appLE, ← CommRingCat.hom_comp] at h1
    exact h1
  -- Step B: Given W with (φ f_1, φ f_2) = (b), b ∈ nonZeroDivisors, construct UNIQUE local lift
  -- on W and prove any global/local lift must coincide with it!
  have hunique_on_affine := isBlowup_on_affine k g
  -- Step C: Glue the unique local lifts across T!
  choose Wloc bloc htW hbnloc hspanloc using hlocal_top
  have hW_sup : ⨆ t : T, (Wloc t).1 = ⊤ :=
    eq_top_iff.mpr fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t, htW t⟩
  choose lLoc hlLoc using fun t : T =>
    (hunique_on_affine (Wloc t) (bloc t) (hbnloc t) (hspanloc t)).1
  have huniqLoc : ∀ (t : T) (m₁ m₂ : (Wloc t).1.toScheme ⟶ BScheme k),
      m₁ ≫ πMorph k = (Wloc t).1.ι ≫ g → m₂ ≫ πMorph k = (Wloc t).1.ι ≫ g → m₁ = m₂ :=
    fun t => (hunique_on_affine (Wloc t) (bloc t) (hbnloc t) (hspanloc t)).2
  -- Also uniqueness on any basic open inside Wloc t!
  have huniqBasic : ∀ (t : T) (f0 : Γ(T, (Wloc t).1))
      (m₁ m₂ : (T.basicOpen f0).toScheme ⟶ BScheme k),
      m₁ ≫ πMorph k = (T.basicOpen f0).ι ≫ g →
      m₂ ≫ πMorph k = (T.basicOpen f0).ι ≫ g → m₁ = m₂ := by
    intro t f0 m₁ m₂ hm₁ hm₂
    let W' : T.affineOpens := ⟨T.basicOpen f0, (Wloc t).2.basicOpen f0⟩
    let res : Γ(T, (Wloc t).1) ⟶ Γ(T, W'.1) :=
      T.presheaf.map (homOfLE (T.basicOpen_le f0)).op
    let : Algebra Γ(T, (Wloc t).1) Γ(T, W'.1) := res.hom.toAlgebra
    have : IsLocalization.Away f0 Γ(T, W'.1) := (Wloc t).2.isLocalization_basicOpen f0
    have hbn' : res (bloc t) ∈ nonZeroDivisors Γ(T, W'.1) := away_mem_nonZeroDivisors f0 (hbnloc t)
    have hsp' : Ideal.map (((Scheme.ΓSpecIso (.of (P4 k))).inv ≫
      g.appLE ⊤ W'.1 (fun _ _ => trivial)).hom)
        (ZIdeal k) = Ideal.span {res (bloc t)} := by
      have := congrArg (Ideal.map res.hom) (hspanloc t)
      have happ : g.appLE ⊤ (Wloc t).1 (fun _ _ => trivial) ≫ res =
          g.appLE ⊤ W'.1 (fun _ _ => trivial) := g.appLE_map _ (homOfLE (T.basicOpen_le _)).op
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_map, ← CommRingCat.hom_comp,
        Category.assoc, happ] at this
      exact this
    exact (hunique_on_affine W' (res (bloc t)) hbn' hsp').2 m₁ m₂ hm₁ hm₂
  -- Overlap agreement of lLoc t₁ and lLoc t₂ on (Wloc t₁).1 ⊓ (Wloc t₂).1
  have hagreeLoc : ∀ t₁ t₂ : T,
      Scheme.homOfLE _ inf_le_left ≫ lLoc t₁ =
        Scheme.homOfLE _ inf_le_right ≫ lLoc t₂ := by
    intro t₁ t₂
    let U12 : T.Opens := (Wloc t₁).1 ⊓ (Wloc t₂).1
    have hbas : ∀ z : U12, ∃ f0 : Γ(T, (Wloc t₁).1),
        T.basicOpen f0 ≤ U12 ∧ z.1 ∈ T.basicOpen f0 := by
      intro z
      have hz1 : z.1 ∈ (Wloc t₁).1 := z.2.1
      let U12_1 : (Wloc t₁).1.toScheme.Opens := (Wloc t₁).1.ι ⁻¹ᵁ U12
      obtain ⟨B, ⟨f', rfl⟩, hzB, hBU⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen (Wloc t₁).1.toScheme)
          (show (⟨z.1, hz1⟩ : (Wloc t₁).1) ∈ U12_1 from z.2)
      let f0 : Γ(T, (Wloc t₁).1) := (Wloc t₁).1.topIso.hom f'
      have heq : (Wloc t₁).1.toScheme.basicOpen f' = (Wloc t₁).1.ι ⁻¹ᵁ T.basicOpen f0 := by
        have hf' : f' = (Wloc t₁).1.topIso.inv f0 :=
          (Iso.hom_inv_id_apply (Wloc t₁).1.topIso f').symm
        rw [hf',
          ← (Wloc t₁).1.ι.preimage_image_eq ((Wloc t₁).1.toScheme.basicOpen ((Wloc t₁).1.topIso.inv
          f0)),
          Scheme.Opens.ι_image_basicOpen_topIso_inv (Wloc t₁).1 f0]
      refine ⟨f0, fun w hw => @hBU ⟨w, T.basicOpen_le f0 hw⟩ (heq.symm ▸ hw),
        by have : (⟨z.1, hz1⟩ : (Wloc t₁).1) ∈ (Wloc t₁).1.ι ⁻¹ᵁ T.basicOpen f0 := heq ▸ hzB
           exact this⟩
    choose f0 hf0_le hzf0 using hbas
    let Dcov : U12 → U12.toScheme.Opens := fun z => U12.ι ⁻¹ᵁ T.basicOpen (f0 z)
    have hDcov : ⨆ z : U12, Dcov z = ⊤ :=
      eq_top_iff.mpr fun z _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hzf0 z⟩
    refine (U12.toScheme.openCoverOfIsOpenCover Dcov hDcov).hom_ext _ _ fun z => ?_
    let jz : (Dcov z).toScheme ≅ (T.basicOpen (f0 z)).toScheme :=
      IsOpenImmersion.isoOfRangeEq ((Dcov z).ι ≫ U12.ι) (T.basicOpen (f0 z)).ι (by
        ext w
        rw [Scheme.Opens.range_ι]
        exact ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hw => ⟨⟨⟨w, hf0_le z hw⟩, hw⟩, rfl⟩⟩)
    change (Dcov z).ι ≫ _ = (Dcov z).ι ≫ _
    rw [← cancel_epi jz.inv]
    refine huniqBasic t₁ (f0 z) _ _ ?_ ?_
    · change jz.inv ≫ (Dcov z).ι ≫ (T.homOfLE inf_le_left ≫ lLoc t₁) ≫ πMorph k = _
      rw [Category.assoc (T.homOfLE _), hlLoc t₁, ← Category.assoc (T.homOfLE _),
        T.homOfLE_ι, ← Category.assoc (Dcov z).ι, ← Category.assoc jz.inv,
        IsOpenImmersion.isoOfRangeEq_inv_fac]
    · change jz.inv ≫ (Dcov z).ι ≫ (T.homOfLE inf_le_right ≫ lLoc t₂) ≫ πMorph k = _
      rw [Category.assoc (T.homOfLE _), hlLoc t₂, ← Category.assoc (T.homOfLE _),
        T.homOfLE_ι, ← Category.assoc (Dcov z).ι, ← Category.assoc jz.inv,
        IsOpenImmersion.isoOfRangeEq_inv_fac]
  let 𝒰T := T.openCoverOfIsOpenCover (fun t : T => (Wloc t).1) hW_sup
  let l : T ⟶ BScheme k := 𝒰T.glueMorphisms lLoc (fun t₁ t₂ =>
    opens_inf_glue_agree (Wloc t₁).1 (Wloc t₂).1 (lLoc t₁) (lLoc t₂) (hagreeLoc t₁ t₂))
  have hl_t : ∀ t : T, 𝒰T.f t ≫ l = lLoc t := fun t => 𝒰T.ι_glueMorphisms lLoc _ t
  have hl_π : l ≫ πMorph k = g :=
    𝒰T.hom_ext _ _ fun t =>
      (Category.assoc (𝒰T.f t) l (πMorph k)).symm.trans
        ((congrArg (· ≫ πMorph k) (hl_t t)).trans (hlLoc t))
  refine ⟨l, hl_π, fun l' hl' => 𝒰T.hom_ext _ _ fun t => ?_⟩
  exact (huniqLoc t ((Wloc t).1.ι ≫ l') (lLoc t)
    ((Category.assoc ((Wloc t).1.ι) l' (πMorph k)).trans
      (congrArg ((Wloc t).1.ι ≫ ·) hl')) (hlLoc t)).trans (hl_t t).symm

/-- `𝟙 B` is a normalization of `B` (since `B` is already an integral normal variety). -/
lemma isNormalization_id_B : OMA.S_mo_233482.IsNormalization (𝟙 (BScheme k)) := by
  exact ⟨inferInstance, isNormalScheme_B k, inferInstance,
    ⟨⊤, ⊤, by simp, ⟨⟨genericPoint (BScheme k), trivial⟩⟩,
      ⟨⟨genericPoint (BScheme k), trivial⟩⟩, by
        have : Scheme.Hom.resLE (𝟙 (BScheme k)) ⊤ ⊤ (by simp) = 𝟙 _ := by
          rw [← cancel_mono (⊤ : (BScheme k).Opens).ι, Scheme.Hom.resLE_comp_ι,
            Category.id_comp, Category.comp_id]
        rw [this]; infer_instance⟩⟩

end BlowupConstruction

/-! ### Section 6. `B` is not log canonical (discrepancy `-2 < -1`), and `OMA.disproof` -/

section BlowupNotLogCanonical

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

noncomputable abbrev W0Scheme := blowupU k false

noncomputable def r0Mk (P : MvPolynomial (Fin 5) k) : R0Ring k :=
  Ideal.Quotient.mk (Ideal.span {g0Poly k}) P

lemma r0Mk_pderiv4_ne_zero : r0Mk k (MvPolynomial.pderiv 4 (g0Poly k)) ≠ 0 := by
  have hpd : MvPolynomial.pderiv 4 (g0Poly k) =
      MvPolynomial.C (5 : k) * MvPolynomial.X 4 ^ 4 := by
    simp [g0Poly, MvPolynomial.pderiv_X,

      show MvPolynomial.C (5 : k) = 5 from map_ofNat MvPolynomial.C 5]
  rw [hpd]
  intro h0
  obtain ⟨α, hα⟩ := exists_fifth_root (-2 : k)
  have hα0 : α ≠ 0 := fun h => by rw [h] at hα; norm_num at hα
  let ev : P4 k →+* k := MvPolynomial.eval ![0, 1, 0, α]
  let ψ : R0Ring k →+* k := r0Lift k ev 0 (by simp [ev, f1Poly, f2Poly, hα])
  have hψ : ψ (r0Mk k (MvPolynomial.C (5 : k) * MvPolynomial.X 4 ^ 4)) = (5 : k) * α ^ 4 := by
    simp [ψ, r0Mk, r0Lift, ev]
  rw [h0, map_zero] at hψ
  exact mul_ne_zero (show (5 : k) ≠ 0 by norm_num) (pow_ne_zero 4 hα0) hψ.symm

omit [IsAlgClosed k] [CharZero k] in
lemma r0Mk_X0_ne_zero : r0Mk k (MvPolynomial.X 0) ≠ 0 := by
  intro h0
  let ψ : R0Ring k →+* k := r0Lift k (MvPolynomial.eval ![1, 0, 0, 0]) 1 (by simp [f1Poly, f2Poly])
  have hψ : ψ (r0Mk k (MvPolynomial.X 0)) = 1 := by simp [ψ, r0Mk, r0Lift]
  rw [h0, map_zero] at hψ
  exact zero_ne_one hψ

omit [IsAlgClosed k] [CharZero k] in
lemma r0Mk_X2_ne_zero : r0Mk k (MvPolynomial.X 2) ≠ 0 := by
  intro h0
  let ψ : R0Ring k →+* k := r0Lift k (MvPolynomial.eval ![0, 0, 1, 0]) 0 (by simp [f1Poly, f2Poly])
  have hψ : ψ (r0Mk k (MvPolynomial.X 2)) = 1 := by simp [ψ, r0Mk, r0Lift]
  rw [h0, map_zero] at hψ
  exact zero_ne_one hψ

/-- The codimension-4 center prime `p_0 = (x, y, z, t) = ker(x,y,z,t ↦ 0, u ↦ X)` in `R0Ring k`. -/
noncomputable def ev0Hom : R0Ring k →+* Polynomial k :=
  r0Lift k (MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 0, 0]) Polynomial.X
    (by simp [f1Poly, f2Poly])

noncomputable def p0Ideal : Ideal (R0Ring k) := RingHom.ker (ev0Hom k)

instance instIsPrimeP0 : (p0Ideal k).IsPrime := RingHom.ker_isPrime (ev0Hom k)

omit [IsAlgClosed k] [CharZero k] in
lemma ev0Hom_p4 (q : P4 k) :
    ev0Hom k (p4ToR0 k q) = MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 0, 0] q :=
  r0Lift_p4 k _ _ _ q

omit [IsAlgClosed k] [CharZero k] in
lemma ev0Hom_u0 : ev0Hom k (u0Elem k) = Polynomial.X :=
  r0Lift_u0 k _ _ _

noncomputable def p0Point : W0Scheme k :=
  let pt : PrimeSpectrum (R0Ring k) := { asIdeal := p0Ideal k, isPrime := instIsPrimeP0 k }
  pt

omit [CharZero k] in
/-- Strict prime chain `⊥ < q < p_0` in `R0Ring k`, so no height-1 prime of `R0Ring k`
contains `p_0`. -/
lemma not_p0_le_of_heightOne {P : Ideal (R0Ring k)} (hP : IsHeightOnePrime P) :
    ¬ (p0Ideal k ≤ P) := by
  intro hle
  obtain ⟨α, hα⟩ := exists_fifth_root (-1 : k)
  let vec : Fin 4 → MvPolynomial (Fin 2) k :=
    ![MvPolynomial.C α * MvPolynomial.X 0, MvPolynomial.X 0, 0,
      MvPolynomial.C α * MvPolynomial.X 0]
  let φ1 : P4 k →+* MvPolynomial (Fin 2) k := MvPolynomial.eval₂Hom MvPolynomial.C vec
  have hφ1_rel : MvPolynomial.X 1 * φ1 (f1Poly k) = φ1 (f2Poly k) := by
    have hCα : (MvPolynomial.C α : MvPolynomial (Fin 2) k) ^ 5 = -1 := by
      rw [← map_pow, hα, map_neg, map_one]
    have hf1 : φ1 (f1Poly k) = 0 := by
      simp only [φ1, f1Poly, map_add, map_pow, MvPolynomial.eval₂Hom_X']
      change (MvPolynomial.C α * MvPolynomial.X 0) ^ 5 + MvPolynomial.X 0 ^ 5 + 0 ^ 5 = 0
      rw [mul_pow, hCα]; ring
    have hf2 : φ1 (f2Poly k) = 0 := by
      have h2 : φ1 2 = 2 := map_ofNat φ1 2
      change φ1 (MvPolynomial.X 0 ^ 5 + 2 * MvPolynomial.X 1 ^ 5 + MvPolynomial.X 3 ^ 5) = 0
      rw [map_add, map_add, map_mul, map_pow, map_pow, map_pow, h2]
      simp only [φ1, MvPolynomial.eval₂Hom_X']
      change (MvPolynomial.C α * MvPolynomial.X 0) ^ 5 + 2 * MvPolynomial.X 0 ^ 5 +
        (MvPolynomial.C α * MvPolynomial.X 0) ^ 5 = 0
      rw [mul_pow, hCα]; ring
    rw [hf1, hf2, mul_zero]
  let ev1 : R0Ring k →+* MvPolynomial (Fin 2) k := r0Lift k φ1 (MvPolynomial.X 1) hφ1_rel
  have hev1_p4 : ∀ q : P4 k, ev1 (p4ToR0 k q) = φ1 q := r0Lift_p4 k φ1 (MvPolynomial.X 1) hφ1_rel
  have hev1_u0 : ev1 (u0Elem k) = MvPolynomial.X 1 := r0Lift_u0 k φ1 (MvPolynomial.X 1) hφ1_rel
  let Q : Ideal (R0Ring k) := RingHom.ker ev1
  have hQprime : Q.IsPrime := RingHom.ker_isPrime ev1
  have hQle : Q ≤ p0Ideal k := by
    let sp : MvPolynomial (Fin 2) k →+* Polynomial k :=
      MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]
    have hsp_φ1 : sp.comp φ1 = MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 0, 0] := by
      refine MvPolynomial.ringHom_ext (fun r => by
        simp only [RingHom.comp_apply, φ1, sp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C])
        fun i => ?_
      simp only [RingHom.comp_apply, φ1, MvPolynomial.eval₂Hom_X']
      have hs0 : sp (MvPolynomial.X 0) = 0 := MvPolynomial.eval₂Hom_X' _ _ 0
      fin_cases i
      · change sp (MvPolynomial.C α * MvPolynomial.X 0) = 0; rw [map_mul, hs0, mul_zero]
      · exact hs0
      · exact map_zero sp
      · change sp (MvPolynomial.C α * MvPolynomial.X 0) = 0; rw [map_mul, hs0, mul_zero]
    have hcomp : sp.comp ev1 = ev0Hom k := by
      refine r0_hom_ext k (RingHom.ext fun q => ?_) ?_
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hev1_p4, ev0Hom_p4]
        exact congrFun (congrArg DFunLike.coe hsp_φ1) q
      · simp only [RingHom.comp_apply, hev1_u0, ev0Hom_u0]
        exact MvPolynomial.eval₂Hom_X' _ _ 1
    intro x hx
    rw [p0Ideal, RingHom.mem_ker, ← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  have hy_p4 : r0Mk k (MvPolynomial.X 1) = p4ToR0 k (MvPolynomial.X 1) := by simp [p4ToR0, r0Mk]
  have hz_p4 : r0Mk k (MvPolynomial.X 2) = p4ToR0 k (MvPolynomial.X 2) := by simp [p4ToR0, r0Mk]
  have hQlt : Q < p0Ideal k := by
    refine lt_of_le_of_ne hQle fun heq => ?_
    have hy_p0 : r0Mk k (MvPolynomial.X 1) ∈ p0Ideal k := by
      rw [p0Ideal, RingHom.mem_ker, hy_p4, ev0Hom_p4, MvPolynomial.eval₂Hom_X']; rfl
    have hy_Q : ev1 (r0Mk k (MvPolynomial.X 1)) = 0 := by
      have hm : r0Mk k (MvPolynomial.X 1) ∈ Q := heq.symm ▸ hy_p0
      exact hm
    rw [hy_p4, hev1_p4] at hy_Q
    have hy_ev : φ1 (MvPolynomial.X 1) = MvPolynomial.X 0 := MvPolynomial.eval₂Hom_X' _ _ 1
    have := congrArg (MvPolynomial.eval ![1, 0]) (hy_ev.symm.trans hy_Q)
    simp at this
  have hQne : Q ≠ ⊥ := by
    intro hbot
    have hz_Q : r0Mk k (MvPolynomial.X 2) ∈ Q := by
      rw [RingHom.mem_ker, hz_p4, hev1_p4, show φ1 (MvPolynomial.X 2) = 0 from
        MvPolynomial.eval₂Hom_X' _ _ 2]
    exact r0Mk_X2_ne_zero k (Ideal.mem_bot.mp (hbot ▸ hz_Q))
  exact hQne (hP.2.2 Q hQprime (lt_of_lt_of_le hQlt hle))

omit [IsAlgClosed k] in
/-- Jacobian locus lemma: for any prime `P` of `R0Ring k`, if `¬ (p0Ideal k ≤ P)` then some
coordinate derivative `pderiv j (g0Poly k)` lies outside `P`. -/
lemma exists_pderiv_g0_not_mem {P : Ideal (R0Ring k)} [hPp : P.IsPrime]
    (hnot : ¬ (p0Ideal k ≤ P)) :
    ∃ j : Fin 5, r0Mk k (MvPolynomial.pderiv j (g0Poly k)) ∉ P := by
  by_contra hall; push Not at hall
  apply hnot
  have h5u : IsUnit (r0Mk k (MvPolynomial.C (5 : k))) :=
    IsUnit.map (Ideal.Quotient.mk _ |>.comp MvPolynomial.C) (IsUnit.mk0 (5 : k) (by norm_num))
  have hmem_of_5pow : ∀ (a x : R0Ring k),
      r0Mk k (MvPolynomial.C (5 : k)) * a * x ^ 4 ∈ P → a ∈ P ∨ x ∈ P := by
    intro a x h
    rcases hPp.mem_or_mem h with h5a | hx4
    · rcases hPp.mem_or_mem h5a with h5 | ha
      · exact (hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h5 h5u)).elim
      · exact Or.inl ha
    · exact Or.inr (hPp.mem_of_pow_mem 4 hx4)
  let x := r0Mk k (MvPolynomial.X 0)
  let y := r0Mk k (MvPolynomial.X 1)
  let z := r0Mk k (MvPolynomial.X 2)
  let u := r0Mk k (MvPolynomial.X 3)
  let t := r0Mk k (MvPolynomial.X 4)
  have hpd0 : r0Mk k (MvPolynomial.pderiv 0 (g0Poly k)) =
      r0Mk k (MvPolynomial.C 5) * (1 - u) * x ^ 4 := by
    change r0Mk k _ = r0Mk k (MvPolynomial.C 5 * (1 - MvPolynomial.X 3) * MvPolynomial.X 0 ^ 4)
    congr 1
    simp [g0Poly, MvPolynomial.pderiv_X, show MvPolynomial.C (5 : k) = 5 from
      map_ofNat MvPolynomial.C 5]; ring
  have hpd1 : r0Mk k (MvPolynomial.pderiv 1 (g0Poly k)) =
      r0Mk k (MvPolynomial.C 5) * (r0Mk k (MvPolynomial.C 2) - u) * y ^ 4 := by
    change r0Mk k _ =
      r0Mk k (MvPolynomial.C 5 * (MvPolynomial.C 2 - MvPolynomial.X 3) * MvPolynomial.X 1 ^ 4)
    congr 1
    simp [g0Poly, MvPolynomial.pderiv_X, show MvPolynomial.C (5 : k) = 5 from
      map_ofNat MvPolynomial.C 5]; ring
  have hpd2 : r0Mk k (MvPolynomial.pderiv 2 (g0Poly k)) =
      r0Mk k (MvPolynomial.C 5) * (-u) * z ^ 4 := by
    change r0Mk k _ = r0Mk k (MvPolynomial.C 5 * (-MvPolynomial.X 3) * MvPolynomial.X 2 ^ 4)
    congr 1
    simp [g0Poly, MvPolynomial.pderiv_X, show MvPolynomial.C (5 : k) = 5 from
      map_ofNat MvPolynomial.C 5]; ring
  have hpd3 : r0Mk k (MvPolynomial.pderiv 3 (g0Poly k)) = -(x ^ 5 + y ^ 5 + z ^ 5) := by
    simp only [x, y, z, r0Mk, ← map_pow, ← map_add, ← map_neg]; congr 1
    simp [g0Poly, MvPolynomial.pderiv_X]
  have hpd4 : r0Mk k (MvPolynomial.pderiv 4 (g0Poly k)) =
      r0Mk k (MvPolynomial.C 5) * 1 * t ^ 4 := by
    simp only [t, r0Mk, ← map_one (Ideal.Quotient.mk _), ← map_pow, ← map_mul]; congr 1
    simp [g0Poly, MvPolynomial.pderiv_X,

      show MvPolynomial.C (5 : k) = 5 from map_ofNat MvPolynomial.C 5]
  have ht : t ∈ P := (hmem_of_5pow 1 t (hpd4 ▸ hall 4)).resolve_left
    (fun h1 => hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one))
  have hx_or := hmem_of_5pow (1 - u) x (hpd0 ▸ hall 0)
  have hy_or := hmem_of_5pow (r0Mk k (MvPolynomial.C 2) - u) y (hpd1 ▸ hall 1)
  have hz_or := hmem_of_5pow (-u) z (hpd2 ▸ hall 2)
  have hsum : x ^ 5 + y ^ 5 + z ^ 5 ∈ P := by
    have := P.neg_mem (hpd3 ▸ hall 3); simpa using this
  have h1_not_both_u : ¬ (1 - u ∈ P ∧ -u ∈ P) := fun ⟨h1, h2⟩ => by
    have : (1 : R0Ring k) ∈ P := by
      have := P.sub_mem h1 h2; rwa [show 1 - u - -u = 1 by ring] at this
    exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P this isUnit_one)
  have h1_not_both_2 : ¬ (1 - u ∈ P ∧ r0Mk k (MvPolynomial.C 2) - u ∈ P) := fun ⟨h1, h2⟩ => by
    have : (1 : R0Ring k) ∈ P := by
      have := P.sub_mem h2 h1
      have heq : r0Mk k (MvPolynomial.C 2) - u - (1 - u) = 1 := by
        simp only [r0Mk, ← map_one (Ideal.Quotient.mk _)]
        simp [map_ofNat]; ring
      rwa [heq] at this
    exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P this isUnit_one)
  have h2_not_both_u : ¬ (r0Mk k (MvPolynomial.C 2) - u ∈ P ∧ -u ∈ P) := fun ⟨h1, h2⟩ => by
    have : r0Mk k (MvPolynomial.C 2) ∈ P := by
      have := P.sub_mem h1 h2; rwa [show r0Mk k (MvPolynomial.C 2) - u - -u =
        r0Mk k (MvPolynomial.C 2) by ring] at this
    have h2u : IsUnit (r0Mk k (MvPolynomial.C (2 : k))) :=
      IsUnit.map ((Ideal.Quotient.mk _).comp MvPolynomial.C) (IsUnit.mk0 (2 : k) (by norm_num))
    exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P this h2u)
  have hxyz : x ∈ P ∧ y ∈ P ∧ z ∈ P := by
    rcases hx_or with h1u | hx
    · have hy : y ∈ P := hy_or.resolve_left (fun h => h1_not_both_2 ⟨h1u, h⟩)
      have hz : z ∈ P := hz_or.resolve_left (fun h => h1_not_both_u ⟨h1u, h⟩)
      have hx5 : x ^ 5 ∈ P := by
        have := P.sub_mem hsum (P.add_mem (P.pow_mem_of_mem hy 5 (by norm_num))
          (P.pow_mem_of_mem hz 5 (by norm_num)))
        rwa [show x ^ 5 + y ^ 5 + z ^ 5 - (y ^ 5 + z ^ 5) = x ^ 5 by ring] at this
      exact ⟨hPp.mem_of_pow_mem 5 hx5, hy, hz⟩
    · rcases hy_or with h2u | hy
      · have hz : z ∈ P := hz_or.resolve_left (fun h => h2_not_both_u ⟨h2u, h⟩)
        have hy5 : y ^ 5 ∈ P := by
          have := P.sub_mem hsum (P.add_mem (P.pow_mem_of_mem hx 5 (by norm_num))
            (P.pow_mem_of_mem hz 5 (by norm_num)))
          rwa [show x ^ 5 + y ^ 5 + z ^ 5 - (x ^ 5 + z ^ 5) = y ^ 5 by ring] at this
        exact ⟨hx, hPp.mem_of_pow_mem 5 hy5, hz⟩
      · rcases hz_or with _ | hz
        · have hz5 : z ^ 5 ∈ P := by
            have := P.sub_mem hsum (P.add_mem (P.pow_mem_of_mem hx 5 (by norm_num))
              (P.pow_mem_of_mem hy 5 (by norm_num)))
            rwa [show x ^ 5 + y ^ 5 + z ^ 5 - (x ^ 5 + y ^ 5) = z ^ 5 by ring] at this
          exact ⟨hx, hy, hPp.mem_of_pow_mem 5 hz5⟩
        · exact ⟨hx, hy, hz⟩
  -- Show p0Ideal k ≤ Ideal.span {x, y, z, t} ≤ P
  intro r hr
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective r
  let liftU : Polynomial k →+* R0Ring k :=
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk _).comp MvPolynomial.C) u
  have hmod : ∀ F : MvPolynomial (Fin 5) k,
      r0Mk k F - liftU (ev0Hom k (r0Mk k F)) ∈ P := by
    intro F
    refine MvPolynomial.induction_on (motive := fun F => r0Mk k F -
      liftU (ev0Hom k (r0Mk k F)) ∈ P) F
      (fun c => by
        have : ev0Hom k (r0Mk k (MvPolynomial.C c)) = Polynomial.C c := by
          simp [ev0Hom, r0Mk, r0Lift, MvPolynomial.eval₂_C]
        rw [this]; simp [liftU, r0Mk])
      (fun a b ha hb => by
        have : r0Mk k (a + b) - liftU (ev0Hom k (r0Mk k (a + b))) =
            (r0Mk k a - liftU (ev0Hom k (r0Mk k a))) +
            (r0Mk k b - liftU (ev0Hom k (r0Mk k b))) := by simp [r0Mk, map_add]; ring
        rw [this]; exact P.add_mem ha hb)
      (fun a i ha => by
        have hm : r0Mk k (a * MvPolynomial.X i) = r0Mk k a * r0Mk k (MvPolynomial.X i) :=
          map_mul _ _ _
        rw [hm, map_mul, map_mul]
        fin_cases i
        · have h0 : ev0Hom k x = 0 := by simp [ev0Hom, x, r0Mk, r0Lift]
          change r0Mk k a * x - liftU (ev0Hom k (r0Mk k a)) * liftU (ev0Hom k x) ∈ P
          rw [h0, map_zero, mul_zero, sub_zero]; exact P.mul_mem_left _ hxyz.1
        · have h0 : ev0Hom k y = 0 := by simp [ev0Hom, y, r0Mk, r0Lift]
          change r0Mk k a * y - liftU (ev0Hom k (r0Mk k a)) * liftU (ev0Hom k y) ∈ P
          rw [h0, map_zero, mul_zero, sub_zero]; exact P.mul_mem_left _ hxyz.2.1
        · have h0 : ev0Hom k z = 0 := by simp [ev0Hom, z, r0Mk, r0Lift]
          change r0Mk k a * z - liftU (ev0Hom k (r0Mk k a)) * liftU (ev0Hom k z) ∈ P
          rw [h0, map_zero, mul_zero, sub_zero]; exact P.mul_mem_left _ hxyz.2.2
        · have hu' : liftU (ev0Hom k u) = u := by simp [ev0Hom, u, r0Mk, r0Lift, liftU]
          change r0Mk k a * u - liftU (ev0Hom k (r0Mk k a)) * liftU (ev0Hom k u) ∈ P
          rw [hu', ← sub_mul]; exact P.mul_mem_right u ha
        · have h0 : ev0Hom k t = 0 := by simp [ev0Hom, t, r0Mk, r0Lift]
          change r0Mk k a * t - liftU (ev0Hom k (r0Mk k a)) * liftU (ev0Hom k t) ∈ P
          rw [h0, map_zero, mul_zero, sub_zero]; exact P.mul_mem_left _ ht)
  have hQ := hmod Q
  have hr0 : ev0Hom k (r0Mk k Q) = 0 := hr
  rw [hr0, map_zero, sub_zero] at hQ; exact hQ

/-- Function field isomorphism `ψ0 : B.functionField ≃ₐ[k] W0.functionField` induced by the open
immersion `ι_0 : W_0 ⟶ B`, compatible with `ι_0.stalkMap p` for every `p : W_0`. -/
lemma openImmersion_functionField_equiv :
    have : IsIntegral (W0Scheme k) := by
      dsimp [W0Scheme, blowupU]; exact isIntegral_of_isAffine_of_isDomain _
    letI : Algebra k (BScheme k).functionField :=
      (OMA.S_mo_233482.toFunctionField k (sBMorph k)).toAlgebra
    letI : Algebra k (W0Scheme k).functionField :=
      (OMA.S_mo_233482.toFunctionField k (ιChart k false ≫ sBMorph k)).toAlgebra
    ∃ ψ0 : (BScheme k).functionField ≃ₐ[k] (W0Scheme k).functionField,
      ∀ (p : W0Scheme k) (a : (BScheme k).presheaf.stalk ((ιChart k false).base p)),
        ψ0 (algebraMap _ (BScheme k).functionField a) =
          algebraMap _ (W0Scheme k).functionField ((ιChart k false).stalkMap p a) := by
  have : IsIntegral (W0Scheme k) := by
    dsimp [W0Scheme, blowupU]; exact isIntegral_of_isAffine_of_isDomain _
  let sW0 := ιChart k false ≫ sBMorph k
  let : Algebra k (BScheme k).functionField :=
    (OMA.S_mo_233482.toFunctionField k (sBMorph k)).toAlgebra
  let : Algebra k (W0Scheme k).functionField :=
    (OMA.S_mo_233482.toFunctionField k sW0).toAlgebra
  let η0 : W0Scheme k := genericPoint (W0Scheme k)
  have hgen : (ιChart k false).base η0 = genericPoint (BScheme k) := by
    refine (isGenericPoint_def.mpr ?_).eq (genericPoint_spec (BScheme k))
    have hd : Dense (Set.range (ιChart k false).base) := by
      rw [dense_iff_inter_open]
      intro U hU hUne
      simpa only [Set.univ_inter] using (IrreducibleSpace.isIrreducible_univ (BScheme k)).2 U _ hU
        (ιChart k false).isOpenEmbedding.isOpen_range
        (by simpa using hUne) ⟨(ιChart k false).base η0, trivial, η0, rfl⟩
    refine le_antisymm (Set.subset_univ _) ?_
    rw [← hd.closure_eq]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure ({η0} : Set (W0Scheme k)) := by
      rw [(genericPoint_spec (W0Scheme k)).def]; trivial
    simpa only [Set.image_singleton] using
      image_closure_subset_closure_image (ιChart k false).base.hom.continuous ⟨y, hy, rfl⟩
  have : IsIso ((ιChart k false).stalkMap η0) := inferInstance
  let isoRing : (BScheme k).functionField ≅ (W0Scheme k).functionField :=
    (BScheme k).presheaf.stalkCongr (Inseparable.of_eq hgen.symm) ≪≫
      asIso ((ιChart k false).stalkMap η0)
  let eRing : (BScheme k).functionField ≃+* (W0Scheme k).functionField :=
    isoRing.commRingCatIsoToRingEquiv
  have hstalk : ∀ (p : W0Scheme k) (a : (BScheme k).presheaf.stalk ((ιChart k false).base p)),
      eRing (algebraMap _ (BScheme k).functionField a) =
        algebraMap _ (W0Scheme k).functionField ((ιChart k false).stalkMap p a) := by
    intro p a
    have hsp0 : η0 ⤳ p := (genericPoint_spec (W0Scheme k)).specializes trivial
    have hspB : genericPoint (BScheme k) ⤳ (ιChart k false).base p :=
      (genericPoint_spec (BScheme k)).specializes trivial
    change ((BScheme k).presheaf.stalkSpecializes hspB ≫ isoRing.hom) a =
      ((ιChart k false).stalkMap p ≫ (W0Scheme k).presheaf.stalkSpecializes hsp0) a
    have hspB' : (ιChart k false).base η0 ⤳ (ιChart k false).base p := hgen.symm ▸ hspB
    have h1 : (BScheme k).presheaf.stalkSpecializes hspB ≫
        ((BScheme k).presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom =
        (BScheme k).presheaf.stalkSpecializes hspB' := by
      change (BScheme k).presheaf.stalkSpecializes hspB ≫
        (BScheme k).presheaf.stalkSpecializes (Inseparable.of_eq hgen.symm).ge = _
      exact TopCat.Presheaf.stalkSpecializes_comp _ _ _
    simp only [isoRing, Iso.trans_hom, ← Category.assoc, h1]
    exact (Scheme.Hom.stalkSpecializes_stalkMap_apply (ιChart k false) η0 p hsp0 a)
  refine ⟨{ eRing with
    commutes' := fun r => by
      have : Nonempty (⊤ : (BScheme k).Opens) := ⟨⟨genericPoint (BScheme k), trivial⟩⟩
      have : Nonempty (⊤ : (W0Scheme k).Opens) := ⟨⟨η0, trivial⟩⟩
      let gB : Γ(BScheme k, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (sBMorph k).appTop) r
      change eRing ((BScheme k).germToFunctionField ⊤ gB) =
        (W0Scheme k).germToFunctionField ⊤ ((ιChart k false).appTop gB)
      have hgm : (ιChart k false).stalkMap η0
          ((BScheme k).presheaf.germ ⊤ ((ιChart k false).base η0) trivial gB) =
          (W0Scheme k).presheaf.germ ⊤ η0 trivial ((ιChart k false).appTop gB) := by
        exact Scheme.Hom.germ_stalkMap_apply (ιChart k false) ⊤ η0 trivial gB
      rw [← (BScheme k).algebraMap_germ_eq_germToFunctionField (U := ⊤)
          (x := (ιChart k false).base η0) trivial gB,
        hstalk η0, hgm,
        (W0Scheme k).algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := η0) trivial] },
    hstalk⟩

/-- Exceptional model ring `YRing k = (B0Ring k)[X]`, presentation via `gEPoly k`, and morphism
`α_f : R0Ring k →ₐ[k] YRing k` (`x ↦ X, y ↦ X y_1, z ↦ X z_1, u ↦ u, t ↦ X t_1`). -/
noncomputable def yEquivHypersurface :
    (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) ≃ₐ[k] YRing k := by
  let y1B : B0Ring k := AdjoinRoot.of _ (Polynomial.C (MvPolynomial.X 0))
  let z1B : B0Ring k := AdjoinRoot.of _ (Polynomial.C (MvPolynomial.X 1))
  let uB : B0Ring k := AdjoinRoot.of _ Polynomial.X
  let t1B : B0Ring k := AdjoinRoot.root _
  have ht1_5 : t1B ^ 5 = uB * (1 + y1B ^ 5 + z1B ^ 5) -
      (1 + algebraMap k (B0Ring k) 2 * y1B ^ 5) := by
    have : t1B ^ 5 - AdjoinRoot.of _ (hEPoly k) = 0 := by
      have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 5 - Polynomial.C (hEPoly k))
      rwa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    have h1 := sub_eq_zero.mp this
    rw [h1]
    have h2' : algebraMap k (B0Ring k) 2 =
        AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C (hEPoly k))
          (Polynomial.C (MvPolynomial.C (2 : k))) := rfl
    rw [h2']
    let ofB := AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C (hEPoly k))
    have hE_eq : hEPoly k = Polynomial.X *
        (1 + Polynomial.C (MvPolynomial.X 0) ^ 5 + Polynomial.C (MvPolynomial.X 1) ^ 5) -
        (1 + Polynomial.C (MvPolynomial.C (2 : k)) * Polynomial.C (MvPolynomial.X 0) ^ 5) := by
      simp only [hEPoly, map_add, map_mul, map_pow, map_one]; ring
    have hE_of : ofB (hEPoly k) = ofB (Polynomial.X *
        (1 + Polynomial.C (MvPolynomial.X 0) ^ 5 + Polynomial.C (MvPolynomial.X 1) ^ 5) -
        (1 + Polynomial.C (MvPolynomial.C (2 : k)) * Polynomial.C (MvPolynomial.X 0) ^ 5)) :=
      congrArg ofB hE_eq
    change ofB (hEPoly k) = _
    rw [hE_of]
    simp only [ofB, y1B, z1B, uB, map_sub, map_add, map_mul, map_pow, map_one]
  let toY : MvPolynomial (Fin 5) k →ₐ[k] YRing k :=
    MvPolynomial.aeval
      ![Polynomial.X, Polynomial.C y1B, Polynomial.C z1B, Polynomial.C uB, Polynomial.C t1B]
  have htoY_g : toY (gEPoly k) = 0 := by
    simp only [toY, gEPoly, map_sub, map_add, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have h2 : algebraMap k (YRing k) 2 = Polynomial.C (algebraMap k (B0Ring k) 2) := rfl
    rw [h2, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ht1_5]
    simp [map_sub, map_add, map_mul, map_one]
  let φ : (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) →ₐ[k] YRing k :=
    Ideal.Quotient.liftₐ (Ideal.span {gEPoly k}) toY (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨H, rfl⟩
      rw [map_mul, htoY_g, zero_mul])
  let qMk : MvPolynomial (Fin 5) k →+* (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) :=
    Ideal.Quotient.mk _
  let fromM2 : MvPolynomial (Fin 2) k →+* (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) :=
    MvPolynomial.eval₂Hom (qMk.comp MvPolynomial.C)
      ![qMk (MvPolynomial.X 1), qMk (MvPolynomial.X 2)]
  let fromPM2 : Polynomial (MvPolynomial (Fin 2) k) →+*
      (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) :=
    Polynomial.eval₂RingHom fromM2 (qMk (MvPolynomial.X 3))
  let fromB0 : B0Ring k →+* (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) :=
    AdjoinRoot.lift fromPM2 (qMk (MvPolynomial.X 4)) (by
      have h0 : qMk (gEPoly k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hf : fromPM2 (hEPoly k) =
          qMk (MvPolynomial.X 3) * (1 + qMk (MvPolynomial.X 1) ^ 5 + qMk (MvPolynomial.X 2) ^ 5) -
            (1 + qMk (MvPolynomial.C 2) * qMk (MvPolynomial.X 1) ^ 5) := by
        have hx0 : fromM2 (MvPolynomial.X 0) = qMk (MvPolynomial.X 1) :=
          MvPolynomial.eval₂Hom_X' _ _ 0
        have hx1 : fromM2 (MvPolynomial.X 1) = qMk (MvPolynomial.X 2) :=
          MvPolynomial.eval₂Hom_X' _ _ 1
        have hc2 : fromM2 (MvPolynomial.C 2) = qMk (MvPolynomial.C 2) :=
          MvPolynomial.eval₂_C _ _ 2
        have hX : fromPM2 Polynomial.X = qMk (MvPolynomial.X 3) := Polynomial.eval₂_X _ _
        have hC : ∀ m, fromPM2 (Polynomial.C m) = fromM2 m := fun m => Polynomial.eval₂_C _ _
        simp only [hEPoly, map_sub, map_add, map_mul, map_pow, map_one, hX, hC, hx0, hx1, hc2]
        ring
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hf]
      change qMk (MvPolynomial.X 4) ^ 5 -
        (qMk (MvPolynomial.X 3) * (1 + qMk (MvPolynomial.X 1) ^ 5 + qMk (MvPolynomial.X 2) ^ 5) -
          (1 + qMk (MvPolynomial.C 2) * qMk (MvPolynomial.X 1) ^ 5)) = 0
      rw [← map_one qMk, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add,
        ← map_add, ← map_mul, ← map_sub, ← map_sub]
      exact h0)
  let ψ : YRing k →+* (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) :=
    Polynomial.eval₂RingHom fromB0 (qMk (MvPolynomial.X 0))
  have hleft : ∀ z, ψ (φ z) = z := by
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ψ (toY P) = qMk P
    induction P using MvPolynomial.induction_on with
    | C r =>
      rw [show toY (MvPolynomial.C r) =
        Polynomial.C (AdjoinRoot.of _ (Polynomial.C (MvPolynomial.C r))) by
          rw [MvPolynomial.aeval_C]; rfl]
      simp [ψ, fromB0, fromPM2, fromM2]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, ha]; congr 1
      fin_cases i <;>
        simp [toY, ψ, fromB0, fromPM2, fromM2, y1B, z1B, uB, t1B]
  have hright : ∀ z, φ (ψ z) = z := by
    intro z
    refine Polynomial.induction_on' z (fun a b ha hb => by simp [map_add, ha, hb]) fun n b => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hX : φ (ψ Polynomial.X) = Polynomial.X := by
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change toY (MvPolynomial.X 0) = _; simp [toY]
    rw [hX]; congr 1
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
    refine Polynomial.induction_on' Q (fun a c ha hc => by simp [map_add, ha, hc]) fun m P => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      map_mul, map_pow, map_mul, map_pow]
    have ht : φ (ψ (Polynomial.C t1B)) = Polynomial.C t1B := by
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, fromB0, t1B,
        AdjoinRoot.lift_root]
      exact MvPolynomial.aeval_X _ 4
    change φ (ψ (Polynomial.C (AdjoinRoot.of _ P))) * φ (ψ (Polynomial.C t1B)) ^ m =
      Polynomial.C (AdjoinRoot.of _ P) * Polynomial.C t1B ^ m
    rw [ht]; congr 1
    refine Polynomial.induction_on' P (fun a c ha hc => by simp [map_add, ha, hc]) fun l M => ?_
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hu : φ (ψ (Polynomial.C uB)) = Polynomial.C uB := by
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, fromB0, uB,
        AdjoinRoot.lift_of, fromPM2, Polynomial.eval₂_X]
      exact MvPolynomial.aeval_X _ 3
    change φ (ψ (Polynomial.C (AdjoinRoot.of _ (Polynomial.C M)))) *
        φ (ψ (Polynomial.C uB)) ^ l =
      Polynomial.C (AdjoinRoot.of _ (Polynomial.C M)) * Polynomial.C uB ^ l
    rw [hu]; congr 1
    induction M using MvPolynomial.induction_on with
    | C r =>
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, fromB0, AdjoinRoot.lift_of,
        fromPM2, fromM2, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
      change toY (MvPolynomial.C r) = _; rw [MvPolynomial.aeval_C]; rfl
    | add a c ha hc => simp only [map_add, ha, hc]
    | mul_X a i ha =>
      simp only [map_mul, ha]; congr 1
      fin_cases i
      · simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, fromB0,
          AdjoinRoot.lift_of, fromPM2, fromM2, MvPolynomial.eval₂Hom_X']
        exact MvPolynomial.aeval_X _ 1
      · simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, fromB0,
          AdjoinRoot.lift_of, fromPM2, fromM2, MvPolynomial.eval₂Hom_X']
        exact MvPolynomial.aeval_X _ 2
  exact AlgEquiv.ofAlgHom φ
    { ψ with commutes' := fun r => by rw [← φ.commutes r]; exact hleft (algebraMap k _ r) }
    (AlgHom.ext hright) (AlgHom.ext hleft)

omit [IsAlgClosed k] [CharZero k] in
lemma yEquivHypersurface_mk_X (i : Fin 5) :
    yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X i)) =
      (![Polynomial.X,
        Polynomial.C (AdjoinRoot.of _ (Polynomial.C (MvPolynomial.X 0))),
        Polynomial.C (AdjoinRoot.of _ (Polynomial.C (MvPolynomial.X 1))),
        Polynomial.C (AdjoinRoot.of _ Polynomial.X),
        Polynomial.C (AdjoinRoot.root _)] : Fin 5 → YRing k) i := by
  change MvPolynomial.aeval _ (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ i

noncomputable def r0ToY : R0Ring k →ₐ[k] YRing k :=
  let yEq := (yEquivHypersurface k).toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {gEPoly k}))
  let Xy := yEq (MvPolynomial.X 0)
  let y1 := yEq (MvPolynomial.X 1)
  let z1 := yEq (MvPolynomial.X 2)
  let u1 := yEq (MvPolynomial.X 3)
  let t1 := yEq (MvPolynomial.X 4)
  Ideal.Quotient.liftₐ (Ideal.span {g0Poly k})
    (MvPolynomial.aeval ![Xy, Xy * y1, Xy * z1, u1, Xy * t1])
    (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨H, rfl⟩
      rw [map_mul]
      suffices h0 : MvPolynomial.aeval ![Xy, Xy * y1, Xy * z1, u1, Xy * t1] (g0Poly k) = 0 by
        rw [h0, zero_mul]
      have hgE : yEq (gEPoly k) = 0 := by
        simp [yEq]
      have hgE' : t1 ^ 5 - (u1 * (1 + y1 ^ 5 + z1 ^ 5) -
          (1 + algebraMap k (YRing k) 2 * y1 ^ 5)) = 0 := by
        simpa [gEPoly, y1, z1, u1, t1, map_sub, map_add, map_mul, map_pow, map_one,
          AlgHom.commutes] using hgE
      have h2e : yEq (MvPolynomial.C 2) = algebraMap k (YRing k) 2 := by
        change yEq (algebraMap k _ 2) = _; exact yEq.commutes 2
      simp only [g0Poly, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hgE' ⊢
      linear_combination Xy ^ 5 * hgE')

omit [IsAlgClosed k] [CharZero k] in
lemma r0ToY_mk_X (i : Fin 5) :
    r0ToY k (r0Mk k (MvPolynomial.X i)) =
      let yk := fun j => yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k})
        (MvPolynomial.X j))
      (![yk 0, yk 0 * yk 1, yk 0 * yk 2, yk 3, yk 0 * yk 4] : Fin 5 → YRing k) i := by
  change MvPolynomial.aeval _ (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ i

omit [IsAlgClosed k] [CharZero k] in
lemma r0ToY_X0 : r0ToY k (r0Mk k (MvPolynomial.X 0)) = (Polynomial.X : YRing k) := by
  rw [r0ToY_mk_X]; dsimp only
  rw [Matrix.cons_val_zero, yEquivHypersurface_mk_X, Matrix.cons_val_zero]

omit [IsAlgClosed k] [CharZero k] in
/-- Birationality algebra isomorphism `(R0Ring k)_{X_0} ≃ₐ[k] (YRing k)_X`. -/
lemma r0ToY_away_bijective :
    Function.Bijective
      (IsLocalization.Away.lift (S := Localization.Away (r0Mk k (MvPolynomial.X 0)))
        (r0Mk k (MvPolynomial.X 0))
        (g := (algebraMap (YRing k) (Localization.Away (Polynomial.X : YRing k))).comp
          (r0ToY k).toRingHom)
        (by
          have hX : (r0ToY k).toRingHom (r0Mk k (MvPolynomial.X 0)) = Polynomial.X := r0ToY_X0 k
          rw [RingHom.comp_apply, hX]
          exact IsLocalization.map_units (M := Submonoid.powers (Polynomial.X : YRing k))
            (Localization.Away (Polynomial.X : YRing k)) ⟨Polynomial.X, 1, pow_one _⟩)) := by
  have hXu : IsUnit ((algebraMap (YRing k) (Localization.Away (Polynomial.X : YRing k))).comp
      (r0ToY k).toRingHom (r0Mk k (MvPolynomial.X 0))) := by
    have hX : (r0ToY k).toRingHom (r0Mk k (MvPolynomial.X 0)) = Polynomial.X := r0ToY_X0 k
    rw [RingHom.comp_apply, hX]
    exact IsLocalization.map_units (M := Submonoid.powers (Polynomial.X : YRing k))
      (Localization.Away (Polynomial.X : YRing k)) ⟨Polynomial.X, 1, pow_one _⟩
  let x0 : R0Ring k := r0Mk k (MvPolynomial.X 0)
  let L0 := Localization.Away x0
  let LY := Localization.Away (Polynomial.X : YRing k)
  let αL : L0 →+* LY := IsLocalization.Away.lift x0
    (g := (algebraMap (YRing k) LY).comp (r0ToY k).toRingHom) hXu
  have hαL : ∀ r : R0Ring k, αL (algebraMap (R0Ring k) L0 r) =
      algebraMap (YRing k) LY (r0ToY k r) :=
    IsLocalization.Away.lift_eq x0 hXu
  let xInv : L0 := IsLocalization.Away.invSelf x0
  have hxInv : algebraMap (R0Ring k) L0 x0 * xInv = 1 :=
    IsLocalization.Away.mul_invSelf x0
  let q5ToL0 : MvPolynomial (Fin 5) k →+* L0 :=
    MvPolynomial.eval₂Hom ((algebraMap (R0Ring k) L0).comp ((Ideal.Quotient.mk _).comp
      MvPolynomial.C))
      ![algebraMap (R0Ring k) L0 x0,
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) * xInv,
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2)) * xInv,
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 3)),
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4)) * xInv]
  have hq5_gE : q5ToL0 (gEPoly k) = 0 := by
    have hg0 : algebraMap (R0Ring k) L0 (r0Mk k (g0Poly k)) = 0 := by
      rw [show r0Mk k (g0Poly k) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    have hx5 : algebraMap (R0Ring k) L0 x0 ^ 5 * xInv ^ 5 = 1 := by
      rw [← mul_pow, hxInv, one_pow]
    have hcalc : q5ToL0 (gEPoly k) = xInv ^ 5 * algebraMap (R0Ring k) L0 (r0Mk k (g0Poly k)) := by
      have hq1 : q5ToL0 (MvPolynomial.X 1) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) * xInv :=
        MvPolynomial.eval₂Hom_X' _ _ 1
      have hq2 : q5ToL0 (MvPolynomial.X 2) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2)) * xInv :=
        MvPolynomial.eval₂Hom_X' _ _ 2
      have hq3 : q5ToL0 (MvPolynomial.X 3) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 3)) :=
        MvPolynomial.eval₂Hom_X' _ _ 3
      have hq4 : q5ToL0 (MvPolynomial.X 4) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4)) * xInv :=
        MvPolynomial.eval₂Hom_X' _ _ 4
      have hqc : q5ToL0 (MvPolynomial.C (2 : k)) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.C (2 : k))) :=
        MvPolynomial.eval₂_C _ _ 2
      have hL : q5ToL0 (gEPoly k) =
          (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4)) * xInv) ^ 5 -
            (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 3)) *
              (1 + (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) * xInv) ^ 5 +
                (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2)) * xInv) ^ 5) -
              (1 + algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.C 2)) *
                (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) * xInv) ^ 5)) := by
        simp only [gEPoly, map_sub, map_add, map_mul, map_pow, map_one, hq1, hq2, hq3, hq4, hqc]
      have hR : algebraMap (R0Ring k) L0 (r0Mk k (g0Poly k)) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4)) ^ 5 -
            (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 3)) *
              (algebraMap (R0Ring k) L0 x0 ^ 5 +
                algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) ^ 5 +
                algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2)) ^ 5) -
              (algebraMap (R0Ring k) L0 x0 ^ 5 +
                algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.C 2)) *
                  algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) ^ 5)) := by
        let f0L : MvPolynomial (Fin 5) k →+* L0 :=
          (algebraMap (R0Ring k) L0).comp (Ideal.Quotient.mk (Ideal.span {g0Poly k}))
        change f0L (g0Poly k) = f0L (MvPolynomial.X 4) ^ 5 -
          (f0L (MvPolynomial.X 3) *
            (f0L (MvPolynomial.X 0) ^ 5 + f0L (MvPolynomial.X 1) ^ 5 +
              f0L (MvPolynomial.X 2) ^ 5) -
            (f0L (MvPolynomial.X 0) ^ 5 + f0L (MvPolynomial.C 2) * f0L (MvPolynomial.X 1) ^ 5))
        dsimp only [g0Poly]; simp only [map_sub, map_add, map_mul, map_pow]
      rw [hL, hR]
      linear_combination (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 3)) - 1) * hx5
    rw [hcalc, hg0, mul_zero]
  let yToL0 : YRing k →+* L0 :=
    (Ideal.Quotient.lift (Ideal.span {gEPoly k}) q5ToL0 (by
      intro _ ha
      obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp ha; rw [map_mul, hq5_gE, zero_mul])).comp
      (yEquivHypersurface k).symm.toRingHom
  have hyToL0_mk : ∀ j : Fin 5,
      yToL0 (yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X j))) =
        q5ToL0 (MvPolynomial.X j) := fun j => by
    have hs : (yEquivHypersurface k).symm
        (yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X j))) =
        Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X j) :=
      (yEquivHypersurface k).symm_apply_apply _
    let ql : (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) →+* L0 :=
      Ideal.Quotient.lift (Ideal.span {gEPoly k}) q5ToL0 (by
        intro _ ha; obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp ha
        rw [map_mul, hq5_gE, zero_mul])
    exact (congrArg ql hs).trans rfl
  have hyX : yToL0 Polynomial.X = algebraMap (R0Ring k) L0 x0 := by
    have h0 := yEquivHypersurface_mk_X k 0
    rw [Matrix.cons_val_zero] at h0
    rw [← h0, hyToL0_mk 0]; simp only [q5ToL0, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
  have hyXu : IsUnit (yToL0 (Polynomial.X : YRing k)) := by
    rw [hyX]; exact IsUnit.of_mul_eq_one xInv hxInv
  let βL : LY →+* L0 := IsLocalization.Away.lift (Polynomial.X : YRing k) (g := yToL0) hyXu
  have hβL : ∀ y : YRing k, βL (algebraMap (YRing k) LY y) = yToL0 y :=
    IsLocalization.Away.lift_eq (Polynomial.X : YRing k) hyXu
  have hq5 : ∀ j : Fin 5, q5ToL0 (MvPolynomial.X j) =
      (![algebraMap (R0Ring k) L0 x0,
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) * xInv,
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2)) * xInv,
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 3)),
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4)) * xInv] : Fin 5 → L0) j :=
    MvPolynomial.eval₂Hom_X' _ _
  have hq5_C : ∀ r : k, q5ToL0 (MvPolynomial.C r) =
      algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.C r)) :=
    MvPolynomial.eval₂_C _ _
  have hβα : βL.comp αL = RingHom.id L0 := by
    refine IsLocalization.ringHom_ext (Submonoid.powers x0) ?_
    let lhs0 : MvPolynomial (Fin 5) k →+* L0 :=
      (βL.comp (αL.comp (algebraMap (R0Ring k) L0))).comp (Ideal.Quotient.mk _)
    let rhs0 : MvPolynomial (Fin 5) k →+* L0 :=
      (algebraMap (R0Ring k) L0).comp (Ideal.Quotient.mk _)
    suffices hlr : lhs0 = rhs0 by
      refine RingHom.ext fun z => ?_
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrFun (congrArg DFunLike.coe hlr) P
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change βL (αL (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.C r)))) =
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.C r))
      rw [hαL, hβL, show r0Mk k (MvPolynomial.C r) = algebraMap k (R0Ring k) r from rfl,
        (r0ToY k).commutes]
      have hc : (yEquivHypersurface k).symm (algebraMap k (YRing k) r) =
          Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.C r) :=
        (yEquivHypersurface k).symm.commutes r
      let ql : (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) →+* L0 :=
        Ideal.Quotient.lift (Ideal.span {gEPoly k}) q5ToL0 (by
          intro _ ha; obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp ha
          rw [map_mul, hq5_gE, zero_mul])
      exact (congrArg ql hc).trans (hq5_C r)
    · change βL (αL (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X i)))) =
        algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X i))
      rw [hαL, hβL, r0ToY_mk_X]
      let yk := fun j : Fin 5 =>
        yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X j))
      fin_cases i
      · change yToL0 (yk 0) = _; rw [hyToL0_mk 0, hq5 0]; rfl
      · change yToL0 (yk 0 * yk 1) = _
        rw [map_mul, hyToL0_mk 0, hyToL0_mk 1, hq5 0, hq5 1]
        change algebraMap (R0Ring k) L0 x0 *
          (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) * xInv) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1))
        rw [← mul_assoc, mul_right_comm, hxInv, one_mul]
      · change yToL0 (yk 0 * yk 2) = _
        rw [map_mul, hyToL0_mk 0, hyToL0_mk 2, hq5 0, hq5 2]
        change algebraMap (R0Ring k) L0 x0 *
          (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2)) * xInv) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2))
        rw [← mul_assoc, mul_right_comm, hxInv, one_mul]
      · change yToL0 (yk 3) = _; rw [hyToL0_mk 3, hq5 3]; rfl
      · change yToL0 (yk 0 * yk 4) = _
        rw [map_mul, hyToL0_mk 0, hyToL0_mk 4, hq5 0, hq5 4]
        change algebraMap (R0Ring k) L0 x0 *
          (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4)) * xInv) =
          algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4))
        rw [← mul_assoc, mul_right_comm, hxInv, one_mul]
  have hαβ : αL.comp βL = RingHom.id LY := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : YRing k)) ?_
    let fY : MvPolynomial (Fin 5) k →+* YRing k :=
      (yEquivHypersurface k).toRingHom.comp (Ideal.Quotient.mk (Ideal.span {gEPoly k}))
    have hyk0 : fY (MvPolynomial.X 0) = Polynomial.X := yEquivHypersurface_mk_X k 0
    have hXinv : algebraMap (YRing k) LY (fY (MvPolynomial.X 0)) * αL xInv = 1 := by
      have h := congrArg αL hxInv
      have hx0f : r0ToY k x0 = fY (MvPolynomial.X 0) := (r0ToY_X0 k).trans hyk0.symm
      rwa [map_mul, map_one, hαL, hx0f] at h
    let lhsY : MvPolynomial (Fin 5) k →+* LY :=
      (αL.comp (βL.comp (algebraMap (YRing k) LY))).comp fY
    let rhsY : MvPolynomial (Fin 5) k →+* LY := (algebraMap (YRing k) LY).comp fY
    suffices hlr : lhsY = rhsY by
      refine RingHom.ext fun z => ?_
      obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective ((yEquivHypersurface k).symm z)
      have hz : z = fY P := by
        change z = yEquivHypersurface k (Ideal.Quotient.mk _ P)
        rw [hP, AlgEquiv.apply_symm_apply]
      rw [hz]; exact congrFun (congrArg DFunLike.coe hlr) P
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change αL (βL (algebraMap (YRing k) LY (fY (MvPolynomial.C r)))) =
        algebraMap (YRing k) LY (fY (MvPolynomial.C r))
      have hfr : fY (MvPolynomial.C r) = algebraMap k (YRing k) r :=
        (yEquivHypersurface k).commutes r
      have hb : yToL0 (fY (MvPolynomial.C r)) =
          algebraMap (R0Ring k) L0 (algebraMap k (R0Ring k) r) := by
        let ql : (MvPolynomial (Fin 5) k ⧸ Ideal.span {gEPoly k}) →+* L0 :=
          Ideal.Quotient.lift (Ideal.span {gEPoly k}) q5ToL0 (by
            intro _ ha; obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp ha
            rw [map_mul, hq5_gE, zero_mul])
        have hs : (yEquivHypersurface k).symm
            (yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k})
              (MvPolynomial.C r))) =
            Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.C r) :=
          (yEquivHypersurface k).symm_apply_apply _
        exact (congrArg ql hs).trans (hq5_C r)
      rw [hβL, hb, hαL, (r0ToY k).commutes, hfr]
    · change αL (βL (algebraMap (YRing k) LY (fY (MvPolynomial.X i)))) =
        algebraMap (YRing k) LY (fY (MvPolynomial.X i))
      have hb : yToL0 (fY (MvPolynomial.X i)) = q5ToL0 (MvPolynomial.X i) := hyToL0_mk i
      rw [hβL, hb, hq5 i]
      fin_cases i
      · change αL (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 0))) = _
        rw [hαL, r0ToY_mk_X]; rfl
      · change αL (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 1)) * xInv) = _
        rw [map_mul, hαL, r0ToY_mk_X]
        change algebraMap (YRing k) LY (fY (MvPolynomial.X 0) * fY (MvPolynomial.X 1)) * αL xInv =
          algebraMap (YRing k) LY (fY (MvPolynomial.X 1))
        rw [map_mul, mul_right_comm, hXinv, one_mul]
      · change αL (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 2)) * xInv) = _
        rw [map_mul, hαL, r0ToY_mk_X]
        change algebraMap (YRing k) LY (fY (MvPolynomial.X 0) * fY (MvPolynomial.X 2)) * αL xInv =
          algebraMap (YRing k) LY (fY (MvPolynomial.X 2))
        rw [map_mul, mul_right_comm, hXinv, one_mul]
      · change αL (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 3))) = _
        rw [hαL, r0ToY_mk_X]; rfl
      · change αL (algebraMap (R0Ring k) L0 (r0Mk k (MvPolynomial.X 4)) * xInv) = _
        rw [map_mul, hαL, r0ToY_mk_X]
        change algebraMap (YRing k) LY (fY (MvPolynomial.X 0) * fY (MvPolynomial.X 4)) * αL xInv =
          algebraMap (YRing k) LY (fY (MvPolynomial.X 4))
        rw [map_mul, mul_right_comm, hXinv, one_mul]
  exact ⟨fun a b h => by
      have ha : βL (αL a) = a := congrFun (congrArg DFunLike.coe hβα) a
      have hb : βL (αL b) = b := congrFun (congrArg DFunLike.coe hβα) b
      rw [← ha, ← hb, h],
    fun y => ⟨βL y, congrFun (congrArg DFunLike.coe hαβ) y⟩⟩

lemma r0ToY_injective : Function.Injective (r0ToY k) := by
  let x0 : R0Ring k := r0Mk k (MvPolynomial.X 0)
  have h1 : Function.Injective (algebraMap (R0Ring k) (Localization.Away x0)) :=
    IsLocalization.injective (Localization.Away x0) (show Submonoid.powers x0 ≤ _ from by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (r0Mk_X0_ne_zero k)))
  have h2 := (r0ToY_away_bijective k).injective
  intro a b hab
  apply h1; apply h2
  have heq := fun r : R0Ring k =>
    IsLocalization.Away.lift_eq (S := Localization.Away x0) x0
      (g := (algebraMap (YRing k) (Localization.Away (Polynomial.X : YRing k))).comp
        (r0ToY k).toRingHom)
      (by
        have hX : (r0ToY k).toRingHom x0 = Polynomial.X := r0ToY_X0 k
        rw [RingHom.comp_apply, hX]
        exact IsLocalization.map_units (M := Submonoid.powers (Polynomial.X : YRing k))
          (Localization.Away (Polynomial.X : YRing k)) ⟨Polynomial.X, 1, pow_one _⟩) r
  rw [heq a, heq b, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (algebraMap (YRing k) _) hab

/-- The prime divisor ideal `eIdeal = (X)` in `YRing k = (B0Ring k)[X]`,
  pulling back to `p0Ideal`. -/
noncomputable def eIdeal : Ideal (YRing k) := Ideal.span {Polynomial.X}

omit [IsAlgClosed k] [CharZero k] in
lemma mem_eIdeal_iff (Q : YRing k) : Q ∈ eIdeal k ↔ Q.coeff 0 = 0 := by
  rw [eIdeal, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]

instance instIsPrimeEIdeal : (eIdeal k).IsPrime := by
  have hker : eIdeal k = RingHom.ker (Polynomial.constantCoeff (R := B0Ring k)) := by
    ext Q; simp [eIdeal, Polynomial.X_dvd_iff, Ideal.mem_span_singleton]
  rw [hker]; exact RingHom.ker_isPrime _

omit [IsAlgClosed k] [CharZero k] in
lemma comap_eIdeal_eq_p0 : Ideal.comap (r0ToY k).toRingHom (eIdeal k) = p0Ideal k := by
  -- constantCoeff ∘ r0ToY = eval_uB ∘ ev0Hom, and uB is transcendental over k!
  let uB : B0Ring k := AdjoinRoot.of _ Polynomial.X
  let evU : Polynomial k →+* B0Ring k :=
    Polynomial.eval₂RingHom (algebraMap k (B0Ring k)) uB
  have hcomp : (Polynomial.constantCoeff (R := B0Ring k)).comp (r0ToY k).toRingHom =
      evU.comp (ev0Hom k) := by
    refine r0_hom_ext k ?_ ?_
    · refine RingHom.ext fun p => ?_
      induction p using MvPolynomial.induction_on with
      | C r =>
        have h1 : ev0Hom k (p4ToR0 k (MvPolynomial.C r)) = Polynomial.C r :=
          (r0Lift_p4 k _ _ _ _).trans (MvPolynomial.eval₂_C _ _ r)
        have h2 : p4ToR0 k (MvPolynomial.C r) = algebraMap k (R0Ring k) r :=
          (p4ToR0 k).commutes r
        change Polynomial.constantCoeff (r0ToY k (p4ToR0 k (MvPolynomial.C r))) =
          evU (ev0Hom k (p4ToR0 k (MvPolynomial.C r)))
        rw [h1, h2, (r0ToY k).commutes]; simp [evU]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha]; congr 1
        have hccX : ∀ y : YRing k, Polynomial.constantCoeff (Polynomial.X * y) = 0 := fun y => by
          simp [map_mul]
        have hp4X : ∀ j : Fin 4, p4ToR0 k (MvPolynomial.X j) =
            r0Mk k ((![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
              MvPolynomial.X 4] : Fin 4 → _) j) := fun j => by
          simp [p4ToR0, r0Mk]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev0Hom,
          r0Lift_p4, MvPolynomial.eval₂Hom_X']
        fin_cases i
        · simp [hp4X, r0ToY_mk_X, yEquivHypersurface_mk_X]
        · simp [hp4X, r0ToY_mk_X, yEquivHypersurface_mk_X]
        · simp [hp4X, r0ToY_mk_X, yEquivHypersurface_mk_X]
        · dsimp only
          have h3eq : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
          rw [h3eq, hp4X 3]
          change Polynomial.constantCoeff (r0ToY k (r0Mk k (MvPolynomial.X 4))) = evU 0
          rw [map_zero, r0ToY_mk_X]
          change Polynomial.constantCoeff (_ * _) = 0
          dsimp only
          rw [yEquivHypersurface_mk_X k 0, Matrix.cons_val_zero, hccX]
    · change Polynomial.constantCoeff (r0ToY k (r0Mk k (MvPolynomial.X 3))) =
        evU (ev0Hom k (u0Elem k))
      rw [r0ToY_mk_X, show ev0Hom k (u0Elem k) = Polynomial.X from r0Lift_u0 k _ _ _]
      change Polynomial.constantCoeff (yEquivHypersurface k (Ideal.Quotient.mk _ (MvPolynomial.X
        3))) = _
      rw [yEquivHypersurface_mk_X]
      simp [evU, uB]
  have hevU_inj : Function.Injective evU := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    let pb := AdjoinRoot.powerBasis'
      (Polynomial.monic_X_pow_sub_C (hEPoly k) ((by norm_num : (5 : ℕ) ≠ 0)))
    let qP : Polynomial (MvPolynomial (Fin 2) k) := Polynomial.map MvPolynomial.C q
    have hof : evU q = AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C (hEPoly k)) qP := by
      change evU q = AdjoinRoot.of _ (Polynomial.map MvPolynomial.C q)
      refine Polynomial.induction_on' q
        (fun a b ha hb => by rw [map_add, Polynomial.map_add, map_add, ha, hb])
        fun n r => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        show evU (Polynomial.C r) = algebraMap k (B0Ring k) r by simp [evU],
        show evU Polynomial.X = uB by simp [evU],
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow]
      rfl
    rw [hof] at hq
    have hqP0 : qP = 0 := by
      have h1 : AdjoinRoot.of (Polynomial.X ^ 5 - Polynomial.C (hEPoly k)) qP =
          qP • pb.basis ⟨0, by simp [pb]⟩ := by
        simp only [pb, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, pow_zero]
        exact (mul_one _).symm.trans (Algebra.smul_def qP (1 : B0Ring k)).symm
      have h2 := congrArg (fun w => pb.basis.repr w ⟨0, by
        simp [pb]⟩) (h1 ▸ hq)
      simpa only [map_smul, map_zero, pb.basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.coe_zero, Pi.zero_apply] using h2
    ext n
    have := congrArg (fun Q => MvPolynomial.eval ![0, 0] (Q.coeff n)) hqP0
    simpa [qP] using this
  ext r
  simp only [Ideal.mem_comap, mem_eIdeal_iff, ← Polynomial.constantCoeff_apply]
  change ((Polynomial.constantCoeff (R := B0Ring k)).comp (r0ToY k).toRingHom) r = 0 ↔
    ev0Hom k r = 0
  rw [hcomp, RingHom.comp_apply]
  exact ⟨fun h => hevU_inj (h.trans (map_zero evU).symm), fun h => by rw [h, map_zero]⟩

lemma pderiv4_gE_not_mem_eIdeal :
    yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k})
      (MvPolynomial.pderiv 4 (gEPoly k))) ∉ eIdeal k := by
  have hpd : MvPolynomial.pderiv 4 (gEPoly k) =
      MvPolynomial.C (5 : k) * MvPolynomial.X 4 ^ 4 := by
    simp [gEPoly, MvPolynomial.pderiv_X,

      show MvPolynomial.C (5 : k) = 5 from map_ofNat MvPolynomial.C 5]
  rw [hpd, mem_eIdeal_iff]
  let t1B : B0Ring k := AdjoinRoot.root _
  have himg : yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k})
      (MvPolynomial.C (5 : k) * MvPolynomial.X 4 ^ 4)) =
      Polynomial.C (algebraMap k (B0Ring k) 5 * t1B ^ 4) := by
    have h5c : yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k})
        (MvPolynomial.C (5 : k))) = algebraMap k (YRing k) 5 :=
      (yEquivHypersurface k).commutes 5
    rw [map_mul, map_mul, map_pow, map_pow, h5c]
    change Polynomial.C (algebraMap k (B0Ring k) 5) *
      yEquivHypersurface k (Ideal.Quotient.mk _ (MvPolynomial.X 4)) ^ 4 = _
    rw [show yEquivHypersurface k (Ideal.Quotient.mk _ (MvPolynomial.X 4)) = Polynomial.C t1B by
      rw [yEquivHypersurface_mk_X]; rfl,
      ← Polynomial.C_pow, ← Polynomial.C_mul]
  rw [himg, Polynomial.coeff_C_zero]
  have ht1_ne : t1B ≠ 0 := by
    let pb := AdjoinRoot.powerBasis'
      (Polynomial.monic_X_pow_sub_C (hEPoly k) ((by norm_num : (5 : ℕ) ≠ 0)))
    intro h0
    have h1 : t1B = pb.basis ⟨1, by simp [pb]⟩ := by
      simp [pb, t1B]
    have h2 := congrArg (fun w => pb.basis.repr w ⟨1, by
      simp [pb]⟩) (h1 ▸ h0)
    simp only [pb.basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.coe_zero,
      Pi.zero_apply, one_ne_zero] at h2
  have h5_ne : algebraMap k (B0Ring k) (5 : k) ≠ 0 :=
    fun h0 => (show (5 : k) ≠ 0 by norm_num)
      ((algebraMap k (B0Ring k)).injective (h0.trans (map_zero _).symm))
  exact mul_ne_zero h5_ne (pow_ne_zero 4 ht1_ne)

private lemma isBirational_Y_to_B :
    OMA.S_mo_233482.IsBirationalMorphism
      (Spec.map (CommRingCat.ofHom (r0ToY k).toRingHom) ≫ ιChart k false) := by
  let Y : Scheme.{u} := Spec (.of (YRing k))
  let f0 : Y ⟶ W0Scheme k := Spec.map (CommRingCat.ofHom (r0ToY k).toRingHom)
  let f : Y ⟶ BScheme k := f0 ≫ ιChart k false
  let sx0 : Γ(W0Scheme k, ⊤) :=
    (Scheme.ΓSpecIso (.of (R0Ring k))).inv (r0Mk k (MvPolynomial.X 0))
  let sXY : Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of (YRing k))).inv Polynomial.X
  let UW : (W0Scheme k).Opens := (W0Scheme k).basicOpen sx0
  let UB : (BScheme k).Opens := (ιChart k false) ''ᵁ UW
  let VY : Y.Opens := Y.basicOpen sXY
  have hsXY : f0.appTop sx0 = sXY := by
    have hsp := spec_map_appTop_inv (A := R0Ring k) (B := YRing k) (r0ToY k).toRingHom
    have h1 := congrArg (fun q => q (r0Mk k (MvPolynomial.X 0))) hsp
    change f0.appTop sx0 = (Scheme.ΓSpecIso (.of (YRing k))).inv
      (r0ToY k (r0Mk k (MvPolynomial.X 0))) at h1
    rwa [r0ToY_X0] at h1
  have hpre : f0 ⁻¹ᵁ UW = VY := by
    dsimp only [UW, VY]
    rw [Scheme.preimage_basicOpen]
    exact congrArg Y.basicOpen hsXY
  have hVU : VY ≤ f ⁻¹ᵁ UB := by
    intro y hy
    have hyW : f0.base y ∈ UW := by rw [← hpre] at hy; exact hy
    exact ⟨f0.base y, hyW, rfl⟩
  have hneVY : Nonempty VY := by
    have hX0 : (Polynomial.X : YRing k) ≠ 0 := Polynomial.X_ne_zero
    let L := Localization.Away (Polynomial.X : YRing k)
    have : IsDomain L := IsLocalization.isDomain_localization
      (M := Submonoid.powers (Polynomial.X : YRing k)) (by
        rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hX0))
    obtain ⟨q⟩ : Nonempty (Spec (.of L)) := inferInstance
    let p : Y := (Spec.map (CommRingCat.ofHom (algebraMap (YRing k) L))).base q
    have hp : p ∈ VY := by
      rw [show VY = PrimeSpectrum.basicOpen (Polynomial.X : YRing k) from
        basicOpen_eq_of_affine _]
      intro hmem
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hmem
        (IsLocalization.map_units (Localization.Away (Polynomial.X : YRing k)) (⟨Polynomial.X, 1,
          pow_one _⟩ : Submonoid.powers (Polynomial.X : YRing k))))
    exact ⟨⟨p, hp⟩⟩
  have hneUB : Nonempty UB :=
    let ⟨⟨y, hy⟩⟩ := hneVY; ⟨⟨f.base y, hVU hy⟩⟩
  have hIso_f0 : IsIso (f0.resLE UW VY (le_of_eq hpre.symm)) := by
    have hr0xu : IsUnit (((algebraMap (YRing k)
        (Localization.Away (Polynomial.X : YRing k))).comp (r0ToY k).toRingHom)
          (r0Mk k (MvPolynomial.X 0))) := by
      rw [RingHom.comp_apply, show (r0ToY k).toRingHom (r0Mk k (MvPolynomial.X 0)) =
        Polynomial.X from r0ToY_X0 k]
      exact IsLocalization.map_units (M := Submonoid.powers (Polynomial.X : YRing k))
        (Localization.Away (Polynomial.X : YRing k)) ⟨Polynomial.X, 1, pow_one _⟩
    exact isIso_spec_map_resLE_basicOpen (r0ToY k).toRingHom (r0Mk k (MvPolynomial.X 0))
      (Polynomial.X : YRing k) hr0xu (r0ToY_away_bijective k) (le_of_eq hpre.symm)
  have hUW_UB : UW ≤ (ιChart k false) ⁻¹ᵁ UB := fun w hw => ⟨w, hw, rfl⟩
  have hIso_ι : IsIso ((ιChart k false).resLE UB UW hUW_UB) := by
    have : (ιChart k false).resLE UB UW hUW_UB =
        (IsOpenImmersion.isoOfRangeEq (UW.ι ≫ ιChart k false) UB.ι (by
          ext z; constructor
          · rintro ⟨w, rfl⟩; exact ⟨⟨(ιChart k false).base w.1, ⟨w.1, w.2, rfl⟩⟩, rfl⟩
          · rintro ⟨⟨_, ⟨w, hw, rfl⟩⟩, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩)).hom := by
      apply (cancel_mono UB.ι).mp
      exact ((ιChart k false).resLE_comp_ι hUW_UB).trans
        (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).symm
    rw [this]; infer_instance
  have hcomp_res : f.resLE UB VY hVU =
      f0.resLE UW VY (le_of_eq hpre.symm) ≫
        (ιChart k false).resLE UB UW hUW_UB := by
    apply (cancel_mono UB.ι).mp
    calc
      f.resLE UB VY hVU ≫ UB.ι = VY.ι ≫ f := f.resLE_comp_ι hVU
      _ = (VY.ι ≫ f0) ≫ ιChart k false := (Category.assoc _ _ _).symm
      _ = (f0.resLE UW VY (le_of_eq hpre.symm) ≫ UW.ι) ≫ ιChart k false := by
            rw [f0.resLE_comp_ι]
      _ = f0.resLE UW VY (le_of_eq hpre.symm) ≫ (UW.ι ≫ ιChart k false) :=
            Category.assoc _ _ _
      _ = f0.resLE UW VY (le_of_eq hpre.symm) ≫
            ((ιChart k false).resLE UB UW hUW_UB ≫ UB.ι) :=
            congrArg (f0.resLE UW VY (le_of_eq hpre.symm) ≫ ·)
              ((ιChart k false).resLE_comp_ι hUW_UB).symm
      _ = _ := (Category.assoc _ _ _).symm
  refine ⟨UB, VY, hVU, hneUB, hneVY, ?_⟩
  change IsIso (f.resLE UB VY hVU); rw [hcomp_res]; exact IsIso.comp_isIso

private lemma kw0ToKY_bijective
    [IsIntegral (W0Scheme k)] [IsIntegral (Spec (.of (YRing k)))]
    [Algebra (R0Ring k) (W0Scheme k).functionField]
    [Algebra (YRing k) (Spec (.of (YRing k))).functionField]
    [IsFractionRing (R0Ring k) (W0Scheme k).functionField]
    [IsFractionRing (YRing k) (Spec (.of (YRing k))).functionField]
    (hu : ∀ s : nonZeroDivisors (R0Ring k),
      IsUnit (((algebraMap (YRing k) (Spec (.of (YRing k))).functionField).comp
        (r0ToY k).toRingHom) s)) :
    Function.Bijective (IsLocalization.lift (M := nonZeroDivisors (R0Ring k))
      (S := (W0Scheme k).functionField)
      (g := (algebraMap (YRing k) (Spec (.of (YRing k))).functionField).comp (r0ToY k).toRingHom)
      hu) := by
  let KW0 : Type u := (W0Scheme k).functionField
  let Y : Scheme.{u} := Spec (.of (YRing k))
  let KY : Type u := Y.functionField
  let r0ToKY : R0Ring k →+* KY := (algebraMap (YRing k) KY).comp (r0ToY k).toRingHom
  have hr0ToKY_inj : Function.Injective r0ToKY :=
    (IsFractionRing.injective (YRing k) KY).comp (r0ToY_injective k)
  let kw0ToKY : KW0 →+* KY := IsLocalization.lift (M := nonZeroDivisors (R0Ring k))
    (g := r0ToKY) hu
  refine ⟨kw0ToKY.injective, fun z => ?_⟩
  obtain ⟨⟨p, q⟩, hzq⟩ := IsLocalization.surj (nonZeroDivisors (YRing k)) z
  -- Use r0ToY_away_bijective to write p and q in (R0Ring k)_{X_0}!
  let x0r := r0Mk k (MvPolynomial.X 0)
  obtain ⟨u_p, hup⟩ := (r0ToY_away_bijective k).surjective
    (algebraMap (YRing k) (Localization.Away (Polynomial.X : YRing k)) p)
  obtain ⟨u_q, huq⟩ := (r0ToY_away_bijective k).surjective
    (algebraMap (YRing k) (Localization.Away (Polynomial.X : YRing k)) (q : YRing k))
  obtain ⟨⟨ap, ⟨_, np, rfl⟩⟩, hap⟩ := IsLocalization.surj (Submonoid.powers x0r) u_p
  obtain ⟨⟨aq, ⟨_, nq, rfl⟩⟩, haq⟩ := IsLocalization.surj (Submonoid.powers x0r) u_q
  have hx0r_u : IsUnit (((algebraMap (YRing k)
      (Localization.Away (Polynomial.X : YRing k))).comp (r0ToY k).toRingHom) x0r) := by
    have hX : (r0ToY k).toRingHom x0r = Polynomial.X := r0ToY_X0 k
    rw [RingHom.comp_apply, hX]
    exact IsLocalization.map_units (M := Submonoid.powers (Polynomial.X : YRing k))
      (Localization.Away (Polynomial.X : YRing k)) ⟨Polynomial.X, 1, pow_one _⟩
  let liftAway : Localization.Away x0r →+* Localization.Away (Polynomial.X : YRing k) :=
    IsLocalization.Away.lift (S := Localization.Away x0r) x0r
      (g := (algebraMap (YRing k) (Localization.Away (Polynomial.X : YRing k))).comp
        (r0ToY k).toRingHom) hx0r_u
  have hmap_eq : ∀ (y : YRing k) (u : Localization.Away x0r) (a : R0Ring k) (n : ℕ),
      liftAway u = algebraMap (YRing k) _ y →
      u * algebraMap (R0Ring k) _ (x0r ^ n) = algebraMap (R0Ring k) _ a →
      r0ToY k a = y * (Polynomial.X : YRing k) ^ n := by
    intro y u a n hu ha
    have h1 := congrArg liftAway ha
    have hl : ∀ r : R0Ring k, liftAway (algebraMap (R0Ring k) (Localization.Away x0r) r) =
        algebraMap (YRing k) _ (r0ToY k r) :=
      IsLocalization.Away.lift_eq (S := Localization.Away x0r) x0r hx0r_u
    have h1L : liftAway (u * algebraMap (R0Ring k) (Localization.Away x0r) (x0r ^ n)) =
        algebraMap (YRing k) (Localization.Away (Polynomial.X : YRing k))
          (y * (Polynomial.X : YRing k) ^ n) := by
      have hx : r0ToY k (x0r ^ n) = (Polynomial.X : YRing k) ^ n := by
        rw [map_pow, r0ToY_X0]
      rw [map_mul, hu, hl, hx, map_mul]
    rw [h1L, hl a] at h1
    have hpow_nzd : Submonoid.powers (Polynomial.X : YRing k) ≤ nonZeroDivisors (YRing k) := by
      rintro _ ⟨l, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero l Polynomial.X_ne_zero)
    exact IsLocalization.injective (Localization.Away (Polynomial.X : YRing k)) hpow_nzd h1.symm
  have hp_eq := hmap_eq p u_p ap np hup hap
  have hq_eq := hmap_eq (q : YRing k) u_q aq nq huq haq
  have haq_ne : aq ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hq_eq
    exact mul_ne_zero (nonZeroDivisors.ne_zero q.2) (pow_ne_zero nq Polynomial.X_ne_zero)
      hq_eq.symm
  have hx0_ne : x0r ≠ 0 := r0Mk_X0_ne_zero k
  let num : R0Ring k := ap * x0r ^ nq
  let den : nonZeroDivisors (R0Ring k) :=
    ⟨aq * x0r ^ np, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero haq_ne (pow_ne_zero np hx0_ne))⟩
  refine ⟨IsLocalization.mk' KW0 num den, ?_⟩
  have hden0 : kw0ToKY (algebraMap (R0Ring k) KW0 (den : R0Ring k)) ≠ 0 := by
    rw [IsLocalization.lift_eq]
    exact fun h0 => nonZeroDivisors.ne_zero den.2
      (hr0ToKY_inj (h0.trans (map_zero r0ToKY).symm))
  apply mul_right_cancel₀ hden0
  rw [← map_mul, IsLocalization.mk'_spec, IsLocalization.lift_eq, IsLocalization.lift_eq]
  let am : YRing k →+* KY := algebraMap (YRing k) KY
  have hnum : r0ToKY num =
      (am p * am Polynomial.X ^ np) * am Polynomial.X ^ nq := by
    change am (r0ToY k (ap * x0r ^ nq)) = _
    rw [map_mul, map_pow, hp_eq, show r0ToY k x0r = Polynomial.X from r0ToY_X0 k,
      am.map_mul, am.map_mul, am.map_pow, am.map_pow]
  have hden : r0ToKY (den : R0Ring k) =
      (am (q : YRing k) * am Polynomial.X ^ nq) * am Polynomial.X ^ np := by
    change am (r0ToY k (aq * x0r ^ np)) = _
    rw [map_mul, map_pow, hq_eq, show r0ToY k x0r = Polynomial.X from r0ToY_X0 k,
      am.map_mul, am.map_mul, am.map_pow, am.map_pow]
  rw [hnum, hden]
  calc
    algebraMap (YRing k) KY p * algebraMap (YRing k) KY Polynomial.X ^ np *
        algebraMap (YRing k) KY Polynomial.X ^ nq
        = (z * algebraMap (YRing k) KY (q : YRing k)) *
          algebraMap (YRing k) KY Polynomial.X ^ np *
          algebraMap (YRing k) KY Polynomial.X ^ nq := by rw [hzq]
    _ = z * (algebraMap (YRing k) KY (q : YRing k) *
          algebraMap (YRing k) KY Polynomial.X ^ nq *
          algebraMap (YRing k) KY Polynomial.X ^ np) := by ring

omit [IsAlgClosed k] [CharZero k] in
private lemma pderiv4_g0_r0ToY :
    r0ToY k (r0Mk k (MvPolynomial.pderiv 4 (g0Poly k))) =
      yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k})
        (MvPolynomial.pderiv 4 (gEPoly k))) * (Polynomial.X : YRing k) ^ 4 := by
  have hpX : ∀ j : Fin 5, j ≠ 4 →
      MvPolynomial.pderiv (4 : Fin 5) (MvPolynomial.X j : MvPolynomial (Fin 5) k) = 0 :=
    fun j hj => by rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne' hj.symm]
  have hp4 : MvPolynomial.pderiv (4 : Fin 5) (MvPolynomial.X 4 : MvPolynomial (Fin 5) k) = 1 := by
    rw [MvPolynomial.pderiv_X, Pi.single_eq_same]
  have hpow4 : MvPolynomial.pderiv (4 : Fin 5)
      ((MvPolynomial.X 4 : MvPolynomial (Fin 5) k) ^ 5) =
      MvPolynomial.C (5 : k) * MvPolynomial.X 4 ^ 4 := by
    rw [Derivation.leibniz_pow, hp4, smul_eq_mul, mul_one, nsmul_eq_mul,
      map_ofNat MvPolynomial.C 5]
    norm_num
  have h1 : MvPolynomial.pderiv 4 (g0Poly k) =
      MvPolynomial.C (5 : k) * MvPolynomial.X 4 ^ 4 := by
    dsimp only [g0Poly]
    simp only [map_sub, map_add, hpow4, Derivation.leibniz, Derivation.leibniz_pow,
      MvPolynomial.pderiv_C,
      hpX 0 (by omega), hpX 1 (by omega), hpX 2 (by omega), hpX 3 (by omega),
      smul_zero, add_zero, sub_zero]
  have h2 : MvPolynomial.pderiv 4 (gEPoly k) =
      MvPolynomial.C (5 : k) * MvPolynomial.X 4 ^ 4 := by
    dsimp only [gEPoly]
    simp only [map_sub, map_add, hpow4, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_one_eq_zero, MvPolynomial.pderiv_C,
      hpX 1 (by omega), hpX 2 (by omega), hpX 3 (by omega),
      smul_zero, add_zero, sub_zero]
  rw [h1, h2]
  simp only [r0Mk, map_mul, map_pow]
  have hc : r0ToY k (algebraMap k (R0Ring k) 5) =
      yEquivHypersurface k (algebraMap k _ 5) := by
    rw [AlgHom.commutes, AlgEquiv.commutes]
  have hx4 : r0ToY k (r0Mk k (MvPolynomial.X 4)) =
      yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X 0)) *
        yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X 4)) :=
    r0ToY_mk_X k 4
  have hx0 : yEquivHypersurface k
      (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X 0)) = Polynomial.X := by
    simpa only [Matrix.cons_val_zero] using yEquivHypersurface_mk_X k 0
  change r0ToY k (algebraMap k (R0Ring k) 5) * r0ToY k (r0Mk k (MvPolynomial.X 4)) ^ 4 =
    yEquivHypersurface k (algebraMap k _ 5) *
      yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X 4)) ^ 4 *
      Polynomial.X ^ 4
  rw [hc, hx4, hx0]; ring

/-- Main refutation lemma: the normal blowup variety `(B, sB)` is NOT log canonical. -/
lemma not_isLogCanonical_B : ¬ OMA.S_mo_233482.IsLogCanonical k (sBMorph k) := by
  rintro ⟨-, m, hm_pos, hlc⟩
  have hIntW0 : IsIntegral (W0Scheme k) := by
    dsimp [W0Scheme, blowupU]; exact isIntegral_of_isAffine_of_isDomain _
  let KB : Type u := (BScheme k).functionField
  let algKB : Algebra k KB := (OMA.S_mo_233482.toFunctionField k (sBMorph k)).toAlgebra
  let KW0 : Type u := (W0Scheme k).functionField
  let sW0 : W0Scheme k ⟶ Spec (.of k) := ιChart k false ≫ sBMorph k
  let algKW0 : Algebra k KW0 := (OMA.S_mo_233482.toFunctionField k sW0).toAlgebra
  let : Algebra (R0Ring k) KW0 := instAlgebraSpecFuncField (R0Ring k)
  obtain ⟨ψ0, hψ0⟩ := openImmersion_functionField_equiv k
  -- Embed R0Ring k into KB via ψ0.symm ∘ algebraMap (R0Ring k) KW0
  have hsW0_alg : OMA.S_mo_233482.toFunctionField k sW0 =
      (algebraMap (R0Ring k) KW0).comp (algebraMap k (R0Ring k)) := by
    have : OMA.S_mo_233482.toFunctionField k sW0 =
        OMA.S_mo_233482.toFunctionField k
          (Spec.map (CommRingCat.ofHom (algebraMap k (R0Ring k)))) := by
      congr 1; exact ιChart_sB_false k
    rw [this]; exact spec_toFunctionField_eq (k := k) (A := R0Ring k)
  have : IsScalarTower k (R0Ring k) KW0 :=
    @IsScalarTower.of_algebraMap_eq k (R0Ring k) KW0 _ _ _ _ _ _ fun r =>
      congrFun (congrArg DFunLike.coe hsW0_alg) r
  have hfrW0 : IsFractionRing (R0Ring k) KW0 :=
    functionField_isFractionRing_of_affine (.of (R0Ring k))
  let r0ToKW0 : R0Ring k →ₐ[k] KW0 := IsScalarTower.toAlgHom k (R0Ring k) KW0
  let r0ToKB : R0Ring k →ₐ[k] KB := ψ0.symm.toAlgHom.comp r0ToKW0
  have hfracR0KB : (letI : Algebra (R0Ring k) KB := r0ToKB.toRingHom.toAlgebra
      IsFractionRing (R0Ring k) KB) :=
    isFractionRing_comp_algEquiv r0ToKW0 hfrW0 ψ0.symm
  let algR0KB : Algebra (R0Ring k) KB := r0ToKB.toRingHom.toAlgebra
  have : IsScalarTower k (R0Ring k) KB :=
    IsScalarTower.of_algebraMap_eq' r0ToKB.comp_algebraMap.symm
  have : IsFractionRing (R0Ring k) KB := hfracR0KB
  let qKB : MvPolynomial (Fin 5) k →ₐ[k] KB :=
    r0ToKB.comp (Ideal.Quotient.mkₐ k (Ideal.span {g0Poly k}))
  -- Hypersurface basis (dx, dy, dz, du) of Ω[KB⁄k] (since pderiv 4 g0 = 5 t^4 ≠ 0)
  have hpd4_KB : qKB (MvPolynomial.pderiv 4 (g0Poly k)) ≠ 0 := fun h0 =>
    r0Mk_pderiv4_ne_zero k (IsFractionRing.injective (R0Ring k) KB
      (h0.trans (map_zero r0ToKB).symm))
  let bKB4 : Module.Basis (Fin 4) KB Ω[KB⁄k] :=
    hypersurfaceKaehlerBasis k (g0Poly k) (nonZeroDivisors (R0Ring k)) (AlgEquiv.refl) 4
      (IsUnit.mk0 _ hpd4_KB)
  have hbKB4 : ∀ i : Fin 4,
      bKB4 i = KaehlerDifferential.D k KB (qKB (MvPolynomial.X i.castSucc)) := fun i => by
    rw [hypersurfaceKaehlerBasis_apply]
    have h4 : (4 : Fin 5).succAbove i = i.castSucc := by fin_cases i <;> rfl
    rw [h4]; rfl
  have hd : Module.finrank KB Ω[KB⁄k] = 4 := by
    simpa using Module.finrank_eq_card_basis bKB4
  let d := Module.finrank KB Ω[KB⁄k]
  let bKBd : Module.Basis (Fin d) KB Ω[KB⁄k] := bKB4.reindex (finCongr hd.symm)
  -- Global Gorenstein rational 1-canonical form ω0 = (5 t^4)⁻¹ • (dx ∧ dy ∧ dz ∧ du)
  let ω0 : ⋀[KB]^d Ω[KB⁄k] :=
    (qKB (MvPolynomial.pderiv 4 (g0Poly k)))⁻¹ • exteriorPower.ιMulti KB d bKBd
  have hω0_ne : ω0 ≠ 0 :=
    smul_ne_zero (inv_ne_zero hpd4_KB) (ιMulti_basis_ne_zero bKBd)
  have hω0_span : ∀ ω : ⋀[KB]^d Ω[KB⁄k], ∃ c : KB, ω = c • ω0 := fun ω => by
    obtain ⟨c, rfl⟩ := ιMulti_basis_span bKBd ω
    exact ⟨c * qKB (MvPolynomial.pderiv 4 (g0Poly k)), by
      simp [ω0, mul_smul, smul_inv_smul₀ hpd4_KB]⟩
  let τ0 : ⨂[KB]^m (⋀[KB]^d Ω[KB⁄k]) := PiTensorProduct.tprod KB (fun _ : Fin m => ω0)
  have hτ0_ne : τ0 ≠ 0 := tprod_const_ne_zero m hω0_ne hω0_span
  -- Instantiate IsLogCanonical at x0 = ι_0(p_0) ∈ B
  let x0 : BScheme k := (ιChart k false).base (p0Point k)
  obtain ⟨U, η, hx0U, hη_ne, hord0, hdiscr⟩ := hlc x0
  -- Express η = φ • τ0 with φ ∈ KBˣ
  obtain ⟨φ, hη_eq⟩ := tprod_const_span m hω0_ne hω0_span η
  have hφ_ne : φ ≠ 0 := fun h0 => hη_ne (by rw [hη_eq, h0, zero_smul])
  -- Choose s ∈ R0Ring k \ p0Ideal k with D(s) ⊆ ι_0 ⁻¹ᵁ U
  obtain ⟨s0, hs0_not, hs0_sub⟩ : ∃ s0 : R0Ring k,
      s0 ∉ p0Ideal k ∧
        ∀ p : W0Scheme k, s0 ∉ p.asIdeal → (ιChart k false).base p ∈ U := by
    have hp0_in : p0Point k ∈ (ιChart k false) ⁻¹ᵁ U := hx0U
    obtain ⟨B, ⟨s', rfl⟩, hp0B, hBU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen (W0Scheme k)) hp0_in
    let s0 : R0Ring k := (Scheme.ΓSpecIso (.of (R0Ring k))).hom s'
    have hmem : ∀ p : W0Scheme k, p ∈ (W0Scheme k).basicOpen s' ↔ s0 ∉ p.asIdeal := by
      intro p
      have hs' : s' = (Scheme.ΓSpecIso (.of (R0Ring k))).inv s0 := by
        change s' = ((Scheme.ΓSpecIso (.of (R0Ring k))).hom ≫
          (Scheme.ΓSpecIso (.of (R0Ring k))).inv) s'
        rw [Iso.hom_inv_id]; rfl
      rw [hs']
      change p ∈ (Spec (.of (R0Ring k))).basicOpen ((Scheme.ΓSpecIso (.of (R0Ring k))).inv s0) ↔
        s0 ∉ p.asIdeal
      rw [basicOpen_eq_of_affine]; rfl
    exact ⟨s0, (hmem (p0Point k)).mp hp0B, fun p hp => hBU ((hmem p).mpr hp)⟩
  -- Show for every height-1 prime P of R0Ring k with s0 ∉ P, HasDVRVal on (R0)_P gives φ, φ⁻¹ ∈
  -- (R0)_P!
  have hφ_ht1 : ∀ P : Ideal (R0Ring k), IsHeightOnePrime P → s0 ∉ P →
      (∃ a t : R0Ring k, t ∉ P ∧ φ * r0ToKB t = r0ToKB a) ∧
      (∃ a t : R0Ring k, t ∉ P ∧ φ⁻¹ * r0ToKB t = r0ToKB a) := by
    intro P hP hs0P
    have : P.IsPrime := hP.1
    let pW : W0Scheme k := ⟨P, hP.1⟩
    let zB : BScheme k := (ιChart k false).base pW
    have hzBU : zB ∈ U := hs0_sub pW hs0P
    let RW : Type u := (W0Scheme k).presheaf.stalk pW
    let : Algebra (R0Ring k) RW := instAlgebraSpecStalk (R0Ring k) pW
    have : IsLocalization.AtPrime RW P :=
      spec_isLocalization_stalk (R0Ring k) pW
    have : IsDomain RW :=
      IsLocalization.isDomain_of_le_nonZeroDivisors RW P.primeCompl_le_nonZeroDivisors
    have hDVR_RW : IsDiscreteValuationRing RW :=
      isDVR_of_isHeightOnePrime P hP (R := RW)
    let RB : Type u := (BScheme k).presheaf.stalk zB
    have : IsIso ((ιChart k false).stalkMap pW) := inferInstance
    let eStalk : RB ≃+* RW :=
      (asIso ((ιChart k false).stalkMap pW)).commRingCatIsoToRingEquiv
    have hDVR_RB : IsDiscreteValuationRing RB := by
      have : IsNoetherianRing RW := IsLocalization.isNoetherianRing P.primeCompl RW inferInstance
      have : IsNoetherianRing RB := isNoetherianRing_of_ringEquiv RW eStalk.symm
      have : IsLocalRing RB := eStalk.symm.isLocalRing
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime RW
      have hmRW : IsLocalRing.maximalIdeal RW = Ideal.span {ϖ} := hϖ.irreducible.maximalIdeal_eq
      have hmRB : IsLocalRing.maximalIdeal RB = Ideal.span {eStalk.symm ϖ} := by
        ext b
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
        have hu : ¬ IsUnit b ↔ ¬ IsUnit (eStalk b) :=
          not_congr ⟨fun h => h.map eStalk.toRingHom,
            fun h => by simpa using h.map eStalk.symm.toRingHom⟩
        rw [hu, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hmRW, Ideal.mem_span_singleton]
        exact ⟨fun ⟨c, hc⟩ => ⟨eStalk.symm c, eStalk.injective (by simp [map_mul, hc])⟩,
          fun ⟨c, hc⟩ => ⟨eStalk c, by rw [hc, map_mul, eStalk.apply_symm_apply]⟩⟩
      have hnf : ¬ IsField RB := by
        rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmRB]
        intro hbot
        have : eStalk.symm ϖ = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl)
        exact hϖ.ne_zero (eStalk.symm.injective (this.trans (map_zero _).symm))
      have hmpRB : (IsLocalRing.maximalIdeal RB).IsPrincipal := ⟨⟨eStalk.symm ϖ, hmRB⟩⟩
      exact ((IsDiscreteValuationRing.TFAE RB hnf).out 4 0 rfl rfl).mp hmpRB
    have h0B := hord0 zB hzBU
    -- Transfer HasPluriOrder 0 along eStalk : RB ≃ₐ[k] RW!
    let : Algebra k RB := (OMA.S_mo_233482.toStalk k (sBMorph k) zB).toAlgebra
    let : Algebra k RW := (OMA.S_mo_233482.toStalk k sW0 pW).toAlgebra
    have heStalk_k : ∀ r : k, eStalk (algebraMap k RB r) = algebraMap k RW r := fun r => by
      change (ιChart k false).stalkMap pW
        (((Scheme.ΓSpecIso (.of k)).inv ≫ (sBMorph k).appTop ≫
          (BScheme k).presheaf.germ ⊤ zB trivial) r) =
        (((Scheme.ΓSpecIso (.of k)).inv ≫ sW0.appTop ≫
          (W0Scheme k).presheaf.germ ⊤ pW trivial) r)
      exact Scheme.Hom.germ_stalkMap_apply (ιChart k false) ⊤ pW trivial
        ((sBMorph k).appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    let eStalkAlg : RB ≃ₐ[k] RW := { eStalk with commutes' := heStalk_k }
    let ιRW : RW →ₐ[k] KB :=
      ψ0.symm.toAlgHom.comp (OMA.S_mo_233482.stalkToFunctionField k sW0 pW)
    have hcomm_ι : ∀ b : RB,
        ιRW (eStalkAlg b) = OMA.S_mo_233482.stalkToFunctionField k (sBMorph k) zB b := fun b =>
      ψ0.injective (by
        change ψ0 (ψ0.symm (algebraMap RW KW0 ((ιChart k false).stalkMap pW b))) =
          ψ0 (algebraMap RB KB b)
        rw [ψ0.apply_symm_apply, hψ0 pW b])
    have h0W : OMA.S_mo_233482.HasPluriOrder k ιRW m η 0 :=
      hasPluriOrder_of_ringEquiv k eStalkAlg
        (OMA.S_mo_233482.stalkToFunctionField k (sBMorph k) zB) ιRW hcomm_ι m h0B
    -- Also exhibit explicit hypersurface basis of Ω[RW⁄k] using j with pderiv j g0 ∉ P!
    have hsW0_stalk : OMA.S_mo_233482.toStalk k sW0 pW =
        (algebraMap (R0Ring k) RW).comp (algebraMap k (R0Ring k)) := by
      have : OMA.S_mo_233482.toStalk k sW0 pW =
          OMA.S_mo_233482.toStalk k
            (Spec.map (CommRingCat.ofHom (algebraMap k (R0Ring k)))) pW := by
        congr 1; exact ιChart_sB_false k
      rw [this]; exact spec_toStalk_eq (k := k) (A := R0Ring k) pW
    have : IsScalarTower k (R0Ring k) RW :=
      @IsScalarTower.of_algebraMap_eq k (R0Ring k) RW _ _ _ _ _ _
        (congrFun (congrArg DFunLike.coe hsW0_stalk))
    have hιRW_r0 : ∀ r : R0Ring k, ιRW (algebraMap (R0Ring k) RW r) = r0ToKB r := fun r => by
      change ψ0.symm (algebraMap RW KW0 (algebraMap (R0Ring k) RW r)) =
        ψ0.symm (algebraMap (R0Ring k) KW0 r)
      congr 1
      have : Nonempty (⊤ : (W0Scheme k).Opens) := ⟨⟨genericPoint (W0Scheme k), trivial⟩⟩
      exact (W0Scheme k).algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := pW) trivial
        ((Scheme.ΓSpecIso (.of (R0Ring k))).inv r)
    obtain ⟨j, hjP⟩ := exists_pderiv_g0_not_mem k (not_p0_le_of_heightOne k hP)
    have hju : IsUnit (algebraMap (R0Ring k) RW (r0Mk k (MvPolynomial.pderiv j (g0Poly k)))) :=
      IsLocalization.map_units (M := P.primeCompl) RW ⟨_, hjP⟩
    let bj4 : Module.Basis (Fin 4) RW Ω[RW⁄k] :=
      hypersurfaceKaehlerBasis k (g0Poly k) P.primeCompl AlgEquiv.refl j hju
    let bjd : Module.Basis (Fin d) RW Ω[RW⁄k] := bj4.reindex (finCongr hd.symm)
    have hjKB : qKB (MvPolynomial.pderiv j (g0Poly k)) ≠ 0 := by
      change r0ToKB (r0Mk k (MvPolynomial.pderiv j (g0Poly k))) ≠ 0
      rw [← hιRW_r0]
      exact (hju.map ιRW.toRingHom).ne_zero
    have hg0_KB : qKB (g0Poly k) = 0 := by
      simp [qKB]
    obtain ⟨ε, hε, hcram⟩ := hypersurface_cramer k (g0Poly k) qKB hg0_KB j hpd4_KB hjKB
    let : DecidableEq KB := Classical.decEq KB
    let εR : RW := if ε = 1 then 1 else -1
    have hεR_u : IsUnit εR := by
      by_cases h1 : ε = 1 <;> simp [εR, h1]
    have hεR_map : ιRW εR = ε := by
      rcases hε with rfl | rfl
      · simp [εR]
      · have hne : (-1 : KB) ≠ 1 := by
          intro heq
          have h2 : (2 : KB) = 0 := by linear_combination -heq
          exact (two_ne_zero : (2 : k) ≠ 0)
            ((algebraMap k KB).injective (by rw [map_ofNat, map_zero]; exact h2))
        simp [εR, hne]
    let uRW : RW := εR * ↑hju.unit⁻¹
    have huRW : IsUnit uRW := hεR_u.mul (Units.isUnit _)
    have hιuRW : ιRW uRW = ε * (qKB (MvPolynomial.pderiv j (g0Poly k)))⁻¹ := by
      rw [map_mul, hεR_map]; congr 1
      apply mul_left_cancel₀ hjKB
      rw [mul_inv_cancel₀ hjKB]
      have : qKB (MvPolynomial.pderiv j (g0Poly k)) = ιRW (hju.unit : RW) := (hιRW_r0 _).symm
      rw [this, ← map_mul]; simp
    have hιMulti_cast : ∀ {n : ℕ} (hn : n = 4) (u v : Fin 4 → Ω[KB⁄k]) (c₁ c₂ : KB),
        c₁ • exteriorPower.ιMulti KB 4 u = c₂ • exteriorPower.ιMulti KB 4 v →
        c₁ • exteriorPower.ιMulti KB n (fun i : Fin n => u (i.cast hn)) =
          c₂ • exteriorPower.ιMulti KB n (fun i : Fin n => v (i.cast hn)) := by
      rintro _ rfl _ _ _ _ h; exact h
    have hω0_bj : ω0 = ιRW uRW • exteriorPower.ιMulti KB d
        (fun i : Fin d =>
          letI : Algebra RW KB := ιRW.toRingHom.toAlgebra
          have : IsScalarTower k RW KB :=
            IsScalarTower.of_algebraMap_eq' ιRW.comp_algebraMap.symm
          KaehlerDifferential.map k k RW KB (bjd i)) := by
      have hmap_bj : ∀ i : Fin d,
          (letI : Algebra RW KB := ιRW.toRingHom.toAlgebra
           have : IsScalarTower k RW KB :=
             IsScalarTower.of_algebraMap_eq' ιRW.comp_algebraMap.symm
           KaehlerDifferential.map k k RW KB (bjd i)) =
          KaehlerDifferential.D k KB (qKB (MvPolynomial.X (j.succAbove (i.cast hd)))) := by
        intro i
        let : Algebra RW KB := ιRW.toRingHom.toAlgebra
        have : IsScalarTower k RW KB :=
          IsScalarTower.of_algebraMap_eq' ιRW.comp_algebraMap.symm
        have hbj := hypersurfaceKaehlerBasis_apply k (g0Poly k) P.primeCompl
          (AlgEquiv.refl : R0Ring k ≃ₐ[k] R0Ring k) j hju (i.cast hd)
        dsimp only [bjd, bj4]
        rw [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, hbj,
          AlgEquiv.coe_refl, id_eq, KaehlerDifferential.map_D]
        exact congrArg (KaehlerDifferential.D k KB) (hιRW_r0 _)
      simp_rw [hmap_bj, hιuRW]
      have hω0_eq : ω0 = (qKB (MvPolynomial.pderiv 4 (g0Poly k)))⁻¹ •
          exteriorPower.ιMulti KB d (fun i : Fin d =>
            KaehlerDifferential.D k KB (qKB (MvPolynomial.X (i.cast hd).castSucc))) := by
        dsimp only [ω0]; congr 2; funext i
        simp only [bKBd, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, hbKB4]
      rw [hω0_eq]
      exact hιMulti_cast hd
        (fun i => KaehlerDifferential.D k KB (qKB (MvPolynomial.X i.castSucc)))
        (fun i => KaehlerDifferential.D k KB (qKB (MvPolynomial.X (j.succAbove i))))
        (qKB (MvPolynomial.pderiv 4 (g0Poly k)))⁻¹
        (ε * (qKB (MvPolynomial.pderiv j (g0Poly k)))⁻¹)
        hcram
    have hη_bj : η = (φ * ιRW (uRW ^ m)) • OMA.S_mo_233482.pluriBasisForm k ιRW m bjd := by
      rw [hη_eq]
      change φ • PiTensorProduct.tprod KB (fun _ : Fin m => ω0) = _
      rw [hω0_bj, tprod_const_smul, ← map_pow, smul_smul]; rfl
    have hfracRW : (letI : Algebra RW KB := ιRW.toRingHom.toAlgebra; IsFractionRing RW KB) :=
      isFractionRing_comp_algEquiv (OMA.S_mo_233482.stalkToFunctionField k sW0 pW)
        (isFractionRing_stalk_functionField pW) ψ0.symm
    have hιRW_inj : Function.Injective ιRW :=
      @IsFractionRing.injective RW _ KB _ ιRW.toRingHom.toAlgebra hfracRW
    -- Deduce HasDVRVal ιRW φ 0!
    rcases h0W with ⟨b', c', hη', hv'⟩
    obtain ⟨u', hu', hch⟩ := pluriBasisForm_change k ιRW m hιRW_inj bjd b'
    have hne_bj := pluriBasisForm_ne_zero k ιRW m hfracRW bjd
    have hc_eq : φ * ιRW (uRW ^ m) = c' * ιRW u' :=
      smul_left_injective KB hne_bj (by
        change (φ * ιRW (uRW ^ m)) • OMA.S_mo_233482.pluriBasisForm k ιRW m bjd =
          (c' * ιRW u') • OMA.S_mo_233482.pluriBasisForm k ιRW m bjd
        rw [← hη_bj, hη', hch, mul_smul])
    have hv_prod : OMA.S_mo_233482.HasDVRVal ιRW.toRingHom (φ * ιRW (uRW ^ m)) 0 := by
      rw [hc_eq]
      rcases hv' with ⟨r, s, a, b, hr, hs, hc, hra, hsb, hn⟩
      refine ⟨r * u', s, a, b, mul_ne_zero hr hu'.ne_zero, hs, ?_, ?_, hsb, hn⟩
      · rw [map_mul]; linear_combination ιRW u' * hc
      · rw [AddValuation.map_mul, hra, addVal_eq_zero_of_isUnit hu', add_zero]
    have hv_φ : OMA.S_mo_233482.HasDVRVal ιRW.toRingHom φ 0 :=
      hasDVRVal_mul_unit ιRW.toRingHom (huRW.pow m) hv_prod
    obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := mem_range_of_hasDVRVal_zero hιRW_inj hv_φ
    obtain ⟨⟨a1, t1⟩, hwt1⟩ := IsLocalization.surj P.primeCompl w1
    obtain ⟨⟨a2, t2⟩, hwt2⟩ := IsLocalization.surj P.primeCompl w2
    refine ⟨⟨a1, t1.1, t1.2, ?_⟩, ⟨a2, t2.1, t2.2, ?_⟩⟩
    · rw [← hw1, ← hιRW_r0, ← hιRW_r0]; exact (map_mul ιRW _ _).symm.trans (congrArg ιRW hwt1)
    · rw [← hw2, ← hιRW_r0, ← hιRW_r0]; exact (map_mul ιRW _ _).symm.trans (congrArg ιRW hwt2)
  -- Apply Matsumura Theorem 11.5 to As = Localization.Away s0 for both φ and φ⁻¹!
  obtain ⟨aφ, dφ, haφ_not, hdφ_not, hφ_frac⟩ :=
    exists_frac_outside_prime (A := R0Ring k) (K := KB) (P0 := p0Ideal k)
      hs0_not hφ_ne hφ_ht1
  let Y : Scheme.{u} := Spec (.of (YRing k))
  let f0 : Y ⟶ W0Scheme k := Spec.map (CommRingCat.ofHom (r0ToY k).toRingHom)
  let f : Y ⟶ BScheme k := f0 ≫ ιChart k false
  let sY : Y ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (YRing k)))
  have hfsB : f ≫ sBMorph k = sY := by
    rw [show f ≫ sBMorph k = f0 ≫ (ιChart k false ≫ sBMorph k) from Category.assoc _ _ _,
      ιChart_sB_false]
    change Spec.map (CommRingCat.ofHom (r0ToY k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (R0Ring k))) = sY
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map; exact CommRingCat.hom_ext (RingHom.ext fun r => (r0ToY k).commutes r)
  have : IsIntegral Y := isIntegral_of_isAffine_of_isDomain _
  have : IsSeparated sY := inferInstance
  have : QuasiCompact sY := inferInstance
  have : Algebra.FiniteType k (YRing k) :=
    Algebra.FiniteType.of_surjective
      ((yEquivHypersurface k).toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {gEPoly k})))
      ((yEquivHypersurface k).surjective.comp Ideal.Quotient.mk_surjective)
  have : LocallyOfFiniteType sY := locallyOfFiniteType_spec_of_finiteType
  have hY_norm : OMA.S_mo_233482.IsNormalScheme Y := isNormalScheme_spec (A := YRing k)
  -- Prove IsBirationalMorphism f via D(X) ⊂ Y and ι_0(D(X_0)) ⊂ B!
  have hf_bir : OMA.S_mo_233482.IsBirationalMorphism f := isBirational_Y_to_B k
  -- Prime divisor e = ⟨eIdeal k, _⟩ ∈ Y with f.base e = x0 ∈ U and DVR stalk!
  let e : Y := ⟨eIdeal k, inferInstance⟩
  have hfe : f.base e = x0 := by
    change (ιChart k false).base (f0.base e) = (ιChart k false).base (p0Point k)
    congr 1; exact PrimeSpectrum.ext (comap_eIdeal_eq_p0 k)
  have hfeU : f.base e ∈ U := hfe ▸ hx0U
  let Re : Type u := Y.presheaf.stalk e
  have : IsLocalization.AtPrime Re (eIdeal k) :=
    spec_isLocalization_stalk (YRing k) e
  let ϖe : Re := algebraMap (YRing k) Re Polynomial.X
  have hϖe0 : ϖe ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (IsLocalization.injective Re
      (eIdeal k).primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
  have hmRe : IsLocalRing.maximalIdeal Re = Ideal.span {ϖe} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (eIdeal k) Re, eIdeal, Ideal.map_span,
      Set.image_singleton]
  have hDVR_Re : IsDiscreteValuationRing Re := by
    have : IsNoetherianRing (YRing k) := Polynomial.isNoetherianRing
    have : IsNoetherianRing Re :=
      IsLocalization.isNoetherianRing (eIdeal k).primeCompl Re inferInstance
    have hnf : ¬ IsField Re := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmRe]
      intro hbot
      exact hϖe0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
    have hmpRe : (IsLocalRing.maximalIdeal Re).IsPrincipal := ⟨⟨ϖe, hmRe⟩⟩
    exact ((IsDiscreteValuationRing.TFAE Re hnf).out 4 0 rfl rfl).mp hmpRe
  have hϖe_irr : Irreducible ϖe :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖe).mpr hmRe
  -- Function field k-algebra isomorphism φK : KB ≃ₐ[k] KY compatible with f.stalkMap e!
  let KY : Type u := Y.functionField
  let algKY : Algebra k KY := (OMA.S_mo_233482.toFunctionField k sY).toAlgebra
  have : IsScalarTower k (YRing k) KY :=
    IsScalarTower.of_algebraMap_eq (congrFun (congrArg DFunLike.coe
      (spec_toFunctionField_eq (k := k) (A := YRing k))))
  have : IsFractionRing (YRing k) KY :=
    functionField_isFractionRing_of_affine (.of (YRing k))
  let r0ToKY : R0Ring k →+* KY := (algebraMap (YRing k) KY).comp (r0ToY k).toRingHom
  have hr0ToKY_inj : Function.Injective r0ToKY :=
    (IsFractionRing.injective (YRing k) KY).comp (r0ToY_injective k)
  have hr0ToKY_u : ∀ s : nonZeroDivisors (R0Ring k), IsUnit (r0ToKY s) :=
    fun s => IsUnit.mk0 _ (fun h0 =>
      nonZeroDivisors.ne_zero s.2 (hr0ToKY_inj (h0.trans (map_zero _).symm)))
  let kw0ToKY : KW0 →+* KY := IsLocalization.lift (M := nonZeroDivisors (R0Ring k))
    (g := r0ToKY) hr0ToKY_u
  have hkw0ToKY_bij : Function.Bijective kw0ToKY := kw0ToKY_bijective k hr0ToKY_u
  let eKW0KY : KW0 ≃ₐ[k] KY :=
    { RingEquiv.ofBijective kw0ToKY hkw0ToKY_bij with
      commutes' := fun r => by
        have hk1 : algebraMap k KW0 r = algebraMap (R0Ring k) KW0 (algebraMap k (R0Ring k) r) :=
          IsScalarTower.algebraMap_apply k (R0Ring k) KW0 r
        have hk2 : algebraMap k KY r = algebraMap (YRing k) KY (algebraMap k (YRing k) r) :=
          IsScalarTower.algebraMap_apply k (YRing k) KY r
        change kw0ToKY (algebraMap k KW0 r) = algebraMap k KY r
        rw [hk1, hk2, IsLocalization.lift_eq]
        simp [r0ToKY, AlgHom.commutes] }
  let φK : KB ≃ₐ[k] KY := ψ0.trans eKW0KY
  have hφK_r0 : ∀ r : R0Ring k, φK (r0ToKB r) = algebraMap (YRing k) KY (r0ToY k r) := fun r => by
    change kw0ToKY (ψ0 (ψ0.symm (algebraMap (R0Ring k) KW0 r))) = _
    rw [ψ0.apply_symm_apply, IsLocalization.lift_eq]; rfl
  have hφK_stalk : ∀ a : (BScheme k).presheaf.stalk (f.base e),
      φK (algebraMap _ KB a) = algebraMap Re KY (f.stalkMap e a) := by
    intro a
    have hfst : f.stalkMap e a = f0.stalkMap e ((ιChart k false).stalkMap (f0.base e) a) :=
      congrArg (fun q => q a) (Scheme.Hom.stalkMap_comp f0 (ιChart k false) e)
    rw [hfst]
    refine (congrArg kw0ToKY (hψ0 (f0.base e) a)).trans ?_
    have : IsIntegral (Spec (.of (R0Ring k))) := isIntegral_of_isAffine_of_isDomain _
    have : IsIntegral (Spec (.of (YRing k))) := isIntegral_of_isAffine_of_isDomain _
    exact spec_map_stalk_functionField_comm (r0ToY k).toRingHom e kw0ToKY
      (fun x => IsLocalization.lift_eq (M := nonZeroDivisors (R0Ring k))
        (S := KW0) (g := r0ToKY) hr0ToKY_u x)
      ((ιChart k false).stalkMap (f0.base e) a)
  -- Apply discrepancy clause of IsLogCanonical to obtain n ≥ -m with HasPluriOrder n!
  obtain ⟨n, hnm, hord_n⟩ := hdiscr Y sY hY_norm f hfsB hf_bir e hfeU φK hφK_stalk
  -- Compute exact HasPluriOrder = -2 * m using hypersurfaceKaehlerBasis of Ω[Re⁄k]!
  let : Algebra k Re := (OMA.S_mo_233482.toStalk k sY e).toAlgebra
  have : IsScalarTower k (YRing k) Re :=
    IsScalarTower.of_algebraMap_eq (congrFun (congrArg DFunLike.coe
      (spec_toStalk_eq (k := k) (A := YRing k) e)))
  let ιe : Re →ₐ[k] KB :=
    φK.symm.toAlgHom.comp (OMA.S_mo_233482.stalkToFunctionField k sY e)
  have hιe_Y : ∀ y : YRing k,
      ιe (algebraMap (YRing k) Re y) = φK.symm (algebraMap (YRing k) KY y) := fun y => by
    have hs : (OMA.S_mo_233482.stalkToFunctionField k sY e) (algebraMap (YRing k) Re y) =
        algebraMap (YRing k) KY y :=
      spec_stalkToFunctionField_algebraMap (k := k) (A := YRing k) e y
    exact congrArg (fun z : KY => φK.symm z) hs
  have hιe_r0 : ∀ r : R0Ring k, ιe (algebraMap (YRing k) Re (r0ToY k r)) = r0ToKB r := fun r => by
    rw [hιe_Y, ← hφK_r0, AlgEquiv.symm_apply_apply]
  let pd4E : YRing k :=
    yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k})
      (MvPolynomial.pderiv 4 (gEPoly k)))
  have hpd4E_u : IsUnit (algebraMap (YRing k) Re pd4E) :=
    IsLocalization.map_units Re (⟨pd4E, pderiv4_gE_not_mem_eIdeal k⟩ : (eIdeal k).primeCompl)
  let be4 : Module.Basis (Fin 4) Re Ω[Re⁄k] :=
    hypersurfaceKaehlerBasis k (gEPoly k) (eIdeal k).primeCompl (yEquivHypersurface k) 4 hpd4E_u
  let bed : Module.Basis (Fin d) Re Ω[Re⁄k] := be4.reindex (finCongr hd.symm)
  let yCoord : Fin 5 → YRing k := fun l =>
    yEquivHypersurface k (Ideal.Quotient.mk (Ideal.span {gEPoly k}) (MvPolynomial.X l))
  have hyCoord0 : yCoord 0 = Polynomial.X := by
    simpa only [yCoord, Matrix.cons_val_zero] using yEquivHypersurface_mk_X k 0
  have hr0ToY_coords :
      r0ToY k (r0Mk k (MvPolynomial.X 0)) = yCoord 0 ∧
      r0ToY k (r0Mk k (MvPolynomial.X 1)) = yCoord 0 * yCoord 1 ∧
      r0ToY k (r0Mk k (MvPolynomial.X 2)) = yCoord 0 * yCoord 2 ∧
      r0ToY k (r0Mk k (MvPolynomial.X 3)) = yCoord 3 ∧
      r0ToY k (r0Mk k (MvPolynomial.X 4)) = yCoord 0 * yCoord 4 := by
    exact ⟨r0ToY_mk_X k 0, r0ToY_mk_X k 1, r0ToY_mk_X k 2, r0ToY_mk_X k 3, r0ToY_mk_X k 4⟩
  have hpd4_r0ToY : r0ToY k (r0Mk k (MvPolynomial.pderiv 4 (g0Poly k))) =
      pd4E * (Polynomial.X : YRing k) ^ 4 := pderiv4_g0_r0ToY k
  -- Relate dx ∧ dy ∧ dz ∧ du to ιe(ϖe)^2 • (dX ∧ dy_1 ∧ dz_1 ∧ du) in ⋀[KB]^d Ω[KB⁄k]!
  let ve : Fin d → Ω[KB⁄k] := fun i =>
    let : Algebra Re KB := ιe.toRingHom.toAlgebra
    have : IsScalarTower k Re KB := IsScalarTower.of_algebraMap_eq' ιe.comp_algebraMap.symm
    KaehlerDifferential.map k k Re KB (bed i)
  have hve : ∀ i : Fin d,
      ve i = KaehlerDifferential.D k KB
        (ιe (algebraMap (YRing k) Re (yCoord (i.cast hd).castSucc))) := by
    intro i
    let : Algebra Re KB := ιe.toRingHom.toAlgebra
    have : IsScalarTower k Re KB := IsScalarTower.of_algebraMap_eq' ιe.comp_algebraMap.symm
    have h4 : (4 : Fin 5).succAbove (i.cast hd) = (i.cast hd).castSucc :=
      Fin.succAbove_of_castSucc_lt 4 (i.cast hd) (Fin.castSucc_lt_last (i.cast hd))
    simp only [ve, bed, be4, Module.Basis.reindex_apply, finCongr_symm_apply,
      hypersurfaceKaehlerBasis_apply, h4, yCoord]
    exact KaehlerDifferential.map_D k k Re KB _
  have hwedge : exteriorPower.ιMulti KB d bKBd =
      (ιe ϖe) ^ 2 • exteriorPower.ιMulti KB d ve := by
    let gY : YRing k →+* KB := ιe.toRingHom.comp (algebraMap (YRing k) Re)
    refine wedge_blowup_jacobian hd bKBd ve (ιe ϖe) (gY (yCoord 1)) (gY (yCoord 2))
      (gY (yCoord 3)) (fun i => ?_) (fun i => ?_)
    · rw [hve i]; congr 1
      rcases i.cast hd with ⟨v, hv⟩
      rcases v with _ | _ | _ | _ | v
      · change gY (yCoord 0) = ιe ϖe; rw [hyCoord0]; rfl
      · rfl
      · rfl
      · rfl
      · omega
    · have hbi : bKBd i = KaehlerDifferential.D k KB
          (gY (r0ToY k (r0Mk k (MvPolynomial.X (i.cast hd).castSucc)))) := by
        change bKBd i = KaehlerDifferential.D k KB
          (ιe (algebraMap (YRing k) Re (r0ToY k (r0Mk k (MvPolynomial.X (i.cast hd).castSucc)))))
        rw [hιe_r0]; dsimp only [bKBd]; rw [Module.Basis.reindex_apply, finCongr_symm_apply, hbKB4]
        rfl
      rw [hbi]; congr 1
      rcases i.cast hd with ⟨v, hv⟩
      rcases v with _ | _ | _ | _ | v
      · change gY (r0ToY k (r0Mk k (MvPolynomial.X 0))) = ιe ϖe
        rw [hr0ToY_coords.1, hyCoord0]; rfl
      · change gY (r0ToY k (r0Mk k (MvPolynomial.X 1))) = ιe ϖe * gY (yCoord 1)
        rw [hr0ToY_coords.2.1, map_mul, hyCoord0]; rfl
      · change gY (r0ToY k (r0Mk k (MvPolynomial.X 2))) = ιe ϖe * gY (yCoord 2)
        rw [hr0ToY_coords.2.2.1, map_mul, hyCoord0]; rfl
      · change gY (r0ToY k (r0Mk k (MvPolynomial.X 3))) = gY (yCoord 3)
        rw [hr0ToY_coords.2.2.2.1]
      · omega
  have hϖe_KB : ιe ϖe ≠ 0 := by
    have hfracRe := isFractionRing_comp_algEquiv
      (OMA.S_mo_233482.stalkToFunctionField k sY e)
      (isFractionRing_stalk_functionField e) φK.symm
    exact fun h0 => hϖe0 ((@IsFractionRing.injective Re _ KB _ ιe.toRingHom.toAlgebra hfracRe)
      (h0.trans (map_zero ιe).symm))
  have hpd4E_KB : ιe (algebraMap (YRing k) Re pd4E) ≠ 0 :=
    (hpd4E_u.map ιe.toRingHom).ne_zero
  have hω0_e : ω0 = ((ιe (algebraMap (YRing k) Re pd4E))⁻¹ * (ιe ϖe)⁻¹ ^ 2) •
      exteriorPower.ιMulti KB d ve := by
    change (qKB (MvPolynomial.pderiv 4 (g0Poly k)))⁻¹ • exteriorPower.ιMulti KB d bKBd = _
    have hq4 : qKB (MvPolynomial.pderiv 4 (g0Poly k)) =
        ιe (algebraMap (YRing k) Re pd4E) * (ιe ϖe) ^ 4 := by
      change r0ToKB (r0Mk k (MvPolynomial.pderiv 4 (g0Poly k))) = _
      rw [← hιe_r0, hpd4_r0ToY, map_mul, map_mul, map_pow, map_pow]
    rw [hq4, hwedge, smul_smul]; congr 1
    let pK : KB := ιe (algebraMap (YRing k) Re pd4E)
    let xK : KB := ιe ϖe
    change (pK * xK ^ 4)⁻¹ * xK ^ 2 = pK⁻¹ * xK⁻¹ ^ 2
    apply mul_right_cancel₀ (pow_ne_zero 2 hϖe_KB)
    have hx4 : xK ^ 2 * xK ^ 2 = xK ^ 4 := by ring
    have hx1 : xK⁻¹ ^ 2 * xK ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hϖe_KB, one_pow]
    calc
      (pK * xK ^ 4)⁻¹ * xK ^ 2 * xK ^ 2
          = pK⁻¹ * ((xK ^ 4)⁻¹ * (xK ^ 2 * xK ^ 2)) := by rw [mul_inv]; ring
      _ = pK⁻¹ := by rw [hx4, inv_mul_cancel₀ (pow_ne_zero 4 hϖe_KB), mul_one]
      _ = pK⁻¹ * (xK⁻¹ ^ 2 * xK ^ 2) := by rw [hx1, mul_one]
      _ = pK⁻¹ * xK⁻¹ ^ 2 * xK ^ 2 := (mul_assoc _ _ _).symm
  let cE : KB := φ * ((ιe (algebraMap (YRing k) Re pd4E))⁻¹ * (ιe ϖe)⁻¹ ^ 2) ^ m
  have hη_e : η = cE • OMA.S_mo_233482.pluriBasisForm k ιe m bed := by
    rw [hη_eq]
    change φ • PiTensorProduct.tprod KB (fun _ : Fin m => ω0) = _
    rw [hω0_e, tprod_const_smul, smul_smul]; rfl
  -- Show HasDVRVal ιe.toRingHom cE (-(2 * (m : ℤ)))!
  have haφ_u : IsUnit (algebraMap (YRing k) Re (r0ToY k aφ)) :=
    IsLocalization.map_units (M := (eIdeal k).primeCompl) Re
      ⟨r0ToY k aφ, fun h => haφ_not (comap_eIdeal_eq_p0 k ▸ h)⟩
  have hdφ_u : IsUnit (algebraMap (YRing k) Re (r0ToY k dφ)) :=
    IsLocalization.map_units (M := (eIdeal k).primeCompl) Re
      ⟨r0ToY k dφ, fun h => hdφ_not (comap_eIdeal_eq_p0 k ▸ h)⟩
  let rE : Re := algebraMap (YRing k) Re (r0ToY k aφ)
  let uDen : Reˣ := hdφ_u.unit * (hpd4E_u.unit ^ m)
  let sE : Re := (uDen : Re) * ϖe ^ (2 * m)
  have hcE_val : OMA.S_mo_233482.HasDVRVal ιe.toRingHom cE (-(2 * (m : ℤ))) := by
    refine ⟨rE, sE, 0, 2 * m, haφ_u.ne_zero,
      mul_ne_zero (Units.ne_zero uDen) (pow_ne_zero _ hϖe0), ?_,
      addVal_eq_zero_of_isUnit haφ_u,
      IsDiscreteValuationRing.addVal_def' uDen hϖe_irr (2 * m), by omega⟩
    have huDen : ιe (uDen : Re) =
        r0ToKB dφ * (ιe (algebraMap (YRing k) Re pd4E)) ^ m := by
      simp only [uDen, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
      congr 1; exact hιe_r0 dφ
    let pK : KB := ιe (algebraMap (YRing k) Re pd4E)
    let xK : KB := ιe ϖe
    have hfrac' : φ * r0ToKB dφ = r0ToKB aφ := hφ_frac
    have hsE : ιe sE = r0ToKB dφ * pK ^ m * xK ^ (2 * m) := by
      change ιe ((uDen : Re) * ϖe ^ (2 * m)) = r0ToKB dφ * pK ^ m * xK ^ (2 * m)
      rw [map_mul, map_pow, huDen]
    have hrE : ιe rE = r0ToKB aφ := hιe_r0 aφ
    have hp1 : pK⁻¹ ^ m * pK ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hpd4E_KB, one_pow]
    have hx1 : (xK⁻¹ ^ 2) ^ m * xK ^ (2 * m) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hϖe_KB, one_pow]
    change cE * ιe sE = ιe rE
    rw [hsE, hrE]
    calc
      φ * (pK⁻¹ * xK⁻¹ ^ 2) ^ m * (r0ToKB dφ * pK ^ m * xK ^ (2 * m))
          = (φ * r0ToKB dφ) * (pK⁻¹ ^ m * pK ^ m) * ((xK⁻¹ ^ 2) ^ m * xK ^ (2 * m)) := by
            rw [mul_pow]; ring
      _ = r0ToKB aφ := by rw [hfrac', hp1, hx1, mul_one, mul_one]
  have hord_2m : OMA.S_mo_233482.HasPluriOrder k ιe m η (-(2 * (m : ℤ))) :=
    ⟨bed, cE, hη_e, hcE_val⟩
  have hfracRe : (letI : Algebra Re KB := ιe.toRingHom.toAlgebra; IsFractionRing Re KB) :=
    isFractionRing_comp_algEquiv (OMA.S_mo_233482.stalkToFunctionField k sY e)
      (isFractionRing_stalk_functionField e) φK.symm
  have hn_eq : n = -(2 * (m : ℤ)) :=
    hasPluriOrder_unique k ιe m hfracRe hord_n hord_2m
  omega

end BlowupNotLogCanonical

end MO233482

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233482.main) := by
  intro hmain
  let Q := ULift ℚ
  have : CharZero Q :=
    ⟨fun a b h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  let k := AlgebraicClosure Q
  have : CharZero k := ⟨fun a b h => Nat.cast_injective (R :=
    Q) ((algebraMap Q k).injective (by simpa using h))⟩
  exact MO233482.not_isLogCanonical_B k
    (hmain k (MO233482.XScheme k) (MO233482.sXMorph k) (MO233482.isLogCanonical_X k)
      (MO233482.ZScheme k) (MO233482.iZMorph k) (MO233482.not_surjective_iZ k)
      (MO233482.BScheme k) (MO233482.πMorph k) (MO233482.isBlowup_B k)
      (MO233482.BScheme k) (𝟙 (MO233482.BScheme k)) (MO233482.sBMorph k)
      (Category.id_comp _) (MO233482.isNormalization_id_B k))
