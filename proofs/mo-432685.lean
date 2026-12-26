import OMAStatements.S_mo_432685
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_432685

theorem modMap_mk {R : Type} [CommRing R] (f : R) {r : ℕ} (M : Matrix (Fin r) (Fin r) R)
    (v : Fin r → R) :
    modMap f M (fun i => Ideal.Quotient.mk (Ideal.span ({f} : Set R)) (v i)) =
      fun i => Ideal.Quotient.mk (Ideal.span ({f} : Set R)) (M.mulVec v i) := by
  funext i
  simp [modMap, Matrix.mulVec, dotProduct, map_sum]

theorem exists_lift {R : Type} [CommRing R] (f : R) {r : ℕ}
    (v : Fin r → R ⧸ Ideal.span ({f} : Set R)) :
    ∃ w : Fin r → R, v = fun i => Ideal.Quotient.mk (Ideal.span ({f} : Set R)) (w i) := by
  choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem ker_eq {R : Type} [CommRing R] (f : R) (hf : ∀ x : R, f * x = 0 → x = 0) {r : ℕ}
    (φ ψ : Matrix (Fin r) (Fin r) R) (h1 : φ * ψ = f • (1 : Matrix (Fin r) (Fin r) R))
    (h2 : ψ * φ = f • (1 : Matrix (Fin r) (Fin r) R)) :
    LinearMap.ker (modMap f φ) = LinearMap.range (modMap f ψ) := by
  ext v
  obtain ⟨v, rfl⟩ := exists_lift f v
  rw [LinearMap.mem_ker, LinearMap.mem_range, modMap_mk]
  constructor
  · intro h
    have h' : ∀ i, ∃ w, φ.mulVec v i = f * w := fun i => by
      have := congrFun h i
      exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
    choose w hw using h'
    refine ⟨fun i => Ideal.Quotient.mk _ (w i), ?_⟩
    rw [modMap_mk]
    have e : ψ.mulVec (φ.mulVec v) = f • v := by
      rw [Matrix.mulVec_mulVec, h2, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : φ.mulVec v = f • w := funext hw
    rw [e2, Matrix.mulVec_smul] at e
    funext i
    have := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [sub_eq_zero.1 (hf (ψ.mulVec w i - v i) (by rw [mul_sub, this, sub_self]))]
  · rintro ⟨w, hw⟩
    rw [← modMap_mk, ← hw]
    obtain ⟨w, rfl⟩ := exists_lift f w
    rw [modMap_mk, modMap_mk, Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (Dvd.intro (w i) rfl))

theorem syz {R : Type} [CommRing R] (f : R) (hf : ∀ x : R, f * x = 0 → x = 0) {r : ℕ}
    (φ ψ : Matrix (Fin r) (Fin r) R) (h1 : φ * ψ = f • (1 : Matrix (Fin r) (Fin r) R))
    (h2 : ψ * φ = f • (1 : Matrix (Fin r) (Fin r) R)) :
    Nonempty (LinearMap.ker (modMap f φ) ≃ₗ[R ⧸ Ideal.span ({f} : Set R)]
      ((Fin r → R ⧸ Ideal.span ({f} : Set R)) ⧸ LinearMap.range (modMap f φ))) :=
  ⟨(LinearEquiv.ofEq _ _ (ker_eq f hf φ ψ h1 h2)).trans
    ((modMap f ψ).quotKerEquivRange.symm.trans
      (Submodule.quotEquivOfEq _ _ (ker_eq f hf ψ φ h2 h1)))⟩

open Polynomial in
theorem frob (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (a : TruncPoly K n)
    (h : ∀ b : TruncPoly K n, truncTrace K n (a * b) = 0) : a = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_)
  rw [X_pow_dvd_iff]
  intro d hd
  have h3 := h (Ideal.Quotient.mk _ (X ^ (n - 1 - d)))
  rw [← map_mul] at h3
  change (if n = 0 then 0 else (p * X ^ (n - 1 - d)).coeff (n - 1)) = 0 at h3
  rw [if_neg (by omega), coeff_mul_X_pow', if_pos (by omega)] at h3
  rwa [show n - 1 - (n - 1 - d) = d by omega] at h3

open Polynomial in
theorem coker_rank (K : Type) [Field K] (n k : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin 1) (Fin 1) K[X]) (hM : M 0 0 = X ^ k) :
    Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range
      (modMap (X ^ n : K[X]) M)) = k := by
  have hle : Ideal.span ({X ^ n} : Set K[X]) ≤ Ideal.span ({X ^ k} : Set K[X]) :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hk)
  let g : (Fin 1 → TruncPoly K n) →ₗ[K] (K[X] ⧸ Ideal.span ({X ^ k} : Set K[X])) :=
    (Ideal.Quotient.factorₐ K hle).toLinearMap ∘ₗ LinearMap.proj 0
  have gmk : ∀ w : Fin 1 → K[X], g (fun i => Ideal.Quotient.mk _ (w i)) =
      Ideal.Quotient.mk _ (w 0) := fun w => rfl
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨fun _ => Ideal.Quotient.mk _ p, rfl⟩
  have hMv : ∀ w : Fin 1 → K[X], M.mulVec w 0 = X ^ k * w 0 := fun w => by
    simp [Matrix.mulVec, dotProduct, hM]
  have hker : LinearMap.ker g = (LinearMap.range
      (modMap (X ^ n : K[X]) M)).restrictScalars K := by
    ext v
    obtain ⟨v, rfl⟩ := exists_lift _ v
    rw [LinearMap.mem_ker, gmk, Submodule.restrictScalars_mem, LinearMap.mem_range,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨fun i => Ideal.Quotient.mk _ ((fun _ => q : Fin 1 → K[X]) i), ?_⟩
      rw [modMap_mk]
      funext i
      rw [Subsingleton.elim i 0, hMv, hq]
    · rintro ⟨w, hw⟩
      obtain ⟨w, rfl⟩ := exists_lift _ w
      rw [modMap_mk] at hw
      have := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrFun hw 0))
      have h2 := (pow_dvd_pow (X : K[X]) hk).trans this
      rw [hMv] at h2
      exact (dvd_sub_right (Dvd.intro _ rfl)).1 h2
  have e := (Submodule.Quotient.restrictScalarsEquiv K (LinearMap.range
      (modMap (X ^ n : K[X]) M))).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg))
  rw [e.finrank_eq, finrank_quotient_span_eq_natDegree, natDegree_X_pow]

section
variable (K : Type) [Field K]

noncomputable def qq : MvPolynomial (Fin 2) K →ₐ[K] DualProd K := Ideal.Quotient.mkₐ K _

noncomputable def cc : DualProd K →ₐ[K] DualNumber (DualNumber K) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval
    ![(TrivSqZeroExt.inl DualNumber.eps : DualNumber (DualNumber K)), DualNumber.eps]) (by
    intro p hp
    rw [Ideal.mem_span_pair] at hp
    rcases hp with ⟨u, v, rfl⟩
    simp [pow_two, ← TrivSqZeroExt.inl_mul])

theorem sm (c : K) (z : DualProd K) : c • z = algebraMap K (DualProd K) c * z :=
  Algebra.smul_def c z

theorem xx : qq K (MvPolynomial.X 0) * qq K (MvPolynomial.X 0) = 0 := by
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp [pow_two]))

theorem yy : qq K (MvPolynomial.X 1) * qq K (MvPolynomial.X 1) = 0 := by
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp [pow_two]))

noncomputable def ss : (Fin 4 → K) →ₗ[K] DualProd K :=
  Fintype.linearCombination K ![1, qq K (MvPolynomial.X 0), qq K (MvPolynomial.X 1),
    qq K (MvPolynomial.X 0) * qq K (MvPolynomial.X 1)]

theorem ss_apply (a : Fin 4 → K) : ss K a = a 0 • 1 + a 1 • qq K (MvPolynomial.X 0)
    + a 2 • qq K (MvPolynomial.X 1)
    + a 3 • (qq K (MvPolynomial.X 0) * qq K (MvPolynomial.X 1)) := by
  simp [ss, Fintype.linearCombination_apply, Fin.sum_univ_four]

theorem cx : cc K (qq K (MvPolynomial.X 0)) = TrivSqZeroExt.inl DualNumber.eps := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
  simp

theorem cy : cc K (qq K (MvPolynomial.X 1)) = DualNumber.eps := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
  simp

theorem ss_inj : Function.Injective (ss K) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  have h2 := congrArg (cc K) h
  rw [ss_apply] at h2
  simp only [map_add, map_smul, map_mul, cx, cy, map_one, map_zero] at h2
  have e0 := congrArg (fun z => z.fst.fst) h2
  have e1 := congrArg (fun z => z.fst.snd) h2
  have e2 := congrArg (fun z => z.snd.fst) h2
  have e3 := congrArg (fun z => z.snd.snd) h2
  simp at e0 e1 e2 e3
  funext i
  fin_cases i <;> simp_all

theorem ss_surj : Function.Surjective (ss K) := by
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  change ∃ a, ss K a = qq K p
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨![a, 0, 0, 0], ?_⟩
    rw [ss_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    rw [map_mul, ← ha, ss_apply]
    have hx := xx K
    have hy := yy K
    fin_cases i
    · refine ⟨![0, a 0, 0, a 2], ?_⟩
      rw [ss_apply]
      simp only [sm, Matrix.cons_val, map_zero, Fin.zero_eta, Fin.isValue]
      linear_combination (-(algebraMap K (DualProd K) (a 1)) - algebraMap K (DualProd K) (a 3) * qq K (MvPolynomial.X 1)) * hx
    · refine ⟨![0, 0, a 0, a 1], ?_⟩
      rw [ss_apply]
      simp only [sm, Matrix.cons_val, map_zero, Fin.mk_one, Fin.isValue]
      linear_combination (-(algebraMap K (DualProd K) (a 2)) - algebraMap K (DualProd K) (a 3) * qq K (MvPolynomial.X 0)) * hy

noncomputable def se : (Fin 4 → K) ≃ₗ[K] DualProd K :=
  LinearEquiv.ofBijective (ss K) ⟨ss_inj K, ss_surj K⟩

theorem aug_q (p : MvPolynomial (Fin 2) K) :
    dualProdAug K (qq K p) = MvPolynomial.aeval (0 : Fin 2 → K) p := rfl

theorem part3 (d1 : (Fin 2 → DualProd K) →ₗ[K] DualProd K)
    (hd : ∀ v, d1 v = v 0 * qq K (MvPolynomial.X 0) + v 1 * qq K (MvPolynomial.X 1)) :
    Module.finrank K (DualProd K) = 4 ∧ Module.finrank K (LinearMap.ker (dualProdAug K)) = 3 ∧
    LinearMap.range d1 = LinearMap.ker (dualProdAug K) ∧
    Module.finrank K (LinearMap.ker d1) = 5 := by
  have h4 : Module.finrank K (DualProd K) = 4 := by simp [← (se K).finrank_eq]
  haveI : Module.Finite K (DualProd K) := Module.Finite.equiv (se K)
  have hs : LinearMap.range (dualProdAug K) = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨qq K (MvPolynomial.C c), by rw [aug_q]; simp⟩
  have h3 := (dualProdAug K).finrank_range_add_finrank_ker
  rw [hs, finrank_top, Module.finrank_self, h4] at h3
  have hr : LinearMap.range d1 = LinearMap.ker (dualProdAug K) := by
    ext b
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v 0)
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v 1)
      change qq K p = _ at hp
      change qq K q = _ at hq
      rw [hd, ← hp, ← hq, ← map_mul, ← map_mul, ← map_add, aug_q]
      simp
    · intro h
      obtain ⟨a, rfl⟩ := ss_surj K b
      have h0 : a 0 = 0 := by
        rw [ss_apply, ← map_one (qq K), ← map_mul] at h
        simp only [map_add, map_smul, aug_q] at h
        simpa using h
      refine ⟨![a 1 • 1 + a 3 • qq K (MvPolynomial.X 1), a 2 • 1], ?_⟩
      rw [hd, ss_apply, h0]
      simp only [sm, Matrix.cons_val, map_zero]
      ring
  have h5 := d1.finrank_range_add_finrank_ker
  rw [hr, Module.finrank_pi_fintype] at h5
  simp only [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h5
  exact ⟨h4, by omega, hr, by omega⟩

end

theorem mf (K : Type) [Field K] (n a b : ℕ) (h : a + b = n)
    (M N : Matrix (Fin 1) (Fin 1) (Polynomial K)) (hM : M 0 0 = Polynomial.X ^ a)
    (hN : N 0 0 = Polynomial.X ^ b) :
    M * N = (Polynomial.X ^ n : Polynomial K) • (1 : Matrix (Fin 1) (Fin 1) _) := by
  ext1 i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, hM, hN, ← pow_add, h]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_432685.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ f hf r φ ψ h1 h2
    exact ⟨ker_eq f hf φ ψ h1 h2, ker_eq f hf ψ φ h2 h1, syz f hf φ ψ h1 h2, syz f hf ψ φ h2 h1⟩
  · intro K _ n hn
    refine ⟨frob K n hn, ?_⟩
    intro k hk hkn φ ψ
    have hf : ∀ x : Polynomial K, Polynomial.X ^ n * x = 0 → x = 0 := fun x hx =>
      (mul_eq_zero.1 hx).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
    have h1 := mf K n k (n - k) (by omega) φ ψ rfl rfl
    have h2 := mf K n (n - k) k (by omega) ψ φ rfl rfl
    have r1 := coker_rank K n k hkn.le φ rfl
    have r2 := coker_rank K n (n - k) (Nat.sub_le _ _) ψ rfl
    refine ⟨syz _ hf φ ψ h1 h2, syz _ hf ψ φ h2 h1, r1, r2, ?_⟩
    intro hne
    obtain ⟨e⟩ := syz _ hf ψ φ h2 h1
    have r3 := (e.restrictScalars K).finrank_eq
    rw [r1, r3, r2]
    omega
  · intro K _ q x y d1
    exact part3 K d1 fun v => rfl
