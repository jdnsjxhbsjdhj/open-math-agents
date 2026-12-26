import OMAStatements.S_mo_410598
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_410598 MvPolynomial PiTensorProduct
open scoped TensorProduct

variable {k : Type} [Field k] {n : ℕ}

theorem aeval_smul_sum (f : MvPolynomial (Fin n) k) (t : k) (v : Fin n → k) :
    aeval (t • v) f = ∑ d ∈ Finset.range (f.totalDegree + 1),
      t ^ d * aeval v (homogeneousComponent d f) := by
  have hom : ∀ (g : MvPolynomial (Fin n) k) (d : ℕ), g.IsHomogeneous d →
      aeval (t • v) g = t ^ d * aeval v g := by
    intro g d hg
    rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 : ∑ i, m i = d := by
      have := hg (mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
      simpa using this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, h1]
    ring
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => hom _ d (homogeneousComponent_isHomogeneous d f)

theorem homog_van [Infinite k] (V : Set (Fin n → k)) (hV : ∀ t : k, ∀ v ∈ V, t • v ∈ V) :
    Homog (vanishingIdeal k V) := by
  intro f hf d v hv
  by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
  · have h : (∑ d ∈ Finset.range (f.totalDegree + 1),
        Polynomial.C (aeval v (homogeneousComponent d f)) * Polynomial.X ^ d : Polynomial k) = 0 := by
      apply Polynomial.funext
      intro t
      have := hf _ (hV t v hv)
      rw [aeval_smul_sum] at this
      rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, ← this]
      exact Finset.sum_congr rfl fun d _ => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    have h2 := congrArg (fun P => Polynomial.coeff P d) h
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, if_pos hd] at h2
    exact h2
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hd), map_zero]

variable (I : Ideal (MvPolynomial (Fin n) k))

theorem zl_smul (hI : Homog I) (t : k) (v : Fin n → k) (hv : v ∈ zeroLocus k I) :
    t • v ∈ zeroLocus k I := by
  intro f hf
  rw [aeval_smul_sum]
  exact Finset.sum_eq_zero fun d _ => by rw [hv _ (hI f hf d), mul_zero]

theorem zl_zero (hI : Homog I) (h1 : I ≠ ⊤) : (0 : Fin n → k) ∈ zeroLocus k I := by
  intro f hf
  have h := hI f hf 0
  rw [homogeneousComponent_zero] at h
  by_contra hc
  apply h1
  refine Ideal.eq_top_of_isUnit_mem I h ((isUnit_iff_ne_zero.mpr ?_).map C)
  intro h0
  apply hc
  rw [← constantCoeff_eq] at h0
  simpa [aeval_zero] using h0

/-- prepend -/
noncomputable def consL (r : ℕ) : Coord I →ₗ[k] TPow I r →ₗ[k] TPow I (r + 1) :=
  (lift (R := k) (s := fun _ : Fin r => Coord I) (E := TPow I (r + 1))).toLinearMap ∘ₗ
    MultilinearMap.curryLeft (M := fun _ : Fin (r + 1) => Coord I) (tprod k)

theorem consL_tprod (r : ℕ) (a : Coord I) (x : Fin r → Coord I) :
    consL I r a (tprod k x) = tprod k (Fin.cons a x : Fin (r + 1) → Coord I) := by
  simp [consL]

/-- contract -/
noncomputable def con (r : ℕ) (φ : Coord I →ₗ[k] k) : TPow I (r + 1) →ₗ[k] TPow I r :=
  lift (LinearMap.uncurryLeft (M := fun _ : Fin (r + 1) => Coord I)
    (φ.smulRight (tprod k : MultilinearMap k (fun _ : Fin r => Coord I) _)))

theorem con_cons (r : ℕ) (φ : Coord I →ₗ[k] k) (a : Coord I) (y : TPow I r) :
    con I r φ (consL I r a y) = φ a • y := by
  have : con I r φ ∘ₗ consL I r a = φ a • LinearMap.id := by
    apply PiTensorProduct.ext
    ext x
    simp [consL_tprod, con]
  exact LinearMap.congr_fun this y

theorem hom_ext_cons {r : ℕ} {E : Type} [AddCommMonoid E] [Module k E]
    (f g : TPow I (r + 1) →ₗ[k] E) (h : ∀ a y, f (consL I r a y) = g (consL I r a y)) : f = g := by
  apply PiTensorProduct.ext
  ext x
  have := h (x 0) (tprod k (Fin.tail x))
  rw [consL_tprod, Fin.cons_self_tail] at this
  exact this

theorem coface_zero (r : ℕ) (y : TPow I r) : coface I r 0 y = consL I r 1 y := by
  have : coface I r 0 = consL I r 1 := by
    apply PiTensorProduct.ext
    ext x
    simp [consL_tprod, coface, Fin.insertNth_zero']
  rw [this]

theorem coface_succ (r : ℕ) (i : Fin (r + 1)) (a : Coord I) (y : TPow I r) :
    coface I (r + 1) i.succ (consL I r a y) = consL I (r + 1) a (coface I r i y) := by
  have : coface I (r + 1) i.succ ∘ₗ consL I r a = consL I (r + 1) a ∘ₗ coface I r i := by
    apply PiTensorProduct.ext
    ext x
    simp [consL_tprod, coface, Fin.insertNth_succ_cons]
  exact LinearMap.congr_fun this y

theorem d_cons (r : ℕ) (a : Coord I) (y : TPow I r) :
    coboundary I (r + 1) (consL I r a y) =
      consL I (r + 1) 1 (consL I r a y) - consL I (r + 1) a (coboundary I r y) := by
  refine eq_sub_of_add_eq ?_
  simp only [coboundary, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fin.sum_univ_succ, map_sum]
  refine (add_assoc _ _ _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  · simp [coface_zero]
  · intro i _
    rw [coface_succ, map_smul, Fin.val_succ, ← add_smul, pow_succ, mul_neg_one, neg_add_cancel,
      zero_smul]

theorem d_zero (y : TPow I 0) : coboundary I 0 y = consL I 0 1 y := by
  simp [coboundary, coface_zero]

theorem dd (r : ℕ) (y : TPow I r) : coboundary I (r + 1) (coboundary I r y) = 0 := by
  induction r with
  | zero => rw [d_zero, d_cons, d_zero, sub_self]
  | succ r ih =>
    have : coboundary I (r + 1 + 1) ∘ₗ coboundary I (r + 1) = 0 := by
      refine hom_ext_cons I _ _ fun a y => ?_
      rw [LinearMap.comp_apply, d_cons, map_sub, d_cons, d_cons, d_cons, ih]
      simp only [map_sub, map_zero, sub_sub_cancel, LinearMap.zero_apply]
      exact sub_eq_zero.mpr (eq_sub_of_add_eq (add_zero _))
    exact LinearMap.congr_fun this y

theorem homotopy (r : ℕ) (φ : Coord I →ₗ[k] k) (h : φ 1 = 1) (y : TPow I (r + 1)) :
    con I (r + 1) φ (coboundary I (r + 1) y) = y - coboundary I r (con I r φ y) := by
  refine eq_sub_of_add_eq ?_
  have : con I (r + 1) φ ∘ₗ coboundary I (r + 1) + coboundary I r ∘ₗ con I r φ =
      LinearMap.id := by
    refine hom_ext_cons I _ _ fun a y => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, d_cons, map_sub,
      con_cons, con_cons, con_cons, h, one_smul, map_smul, sub_add_cancel, LinearMap.id_apply]
  exact LinearMap.congr_fun this y

/-- evaluation -/
noncomputable def evA (v : zeroLocus k I) : Coord I →ₐ[k] k :=
  Ideal.Quotient.liftₐ I (aeval v.1) v.2

theorem evA_mk (v : zeroLocus k I) (f : MvPolynomial (Fin n) k) :
    evA I v (Ideal.Quotient.mk I f) = aeval v.1 f := rfl

/-- evaluation -/
noncomputable def ev (r : ℕ) (p : Fin r → zeroLocus k I) : TPow I r →ₐ[k] k :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra k (Fin r) k).compLinearMap
    (fun j => (evA I (p j)).toLinearMap)) (by simp) (by simp [Finset.prod_mul_distrib])

theorem ev_tprod (r : ℕ) (p : Fin r → zeroLocus k I) (x : Fin r → Coord I) :
    ev I r p (tprod k x) = ∏ j, evA I (p j) (x j) := by
  refine (lift.tprod (φ := (MultilinearMap.mkPiAlgebra k (Fin r) k).compLinearMap
    (fun j => (evA I (p j)).toLinearMap)) x).trans ?_
  simp

theorem ev_cons (r : ℕ) (v : zeroLocus k I) (p : Fin r → zeroLocus k I) (a : Coord I)
    (y : TPow I r) : ev I (r + 1) (Fin.cons v p) (consL I r a y) = evA I v a * ev I r p y := by
  have : (ev I (r + 1) (Fin.cons v p)).toLinearMap ∘ₗ consL I r a =
      evA I v a • (ev I r p).toLinearMap := by
    apply PiTensorProduct.ext
    ext x
    simp [consL_tprod, ev_tprod, Fin.prod_univ_succ]
  exact LinearMap.congr_fun this y

theorem ev_coadd (r : ℕ) (p : Fin r → zeroLocus k I) (f : MvPolynomial (Fin n) k) :
    ev I r p (coadd I r f) = aeval (∑ j, (p j).1) f := by
  have : (ev I r p).comp (coadd I r) = aeval (∑ j, (p j).1) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, coadd, aeval_X, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [singleAlgHom_apply, ev_tprod, Finset.prod_eq_single j]
    · simp [evA_mk]
    · intro b _ hb
      simp [Pi.mulSingle_eq_of_ne hb]
    · simp
  exact DFunLike.congr_fun this f

theorem evA_sep [IsAlgClosed k] (hI : I.IsRadical) (a : Coord I) (h : ∀ v, evA I v a = 0) :
    a = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem, ← hI.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
  intro v hv
  exact h ⟨v, hv⟩

theorem decomp {ι : Type} (b : Module.Basis ι k (Coord I)) (r : ℕ) (t : TPow I (r + 1)) :
    ∃ y : ι →₀ TPow I r, t = y.sum fun i z => consL I r (b i) z := by
  let F : (ι →₀ TPow I r) →ₗ[k] TPow I (r + 1) := Finsupp.lsum k fun i => consL I r (b i)
  suffices h : LinearMap.range F = ⊤ by
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp h t
    exact ⟨y, hy.symm⟩
  have key : ∀ a y, consL I r a y ∈ LinearMap.range F := by
    intro a y
    rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ ⟨Finsupp.single i y, by simp [F]⟩
  rw [eq_top_iff]
  rintro t -
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have := key (x 0) (tprod k (Fin.tail x))
    rw [consL_tprod, Fin.cons_self_tail] at this
    exact Submodule.smul_mem _ _ this
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem ev_sep [IsAlgClosed k] (hI : I.IsRadical) (r : ℕ) (t : TPow I r)
    (h : ∀ p, ev I r p t = 0) : t = 0 := by
  induction r with
  | zero =>
    have h2 : t = ev I 0 Fin.elim0 t • tprod k (1 : Fin 0 → Coord I) := by
      have : LinearMap.id = (ev I 0 Fin.elim0).toLinearMap.smulRight
          (tprod k (1 : Fin 0 → Coord I)) := by
        apply PiTensorProduct.ext
        ext x
        simp [ev_tprod, Subsingleton.elim x 1]
      exact LinearMap.congr_fun this t
    rw [h2, h, zero_smul]
  | succ r ih =>
    let b := Module.Basis.ofVectorSpace k (Coord I)
    obtain ⟨y, rfl⟩ := decomp I b r t
    have hy : y = 0 := by
      ext1 i
      apply ih
      intro p
      have h0 : ∑ i ∈ y.support, ev I r p (y i) • b i = 0 := by
        apply evA_sep I hI
        intro v
        have := h (Fin.cons v p)
        rw [Finsupp.sum, map_sum] at this
        rw [map_sum, ← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ev_cons, map_smul, smul_eq_mul, mul_comm]
      by_cases hi : i ∈ y.support
      · exact linearIndependent_iff'.mp b.linearIndependent _ _ h0 i hi
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
    simp [hy]

theorem ker_eq [IsAlgClosed k] (hI : I.IsRadical) (r : ℕ) :
    RingHom.ker (coadd I r) = vanishingIdeal k (secantCone I r) := by
  ext f
  rw [RingHom.mem_ker]
  constructor
  · rintro hf v ⟨p, hp, rfl⟩
    have := ev_coadd I r (fun j => ⟨p j, hp j⟩) f
    rw [hf, map_zero] at this
    exact this.symm
  · intro hf
    apply ev_sep I hI
    intro p
    rw [ev_coadd]
    exact hf _ ⟨fun j => (p j).1, fun j => (p j).2, rfl⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_410598 in
theorem OMA.solution : type_of% @OMA.S_mo_410598.main := by
  intro k _ _ n I hrad hhom htop
  have hsub : ∀ r, secantCone I r ⊆ secantCone I (r + 1) := by
    rintro r v ⟨p, hp, rfl⟩
    refine ⟨Fin.cons 0 p, fun j => ?_, by simp [Fin.sum_univ_succ]⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [Fin.cons_zero] using zl_zero I hhom htop
    · simpa only [Fin.cons_succ] using hp j
  have : Nontrivial (Coord I) := Ideal.Quotient.nontrivial_iff.mpr htop
  obtain ⟨φ, hφ⟩ : ∃ φ : Coord I →ₗ[k] k, φ 1 = 1 :=
    Module.Projective.exists_dual_eq_one k one_ne_zero
  refine ⟨ker_eq I hrad, fun r => ?_, fun r => ⟨hsub r, ?_⟩, ?_, fun r y => ⟨fun h => ?_, ?_⟩⟩
  · rw [ker_eq I hrad]
    have : Infinite k := inferInstance
    apply homog_van
    rintro t v ⟨p, hp, rfl⟩
    exact ⟨fun j => t • p j, fun j => zl_smul I hhom t _ (hp j), Finset.smul_sum⟩
  · rw [ker_eq I hrad, ker_eq I hrad]
    exact MvPolynomial.vanishingIdeal_anti_mono (hsub r)
  · apply Function.LeftInverse.injective (g := con I 0 φ)
    intro y
    rw [d_zero, con_cons, hφ, one_smul]
  · have := homotopy I r φ hφ y
    rw [h, map_zero] at this
    exact ⟨_, (sub_eq_zero.mp this.symm).symm⟩
  · rintro ⟨x, rfl⟩
    exact dd I r x
