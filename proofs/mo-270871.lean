import OMAStatements.S_mo_270871
import Mathlib
open MvPolynomial
namespace OMA_Helpers

lemma alg_const {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B] (x : B)
    (h : ¬ Transcendental ℂ x) : ∃ c : ℂ, algebraMap ℂ B c = x := by
  have h1 : IsIntegral ℂ x := (not_not.mp h : IsAlgebraic ℂ x).isIntegral
  exact minpoly.mem_range_of_degree_eq_one ℂ x
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible h1))

lemma taylor {n : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
    (F G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (e : Fin n → B) (he : ∀ i j, e i * e j = 0)
    (hG : ∀ i, G (X i) = F (X i) + e i) (p : MvPolynomial (Fin n) ℂ) :
    G p = F p + ∑ i, F (pderiv i p) * e i := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 := G.commutes a
    have h2 := F.commutes a
    simp only [MvPolynomial.algebraMap_eq] at h1 h2
    simp [h1, h2]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have h0 : (∑ i, F (pderiv i p) * e i) * e j = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc, he, mul_zero]
    have h1 : ∑ i, F (pderiv i (p * X j)) * e i
        = F p * e j + F (X j) * ∑ i, F (pderiv i p) * e i := by
      have : ∀ i, F (pderiv i (p * X j)) * e i
          = (if i = j then F p * e j else 0) + F (X j) * (F (pderiv i p) * e i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp [Derivation.leibniz]
          ring
        · simp [Derivation.leibniz, pderiv_X_of_ne (Ne.symm hij), hij]
          ring
      simp only [this, Finset.sum_add_distrib, Finset.mul_sum]
      simp
    rw [map_mul, map_mul, h1, hG, hp]
    linear_combination h0

lemma nilp {B : Type*} [CommRing B] (I : Ideal B) (h : ∀ a ∈ I, ∀ b ∈ I, a * b = 0) :
    IsNilpotent I := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
  exact fun a ha b hb => Ideal.mem_bot.mpr (h a ha b hb)

lemma lift_sec {L : Type*} [Field L] [Algebra ℂ L] [Algebra.EssFiniteType ℂ L] (x : L)
    (hx : Transcendental ℂ x) {B : Type*} [CommRing B] [Algebra ℂ B] (g : B →ₐ[ℂ] L)
    (hg : Function.Surjective g) (hk : ∀ a b, g a = 0 → g b = 0 → a * b = 0)
    (y : B) (hy : g y = x) : ∃ s : L →ₐ[ℂ] B, (∀ z, g (s z) = z) ∧ s x = y := by
  letI a1 : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Polynomial ℂ) L :=
    IsScalarTower.of_algebraMap_eq fun c => ((Polynomial.aeval x).commutes c).symm
  letI a2 : Algebra (Polynomial ℂ) B := (Polynomial.aeval y).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Polynomial ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun c => ((Polynomial.aeval y).commutes c).symm
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  haveI : FaithfulSMul (Polynomial ℂ) L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  letI a3 : Algebra (FractionRing (Polynomial ℂ)) L := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower ℂ (FractionRing (Polynomial ℂ)) L := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) L,
      IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (FractionRing (Polynomial ℂ)),
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) (FractionRing (Polynomial ℂ)) L]
  haveI : Algebra.EssFiniteType (FractionRing (Polynomial ℂ)) L := .of_comp ℂ _ _
  haveI : Algebra.FormallySmooth (FractionRing (Polynomial ℂ)) L := .of_perfectField
  haveI : Algebra.FormallySmooth (Polynomial ℂ) (FractionRing (Polynomial ℂ)) :=
    .of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallySmooth (Polynomial ℂ) L := .comp _ (FractionRing (Polynomial ℂ)) _
  let g' : B →ₐ[Polynomial ℂ] L :=
    { g with
      commutes' := fun p => by
        change g (Polynomial.aeval y p) = Polynomial.aeval x p
        rw [← Polynomial.aeval_algHom_apply, hy] }
  have hk' : IsNilpotent (RingHom.ker (g' : B →+* L)) :=
    nilp _ fun a ha b hb => hk a b ha hb
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (Polynomial ℂ) L) g' hg hk'
  refine ⟨s.restrictScalars ℂ, fun z =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (Polynomial ℂ) L) g' hg hk' z, ?_⟩
  have := s.commutes Polynomial.X
  change s (Polynomial.aeval x Polynomial.X) = Polynomial.aeval y Polynomial.X at this
  simpa using this

lemma not_transc {n : ℕ} {L : Type*} [Field L] [Algebra ℂ L] [Algebra.EssFiniteType ℂ L]
    (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] L) (f : MvPolynomial (Fin n) ℂ)
    (h : ∀ i, φ (pderiv i f) = 0) : ¬ Transcendental ℂ (φ f) := by
  intro hx
  obtain ⟨s, hs, hsx⟩ := lift_sec (φ f) hx (TrivSqZeroExt.fstHom ℂ L L)
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩)
    (fun a b ha hb => by
      have ha' : a.fst = 0 := ha
      have hb' : b.fst = 0 := hb
      ext <;> simp [ha', hb'])
    (TrivSqZeroExt.inl (φ f) + TrivSqZeroExt.inr 1) (by simp)
  have hs' : ∀ z, (s z).fst = z := hs
  have h1 := taylor ((TrivSqZeroExt.inlAlgHom ℂ L L).comp φ) (s.comp φ)
    (fun i => TrivSqZeroExt.inr (s (φ (X i))).snd) (fun i j => by simp)
    (fun i => by ext <;> simp [hs']) f
  simp only [AlgHom.comp_apply, hsx, h, map_zero, zero_mul,
    Finset.sum_const_zero, add_zero] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

lemma crit {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (P : Ideal (MvPolynomial (Fin n) ℂ))
    [P.IsPrime] (h : ∀ i, pderiv i f ∈ P) : ∃ c : ℂ, f - C c ∈ P := by
  let L := FractionRing (MvPolynomial (Fin n) ℂ ⧸ P)
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] L :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ P) L).comp (Ideal.Quotient.mkₐ ℂ P)
  have hφ : ∀ p, φ p = 0 ↔ p ∈ P := by
    intro p
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff (algebraMap (MvPolynomial (Fin n) ℂ ⧸ P) L)
      (IsFractionRing.injective _ _)
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n) ℂ ⧸ P) L :=
    .of_isLocalization _ (nonZeroDivisors _)
  haveI : Algebra.EssFiniteType ℂ L := .comp ℂ (MvPolynomial (Fin n) ℂ ⧸ P) L
  obtain ⟨c, hc⟩ := alg_const _ (not_transc φ f fun i => (hφ _).mpr (h i))
  refine ⟨c, (hφ _).mp ?_⟩
  rw [map_sub, ← hc, ← φ.commutes c, MvPolynomial.algebraMap_eq, sub_self]

lemma smooth_of_unit {n : ℕ} (g : MvPolynomial (Fin n) ℂ)
    (h : Ideal.span {g} ⊔ Ideal.span (Set.range fun i => pderiv i g) = ⊤) :
    Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {g}) := by
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈
      Ideal.span {g} ⊔ Ideal.span (Set.range fun i => pderiv i g) := h ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨b, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hv
  haveI : Algebra.FormallySmooth ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {g}) := by
    refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI q => ?_
    have hsq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := fun x hx y hy => by
      have := Ideal.mul_mem_mul hx hy
      rwa [← pow_two, hI, Ideal.mem_bot] at this
    obtain ⟨F, hF⟩ := Algebra.FormallySmooth.comp_surjective ℂ (MvPolynomial (Fin n) ℂ) I hI
      (q.comp (Ideal.Quotient.mkₐ ℂ _))
    have hF' : ∀ p, Ideal.Quotient.mk I (F p) = q (Ideal.Quotient.mk _ p) :=
      fun p => AlgHom.congr_fun hF p
    have hg : F g ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hF',
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g), map_zero]
    let e : Fin n → B := fun i => - F (b i) * F g
    have he : ∀ i, e i ∈ I := fun i => I.mul_mem_left _ hg
    let G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B := aeval fun i => F (X i) + e i
    have hG := taylor F G e (fun i j => hsq _ (he i) _ (he j)) (fun i => by simp [G])
    have hGg : G g = 0 := by
      rw [hG]
      have h2 := congrArg F huv
      simp only [map_add, map_mul, map_sum, map_one] at h2
      have h3 : ∑ i, F (pderiv i g) * e i = - (∑ i, F (b i) * F (pderiv i g)) * F g := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp only [e]; ring
      rw [h3]
      linear_combination (-F g) * h2 + F a * hsq _ hg _ hg
    refine ⟨Ideal.Quotient.liftₐ _ G fun p hp => ?_, ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [map_mul, hGg, mul_zero]
    · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
      change Ideal.Quotient.mk I (G (X i)) = q (Ideal.Quotient.mk _ (X i))
      rw [← hF']
      simp only [G, aeval_X, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (he i), add_zero]
  haveI : Algebra.FinitePresentation ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {g}) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

lemma fin_bad {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    {t : ℂ | ¬ Algebra.Smooth ℂ (OMA.S_mo_270871.Fibre f t)}.Finite := by
  classical
  let J : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range fun i => pderiv i f)
  have hc : ∀ P : Ideal (MvPolynomial (Fin n) ℂ), ∃ c : ℂ, P ∈ J.minimalPrimes → f - C c ∈ P := by
    intro P
    by_cases hP : P ∈ J.minimalPrimes
    · haveI : P.IsPrime := hP.1.1
      obtain ⟨c, hc⟩ := crit f P fun i => hP.1.2 (Ideal.subset_span ⟨i, rfl⟩)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose c hc using hc
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).image c).subset ?_
  intro t ht
  by_contra hcon
  apply ht
  refine smooth_of_unit _ ?_
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hJ : J ≤ M := by
    refine le_trans ?_ (le_sup_right.trans hle)
    simp [J]
  haveI := hM.isPrime
  obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le hJ
  have h1 : f - C (c P) ∈ M := hPM (hc P hP)
  have h2 : f - C t ∈ M := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have h3 : (C (t - c P) : MvPolynomial (Fin n) ℂ) ∈ M := by
    have := M.sub_mem h1 h2
    rw [map_sub]
    convert this using 1
    ring
  by_cases h0 : t - c P = 0
  · exact hcon ⟨P, hP, (sub_eq_zero.mp h0).symm⟩
  · exact hM.ne_top (M.eq_top_of_isUnit_mem h3 ((IsUnit.mk0 _ h0).map C))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_270871.main := by
  intro n f hf
  refine ⟨?_, OMA_Helpers.fin_bad f, ?_⟩
  · have ht : Transcendental ℂ f := by
      by_contra h
      obtain ⟨c, hc⟩ := OMA_Helpers.alg_const f h
      exact hf c hc.symm
    letI : Algebra (Polynomial ℂ) (MvPolynomial (Fin n) ℂ) :=
      (Polynomial.aeval f : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.toAlgebra
    have hinj : Function.Injective (algebraMap (Polynomial ℂ) (MvPolynomial (Fin n) ℂ)) :=
      transcendental_iff_injective.mp ht
    haveI : FaithfulSMul (Polynomial ℂ) (MvPolynomial (Fin n) ℂ) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    haveI : Module.IsTorsionFree (Polynomial ℂ) (MvPolynomial (Fin n) ℂ) := inferInstance
    change Module.Flat (Polynomial ℂ) (MvPolynomial (Fin n) ℂ)
    infer_instance
  · have hfin := (OMA_Helpers.fin_bad f).subset
      (Set.diff_subset (t := ({0} : Set ℂ)))
    have hopen := hfin.isClosed.isOpen_compl
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
    refine ⟨ε, hε, fun t ht0 ht => ?_⟩
    by_contra hbad
    exact hb (by simpa using ht) ⟨hbad, ht0⟩
