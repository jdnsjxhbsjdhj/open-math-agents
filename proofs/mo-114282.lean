import OMAStatements.S_mo_114282
import Mathlib
open CategoryTheory
namespace OMA_Helpers

theorem descend {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (g : M →ₗ[R] P) (h : ∀ m, f m = 0 → g m = 0) : ∃ k : N →ₗ[R] P, ∀ m, k (f m) = g m := by
  refine ⟨((LinearMap.ker f).liftQ g (fun m hm => h m hm)).comp
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap, fun m => ?_⟩
  have : (f.quotKerEquivOfSurjective hf).symm (f m) = Submodule.Quotient.mk m := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  exact Submodule.liftQ_apply _ _ _

abbrev PD (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  HasProjectiveDimensionLT (ModuleCat.of R M) n

theorem pd_one {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] :
    PD R M 1 ↔ Module.Projective R M := by
  rw [PD, ← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective]

theorem pd_succ {R M F : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup F]
    [Module R F] [Module.Projective R F] (f : F →ₗ[R] M) (hf : Function.Surjective f) (n : ℕ) :
    PD R M (n + 2) ↔ PD R (LinearMap.ker f) (n + 1) :=
  (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff n
    ((IsProjective.iff_projective F).1 inferInstance)

theorem pd_retract {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (i : N →ₗ[R] M) (r : M →ₗ[R] N) (h : ∀ x, r (i x) = x) (n : ℕ)
    (hM : PD R M n) : PD R N n := by
  have : Retract (ModuleCat.of R N) (ModuleCat.of R M) :=
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, by ext x; exact h x⟩
  exact this.hasProjectiveDimensionLT n

theorem pd_change {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (hs : Function.Surjective (algebraMap R S)) (x : R)
    (hx : ∀ r, algebraMap R S r = 0 ↔ ∃ r', r = x * r')
    (hreg : ∀ r, x * r = 0 → r = 0) (n : ℕ) :
    ∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
      [IsScalarTower R S N] (f : M →ₗ[R] N), Function.Surjective f →
      (∀ m, f m = 0 ↔ ∃ m', m = x • m') → (∀ m : M, x • m = 0 → m = 0) →
      PD R M (n + 1) → PD S N (n + 1) := by
  have hx0 : algebraMap R S x = 0 := (hx x).2 ⟨1, by simp⟩
  induction n with
  | zero =>
    intro M N _ _ _ _ _ _ f hf hk hM h
    rw [zero_add, pd_one] at h ⊢
    let p : (N →₀ S) →ₗ[S] N := Finsupp.linearCombination S id
    have hp : Function.Surjective p := fun y => ⟨Finsupp.single y 1, by simp [p]⟩
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (p.restrictScalars R) f hp
    obtain ⟨k, hk'⟩ := descend f hf g (by
      intro m hm
      obtain ⟨m', rfl⟩ := (hk m).1 hm
      rw [map_smul, ← algebraMap_smul S x, hx0, zero_smul])
    refine Module.Projective.of_split (k.extendScalarsOfSurjective hs) p ?_
    ext y
    obtain ⟨m, rfl⟩ := hf y
    have := LinearMap.congr_fun hg m
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change p (k (f m)) = f m
    rw [hk']; exact this
  | succ n ih =>
    intro M N _ _ _ _ _ _ f hf hk hM h
    let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    have hπ : Function.Surjective π := fun y => ⟨Finsupp.single y 1, by simp [π]⟩
    let ρ : (M →₀ S) →ₗ[S] N := Finsupp.linearCombination S f
    have hρ : Function.Surjective ρ := fun y => by
      obtain ⟨m, rfl⟩ := hf y
      exact ⟨Finsupp.single m 1, by simp [ρ]⟩
    let q : (M →₀ R) →ₗ[R] (M →₀ S) := Finsupp.mapRange.linearMap (Algebra.linearMap R S)
    have hq : Function.Surjective q := Finsupp.mapRange_surjective _ (by simp) hs
    have hc : ∀ u, ρ (q u) = f (π u) := by
      intro u
      have : (ρ.restrictScalars R).comp q = f.comp π := by
        ext m; simp [ρ, q, π]
      exact LinearMap.congr_fun this u
    have hqk : ∀ u, q u = 0 → ∃ u', u = x • u' := by
      intro u hu
      have h1 : ∀ m, ∃ r', u m = x * r' := fun m => (hx _).1 (by
        have := DFunLike.congr_fun hu m
        simpa [q] using this)
      choose c hc using h1
      refine ⟨Finsupp.onFinset u.support c (fun m hm => ?_), ?_⟩
      · rw [Finsupp.mem_support_iff]
        intro h0
        exact hm (hreg _ (by rw [← hc, h0]))
      · ext m; simp [hc]
    rw [pd_succ π hπ] at h
    rw [pd_succ ρ hρ]
    let κ : LinearMap.ker π →ₗ[R] LinearMap.ker ρ :=
      LinearMap.codRestrict ((LinearMap.ker ρ).restrictScalars R) (q.comp (LinearMap.ker π).subtype)
        (fun u => by
          change ρ (q u) = 0
          rw [hc, u.2, map_zero])
    have hκ : ∀ u, ((κ u : LinearMap.ker ρ) : M →₀ S) = q u := fun u => rfl
    have hF : ∀ u : M →₀ R, x • u = 0 → u = 0 := by
      intro u hu
      ext m
      exact hreg _ (by simpa using DFunLike.congr_fun hu m)
    refine ih (LinearMap.ker π) (LinearMap.ker ρ) κ ?_ ?_ ?_ h
    · rintro ⟨g, hg⟩
      obtain ⟨u, rfl⟩ := hq g
      have h2 : f (π u) = 0 := by rw [← hc]; exact hg
      obtain ⟨m', hm'⟩ := (hk _).1 h2
      obtain ⟨u', rfl⟩ := hπ m'
      refine ⟨⟨u - x • u', ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, map_smul, hm', sub_self]
      · apply Subtype.ext
        rw [hκ]
        change q (u - x • u') = q u
        rw [map_sub, map_smul, ← algebraMap_smul S x (q u'), hx0, zero_smul, sub_zero]
    · intro m
      constructor
      · intro h0
        obtain ⟨u, hu⟩ := hqk m (by rw [← hκ, h0]; rfl)
        have : π u = 0 := hM _ (by rw [← map_smul, ← hu]; exact m.2)
        exact ⟨⟨u, this⟩, Subtype.ext hu⟩
      · rintro ⟨m', rfl⟩
        rw [map_smul, ← algebraMap_smul S x (κ m'), hx0, zero_smul]
    · intro m hm
      exact Subtype.ext (hF _ (congrArg Subtype.val hm))

open IsLocalRing TensorProduct in
theorem depth_zero {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (t : R)
    (ht : t ≠ 0) (hm : ∀ r ∈ maximalIdeal R, t * r = 0) (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      PD R M (n + 1) → Module.Projective R M := by
  induction n with
  | zero => intro M _ _ _ h; exact pd_one.1 h
  | succ n ih =>
    intro M _ _ _ h
    let b := Module.finBasis (ResidueField R) (ResidueField R ⊗[R] M)
    have hsurj := TensorProduct.mk_surjective R M (ResidueField R) Ideal.Quotient.mk_surjective
    choose v hv using fun i => hsurj (b i)
    have hsp := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
    let f := Fintype.linearCombination R v
    have hf : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hsp]
    rw [pd_succ f hf] at h
    have hP := ih _ h
    have hFr : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
    have hk : ∀ u : LinearMap.ker f, t • u = 0 := by
      intro u
      apply Subtype.ext
      funext i
      change t * u.1 i = 0
      apply hm
      have h1 : ∑ i, u.1 i • v i = 0 := u.2
      have h2 : ∑ i, residue R (u.1 i) • b i = 0 := by
        have := congrArg (TensorProduct.mk R (ResidueField R) M 1) h1
        rw [map_sum, map_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hv, ← algebraMap_smul (ResidueField R) (u.1 i) (b i)]
        rfl
      exact (residue_eq_zero_iff _).1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ h2 i)
    have hsub : Subsingleton (LinearMap.ker f) := by
      by_contra hn
      rw [not_subsingleton_iff_nontrivial] at hn
      have : t ∈ Module.annihilator R (LinearMap.ker f) := Module.mem_annihilator.2 hk
      rw [Module.annihilator_eq_bot.mpr inferInstance] at this
      exact ht this
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]; exact hsub
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hf⟩)

theorem loc_step {A : Type} [CommRing A] [IsNoetherianRing A] (I P : Ideal A) [P.IsPrime]
    (t : A) (hP : ∀ a, a ∈ P ↔ t * a = 0) (hIP : I ≤ P) (k : ℕ) (h : PD A (A ⧸ I) (k + 1))
    (x : A) (hx : x ∈ I) : ∃ s, s ∉ P ∧ s * x = 0 := by
  let R := Localization.AtPrime P
  let L := (ModuleCat.of A (A ⧸ I)).localizedModule P.primeCompl
  let g := (ModuleCat.of A (A ⧸ I)).localizedModuleMkLinearMap P.primeCompl
  have hg : IsLocalizedModule P.primeCompl g := ModuleCat.localizedModule_isLocalizedModule _ _
  have h1 : PD R L (k + 1) :=
    ModuleCat.localizedModule_hasProjectiveDimensionLE k P.primeCompl (ModuleCat.of A (A ⧸ I))
  have hN : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have hfin : Module.Finite R L := Module.Finite.of_isLocalizedModule P.primeCompl g
  have h2 : Module.Projective R L := by
    refine depth_zero (algebraMap A R t) ?_ ?_ k L h1
    · intro h0
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl R t).1 h0
      exact s.2 ((hP _).2 (by rw [mul_comm]; exact hs))
    · intro r hr
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl r
      have ha : a ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff R P a s).1 hr
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, (hP a).1 ha, IsLocalization.mk'_zero]
  have h3 : Module.Free R L := Module.free_of_flat_of_isLocalRing
  have h4 : Nontrivial L := by
    refine ⟨g (Ideal.Quotient.mk I 1), 0, fun h0 => ?_⟩
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff P.primeCompl g).1 h0
    refine s.2 (hIP ?_)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hs]
    change _ = Ideal.Quotient.mk I (s * 1)
    rw [mul_one]
  have h5 : algebraMap A R x ∈ Module.annihilator R L := by
    rw [Module.mem_annihilator]
    intro l
    obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj P.primeCompl g l
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [algebraMap_smul]
    apply IsLocalizedModule.smul_injective g s
    change s • (x • l) = s • 0
    rw [smul_comm, hs, smul_zero, ← map_smul]
    have : x • Ideal.Quotient.mk I a = 0 := by
      change Ideal.Quotient.mk I (x * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right _ hx)
    rw [this, map_zero]
  rw [Module.annihilator_eq_bot.mpr inferInstance] at h5
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl R x).1 h5
  exact ⟨s, s.2, hs⟩

open IsLocalRing

theorem swap {A : Type} [CommRing A] [IsLocalRing A] (I : Ideal A) (n : ℕ)
    (x : Fin (n + 1) → A) (hsp : Ideal.span (Set.range x) = I)
    (hind : ∀ c : Fin (n + 1) → A, ∑ i, c i * x i ∈ I ^ 2 → ∀ i, c i ∈ I)
    (y : A) (hy : y ∈ I) (hym : y ∉ maximalIdeal A * I) :
    ∃ x' : Fin n → A, (∀ i, x' i ∈ I) ∧ (∀ z ∈ I, ∃ a, ∃ b : Fin n → A, z = a * y + ∑ i, b i * x' i) ∧
      ∀ a, ∀ b : Fin n → A, a * y + ∑ i, b i * x' i ∈ I ^ 2 → a ∈ I ∧ ∀ i, b i ∈ I := by
  have hxI : ∀ i, x i ∈ I := fun i => hsp ▸ Ideal.subset_span ⟨i, rfl⟩
  have hmem : ∀ z ∈ I, ∃ c : Fin (n + 1) → A, ∑ i, c i * x i = z := fun z hz =>
    Ideal.mem_span_range_iff_exists_fun.1 (hsp.symm ▸ hz)
  obtain ⟨c, hc⟩ := hmem y hy
  have : ∃ j, IsUnit (c j) := by
    by_contra! hn
    apply hym
    rw [← hc]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ((mem_maximalIdeal _).2 (hn i)) (hxI i)
  obtain ⟨j, hj⟩ := this
  obtain ⟨u, hu⟩ := hj.exists_left_inv
  rw [Fin.sum_univ_succAbove _ j] at hc
  refine ⟨fun i => x (j.succAbove i), fun i => hxI _, fun z hz => ?_, fun a b hab => ?_⟩
  · obtain ⟨d, hd⟩ := hmem z hz
    rw [Fin.sum_univ_succAbove _ j] at hd
    refine ⟨d j * u, fun i => d (j.succAbove i) - d j * u * c (j.succAbove i), ?_⟩
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← hd, ← hc]
    linear_combination (- d j * x j) * hu
  · have h1 := hind (fun i => a * c i + (j.insertNth 0 b : Fin (n + 1) → A) i) (by
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      convert hab using 1
      rw [← hc]; ring)
    have ha : a ∈ I := by
      have := I.mul_mem_right u (h1 j)
      simp only [Fin.insertNth_apply_same, add_zero] at this
      rwa [mul_assoc, mul_comm (c j), hu, mul_one] at this
    refine ⟨ha, fun i => ?_⟩
    have := h1 (j.succAbove i)
    simp only [Fin.insertNth_apply_succAbove] at this
    exact (I.add_mem_iff_right (I.mul_mem_right _ ha)).1 this

theorem exists_reg {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A)
    (hI : I ≠ ⊤) (k : ℕ) (h : PD A (A ⧸ I) (k + 1)) (n : ℕ)
    (x : Fin (n + 1) → A) (hsp : Ideal.span (Set.range x) = I)
    (hind : ∀ c : Fin (n + 1) → A, ∑ i, c i * x i ∈ I ^ 2 → ∀ i, c i ∈ I) :
    ∃ y ∈ I, y ∉ maximalIdeal A * I ∧ ∀ r, y * r = 0 → r = 0 := by
  classical
  have hxI : ∀ i, x i ∈ I := fun i => hsp ▸ Ideal.subset_span ⟨i, rfl⟩
  have key : ∀ s, s * x 0 ∈ I ^ 2 → s ∈ I := by
    intro s hs
    have := hind (Pi.single 0 s) (by
      rw [Finset.sum_eq_single 0]
      · simpa using hs
      · intro b _ hb; simp [hb]
      · simp) 0
    simpa using this
  by_contra! hcon
  have hsub : (I : Set A) ⊆ ⋃ J ∈ insert (maximalIdeal A * I) (associatedPrimes A A),
      ((id J : Ideal A) : Set A) := by
    intro y hy
    by_cases hym : y ∈ maximalIdeal A * I
    · exact Set.mem_biUnion (Set.mem_insert _ _) hym
    · obtain ⟨r, hr, hr0⟩ := hcon y hy hym
      have : y ∈ ⋃ p ∈ associatedPrimes A A, (p : Set A) := by
        rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
        intro h'
        exact hr0 ((mem_nonZeroDivisors_iff.1 h').1 r hr)
      obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 this
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hyp
  obtain ⟨J, hJ, hIJ⟩ := (I.subset_union_prime_finite
    ((associatedPrimes.finite A A).insert (maximalIdeal A * I)) (f := id)
    (maximalIdeal A * I) (maximalIdeal A * I) (fun p hp h1 _ => by
      rcases hp with hp | hp
      · exact absurd hp h1
      · exact hp.isPrime)).1 hsub
  rcases hJ with rfl | hJ
  · have hb : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) I
      (IsNoetherian.noetherian I) hIJ (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
    have h0 : x 0 = 0 := by
      have h00 := hxI 0
      rw [hb] at h00
      exact h00
    exact hI ((Ideal.eq_top_iff_one I).2 (key 1 (by rw [h0]; simp)))
  · have hJ' := hJ
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hJ'
    obtain ⟨hpr, t, ht⟩ := hJ'
    obtain ⟨s, hs, hs0⟩ := loc_step I J t (fun a => by
      rw [ht, Submodule.mem_colon_singleton]; simp [mul_comm]) hIJ k h (x 0) (hxI 0)
    exact hs (hIJ (key s (by rw [hs0]; exact zero_mem _)))

theorem pd_step {A : Type} [CommRing A] (I : Ideal A) (y : A) (hy : y ∈ I)
    (hreg : ∀ r, y * r = 0 → r = 0) (n : ℕ) (x' : Fin n → A) (hx' : ∀ i, x' i ∈ I)
    (hgen : ∀ z ∈ I, ∃ a, ∃ b : Fin n → A, z = a * y + ∑ i, b i * x' i)
    (hind : ∀ a, ∀ b : Fin n → A, a * y + ∑ i, b i * x' i ∈ I ^ 2 → a ∈ I ∧ ∀ i, b i ∈ I)
    (k : ℕ) (h : PD A (A ⧸ I) (k + 1)) :
    PD (A ⧸ Ideal.span {y})
      ((A ⧸ Ideal.span {y}) ⧸ I.map (Ideal.Quotient.mk (Ideal.span {y}))) (k + 1) := by
  let S := A ⧸ Ideal.span {y}
  let J : Ideal S := I.map (Ideal.Quotient.mk (Ideal.span {y}))
  have h1 : PD A (A ⧸ I) (k + 2) := hasProjectiveDimensionLT_of_ge _ (k + 1) (k + 2) (by omega)
  rw [pd_succ I.mkQ I.mkQ_surjective] at h1
  have h2 : PD A I (k + 1) := by
    have e : LinearMap.ker I.mkQ ≃ₗ[A] I := LinearEquiv.ofEq _ _ I.ker_mkQ
    exact pd_retract e.symm.toLinearMap e.toLinearMap (fun x => by simp) _ h1
  let Y : I := ⟨y, hy⟩
  let q : I →ₗ[A] QuotSMulTop y I := Submodule.mkQ _
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hq0 : ∀ m, q m = 0 ↔ ∃ m', m = y • m' := by
    intro m
    change Submodule.Quotient.mk m = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp [eq_comm]
  have hs : Function.Surjective (algebraMap A S) := Ideal.Quotient.mk_surjective
  have h3 : PD S (QuotSMulTop y I) (k + 1) := by
    refine pd_change hs y ?_ hreg k I (QuotSMulTop y I) q hq hq0 ?_ h2
    · intro r
      change Ideal.Quotient.mk _ r = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rfl
    · intro m hm
      exact Subtype.ext (hreg _ (congrArg Subtype.val hm))
  let L : (A × (Fin n → A)) →ₗ[A] I := LinearMap.coprod (LinearMap.toSpanSingleton A I Y)
    (Fintype.linearCombination A (fun i => (⟨x' i, hx' i⟩ : I)))
  have hLv : ∀ a b, ((L (a, b) : I) : A) = a * y + ∑ i, b i * x' i := by
    intro a b; simp [L, Y, Fintype.linearCombination_apply]
  have hL : Function.Surjective L := by
    rintro ⟨z, hz⟩
    obtain ⟨a, b, hab⟩ := hgen z hz
    exact ⟨(a, b), Subtype.ext (by rw [hLv]; exact hab.symm)⟩
  have hIJ : ∀ a ∈ I, algebraMap A (S ⧸ J) a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  obtain ⟨φ, hφ⟩ := descend L hL
    ((Algebra.linearMap A (S ⧸ J)).comp (LinearMap.fst A A (Fin n → A))) (by
      rintro ⟨a, b⟩ hab
      refine hIJ a (hind a b ?_).1
      rw [← hLv, hab]; exact zero_mem _)
  have hφ1 : φ Y = 1 := by
    have : L (1, 0) = Y := Subtype.ext (by rw [hLv]; simp [Y])
    rw [← this, hφ]; simp
  obtain ⟨ψ, hψ⟩ := descend q hq φ (by
    intro m hm
    obtain ⟨m', rfl⟩ := (hq0 m).1 hm
    rw [map_smul, ← algebraMap_smul (S ⧸ J) y, hIJ y hy, zero_smul])
  let i : (S ⧸ J) →ₗ[S] QuotSMulTop y I :=
    Submodule.liftQ J (LinearMap.toSpanSingleton S (QuotSMulTop y I) (q Y)) (by
      intro s hs'
      obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hs'
      change algebraMap A S z • q Y = 0
      rw [algebraMap_smul, ← map_smul]
      exact (hq0 _).2 ⟨⟨z, hz⟩, Subtype.ext (mul_comm _ _)⟩)
  refine pd_retract i (ψ.extendScalarsOfSurjective hs) ?_ _ h3
  intro s
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨a, rfl⟩ := hs s
  change ψ (algebraMap A S a • q Y) = _
  rw [algebraMap_smul, map_smul, hψ, hφ1, Algebra.smul_def, mul_one]
  rfl

theorem induct (n : ℕ) : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A), I ≠ ⊤ → ∀ k, PD A (A ⧸ I) (k + 1) → ∀ x : Fin n → A,
    Ideal.span (Set.range x) = I →
    (∀ c : Fin n → A, ∑ i, c i * x i ∈ I ^ 2 → ∀ i, c i ∈ I) →
    ∃ rs : List A, RingTheory.Sequence.IsRegular A rs ∧ Ideal.ofList rs = I ∧ rs.length = n := by
  induction n with
  | zero =>
    intro A _ _ _ I hI k h x hsp hind
    refine ⟨[], ⟨RingTheory.Sequence.IsWeaklyRegular.nil A A, by simp⟩, ?_, rfl⟩
    rw [← hsp]; simp
  | succ n ih =>
    intro A _ _ _ I hI k h x hsp hind
    obtain ⟨y, hy, hym, hreg⟩ := exists_reg I hI k h n x hsp hind
    obtain ⟨x', hx', hgen, hind'⟩ := swap I n x hsp hind y hy hym
    have hyI : Ideal.span {y} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hy
    have hS : Nontrivial (A ⧸ Ideal.span {y}) :=
      Ideal.Quotient.nontrivial_iff.2 (fun h => hI (top_le_iff.1 (h ▸ hyI)))
    have hloc : IsLocalRing (A ⧸ Ideal.span {y}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hsur := Ideal.Quotient.mk_surjective (I := Ideal.span {y})
    have hcomap : (I.map (Ideal.Quotient.mk (Ideal.span {y}))).comap
        (Ideal.Quotient.mk (Ideal.span {y})) = I := by
      rw [Ideal.comap_map_of_surjective _ hsur, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact sup_eq_left.2 hyI
    have hy0 : Ideal.Quotient.mk (Ideal.span {y}) y = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self y)
    obtain ⟨rs', hr1, hr2, hr3⟩ := ih (A ⧸ Ideal.span {y})
      (I.map (Ideal.Quotient.mk (Ideal.span {y})))
      (fun h => hI (by rw [← hcomap, h, Ideal.comap_top])) k
      (pd_step I y hy hreg n x' hx' hgen hind' k h)
      (fun i => Ideal.Quotient.mk _ (x' i)) (by
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          exact Ideal.mem_map_of_mem _ (hx' i)
        · rw [Ideal.map_le_iff_le_comap]
          intro z hz
          obtain ⟨a, b, rfl⟩ := hgen z hz
          rw [Ideal.mem_comap, map_add, map_mul, hy0, mul_zero, zero_add, map_sum]
          refine Ideal.sum_mem _ fun i _ => ?_
          rw [map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) (by
        intro c hc i
        choose b hb using fun i => hsur (c i)
        rw [← Ideal.map_pow] at hc
        obtain ⟨w, hw, hwe⟩ := (Ideal.mem_map_iff_of_surjective _ hsur).1 hc
        have : Ideal.Quotient.mk (Ideal.span {y}) w =
            Ideal.Quotient.mk (Ideal.span {y}) (∑ i, b i * x' i) := by
          rw [hwe, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hb]
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
        obtain ⟨e, he⟩ := this
        rw [← hb]
        refine Ideal.mem_map_of_mem _ ((hind' e b ?_).2 i)
        have : e * y + ∑ i, b i * x' i = w := by linear_combination -he
        rw [this]; exact hw)
    obtain ⟨rs, rfl⟩ := List.map_surjective_iff.2 hsur rs'
    refine ⟨y :: rs, ?_, ?_, by simpa using hr3⟩
    · rw [RingTheory.Sequence.isRegular_cons_iff']
      refine ⟨fun a b hab => ?_, ?_⟩
      · exact sub_eq_zero.1 (hreg _ (by rw [mul_sub]; exact sub_eq_zero.2 hab))
      · have e : QuotSMulTop y A ≃ₗ[A] (A ⧸ Ideal.span {y}) :=
          Submodule.quotEquivOfEq _ _ (by
            rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])
        exact ((e.extendScalarsOfSurjective hsur).isRegular_congr _).2 hr1
    · rw [Ideal.ofList_cons, ← hcomap, ← hr2, ← Ideal.map_ofList,
        Ideal.comap_map_of_surjective _ hsur, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_114282.main := by
  intro A _ _ _ I hI hpd hfree
  have hnt : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  obtain ⟨k, hk⟩ : ∃ k : ℕ, OMA_Helpers.PD A (A ⧸ I) (k + 1) := by
    generalize hd : projectiveDimension (ModuleCat.of A (A ⧸ I)) = d at hpd
    induction d with
    | bot => exact ⟨0, (projectiveDimension_le_iff _ 0).1 (by rw [hd]; exact bot_le)⟩
    | coe d =>
      induction d with
      | top => exact absurd rfl hpd
      | coe d => exact ⟨d, (projectiveDimension_le_iff _ d).1 (by rw [hd]; rfl)⟩
  have hfinA : Module.Finite A I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  have hfin : Module.Finite (A ⧸ I) I.Cotangent :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ I) I.Cotangent
  let b := Module.finBasis (A ⧸ I) I.Cotangent
  choose v hv using fun i => I.toCotangent_surjective (b i)
  have hsm : ∀ (a : A) (z : I), Ideal.Quotient.mk I a • I.toCotangent z = I.toCotangent (a • z) :=
    fun a z => by rw [map_smul]; rfl
  refine OMA_Helpers.induct _ A I hI k hk (fun i => (v i : A)) ?_ ?_
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (v i).2
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := I) (IsNoetherian.noetherian I)
        ((IsLocalRing.le_maximalIdeal hI).trans
          (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge) ?_
      intro z hz
      choose c hc using fun i => Ideal.Quotient.mk_surjective (I := I) (b.repr (I.toCotangent ⟨z, hz⟩) i)
      have h1 : I.toCotangent (∑ i, c i • v i) = I.toCotangent ⟨z, hz⟩ := by
        rw [← b.sum_repr (I.toCotangent ⟨z, hz⟩), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← hsm, hc, hv]
      have h2 := I.toCotangent_eq.1 h1.symm
      rw [smul_eq_mul, ← pow_two]
      refine Submodule.mem_sup.2 ⟨∑ i, c i * v i, Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩), _, h2, ?_⟩
      simp
  · intro c hc i
    have h1 : ∑ i, Ideal.Quotient.mk I (c i) • b i = 0 := by
      have : I.toCotangent (∑ i, c i • v i) = 0 := by
        rw [I.toCotangent_eq_zero]; simpa using hc
      rw [← this, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hsm, hv]
    exact Ideal.Quotient.eq_zero_iff_mem.1
      (Fintype.linearIndependent_iff.1 b.linearIndependent _ h1 i)
