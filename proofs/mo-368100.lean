import OMAStatements.S_mo_368100
-- Earlier partial proof by: gemini-4-neon-xhigh

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.Proof_mo_368100

/-! ### Section 1: Gordan's Lemma via Dickson's Lemma -/

private lemma addSubmonoid_fg_of_nonneg_inter_addSubgroup
    {ι : Type*} [Fintype ι] (N : AddSubgroup (ι → ℤ)) :
    AddSubmonoid.FG
      ({ carrier := { x : ι → ℤ | x ∈ N ∧ ∀ i, 0 ≤ x i }
         zero_mem' := ⟨N.zero_mem, fun _ => le_rfl⟩
         add_mem' := fun hx hy => ⟨N.add_mem hx.1 hy.1, fun i => add_nonneg (hx.2 i) (hy.2 i)⟩ } :
        AddSubmonoid (ι → ℤ)) := by
  classical
  let castZ : (ι → ℕ) →+ (ι → ℤ) :=
    { toFun := fun f i => (f i : ℤ)
      map_zero' := by ext i; simp
      map_add' := fun f g => by ext i; simp }
  let S : Set (ι → ℕ) := { f | f ≠ 0 ∧ castZ f ∈ N }
  have hPWO_univ : (Set.univ : Set (ι → ℕ)).IsPWO := by
    have hNat : (Set.univ : Set ℕ).IsPWO :=
      Set.isPWO_of_wellQuasiOrderedLE _
    simpa [Set.pi_univ] using Set.IsPWO.pi (ι := ι) (s := fun _ => (Set.univ : Set ℕ)) (fun _ => hNat)
  have hPWO : S.IsPWO := hPWO_univ.mono (Set.subset_univ S)
  let M : Set (ι → ℕ) := { f | Minimal (· ∈ S) f }
  have hM_sub : M ⊆ S := fun _ hf => hf.prop
  have hM_anti : IsAntichain (· ≤ ·) M := by
    intro a ha b hb hne hle
    exact hne (le_antisymm hle (hb.le_of_le ha.prop hle))
  have hM_fin : M.Finite :=
    hM_anti.finite_of_partiallyWellOrderedOn (hPWO.mono hM_sub)
  rw [AddSubmonoid.fg_iff]
  refine ⟨castZ '' M, ?_, hM_fin.image _⟩
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨hm.prop.2, fun i => Int.natCast_nonneg _⟩
  · intro x hx
    have hsum : ∀ n : ℕ, ∀ f : ι → ℕ, (∑ i, f i) = n → castZ f ∈ N →
        castZ f ∈ AddSubmonoid.closure (castZ '' M) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro f hfsum hfN
        by_cases hf0 : f = 0
        · rw [hf0, map_zero]
          exact AddSubmonoid.zero_mem _
        · have hfS : f ∈ S := ⟨hf0, hfN⟩
          obtain ⟨m, hmf, hmM⟩ := hPWO.exists_le_minimal hfS
          let g : ι → ℕ := fun i => f i - m i
          have hfg : castZ f = castZ m + castZ g := by
            ext i
            dsimp [castZ, g]
            have hmi : m i ≤ f i := hmf i
            omega
          have hgN : castZ g ∈ N := by
            have : castZ g = castZ f - castZ m := by
              rw [hfg]; abel
            rw [this]
            exact N.sub_mem hfN hmM.prop.2
          have hm_pos : 0 < ∑ i, m i := by
            obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
              by_contra h
              push Not at h
              exact hmM.prop.1 (funext h)
            exact Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
          have hg_lt : ∑ i, g i < n := by
            have hadd : ∑ i, m i + ∑ i, g i = ∑ i, f i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hmi : m i ≤ f i := hmf i
              dsimp [g]; omega
            omega
          rw [hfg]
          refine AddSubmonoid.add_mem _ ?_ (ih (∑ i, g i) hg_lt g rfl hgN)
          exact AddSubmonoid.subset_closure ⟨m, hmM, rfl⟩
    let f : ι → ℕ := fun i => (x i).toNat
    have hfx : castZ f = x := by
      ext i
      exact Int.toNat_of_nonneg (hx.2 i)
    rw [← hfx]
    exact hsum (∑ i, f i) f rfl (hfx ▸ hx.1)

private lemma submonoid_fg_of_group_fg_hom_nonneg
    {H : Type*} [CommGroup H] [Group.FG H]
    {ι : Type*} [Fintype ι] (φ : Additive H →+ (ι → ℤ)) :
    Submonoid.FG
      ({ carrier := { u : H | ∀ i, 0 ≤ φ (Additive.ofMul u) i }
         one_mem' := fun i => by simp
         mul_mem' := fun {a b} ha hb i => by
           simpa [ofMul_mul, map_add] using add_nonneg (ha i) (hb i) } : Submonoid H) := by
  classical
  let M : Submonoid H :=
    { carrier := { u : H | ∀ i, 0 ≤ φ (Additive.ofMul u) i }
      one_mem' := fun i => by simp
      mul_mem' := fun {a b} ha hb i => by
        simpa [ofMul_mul, map_add] using add_nonneg (ha i) (hb i) }
  change M.FG
  rw [Submonoid.fg_iff_add_fg]
  have hP := addSubmonoid_fg_of_nonneg_inter_addSubgroup φ.range
  obtain ⟨T, hT⟩ := hP
  have hT_mem : ∀ t ∈ T, ∃ a : Additive H, φ a = t := fun t ht => by
    have : t ∈ AddSubmonoid.closure (T : Set (ι → ℤ)) := AddSubmonoid.subset_closure ht
    rw [hT] at this
    exact this.1
  choose lift hlift using hT_mem
  have hFG_add : AddGroup.FG (Additive H) := inferInstance
  have hFinZ : Module.Finite ℤ (Additive H) := Module.Finite.iff_addGroup_fg.mpr hFG_add
  have hNoeth : IsNoetherian ℤ (Additive H) := isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive H)
  let kerSub : Submodule ℤ (Additive H) :=
    { carrier := φ.ker
      zero_mem' := φ.ker.zero_mem
      add_mem' := fun ha hb => φ.ker.add_mem ha hb
      smul_mem' := fun c {x} hx => by
        change φ (c • x) = 0
        rw [map_zsmul, hx, smul_zero] }
  have hkerFG : kerSub.FG := IsNoetherian.noetherian kerSub
  obtain ⟨K, hK⟩ := hkerFG
  let S_lift : Finset (Additive H) := T.attach.image fun t => lift t.1 t.2
  let S_ker : Finset (Additive H) := K ∪ K.image (fun x => -x)
  let S_gen : Finset (Additive H) := S_lift ∪ S_ker
  refine ⟨S_gen, le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le]
    intro a ha
    have ha' : a ∈ S_lift ∨ a ∈ K ∨ a ∈ K.image (fun x => -x) := by
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at ha
      exact ha.imp id id
    rcases ha' with h1 | h2 | h3
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
      have ht : t.1 ∈ AddSubmonoid.closure (T : Set (ι → ℤ)) := AddSubmonoid.subset_closure t.2
      rw [hT] at ht
      change ∀ i, 0 ≤ φ (lift t.1 t.2) i
      rw [hlift t.1 t.2]
      exact ht.2
    · have hk : a ∈ kerSub := hK ▸ Submodule.subset_span (Finset.mem_coe.mpr h2)
      change ∀ i, 0 ≤ φ a i
      have : φ a = 0 := hk
      simp [this]
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h3
      have hk : b ∈ kerSub := hK ▸ Submodule.subset_span (Finset.mem_coe.mpr hb)
      change ∀ i, 0 ≤ φ (-b) i
      have : φ b = 0 := hk
      simp [this]
  · intro a ha
    have hφa : φ a ∈ AddSubmonoid.closure (T : Set (ι → ℤ)) := by
      rw [hT]
      exact ⟨⟨a, rfl⟩, ha⟩
    have hlift_exists : ∃ b ∈ AddSubmonoid.closure (S_lift : Set (Additive H)), φ b = φ a := by
      generalize φ a = y at hφa ⊢
      induction hφa using AddSubmonoid.closure_induction with
      | mem t ht =>
        refine ⟨lift t ht, AddSubmonoid.subset_closure ?_, hlift t ht⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)
      | zero => exact ⟨0, AddSubmonoid.zero_mem _, map_zero _⟩
      | add _ _ _ _ ih1 ih2 =>
        obtain ⟨b₁, hb₁, h1⟩ := ih1
        obtain ⟨b₂, hb₂, h2⟩ := ih2
        exact ⟨b₁ + b₂, AddSubmonoid.add_mem _ hb₁ hb₂, by rw [map_add, h1, h2]⟩
    obtain ⟨b, hb_mem, hφb⟩ := hlift_exists
    have hdiff : a - b ∈ kerSub := by
      change φ (a - b) = 0
      rw [map_sub, hφb, sub_self]
    rw [← hK] at hdiff
    have hdiff_ker : a - b ∈ AddSubmonoid.closure (S_ker : Set (Additive H)) := by
      generalize a - b = w at hdiff ⊢
      induction hdiff using Submodule.span_induction with
      | mem x hx =>
        exact AddSubmonoid.subset_closure (by simp [S_ker, Finset.mem_coe.mp hx])
      | zero => exact AddSubmonoid.zero_mem _
      | add x y _ _ hx hy => exact AddSubmonoid.add_mem _ hx hy
      | smul c x _ hx =>
        have hneg : ∀ z ∈ AddSubmonoid.closure (S_ker : Set (Additive H)),
            -z ∈ AddSubmonoid.closure (S_ker : Set (Additive H)) := by
          intro z hz
          induction hz using AddSubmonoid.closure_induction with
          | mem y hy =>
            have hy' : y ∈ K ∨ y ∈ K.image (fun w => -w) := by
              rw [Finset.mem_coe, Finset.mem_union] at hy
              exact hy
            rcases hy' with h1 | h2
            · exact AddSubmonoid.subset_closure
                (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, h1, rfl⟩)))
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
              rw [neg_neg]
              exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ hw))
          | zero => simp
          | add u v _ _ hu hv =>
            rw [neg_add]
            exact AddSubmonoid.add_mem _ hu hv
        induction c using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [add_smul, one_smul]
          exact AddSubmonoid.add_mem _ ih hx
        | pred n ih =>
          rw [sub_smul, one_smul, sub_eq_add_neg]
          exact AddSubmonoid.add_mem _ ih (hneg x hx)
    have hb_cl : b ∈ AddSubmonoid.closure (S_gen : Set (Additive H)) :=
      AddSubmonoid.closure_mono (by intro x hx; simp [S_gen, hx]) hb_mem
    have hdiff_cl : a - b ∈ AddSubmonoid.closure (S_gen : Set (Additive H)) :=
      AddSubmonoid.closure_mono (by intro x hx; simp [S_gen, hx]) hdiff_ker
    have : a = b + (a - b) := by abel
    rw [this]
    exact AddSubmonoid.add_mem _ hb_cl hdiff_cl

/-! ### Section 2: Krull's Theorem for Noetherian Integrally Closed Domains -/

section Krull

variable {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field K] [Algebra A K] [IsFractionRing A K]

private def IsHeightOne (p : Ideal A) : Prop :=
  p.IsPrime ∧ p.height = 1

private lemma dvr_atPrime_of_isHeightOne {p : Ideal A} (hp : IsHeightOne p) :
    have : p.IsPrime := hp.1
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have : p.IsPrime := hp.1
  let R := Localization.AtPrime p
  have : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim R = 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    have h1 : (IsLocalRing.maximalIdeal R).height = p.height := by
      have hunder : Ideal.under A (IsLocalRing.maximalIdeal R) = p :=
        Localization.AtPrime.under_maximalIdeal
      have := IsLocalization.height_under p.primeCompl (IsLocalRing.maximalIdeal R)
      rw [hunder] at this
      exact this.symm
    rw [h1, hp.2]
    rfl
  have hnotfield : ¬ IsField R := by
    intro hf
    let : Field R := hf.toField
    have h0 : ringKrullDim R = 0 := ringKrullDim_eq_zero_of_field R
    rw [h0] at hdim
    exact zero_ne_one hdim
  apply ((IsDiscreteValuationRing.TFAE R hnotfield).out 3 0).mp
  refine ⟨inferInstance, IsLocalRing.maximalIdeal R,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnotfield, inferInstance⟩, ?_⟩
  rintro Q ⟨hQne, hQprime⟩
  have hQle : Q ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hQprime.ne_top
  by_contra hne
  have hQlt : Q < IsLocalRing.maximalIdeal R := lt_of_le_of_ne hQle hne
  have hbotlt : (⊥ : Ideal R) < Q := bot_lt_iff_ne_bot.mpr hQne
  have hht1 : Q.height < (IsLocalRing.maximalIdeal R).height :=
    Ideal.height_strict_mono_of_isPrime hQlt
  have hht0 : (⊥ : Ideal R).height < Q.height :=
    Ideal.height_strict_mono_of_isPrime hbotlt
  have hmax : (IsLocalRing.maximalIdeal R).height = 1 := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at this
    exact WithBot.coe_inj.mp this
  rw [hmax] at hht1
  have : Q.height = 0 := Order.lt_one_iff.mp hht1
  rw [this] at hht0
  exact not_lt_zero hht0

private noncomputable def heightOneVal {p : Ideal A} (hp : IsHeightOne p) (x : Kˣ) : ℤ := by
  have : p.IsPrime := hp.1
  have : IsDiscreteValuationRing (Localization.AtPrime p) := dvr_atPrime_of_isHeightOne hp
  let a := (IsLocalization.sec (nonZeroDivisors A) (x : K)).1
  let b := (IsLocalization.sec (nonZeroDivisors A) (x : K)).2.1
  exact ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ a)).toNat : ℤ) -
        ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ b)).toNat : ℤ)

private lemma heightOneVal_eq_sub {p : Ideal A} (hp : IsHeightOne p) {x : Kˣ}
    {a b : A} (hb : b ≠ 0) (hx : (x : K) = algebraMap A K a / algebraMap A K b) :
    have : p.IsPrime := hp.1
    have : IsDiscreteValuationRing (Localization.AtPrime p) := dvr_atPrime_of_isHeightOne hp
    heightOneVal (K := K) hp x =
      ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ a)).toNat : ℤ) -
      ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ b)).toNat : ℤ) := by
  have : p.IsPrime := hp.1
  have : IsDiscreteValuationRing (Localization.AtPrime p) := dvr_atPrime_of_isHeightOne hp
  let s := IsLocalization.sec (nonZeroDivisors A) (x : K)
  have hs_eq : (x : K) = algebraMap A K s.1 / algebraMap A K s.2.1 := by
    have hsec := IsLocalization.sec_spec (nonZeroDivisors A) (x : K)
    have hne : algebraMap A K s.2.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (nonZeroDivisors.ne_zero s.2.2)
    rw [eq_div_iff hne]
    exact hsec
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero, zero_div] at hx
    exact x.ne_zero hx
  have hs1_ne : s.1 ≠ 0 := by
    intro hs0
    rw [hs0, map_zero, zero_div] at hs_eq
    exact x.ne_zero hs_eq
  have hs2_ne : s.2.1 ≠ 0 := nonZeroDivisors.ne_zero s.2.2
  have hcross : s.1 * b = a * s.2.1 := by
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul]
    have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb
    have hs2K : algebraMap A K s.2.1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs2_ne
    have hEq : algebraMap A K s.1 / algebraMap A K s.2.1 = algebraMap A K a / algebraMap A K b :=
      hs_eq.symm.trans hx
    rwa [div_eq_div_iff hs2K hbK] at hEq
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime p)) :=
    IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hne_R : ∀ c : A, c ≠ 0 → algebraMap A (Localization.AtPrime p) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ hinj).mpr hc
  have hfin : ∀ c : A, c ≠ 0 →
      IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ c) ≠ ⊤ := fun c hc =>
    mt IsDiscreteValuationRing.addVal_eq_top_iff.mp (hne_R c hc)
  have hmul := congrArg (fun c =>
    IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ c)) hcross
  simp only [map_mul, IsDiscreteValuationRing.addVal_mul] at hmul
  have hnat : (IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ s.1)).toNat +
      (IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ b)).toNat =
      (IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ a)).toNat +
      (IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ s.2.1)).toNat := by
    rw [← ENat.toNat_add (hfin _ hs1_ne) (hfin _ hb),
        ← ENat.toNat_add (hfin _ ha_ne) (hfin _ hs2_ne), hmul]
  change ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ s.1)).toNat : ℤ) -
      ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ s.2.1)).toNat : ℤ) = _
  omega

private lemma heightOneVal_one {p : Ideal A} (hp : IsHeightOne p) :
    heightOneVal (K := K) hp 1 = 0 := by
  have : p.IsPrime := hp.1
  have : IsDiscreteValuationRing (Localization.AtPrime p) := dvr_atPrime_of_isHeightOne hp
  rw [heightOneVal_eq_sub hp (a := 1) (b := 1) one_ne_zero (by simp)]
  simp

private lemma heightOneVal_mul {p : Ideal A} (hp : IsHeightOne p) (x y : Kˣ) :
    heightOneVal (K := K) hp (x * y) = heightOneVal (K := K) hp x + heightOneVal (K := K) hp y := by
  have : p.IsPrime := hp.1
  have : IsDiscreteValuationRing (Localization.AtPrime p) := dvr_atPrime_of_isHeightOne hp
  let sx := IsLocalization.sec (nonZeroDivisors A) (x : K)
  let sy := IsLocalization.sec (nonZeroDivisors A) (y : K)
  have hbx : sx.2.1 ≠ 0 := nonZeroDivisors.ne_zero sx.2.2
  have hby : sy.2.1 ≠ 0 := nonZeroDivisors.ne_zero sy.2.2
  have hx : (x : K) = algebraMap A K sx.1 / algebraMap A K sx.2.1 := by
    have hsec := IsLocalization.sec_spec (nonZeroDivisors A) (x : K)
    rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hbx)]
    exact hsec
  have hy : (y : K) = algebraMap A K sy.1 / algebraMap A K sy.2.1 := by
    have hsec := IsLocalization.sec_spec (nonZeroDivisors A) (y : K)
    rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hby)]
    exact hsec
  have hax : sx.1 ≠ 0 := fun h => x.ne_zero (by rw [hx, h, map_zero, zero_div])
  have hay : sy.1 ≠ 0 := fun h => y.ne_zero (by rw [hy, h, map_zero, zero_div])
  have hxy : ((x * y : Kˣ) : K) = algebraMap A K (sx.1 * sy.1) / algebraMap A K (sx.2.1 * sy.2.1) := by
    simp [Units.val_mul, hx, hy, div_mul_div_comm]
  rw [heightOneVal_eq_sub hp (mul_ne_zero hbx hby) hxy,
      heightOneVal_eq_sub hp hbx hx, heightOneVal_eq_sub hp hby hy]
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime p)) :=
    IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hfin : ∀ c : A, c ≠ 0 →
      IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ c) ≠ ⊤ := fun c hc =>
    mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ((map_ne_zero_iff _ hinj).mpr hc)
  simp only [map_mul, IsDiscreteValuationRing.addVal_mul]
  rw [ENat.toNat_add (hfin _ hax) (hfin _ hay), ENat.toNat_add (hfin _ hbx) (hfin _ hby)]
  push_cast
  ring

private lemma heightOneVal_nonneg_iff {p : Ideal A} (hp : IsHeightOne p) {x : Kˣ}
    {a b : A} (hb : b ≠ 0) (hx : (x : K) = algebraMap A K a / algebraMap A K b) :
    0 ≤ heightOneVal (K := K) hp x ↔ ∃ s ∉ p, s * a ∈ Ideal.span {b} := by
  have : p.IsPrime := hp.1
  have : IsDiscreteValuationRing (Localization.AtPrime p) := dvr_atPrime_of_isHeightOne hp
  rw [heightOneVal_eq_sub hp hb hx]
  have ha : a ≠ 0 := fun h => x.ne_zero (by rw [hx, h, map_zero, zero_div])
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime p)) :=
    IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hfin : ∀ c : A, c ≠ 0 →
      IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ c) ≠ ⊤ := fun c hc =>
    mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ((map_ne_zero_iff _ hinj).mpr hc)
  have hle_iff : 0 ≤ ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ a)).toNat : ℤ) -
      ((IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ b)).toNat : ℤ) ↔
      IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ b) ≤
      IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ a) := by
    rw [sub_nonneg, Int.ofNat_le, ← ENat.natCast_le_natCast,
        ENat.natCast_toNat (hfin _ hb), ENat.natCast_toNat (hfin _ ha)]
  rw [hle_iff, IsDiscreteValuationRing.addVal_le_iff_dvd]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r
    dsimp only at hr
    refine ⟨s.1, s.2, ?_⟩
    have hmul : algebraMap A (Localization.AtPrime p) (s.1 * a) =
        algebraMap A (Localization.AtPrime p) (b * c) := by
      have := congrArg (· * algebraMap A (Localization.AtPrime p) s.1) hr
      rw [mul_assoc, IsLocalization.mk'_spec (Localization.AtPrime p) c s] at this
      simpa [map_mul, mul_comm, mul_left_comm] using this
    have heq : s.1 * a = b * c := hinj hmul
    rw [Ideal.mem_span_singleton]
    exact ⟨c, heq⟩
  · rintro ⟨s, hs, hmem⟩
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    let s' : p.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime p) c s', ?_⟩
    have hs_unit : IsUnit (algebraMap A (Localization.AtPrime p) s) :=
      IsLocalization.map_units (Localization.AtPrime p) s'
    apply hs_unit.mul_right_cancel
    rw [mul_assoc, IsLocalization.mk'_spec (Localization.AtPrime p) c s',
        ← map_mul, ← map_mul, mul_comm a s, hc]

private lemma finite_heightOneVal_ne_zero (x : Kˣ) :
    { p : Ideal A | ∃ hp : IsHeightOne p, heightOneVal (K := K) hp x ≠ 0 }.Finite := by
  let sx := IsLocalization.sec (nonZeroDivisors A) (x : K)
  have hb : sx.2.1 ≠ 0 := nonZeroDivisors.ne_zero sx.2.2
  have hx : (x : K) = algebraMap A K sx.1 / algebraMap A K sx.2.1 := by
    have hsec := IsLocalization.sec_spec (nonZeroDivisors A) (x : K)
    rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb)]
    exact hsec
  have ha : sx.1 ≠ 0 := fun h => x.ne_zero (by rw [hx, h, map_zero, zero_div])
  have hfin_a := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {sx.1})
  have hfin_b := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {sx.2.1})
  refine (hfin_a.union hfin_b).subset ?_
  rintro p ⟨hp, hne⟩
  have : p.IsPrime := hp.1
  have : IsDiscreteValuationRing (Localization.AtPrime p) := dvr_atPrime_of_isHeightOne hp
  rw [heightOneVal_eq_sub hp hb hx] at hne
  have hmem_or : sx.1 ∈ p ∨ sx.2.1 ∈ p := by
    by_contra h
    push Not at h
    have hu1 : IsUnit (algebraMap A (Localization.AtPrime p) sx.1) :=
      IsLocalization.map_units (Localization.AtPrime p) (⟨sx.1, h.1⟩ : p.primeCompl)
    have hu2 : IsUnit (algebraMap A (Localization.AtPrime p) sx.2.1) :=
      IsLocalization.map_units (Localization.AtPrime p) (⟨sx.2.1, h.2⟩ : p.primeCompl)
    have hv1 : IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ sx.1) = 0 := by
      rw [← IsDiscreteValuationRing.addVal_one (R := Localization.AtPrime p)]
      have h1 : IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ sx.1) ≤
          IsDiscreteValuationRing.addVal (Localization.AtPrime p) 1 :=
        IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hu1.dvd
      have h2 : IsDiscreteValuationRing.addVal (Localization.AtPrime p) 1 ≤
          IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ sx.1) :=
        IsDiscreteValuationRing.addVal_le_iff_dvd.mpr (one_dvd _)
      exact le_antisymm h1 h2
    have hv2 : IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ sx.2.1) = 0 := by
      rw [← IsDiscreteValuationRing.addVal_one (R := Localization.AtPrime p)]
      have h1 : IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ sx.2.1) ≤
          IsDiscreteValuationRing.addVal (Localization.AtPrime p) 1 :=
        IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hu2.dvd
      have h2 : IsDiscreteValuationRing.addVal (Localization.AtPrime p) 1 ≤
          IsDiscreteValuationRing.addVal (Localization.AtPrime p) (algebraMap A _ sx.2.1) :=
        IsDiscreteValuationRing.addVal_le_iff_dvd.mpr (one_dvd _)
      exact le_antisymm h1 h2
    simp [hv1, hv2] at hne
  have hmin : ∀ c : A, c ≠ 0 → c ∈ p → p ∈ (Ideal.span {c}).minimalPrimes := by
    intro c hc hcp
    refine ⟨⟨hp.1, p.span_singleton_le_iff_mem.mpr hcp⟩, ?_⟩
    rintro q ⟨hqprime, hcq⟩ hqp
    by_contra hneq
    have hqne : q ≠ p := fun h => hneq (le_of_eq h.symm)
    have hqlt : q < p := lt_of_le_of_ne hqp hqne
    have hqnebot : q ≠ ⊥ := by
      intro hbot
      have : c ∈ (⊥ : Ideal A) := hbot ▸ hcq (Ideal.mem_span_singleton_self c)
      exact hc (Ideal.mem_bot.mp this)
    have hht1 : q.height < p.height := Ideal.height_strict_mono_of_isPrime hqlt
    have hht0 : (⊥ : Ideal A).height < q.height :=
      Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.mpr hqnebot)
    rw [hp.2] at hht1
    have : q.height = 0 := Order.lt_one_iff.mp hht1
    rw [this] at hht0
    exact not_lt_zero hht0
  rcases hmem_or with h1 | h2
  · exact Or.inl (hmin sx.1 ha h1)
  · exact Or.inr (hmin sx.2.1 hb h2)

private lemma mem_range_algebraMap_of_forall_heightOneVal_nonneg (x : Kˣ)
    (hx_val : ∀ (p : Ideal A) (hp : IsHeightOne p), 0 ≤ heightOneVal (K := K) hp x) :
    (x : K) ∈ Set.range (algebraMap A K) := by
  let sx := IsLocalization.sec (nonZeroDivisors A) (x : K)
  let a : A := sx.1
  let b : A := sx.2.1
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero sx.2.2
  have hx : (x : K) = algebraMap A K a / algebraMap A K b := by
    have hsec := IsLocalization.sec_spec (nonZeroDivisors A) (x : K)
    rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb)]
    exact hsec
  let Q := A ⧸ Ideal.span {b}
  let abar : Q := Ideal.Quotient.mk (Ideal.span {b}) a
  by_cases habar : abar = 0
  · have ha_mem : a ∈ Ideal.span {b} := Ideal.Quotient.eq_zero_iff_mem.mp habar
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha_mem
    refine ⟨c, ?_⟩
    rw [hx, hc, map_mul, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb)]
  · exfalso
    obtain ⟨p, hp_ass, hI_le_p⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A abar habar
    rw [isAssociatedPrime_iff] at hp_ass
    have : p.IsPrime := hp_ass.1
    obtain ⟨m, hm_eq⟩ := hp_ass.2
    obtain ⟨c, hc_eq⟩ := Ideal.Quotient.mk_surjective m
    have hrc : ∀ r ∈ p, r * c ∈ Ideal.span {b} := by
      intro r hr
      rw [hm_eq, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
      rw [← hc_eq] at hr
      exact Ideal.Quotient.eq_zero_iff_mem.mp hr
    have hc_not_in_b : ∀ s ∉ p, s * c ∉ Ideal.span {b} := by
      intro s hs hmem
      apply hs
      rw [hm_eq, Submodule.mem_colon_singleton, Submodule.mem_bot, ← hc_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    let R := Localization.AtPrime p
    have : IsIntegrallyClosed R :=
      isIntegrallyClosed_of_isLocalization R p.primeCompl p.primeCompl_le_nonZeroDivisors
    let fRK : R →+* K := IsLocalization.lift (M := p.primeCompl) (g := algebraMap A K) fun y =>
      (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
        (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors y.2))))
    let : Algebra R K := fRK.toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap A K r = fRK (algebraMap A R r)
      simp [fRK]
    have : IsFractionRing R K :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl R K
    have hfRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    let y : K := algebraMap A K c / algebraMap A K b
    have hy_not_mem : y ∉ Set.range (algebraMap R K) := by
      rintro ⟨r, hr⟩
      obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r
      dsimp only at hr
      have hms : algebraMap R K (IsLocalization.mk' R d s) * algebraMap A K s.1 = algebraMap A K d := by
        rw [IsScalarTower.algebraMap_apply A R K s.1, IsScalarTower.algebraMap_apply A R K d,
          ← map_mul, IsLocalization.mk'_spec R d s]
      have hsc : s.1 * c = b * d := by
        apply IsFractionRing.injective A K
        have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb
        have h1 : y * algebraMap A K s.1 = algebraMap A K d := by
          rw [← hr]; exact hms
        rw [map_mul, map_mul]
        calc algebraMap A K s.1 * algebraMap A K c
            = (y * algebraMap A K s.1) * algebraMap A K b := by
              dsimp [y]; field_simp
          _ = algebraMap A K d * algebraMap A K b := by rw [h1]
          _ = algebraMap A K b * algebraMap A K d := mul_comm _ _
      exact hc_not_in_b s.1 s.2 (Ideal.mem_span_singleton.mpr ⟨d, hsc⟩)
    let mR : Ideal R := IsLocalRing.maximalIdeal R
    have hb_mem_p : b ∈ p := by
      apply hI_le_p
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk (Ideal.span {b}) (b * a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨a, rfl⟩
    have hmR_ne_bot : mR ≠ ⊥ := by
      intro hbot
      have hb_mR : algebraMap A R b ∈ mR := by
        have hunder : Ideal.under A mR = p := Localization.AtPrime.under_maximalIdeal
        rw [← hunder] at hb_mem_p
        exact hb_mem_p
      rw [hbot, Ideal.mem_bot] at hb_mR
      exact hb (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors (by simpa using hb_mR))
    have hmR_mul_y : ∀ z ∈ mR, ∃ r : R, algebraMap R K r = algebraMap R K z * y := by
      intro z hz
      obtain ⟨⟨r0, s0⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
      dsimp only at hz ⊢
      have hr0_p : r0 ∈ p := by
        have hunder : Ideal.under A mR = p := Localization.AtPrime.under_maximalIdeal
        rw [← hunder]
        have : algebraMap A R r0 = IsLocalization.mk' R r0 s0 * algebraMap A R s0.1 :=
          (IsLocalization.mk'_spec R r0 s0).symm
        change algebraMap A R r0 ∈ mR
        rw [this]
        exact mR.mul_mem_right _ hz
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hrc r0 hr0_p)
      refine ⟨IsLocalization.mk' R d s0, ?_⟩
      have hs0K : algebraMap A K s0.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
          (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s0.2))
      have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb
      have hmd : algebraMap R K (IsLocalization.mk' R d s0) * algebraMap A K s0.1 = algebraMap A K d := by
        rw [IsScalarTower.algebraMap_apply A R K s0.1, IsScalarTower.algebraMap_apply A R K d,
          ← map_mul, IsLocalization.mk'_spec R d s0]
      have hmr : algebraMap R K (IsLocalization.mk' R r0 s0) * algebraMap A K s0.1 = algebraMap A K r0 := by
        rw [IsScalarTower.algebraMap_apply A R K s0.1, IsScalarTower.algebraMap_apply A R K r0,
          ← map_mul, IsLocalization.mk'_spec R r0 s0]
      apply mul_right_cancel₀ hs0K
      apply mul_right_cancel₀ hbK
      rw [hmd]
      have hhd : algebraMap A K r0 * algebraMap A K c = algebraMap A K b * algebraMap A K d := by
        rw [← map_mul, ← map_mul, hd]
      calc algebraMap A K d * algebraMap A K b
          = algebraMap A K r0 * algebraMap A K c := by rw [mul_comm, ← hhd]
        _ = algebraMap R K (IsLocalization.mk' R r0 s0) * algebraMap A K s0.1 * algebraMap A K c := by
              rw [hmr]
        _ = algebraMap R K (IsLocalization.mk' R r0 s0) * y * algebraMap A K s0.1 * algebraMap A K b := by
              dsimp [y]; field_simp
    let J : Ideal R :=
      { carrier := { r : R | ∃ z ∈ mR, algebraMap R K r = algebraMap R K z * y }
        add_mem' := by
          rintro r1 r2 ⟨z1, hz1, h1⟩ ⟨z2, hz2, h2⟩
          exact ⟨z1 + z2, mR.add_mem hz1 hz2, by rw [map_add, h1, h2, map_add, add_mul]⟩
        zero_mem' := ⟨0, mR.zero_mem, by simp⟩
        smul_mem' := by
          rintro t r ⟨z, hz, h⟩
          exact ⟨t * z, mR.mul_mem_left t hz, by
            simp only [smul_eq_mul, map_mul, h, mul_assoc]⟩ }
    by_cases hJle : J ≤ mR
    · let Msub : Submodule R K := Submodule.map (Algebra.linearMap R K) mR
      have hMfg : Msub.FG := (IsNoetherian.noetherian mR).map _
      have hMne : Msub ≠ ⊥ := by
        intro hbot
        apply hmR_ne_bot
        rw [eq_bot_iff]
        intro z hz
        have : algebraMap R K z ∈ Msub := ⟨z, hz, rfl⟩
        rw [hbot, Submodule.mem_bot] at this
        exact hfRK_inj (by simpa using this)
      have hMy : ∀ w ∈ Msub, y * w ∈ Msub := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨r, hr⟩ := hmR_mul_y z hz
        have hrJ : r ∈ J := ⟨z, hz, hr⟩
        exact ⟨r, hJle hrJ, by
          change algebraMap R K r = y * algebraMap R K z
          rw [hr, mul_comm]⟩
      have hy_int : IsIntegral R y :=
        isIntegral_of_smul_mem_submodule Msub hMne hMfg y (by
          intro w hw; simpa [Algebra.smul_def] using hMy w hw)
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy_int
      exact hy_not_mem ⟨r, hr⟩
    · have hJtop : J = ⊤ := by
        by_contra hnt
        exact hJle (IsLocalRing.le_maximalIdeal hnt)
      have h1J : (1 : R) ∈ J := hJtop ▸ Submodule.mem_top
      obtain ⟨ϖ, hϖm, hϖy⟩ := h1J
      have hmR_prin : mR.IsPrincipal := by
        refine ⟨⟨ϖ, le_antisymm ?_ (mR.span_singleton_le_iff_mem.mpr hϖm)⟩⟩
        intro z hz
        obtain ⟨r, hr⟩ := hmR_mul_y z hz
        rw [Ideal.mem_span_singleton]
        refine ⟨r, hfRK_inj ?_⟩
        rw [map_mul, hr, ← mul_assoc, mul_comm (algebraMap R K ϖ), mul_assoc,
            ← hϖy, map_one, mul_one]
      have hnotfield : ¬ IsField R := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hmR_ne_bot
      have : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R hnotfield).out 4 0).mp hmR_prin
      have hdim1 : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
      have hp_ht : p.height = 1 := by
        have h1 : (IsLocalRing.maximalIdeal R).height = p.height := by
          have hunder : Ideal.under A (IsLocalRing.maximalIdeal R) = p :=
            Localization.AtPrime.under_maximalIdeal
          have := IsLocalization.height_under p.primeCompl (IsLocalRing.maximalIdeal R)
          rw [hunder] at this
          exact this.symm
        have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
        rw [hdim1, h1] at h2
        exact WithBot.coe_inj.mp h2
      have hp1 : IsHeightOne p := ⟨inferInstance, hp_ht⟩
      have hnonneg : 0 ≤ heightOneVal (K := K) hp1 x := hx_val p hp1
      obtain ⟨s, hs, hsa⟩ := (heightOneVal_nonneg_iff hp1 hb hx).mp hnonneg
      have hsI : s ∈ (⊥ : Submodule A Q).colon {abar} := by
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hsa
      exact hs (hI_le_p hsI)

private lemma submonoid_fg_of_isIntegrallyClosed
    (H : Subgroup Kˣ) (hH : H.FG) :
    Submonoid.FG
      ({ carrier := { u : H | (u.1 : K) ∈ Set.range (algebraMap A K) }
         one_mem' := ⟨1, by simp⟩
         mul_mem' := by
           rintro a b ⟨r1, hr1⟩ ⟨r2, hr2⟩
           exact ⟨r1 * r2, by simp [Units.val_mul, hr1, hr2]⟩ } : Submonoid H) := by
  classical
  obtain ⟨S, hS⟩ := hH
  have : Group.FG H := by
    rw [← hS]
    exact Group.closure_finset_fg S
  let bad (u : Kˣ) : Set (Ideal A) :=
    { p : Ideal A | ∃ hp : IsHeightOne p, heightOneVal (K := K) hp u ≠ 0 }
  let Pset : Set (Ideal A) := ⋃ u ∈ (S : Set Kˣ), bad u
  have hPfin : Pset.Finite := S.finite_toSet.biUnion fun u _ => finite_heightOneVal_ne_zero u
  let : Fintype Pset := hPfin.fintype
  have hP_ht : ∀ q : Pset, IsHeightOne q.1 := by
    intro q
    obtain ⟨u, _, hp, _⟩ := Set.mem_iUnion₂.mp q.2
    exact hp
  have hzero_outside : ∀ (p : Ideal A) (hp : IsHeightOne p), p ∉ Pset →
      ∀ u : H, heightOneVal (K := K) hp u.1 = 0 := by
    intro p hp hpnot u
    have hu_cl : u.1 ∈ Subgroup.closure (S : Set Kˣ) := hS ▸ u.2
    generalize u.1 = w at hu_cl ⊢
    induction hu_cl using Subgroup.closure_induction with
    | mem s hs =>
      by_contra hne
      exact hpnot (Set.mem_iUnion₂.mpr ⟨s, hs, hp, hne⟩)
    | one => exact heightOneVal_one hp
    | mul x y _ _ hx hy =>
      rw [heightOneVal_mul hp, hx, hy, add_zero]
    | inv x _ hx =>
      have h1 : heightOneVal (K := K) hp (x * x⁻¹) = 0 := by
        rw [mul_inv_cancel]; exact heightOneVal_one hp
      rw [heightOneVal_mul hp, hx, zero_add] at h1
      exact h1
  let φ : Additive H →+ (Pset → ℤ) :=
    { toFun := fun a q => heightOneVal (K := K) (hP_ht q) (Additive.toMul a).1
      map_zero' := by ext q; exact heightOneVal_one (hP_ht q)
      map_add' := fun a b => by
        ext q
        exact heightOneVal_mul (hP_ht q) (Additive.toMul a).1 (Additive.toMul b).1 }
  have hFG := submonoid_fg_of_group_fg_hom_nonneg φ
  convert hFG using 1
  ext u
  change (u.1 : K) ∈ Set.range (algebraMap A K) ↔
    ∀ q : Pset, 0 ≤ heightOneVal (K := K) (hP_ht q) u.1
  constructor
  · rintro ⟨a, ha⟩ q
    have hq := hP_ht q
    have hEq : (u.1 : K) = algebraMap A K a / algebraMap A K 1 := by simp [ha]
    rw [heightOneVal_nonneg_iff hq one_ne_zero hEq]
    exact ⟨1, hq.1.one_notMem, by simp⟩
  · intro hnonneg
    refine mem_range_algebraMap_of_forall_heightOneVal_nonneg u.1 fun p hp => ?_
    by_cases hpP : p ∈ Pset
    · exact hnonneg ⟨p, hpP⟩
    · rw [hzero_outside p hp hpP u]

end Krull

/-! ### Section 3 (job 2): smooth algebras over a field have normal local rings -/

section SmoothNormal

open TensorProduct

/-- A reduced Artinian ring with only trivial idempotents is a field. -/
lemma isField_of_artinian_reduced_idem {L : Type*} [CommRing L] [Nontrivial L]
    [IsArtinianRing L] [IsReduced L] (h : ∀ e : L, e * e = e → e = 0 ∨ e = 1) : IsField L := by
  refine ⟨exists_pair_ne L, mul_comm, fun {x} hx => ?_⟩
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : L)
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one, pow_succ] at hy
  have h0 : x * (1 - x * y) = 0 := by
    apply IsReduced.eq_zero
    refine ⟨n + 1, ?_⟩
    have h1 : x ^ n * (1 - x * y) = 0 := by linear_combination -hy
    rw [mul_pow, pow_succ, pow_succ]
    linear_combination x * (1 - x * y) ^ n * h1
  rcases h (x * y) (by linear_combination -y * h0) with h1 | h1
  · rw [h1, sub_zero, mul_one] at h0
    exact absurd h0 hx
  · exact ⟨y, h1⟩

/-- A local ring integrally closed in a reduced Artinian overring is a normal domain. -/
lemma isDomain_isIntegrallyClosed_of_artinian {T L : Type*} [CommRing T] [IsLocalRing T]
    [CommRing L] [Algebra T L] [IsArtinianRing L] [IsReduced L]
    (hinj : Function.Injective (algebraMap T L))
    (hint : ∀ x : L, IsIntegral T x → ∃ y, algebraMap T L y = x) :
    IsDomain T ∧ IsIntegrallyClosed T := by
  have : Nontrivial L := hinj.nontrivial
  have hF : IsField L := by
    refine isField_of_artinian_reduced_idem fun e he => ?_
    have hei : IsIntegral T e := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, by simp [pow_two, he]⟩
      exact Polynomial.monic_X_pow_sub (R := T) (p := Polynomial.X) (n := 2)
        (by rw [Polynomial.degree_X]; norm_num)
    obtain ⟨t, rfl⟩ := hint e hei
    have ht : t * t = t := hinj (by rw [map_mul, he])
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self t with hu | hu
    · right
      rw [hu.mul_left_cancel (ht.trans (mul_one t).symm), map_one]
    · left
      have : t = 0 := hu.mul_left_cancel (by linear_combination -ht)
      rw [this, map_zero]
  let : Field L := hF.toField
  have : FaithfulSMul T L := (faithfulSMul_iff_algebraMap_injective T L).mpr hinj
  have : IsIntegrallyClosedIn T L := isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {x} hx => hint x hx⟩
  exact ⟨hinj.isDomain _, IsIntegrallyClosed.of_isIntegrallyClosedIn T L⟩

/-- Local rings of an etale algebra over a normal domain are normal domains. -/
lemma normal_of_isLocalization_etale {P E T : Type*} [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] [CommRing E] [Algebra P E] [Algebra.Etale P E]
    [CommRing T] [IsLocalRing T] [Algebra E T] [Algebra P T] [IsScalarTower P E T]
    (M : Submonoid E) [IsLocalization M T] : IsDomain T ∧ IsIntegrallyClosed T := by
  let F := FractionRing P
  have hETflat : Module.Flat E T := IsLocalization.flat T M
  have hflat : Module.Flat P T := Module.Flat.trans P E T
  have hET : Algebra.FormallyUnramified E T := Algebra.FormallyUnramified.of_isLocalization M
  have hPT : Algebra.FormallyUnramified P T := Algebra.FormallyUnramified.comp P E T
  have hET2 : Algebra.EssFiniteType E T := Algebra.EssFiniteType.of_isLocalization T M
  have hPT2 : Algebra.EssFiniteType P T := Algebra.EssFiniteType.comp P E T
  have hfin : Module.Finite F (F ⊗[P] T) := Algebra.FormallyUnramified.finite_of_free F (F ⊗[P] T)
  have hred : IsReduced (F ⊗[P] T) := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[P] T)
  have hart : IsArtinianRing (F ⊗[P] T) := IsArtinianRing.of_finite F (F ⊗[P] T)
  let e : F ⊗[P] T ≃+* T ⊗[P] F := (Algebra.TensorProduct.comm P F T).toRingEquiv
  have hart' : IsArtinianRing (T ⊗[P] F) := e.isArtinianRing
  have hred' : IsReduced (T ⊗[P] F) := isReduced_of_injective e.symm e.symm.injective
  have hinj : Function.Injective (algebraMap T (T ⊗[P] F)) :=
    Algebra.TensorProduct.includeLeft_injective (S := T) (IsFractionRing.injective P F)
  have hbij : Function.Bijective (TensorProduct.toIntegralClosure P T F) :=
    TensorProduct.toIntegralClosure_bijective_of_tower (S := E)
      TensorProduct.toIntegralClosure_bijective_of_smooth
      (TensorProduct.toIntegralClosure_bijective_of_isLocalization M)
  refine isDomain_isIntegrallyClosed_of_artinian (L := T ⊗[P] F) hinj fun x hx => ?_
  obtain ⟨z, hz⟩ := hbij.2 ⟨x, hx⟩
  have hz' : Algebra.TensorProduct.map (.id T T) (integralClosure P F).val z = x :=
    congrArg Subtype.val hz
  rw [← hz']
  clear hz hz'
  induction z with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, ha', hb']⟩
  | tmul t y =>
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp y.2
    refine ⟨a • t, ?_⟩
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.algebraMap_apply]
    change (a • t) ⊗ₜ[P] (1 : F) = t ⊗ₜ[P] (y : F)
    rw [← ha, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

/-- Local rings of a smooth algebra over a normal domain (for example a field) are normal domains. -/
theorem normal_atPrime_of_smooth (k S : Type*) [CommRing k] [IsDomain k] [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] (hk : ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) k))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := q)
  have := hk n
  have hle : Submonoid.powers f ≤ q.primeCompl := by
    rw [Submonoid.powers_le]
    exact hf
  let : Algebra (Localization.Away f) (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers f) q.primeCompl hle
  have : IsScalarTower S (Localization.Away f) (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ (Submonoid.powers f)
      q.primeCompl hle
  have : IsLocalization (q.primeCompl.map (algebraMap S (Localization.Away f)))
      (Localization.AtPrime q) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ (Submonoid.powers f) q.primeCompl hle
  let : Algebra (MvPolynomial (Fin n) k) (Localization.AtPrime q) :=
    ((algebraMap (Localization.Away f) (Localization.AtPrime q)).comp
      (algebraMap (MvPolynomial (Fin n) k) (Localization.Away f))).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) k) (Localization.Away f) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact normal_of_isLocalization_etale (P := MvPolynomial (Fin n) k) (E := Localization.Away f)
    (q.primeCompl.map (algebraMap S (Localization.Away f)))

/-- Local rings of a smooth algebra over a field are normal domains. -/
theorem normal_atPrime_of_smooth_field (k S : Type*) [Field k] [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) :=
  normal_atPrime_of_smooth k S (fun _ => inferInstance) q

end SmoothNormal

variable {H : Type} [CommGroup H]

/-! ### Section 4 interface: monoid algebras of submonoids of a commutative group -/

/-- Localization of a submonoid `N` of a group at `g`: adjoin `g⁻¹`. -/
def locSub (N : Submonoid H) (g : H) : Submonoid H := N ⊔ Submonoid.closure {g⁻¹}

/-- `N'` is the localization of `N` at some element of `N`. -/
def LocLE (N' N : Submonoid H) : Prop := ∃ g ∈ N, N' = locSub N g

/-- Ring map induced by an inclusion of submonoids. -/
noncomputable def inclHom (R : Type) [CommRing R] {N N' : Submonoid H} (h : N ≤ N') :
    MonoidAlgebra R N →+* MonoidAlgebra R N' :=
  MonoidAlgebra.mapDomainRingHom R (Submonoid.inclusion h)

/-- The induced morphism of spectra. -/
noncomputable def specIncl (R : Type) [CommRing R] {N N' : Submonoid H} (h : N ≤ N') :
    Spec (.of (MonoidAlgebra R N')) ⟶ Spec (.of (MonoidAlgebra R N)) :=
  Spec.map (CommRingCat.ofHom (inclHom R h))

lemma le_locSub (N : Submonoid H) (g : H) : N ≤ locSub N g := le_sup_left

lemma le_of_LocLE {N' N : Submonoid H} (h : LocLE N' N) : N ≤ N' := by
  obtain ⟨g, _, rfl⟩ := h
  exact le_locSub N g

private lemma h1_mem {N : Submonoid H} {g x : H} :
    x ∈ locSub N g ↔ ∃ n ∈ N, ∃ k : ℕ, n * g⁻¹ ^ k = x := by
  unfold locSub
  rw [Submonoid.mem_sup]
  constructor
  · rintro ⟨n, hn, z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact ⟨n, hn, k, rfl⟩
  · rintro ⟨n, hn, k, rfl⟩
    exact ⟨n, hn, _, Submonoid.mem_closure_singleton.mpr ⟨k, rfl⟩, rfl⟩

private lemma h1_le {N P : Submonoid H} {g : H} (h : N ≤ P) (hg : g⁻¹ ∈ P) : locSub N g ≤ P :=
  sup_le h (Submonoid.closure_le.mpr (Set.singleton_subset_iff.mpr hg))

private lemma h1_inv_mem (N : Submonoid H) (g : H) : g⁻¹ ∈ locSub N g :=
  Submonoid.mem_sup_right (Submonoid.subset_closure (Set.mem_singleton _))

lemma LocLE.refl (N : Submonoid H) : LocLE N N :=
  ⟨1, N.one_mem, le_antisymm (le_locSub N 1) (h1_le le_rfl (by simp))⟩

/-- Corrected form of `locSub_locSub`: it needs `a ∈ N` as well as `b ∈ N`. -/
lemma h1_locSub_locSub (N : Submonoid H) (a b : H) (ha : a ∈ N) (hb : b ∈ N) :
    locSub (locSub N a) b = locSub N (a * b) := by
  apply le_antisymm
  · refine h1_le (h1_le (le_locSub _ _) ?_) ?_
    · have h : a⁻¹ = b * (a * b)⁻¹ := by
        rw [mul_inv, mul_left_comm, mul_inv_cancel, mul_one]
      rw [h]
      exact mul_mem (le_locSub _ _ hb) (h1_inv_mem _ _)
    · have h : b⁻¹ = a * (a * b)⁻¹ := by rw [mul_inv, mul_inv_cancel_left]
      rw [h]
      exact mul_mem (le_locSub _ _ ha) (h1_inv_mem _ _)
  · refine h1_le ((le_locSub N a).trans (le_locSub _ b)) ?_
    rw [mul_inv]
    exact mul_mem (le_locSub _ b (h1_inv_mem N a)) (h1_inv_mem _ b)

lemma LocLE.trans {N'' N' N : Submonoid H} (h1 : LocLE N'' N') (h2 : LocLE N' N) :
    LocLE N'' N := by
  obtain ⟨b, hb, rfl⟩ := h1
  obtain ⟨a, ha, rfl⟩ := h2
  obtain ⟨n, hn, k, rfl⟩ := h1_mem.mp hb
  refine ⟨a * n, mul_mem ha hn, ?_⟩
  rw [← h1_locSub_locSub N a n ha hn]
  apply le_antisymm
  · refine h1_le (le_locSub _ _) ?_
    have h : (n * a⁻¹ ^ k)⁻¹ = n⁻¹ * a ^ k := by rw [mul_inv, inv_pow, inv_inv]
    rw [h]
    exact mul_mem (h1_inv_mem _ _) (pow_mem (le_locSub _ _ (le_locSub _ _ ha)) k)
  · refine h1_le (le_locSub _ _) ?_
    have h : n⁻¹ = (n * a⁻¹ ^ k)⁻¹ * a⁻¹ ^ k := by rw [mul_inv, inv_mul_cancel_right]
    rw [h]
    exact mul_mem (h1_inv_mem _ _) (pow_mem (le_locSub _ _ (h1_inv_mem _ _)) k)

lemma flat_monoidAlgebra (R : Type) [CommRing R] (N : Submonoid H) :
    Module.Flat R (MonoidAlgebra R N) :=
  Module.Flat.of_linearEquiv (MonoidAlgebra.coeffLinearEquiv R)

lemma finiteType_monoidAlgebra (R : Type) [CommRing R] (N : Submonoid H) (hN : N.FG) :
    Algebra.FiniteType R (MonoidAlgebra R N) := by
  have : Monoid.FG N := (Monoid.fg_iff_submonoid_fg N).mpr hN
  infer_instance

lemma locSub_fg (N : Submonoid H) (hN : N.FG) (g : H) : (locSub N g).FG :=
  hN.sup ⟨{g⁻¹}, by simp⟩

private lemma h1_inclHom_single (R : Type) [CommRing R] {N N' : Submonoid H} (h : N ≤ N')
    (n : N) (r : R) : inclHom R h (MonoidAlgebra.single n r) =
      MonoidAlgebra.single (Submonoid.inclusion h n) r :=
  MonoidAlgebra.mapDomain_single

/-- The key localization fact: `R[N[1/g]]` is `R[N]` localized at the monomial `g`. -/
lemma isLocalization_locSub (R : Type) [CommRing R] (N : Submonoid H) (g : H) (hg : g ∈ N) :
    letI := (inclHom R (le_locSub N g)).toAlgebra
    IsLocalization.Away (MonoidAlgebra.of R N ⟨g, hg⟩) (MonoidAlgebra R (locSub N g)) := by
  let := (inclHom R (le_locSub N g)).toAlgebra
  have hs : ∀ (n : N) (r : R), algebraMap (MonoidAlgebra R N) (MonoidAlgebra R (locSub N g))
      (MonoidAlgebra.single n r) =
        MonoidAlgebra.single (Submonoid.inclusion (le_locSub N g) n) r :=
    h1_inclHom_single R (le_locSub N g)
  have hG : algebraMap (MonoidAlgebra R N) (MonoidAlgebra R (locSub N g))
      (MonoidAlgebra.of R N ⟨g, hg⟩) =
        MonoidAlgebra.single (Submonoid.inclusion (le_locSub N g) ⟨g, hg⟩) 1 := hs _ _
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · refine isUnit_iff_exists_inv.mpr ⟨MonoidAlgebra.single ⟨g⁻¹, h1_inv_mem N g⟩ 1, ?_⟩
    rw [hG, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def, mul_one]
    congr 1
    exact Subtype.ext (mul_inv_cancel g)
  · intro s
    induction s using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨m, b, hb⟩ := hy
      refine ⟨n + m, a * MonoidAlgebra.of R N ⟨g, hg⟩ ^ m +
        b * MonoidAlgebra.of R N ⟨g, hg⟩ ^ n, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
      ring
    | single m r =>
      obtain ⟨n, hn, k, hk⟩ := h1_mem.mp m.2
      refine ⟨k, MonoidAlgebra.single ⟨n, hn⟩ r, ?_⟩
      rw [hG, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, hs, one_pow, mul_one]
      congr 1
      apply Subtype.ext
      change (m : H) * g ^ k = n
      rw [← hk, inv_pow, inv_mul_cancel_right]
  · intro a b h
    have hab : a = b :=
      MonoidAlgebra.mapDomain_injective (Submonoid.inclusion_injective (le_locSub N g)) h
    exact ⟨0, by rw [hab]⟩

lemma isOpenImmersion_specIncl (R : Type) [CommRing R] {N' N : Submonoid H} (h : LocLE N' N) :
    IsOpenImmersion (specIncl R (le_of_LocLE h)) := by
  obtain ⟨g, hg, rfl⟩ := h
  let := (inclHom R (le_locSub N g)).toAlgebra
  have := isLocalization_locSub R N g hg
  exact IsOpenImmersion.of_isLocalization (S := MonoidAlgebra R (locSub N g))
    (MonoidAlgebra.of R N ⟨g, hg⟩)


/-! ### Section 5 auxiliary: the locally directed diagram of charts -/

lemma h2_specIncl_refl (R : Type) [CommRing R] (N : Submonoid H) :
    specIncl R (le_refl N) = 𝟙 _ := by
  have h : inclHom R (le_refl N) = RingHom.id _ :=
    MonoidAlgebra.mapDomainRingHom_id (R := R) (M := N)
  unfold specIncl
  rw [h]
  exact Spec.map_id _

lemma h2_specIncl_comp (R : Type) [CommRing R] {N N' N'' : Submonoid H} (h1 : N ≤ N')
    (h2 : N' ≤ N'') : specIncl R h2 ≫ specIncl R h1 = specIncl R (h1.trans h2) := by
  have h : inclHom R (h1.trans h2) = (inclHom R h2).comp (inclHom R h1) :=
    MonoidAlgebra.mapDomainRingHom_comp (R := R) (Submonoid.inclusion h2) (Submonoid.inclusion h1)
  unfold specIncl
  rw [h, CommRingCat.ofHom_comp, Spec.map_comp]

/-- The structure morphism of a chart. -/
noncomputable def h2_toBase (R : Type) [CommRing R] (N : Submonoid H) :
    Spec (.of (MonoidAlgebra R N)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R N)))

lemma h2_specIncl_toBase (R : Type) [CommRing R] {N N' : Submonoid H} (h : N ≤ N') :
    specIncl R h ≫ h2_toBase R N = h2_toBase R N' := by
  have e : (inclHom R h).comp (algebraMap R (MonoidAlgebra R N)) =
      algebraMap R (MonoidAlgebra R N') :=
    RingHom.ext fun r => (MonoidAlgebra.mapDomainAlgHom R R (Submonoid.inclusion h)).commutes r
  unfold specIncl h2_toBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e]

lemma h2_range (R : Type) [CommRing R] (N : Submonoid H) (g : H) (hg : g ∈ N) :
    Set.range (PrimeSpectrum.comap (inclHom R (le_locSub N g))) =
      (PrimeSpectrum.basicOpen (MonoidAlgebra.of R N ⟨g, hg⟩) :
        Set (PrimeSpectrum (MonoidAlgebra R N))) := by
  let _ := (inclHom R (le_locSub N g)).toAlgebra
  have := isLocalization_locSub R N g hg
  exact PrimeSpectrum.localization_away_comap_range (MonoidAlgebra R (locSub N g))
    (MonoidAlgebra.of R N ⟨g, hg⟩)

lemma h2_injective (R : Type) [CommRing R] {N' N : Submonoid H} (h : LocLE N' N) :
    Function.Injective (specIncl R (le_of_LocLE h)) :=
  haveI := isOpenImmersion_specIncl R h
  (specIncl R (le_of_LocLE h)).isOpenEmbedding.injective

lemma h2_directed (R : Type) [CommRing R] {K N1 N2 : Submonoid H} (h1 : LocLE N1 K)
    (h2 : LocLE N2 K) (x1 : Spec (.of (MonoidAlgebra R N1))) (x2 : Spec (.of (MonoidAlgebra R N2)))
    (h : specIncl R (le_of_LocLE h1) x1 = specIncl R (le_of_LocLE h2) x2) :
    ∃ (L : Submonoid H) (l1 : LocLE L N1) (l2 : LocLE L N2) (z : Spec (.of (MonoidAlgebra R L))),
      specIncl R (le_of_LocLE l1) z = x1 ∧ specIncl R (le_of_LocLE l2) z = x2 := by
  have key : ∃ (L : Submonoid H) (l1 : LocLE L N1) (l2 : LocLE L N2) (l : LocLE L K)
      (z : Spec (.of (MonoidAlgebra R L))),
      specIncl R (le_of_LocLE l) z = specIncl R (le_of_LocLE h1) x1 := by
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, rfl⟩ := h2
    have hab : a * b ∈ K := K.mul_mem ha hb
    have p1 : PrimeSpectrum.comap (inclHom R (le_locSub K a)) x1 ∈
        PrimeSpectrum.basicOpen (MonoidAlgebra.of R K ⟨a, ha⟩) := by
      rw [← SetLike.mem_coe, ← h2_range R K a ha]
      exact ⟨x1, rfl⟩
    have p2 : PrimeSpectrum.comap (inclHom R (le_locSub K a)) x1 ∈
        PrimeSpectrum.basicOpen (MonoidAlgebra.of R K ⟨b, hb⟩) := by
      rw [← SetLike.mem_coe, ← h2_range R K b hb]
      exact ⟨x2, h.symm⟩
    have e : MonoidAlgebra.of R K ⟨a * b, hab⟩ =
        MonoidAlgebra.of R K ⟨a, ha⟩ * MonoidAlgebra.of R K ⟨b, hb⟩ :=
      map_mul (MonoidAlgebra.of R K) ⟨a, ha⟩ ⟨b, hb⟩
    have p : PrimeSpectrum.comap (inclHom R (le_locSub K a)) x1 ∈
        PrimeSpectrum.basicOpen (MonoidAlgebra.of R K ⟨a * b, hab⟩) := by
      rw [e, PrimeSpectrum.basicOpen_mul]
      exact ⟨p1, p2⟩
    rw [← SetLike.mem_coe, ← h2_range R K (a * b) hab] at p
    obtain ⟨z, hz⟩ := p
    exact ⟨locSub K (a * b), ⟨b, le_locSub _ _ hb, (h1_locSub_locSub K a b ha hb).symm⟩,
      ⟨a, le_locSub _ _ ha, by rw [h1_locSub_locSub K b a hb ha, mul_comm]⟩, ⟨_, hab, rfl⟩, z, hz⟩
  obtain ⟨L, l1, l2, l, z, hz⟩ := key
  refine ⟨L, l1, l2, z, h2_injective R h1 ?_, h2_injective R h2 ?_⟩
  · rw [← Scheme.Hom.comp_apply, h2_specIncl_comp]
    exact hz
  · rw [← Scheme.Hom.comp_apply, h2_specIncl_comp]
    exact hz.trans h

/-- Index category: all localizations of the given submonoids. -/
structure h2_J {ι : Type} (M : ι → Submonoid H) : Type where
  N : Submonoid H
  h : ∃ i, LocLE N (M i)

instance h2_preorder {ι : Type} (M : ι → Submonoid H) : Preorder (h2_J M) where
  le a b := LocLE a.N b.N
  le_refl a := LocLE.refl a.N
  le_trans _ _ _ h1 h2 := LocLE.trans h1 h2

lemma h2_loc {ι : Type} {M : ι → Submonoid H} {a b : h2_J M} (f : a ⟶ b) : LocLE a.N b.N :=
  leOfHom f

/-- The diagram of charts. -/
noncomputable def h2_F (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H) :
    h2_J M ⥤ Scheme.{0} where
  obj a := Spec (.of (MonoidAlgebra R a.N))
  map f := specIncl R (le_of_LocLE (h2_loc f))
  map_id a := h2_specIncl_refl R a.N
  map_comp f g := (h2_specIncl_comp R (le_of_LocLE (h2_loc g)) (le_of_LocLE (h2_loc f))).symm

instance h2_openImm (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H) {a b : h2_J M}
    (f : a ⟶ b) : IsOpenImmersion ((h2_F R M).map f) :=
  isOpenImmersion_specIncl R (h2_loc f)

instance h2_locDir (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H) :
    (h2_F R M ⋙ Scheme.forget).IsLocallyDirected where
  cond {a b c} fi fj xi xj h := by
    obtain ⟨L, l1, l2, z, e1, e2⟩ := h2_directed R (h2_loc fi) (h2_loc fj) xi xj h
    exact ⟨⟨L, a.h.elim fun m hm => ⟨m, l1.trans hm⟩⟩, homOfLE l1, homOfLE l2, z, e1, e2⟩

/-- The structure cocone. -/
noncomputable def h2_cocone (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H) :
    Cocone (h2_F R M) where
  pt := Spec (.of R)
  ι :=
    { app := fun a => h2_toBase R a.N
      naturality := fun _ _ f =>
        (h2_specIncl_toBase R (le_of_LocLE (h2_loc f))).trans (Category.comp_id _).symm }

/-- The structure morphism of the glued scheme. -/
noncomputable def h2_g (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H) :
    colimit (h2_F R M) ⟶ Spec (.of R) :=
  colimit.desc (h2_F R M) (h2_cocone R M)

lemma h2_local (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H)
    (P : MorphismProperty Scheme.{0})
    {Q : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    (hQ : ∀ a : h2_J M, Q (algebraMap R (MonoidAlgebra R a.N))) : P (h2_g R M) := by
  refine (IsZariskiLocalAtSource.iff_of_openCover
    (Scheme.IsLocallyDirected.openCover (h2_F R M))).mpr fun a => ?_
  have e : colimit.ι (h2_F R M) a ≫ h2_g R M = h2_toBase R a.N :=
    colimit.ι_desc (h2_cocone R M) a
  have : P (h2_toBase R a.N) := (HasRingHomProperty.Spec_iff (P := P)).mpr (hQ a)
  rw [← e] at this
  exact this

lemma h2_w (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H) {a b : h2_J M}
    (h : LocLE a.N b.N) :
    specIncl R (le_of_LocLE h) ≫ colimit.ι (h2_F R M) b = colimit.ι (h2_F R M) a :=
  colimit.w (h2_F R M) (homOfLE h : a ⟶ b)

/-- The chart attached to `M i`. -/
noncomputable def h2_phi (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H) (i : ι) :
    Spec (.of (MonoidAlgebra R (M i))) ⟶ colimit (h2_F R M) :=
  colimit.ι (h2_F R M) ⟨M i, i, LocLE.refl _⟩

lemma h2_cover (R : Type) [CommRing R] {ι : Type} (M : ι → Submonoid H)
    (y : (colimit (h2_F R M) : Scheme.{0})) : ∃ i, ∃ x, h2_phi R M i x = y := by
  obtain ⟨a, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (h2_F R M) y
  obtain ⟨i, hi⟩ := a.h
  refine ⟨i, specIncl R (le_of_LocLE hi) x, ?_⟩
  have w := h2_w R M (a := a) (b := ⟨M i, i, LocLE.refl _⟩) hi
  rw [← w]
  rfl

lemma h2_quasiCompact (R : Type) [CommRing R] {ι : Type} [Finite ι] (M : ι → Submonoid H) :
    QuasiCompact (h2_g R M) := by
  rw [quasiCompact_iff_compactSpace]
  refine ⟨?_⟩
  have e : (Set.univ : Set (colimit (h2_F R M) : Scheme.{0})) =
      ⋃ i, Set.range (h2_phi R M i) := by
    refine (Set.eq_univ_of_forall fun y => ?_).symm
    obtain ⟨i, x, hx⟩ := h2_cover R M y
    exact Set.mem_iUnion.mpr ⟨i, x, hx⟩
  rw [e]
  exact isCompact_iUnion fun i => isCompact_range (h2_phi R M i).continuous

/-! ### Section 5 interface: the glued flat scheme -/

/-- Main output of section 5. `φ i` is the chart `Spec R[M i] ⟶ Y`. -/
theorem exists_glued (R : Type) [CommRing R] {ι : Type} [Finite ι] (M : ι → Submonoid H)
    (hM : ∀ i, (M i).FG) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of R))
      (φ : ∀ i, Spec (.of (MonoidAlgebra R (M i))) ⟶ Y),
      Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      (∀ i, IsOpenImmersion (φ i)) ∧
      (∀ y : Y, ∃ i, ∃ x, φ i x = y) ∧
      (∀ i j (N : Submonoid H) (hi : LocLE N (M i)) (hj : LocLE N (M j)),
        specIncl R (le_of_LocLE hi) ≫ φ i = specIncl R (le_of_LocLE hj) ≫ φ j) ∧
      (∀ i j (x : Spec (.of (MonoidAlgebra R (M i)))) (y : Spec (.of (MonoidAlgebra R (M j)))),
        φ i x = φ j y →
          ∃ (N : Submonoid H) (hi : LocLE N (M i)) (hj : LocLE N (M j))
            (z : Spec (.of (MonoidAlgebra R N))),
            specIncl R (le_of_LocLE hi) z = x ∧ specIncl R (le_of_LocLE hj) z = y) := by
  refine ⟨colimit (h2_F R M), h2_g R M, h2_phi R M, ?_, ?_, h2_quasiCompact R M, ?_,
    h2_cover R M, ?_, ?_⟩
  · refine h2_local R M @Flat fun a => ?_
    exact RingHom.flat_algebraMap_iff.mpr (flat_monoidAlgebra R a.N)
  · refine h2_local R M @LocallyOfFiniteType fun a => ?_
    refine RingHom.finiteType_algebraMap.mpr (finiteType_monoidAlgebra R a.N ?_)
    obtain ⟨i, g, _, hg⟩ := a.h
    rw [hg]
    exact locSub_fg _ (hM i) g
  · intro i
    exact inferInstanceAs (IsOpenImmersion (colimit.ι (h2_F R M) ⟨M i, i, LocLE.refl _⟩))
  · intro i j N hi hj
    exact (h2_w R M (a := ⟨N, i, hi⟩) (b := ⟨M i, i, LocLE.refl _⟩) hi).trans
      (h2_w R M (a := ⟨N, i, hi⟩) (b := ⟨M j, j, LocLE.refl _⟩) hj).symm
  · intro i j x y hxy
    obtain ⟨k, fi, fj, z, h1, h2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (h2_F R M)
      (i := ⟨M i, i, LocLE.refl _⟩) (j := ⟨M j, j, LocLE.refl _⟩)).mp hxy
    exact ⟨k.N, h2_loc fi, h2_loc fj, z, h1, h2⟩


lemma krull_fg {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] (Hs : Subgroup Kˣ) (hH : Hs.FG) :
    Submonoid.FG
      ({ carrier := { u : Hs | (u.1 : K) ∈ Set.range (algebraMap A K) }
         one_mem' := ⟨1, by simp⟩
         mul_mem' := by
           rintro a b ⟨r1, hr1⟩ ⟨r2, hr2⟩
           exact ⟨r1 * r2, by simp [Units.val_mul, hr1, hr2]⟩ } : Submonoid Hs) :=
  submonoid_fg_of_isIntegrallyClosed (A := A) (K := K) Hs hH


lemma h4_compat {X Y : Scheme.{0}} (U U' : X.Opens)
    (g : U.toScheme ⟶ Y) (g' : U'.toScheme ⟶ Y)
    (hG : ∀ x : X, x ∈ U → x ∈ U' →
      ∃ (W : X.Opens) (hW : W ≤ U) (hW' : W ≤ U'), x ∈ W ∧
        X.homOfLE hW ≫ g = X.homOfLE hW' ≫ g') :
    pullback.fst U.ι U'.ι ≫ g = pullback.snd U.ι U'.ι ≫ g' := by
  apply Scheme.hom_ext_of_forall
  intro x
  have h1 : (pullback.fst U.ι U'.ι ≫ U.ι) x ∈ U := by
    rw [Scheme.Hom.comp_apply]
    exact (pullback.fst U.ι U'.ι x).2
  have h2 : (pullback.fst U.ι U'.ι ≫ U.ι) x ∈ U' := by
    rw [pullback.condition, Scheme.Hom.comp_apply]
    exact (pullback.snd U.ι U'.ι x).2
  obtain ⟨W, hW, hW', hxW, h⟩ := hG _ h1 h2
  let O := (pullback.fst U.ι U'.ι ≫ U.ι) ⁻¹ᵁ W
  let t : O.toScheme ⟶ W.toScheme := (pullback.fst U.ι U'.ι ≫ U.ι).resLE W O le_rfl
  have ht : t ≫ W.ι = O.ι ≫ pullback.fst U.ι U'.ι ≫ U.ι := Scheme.Hom.resLE_comp_ι _ _
  have e1 : O.ι ≫ pullback.fst U.ι U'.ι = t ≫ X.homOfLE hW := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, ht]
  have e2 : O.ι ≫ pullback.snd U.ι U'.ι = t ≫ X.homOfLE hW' := by
    rw [← cancel_mono U'.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, ht,
      pullback.condition]
  refine ⟨O, hxW, ?_⟩
  rw [← Category.assoc, e1, ← Category.assoc, e2, Category.assoc, Category.assoc, h]

lemma h4_glue {X Y : Scheme.{0}} {ι : Type} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (g : ∀ i, (U i).toScheme ⟶ Y)
    (hG : ∀ i j (x : X), x ∈ U i → x ∈ U j →
      ∃ (W : X.Opens) (hWi : W ≤ U i) (hWj : W ≤ U j), x ∈ W ∧
        X.homOfLE hWi ≫ g i = X.homOfLE hWj ≫ g j) :
    ∃ f : X ⟶ Y, ∀ i, (U i).ι ≫ f = g i := by
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U hcov
  have hc : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j :=
    fun i j ↦ h4_compat (U i) (U j) (g i) (g j) (hG i j)
  exact ⟨𝒰.glueMorphisms g hc, fun i ↦ 𝒰.ι_glueMorphisms g hc i⟩

lemma h4_restrict {X Y V : Scheme.{0}} (f : X ⟶ Y) (U : X.Opens) (φ : V ⟶ Y)
    [IsOpenImmersion φ] (e : U.toScheme ⟶ V) [IsClosedImmersion e]
    (hf : U.ι ≫ f = e ≫ φ) (hU : f ⁻¹ᵁ φ.opensRange = U) :
    IsClosedImmersion (f ∣_ φ.opensRange) := by
  have h : f.resLE φ.opensRange U hU.ge = e ≫ φ.isoOpensRange.hom := by
    rw [← cancel_mono φ.opensRange.ι, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Scheme.Hom.isoOpensRange_hom_ι, hf]
  have h' : IsClosedImmersion (f.resLE φ.opensRange U hU.ge) := by
    rw [h]
    infer_instance
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  exact (Scheme.Hom.resLE_congr f hU.ge rfl hU.symm @IsClosedImmersion).mp h'

theorem sec6_closedImmersion {X Y : Scheme.{0}} {ι : Type} [Finite ι]
    (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (V : ι → Scheme.{0}) (φ : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (φ i)]
    (hφcov : ∀ y : Y, ∃ i, ∃ x, φ i x = y)
    (e : ∀ i, (U i).toScheme ⟶ V i) [∀ i, IsClosedImmersion (e i)]
    (hG : ∀ i j (x : X), x ∈ U i → x ∈ U j →
      ∃ (W : X.Opens) (hWi : W ≤ U i) (hWj : W ≤ U j), x ∈ W ∧
        X.homOfLE hWi ≫ e i ≫ φ i = X.homOfLE hWj ≫ e j ≫ φ j)
    (hP : ∀ i j (x : (U i).toScheme) (y : V j), φ i (e i x) = φ j y → (U i).ι x ∈ U j) :
    ∃ f : X ⟶ Y, IsClosedImmersion f := by
  obtain ⟨f, hf⟩ := h4_glue U hcov (fun i ↦ e i ≫ φ i) hG
  have hfx : ∀ i (x : (U i).toScheme), f ((U i).ι x) = φ i (e i x) := by
    intro i x
    rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
  refine ⟨f, IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y ↦ ?_⟩
  obtain ⟨j, v, hv⟩ := hφcov y
  refine ⟨(φ j).opensRange, ⟨v, hv⟩, h4_restrict f (U j) (φ j) (e j) (hf j) ?_⟩
  ext x
  constructor
  · rintro ⟨w, hw⟩
    have hx : x ∈ ⨆ i, U i := hcov ▸ trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact hP i j ⟨x, hi⟩ w ((hfx i ⟨x, hi⟩).symm.trans hw.symm)
  · intro hx
    exact ⟨e j ⟨x, hx⟩, (hfx j ⟨x, hx⟩).symm⟩


/-- A ring map whose image lies in that of an injective ring map factors through it. -/
lemma h5_factor {A B K : Type*} [CommRing A] [CommRing B] [CommRing K] (i : A →+* K) (j : B →+* K)
    (hi : Function.Injective i) (h : ∀ b, ∃ a, i a = j b) : ∃ ψ : B →+* A, i.comp ψ = j := by
  choose g hg using h
  refine ⟨{ toFun := g
            map_one' := hi (by simp [hg])
            map_zero' := hi (by simp [hg])
            map_mul' := fun x y => hi (by simp [hg])
            map_add' := fun x y => hi (by simp [hg]) }, ?_⟩
  ext b
  exact hg b

lemma h5_isDominant {A K : CommRingCat.{0}} (i : A ⟶ K) (hi : Function.Injective i.hom) :
    IsDominant (Spec.map i) := by
  refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i.hom).2 ?_⟩
  rw [(RingHom.injective_iff_ker_eq_bot i.hom).1 hi]
  exact bot_le

lemma h5_le_of_range_le (X : Scheme.{0}) [IsIntegral X] [X.IsSeparated] (V V' : X.Opens)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') [Nonempty V] [Nonempty V']
    (h : Set.range (algebraMap Γ(X, V') X.functionField) ⊆
      Set.range (algebraMap Γ(X, V) X.functionField)) : V ≤ V' := by
  have hinj : Function.Injective (X.germToFunctionField V).hom :=
    X.germToFunctionField_injective V
  obtain ⟨ψ, hψ⟩ := h5_factor (X.germToFunctionField V).hom (X.germToFunctionField V').hom hinj
    (fun b => h ⟨b, rfl⟩)
  have hψ' : CommRingCat.ofHom ψ ≫ X.germToFunctionField V = X.germToFunctionField V' :=
    CommRingCat.hom_ext hψ
  have := h5_isDominant (X.germToFunctionField V) hinj
  have key : hV.fromSpec = Spec.map (CommRingCat.ofHom ψ) ≫ hV'.fromSpec := by
    refine ext_of_isDominant (Spec.map (X.germToFunctionField V)) ?_
    rw [← Spec.map_comp_assoc, hψ']
    exact (hV.fromSpecStalk_eq_fromSpecStalk _).trans (hV'.fromSpecStalk_eq_fromSpecStalk _).symm
  intro x hx
  have hx' : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  have : hV.fromSpec y ∈ Set.range hV'.fromSpec := by
    rw [key, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  rw [hV'.range_fromSpec] at this
  exact this

theorem affine_eq_of_range_eq (X : Scheme.{0}) [IsIntegral X] [X.IsSeparated] (V V' : X.Opens)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') [Nonempty V] [Nonempty V']
    (h : Set.range (algebraMap Γ(X, V) X.functionField) =
      Set.range (algebraMap Γ(X, V') X.functionField)) : V = V' :=
  le_antisymm (h5_le_of_range_le X V V' hV hV' h.ge) (h5_le_of_range_le X V' V hV' hV h.le)

lemma h5_range_away {A B K : Type*} [CommRing A] [CommRing B] [CommRing K] [Algebra A B] (a : A)
    [IsLocalization.Away a B] (i : A →+* K) (j : B →+* K)
    (hij : ∀ r, j (algebraMap A B r) = i r) :
    Set.range j = { x | ∃ n : ℕ, x * i a ^ n ∈ Set.range i } := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨r, ⟨-, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers a) z
    refine ⟨n, r, ?_⟩
    have := congrArg j hr
    simpa [hij] using this.symm
  · rintro ⟨n, r, hr⟩
    have hu : IsUnit (i a) := by
      rw [← hij]
      exact (IsLocalization.Away.algebraMap_isUnit a).map j
    refine ⟨IsLocalization.mk' B r (⟨a ^ n, n, rfl⟩ : Submonoid.powers a), (hu.pow n).mul_right_cancel ?_⟩
    rw [← hr, ← hij a, ← map_pow, ← map_mul, ← hij r, ← map_pow]
    exact congrArg j (IsLocalization.mk'_spec B r (⟨a ^ n, n, rfl⟩ : Submonoid.powers a))

theorem range_basicOpen (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (hU : IsAffineOpen U)
    (a : Γ(X, U)) [Nonempty (X.basicOpen a)] [Nonempty U] :
    Set.range (algebraMap Γ(X, X.basicOpen a) X.functionField) =
      { x | ∃ n : ℕ, x * algebraMap Γ(X, U) X.functionField a ^ n ∈
        Set.range (algebraMap Γ(X, U) X.functionField) } := by
  have := hU.isLocalization_basicOpen a
  exact h5_range_away a (algebraMap Γ(X, U) X.functionField)
    (algebraMap Γ(X, X.basicOpen a) X.functionField)
    (fun r => X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le a)) _ _ r)

lemma h5_props_of_smooth (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] (σ : ZMod p →+* S)
    (hσ : σ.Smooth) : ((p : ℕ) : S) = 0 ∧ Algebra.FiniteType ℤ S ∧
      ∀ (q : Ideal S) [q.IsPrime],
        IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let := σ.toAlgebra
  have : Algebra.Smooth (ZMod p) S := hσ
  refine ⟨?_, ?_, fun q _ => normal_atPrime_of_smooth_field (ZMod p) S q⟩
  · rw [← map_natCast σ p, ZMod.natCast_self, map_zero]
  · have : Algebra.FinitePresentation (ZMod p) S := Algebra.Smooth.finitePresentation
    have : Module.Finite ℤ (ZMod p) := Module.Finite.of_surjective
      (Int.castAddHom (ZMod p)).toIntLinearMap ZMod.intCast_surjective
    exact Algebra.FiniteType.trans (S := ZMod p) inferInstance inferInstance

theorem smooth_affine_props (p : ℕ) [Fact p.Prime] (X : Scheme.{0})
    (f : X ⟶ Spec (.of (ZMod p))) [Smooth f] (U : X.affineOpens) :
    ((p : ℕ) : Γ(X, U)) = 0 ∧ Algebra.FiniteType ℤ Γ(X, U) ∧
      ∀ (q : Ideal Γ(X, U)) [q.IsPrime],
        IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  have h1 := f.smooth_appLE (isAffineOpen_top _) U.2 le_top
  have h2 : (Scheme.ΓSpecIso (.of (ZMod p))).inv.hom.Smooth :=
    .of_bijective (Scheme.ΓSpecIso (.of (ZMod p))).symm.commRingCatIsoToRingEquiv.bijective
  exact h5_props_of_smooth p Γ(X, U) _ (h2.comp h1)


section h6alg

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- Elements of `Hs` which lie in the image of `A`. -/
def h6_M (A : Type) {K : Type} [CommRing A] [Field K] [Algebra A K] (Hs : Subgroup Kˣ) :
    Submonoid Hs :=
  { carrier := { u : Hs | (u.1 : K) ∈ Set.range (algebraMap A K) }
    one_mem' := ⟨1, by simp⟩
    mul_mem' := by
      rintro a b ⟨r1, hr1⟩ ⟨r2, hr2⟩
      exact ⟨r1 * r2, by simp [Units.val_mul, hr1, hr2]⟩ }

lemma h6_mem (Hs : Subgroup Kˣ) (u : Hs) :
    u ∈ h6_M A Hs ↔ (u.1 : K) ∈ Set.range (algebraMap A K) := Iff.rfl

/-- The preimage in `A` of an element of `N`. -/
noncomputable def h6_sec (hinj : Function.Injective (algebraMap A K)) {Hs : Subgroup Kˣ}
    (N : Submonoid Hs) (h : N ≤ h6_M A Hs) : N →* A where
  toFun u := ((h6_mem Hs u.1).mp (h u.2)).choose
  map_one' := hinj (by
    rw [((h6_mem Hs (1 : N).1).mp (h (1 : N).2)).choose_spec, map_one]
    simp)
  map_mul' u v := hinj (by
    rw [((h6_mem Hs (u * v).1).mp (h (u * v).2)).choose_spec, map_mul,
      ((h6_mem Hs u.1).mp (h u.2)).choose_spec, ((h6_mem Hs v.1).mp (h v.2)).choose_spec]
    simp)

lemma h6_sec_spec (hinj : Function.Injective (algebraMap A K)) {Hs : Subgroup Kˣ}
    (N : Submonoid Hs) (h : N ≤ h6_M A Hs) (u : N) :
    algebraMap A K (h6_sec hinj N h u) = (u.1.1 : K) :=
  ((h6_mem Hs u.1).mp (h u.2)).choose_spec

/-- The chart ring map. -/
noncomputable def h6_psi (hinj : Function.Injective (algebraMap A K)) {R : Type} [CommRing R]
    (r : R →+* A) {Hs : Subgroup Kˣ}
    (N : Submonoid Hs) (h : N ≤ h6_M A Hs) : MonoidAlgebra R N →+* A :=
  MonoidAlgebra.liftNCRingHom r (h6_sec hinj N h) (fun _ _ => Commute.all _ _)

lemma h6_psi_spec (hinj : Function.Injective (algebraMap A K)) {R : Type} [CommRing R]
    (r : R →+* A) {Hs : Subgroup Kˣ}
    (N : Submonoid Hs) (h : N ≤ h6_M A Hs) (u : N) :
    algebraMap A K (h6_psi hinj r N h (MonoidAlgebra.single u 1)) = (u.1.1 : K) := by
  rw [h6_psi, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul, h6_sec_spec]

lemma h6_hom_ext {n : ℕ} {N B : Type} [CommMonoid N] [CommRing B]
    (f g : MonoidAlgebra (ZMod n) N →+* B)
    (h : ∀ u, f (MonoidAlgebra.single u 1) = g (MonoidAlgebra.single u 1)) : f = g :=
  MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext h)

lemma h6_psi_surj (hinj : Function.Injective (algebraMap A K)) {R : Type} [CommRing R]
    (r : R →+* A) {Hs : Subgroup Kˣ}
    (hgen : ∀ S : Subring K, (∀ u ∈ h6_M A Hs, (u.1 : K) ∈ S) →
      ∀ c : A, algebraMap A K c ∈ S) :
    Function.Surjective (h6_psi hinj r (h6_M A Hs) le_rfl) := by
  intro c
  obtain ⟨m, hm⟩ := hgen ((algebraMap A K).comp (h6_psi hinj r (h6_M A Hs) le_rfl)).range
    (fun u hu => ⟨MonoidAlgebra.single ⟨u, hu⟩ 1, h6_psi_spec hinj r _ _ ⟨u, hu⟩⟩) c
  exact ⟨m, hinj hm⟩

lemma h6_mem_locSub {G : Type} [CommGroup G] (N : Submonoid G) (g v : G) :
    v ∈ locSub N g ↔ ∃ n : ℕ, v * g ^ n ∈ N := by
  rw [locSub, Submonoid.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact ⟨n, by simpa using hy⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, hn, (g⁻¹) ^ n, Submonoid.mem_closure_singleton.mpr ⟨n, rfl⟩, by simp⟩

lemma h6_finite_gen [Algebra.FiniteType ℤ A] :
    ∃ T : Set Kˣ, T.Finite ∧ ∀ Hs : Subgroup Kˣ, T ⊆ Hs → ∀ S : Subring K,
      (∀ u ∈ h6_M A Hs, (u.1 : K) ∈ S) → ∀ c : A, algebraMap A K c ∈ S := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℤ A).out
  refine ⟨Units.val ⁻¹' (algebraMap A K '' (s : Set A)),
    (s.finite_toSet.image _).preimage Units.val_injective.injOn, ?_⟩
  intro Hs hT S hS c
  have hc : c ∈ Algebra.adjoin ℤ (s : Set A) := hs ▸ Algebra.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    by_cases h0 : algebraMap A K x = 0
    · rw [h0]; exact S.zero_mem
    · exact hS ⟨Units.mk0 _ h0, hT ⟨x, hx, rfl⟩⟩ ⟨x, rfl⟩
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy

lemma h6_zmod {n : ℕ} (h : (n : A) = 0) : Nonempty (ZMod n →+* A) :=
  ⟨ZMod.castHom (ringChar.dvd h) A⟩

end h6alg

section h6sch

variable (X : Scheme.{0}) [IsIntegral X]

lemma h6_inj (U : X.Opens) [Nonempty U] :
    Function.Injective (algebraMap Γ(X, U) X.functionField) :=
  X.germToFunctionField_injective U

lemma h6_alg_res {W U : X.Opens} [Nonempty W] [Nonempty U] (h : W ≤ U) (s : Γ(X, U)) :
    algebraMap Γ(X, W) X.functionField ((X.presheaf.map (homOfLE h).op).hom s) =
      algebraMap Γ(X, U) X.functionField s :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ s

lemma h6_M_mono (Hs : Subgroup (X.functionField)ˣ) {W U : X.Opens} [Nonempty W] [Nonempty U]
    (h : W ≤ U) : h6_M Γ(X, U) Hs ≤ h6_M Γ(X, W) Hs := by
  rintro u ⟨s, hs⟩
  exact ⟨_, (h6_alg_res X h s).trans hs⟩

/-- The map from an open to the spectrum of a monoid algebra. -/
noncomputable def h6_chi {n : ℕ} {Hs : Subgroup (X.functionField)ˣ} (U : X.Opens) [Nonempty U]
    (r : ZMod n →+* Γ(X, U)) (N : Submonoid Hs) (h : N ≤ h6_M Γ(X, U) Hs) :
    U.toScheme ⟶ Spec (.of (MonoidAlgebra (ZMod n) N)) :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (h6_psi (h6_inj X U) r N h))

lemma h6_chi_res {n : ℕ} {Hs : Subgroup (X.functionField)ˣ} {W U : X.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U)
    (r : ZMod n →+* Γ(X, U)) (r' : ZMod n →+* Γ(X, W)) (N : Submonoid Hs)
    (h : N ≤ h6_M Γ(X, U) Hs) (h' : N ≤ h6_M Γ(X, W) Hs) :
    X.homOfLE hWU ≫ h6_chi X U r N h = h6_chi X W r' N h' := by
  have e : CommRingCat.ofHom (h6_psi (h6_inj X U) r N h) ≫ X.presheaf.map (homOfLE hWU).op =
      CommRingCat.ofHom (h6_psi (h6_inj X W) r' N h') := by
    apply CommRingCat.hom_ext
    apply h6_hom_ext
    intro u
    apply h6_inj X W
    exact ((h6_alg_res X hWU _).trans (h6_psi_spec (h6_inj X U) r N h u)).trans
      (h6_psi_spec (h6_inj X W) r' N h' u).symm
  rw [h6_chi, h6_chi, ← e, Spec.map_comp, ← Category.assoc, ← Category.assoc,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map]

lemma h6_inclHom_single {G : Type} [CommGroup G] (R : Type) [CommRing R] {N N' : Submonoid G}
    (h : N ≤ N') (n : N) (r : R) : inclHom R h (MonoidAlgebra.single n r) =
      MonoidAlgebra.single (Submonoid.inclusion h n) r :=
  MonoidAlgebra.mapDomain_single

lemma h6_chi_incl {n : ℕ} {Hs : Subgroup (X.functionField)ˣ} (W : X.Opens) [Nonempty W]
    (r : ZMod n →+* Γ(X, W)) {N N' : Submonoid Hs} (hN : N ≤ N')
    (h : N ≤ h6_M Γ(X, W) Hs) (h' : N' ≤ h6_M Γ(X, W) Hs) :
    h6_chi X W r N' h' ≫ specIncl (ZMod n) hN = h6_chi X W r N h := by
  have e : CommRingCat.ofHom (inclHom (ZMod n) hN) ≫
      CommRingCat.ofHom (h6_psi (h6_inj X W) r N' h') =
      CommRingCat.ofHom (h6_psi (h6_inj X W) r N h) := by
    apply CommRingCat.hom_ext
    apply h6_hom_ext
    intro u
    apply h6_inj X W
    refine Eq.trans ?_ (h6_psi_spec (h6_inj X W) r N h u).symm
    refine Eq.trans ?_ (h6_psi_spec (h6_inj X W) r N' h' (Submonoid.inclusion hN u))
    rw [← h6_inclHom_single]
    rfl
  rw [h6_chi, h6_chi, specIncl, ← e, Spec.map_comp, Category.assoc]

lemma h6_loc (Hs : Subgroup (X.functionField)ˣ) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a : Γ(X, U)) (W : X.Opens) (hW : W = X.basicOpen a) [Nonempty W] (u : Hs)
    (hu : (u.1 : X.functionField) = algebraMap Γ(X, U) X.functionField a) :
    h6_M Γ(X, W) Hs = locSub (h6_M Γ(X, U) Hs) u := by
  subst hW
  ext v
  rw [h6_mem_locSub]
  have h := range_basicOpen X U hU a
  constructor
  · intro hv
    have hv' : (v.1 : X.functionField) ∈
        Set.range (algebraMap Γ(X, X.basicOpen a) X.functionField) := hv
    rw [h] at hv'
    obtain ⟨n, c, hc⟩ := hv'
    refine ⟨n, c, hc.trans ?_⟩
    simp [hu]
  · rintro ⟨n, c, hc⟩
    have : (v.1 : X.functionField) ∈
        Set.range (algebraMap Γ(X, X.basicOpen a) X.functionField) := by
      rw [h]
      refine ⟨n, c, hc.trans ?_⟩
      simp [hu]
    exact this

lemma h6_closed {n : ℕ} {Hs : Subgroup (X.functionField)ˣ} (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (r : ZMod n →+* Γ(X, U))
    (hgen : ∀ S : Subring X.functionField, (∀ u ∈ h6_M Γ(X, U) Hs, (u.1 : X.functionField) ∈ S) →
      ∀ c : Γ(X, U), algebraMap Γ(X, U) X.functionField c ∈ S) :
    IsClosedImmersion (h6_chi X U r (h6_M Γ(X, U) Hs) le_rfl) := by
  have h1 : IsIso U.toSpecΓ := by
    rw [← hU.isoSpec_hom]
    infer_instance
  have h2 : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (h6_psi (h6_inj X U) r (h6_M Γ(X, U) Hs) le_rfl))) :=
    IsClosedImmersion.spec_of_surjective _ (h6_psi_surj (h6_inj X U) r hgen)
  rw [h6_chi]
  infer_instance

lemma h6_mem_basic {n : ℕ} {Hs : Subgroup (X.functionField)ˣ} (U : X.Opens)
    [Nonempty U] (r : ZMod n →+* Γ(X, U)) (N : Submonoid Hs) (h : N ≤ h6_M Γ(X, U) Hs)
    (x : U.toScheme) (u : N) (a : Γ(X, U))
    (hu : algebraMap Γ(X, U) X.functionField a = (u.1.1 : X.functionField))
    (hx : (MonoidAlgebra.single u 1 : MonoidAlgebra (ZMod n) N) ∉
      (show PrimeSpectrum (MonoidAlgebra (ZMod n) N) from h6_chi X U r N h x).asIdeal) :
    U.ι x ∈ X.basicOpen a := by
  have e : h6_psi (h6_inj X U) r N h (MonoidAlgebra.single u 1) = a :=
    h6_inj X U ((h6_psi_spec (h6_inj X U) r N h u).trans hu.symm)
  have h1 : x ∈ U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
    rw [← e]
    exact hx
  rw [Scheme.Opens.toSpecΓ_preimage_basicOpen] at h1
  exact h1

lemma h6_specIncl_unit {G : Type} [CommGroup G] (R : Type) [CommRing R] (N N' : Submonoid G)
    (g : G) (hg : g ∈ N) (hN' : N' = locSub N g) (h : N ≤ N')
    (z : Spec (.of (MonoidAlgebra R N'))) :
    (MonoidAlgebra.single (⟨g, hg⟩ : N) 1 : MonoidAlgebra R N) ∉
      (show PrimeSpectrum (MonoidAlgebra R N) from specIncl R h z).asIdeal := by
  intro hz
  have hz' : inclHom R h (MonoidAlgebra.single (⟨g, hg⟩ : N) 1) ∈
      (show PrimeSpectrum (MonoidAlgebra R N') from z).asIdeal := hz
  have hinv : g⁻¹ ∈ N' := by
    rw [hN', h6_mem_locSub]
    exact ⟨1, by simp⟩
  refine (show PrimeSpectrum (MonoidAlgebra R N') from z).2.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hz' ?_)
  rw [h6_inclHom_single]
  refine IsUnit.of_mul_eq_one (MonoidAlgebra.single (⟨g⁻¹, hinv⟩ : N') 1) ?_
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def, mul_one]
  congr 1
  exact Subtype.ext (mul_inv_cancel g)

lemma h6_range_le {Hs : Subgroup (X.functionField)ˣ} (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U]
    (hgen : ∀ S : Subring X.functionField, (∀ u ∈ h6_M Γ(X, U) Hs, (u.1 : X.functionField) ∈ S) →
      ∀ c : Γ(X, U), algebraMap Γ(X, U) X.functionField c ∈ S)
    (a : Γ(X, U)) [Nonempty (X.basicOpen a)] (u : Hs)
    (hu : (u.1 : X.functionField) = algebraMap Γ(X, U) X.functionField a)
    (V : X.Opens) [Nonempty V] (hV : locSub (h6_M Γ(X, U) Hs) u ≤ h6_M Γ(X, V) Hs) :
    Set.range (algebraMap Γ(X, X.basicOpen a) X.functionField) ⊆
      Set.range (algebraMap Γ(X, V) X.functionField) := by
  rw [range_basicOpen X U hU a]
  rintro x ⟨n, c, hc⟩
  have h1 : algebraMap Γ(X, U) X.functionField c ∈ (algebraMap Γ(X, V) X.functionField).range :=
    hgen _ (fun v hv => hV (le_locSub _ _ hv)) c
  have h2 : u⁻¹ ∈ locSub (h6_M Γ(X, U) Hs) u := by
    rw [h6_mem_locSub]
    exact ⟨1, by simp⟩
  have h3 : ((u⁻¹ : Hs).1 : X.functionField) ∈ (algebraMap Γ(X, V) X.functionField).range :=
    hV h2
  have h4 : x = algebraMap Γ(X, U) X.functionField c * ((u⁻¹ : Hs).1 : X.functionField) ^ n := by
    rw [hc, ← hu, mul_assoc, ← mul_pow]
    simp
  have h5 := Subring.mul_mem _ h1 (Subring.pow_mem _ h3 n)
  rw [← h4] at h5
  exact h5

lemma h6_ne_zero {U : X.Opens} [Nonempty U] (a : Γ(X, U)) (x : X) (hx : x ∈ X.basicOpen a) :
    algebraMap Γ(X, U) X.functionField a ≠ 0 := by
  intro h
  have h0 : a = 0 := h6_inj X U (h.trans (map_zero _).symm)
  rw [h0, Scheme.basicOpen_zero] at hx
  exact hx

lemma h6_nonempty_basicOpen {U : X.Opens} [Nonempty U] (a : Γ(X, U))
    (h : algebraMap Γ(X, U) X.functionField a ≠ 0) : Nonempty (X.basicOpen a) := by
  by_contra hne
  apply h
  have : X.basicOpen a = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact (hne ⟨⟨x, hx⟩⟩).elim
  rw [(basicOpen_eq_bot_iff a).mp this, map_zero]

lemma h6_pairs [X.IsSeparated] (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [Nonempty U] [Nonempty V] :
    ∃ T : Set (X.functionField)ˣ, T.Finite ∧ ∀ x ∈ U ⊓ V, ∃ (a : Γ(X, U)) (b : Γ(X, V)),
      X.basicOpen a = X.basicOpen b ∧ x ∈ X.basicOpen a ∧
      ∃ u ∈ T, ∃ v ∈ T, (u : X.functionField) = algebraMap Γ(X, U) X.functionField a ∧
        (v : X.functionField) = algebraMap Γ(X, V) X.functionField b := by
  have hc : IsCompact ((U : Set X) ∩ (V : Set X)) :=
    hU.isCompact.inter_of_isOpen hV.isCompact U.isOpen V.isOpen
  choose a b hab hx using fun (x : X) (hx : x ∈ (U : Set X) ∩ (V : Set X)) =>
    exists_basicOpen_le_affine_inter hU hV x hx
  obtain ⟨t, ht⟩ := hc.elim_nhds_subcover' (fun x hx' => (X.basicOpen (a x hx') : Set X))
    (fun x hx' => (X.basicOpen (a x hx')).isOpen.mem_nhds (hx x hx'))
  refine ⟨Units.val ⁻¹'
    (((fun y : ((U : Set X) ∩ (V : Set X) : Set X) =>
        algebraMap Γ(X, U) X.functionField (a y.1 y.2)) '' (t : Set _)) ∪
     ((fun y : ((U : Set X) ∩ (V : Set X) : Set X) =>
        algebraMap Γ(X, V) X.functionField (b y.1 y.2)) '' (t : Set _))),
    ((t.finite_toSet.image _).union (t.finite_toSet.image _)).preimage
      Units.val_injective.injOn, ?_⟩
  intro x hxUV
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hxUV)
  have hxa : x ∈ X.basicOpen (a y.1 y.2) := hxy
  have hxb : x ∈ X.basicOpen (b y.1 y.2) := hab y.1 y.2 ▸ hxa
  exact ⟨a y.1 y.2, b y.1 y.2, hab _ _, hxa,
    Units.mk0 _ (h6_ne_zero X _ x hxa), Or.inl ⟨y, hy, rfl⟩,
    Units.mk0 _ (h6_ne_zero X _ x hxb), Or.inr ⟨y, hy, rfl⟩, rfl, rfl⟩

omit [IsIntegral X] in
lemma h6_cover [CompactSpace X] : ∃ (ι : Type) (_ : Finite ι) (U : ι → X.Opens),
    (∀ i, IsAffineOpen (U i)) ∧ (∀ i, Nonempty (U i)) ∧ ⨆ i, U i = ⊤ := by
  have h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := fun x => by
    obtain ⟨U, hU, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    obtain ⟨V, hV, rfl⟩ := hU
    exact ⟨V, hV, hx⟩
  choose U hU hxU using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => (U x : Set X))
    (fun x _ => (U x).isOpen.mem_nhds (hxU x))
  refine ⟨t, inferInstance, fun i => U i.1, fun i => hU _, fun i => ⟨⟨i.1, hxU _⟩⟩, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩

lemma h6_fg (Hs : Subgroup (X.functionField)ˣ) (hH : Hs.FG) (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (hft : Algebra.FiniteType ℤ Γ(X, U)) (hn : IsIntegrallyClosed Γ(X, U)) :
    (h6_M Γ(X, U) Hs).FG := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsNoetherianRing Γ(X, U) := Algebra.FiniteType.isNoetherianRing ℤ _
  exact krull_fg Hs hH

end h6sch

set_option maxHeartbeats 2000000 in
theorem integral_case (p : ℕ) (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] [X.IsSeparated]
    (hp : ∀ U : X.affineOpens, ((p : ℕ) : Γ(X, U)) = 0)
    (hft : ∀ U : X.affineOpens, Algebra.FiniteType ℤ Γ(X, U))
    (hnorm : ∀ U : X.affineOpens, (U : Set X).Nonempty → IsIntegrallyClosed Γ(X, U)) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (ZMod (p ^ 2)))) (i : X ⟶ Y),
      Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i := by
  obtain ⟨ι, hι, U, hU, hne, hcov⟩ := h6_cover X
  have hr : ∀ i, Nonempty (ZMod (p ^ 2) →+* Γ(X, U i)) := fun i => h6_zmod (by
    have h := hp ⟨U i, hU i⟩
    rw [pow_two, Nat.cast_mul]
    exact (congrArg (· * _) h).trans (zero_mul _))
  let r := fun i => (hr i).some
  have hft' : ∀ i, Algebra.FiniteType ℤ Γ(X, U i) := fun i => hft ⟨U i, hU i⟩
  choose T hTf hT using fun i => h6_finite_gen (A := Γ(X, U i)) (K := X.functionField)
  choose T' hTf' hT' using fun i j => h6_pairs X (U i) (U j) (hU i) (hU j)
  let S : Set (X.functionField)ˣ := (⋃ i, T i) ∪ ⋃ i, ⋃ j, T' i j
  have hSf : S.Finite := (Set.finite_iUnion hTf).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hTf' i j)
  let Hs : Subgroup (X.functionField)ˣ := Subgroup.closure S
  have hH : Hs.FG := (Subgroup.fg_iff _).mpr ⟨S, rfl, hSf⟩
  have hS1 : ∀ i, T i ⊆ Hs := fun i u hu =>
    Subgroup.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨i, hu⟩))
  have hS2 : ∀ i j, T' i j ⊆ Hs := fun i j u hu =>
    Subgroup.subset_closure (Or.inr (Set.mem_iUnion₂.mpr ⟨i, j, hu⟩))
  have hgen := fun i => hT i Hs (hS1 i)
  let M : ι → Submonoid Hs := fun i => h6_M Γ(X, U i) Hs
  have hM : ∀ i, (M i).FG := fun i => h6_fg X Hs hH (U i) (hU i) (hft' i)
    (hnorm ⟨U i, hU i⟩ (Set.nonempty_coe_sort.mp (hne i)))
  obtain ⟨Y, g, φ, hg1, hg2, hg3, hφ, hφcov, hcomp, hsep⟩ :=
    exists_glued (ZMod (p ^ 2)) M hM
  let e : ∀ i, (U i).toScheme ⟶ Spec (.of (MonoidAlgebra (ZMod (p ^ 2)) (M i))) :=
    fun i => h6_chi X (U i) (r i) (M i) le_rfl
  have he : ∀ i, IsClosedImmersion (e i) := fun i => h6_closed X (U i) (hU i) (r i) (hgen i)
  obtain ⟨f, hf⟩ := sec6_closedImmersion U hcov _ φ hφcov e (by
    intro i j x hxi hxj
    obtain ⟨a, b, hab, hxa, u, hu, v, hv, hua, hvb⟩ := hT' i j x ⟨hxi, hxj⟩
    have hWi : X.basicOpen a ≤ U i := X.basicOpen_le a
    have hWj : X.basicOpen a ≤ U j := hab ▸ X.basicOpen_le b
    have hW : Nonempty (X.basicOpen a) := ⟨⟨x, hxa⟩⟩
    let u' : Hs := ⟨u, hS2 i j hu⟩
    let v' : Hs := ⟨v, hS2 i j hv⟩
    have hi : LocLE (h6_M Γ(X, X.basicOpen a) Hs) (M i) :=
      ⟨u', ⟨a, hua.symm⟩, h6_loc X Hs (U i) (hU i) a _ rfl u' hua⟩
    have hj : LocLE (h6_M Γ(X, X.basicOpen a) Hs) (M j) :=
      ⟨v', ⟨b, hvb.symm⟩, h6_loc X Hs (U j) (hU j) b _ hab v' hvb⟩
    let r' : ZMod (p ^ 2) →+* Γ(X, X.basicOpen a) :=
      (X.presheaf.map (homOfLE hWi).op).hom.comp (r i)
    have h1 : X.homOfLE hWi ≫ e i = h6_chi X _ r' _ le_rfl ≫ specIncl _ (le_of_LocLE hi) :=
      (h6_chi_res X hWi (r i) r' _ _ (h6_M_mono X Hs hWi)).trans
        (h6_chi_incl X _ r' (le_of_LocLE hi) _ _).symm
    have h2 : X.homOfLE hWj ≫ e j = h6_chi X _ r' _ le_rfl ≫ specIncl _ (le_of_LocLE hj) :=
      (h6_chi_res X hWj (r j) r' _ _ (h6_M_mono X Hs hWj)).trans
        (h6_chi_incl X _ r' (le_of_LocLE hj) _ _).symm
    refine ⟨X.basicOpen a, hWi, hWj, hxa, ?_⟩
    rw [← Category.assoc, h1, ← Category.assoc, h2, Category.assoc, Category.assoc,
      hcomp i j _ hi hj]) (by
    intro i j x y hxy
    obtain ⟨N, hi, hj, z, hz1, -⟩ := hsep i j _ _ hxy
    have hle := le_of_LocLE hi
    obtain ⟨u, hu, hNu⟩ := id hi
    obtain ⟨v, hv, hNv⟩ := id hj
    obtain ⟨a, ha⟩ := id hu
    obtain ⟨b, hb⟩ := id hv
    have hxa : (U i).ι x ∈ X.basicOpen a := by
      refine h6_mem_basic X (U i) (r i) (M i) le_rfl x ⟨u, hu⟩ a ha ?_
      have := h6_specIncl_unit (ZMod (p ^ 2)) (M i) N u hu hNu hle z
      rw [hz1] at this
      exact this
    have hWa : Nonempty (X.basicOpen a) := ⟨⟨_, hxa⟩⟩
    have hWb : Nonempty (X.basicOpen b) :=
      h6_nonempty_basicOpen X b (by rw [hb]; exact v.1.ne_zero)
    have hla := h6_loc X Hs (U i) (hU i) a _ rfl u ha.symm
    have hlb := h6_loc X Hs (U j) (hU j) b _ rfl v hb.symm
    have hD : X.basicOpen a = X.basicOpen b := by
      refine affine_eq_of_range_eq X _ _ ((hU i).basicOpen a) ((hU j).basicOpen b)
        (Set.Subset.antisymm ?_ ?_)
      · exact h6_range_le X (U i) (hU i) (hgen i) a u ha.symm _
          (hNu.symm.trans (hNv.trans hlb.symm)).le
      · exact h6_range_le X (U j) (hU j) (hgen j) b v hb.symm _
          (hNv.symm.trans (hNu.trans hla.symm)).le
    exact X.basicOpen_le b (hD ▸ hxa))
  exact ⟨Y, g, f, hg1, hg2, hg3, hf⟩


/-- The conclusion of `integral_case`, over a general affine base. -/
def h7_Good (R : CommRingCat.{0}) (X : Scheme.{0}) : Prop :=
  ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec R) (i : X ⟶ Y),
    Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i

lemma h7_good_empty (R : CommRingCat.{0}) (X : Scheme.{0}) [IsEmpty X] : h7_Good R X :=
  ⟨X, isInitialOfIsEmpty.to _, 𝟙 X, inferInstance, inferInstance, inferInstance, inferInstance⟩

lemma h7_good_iso (R : CommRingCat.{0}) {X X' : Scheme.{0}} (e : X' ≅ X) (h : h7_Good R X) :
    h7_Good R X' := by
  obtain ⟨Y, g, i, h1, h2, h3, h4⟩ := h
  exact ⟨Y, g, e.hom ≫ i, h1, h2, h3, inferInstance⟩

lemma h7_coprod_desc (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    {Y₁ Y₂ S : Scheme.{0}} (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S) (h₁ : P g₁) (h₂ : P g₂) :
    P (coprod.desc g₁ g₂) := by
  refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{0, 0} Y₁ Y₂) ?_
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · change P (coprod.inl ≫ coprod.desc g₁ g₂)
    rwa [coprod.inl_desc]
  · change P (coprod.inr ≫ coprod.desc g₁ g₂)
    rwa [coprod.inr_desc]

lemma h7_local (P : MorphismProperty Scheme.{0})
    (Q : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop) [HasRingHomProperty P Q] :
    IsZariskiLocalAtSource P := by
  have := HasRingHomProperty.isLocal_ringHomProperty P (Q := Q)
  infer_instance

lemma h7_good_coprod (R : CommRingCat.{0}) {X₁ X₂ S : Scheme.{0}} (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
    [IsOpenImmersion f₁] [IsOpenImmersion f₂] (hf : IsCompl f₁.opensRange f₂.opensRange)
    (h₁ : h7_Good R X₁) (h₂ : h7_Good R X₂) : h7_Good R S := by
  obtain ⟨Y₁, g₁, i₁, a1, a2, a3, a4⟩ := h₁
  obtain ⟨Y₂, g₂, i₂, b1, b2, b3, b4⟩ := h₂
  obtain ⟨H⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl f₁ f₂ hf
  let e : S ≅ X₁ ⨿ X₂ := H.coconePointUniqueUpToIso (colimit.isColimit (pair X₁ X₂))
  have l1 : IsZariskiLocalAtSource @Flat :=
    h7_local @Flat RingHom.Flat
  have l2 : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    h7_local @LocallyOfFiniteType RingHom.FiniteType
  refine h7_good_iso R e ⟨Y₁ ⨿ Y₂, coprod.desc g₁ g₂, coprod.map i₁ i₂,
    h7_coprod_desc @Flat _ _ a1 b1, h7_coprod_desc @LocallyOfFiniteType _ _ a2 b2, ?_,
    IsZariskiLocalAtTarget.coprodMap (P := @IsClosedImmersion) _ _ a4 b4⟩
  have c1 : CompactSpace Y₁ := (quasiCompact_iff_compactSpace g₁).mp a3
  have c2 : CompactSpace Y₂ := (quasiCompact_iff_compactSpace g₂).mp b3
  have : CompactSpace (Y₁ ⨿ Y₂ : Scheme.{0}) := (coprodMk Y₁ Y₂).compactSpace
  exact (quasiCompact_iff_compactSpace _).mpr this

lemma h7_good_sup (R : CommRingCat.{0}) {X : Scheme.{0}} (U V : X.Opens) (hd : Disjoint U V)
    (h₁ : h7_Good R U) (h₂ : h7_Good R V) : h7_Good R (U ⊔ V : X.Opens) := by
  refine h7_good_coprod R (X.homOfLE (le_sup_left : U ≤ U ⊔ V))
    (X.homOfLE (le_sup_right : V ≤ U ⊔ V)) ?_ h₁ h₂
  rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
  constructor
  · rw [disjoint_iff] at hd ⊢
    rw [← Scheme.Hom.preimage_inf, hd]
    rfl
  · rw [codisjoint_iff, ← Scheme.Hom.preimage_sup]
    ext x
    simp

lemma h7_good_finset (R : CommRingCat.{0}) {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (h : ∀ i, h7_Good R (U i)) (s : Finset ι) :
    h7_Good R (s.sup U : X.Opens) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ((∅ : Finset ι).sup U : X.Opens) := ⟨fun x => x.2⟩
    exact h7_good_empty R _
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    refine h7_good_sup R _ _ ?_ (h a) ih
    rw [Finset.disjoint_sup_right]
    intro i hi
    exact hd a i (fun e => ha (e ▸ hi))

lemma h7_good_of_cover (R : CommRingCat.{0}) {X : Scheme.{0}} {ι : Type} [Finite ι]
    (U : ι → X.Opens) (hc : ∀ x : X, ∃ i, x ∈ U i)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (h : ∀ i, h7_Good R (U i)) : h7_Good R X := by
  have := Fintype.ofFinite ι
  have h1 := h7_good_finset R U hd h Finset.univ
  have h2 : Finset.univ.sup U = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    obtain ⟨i, hi⟩ := hc x
    exact Finset.le_sup (f := U) (Finset.mem_univ i) hi
  rw [h2] at h1
  exact h7_good_iso R X.topIso.symm h1

/-! ### Topology of the components -/

lemma h7_component_unique (X : Scheme.{0}) (x : X) [IsDomain (X.presheaf.stalk x)] (C : Set X)
    (hC : C ∈ irreducibleComponents X) (hx : x ∈ C) : C = closure { y | y ⤳ x } := by
  have hirr : IsIrreducible { y : X | y ⤳ x } := by
    rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (X.fromSpecStalk x).continuous.continuousOn
  have hcl := isClosed_of_mem_irreducibleComponents C hC
  have hg := hC.1.isGenericPoint_genericPoint hcl
  have hle : C ⊆ closure { y : X | y ⤳ x } := by
    rw [← hg.def]
    exact closure_mono (Set.singleton_subset_iff.mpr (hg.specializes hx))
  exact hle.antisymm (hC.2 hirr.closure hle)

lemma h7_component_open (X : Scheme.{0}) [∀ x : X, IsDomain (X.presheaf.stalk x)]
    (hfin : (irreducibleComponents X).Finite) (C : Set X)
    (hC : C ∈ irreducibleComponents X) : IsOpen C := by
  have h : C = (⋃ D ∈ irreducibleComponents X \ {C}, D)ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro hx D hD hxD
      exact hD.2 ((h7_component_unique X x D hD.1 hxD).trans
        (h7_component_unique X x C hC hx).symm)
    · intro hx
      by_contra hxC
      refine hx (irreducibleComponent x)
        ⟨irreducibleComponent_mem_irreducibleComponents x, fun e => hxC ?_⟩
        mem_irreducibleComponent
      rw [← Set.mem_singleton_iff.mp e]
      exact mem_irreducibleComponent
  rw [h, isOpen_compl_iff]
  exact hfin.sdiff.isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1

/-! ### Local algebra -/

lemma h7_stalk_isDomain (X : Scheme.{0})
    (hloc : ∀ (U : X.affineOpens) (q : Ideal Γ(X, U)) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  obtain ⟨U, hU, rfl⟩ := hU
  let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have h1 := IsAffineOpen.isLocalization_stalk hU ⟨x, hx⟩
  let q := (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal
  have h2 := (hloc ⟨U, hU⟩ q).1
  exact (IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk x)
    (Localization.AtPrime q)).toMulEquiv.isDomain _

lemma h7_isNoetherian (X : Scheme.{0}) [CompactSpace X]
    (hft : ∀ U : X.affineOpens, Algebra.FiniteType ℤ Γ(X, U)) : IsNoetherian X := by
  have : IsLocallyNoetherian X :=
    ⟨fun U => have := hft U; Algebra.FiniteType.isNoetherianRing ℤ Γ(X, U)⟩
  exact {}

lemma h7_isSeparated_opens (X : Scheme.{0}) [X.IsSeparated] (U : X.Opens) :
    U.toScheme.IsSeparated := by
  constructor
  rw [← terminal.comp_from U.ι]
  infer_instance

lemma h7_good_component (p : ℕ) (X : Scheme.{0}) [X.IsSeparated] [CompactSpace X]
    [IsReduced X]
    (hp : ∀ U : X.affineOpens, ((p : ℕ) : Γ(X, U)) = 0)
    (hft : ∀ U : X.affineOpens, Algebra.FiniteType ℤ Γ(X, U))
    (hloc : ∀ (U : X.affineOpens) (q : Ideal Γ(X, U)) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q))
    (U : X.Opens) (hirr : IsIrreducible (U : Set X)) (hcl : IsClosed (U : Set X)) :
    h7_Good (.of (ZMod (p ^ 2))) U := by
  have i1 : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp hirr
  have i2 : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have i3 : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have i4 : CompactSpace U := isCompact_iff_compactSpace.mp hcl.isCompact
  have i5 := h7_isSeparated_opens X U
  let W (V : U.toScheme.affineOpens) : X.affineOpens :=
    ⟨U.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion U.ι⟩
  let e (V : U.toScheme.affineOpens) : Γ(X, W V) ≃+* Γ(U.toScheme, V) :=
    (U.ι.appIso V.1).commRingCatIsoToRingEquiv
  refine integral_case p U.toScheme (fun V => ?_) (fun V => ?_) (fun V hV => ?_)
  · rw [← map_natCast (e V), hp (W V), map_zero]
  · have := hft (W V)
    exact Algebra.FiniteType.of_surjective (e V).toRingHom.toIntAlgHom (e V).surjective
  · have : Nonempty (V : U.toScheme.Opens) := hV.to_subtype
    have d1 : IsDomain Γ(U.toScheme, V) := inferInstance
    have d2 : IsDomain Γ(X, W V) := (e V).toMulEquiv.isDomain _
    have d3 : IsIntegrallyClosed Γ(X, W V) :=
      IsIntegrallyClosed.of_localization_maximal fun q _ _ => (hloc (W V) q).2
    exact IsIntegrallyClosed.of_equiv (e V)

/-! ### Job C2: reduction to the integral case -/

theorem reduce_to_integral (p : ℕ) (X : Scheme.{0}) [CompactSpace X] [X.IsSeparated]
    (hp : ∀ U : X.affineOpens, ((p : ℕ) : Γ(X, U)) = 0)
    (hft : ∀ U : X.affineOpens, Algebra.FiniteType ℤ Γ(X, U))
    (hloc : ∀ (U : X.affineOpens) (q : Ideal Γ(X, U)) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (ZMod (p ^ 2)))) (i : X ⟶ Y),
      Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i := by
  have hdom := h7_stalk_isDomain X hloc
  have hred : IsReduced X := isReduced_of_isReduced_stalk X
  have hN := h7_isNoetherian X hft
  have hfin : (irreducibleComponents X).Finite := finite_irreducibleComponents_of_isNoetherian
  have : Finite (irreducibleComponents X) := hfin
  let U (C : irreducibleComponents X) : X.Opens := ⟨C.1, h7_component_open X hfin C.1 C.2⟩
  refine h7_good_of_cover _ U
    (fun x => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩)
    (fun C D hne => ?_)
    (fun C => h7_good_component p X hp hft hloc (U C) C.2.1
      (isClosed_of_mem_irreducibleComponents C.1 C.2))
  rw [disjoint_iff]
  ext x
  refine ⟨fun hx => hne (Subtype.ext ?_), fun hx => hx.elim⟩
  exact (h7_component_unique X x C.1 C.2 hx.1).trans (h7_component_unique X x D.1 D.2 hx.2).symm


end OMA.Proof_mo_368100

open OMA.S_mo_368100

theorem OMA.solution : type_of% @OMA.S_mo_368100.main := by
  intro p hp X f hsm hpr
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have hprops := fun U => OMA.Proof_mo_368100.smooth_affine_props p X f U
  exact OMA.Proof_mo_368100.reduce_to_integral p X (fun U => (hprops U).1)
    (fun U => (hprops U).2.1) (fun U q _ => (hprops U).2.2 q)
