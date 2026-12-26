import OMAStatements.S_mo_343548

open scoped BigOperators
open OMA.S_mo_343548

namespace OMA.Proof_mo_343548

/-! ### Section 1: Basic properties of `genMap`, `IsLift`, and `Coker` -/

@[local simp] private lemma lsum_toSpanSingleton_apply {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι] (g : ι → M) (v : ι → R) :
    LinearMap.lsum R (fun _ : ι => R) R (fun i => LinearMap.toSpanSingleton R M (g i)) v =
      ∑ i : ι, v i • g i := by
  simp [LinearMap.lsum_apply]

private lemma genMap_apply {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {n : ℕ}
    (f : Fin n → S) (v : Fin n → R) :
    genMap f v = ∑ i : Fin n, v i • f i := by
  simp [genMap]

private lemma isLift_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (f : Fin n → S) (ϕ : R →ₗ[R] (Fin n → R)) :
    IsLift f ϕ ↔ ∑ i : Fin n, ϕ 1 i • f i = 1 := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h 1
    simpa [LinearMap.comp_apply, genMap_apply] using h1
  · intro h
    apply LinearMap.ext_ring
    simpa [LinearMap.comp_apply, genMap_apply, Algebra.linearMap_apply] using h

private lemma range_eq_span_one {R : Type*} [CommRing R] {n : ℕ} (ϕ : R →ₗ[R] (Fin n → R)) :
    LinearMap.range ϕ = Submodule.span R {ϕ 1} := by
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simpa using (map_smul ϕ r (1 : R)).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simpa using map_smul ϕ r (1 : R)⟩

private lemma one_ne_zero_of_ker {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {h : R}
    (hh : ¬ IsUnit h) (hker : RingHom.ker (algebraMap R S) = Ideal.span {h}) :
    (1 : S) ≠ 0 := by
  intro h1
  have hmem : (1 : R) ∈ Ideal.span {h} := by
    rw [← hker, RingHom.mem_ker, map_one, h1]
  rw [Ideal.mem_span_singleton] at hmem
  exact hh (isUnit_of_dvd_one hmem)

private lemma phi_one_ne_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {h : R}
    {n : ℕ} {f : Fin n → S} {ϕ : R →ₗ[R] (Fin n → R)}
    (hh : ¬ IsUnit h) (hker : RingHom.ker (algebraMap R S) = Ideal.span {h})
    (hϕ : IsLift f ϕ) :
    ϕ 1 ≠ 0 := by
  intro hz
  have h1 := (isLift_iff f ϕ).mp hϕ
  rw [hz] at h1
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h1
  exact one_ne_zero_of_ker hh hker h1.symm

private lemma phi_injective {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {ϕ : R →ₗ[R] (Fin n → R)} (hne : ϕ 1 ≠ 0) :
    Function.Injective ϕ := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hϕ : r • ϕ 1 = 0 := by
    calc r • ϕ 1 = ϕ (r • (1 : R)) := (map_smul ϕ r 1).symm
      _ = ϕ r := by simp
      _ = 0 := hr
  have hex : ∃ i : Fin n, ϕ 1 i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hmul : r * ϕ 1 i = 0 := by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hϕ i
  exact (mul_eq_zero.mp hmul).resolve_right hi

/-! ### Section 2: Cokernel equivalence under a unit coordinate (global and localized) -/

private noncomputable def cokerEquivOfUnitCoordSucc {R : Type*} [CommRing R] {k : ℕ}
    (ϕ : R →ₗ[R] (Fin (k + 1) → R)) (i₀ : Fin (k + 1)) (hu : IsUnit (ϕ 1 i₀)) :
    Coker ϕ ≃ₗ[R] (Fin k → R) := by
  let u : Rˣ := hu.unit
  have hu_eq : (u : R) = ϕ 1 i₀ := hu.unit_spec
  let π : (Fin (k + 1) → R) →ₗ[R] (Fin k → R) :=
    { toFun := fun w j => w (i₀.succAbove j) - (↑u⁻¹ : R) * ϕ 1 (i₀.succAbove j) * w i₀
      map_add' := fun w₁ w₂ => by ext j; simp; ring
      map_smul' := fun r w => by ext j; simp; ring }
  have hπ : LinearMap.range ϕ ≤ LinearMap.ker π := by
    rw [range_eq_span_one, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext j
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ← hu_eq]
    have hmul : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
    calc ϕ 1 (i₀.succAbove j) - (↑u⁻¹ : R) * ϕ 1 (i₀.succAbove j) * (u : R)
        = ϕ 1 (i₀.succAbove j) * (1 - (↑u⁻¹ : R) * (u : R)) := by ring
      _ = 0 := by rw [hmul]; ring
  let F : Coker ϕ →ₗ[R] (Fin k → R) := Submodule.liftQ (LinearMap.range ϕ) π hπ
  let G : (Fin k → R) →ₗ[R] Coker ϕ :=
    LinearMap.lsum R (fun _ : Fin k => R) R
      (fun j => LinearMap.toSpanSingleton R (Coker ϕ)
        ((LinearMap.range ϕ).mkQ (Pi.single (i₀.succAbove j) 1)))
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · refine LinearMap.ext fun y => funext fun j => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, G, lsum_toSpanSingleton_apply, map_sum,
      map_smul, F, Submodule.liftQ_apply, Submodule.mkQ_apply, π, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ j' : Fin k,
        (Pi.single (M := fun _ => R) (i₀.succAbove j') 1 (i₀.succAbove j) -
          (↑u⁻¹ : R) * ϕ 1 (i₀.succAbove j) *
            Pi.single (M := fun _ => R) (i₀.succAbove j') 1 i₀) =
        if j = j' then 1 else 0 := by
      intro j'
      have hne : i₀ ≠ i₀.succAbove j' := (Fin.succAbove_ne i₀ j').symm
      rw [Pi.single_eq_of_ne hne, mul_zero, sub_zero, Pi.single_apply]
      by_cases hjj : j = j'
      · subst hjj; simp
      · have hne2 : i₀.succAbove j ≠ i₀.succAbove j' :=
          fun h => hjj (Fin.succAbove_right_injective h)
        simp [hjj, hne2]
    simp_rw [hterm]
    simp
  · refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, F, Submodule.liftQ_apply, G,
      lsum_toSpanSingleton_apply]
    simp_rw [← map_smul (LinearMap.range ϕ).mkQ]
    rw [← map_sum (LinearMap.range ϕ).mkQ]
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, range_eq_span_one, Submodule.mem_span_singleton]
    refine ⟨-((↑u⁻¹ : R) * w i₀), ?_⟩
    ext i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    by_cases hi : i = i₀
    · subst i
      have hsum : ∀ j : Fin k,
          Pi.single (M := fun _ => R) (i₀.succAbove j) 1 i₀ = 0 := fun j =>
        Pi.single_eq_of_ne (Fin.succAbove_ne i₀ j).symm 1
      simp only [hsum, mul_zero, Finset.sum_const_zero, zero_sub, ← hu_eq]
      have hmul : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
      calc -((↑u⁻¹ : R) * w i₀ * (u : R)) = -(((↑u⁻¹ : R) * (u : R)) * w i₀) := by ring
        _ = -w i₀ := by rw [hmul, one_mul]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      have hsingle : ∀ j' : Fin k,
          π w j' * Pi.single (M := fun _ => R) (i₀.succAbove j') 1 (i₀.succAbove j) =
          if j' = j then π w j else 0 := by
        intro j'
        by_cases hjj : j' = j
        · subst hjj; simp
        · have hne2 : i₀.succAbove j ≠ i₀.succAbove j' :=
            fun h => hjj (Fin.succAbove_right_injective h).symm
          simp [hjj, Pi.single_eq_of_ne hne2]
      simp_rw [hsingle]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, π, LinearMap.coe_mk,
        AddHom.coe_mk]
      ring

private noncomputable def cokerEquivOfUnitCoord {R : Type*} [CommRing R] {n : ℕ}
    (ϕ : R →ₗ[R] (Fin n → R)) (i₀ : Fin n) (hu : IsUnit (ϕ 1 i₀)) :
    Coker ϕ ≃ₗ[R] (Fin (n - 1) → R) :=
  match n, ϕ, i₀, hu with
  | 0, _, i₀, _ => Fin.elim0 i₀
  | _ + 1, ϕ, i₀, hu => cokerEquivOfUnitCoordSucc ϕ i₀ hu

/-- Upgrade an `R`-linear map from `LocalizedModule.AtPrime P M` to an `R_P`-module `Q`
to an `R_P`-linear map. -/
private noncomputable def extendScalarsAtPrime {R M Q : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [Module (Localization.AtPrime P) Q]
    [IsScalarTower R (Localization.AtPrime P) Q]
    (f : LocalizedModule.AtPrime P M →ₗ[R] Q) :
    LocalizedModule.AtPrime P M →ₗ[Localization.AtPrime P] Q where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun a x => by
    induction a using Localization.induction_on with
    | H p =>
      rcases p with ⟨r, s⟩
      have hloc : (algebraMap R (Localization.AtPrime P) (s : R)) * Localization.mk r s =
          algebraMap R (Localization.AtPrime P) r := by
        rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp [mul_comm]⟩
      have hmul : (s : R) • (Localization.mk r s • x) = r • x := by
        rw [← algebraMap_smul (Localization.AtPrime P) (s : R), smul_smul, hloc, algebraMap_smul]
      have hmulQ : (s : R) • (Localization.mk r s • f x) = r • f x := by
        rw [← algebraMap_smul (Localization.AtPrime P) (s : R), smul_smul, hloc, algebraMap_smul]
      have hseq : (s : R) • f (Localization.mk r s • x) =
          (s : R) • (Localization.mk r s • f x) := by
        rw [← map_smul, hmul, map_smul, hmulQ]
      rw [← algebraMap_smul (Localization.AtPrime P) (s : R),
        ← algebraMap_smul (Localization.AtPrime P) (s : R)] at hseq
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P) s
      rw [← hu] at hseq
      have := congrArg (fun q : Q => (↑u⁻¹ : Localization.AtPrime P) • q) hseq
      simp only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul, one_smul] at this
      exact this

private lemma localizedModule_lift_atPrime_isUnit {R Q : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] [AddCommGroup Q] [Module R Q]
    [Module (Localization.AtPrime P) Q] [IsScalarTower R (Localization.AtPrime P) Q] :
    ∀ s : P.primeCompl, IsUnit ((algebraMap R (Module.End R Q)) s) := by
  intro s
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P) s
  refine ⟨⟨(algebraMap R (Module.End R Q)) s,
    { toFun := fun q => (↑u⁻¹ : Localization.AtPrime P) • q
      map_add' := fun q₁ q₂ => smul_add _ _ _
      map_smul' := fun r q => by
        simp only [RingHom.id_apply, ← algebraMap_smul (Localization.AtPrime P) r, smul_smul,
          mul_comm] },
    ?_, ?_⟩, rfl⟩
  · ext q
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ← algebraMap_smul (Localization.AtPrime P) (s : R), ← hu, smul_smul, Units.mul_inv, one_smul]
  · ext q
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ← algebraMap_smul (Localization.AtPrime P) (s : R), ← hu, smul_smul, Units.inv_mul, one_smul]

private noncomputable def localizedCokerEquivOfUnitCoordSucc {R : Type*} [CommRing R] {k : ℕ}
    (P : Ideal R) [P.IsPrime] (ϕ : R →ₗ[R] (Fin (k + 1) → R))
    (i₀ : Fin (k + 1)) (hi₀ : ϕ 1 i₀ ∉ P) :
    LocalizedModule.AtPrime P (Coker ϕ) ≃ₗ[Localization.AtPrime P]
      (Fin k → Localization.AtPrime P) := by
  let A := Localization.AtPrime P
  let M := LocalizedModule.AtPrime P (Coker ϕ)
  have hu : IsUnit (algebraMap R A (ϕ 1 i₀)) :=
    IsLocalization.map_units A (⟨ϕ 1 i₀, hi₀⟩ : P.primeCompl)
  let u : Aˣ := hu.unit
  have hu_eq : (u : A) = algebraMap R A (ϕ 1 i₀) := hu.unit_spec
  let πR : (Fin (k + 1) → R) →ₗ[R] (Fin k → A) :=
    { toFun := fun w j => algebraMap R A (w (i₀.succAbove j)) -
        (↑u⁻¹ : A) * algebraMap R A (ϕ 1 (i₀.succAbove j)) * algebraMap R A (w i₀)
      map_add' := fun w₁ w₂ => by ext j; simp [map_add]; ring
      map_smul' := fun r w => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
        ring }
  have hπR : LinearMap.range ϕ ≤ LinearMap.ker πR := by
    rw [range_eq_span_one, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext j
    simp only [πR, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ← hu_eq]
    have hmul : (↑u⁻¹ : A) * (u : A) = 1 := Units.inv_mul u
    calc algebraMap R A (ϕ 1 (i₀.succAbove j)) -
            (↑u⁻¹ : A) * algebraMap R A (ϕ 1 (i₀.succAbove j)) * (u : A)
        = algebraMap R A (ϕ 1 (i₀.succAbove j)) * (1 - (↑u⁻¹ : A) * (u : A)) := by ring
      _ = 0 := by rw [hmul]; ring
  let πQ : Coker ϕ →ₗ[R] (Fin k → A) := Submodule.liftQ (LinearMap.range ϕ) πR hπR
  let FR : M →ₗ[R] (Fin k → A) :=
    LocalizedModule.lift P.primeCompl πQ (localizedModule_lift_atPrime_isUnit P)
  let F : M →ₗ[A] (Fin k → A) := extendScalarsAtPrime P FR
  let G : (Fin k → A) →ₗ[A] M :=
    LinearMap.lsum A (fun _ : Fin k => A) A
      (fun j => LinearMap.toSpanSingleton A M
        (LocalizedModule.mk ((LinearMap.range ϕ).mkQ (Pi.single (i₀.succAbove j) 1)) 1))
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · refine LinearMap.ext fun y => funext fun j => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, G, lsum_toSpanSingleton_apply, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hFmk : ∀ j' : Fin k,
        F (LocalizedModule.mk ((LinearMap.range ϕ).mkQ (Pi.single (i₀.succAbove j') 1)) 1) j =
        if j = j' then 1 else 0 := by
      intro j'
      change FR (LocalizedModule.mk _ 1) j = _
      rw [LocalizedModule.lift_mk_one]
      simp only [πQ, Submodule.liftQ_apply, Submodule.mkQ_apply, πR, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hne : i₀ ≠ i₀.succAbove j' := (Fin.succAbove_ne i₀ j').symm
      rw [Pi.single_eq_of_ne hne, map_zero, mul_zero, sub_zero, Pi.single_apply]
      by_cases hjj : j = j'
      · subst hjj; simp
      · have hne2 : i₀.succAbove j ≠ i₀.succAbove j' :=
          fun h => hjj (Fin.succAbove_right_injective h)
        simp [hjj, hne2]
    simp_rw [hFmk]
    simp
  · refine LinearMap.ext fun x => LocalizedModule.induction_on (fun q s => ?_) x
    have hxs : LocalizedModule.mk q s = (Localization.mk 1 s : A) • LocalizedModule.mk q 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [LinearMap.comp_apply, LinearMap.id_apply, hxs, map_smul, map_smul]
    congr 1
    refine Submodule.Quotient.induction_on _ q fun w => ?_
    suffices hmul : (u : A) • G (F (LocalizedModule.mk (Submodule.Quotient.mk w) 1)) =
        (u : A) • LocalizedModule.mk (Submodule.Quotient.mk w) 1 by
      simpa [smul_smul] using congrArg (fun m : M => (↑u⁻¹ : A) • m) hmul
    have hFval : F (LocalizedModule.mk (Submodule.Quotient.mk w) 1) = πR w := by
      change FR (LocalizedModule.mk _ 1) = πR w
      rw [LocalizedModule.lift_mk_one]
      rfl
    rw [hFval]
    simp only [G, lsum_toSpanSingleton_apply, Finset.smul_sum, smul_smul]
    have hcoeff : ∀ j : Fin k,
        (u : A) * πR w j =
        algebraMap R A (ϕ 1 i₀ * w (i₀.succAbove j) - ϕ 1 (i₀.succAbove j) * w i₀) := by
      intro j
      simp only [πR, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_mul, ← hu_eq]
      have hmul : (u : A) * (↑u⁻¹ : A) = 1 := Units.mul_inv u
      calc (u : A) * (algebraMap R A (w (i₀.succAbove j)) -
              (↑u⁻¹ : A) * algebraMap R A (ϕ 1 (i₀.succAbove j)) * algebraMap R A (w i₀))
          = (u : A) * algebraMap R A (w (i₀.succAbove j)) -
            ((u : A) * (↑u⁻¹ : A)) *
              (algebraMap R A (ϕ 1 (i₀.succAbove j)) * algebraMap R A (w i₀)) := by ring
        _ = (u : A) * algebraMap R A (w (i₀.succAbove j)) -
            algebraMap R A (ϕ 1 (i₀.succAbove j)) * algebraMap R A (w i₀) := by rw [hmul, one_mul]
    simp_rw [hcoeff, algebraMap_smul, hu_eq, algebraMap_smul]
    have hmk_smul : ∀ (r : R) (v : Fin (k + 1) → R),
        r • LocalizedModule.mk ((LinearMap.range ϕ).mkQ v) (1 : P.primeCompl) =
        LocalizedModule.mk ((LinearMap.range ϕ).mkQ (r • v)) 1 := fun r v => by
      rw [← LocalizedModule.mkLinearMap_apply, ← map_smul, LocalizedModule.mkLinearMap_apply,
        map_smul]
    have hmk_sum : ∀ (g : Fin k → Fin (k + 1) → R),
        ∑ j : Fin k, LocalizedModule.mk ((LinearMap.range ϕ).mkQ (g j)) (1 : P.primeCompl) =
        LocalizedModule.mk ((LinearMap.range ϕ).mkQ (∑ j : Fin k, g j)) 1 := fun g => by
      simp_rw [← LocalizedModule.mkLinearMap_apply, ← map_sum]
    simp_rw [hmk_smul]
    rw [hmk_sum]
    change LocalizedModule.mk ((LinearMap.range ϕ).mkQ _) 1 =
      (ϕ 1 i₀) • LocalizedModule.mk ((LinearMap.range ϕ).mkQ w) 1
    rw [hmk_smul]
    congr 1
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, range_eq_span_one, Submodule.mem_span_singleton]
    refine ⟨-w i₀, ?_⟩
    ext i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    by_cases hi : i = i₀
    · subst i
      have hzero : ∀ j : Fin k,
          Pi.single (M := fun _ => R) (i₀.succAbove j) 1 i₀ = 0 := fun j =>
        Pi.single_eq_of_ne (Fin.succAbove_ne i₀ j).symm 1
      simp only [hzero, mul_zero, Finset.sum_const_zero, zero_sub]
      ring
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      have hsingle : ∀ j' : Fin k,
          (ϕ 1 i₀ * w (i₀.succAbove j') - ϕ 1 (i₀.succAbove j') * w i₀) *
            Pi.single (M := fun _ => R) (i₀.succAbove j') 1 (i₀.succAbove j) =
          if j' = j then ϕ 1 i₀ * w (i₀.succAbove j) - ϕ 1 (i₀.succAbove j) * w i₀ else 0 := by
        intro j'
        by_cases hjj : j' = j
        · subst hjj; simp
        · have hne2 : i₀.succAbove j ≠ i₀.succAbove j' :=
            fun h => hjj (Fin.succAbove_right_injective h).symm
          simp [hjj, Pi.single_eq_of_ne hne2]
      simp_rw [hsingle]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring

private noncomputable def localizedCokerEquivOfUnitCoord {R : Type*} [CommRing R] {n : ℕ}
    (P : Ideal R) [P.IsPrime] (ϕ : R →ₗ[R] (Fin n → R))
    (i₀ : Fin n) (hi₀ : ϕ 1 i₀ ∉ P) :
    LocalizedModule.AtPrime P (Coker ϕ) ≃ₗ[Localization.AtPrime P]
      (Fin (n - 1) → Localization.AtPrime P) :=
  match n, ϕ, i₀, hi₀ with
  | 0, _, i₀, _ => Fin.elim0 i₀
  | _ + 1, ϕ, i₀, hi₀ => localizedCokerEquivOfUnitCoordSucc P ϕ i₀ hi₀

/-! ### Section 3: Splitting, Projectivity, Local Freeness, and Global Freeness -/

private lemma split_iff_span_eq_top {R : Type*} [CommRing R] {n : ℕ}
    (ϕ : R →ₗ[R] (Fin n → R)) :
    (∃ ψ : (Fin n → R) →ₗ[R] R, ψ.comp ϕ = LinearMap.id) ↔
      Ideal.span (Set.range (ϕ 1)) = ⊤ := by
  constructor
  · rintro ⟨ψ, hψ⟩
    rw [Ideal.eq_top_iff_one]
    have h1 : ψ (ϕ 1) = 1 := LinearMap.congr_fun hψ 1
    have hexp : ϕ 1 = ∑ i : Fin n, ϕ 1 i • Pi.single i (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∑ i : Fin n, ϕ 1 i * ψ (Pi.single i 1) = 1 := by
      calc ∑ i : Fin n, ϕ 1 i * ψ (Pi.single i 1)
          = ∑ i : Fin n, ψ (ϕ 1 i • Pi.single i 1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul]
        _ = ψ (∑ i : Fin n, ϕ 1 i • Pi.single i 1) := (map_sum ψ _ _).symm
        _ = ψ (ϕ 1) := by rw [← hexp]
        _ = 1 := h1
    suffices hmem : ∑ i : Fin n, ϕ 1 i * ψ (Pi.single i 1) ∈ Ideal.span (Set.range (ϕ 1)) by
      rwa [hsum] at hmem
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro htop
    have h1 : (1 : R) ∈ Submodule.span R (Set.range (ϕ 1)) := by
      change (1 : R) ∈ Ideal.span (Set.range (ϕ 1))
      rw [htop]
      exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
    obtain ⟨c, hc⟩ := h1
    let ψ : (Fin n → R) →ₗ[R] R :=
      LinearMap.lsum R (fun _ : Fin n => R) R
        (fun i => LinearMap.toSpanSingleton R R (c i))
    refine ⟨ψ, ?_⟩
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ψ, lsum_toSpanSingleton_apply, smul_eq_mul]
    simpa [Finsupp.sum_fintype, smul_eq_mul, mul_comm] using hc

private lemma projective_iff_split {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {ϕ : R →ₗ[R] (Fin n → R)} (hne : ϕ 1 ≠ 0) :
    Module.Projective R (Coker ϕ) ↔
      ∃ ψ : (Fin n → R) →ₗ[R] R, ψ.comp ϕ = LinearMap.id := by
  constructor
  · intro hproj
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range ϕ).mkQ LinearMap.id
      (Submodule.mkQ_surjective _)
    let e := LinearEquiv.ofInjective ϕ (phi_injective hne)
    let p : (Fin n → R) →ₗ[R] LinearMap.range ϕ :=
      (LinearMap.id - s.comp (LinearMap.range ϕ).mkQ).codRestrict (LinearMap.range ϕ) fun w => by
        have hq : (LinearMap.range ϕ).mkQ (w - s ((LinearMap.range ϕ).mkQ w)) = 0 := by
          rw [map_sub]
          have hsq : (LinearMap.range ϕ).mkQ (s ((LinearMap.range ϕ).mkQ w)) =
              (LinearMap.range ϕ).mkQ w := LinearMap.congr_fun hs ((LinearMap.range ϕ).mkQ w)
          rw [hsq, sub_self]
        change w - s ((LinearMap.range ϕ).mkQ w) ∈ LinearMap.range ϕ
        rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hq
    refine ⟨e.symm.toLinearMap.comp p, ?_⟩
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
    apply e.injective
    simp only [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    simp only [e, LinearEquiv.ofInjective_apply, p, LinearMap.codRestrict_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    have hq : (LinearMap.range ϕ).mkQ (ϕ 1) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨1, rfl⟩
    rw [hq, map_zero, sub_zero]
  · rintro ⟨ψ, hψ⟩
    have hker : LinearMap.range ϕ ≤ LinearMap.ker (LinearMap.id - ϕ.comp ψ) := by
      rintro _ ⟨r, rfl⟩
      rw [LinearMap.mem_ker]
      have hr : ψ (ϕ r) = r := LinearMap.congr_fun hψ r
      simp [hr]
    let s : Coker ϕ →ₗ[R] (Fin n → R) :=
      Submodule.liftQ (LinearMap.range ϕ) (LinearMap.id - ϕ.comp ψ) hker
    have hs : (LinearMap.range ϕ).mkQ.comp s = LinearMap.id := by
      refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun w => ?_
      change (LinearMap.range ϕ).mkQ (w - ϕ (ψ w)) = (LinearMap.range ϕ).mkQ w
      rw [map_sub]
      have hq : (LinearMap.range ϕ).mkQ (ϕ (ψ w)) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact ⟨ψ w, rfl⟩
      rw [hq, sub_zero]
    exact Module.Projective.of_split s (LinearMap.range ϕ).mkQ hs

/-- Any basis of a finitely generated free module over a nontrivial ring has finite index type. -/
private lemma finite_basis_of_span_fin {A M ι : Type*} [CommRing A] [Nontrivial A]
    [AddCommGroup M] [Module A M] {n : ℕ} (g : Fin n → M)
    (hg : Submodule.span A (Set.range g) = ⊤) (b : Module.Basis ι A M) :
    Finite ι := by
  classical
  let S : Finset ι := Finset.univ.biUnion fun i : Fin n => (b.repr (g i)).support
  have hmem : ∀ k : ι, k ∈ S := by
    intro k
    have hbk : b k ∈ Submodule.span A (Set.range g) := by rw [hg]; exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hbk
    obtain ⟨c, hc⟩ := hbk
    have hrepr : b.repr (b k) k = ∑ i : Fin n, c i * b.repr (g i) k := by
      rw [← hc, Finsupp.sum_fintype c (fun i a => a • g i) (fun _ => zero_smul _ _), map_sum]
      simp [Finset.sum_apply, map_smul]
    rw [b.repr_self, Finsupp.single_eq_same] at hrepr
    have hex : ∃ i : Fin n, b.repr (g i) k ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hrepr
    obtain ⟨i, hi⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hi⟩
  let _ : Fintype ι := ⟨S, hmem⟩
  exact Finite.of_fintype ι

private lemma mem_maximalIdeal_of_mem_prime {R : Type*} [CommRing R] [IsDomain R]
    (P : Ideal R) [P.IsPrime] {r : R} (hr : r ∈ P) :
    algebraMap R (Localization.AtPrime P) r ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  induction hinv : (↑u⁻¹ : Localization.AtPrime P) using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, s⟩
    have hmul : algebraMap R (Localization.AtPrime P) r * Localization.mk a s = 1 := by
      rw [← hu_eq, ← hinv, Units.mul_inv]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
      ← map_one (algebraMap R (Localization.AtPrime P)), ← Localization.mk_one_eq_algebraMap,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmul
    obtain ⟨t, ht⟩ := hmul
    have hsP : (t : R) * (s : R) ∈ P := by
      have : (t : R) * (1 * (r * a)) = (t : R) * ((s : R) * 1) := ht
      simp only [one_mul, mul_one] at this
      rw [← this]
      exact Ideal.mul_mem_left P _ (Ideal.mul_mem_right _ P hr)
    exact (P.primeCompl.mul_mem t.2 s.2) hsP

private lemma card_add_one_le_of_surjective_ker_ne_bot {A ι : Type*} [CommRing A] [IsDomain A]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (L : (Fin n → A) →ₗ[A] (ι → A))
    (hsurj : Function.Surjective L) {v : Fin n → A} (hv0 : L v = 0) (hvne : v ≠ 0) :
    Fintype.card ι + 1 ≤ n := by
  let K := FractionRing A
  have hpre : ∀ k : ι, ∃ u : Fin n → A, L u = Pi.single k 1 := fun k => hsurj (Pi.single k 1)
  choose u hu using hpre
  let LK : (Fin n → K) →ₗ[K] (ι → K) :=
    { toFun := fun w k => ∑ i : Fin n, algebraMap A K (L (Pi.single i 1) k) * w i
      map_add' := fun w₁ w₂ => by ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  let TK : (ι → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun z i => ∑ k : ι, algebraMap A K (u k i) * z k
      map_add' := fun z₁ z₂ => by ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring }
  have hLKTK : ∀ z : ι → K, LK (TK z) = z := by
    intro z
    ext k
    simp only [LK, TK, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k' : ι,
        ∑ i : Fin n, algebraMap A K (L (Pi.single i 1) k) * (algebraMap A K (u k' i) * z k') =
        (if k = k' then 1 else 0) * z k' := by
      intro k'
      have : ∑ i : Fin n,
          algebraMap A K (L (Pi.single i 1) k) * (algebraMap A K (u k' i) * z k') =
          algebraMap A K (∑ i : Fin n, u k' i * L (Pi.single i 1) k) * z k' := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]; ring
      rw [this]
      have hLu : ∑ i : Fin n, u k' i * L (Pi.single i 1) k = L (u k') k := by
        have hu_exp : u k' = ∑ i : Fin n, u k' i • Pi.single i (1 : A) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu_exp, map_sum]
        simp [Finset.sum_apply]
      rw [hLu, hu k', Pi.single_apply]
      by_cases hkk : k = k' <;> simp [hkk]
    simp_rw [hinner]
    simp
  have hLK_surj : Function.Surjective LK := fun z => ⟨TK z, hLKTK z⟩
  let vK : Fin n → K := fun i => algebraMap A K (v i)
  have hvK_ker : vK ∈ LinearMap.ker LK := by
    rw [LinearMap.mem_ker]
    ext k
    simp only [LK, LinearMap.coe_mk, AddHom.coe_mk, vK, Pi.zero_apply]
    have : ∑ i : Fin n, algebraMap A K (L (Pi.single i 1) k) * algebraMap A K (v i) =
        algebraMap A K (L v k) := by
      have hv_exp : v = ∑ i : Fin n, v i • Pi.single i (1 : A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv_exp, map_sum]
      simp only [Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
    rw [this, hv0, Pi.zero_apply, map_zero]
  have hvK_ne : vK ≠ 0 := by
    intro hz
    apply hvne
    ext i
    exact IsFractionRing.injective A K (by simpa [vK] using congr_fun hz i)
  have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker LK) := by
    have hpos : 0 < Module.finrank K (LinearMap.ker LK) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨vK, hvK_ker⟩, by simpa using hvK_ne⟩
    omega
  have hrange : Module.finrank K (LinearMap.range LK) = Fintype.card ι := by
    rw [LinearMap.range_eq_top.mpr hLK_surj, finrank_top, Module.finrank_pi]
  have hrn := LinearMap.finrank_range_add_finrank_ker LK
  rw [hrange, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

private lemma locallyFree_iff_span_eq_top {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {ϕ : R →ₗ[R] (Fin n → R)} (hne : ϕ 1 ≠ 0) :
    IsLocallyFree R (Coker ϕ) ↔ Ideal.span (Set.range (ϕ 1)) = ⊤ := by
  constructor
  · intro hlf
    by_contra hne_top
    obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range (ϕ 1))) hne_top
    have : P.IsPrime := hPmax.isPrime
    let M := LocalizedModule.AtPrime P (Coker ϕ)
    have : Module.Free (Localization.AtPrime P) M := hlf P
    let b := Module.Free.chooseBasis (Localization.AtPrime P) M
    let ι := Module.Free.ChooseBasisIndex (Localization.AtPrime P) M
    let g : Fin n → M := fun i =>
      LocalizedModule.mk ((LinearMap.range ϕ).mkQ (Pi.single i 1)) 1
    have hg_span : Submodule.span (Localization.AtPrime P) (Set.range g) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      induction x using LocalizedModule.induction_on with
      | h q s =>
        have hxs : LocalizedModule.mk q s =
            (Localization.mk 1 s : Localization.AtPrime P) • LocalizedModule.mk q 1 := by
          rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
        rw [hxs]
        refine Submodule.smul_mem _ _ ?_
        refine Submodule.Quotient.induction_on _ q fun w => ?_
        have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hmk : LocalizedModule.mk ((LinearMap.range ϕ).mkQ w) (1 : P.primeCompl) =
            ∑ i : Fin n, algebraMap R (Localization.AtPrime P) (w i) • g i := by
          conv_lhs => rw [hw]
          rw [← LocalizedModule.mkLinearMap_apply, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, LocalizedModule.mkLinearMap_apply, algebraMap_smul]
        change LocalizedModule.mk ((LinearMap.range ϕ).mkQ w) 1 ∈ _
        rw [hmk]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : Finite ι := finite_basis_of_span_fin g hg_span b
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : DecidableEq ι := Classical.decEq ι
    have hle_nzd : P.primeCompl ≤ nonZeroDivisors R := fun s (hs : s ∉ P) =>
      mem_nonZeroDivisors_of_ne_zero fun h0s => hs (h0s ▸ P.zero_mem)
    have hdom : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization hle_nzd
    let κ := Localization.AtPrime P ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime P)
    have hlower : n ≤ Fintype.card ι := by
      let evalκR : (Fin n → R) →ₗ[R] (Fin n → κ) :=
        { toFun := fun w i => Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime P) (w i))
          map_add' := fun w₁ w₂ => by ext i; simp [map_add]
          map_smul' := fun r w => by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
            rfl }
      have heval_ker : LinearMap.range ϕ ≤ LinearMap.ker evalκR := by
        rw [range_eq_span_one, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        ext i
        change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Localization.AtPrime P))
          (algebraMap R (Localization.AtPrime P) (ϕ 1 i)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact mem_maximalIdeal_of_mem_prime P (hIP (Ideal.subset_span ⟨i, rfl⟩))
      let evalκQ : Coker ϕ →ₗ[R] (Fin n → κ) :=
        Submodule.liftQ (LinearMap.range ϕ) evalκR heval_ker
      let hκR : M →ₗ[R] (Fin n → κ) :=
        LocalizedModule.lift P.primeCompl evalκQ (localizedModule_lift_atPrime_isUnit P)
      let hκ : M →ₗ[Localization.AtPrime P] (Fin n → κ) := extendScalarsAtPrime P hκR
      let Tκ : (ι → κ) →ₗ[κ] (Fin n → κ) :=
        LinearMap.lsum κ (fun _ : ι => κ) κ
          (fun k => LinearMap.toSpanSingleton κ (Fin n → κ) (hκ (b k)))
      have hTκ_surj : Function.Surjective Tκ := by
        intro y
        have hlift : ∀ i : Fin n, ∃ a : Localization.AtPrime P,
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Localization.AtPrime P)) a = y i :=
          fun i => Ideal.Quotient.mk_surjective (y i)
        choose a ha using hlift
        let m : M := ∑ i : Fin n, a i • g i
        refine ⟨fun k => Ideal.Quotient.mk _ (b.repr m k), ?_⟩
        have hm_eq : m = ∑ k : ι, (b.repr m k) • b k := by
          simpa [Finsupp.sum_fintype] using (b.sum_repr m).symm
        have hhκm : hκ m = y := by
          simp only [m, map_sum, map_smul]
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply]
          have hgval : ∀ i : Fin n, hκ (g i) j = if j = i then 1 else 0 := by
            intro i
            change hκR (LocalizedModule.mk _ 1) j = _
            rw [LocalizedModule.lift_mk_one]
            simp only [evalκQ, Submodule.liftQ_apply, Submodule.mkQ_apply, evalκR,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          simp_rw [hgval]
          have : ∑ i : Fin n, a i • (if j = i then (1 : κ) else 0) = a j • (1 : κ) := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Ne.symm hij]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [this, Algebra.smul_def, mul_one]
          exact ha j
        rw [← hhκm]
        conv_rhs => rw [hm_eq]
        simp only [Tκ, lsum_toSpanSingleton_apply, map_sum, map_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ext j
        simp only [Pi.smul_apply, smul_eq_mul]
        rfl
      have hle := LinearMap.finrank_le_finrank_of_surjective hTκ_surj
      simpa [Module.finrank_pi] using hle
    have hupper : Fintype.card ι + 1 ≤ n := by
      let qA : (Fin n → Localization.AtPrime P) →ₗ[Localization.AtPrime P] M :=
        LinearMap.lsum (Localization.AtPrime P) (fun _ : Fin n => Localization.AtPrime P)
          (Localization.AtPrime P)
          (fun i => LinearMap.toSpanSingleton (Localization.AtPrime P) M (g i))
      have hqA_surj : Function.Surjective qA := by
        intro m
        have hm : m ∈ Submodule.span (Localization.AtPrime P) (Set.range g) := by
          rw [hg_span]; exact Submodule.mem_top
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
        obtain ⟨c, hc⟩ := hm
        refine ⟨fun i => c i, ?_⟩
        simpa [qA, lsum_toSpanSingleton_apply, Finsupp.sum_fintype] using hc
      let vA : Fin n → Localization.AtPrime P := fun i =>
        algebraMap R (Localization.AtPrime P) (ϕ 1 i)
      have hqA_vA : qA vA = 0 := by
        simp only [qA, lsum_toSpanSingleton_apply, vA, g, algebraMap_smul]
        have hsum : ∑ i : Fin n, ϕ 1 i • LocalizedModule.mk
            ((LinearMap.range ϕ).mkQ (Pi.single i 1)) (1 : P.primeCompl) =
            LocalizedModule.mk
              ((LinearMap.range ϕ).mkQ (∑ i : Fin n, ϕ 1 i • Pi.single i 1)) 1 := by
          simp_rw [← LocalizedModule.mkLinearMap_apply, ← map_smul, ← map_sum]
        rw [hsum]
        have hϕ1 : ∑ i : Fin n, ϕ 1 i • Pi.single i (1 : R) = ϕ 1 := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hϕ1]
        have hq0 : (LinearMap.range ϕ).mkQ (ϕ 1) = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨1, rfl⟩
        rw [hq0]
        exact LocalizedModule.zero_mk 1
      have hvA_ne : vA ≠ 0 := by
        intro hz
        apply hne
        ext i
        have h0 : algebraMap R (Localization.AtPrime P) (ϕ 1 i) =
            algebraMap R (Localization.AtPrime P) 0 := by
          simpa [vA] using congr_fun hz i
        exact IsLocalization.injective (Localization.AtPrime P) hle_nzd h0
      let L : (Fin n → Localization.AtPrime P) →ₗ[Localization.AtPrime P]
          (ι → Localization.AtPrime P) := b.equivFun.toLinearMap.comp qA
      have hL_surj : Function.Surjective L := b.equivFun.surjective.comp hqA_surj
      have hL_vA : L vA = 0 := by simp [L, hqA_vA]
      exact card_add_one_le_of_surjective_ker_ne_bot L hL_surj hL_vA hvA_ne
    omega
  · intro htop P hP
    have hex : ∃ i₀ : Fin n, ϕ 1 i₀ ∉ P := by
      by_contra hall
      push Not at hall
      have hle : Ideal.span (Set.range (ϕ 1)) ≤ P :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr hall)
      rw [htop] at hle
      exact hP.ne_top (top_unique hle)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Module.Free.of_equiv (localizedCokerEquivOfUnitCoord P ϕ i₀ hi₀).symm

private lemma free_iff_basis_extension {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {ϕ : R →ₗ[R] (Fin n → R)} (hne : ϕ 1 ≠ 0) :
    Module.Free R (Coker ϕ) ↔
      ∃ e : (Fin n → R) ≃ₗ[R] (R × (Fin (n - 1) → R)), e (ϕ 1) = (1, 0) := by
  constructor
  · intro hfree
    have hproj : Module.Projective R (Coker ϕ) := inferInstance
    obtain ⟨ψ, hψ⟩ := (projective_iff_split hne).mp hproj
    have hker : LinearMap.range ϕ ≤ LinearMap.ker (LinearMap.id - ϕ.comp ψ) := by
      rintro _ ⟨r, rfl⟩
      rw [LinearMap.mem_ker]
      have hr : ψ (ϕ r) = r := LinearMap.congr_fun hψ r
      simp [hr]
    let s : Coker ϕ →ₗ[R] (Fin n → R) :=
      Submodule.liftQ (LinearMap.range ϕ) (LinearMap.id - ϕ.comp ψ) hker
    let e0 : (Fin n → R) ≃ₗ[R] (R × Coker ϕ) :=
      LinearEquiv.ofLinearMap
        (ψ.prod (LinearMap.range ϕ).mkQ)
        (ϕ.coprod s)
        (LinearMap.ext fun p => by
          rcases p with ⟨r, x⟩
          refine Submodule.Quotient.induction_on _ x fun w => ?_
          apply Prod.ext
          · change ψ (ϕ r + (w - ϕ (ψ w))) = r
            have hr : ψ (ϕ r) = r := LinearMap.congr_fun hψ r
            have hw : ψ (ϕ (ψ w)) = ψ w := LinearMap.congr_fun hψ (ψ w)
            rw [map_add, map_sub, hr, hw, sub_self, add_zero]
          · change (LinearMap.range ϕ).mkQ (ϕ r + (w - ϕ (ψ w))) = (LinearMap.range ϕ).mkQ w
            rw [map_add, map_sub]
            have hq1 : (LinearMap.range ϕ).mkQ (ϕ r) = 0 := by
              rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨r, rfl⟩
            have hq2 : (LinearMap.range ϕ).mkQ (ϕ (ψ w)) = 0 := by
              rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨ψ w, rfl⟩
            rw [hq1, hq2, zero_add, sub_zero])
        (LinearMap.ext fun w => by
          change ϕ (ψ w) + (w - ϕ (ψ w)) = w
          abel)
    have he0_one : e0 (ϕ 1) = (1, 0) := by
      apply Prod.ext
      · exact LinearMap.congr_fun hψ 1
      · change (LinearMap.range ϕ).mkQ (ϕ 1) = 0
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨1, rfl⟩
    let b := Module.Free.chooseBasis R (Coker ϕ)
    let ι := Module.Free.ChooseBasisIndex R (Coker ϕ)
    have hg_span : Submodule.span R
        (Set.range (fun i : Fin n => (LinearMap.range ϕ).mkQ (Pi.single i 1))) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      refine Submodule.Quotient.induction_on _ x fun w => ?_
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : R) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      change (LinearMap.range ϕ).mkQ w ∈ _
      rw [hw, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : Finite ι := finite_basis_of_span_fin _ hg_span b
    let _ : Fintype ι := Fintype.ofFinite ι
    let eOpt : (R × (ι → R)) ≃ₗ[R] (Option ι → R) :=
      { toFun := fun p o => Option.casesOn o p.1 p.2
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by ext o; cases o <;> rfl
        map_add' := fun _ _ => by ext o; cases o <;> rfl
        map_smul' := fun _ _ => by ext o; cases o <;> rfl }
    let eAll : (Fin n → R) ≃ₗ[R] (Option ι → R) :=
      (e0.trans (LinearEquiv.prodCongr (LinearEquiv.refl R R) b.equivFun)).trans eOpt
    have hcard : Fintype.card ι = n - 1 := by
      have hfr := eAll.finrank_eq
      simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_option] at hfr
      omega
    let eFin : ι ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard
    let eCoker : Coker ϕ ≃ₗ[R] (Fin (n - 1) → R) :=
      b.equivFun.trans (LinearEquiv.funCongrLeft R R eFin.symm)
    refine ⟨e0.trans (LinearEquiv.prodCongr (LinearEquiv.refl R R) eCoker), ?_⟩
    simp [he0_one]
  · rintro ⟨e, he⟩
    let π : (Fin n → R) →ₗ[R] (Fin (n - 1) → R) :=
      (LinearMap.snd R R (Fin (n - 1) → R)).comp e.toLinearMap
    have hπ : LinearMap.range ϕ ≤ LinearMap.ker π := by
      rw [range_eq_span_one, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      simp [π, he]
    let F : Coker ϕ →ₗ[R] (Fin (n - 1) → R) := Submodule.liftQ (LinearMap.range ϕ) π hπ
    let G : (Fin (n - 1) → R) →ₗ[R] Coker ϕ :=
      (LinearMap.range ϕ).mkQ.comp (e.symm.toLinearMap.comp (LinearMap.inr R R (Fin (n - 1) → R)))
    have eCoker : Coker ϕ ≃ₗ[R] (Fin (n - 1) → R) := by
      refine LinearEquiv.ofLinearMap F G ?_ ?_
      · refine LinearMap.ext fun y => ?_
        simp [F, G, π]
      · refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun w => ?_
        change Submodule.Quotient.mk (e.symm (0, (e w).2)) = Submodule.Quotient.mk w
        rw [Submodule.Quotient.eq, range_eq_span_one, Submodule.mem_span_singleton]
        refine ⟨-(e w).1, ?_⟩
        apply e.injective
        simp only [map_sub, map_smul, he, LinearEquiv.apply_symm_apply]
        apply Prod.ext <;> simp
    exact Module.Free.of_equiv eCoker.symm

/-! ### Section 4: Nakayama unimodularity, local rings, normalization, and `1 ∈ range f` -/

private lemma span_sup_h_eq_top {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {h : R}
    (hker : RingHom.ker (algebraMap R S) = Ideal.span {h})
    {n : ℕ} (f : Fin n → S) (hf : Submodule.span R (Set.range f) = ⊤)
    (ϕ : R →ₗ[R] (Fin n → R)) (hϕ : IsLift f ϕ) :
    Ideal.span (Set.range (ϕ 1)) ⊔ Ideal.span {h} = ⊤ := by
  let I : Ideal R := Ideal.span (Set.range (ϕ 1))
  have h1_mem : (1 : S) ∈ I • (⊤ : Submodule R S) := by
    rw [← (isLift_iff f ϕ).mp hϕ]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top
  have hle : (⊤ : Submodule R S) ≤ I • (⊤ : Submodule R S) := by
    intro s _
    have hmul : ∀ x ∈ I • (⊤ : Submodule R S), x * s ∈ I • (⊤ : Submodule R S) := by
      intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr t _
        rw [smul_mul_assoc]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro x₁ x₂ hx₁ hx₂
        rw [add_mul]
        exact Submodule.add_mem _ hx₁ hx₂
    simpa [one_mul] using hmul 1 h1_mem
  have hfg : (⊤ : Submodule R S).FG := by
    rw [← hf]
    exact Submodule.fg_span (Set.finite_range f)
  obtain ⟨r, hrI, hr0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤ hfg hle
  have hr_ker : r ∈ Ideal.span {h} := by
    rw [← hker, RingHom.mem_ker]
    have h1 := hr0 1 Submodule.mem_top
    simpa [Algebra.smul_def] using h1
  rw [Ideal.eq_top_iff_one]
  have h1eq : -(r - 1) + r = (1 : R) := by ring
  suffices hmem : -(r - 1) + r ∈ I ⊔ Ideal.span {h} by rwa [h1eq] at hmem
  exact Submodule.add_mem _ (Ideal.mem_sup_left (Submodule.neg_mem I hrI))
    (Ideal.mem_sup_right hr_ker)

private lemma locallyFree_iff_off_C {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] {h : R} (hh : ¬ IsUnit h)
    (hker : RingHom.ker (algebraMap R S) = Ideal.span {h})
    {n : ℕ} (f : Fin n → S) (hf : Submodule.span R (Set.range f) = ⊤)
    (ϕ : R →ₗ[R] (Fin n → R)) (hϕ : IsLift f ϕ) :
    IsLocallyFree R (Coker ϕ) ↔
      ∀ P : Ideal R, P.IsMaximal → h ∉ P → ∃ i : Fin n, ϕ 1 i ∉ P := by
  rw [locallyFree_iff_span_eq_top (phi_one_ne_zero hh hker hϕ)]
  constructor
  · intro htop P hP _
    by_contra hall
    push Not at hall
    have hle : Ideal.span (Set.range (ϕ 1)) ≤ P :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr hall)
    rw [htop] at hle
    exact hP.ne_top (top_unique hle)
  · intro hcond
    by_contra hne
    obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range (ϕ 1))) hne
    have hhP : h ∉ P := by
      intro hmem
      have hsup : Ideal.span (Set.range (ϕ 1)) ⊔ Ideal.span {h} ≤ P :=
        sup_le hIP ((Ideal.span_singleton_le_iff_mem P).mpr hmem)
      rw [span_sup_h_eq_top hker f hf ϕ hϕ] at hsup
      exact hPmax.ne_top (top_unique hsup)
    obtain ⟨i, hi⟩ := hcond P hPmax hhP
    exact hi (hIP (Ideal.subset_span ⟨i, rfl⟩))

private lemma localRing_coker_equiv {R S : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing S] [Algebra R S] {h : R} (hh : h ∈ IsLocalRing.maximalIdeal R)
    (hker : RingHom.ker (algebraMap R S) = Ideal.span {h})
    {n : ℕ} (f : Fin n → S) (hf : Submodule.span R (Set.range f) = ⊤)
    (ϕ : R →ₗ[R] (Fin n → R)) (hϕ : IsLift f ϕ) :
    Nonempty (Coker ϕ ≃ₗ[R] (Fin (n - 1) → R)) := by
  have htop : Ideal.span (Set.range (ϕ 1)) = ⊤ := by
    by_contra hne
    have hle : Ideal.span (Set.range (ϕ 1)) ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal hne
    have hsup : Ideal.span (Set.range (ϕ 1)) ⊔ Ideal.span {h} ≤ IsLocalRing.maximalIdeal R :=
      sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hh)
    rw [span_sup_h_eq_top hker f hf ϕ hϕ] at hsup
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique hsup)
  have hex : ∃ i₀ : Fin n, IsUnit (ϕ 1 i₀) := by
    by_contra hall
    push Not at hall
    have hle : Ideal.span (Set.range (ϕ 1)) ≤ IsLocalRing.maximalIdeal R :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i =>
        (IsLocalRing.mem_maximalIdeal (ϕ 1 i)).mpr (mem_nonunits_iff.mpr (hall i)))
    rw [htop] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique hle)
  obtain ⟨i₀, hi₀⟩ := hex
  exact ⟨cokerEquivOfUnitCoord ϕ i₀ hi₀⟩

private lemma ker_integralClosure_eq {R : Type*} [CommRing R] (h : R)
    [IsDomain (R ⧸ Ideal.span {h})] :
    RingHom.ker
      (algebraMap R
        (integralClosure (R ⧸ Ideal.span {h}) (FractionRing (R ⧸ Ideal.span {h})))) =
      Ideal.span {h} := by
  ext r
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hr
    have hval : algebraMap (R ⧸ Ideal.span {h}) (FractionRing (R ⧸ Ideal.span {h}))
        (Ideal.Quotient.mk (Ideal.span {h}) r) = 0 := by
      have := congrArg Subtype.val hr
      simpa [IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {h})
        (FractionRing (R ⧸ Ideal.span {h}))] using this
    exact (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ Ideal.span {h})
      (FractionRing (R ⧸ Ideal.span {h})))).mp hval
  · intro hr
    apply Subtype.ext
    change algebraMap (R ⧸ Ideal.span {h}) (FractionRing (R ⧸ Ideal.span {h}))
      (Ideal.Quotient.mk (Ideal.span {h}) r) = 0
    rw [hr, map_zero]

private lemma exists_free_lift_of_one_mem {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] {n : ℕ} (f : Fin n → S) (h1 : (1 : S) ∈ Set.range f) :
    ∃ ϕ : R →ₗ[R] (Fin n → R), IsLift f ϕ ∧ Nonempty (Coker ϕ ≃ₗ[R] (Fin (n - 1) → R)) := by
  obtain ⟨i₀, hi₀⟩ := h1
  let ϕ : R →ₗ[R] (Fin n → R) := LinearMap.toSpanSingleton R (Fin n → R) (Pi.single i₀ 1)
  have hlift : IsLift f ϕ := by
    rw [isLift_iff]
    have hsum : ∑ i : Fin n, ϕ 1 i • f i = f i₀ := by
      simp [ϕ, Pi.single_apply]
    rw [hsum, hi₀]
  have hu : IsUnit (ϕ 1 i₀) := by simp [ϕ]
  exact ⟨ϕ, hlift, ⟨cokerEquivOfUnitCoord ϕ i₀ hu⟩⟩

/-! ### Section 5: The `A₁` normal Gorenstein isolated surface singularity and counterexamples -/

private def mkA1 (p : MvPolynomial (Fin 2) ℂ) (hp : p ∈ a1Cone) : A1Cone := ⟨p, hp⟩

@[local simp] private lemma a1Val_mkA1 (p : MvPolynomial (Fin 2) ℂ) (hp : p ∈ a1Cone) :
    a1Val (mkA1 p hp) = p := rfl

@[local simp] private lemma a1Val_a1X : a1Val a1X = MvPolynomial.X 0 ^ 2 := rfl
@[local simp] private lemma a1Val_a1Y : a1Val a1Y = MvPolynomial.X 1 ^ 2 := rfl
@[local simp] private lemma a1Val_a1Z : a1Val a1Z = MvPolynomial.X 0 * MvPolynomial.X 1 := rfl

private lemma a1Val_injective : Function.Injective a1Val := Subtype.val_injective

private lemma a1Val_mem (x : A1Cone) : a1Val x ∈ a1Cone := x.2

private noncomputable def a1Inv : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval (![-MvPolynomial.X 0, -MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℂ)

private lemma prod_support_fin2 {R : Type*} [CommMonoid R] (m : Fin 2 →₀ ℕ) (f : Fin 2 → R) :
    ∏ i ∈ m.support, f i ^ m i = f 0 ^ m 0 * f 1 ^ m 1 := by
  have h : ∏ i ∈ m.support, f i ^ m i = ∏ i : Fin 2, f i ^ m i :=
    Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      have hm0 : m i = 0 := Classical.byContradiction fun hne =>
        hi (Finsupp.mem_support_iff.mpr hne)
      rw [hm0, pow_zero]
  rw [h, Fin.prod_univ_two]

private lemma a1Inv_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    a1Inv (MvPolynomial.monomial m c) =
      ((-1 : ℂ) ^ (m 0 + m 1)) • MvPolynomial.monomial m c := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : a1Inv (MvPolynomial.C c) = MvPolynomial.C c := by simp [a1Inv]
  have hX : ∀ i : Fin 2, a1Inv (MvPolynomial.X i) = -MvPolynomial.X i := fun i => by
    fin_cases i <;> simp [a1Inv]
  simp_rw [map_pow, hX, prod_support_fin2]
  rw [hC, neg_pow (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (m 0),
    neg_pow (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (m 1), pow_add, Algebra.smul_def]
  simp only [MvPolynomial.algebraMap_eq, map_mul, map_pow, map_neg, map_one]
  ring

private lemma coeff_a1Inv (p : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff m (a1Inv p) = (-1 : ℂ) ^ (m 0 + m 1) * MvPolynomial.coeff m p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d ∈ p.support,
      MvPolynomial.coeff m (a1Inv (MvPolynomial.monomial d (MvPolynomial.coeff d p))) =
      if d = m then (-1 : ℂ) ^ (m 0 + m 1) * MvPolynomial.coeff m p else 0 := by
    intro d _
    rw [a1Inv_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases hdm : d = m
    · subst hdm; simp
    · simp [hdm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ p.support
  · simp [hm]
  · have hz : MvPolynomial.coeff m p = 0 :=
      Classical.byContradiction fun hne => hm (MvPolynomial.mem_support_iff.mpr hne)
    simp [hz]

private lemma mem_a1Cone_iff_even (p : MvPolynomial (Fin 2) ℂ) :
    p ∈ a1Cone ↔ ∀ m ∈ p.support, Even (m 0 + m 1) := by
  constructor
  · intro hp
    have hfix : a1Inv p = p := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
      · rintro q (rfl | rfl | rfl) <;> simp [a1Inv]
      · intro c; simp [a1Inv]
      · intro x y _ _ hx hy; rw [map_add, hx, hy]
      · intro x y _ _ hx hy; rw [map_mul, hx, hy]
    intro m hm
    have hc := congrArg (MvPolynomial.coeff m) hfix
    rw [coeff_a1Inv] at hc
    have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hpow : (-1 : ℂ) ^ (m 0 + m 1) = 1 := by
      have : ((-1 : ℂ) ^ (m 0 + m 1) - 1) * MvPolynomial.coeff m p = 0 := by
        rw [sub_mul, one_mul, hc, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    rcases Nat.even_or_odd (m 0 + m 1) with he | ho
    · exact he
    · exfalso; rw [Odd.neg_one_pow ho] at hpow; norm_num at hpow
  · intro heven
    rw [p.as_sum]
    refine Subalgebra.sum_mem a1Cone fun m hm => ?_
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        MvPolynomial.C (MvPolynomial.coeff m p) *
          (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod, prod_support_fin2]
    rw [hmon]
    refine Subalgebra.mul_mem a1Cone (Subalgebra.algebraMap_mem a1Cone _) ?_
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 ∈ a1Cone := a1Val_mem a1X
    have hY : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 ∈ a1Cone := a1Val_mem a1Y
    have hZ : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 ∈ a1Cone :=
      a1Val_mem a1Z
    have he := heven m hm
    rcases Nat.even_or_odd (m 0) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hm1 : Even (m 1) := by rcases he with ⟨k, hk⟩; exact ⟨k - a, by omega⟩
      rcases hm1 with ⟨b, hb⟩
      have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ m 0 * MvPolynomial.X 1 ^ m 1 =
          ((MvPolynomial.X 0 ^ 2) ^ a) * ((MvPolynomial.X 1 ^ 2) ^ b) := by
        rw [ha, hb, ← two_mul, ← two_mul, pow_mul, pow_mul]
      rw [hpow]
      exact Subalgebra.mul_mem a1Cone (Subalgebra.pow_mem a1Cone hX a)
        (Subalgebra.pow_mem a1Cone hY b)
    · have hm1 : Odd (m 1) := by rcases he with ⟨k, hk⟩; exact ⟨k - a - 1, by omega⟩
      rcases hm1 with ⟨b, hb⟩
      have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ m 0 * MvPolynomial.X 1 ^ m 1 =
          ((MvPolynomial.X 0 ^ 2) ^ a) * ((MvPolynomial.X 1 ^ 2) ^ b) *
            (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        rw [ha, hb, pow_succ, pow_succ, pow_mul, pow_mul]
        ring
      rw [hpow]
      exact Subalgebra.mul_mem a1Cone
        (Subalgebra.mul_mem a1Cone (Subalgebra.pow_mem a1Cone hX a)
          (Subalgebra.pow_mem a1Cone hY b))
        hZ

private lemma mem_a1Cone_iff_a1Inv (p : MvPolynomial (Fin 2) ℂ) :
    p ∈ a1Cone ↔ a1Inv p = p := by
  rw [mem_a1Cone_iff_even]
  constructor
  · intro heven
    ext m
    rw [coeff_a1Inv]
    by_cases hm : m ∈ p.support
    · rw [Even.neg_one_pow (heven m hm), one_mul]
    · have hz : MvPolynomial.coeff m p = 0 :=
        Classical.byContradiction fun hne => hm (MvPolynomial.mem_support_iff.mpr hne)
      simp [hz]
  · intro hfix m hm
    have hc := congrArg (MvPolynomial.coeff m) hfix
    rw [coeff_a1Inv] at hc
    have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hpow : (-1 : ℂ) ^ (m 0 + m 1) = 1 := by
      have : ((-1 : ℂ) ^ (m 0 + m 1) - 1) * MvPolynomial.coeff m p = 0 := by
        rw [sub_mul, one_mul, hc, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    rcases Nat.even_or_odd (m 0 + m 1) with he | ho
    · exact he
    · exfalso; rw [Odd.neg_one_pow ho] at hpow; norm_num at hpow

private lemma isIntegrallyClosed_of_involution {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    (i : A →+* B) (hi : Function.Injective i) (σ : B →+* B)
    (hmem : ∀ b : B, (∃ a : A, i a = b) ↔ σ b = b) :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective ((algebraMap B (FractionRing B)).comp i) :=
    (IsFractionRing.injective B (FractionRing B)).comp hi
  have hu : ∀ y : nonZeroDivisors A, IsUnit (((algebraMap B (FractionRing B)).comp i) y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    exact nonZeroDivisors.ne_zero y.2 (hinj (by simpa using h0))
  let f : FractionRing A →+* FractionRing B := IsLocalization.lift hu
  have hf_map : ∀ a : A, f (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (i a) :=
    fun a => IsLocalization.lift_eq hu a
  have hcomm : (algebraMap B (FractionRing B)).comp i =
      f.comp (algebraMap A (FractionRing A)) := by
    apply RingHom.ext
    intro a
    exact (hf_map a).symm
  have hxf : IsIntegral B (f x) := by
    obtain ⟨q, hq_monic, hq_eval⟩ := hx
    refine ⟨q.map i, hq_monic.map i, ?_⟩
    rw [Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂, hq_eval, map_zero]
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp inferInstance hxf
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hmul : algebraMap B (FractionRing B) (p * i (b : A)) =
      algebraMap B (FractionRing B) (i a) := by
    rw [map_mul, hp, ← hf_map (b : A), ← hf_map a, ← map_mul, hab]
  have hpa : p * i (b : A) = i a := IsFractionRing.injective B (FractionRing B) hmul
  have ha_inv : σ (i a) = i a := (hmem (i a)).mp ⟨a, rfl⟩
  have hb_inv : σ (i (b : A)) = i (b : A) := (hmem (i (b : A))).mp ⟨b, rfl⟩
  have hinv_eq : σ p * i (b : A) = p * i (b : A) := by
    calc σ p * i (b : A) = σ p * σ (i (b : A)) := by rw [hb_inv]
      _ = σ (p * i (b : A)) := (map_mul σ _ _).symm
      _ = σ (i a) := by rw [hpa]
      _ = i a := ha_inv
      _ = p * i (b : A) := hpa.symm
  have hb_ne : i (b : A) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero b.2 (hi (by simpa using h0))
  obtain ⟨y, hy⟩ := (hmem p).mpr (mul_right_cancel₀ hb_ne hinv_eq)
  refine ⟨y, ?_⟩
  have hyb : y * (b : A) = a := hi (by rw [map_mul, hy, hpa])
  have hb_frac_ne : algebraMap A (FractionRing A) (b : A) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero b.2
      ((map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mp h0)
  apply mul_right_cancel₀ hb_frac_ne
  rw [← map_mul, hyb, hab]

private lemma a1Cone_isIntegrallyClosed : IsIntegrallyClosed A1Cone := by
  have : IsIntegrallyClosed (MvPolynomial (Fin 2) ℂ) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  refine isIntegrallyClosed_of_involution a1Val.toRingHom a1Val_injective a1Inv.toRingHom
    fun p => ?_
  change (∃ a : A1Cone, a1Val a = p) ↔ a1Inv p = p
  rw [← mem_a1Cone_iff_a1Inv]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a1Val_mem a, fun hp => ⟨mkA1 p hp, rfl⟩⟩

private noncomputable def a1Phi : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A1Cone :=
  MvPolynomial.aeval (![a1X, a1Y, a1Z] : Fin 3 → A1Cone)

private lemma a1Phi_surjective : Function.Surjective a1Phi := by
  intro y
  have hy : ∀ p ∈ a1Cone, ∃ q : MvPolynomial (Fin 3) ℂ, a1Val (a1Phi q) = p := by
    intro p hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro q (rfl | rfl | rfl)
      · exact ⟨MvPolynomial.X 0, by simp [a1Phi]⟩
      · exact ⟨MvPolynomial.X 1, by simp [a1Phi]⟩
      · exact ⟨MvPolynomial.X 2, by simp [a1Phi]⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp [a1Phi]⟩
    · rintro x y _ _ ⟨qx, hqx⟩ ⟨qy, hqy⟩
      exact ⟨qx + qy, by simp [map_add, hqx, hqy]⟩
    · rintro x y _ _ ⟨qx, hqx⟩ ⟨qy, hqy⟩
      exact ⟨qx * qy, by simp [map_mul, hqx, hqy]⟩
  obtain ⟨q, hq⟩ := hy (a1Val y) (a1Val_mem y)
  exact ⟨q, a1Val_injective hq⟩

private lemma coeff_sq_aeval (r : MvPolynomial (Fin 2) ℂ) (a b : ℕ) :
    let sq : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval (![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] :
        Fin 2 → MvPolynomial (Fin 2) ℂ)
    MvPolynomial.coeff (Finsupp.single 0 (2 * a) + Finsupp.single 1 (2 * b)) (sq r) =
      MvPolynomial.coeff (Finsupp.single 0 a + Finsupp.single 1 b) r ∧
    MvPolynomial.coeff (Finsupp.single 0 (2 * a + 1) + Finsupp.single 1 (2 * b + 1)) (sq r) = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 (2 * a) + Finsupp.single 1 (2 * b))
      (MvPolynomial.X 0 * MvPolynomial.X 1 * sq r) = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 (2 * a + 1) + Finsupp.single 1 (2 * b + 1))
      (MvPolynomial.X 0 * MvPolynomial.X 1 * sq r) =
      MvPolynomial.coeff (Finsupp.single 0 a + Finsupp.single 1 b) r := by
  intro sq
  have hmon_eq : ∀ (k l : ℕ) (c : ℂ),
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 l) c =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l) := by
    intro k l c
    rw [MvPolynomial.monomial_eq, Finsupp.prod, prod_support_fin2]
    simp
  have hmon : ∀ (m : Fin 2 →₀ ℕ) (c : ℂ),
      sq (MvPolynomial.monomial m c) =
        MvPolynomial.monomial (Finsupp.single 0 (2 * m 0) + Finsupp.single 1 (2 * m 1)) c := by
    intro m c
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, hmon_eq]
    have hC : sq (MvPolynomial.C c) = MvPolynomial.C c := by simp [sq]
    have hX : ∀ i : Fin 2, sq (MvPolynomial.X i) = MvPolynomial.X i ^ 2 := fun i => by
      fin_cases i <;> simp [sq]
    simp_rw [map_pow, hX, prod_support_fin2]
    rw [hC, ← pow_mul, ← pow_mul]
  have hmonZ : ∀ (m : Fin 2 →₀ ℕ) (c : ℂ),
      MvPolynomial.X 0 * MvPolynomial.X 1 * sq (MvPolynomial.monomial m c) =
        MvPolynomial.monomial
          (Finsupp.single 0 (2 * m 0 + 1) + Finsupp.single 1 (2 * m 1 + 1)) c := by
    intro m c
    rw [hmon, hmon_eq, hmon_eq, pow_succ, pow_succ]
    ring
  have hsum_sq : sq r = ∑ m ∈ r.support,
      MvPolynomial.monomial (Finsupp.single 0 (2 * m 0) + Finsupp.single 1 (2 * m 1))
        (MvPolynomial.coeff m r) := by
    conv_lhs => rw [r.as_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ => hmon m _
  have hsum_Z : MvPolynomial.X 0 * MvPolynomial.X 1 * sq r = ∑ m ∈ r.support,
      MvPolynomial.monomial (Finsupp.single 0 (2 * m 0 + 1) + Finsupp.single 1 (2 * m 1 + 1))
        (MvPolynomial.coeff m r) := by
    conv_lhs => rw [r.as_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => hmonZ m _
  have heq_iff : ∀ m : Fin 2 →₀ ℕ,
      (Finsupp.single (0 : Fin 2) (2 * m 0) + Finsupp.single 1 (2 * m 1) =
        Finsupp.single 0 (2 * a) + Finsupp.single 1 (2 * b)) ↔
      m = Finsupp.single 0 a + Finsupp.single 1 b := by
    intro m
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      ext i; fin_cases i <;> dsimp only <;> simp <;> omega
    · intro h; rw [h]; simp
  have heq_iff_odd : ∀ m : Fin 2 →₀ ℕ,
      (Finsupp.single (0 : Fin 2) (2 * m 0 + 1) + Finsupp.single 1 (2 * m 1 + 1) =
        Finsupp.single 0 (2 * a + 1) + Finsupp.single 1 (2 * b + 1)) ↔
      m = Finsupp.single 0 a + Finsupp.single 1 b := by
    intro m
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      ext i; fin_cases i <;> dsimp only <;> simp <;> omega
    · intro h; rw [h]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum_sq, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, heq_iff]
    by_cases hmem : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b ∈ r.support
    · simp [hmem]
    · have hz : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) r = 0 :=
        Classical.byContradiction fun hne => hmem (MvPolynomial.mem_support_iff.mpr hne)
      simp [hz]
  · rw [hsum_sq, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
    omega
  · rw [hsum_Z, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
    omega
  · rw [hsum_Z, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, heq_iff_odd]
    by_cases hmem : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b ∈ r.support
    · simp [hmem]
    · have hz : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) r = 0 :=
        Classical.byContradiction fun hne => hmem (MvPolynomial.mem_support_iff.mpr hne)
      simp [hz]

private lemma ker_a1Phi :
    RingHom.ker a1Phi.toRingHom =
      Ideal.span
        ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2} :
          Set (MvPolynomial (Fin 3) ℂ)) := by
  let I3 : Ideal (MvPolynomial (Fin 3) ℂ) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2}
  let ι23 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 3) ℂ)
  have hle : I3 ≤ RingHom.ker a1Phi.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    apply a1Val_injective
    change a1Val (a1Phi (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2)) = a1Val 0
    simp [a1Phi]
    ring
  have hred : ∀ q : MvPolynomial (Fin 3) ℂ,
      ∃ q₀ q₁ : MvPolynomial (Fin 2) ℂ,
        q - (ι23 q₀ + MvPolynomial.X 2 * ι23 q₁) ∈ I3 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      refine ⟨MvPolynomial.C c, 0, ?_⟩
      simp [ι23]
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₀, a₁, ha⟩
      rcases ih₂ with ⟨b₀, b₁, hb⟩
      refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
      have heq : p₁ + p₂ - (ι23 (a₀ + b₀) + MvPolynomial.X 2 * ι23 (a₁ + b₁)) =
          (p₁ - (ι23 a₀ + MvPolynomial.X 2 * ι23 a₁)) +
          (p₂ - (ι23 b₀ + MvPolynomial.X 2 * ι23 b₁)) := by
        simp [map_add]; ring
      rw [heq]
      exact I3.add_mem ha hb
    | mul_X p i ih =>
      rcases ih with ⟨a₀, a₁, ha⟩
      fin_cases i
      · refine ⟨a₀ * MvPolynomial.X 0, a₁ * MvPolynomial.X 0, ?_⟩
        change p * MvPolynomial.X 0 -
          (ι23 (a₀ * MvPolynomial.X 0) + MvPolynomial.X 2 * ι23 (a₁ * MvPolynomial.X 0)) ∈ I3
        have heq : p * MvPolynomial.X 0 -
            (ι23 (a₀ * MvPolynomial.X 0) + MvPolynomial.X 2 * ι23 (a₁ * MvPolynomial.X 0)) =
            (p - (ι23 a₀ + MvPolynomial.X 2 * ι23 a₁)) * MvPolynomial.X 0 := by
          simp [ι23, map_mul]; ring
        rw [heq]; exact I3.mul_mem_right _ ha
      · refine ⟨a₀ * MvPolynomial.X 1, a₁ * MvPolynomial.X 1, ?_⟩
        change p * MvPolynomial.X 1 -
          (ι23 (a₀ * MvPolynomial.X 1) + MvPolynomial.X 2 * ι23 (a₁ * MvPolynomial.X 1)) ∈ I3
        have heq : p * MvPolynomial.X 1 -
            (ι23 (a₀ * MvPolynomial.X 1) + MvPolynomial.X 2 * ι23 (a₁ * MvPolynomial.X 1)) =
            (p - (ι23 a₀ + MvPolynomial.X 2 * ι23 a₁)) * MvPolynomial.X 1 := by
          simp [ι23, map_mul]; ring
        rw [heq]; exact I3.mul_mem_right _ ha
      · refine ⟨a₁ * (MvPolynomial.X 0 * MvPolynomial.X 1), a₀, ?_⟩
        change p * MvPolynomial.X 2 -
          (ι23 (a₁ * (MvPolynomial.X 0 * MvPolynomial.X 1)) + MvPolynomial.X 2 * ι23 a₀) ∈ I3
        have heq : p * MvPolynomial.X 2 -
            (ι23 (a₁ * (MvPolynomial.X 0 * MvPolynomial.X 1)) + MvPolynomial.X 2 * ι23 a₀) =
            (p - (ι23 a₀ + MvPolynomial.X 2 * ι23 a₁)) * MvPolynomial.X 2 -
            (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) * ι23 a₁ := by
          simp [ι23, map_mul]; ring
        rw [heq]
        exact I3.sub_mem (I3.mul_mem_right _ ha)
          (I3.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _)))
  refine le_antisymm ?_ hle
  intro q hq
  have hq0_eq : a1Phi q = 0 := hq
  obtain ⟨q₀, q₁, hq_red⟩ := hred q
  have hzero : a1Phi (ι23 q₀ + MvPolynomial.X 2 * ι23 q₁) = 0 := by
    have hdiff : a1Phi (q - (ι23 q₀ + MvPolynomial.X 2 * ι23 q₁)) = 0 := hle hq_red
    rw [map_sub, hq0_eq, zero_sub, neg_eq_zero] at hdiff
    exact hdiff
  let sq : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] :
      Fin 2 → MvPolynomial (Fin 2) ℂ)
  have hcomp : a1Val.comp (a1Phi.comp ι23) = sq := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> dsimp only <;> simp [a1Phi, ι23, sq]
  have hval : sq q₀ + MvPolynomial.X 0 * MvPolynomial.X 1 * sq q₁ = 0 := by
    have := congrArg a1Val hzero
    simp only [map_add, map_mul, map_zero] at this
    change (a1Val.comp (a1Phi.comp ι23)) q₀ +
      a1Val (a1Phi (MvPolynomial.X 2)) * (a1Val.comp (a1Phi.comp ι23)) q₁ = 0 at this
    rw [hcomp] at this
    simpa [a1Phi] using this
  have hq0 : q₀ = 0 := by
    ext m
    have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext i; fin_cases i <;> dsimp only <;> simp
    rw [hm, MvPolynomial.coeff_zero]
    have hc := congrArg
      (MvPolynomial.coeff (Finsupp.single 0 (2 * m 0) + Finsupp.single 1 (2 * m 1))) hval
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero, (coeff_sq_aeval q₀ (m 0) (m 1)).1,
      (coeff_sq_aeval q₁ (m 0) (m 1)).2.2.1, add_zero] at hc
    exact hc
  have hq1 : q₁ = 0 := by
    ext m
    have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext i; fin_cases i <;> dsimp only <;> simp
    rw [hm, MvPolynomial.coeff_zero]
    have hc := congrArg
      (MvPolynomial.coeff (Finsupp.single 0 (2 * m 0 + 1) + Finsupp.single 1 (2 * m 1 + 1))) hval
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero, (coeff_sq_aeval q₀ (m 0) (m 1)).2.1,
      (coeff_sq_aeval q₁ (m 0) (m 1)).2.2.2, zero_add] at hc
    exact hc
  rw [hq0, hq1] at hq_red
  simpa using hq_red

private noncomputable def a1ConeEquivQuot :
    A1Cone ≃ₐ[ℂ]
      (MvPolynomial (Fin 3) ℂ ⧸
        Ideal.span
          ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2} :
            Set (MvPolynomial (Fin 3) ℂ))) :=
  (Ideal.quotientKerAlgEquivOfSurjective a1Phi_surjective).symm.trans
    (Ideal.quotientEquivAlgOfEq ℂ ker_a1Phi)

private lemma a1ConeEquivQuot_a1Phi (q : MvPolynomial (Fin 3) ℂ) :
    a1ConeEquivQuot (a1Phi q) =
      Ideal.Quotient.mk
        (Ideal.span
          ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2} :
            Set (MvPolynomial (Fin 3) ℂ))) q := by
  apply a1ConeEquivQuot.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  change (Ideal.quotientKerAlgEquivOfSurjective a1Phi_surjective)
    ((Ideal.quotientEquivAlgOfEq ℂ ker_a1Phi).symm (Ideal.Quotient.mk _ q)) = a1Phi q
  rw [Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk a1Phi_surjective q

private noncomputable def a1Eval0 : A1Cone →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (0 : Fin 2 → ℂ)).comp a1Val

@[local simp] private lemma a1Eval0_apply (x : A1Cone) :
    a1Eval0 x = MvPolynomial.aeval (0 : Fin 2 → ℂ) (a1Val x) := rfl

private lemma originIdeal_eq_ker : originIdeal = RingHom.ker a1Eval0.toRingHom := rfl

private lemma originIdeal_isMaximal : originIdeal.IsMaximal := by
  rw [originIdeal_eq_ker]
  refine RingHom.ker_isMaximal_of_surjective a1Eval0.toRingHom fun c =>
    ⟨algebraMap ℂ A1Cone c, by simp⟩

private lemma originIdeal_eq_span_xyz :
    originIdeal = Ideal.span ({a1X, a1Y, a1Z} : Set A1Cone) := by
  let J : Ideal A1Cone := Ideal.span {a1X, a1Y, a1Z}
  have hle : J ≤ originIdeal := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl) <;> (change a1Eval0 _ = 0; simp)
  have hsub : ∀ p (hp : p ∈ a1Cone),
      mkA1 p hp - algebraMap ℂ A1Cone (MvPolynomial.aeval (0 : Fin 2 → ℂ) p) ∈ J := by
    intro p hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro q (rfl | rfl | rfl)
      · have h0 : MvPolynomial.aeval (0 : Fin 2 → ℂ)
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2) = 0 := by simp
        rw [h0, map_zero, sub_zero]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · have h0 : MvPolynomial.aeval (0 : Fin 2 → ℂ)
            ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) = 0 := by simp
        rw [h0, map_zero, sub_zero]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have h0 : MvPolynomial.aeval (0 : Fin 2 → ℂ)
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1) = 0 := by simp
        rw [h0, map_zero, sub_zero]
        exact Ideal.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · intro c
      have heq : mkA1 (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) c)
          (Subalgebra.algebraMap_mem a1Cone c) = algebraMap ℂ A1Cone c := rfl
      rw [heq]
      simp [J]
    · intro x y hx hy ihx ihy
      have heq : mkA1 (x + y) (a1Cone.add_mem hx hy) -
            algebraMap ℂ A1Cone (MvPolynomial.aeval (0 : Fin 2 → ℂ) (x + y)) =
          (mkA1 x hx - algebraMap ℂ A1Cone (MvPolynomial.aeval 0 x)) +
          (mkA1 y hy - algebraMap ℂ A1Cone (MvPolynomial.aeval 0 y)) := by
        apply a1Val_injective
        change (x + y) - MvPolynomial.C (MvPolynomial.aeval (0 : Fin 2 → ℂ) (x + y)) =
          (x - MvPolynomial.C (MvPolynomial.aeval 0 x)) +
          (y - MvPolynomial.C (MvPolynomial.aeval 0 y))
        rw [map_add, map_add]
        ring
      rw [heq]
      exact J.add_mem ihx ihy
    · intro x y hx hy ihx ihy
      have heq : mkA1 (x * y) (a1Cone.mul_mem hx hy) -
            algebraMap ℂ A1Cone (MvPolynomial.aeval (0 : Fin 2 → ℂ) (x * y)) =
          (mkA1 x hx - algebraMap ℂ A1Cone (MvPolynomial.aeval 0 x)) * mkA1 y hy +
          algebraMap ℂ A1Cone (MvPolynomial.aeval 0 x) *
            (mkA1 y hy - algebraMap ℂ A1Cone (MvPolynomial.aeval 0 y)) := by
        apply a1Val_injective
        change (x * y) - MvPolynomial.C (MvPolynomial.aeval (0 : Fin 2 → ℂ) (x * y)) =
          (x - MvPolynomial.C (MvPolynomial.aeval 0 x)) * y +
          MvPolynomial.C (MvPolynomial.aeval 0 x) *
            (y - MvPolynomial.C (MvPolynomial.aeval 0 y))
        rw [map_mul, map_mul]
        ring
      rw [heq]
      exact J.add_mem (J.mul_mem_right _ ihx) (J.mul_mem_left _ ihy)
  refine le_antisymm ?_ hle
  intro x hx
  have hx0 : MvPolynomial.aeval (0 : Fin 2 → ℂ) (a1Val x) = 0 := hx
  have := hsub (a1Val x) (a1Val_mem x)
  rw [hx0, map_zero, sub_zero] at this
  exact this

private lemma originIdeal_not_two_generated :
    ¬ ∃ a b : A1Cone, originIdeal = Ideal.span ({a, b} : Set A1Cone) := by
  rintro ⟨a, b, hab⟩
  let d20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let d02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let L : A1Cone →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun x =>
        ![MvPolynomial.coeff d20 (a1Val x), MvPolynomial.coeff d02 (a1Val x),
          MvPolynomial.coeff d11 (a1Val x)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [map_smul, MvPolynomial.coeff_smul] }
  have hdeg_ge2 : ∀ (x : A1Cone), x ∈ originIdeal →
      ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < 2 → MvPolynomial.coeff m (a1Val x) = 0 := by
    intro x hx m hm
    by_contra hne
    have hmem : m ∈ (a1Val x).support := MvPolynomial.mem_support_iff.mpr hne
    have heven := (mem_a1Cone_iff_even (a1Val x)).mp (a1Val_mem x) m hmem
    have hm0 : m = 0 := by
      rcases heven with ⟨k, hk⟩
      have h0 : m 0 = 0 := by omega
      have h1 : m 1 = 0 := by omega
      ext i; fin_cases i <;> dsimp only <;> assumption
    rw [hm0] at hne
    have hc0 : MvPolynomial.coeff 0 (a1Val x) = a1Eval0 x := by
      simp [MvPolynomial.aeval_def, MvPolynomial.constantCoeff_eq]
    exact hne (hc0.trans hx)
  have hL_mul : ∀ x y : A1Cone, x ∈ originIdeal → y ∈ originIdeal → L (x * y) = 0 := by
    intro x y hx hy
    have hcoeff : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = 2 →
        MvPolynomial.coeff d (a1Val x * a1Val y) = 0 := by
      intro d hd
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = d := by simpa using hp
      have h0 : p.1 0 + p.2 0 = d 0 := DFunLike.congr_fun hsum 0
      have h1 : p.1 1 + p.2 1 = d 1 := DFunLike.congr_fun hsum 1
      by_cases hp1 : p.1 0 + p.1 1 < 2
      · rw [hdeg_ge2 x hx p.1 hp1, zero_mul]
      · have hp2 : p.2 0 + p.2 1 < 2 := by omega
        rw [hdeg_ge2 y hy p.2 hp2, mul_zero]
    ext i
    fin_cases i <;> dsimp only
    · exact hcoeff d20 (by simp [d20])
    · exact hcoeff d02 (by simp [d02])
    · exact hcoeff d11 (by simp [d11])
  have hL_smul : ∀ (r x : A1Cone), x ∈ originIdeal → L (r * x) = a1Eval0 r • L x := by
    intro r x hx
    have hsub : r - algebraMap ℂ A1Cone (a1Eval0 r) ∈ originIdeal := by
      change a1Eval0 (r - algebraMap ℂ A1Cone (a1Eval0 r)) = 0
      simp
    have heq : r * x = a1Eval0 r • x + (r - algebraMap ℂ A1Cone (a1Eval0 r)) * x := by
      rw [Algebra.smul_def]; ring
    rw [heq, map_add, map_smul, hL_mul _ _ hsub hx, add_zero]
  have ha : a ∈ originIdeal := by rw [hab]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hb : b ∈ originIdeal := by
    rw [hab]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hspan_top : Submodule.span ℂ ({L a, L b} : Set (Fin 3 → ℂ)) = ⊤ := by
    have hmem_span : ∀ z ∈ originIdeal,
        L z ∈ Submodule.span ℂ ({L a, L b} : Set (Fin 3 → ℂ)) := by
      intro z hz
      rw [hab, Ideal.mem_span_pair] at hz
      obtain ⟨r₁, r₂, rfl⟩ := hz
      rw [map_add, hL_smul r₁ a ha, hL_smul r₂ b hb]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hXmon : a1Val a1X = MvPolynomial.monomial d20 1 := by
      simp [d20, MvPolynomial.X_pow_eq_monomial]
    have hYmon : a1Val a1Y = MvPolynomial.monomial d02 1 := by
      simp [d02, MvPolynomial.X_pow_eq_monomial]
    have hZmon : a1Val a1Z = MvPolynomial.monomial d11 1 := by
      simp [d11, MvPolynomial.X, MvPolynomial.monomial_mul]
    have hne20_02 : d20 ≠ d02 := fun h => by
      have := DFunLike.congr_fun h 0; simp [d20, d02] at this
    have hne20_11 : d20 ≠ d11 := fun h => by
      have := DFunLike.congr_fun h 1; simp [d20, d11] at this
    have hne02_11 : d02 ≠ d11 := fun h => by
      have := DFunLike.congr_fun h 0; simp [d02, d11] at this
    have hLX : L a1X = Pi.single 0 1 := by
      ext i; fin_cases i <;> dsimp only <;>
        simp [L, hXmon, MvPolynomial.coeff_monomial, hne20_02, hne20_11]
    have hLY : L a1Y = Pi.single 1 1 := by
      ext i; fin_cases i <;> dsimp only <;>
        simp [L, hYmon, MvPolynomial.coeff_monomial, hne20_02.symm, hne02_11]
    have hLZ : L a1Z = Pi.single 2 1 := by
      ext i; fin_cases i <;> dsimp only <;>
        simp [L, hZmon, MvPolynomial.coeff_monomial, hne20_11.symm, hne02_11.symm]
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    rw [hv, ← hLX, ← hLY, ← hLZ]
    have hXmem : a1X ∈ originIdeal := by
      rw [originIdeal_eq_span_xyz]; exact Ideal.subset_span (by simp)
    have hYmem : a1Y ∈ originIdeal := by
      rw [originIdeal_eq_span_xyz]; exact Ideal.subset_span (by simp)
    have hZmem : a1Z ∈ originIdeal := by
      rw [originIdeal_eq_span_xyz]; exact Ideal.subset_span (by simp)
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_span _ hXmem))
        (Submodule.smul_mem _ _ (hmem_span _ hYmem)))
      (Submodule.smul_mem _ _ (hmem_span _ hZmem))
  have hle : Module.finrank ℂ (Fin 3 → ℂ) ≤ 2 := by
    have h1 : Module.finrank ℂ (Submodule.span ℂ ({L a, L b} : Set (Fin 3 → ℂ))) ≤
        ({L a, L b} : Finset (Fin 3 → ℂ)).card := by
      simpa using finrank_span_le_card ({L a, L b} : Set (Fin 3 → ℂ))
    rw [hspan_top, finrank_top] at h1
    exact h1.trans Finset.card_le_two
  have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
  omega

private lemma maximal_ne_origin_not_mem (P : Ideal A1Cone) (hP : P.IsMaximal)
    (hne : P ≠ originIdeal) : a1X ∉ P ∨ a1Y ∉ P := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨hX, hY⟩
  have hZ2 : a1Z ^ 2 ∈ P := by
    have : a1Z ^ 2 = a1X * a1Y := by
      apply a1Val_injective; simp; ring
    rw [this]
    exact P.mul_mem_right _ hX
  have hZ : a1Z ∈ P := hP.isPrime.mem_of_pow_mem 2 hZ2
  have hle : originIdeal ≤ P := by
    rw [originIdeal_eq_span_xyz, Ideal.span_le]
    rintro x (rfl | rfl | rfl)
    · exact hX
    · exact hY
    · exact hZ
  exact hne (originIdeal_isMaximal.eq_of_le hP.ne_top hle).symm

private noncomputable abbrev locA1XUnit :
    (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).unit

private noncomputable def locA1XFraw :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ]
      Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.aeval
    (![algebraMap (MvPolynomial (Fin 2) ℂ)
        (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) (MvPolynomial.X 0),
      (algebraMap (MvPolynomial (Fin 2) ℂ)
        (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) (MvPolynomial.X 1)) ^ 2 *
        (↑locA1XUnit⁻¹ : Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)),
      algebraMap (MvPolynomial (Fin 2) ℂ)
        (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) (MvPolynomial.X 1)] :
      Fin 3 → Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))

private lemma locA1XFraw_ker :
    ∀ x ∈ Ideal.span
        ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2} :
          Set (MvPolynomial (Fin 3) ℂ)),
      locA1XFraw x = 0 := by
  let L2 := Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
  have hu0 : (locA1XUnit : L2) =
      algebraMap (MvPolynomial (Fin 2) ℂ) L2 (MvPolynomial.X 0) :=
    (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).unit_spec
  have hle : Ideal.span
      ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2} :
        Set (MvPolynomial (Fin 3) ℂ)) ≤ RingHom.ker locA1XFraw.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change locA1XFraw (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) = 0
    simp only [map_sub, map_mul, map_pow, locA1XFraw, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    have hmul : (locA1XUnit : L2) * (↑locA1XUnit⁻¹ : L2) = 1 := Units.mul_inv locA1XUnit
    calc (locA1XUnit : L2) *
            (algebraMap (MvPolynomial (Fin 2) ℂ) L2 (MvPolynomial.X 1) ^ 2 *
              (↑locA1XUnit⁻¹ : L2)) -
          algebraMap (MvPolynomial (Fin 2) ℂ) L2 (MvPolynomial.X 1) ^ 2
        = ((locA1XUnit : L2) * (↑locA1XUnit⁻¹ : L2) - 1) *
            algebraMap (MvPolynomial (Fin 2) ℂ) L2 (MvPolynomial.X 1) ^ 2 := by ring
      _ = 0 := by rw [hmul, sub_self, zero_mul]
  exact fun x hx => hle hx

private noncomputable def locA1XF0 :
    A1Cone →ₐ[ℂ] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) :=
  (Ideal.Quotient.liftₐ _ locA1XFraw locA1XFraw_ker).comp a1ConeEquivQuot.toAlgHom

private lemma locA1XF0_a1Phi (q : MvPolynomial (Fin 3) ℂ) :
    locA1XF0 (a1Phi q) = locA1XFraw q := by
  change Ideal.Quotient.liftₐ _ locA1XFraw locA1XFraw_ker (a1ConeEquivQuot (a1Phi q)) = _
  rw [a1ConeEquivQuot_a1Phi]
  rfl

private lemma locA1XF0_a1X :
    locA1XF0 a1X =
      algebraMap (MvPolynomial (Fin 2) ℂ)
        (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) (MvPolynomial.X 0) := by
  have hX : a1X = a1Phi (MvPolynomial.X 0) := by simp [a1Phi]
  rw [hX, locA1XF0_a1Phi, locA1XFraw, MvPolynomial.aeval_X]
  rfl

private lemma locA1XF0_a1Y :
    locA1XF0 a1Y =
      (algebraMap (MvPolynomial (Fin 2) ℂ)
        (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) (MvPolynomial.X 1)) ^ 2 *
        (↑locA1XUnit⁻¹ : Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) := by
  have hY : a1Y = a1Phi (MvPolynomial.X 1) := by simp [a1Phi]
  rw [hY, locA1XF0_a1Phi, locA1XFraw, MvPolynomial.aeval_X]
  rfl

private lemma locA1XF0_a1Z :
    locA1XF0 a1Z =
      algebraMap (MvPolynomial (Fin 2) ℂ)
        (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)) (MvPolynomial.X 1) := by
  have hZ : a1Z = a1Phi (MvPolynomial.X 2) := by simp [a1Phi]
  rw [hZ, locA1XF0_a1Phi, locA1XFraw, MvPolynomial.aeval_X]
  rfl

private noncomputable def locA1XEquiv :
    Localization.Away a1X ≃ₐ[ℂ]
      Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
  let R2 := MvPolynomial (Fin 2) ℂ
  let s0 : R2 := MvPolynomial.X 0
  let L2 := Localization.Away s0
  have hu0 : (locA1XUnit : L2) = algebraMap R2 L2 s0 :=
    (IsLocalization.Away.algebraMap_isUnit s0).unit_spec
  have hF0_units : ∀ y : Submonoid.powers a1X, IsUnit (locA1XF0 y) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, locA1XF0_a1X]
    exact (IsLocalization.Away.algebraMap_isUnit s0).pow k
  let F : Localization.Away a1X →ₐ[ℂ] L2 := IsLocalization.liftAlgHom hF0_units
  let G0 : R2 →ₐ[ℂ] Localization.Away a1X :=
    MvPolynomial.aeval
      (![algebraMap A1Cone (Localization.Away a1X) a1X,
        algebraMap A1Cone (Localization.Away a1X) a1Z] : Fin 2 → Localization.Away a1X)
  have hG0_0 : G0 s0 = algebraMap A1Cone (Localization.Away a1X) a1X := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hG0_1 : G0 (MvPolynomial.X 1) = algebraMap A1Cone (Localization.Away a1X) a1Z := by
    change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hG0_units : ∀ y : Submonoid.powers s0, IsUnit (G0 y) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, hG0_0]
    exact (IsLocalization.Away.algebraMap_isUnit a1X).pow k
  let G : L2 →ₐ[ℂ] Localization.Away a1X := IsLocalization.liftAlgHom hG0_units
  have hF_map : ∀ a : A1Cone, F (algebraMap A1Cone (Localization.Away a1X) a) = locA1XF0 a :=
    fun a => IsLocalization.lift_eq hF0_units a
  have hG_map : ∀ r : R2, G (algebraMap R2 L2 r) = G0 r :=
    fun r => IsLocalization.lift_eq hG0_units r
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers s0)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change F (G (algebraMap R2 L2 s0)) = algebraMap R2 L2 s0
      rw [hG_map, hG0_0, hF_map, locA1XF0_a1X]
    · change F (G (algebraMap R2 L2 (MvPolynomial.X 1))) = algebraMap R2 L2 (MvPolynomial.X 1)
      rw [hG_map, hG0_1, hF_map, locA1XF0_a1Z]
  · apply IsLocalization.algHom_ext (Submonoid.powers a1X)
    ext y
    obtain ⟨q, rfl⟩ := a1Phi_surjective y
    suffices h : (G.comp F).comp ((Algebra.algHom ℂ A1Cone (Localization.Away a1X)).comp a1Phi) =
        (Algebra.algHom ℂ A1Cone (Localization.Away a1X)).comp a1Phi by
      exact AlgHom.congr_fun h q
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change G (F (algebraMap A1Cone _ (a1Phi (MvPolynomial.X 0)))) =
        algebraMap A1Cone _ (a1Phi (MvPolynomial.X 0))
      have hX : a1Phi (MvPolynomial.X 0) = a1X := by simp [a1Phi]
      rw [hX, hF_map, locA1XF0_a1X, hG_map, hG0_0]
    · change G (F (algebraMap A1Cone _ (a1Phi (MvPolynomial.X 1)))) =
        algebraMap A1Cone _ (a1Phi (MvPolynomial.X 1))
      have hY : a1Phi (MvPolynomial.X 1) = a1Y := by simp [a1Phi]
      rw [hY, hF_map, locA1XF0_a1Y, map_mul, map_pow, hG_map, hG0_1]
      have hGs : G (locA1XUnit : L2) = algebraMap A1Cone (Localization.Away a1X) a1X := by
        rw [hu0, hG_map, hG0_0]
      have hZ2 : algebraMap A1Cone (Localization.Away a1X) a1Z ^ 2 =
          algebraMap A1Cone (Localization.Away a1X) a1X *
            algebraMap A1Cone (Localization.Away a1X) a1Y := by
        rw [← map_pow, ← map_mul]
        congr 1
        apply a1Val_injective; simp; ring
      rw [hZ2, mul_comm (algebraMap A1Cone _ a1X), mul_assoc, ← hGs, ← map_mul]
      have hmul : (locA1XUnit : L2) * (↑locA1XUnit⁻¹ : L2) = 1 := Units.mul_inv locA1XUnit
      rw [hmul, map_one, mul_one]
    · change G (F (algebraMap A1Cone _ (a1Phi (MvPolynomial.X 2)))) =
        algebraMap A1Cone _ (a1Phi (MvPolynomial.X 2))
      have hZ : a1Phi (MvPolynomial.X 2) = a1Z := by simp [a1Phi]
      rw [hZ, hF_map, locA1XF0_a1Z, hG_map, hG0_1]

private noncomputable def a1Swap : A1Cone ≃ₐ[ℂ] A1Cone := by
  let sw : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (![MvPolynomial.X 1, MvPolynomial.X 0] : Fin 2 → MvPolynomial (Fin 2) ℂ)
  have hsw_mem : ∀ p ∈ a1Cone, sw p ∈ a1Cone := by
    intro p hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro q (rfl | rfl | rfl)
      · simpa [sw] using a1Val_mem a1Y
      · simpa [sw] using a1Val_mem a1X
      · have : sw (MvPolynomial.X 0 * MvPolynomial.X 1) =
            MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [sw, mul_comm]
        rw [this]; exact a1Val_mem a1Z
    · intro c
      rw [sw.commutes]
      exact Subalgebra.algebraMap_mem a1Cone c
    · intro x y _ _ hx hy; rw [map_add]; exact a1Cone.add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact a1Cone.mul_mem hx hy
  have hsw_inv : ∀ p, sw (sw p) = p := by
    intro p
    have hcomp : sw.comp sw = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> dsimp only <;> simp [sw]
    exact AlgHom.congr_fun hcomp p
  let f : A1Cone →ₐ[ℂ] A1Cone :=
    { toFun := fun x => mkA1 (sw (a1Val x)) (hsw_mem (a1Val x) (a1Val_mem x))
      map_one' := a1Val_injective (map_one sw)
      map_mul' := fun x y => a1Val_injective (map_mul sw (a1Val x) (a1Val y))
      map_zero' := a1Val_injective (map_zero sw)
      map_add' := fun x y => a1Val_injective (map_add sw (a1Val x) (a1Val y))
      commutes' := fun c => a1Val_injective (sw.commutes c) }
  exact AlgEquiv.ofAlgHom f f (by ext x; exact a1Val_injective (hsw_inv (a1Val x)))
    (by ext x; exact a1Val_injective (hsw_inv (a1Val x)))

private noncomputable def locA1YEquiv :
    Localization.Away a1Y ≃ₐ[ℂ]
      Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
  have hswapY : a1Swap a1Y = a1X := a1Val_injective (by simp [a1Swap])
  have hswapX : a1Swap a1X = a1Y := a1Val_injective (by simp [a1Swap])
  let F0 : A1Cone →ₐ[ℂ] Localization.Away a1X :=
    (Algebra.algHom ℂ A1Cone (Localization.Away a1X)).comp a1Swap.toAlgHom
  have hF0_u : ∀ y : Submonoid.powers a1Y, IsUnit (F0 y) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    have : F0 a1Y = algebraMap A1Cone (Localization.Away a1X) a1X := by
      change algebraMap A1Cone (Localization.Away a1X) (a1Swap a1Y) = _
      rw [hswapY]
    rw [this]
    exact (IsLocalization.Away.algebraMap_isUnit a1X).pow k
  let G0 : A1Cone →ₐ[ℂ] Localization.Away a1Y :=
    (Algebra.algHom ℂ A1Cone (Localization.Away a1Y)).comp a1Swap.toAlgHom
  have hG0_u : ∀ y : Submonoid.powers a1X, IsUnit (G0 y) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    have : G0 a1X = algebraMap A1Cone (Localization.Away a1Y) a1Y := by
      change algebraMap A1Cone (Localization.Away a1Y) (a1Swap a1X) = _
      rw [hswapX]
    rw [this]
    exact (IsLocalization.Away.algebraMap_isUnit a1Y).pow k
  let F : Localization.Away a1Y →ₐ[ℂ] Localization.Away a1X := IsLocalization.liftAlgHom hF0_u
  let G : Localization.Away a1X →ₐ[ℂ] Localization.Away a1Y := IsLocalization.liftAlgHom hG0_u
  have hF_map : ∀ a : A1Cone, F (algebraMap A1Cone (Localization.Away a1Y) a) = F0 a :=
    fun a => IsLocalization.lift_eq hF0_u a
  have hG_map : ∀ a : A1Cone, G (algebraMap A1Cone (Localization.Away a1X) a) = G0 a :=
    fun a => IsLocalization.lift_eq hG0_u a
  let eYX : Localization.Away a1Y ≃ₐ[ℂ] Localization.Away a1X :=
    AlgEquiv.ofAlgHom F G
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers a1X)
        ext x
        change F (G (algebraMap A1Cone (Localization.Away a1X) x)) =
          algebraMap A1Cone (Localization.Away a1X) x
        rw [hG_map]
        change F (algebraMap A1Cone (Localization.Away a1Y) (a1Swap x)) = _
        rw [hF_map]
        change algebraMap A1Cone (Localization.Away a1X) (a1Swap (a1Swap x)) = _
        have : a1Swap (a1Swap x) = x := a1Swap.symm_apply_apply x
        rw [this])
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers a1Y)
        ext x
        change G (F (algebraMap A1Cone (Localization.Away a1Y) x)) =
          algebraMap A1Cone (Localization.Away a1Y) x
        rw [hF_map]
        change G (algebraMap A1Cone (Localization.Away a1X) (a1Swap x)) = _
        rw [hG_map]
        change algebraMap A1Cone (Localization.Away a1Y) (a1Swap (a1Swap x)) = _
        have : a1Swap (a1Swap x) = x := a1Swap.symm_apply_apply x
        rw [this])
  exact eYX.trans locA1XEquiv

private lemma a1_example_4a :
    a1X ^ 2 - 1 ∉ originIdeal ∧
      ∃ f : Fin 1 → (A1Cone ⧸ Ideal.span {a1X ^ 2 - 1}),
        Submodule.span A1Cone (Set.range f) = ⊤ ∧
        ∀ ϕ : A1Cone →ₗ[A1Cone] (Fin 1 → A1Cone),
          IsLift f ϕ → ¬ IsLocallyFree A1Cone (Coker ϕ) := by
  refine ⟨?_, ?_⟩
  · change a1Eval0 (a1X ^ 2 - 1) ≠ 0
    simp
  · let S := A1Cone ⧸ Ideal.span ({a1X ^ 2 - 1} : Set A1Cone)
    let f : Fin 1 → S := ![Ideal.Quotient.mk _ a1X]
    refine ⟨f, ?_, ?_⟩
    · rw [eq_top_iff]
      intro s _
      refine Submodule.Quotient.induction_on _ s fun r => ?_
      have hsq : Ideal.Quotient.mk (Ideal.span ({a1X ^ 2 - 1} : Set A1Cone)) (a1X ^ 2) = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      have hrepr : (r * a1X) • f 0 = Ideal.Quotient.mk _ r := by
        change Ideal.Quotient.mk _ (r * a1X) * Ideal.Quotient.mk _ a1X = Ideal.Quotient.mk _ r
        rw [← map_mul, mul_assoc, ← sq, map_mul, hsq, mul_one]
      change Ideal.Quotient.mk _ r ∈ _
      rw [← hrepr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · intro ϕ hϕ hlf
      have hnotu : ¬ IsUnit (a1X ^ 2 - 1) := by
        intro hu
        let ev1 : A1Cone →ₐ[ℂ] ℂ := (MvPolynomial.aeval (![1, 0] : Fin 2 → ℂ)).comp a1Val
        have h0 : ev1 (a1X ^ 2 - 1) = 0 := by simp [ev1]
        exact (hu.map ev1.toRingHom).ne_zero h0
      have hker : RingHom.ker (algebraMap A1Cone S) = Ideal.span {a1X ^ 2 - 1} := Ideal.mk_ker
      have htop : Ideal.span (Set.range (ϕ 1)) = ⊤ :=
        (locallyFree_iff_span_eq_top (phi_one_ne_zero hnotu hker hϕ)).mp hlf
      have hrange : Set.range (ϕ 1) = {ϕ 1 0} := by
        ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; rw [Fin.eq_zero i]
        · rintro rfl; exact ⟨0, rfl⟩
      rw [hrange, Ideal.span_singleton_eq_top] at htop
      let evPoly : A1Cone →ₐ[ℂ] Polynomial ℂ :=
        (MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial ℂ)).comp a1Val
      have huP : IsUnit (evPoly (ϕ 1 0)) := htop.map evPoly.toRingHom
      obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp huP
      have hlift1 := (isLift_iff f ϕ).mp hϕ
      rw [Fin.sum_univ_one] at hlift1
      have hmk_eq : Ideal.Quotient.mk (Ideal.span ({a1X ^ 2 - 1} : Set A1Cone))
          (ϕ 1 0 * a1X) = 1 := by
        rw [map_mul]
        exact hlift1
      have hmem : ϕ 1 0 * a1X - 1 ∈ Ideal.span ({a1X ^ 2 - 1} : Set A1Cone) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          map_one (Ideal.Quotient.mk (Ideal.span ({a1X ^ 2 - 1} : Set A1Cone))), hmk_eq, sub_self]
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hqP := congrArg evPoly hq
      have hX_P : evPoly a1X = Polynomial.X ^ 2 := by simp [evPoly]
      simp only [map_sub, map_mul, map_pow, map_one, hX_P, ← hc] at hqP
      have he1 := congrArg (Polynomial.eval (1 : ℂ)) hqP
      have heI := congrArg (Polynomial.eval Complex.I) hqP
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Complex.I_sq] at he1 heI
      norm_num at he1 heI
      have hc1 : c = 1 := by linear_combination he1
      have hcI : c = -1 := by linear_combination -heI
      rw [hc1] at hcI
      norm_num at hcI

private lemma a1_example_4b :
    a1X - 1 ∉ originIdeal ∧
      ∃ (f : Fin 1 → (A1Cone ⧸ Ideal.span {a1X - 1}))
        (ϕ₁ ϕ₂ : A1Cone →ₗ[A1Cone] (Fin 1 → A1Cone)),
        Submodule.span A1Cone (Set.range f) = ⊤ ∧
        IsLift f ϕ₁ ∧ Module.Free A1Cone (Coker ϕ₁) ∧
        IsLift f ϕ₂ ∧ ¬ IsLocallyFree A1Cone (Coker ϕ₂) := by
  refine ⟨?_, ?_⟩
  · change a1Eval0 (a1X - 1) ≠ 0
    simp
  · let S := A1Cone ⧸ Ideal.span ({a1X - 1} : Set A1Cone)
    let f : Fin 1 → S := ![1]
    let ϕ₁ : A1Cone →ₗ[A1Cone] (Fin 1 → A1Cone) :=
      LinearMap.toSpanSingleton A1Cone (Fin 1 → A1Cone) ![1]
    let ϕ₂ : A1Cone →ₗ[A1Cone] (Fin 1 → A1Cone) :=
      LinearMap.toSpanSingleton A1Cone (Fin 1 → A1Cone) ![a1X]
    have hϕ₂0 : ϕ₂ 1 0 = a1X := by simp [ϕ₂]
    have hlift2 : IsLift f ϕ₂ := by
      rw [isLift_iff, Fin.sum_univ_one, hϕ₂0]
      change Ideal.Quotient.mk (Ideal.span ({a1X - 1} : Set A1Cone)) a1X * 1 = 1
      rw [mul_one, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    refine ⟨f, ϕ₁, ϕ₂, ?_, ?_, ?_, hlift2, ?_⟩
    · rw [eq_top_iff]
      intro s _
      refine Submodule.Quotient.induction_on _ s fun r => ?_
      have : r • f 0 = Ideal.Quotient.mk _ r := by
        change Ideal.Quotient.mk _ r * 1 = Ideal.Quotient.mk _ r
        exact mul_one _
      change Ideal.Quotient.mk _ r ∈ _
      rw [← this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [isLift_iff]; simp [f, ϕ₁]
    · exact Module.Free.of_equiv (cokerEquivOfUnitCoord ϕ₁ 0 (by simp [ϕ₁])).symm
    · intro hlf
      have hnotu : ¬ IsUnit (a1X - 1) := by
        intro hu
        let ev1 : A1Cone →ₐ[ℂ] ℂ := (MvPolynomial.aeval (![1, 0] : Fin 2 → ℂ)).comp a1Val
        have h0 : ev1 (a1X - 1) = 0 := by simp [ev1]
        exact (hu.map ev1.toRingHom).ne_zero h0
      have hker : RingHom.ker (algebraMap A1Cone S) = Ideal.span {a1X - 1} := Ideal.mk_ker
      have htop : Ideal.span (Set.range (ϕ₂ 1)) = ⊤ :=
        (locallyFree_iff_span_eq_top (phi_one_ne_zero hnotu hker hlift2)).mp hlf
      have hle : Ideal.span (Set.range (ϕ₂ 1)) ≤ originIdeal := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [Fin.eq_zero i, hϕ₂0]
        change a1Eval0 a1X = 0
        simp
      rw [htop] at hle
      exact originIdeal_isMaximal.ne_top (top_unique hle)

private lemma aeval_X_sq_eq_comp (q : Polynomial ℂ) :
    Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℂ) q = q.comp (Polynomial.X ^ 2) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n c =>
    simp [Polynomial.monomial_comp, Polynomial.C_mul_X_pow_eq_monomial, ← pow_mul]

private lemma coeff_comp_X_sq (q : Polynomial ℂ) (k : ℕ) :
    (q.comp (Polynomial.X ^ 2)).coeff (2 * k) = q.coeff k ∧
    (q.comp (Polynomial.X ^ 2)).coeff (2 * k + 1) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp [Polynomial.add_comp, ih₁, ih₂]
  | monomial n c =>
    rw [Polynomial.monomial_comp, ← pow_mul]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    constructor
    · by_cases h : k = n
      · subst h; simp
      · have h2 : 2 * k ≠ 2 * n := by omega
        simp [h2, Ne.symm h]
    · have h2 : 2 * k + 1 ≠ 2 * n := by omega
      simp [h2]

private lemma a1_example_4c :
    a1Y - a1X ^ 2 ∈ originIdeal ∧
      letI := a1CuspAlgebra
      RingHom.ker (algebraMap A1Cone (Polynomial ℂ)) = Ideal.span {a1Y - a1X ^ 2} ∧
      Submodule.span A1Cone (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial ℂ)) = ⊤ ∧
      (∃ ϕ : A1Cone →ₗ[A1Cone] (Fin 2 → A1Cone),
        IsLift (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) ϕ ∧
        Module.Free A1Cone (Coker ϕ)) ∧
      (∃ ϕ : A1Cone →ₗ[A1Cone] (Fin 2 → A1Cone),
        IsLift (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) ϕ ∧
        ¬ IsLocallyFree A1Cone (Coker ϕ)) := by
  let _ : Algebra A1Cone (Polynomial ℂ) := a1CuspAlgebra
  have hmem0 : a1Y - a1X ^ 2 ∈ originIdeal := by
    change a1Eval0 (a1Y - a1X ^ 2) = 0
    simp
  have hcuspX : a1CuspAlgHom a1X = Polynomial.X ^ 2 := by simp [a1CuspAlgHom]
  have hcuspY : a1CuspAlgHom a1Y = Polynomial.X ^ 4 := by
    simp [a1CuspAlgHom]; ring
  have hcuspZ : a1CuspAlgHom a1Z = Polynomial.X ^ 3 := by
    simp [a1CuspAlgHom]; ring
  have hker : RingHom.ker (algebraMap A1Cone (Polynomial ℂ)) = Ideal.span {a1Y - a1X ^ 2} := by
    have hle : Ideal.span ({a1Y - a1X ^ 2} : Set A1Cone) ≤
        RingHom.ker (algebraMap A1Cone (Polynomial ℂ)) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change a1CuspAlgHom (a1Y - a1X ^ 2) = 0
      rw [map_sub, map_pow, hcuspY, hcuspX]
      ring
    refine le_antisymm ?_ hle
    intro x hx
    obtain ⟨q, rfl⟩ := a1Phi_surjective x
    let J3 : Ideal (MvPolynomial (Fin 3) ℂ) :=
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2,
        MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2}
    let ι13 : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := Polynomial.aeval (MvPolynomial.X 0)
    have hJ3_map : ∀ p ∈ J3, a1Phi p ∈ Ideal.span ({a1Y - a1X ^ 2} : Set A1Cone) := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro g (rfl | rfl)
        · have h0 : a1Phi (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) = 0 := by
            apply a1Val_injective; simp [a1Phi]; ring
          rw [h0]; exact Ideal.zero_mem _
        · have h1 : a1Phi (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) = a1Y - a1X ^ 2 := by
            simp [a1Phi]
          rw [h1]; exact Ideal.subset_span (Set.mem_singleton _)
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro p₁ p₂ _ _ h₁ h₂; rw [map_add]; exact Ideal.add_mem _ h₁ h₂
      · intro r p₁ _ h₁; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h₁
    have hred : ∀ p : MvPolynomial (Fin 3) ℂ,
        ∃ q₀ q₁ : Polynomial ℂ, p - (ι13 q₀ + MvPolynomial.X 2 * ι13 q₁) ∈ J3 := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨Polynomial.C c, 0, ?_⟩
        simp [ι13]
      | add p₁ p₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨a₀, a₁, ha⟩
        rcases ih₂ with ⟨b₀, b₁, hb⟩
        refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
        have heq : p₁ + p₂ - (ι13 (a₀ + b₀) + MvPolynomial.X 2 * ι13 (a₁ + b₁)) =
            (p₁ - (ι13 a₀ + MvPolynomial.X 2 * ι13 a₁)) +
            (p₂ - (ι13 b₀ + MvPolynomial.X 2 * ι13 b₁)) := by simp [map_add]; ring
        rw [heq]; exact J3.add_mem ha hb
      | mul_X p₁ i ih =>
        rcases ih with ⟨a₀, a₁, ha⟩
        fin_cases i
        · refine ⟨a₀ * Polynomial.X, a₁ * Polynomial.X, ?_⟩
          change p₁ * MvPolynomial.X 0 -
            (ι13 (a₀ * Polynomial.X) + MvPolynomial.X 2 * ι13 (a₁ * Polynomial.X)) ∈ J3
          have heq : p₁ * MvPolynomial.X 0 -
              (ι13 (a₀ * Polynomial.X) + MvPolynomial.X 2 * ι13 (a₁ * Polynomial.X)) =
              (p₁ - (ι13 a₀ + MvPolynomial.X 2 * ι13 a₁)) * MvPolynomial.X 0 := by
            simp [ι13, map_mul]; ring
          rw [heq]; exact J3.mul_mem_right _ ha
        · refine ⟨a₀ * Polynomial.X ^ 2, a₁ * Polynomial.X ^ 2, ?_⟩
          change p₁ * MvPolynomial.X 1 -
            (ι13 (a₀ * Polynomial.X ^ 2) + MvPolynomial.X 2 * ι13 (a₁ * Polynomial.X ^ 2)) ∈ J3
          have heq : p₁ * MvPolynomial.X 1 -
              (ι13 (a₀ * Polynomial.X ^ 2) + MvPolynomial.X 2 * ι13 (a₁ * Polynomial.X ^ 2)) =
              (p₁ - (ι13 a₀ + MvPolynomial.X 2 * ι13 a₁)) * MvPolynomial.X 1 +
              (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) * (ι13 a₀ + MvPolynomial.X 2 * ι13 a₁) := by
            simp [ι13, map_mul, map_pow]; ring
          rw [heq]
          exact J3.add_mem (J3.mul_mem_right _ ha)
            (J3.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · refine ⟨a₁ * Polynomial.X ^ 3, a₀, ?_⟩
          change p₁ * MvPolynomial.X 2 -
            (ι13 (a₁ * Polynomial.X ^ 3) + MvPolynomial.X 2 * ι13 a₀) ∈ J3
          have heq : p₁ * MvPolynomial.X 2 -
              (ι13 (a₁ * Polynomial.X ^ 3) + MvPolynomial.X 2 * ι13 a₀) =
              (p₁ - (ι13 a₀ + MvPolynomial.X 2 * ι13 a₁)) * MvPolynomial.X 2 -
              (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) * ι13 a₁ +
              MvPolynomial.X 0 * (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) * ι13 a₁ := by
            simp [ι13, map_mul, map_pow]; ring
          rw [heq]
          exact J3.add_mem
            (J3.sub_mem (J3.mul_mem_right _ ha)
              (J3.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))))
            (J3.mul_mem_right _ (J3.mul_mem_left _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    obtain ⟨q₀, q₁, hq_red⟩ := hred q
    have hcomp_ι : a1CuspAlgHom.comp (a1Phi.comp ι13) =
        Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℂ) := by
      apply Polynomial.algHom_ext
      simp [ι13, a1Phi, hcuspX]
    have hzero : q₀.comp (Polynomial.X ^ 2) +
        Polynomial.X ^ 3 * q₁.comp (Polynomial.X ^ 2) = 0 := by
      have hdiff0 : a1CuspAlgHom (a1Phi (q - (ι13 q₀ + MvPolynomial.X 2 * ι13 q₁))) = 0 :=
        hle (hJ3_map _ hq_red)
      have hq0 : a1CuspAlgHom (a1Phi q) = 0 := hx
      rw [map_sub, map_sub, hq0, zero_sub, neg_eq_zero, map_add, map_add, map_mul,
        map_mul] at hdiff0
      have h1 : a1CuspAlgHom (a1Phi (ι13 q₀)) = q₀.comp (Polynomial.X ^ 2) := by
        change (a1CuspAlgHom.comp (a1Phi.comp ι13)) q₀ = _
        rw [hcomp_ι, aeval_X_sq_eq_comp]
      have h2 : a1CuspAlgHom (a1Phi (ι13 q₁)) = q₁.comp (Polynomial.X ^ 2) := by
        change (a1CuspAlgHom.comp (a1Phi.comp ι13)) q₁ = _
        rw [hcomp_ι, aeval_X_sq_eq_comp]
      rw [h1, h2] at hdiff0
      simpa [a1Phi, hcuspZ] using hdiff0
    have hq0_zero : q₀ = 0 := by
      ext k
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k)) hzero
      rw [Polynomial.coeff_add, Polynomial.coeff_zero, (coeff_comp_X_sq q₀ k).1] at hc
      have hodd : (Polynomial.X ^ 3 * q₁.comp (Polynomial.X ^ 2)).coeff (2 * k) = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · have : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
          rw [this]
          exact (coeff_comp_X_sq q₁ (k - 2)).2
        · rfl
      rw [hodd, add_zero] at hc
      simpa using hc
    have hq1_zero : q₁ = 0 := by
      ext k
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k + 3)) hzero
      rw [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
      have heven : (q₀.comp (Polynomial.X ^ 2)).coeff (2 * k + 3) = 0 := by
        have : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
        rw [this]
        exact (coeff_comp_X_sq q₀ (k + 1)).2
      have hodd : (Polynomial.X ^ 3 * q₁.comp (Polynomial.X ^ 2)).coeff (2 * k + 3) =
          q₁.coeff k := by
        rw [Polynomial.coeff_X_pow_mul']
        have hge : 3 ≤ 2 * k + 3 := by omega
        rw [if_pos hge, show 2 * k + 3 - 3 = 2 * k by omega]
        exact (coeff_comp_X_sq q₁ k).1
      rw [heven, zero_add, hodd] at hc
      simpa using hc
    rw [hq0_zero, hq1_zero] at hq_red
    simp only [map_zero, mul_zero, add_zero, sub_zero] at hq_red
    exact hJ3_map q hq_red
  have hspan :
      Submodule.span A1Cone (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial ℂ)) = ⊤ := by
    suffices hmem : ∀ p : Polynomial ℂ,
        p ∈ Submodule.span A1Cone (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial ℂ)) by
      exact eq_top_iff.mpr fun p _ => hmem p
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | monomial n c =>
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hrepr : (algebraMap ℂ A1Cone c * a1X ^ k) •
            (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) 0 = Polynomial.monomial (k + k) c := by
          change a1CuspAlgHom (algebraMap ℂ A1Cone c * a1X ^ k) * 1 = _
          rw [map_mul, map_pow, a1CuspAlgHom.commutes, hcuspX, mul_one, ← pow_mul, two_mul,
            ← Polynomial.C_eq_algebraMap, Polynomial.C_mul_X_pow_eq_monomial]
        rw [← hrepr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · have hrepr : (algebraMap ℂ A1Cone c * a1X ^ k) •
            (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) 1 = Polynomial.monomial (2 * k + 1) c := by
          change a1CuspAlgHom (algebraMap ℂ A1Cone c * a1X ^ k) * Polynomial.X = _
          rw [map_mul, map_pow, a1CuspAlgHom.commutes, hcuspX, ← pow_mul, mul_assoc, ← pow_succ,
            ← Polynomial.C_eq_algebraMap, Polynomial.C_mul_X_pow_eq_monomial]
        rw [← hrepr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  refine ⟨hmem0, hker, hspan, ?_, ?_⟩
  · let ϕ₁ : A1Cone →ₗ[A1Cone] (Fin 2 → A1Cone) :=
      LinearMap.toSpanSingleton A1Cone (Fin 2 → A1Cone) ![1, 0]
    refine ⟨ϕ₁, ?_, Module.Free.of_equiv (cokerEquivOfUnitCoord ϕ₁ 0 (by simp [ϕ₁])).symm⟩
    rw [isLift_iff]
    simp [ϕ₁, Fin.sum_univ_two]
  · let ϕ₂ : A1Cone →ₗ[A1Cone] (Fin 2 → A1Cone) :=
      LinearMap.toSpanSingleton A1Cone (Fin 2 → A1Cone) ![1 + (a1Y - a1X ^ 2), 0]
    have hϕ₂0 : ϕ₂ 1 0 = 1 + (a1Y - a1X ^ 2) := by simp [ϕ₂]
    have hϕ₂1 : ϕ₂ 1 1 = 0 := by simp [ϕ₂]
    have hlift2 : IsLift (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) ϕ₂ := by
      rw [isLift_iff, Fin.sum_univ_two, hϕ₂0, hϕ₂1, zero_smul, add_zero]
      change a1CuspAlgHom (1 + (a1Y - a1X ^ 2)) * 1 = 1
      rw [map_add, map_one, map_sub, map_pow, hcuspY, hcuspX]
      ring
    refine ⟨ϕ₂, hlift2, ?_⟩
    intro hlf
    have hnotu : ¬ IsUnit (a1Y - a1X ^ 2) := fun hu =>
      (hu.map a1Eval0.toRingHom).ne_zero hmem0
    have htop : Ideal.span (Set.range (ϕ₂ 1)) = ⊤ :=
      (locallyFree_iff_span_eq_top (phi_one_ne_zero hnotu hker hlift2)).mp hlf
    let evI : A1Cone →ₐ[ℂ] ℂ := (MvPolynomial.aeval (![0, Complex.I] : Fin 2 → ℂ)).comp a1Val
    have hle : Ideal.span (Set.range (ϕ₂ 1)) ≤ RingHom.ker evI.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change evI (ϕ₂ 1 0) = 0
        rw [hϕ₂0]
        simp [evI, Complex.I_sq]
      · change evI (ϕ₂ 1 1) = 0
        rw [hϕ₂1, map_zero]
    rw [htop] at hle
    have h1 : evI 1 = 0 := hle Submodule.mem_top
    rw [map_one] at h1
    exact one_ne_zero h1

end OMA.Proof_mo_343548

open OMA.Proof_mo_343548

theorem OMA.solution : type_of% @OMA.S_mo_343548.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ h hh S _ _ hker n f _ ϕ hϕ
    have hne := phi_one_ne_zero hh hker hϕ
    refine ⟨locallyFree_iff_span_eq_top hne, ?_, split_iff_span_eq_top ϕ,
      free_iff_basis_extension hne⟩
    exact (projective_iff_split hne).trans (split_iff_span_eq_top ϕ)
  · intro R _ h S _ _ hker n f hf ϕ hϕ
    exact span_sup_h_eq_top hker f hf ϕ hϕ
  · intro R _ _ h hh S _ _ hker n f hf ϕ hϕ
    exact locallyFree_iff_off_C hh hker f hf ϕ hϕ
  · intro R _ _ _ h hh S _ _ hker n f hf ϕ hϕ
    exact localRing_coker_equiv hh hker f hf ϕ hϕ
  · intro R _ h _
    exact ker_integralClosure_eq h
  · intro R _ _ h _ S _ _ _ n f h1
    exact exists_free_lift_of_one_mem f h1
  · exact ⟨a1Cone_isIntegrallyClosed, ⟨a1ConeEquivQuot⟩, originIdeal_isMaximal,
      originIdeal_not_two_generated, maximal_ne_origin_not_mem, ⟨locA1XEquiv⟩, ⟨locA1YEquiv⟩,
      a1_example_4a, a1_example_4b, a1_example_4c⟩
