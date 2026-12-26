import OMAStatements.S_mo_56165

open OMA.S_mo_56165 PowerSeries

namespace OMA.P56165

variable {K : Type} [Field K]

theorem c0_mul (f g : PowerSeries K) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_zero_eq_constantCoeff_apply]

theorem c1_mul (f g : PowerSeries K) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

theorem decomp (f : PowerSeries K) :
    f = C (coeff 0 f) + C (coeff 1 f) * X + X ^ 2 * mk (fun n => coeff (n + 2) f) := by
  ext n
  rcases n with _ | _ | n <;> simp [coeff_X_pow_mul', coeff_X, coeff_C, coeff_C_mul]

noncomputable def phi (a : K) : PowerSeries K →ₗ[K] K := coeff 1 - a • coeff 0

noncomputable def P : Option K → Submodule K (PowerSeries K)
  | none => LinearMap.ker (coeff 0)
  | some a => LinearMap.ker (phi a)

theorem mem_none (f : PowerSeries K) : f ∈ P none ↔ coeff 0 f = 0 := LinearMap.mem_ker

theorem mem_some (a : K) (f : PowerSeries K) : f ∈ P (some a) ↔ coeff 1 f = a * coeff 0 f := by
  show f ∈ LinearMap.ker (phi a) ↔ _
  rw [LinearMap.mem_ker, phi, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]

theorem P_stable (o : Option K) : ∀ f ∈ cuspRing K, ∀ m ∈ P o, f * m ∈ P o := by
  intro f hf m hm
  have hf' : coeff 1 f = 0 := hf
  cases o with
  | none =>
    rw [mem_none] at hm ⊢
    rw [c0_mul, hm, mul_zero]
  | some a =>
    rw [mem_some] at hm ⊢
    rw [c0_mul, c1_mul, hm, hf']
    ring

theorem P_mem (o : Option K) : P o ∈ jac K := by
  refine ⟨P_stable o, ?_⟩
  obtain ⟨φ, hφ, hker⟩ : ∃ φ : PowerSeries K →ₗ[K] K, Function.Surjective φ ∧ LinearMap.ker φ = P o := by
    cases o with
    | none => exact ⟨coeff 0, fun c => ⟨C c, by simp [coeff_C]⟩, rfl⟩
    | some a => exact ⟨phi a, fun c => ⟨C c * X, by simp [phi, coeff_C_mul, coeff_X]⟩, rfl⟩
  rw [← hker, (φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_self]

theorem P_inj : Function.Injective (P (K := K)) := by
  intro o o' h
  have key : ∀ f, f ∈ P o ↔ f ∈ P o' := fun f => by rw [h]
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some b =>
      have := (key X).mp ((mem_none X).mpr (by simp [coeff_X]))
      rw [mem_some] at this
      simp [coeff_X] at this
  | some a =>
    cases o' with
    | none =>
      have := (key X).mpr ((mem_none X).mpr (by simp [coeff_X]))
      rw [mem_some] at this
      simp [coeff_X] at this
    | some b =>
      have := (key (1 + C a * X)).mp ((mem_some a _).mpr (by simp [coeff_X, coeff_C_mul, coeff_one]))
      rw [mem_some] at this
      have hab : a = b := by simpa [coeff_X, coeff_C_mul, coeff_one] using this
      rw [hab]

theorem jac_sub (M : Submodule K (PowerSeries K)) (hM : M ∈ jac K) : ∃ o, M = P o := by
  obtain ⟨hst, hfin⟩ := hM
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hfin
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (p := M) v
  have hg : g ∉ M := fun h => hv0 ((Submodule.Quotient.mk_eq_zero (p := M)).mpr h)
  have hspan : ∀ f, ∃ c : K, f - c • g ∈ M := by
    intro f
    obtain ⟨c, hc⟩ := hv (Submodule.Quotient.mk f)
    refine ⟨c, (Submodule.Quotient.mk_eq_zero (p := M)).mp ?_⟩
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hc, sub_self]
  have hX2 : (X ^ 2 : PowerSeries K) ∈ cuspRing K := by
    show coeff 1 (X ^ 2 : PowerSeries K) = 0
    simp [coeff_X_pow]
  have hkey : ∀ f, X ^ 2 * f ∈ M := by
    have hg2 : X ^ 2 * g ∈ M := by
      obtain ⟨c, hc⟩ := hspan (X ^ 2 * g)
      by_cases hc0 : c = 0
      · simpa [hc0] using hc
      · exfalso
        obtain ⟨u, hu⟩ : ∃ u : PowerSeries K, u = X ^ 2 - C c := ⟨_, rfl⟩
        have e0 : coeff 0 u = -c := by simp [hu, coeff_X_pow, coeff_C]
        have e1 : coeff 1 u = 0 := by simp [hu, coeff_X_pow, coeff_C]
        have hu0 : constantCoeff u ≠ 0 := by
          rw [← coeff_zero_eq_constantCoeff_apply, e0]
          exact neg_ne_zero.mpr hc0
        have huv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hu0
        have hv1 : u⁻¹ ∈ cuspRing K := by
          show coeff 1 u⁻¹ = 0
          have h1 := congrArg (coeff 1) huv
          rw [c1_mul, e0, e1, coeff_one] at h1
          simp at h1
          exact h1.resolve_left hc0
        have hug : u * g ∈ M := by
          have : u * g = X ^ 2 * g - c • g := by rw [hu, smul_eq_C_mul]; ring
          rw [this]
          exact hc
        apply hg
        have := hst _ hv1 _ hug
        rwa [← mul_assoc, mul_comm u⁻¹ u, huv, one_mul] at this
    intro f
    obtain ⟨c, hc⟩ := hspan f
    have : X ^ 2 * f = c • (X ^ 2 * g) + X ^ 2 * (f - c • g) := by
      rw [smul_eq_C_mul, smul_eq_C_mul]
      ring
    rw [this]
    exact M.add_mem (M.smul_mem c hg2) (hst _ hX2 _ hc)
  by_cases hXM : (X : PowerSeries K) ∈ M
  · refine ⟨none, ?_⟩
    have hback : ∀ f : PowerSeries K, coeff 0 f = 0 → f ∈ M := by
      intro f hf
      rw [decomp f, hf, map_zero, zero_add, ← smul_eq_C_mul]
      exact M.add_mem (M.smul_mem _ hXM) (hkey _)
    ext f
    rw [mem_none]
    refine ⟨fun hf => ?_, hback f⟩
    by_contra h0
    apply hg
    have hC : C (coeff 0 f) ∈ M := by
      have := M.sub_mem hf (hback (f - C (coeff 0 f)) (by simp [coeff_C]))
      rwa [sub_sub_cancel] at this
    have h1 : (1 : PowerSeries K) ∈ M := by
      convert M.smul_mem (coeff 0 f)⁻¹ hC using 1
      rw [smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ h0, map_one]
    convert M.add_mem (M.smul_mem (coeff 0 g) h1) (hback (g - C (coeff 0 g)) (by simp [coeff_C])) using 1
    rw [smul_eq_C_mul]
    ring
  · obtain ⟨cX, hcX⟩ := hspan X
    have hcX0 : cX ≠ 0 := by
      rintro rfl
      apply hXM
      simpa using hcX
    obtain ⟨c1, hc1⟩ := hspan 1
    have hone : (1 : PowerSeries K) - (c1 / cX) • X ∈ M := by
      have := M.sub_mem hc1 (M.smul_mem (c1 / cX) hcX)
      convert this using 1
      have e : c1 / cX * cX = c1 := div_mul_cancel₀ c1 hcX0
      rw [smul_sub, smul_smul, e]
      abel
    refine ⟨some (-(c1 / cX)), ?_⟩
    have hback : ∀ f : PowerSeries K, coeff 1 f = -(c1 / cX) * coeff 0 f → f ∈ M := by
      intro f hf
      have e : f = coeff 0 f • (1 - (c1 / cX) • X) + X ^ 2 * mk (fun n => coeff (n + 2) f) := by
        conv_lhs => rw [decomp f]
        rw [hf, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_neg]
        ring
      rw [e]
      exact M.add_mem (M.smul_mem _ hone) (hkey _)
    ext f
    rw [mem_some]
    refine ⟨fun hf => ?_, hback f⟩
    by_contra hne
    apply hXM
    obtain ⟨e, he_def⟩ : ∃ e : K, e = coeff 1 f - -(c1 / cX) * coeff 0 f := ⟨_, rfl⟩
    have he : e ≠ 0 := by
      rw [he_def]
      exact sub_ne_zero.mpr hne
    have c0e : coeff 0 (f - e • X) = coeff 0 f := by simp [coeff_X]
    have c1e : coeff 1 (f - e • X) = coeff 1 f - e := by simp [coeff_X]
    have h2 : f - e • X ∈ M := hback _ (by rw [c0e, c1e, he_def]; ring)
    have h3 : e • X ∈ M := by
      have := M.sub_mem hf h2
      rwa [sub_sub_cancel] at this
    convert M.smul_mem e⁻¹ h3 using 1
    rw [smul_smul, inv_mul_cancel₀ he, one_smul]

theorem jac_eq : jac K = Set.range (P (K := K)) := by
  ext M
  constructor
  · intro h
    obtain ⟨o, ho⟩ := jac_sub M h
    exact ⟨o, ho.symm⟩
  · rintro ⟨o, rfl⟩
    exact P_mem o

theorem some_principal (a : K) : IsPrincipal K (P (some a)) := by
  have hu0 : constantCoeff (1 + C a * X : PowerSeries K) ≠ 0 := by simp
  refine ⟨1 + C a * X, isUnit_iff_constantCoeff.mpr (by simpa using hu0), ?_⟩
  have huv := PowerSeries.mul_inv_cancel (1 + C a * X : PowerSeries K) hu0
  have u0 : coeff 0 (1 + C a * X : PowerSeries K) = 1 := by simp [coeff_X, coeff_C_mul, coeff_one]
  have u1 : coeff 1 (1 + C a * X : PowerSeries K) = a := by simp [coeff_X, coeff_C_mul, coeff_one]
  ext g
  simp only [SetLike.mem_coe, mem_some, Set.mem_image]
  constructor
  · intro hg
    refine ⟨(1 + C a * X)⁻¹ * g, ?_, ?_⟩
    · show coeff 1 ((1 + C a * X)⁻¹ * g) = 0
      have hgu : g = (1 + C a * X) * ((1 + C a * X)⁻¹ * g) := by
        rw [← mul_assoc, huv, one_mul]
      have h0 := congrArg (coeff 0) hgu
      have h1 := congrArg (coeff 1) hgu
      rw [c0_mul, u0, one_mul] at h0
      rw [c1_mul, u0, u1, one_mul] at h1
      rw [hg, h0] at h1
      linear_combination -h1
    · rw [← mul_assoc, huv, one_mul]
  · rintro ⟨h, hh, rfl⟩
    have hh' : coeff 1 h = 0 := hh
    rw [c1_mul, c0_mul, u0, u1, hh']
    ring

theorem none_not_principal : ¬ IsPrincipal K (P none) := by
  rintro ⟨u, hu, hset⟩
  have hmem : u ∈ ((P (K := K) none : Submodule K (PowerSeries K)) : Set (PowerSeries K)) := by
    rw [hset]
    exact ⟨1, (show coeff 1 (1 : PowerSeries K) = 0 by simp [coeff_one]), mul_one u⟩
  have h0 : coeff 0 u = 0 := (mem_none u).mp hmem
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  have := isUnit_iff_constantCoeff.mp hu
  rw [h0] at this
  exact not_isUnit_zero this

theorem nonprincipal_eq : {M | M ∈ jac K ∧ ¬ IsPrincipal K M} = ({P (K := K) none} : Set (Submodule K (PowerSeries K))) := by
  ext M
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hM, hnp⟩
    obtain ⟨o, rfl⟩ := jac_sub M hM
    cases o with
    | none => rfl
    | some a => exact absurd (some_principal a) hnp
  · rintro rfl
    exact ⟨P_mem none, none_not_principal⟩

theorem principal_eq : {M | M ∈ jac K ∧ IsPrincipal K M} = Set.range (fun a : K => P (some a)) := by
  ext M
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨hM, hp⟩
    obtain ⟨o, rfl⟩ := jac_sub M hM
    cases o with
    | none => exact absurd hp none_not_principal
    | some a => exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨P_mem _, some_principal a⟩

end OMA.P56165

open OMA.P56165 in
theorem OMA.solution : type_of% @OMA.S_mo_56165.main := by
  intro K _
  have e : Option K ≃ jac K := (Equiv.ofInjective P P_inj).trans (Equiv.setCongr jac_eq.symm)
  refine ⟨⟨e⟩, by rw [nonprincipal_eq, Set.ncard_singleton], fun {_} => ⟨?_, ?_⟩⟩
  · rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card]
  · rw [principal_eq, ← Set.image_univ, Set.ncard_image_of_injective _ (fun a b h => Option.some_injective _ (P_inj h)),
      Set.ncard_univ, Nat.card_eq_fintype_card]
