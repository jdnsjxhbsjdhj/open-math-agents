import OMAStatements.S_mo_118158

namespace OMA.P_mo_118158

open OMA.S_mo_118158

/-! ### Part 1: Galois Unramifiedness Equivalence -/

lemma galois_unramified_equiv (G K V : Type) [Group G] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (I : Subgroup G) [I.Normal] (ρ : G →* (V ≃ₗ[K] V)) :
    (∀ g : G, ∀ v ∈ fixedSubspace ρ I, ρ g v ∈ fixedSubspace ρ I) ∧
    (IsUnramified ρ I ↔ fixedSubspace ρ I = ⊤) ∧
    (IsUnramified ρ I ↔ Module.finrank K (fixedSubspace ρ I) = Module.finrank K V) ∧
    (IsUnramified ρ I ↔ ∃ rhoBar : (G ⧸ I) →* (V ≃ₗ[K] V), ∀ g : G, ρ g = rhoBar (QuotientGroup.mk g)) := by
  have hinv : ∀ g : G, ∀ v ∈ fixedSubspace ρ I, ρ g v ∈ fixedSubspace ρ I := by
    intro g v hv h hh
    have hconj : g⁻¹ * h * g ∈ I := by
      have := Subgroup.Normal.conj_mem' (inferInstance : I.Normal) h hh g
      simpa [mul_assoc] using this
    have h1 : ρ (g⁻¹ * h * g) v = v := hv _ hconj
    have h2 : ρ g (ρ (g⁻¹ * h * g) v) = ρ g v := congrArg (ρ g) h1
    have h3 : ρ g * ρ (g⁻¹ * h * g) = ρ h * ρ g := by
      rw [← map_mul, ← map_mul]
      congr 1
      group
    change (ρ h * ρ g) v = ρ g v
    rw [← h3]
    exact h2
  have htop : IsUnramified ρ I ↔ fixedSubspace ρ I = ⊤ := by
    constructor
    · intro hunr
      rw [eq_top_iff]
      intro v _ g hg
      rw [hunr g hg]
      rfl
    · intro htop g hg
      ext v
      have hv : v ∈ fixedSubspace ρ I := by rw [htop]; trivial
      exact hv g hg
  have hdim : IsUnramified ρ I ↔ Module.finrank K (fixedSubspace ρ I) = Module.finrank K V := by
    rw [htop]
    constructor
    · intro h; rw [h, finrank_top]
    · intro h
      exact Submodule.eq_top_of_finrank_eq h
  have hfac : IsUnramified ρ I ↔
      ∃ rhoBar : (G ⧸ I) →* (V ≃ₗ[K] V), ∀ g : G, ρ g = rhoBar (QuotientGroup.mk g) := by
    constructor
    · intro hunr
      refine ⟨QuotientGroup.lift I ρ fun g hg => hunr g hg, fun g => ?_⟩
      rfl
    · rintro ⟨rhoBar, hrhoBar⟩ g hg
      rw [hrhoBar g]
      have h1 : (QuotientGroup.mk g : G ⧸ I) = 1 := (QuotientGroup.eq_one_iff g).mpr hg
      rw [h1, map_one]
      rfl
  exact ⟨hinv, htop, hdim, hfac⟩

/-! ### Part 2: Rational Filtered de Rham Blindness vs. Weierstrass Smooth Models over ℤ[1/S] -/

lemma filtered_vector_space_iso (K V₁ V₂ : Type) [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (F₁ : Submodule K V₁) (F₂ : Submodule K V₂)
    (hV : Module.finrank K V₁ = Module.finrank K V₂)
    (hF : Module.finrank K F₁ = Module.finrank K F₂) :
    ∃ e : V₁ ≃ₗ[K] V₂, F₁.map e.toLinearMap = F₂ := by
  obtain ⟨G₁, hG₁⟩ := Submodule.exists_isCompl F₁
  obtain ⟨G₂, hG₂⟩ := Submodule.exists_isCompl F₂
  have hdim₁ : Module.finrank K F₁ + Module.finrank K G₁ = Module.finrank K V₁ :=
    Submodule.finrank_add_eq_of_isCompl hG₁
  have hdim₂ : Module.finrank K F₂ + Module.finrank K G₂ = Module.finrank K V₂ :=
    Submodule.finrank_add_eq_of_isCompl hG₂
  have hGdim : Module.finrank K G₁ = Module.finrank K G₂ := by omega
  let eF : F₁ ≃ₗ[K] F₂ := LinearEquiv.ofFinrankEq F₁ F₂ hF
  let eG : G₁ ≃ₗ[K] G₂ := LinearEquiv.ofFinrankEq G₁ G₂ hGdim
  let p₁ : (F₁ × G₁) ≃ₗ[K] V₁ := Submodule.prodEquivOfIsCompl F₁ G₁ hG₁
  let p₂ : (F₂ × G₂) ≃ₗ[K] V₂ := Submodule.prodEquivOfIsCompl F₂ G₂ hG₂
  let e : V₁ ≃ₗ[K] V₂ := p₁.symm.trans ((eF.prodCongr eG).trans p₂)
  have hp₁ : ∀ (a : F₁) (b : G₁), p₁ (a, b) = a.1 + b.1 := fun a b => rfl
  have hp₂ : ∀ (a : F₂) (b : G₂), p₂ (a, b) = a.1 + b.1 := fun a b => rfl
  refine ⟨e, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpx : p₁.symm x = (⟨x, hx⟩, 0) := by
      apply p₁.injective
      rw [LinearEquiv.apply_symm_apply, hp₁]
      simp
    have hex : e x = (eF ⟨x, hx⟩).1 := by
      dsimp only [e]
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hpx, LinearEquiv.prodCongr_apply]
      change p₂ (eF ⟨x, hx⟩, eG 0) = (eF ⟨x, hx⟩).1
      rw [hp₂, map_zero]
      simp
    change e x ∈ F₂
    rw [hex]
    exact (eF ⟨x, hx⟩).2
  · intro hy
    let xF : F₁ := eF.symm ⟨y, hy⟩
    refine ⟨xF.1, xF.2, ?_⟩
    have hpx : p₁.symm xF.1 = (xF, 0) := by
      apply p₁.injective
      rw [LinearEquiv.apply_symm_apply, hp₁]
      simp
    change e xF.1 = y
    dsimp only [e]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hpx, LinearEquiv.prodCongr_apply]
    change p₂ (eF xF, eG 0) = y
    rw [hp₂, map_zero]
    simp [xF]

lemma isSmoothWeierstrass_iff_disc_ne_zero (k : Type) [Field k] (a b : k)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    IsSmoothWeierstrass k a b ↔ weierstrassDisc a b ≠ 0 := by
  have h16 : (-16 : k) ≠ 0 := by
    have : (-16 : k) = -(2 * 2 * 2 * 2) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2)
  have hdisc_iff : weierstrassDisc a b ≠ 0 ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    unfold weierstrassDisc
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero h16 h⟩
  rw [hdisc_iff]
  constructor
  · intro hsmooth h0
    by_cases ha : a = 0
    · have hb : b = 0 := by
        rw [ha] at h0
        have h27 : (27 : k) ≠ 0 := by
          have : (27 : k) = 3 * 3 * 3 := by ring
          rw [this]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
        have hb2 : b ^ 2 = 0 := by
          have : 27 * b ^ 2 = 0 := by linear_combination h0
          exact (mul_eq_zero.mp this).resolve_left h27
        exact mul_self_eq_zero.mp (by rwa [← sq])
      exact hsmooth 0 0 (by simp [ha, hb]) ⟨by simp, by simp [ha]⟩
    · let x₀ : k := -(3 * b) / (2 * a)
      have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
      have hderiv : 3 * x₀ ^ 2 + a = 0 := by
        dsimp only [x₀]
        field_simp [h2a]
        linear_combination h0
      have hcurve : (0 : k) ^ 2 = x₀ ^ 3 + a * x₀ + b := by
        dsimp only [x₀]
        field_simp [h2a]
        linear_combination b * h0
      exact hsmooth x₀ 0 hcurve ⟨by simp, hderiv⟩
  · intro hne x y hcurve ⟨hy2, hx3⟩
    have hy0 : y = 0 := (mul_eq_zero.mp hy2).resolve_left h2
    have ha_eq : a = -(3 * x ^ 2) := by linear_combination hx3
    have hb_eq : b = 2 * x ^ 3 := by
      rw [hy0, ha_eq] at hcurve
      linear_combination -hcurve
    apply hne
    rw [ha_eq, hb_eq]
    ring

lemma smooth_reduction_mod_prime (a b : ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hndvd : ¬ ((p : ℤ) ∣ weierstrassDisc a b)) :
    IsSmoothWeierstrass (ZMod p) (a : ZMod p) (b : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  rw [isSmoothWeierstrass_iff_disc_ne_zero (ZMod p) (a : ZMod p) (b : ZMod p) h2 h3]
  intro hdisc0
  have hcast : ((weierstrassDisc a b : ℤ) : ZMod p) = weierstrassDisc (a : ZMod p) (b : ZMod p) := by
    simp [weierstrassDisc]
  rw [← hcast] at hdisc0
  exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (weierstrassDisc a b) p).mp hdisc0)

lemma nat_dvd_pow_of_prime_dvd {n N : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ N) : n ∣ N ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · have hgt1 : 1 < n := by omega
      let p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
      have hp_dvd_N : p ∣ N := h p hp_prime hp_dvd_n
      obtain ⟨m, hm⟩ := hp_dvd_n
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        rw [hm]
        nlinarith
      have hm_dvd : m ∣ N ^ m := ih m hm_lt hm_pos fun q hq hqm =>
        h q hq (dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩)
      have hmul : n ∣ N ^ (m + 1) := by
        rw [hm, pow_succ']
        exact mul_dvd_mul hp_dvd_N hm_dvd
      exact dvd_trans hmul (pow_dvd_pow N (by omega))

lemma disc_unit_in_localization_iff (a b : ℤ) (S : Finset ℕ)
    (hdisc : weierstrassDisc a b ≠ 0) (hS : ∀ p ∈ S, p.Prime) :
    IsUnit (algebraMap ℤ (Localization.Away (∏ p ∈ S, (p : ℤ))) (weierstrassDisc a b)) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ weierstrassDisc a b → p ∈ S := by
  set d : ℤ := weierstrassDisc a b
  set M : ℤ := ∏ p ∈ S, (p : ℤ)
  have hM_ne : M ≠ 0 := by
    dsimp only [M]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact Nat.cast_ne_zero.mpr (hS p hp).ne_zero
  constructor
  · intro hunit p hp hpd
    obtain ⟨u, hu⟩ := hunit
    obtain ⟨⟨r, s⟩, hmk⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers M) (↑(u⁻¹) : Localization.Away M)
    have hmul1 : algebraMap ℤ (Localization.Away M) d *
        IsLocalization.mk' (Localization.Away M) r s = 1 := by
      dsimp only at hmk
      rw [hmk, ← hu, Units.mul_inv]
    have halg_eq : algebraMap ℤ (Localization.Away M) (d * r) =
        algebraMap ℤ (Localization.Away M) s.1 := by
      calc algebraMap ℤ (Localization.Away M) (d * r)
          = algebraMap ℤ (Localization.Away M) d * algebraMap ℤ (Localization.Away M) r := map_mul _ d r
        _ = algebraMap ℤ (Localization.Away M) d *
            (IsLocalization.mk' (Localization.Away M) r s * algebraMap ℤ (Localization.Away M) s.1) := by
              rw [IsLocalization.mk'_spec]
        _ = algebraMap ℤ (Localization.Away M) s.1 *
            (algebraMap ℤ (Localization.Away M) d * IsLocalization.mk' (Localization.Away M) r s) := by
              ring
        _ = algebraMap ℤ (Localization.Away M) s.1 := by rw [hmul1, mul_one]
    obtain ⟨t, htm⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers M) (Localization.Away M)).mp halg_eq
    rcases s.2 with ⟨k, hk⟩
    rcases t.2 with ⟨m, hm⟩
    have htm' : M ^ m * (d * r) = M ^ m * M ^ k := by
      have : t.1 * (d * r) = t.1 * s.1 := htm
      simpa [← hk, ← hm] using this
    have hdr : d * r = M ^ k := mul_left_cancel₀ (pow_ne_zero m hM_ne) htm'
    have hpd_Mk : (p : ℤ) ∣ M ^ k := dvd_trans hpd ⟨r, hdr.symm⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpd_M : (p : ℤ) ∣ M := hp_int.dvd_of_dvd_pow hpd_Mk
    have hex : ∃ q ∈ S, (p : ℤ) ∣ (q : ℤ) := by
      dsimp only [M] at hpd_M
      exact (hp_int.dvd_finsetProd_iff _).mp hpd_M
    obtain ⟨q, hqS, hpq⟩ := hex
    have hpq_nat : p ∣ q := Int.ofNat_dvd.mp hpq
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp hpq_nat
    rwa [hpeq]
  · intro hall
    set N : ℕ := ∏ p ∈ S, p
    have hN_cast : (N : ℤ) = M := by simp [N, M]
    have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hdisc
    have hdvd_nat : d.natAbs ∣ N ^ d.natAbs :=
      nat_dvd_pow_of_prime_dvd hd_pos fun p hp hpd => by
        have hp_int : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
        have hpS : p ∈ S := hall p hp hp_int
        exact Finset.dvd_prod_of_mem _ hpS
    have hdvd_int : d ∣ M ^ d.natAbs := by
      rw [← hN_cast, ← Nat.cast_pow]
      exact dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (Int.natCast_dvd_natCast.mpr hdvd_nat)
    have hunit_M : IsUnit (algebraMap ℤ (Localization.Away M) M) :=
      IsLocalization.Away.algebraMap_isUnit M
    have hunit_pow : IsUnit (algebraMap ℤ (Localization.Away M) (M ^ d.natAbs)) := by
      rw [map_pow]
      exact hunit_M.pow d.natAbs
    exact isUnit_of_dvd_unit (map_dvd (algebraMap ℤ (Localization.Away M)) hdvd_int) hunit_pow

/-! ### Part 3: Fontaine Weak Admissibility for Rank-2 Filtered φ-Modules -/

lemma weaklyAdmissible_of_no_eigenvector (p : ℕ) (D : Type) [AddCommGroup D] [Module ℚ D]
    (F1 : Submodule ℚ D) (φ : D ≃ₗ[ℚ] D)
    (hdet : padicValRat p (LinearMap.det φ.toLinearMap) = 1)
    (hnoeig : ∀ (lam : ℚ) (v : D), v ≠ 0 → φ v ≠ lam • v) :
    IsWeaklyAdmissible p F1 φ := by
  refine ⟨hdet, fun L lam hL heig => ?_⟩
  have hne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hL
    omega
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact (hnoeig lam v hv0 (heig v hvL)).elim

lemma supersingularFrob_weaklyAdmissible (p : ℕ) (hp : p.Prime)
    (F1 : Submodule ℚ (Fin 2 → ℚ)) :
    IsWeaklyAdmissible p F1 (supersingularFrob p hp) := by
  have : Fact p.Prime := ⟨hp⟩
  apply weaklyAdmissible_of_no_eigenvector
  · have hlin : (supersingularFrob p hp).toLinearMap =
        Matrix.toLin' !![(0 : ℚ), -(p : ℚ); 1, 0] := rfl
    rw [hlin, LinearMap.det_toLin']
    have hdet : Matrix.det !![(0 : ℚ), -(p : ℚ); 1, 0] = (p : ℚ) := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    exact padicValRat.self hp.one_lt
  · intro lam v hv0 heig
    have h0 : -(p : ℚ) * v 1 = lam * v 0 := by
      have := congrFun heig 0
      simpa [supersingularFrob, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using this
    have h1 : v 0 = lam * v 1 := by
      have := congrFun heig 1
      simpa [supersingularFrob, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using this
    have hsq : (lam ^ 2 + (p : ℚ)) * v 1 = 0 := by
      rw [h1] at h0
      linear_combination -h0
    have hpos : (0 : ℚ) < lam ^ 2 + (p : ℚ) := by
      have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
      have hsq_nonneg : (0 : ℚ) ≤ lam ^ 2 := sq_nonneg lam
      linarith
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hpos)
    have hv0' : v 0 = 0 := by rw [h1, hv1, mul_zero]
    apply hv0
    ext i
    fin_cases i
    · exact hv0'
    · exact hv1

lemma ordinaryFrob_det_val (p : ℕ) (hp : p.Prime) :
    padicValRat p (LinearMap.det (ordinaryFrob p hp).toLinearMap) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlin : (ordinaryFrob p hp).toLinearMap =
      Matrix.toLin' !![(1 : ℚ), 0; 0, (p : ℚ)] := rfl
  rw [hlin, LinearMap.det_toLin']
  have hdet : Matrix.det !![(1 : ℚ), 0; 0, (p : ℚ)] = (p : ℚ) := by
    simp [Matrix.det_fin_two]
  rw [hdet]
  exact padicValRat.self hp.one_lt

lemma ordinaryFrob_eigenline_dichotomy (p : ℕ) (hp : p.Prime)
    (L : Submodule ℚ (Fin 2 → ℚ)) (lam : ℚ)
    (hL : Module.finrank ℚ L = 1)
    (heig : ∀ x ∈ L, ordinaryFrob p hp x = lam • x) :
    (L = Submodule.span ℚ {![(1 : ℚ), 0]} ∧ lam = 1) ∨
    (L = Submodule.span ℚ {![(0 : ℚ), 1]} ∧ lam = p) := by
  have hp_ne1 : (p : ℚ) ≠ 1 := by
    have : 2 ≤ p := hp.two_le
    exact_mod_cast (by omega : p ≠ 1)
  have hne : L ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hL; omega
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv_eq := heig v hvL
  have h0 : v 0 = lam * v 0 := by
    have := congrFun hv_eq 0
    simpa [ordinaryFrob, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : (p : ℚ) * v 1 = lam * v 1 := by
    have := congrFun hv_eq 1
    simpa [ordinaryFrob, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hspan_eq : ∀ u : Fin 2 → ℚ, u ≠ 0 → u ∈ L → L = Submodule.span ℚ {u} := by
    intro u hu0 huL
    have hle : Submodule.span ℚ {u} ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL)
    have hfin1 : Module.finrank ℚ (Submodule.span ℚ {u}) = 1 := finrank_span_singleton hu0
    exact (Submodule.eq_of_le_of_finrank_eq hle (hfin1.trans hL.symm)).symm
  by_cases hv00 : v 0 ≠ 0
  · left
    have hlam : lam = 1 := by
      have : (1 - lam) * v 0 = 0 := by linear_combination h0
      have h1l : 1 - lam = 0 := (mul_eq_zero.mp this).resolve_right hv00
      linarith
    have hv1 : v 1 = 0 := by
      rw [hlam] at h1
      have : ((p : ℚ) - 1) * v 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hp_ne1)
    have he1_mem : ![(1 : ℚ), 0] ∈ L := by
      have hsmul : (v 0)⁻¹ • v = ![(1 : ℚ), 0] := by
        ext i; fin_cases i
        · simp [hv00]
        · simp [hv1]
      rw [← hsmul]
      exact L.smul_mem (v 0)⁻¹ hvL
    have he1_ne : ![(1 : ℚ), 0] ≠ 0 := by
      intro h; have := congrFun h 0; norm_num at this
    exact ⟨hspan_eq ![(1 : ℚ), 0] he1_ne he1_mem, hlam⟩
  · right
    push Not at hv00
    have hv10 : v 1 ≠ 0 := by
      intro hv1
      apply hv0
      ext i; fin_cases i
      · exact hv00
      · exact hv1
    have hlam : lam = p := by
      have : ((p : ℚ) - lam) * v 1 = 0 := by linear_combination h1
      have hpl : (p : ℚ) - lam = 0 := (mul_eq_zero.mp this).resolve_right hv10
      linarith
    have he2_mem : ![(0 : ℚ), 1] ∈ L := by
      have hsmul : (v 1)⁻¹ • v = ![(0 : ℚ), 1] := by
        ext i; fin_cases i
        · simp [hv00]
        · simp [hv10]
      rw [← hsmul]
      exact L.smul_mem (v 1)⁻¹ hvL
    have he2_ne : ![(0 : ℚ), 1] ≠ 0 := by
      intro h; have := congrFun h 1; norm_num at this
    exact ⟨hspan_eq ![(0 : ℚ), 1] he2_ne he2_mem, hlam⟩

lemma ordinaryFrob_dichotomy (p : ℕ) (hp : p.Prime) :
    IsWeaklyAdmissible p (Submodule.span ℚ {![(0 : ℚ), 1]}) (ordinaryFrob p hp) ∧
    IsWeaklyAdmissible p (Submodule.span ℚ {![(1 : ℚ), 1]}) (ordinaryFrob p hp) ∧
    ¬ IsWeaklyAdmissible p (Submodule.span ℚ {![(1 : ℚ), 0]}) (ordinaryFrob p hp) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdet := ordinaryFrob_det_val p hp
  have hne12 : Submodule.span ℚ {![(1 : ℚ), 0]} ≠ Submodule.span ℚ {![(0 : ℚ), 1]} := by
    intro h
    have hmem : ![(1 : ℚ), 0] ∈ Submodule.span ℚ {![(0 : ℚ), 1]} := by
      rw [← h]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have := congrFun hc 0
    norm_num at this
  have hne1d : Submodule.span ℚ {![(1 : ℚ), 0]} ≠ Submodule.span ℚ {![(1 : ℚ), 1]} := by
    intro h
    have hmem : ![(1 : ℚ), 0] ∈ Submodule.span ℚ {![(1 : ℚ), 1]} := by
      rw [← h]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    norm_num at h0 h1
    linarith
  have hne2d : Submodule.span ℚ {![(0 : ℚ), 1]} ≠ Submodule.span ℚ {![(1 : ℚ), 1]} := by
    intro h
    have hmem : ![(0 : ℚ), 1] ∈ Submodule.span ℚ {![(1 : ℚ), 1]} := by
      rw [← h]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    norm_num at h0 h1
    linarith
  refine ⟨⟨hdet, fun L lam hL heig => ?_⟩, ⟨hdet, fun L lam hL heig => ?_⟩, ?_⟩
  · rcases ordinaryFrob_eigenline_dichotomy p hp L lam hL heig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_neg hne12]; simp [padicValRat.one]
    · rw [if_pos rfl, padicValRat.self hp.one_lt]
  · rcases ordinaryFrob_eigenline_dichotomy p hp L lam hL heig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_neg hne1d]; simp [padicValRat.one]
    · rw [if_neg hne2d, padicValRat.self hp.one_lt]; norm_num
  · intro hwa
    have he1_ne : ![(1 : ℚ), 0] ≠ 0 := by
      intro h; have := congrFun h 0; norm_num at this
    have hfin : Module.finrank ℚ (Submodule.span ℚ {![(1 : ℚ), 0]}) = 1 :=
      finrank_span_singleton he1_ne
    have heig : ∀ x ∈ Submodule.span ℚ {![(1 : ℚ), 0]}, ordinaryFrob p hp x = (1 : ℚ) • x := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      ext i
      fin_cases i <;>
        simp [ordinaryFrob, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hle := hwa.2 (Submodule.span ℚ {![(1 : ℚ), 0]}) 1 hfin heig
    rw [if_pos rfl, padicValRat.one] at hle
    norm_num at hle

end OMA.P_mo_118158

open OMA.S_mo_118158 OMA.P_mo_118158

theorem OMA.solution : type_of% @OMA.S_mo_118158.main :=
  ⟨fun G K V _ _ _ _ _ I _ ρ => galois_unramified_equiv G K V I ρ,
   ⟨fun K V₁ V₂ _ _ _ _ _ _ _ F₁ F₂ hV hF => filtered_vector_space_iso K V₁ V₂ F₁ F₂ hV hF,
    fun k _ a b h2 h3 => isSmoothWeierstrass_iff_disc_ne_zero k a b h2 h3,
    fun a b p _ hp5 hndvd => smooth_reduction_mod_prime a b p hp5 hndvd,
    disc_unit_in_localization_iff⟩,
   ⟨fun p D _ _ F1 φ hdet hnoeig => weaklyAdmissible_of_no_eigenvector p D F1 φ hdet hnoeig,
    supersingularFrob_weaklyAdmissible,
    ordinaryFrob_dichotomy⟩⟩
