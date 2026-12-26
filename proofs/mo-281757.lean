import OMAStatements.S_mo_281757

namespace OMA.P_mo_281757

open OMA.S_mo_281757 Polynomial

/-! ### Part 1: Function-Field abc (Mason–Stothers) and Polynomial FLT -/

section MasonStothers

variable {K : Type} [Field K] [DecidableEq K]

lemma exists_irreducible_dvd_of_not_isUnit {r : K[X]} (hr0 : r ≠ 0) (hnu : ¬ IsUnit r) :
    ∃ p : K[X], Irreducible p ∧ p ∣ r := by
  induction hn : r.natDegree using Nat.strong_induction_on generalizing r with
  | h d ih =>
    by_cases hirr : Irreducible r
    · exact ⟨r, hirr, dvd_rfl⟩
    · have h1 : 1 ≤ r.natDegree := by
        by_contra h0
        have hdeg0 : r.natDegree = 0 := by omega
        have heq : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : r.coeff 0 ≠ 0 := by
          intro h; apply hr0; rw [heq, h, map_zero]
        exact hnu (by rw [heq]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      -- Since `r` is neither 0 nor a unit nor irreducible, it factors as `a * b` with neither a unit.
      have hfac : ∃ a b : K[X], r = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra hno
        push Not at hno
        exact hirr ⟨hnu, fun a b hab => by
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · exact Or.inr (hno a b hab ha)⟩
      obtain ⟨a, b, rfl, ha_nu, hb_nu⟩ := hfac
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hr0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hr0
      have hb_deg : 1 ≤ b.natDegree := by
        by_contra h0
        have hdeg0 : b.natDegree = 0 := by omega
        have heq : b = C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : b.coeff 0 ≠ 0 := by
          intro h; apply hb0; rw [heq, h, map_zero]
        exact hb_nu (by rw [heq]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have ha_lt : a.natDegree < d := by
        rw [← hn, Polynomial.natDegree_mul ha0 hb0]
        omega
      obtain ⟨p, hp_irr, hp_dvd⟩ := ih a.natDegree ha_lt ha0 ha_nu rfl
      exact ⟨p, hp_irr, dvd_mul_of_dvd_left hp_dvd b⟩

lemma gcd_deriv_ne_zero {f : K[X]} (hf : f ≠ 0) :
    EuclideanDomain.gcd f (Polynomial.derivative f) ≠ 0 := by
  intro h
  have hd : EuclideanDomain.gcd f (Polynomial.derivative f) ∣ f :=
    EuclideanDomain.gcd_dvd_left f (Polynomial.derivative f)
  rw [h] at hd
  exact hf (zero_dvd_iff.mp hd)

lemma mul_polyRad {f : K[X]} :
    EuclideanDomain.gcd f (Polynomial.derivative f) * polyRad f = f := by
  unfold polyRad
  have hmod : f % EuclideanDomain.gcd f (Polynomial.derivative f) = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (EuclideanDomain.gcd_dvd_left f (Polynomial.derivative f))
  have h := EuclideanDomain.div_add_mod f (EuclideanDomain.gcd f (Polynomial.derivative f))
  rwa [hmod, add_zero] at h

lemma polyRad_ne_zero {f : K[X]} (hf : f ≠ 0) : polyRad f ≠ 0 := by
  intro h
  have := mul_polyRad (f := f)
  rw [h, mul_zero] at this
  exact hf this.symm

lemma radDeg_eq_sub {f : K[X]} (hf : f ≠ 0) :
    radDeg f = f.natDegree - (EuclideanDomain.gcd f (Polynomial.derivative f)).natDegree := by
  have hmul : EuclideanDomain.gcd f (Polynomial.derivative f) * polyRad f = f := mul_polyRad
  have hd0 : EuclideanDomain.gcd f (Polynomial.derivative f) ≠ 0 := gcd_deriv_ne_zero hf
  have hg0 : polyRad f ≠ 0 := polyRad_ne_zero hf
  have hdeg := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_mul hd0 hg0] at hdeg
  unfold radDeg
  omega

lemma squarefree_polyRad {f : K[X]} (hf : f ≠ 0) : Squarefree (polyRad f) := by
  intro r hr
  by_contra hnu
  have hg0 : polyRad f ≠ 0 := polyRad_ne_zero hf
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hr
    exact hg0 (zero_dvd_iff.mp hr)
  obtain ⟨p, hp_irr, hp_dvd_r⟩ := exists_irreducible_dvd_of_not_isUnit hr0 hnu
  have hp2_dvd_g : p * p ∣ polyRad f := dvd_trans (mul_dvd_mul hp_dvd_r hp_dvd_r) hr
  have hp0 : p ≠ 0 := hp_irr.ne_zero
  have hp_deg : 1 ≤ p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    have heq : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h; apply hp0; rw [heq, h, map_zero]
    exact hp_irr.not_isUnit (by rw [heq]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  set d := EuclideanDomain.gcd f (Polynomial.derivative f)
  have hd0 : d ≠ 0 := gcd_deriv_ne_zero hf
  -- Find the maximal `m` such that `p ^ m ∣ d`.
  have hex_not : ∃ k : ℕ, ¬ (p ^ k ∣ d) := by
    refine ⟨d.natDegree + 1, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hd0
    rw [Polynomial.natDegree_pow] at hle
    have : d.natDegree + 1 ≤ (d.natDegree + 1) * p.natDegree :=
      Nat.le_mul_of_pos_right _ hp_deg
    omega
  classical
  let k₀ := Nat.find hex_not
  have hk₀_not : ¬ (p ^ k₀ ∣ d) := Nat.find_spec hex_not
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, pow_zero] at hk₀_not
    exact hk₀_not (one_dvd d)
  let m := k₀ - 1
  have hm_eq : m + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
  have hm_dvd : p ^ m ∣ d := by
    have hlt : m < k₀ := by omega
    exact of_not_not (Nat.find_min hex_not hlt)
  obtain ⟨d₀, hd_eq⟩ := hm_dvd
  have hp_ndvd_d₀ : ¬ (p ∣ d₀) := by
    intro hpd
    obtain ⟨t, rfl⟩ := hpd
    apply hk₀_not
    rw [← hm_eq, hd_eq]
    refine ⟨t, ?_⟩
    rw [pow_succ]; ring
  have hcop_p : IsCoprime p d₀ := hp_irr.coprime_iff_not_dvd.mpr hp_ndvd_d₀
  have hcop_pm1 : IsCoprime (p ^ (m + 1)) d₀ := hcop_p.pow_left
  obtain ⟨q, hq⟩ := hp2_dvd_g
  have hf_eq : f = p ^ (m + 2) * (d₀ * q) := by
    calc f = d * polyRad f := mul_polyRad.symm
      _ = (p ^ m * d₀) * (p * p * q) := by rw [hd_eq, hq]
      _ = p ^ (m + 2) * (d₀ * q) := by rw [pow_succ, pow_succ]; ring
  have hpm1_dvd_f : p ^ (m + 1) ∣ f := by
    rw [hf_eq]
    refine ⟨p * (d₀ * q), ?_⟩
    rw [pow_succ]; ring
  have hpm1_dvd_f' : p ^ (m + 1) ∣ Polynomial.derivative f := by
    rw [hf_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have h1 : p ^ (m + 1) ∣ (C ((m + 2 : ℕ) : K) * p ^ (m + 2 - 1) * Polynomial.derivative p) * (d₀ * q) := by
      have : m + 2 - 1 = m + 1 := by omega
      rw [this]
      refine ⟨C ((m + 2 : ℕ) : K) * Polynomial.derivative p * (d₀ * q), ?_⟩
      ring
    have h2 : p ^ (m + 1) ∣ p ^ (m + 2) * Polynomial.derivative (d₀ * q) := by
      refine ⟨p * Polynomial.derivative (d₀ * q), ?_⟩
      rw [pow_succ]; ring
    exact dvd_add h1 h2
  have hd₀_dvd_d : d₀ ∣ d := ⟨p ^ m, by rw [hd_eq, mul_comm]⟩
  have hd₀_dvd_f : d₀ ∣ f := dvd_trans hd₀_dvd_d (EuclideanDomain.gcd_dvd_left f _)
  have hd₀_dvd_f' : d₀ ∣ Polynomial.derivative f := dvd_trans hd₀_dvd_d (EuclideanDomain.gcd_dvd_right f _)
  have hmul_dvd_f : p ^ (m + 1) * d₀ ∣ f := hcop_pm1.mul_dvd hpm1_dvd_f hd₀_dvd_f
  have hmul_dvd_f' : p ^ (m + 1) * d₀ ∣ Polynomial.derivative f := hcop_pm1.mul_dvd hpm1_dvd_f' hd₀_dvd_f'
  have hmul_dvd_d : p ^ (m + 1) * d₀ ∣ d := EuclideanDomain.dvd_gcd hmul_dvd_f hmul_dvd_f'
  obtain ⟨s, hs⟩ := hmul_dvd_d
  have hmul_eq : d * 1 = d * (p * s) := by
    calc d * 1 = d := mul_one d
      _ = p ^ (m + 1) * d₀ * s := hs
      _ = (p ^ m * d₀) * (p * s) := by rw [pow_succ]; ring
      _ = d * (p * s) := by rw [← hd_eq]
  have h1eq : (1 : K[X]) = p * s := mul_left_cancel₀ hd0 hmul_eq
  exact hp_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨s, h1eq.symm⟩)

lemma isCoprime_of_dvd_left {a a' b : K[X]} (h : IsCoprime a b) (hd : a' ∣ a) : IsCoprime a' b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨q, rfl⟩ := hd
  exact ⟨u * q, v, by linear_combination huv⟩

lemma isCoprime_of_dvd_right {a b b' : K[X]} (h : IsCoprime a b) (hd : b' ∣ b) : IsCoprime a b' :=
  (isCoprime_of_dvd_left h.symm hd).symm

lemma natDegree_gcd_mul_coprime {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) :
    (EuclideanDomain.gcd (A * B) (Polynomial.derivative (A * B))).natDegree =
      (EuclideanDomain.gcd A (Polynomial.derivative A)).natDegree +
      (EuclideanDomain.gcd B (Polynomial.derivative B)).natDegree := by
  set dA := EuclideanDomain.gcd A (Polynomial.derivative A)
  set dB := EuclideanDomain.gcd B (Polynomial.derivative B)
  set dAB := EuclideanDomain.gcd (A * B) (Polynomial.derivative (A * B))
  have hdA0 : dA ≠ 0 := gcd_deriv_ne_zero hA
  have hdB0 : dB ≠ 0 := gcd_deriv_ne_zero hB
  have hdAB0 : dAB ≠ 0 := gcd_deriv_ne_zero (mul_ne_zero hA hB)
  have hd1 : dA * dB ∣ dAB := by
    apply EuclideanDomain.dvd_gcd
    · exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left A _) (EuclideanDomain.gcd_dvd_left B _)
    · rw [Polynomial.derivative_mul]
      exact dvd_add
        (mul_dvd_mul (EuclideanDomain.gcd_dvd_right A _) (EuclideanDomain.gcd_dvd_left B _))
        (mul_dvd_mul (EuclideanDomain.gcd_dvd_left A _) (EuclideanDomain.gcd_dvd_right B _))
  have hd2 : dAB ∣ dA * dB := by
    set g₁ := EuclideanDomain.gcd dAB A
    set g₂ := EuclideanDomain.gcd dAB B
    have hg₁_dvd_dA : g₁ ∣ dA := by
      apply EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right dAB A)
      have hdiv_sum : g₁ ∣ Polynomial.derivative A * B + A * Polynomial.derivative B := by
        rw [← Polynomial.derivative_mul]
        exact dvd_trans (EuclideanDomain.gcd_dvd_left dAB A) (EuclideanDomain.gcd_dvd_right _ _)
      have hdiv_r : g₁ ∣ A * Polynomial.derivative B :=
        dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right dAB A) _
      have hdiv_l : g₁ ∣ Polynomial.derivative A * B := (dvd_add_left hdiv_r).mp hdiv_sum
      have hcop_g₁B : IsCoprime g₁ B :=
        isCoprime_of_dvd_left hcop (EuclideanDomain.gcd_dvd_right dAB A)
      exact hcop_g₁B.dvd_of_dvd_mul_right hdiv_l
    have hg₂_dvd_dB : g₂ ∣ dB := by
      apply EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right dAB B)
      have hdiv_sum : g₂ ∣ Polynomial.derivative A * B + A * Polynomial.derivative B := by
        rw [← Polynomial.derivative_mul]
        exact dvd_trans (EuclideanDomain.gcd_dvd_left dAB B) (EuclideanDomain.gcd_dvd_right _ _)
      have hdiv_l : g₂ ∣ Polynomial.derivative A * B :=
        dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right dAB B) _
      have hdiv_r : g₂ ∣ A * Polynomial.derivative B := (dvd_add_right hdiv_l).mp hdiv_sum
      have hcop_g₂A : IsCoprime g₂ A :=
        isCoprime_of_dvd_left hcop.symm (EuclideanDomain.gcd_dvd_right dAB B)
      exact hcop_g₂A.dvd_of_dvd_mul_left hdiv_r
    have hdAB_dvd_g₁g₂ : dAB ∣ g₁ * g₂ := by
      have hbez₁ : g₁ = dAB * EuclideanDomain.gcdA dAB A + A * EuclideanDomain.gcdB dAB A :=
        EuclideanDomain.gcd_eq_gcd_ab dAB A
      have hbez₂ : g₂ = dAB * EuclideanDomain.gcdA dAB B + B * EuclideanDomain.gcdB dAB B :=
        EuclideanDomain.gcd_eq_gcd_ab dAB B
      have hmul : g₁ * g₂ =
          dAB * (EuclideanDomain.gcdA dAB A *
              (dAB * EuclideanDomain.gcdA dAB B + B * EuclideanDomain.gcdB dAB B) +
            A * EuclideanDomain.gcdB dAB A * EuclideanDomain.gcdA dAB B) +
          (A * B) * (EuclideanDomain.gcdB dAB A * EuclideanDomain.gcdB dAB B) := by
        rw [hbez₁, hbez₂]
        ring
      rw [hmul]
      exact dvd_add (dvd_mul_right dAB _)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left (A * B) _) _)
    exact dvd_trans hdAB_dvd_g₁g₂ (mul_dvd_mul hg₁_dvd_dA hg₂_dvd_dB)
  have hle1 : (dA * dB).natDegree ≤ dAB.natDegree := Polynomial.natDegree_le_of_dvd hd1 hdAB0
  have hle2 : dAB.natDegree ≤ (dA * dB).natDegree := Polynomial.natDegree_le_of_dvd hd2 (mul_ne_zero hdA0 hdB0)
  rw [le_antisymm hle2 hle1, Polynomial.natDegree_mul hdA0 hdB0]

lemma radDeg_mul_coprime {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) :
    radDeg (A * B) = radDeg A + radDeg B := by
  rw [radDeg_eq_sub (mul_ne_zero hA hB), radDeg_eq_sub hA, radDeg_eq_sub hB,
      Polynomial.natDegree_mul hA hB, natDegree_gcd_mul_coprime hA hB hcop]
  have hdA : (EuclideanDomain.gcd A (Polynomial.derivative A)).natDegree ≤ A.natDegree :=
    Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left A _) hA
  have hdB : (EuclideanDomain.gcd B (Polynomial.derivative B)).natDegree ≤ B.natDegree :=
    Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left B _) hB
  omega

lemma isCoprime_add_right {A B : K[X]} (h : IsCoprime A B) : IsCoprime A (A + B) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

lemma isCoprime_add_left {A B : K[X]} (h : IsCoprime A B) : IsCoprime B (A + B) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

lemma natDegree_eq_zero_of_derivative_eq_zero [CharZero K] {f : K[X]}
    (hf : Polynomial.derivative f = 0) : f.natDegree = 0 := by
  by_contra hne
  have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero hne
  have hcoeff : (Polynomial.derivative f).coeff (f.natDegree - 1) = 0 := by rw [hf, coeff_zero]
  rw [Polynomial.coeff_derivative] at hcoeff
  have hidx : f.natDegree - 1 + 1 = f.natDegree := Nat.sub_add_cancel hpos
  rw [hidx] at hcoeff
  have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by exact_mod_cast hidx
  rw [hcast] at hcoeff
  have hlead : f.coeff f.natDegree ≠ 0 := by
    intro h0
    have hfz : f = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hfz, natDegree_zero] at hne
    exact hne rfl
  have hnat : ((f.natDegree : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hne
  exact mul_ne_zero hlead hnat hcoeff

lemma mason_stothers_one [CharZero K] {A B C : K[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hcop : IsCoprime A B) (hsum : A + B = C)
    (hnc : 0 < A.natDegree ∨ 0 < B.natDegree ∨ 0 < C.natDegree) :
    C.natDegree < radDeg (A * B * C) := by
  have hAC : IsCoprime A C := hsum ▸ isCoprime_add_right hcop
  have hBC : IsCoprime B C := hsum ▸ isCoprime_add_left hcop
  have hABC : IsCoprime (A * B) C := hAC.mul_left hBC
  have hrad_eq : radDeg (A * B * C) = radDeg A + radDeg B + radDeg C := by
    rw [radDeg_mul_coprime (mul_ne_zero hA hB) hC hABC, radDeg_mul_coprime hA hB hcop]
  -- Wronskian `W = A * B' - A' * B`.
  set W : K[X] := A * Polynomial.derivative B - Polynomial.derivative A * B
  have hAB_pos : 1 ≤ A.natDegree + B.natDegree := by
    rcases hnc with h | h | h
    · omega
    · omega
    · have hle : C.natDegree ≤ max A.natDegree B.natDegree := by
        rw [← hsum]; exact Polynomial.natDegree_add_le A B
      omega
  have hW_ne : W ≠ 0 := by
    intro hW0
    have heq : A * Polynomial.derivative B = Polynomial.derivative A * B := sub_eq_zero.mp hW0
    have hAdvd : A ∣ Polynomial.derivative A * B := ⟨Polynomial.derivative B, heq.symm⟩
    have hAdvdA' : A ∣ Polynomial.derivative A := hcop.dvd_of_dvd_mul_right hAdvd
    have hA'0 : Polynomial.derivative A = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hAdvdA' hne
      have hlt : (Polynomial.derivative A).natDegree < A.natDegree := by
        have hApos : 0 < A.natDegree := by
          by_contra h0
          have hdeg0 : A.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C] at hne
          exact hne rfl
        have hle' := Polynomial.natDegree_derivative_le A
        omega
      omega
    have hAdeg : A.natDegree = 0 := natDegree_eq_zero_of_derivative_eq_zero hA'0
    rw [hA'0, zero_mul] at heq
    have hB'0 : Polynomial.derivative B = 0 := (mul_eq_zero.mp heq).resolve_left hA
    have hBdeg : B.natDegree = 0 := natDegree_eq_zero_of_derivative_eq_zero hB'0
    omega
  set dA := EuclideanDomain.gcd A (Polynomial.derivative A)
  set dB := EuclideanDomain.gcd B (Polynomial.derivative B)
  set dC := EuclideanDomain.gcd C (Polynomial.derivative C)
  have hdA0 : dA ≠ 0 := gcd_deriv_ne_zero hA
  have hdB0 : dB ≠ 0 := gcd_deriv_ne_zero hB
  have hdC0 : dC ≠ 0 := gcd_deriv_ne_zero hC
  have hdA_W : dA ∣ W :=
    dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left A _) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right A _) _)
  have hdB_W : dB ∣ W :=
    dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right B _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left B _) _)
  have hW_C : W = A * Polynomial.derivative C - Polynomial.derivative A * C := by
    have hC' : Polynomial.derivative C = Polynomial.derivative A + Polynomial.derivative B := by
      rw [← hsum, Polynomial.derivative_add]
    rw [hC', ← hsum]
    dsimp only [W]
    ring
  have hdC_W : dC ∣ W := by
    rw [hW_C]
    exact dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right C _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left C _) _)
  have hcop_dAdB : IsCoprime dA dB :=
    isCoprime_of_dvd_right (isCoprime_of_dvd_left hcop (EuclideanDomain.gcd_dvd_left A _))
      (EuclideanDomain.gcd_dvd_left B _)
  have hcop_dAdC : IsCoprime dA dC :=
    isCoprime_of_dvd_right (isCoprime_of_dvd_left hAC (EuclideanDomain.gcd_dvd_left A _))
      (EuclideanDomain.gcd_dvd_left C _)
  have hcop_dBdC : IsCoprime dB dC :=
    isCoprime_of_dvd_right (isCoprime_of_dvd_left hBC (EuclideanDomain.gcd_dvd_left B _))
      (EuclideanDomain.gcd_dvd_left C _)
  have hdAB_W : dA * dB ∣ W := hcop_dAdB.mul_dvd hdA_W hdB_W
  have hdABC_W : dA * dB * dC ∣ W := (hcop_dAdC.mul_left hcop_dBdC).mul_dvd hdAB_W hdC_W
  have hdeg_le : dA.natDegree + dB.natDegree + dC.natDegree ≤ W.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdABC_W hW_ne
    rw [Polynomial.natDegree_mul (mul_ne_zero hdA0 hdB0) hdC0,
        Polynomial.natDegree_mul hdA0 hdB0] at hle
    exact hle
  have hdeg_t1 : (A * Polynomial.derivative B).natDegree + 1 ≤ A.natDegree + B.natDegree := by
    by_cases hB' : Polynomial.derivative B = 0
    · rw [hB', mul_zero, natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul hA hB']
      have hBpos : 0 < B.natDegree := by
        by_contra h0
        have hdeg0 : B.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C] at hB'
        exact hB' rfl
      have hle := Polynomial.natDegree_derivative_le B
      omega
  have hdeg_t2 : (Polynomial.derivative A * B).natDegree + 1 ≤ A.natDegree + B.natDegree := by
    by_cases hA' : Polynomial.derivative A = 0
    · rw [hA', zero_mul, natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul hA' hB]
      have hApos : 0 < A.natDegree := by
        by_contra h0
        have hdeg0 : A.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C] at hA'
        exact hA' rfl
      have hle := Polynomial.natDegree_derivative_le A
      omega
  have hW_deg : W.natDegree + 1 ≤ A.natDegree + B.natDegree := by
    have hle : W.natDegree ≤ max (A * Polynomial.derivative B).natDegree (Polynomial.derivative A * B).natDegree :=
      Polynomial.natDegree_sub_le (A * Polynomial.derivative B) (Polynomial.derivative A * B)
    omega
  have hdA_le : dA.natDegree ≤ A.natDegree :=
    Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left A _) hA
  have hdB_le : dB.natDegree ≤ B.natDegree :=
    Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left B _) hB
  have hdC_le : dC.natDegree ≤ C.natDegree :=
    Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left C _) hC
  rw [hrad_eq, radDeg_eq_sub hA, radDeg_eq_sub hB, radDeg_eq_sub hC]
  dsimp only [dA, dB, dC] at hdeg_le hdA_le hdB_le hdC_le
  omega

lemma radDeg_neg {f : K[X]} (hf : f ≠ 0) : radDeg (-f) = radDeg f := by
  have hnf : -f ≠ 0 := neg_ne_zero.mpr hf
  rw [radDeg_eq_sub hnf, radDeg_eq_sub hf, Polynomial.natDegree_neg]
  have hd1 : EuclideanDomain.gcd (-f) (Polynomial.derivative (-f)) ∣
      EuclideanDomain.gcd f (Polynomial.derivative f) := by
    apply EuclideanDomain.dvd_gcd
    · exact dvd_neg.mp (EuclideanDomain.gcd_dvd_left (-f) _)
    · rw [← dvd_neg, ← Polynomial.derivative_neg]
      exact EuclideanDomain.gcd_dvd_right (-f) _
  have hd2 : EuclideanDomain.gcd f (Polynomial.derivative f) ∣
      EuclideanDomain.gcd (-f) (Polynomial.derivative (-f)) := by
    apply EuclideanDomain.dvd_gcd
    · exact dvd_neg.mpr (EuclideanDomain.gcd_dvd_left f _)
    · rw [Polynomial.derivative_neg, dvd_neg]
      exact EuclideanDomain.gcd_dvd_right f _
  have hle1 := Polynomial.natDegree_le_of_dvd hd1 (gcd_deriv_ne_zero hf)
  have hle2 := Polynomial.natDegree_le_of_dvd hd2 (gcd_deriv_ne_zero hnf)
  rw [le_antisymm hle1 hle2]

lemma mason_stothers [CharZero K] {A B C : K[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hcop : IsCoprime A B) (hsum : A + B = C)
    (hnc : 0 < A.natDegree ∨ 0 < B.natDegree ∨ 0 < C.natDegree) :
    max A.natDegree (max B.natDegree C.natDegree) < radDeg (A * B * C) := by
  have hAC : IsCoprime A C := hsum ▸ isCoprime_add_right hcop
  have hBC : IsCoprime B C := hsum ▸ isCoprime_add_left hcop
  have hC_lt : C.natDegree < radDeg (A * B * C) :=
    mason_stothers_one hA hB hC hcop hsum hnc
  have hB_lt : B.natDegree < radDeg (A * B * C) := by
    have h1 := mason_stothers_one hA (neg_ne_zero.mpr hC) (neg_ne_zero.mpr hB)
      hAC.neg_right (by rw [← hsum]; ring)
      (by simpa [Polynomial.natDegree_neg] using hnc.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)))
    rw [Polynomial.natDegree_neg] at h1
    have hmul_eq : A * (-C) * (-B) = A * B * C := by ring
    rwa [hmul_eq] at h1
  have hA_lt : A.natDegree < radDeg (A * B * C) := by
    have h1 := mason_stothers_one hB (neg_ne_zero.mpr hC) (neg_ne_zero.mpr hA)
      hBC.neg_right (by rw [← hsum]; ring)
      (by simpa [Polynomial.natDegree_neg] using hnc.elim (Or.inr ∘ Or.inr) (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)))
    rw [Polynomial.natDegree_neg] at h1
    have hmul_eq : B * (-C) * (-A) = A * B * C := by ring
    rwa [hmul_eq] at h1
  exact max_lt hA_lt (max_lt hB_lt hC_lt)

lemma radDeg_pow_le {x : K[X]} (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    radDeg (x ^ n) ≤ x.natDegree := by
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  rw [radDeg_eq_sub hxn, Polynomial.natDegree_pow]
  have hdvd : x ^ (n - 1) ∣ EuclideanDomain.gcd (x ^ n) (Polynomial.derivative (x ^ n)) := by
    apply EuclideanDomain.dvd_gcd
    · exact pow_dvd_pow x (Nat.sub_le n 1)
    · rw [Polynomial.derivative_pow]
      refine ⟨C (n : K) * Polynomial.derivative x, ?_⟩
      ring
  have hle : (x ^ (n - 1)).natDegree ≤
      (EuclideanDomain.gcd (x ^ n) (Polynomial.derivative (x ^ n))).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd (gcd_deriv_ne_zero hxn)
  rw [Polynomial.natDegree_pow] at hle
  have hmul : (n - 1) * x.natDegree + x.natDegree = n * x.natDegree := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
  omega

lemma poly_flt [CharZero K] {x y z : K[X]} {n : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hcop : IsCoprime x y)
    (hnc : 0 < x.natDegree ∨ 0 < y.natDegree ∨ 0 < z.natDegree)
    (heq : x ^ n + y ^ n = z ^ n) : n ≤ 2 := by
  by_contra hgt
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hcop_pow : IsCoprime (x ^ n) (y ^ n) := hcop.pow
  have hnc_pow : 0 < (x ^ n).natDegree ∨ 0 < (y ^ n).natDegree ∨ 0 < (z ^ n).natDegree := by
    simp only [Polynomial.natDegree_pow]
    rcases hnc with h | h | h
    · exact Or.inl (Nat.mul_pos (by omega) h)
    · exact Or.inr (Or.inl (Nat.mul_pos (by omega) h))
    · exact Or.inr (Or.inr (Nat.mul_pos (by omega) h))
  have hms := mason_stothers (pow_ne_zero n hx) (pow_ne_zero n hy) (pow_ne_zero n hz)
    hcop_pow heq hnc_pow
  have hcop_xz : IsCoprime (x ^ n) (z ^ n) := heq ▸ isCoprime_add_right hcop_pow
  have hcop_yz : IsCoprime (y ^ n) (z ^ n) := heq ▸ isCoprime_add_left hcop_pow
  have hrad : radDeg (x ^ n * y ^ n * z ^ n) = radDeg (x ^ n) + radDeg (y ^ n) + radDeg (z ^ n) := by
    rw [radDeg_mul_coprime (mul_ne_zero (pow_ne_zero n hx) (pow_ne_zero n hy)) (pow_ne_zero n hz)
          (hcop_xz.mul_left hcop_yz),
        radDeg_mul_coprime (pow_ne_zero n hx) (pow_ne_zero n hy) hcop_pow]
  rw [hrad, Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hms
  have rx := radDeg_pow_le hx hn1
  have ry := radDeg_pow_le hy hn1
  have rz := radDeg_pow_le hz hn1
  set M := max x.natDegree (max y.natDegree z.natDegree)
  have hMpos : 0 < M := by
    rcases hnc with h | h | h
    · exact lt_of_lt_of_le h (le_max_left _ _)
    · exact lt_of_lt_of_le h (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact lt_of_lt_of_le h (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_mul : n * M ≤ max (n * x.natDegree) (max (n * y.natDegree) (n * z.natDegree)) := by
    have h1 : n * x.natDegree ≤ max (n * x.natDegree) (max (n * y.natDegree) (n * z.natDegree)) :=
      le_max_left _ _
    have h2 : n * y.natDegree ≤ max (n * x.natDegree) (max (n * y.natDegree) (n * z.natDegree)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : n * z.natDegree ≤ max (n * x.natDegree) (max (n * y.natDegree) (n * z.natDegree)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rcases max_choice y.natDegree z.natDegree with hyz | hyz
    · rcases max_choice x.natDegree (max y.natDegree z.natDegree) with hxyz | hxyz
      · dsimp only [M]; rw [hxyz]; exact h1
      · dsimp only [M]; rw [hxyz, hyz]; exact h2
    · rcases max_choice x.natDegree (max y.natDegree z.natDegree) with hxyz | hxyz
      · dsimp only [M]; rw [hxyz]; exact h1
      · dsimp only [M]; rw [hxyz, hyz]; exact h3
  have hxM : x.natDegree ≤ M := le_max_left _ _
  have hyM : y.natDegree ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hzM : z.natDegree ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h3M : 3 * M ≤ n * M := Nat.mul_le_mul_right M hn3
  omega

end MasonStothers

/-! ### Part 2: Differential Obstruction & F₁ Multiplicative-vs-Additive Decoupling -/

lemma deriv_zero_and_one {R : Type*} [CommRing R] {D : R → R} (hD : IsRingDerivation D) :
    D 0 = 0 ∧ D 1 = 0 := by
  have h0 : D 0 = 0 := by
    have := hD.1 0 0
    rw [add_zero] at this
    exact add_left_cancel (this.symm.trans (add_zero (D 0)).symm)
  have h1 : D 1 = 0 := by
    have := hD.2 1 1
    rw [mul_one, one_mul, mul_one] at this
    exact add_left_cancel (this.symm.trans (add_zero (D 1)).symm)
  exact ⟨h0, h1⟩

lemma deriv_natCast {R : Type*} [CommRing R] {D : R → R} (hD : IsRingDerivation D) (n : ℕ) :
    D (n : R) = 0 := by
  induction n with
  | zero => simpa using (deriv_zero_and_one hD).1
  | succ n ih =>
    rw [Nat.cast_succ, hD.1, ih, (deriv_zero_and_one hD).2, add_zero]

lemma deriv_neg {R : Type*} [CommRing R] {D : R → R} (hD : IsRingDerivation D) (x : R) :
    D (-x) = -D x := by
  have h := hD.1 x (-x)
  rw [add_neg_cancel, (deriv_zero_and_one hD).1] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma deriv_intCast {R : Type*} [CommRing R] {D : R → R} (hD : IsRingDerivation D) (n : ℤ) :
    D (n : R) = 0 := by
  cases n with
  | ofNat m => simpa using deriv_natCast hD m
  | negSucc m =>
    rw [Int.cast_negSucc, deriv_neg hD, deriv_natCast hD (m + 1), neg_zero]

lemma deriv_int_eq_zero (D : ℤ → ℤ) (hD : IsRingDerivation D) (n : ℤ) : D n = 0 := by
  simpa using deriv_intCast hD n

lemma deriv_rat_eq_zero (D : ℚ → ℚ) (hD : IsRingDerivation D) (q : ℚ) : D q = 0 := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by
    have := Rat.mul_den_eq_num q
    rw [mul_comm] at this
    exact this
  have h := congrArg D hmul
  rw [hD.2, deriv_natCast hD q.den, deriv_intCast hD q.num, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hden

lemma poly_deriv_isRingDerivation :
    IsRingDerivation (Polynomial.derivative : ℚ[X] → ℚ[X]) ∧
      ∃ f : ℚ[X], Polynomial.derivative f ≠ 0 := by
  refine ⟨⟨fun f g => Polynomial.derivative_add, fun f g => ?_⟩, Polynomial.X, ?_⟩
  · rw [Polynomial.derivative_mul]; ring
  · simp

lemma int_ringHom_eq_id (φ : ℤ →+* ℤ) : φ = RingHom.id ℤ := by
  ext n
  simp

lemma intPowMonoidHom_props :
    Function.Injective intPowMonoidHom ∧
      ∀ k : ℕ, 2 ≤ k → intPowMonoidHom k (1 + 1) ≠ intPowMonoidHom k 1 + intPowMonoidHom k 1 := by
  constructor
  · intro k₁ k₂ h
    have h2 : (2 : ℤ) ^ k₁ = (2 : ℤ) ^ k₂ := congrArg (fun f => f 2) h
    have h2nat : (2 : ℕ) ^ k₁ = (2 : ℕ) ^ k₂ := by exact_mod_cast h2
    exact Nat.pow_right_injective (by norm_num) h2nat
  · intro k hk
    change (1 + 1 : ℤ) ^ k ≠ (1 : ℤ) ^ k + (1 : ℤ) ^ k
    rw [one_pow]
    have hgt : (2 : ℤ) < (2 : ℤ) ^ k := by
      have hnat : (2 : ℕ) < 2 ^ k := by
        calc 2 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast hnat
    norm_num at hgt ⊢
    omega

/-! ### Part 3: Arithmetic Radical, Failure of Exponent-1 abc over ℤ, and Frey–Szpiro Bridge -/

lemma natRad_mul_coprime (a b : ℕ) (h : Nat.Coprime a b) :
    natRad (a * b) = natRad a * natRad b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(Nat.coprime_zero_left b).mp h]; simp [natRad]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [(Nat.coprime_zero_right a).mp h]; simp [natRad]
  unfold natRad
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]

lemma natRad_le_self {n : ℕ} (hn : 0 < n) : natRad n ≤ n := by
  unfold natRad
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma natRad_dvd_of_primeFactors_subset {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    natRad m ∣ natRad n := by
  unfold natRad
  exact Finset.prod_dvd_prod_of_subset _ _ _ h

lemma two_pow_dvd_three_pow_two_pow_sub_one (k : ℕ) :
    2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : 3 ^ (2 ^ (k + 2)) - 1 = (3 ^ (2 ^ (k + 1)) - 1) * (3 ^ (2 ^ (k + 1)) + 1) := by
      have h1 : 1 ≤ 3 ^ (2 ^ (k + 1)) := Nat.one_le_pow _ _ (by norm_num)
      zify [h1, Nat.one_le_pow (2 ^ (k + 2)) 3 (by norm_num)]
      have hsq : ((3 : ℤ) ^ (2 ^ (k + 2))) = ((3 : ℤ) ^ (2 ^ (k + 1))) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hsq]; ring
    have heven : 2 ∣ 3 ^ (2 ^ (k + 1)) + 1 := by
      have hodd : Odd (3 ^ (2 ^ (k + 1))) := Odd.pow (by decide)
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t + 1, by omega⟩
    rw [hpow, show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    exact mul_dvd_mul ih heven

lemma natRad_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    natRad (p ^ n) = p := by
  unfold natRad
  rw [Nat.primeFactors_pow p (Nat.ne_of_gt hn), hp.primeFactors, Finset.prod_singleton]

lemma abc_counterexample_family (k : ℕ) :
    let a : ℕ := 1
    let b : ℕ := 3 ^ (2 ^ (k + 1)) - 1
    let c : ℕ := 3 ^ (2 ^ (k + 1))
    0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
    Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
    2 ^ (k + 3) ∣ b ∧ 2 ^ (k + 2) * natRad (a * b * c) < 3 * c := by
  set b : ℕ := 3 ^ (2 ^ (k + 1)) - 1
  set c : ℕ := 3 ^ (2 ^ (k + 1))
  have hc_ge : 9 ≤ c := by
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) h2
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hsum : 1 + b = c := by omega
  have hcop_bc : Nat.Coprime b c := by
    rw [← hsum]
    have h1 : Nat.Coprime b (b + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b)
    rwa [add_comm] at h1
  have hdvd : 2 ^ (k + 3) ∣ b := two_pow_dvd_three_pow_two_pow_sub_one k
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm; omega
    · exact h
  have hrad_b_le : natRad b ≤ 2 * m := by
    have hsub : b.primeFactors ⊆ (2 * m).primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      refine ⟨hp.1, ?_, by positivity⟩
      rw [hm] at hp
      rcases hp.1.dvd_mul.mp hp.2.1 with h2 | hpm
      · exact dvd_mul_of_dvd_left (hp.1.dvd_of_dvd_pow h2) m
      · exact dvd_mul_of_dvd_right hpm 2
    have hle1 : natRad b ≤ natRad (2 * m) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).ne_zero)) (natRad_dvd_of_primeFactors_subset hsub)
    exact le_trans hle1 (natRad_le_self (by positivity))
  have hrad_c : natRad c = 3 := natRad_prime_pow Nat.prime_three (by positivity)
  have hrad_abc : natRad (1 * b * c) = natRad b * 3 := by
    rw [one_mul, natRad_mul_coprime b c hcop_bc, hrad_c]
  have hineq : 2 ^ (k + 2) * natRad (1 * b * c) < 3 * c := by
    rw [hrad_abc]
    have h1 : 2 ^ (k + 2) * natRad b ≤ b := by
      calc 2 ^ (k + 2) * natRad b ≤ 2 ^ (k + 2) * (2 * m) := Nat.mul_le_mul_left _ hrad_b_le
        _ = 2 ^ (k + 3) * m := by rw [pow_succ]; ring
        _ = b := hm.symm
    have h2 : 2 ^ (k + 2) * (natRad b * 3) ≤ 3 * b := by
      calc 2 ^ (k + 2) * (natRad b * 3) = 3 * (2 ^ (k + 2) * natRad b) := by ring
        _ ≤ 3 * b := Nat.mul_le_mul_left 3 h1
    omega
  exact ⟨by omega, hb_pos, hc_pos, hsum, Nat.coprime_one_left b, hcop_bc, Nat.coprime_one_left c,
    ⟨m, hm⟩, hineq⟩

lemma no_linear_abc (K : ℕ) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
      Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
      K * natRad (a * b * c) < c := by
  let k := 3 * K
  have hpow : 3 * K ≤ 2 ^ (k + 2) := by
    have hlt : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
    omega
  obtain ⟨ha, hb, hc, hsum, hab, hbc, hac, _, hineq⟩ := abc_counterexample_family k
  refine ⟨1, 3 ^ (2 ^ (k + 1)) - 1, 3 ^ (2 ^ (k + 1)), ha, hb, hc, hsum, hab, hbc, hac, ?_⟩
  have h3 : 3 * (K * natRad (1 * (3 ^ (2 ^ (k + 1)) - 1) * 3 ^ (2 ^ (k + 1)))) <
      3 * 3 ^ (2 ^ (k + 1)) := by
    calc 3 * (K * natRad (1 * (3 ^ (2 ^ (k + 1)) - 1) * 3 ^ (2 ^ (k + 1))))
        = (3 * K) * natRad (1 * (3 ^ (2 ^ (k + 1)) - 1) * 3 ^ (2 ^ (k + 1))) := by ring
      _ ≤ 2 ^ (k + 2) * natRad (1 * (3 ^ (2 ^ (k + 1)) - 1) * 3 ^ (2 ^ (k + 1))) :=
          Nat.mul_le_mul_right _ hpow
      _ < 3 * 3 ^ (2 ^ (k + 1)) := hineq
  omega

lemma frey_abc_to_szpiro (a b c : ℕ) (K ε : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b = c)
    (hK : 0 ≤ K) (_hε : 0 ≤ ε)
    (habc : (c : ℝ) ≤ K * (natRad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε)) :
    ((16 * (a * b * c) ^ 2 : ℕ) : ℝ) ≤
      16 * K ^ 6 * (natRad (a * b * c) : ℝ) ^ ((6 : ℝ) + 6 * ε) := by
  have hrad_pos : (0 : ℝ) ≤ (natRad (a * b * c) : ℝ) := Nat.cast_nonneg _
  have habc_le : a * b * c ≤ c ^ 3 := by
    have ha_le : a ≤ c := by omega
    have hb_le : b ≤ c := by omega
    calc a * b * c ≤ c * c * c := Nat.mul_le_mul_right c (Nat.mul_le_mul ha_le hb_le)
      _ = c ^ 3 := by ring
  have hdisc_le : ((16 * (a * b * c) ^ 2 : ℕ) : ℝ) ≤ 16 * (c : ℝ) ^ 6 := by
    have hnat : 16 * (a * b * c) ^ 2 ≤ 16 * c ^ 6 := by
      calc 16 * (a * b * c) ^ 2 ≤ 16 * (c ^ 3) ^ 2 :=
            Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left habc_le 2)
        _ = 16 * c ^ 6 := by ring
    exact_mod_cast hnat
  have hc_pow : (c : ℝ) ^ 6 ≤ (K * (natRad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε)) ^ 6 :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) habc 6
  have hrhs : (K * (natRad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε)) ^ 6 =
      K ^ 6 * (natRad (a * b * c) : ℝ) ^ ((6 : ℝ) + 6 * ε) := by
    rw [mul_pow, ← Real.rpow_natCast ((natRad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε)) 6,
        ← Real.rpow_mul hrad_pos]
    congr 2
    push_cast
    ring
  calc ((16 * (a * b * c) ^ 2 : ℕ) : ℝ) ≤ 16 * (c : ℝ) ^ 6 := hdisc_le
    _ ≤ 16 * (K * (natRad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε)) ^ 6 := by linarith
    _ = 16 * K ^ 6 * (natRad (a * b * c) : ℝ) ^ ((6 : ℝ) + 6 * ε) := by rw [hrhs]; ring

end OMA.P_mo_281757

open OMA.S_mo_281757 OMA.P_mo_281757

theorem OMA.solution : type_of% @OMA.S_mo_281757.main :=
  ⟨⟨fun _ _ _ _ _ hf => ⟨squarefree_polyRad hf, radDeg_eq_sub hf⟩,
    fun _ _ _ _ _ _ hA hB hcop => radDeg_mul_coprime hA hB hcop,
    fun _ _ _ _ _ _ _ hA hB hC hcop hsum hnc => mason_stothers hA hB hC hcop hsum hnc,
    fun _ _ _ _ _ _ _ _ hx hy hz hcop hnc heq => poly_flt hx hy hz hcop hnc heq⟩,
   ⟨deriv_int_eq_zero,
    deriv_rat_eq_zero,
    poly_deriv_isRingDerivation,
    int_ringHom_eq_id,
    intPowMonoidHom_props⟩,
   ⟨natRad_mul_coprime,
    abc_counterexample_family,
    no_linear_abc,
    frey_abc_to_szpiro⟩⟩
