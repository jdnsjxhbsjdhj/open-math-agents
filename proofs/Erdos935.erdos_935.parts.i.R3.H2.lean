import OMAReductions.R_Erdos935_erdos_935_parts_i_R3
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Erdos935Belyi

open Polynomial Finset

private lemma prime_dvd_quot_of_dvd {Q W U π : ℚ[X]}
    (hQ : Q ≠ 0) (hπ : Prime π)
    (heq : Q * W = Q.derivative * U) (hπQ : π ∣ Q) : π ∣ U := by
  have hdeg_pos : 1 ≤ π.natDegree := by
    by_contra h0
    have hdeg0 : π.natDegree = 0 := by omega
    have hC : π = C (π.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : π.coeff 0 ≠ 0 := fun hc => hπ.ne_zero (by rw [hC, hc, map_zero])
    exact hπ.not_isUnit (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hfin : FiniteMultiplicity π Q := by
    refine ⟨Q.natDegree, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ
    rw [Polynomial.natDegree_pow] at hle
    have : Q.natDegree + 1 ≤ (Q.natDegree + 1) * π.natDegree :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  set e : ℕ := multiplicity π Q
  have he_pos : 1 ≤ e := by
    have h1 : π ^ 1 ∣ Q := by simpa using hπQ
    exact hfin.le_multiplicity_of_pow_dvd h1
  obtain ⟨R, hR⟩ := pow_multiplicity_dvd π Q
  change Q = π ^ e * R at hR
  have hπR : ¬ π ∣ R := by
    intro hdiv
    obtain ⟨S, rfl⟩ := hdiv
    have hpow : π ^ (e + 1) ∣ Q := ⟨S, by rw [hR, pow_succ]; ring⟩
    have hle := hfin.le_multiplicity_of_pow_dvd hpow
    omega
  have hderiv : Q.derivative =
      π ^ (e - 1) * ((e : ℚ[X]) * π.derivative * R + π * R.derivative) := by
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have he1 : e = (e - 1) + 1 := by omega
    conv_lhs => rhs; rw [he1, pow_succ]
    simp only [map_natCast]
    ring
  have hmul_eq : π ^ (e - 1) * (π * R * W) =
      π ^ (e - 1) * (((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U) := by
    have he1 : π ^ e = π ^ (e - 1) * π := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    calc
      π ^ (e - 1) * (π * R * W) = Q * W := by rw [hR, he1]; ring
      _ = Q.derivative * U := heq
      _ = π ^ (e - 1) * (((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U) := by
            rw [hderiv]; ring
  have hcancel : π * R * W = ((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U :=
    mul_left_cancel₀ (pow_ne_zero (e - 1) hπ.ne_zero) hmul_eq
  have hdvd_prod : π ∣ ((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U :=
    ⟨R * W, by rw [← hcancel]; ring⟩
  have hnot_dvd : ¬ π ∣ ((e : ℚ[X]) * π.derivative * R + π * R.derivative) := by
    intro hdiv
    have hdiv1 : π ∣ (e : ℚ[X]) * π.derivative * R := by
      have hsub : (e : ℚ[X]) * π.derivative * R =
          ((e : ℚ[X]) * π.derivative * R + π * R.derivative) - π * R.derivative := by ring
      rw [hsub]
      exact dvd_sub hdiv (dvd_mul_right π R.derivative)
    have hdiv2 : π ∣ (e : ℚ[X]) * π.derivative :=
      (hπ.dvd_or_dvd hdiv1).resolve_right hπR
    have he_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv3 : π ∣ π.derivative := by
      have hcast : (e : ℚ[X]) = C (e : ℚ) := by simp
      rw [hcast] at hdiv2
      have hunit : IsUnit (C (e : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr he_ne)
      exact hunit.dvd_mul_left.mp hdiv2
    have hderiv_ne : π.derivative ≠ 0 := by
      intro h0
      have hlc : π.derivative.coeff (π.natDegree - 1) = (π.natDegree : ℚ) * π.leadingCoeff := by
        rw [Polynomial.coeff_derivative, show π.natDegree - 1 + 1 = π.natDegree by omega,
          Polynomial.leadingCoeff]
        have hcast : ((π.natDegree - 1 : ℕ) : ℚ) + 1 = (π.natDegree : ℚ) := by
          exact_mod_cast (show π.natDegree - 1 + 1 = π.natDegree by omega)
        rw [hcast, mul_comm]
      rw [h0, Polynomial.coeff_zero] at hlc
      have hnd_ne : (π.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlc_ne : π.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hπ.ne_zero
      exact mul_ne_zero hnd_ne hlc_ne hlc.symm
    have hle := Polynomial.natDegree_le_of_dvd hdiv3 hderiv_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : π.natDegree ≠ 0)
    omega
  exact (hπ.dvd_or_dvd hdvd_prod).resolve_left hnot_dvd

private lemma prime_dvd_quot_of_mul_sub_one {P U π : ℚ[X]}
    (hP_deg : 0 < P.natDegree) (hπ : Prime π)
    (heq : P * (P - 1) = P.derivative * U) (hπF : π ∣ P * (P - 1)) : π ∣ U := by
  have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hP_deg
  have hP1_ne : P - 1 ≠ 0 := by
    intro h0
    have hP1 : P = 1 := sub_eq_zero.mp h0
    simp [hP1] at hP_deg
  rcases hπ.dvd_or_dvd hπF with hπP | hπP1
  · exact prime_dvd_quot_of_dvd hP_ne hπ heq hπP
  · have heq' : (P - 1) * P = (P - 1).derivative * U := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero, mul_comm]
      exact heq
    exact prime_dvd_quot_of_dvd hP1_ne hπ heq' hπP1

private lemma dvd_pow_of_prime_dvd {F U : ℚ[X]} (hF : F ≠ 0)
    (h : ∀ π : ℚ[X], Prime π → π ∣ F → π ∣ U) :
    ∃ m : ℕ, 1 ≤ m ∧ F ∣ U ^ m := by
  suffices ∀ d : ℕ, ∀ G : ℚ[X], G.natDegree = d → G ≠ 0 →
      (∀ π : ℚ[X], Prime π → π ∣ G → π ∣ U) → ∃ m : ℕ, 1 ≤ m ∧ G ∣ U ^ m by
    exact this F.natDegree F rfl hF h
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hG_deg hG_ne hG_prime
    by_cases hd0 : d = 0
    · subst hd0
      have hC : G = C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG_deg
      have hc0 : G.coeff 0 ≠ 0 := fun hc => hG_ne (by rw [hC, hc, map_zero])
      have hunit : IsUnit G := hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
      exact ⟨1, le_rfl, hunit.dvd⟩
    · have hnot_unit : ¬ IsUnit G := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hG_ne
      have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      obtain ⟨G₁, hG_eq⟩ := hπ_dvd
      have hG₁_ne : G₁ ≠ 0 := fun h0 => hG_ne (by rw [hG_eq, h0, mul_zero])
      have hπ_deg : 1 ≤ π.natDegree := by
        by_contra h0
        have hdeg0 : π.natDegree = 0 := by omega
        have hC : π = C (π.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : π.coeff 0 ≠ 0 := fun hc => hπ.ne_zero (by rw [hC, hc, map_zero])
        exact hπ.not_isUnit (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hdeg_sum : G.natDegree = π.natDegree + G₁.natDegree := by
        rw [hG_eq, Polynomial.natDegree_mul hπ.ne_zero hG₁_ne]
      have hG₁_lt : G₁.natDegree < d := by omega
      obtain ⟨m₁, hm₁, hG₁_dvd⟩ := ih G₁.natDegree hG₁_lt G₁ rfl hG₁_ne
        (fun q hq hqG₁ => hG_prime q hq (dvd_trans hqG₁ ⟨π, by rw [hG_eq]; ring⟩))
      have hπ_U : π ∣ U := hG_prime π hπ ⟨G₁, hG_eq⟩
      refine ⟨m₁ + 1, by omega, ?_⟩
      rw [hG_eq, pow_succ']
      exact mul_dvd_mul hπ_U hG₁_dvd

private lemma natDegree_linear {a b : ℚ} (ha : a ≠ 0) :
    (C a * X + C b : ℚ[X]).natDegree = 1 := by
  have h1 : (C a * X : ℚ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · simp [h1]

private lemma leadingCoeff_linear {a b : ℚ} (ha : a ≠ 0) :
    (C a * X + C b : ℚ[X]).leadingCoeff = a := by
  have hdeg := natDegree_linear (b := b) ha
  rw [Polynomial.leadingCoeff, hdeg]
  simp

private noncomputable def belyiPoly (a b : ℕ) : ℚ[X] :=
  C (((a + b : ℚ) ^ (a + b)) / ((a : ℚ) ^ a * (b : ℚ) ^ b)) * X ^ a * (1 - X) ^ b

private lemma belyiPoly_props {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (belyiPoly a b).natDegree = a + b ∧
    (belyiPoly a b).eval 0 = 0 ∧
    (belyiPoly a b).eval 1 = 0 ∧
    (belyiPoly a b).eval ((a : ℚ) / (a + b : ℚ)) = 1 ∧
    (belyiPoly a b).derivative ∣ belyiPoly a b * (belyiPoly a b - 1) := by
  set c : ℚ := ((a + b : ℚ) ^ (a + b)) / ((a : ℚ) ^ a * (b : ℚ) ^ b)
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habQ : (a : ℚ) + (b : ℚ) ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    positivity
  have h1mX_deg : (1 - X : ℚ[X]).natDegree = 1 := by
    have : (1 - X : ℚ[X]) = C (-1 : ℚ) * X + C 1 := by
      rw [map_neg, map_one]; ring
    rw [this, natDegree_linear (by norm_num)]
  have h1mX_ne : (1 - X : ℚ[X]) ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    simp [h1mX_deg] at this
  have hdeg : (belyiPoly a b).natDegree = a + b := by
    dsimp only [belyiPoly]
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero a Polynomial.X_ne_zero))
        (pow_ne_zero b h1mX_ne),
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero a Polynomial.X_ne_zero),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow, Polynomial.natDegree_pow,
      h1mX_deg, mul_one]
  have hev0 : (belyiPoly a b).eval 0 = 0 := by
    simp [belyiPoly, zero_pow (by omega : a ≠ 0)]
  have hev1 : (belyiPoly a b).eval 1 = 0 := by
    simp [belyiPoly, zero_pow (by omega : b ≠ 0)]
  have hevr : (belyiPoly a b).eval ((a : ℚ) / (a + b : ℚ)) = 1 := by
    have hsub : 1 - (a : ℚ) / (a + b : ℚ) = (b : ℚ) / (a + b : ℚ) := by
      field_simp [habQ]
      ring
    simp only [belyiPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, hsub]
    rw [div_pow, div_pow, pow_add]
    field_simp [haQ, hbQ, habQ]
  have hdvd : (belyiPoly a b).derivative ∣ belyiPoly a b * (belyiPoly a b - 1) := by
    have hderiv : (belyiPoly a b).derivative =
        (C c * X ^ (a - 1) * (1 - X) ^ (b - 1)) * (C (a : ℚ) - C ((a : ℚ) + (b : ℚ)) * X) := by
      dsimp only [belyiPoly]
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_sub]
      have ha1 : (X : ℚ[X]) ^ a = X ^ (a - 1) * X := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      have hb1 : (1 - X : ℚ[X]) ^ b = (1 - X) ^ (b - 1) * (1 - X) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      rw [ha1, hb1]
      simp only [map_add, map_natCast]
      ring
    have hpart1 : C c * X ^ (a - 1) * (1 - X) ^ (b - 1) ∣ belyiPoly a b := by
      refine ⟨X * (1 - X), ?_⟩
      dsimp only [belyiPoly]
      have ha1 : (X : ℚ[X]) ^ a = X ^ (a - 1) * X := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      have hb1 : (1 - X : ℚ[X]) ^ b = (1 - X) ^ (b - 1) * (1 - X) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      rw [ha1, hb1]
      ring
    have hpart2 : C (a : ℚ) - C ((a : ℚ) + (b : ℚ)) * X ∣ belyiPoly a b - 1 := by
      have hroot : (belyiPoly a b - 1).IsRoot ((a : ℚ) / (a + b : ℚ)) := by
        simp [Polynomial.IsRoot.def, hevr]
      have hlin := Polynomial.dvd_iff_isRoot.mpr hroot
      have hfac : C (a : ℚ) - C ((a : ℚ) + (b : ℚ)) * X =
          C (-((a : ℚ) + (b : ℚ))) * (X - C ((a : ℚ) / (a + b : ℚ))) := by
        rw [mul_sub, ← map_mul]
        have hmul : -((a : ℚ) + (b : ℚ)) * ((a : ℚ) / (a + b : ℚ)) = -(a : ℚ) := by
          field_simp [habQ]
        rw [hmul, map_neg, map_neg]
        ring
      rw [hfac]
      have hunit : IsUnit (C (-((a : ℚ) + (b : ℚ)))) :=
        isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr habQ))
      exact hunit.mul_left_dvd.mpr hlin
    rw [hderiv]
    exact mul_dvd_mul hpart1 hpart2
  exact ⟨hdeg, hev0, hev1, hevr, hdvd⟩

private lemma belyi_comp {R Q : ℚ[X]} (hR_deg : 0 < R.natDegree)
    (hR_dvd : R.derivative ∣ R * (R - 1)) (hQ_dvd : Q.derivative ∣ Q * (Q - 1))
    (hR0 : R.eval 0 = 0 ∨ R.eval 0 = 1) (hR1 : R.eval 1 = 0 ∨ R.eval 1 = 1) :
    (R.comp Q).derivative ∣ (R.comp Q) * (R.comp Q - 1) := by
  obtain ⟨U, hU⟩ := hR_dvd
  have hX_prime : Prime (X : ℚ[X]) := Polynomial.prime_X
  have hX1_prime : Prime (X - 1 : ℚ[X]) := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    refine Polynomial.irreducible_of_degree_eq_one ?_
    rw [show (X - 1 : ℚ[X]) = X - C 1 by simp]
    exact Polynomial.degree_X_sub_C 1
  have hX_dvd_F : (X : ℚ[X]) ∣ R * (R - 1) := by
    have hr : (R * (R - 1)).IsRoot 0 := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one]
      rcases hR0 with h0 | h1
      · simp [h0]
      · simp [h1]
    simpa using Polynomial.dvd_iff_isRoot.mpr hr
  have hX1_dvd_F : (X - 1 : ℚ[X]) ∣ R * (R - 1) := by
    have hr : (R * (R - 1)).IsRoot 1 := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one]
      rcases hR1 with h0 | h1
      · simp [h0]
      · simp [h1]
    simpa using Polynomial.dvd_iff_isRoot.mpr hr
  have hX_dvd_U : (X : ℚ[X]) ∣ U := prime_dvd_quot_of_mul_sub_one hR_deg hX_prime hU hX_dvd_F
  have hX1_dvd_U : (X - 1 : ℚ[X]) ∣ U :=
    prime_dvd_quot_of_mul_sub_one hR_deg hX1_prime hU hX1_dvd_F
  have hcop : IsCoprime (X : ℚ[X]) (X - 1 : ℚ[X]) := ⟨1, -1, by ring⟩
  have hXX1_dvd_U : (X * (X - 1) : ℚ[X]) ∣ U := hcop.mul_dvd hX_dvd_U hX1_dvd_U
  obtain ⟨V, hV⟩ := hXX1_dvd_U
  have hcomp_eq : (R.comp Q) * (R.comp Q - 1) =
      (R.derivative.comp Q) * (Q * (Q - 1)) * (V.comp Q) := by
    have h1 := congrArg (fun p : ℚ[X] => p.comp Q) hU
    rw [hV] at h1
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp] at h1
    rw [h1]
    ring
  rw [Polynomial.derivative_comp, hcomp_eq]
  obtain ⟨W, hW⟩ := hQ_dvd
  refine ⟨W * (V.comp Q), ?_⟩
  rw [hW]
  ring

private lemma belyi_exists (S : Finset ℚ) :
    ∃ P : ℚ[X], 0 < P.natDegree ∧
      (∀ s ∈ S, P.eval s = 0 ∨ P.eval s = 1) ∧
      P.derivative ∣ P * (P - 1) := by
  suffices ∀ n : ℕ, ∀ T : Finset ℚ, T.card = n →
      ∃ P : ℚ[X], 0 < P.natDegree ∧
        (∀ s ∈ T, P.eval s = 0 ∨ P.eval s = 1) ∧
        P.derivative ∣ P * (P - 1) by
    exact this S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT_card
    by_cases hle2 : n ≤ 2
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨X, by simp, fun s hs => by simp [Finset.card_eq_zero.mp hT_card] at hs, ?_⟩
        simp
      · obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hT_card
        refine ⟨X - C x₀, by simp, fun s hs => ?_, ?_⟩
        · simp only [Finset.mem_singleton] at hs
          left; simp [hs]
        · simp
      · obtain ⟨x₀, x₁, hne, rfl⟩ := Finset.card_eq_two.mp hT_card
        have hdiff : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
        let P : ℚ[X] := C ((x₁ - x₀)⁻¹) * (X - C x₀)
        have hP_deg : P.natDegree = 1 := by
          have : P = C ((x₁ - x₀)⁻¹) * X + C (-((x₁ - x₀)⁻¹ * x₀)) := by
            simp only [P, mul_sub, ← map_mul, sub_eq_add_neg, map_neg]
          rw [this, natDegree_linear (inv_ne_zero hdiff)]
        have hP_deriv : P.derivative = C ((x₁ - x₀)⁻¹) := by
          simp [P]
        refine ⟨P, by omega, fun s hs => ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · left; simp [P]
          · right; simp [P, inv_mul_cancel₀ hdiff]
        · rw [hP_deriv]
          exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hdiff))).dvd
    · have h3 : 3 ≤ T.card := by omega
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ := T.min' hne
      let x₂ := T.max' hne
      have hx₀ : x₀ ∈ T := Finset.min'_mem T hne
      have hx₂ : x₂ ∈ T := Finset.max'_mem T hne
      have hrem_card : ((T.erase x₀).erase x₂).card ≥ 1 := by
        have h1 : (T.erase x₀).card = T.card - 1 := Finset.card_erase_of_mem hx₀
        have h2 : ((T.erase x₀).erase x₂).card ≥ (T.erase x₀).card - 1 :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨x₁, hx₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase x₀).erase x₂).card)
      have hx₁_ne2 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₁_mem).1
      have hx₁_in1 : x₁ ∈ T.erase x₀ := (Finset.mem_erase.mp hx₁_mem).2
      have hx₁_ne0 : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁_in1).1
      have hx₁ : x₁ ∈ T := (Finset.mem_erase.mp hx₁_in1).2
      have hx₀_lt1 : x₀ < x₁ := lt_of_le_of_ne (Finset.min'_le T x₁ hx₁) hx₁_ne0.symm
      have hx₁_lt2 : x₁ < x₂ := lt_of_le_of_ne (Finset.le_max' T x₁ hx₁) hx₁_ne2
      have hx₀_lt2 : x₀ < x₂ := hx₀_lt1.trans hx₁_lt2
      have hdiff_pos : 0 < x₂ - x₀ := sub_pos.mpr hx₀_lt2
      let L : ℚ[X] := C ((x₂ - x₀)⁻¹) * (X - C x₀)
      let t₁ : ℚ := (x₁ - x₀) / (x₂ - x₀)
      have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hx₀_lt1) hdiff_pos
      have ht₁_lt1 : t₁ < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
      have hnum_pos : 0 < t₁.num := Rat.num_pos.mpr ht₁_pos
      have hnum_lt_den : t₁.num < (t₁.den : ℤ) := by
        have h1 : (t₁.num : ℚ) / (t₁.den : ℚ) < 1 := by
          simpa [Rat.num_div_den] using ht₁_lt1
        have hden_pos : (0 : ℚ) < (t₁.den : ℚ) := Nat.cast_pos.mpr t₁.den_pos
        have hltQ : (t₁.num : ℚ) < (t₁.den : ℚ) := (div_lt_one hden_pos).mp h1
        exact_mod_cast hltQ
      let a : ℕ := t₁.num.natAbs
      let b : ℕ := t₁.den - a
      have ha_eq : (a : ℤ) = t₁.num := Int.natAbs_of_nonneg hnum_pos.le
      have ha_pos : 1 ≤ a := by omega
      have hb_pos : 1 ≤ b := by omega
      have hab_eq : a + b = t₁.den := by omega
      have ht₁_eq : (a : ℚ) / ((a : ℚ) + (b : ℚ)) = t₁ := by
        have habQ : (a : ℚ) + (b : ℚ) = (t₁.den : ℚ) := by exact_mod_cast hab_eq
        have haQ : (a : ℚ) = (t₁.num : ℚ) := by exact_mod_cast ha_eq
        rw [habQ, haQ, Rat.num_div_den]
      let B : ℚ[X] := belyiPoly a b
      let Q : ℚ[X] := B.comp L
      have hB := belyiPoly_props ha_pos hb_pos
      have hL_deg : L.natDegree = 1 := by
        have : L = C ((x₂ - x₀)⁻¹) * X + C (-((x₂ - x₀)⁻¹ * x₀)) := by
          simp only [L, mul_sub, ← map_mul, sub_eq_add_neg, map_neg]
        rw [this, natDegree_linear (inv_ne_zero hdiff_pos.ne')]
      have hQ_deg : Q.natDegree = a + b := by
        rw [Polynomial.natDegree_comp, hB.1, hL_deg, mul_one]
      have hQ_ev0 : Q.eval x₀ = 0 := by
        rw [Polynomial.eval_comp]
        have : L.eval x₀ = 0 := by simp [L]
        rw [this, hB.2.1]
      have hQ_ev2 : Q.eval x₂ = 0 := by
        rw [Polynomial.eval_comp]
        have : L.eval x₂ = 1 := by simp [L, inv_mul_cancel₀ hdiff_pos.ne']
        rw [this, hB.2.2.1]
      have hQ_ev1 : Q.eval x₁ = 1 := by
        rw [Polynomial.eval_comp]
        have : L.eval x₁ = t₁ := by
          simp [L, t₁, div_eq_inv_mul]
        rw [this, ← ht₁_eq, hB.2.2.2.1]
      have hQ_dvd : Q.derivative ∣ Q * (Q - 1) := by
        rw [Polynomial.derivative_comp]
        have hL_deriv : L.derivative = C ((x₂ - x₀)⁻¹) := by simp [L]
        rw [hL_deriv]
        obtain ⟨W, hW⟩ := hB.2.2.2.2
        have hcompW := congrArg (fun p : ℚ[X] => p.comp L) hW
        simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp] at hcompW
        refine ⟨C (x₂ - x₀) * (W.comp L), ?_⟩
        have hinv : C ((x₂ - x₀)⁻¹) * C (x₂ - x₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hdiff_pos.ne', map_one]
        calc
          B.comp L * (B.comp L - 1) = (B.derivative.comp L) * (W.comp L) := hcompW
          _ = (B.derivative.comp L) * (C ((x₂ - x₀)⁻¹) * C (x₂ - x₀)) * (W.comp L) := by
                rw [hinv, mul_one]
          _ = C (x₂ - x₀)⁻¹ * B.derivative.comp L * (C (x₂ - x₀) * W.comp L) := by ring
      let T' : Finset ℚ := T.image (fun s => Q.eval s)
      have hT'_eq : T' = (T.erase x₂).image (fun s => Q.eval s) := by
        ext y
        simp only [T', Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨s, hs, rfl⟩
          by_cases hs2 : s = x₂
          · subst hs2
            exact ⟨x₀, ⟨hx₀_lt2.ne, hx₀⟩, by rw [hQ_ev0, hQ_ev2]⟩
          · exact ⟨s, ⟨hs2, hs⟩, rfl⟩
        · rintro ⟨s, ⟨_, hs⟩, rfl⟩
          exact ⟨s, hs, rfl⟩
      have hT'_lt : T'.card < n := by
        rw [hT'_eq]
        have hle := Finset.card_image_le (s := T.erase x₂) (f := fun s => Q.eval s)
        have herase : (T.erase x₂).card = n - 1 := by
          rw [Finset.card_erase_of_mem hx₂, hT_card]
        omega
      obtain ⟨R, hR_deg, hR_ev, hR_dvd⟩ := ih T'.card hT'_lt T' rfl
      have h0_in : (0 : ℚ) ∈ T' := Finset.mem_image.mpr ⟨x₀, hx₀, hQ_ev0⟩
      have h1_in : (1 : ℚ) ∈ T' := Finset.mem_image.mpr ⟨x₁, hx₁, hQ_ev1⟩
      refine ⟨R.comp Q, ?_, fun s hs => ?_, ?_⟩
      · rw [Polynomial.natDegree_comp, hQ_deg]
        exact Nat.mul_pos hR_deg (by omega)
      · rw [Polynomial.eval_comp]
        exact hR_ev (Q.eval s) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      · exact belyi_comp hR_deg hR_dvd hQ_dvd (hR_ev 0 h0_in) (hR_ev 1 h1_in)

private lemma exists_clear_den (f : ℚ[X]) :
    ∃ (d : ℕ) (g : ℤ[X]), 0 < d ∧ g.map (Int.castRingHom ℚ) = C (d : ℚ) * f := by
  let d : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (f.coeff i).den_pos
  have hmul_int : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * f.coeff i := by
    intro i
    by_cases hi : i ∈ f.support
    · have hdvd : (f.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ℤ) * (f.coeff i).num, ?_⟩
      have hqQ : (d : ℚ) = (f.coeff i).den * (q : ℚ) := by exact_mod_cast hq
      rw [hqQ, Int.cast_mul, Int.cast_natCast]
      have hden_ne : ((f.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff i).den_pos.ne'
      have hrat := (f.coeff i).num_div_den
      calc
        (q : ℚ) * (f.coeff i).num = ((f.coeff i).den : ℚ) * (q : ℚ) * ((f.coeff i).num / (f.coeff i).den) := by
          field_simp [hden_ne]
        _ = (f.coeff i).den * (q : ℚ) * f.coeff i := by rw [hrat]
    · have hc0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      exact ⟨0, by simp [hc0]⟩
  let g : ℤ[X] := ∑ i ∈ f.support, Polynomial.monomial i (hmul_int i).choose
  refine ⟨d, g, hd_pos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [g]
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial_same]
      exact (hmul_int i).choose_spec
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro hnot; exact absurd hi hnot
  · have hsum0 : ∑ j ∈ f.support, (Polynomial.monomial j (hmul_int j).choose).coeff i = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hne]
    rw [hsum0, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]

end OMA.Erdos935Belyi

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R3.H2 := by
  intro A
  open Polynomial Finset in
  let S : Finset ℚ := A.image (fun a : ℤ => (a : ℚ))
  obtain ⟨P₁, hP₁_deg, hP₁_ev, hP₁_dvd⟩ := OMA.Erdos935Belyi.belyi_exists S
  let g : ℚ[X] := (2 * X - 1) ^ 2
  have h2X1 : (2 * X - 1 : ℚ[X]) = C (2 : ℚ) * X + C (-1 : ℚ) := by
    rw [map_ofNat, map_neg, map_one]; ring
  have hg_deg : g.natDegree = 2 := by
    dsimp only [g]
    rw [Polynomial.natDegree_pow, h2X1, OMA.Erdos935Belyi.natDegree_linear (by norm_num)]
  have hg_lc : g.leadingCoeff = 4 := by
    dsimp only [g]
    rw [Polynomial.leadingCoeff_pow, h2X1, OMA.Erdos935Belyi.leadingCoeff_linear (by norm_num)]
    norm_num
  have hg_ev0 : g.eval 0 = 1 := by simp [g]
  have hg_ev1 : g.eval 1 = 1 := by norm_num [g]
  have hg_dvd : g.derivative ∣ g * (g - 1) := by
    have hgd : g.derivative = C (4 : ℚ) * (2 * X - 1) := by
      dsimp only [g]
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X,
        Polynomial.derivative_one, sub_zero]
      simp [map_ofNat]
      ring
    rw [hgd]
    refine ⟨C (1 / 4 : ℚ) * (2 * X - 1) * (g - 1), ?_⟩
    dsimp only [g]
    have h4 : C (4 : ℚ) * C (1 / 4 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc
      (2 * X - 1) ^ 2 * ((2 * X - 1) ^ 2 - 1)
          = (C (4 : ℚ) * C (1 / 4 : ℚ)) * ((2 * X - 1) ^ 2 * ((2 * X - 1) ^ 2 - 1)) := by
              rw [h4, one_mul]
      _ = C 4 * (2 * X - 1) * (C (1 / 4) * (2 * X - 1) * ((2 * X - 1) ^ 2 - 1)) := by ring
  let P₀ : ℚ[X] := g.comp P₁
  have hP₁_ne : P₁ ≠ 0 := fun h0 => by simp [h0] at hP₁_deg
  have hP₀_deg : P₀.natDegree = 2 * P₁.natDegree := by
    dsimp only [P₀]
    rw [Polynomial.natDegree_comp, hg_deg]
  have hP₀_deg_pos : 0 < P₀.natDegree := by omega
  have hP₀_lc_pos : 0 < P₀.leadingCoeff := by
    dsimp only [P₀]
    rw [Polynomial.leadingCoeff_comp (by omega : P₁.natDegree ≠ 0), hg_lc, hg_deg]
    have hne : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
    positivity
  have hP₀_ev : ∀ a ∈ A, P₀.eval (a : ℚ) = 0 ∨ P₀.eval (a : ℚ) = 1 := by
    intro a ha
    dsimp only [P₀]
    rw [Polynomial.eval_comp]
    rcases hP₁_ev (a : ℚ) (Finset.mem_image.mpr ⟨a, ha, rfl⟩) with h0 | h1
    · right; rw [h0, hg_ev0]
    · right; rw [h1, hg_ev1]
  have hP₀_dvd : P₀.derivative ∣ P₀ * (P₀ - 1) :=
    OMA.Erdos935Belyi.belyi_comp (by omega : 0 < g.natDegree) hg_dvd hP₁_dvd
      (Or.inr hg_ev0) (Or.inr hg_ev1)
  obtain ⟨U₀, hU₀⟩ := hP₀_dvd
  have hP₀_ne : P₀ ≠ 0 := fun h0 => by simp [h0] at hP₀_deg_pos
  have hP₀1_ne : P₀ - 1 ≠ 0 := by
    intro h0
    have : P₀ = 1 := sub_eq_zero.mp h0
    simp [this] at hP₀_deg_pos
  have hP₀_deriv_ne : P₀.derivative ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hU₀
    exact mul_ne_zero hP₀_ne hP₀1_ne hU₀
  have hU₀_ne : U₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hU₀
    exact mul_ne_zero hP₀_ne hP₀1_ne hU₀
  have hP₀_deriv_deg : P₀.derivative.natDegree = P₀.natDegree - 1 := by
    have hlc : P₀.derivative.coeff (P₀.natDegree - 1) = (P₀.natDegree : ℚ) * P₀.leadingCoeff := by
      rw [Polynomial.coeff_derivative, show P₀.natDegree - 1 + 1 = P₀.natDegree by omega,
        Polynomial.leadingCoeff]
      have hcast : ((P₀.natDegree - 1 : ℕ) : ℚ) + 1 = (P₀.natDegree : ℚ) := by
        exact_mod_cast (show P₀.natDegree - 1 + 1 = P₀.natDegree by omega)
      rw [hcast, mul_comm]
    have hcoeff_ne : P₀.derivative.coeff (P₀.natDegree - 1) ≠ 0 := by
      rw [hlc]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hP₀_lc_pos.ne'
    have hle : P₀.natDegree - 1 ≤ P₀.derivative.natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : P₀.natDegree ≠ 0)
    omega
  have hU₀_deg : U₀.natDegree = P₀.natDegree + 1 := by
    have h1 := congrArg Polynomial.natDegree hU₀
    rw [Polynomial.natDegree_mul hP₀_ne hP₀1_ne, Polynomial.natDegree_mul hP₀_deriv_ne hU₀_ne,
      hP₀_deriv_deg] at h1
    have hP₀1_deg : (P₀ - 1).natDegree = P₀.natDegree := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      simp [hP₀_deg_pos]
    rw [hP₀1_deg] at h1
    omega
  obtain ⟨m, hm_pos, hm_dvd⟩ := OMA.Erdos935Belyi.dvd_pow_of_prime_dvd
    (mul_ne_zero hP₀_ne hP₀1_ne)
    (fun π hπ hπF => OMA.Erdos935Belyi.prime_dvd_quot_of_mul_sub_one hP₀_deg_pos hπ hU₀ hπF)
  obtain ⟨H₀, hH₀⟩ := hm_dvd
  obtain ⟨dP, P, hdP_pos, hP_map⟩ := OMA.Erdos935Belyi.exists_clear_den P₀
  obtain ⟨dU, U₁, hdU_pos, hU₁_map⟩ := OMA.Erdos935Belyi.exists_clear_den U₀
  obtain ⟨dH, H₁, hdH_pos, hH₁_map⟩ := OMA.Erdos935Belyi.exists_clear_den H₀
  let k : ℤ := (dP : ℤ)
  let cScale : ℤ := (dP : ℤ) ^ 2 * (dH : ℤ)
  let U : ℤ[X] := C cScale * U₁
  have hdP_ne : (dP : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdP_pos.ne'
  have hdU_ne : (dU : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdU_pos.ne'
  have hdH_ne : (dH : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdH_pos.ne'
  have hcScale_ne : (cScale : ℚ) ≠ 0 := by
    dsimp only [cScale]; push_cast; positivity
  have hU_map : U.map (Int.castRingHom ℚ) = C ((cScale : ℚ) * (dU : ℚ)) * U₀ := by
    dsimp only [U]
    rw [Polynomial.map_mul, Polynomial.map_C, hU₁_map, ← mul_assoc, ← map_mul]
    simp
  have hP_deg : P.natDegree = P₀.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective P
    rw [hP_map, Polynomial.natDegree_C_mul hdP_ne] at h1
    exact h1.symm
  have hP_lc : P.leadingCoeff > 0 := by
    have h1 : (P.leadingCoeff : ℚ) = (P.map (Int.castRingHom ℚ)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]
      rfl
    rw [hP_map, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
    have hpos : (0 : ℚ) < (P.leadingCoeff : ℚ) := by
      rw [h1]
      exact mul_pos (Nat.cast_pos.mpr hdP_pos) hP₀_lc_pos
    exact_mod_cast hpos
  have hU_ne : U ≠ 0 := by
    intro h0
    have hm0 := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
    rw [Polynomial.map_zero, hU_map] at hm0
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hcScale_ne hdU_ne)) hU₀_ne hm0
  have hU_deg : U.natDegree = U₀.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective U
    rw [hU_map, Polynomial.natDegree_C_mul (mul_ne_zero hcScale_ne hdU_ne)] at h1
    exact h1.symm
  have hdvd_Z : P * (P - C k) ∣ U ^ m := by
    let fac : ℤ := (dP : ℤ) ^ (2 * m - 2) * (dH : ℤ) ^ (m - 1) * (dU : ℤ) ^ m
    refine ⟨C fac * H₁, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, hU_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hP_map, hH₁_map]
    simp only [Int.coe_castRingHom]
    rw [mul_pow, ← map_pow, hH₀]
    have hP_sub : C (dP : ℚ) * P₀ - C (k : ℚ) = C (dP : ℚ) * (P₀ - 1) := by
      dsimp only [k]; push_cast; ring
    rw [hP_sub]
    have hpow_eq : ((cScale : ℚ) * (dU : ℚ)) ^ m =
        (dP : ℚ) ^ 2 * (fac : ℚ) * (dH : ℚ) := by
      dsimp only [cScale, fac]
      push_cast
      rw [mul_pow, mul_pow, ← pow_mul]
      have hP_pow : (dP : ℚ) ^ (2 * m) = (dP : ℚ) ^ 2 * (dP : ℚ) ^ (2 * m - 2) := by
        rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
      have hH_pow : (dH : ℚ) ^ m = (dH : ℚ) ^ (m - 1) * (dH : ℚ) := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      rw [hP_pow, hH_pow]
      ring
    have hC_eq : C (((cScale : ℚ) * (dU : ℚ)) ^ m) =
        C (dP : ℚ) * C (dP : ℚ) * C (fac : ℚ) * C (dH : ℚ) := by
      rw [hpow_eq, map_mul, map_mul, map_pow, sq]
    rw [hC_eq]
    ring
  have hroots_Z : ∀ a ∈ A, (X - C a) ∣ U := by
    intro a ha
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hF0 : (P₀ * (P₀ - 1)).eval (a : ℚ) = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one]
      rcases hP₀_ev a ha with h0 | h1
      · simp [h0]
      · simp [h1]
    have hU₀_pow0 : (U₀.eval (a : ℚ)) ^ m = 0 := by
      have := congrArg (Polynomial.eval (a : ℚ)) hH₀
      simpa [Polynomial.eval_pow, Polynomial.eval_mul, hF0] using this
    have hU₀_0 : U₀.eval (a : ℚ) = 0 := eq_zero_of_pow_eq_zero hU₀_pow0
    have hU_evQ : ((U.eval a : ℤ) : ℚ) = 0 := by
      have h1 : ((U.eval a : ℤ) : ℚ) = (U.map (Int.castRingHom ℚ)).eval (a : ℚ) := by
        rw [Polynomial.eval_map]
        exact (Polynomial.eval₂_hom (Int.castRingHom ℚ) a).symm
      rw [h1, hU_map, Polynomial.eval_mul, Polynomial.eval_C, hU₀_0, mul_zero]
    exact_mod_cast hU_evQ
  refine ⟨P, U, k, m, ?_, hP_lc, ?_, hU_ne, ?_, hdvd_Z, hroots_Z⟩
  · exact Nat.cast_ne_zero.mpr hdP_pos.ne'
  · omega
  · omega
