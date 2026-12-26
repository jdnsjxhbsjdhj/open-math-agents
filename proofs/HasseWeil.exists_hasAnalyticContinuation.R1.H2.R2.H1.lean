-- Credit: @GusEllerm
import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2
import Mathlib

/-
# Absolute convergence of the Hasse–Weil L-series at `s = 2`

We prove `OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2.H1`: for every elliptic curve `E`
over a number field `K`, `LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 2`.

The proof combines:
1. Elementary coefficient recurrences for local Euler factors `1 / (1 - a T + q T^2)`.
2. The trivial point bound `|a_v| ≤ q_v` (already sufficient for all non-prime norms `q_v = p^f`,
   `f ≥ 2`, and finitely many small norms `q_v < 10000`).
3. Stepanov's polynomial method over prime fields `𝔽_p` (`p ≥ 10000`), yielding
   `|a_v| ≤ 15 * p^(3/4)`.
4. Residue field identification `ResidueField (v.adicCompletionIntegers K) ≃+* 𝓞 K ⧸ v.asIdeal`
   and finite Dirichlet-convolution majorization of the Euler product.
-/

open scoped BigOperators NumberField Polynomial PowerSeries
open Polynomial Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2

/- Section 1: Coefficient bounds for local Euler factor power series -/

private lemma coeff_invOfUnit_quadratic (a q : ℤ) (M : ℝ) (hM : 1 ≤ M) (hq : 0 ≤ q)
    (hbound : |(a : ℝ)| / M + (q : ℝ) / M ^ 2 ≤ 1) :
    let φ : PowerSeries ℤ :=
      ↑(1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X])
    ∀ k : ℕ, |(((PowerSeries.invOfUnit φ 1).coeff k : ℤ) : ℝ)| ≤ M ^ k := by
  intro φ
  set ψ := PowerSeries.invOfUnit φ 1
  have hMpos : 0 < M := by linarith
  have hφ_coeff : ∀ j : ℕ, φ.coeff j =
      (1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]).coeff j :=
    fun j => Polynomial.coeff_coe _ j
  have hconst : PowerSeries.constantCoeff φ = (1 : ℤˣ) := by
    rw [Polynomial.constantCoeff_coe]
    simp
  have hmul : φ * ψ = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hφ0 : φ.coeff 0 = 1 := by
    rw [hφ_coeff]
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hφ1 : φ.coeff 1 = -a := by
    rw [hφ_coeff]
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]
  have hφ2 : φ.coeff 2 = q := by
    rw [hφ_coeff, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  have hφ_gt : ∀ j : ℕ, 3 ≤ j → φ.coeff j = 0 := by
    intro j hj
    rw [hφ_coeff]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> omega
  have hψ0 : ψ.coeff 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h0
    simpa [hφ0] using h0
  have hψ1 : ψ.coeff 1 = a := by
    have h1 := congrArg (PowerSeries.coeff 1) hmul
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hφ0, hφ1, hψ0] at h1
    omega
  have hψ_rec : ∀ k : ℕ, ψ.coeff (k + 2) = a * ψ.coeff (k + 1) - q * ψ.coeff k := by
    intro k
    have hk := congrArg (PowerSeries.coeff (k + 2)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega)] at hk
    have hsum :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 2), φ.coeff p.1 * ψ.coeff p.2) =
          φ.coeff 0 * ψ.coeff (k + 2) + φ.coeff 1 * ψ.coeff (k + 1) + φ.coeff 2 * ψ.coeff k := by
      have hsub : ({(0, k + 2), (1, k + 1), (2, k)} : Finset (ℕ × ℕ)) ⊆
          Finset.HasAntidiagonal.antidiagonal (k + 2) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;>
          simp [Finset.HasAntidiagonal.mem_antidiagonal] <;> omega
      rw [← Finset.sum_subset hsub]
      · simp [add_assoc]
      · intro p hp hnot
        rcases p with ⟨p1, p2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hp1 : 3 ≤ p1 := by
          have hsum_p : p1 + p2 = k + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_contra hlt
          push Not at hlt
          interval_cases p1
          · exact hnot.1 (Prod.ext rfl (by omega))
          · exact hnot.2.1 (Prod.ext rfl (by omega))
          · exact hnot.2.2 (Prod.ext rfl (by omega))
        rw [hφ_gt p1 hp1, zero_mul]
    rw [hsum, hφ0, hφ1, hφ2] at hk
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [hψ0]
      simp
    | 1 =>
      rw [hψ1, pow_one]
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) / M ^ 2 := by positivity
      have h1 : |(a : ℝ)| / M ≤ 1 := by linarith
      exact (div_le_one hMpos).mp h1
    | k + 2 =>
      rw [hψ_rec k]
      push_cast
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc
        |(a : ℝ) * (ψ.coeff (k + 1) : ℝ) - (q : ℝ) * (ψ.coeff k : ℝ)|
            ≤ |(a : ℝ) * (ψ.coeff (k + 1) : ℝ)| + |(q : ℝ) * (ψ.coeff k : ℝ)| := abs_sub _ _
        _ = |(a : ℝ)| * |(ψ.coeff (k + 1) : ℝ)| + (q : ℝ) * |(ψ.coeff k : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hqR]
        _ ≤ |(a : ℝ)| * M ^ (k + 1) + (q : ℝ) * M ^ k := by
            gcongr
        _ = M ^ (k + 2) * (|(a : ℝ)| / M + (q : ℝ) / M ^ 2) := by
            field_simp [hMpos.ne']
            ring
        _ ≤ M ^ (k + 2) * 1 := by
            gcongr
        _ = M ^ (k + 2) := mul_one _

private lemma coeff_invOfUnit_linear (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let φ : PowerSeries ℤ := ↑(1 - Polynomial.C s * Polynomial.X : ℤ[X])
    ∀ k : ℕ, |(((PowerSeries.invOfUnit φ 1).coeff k : ℤ) : ℝ)| ≤ 1 := by
  intro φ
  set ψ := PowerSeries.invOfUnit φ 1
  have hφ_coeff : ∀ j : ℕ, φ.coeff j = (1 - Polynomial.C s * Polynomial.X : ℤ[X]).coeff j :=
    fun j => Polynomial.coeff_coe _ j
  have hconst : PowerSeries.constantCoeff φ = (1 : ℤˣ) := by
    rw [Polynomial.constantCoeff_coe]; simp
  have hmul : φ * ψ = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hφ0 : φ.coeff 0 = 1 := by
    rw [hφ_coeff]
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
  have hφ1 : φ.coeff 1 = -s := by
    rw [hφ_coeff]
    simp [Polynomial.coeff_sub, Polynomial.coeff_one]
  have hφ_gt : ∀ j : ℕ, 2 ≤ j → φ.coeff j = 0 := by
    intro j hj
    rw [hφ_coeff]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X]
    split_ifs <;> omega
  have hψ_eq : ∀ k : ℕ, ψ.coeff k = s ^ k := by
    intro k
    induction k with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h0
      simpa [hφ0] using h0
    | succ k ih =>
      have hk := congrArg (PowerSeries.coeff (k + 1)) hmul
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega)] at hk
      have hsub : ({(0, k + 1), (1, k)} : Finset (ℕ × ℕ)) ⊆
          Finset.HasAntidiagonal.antidiagonal (k + 1) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [Finset.HasAntidiagonal.mem_antidiagonal]
        · simp [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      rw [← Finset.sum_subset hsub] at hk
      · simp [hφ0, hφ1, ih] at hk
        rw [pow_succ']
        linarith
      · intro p hp hnot
        rcases p with ⟨p1, p2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hp1 : 2 ≤ p1 := by
          have hsum_p : p1 + p2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_contra hlt
          push Not at hlt
          interval_cases p1
          · exact hnot.1 (Prod.ext rfl (by omega))
          · exact hnot.2 (Prod.ext rfl (by omega))
        rw [hφ_gt p1 hp1, zero_mul]
  intro k
  rw [hψ_eq k]
  rcases hs with rfl | rfl <;> simp

private lemma localPowerSeries_coeff_zero (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have hconst : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = (1 : ℤˣ) := by
    unfold WeierstrassCurve.localPolynomial
    rw [Polynomial.constantCoeff_coe]
    split_ifs <;> simp
  have hmul := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 hconst
  have h0 := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, hconst, Units.val_one, one_mul, map_one] at h0
  exact h0

private lemma localPowerSeries_coeff_bound (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (M : ℝ) (hM : 1 ≤ M)
    (hbound :
      let W' := W.minimal R
      let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
      let a : ℤ := q + 1 - Nat.card (W'.reduction R).toAffine.Point
      |(a : ℝ)| / M + (q : ℝ) / M ^ 2 ≤ 1)
    (k : ℕ) :
    |(((W.localPowerSeries R).coeff k : ℤ) : ℝ)| ≤ M ^ k := by
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with h1 h2 h3
  · exact coeff_invOfUnit_quadratic _ _ M hM (Nat.cast_nonneg _) hbound k
  · have h := coeff_invOfUnit_linear 1 (Or.inl rfl) k
    have h1x : (1 - Polynomial.X : ℤ[X]) = 1 - Polynomial.C 1 * Polynomial.X := by simp
    rw [h1x]
    exact h.trans (one_le_pow₀ hM)
  · have h := coeff_invOfUnit_linear (-1) (Or.inr rfl) k
    have h1x : (1 + Polynomial.X : ℤ[X]) = 1 - Polynomial.C (-1) * Polynomial.X := by
      simp [sub_neg_eq_add]
    rw [h1x]
    exact h.trans (one_le_pow₀ hM)
  · have hinv : PowerSeries.invOfUnit (↑(1 : ℤ[X]) : PowerSeries ℤ) 1 = 1 := by
      have hm := PowerSeries.mul_invOfUnit (↑(1 : ℤ[X]) : PowerSeries ℤ) 1 (by
        rw [Polynomial.constantCoeff_coe]; simp)
      simpa using hm
    rw [hinv]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
      positivity

/- Section 2: Trivial point bound and Stepanov bound over prime fields -/

private lemma card_point_bounds {κ : Type*} [Field κ] [Fintype κ] (W : WeierstrassCurve κ) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Fintype.card κ + 1 := by
  classical
  let ι : W.toAffine.Point → Option (κ × κ)
    | .zero => none
    | .some x y _ => some (x, y)
  have hι_inj : Function.Injective ι := by
    intro P Q h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => simp [ι] at h
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [ι] at h
      | some x₂ y₂ h₂ =>
        simp only [ι, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
  have : Finite W.toAffine.Point := Finite.of_injective ι hι_inj
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  constructor
  · exact Fintype.card_pos_iff.mpr ⟨.zero⟩
  · let U : Finset (Option (κ × κ)) :=
      Finset.univ.biUnion fun x : κ =>
        ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y).image fun y =>
          some (x, y)
    let S : Finset (Option (κ × κ)) := insert none U
    have himg : Finset.univ.image ι ⊆ S := by
      intro o ho
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp ho
      cases P with
      | zero => simp [ι, S]
      | some x y h =>
        simp only [ι, S, U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_filter, Option.some.injEq, Prod.mk.injEq]
        right
        exact ⟨x, y, h.1, rfl, rfl⟩
    have hcard_le : Fintype.card W.toAffine.Point ≤ S.card := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hι_inj]
      exact Finset.card_le_card himg
    have hfiber : ∀ x : κ,
        ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y).card ≤ 2 := by
      intro x
      let q : κ[X] :=
        X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
      have hq_monic : q.Monic := by
        have hdeg1 : (C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree <
            (X ^ 2 : κ[X]).degree := by
          compute_degree!
        have hq' : q = X ^ 2 + (C (W.a₁ * x + W.a₃) * X -
            C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by ring
        rw [hq']
        exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
      have hq_deg : q.natDegree = 2 := by
        have hdeg1 : (C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree <
            (X ^ 2 : κ[X]).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          have h1 : (C (W.a₁ * x + W.a₃) * X).natDegree ≤ 1 := by compute_degree!
          have h2 : (C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) : κ[X]).natDegree ≤ 0 := by
            compute_degree!
          exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by omega)
        have hq' : q = X ^ 2 + (C (W.a₁ * x + W.a₃) * X -
            C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by ring
        rw [hq', Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
      have hsub : ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y) ⊆
          q.roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_monic.ne_zero, Polynomial.IsRoot.def]
        have heq := (Finset.mem_filter.mp hy).2
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        simp only [q, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
        linear_combination heq
      calc
        ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y).card
            ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ = 2 := hq_deg
    have hS_le : S.card ≤ 2 * Fintype.card κ + 1 := by
      calc
        S.card ≤ U.card + 1 := Finset.card_insert_le none U
        _ ≤ (∑ x : κ, (((Finset.univ : Finset κ).filter fun y =>
              W.toAffine.Equation x y).image fun y => some (x, y)).card) + 1 := by
            gcongr; exact Finset.card_biUnion_le
        _ ≤ (∑ _x : κ, 2) + 1 := by
            gcongr with x _
            exact Finset.card_image_le.trans (hfiber x)
        _ = 2 * Fintype.card κ + 1 := by
            simp [Finset.sum_const]; ring
    exact hcard_le.trans hS_le

private lemma trivial_ap_bound {κ : Type*} [Field κ] [Fintype κ] (W : WeierstrassCurve κ) :
    |(((Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) : ℝ)| ≤
      (Fintype.card κ : ℝ) := by
  obtain ⟨h1, h2⟩ := card_point_bounds W
  rw [abs_le]
  constructor <;> push_cast <;> linarith [show (1 : ℝ) ≤ (Nat.card W.toAffine.Point : ℝ) by exact_mod_cast h1,
    show (Nat.card W.toAffine.Point : ℝ) ≤ 2 * (Fintype.card κ : ℝ) + 1 by exact_mod_cast h2]

/- Stepanov's polynomial method over prime fields `𝔽_p` (`p ≥ 10000`) -/

private lemma charP_of_card_prime {κ : Type*} [Field κ] [Fintype κ] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card κ = p) : CharP κ p := by
  have hchar : ringChar κ = p := by
    have hdvd : ringChar κ ∣ p := by
      rw [← CharP.cast_eq_zero_iff κ (ringChar κ) p]
      have h : Fintype.card κ • (1 : κ) = 0 := card_nsmul_eq_zero
      rwa [hcard, nsmul_eq_mul, mul_one] at h
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hEq
    · exact absurd h1 (CharP.ringChar_ne_one)
    · exact hEq
  rw [← hchar]
  exact ringChar.charP κ

private lemma iterate_derivative_X_pow_sub_X_pow {κ : Type*} [Field κ] {p : ℕ}
    [CharP κ p] (j t : ℕ) :
    derivative^[t] ((X ^ p - X : κ[X]) ^ j) =
      if t ≤ j then
        C ((-1 : κ) ^ t * (Nat.descFactorial j t : κ)) * (X ^ p - X : κ[X]) ^ (j - t)
      else 0 := by
  have hderiv : derivative (X ^ p - X : κ[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X]
    simp [CharP.cast_eq_zero]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2
    · have hjt : 1 ≤ j - t := by omega
      rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, hderiv]
      have hsub : j - t - 1 = j - (t + 1) := by omega
      rw [hsub]
      have hdesc : Nat.descFactorial j (t + 1) = (j - t) * Nat.descFactorial j t := by
        rw [Nat.descFactorial_succ]
      rw [hdesc]
      simp only [Nat.cast_mul, pow_succ, map_mul, map_neg, map_one, map_pow, map_natCast]
      ring
    · have htj : j - t = 0 := by omega
      rw [htj, pow_zero, mul_one, derivative_C]
    · omega
    · simp

private noncomputable def stepanovOpP {κ : Type*} [Field κ] (g : κ[X]) : ℕ → κ[X] →ₗ[κ] κ[X]
  | 0 => LinearMap.id
  | r + 1 =>
    { toFun := fun P => g * (stepanovOpP g r P).derivative - (r : κ) • (g.derivative * stepanovOpP g r P)
      map_add' := fun P₁ P₂ => by simp [mul_add, smul_add]; ring
      map_smul' := fun c P => by
        simp only [map_smul, RingHom.id_apply, mul_smul_comm, smul_sub]
        rw [smul_comm (r : κ) c] }

private noncomputable def stepanovOpQ {κ : Type*} [Field κ] (g : κ[X]) (k : ℕ) :
    ℕ → κ[X] →ₗ[κ] κ[X]
  | 0 => LinearMap.id
  | r + 1 =>
    { toFun := fun Q =>
        g * (stepanovOpQ g k r Q).derivative +
          (((k : κ) - (r : κ)) • (g.derivative * stepanovOpQ g k r Q))
      map_add' := fun Q₁ Q₂ => by simp [mul_add, smul_add]; ring
      map_smul' := fun c Q => by
        simp only [map_smul, RingHom.id_apply, mul_smul_comm, smul_add]
        rw [smul_comm ((k : κ) - (r : κ)) c] }

private lemma coeff_mul_eq_zero_of_bounds {κ : Type*} [Field κ] {u v : κ[X]} {du dv : ℕ}
    (hu : ∀ i > du, u.coeff i = 0) (hv : ∀ j ≥ dv, v.coeff j = 0)
    (m : ℕ) (hm : du + dv ≤ m) : (u * v).coeff m = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : du < x.1
  · rw [hu x.1 h1, zero_mul]
  · have h2 : dv ≤ x.2 := by omega
    rw [hv x.2 h2, mul_zero]

private lemma stepanovOpP_natDegree_lt {κ : Type*} [Field κ] {g P : κ[X]} {D : ℕ}
    (hg : g.natDegree ≤ 3) (hP : ∀ c ≥ D, P.coeff c = 0) (r : ℕ) :
    ∀ c ≥ D + 2 * r, (stepanovOpP g r P).coeff c = 0 := by
  induction r with
  | zero => simpa [stepanovOpP] using hP
  | succ r ih =>
    intro c hc
    change (g * (stepanovOpP g r P).derivative -
      (r : κ) • (g.derivative * stepanovOpP g r P)).coeff c = 0
    have hg_zero : ∀ i > 3, g.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hi)
    have hgd_zero : ∀ i > 2, g.derivative.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ((Polynomial.natDegree_derivative_le g).trans (by omega)) hi)
    have hderiv_zero : ∀ j ≥ D + 2 * r - 1, (stepanovOpP g r P).derivative.coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_derivative, ih (j + 1) (by omega), zero_mul]
    have hterm1 : (g * (stepanovOpP g r P).derivative).coeff c = 0 := by
      by_cases hDr : D + 2 * r = 0
      · have hzero : stepanovOpP g r P = 0 := by ext d; exact ih d (by omega)
        simp [hzero]
      · exact coeff_mul_eq_zero_of_bounds hg_zero hderiv_zero c (by omega)
    have hterm2 : (g.derivative * stepanovOpP g r P).coeff c = 0 :=
      coeff_mul_eq_zero_of_bounds hgd_zero ih c (by omega)
    simp [hterm1, hterm2]

private lemma stepanovOpQ_natDegree_lt {κ : Type*} [Field κ] {g Q : κ[X]} {k D : ℕ}
    (hg : g.natDegree ≤ 3) (hQ : ∀ c ≥ D, Q.coeff c = 0) (r : ℕ) :
    ∀ c ≥ D + 2 * r, (stepanovOpQ g k r Q).coeff c = 0 := by
  induction r with
  | zero => simpa [stepanovOpQ] using hQ
  | succ r ih =>
    intro c hc
    change (g * (stepanovOpQ g k r Q).derivative +
      (((k : κ) - (r : κ)) • (g.derivative * stepanovOpQ g k r Q))).coeff c = 0
    have hg_zero : ∀ i > 3, g.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hi)
    have hgd_zero : ∀ i > 2, g.derivative.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ((Polynomial.natDegree_derivative_le g).trans (by omega)) hi)
    have hderiv_zero : ∀ j ≥ D + 2 * r - 1, (stepanovOpQ g k r Q).derivative.coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_derivative, ih (j + 1) (by omega), zero_mul]
    have hterm1 : (g * (stepanovOpQ g k r Q).derivative).coeff c = 0 := by
      by_cases hDr : D + 2 * r = 0
      · have hzero : stepanovOpQ g k r Q = 0 := by ext d; exact ih d (by omega)
        simp [hzero]
      · exact coeff_mul_eq_zero_of_bounds hg_zero hderiv_zero c (by omega)
    have hterm2 : (g.derivative * stepanovOpQ g k r Q).coeff c = 0 :=
      coeff_mul_eq_zero_of_bounds hgd_zero ih c (by omega)
    simp [hterm1, hterm2]

private lemma stepanov_deriv_identity {κ : Type*} [Field κ] (g : κ[X]) {k : ℕ} (hk : 1 ≤ k)
    (P Q : κ[X]) (r : ℕ) :
    g ^ r * derivative^[r] (P + Q * g ^ k) =
      stepanovOpP g r P + stepanovOpQ g k r Q * g ^ k := by
  induction r with
  | zero => simp [stepanovOpP, stepanovOpQ]
  | succ r ih =>
    have hgk : g * (g ^ k).derivative = (k : κ) • (g.derivative * g ^ k) := by
      rw [derivative_pow]
      have hk1 : k - 1 + 1 = k := by omega
      calc
        g * ((k : κ[X]) * g ^ (k - 1) * g.derivative)
            = (k : κ[X]) * (g.derivative * (g ^ (k - 1) * g)) := by ring
        _ = (k : κ[X]) * (g.derivative * g ^ k) := by rw [← pow_succ, hk1]
        _ = (k : κ) • (g.derivative * g ^ k) := by rw [← C_eq_natCast, smul_eq_C_mul]
    have hd := congrArg derivative ih
    rw [derivative_mul, derivative_add, derivative_mul] at hd
    have hmul := congrArg (fun z => g * z) hd
    rw [Function.iterate_succ_apply']
    have hgr_deriv : g * (g ^ r).derivative = (r : κ) • (g.derivative * g ^ r) := by
      cases r with
      | zero => simp
      | succ r' =>
        rw [derivative_pow]
        simp only [Nat.add_sub_cancel, smul_eq_C_mul, pow_succ]
        ring
    have hlhs :
        g * ((g ^ r).derivative * derivative^[r] (P + Q * g ^ k) +
          g ^ r * (derivative^[r] (P + Q * g ^ k)).derivative) =
        (r : κ) • (g.derivative * (g ^ r * derivative^[r] (P + Q * g ^ k))) +
          g ^ (r + 1) * (derivative^[r] (P + Q * g ^ k)).derivative := by
      calc
        g * ((g ^ r).derivative * derivative^[r] (P + Q * g ^ k) +
            g ^ r * (derivative^[r] (P + Q * g ^ k)).derivative)
            = (g * (g ^ r).derivative) * derivative^[r] (P + Q * g ^ k) +
              (g * g ^ r) * (derivative^[r] (P + Q * g ^ k)).derivative := by ring
        _ = ((r : κ) • (g.derivative * g ^ r)) * derivative^[r] (P + Q * g ^ k) +
              g ^ (r + 1) * (derivative^[r] (P + Q * g ^ k)).derivative := by
              rw [hgr_deriv, ← pow_succ']
        _ = (r : κ) • (g.derivative * (g ^ r * derivative^[r] (P + Q * g ^ k))) +
              g ^ (r + 1) * (derivative^[r] (P + Q * g ^ k)).derivative := by
              simp only [smul_eq_C_mul]; ring
    rw [hlhs, ih] at hmul
    have hrhs :
        g * ((stepanovOpP g r P).derivative +
          ((stepanovOpQ g k r Q).derivative * g ^ k + stepanovOpQ g k r Q * (g ^ k).derivative)) =
        g * (stepanovOpP g r P).derivative + g * (stepanovOpQ g k r Q).derivative * g ^ k +
          (k : κ) • (g.derivative * stepanovOpQ g k r Q) * g ^ k := by
      have h1 : g * (stepanovOpQ g k r Q * (g ^ k).derivative) =
          stepanovOpQ g k r Q * (g * (g ^ k).derivative) := by ring
      rw [mul_add, mul_add, h1, hgk]
      simp only [smul_eq_C_mul]
      ring
    rw [hrhs] at hmul
    change g ^ (r + 1) * (derivative^[r] (P + Q * g ^ k)).derivative =
      (g * (stepanovOpP g r P).derivative - (r : κ) • (g.derivative * stepanovOpP g r P)) +
      (g * (stepanovOpQ g k r Q).derivative +
        ((k : κ) - (r : κ)) • (g.derivative * stepanovOpQ g k r Q)) * g ^ k
    simp only [smul_eq_C_mul, map_sub] at hmul ⊢
    linear_combination hmul

private lemma stepanov_deg_disjoint_same {p D j₁ j₂ d : ℕ} (hDp : D ≤ p)
    (h1 : j₁ * p ≤ d ∧ d < j₁ * p + D) (h2 : j₂ * p ≤ d ∧ d < j₂ * p + D) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (j₁ + 1) * p ≤ j₂ * p := Nat.mul_le_mul_right p hlt
    nlinarith
  · have : (j₂ + 1) * p ≤ j₁ * p := Nat.mul_le_mul_right p hgt
    nlinarith

private lemma stepanov_deg_disjoint_mixed {p k D j₁ j₂ d : ℕ}
    (h3k : 2 * (3 * k) = 3 * p - 3) (h2D : 2 * D + 3 < p)
    (h1 : j₁ * p ≤ d ∧ d < j₁ * p + D)
    (h2 : j₂ * p + 3 * k ≤ d ∧ d < j₂ * p + 3 * k + D) : False := by
  have h6k : 6 * k + 3 = 3 * p := by omega
  by_cases hcmp : j₁ ≤ j₂ + 1
  · have : j₁ * p ≤ (j₂ + 1) * p := Nat.mul_le_mul_right p hcmp
    nlinarith
  · have : (j₂ + 2) * p ≤ j₁ * p := Nat.mul_le_mul_right p (by omega)
    nlinarith

private lemma stepanov_exists_polys {κ : Type*} [Field κ] (g : κ[X]) (hg_deg : g.natDegree ≤ 3)
    (k L m D : ℕ) (h2L : 2 * L = m + 1) (hD : D = 2 * m ^ 2) (hm_pos : 1 ≤ m) :
    ∃ (A B : Fin L → κ[X]),
      ((∃ j : Fin L, A j ≠ 0) ∨ (∃ j : Fin L, B j ≠ 0)) ∧
      (∀ j c, D ≤ c → (A j).coeff c = 0) ∧
      (∀ j c, D ≤ c → (B j).coeff c = 0) ∧
      (∀ r : Fin m,
        (∑ j : Fin L, if j.val ≤ r.val then
          ((Nat.choose r.val j.val : κ) * (-1 : κ) ^ j.val * (j.val.factorial : κ)) •
            (g ^ j.val * (stepanovOpP g (r.val - j.val) (A j) +
              stepanovOpQ g k (r.val - j.val) (B j)))
        else 0) = 0) := by
  classical
  let Dom := (Fin L → Fin D → κ) × (Fin L → Fin D → κ)
  let polyA : Dom →ₗ[κ] Fin L → κ[X] :=
    { toFun := fun uv j => ∑ i : Fin D, C (uv.1 j i) * X ^ i.val
      map_add' := fun uv₁ uv₂ => by
        funext j
        change ∑ i : Fin D, C (uv₁.1 j i + uv₂.1 j i) * X ^ i.val =
          (∑ i : Fin D, C (uv₁.1 j i) * X ^ i.val) + ∑ i : Fin D, C (uv₂.1 j i) * X ^ i.val
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c uv => by
        funext j
        change ∑ i : Fin D, C (c * uv.1 j i) * X ^ i.val =
          c • ∑ i : Fin D, C (uv.1 j i) * X ^ i.val
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, smul_eq_C_mul, mul_assoc] }
  let polyB : Dom →ₗ[κ] Fin L → κ[X] :=
    { toFun := fun uv j => ∑ i : Fin D, C (uv.2 j i) * X ^ i.val
      map_add' := fun uv₁ uv₂ => by
        funext j
        change ∑ i : Fin D, C (uv₁.2 j i + uv₂.2 j i) * X ^ i.val =
          (∑ i : Fin D, C (uv₁.2 j i) * X ^ i.val) + ∑ i : Fin D, C (uv₂.2 j i) * X ^ i.val
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c uv => by
        funext j
        change ∑ i : Fin D, C (c * uv.2 j i) * X ^ i.val =
          c • ∑ i : Fin D, C (uv.2 j i) * X ^ i.val
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, smul_eq_C_mul, mul_assoc] }
  let Hpoly (r : Fin m) : Dom →ₗ[κ] κ[X] :=
    ∑ j : Fin L,
      if j.val ≤ r.val then
        let coeff_rj : κ :=
          (Nat.choose r.val j.val : κ) * (-1 : κ) ^ j.val * (j.val.factorial : κ)
        { toFun := fun uv =>
            coeff_rj • (g ^ j.val *
              (stepanovOpP g (r.val - j.val) (polyA uv j) +
                stepanovOpQ g k (r.val - j.val) (polyB uv j)))
          map_add' := fun uv₁ uv₂ => by
            simp only [map_add, Pi.add_apply, mul_add, smul_add]
            abel
          map_smul' := fun c uv => by
            simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
            rw [← smul_add, mul_smul_comm, smul_comm coeff_rj c] }
      else 0
  let T : Dom →ₗ[κ] ((r : Fin m) → Fin (D + 3 * r.val) → κ) :=
    { toFun := fun uv r c => (Hpoly r uv).coeff c.val
      map_add' := fun uv₁ uv₂ => by funext r c; simp [map_add]
      map_smul' := fun a uv => by
        funext r c
        change (Hpoly r (a • uv)).coeff c.val = a * (Hpoly r uv).coeff c.val
        rw [map_smul, Polynomial.coeff_smul, smul_eq_mul] }
  have hfin_dom : Module.finrank κ Dom = 2 * L * D := by
    simp [Dom, Module.finrank_prod, Module.finrank_pi_fintype]
    ring
  have hfin_cod : Module.finrank κ ((r : Fin m) → Fin (D + 3 * r.val) → κ) =
      ∑ r : Fin m, (D + 3 * r.val) := by
    simp [Module.finrank_pi_fintype]
  have hfin_lt : Module.finrank κ ((r : Fin m) → Fin (D + 3 * r.val) → κ) <
      Module.finrank κ Dom := by
    rw [hfin_dom, hfin_cod]
    have hsum_exact : 2 * (∑ r : Fin m, (D + 3 * r.val)) ≤ 2 * m * D + 3 * m ^ 2 := by
      have htri : 2 * (∑ r : Fin m, r.val) ≤ m ^ 2 := by
        have htr : ∑ r : Fin m, r.val = ∑ i ∈ Finset.range m, i :=
          Fin.sum_univ_eq_sum_range (fun i => i) m
        rw [htr]
        clear * -
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add]
          nlinarith
      calc
        2 * (∑ r : Fin m, (D + 3 * r.val))
            = 2 * (∑ _r : Fin m, D) + 3 * (2 * ∑ r : Fin m, r.val) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ ≤ 2 * (m * D) + 3 * m ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              linarith
        _ = 2 * m * D + 3 * m ^ 2 := by ring
    rw [hD] at hsum_exact
    rw [h2L, hD]
    nlinarith
  have hex_ker : ∃ uv : Dom, uv ≠ 0 ∧ T uv = 0 := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro uv huv
      by_contra hne
      exact hall uv hne huv
    exact not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfin_lt
  obtain ⟨uv, huv_ne, hTuv⟩ := hex_ker
  have hA_deg : ∀ j c, D ≤ c → (polyA uv j).coeff c = 0 := by
    intro j c hc
    simp only [polyA, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hB_deg : ∀ j c, D ≤ c → (polyB uv j).coeff c = 0 := by
    intro j c hc
    simp only [polyB, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hne_AB : (∃ j : Fin L, polyA uv j ≠ 0) ∨ (∃ j : Fin L, polyB uv j ≠ 0) := by
    have hcoeff_A : ∀ (j : Fin L) (i : Fin D), (polyA uv j).coeff i.val = uv.1 j i := by
      intro j i
      simp only [polyA, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ i) h
    have hcoeff_B : ∀ (j : Fin L) (i : Fin D), (polyB uv j).coeff i.val = uv.2 j i := by
      intro j i
      simp only [polyB, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ i) h
    by_contra hall
    push Not at hall
    apply huv_ne
    apply Prod.ext <;> funext j i
    · rw [← hcoeff_A j i, hall.1 j, Polynomial.coeff_zero]; rfl
    · rw [← hcoeff_B j i, hall.2 j, Polynomial.coeff_zero]; rfl
  refine ⟨polyA uv, polyB uv, hne_AB, hA_deg, hB_deg, fun r => ?_⟩
  have hH_eq : Hpoly r uv =
      ∑ j : Fin L, if j.val ≤ r.val then
        ((Nat.choose r.val j.val : κ) * (-1 : κ) ^ j.val * (j.val.factorial : κ)) •
          (g ^ j.val * (stepanovOpP g (r.val - j.val) (polyA uv j) +
            stepanovOpQ g k (r.val - j.val) (polyB uv j)))
      else 0 := by
    simp only [Hpoly, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [← hH_eq]
  ext c
  by_cases hc : c < D + 3 * r.val
  · exact congrFun (congrFun hTuv r) ⟨c, hc⟩
  · rw [hH_eq, Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [Polynomial.coeff_smul, smul_eq_mul]
      suffices h0 : (g ^ j.val *
          (stepanovOpP g (r.val - j.val) (polyA uv j) +
            stepanovOpQ g k (r.val - j.val) (polyB uv j))).coeff c = 0 by
        rw [h0, mul_zero]
      refine coeff_mul_eq_zero_of_bounds (du := 3 * j.val) (dv := D + 2 * (r.val - j.val)) ?_ ?_ c (by omega)
      · intro i hi
        have hgj : (g ^ j.val).natDegree ≤ 3 * j.val :=
          (Polynomial.natDegree_pow_le).trans (by nlinarith)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hgj hi)
      · intro d hd
        rw [Polynomial.coeff_add,
          stepanovOpP_natDegree_lt hg_deg (hA_deg j) (r.val - j.val) d hd,
          stepanovOpQ_natDegree_lt hg_deg (hB_deg j) (r.val - j.val) d hd, add_zero]
    · simp

private lemma stepanov_final_arith {p L m k D s : ℕ}
    (hp_big : 10000 ≤ p) (hL_ge : 10 ≤ L) (hL4_le : L ^ 4 ≤ p) (hp_lt_2L4 : p < (2 * L) ^ 4)
    (hm_eq_nat : m = 2 * L - 1) (hD_eq_nat : D = 2 * m ^ 2) (hk2 : 2 * k = p - 1)
    (hmain_nat : m * s ≤ (L - 1) * p + 3 * k + D) :
    (s : ℝ) ≤ (p : ℝ) / 2 + 7 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have hm_pos : 1 ≤ m := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hL_le_p14 : (L : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((L : ℝ) ^ (4 : ℕ)) ≤ (p : ℝ) := by exact_mod_cast hL4_le
    calc
      (L : ℝ) = ((L : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
        norm_num
      _ ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hp14_le_2L : (p : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (L : ℝ) := by
    have h1 : (p : ℝ) ≤ (2 * (L : ℝ)) ^ (4 : ℕ) := by
      have : p ≤ (2 * L) ^ 4 := le_of_lt hp_lt_2L4
      exact_mod_cast this
    calc
      (p : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 * (L : ℝ)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (le_of_lt hp_posR) h1 (by norm_num)
      _ = 2 * (L : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  have hp34_eq : (p : ℝ) = (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hp_posR]; norm_num
  have hp14_le_p34 : (p : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega)) (by norm_num)
  have hmain_R : (m : ℝ) * (s : ℝ) ≤
      ((L : ℝ) - 1) * (p : ℝ) + 3 * ((p : ℝ) / 2) + 2 * (m : ℝ) ^ 2 := by
    have hnatR : (m : ℝ) * (s : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (p : ℝ) + 3 * (k : ℝ) + (D : ℝ) := by
      exact_mod_cast hmain_nat
    have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hkR : (k : ℝ) ≤ (p : ℝ) / 2 := by
      have : 2 * k ≤ p := by omega
      have : (2 : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hDR : (D : ℝ) = 2 * (m : ℝ) ^ 2 := by rw [hD_eq_nat]; push_cast; ring
    rw [hL1, hDR] at hnatR
    linarith
  have hm_eq : (m : ℝ) = 2 * (L : ℝ) - 1 := by
    rw [hm_eq_nat, Nat.cast_sub (by omega)]; push_cast; ring
  have hm_ge_L : (L : ℝ) ≤ (m : ℝ) := by
    have : L ≤ m := by omega
    exact_mod_cast this
  have hm_le_2L : (m : ℝ) ≤ 2 * (L : ℝ) := by linarith
  have hstep1 : ((L : ℝ) - 1) * (p : ℝ) ≤ (m : ℝ) * ((p : ℝ) / 2) := by
    have : 2 * ((L : ℝ) - 1) ≤ (m : ℝ) := by linarith
    nlinarith
  have hstep2 : 3 * ((p : ℝ) / 2) ≤ (m : ℝ) * (3 * (p : ℝ) ^ ((3 : ℝ) / 4)) := by
    have h1 : (p : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (m : ℝ) := by linarith
    have h2 : (p : ℝ) ≤ (2 * (m : ℝ)) * (p : ℝ) ^ ((3 : ℝ) / 4) :=
      calc
        (p : ℝ) = (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := hp34_eq
        _ ≤ (2 * (m : ℝ)) * (p : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_posR.le ((3 : ℝ) / 4))
    linarith
  have hstep3 : 2 * (m : ℝ) ^ 2 ≤ (m : ℝ) * (4 * (p : ℝ) ^ ((3 : ℝ) / 4)) := by
    have h1 : 2 * (m : ℝ) ≤ 4 * (p : ℝ) ^ ((3 : ℝ) / 4) := by linarith
    nlinarith
  have hcomb : (m : ℝ) * (s : ℝ) ≤
      (m : ℝ) * ((p : ℝ) / 2 + 7 * (p : ℝ) ^ ((3 : ℝ) / 4)) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hm_posR

private lemma stepanov_cubic_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card κ = p) (hp_big : 10000 ≤ p)
    (g : κ[X]) (hg_deg : g.natDegree = 3) :
    ((Finset.univ.filter fun x : κ => (g.eval x) ^ ((p - 1) / 2) = 1).card : ℝ) ≤
      (p : ℝ) / 2 + 7 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have : CharP κ p := charP_of_card_prime hp hcard
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  set k := (p - 1) / 2
  have hk2 : 2 * k = p - 1 := by omega
  have h3k : 2 * (3 * k) = 3 * p - 3 := by omega
  have hk_pos : 1 ≤ k := by omega
  set L := Nat.sqrt (Nat.sqrt p)
  have hL_ge : 10 ≤ L := by
    have h1 : 100 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hL4_le : L ^ 4 ≤ p := by
    have h1 : L ^ 2 ≤ Nat.sqrt p := by simpa [sq] using Nat.sqrt_le (Nat.sqrt p)
    have h2 : (Nat.sqrt p) ^ 2 ≤ p := by simpa [sq] using Nat.sqrt_le p
    calc
      L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ p := h2
  have hp_lt_2L4 : p < (2 * L) ^ 4 := by
    have h1 : Nat.sqrt p < (L + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt p)
    have h2 : p < (Nat.sqrt p + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt p
    have h3 : Nat.sqrt p + 1 ≤ (L + 1) ^ 2 := by omega
    have h4 : L + 1 ≤ 2 * L := by omega
    calc
      p < (Nat.sqrt p + 1) ^ 2 := h2
      _ ≤ ((L + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (L + 1) ^ 4 := by ring
      _ ≤ (2 * L) ^ 4 := Nat.pow_le_pow_left h4 4
  set m := 2 * L - 1
  set D := 2 * m ^ 2
  have hm_pos : 1 ≤ m := by omega
  have hL2_le_L4 : 100 * L ^ 2 ≤ L ^ 4 := by
    have h1 : 100 ≤ L ^ 2 := by nlinarith
    have h2 : 100 * L ^ 2 ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) h1
    linarith [show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have hm_lt_p : m < p := by
    have h1 : m ≤ 2 * L := by omega
    have h2 : 2 * L ≤ 100 * L ^ 2 := by nlinarith
    omega
  have h2D_lt : 2 * D + 3 < p := by
    have h1 : m ≤ 2 * L := by omega
    have h2 : D ≤ 8 * L ^ 2 := by dsimp only [D]; nlinarith
    nlinarith
  obtain ⟨A, B, hne_AB, hA_deg, hB_deg, hH_zero⟩ :=
    stepanov_exists_polys g (le_of_eq hg_deg) k L m D (by omega) rfl hm_pos
  -- Construct Φ
  let term : Fin L ⊕ Fin L → κ[X] := fun t =>
    match t with
    | Sum.inl j => A j * (X ^ p - X) ^ j.val
    | Sum.inr j => B j * g ^ k * (X ^ p - X) ^ j.val
  let Φ : κ[X] := ∑ t : Fin L ⊕ Fin L, term t
  have hXp_monic : (X ^ p - X : κ[X]).Monic := by
    have hlt : (X : κ[X]).degree < (X ^ p : κ[X]).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast (show 1 < p by omega)
    exact (Polynomial.monic_X_pow p).sub_of_left hlt
  have hXp_deg : (X ^ p - X : κ[X]).natDegree = p := by
    have hlt : (X : κ[X]).natDegree < (X ^ p : κ[X]).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hXp_pow_ne : ∀ j : ℕ, ((X ^ p - X : κ[X]) ^ j) ≠ 0 :=
    fun j => (hXp_monic.pow j).ne_zero
  have hXp_pow_deg : ∀ j : ℕ, ((X ^ p - X : κ[X]) ^ j).natDegree = j * p := by
    intro j
    rw [hXp_monic.natDegree_pow, hXp_deg]
  have hg_ne : g ≠ 0 := by intro h; simp [h] at hg_deg
  have hgk_ne : g ^ k ≠ 0 := pow_ne_zero k hg_ne
  have hgk_deg : (g ^ k).natDegree = 3 * k := by
    rw [Polynomial.natDegree_pow, hg_deg]; ring
  have hterm_deg_inl : ∀ j : Fin L, A j ≠ 0 →
      j.val * p ≤ (term (Sum.inl j)).natDegree ∧
      (term (Sum.inl j)).natDegree < j.val * p + D := by
    intro j hne
    have hnd : (term (Sum.inl j)).natDegree = (A j).natDegree + j.val * p := by
      dsimp only [term]
      rw [Polynomial.natDegree_mul hne (hXp_pow_ne j.val), hXp_pow_deg]
    have hltD : (A j).natDegree < D := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hA_deg j _ hge)
    omega
  have hterm_deg_inr : ∀ j : Fin L, B j ≠ 0 →
      j.val * p + 3 * k ≤ (term (Sum.inr j)).natDegree ∧
      (term (Sum.inr j)).natDegree < j.val * p + 3 * k + D := by
    intro j hne
    have hbg_ne : B j * g ^ k ≠ 0 := mul_ne_zero hne hgk_ne
    have hnd : (term (Sum.inr j)).natDegree = (B j).natDegree + 3 * k + j.val * p := by
      dsimp only [term]
      rw [Polynomial.natDegree_mul hbg_ne (hXp_pow_ne j.val),
        Polynomial.natDegree_mul hne hgk_ne, hgk_deg, hXp_pow_deg]
    have hltD : (B j).natDegree < D := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hB_deg j _ hge)
    omega
  have hdeg_inj : ∀ t₁ t₂ : Fin L ⊕ Fin L, term t₁ ≠ 0 → term t₂ ≠ 0 →
      (term t₁).natDegree = (term t₂).natDegree → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    cases t₁ with
    | inl j₁ =>
      have hA1 : A j₁ ≠ 0 := fun h => h1 (by simp [term, h])
      have hi1 := hterm_deg_inl j₁ hA1
      cases t₂ with
      | inl j₂ =>
        have hA2 : A j₂ ≠ 0 := fun h => h2 (by simp [term, h])
        have hi2 := hterm_deg_inl j₂ hA2
        rw [← heq] at hi2
        exact congrArg Sum.inl (Fin.ext (stepanov_deg_disjoint_same (by omega) hi1 hi2))
      | inr j₂ =>
        have hB2 : B j₂ ≠ 0 := fun h => h2 (by simp [term, h])
        have hi2 := hterm_deg_inr j₂ hB2
        rw [← heq] at hi2
        exact absurd hi1 (fun h => stepanov_deg_disjoint_mixed h3k h2D_lt h hi2)
    | inr j₁ =>
      have hB1 : B j₁ ≠ 0 := fun h => h1 (by simp [term, h])
      have hi1 := hterm_deg_inr j₁ hB1
      cases t₂ with
      | inl j₂ =>
        have hA2 : A j₂ ≠ 0 := fun h => h2 (by simp [term, h])
        have hi2 := hterm_deg_inl j₂ hA2
        rw [← heq] at hi2
        exact absurd hi2 (fun h => stepanov_deg_disjoint_mixed h3k h2D_lt h hi1)
      | inr j₂ =>
        have hB2 : B j₂ ≠ 0 := fun h => h2 (by simp [term, h])
        have hi2 := hterm_deg_inr j₂ hB2
        rw [← heq] at hi2
        have h1' : j₁.val * p ≤ (term (Sum.inr j₁)).natDegree - 3 * k ∧
            (term (Sum.inr j₁)).natDegree - 3 * k < j₁.val * p + D := by omega
        have h2' : j₂.val * p ≤ (term (Sum.inr j₁)).natDegree - 3 * k ∧
            (term (Sum.inr j₁)).natDegree - 3 * k < j₂.val * p + D := by omega
        exact congrArg Sum.inr (Fin.ext (stepanov_deg_disjoint_same (by omega) h1' h2'))
  have hex_term_ne : ∃ t : Fin L ⊕ Fin L, term t ≠ 0 := by
    rcases hne_AB with ⟨j, hA⟩ | ⟨j, hB⟩
    · exact ⟨Sum.inl j, mul_ne_zero hA (hXp_pow_ne j.val)⟩
    · exact ⟨Sum.inr j, mul_ne_zero (mul_ne_zero hB hgk_ne) (hXp_pow_ne j.val)⟩
  have hΦ_ne : Φ ≠ 0 := by
    let NZ := (Finset.univ : Finset (Fin L ⊕ Fin L)).filter fun t => term t ≠ 0
    have hNZ : NZ.Nonempty := by
      obtain ⟨t, ht⟩ := hex_term_ne
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    obtain ⟨tmax, htmax_mem, htmax_ge⟩ :=
      Finset.exists_max_image NZ (fun t => (term t).natDegree) hNZ
    have htmax_ne : term tmax ≠ 0 := (Finset.mem_filter.mp htmax_mem).2
    intro hΦ0
    have hcoeff := congrArg (fun P : κ[X] => P.coeff (term tmax).natDegree) hΦ0
    simp only [Φ, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single tmax] at hcoeff
    · exact Polynomial.leadingCoeff_ne_zero.mpr htmax_ne hcoeff
    · intro t _ hne
      by_cases ht0 : term t = 0
      · simp [ht0]
      · have hle := htmax_ge t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩)
        have hneq : (term t).natDegree ≠ (term tmax).natDegree := fun he =>
          hne (hdeg_inj t tmax ht0 htmax_ne he)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hle hneq)
    · intro h; exact absurd (Finset.mem_univ tmax) h
  have hΦ_deg : Φ.natDegree ≤ (L - 1) * p + 3 * k + D := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun t _ => ?_⟩
    cases t with
    | inl j =>
      by_cases hA : A j = 0
      · simp [term, hA]
      · have hnd := (hterm_deg_inl j hA).2
        have hjlt := j.isLt
        have hjp : j.val * p ≤ (L - 1) * p := Nat.mul_le_mul_right p (by omega)
        change (term (Sum.inl j)).natDegree ≤ (L - 1) * p + 3 * k + D
        omega
    | inr j =>
      by_cases hB : B j = 0
      · simp [term, hB]
      · have hnd := (hterm_deg_inr j hB).2
        have hjlt := j.isLt
        have hjp : j.val * p ≤ (L - 1) * p := Nat.mul_le_mul_right p (by omega)
        change (term (Sum.inr j)).natDegree ≤ (L - 1) * p + 3 * k + D
        omega
  have hΦ_eq : Φ = ∑ j : Fin L, (A j + B j * g ^ k) * (X ^ p - X) ^ j.val := by
    dsimp only [Φ]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    ring
  let Splus : Finset κ := Finset.univ.filter fun x : κ => (g.eval x) ^ k = 1
  have hmult : ∀ x ∈ Splus, m ≤ Φ.rootMultiplicity x := by
    intro x hx
    have hgxk : (g.eval x) ^ k = 1 := (Finset.mem_filter.mp hx).2
    have hgx_ne : g.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hgxk
      exact zero_ne_one hgxk
    have hxp : x ^ p - x = 0 := by
      have hcard' : x ^ p = x := by
        rw [← hcard]
        exact FiniteField.pow_card x
      exact sub_eq_zero.mpr hcard'
    have hderiv_zero : ∀ r : ℕ, r ≤ m - 1 → (derivative^[r] Φ).IsRoot x := by
      intro r hr
      have hr_lt : r < m := by omega
      rw [Polynomial.IsRoot.def]
      suffices hmul0 : (g.eval x) ^ r * (derivative^[r] Φ).eval x = 0 by
        exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero r hgx_ne)
      have hH := congrArg (Polynomial.eval x) (hH_zero ⟨r, hr_lt⟩)
      rw [Polynomial.eval_zero] at hH
      rw [← hH]
      have hΦ_deriv : derivative^[r] Φ =
          ∑ j : Fin L, derivative^[r] ((A j + B j * g ^ k) * (X ^ p - X) ^ j.val) := by
        rw [hΦ_eq]
        clear hH hr hr_lt
        induction r with
        | zero => simp
        | succ r' ih' =>
          rw [Function.iterate_succ_apply', ih', map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Function.iterate_succ_apply']
      rw [hΦ_deriv, Polynomial.eval_finsetSum, Finset.mul_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum, Finset.mul_sum]
      have hterm_eval : ∀ t ∈ Finset.range (r + 1),
          (g.eval x) ^ r *
            ((r.choose t • (derivative^[r - t] (A j + B j * g ^ k) *
              derivative^[t] ((X ^ p - X) ^ j.val))).eval x) =
          if t = j.val then
            (r.choose j.val : κ) * (-1 : κ) ^ j.val * (j.val.factorial : κ) *
              ((g.eval x) ^ j.val *
                ((stepanovOpP g (r - j.val) (A j)).eval x +
                 (stepanovOpQ g k (r - j.val) (B j)).eval x))
          else 0 := by
        intro t ht
        have ht_le : t ≤ r := by have := Finset.mem_range.mp ht; omega
        rw [iterate_derivative_X_pow_sub_X_pow]
        split_ifs with h1 h2 h2
        · rw [h2]
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
            nsmul_eq_mul, eval_mul, eval_natCast, eval_C]
          have hgr : (g.eval x) ^ r = (g.eval x) ^ j.val * (g.eval x) ^ (r - j.val) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hid := congrArg (Polynomial.eval x)
            (stepanov_deriv_identity g hk_pos (A j) (B j) (r - j.val))
          simp only [eval_mul, eval_pow, eval_add, hgxk, mul_one] at hid
          calc
            (g.eval x) ^ r *
                ((r.choose j.val : κ) * ((derivative^[r - j.val] (A j + B j * g ^ k)).eval x *
                  ((-1 : κ) ^ j.val * (j.val.factorial : κ))))
                = (r.choose j.val : κ) * (-1 : κ) ^ j.val * (j.val.factorial : κ) *
                    ((g.eval x) ^ j.val * ((g.eval x) ^ (r - j.val) *
                      (derivative^[r - j.val] (A j + B j * g ^ k)).eval x)) := by
                  rw [hgr]; ring
            _ = _ := by rw [hid]
        · have hpos : j.val - t ≠ 0 := by omega
          simp [hxp, zero_pow hpos]
        · omega
        · simp
      rw [Finset.sum_congr rfl hterm_eval]
      split_ifs with hjr
      · change j.val ≤ r at hjr
        rw [Finset.sum_eq_single j.val]
        · simp [eval_mul, eval_pow, eval_add]
        · intro t _ hne; exact if_neg hne
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · change ¬ j.val ≤ r at hjr
        rw [Finset.sum_eq_zero]
        · simp
        · intro t ht
          have ht_le : t ≤ r := by have := Finset.mem_range.mp ht; omega
          exact if_neg (by omega)
    have hfac_nzd : ((m - 1).factorial : κ) ∈ nonZeroDivisors κ := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hdvd : p ∣ (m - 1).factorial := (CharP.cast_eq_zero_iff κ p _).mp h0
      have hle : p ≤ m - 1 := (hp.dvd_factorial).mp hdvd
      omega
    have hlt := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
      hΦ_ne hderiv_zero hfac_nzd
    omega
  have hsum_mult : m * Splus.card ≤ Φ.natDegree := by
    have hle1 : m * Splus.card ≤ ∑ x ∈ Splus, Φ.rootMultiplicity x := by
      calc
        m * Splus.card = ∑ _x ∈ Splus, m := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ x ∈ Splus, Φ.rootMultiplicity x := Finset.sum_le_sum fun x hx => hmult x hx
    have hle2 : ∑ x ∈ Splus, Φ.rootMultiplicity x ≤ Φ.roots.card := by
      have hcnt : ∑ x ∈ Splus, Φ.roots.count x ≤ Φ.roots.card := by
        have hsub : Φ.roots.filter (· ∈ Splus) ≤ Φ.roots := Multiset.filter_le _ _
        have hcard_f : (Φ.roots.filter (· ∈ Splus)).card = ∑ x ∈ Splus, Φ.roots.count x := by
          clear hsub
          induction Φ.roots using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            by_cases ha : a ∈ Splus
            · rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons, ih,
                ← Finset.add_sum_erase Splus (fun x => Multiset.count x (a ::ₘ s)) ha,
                ← Finset.add_sum_erase Splus (fun x => Multiset.count x s) ha]
              have hsame : ∑ x ∈ Splus.erase a, Multiset.count x (a ::ₘ s) =
                  ∑ x ∈ Splus.erase a, Multiset.count x s := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
                rw [Multiset.count_cons_of_ne hxa]
              rw [hsame, Multiset.count_cons_self]
              omega
            · rw [Multiset.filter_cons_of_neg _ ha, ih]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxa : x ≠ a := fun h => ha (h ▸ hx)
              rw [Multiset.count_cons_of_ne hxa]
        rw [← hcard_f]
        exact Multiset.card_le_card hsub
      simpa [Polynomial.count_roots] using hcnt
    exact (hle1.trans hle2).trans (Polynomial.card_roots' Φ)
  exact stepanov_final_arith hp_big hL_ge hL4_le hp_lt_2L4 rfl rfl hk2 (hsum_mult.trans hΦ_deg)

private lemma stepanov_ap_bound {κ : Type*} [Field κ] [Fintype κ] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card κ = p) (hp_big : 10000 ≤ p)
    (W : WeierstrassCurve κ) :
    |(((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) : ℝ)| ≤
      15 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  classical
  have : CharP κ p := charP_of_card_prime hp hcard
  have h2ne : (2 : κ) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff κ p 2).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h4ne : (4 : κ) ≠ 0 := by
    intro h0
    have h22 : (2 : κ) * 2 = 0 := by linear_combination h0
    exact h2ne (mul_self_eq_zero.mp h22)
  set k := (p - 1) / 2
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hk2 : 2 * k = p - 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  let f : κ[X] :=
    X ^ 3 + C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
      C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)
  have hf_deg : f.natDegree = 3 := by
    have h1 : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2).natDegree ≤ 2 :=
      Polynomial.natDegree_C_mul_X_pow_le _ _
    have h2 : (C (W.a₄ + W.a₁ * W.a₃ / 2) * X).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_X_pow_le (W.a₄ + W.a₁ * W.a₃ / 2) 1
    have h3 : (C (W.a₆ + W.a₃ ^ 2 / 4) : κ[X]).natDegree ≤ 0 := by simp
    have h12 : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h1 (h2.trans (by omega)))
    have h123 : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
        C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h12 (h3.trans (by omega)))
    have hlt : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
        C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)).natDegree <
        (X ^ 3 : κ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      omega
    have hf' : f = X ^ 3 + (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
        C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)) := by ring
    rw [hf', Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hf_ne : f ≠ 0 := by intro h; simp [h] at hf_deg
  have hcomplete : ∀ x y : κ,
      W.toAffine.Equation x y ↔ (y + (W.a₁ * x + W.a₃) / 2) ^ 2 = f.eval x := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have h4eq : (4 : κ) = 2 * 2 := by ring
    have hident : 4 * (y + (W.a₁ * x + W.a₃) / 2) ^ 2 -
        4 * (x ^ 3 + (W.a₂ + W.a₁ ^ 2 / 4) * x ^ 2 +
          (W.a₄ + W.a₁ * W.a₃ / 2) * x + (W.a₆ + W.a₃ ^ 2 / 4)) =
        4 * ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
      field_simp [h2ne, h4ne]
      ring
    constructor <;> intro h
    · apply mul_left_cancel₀ h4ne
      have h0 : 4 * ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
        rw [sub_eq_zero.mpr h, mul_zero]
      linear_combination hident + h0
    · have h0 : 4 * ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
        linear_combination -hident + 4 * h
      have hsub := (mul_eq_zero.mp h0).resolve_left h4ne
      exact sub_eq_zero.mp hsub
  let S0 : Finset κ := Finset.univ.filter fun x => f.eval x = 0
  let Splus : Finset κ := Finset.univ.filter fun x => (f.eval x) ^ k = 1
  let Sminus : Finset κ := Finset.univ.filter fun x => (f.eval x) ^ k = -1
  have hpow_dichot : ∀ a : κ, a ≠ 0 → a ^ k = 1 ∨ a ^ k = -1 := by
    intro a ha
    have h2 : (a ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hk2, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one a ha
    exact sq_eq_one_iff.mp h2
  have hcard_part : S0.card + Splus.card + Sminus.card = p := by
    have hd1 : Disjoint S0 Splus := by
      rw [Finset.disjoint_left]
      intro x hx0 hxp
      have h1 := (Finset.mem_filter.mp hx0).2
      have h2 := (Finset.mem_filter.mp hxp).2
      rw [h1, zero_pow (by omega)] at h2
      exact zero_ne_one h2
    have hd2 : Disjoint (S0 ∪ Splus) Sminus := by
      rw [Finset.disjoint_left]
      intro x hx0p hxm
      have hm := (Finset.mem_filter.mp hxm).2
      rcases Finset.mem_union.mp hx0p with hx0 | hxp
      · have h1 := (Finset.mem_filter.mp hx0).2
        rw [h1, zero_pow (by omega)] at hm
        exact zero_ne_one (neg_eq_zero.mp hm.symm).symm
      · have h2 := (Finset.mem_filter.mp hxp).2
        rw [h2] at hm
        have : (2 : κ) = 0 := by linear_combination hm
        exact h2ne this
    have hunion : S0 ∪ Splus ∪ Sminus = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S0, Splus, Sminus]
      by_cases hx : f.eval x = 0
      · exact Or.inl (Or.inl hx)
      · rcases hpow_dichot (f.eval x) hx with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      hunion, Finset.card_univ, hcard]
  have hex_nonsq : ∃ c : κ, c ≠ 0 ∧ c ^ k = -1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
    refine ⟨(g : κ), g.ne_zero, ?_⟩
    rcases hpow_dichot (g : κ) g.ne_zero with h1 | hm1
    · exfalso
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, hcard]
      have hgk : g ^ k = 1 := Units.ext (by simpa using h1)
      have hdvd := orderOf_dvd_of_pow_eq_one hgk
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact hm1
  have hSplus_le : (Splus.card : ℝ) ≤ (p : ℝ) / 2 + 7 * (p : ℝ) ^ ((3 : ℝ) / 4) :=
    stepanov_cubic_bound hp hcard hp_big f hf_deg
  have hSminus_le : (Sminus.card : ℝ) ≤ (p : ℝ) / 2 + 7 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
    obtain ⟨c, hc0, hck⟩ := hex_nonsq
    have hcf_deg : (C c * f).natDegree = 3 := by
      rw [Polynomial.natDegree_C_mul hc0, hf_deg]
    have hcf_eq : Sminus = Finset.univ.filter fun x : κ => ((C c * f).eval x) ^ k = 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sminus, eval_mul, eval_C,
        mul_pow, hck, neg_one_mul]
      exact ⟨fun h => by rw [h, neg_neg], fun h => by linear_combination -h⟩
    rw [hcf_eq]
    exact stepanov_cubic_bound hp hcard hp_big (C c * f) hcf_deg
  let EqSet : Finset (κ × κ) := Finset.univ.filter fun xy => W.toAffine.Equation xy.1 xy.2
  have hEq_card : EqSet.card = 2 * Splus.card + S0.card := by
    have hsq_iff : ∀ a : κ, a ≠ 0 → ((∃ y : κ, y ^ 2 = a) ↔ a ^ k = 1) := by
      intro a ha
      constructor
      · rintro ⟨y, rfl⟩
        have hy : y ≠ 0 := by intro h; simp [h] at ha
        rw [← pow_mul, hk2, ← hcard]
        exact FiniteField.pow_card_sub_one_eq_one y hy
      · intro hak
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
        let u : κˣ := Units.mk0 a ha
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            Fintype.card_units, hcard]
        have hgk : (g ^ n) ^ k = 1 := by
          rw [hn]; exact Units.ext (by simpa [u] using hak)
        rw [← zpow_natCast, ← zpow_mul] at hgk
        have hdvd : (orderOf g : ℤ) ∣ n * (k : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hgk
        rw [hord, ← hk2] at hdvd
        have heven : (2 : ℤ) ∣ n := by
          obtain ⟨q, hq⟩ := hdvd
          have hk0 : (k : ℤ) ≠ 0 := by omega
          refine ⟨q, ?_⟩
          apply mul_right_cancel₀ hk0
          push_cast at hq
          linarith
        obtain ⟨m, rfl⟩ := heven
        refine ⟨((g ^ m : κˣ) : κ), ?_⟩
        have h2 : (g ^ m) ^ 2 = u := by
          rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm]
          rfl
        simpa [u] using congrArg Units.val h2
    have hfiber : ∀ x : κ,
        ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y).card =
          if x ∈ Splus then 2 else if x ∈ S0 then 1 else 0 := by
      intro x
      have hbi : ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y).card =
          ((Finset.univ : Finset κ).filter fun y' => y' ^ 2 = f.eval x).card := by
        refine Finset.card_bij (fun y _ => y + (W.a₁ * x + W.a₃) / 2) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomplete x y).mp (Finset.mem_filter.mp hy).2⟩
        · intro y₁ _ y₂ _ h; exact add_right_cancel h
        · intro y' hy'
          refine ⟨y' - (W.a₁ * x + W.a₃) / 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
          rw [hcomplete]
          simpa using (Finset.mem_filter.mp hy').2
      rw [hbi]
      by_cases hfx0 : f.eval x = 0
      · have hx0 : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx0⟩
        have hxp : x ∉ Splus := by
          intro hmem
          have h1 := (Finset.mem_filter.mp hmem).2
          rw [hfx0, zero_pow (by omega)] at h1
          exact zero_ne_one h1
        rw [if_neg hxp, if_pos hx0]
        have hsing : ((Finset.univ : Finset κ).filter fun y' => y' ^ 2 = (0 : κ)) = {0} := by
          ext y'; simp
        rw [hfx0, hsing, Finset.card_singleton]
      · have hx0 : x ∉ S0 := by simp [S0, hfx0]
        by_cases hxp : x ∈ Splus
        · rw [if_pos hxp]
          obtain ⟨y₀, hy₀⟩ := (hsq_iff (f.eval x) hfx0).mpr (Finset.mem_filter.mp hxp).2
          have hy₀_ne : y₀ ≠ 0 := by intro h; simp [h] at hy₀; exact hfx0 hy₀.symm
          have hpair : ((Finset.univ : Finset κ).filter fun y' => y' ^ 2 = f.eval x) = {y₀, -y₀} := by
            ext y'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hy₀, sq_eq_sq_iff_eq_or_eq_neg]
          have hne_neg : y₀ ≠ -y₀ := by
            intro h
            have : (2 : κ) * y₀ = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).elim h2ne hy₀_ne
          rw [hpair, Finset.card_pair hne_neg]
        · rw [if_neg hxp, if_neg hx0]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y' _ hy'
          have : (f.eval x) ^ k = 1 := (hsq_iff (f.eval x) hfx0).mp ⟨y', hy'⟩
          exact hxp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
    have hsplit : EqSet.card =
        ∑ x : κ, ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y).card := by
      have hprod : EqSet = Finset.univ.biUnion fun x : κ =>
          ((Finset.univ : Finset κ).filter fun y => W.toAffine.Equation x y).image fun y => (x, y) := by
        ext ⟨x, y⟩
        simp [EqSet]
      rw [hprod, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ fun y₁ y₂ h => by
          simpa using h
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨y₂, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.fst h2).symm
    rw [hsplit]
    simp_rw [hfiber]
    have hd : Disjoint Splus S0 := by
      rw [Finset.disjoint_left]
      intro x hxp hx0
      have h1 := (Finset.mem_filter.mp hx0).2
      have h2 := (Finset.mem_filter.mp hxp).2
      rw [h1, zero_pow (by omega)] at h2
      exact zero_ne_one h2
    calc
      (∑ x : κ, if x ∈ Splus then 2 else if x ∈ S0 then 1 else 0)
          = (∑ x : κ, if x ∈ Splus then 2 else 0) + (∑ x : κ, if x ∈ S0 then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases h1 : x ∈ Splus
            · have h2 : x ∉ S0 := Finset.disjoint_left.mp hd h1
              simp [h1, h2]
            · simp [h1]
      _ = 2 * Splus.card + S0.card := by
            simp [mul_comm]
  have hS0_le : S0.card ≤ 3 := by
    have hsub : S0 ⊆ f.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hx).2
    calc
      S0.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = 3 := hf_deg
  have hPt_bounds : 1 + EqSet.card - S0.card ≤ Nat.card W.toAffine.Point ∧
      Nat.card W.toAffine.Point ≤ 1 + EqSet.card := by
    let ι : W.toAffine.Point → Option (κ × κ)
      | .zero => none
      | .some x y _ => some (x, y)
    have hι_inj : Function.Injective ι := by
      intro P Q h
      cases P with
      | zero => cases Q with | zero => rfl | some _ _ _ => simp [ι] at h
      | some x₁ y₁ _ =>
        cases Q with
        | zero => simp [ι] at h
        | some x₂ y₂ _ =>
          simp only [ι, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
    have : Finite W.toAffine.Point := Finite.of_injective ι hι_inj
    let _ : Fintype W.toAffine.Point := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    let full : Finset (Option (κ × κ)) := insert none (EqSet.image some)
    have hfull_card : full.card = 1 + EqSet.card := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective (κ × κ))]
      omega
    have himg_sub : Finset.univ.image ι ⊆ full := by
      intro o ho
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp ho
      cases P with
      | zero => simp [ι, full]
      | some x y h =>
        simp only [ι, full, Finset.mem_insert, Finset.mem_image, Option.some.injEq]
        right; exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
    have hupper : Fintype.card W.toAffine.Point ≤ 1 + EqSet.card := by
      rw [← hfull_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hι_inj]
      exact Finset.card_le_card himg_sub
    let good : Finset (Option (κ × κ)) :=
      insert none ((EqSet.filter fun xy => xy.1 ∉ S0).image some)
    have hgood_sub : good ⊆ Finset.univ.image ι := by
      intro o ho
      simp only [good, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, EqSet,
        Finset.mem_univ, true_and] at ho
      rcases ho with rfl | ⟨⟨x, y⟩, ⟨heq, hns0⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨.zero, Finset.mem_univ _, rfl⟩
      · have hns : W.toAffine.Nonsingular x y := by
          rw [WeierstrassCurve.Affine.nonsingular_iff']
          refine ⟨heq, Or.inr ?_⟩
          intro hdy
          have hy'0 : y + (W.a₁ * x + W.a₃) / 2 = 0 := by
            have : (2 : κ) * (y + (W.a₁ * x + W.a₃) / 2) = 0 := by
              field_simp [h2ne]
              linear_combination hdy
            exact (mul_eq_zero.mp this).resolve_left h2ne
          have hfx : f.eval x = 0 := by
            rw [← (hcomplete x y).mp heq, hy'0, zero_pow (by decide)]
          exact hns0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)
        exact Finset.mem_image.mpr ⟨.some x y hns, Finset.mem_univ _, rfl⟩
    have hbad_le : (EqSet.filter fun xy => xy.1 ∈ S0).card ≤ S0.card := by
      have hinj : Set.InjOn Prod.fst (EqSet.filter fun xy => xy.1 ∈ S0 : Set (κ × κ)) := by
        intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hfst
        simp only [Finset.mem_coe, Finset.mem_filter, EqSet, Finset.mem_univ, true_and, S0] at h1 h2
        dsimp only at hfst
        subst hfst
        have hy1 : (y₁ + (W.a₁ * x₁ + W.a₃) / 2) ^ 2 = 0 := by rw [(hcomplete x₁ y₁).mp h1.1, h1.2]
        have hy2 : (y₂ + (W.a₁ * x₁ + W.a₃) / 2) ^ 2 = 0 := by rw [(hcomplete x₁ y₂).mp h2.1, h2.2]
        have h1' : y₁ + (W.a₁ * x₁ + W.a₃) / 2 = 0 := sq_eq_zero_iff.mp hy1
        have h2' : y₂ + (W.a₁ * x₁ + W.a₃) / 2 = 0 := sq_eq_zero_iff.mp hy2
        exact Prod.ext rfl (by linear_combination h1' - h2')
      have hsub_img : (EqSet.filter fun xy => xy.1 ∈ S0).image Prod.fst ⊆ S0 := by
        intro x hx
        obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hxy).2
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub_img
    have hgood_card : 1 + EqSet.card - S0.card ≤ good.card := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective (κ × κ))]
      have hdisj : Disjoint (EqSet.filter fun xy => xy.1 ∈ S0)
          (EqSet.filter fun xy => xy.1 ∉ S0) := by
        rw [Finset.disjoint_left]
        intro xy h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : (EqSet.filter fun xy => xy.1 ∈ S0) ∪
          (EqSet.filter fun xy => xy.1 ∉ S0) = EqSet := by
        ext xy
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hpart : (EqSet.filter fun xy => xy.1 ∈ S0).card +
          (EqSet.filter fun xy => xy.1 ∉ S0).card = EqSet.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    have hlower : 1 + EqSet.card - S0.card ≤ Fintype.card W.toAffine.Point := by
      calc
        1 + EqSet.card - S0.card ≤ good.card := hgood_card
        _ ≤ (Finset.univ.image ι).card := Finset.card_le_card hgood_sub
        _ = Fintype.card W.toAffine.Point := by
            rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ]
    exact ⟨hlower, hupper⟩
  have hS0_R : (S0.card : ℝ) ≤ 3 := by exact_mod_cast hS0_le
  have hp34_ge6 : (6 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (6 : ℝ) ^ (4 : ℕ) ≤ (p : ℝ) ^ (3 : ℕ) := by
      have hp1 : 6 ^ 4 ≤ p := by omega
      have hp2 : p ≤ p ^ 3 := Nat.le_self_pow (by decide) p
      exact_mod_cast hp1.trans hp2
    calc
      (6 : ℝ) = ((6 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      _ = (p : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hpartR : (S0.card : ℝ) + (Splus.card : ℝ) + (Sminus.card : ℝ) = (p : ℝ) := by
    exact_mod_cast hcard_part
  have hEqR : (EqSet.card : ℝ) = 2 * (Splus.card : ℝ) + (S0.card : ℝ) := by
    exact_mod_cast hEq_card
  have hPt_lo : 1 + (EqSet.card : ℝ) - (S0.card : ℝ) ≤ (Nat.card W.toAffine.Point : ℝ) := by
    have h1 : 1 + EqSet.card ≤ Nat.card W.toAffine.Point + S0.card := by omega
    have h2 : (1 : ℝ) + (EqSet.card : ℝ) ≤ (Nat.card W.toAffine.Point : ℝ) + (S0.card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hPt_hi : (Nat.card W.toAffine.Point : ℝ) ≤ 1 + (EqSet.card : ℝ) := by
    exact_mod_cast hPt_bounds.2
  rw [abs_le]
  push_cast
  constructor <;> linarith

/- Section 3: Number field residue fields, `absNorm` fibers, and prime summability -/

private lemma card_residueField_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hker : RingHom.ker φ = v.asIdeal := by
    ext x
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one,
      algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
      valuation_of_algebraMap]
    have hle : v.intValuation x ≤ 1 := v.intValuation_le_one x
    rw [← v.intValuation_lt_one_iff_mem]
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => ne_of_lt hlt⟩
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hmem : {w : v.adicCompletion K | Valued.v (w - z.1) < (1 : WithZero (Multiplicative ℤ))} ∈
        𝓝 z.1 := Valued.mem_nhds.mpr ⟨1, fun _ hw => by simpa using hw⟩
    have hcl : z.1 ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) :=
      IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K v z.1
    obtain ⟨_, ⟨hq_lt, ⟨q, rfl⟩⟩⟩ := mem_closure_iff_nhds.mp hcl _ hmem
    have hq_lt : Valued.v ((q : v.adicCompletion K) - z.1) < 1 := hq_lt
    have hz_le : Valued.v z.1 ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp z.2
    have hq_le : Valued.v (q : v.adicCompletion K) ≤ 1 := by
      have htri := Valuation.map_add Valued.v ((q : v.adicCompletion K) - z.1) z.1
      simpa using htri.trans (max_le hq_lt.le hz_le)
    have hq_val : v.valuation K q ≤ 1 := by
      rwa [valuedAdicCompletion_eq_valuation'] at hq_le
    obtain ⟨⟨a, b⟩, hq_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 K)) q
    have hex_r : ∃ r : 𝓞 K, v.valuation K (q - algebraMap (𝓞 K) K r) < 1 := by
      by_cases hq0 : q = 0
      · exact ⟨0, by subst hq0; simp⟩
      · let J : Ideal (𝓞 K) :=
          { carrier := {c : 𝓞 K | ∃ d : 𝓞 K, algebraMap (𝓞 K) K c * q = algebraMap (𝓞 K) K d}
            add_mem' := by
              rintro c₁ c₂ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
              exact ⟨d₁ + d₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
            zero_mem' := ⟨0, by simp⟩
            smul_mem' := by
              rintro s c ⟨d, h⟩
              exact ⟨s * d, by
                change algebraMap (𝓞 K) K (s * c) * q = algebraMap (𝓞 K) K (s * d)
                rw [map_mul, mul_assoc, h, ← map_mul]⟩ }
        have hJ_not_le : ¬ J ≤ v.asIdeal := by
          intro hle
          classical
          have hb0 : (b : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero b.2
          have hsb_norm_pos : 0 < Ideal.absNorm (Ideal.span {(b : 𝓞 K)}) := by
            rw [Ideal.absNorm_span_singleton]
            exact Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hb0)
          let N := Ideal.absNorm (Ideal.span {(b : 𝓞 K)})
          have hbound : ∀ n : ℕ, v.asIdeal ^ n ∣ Ideal.span {(b : 𝓞 K)} → n ≤ N := by
            intro n hdvd
            have hndvd := map_dvd Ideal.absNorm hdvd
            rw [map_pow] at hndvd
            have hle_pow : (Ideal.absNorm v.asIdeal) ^ n ≤ N :=
              Nat.le_of_dvd hsb_norm_pos hndvd
            have hv2 : 2 ≤ Ideal.absNorm v.asIdeal :=
              NumberField.HeightOneSpectrum.one_lt_absNorm v
            have h2n : n < 2 ^ n := Nat.lt_two_pow_self
            have hpow : 2 ^ n ≤ (Ideal.absNorm v.asIdeal) ^ n := Nat.pow_le_pow_left hv2 n
            omega
          let n := Nat.findGreatest (fun n => v.asIdeal ^ n ∣ Ideal.span {(b : 𝓞 K)}) N
          have hn_dvd : v.asIdeal ^ n ∣ Ideal.span {(b : 𝓞 K)} :=
            Nat.findGreatest_spec (P := fun n => v.asIdeal ^ n ∣ Ideal.span {(b : 𝓞 K)})
              (m := 0) (Nat.zero_le N) (by rw [pow_zero]; exact one_dvd _)
          have hn_max : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {(b : 𝓞 K)} := by
            intro hdvd
            have hleN : n + 1 ≤ N := hbound (n + 1) hdvd
            have hle_n : n + 1 ≤ n := Nat.le_findGreatest hleN hdvd
            omega
          obtain ⟨B, hB_eq⟩ := hn_dvd
          have hB_not : ¬ B ≤ v.asIdeal := by
            intro hBle
            apply hn_max
            obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hBle
            refine ⟨C, ?_⟩
            rw [hB_eq, hC, pow_succ, mul_assoc]
          have hvn_dvd_a : v.asIdeal ^ n ∣ Ideal.span {a} := by
            rw [← v.intValuation_le_pow_iff_dvd]
            have hvb_le : v.intValuation (b : 𝓞 K) ≤ WithZero.exp (-(n : ℤ)) :=
              (v.intValuation_le_pow_iff_dvd (b : 𝓞 K) n).mpr ⟨B, hB_eq⟩
            have hv_ab : v.intValuation a ≤ v.intValuation (b : 𝓞 K) := by
              rw [← hq_eq, v.valuation_of_mk'] at hq_val
              have hvb_pos : 0 < v.intValuation (b : 𝓞 K) :=
                zero_lt_iff.mpr (v.intValuation_ne_zero' b)
              exact (div_le_one₀ hvb_pos).mp hq_val
            exact hv_ab.trans hvb_le
          obtain ⟨A, hA_eq⟩ := hvn_dvd_a
          have hBa : B * Ideal.span {a} ≤ Ideal.span {(b : 𝓞 K)} := by
            rw [hA_eq, ← mul_assoc, mul_comm B (v.asIdeal ^ n), ← hB_eq]
            exact Ideal.mul_le_left
          apply hB_not
          intro c hcB
          apply hle
          have hca : c * a ∈ Ideal.span {(b : 𝓞 K)} :=
            hBa (Ideal.mul_mem_mul hcB (Ideal.subset_span rfl))
          obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hca
          refine ⟨d, ?_⟩
          rw [← hq_eq]
          dsimp only
          rw [IsFractionRing.mk'_eq_div]
          have hbK : algebraMap (𝓞 K) K (b : 𝓞 K) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
          have hd' : algebraMap (𝓞 K) K c * algebraMap (𝓞 K) K a =
              algebraMap (𝓞 K) K (b : 𝓞 K) * algebraMap (𝓞 K) K d := by
            rw [← map_mul, ← map_mul, hd]
          field_simp [hbK]
          linear_combination hd'
        obtain ⟨c, hcJ, hc_not⟩ := SetLike.not_le_iff_exists.mp hJ_not_le
        obtain ⟨d, hcd⟩ := hcJ
        have htop : Ideal.span {c} ⊔ v.asIdeal = ⊤ := by
          by_contra hntop
          have heq := v.isMaximal.eq_of_le hntop le_sup_right
          have hc_mem : c ∈ Ideal.span {c} ⊔ v.asIdeal := Ideal.mem_sup_left (Ideal.subset_span rfl)
          exact hc_not (heq ▸ hc_mem)
        have h1mem : (1 : 𝓞 K) ∈ Ideal.span {c} ⊔ v.asIdeal := by rw [htop]; trivial
        obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp h1mem
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hu
        refine ⟨d * s, ?_⟩
        have hdiff : q - algebraMap (𝓞 K) K (d * s) = algebraMap (𝓞 K) K w * q := by
          have h1 : algebraMap (𝓞 K) K (c * s) + algebraMap (𝓞 K) K w = 1 := by
            rw [← map_add, huw, map_one]
          calc
            q - algebraMap (𝓞 K) K (d * s)
                = q - algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K s := by rw [map_mul]
            _ = q - (algebraMap (𝓞 K) K c * q) * algebraMap (𝓞 K) K s := by rw [← hcd]
            _ = (1 - algebraMap (𝓞 K) K (c * s)) * q := by rw [map_mul]; ring
            _ = algebraMap (𝓞 K) K w * q := by
                have : 1 - algebraMap (𝓞 K) K (c * s) = algebraMap (𝓞 K) K w := by
                  linear_combination -h1
                rw [this]
        rw [hdiff, map_mul, valuation_of_algebraMap]
        have hw_lt : v.intValuation w < 1 := (v.intValuation_lt_one_iff_mem w).mpr hw
        calc
          v.intValuation w * v.valuation K q ≤ v.intValuation w * 1 :=
            mul_le_mul' le_rfl hq_val
          _ = v.intValuation w := mul_one _
          _ < 1 := hw_lt
    obtain ⟨r, hr⟩ := hex_r
    refine ⟨r, ?_⟩
    change IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r) =
      IsLocalRing.residue (v.adicCompletionIntegers K) z
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hsub_val :
        Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) r - z : v.adicCompletionIntegers K) :
          v.adicCompletion K) < 1 := by
      have hcast :
          ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) r - z : v.adicCompletionIntegers K) :
            v.adicCompletion K) =
          algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r - q) +
          (algebraMap K (v.adicCompletion K) q - z.1) := by
        change (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r : v.adicCompletion K) - z.1 = _
        rw [algebraMap_adicCompletionIntegers_apply, map_sub]
        change (algebraMap (𝓞 K) K r : v.adicCompletion K) - z.1 =
          ((algebraMap (𝓞 K) K r : v.adicCompletion K) - (q : v.adicCompletion K)) +
          ((q : v.adicCompletion K) - z.1)
        ring
      rw [hcast]
      refine (Valuation.map_add Valued.v _ _).trans_lt (max_lt ?_ hq_lt)
      change Valued.v ((algebraMap (𝓞 K) K r - q : K) : v.adicCompletion K) < 1
      rw [valuedAdicCompletion_eq_valuation', ← neg_sub, Valuation.map_neg]
      exact hr
    exact ne_of_lt hsub_val
  have heqv : (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
    rw [← hker]
    exact RingHom.quotientKerEquivOfSurjective hsurj
  rw [Nat.card_congr heqv.toEquiv.symm, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma card_fiber_absNorm_le {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (hm : 2 ≤ m) :
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ S, Ideal.absNorm v.asIdeal = m) →
      S.card ≤ Module.finrank ℤ (𝓞 K) := by
  intro S hS
  have hdvd_each : ∀ v ∈ S, v.asIdeal ∣ Ideal.span {(m : 𝓞 K)} := by
    intro v hv
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hS v hv]
    exact Ideal.absNorm_mem v.asIdeal
  have hcop : Set.Pairwise (S : Set (HeightOneSpectrum (𝓞 K))) fun v w =>
      IsCoprime v.asIdeal w.asIdeal := by
    intro v _ w _ hvw
    rw [Ideal.isCoprime_iff_sup_eq]
    have hne : v.asIdeal ≠ w.asIdeal := fun h => hvw (HeightOneSpectrum.ext h)
    by_contra hntop
    have heq := v.isMaximal.eq_of_le hntop le_sup_left
    have hle : w.asIdeal ≤ v.asIdeal := heq.symm ▸ le_sup_right
    exact hne (w.isMaximal.eq_of_le v.isPrime.ne_top hle).symm
  have hprod_dvd : (∏ v ∈ S, v.asIdeal) ∣ Ideal.span {(m : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime hcop hdvd_each
  have hnorm_dvd := map_dvd Ideal.absNorm hprod_dvd
  rw [map_prod] at hnorm_dvd
  have hprod_eq : (∏ v ∈ S, Ideal.absNorm v.asIdeal) = m ^ S.card := by
    rw [Finset.prod_congr rfl fun v hv => hS v hv, Finset.prod_const]
  have hspan_norm : Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) = m ^ Module.finrank ℤ (𝓞 K) := by
    rw [Ideal.absNorm_span_singleton]
    have hm_cast : (m : 𝓞 K) = algebraMap ℤ (𝓞 K) (m : ℤ) := by simp
    rw [hm_cast, Algebra.norm_algebraMap]
    simp [Int.natAbs_pow]
  rw [hprod_eq, hspan_norm] at hnorm_dvd
  have hle : m ^ S.card ≤ m ^ Module.finrank ℤ (𝓞 K) :=
    Nat.le_of_dvd (pow_pos (by omega) _) hnorm_dvd
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp hle

private lemma finite_fiber_absNorm {K : Type*} [Field K] [NumberField K] (m : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = m}.Finite := by
  by_cases hm : 2 ≤ m
  · by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨S, hS_sub, hS_card⟩ :=
      hinf.exists_subset_card_eq (Module.finrank ℤ (𝓞 K) + 1)
    have hle := card_fiber_absNorm_le m hm S fun v hv => hS_sub (Finset.mem_coe.mpr hv)
    omega
  · have hempty : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = m} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
      omega
    rw [hempty]
    exact Set.finite_empty

private lemma northcott_absNorm (K : Type*) [Field K] [NumberField K] :
    Northcott (fun v : HeightOneSpectrum (𝓞 K) => Ideal.absNorm v.asIdeal) :=
  ⟨fun N => by
    have hsub : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N} ⊆
        ⋃ m ∈ Finset.range (N + 1), {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = m} := by
      intro v hv
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hv)) rfl
    exact ((Finset.range (N + 1)).finite_toSet.biUnion fun m _ => finite_fiber_absNorm m).subset hsub⟩

private lemma summable_of_absNorm_fiber {K : Type*} [Field K] [NumberField K]
    (g : ℕ → ℝ) (hg_nonneg : ∀ m, 0 ≤ g m) (hg_sum : Summable g) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => g (Ideal.absNorm v.asIdeal)) := by
  classical
  let d := Module.finrank ℤ (𝓞 K)
  refine summable_of_sum_le (fun v => hg_nonneg _) (c := (d : ℝ) * ∑' m, g m) fun S => ?_
  let Ms : Finset ℕ := S.image fun v => Ideal.absNorm v.asIdeal
  have hfib : ∑ m ∈ Ms, ∑ v ∈ S.filter (fun v => Ideal.absNorm v.asIdeal = m),
        g (Ideal.absNorm v.asIdeal) =
      ∑ v ∈ S, g (Ideal.absNorm v.asIdeal) :=
    Finset.sum_fiberwise_of_maps_to (s := S) (t := Ms)
      (g := fun v : HeightOneSpectrum (𝓞 K) => Ideal.absNorm v.asIdeal)
      (f := fun v : HeightOneSpectrum (𝓞 K) => g (Ideal.absNorm v.asIdeal))
      fun v hv => Finset.mem_image_of_mem (fun v : HeightOneSpectrum (𝓞 K) => Ideal.absNorm v.asIdeal) hv
  rw [← hfib]
  calc
    ∑ m ∈ Ms, ∑ v ∈ S.filter (fun v => Ideal.absNorm v.asIdeal = m), g (Ideal.absNorm v.asIdeal)
        = ∑ m ∈ Ms, ((S.filter (fun v => Ideal.absNorm v.asIdeal = m)).card : ℝ) * g m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Ms, (d : ℝ) * g m := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hm
          have hge2 : 2 ≤ Ideal.absNorm v₀.asIdeal :=
            NumberField.HeightOneSpectrum.one_lt_absNorm v₀
          have hcard := card_fiber_absNorm_le (Ideal.absNorm v₀.asIdeal) hge2
            (S.filter fun v => Ideal.absNorm v.asIdeal = Ideal.absNorm v₀.asIdeal)
            fun v hv => (Finset.mem_filter.mp hv).2
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg_nonneg _)
    _ = (d : ℝ) * ∑ m ∈ Ms, g m := by rw [← Finset.mul_sum]
    _ ≤ (d : ℝ) * ∑' m, g m :=
          mul_le_mul_of_nonneg_left (hg_sum.sum_le_tsum Ms fun m _ => hg_nonneg m) (Nat.cast_nonneg d)

private lemma summable_inv_primePow_not_prime :
    Summable (fun m : ℕ => if IsPrimePow m ∧ ¬ m.Prime then (m : ℝ)⁻¹ else 0) := by
  refine summable_of_sum_le (c := 2) (fun m => by split_ifs <;> positivity) fun S => ?_
  let S' := S.filter fun m => IsPrimePow m ∧ ¬ m.Prime
  have hS_eq : (∑ m ∈ S, if IsPrimePow m ∧ ¬ m.Prime then (m : ℝ)⁻¹ else 0) =
      ∑ m ∈ S', (m : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
  rw [hS_eq]
  let N := S'.sup id + 2
  have hmaps : ∀ m ∈ S',
      m.minFac ∈ Finset.Icc 2 N ∧ Nat.log m.minFac m ∈ Finset.Icc 2 N ∧
        m.minFac ^ Nat.log m.minFac m = m := by
    intro m hm
    obtain ⟨⟨r, k, hr, hk, rfl⟩, hnp⟩ := (Finset.mem_filter.mp hm).2
    rw [← Nat.prime_iff] at hr
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      exact hnp (by simpa using hr)
    have hmf : (r ^ k).minFac = r := by
      have hne1 : r ^ k ≠ 1 := by
        intro h1
        have hgt : 1 < r ^ k := one_lt_pow₀ hr.one_lt (by omega)
        omega
      have hmf_pr : (r ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hmf_dvd : (r ^ k).minFac ∣ r := hmf_pr.dvd_of_dvd_pow (Nat.minFac_dvd _)
      exact (hr.eq_one_or_self_of_dvd _ hmf_dvd).resolve_left hmf_pr.ne_one
    have hlog : Nat.log r (r ^ k) = k := Nat.log_pow hr.one_lt k
    have hleN : r ^ k ≤ N := by
      have := Finset.le_sup (f := id) hm
      dsimp only [id, N] at this ⊢; omega
    have hr_le : r ≤ N := (Nat.le_self_pow (by omega) r).trans hleN
    have hk_le : k ≤ N := (Nat.lt_pow_self hr.one_lt).le.trans hleN
    rw [hmf, hlog]
    exact ⟨Finset.mem_Icc.mpr ⟨hr.two_le, hr_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩, rfl⟩
  have hle_prod : (∑ m ∈ S', (m : ℝ)⁻¹) ≤
      ∑ r ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N, ((r : ℝ) ^ k)⁻¹ := by
    rw [← Finset.sum_product']
    let emb : ℕ → ℕ × ℕ := fun m => (m.minFac, Nat.log m.minFac m)
    have hinj : Set.InjOn emb (S' : Set ℕ) := by
      intro m₁ h1 m₂ h2 heq
      have h1' := (hmaps m₁ h1).2.2
      have h2' := (hmaps m₂ h2).2.2
      have hf : m₁.minFac = m₂.minFac := congrArg Prod.fst heq
      have hs : Nat.log m₁.minFac m₁ = Nat.log m₂.minFac m₂ := congrArg Prod.snd heq
      rw [← h1', ← h2', hs, hf]
    have hsub : S'.image emb ⊆ Finset.Icc 2 N ×ˢ Finset.Icc 2 N := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨(hmaps m hm).1, (hmaps m hm).2.1⟩
    calc
      ∑ m ∈ S', (m : ℝ)⁻¹
          = ∑ m ∈ S', (((emb m).1 : ℝ) ^ (emb m).2)⁻¹ := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hpow := (hmaps m hm).2.2
            exact_mod_cast congrArg (fun z : ℕ => (z : ℝ)⁻¹) hpow.symm
      _ = ∑ p ∈ S'.image emb, ((p.1 : ℝ) ^ p.2)⁻¹ := by
            rw [Finset.sum_image (fun m₁ h1 m₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ ∑ p ∈ Finset.Icc 2 N ×ˢ Finset.Icc 2 N, ((p.1 : ℝ) ^ p.2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hgeom : ∀ r : ℕ, 2 ≤ r →
      (∑ k ∈ Finset.Icc 2 N, ((r : ℝ) ^ k)⁻¹) ≤ 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
    intro r hr
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
    have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
    have hsub : (∑ k ∈ Finset.Icc 2 N, ((r : ℝ) ^ k)⁻¹) ≤
        ∑' k : ℕ, ((r : ℝ)⁻¹) ^ (k + 2) := by
      have hsum_k : Summable (fun k : ℕ => ((r : ℝ)⁻¹) ^ (k + 2)) := by
        simp_rw [pow_add]
        exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)).mul_right _
      have hbij : (∑ k ∈ Finset.Icc 2 N, ((r : ℝ) ^ k)⁻¹) =
          ∑ k ∈ Finset.range (N - 1), ((r : ℝ)⁻¹) ^ (k + 2) := by
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ h1 k₂ h2 heq
          have := Finset.mem_Icc.mp h1
          have := Finset.mem_Icc.mp h2
          omega
        · intro k hk
          have := Finset.mem_range.mp hk
          exact ⟨k + 2, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro k hk
          have := Finset.mem_Icc.mp hk
          rw [inv_pow, show k - 2 + 2 = k by omega]
      rw [hbij]
      exact hsum_k.sum_le_tsum _ fun _ _ => by positivity
    have htsum : (∑' k : ℕ, ((r : ℝ)⁻¹) ^ (k + 2)) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)]
      have hrm1 : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hr0.ne', hrm1]
    have hpf : 1 / ((r : ℝ) * ((r : ℝ) - 1)) = 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
      have hrm1 : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hr0.ne', hrm1]; ring
    linarith
  calc
    ∑ m ∈ S', (m : ℝ)⁻¹
        ≤ ∑ r ∈ Finset.Icc 2 N, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) :=
          hle_prod.trans (Finset.sum_le_sum fun r hr => hgeom r (Finset.mem_Icc.mp hr).1)
    _ ≤ 2 := by
      have htel : ∑ r ∈ Finset.Icc 2 N, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
          1 - 1 / (N : ℝ) := by
        have hbij : ∑ r ∈ Finset.Icc 2 N, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
            ∑ i ∈ Finset.range (N - 1), (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
          refine Finset.sum_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
          · intro r₁ h1 r₂ h2 heq
            have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
          · intro i hi; exact ⟨i + 2, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega), by omega⟩
          · intro r hr
            have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
            have h1 : ((r - 2 : ℕ) : ℝ) + 1 = (r : ℝ) - 1 := by
              rw [Nat.cast_sub hr2]; push_cast; ring
            have h2 : (((r - 2 + 1 : ℕ) : ℝ) + 1) = (r : ℝ) := by
              rw [Nat.cast_add, Nat.cast_sub hr2]; push_cast; ring
            rw [h1, h2]
        rw [hbij, Finset.sum_range_sub' (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1))]
        have hN2 : 2 ≤ N := by dsimp only [N]; omega
        have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hN1]; norm_num
      rw [htel]
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith

/- Section 4: Finite Euler product majorant and `LSeriesSummable` at `s = 2` -/

private lemma finset_prod_dirichlet_majorant {ι : Type*} [DecidableEq ι]
    (f : ι → ArithmeticFunction ℤ) (B : ι → ℝ)
    (hB_nonneg : ∀ i, 0 ≤ B i)
    (hlocal : ∀ i (F : Finset ℕ),
      ∑ n ∈ F, (|(f i n : ℝ)|) / (n : ℝ) ^ 2 ≤ 1 + B i)
    (s : Finset ι) :
    ∀ F : Finset ℕ,
      ∑ n ∈ F, (|(((∏ i ∈ s, f i) n : ℤ) : ℝ)|) / (n : ℝ) ^ 2 ≤
        ∏ i ∈ s, (1 + B i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro F
    simp only [Finset.prod_empty]
    by_cases h1 : 1 ∈ F
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hne; simp [ArithmeticFunction.one_apply_ne hne]
      · intro h; exact absurd h1 h
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro n hn
        have hne : n ≠ 1 := fun h => h1 (h ▸ hn)
        simp [ArithmeticFunction.one_apply_ne hne]
  | insert a s ha ih =>
    intro F
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    set h := ∏ i ∈ s, f i
    let Fdiv : Finset ℕ := F.biUnion Nat.divisors
    have hstep : ∀ n ∈ F,
        (|(((f a * h) n : ℤ) : ℝ)|) / (n : ℝ) ^ 2 ≤
          ∑ d ∈ n.divisorsAntidiagonal,
            ((|(f a d.1 : ℝ)|) / (d.1 : ℝ) ^ 2) * ((|(h d.2 : ℝ)|) / (d.2 : ℝ) ^ 2) := by
      intro n _
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [ArithmeticFunction.mul_apply]
        push_cast
        have h1 : |∑ d ∈ n.divisorsAntidiagonal, (f a d.1 : ℝ) * (h d.2 : ℝ)| ≤
            ∑ d ∈ n.divisorsAntidiagonal, |(f a d.1 : ℝ)| * |(h d.2 : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun d _ => by rw [abs_mul]
        calc
          (|∑ d ∈ n.divisorsAntidiagonal, (f a d.1 : ℝ) * (h d.2 : ℝ)|) / (n : ℝ) ^ 2
              ≤ (∑ d ∈ n.divisorsAntidiagonal, |(f a d.1 : ℝ)| * |(h d.2 : ℝ)|) / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right h1 (by positivity)
          _ = ∑ d ∈ n.divisorsAntidiagonal,
                (|(f a d.1 : ℝ)| * |(h d.2 : ℝ)|) / (n : ℝ) ^ 2 := Finset.sum_div _ _ _
          _ = ∑ d ∈ n.divisorsAntidiagonal,
                ((|(f a d.1 : ℝ)|) / (d.1 : ℝ) ^ 2) * ((|(h d.2 : ℝ)|) / (d.2 : ℝ) ^ 2) := by
                refine Finset.sum_congr rfl fun d hd => ?_
                have hprod : (d.1 : ℝ) * (d.2 : ℝ) = (n : ℝ) := by
                  exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1
                rw [← hprod, mul_pow, div_mul_div_comm]
    have hsum_le :
        (∑ n ∈ F, (|(((f a * h) n : ℤ) : ℝ)|) / (n : ℝ) ^ 2) ≤
          ∑ p ∈ Fdiv ×ˢ Fdiv,
            ((|(f a p.1 : ℝ)|) / (p.1 : ℝ) ^ 2) * ((|(h p.2 : ℝ)|) / (p.2 : ℝ) ^ 2) := by
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [Finset.sum_sigma']
      let emb : (Σ _n : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => x.2
      have hinj : Set.InjOn emb ((F.sigma Nat.divisorsAntidiagonal) : Set (Σ _n : ℕ, ℕ × ℕ)) := by
        intro x₁ h1 x₂ h2 heq
        have h1' := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h1).2
        have h2' := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h2).2
        have hfst : x₁.1 = x₂.1 := by rw [← h1'.1, ← h2'.1]; exact congrArg (fun p => p.1 * p.2) heq
        cases x₁; cases x₂
        dsimp only at hfst heq
        subst hfst; subst heq; rfl
      have hsub : (F.sigma Nat.divisorsAntidiagonal).image emb ⊆ Fdiv ×ˢ Fdiv := by
        intro p hp
        obtain ⟨⟨n, d⟩, hnd, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hnF, hd⟩ := Finset.mem_sigma.mp hnd
        exact Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨n, hnF, Nat.fst_mem_divisors_of_mem_antidiagonal hd⟩,
           Finset.mem_biUnion.mpr ⟨n, hnF, Nat.snd_mem_divisors_of_mem_antidiagonal hd⟩⟩
      calc
        ∑ x ∈ F.sigma Nat.divisorsAntidiagonal,
            ((|(f a x.2.1 : ℝ)|) / (x.2.1 : ℝ) ^ 2) * ((|(h x.2.2 : ℝ)|) / (x.2.2 : ℝ) ^ 2)
            = ∑ p ∈ (F.sigma Nat.divisorsAntidiagonal).image emb,
                ((|(f a p.1 : ℝ)|) / (p.1 : ℝ) ^ 2) * ((|(h p.2 : ℝ)|) / (p.2 : ℝ) ^ 2) := by
              rw [Finset.sum_image (fun x₁ h1 x₂ h2 heq => hinj h1 h2 heq)]
        _ ≤ ∑ p ∈ Fdiv ×ˢ Fdiv,
              ((|(f a p.1 : ℝ)|) / (p.1 : ℝ) ^ 2) * ((|(h p.2 : ℝ)|) / (p.2 : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc
      ∑ n ∈ F, (|(((f a * h) n : ℤ) : ℝ)|) / (n : ℝ) ^ 2
          ≤ ∑ p ∈ Fdiv ×ˢ Fdiv,
              ((|(f a p.1 : ℝ)|) / (p.1 : ℝ) ^ 2) * ((|(h p.2 : ℝ)|) / (p.2 : ℝ) ^ 2) := hsum_le
      _ = (∑ n ∈ Fdiv, (|(f a n : ℝ)|) / (n : ℝ) ^ 2) *
            (∑ n ∈ Fdiv, (|(h n : ℝ)|) / (n : ℝ) ^ 2) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]
      _ ≤ (1 + B a) * ∏ i ∈ s, (1 + B i) :=
            mul_le_mul (hlocal a Fdiv) (ih Fdiv)
              (Finset.sum_nonneg fun _ _ => by positivity) (by linarith [hB_nonneg a])

private lemma local_euler_factor_sum_le {q : ℕ} (hq : 1 < q) (ps : PowerSeries ℤ)
    (M : ℝ) (hM_nonneg : 0 ≤ M) (hM_lt : M < (q : ℝ) ^ 2)
    (hcoeff : ∀ k : ℕ, |((ps.coeff k : ℤ) : ℝ)| ≤ M ^ k) (F : Finset ℕ) :
    ∑ n ∈ F, (|(((ArithmeticFunction.ofPowerSeries q ps n : ℤ) : ℝ))|) / (n : ℝ) ^ 2 ≤
      1 + (M / (q : ℝ) ^ 2) / (1 - M / (q : ℝ) ^ 2) := by
  classical
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  set r := M / (q : ℝ) ^ 2
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one hq2_pos).mpr hM_lt
  let Fpow := F.filter fun n => ∃ k : ℕ, q ^ k = n
  have hF_eq : (∑ n ∈ F, (|(((ArithmeticFunction.ofPowerSeries q ps n : ℤ) : ℝ))|) / (n : ℝ) ^ 2) =
      ∑ n ∈ Fpow, (|(((ArithmeticFunction.ofPowerSeries q ps n : ℤ) : ℝ))|) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hn
    · rfl
    · rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
      simp
  rw [hF_eq]
  let K := Fpow.sup (fun n => Nat.log q n) + 1
  have hsub : Fpow ⊆ (Finset.range K).image (fun k => q ^ k) := by
    intro n hn
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    have hlog : Nat.log q (q ^ k) = k := Nat.log_pow hq k
    have hle := Finset.le_sup (f := fun m => Nat.log q m) hn
    rw [hlog] at hle
    omega
  calc
    ∑ n ∈ Fpow, (|(((ArithmeticFunction.ofPowerSeries q ps n : ℤ) : ℝ))|) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ (Finset.range K).image (fun k => q ^ k),
            (|(((ArithmeticFunction.ofPowerSeries q ps n : ℤ) : ℝ))|) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.range K, |((ps.coeff k : ℤ) : ℝ)| / ((q : ℝ) ^ k) ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hq h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ArithmeticFunction.ofPowerSeries_apply_pow hq]
          push_cast; rfl
    _ ≤ ∑ k ∈ Finset.range K, r ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := hcoeff k
          calc
            |((ps.coeff k : ℤ) : ℝ)| / ((q : ℝ) ^ k) ^ 2
                ≤ M ^ k / ((q : ℝ) ^ k) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
            _ = r ^ k := by
                dsimp only [r]
                rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
    _ ≤ ∑' k : ℕ, r ^ k :=
          (summable_geometric_of_lt_one hr_nonneg hr_lt).sum_le_tsum _ fun _ _ => by positivity
    _ = 1 + r / (1 - r) := by
          rw [tsum_geometric_of_lt_one hr_nonneg hr_lt]
          have h1r : 1 - r ≠ 0 := by linarith
          field_simp [h1r]; ring

private theorem h1_proof : OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2.H1 := by
  classical
  intro K _ _ E _
  let q : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have hq_eq : ∀ v : HeightOneSpectrum (𝓞 K), q v = Ideal.absNorm v.asIdeal :=
    card_residueField_adicCompletionIntegers
  have hq_gt1 : ∀ v : HeightOneSpectrum (𝓞 K), 1 < q v := fun v => by
    rw [hq_eq v]
    exact NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_primePow : ∀ v : HeightOneSpectrum (𝓞 K), IsPrimePow (q v) := fun v => by
    let κ := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
    have hfin : Finite κ := Nat.finite_of_card_ne_zero (by have := hq_gt1 v; change 1 < Nat.card κ at this; omega)
    let _ : Fintype κ := Fintype.ofFinite κ
    obtain ⟨n, hp, hcard⟩ := FiniteField.card κ (ringChar κ)
    rw [show q v = Fintype.card κ from Nat.card_eq_fintype_card, hcard]
    exact hp.isPrimePow.pow n.ne_zero
  let M : HeightOneSpectrum (𝓞 K) → ℝ := fun v =>
    if 10000 ≤ q v ∧ (q v).Prime then 32 * (q v : ℝ) ^ ((3 : ℝ) / 4)
    else (q v : ℝ) + 1
  let B : HeightOneSpectrum (𝓞 K) → ℝ := fun v =>
    (M v / (q v : ℝ) ^ 2) / (1 - M v / (q v : ℝ) ^ 2)
  have hM_ge1 : ∀ v, 1 ≤ M v := by
    intro v
    dsimp only [M]
    split_ifs with h
    · have h1 : (1 : ℝ) ≤ (q v : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ q v by omega)) (by norm_num)
      linarith
    · have : (1 : ℝ) < (q v : ℝ) := by exact_mod_cast hq_gt1 v
      linarith
  have hM_lt : ∀ v, M v < (q v : ℝ) ^ 2 := by
    intro v
    dsimp only [M]
    have hq2 : (2 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hq_gt1 v
    split_ifs with h
    · have hqbig : (10000 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast h.1
      have hp54 : (32 : ℝ) < (q v : ℝ) ^ ((5 : ℝ) / 4) := by
        calc
          (32 : ℝ) < (10000 : ℝ) ^ (1 : ℝ) := by norm_num
          _ ≤ (q v : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; exact hqbig
          _ ≤ (q v : ℝ) ^ ((5 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hmul : (q v : ℝ) ^ ((3 : ℝ) / 4) * (q v : ℝ) ^ ((5 : ℝ) / 4) = (q v : ℝ) ^ 2 := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (q v : ℝ)) ((3 : ℝ) / 4)]
    · nlinarith
  have hB_nonneg : ∀ v, 0 ≤ B v := by
    intro v
    dsimp only [B]
    have h1 : 0 ≤ M v / (q v : ℝ) ^ 2 := by
      have := hM_ge1 v; positivity
    have h2 : 0 < 1 - M v / (q v : ℝ) ^ 2 := by
      have hq2 : (0 : ℝ) < (q v : ℝ) ^ 2 := by
        have := hq_gt1 v; positivity
      have := (div_lt_one hq2).mpr (hM_lt v)
      linarith
    exact div_nonneg h1 h2.le
  have hcoeff_v : ∀ v k,
      |((((E.baseChange (v.adicCompletion K)).localPowerSeries
          (v.adicCompletionIntegers K)).coeff k : ℤ) : ℝ)| ≤ M v ^ k := by
    intro v k
    apply localPowerSeries_coeff_bound (v.adicCompletionIntegers K)
      (E.baseChange (v.adicCompletion K)) (M v) (hM_ge1 v)
    dsimp only
    let κ := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
    have hfin : Finite κ := Nat.finite_of_card_ne_zero
      (by have := hq_gt1 v; change 1 < Nat.card κ at this; omega)
    let _ : Fintype κ := Fintype.ofFinite κ
    have hcard_eq : Fintype.card κ = q v := Nat.card_eq_fintype_card.symm
    let Wred := ((E.baseChange (v.adicCompletion K)).minimal
      (v.adicCompletionIntegers K)).reduction (v.adicCompletionIntegers K)
    show |((((q v : ℤ) + 1 - (Nat.card Wred.toAffine.Point : ℤ)) : ℤ) : ℝ)| / M v +
      ((q v : ℤ) : ℝ) / M v ^ 2 ≤ 1
    push_cast
    dsimp only [M]
    split_ifs with h
    · have hap := stepanov_ap_bound h.2 hcard_eq h.1 Wred
      push_cast at hap
      have hqbig : (10000 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast h.1
      have hqpos : (0 : ℝ) < (q v : ℝ) := by linarith
      have hp34_pos : (0 : ℝ) < (q v : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hqpos _
      have h1 : |((q v : ℝ) + 1 - (Nat.card Wred.toAffine.Point : ℝ))| /
          (32 * (q v : ℝ) ^ ((3 : ℝ) / 4)) ≤ 15 / 32 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h2 : (q v : ℝ) / (32 * (q v : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 ≤ 1 / 2 := by
        have hsq : ((q v : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (q v : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; norm_num
        have hge : (q v : ℝ) ≤ (q v : ℝ) ^ ((3 : ℝ) / 2) := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (q v : ℝ))
            (by norm_num : (1 : ℝ) ≤ 3 / 2)
        rw [mul_pow, hsq, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have hap := trivial_ap_bound Wred
      rw [hcard_eq] at hap
      push_cast at hap
      have hqpos : (0 : ℝ) < (q v : ℝ) := by exact_mod_cast (show 0 < q v by have := hq_gt1 v; omega)
      have hq1 : (0 : ℝ) < (q v : ℝ) + 1 := by linarith
      calc
        |((q v : ℝ) + 1 - (Nat.card Wred.toAffine.Point : ℝ))| / ((q v : ℝ) + 1) +
            (q v : ℝ) / ((q v : ℝ) + 1) ^ 2
            ≤ (q v : ℝ) / ((q v : ℝ) + 1) + (q v : ℝ) / ((q v : ℝ) + 1) ^ 2 := by
              gcongr
        _ ≤ 1 := by
              rw [div_add_div _ _ hq1.ne' (pow_ne_zero 2 hq1.ne'), div_le_one (by positivity)]
              nlinarith
  have hB_summable : Summable B := by
    let g_small : HeightOneSpectrum (𝓞 K) → ℝ := fun v =>
      if q v < 10000 then B v else 0
    let g_pow : HeightOneSpectrum (𝓞 K) → ℝ := fun v =>
      4 * (if IsPrimePow (q v) ∧ ¬ (q v).Prime then ((q v : ℝ))⁻¹ else 0)
    let g_prime : HeightOneSpectrum (𝓞 K) → ℝ := fun v =>
      64 * ((q v : ℝ) ^ (-(5 : ℝ) / 4))
    have hsum_small : Summable g_small := by
      apply summable_of_ne_finset_zero (s := ((northcott_absNorm K).finite_le 10000).toFinset)
      intro v hv
      have hgt : 10000 < Ideal.absNorm v.asIdeal := by
        by_contra hle
        push Not at hle
        exact hv (((northcott_absNorm K).finite_le 10000).mem_toFinset.mpr hle)
      rw [← hq_eq v] at hgt
      simp [g_small, not_lt.mpr hgt.le]
    have hsum_pow : Summable g_pow := by
      have h := summable_of_absNorm_fiber (K := K)
        (fun m => if IsPrimePow m ∧ ¬ m.Prime then (m : ℝ)⁻¹ else 0)
        (fun m => by split_ifs <;> positivity)
        summable_inv_primePow_not_prime
      simpa [g_pow, hq_eq] using h.mul_left 4
    have hsum_prime : Summable g_prime := by
      have hbase : Summable (fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 4)) :=
        Real.summable_nat_rpow.mpr (by norm_num : -(5 : ℝ) / 4 < -1)
      have h := summable_of_absNorm_fiber (K := K)
        (fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 4))
        (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
        hbase
      simpa [g_prime, hq_eq] using h.mul_left 64
    refine Summable.of_nonneg_of_le hB_nonneg (fun v => ?_)
      ((hsum_small.add hsum_pow).add hsum_prime)
    by_cases hlt : q v < 10000
    · have h1 : g_small v = B v := if_pos hlt
      have h2 : 0 ≤ g_pow v := by dsimp only [g_pow]; split_ifs <;> positivity
      have h3 : 0 ≤ g_prime v := by
        dsimp only [g_prime]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    · push Not at hlt
      have hqbig : (10000 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hlt
      have hqpos : (0 : ℝ) < (q v : ℝ) := by linarith
      have hsm0 : 0 ≤ g_small v := by dsimp only [g_small]; split_ifs <;> [exact hB_nonneg v; exact le_rfl]
      by_cases hpr : (q v).Prime
      · have hM_eq : M v = 32 * (q v : ℝ) ^ ((3 : ℝ) / 4) := if_pos ⟨hlt, hpr⟩
        have hrat : M v / (q v : ℝ) ^ 2 = 32 * (q v : ℝ) ^ (-(5 : ℝ) / 4) := by
          rw [hM_eq]
          have hpow : (q v : ℝ) ^ ((3 : ℝ) / 4) / (q v : ℝ) ^ 2 = (q v : ℝ) ^ (-(5 : ℝ) / 4) := by
            rw [← Real.rpow_natCast (q v : ℝ) 2, ← Real.rpow_sub hqpos]
            norm_num
          rw [mul_div_assoc, hpow]
        have hrat_le : M v / (q v : ℝ) ^ 2 ≤ 1 / 2 := by
          rw [hrat]
          have h1 : (64 : ℝ) ≤ (q v : ℝ) ^ ((5 : ℝ) / 4) := by
            calc
              (64 : ℝ) ≤ (10000 : ℝ) ^ (1 : ℝ) := by norm_num
              _ ≤ (q v : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; exact hqbig
              _ ≤ (q v : ℝ) ^ ((5 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hneg : (q v : ℝ) ^ (-(5 : ℝ) / 4) = ((q v : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
            rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg hqpos.le]
          rw [hneg, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hqpos _)]
          linarith
        have hB_le : B v ≤ g_prime v := by
          dsimp only [B, g_prime]
          rw [div_le_iff₀ (by linarith), hrat]
          nlinarith [Real.rpow_nonneg hqpos.le (-(5 : ℝ) / 4)]
        have h2 : 0 ≤ g_pow v := by dsimp only [g_pow]; split_ifs <;> positivity
        linarith
      · have hM_eq : M v = (q v : ℝ) + 1 := if_neg (fun h => hpr h.2)
        have hrat_le : M v / (q v : ℝ) ^ 2 ≤ 2 / (q v : ℝ) := by
          rw [hM_eq, div_le_div_iff₀ (by positivity) hqpos]
          nlinarith
        have hrat_half : M v / (q v : ℝ) ^ 2 ≤ 1 / 2 := by
          have : 2 / (q v : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hqpos (by norm_num)]; linarith
          linarith
        have hB_le : B v ≤ g_pow v := by
          have hgp : g_pow v = 4 * ((q v : ℝ))⁻¹ := by
            dsimp only [g_pow]; rw [if_pos ⟨hq_primePow v, hpr⟩]
          rw [hgp]
          dsimp only [B]
          rw [div_le_iff₀ (by linarith)]
          have hinv_pos : (0 : ℝ) < ((q v : ℝ))⁻¹ := inv_pos.mpr hqpos
          have h2inv : M v / (q v : ℝ) ^ 2 ≤ 2 * ((q v : ℝ))⁻¹ := by
            simpa [div_eq_mul_inv] using hrat_le
          nlinarith
        have h3 : 0 ≤ g_prime v := by
          dsimp only [g_prime]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hqpos.le _)
        linarith
  rw [LSeriesSummable]
  refine Summable.of_norm ?_
  refine summable_of_sum_le (c := Real.exp (∑' v, B v)) (fun _ => norm_nonneg _) fun F => ?_
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  have htends : ∀ n ∈ F, ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      (∏ v ∈ s, f v) n = E.LFunction n := by
    intro n _
    have : Northcott q := by
      have h : q = fun v => Ideal.absNorm v.asIdeal := funext hq_eq
      rw [h]; exact northcott_absNorm K
    exact ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q
      (fun v => (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
      (fun v => localPowerSeries_coeff_zero (v.adicCompletionIntegers K)
        (E.baseChange (v.adicCompletion K))) n
  have hall : ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      ∀ n ∈ F, (∏ v ∈ s, f v) n = E.LFunction n :=
    (Filter.eventually_all_finset F).mpr htends
  obtain ⟨s, hs⟩ := hall.exists
  have hnorm_eq :
      (∑ n ∈ F, ‖LSeries.term (fun n : ℕ => (E.LFunction n : ℂ)) 2 n‖) =
        ∑ n ∈ F, (|(((∏ v ∈ s, f v) n : ℤ) : ℝ)|) / (n : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, ← hs n hn, norm_div, Complex.norm_intCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp
  rw [hnorm_eq]
  have hmaj := finset_prod_dirichlet_majorant f B hB_nonneg
    (fun v F' => local_euler_factor_sum_le (hq_gt1 v) _
      (M v) (by linarith [hM_ge1 v]) (hM_lt v) (hcoeff_v v) F')
    s F
  calc
    ∑ n ∈ F, (|(((∏ v ∈ s, f v) n : ℤ) : ℝ)|) / (n : ℝ) ^ 2
        ≤ ∏ v ∈ s, (1 + B v) := hmaj
    _ ≤ ∏ v ∈ s, Real.exp (B v) :=
        Finset.prod_le_prod (fun v _ => by linarith [hB_nonneg v])
          (fun v _ => by linarith [Real.add_one_le_exp (B v)])
    _ = Real.exp (∑ v ∈ s, B v) := (Real.exp_sum s B).symm
    _ ≤ Real.exp (∑' v, B v) :=
        Real.exp_le_exp.mpr (hB_summable.sum_le_tsum s fun v _ => hB_nonneg v)

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2.H1 :=
  OMA.P_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2.h1_proof
