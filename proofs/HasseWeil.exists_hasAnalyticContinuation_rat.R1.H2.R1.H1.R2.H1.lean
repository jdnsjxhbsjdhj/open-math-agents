import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H1`:
for every elliptic curve `E` over `ℚ` and every real `x > 2`,
`LSeriesSummable ((↑) ∘ E.LFunction) (x : ℂ)`.

We use only the elementary affine point-count bound `|a_p| ≤ p`, giving
`|E.LFunction (p^k)| ≤ (p + 1)^k` for all primes `p` and `k ≥ 0`.
For every prime `p ≥ 2` and `x > 2`, `r = (p + 1) / p^x ≤ 3 / 4` and
`r ≤ 2 * p^(1 - x)`, so each local Euler factor is bounded by
`exp (8 * (p^(x - 1))⁻¹)`. Expanding finite partial sums into an Euler product
gives a uniform bound `exp (8 * tsum_n (n^(x - 1))⁻¹)`.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H1

open Polynomial Finset BigOperators
open scoped Classical

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k <;> simp

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) =
      (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma quad_seq_bound_succ {u : ℕ → ℤ} {a : ℤ} {p : ℕ}
    (ha : |a| ≤ (p : ℤ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((p : ℝ) + 1) ^ k := by
  have haR : |(a : ℝ)| ≤ (p : ℝ) := by exact_mod_cast ha
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, pow_one]
      linarith
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℝ) = (a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ) := by
        exact_mod_cast hrec m
      rw [hcast]
      have htri : |(a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ)| ≤
          |(a : ℝ)| * |(u (m + 1) : ℝ)| + (p : ℝ) * |(u m : ℝ)| := by
        calc |(a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ)|
            ≤ |(a : ℝ) * (u (m + 1) : ℝ)| + |(p : ℝ) * (u m : ℝ)| := abs_sub _ _
          _ = |(a : ℝ)| * |(u (m + 1) : ℝ)| + (p : ℝ) * |(u m : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hp_nn]
      have h1 : |(a : ℝ)| * |(u (m + 1) : ℝ)| ≤ (p : ℝ) * ((p : ℝ) + 1) ^ (m + 1) :=
        mul_le_mul haR hm1 (abs_nonneg _) hp_nn
      have h2 : (p : ℝ) * |(u m : ℝ)| ≤ (p : ℝ) * ((p : ℝ) + 1) ^ m :=
        mul_le_mul_of_nonneg_left hm0 hp_nn
      have hpow_nn : (0 : ℝ) ≤ ((p : ℝ) + 1) ^ m := by positivity
      have hcoeff : (p : ℝ) * ((p : ℝ) + 1) + (p : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by nlinarith
      calc |(a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ)|
          ≤ (p : ℝ) * ((p : ℝ) + 1) ^ (m + 1) + (p : ℝ) * ((p : ℝ) + 1) ^ m := by linarith
        _ = ((p : ℝ) * ((p : ℝ) + 1) + (p : ℝ)) * ((p : ℝ) + 1) ^ m := by rw [pow_succ]; ring
        _ ≤ ((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ m := mul_le_mul_of_nonneg_right hcoeff hpow_nn
        _ = ((p : ℝ) + 1) ^ (m + 2) := by rw [pow_add, pow_two]; ring

private lemma card_equation_fiber_le_two {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) (x : κ) :
    (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card ≤ 2 := by
  let S : Finset κ := Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have heq₀ : y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₀).mp (Finset.mem_filter.mp hy₀).2
    have hsub : S ⊆ {y₀, -y₀ - W.a₁ * x - W.a₃} := by
      intro y hy
      have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
        (W.toAffine.equation_iff x y).mp (Finset.mem_filter.mp hy).2
      have hprod : (y - y₀) * (y + y₀ + W.a₁ * x + W.a₃) = 0 := by
        linear_combination heq - heq₀
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h2)))
    calc S.card ≤ ({y₀, -y₀ - W.a₁ * x - W.a₃} : Finset κ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_point_eq_one_add {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card := by
  classical
  have heq : Nat.card W.toAffine.Point =
      Nat.card (Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2}) :=
    Nat.card_congr W.toAffine.nonsingularPointEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  omega

private lemma trivial_trace_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    |(Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (Fintype.card κ : ℤ) := by
  classical
  rw [card_point_eq_one_add W]
  have hsub : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)) ⊆
      (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)) := by
    intro xy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hle_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card ≤
      2 * Fintype.card κ := by
    have hcard_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hcard_eq]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card
        ≤ ∑ _x : κ, 2 := Finset.sum_le_sum fun x _ => card_equation_fiber_le_two W x
      _ = 2 * Fintype.card κ := by simp [mul_comm]
  have hns_le : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card ≤
      2 * Fintype.card κ := (Finset.card_le_card hsub).trans hle_eq
  rw [abs_le]
  omega

open NumberField IsDedekindDomain in
private lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

open NumberField IsDedekindDomain in
private lemma localPowerSeries_coeff_bound (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
    |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ ((p : ℝ) + 1) ^ k := by
  classical
  intro p g
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let κ := IsLocalRing.ResidueField R
  have hcard_nat : Nat.card κ = p := residueField_card_eq_prime v
  have hfin : Finite κ := Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ hp.ne_zero)
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_fin : Fintype.card κ = p := by rw [← Nat.card_eq_fintype_card, hcard_nat]
  have hone_le : (1 : ℝ) ≤ ((p : ℝ) + 1) ^ k :=
    one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p])
  have hg_eq : g = PowerSeries.invOfUnit
      (((E.baseChange K).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 := rfl
  rw [hg_eq]
  unfold WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := (E.baseChange K).minimal R
    let a : ℤ := (p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hq_eq : (Nat.card (IsLocalRing.ResidueField R) : ℤ) = (p : ℤ) := by
      exact_mod_cast hcard_nat
    have hpoly_eq : (1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 : ℤ[X]) =
        1 - C a * X + C (p : ℤ) * X ^ 2 := by
      dsimp only [a]; rw [hq_eq]
    have ha_triv : |a| ≤ (p : ℤ) := by
      have ht := trivial_trace_bound (W'.reduction R)
      rw [hcard_fin] at ht
      exact ht
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    let u : ℕ → ℤ := fun k =>
      PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - C a * X + C (p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1)
    rw [hpoly_eq]
    exact quad_seq_bound_succ (u := u) ha_triv hrec.1 hrec.2.1 hrec.2.2 k
  · have hc : ((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ) = 1 := by
      have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_sub_X]; simp
    rw [hc, abs_one]; exact hone_le
  · have hc : |((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 + X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ)| = 1 := by
      have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_add_X]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hc]; exact hone_le
  · have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
    rw [hcast]
    exact (coeff_invOfUnit_one k).trans hone_le

open NumberField IsDedekindDomain in
private lemma LFunction_rat_bound (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative ∧
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, |(E.LFunction (p ^ k) : ℝ)| ≤ ((p : ℝ) + 1) ^ k) := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hloc_mult : ∀ v, (loc v).IsMultiplicative := fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (q v)
      (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow (g v) (hg_const v)
  have hL_mult : E.LFunction.IsMultiplicative := by
    rw [hL_eq]
    exact ArithmeticFunction.isMultiplicative_eulerProduct loc hloc_mult
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hNorth : Northcott q := ⟨fun B => Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)⟩
  refine ⟨hL_mult, fun p hp k => ?_⟩
  let p' : Nat.Primes := ⟨p, hp⟩
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
  have hqv₀ : q v₀ = p := by
    dsimp [q, v₀]
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
    rw [hL_eq]; exact hs₀ s (Finset.subset_insert v₀ s₀)
  have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
      ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro m _; simp [ArithmeticFunction.one_apply]
    | insert v t' hvt' ih =>
      intro m hm
      have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
      have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
      have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
      have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
      have hterm : ∀ d ∈ m.divisorsAntidiagonal,
          loc v d.1 * (∏ w ∈ t', loc w) d.2 = if d = (1, 1) ∧ m = 1 then 1 else 0 := by
        intro d hd
        obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
        have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
        rw [ih hv₀_not' d.2 hd2_dvd]
        by_cases hd2 : d.2 = 1
        · rw [if_pos hd2, mul_one]
          have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd1_eq_aux hd_mul
          by_cases hm1 : m = 1
          · subst hm1
            have hd1 : d.1 = 1 := hd1_eq
            have hd_pair : d = (1, 1) := Prod.ext hd1 hd2
            rw [if_pos ⟨hd_pair, rfl⟩, hd1, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
          · rw [if_neg (fun h => hm1 h.2)]
            rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
            · rfl
            · rintro ⟨j, hj⟩
              have hj0 : j ≠ 0 := by
                intro hj0; subst hj0; rw [pow_zero] at hj; exact hm1 (hd1_eq.symm.trans hj.symm)
              have hqv_dvd_m : q v ∣ m := by rw [← hd1_eq, ← hj]; exact dvd_pow_self (q v) hj0
              have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow (hqv_dvd_m.trans hm)
              exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
        · rw [if_neg hd2, mul_zero, if_neg]
          rintro ⟨rfl, _⟩; exact hd2 rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hm1 : m = 1
      · subst hm1
        rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
        · simp
        · intro d _ hd1; simp [hd1]
        · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
      · rw [if_neg hm1]
        exact Finset.sum_eq_zero fun d _ => by simp [hm1]
  have hval : E.LFunction (p ^ k) = PowerSeries.coeff k (g v₀) := by
    rw [← hs_eq, ← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀),
      ArithmeticFunction.mul_apply, Finset.sum_eq_single (p ^ k, 1)]
    · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
      dsimp [loc]
      rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
    · intro d hd hd_ne
      obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
      rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 (Dvd.intro_left d.1 hd_mul)]
      by_cases hd2 : d.2 = 1
      · exfalso; rw [hd2, mul_one] at hd_mul; exact hd_ne (Prod.ext hd_mul hd2)
      · rw [if_neg hd2, mul_zero]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim
  rw [hval]
  have hb := localPowerSeries_coeff_bound E v₀ k
  dsimp only at hb
  have hqv' : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₀ : ℕ) = p := hqv₀
  rw [hqv'] at hb
  exact hb
where
  hd1_eq_aux {a b : ℕ} (h : a = b) : a = b := h

private lemma isMultiplicative_prod_primePow {f : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) :
    f (∏ p ∈ P, p ^ e p) = ∏ p ∈ P, f (p ^ e p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [hf.1]
  | insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact ((Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))).pow (e p) (e q)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, hf.2 hcop, ih hs]

private lemma geom_sum_le_four_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 + 4 * r := by
  have h1 : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k = 1 - r ^ (N + 1) := by
    have := geom_sum_mul r (N + 1)
    linarith
  have hpow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hbound : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 := by linarith
  have hquad : 1 ≤ (1 - r) * (1 + 4 * r) := by nlinarith
  exact le_of_mul_le_mul_left (hbound.trans hquad) h1r

private lemma LSeriesSummable_of_gt_two (E : WeierstrassCurve ℚ) {x : ℝ} (hx : 2 < x) :
    LSeriesSummable ((↑) ∘ E.LFunction) (x : ℂ) := by
  classical
  obtain ⟨hmult, hbound⟩ := LFunction_rat_bound E
  have hpsumm : Summable (fun n : ℕ => ((n : ℝ) ^ (x - 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  let B : ℝ := Real.exp (8 * ∑' n : ℕ, ((n : ℝ) ^ (x - 1))⁻¹)
  have hnorm_summ : Summable (fun n : ℕ => ‖LSeries.term ((↑) ∘ E.LFunction) (x : ℂ) n‖) := by
    refine summable_of_sum_le (c := B) (fun _ => norm_nonneg _) fun s => ?_
    let s' : Finset ℕ := s.filter (fun n => n ≠ 0)
    have hs_eq : ∑ n ∈ s, ‖LSeries.term ((↑) ∘ E.LFunction) (x : ℂ) n‖ =
        ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ x := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n ≠ 0)]
      have hzero : ∑ n ∈ s.filter (fun n => ¬ n ≠ 0),
          ‖LSeries.term ((↑) ∘ E.LFunction) (x : ℂ) n‖ = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n = 0 := not_not.mp (Finset.mem_filter.mp hn).2
        subst hn0; simp [LSeries.term_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      rw [LSeries.term_of_ne_zero hn0, Function.comp_apply, norm_div, Complex.norm_intCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
    rw [hs_eq]
    let N : ℕ := s'.sup id + 1
    let Pset : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
    let termP (p k : ℕ) : ℝ := |(E.LFunction (p ^ k) : ℝ)| / (p : ℝ) ^ ((k : ℝ) * x)
    have htermP_nn : ∀ p k, 0 ≤ termP p k := fun p k =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    have hfactor : ∀ n ∈ s',
        n = ∏ p ∈ Pset, p ^ (n.factorization p) ∧
        (∀ p ∈ Pset, n.factorization p ∈ Finset.range (N + 1)) ∧
        |(E.LFunction n : ℝ)| / (n : ℝ) ^ x = ∏ p ∈ Pset, termP p (n.factorization p) := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hn_le : n ≤ N := (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
      have hsupp : n.primeFactors ⊆ Pset := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hple : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
      have hprod_eq : ∏ p ∈ Pset, p ^ (n.factorization p) = n := by
        have h1 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
          Nat.prod_factorization_pow_eq_self hn0
        conv_rhs => rw [← h1]
        refine (Finset.prod_subset hsupp fun p _ hp_not => ?_).symm
        have h0 : n.factorization p = 0 := by
          rw [← Nat.support_factorization] at hp_not
          exact Finsupp.notMem_support_iff.mp hp_not
        rw [h0, pow_zero]
      have hexp_lt : ∀ p ∈ Pset, n.factorization p ∈ Finset.range (N + 1) := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hle1 : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self hpp.one_lt
        have hle2 : p ^ n.factorization p ≤ n :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
        exact Finset.mem_range.mpr (by omega)
      refine ⟨hprod_eq.symm, hexp_lt, ?_⟩
      have hf_eq : E.LFunction n = ∏ p ∈ Pset, E.LFunction (p ^ (n.factorization p)) := by
        conv_lhs => rw [← hprod_eq]
        exact isMultiplicative_prod_primePow hmult Pset (fun p hp => (Finset.mem_filter.mp hp).2)
          n.factorization
      have hnum : |(E.LFunction n : ℝ)| = ∏ p ∈ Pset, |(E.LFunction (p ^ (n.factorization p)) : ℝ)| := by
        rw [hf_eq, Int.cast_prod, Finset.abs_prod]
      have hden : (n : ℝ) ^ x = ∏ p ∈ Pset, (p : ℝ) ^ ((n.factorization p : ℝ) * x) := by
        conv_lhs => rw [← hprod_eq]
        rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
      rw [hnum, hden, Finset.prod_div_distrib]
    have hsum_le_prod : ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ x ≤
        ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k := by
      have hprod_expand : ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k =
          ∑ φ : Pset → Fin (N + 1), ∏ p : Pset, termP p.1 (φ p).1 := by
        calc ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k
            = ∏ p : Pset, ∑ k : Fin (N + 1), termP p.1 k.1 := by
                rw [← Finset.prod_attach Pset]
                refine Finset.prod_congr rfl fun p _ => ?_
                rw [Fin.sum_univ_eq_sum_range (fun k => termP p.1 k) (N + 1)]
          _ = ∑ φ : Pset → Fin (N + 1), ∏ p : Pset, termP p.1 (φ p).1 :=
                Fintype.prod_sum (fun (p : Pset) (k : Fin (N + 1)) => termP p.1 k.1)
      rw [hprod_expand]
      let enc : s' → (Pset → Fin (N + 1)) := fun n p =>
        ⟨n.1.factorization p.1, Finset.mem_range.mp ((hfactor n.1 n.2).2.1 p.1 p.2)⟩
      have henc_inj : Function.Injective enc := by
        intro a b hab
        apply Subtype.ext
        rw [(hfactor a.1 a.2).1, (hfactor b.1 b.2).1]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hval := congrArg (fun f => (f ⟨p, hp⟩).1) hab
        dsimp [enc] at hval
        rw [hval]
      let emb : s' ↪ (Pset → Fin (N + 1)) := ⟨enc, henc_inj⟩
      have hsum_s' : ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ x =
          ∑ φ ∈ (Finset.univ : Finset s').map emb, ∏ p : Pset, termP p.1 (φ p).1 := by
        rw [Finset.sum_map, ← Finset.sum_attach s']
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [(hfactor n.1 n.2).2.2, ← Finset.prod_attach Pset]
        rfl
      rw [hsum_s']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun φ _ _ =>
        Finset.prod_nonneg fun p _ => htermP_nn p.1 (φ p).1
    have hfactor_le : ∀ p ∈ Pset,
        ∑ k ∈ Finset.range (N + 1), termP p k ≤ Real.exp (8 * ((p : ℝ) ^ (x - 1))⁻¹) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      let r : ℝ := ((p : ℝ) + 1) / (p : ℝ) ^ x
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      have hr_le : r ≤ 3 / 4 := by
        have hpx_ge2 : (p : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ x := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        have hpx_pos : (0 : ℝ) < (p : ℝ) ^ x := Real.rpow_pos_of_pos hp_pos x
        have hquad : (p : ℝ) + 1 ≤ 3 / 4 * (p : ℝ) ^ (2 : ℕ) := by nlinarith
        dsimp [r]
        rw [div_le_iff₀ hpx_pos]
        exact hquad.trans (mul_le_mul_of_nonneg_left hpx_ge2 (by norm_num))
      have hr_inv : r ≤ 2 * ((p : ℝ) ^ (x - 1))⁻¹ := by
        have hpx_eq : (p : ℝ) ^ x = (p : ℝ) * (p : ℝ) ^ (x - 1) := by
          conv_lhs => rw [show x = 1 + (x - 1) by ring]
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        have hpx_pos : (0 : ℝ) < (p : ℝ) ^ x := Real.rpow_pos_of_pos hp_pos x
        have hpx1_pos : (0 : ℝ) < (p : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hp_pos (x - 1)
        dsimp [r]
        rw [hpx_eq, ← div_div, ← div_eq_mul_inv]
        have hle1 : ((p : ℝ) + 1) / (p : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hp_pos]; linarith
        exact div_le_div_of_nonneg_right hle1 hpx1_pos.le
      have hsum_le : ∑ k ∈ Finset.range (N + 1), termP p k ≤
          ∑ k ∈ Finset.range (N + 1), r ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        dsimp [termP]
        have h1 := hbound p hpp k
        have hden_pos : (0 : ℝ) < (p : ℝ) ^ ((k : ℝ) * x) := Real.rpow_pos_of_pos hp_pos _
        have hpow_eq : ((p : ℝ) + 1) ^ k / (p : ℝ) ^ ((k : ℝ) * x) = r ^ k := by
          dsimp [r]
          rw [div_pow, ← Real.rpow_natCast ((p : ℝ) ^ x) k, ← Real.rpow_mul hp_pos.le, mul_comm]
        exact (div_le_div_of_nonneg_right h1 hden_pos.le).trans_eq hpow_eq
      calc ∑ k ∈ Finset.range (N + 1), termP p k
          ≤ ∑ k ∈ Finset.range (N + 1), r ^ k := hsum_le
        _ ≤ 1 + 4 * r := geom_sum_le_four_mul hr0 hr_le N
        _ ≤ Real.exp (4 * r) := by linarith [Real.add_one_le_exp (4 * r)]
        _ ≤ Real.exp (8 * ((p : ℝ) ^ (x - 1))⁻¹) := Real.exp_le_exp.mpr (by linarith)
    calc ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ x
        ≤ ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k := hsum_le_prod
      _ ≤ ∏ p ∈ Pset, Real.exp (8 * ((p : ℝ) ^ (x - 1))⁻¹) :=
          Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => htermP_nn p k) hfactor_le
      _ = Real.exp (∑ p ∈ Pset, 8 * ((p : ℝ) ^ (x - 1))⁻¹) := (Real.exp_sum _ _).symm
      _ = Real.exp (8 * ∑ p ∈ Pset, ((p : ℝ) ^ (x - 1))⁻¹) := by rw [Finset.mul_sum]
      _ ≤ B := by
          dsimp [B]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact hpsumm.sum_le_tsum Pset fun n _ => by positivity
  exact hnorm_summ.of_norm

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H1

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2.H1 := by
  intro E _ x hx
  exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H1.LSeriesSummable_of_gt_two E hx
