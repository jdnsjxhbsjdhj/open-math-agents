import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.Basic

-- Credit: @bigdegenenergy

/-!
Proof of `HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H1`:
for every rational elliptic curve `E : WeierstrassCurve ℚ` and every `n : ℕ`,
`|E.LFunction n| ≤ n`.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H1

open Polynomial Finset BigOperators NumberField IsDedekindDomain
open scoped Classical

private lemma coeff_invOfUnit_one (k : ℕ) :
    |PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k with
  | zero => simp
  | succ m => simp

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
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
    linarith

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) = (-1) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, pow_zero]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
    rw [pow_succ']
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let g := PowerSeries.invOfUnit
      (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro g
  have hp : (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have h0 : (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [hp]; simp
  have hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1 := by
    rw [← hp]
    exact PowerSeries.mul_invOfUnit
      (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1 h0
  have hc0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hc1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    have hsplit : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
        g - PowerSeries.C a * (PowerSeries.X * g) +
          PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
    rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one] at hc
    simp only [one_ne_zero, ↓reduceIte, mul_zero, add_zero, hc0, mul_one] at hc
    linarith
  refine ⟨hc0, hc1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  have hsplit : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
      g - PowerSeries.C a * (PowerSeries.X * g) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
  rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] at hc
  linarith

private lemma quad_seq_hyperbolic_nonneg {p : ℕ} {b : ℤ} {v : ℕ → ℤ}
    (hb0 : 0 ≤ b) (hbp : b ≤ (p : ℤ)) (hdisc : 4 * (p : ℤ) ≤ b ^ 2)
    (h0 : v 0 = 1) (h1 : v 1 = b)
    (hrec : ∀ k, v (k + 2) = b * v (k + 1) - (p : ℤ) * v k) :
    ∀ k, 0 ≤ v k ∧ v k ≤ (p : ℤ) ^ k := by
  have hinv : ∀ k, 0 ≤ v k ∧ b * v k ≤ 2 * v (k + 1) ∧ v (k + 1) ≤ b * v k := by
    intro k
    induction k with
    | zero =>
      rw [h0, h1]
      refine ⟨by omega, by linarith, by linarith⟩
    | succ m ih =>
      obtain ⟨hm0, hm1, hm2⟩ := ih
      have hvm1 : 0 ≤ v (m + 1) := by nlinarith
      refine ⟨hvm1, ?_, ?_⟩
      · rw [hrec m]
        have hid : 2 * (2 * (b * v (m + 1) - (p : ℤ) * v m) - b * v (m + 1)) =
            b * (2 * v (m + 1) - b * v m) + (b ^ 2 - 4 * (p : ℤ)) * v m := by ring
        nlinarith
      · rw [hrec m]
        nlinarith
  intro k
  induction k with
  | zero =>
    rw [h0, pow_zero]
    omega
  | succ m ih =>
    obtain ⟨hm0, hmp⟩ := ih
    obtain ⟨_, _, hm2⟩ := hinv m
    refine ⟨(hinv (m + 1)).1, ?_⟩
    rw [pow_succ']
    calc v (m + 1) ≤ b * v m := hm2
      _ ≤ (p : ℤ) * (p : ℤ) ^ m := mul_le_mul hbp hmp hm0 (by omega)

private lemma quad_seq_abs_le_pow {p : ℕ} {a : ℤ} {u : ℕ → ℤ}
    (hp : 2 ≤ p) (ha : |a| ≤ (p : ℤ))
    (h0 : u 0 = 1) (h1 : u 1 = a)
    (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k) :
    ∀ k : ℕ, |u k| ≤ (p : ℤ) ^ k := by
  by_cases hdisc : a ^ 2 < 4 * (p : ℤ)
  · have hQ : ∀ k : ℕ,
        (p : ℤ) * (u k) ^ 2 - a * u k * u (k + 1) + (u (k + 1)) ^ 2 = (p : ℤ) ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        rw [h0, h1]
        ring
      | succ m ih =>
        rw [hrec m, pow_succ']
        linear_combination (p : ℤ) * ih
    intro k
    match k with
    | 0 =>
      rw [h0, pow_zero]
      simp
    | 1 =>
      rw [h1, pow_one]
      exact ha
    | 2 =>
      have hu2 : u 2 = a ^ 2 - (p : ℤ) := by
        rw [hrec 0, h1, h0]
        ring
      rw [hu2]
      have ha2 : a ^ 2 ≤ (p : ℤ) ^ 2 := by
        have := abs_le.mp ha
        nlinarith
      have hp2 : (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    | m + 3 =>
      have hsq : (4 * (p : ℤ) - a ^ 2) * (u (m + 3)) ^ 2 +
          (2 * u (m + 4) - a * u (m + 3)) ^ 2 = 4 * (p : ℤ) ^ (m + 4) := by
        linear_combination 4 * hQ (m + 3)
      have h4le : (4 : ℤ) ≤ (p : ℤ) ^ (m + 2) := by
        have h2m : (2 : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by nlinarith
        have hpow : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (m + 2) :=
          pow_le_pow_right₀ (by omega) (by omega)
        linarith
      have hu_sq : (u (m + 3)) ^ 2 ≤ ((p : ℤ) ^ (m + 3)) ^ 2 := by
        have hpos : (0 : ℤ) ≤ (p : ℤ) ^ (m + 4) := pow_nonneg (by omega) _
        have h1' : (u (m + 3)) ^ 2 ≤ 4 * (p : ℤ) ^ (m + 4) := by
          have hge1 : 1 ≤ 4 * (p : ℤ) - a ^ 2 := by omega
          nlinarith [sq_nonneg (2 * u (m + 4) - a * u (m + 3)), sq_nonneg (u (m + 3))]
        have h2' : 4 * (p : ℤ) ^ (m + 4) ≤ (p : ℤ) ^ (m + 2) * (p : ℤ) ^ (m + 4) :=
          mul_le_mul_of_nonneg_right h4le hpos
        have h3' : (p : ℤ) ^ (m + 2) * (p : ℤ) ^ (m + 4) = ((p : ℤ) ^ (m + 3)) ^ 2 := by
          rw [← pow_add, ← pow_mul]
          congr 1
          omega
        linarith
      exact abs_le_of_sq_le_sq hu_sq (pow_nonneg (by omega) _)
  · push Not at hdisc
    by_cases ha0 : 0 ≤ a
    · have hbp : a ≤ (p : ℤ) := (abs_le.mp ha).2
      intro k
      have hk := quad_seq_hyperbolic_nonneg ha0 hbp hdisc h0 h1 hrec k
      rw [abs_of_nonneg hk.1]
      exact hk.2
    · let v : ℕ → ℤ := fun k => (-1) ^ k * u k
      have hv0 : v 0 = 1 := by simp [v, h0]
      have hv1 : v 1 = -a := by simp [v, h1]
      have hvrec : ∀ k, v (k + 2) = (-a) * v (k + 1) - (p : ℤ) * v k := by
        intro k
        dsimp [v]
        rw [hrec k, pow_succ, pow_succ]
        ring
      have hb0 : 0 ≤ -a := by omega
      have hbp : -a ≤ (p : ℤ) := by linarith [(abs_le.mp ha).1]
      have hdisc' : 4 * (p : ℤ) ≤ (-a) ^ 2 := by linarith
      intro k
      have hk := quad_seq_hyperbolic_nonneg hb0 hbp hdisc' hv0 hv1 hvrec k
      have habs : |u k| = |v k| := by
        dsimp [v]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [habs, abs_of_nonneg hk.1]
      exact hk.2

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
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma card_point_eq_one_add {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card := by
  have heq : Nat.card W.toAffine.Point =
      Nat.card (Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2}) :=
    Nat.card_congr W.toAffine.nonsingularPointEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  omega

private lemma trivial_trace_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    |(Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (Fintype.card κ : ℤ) := by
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

private lemma localPowerSeries_coeff_abs_le_pow (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
    |PowerSeries.coeff k g| ≤ (p : ℤ) ^ k := by
  intro p g
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hp2 : 2 ≤ p := hp.two_le
  have hone_le : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by omega)
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let κ := IsLocalRing.ResidueField R
  have hcard_nat : Nat.card κ = p := residueField_card_eq_prime v
  have hfin : Finite κ := Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ hp.ne_zero)
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_fin : Fintype.card κ = p := by rw [← Nat.card_eq_fintype_card, hcard_nat]
  change |PowerSeries.coeff k (PowerSeries.invOfUnit
      (((E.baseChange K).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1)| ≤ (p : ℤ) ^ k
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
      dsimp only [a]
      rw [hq_eq]
    have ha_triv : |a| ≤ (p : ℤ) := by
      have ht := trivial_trace_bound (W'.reduction R)
      rw [hcard_fin] at ht
      exact ht
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    let u : ℕ → ℤ := fun k =>
      PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - C a * X + C (p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1)
    rw [hpoly_eq]
    exact quad_seq_abs_le_pow (u := u) hp2 ha_triv hrec.1 hrec.2.1 hrec.2.2 k
  · have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_sub_X, abs_one]
    exact hone_le
  · have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_add_X, abs_pow, abs_neg, abs_one, one_pow]
    exact hone_le
  · have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
    rw [hcast]
    exact (coeff_invOfUnit_one k).trans hone_le

private lemma LFunction_rat_mult_and_prime_pow (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative ∧
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, |E.LFunction (p ^ k)| ≤ (p : ℤ) ^ k) := by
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
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  have hval : ∀ p' : Nat.Primes, ∀ k : ℕ,
      E.LFunction ((p' : ℕ) ^ k) =
        PowerSeries.coeff k (g ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p')) := by
    intro p' k
    set p : ℕ := p'.1
    have hp : p.Prime := p'.2
    let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
    have hqv₀ : q v₀ = p := by
      dsimp [q, v₀]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
    let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
    have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
      rw [hL_eq]
      exact hs₀ s (Finset.subset_insert v₀ s₀)
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
      rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
    have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
        ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        intro m _
        simp [ArithmeticFunction.one_apply]
      | insert v t' hvt' ih =>
        intro m hm
        have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
        have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
        have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
        have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
        have hterm : ∀ d ∈ m.divisorsAntidiagonal,
            loc v d.1 * (∏ w ∈ t', loc w) d.2 =
              if d = (1, 1) ∧ m = 1 then 1 else 0 := by
          intro d hd
          obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
          have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
          rw [ih hv₀_not' d.2 hd2_dvd]
          by_cases hd2 : d.2 = 1
          · rw [if_pos hd2, mul_one]
            have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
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
                have hqv_dvd_m : q v ∣ m := by
                  rw [← hd1_eq, ← hj]
                  exact dvd_pow_self (q v) hj0
                have hqv_dvd_pk : q v ∣ p ^ k := hqv_dvd_m.trans hm
                have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow hqv_dvd_pk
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
    rw [hsplit, ArithmeticFunction.mul_apply]
    rw [Finset.sum_eq_single (p ^ k, 1)]
    · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
      dsimp [loc]
      rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
    · intro d hd hd_ne
      obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
      have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
      rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
      by_cases hd2 : d.2 = 1
      · exfalso
        rw [hd2, mul_one] at hd_mul
        exact hd_ne (Prod.ext hd_mul hd2)
      · rw [if_neg hd2, mul_zero]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim
  refine ⟨hL_mult, fun p hp k => ?_⟩
  let p' : Nat.Primes := ⟨p, hp⟩
  have hqv : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p') : ℕ) = p := by
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
  rw [show p = (p' : ℕ) from rfl, hval p' k]
  have hb := localPowerSeries_coeff_abs_le_pow E
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p') k
  rw [hqv] at hb
  exact hb

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H1

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3.H1 := by
  intro E _ n
  obtain ⟨hmult, hpow⟩ :=
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H1.LFunction_rat_mult_and_prime_pow E
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    simpa [Nat.cast_pow] using hpow p hp k
  | coprime a b ha hb hcop iha ihb =>
    rw [hmult.map_mul_of_coprime hcop, abs_mul, Nat.cast_mul]
    exact mul_le_mul iha ihb (abs_nonneg _) (Nat.cast_nonneg a)
