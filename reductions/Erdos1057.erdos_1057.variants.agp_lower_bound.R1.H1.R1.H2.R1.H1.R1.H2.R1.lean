import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
# Reduction of the Friedlander bilinear rough-cofactor bound

We reduce `H2` of `Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1`
to two clean analytic ingredients:

* `H1`: The average Brun-Titchmarsh bound with constant `201/100` for primes
  `p ∈ (x/2, x]` with `p ≡ 1 [MOD (a * q)]`, averaged over bilinear moduli `a = r₁ * r₂ ∈ A`
  and primes `q ∈ (u^4, x^(251/500))`.
* `H2`: Mertens second theorem upper bound `∑_{q ∈ Q} 1/(q - 1) ≤ 491/1000` over the
  truncated prime range `q ∈ (u^4, x^(251/500))` (asymptotically `log(1.6315) ≈ 0.4895`).

Inside `main`, we prove completely:
1. Lower bound `x^249 < a^500` for every `a ∈ A`.
2. Support truncation: no prime `p ∈ (x/2, x]` satisfies `p ≡ 1 [MOD (a * q)]` when `x^251 ≤ q^500`.
3. Coprimality `Nat.Coprime a q` and totient factorization `φ(a * q) = φ(a) * (q - 1)` for `a ∈ A`, `q ∈ Q`.
4. Reduction from log-weighted sums to unweighted prime counts via `log p ≤ log x`, and
   combination of `H1` and `H2` using `(201/100) * (491/1000) ≤ 99/100`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset Real
open scoped BigOperators Classical

private lemma mem_A_props {u a : ℕ}
    (ha : a ∈ (((Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ (u ^ 13) ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ (u ^ 13) ^ 499) ×ˢ
      (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ (u ^ 13) ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ (u ^ 13) ^ 499)).filter
      (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)) :
    (u ^ 13) ^ 249 < a ^ 500 ∧ ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≤ u ^ 4 ∧ r₂ ≤ u ^ 4 ∧ a = r₁ * r₂ := by
  obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
  obtain ⟨hr₁_Icc, hr₁_p, hr₁_lo, _⟩ := Finset.mem_filter.mp hr₁
  obtain ⟨hr₂_Icc, hr₂_p, hr₂_lo, _⟩ := Finset.mem_filter.mp hr₂
  have hsq : ((u ^ 13) ^ 249) ^ 2 < ((r₁ * r₂) ^ 500) ^ 2 := by
    calc ((u ^ 13) ^ 249) ^ 2
        = (u ^ 13) ^ 249 * (u ^ 13) ^ 249 := sq _
      _ < r₁ ^ 1000 * r₂ ^ 1000 := Nat.mul_lt_mul_of_lt_of_lt hr₁_lo hr₂_lo
      _ = (r₁ * r₂) ^ 1000 := (Nat.mul_pow r₁ r₂ 1000).symm
      _ = ((r₁ * r₂) ^ 500) ^ 2 := by rw [← pow_mul]
  have hlt : (u ^ 13) ^ 249 < (r₁ * r₂) ^ 500 := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  exact ⟨hlt, r₁, r₂, hr₁_p, hr₂_p, (Finset.mem_Icc.mp hr₁_Icc).2, (Finset.mem_Icc.mp hr₂_Icc).2, rfl⟩

private lemma filter_empty_of_ge {x a q : ℕ}
    (ha : x ^ 249 < a ^ 500) (hq : x ^ 251 ≤ q ^ 500) :
    (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro p hp ⟨hp_prime, hmod⟩
  have hpx : p ≤ x := (Finset.mem_Ioc.mp hp).2
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hp_pos : 0 < p - 1 := by
    have := hp_prime.two_le
    omega
  have hdvd : a * q ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).mp hmod.symm
  have haq_le : a * q ≤ p - 1 := Nat.le_of_dvd hp_pos hdvd
  have haq_lt : a * q < x := by omega
  have hpow_lt : (a * q) ^ 500 < x ^ 500 := Nat.pow_lt_pow_left haq_lt (by omega)
  have hpow_gt : x ^ 500 < (a * q) ^ 500 := by
    calc x ^ 500 = x ^ 249 * x ^ 251 := by rw [← pow_add]
      _ < a ^ 500 * q ^ 500 := by
          have hq_pos : 0 < q ^ 500 := by
            have hx_pos : 0 < x := by omega
            exact lt_of_lt_of_le (pow_pos hx_pos 251) hq
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (pow_pos (by omega : 0 < x) 251))
            (Nat.mul_le_mul_left _ hq)
      _ = (a * q) ^ 500 := (Nat.mul_pow a q 500).symm
  omega

private lemma coprime_of_factors_lt {a q r₁ r₂ u : ℕ}
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hr₁_le : r₁ ≤ u ^ 4) (hr₂_le : r₂ ≤ u ^ 4)
    (ha : a = r₁ * r₂) (hq : q.Prime) (hq_gt : u ^ 4 < q) :
    Nat.Coprime a q := by
  subst ha
  have hc1 : Nat.Coprime r₁ q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₁.pos (by omega))
  have hc2 : Nat.Coprime r₂ q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₂.pos (by omega))
  exact hc1.mul_left hc2

/-- Friedlander (1989) average Brun-Titchmarsh bound with constant `201/100` for
rough-cofactor moduli `a * q` with `a = r₁ * r₂ ∈ A` and `q ∈ (u^4, x^(251/500))` prime. -/
def H1 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    ∑ a ∈ A, ∑ q ∈ Q,
      (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) ≤
    (201 / 100 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Mertens second theorem upper bound on the shifted prime reciprocal sum over
`(u^4, x^(251/500))`: asymptotically `log((251/500) / (4/13)) = log(1.6315) < 491/1000`. -/
def H2 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (491 / 1000 : ℝ)

theorem main :
    H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨U₁, hU₁⟩ := h1
  obtain ⟨U₂, hU₂⟩ := h2
  refine ⟨max (max U₁ U₂) 2, fun u hu => ?_⟩
  have hu₁ : U₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu₂ : U₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : 2 ≤ u := le_trans (le_max_right _ _) hu
  set x : ℕ := u ^ 13
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
  set Qall : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter Nat.Prime
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  have hx_ge2 : 2 ≤ x := by
    dsimp only [x]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ u ^ 13 := Nat.pow_le_pow_left hu2 13
  have hx_pos_r : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  -- Step 1: Truncate q ∈ Qall to q ∈ Q
  have hQ_sub : Q ⊆ Qall := by
    intro q hq
    obtain ⟨hIoc, hqp, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hIoc, hqp⟩
  have htrunc :
      ∑ a ∈ A, ∑ q ∈ Qall,
        ∑ p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
          Real.log (p : ℝ) =
      ∑ a ∈ A, ∑ q ∈ Q,
        ∑ p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
          Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    symm
    refine Finset.sum_subset hQ_sub fun q hqall hqnot => ?_
    have ⟨hIoc, hqp⟩ := Finset.mem_filter.mp hqall
    have hqge : x ^ 251 ≤ q ^ 500 := by
      by_contra! hlt
      exact hqnot (Finset.mem_filter.mpr ⟨hIoc, hqp, hlt⟩)
    have ha_lo : x ^ 249 < a ^ 500 := (mem_A_props ha).1
    rw [filter_empty_of_ge ha_lo hqge, Finset.sum_empty]
  -- Step 2: Bound Real.log p ≤ Real.log x on (x/2, x]
  have hlog_bound :
      ∑ a ∈ A, ∑ q ∈ Q,
        ∑ p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
          Real.log (p : ℝ) ≤
      Real.log (x : ℝ) * ∑ a ∈ A, ∑ q ∈ Q,
        (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    calc ∑ p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
            Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
            Real.log (x : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpIoc, hpp, _⟩ := Finset.mem_filter.mp hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have hp_le : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hpIoc).2
          exact Real.log_le_log hp_pos hp_le
      _ = Real.log (x : ℝ) *
            (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: Apply H1
  have hBT := hU₁ u hu₁
  have hmul_BT :
      Real.log (x : ℝ) * ∑ a ∈ A, ∑ q ∈ Q,
        (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) ≤
      (201 / 100 : ℝ) * ((x : ℝ) / 2) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    have h1' := mul_le_mul_of_nonneg_left hBT hlogx_pos.le
    have hsimp : Real.log (x : ℝ) * ((201 / 100 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)) =
        (201 / 100 : ℝ) * ((x : ℝ) / 2) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
      have hne : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
      field_simp [hne]
    rwa [hsimp] at h1'
  -- Step 4: Factor ∑_{a ∈ A} ∑_{q ∈ Q} 1 / φ(a * q)
  have htot_factor :
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) =
      (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) *
      (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨_, r₁, r₂, hr₁, hr₂, hr₁_le, hr₂_le, ha_eq⟩ := mem_A_props ha
    obtain ⟨hqIoc, hqp, _⟩ := Finset.mem_filter.mp hq
    have hcop : Nat.Coprime a q :=
      coprime_of_factors_lt hr₁ hr₂ hr₁_le hr₂_le ha_eq hqp (Finset.mem_Ioc.mp hqIoc).1
    rw [Nat.totient_mul hcop, Nat.totient_prime hqp]
    push_cast
    ring
  -- Step 5: Apply H2 and conclude
  have hMert : ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (491 / 1000 : ℝ) := hU₂ u hu₂
  have hSA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  change ∑ a ∈ A, ∑ q ∈ Qall,
      ∑ p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
        Real.log (p : ℝ) ≤
    (99 / 100 : ℝ) * ((x : ℝ) / 2) * ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)
  rw [htrunc]
  calc ∑ a ∈ A, ∑ q ∈ Q,
        ∑ p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
          Real.log (p : ℝ)
      ≤ Real.log (x : ℝ) * ∑ a ∈ A, ∑ q ∈ Q,
          (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) :=
        hlog_bound
    _ ≤ (201 / 100 : ℝ) * ((x : ℝ) / 2) *
          ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := hmul_BT
    _ = (201 / 100 : ℝ) * ((x : ℝ) / 2) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) *
           (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ))) := by rw [htot_factor]
    _ ≤ (201 / 100 : ℝ) * ((x : ℝ) / 2) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (491 / 1000 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hMert hSA_nn
    _ ≤ (99 / 100 : ℝ) * ((x : ℝ) / 2) * ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by
        have hbase_nn : 0 ≤ ((x : ℝ) / 2) * ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by
          positivity
        nlinarith

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1
