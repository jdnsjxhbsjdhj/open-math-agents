import OMAStatements.S_mo_419790
import Mathlib

/-!
# Proof of MathOverflow 419790: Möbius inversion for `π_0(x)` and `Π_0(x)`

1. For any `y < 2`, `π(y) = 0` and `π_0(y) = 0`.
2. For `x > 1` and `α > 0`, for small `ε > 0` the point `(x + ε)^α` lies in `[x^α, ⌊x^α⌋₊ + 1)`
   and `(x - ε)^α` lies in `(⌈x^α⌉₊ - 1, x^α)`, so `(π((x+ε)^α) + π((x-ε)^α)) / 2 = π_0(x^α)`.
   With `α = 1` this is the limit for `π_0(x)`.
3. For any `x > 1`, choosing `M` with `2x < 2^M`, every `y^{1/m}` with `m ≥ M` and `y < 2^M`
   is `< 2`, so `Π(y)` and `Π_0(y)` reduce to finite sums over `1 ≤ m ≤ M` for `y` near `x`;
   step 2 termwise proves the limit for `Π_0(x)`.
4. Expanding `Π_0(x^{1/n})` as a finite sum over `1 ≤ m ≤ M`, substituting
   `(x^{1/n})^{1/m} = x^{1/(nm)}`, grouping pairs `(n, m)` by `d = n * m`, and applying
   `∑_{n ∣ d} μ(n) = [d = 1]` (Mathlib's `μ * ζ = 1`) yields `π_0(x)`.
-/

namespace OMA.P_mo_419790

private noncomputable def pi (y : ℝ) : ℝ :=
  (((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ)

private noncomputable def piM (y : ℝ) : ℝ :=
  (((Finset.range ⌈y⌉₊).filter Nat.Prime).card : ℝ)

private noncomputable def pi0 (y : ℝ) : ℝ := (pi y + piM y) / 2

private noncomputable def rPi (y : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * pi (y ^ ((m + 1 : ℕ) : ℝ)⁻¹)

private noncomputable def rPi0 (y : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * pi0 (y ^ ((m + 1 : ℕ) : ℝ)⁻¹)

private lemma pi_eq_zero_of_lt_two {y : ℝ} (hy : y < 2) : pi y = 0 ∧ pi0 y = 0 := by
  have h : ∀ n ≤ 2, (((Finset.range n).filter Nat.Prime).card : ℝ) = 0 := fun n hn ↦ by
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hpr
    have := hpr.two_le
    have := Finset.mem_range.1 hp
    omega
  have h1 : pi y = 0 := h _ ((Nat.floor_lt' two_ne_zero).2 (by exact_mod_cast hy))
  exact ⟨h1, by rw [pi0, h1, piM, h _ (Nat.ceil_le.2 (by exact_mod_cast hy.le))]; norm_num⟩

private lemma rpow_inv_lt_two {x : ℝ} (hx : 1 < x) {M k : ℕ} (hM : x < (2 : ℝ) ^ M)
    (hk : M ≤ k) : x ^ ((k : ℝ)⁻¹) < 2 := by
  rcases k.eq_zero_or_pos with rfl | h
  · simp
  rw [Real.rpow_inv_lt_iff_of_pos (by linarith) (by norm_num) (by exact_mod_cast h),
    Real.rpow_natCast]
  exact hM.trans_le (pow_le_pow_right₀ (by norm_num) hk)

private lemma rPi_eq_sum {y : ℝ} (hy : 1 < y) {M : ℕ} (hM : y < (2 : ℝ) ^ M) :
    rPi y = ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)⁻¹ * pi (y ^ ((m + 1 : ℕ) : ℝ)⁻¹) :=
  tsum_eq_sum fun m hm ↦ by
    rw [(pi_eq_zero_of_lt_two (rpow_inv_lt_two hy hM (by simp at hm; omega))).1, mul_zero]

private lemma rPi0_eq_sum {y : ℝ} (hy : 1 < y) {M : ℕ} (hM : y < (2 : ℝ) ^ M) :
    rPi0 y = ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)⁻¹ * pi0 (y ^ ((m + 1 : ℕ) : ℝ)⁻¹) :=
  tsum_eq_sum fun m hm ↦ by
    rw [(pi_eq_zero_of_lt_two (rpow_inv_lt_two hy hM (by simp at hm; omega))).2, mul_zero]

private lemma pi_avg_ev {x : ℝ} (hx : 1 < x) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      pi0 (x ^ α) = (pi ((x + ε) ^ α) + pi ((x - ε) ^ α)) / 2 := by
  have hy := Real.one_lt_rpow hx hα
  have e := Nat.le_ceil (x ^ α)
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ (x + ε) ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (x ^ α)) :=
    (((continuous_add_left x).rpow_const fun _ ↦ Or.inr hα.le).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ (x - ε) ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (x ^ α)) :=
    (((continuous_sub_left x).rpow_const fun _ ↦ Or.inr hα.le).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x),
    h1.eventually (gt_mem_nhds (Nat.lt_floor_add_one _)),
    h2.eventually (lt_mem_nhds (by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x ^ α)] :
      (⌈x ^ α⌉₊ : ℝ) - 1 < x ^ α))] with ε hε a b
  have c := Real.rpow_le_rpow (by linarith) (by linarith [hε.1] : x ≤ x + ε) hα.le
  have d := Real.rpow_lt_rpow (by linarith [hε.2]) (by linarith [hε.1] : x - ε < x) hα
  have f1 : ⌊(x + ε) ^ α⌋₊ = ⌊x ^ α⌋₊ :=
    Nat.floor_eq_on_Ico _ _ ⟨(Nat.floor_le (by linarith)).trans c, a⟩
  have f2 : ⌊(x - ε) ^ α⌋₊ + 1 = ⌈x ^ α⌉₊ := by
    rw [← Nat.floor_add_one (by linarith), Nat.floor_eq_iff (by linarith)]
    constructor <;> linarith
  simp only [pi0, pi, piM, f1, f2]

private lemma pi_tendsto_avg {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto (fun ε : ℝ ↦ (pi (x + ε) + pi (x - ε)) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pi0 x)) :=
  tendsto_const_nhds.congr' (by simpa [Filter.EventuallyEq] using pi_avg_ev hx one_pos)

private lemma rPi_tendsto_avg {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto (fun ε : ℝ ↦ (rPi (x + ε) + rPi (x - ε)) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rPi0 x)) := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * x) one_lt_two
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x - 1),
    (Filter.eventually_all_finset (Finset.range M)).2 fun m _ ↦
      pi_avg_ev hx (α := ((m + 1 : ℕ) : ℝ)⁻¹) (by positivity)] with ε hε h
  rw [rPi0_eq_sum hx (by linarith : x < 2 ^ M),
    rPi_eq_sum (by linarith [hε.1]) (by linarith [hε.2] : x + ε < 2 ^ M),
    rPi_eq_sum (by linarith [hε.2]) (by linarith [hε.1] : x - ε < 2 ^ M),
    ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [h m hm]; ring

private lemma mobius_inversion {x : ℝ} (hx : 1 < x) :
    pi0 x = ∑' n : ℕ,
      (ArithmeticFunction.moebius (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) *
        rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hM; linarith)
  have htrunc : (∑' n : ℕ,
      (ArithmeticFunction.moebius (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) *
        rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹)) =
      ∑ n ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) *
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ * pi0 (x ^ ((n * m : ℕ) : ℝ)⁻¹) := by
    have hreidx : ∀ (f : ℕ → ℝ), ∑ i ∈ Finset.range M, f (i + 1) = ∑ k ∈ Finset.Icc 1 M, f k :=
      fun f ↦ by
        refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i _ j _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
        have hlt := rpow_inv_lt_two hx hM (by simp at hn; omega : M ≤ n + 1)
        have hz : rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) = 0 := (tsum_congr fun m ↦ by
          rw [(pi_eq_zero_of_lt_two (rpow_inv_lt_two (Real.one_lt_rpow hx (by positivity))
            (by rwa [pow_one]) (by omega : 1 ≤ m + 1))).2, mul_zero]).trans tsum_zero
        rw [hz, mul_zero],
      hreidx (fun n ↦ (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) * rPi0 (x ^ (n : ℝ)⁻¹))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [rPi0_eq_sum (Real.one_lt_rpow hx (inv_pos.2 (by exact_mod_cast hn.1)))
        ((Real.rpow_le_self_of_one_le hx.le (inv_le_one_of_one_le₀ (by exact_mod_cast hn.1))).trans_lt
          hM),
      hreidx (fun m ↦ (m : ℝ)⁻¹ * pi0 ((x ^ (n : ℝ)⁻¹) ^ (m : ℝ)⁻¹))]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Real.rpow_mul (by linarith), ← mul_inv, Nat.cast_mul]
  have hprod :
      ∑ n ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) *
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ * pi0 (x ^ ((n * m : ℕ) : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 M,
        (∑ n ∈ d.divisors, (ArithmeticFunction.moebius n : ℝ)) *
          ((d : ℝ)⁻¹ * pi0 (x ^ (d : ℝ)⁻¹)) := by
    have hL :
        ∑ n ∈ Finset.Icc 1 M,
          (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) *
            ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ * pi0 (x ^ ((n * m : ℕ) : ℝ)⁻¹) =
        ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 ≤ M),
          (ArithmeticFunction.moebius p.1 : ℝ) * (((p.1 * p.2 : ℕ) : ℝ)⁻¹ *
            pi0 (x ^ ((p.1 * p.2 : ℕ) : ℝ)⁻¹)) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with h
      · rw [div_eq_mul_inv, Nat.cast_mul, mul_inv]; ring
      · rw [(pi_eq_zero_of_lt_two (rpow_inv_lt_two hx hM (by omega))).2, mul_zero, mul_zero]
    rw [hL]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩,
        ⟨⟨p.2, rfl⟩, (Nat.mul_pos hp.1.1.1 hp.1.2.1).ne'⟩⟩
    · intro p1 hp1 p2 hp2 hEq
      have hd : p1.1 * p1.2 = p2.1 * p2.2 := congr_arg Sigma.fst hEq
      have hn : p1.1 = p2.1 := congr_arg Sigma.snd hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
      exact Prod.ext hn (Nat.eq_of_mul_eq_mul_left hp1.1.1.1 (by rw [← hn] at hd; exact hd))
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hs
      have hpos_n : 0 < s.2 := Nat.pos_of_ne_zero (fun h0 ↦ by
        rcases hs.2.1 with ⟨q, hq⟩; rw [h0, zero_mul] at hq; omega)
      have hpos_m : 0 < s.1 / s.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hs.2.1) hpos_n
      refine ⟨(s.2, s.1 / s.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hmul : s.2 * (s.1 / s.2) = s.1 := Nat.mul_div_cancel' hs.2.1
        refine ⟨⟨⟨hpos_n, by nlinarith⟩, ⟨hpos_m, by nlinarith⟩⟩, by rw [hmul]; exact hs.1.2⟩
      · exact Sigma.ext (Nat.mul_div_cancel' hs.2.1) (heq_of_eq rfl)
    · intro _ _; rfl
  rw [htrunc, hprod]
  have h : ∀ d : ℕ, ∑ n ∈ d.divisors, (ArithmeticFunction.moebius n : ℝ) = if d = 1 then 1 else 0 :=
    fun d ↦ by
      rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      split_ifs <;> simp
  simp [h, ite_mul, hM_pos]

end OMA.P_mo_419790

theorem OMA.solution : type_of% @OMA.S_mo_419790.main :=
  fun _ hx ↦
    ⟨OMA.P_mo_419790.pi_tendsto_avg hx,
     OMA.P_mo_419790.rPi_tendsto_avg hx,
     OMA.P_mo_419790.mobius_inversion hx⟩
