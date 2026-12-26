import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_mo_365621_R1_H3_R1_H2_R1.H2:
Vinogradov-Vaughan minor-arc L^infty bound for the bulk odd-prime exponential sum.

For N = 2 * n sufficiently large, Q = floor(N^(1/16)), Q < q <= N / Q, gcd(a, q) = 1,
and |alpha - a / q| <= 1 / q^2, we prove
  bulkCosSum n alpha ^ 2 + bulkSinSum n alpha ^ 2 <= N^(63/32).

Proof structure (Vaughan 1977):
  1. Elementary harmonic-sum and divisor second-moment bound
       sum_{m <= X} tau(m)^2 <= X * (log X + 1)^3.
  2. Distance-to-nearest-integer geometric series bound and Vaughan Lemma 2.2:
       sum_{1 <= h <= H} geoBound L (h * alpha) <= 27 * H * L / q + 4 * (H + q) * (log q + 1).
  3. Exact Vaughan identity decomposing sum_{1 <= m <= M} Lambda(m) e(m * alpha) into
     S0 + S1 - S2 - S3 at parameters U = V = floor(N^(1/4)).
  4. Dyadic Type I bounds on S1, S2 and Cauchy-Schwarz Type II bound on S3, yielding
     O(N^(31/32) * (log N)^4) = o(N^(63/64)), hence squared norm <= N^(63/32) for large n.
-/

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H2

open Filter Asymptotics
open scoped BigOperators Topology

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def bulkCosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
    Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkSinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
    Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

private lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

section Divisors

private lemma sum_inv_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma card_divisors_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro t ht
    rw [Nat.mem_divisors] at ht
    rcases ht with ⟨hdvd, _⟩
    set u : ℕ := Nat.gcd t a
    set v : ℕ := t / u
    have hu_dvd_t : u ∣ t := Nat.gcd_dvd_left t a
    have hu_dvd_a : u ∣ a := Nat.gcd_dvd_right t a
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_right t ha
    have huv : u * v = t := Nat.mul_div_cancel' hu_dvd_t
    have hcop : Nat.Coprime v (a / u) := Nat.coprime_div_gcd_div_gcd hu_pos
    have ha_eq : u * (a / u) = a := Nat.mul_div_cancel' hu_dvd_a
    have hvdvd_mul : v ∣ (a / u) * b := by
      have h1 : u * v ∣ u * ((a / u) * b) := by
        calc u * v = t := huv
          _ ∣ a * b := hdvd
          _ = u * ((a / u) * b) := by rw [← mul_assoc, ha_eq]
      exact (Nat.mul_dvd_mul_iff_left hu_pos).mp h1
    have hv_dvd_b : v ∣ b := hcop.dvd_of_dvd_mul_left hvdvd_mul
    rw [Finset.mem_image]
    refine ⟨(u, v), ?_, huv⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨hu_dvd_a, ha.ne'⟩, ⟨hv_dvd_b, hb.ne'⟩⟩
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

private lemma sum_divisors_swap {R : Type*} [AddCommMonoid R] (Y : ℕ) (f : ℕ → ℕ → R) :
    ∑ m ∈ Finset.Icc 1 Y, ∑ d ∈ m.divisors, f d (m / d) =
      ∑ d ∈ Finset.Icc 1 Y, ∑ k ∈ Finset.Icc 1 (Y / d), f d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hm1, hmY⟩, hdvd, hm0⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hk_eq : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    refine ⟨⟨hd_pos, le_trans hd_le hmY⟩, ?_, ?_⟩
    · exact Nat.div_pos hd_le hd_pos
    · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hk_eq]; exact hmY)
  · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hd, hk⟩
    subst hd
    have h1 : d₁ * (m₁ / d₁) = m₁ := Nat.mul_div_cancel' hp₁.2.1
    have h2 : d₁ * (m₂ / d₁) = m₂ := Nat.mul_div_cancel' hp₂.2.1
    have hm : m₁ = m₂ := by rw [← h1, ← h2, hk]
    subst hm
    rfl
  · rintro ⟨d, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, ⟨hk1, hkY⟩⟩
    have hdk_le : d * k ≤ Y := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hkY
      linarith
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    refine ⟨⟨d * k, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hdk_pos, hdk_le⟩, dvd_mul_right d k, by omega⟩
    · simp [Nat.mul_div_cancel_left k (by omega : 0 < d)]
  · rintro ⟨m, d⟩ _
    rfl

private lemma sum_divisors_card_le (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) ≤ (Y : ℝ) * (Real.log (Y : ℝ) + 1) := by
  have h1 : ∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ) := by
    have hswap := sum_divisors_swap Y (fun _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at hswap
    convert hswap using 2 with d
    have hcard : Y / d + 1 - 1 = Y / d := Nat.add_sub_cancel (Y / d) 1
    rw [hcard]
  rw [h1]
  calc ∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 Y, (Y : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [Finset.mem_Icc] at hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        rw [mul_one_div, le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self Y d
    _ = (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (Y : ℝ) * (Real.log (Y : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_log_add_one Y hY) (Nat.cast_nonneg Y)

private lemma sum_divisors_card_div_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 2 := by
  have h1 : ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) =
      ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X / a), (1 : ℝ) / ((a : ℝ) * (b : ℝ)) := by
    have hswap := sum_divisors_swap X (fun a b => (1 : ℝ) / ((a : ℝ) * (b : ℝ)))
    rw [← hswap]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    have hterm : ∀ a ∈ d.divisors, (1 : ℝ) / ((a : ℝ) * ((d / a : ℕ) : ℝ)) = (1 : ℝ) / (d : ℝ) := by
      intro a ha
      rw [Nat.mem_divisors] at ha
      have hmul : (a : ℝ) * ((d / a : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Nat.mul_div_cancel' ha.1
      rw [hmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [h1]
  calc ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X / a), (1 : ℝ) / ((a : ℝ) * (b : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X, ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        simp only [Finset.mem_Icc] at ha
        have hsub : Finset.Icc 1 (X / a) ⊆ Finset.Icc 1 X :=
          Finset.Icc_subset_Icc_right (Nat.div_le_self X a)
        calc ∑ b ∈ Finset.Icc 1 (X / a), (1 : ℝ) / ((a : ℝ) * (b : ℝ))
            = ∑ b ∈ Finset.Icc 1 (X / a), ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
              refine Finset.sum_congr rfl fun b _ => ?_; ring
          _ ≤ ∑ b ∈ Finset.Icc 1 X, ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity
    _ = (∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (b : ℝ)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / (a : ℝ)) ^ 2 := (sq _).symm
    _ ≤ (Real.log (X : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_nonneg fun a _ => by positivity
        exact pow_le_pow_left₀ hnn (sum_inv_le_log_add_one X hX) 2

private lemma sum_divisors_card_sq_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, (m.divisors.card : ℝ) ^ 2 ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
  have h1 : ∑ m ∈ Finset.Icc 1 X, (m.divisors.card : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / d), ((d * k).divisors.card : ℝ) := by
    have hswap := sum_divisors_swap X (fun d k => ((d * k).divisors.card : ℝ))
    rw [← hswap]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hterm : ∀ d ∈ m.divisors, ((d * (m / d)).divisors.card : ℝ) = (m.divisors.card : ℝ) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Nat.mul_div_cancel' hd.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, sq]
  rw [h1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))
    linarith
  calc ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / d), ((d * k).divisors.card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 X,
          (d.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 (X / d), (k.divisors.card : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [Finset.mem_Icc] at hd
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        exact_mod_cast card_divisors_mul_le d k (by omega) (by omega)
    _ ≤ ∑ d ∈ Finset.Icc 1 X,
          (d.divisors.card : ℝ) * (((X : ℝ) / (d : ℝ)) * (Real.log (X : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [Finset.mem_Icc] at hd
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hXd_pos : 1 ≤ X / d := Nat.div_pos hd.2 (by omega)
        have hXd_le_X : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self X d
        have hlog_le : Real.log ((X / d : ℕ) : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
          have hle : Real.log ((X / d : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hXd_pos) (by exact_mod_cast Nat.div_le_self X d)
          linarith
        calc ∑ k ∈ Finset.Icc 1 (X / d), (k.divisors.card : ℝ)
            ≤ ((X / d : ℕ) : ℝ) * (Real.log ((X / d : ℕ) : ℝ) + 1) :=
              sum_divisors_card_le (X / d) hXd_pos
          _ ≤ ((X : ℝ) / (d : ℝ)) * (Real.log (X : ℝ) + 1) :=
              mul_le_mul hXd_le_X hlog_le (by
                have := Real.log_nonneg (by exact_mod_cast hXd_pos : (1 : ℝ) ≤ ((X / d : ℕ) : ℝ))
                linarith) (by positivity)
    _ = (X : ℝ) * (Real.log (X : ℝ) + 1) * ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divisors_card_div_le X hX) (by positivity)
    _ = (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by ring

end Divisors

section GeoSum

private noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

private lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

private lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

private lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  rcases lt_trichotomy k (round x) with hlt | rfl | hgt
  · have h1 : (k : ℝ) + 1 ≤ (round x : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have h2 : -(1 / 2 : ℝ) ≤ x - (round x : ℝ) := (abs_le.mp hhalf).1
    have h3 : (1 / 2 : ℝ) ≤ x - (k : ℝ) := by linarith
    have h4 : |x - (k : ℝ)| = x - (k : ℝ) := abs_of_nonneg (by linarith)
    linarith
  · exact le_rfl
  · have h1 : (round x : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have h2 : x - (round x : ℝ) ≤ 1 / 2 := (abs_le.mp hhalf).2
    have h3 : (1 / 2 : ℝ) ≤ (k : ℝ) - x := by linarith
    have h4 : |x - (k : ℝ)| = (k : ℝ) - x := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    linarith

private lemma distInt_add_int (x : ℝ) (m : ℤ) : distInt (x + (m : ℝ)) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (x + (m : ℝ)) (round x + m)
    push_cast at h
    simp only [distInt, add_sub_add_right_eq_sub] at h
    exact h
  · have h := distInt_le_abs_sub_int x (round (x + (m : ℝ)) - m)
    push_cast at h
    have heq : x - ((round (x + (m : ℝ)) : ℝ) - (m : ℝ)) = x + (m : ℝ) - (round (x + (m : ℝ)) : ℝ) := by
      ring
    rw [heq] at h
    exact h

private lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-round x)
    push_cast at h
    have heq : |-x - -(round x : ℝ)| = |x - (round x : ℝ)| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [heq] at h
    exact h
  · have h := distInt_le_abs_sub_int x (-round (-x))
    push_cast at h
    have heq : |x - -(round (-x) : ℝ)| = |-x - (round (-x) : ℝ)| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [heq] at h
    exact h

private lemma abs_le_distInt_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |x| ≤ distInt x := by
  unfold distInt
  set k : ℤ := round x
  rcases lt_trichotomy k 0 with hlt | h0 | hgt
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hx1 : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
    have hpos : (1 / 2 : ℝ) ≤ x - (k : ℝ) := by linarith
    calc |x| ≤ 1 / 2 := hx
      _ ≤ x - (k : ℝ) := hpos
      _ ≤ |x - (k : ℝ)| := le_abs_self _
  · rw [h0]
    simp
  · have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hx2 : x ≤ 1 / 2 := (abs_le.mp hx).2
    have hpos : (1 / 2 : ℝ) ≤ (k : ℝ) - x := by linarith
    calc |x| ≤ 1 / 2 := hx
      _ ≤ (k : ℝ) - x := hpos
      _ ≤ |(k : ℝ) - x| := le_abs_self _
      _ = |x - (k : ℝ)| := abs_sub_comm _ _

private noncomputable def geoBound (L : ℝ) (β : ℝ) : ℝ :=
  if distInt β = 0 then L else min L (1 / (2 * distInt β))

private lemma geoBound_nonneg {L : ℝ} (hL : 0 ≤ L) (β : ℝ) : 0 ≤ geoBound L β := by
  unfold geoBound
  split_ifs with h
  · exact hL
  · have hpos : 0 < distInt β := lt_of_le_of_ne (distInt_nonneg β) (Ne.symm h)
    exact le_min hL (by positivity)

private lemma geoBound_le_left (L : ℝ) (β : ℝ) : geoBound L β ≤ L := by
  unfold geoBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma geoBound_le_inv (L : ℝ) {β : ℝ} (h : 0 < distInt β) :
    geoBound L β ≤ 1 / (2 * distInt β) := by
  unfold geoBound
  rw [if_neg h.ne']
  exact min_le_right _ _

private lemma geoBound_neg (L : ℝ) (β : ℝ) : geoBound L (-β) = geoBound L β := by
  unfold geoBound
  rw [distInt_neg]

private lemma norm_eC_sub_one_ge (β : ℝ) : 4 * distInt β ≤ ‖eC β - 1‖ := by
  set t : ℝ := β - (round β : ℝ)
  have ht_abs : |t| = distInt β := rfl
  have ht_le : |t| ≤ 1 / 2 := distInt_le_half β
  have he_eq : eC β = eC t := by
    have hβ : β = t + (round β : ℝ) := by simp [t]
    rw [hβ, eC_add, eC_int, mul_one]
  rw [he_eq]
  have hnorm_eq : ‖eC t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    have hfac : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
      rw [mul_sub, ← eC_add, ← eC_add]
      have h1 : t / 2 + t / 2 = t := by ring
      have h2 : t / 2 + -(t / 2) = 0 := by ring
      rw [h1, h2]
      simp [eC]
    have hsin : eC (t / 2) - eC (-(t / 2)) = ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      unfold eC
      have harg1 : 2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have harg2 : 2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hfac, norm_mul, norm_eC, one_mul, hsin, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hnorm_eq]
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg]
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      have : t ≤ 1 / 2 := by linarith [abs_of_nonneg ht0]
      nlinarith [Real.pi_pos]
    · rw [abs_of_nonpos ht0, mul_neg, Real.sin_neg]
      have hnt : 0 ≤ -t := by linarith
      have hle : -t ≤ 1 / 2 := by linarith [abs_of_nonpos ht0]
      have hnn : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hneg : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (-t)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_nonneg hnn]
      ring
  rw [hsin_abs]
  have hpi_t : 0 ≤ Real.pi * |t| := by positivity
  have hpi_t_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_lb := Real.mul_le_sin hpi_t hpi_t_le
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_pos.ne']
  rw [hsimp] at hsin_lb
  rw [← ht_abs]
  linarith

private lemma norm_sum_exp_Icc_le_geoBound (A B : ℕ) (L : ℝ)
    (hL : ((Finset.Icc A B).card : ℝ) ≤ L) (β : ℝ) :
    ‖∑ m ∈ Finset.Icc A B, eC ((m : ℝ) * β)‖ ≤ geoBound L β := by
  have htriv : ‖∑ m ∈ Finset.Icc A B, eC ((m : ℝ) * β)‖ ≤ L := by
    calc ‖∑ m ∈ Finset.Icc A B, eC ((m : ℝ) * β)‖
        ≤ ∑ m ∈ Finset.Icc A B, ‖eC ((m : ℝ) * β)‖ := norm_sum_le _ _
      _ = ((Finset.Icc A B).card : ℝ) := by
          simp [norm_eC]
      _ ≤ L := hL
  unfold geoBound
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < distInt β := lt_of_le_of_ne (distInt_nonneg β) (Ne.symm h0)
    by_cases hAB : B < A
    · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
    · have hle : A ≤ B := by omega
      have htele : (eC β - 1) * ∑ m ∈ Finset.Icc A B, eC ((m : ℝ) * β) =
          eC (((B + 1 : ℕ) : ℝ) * β) - eC ((A : ℝ) * β) := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have hshift : ∑ m ∈ Finset.Icc A B, eC β * eC ((m : ℝ) * β) =
            ∑ m ∈ Finset.Icc (A + 1) (B + 1), eC ((m : ℝ) * β) := by
          refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_Icc] at hm ⊢
            omega
          · intro m₁ _ m₂ _ h
            omega
          · intro m hm
            simp only [Finset.mem_Icc] at hm
            refine ⟨m - 1, ?_, by omega⟩
            simp only [Finset.mem_Icc]
            omega
          · intro m _
            rw [← eC_add]
            congr 1
            push_cast
            ring
        rw [hshift]
        have hleft : Finset.Icc (A + 1) (B + 1) = insert (B + 1) (Finset.Icc (A + 1) B) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hright : Finset.Icc A B = insert A (Finset.Icc (A + 1) B) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : B + 1 ∉ Finset.Icc (A + 1) B := by simp only [Finset.mem_Icc]; omega
        have hnot2 : A ∉ Finset.Icc (A + 1) B := by simp only [Finset.mem_Icc]; omega
        rw [hleft, hright, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
        ring
      have hmul_le : ‖eC β - 1‖ * ‖∑ m ∈ Finset.Icc A B, eC ((m : ℝ) * β)‖ ≤ 2 := by
        rw [← norm_mul, htele]
        calc ‖eC (((B + 1 : ℕ) : ℝ) * β) - eC ((A : ℝ) * β)‖
            ≤ ‖eC (((B + 1 : ℕ) : ℝ) * β)‖ + ‖eC ((A : ℝ) * β)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_eC, norm_eC]; norm_num
      have hlb : 4 * distInt β ≤ ‖eC β - 1‖ := norm_eC_sub_one_ge β
      have h4 : 4 * distInt β * ‖∑ m ∈ Finset.Icc A B, eC ((m : ℝ) * β)‖ ≤ 2 :=
        le_trans (mul_le_mul_of_nonneg_right hlb (norm_nonneg _)) hmul_le
      rw [le_div_iff₀ (by positivity)]
      linarith

private lemma norm_sum_log_exp_le (X : ℕ) (hX : 1 ≤ X) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 X, (Real.log (n : ℝ) : ℂ) * eC ((n : ℝ) * β)‖ ≤
      Real.log (X : ℝ) * geoBound (X : ℝ) β := by
  have hlog_tele : ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) = ∑ k ∈ Finset.Icc 2 n, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        simp
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnot, ← ih hm1]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        ring
  have hab :
      ∑ n ∈ Finset.Icc 1 X, (Real.log (n : ℝ) : ℂ) * eC ((n : ℝ) * β) =
        ∑ k ∈ Finset.Icc 2 X,
          ((Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc k X, eC ((n : ℝ) * β) := by
    have h1 : ∑ n ∈ Finset.Icc 1 X, (Real.log (n : ℝ) : ℂ) * eC ((n : ℝ) * β) =
        ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 2 X,
          if k ≤ n then
            ((Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) * eC ((n : ℝ) * β)
          else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      rw [hlog_tele n hn.1, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 2 X).filter (fun k => k ≤ n) = Finset.Icc 2 n := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (Finset.Icc 1 X).filter (fun n => k ≤ n) = Finset.Icc k X := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
  rw [hab]
  calc ‖∑ k ∈ Finset.Icc 2 X,
          ((Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc k X, eC ((n : ℝ) * β)‖
      ≤ ∑ k ∈ Finset.Icc 2 X,
          ‖((Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc k X, eC ((n : ℝ) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 2 X,
          (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) * geoBound (X : ℝ) β := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hdiff_nn : 0 ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
          have hle := Real.log_le_log
            (show (0 : ℝ) < ((k - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 0 < k - 1))
            (show ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : k - 1 ≤ k))
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
        refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
        have hcard : ((Finset.Icc k X).card : ℝ) ≤ (X : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : X + 1 - k ≤ X)
        exact norm_sum_exp_Icc_le_geoBound k X (X : ℝ) hcard β
    _ = (∑ k ∈ Finset.Icc 2 X, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) *
          geoBound (X : ℝ) β := (Finset.sum_mul _ _ _).symm
    _ = Real.log (X : ℝ) * geoBound (X : ℝ) β := by rw [← hlog_tele X hX]

private lemma sum_geoBound_block_le {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (j : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∑ r ∈ Finset.Icc 1 q, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤
      9 * L + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  set θ : ℝ := α - (a : ℝ) / (q : ℝ)
  have hθ : |θ| ≤ 1 / (q : ℝ) ^ 2 := hα
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set k₀ : ℤ := round ((j : ℝ) * (q : ℝ) ^ 2 * θ)
  set η : ℝ := (j : ℝ) * (q : ℝ) ^ 2 * θ - (k₀ : ℝ)
  have hη : |η| ≤ 1 / 2 := abs_sub_round _
  set b : ℕ → ℕ := fun r => (((a : ℤ) * (r : ℤ) + k₀) % (q : ℤ)).toNat
  set s : ℕ → ℤ := fun x => if 2 * x ≤ q then (x : ℤ) else (x : ℤ) - (q : ℤ)
  have hb_lt : ∀ r, b r < q := by
    intro r
    have hq_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hmod_lt : ((a : ℤ) * (r : ℤ) + k₀) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq_z
    have hmod_nn : 0 ≤ ((a : ℤ) * (r : ℤ) + k₀) % (q : ℤ) := Int.emod_nonneg _ hq_z.ne'
    have hb_z : (b r : ℤ) = ((a : ℤ) * (r : ℤ) + k₀) % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
    omega
  have hb_inj : Set.InjOn b (Finset.Icc 1 q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
    have hq_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn1 : 0 ≤ ((a : ℤ) * (r₁ : ℤ) + k₀) % (q : ℤ) := Int.emod_nonneg _ hq_z.ne'
    have hnn2 : 0 ≤ ((a : ℤ) * (r₂ : ℤ) + k₀) % (q : ℤ) := Int.emod_nonneg _ hq_z.ne'
    have hmod_eq : ((a : ℤ) * (r₁ : ℤ) + k₀) % (q : ℤ) = ((a : ℤ) * (r₂ : ℤ) + k₀) % (q : ℤ) := by
      have h1 : (b r₁ : ℤ) = ((a : ℤ) * (r₁ : ℤ) + k₀) % (q : ℤ) := Int.toNat_of_nonneg hnn1
      have h2 : (b r₂ : ℤ) = ((a : ℤ) * (r₂ : ℤ) + k₀) % (q : ℤ) := Int.toNat_of_nonneg hnn2
      rw [← h1, ← h2, heq]
    have hdvd : (q : ℤ) ∣ (a : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have h1 := Int.mul_ediv_add_emod ((a : ℤ) * (r₁ : ℤ) + k₀) (q : ℤ)
      have h2 := Int.mul_ediv_add_emod ((a : ℤ) * (r₂ : ℤ) + k₀) (q : ℤ)
      refine ⟨((a : ℤ) * (r₁ : ℤ) + k₀) / (q : ℤ) - ((a : ℤ) * (r₂ : ℤ) + k₀) / (q : ℤ), ?_⟩
      linarith
    have hcop_z : IsCoprime (a : ℤ) (q : ℤ) :=
      (Int.isCoprime_iff_gcd_eq_one).mpr (by simpa using Nat.coprime_iff_gcd_eq_one.mp hcop)
    have hdvd_r : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := hcop_z.symm.dvd_of_dvd_mul_left hdvd
    rcases hdvd_r with ⟨t, ht⟩
    have hbd1 : -(q : ℤ) < (r₁ : ℤ) - (r₂ : ℤ) := by omega
    have hbd2 : (r₁ : ℤ) - (r₂ : ℤ) < (q : ℤ) := by omega
    have ht0 : t = 0 := by nlinarith
    subst ht0
    simp at ht
    omega
  set G : Finset ℕ := (Finset.Icc 1 q).filter (fun r => 3 ≤ (s (b r)).natAbs ∧ 2 * (s (b r)).natAbs + 3 ≤ q)
  set B : Finset ℕ := (Finset.Icc 1 q).filter (fun r => ¬ (3 ≤ (s (b r)).natAbs ∧ 2 * (s (b r)).natAbs + 3 ≤ q))
  have hsplit : ∑ r ∈ Finset.Icc 1 q, geoBound L (((j * q + r : ℕ) : ℝ) * α) =
      (∑ r ∈ B, geoBound L (((j * q + r : ℕ) : ℝ) * α)) +
      (∑ r ∈ G, geoBound L (((j * q + r : ℕ) : ℝ) * α)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hB_card : B.card ≤ 9 := by
    set BadX : Finset ℕ := Finset.Icc 0 2 ∪ Finset.Icc (q - 2) (q - 1) ∪ Finset.Icc ((q - 2) / 2) ((q + 2) / 2)
    have himg : B.image b ⊆ BadX := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨r, hrB, rfl⟩ := hx
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hrB
      have hlt : b r < q := hb_lt r
      simp only [BadX, Finset.mem_union, Finset.mem_Icc]
      by_cases h2 : 2 * b r ≤ q
      · have hs : (s (b r)).natAbs = b r := by
          simp only [s, if_pos h2, Int.natAbs_natCast]
        rw [hs] at hrB
        by_cases h3 : b r ≤ 2
        · exact Or.inl (Or.inl ⟨Nat.zero_le _, h3⟩)
        · exact Or.inr ⟨by omega, by omega⟩
      · have hs : (s (b r)).natAbs = q - b r := by
          simp only [s, if_neg h2]
          omega
        rw [hs] at hrB
        by_cases h3 : q - b r ≤ 2
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr ⟨by omega, by omega⟩
    have hcard_eq : (B.image b).card = B.card :=
      Finset.card_image_of_injOn (hb_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have hBad_card : BadX.card ≤ 9 := by
      have c1 : (Finset.Icc 0 2).card = 3 := by decide
      have c2 : (Finset.Icc (q - 2) (q - 1)).card ≤ 2 := by rw [Nat.card_Icc]; omega
      have c3 : (Finset.Icc ((q - 2) / 2) ((q + 2) / 2)).card ≤ 3 := by rw [Nat.card_Icc]; omega
      calc BadX.card
          ≤ (Finset.Icc 0 2 ∪ Finset.Icc (q - 2) (q - 1)).card +
              (Finset.Icc ((q - 2) / 2) ((q + 2) / 2)).card := Finset.card_union_le _ _
        _ ≤ (Finset.Icc 0 2).card + (Finset.Icc (q - 2) (q - 1)).card +
              (Finset.Icc ((q - 2) / 2) ((q + 2) / 2)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 9 := by omega
    calc B.card = (B.image b).card := hcard_eq.symm
      _ ≤ BadX.card := Finset.card_le_card himg
      _ ≤ 9 := hBad_card
  have hB_sum : ∑ r ∈ B, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤ 9 * L := by
    calc ∑ r ∈ B, geoBound L (((j * q + r : ℕ) : ℝ) * α)
        ≤ ∑ _r ∈ B, L := Finset.sum_le_sum fun r _ => geoBound_le_left L _
      _ = (B.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) hL
  have hG_term : ∀ r ∈ G,
      geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤ (q : ℝ) / ((s (b r)).natAbs : ℝ) := by
    intro r hrG
    simp only [G, Finset.mem_filter, Finset.mem_Icc] at hrG
    rcases hrG with ⟨⟨hr1, hrq⟩, hs3, hs_hi⟩
    have hq_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hdiv_mod : (q : ℤ) * (((a : ℤ) * (r : ℤ) + k₀) / (q : ℤ)) +
        (((a : ℤ) * (r : ℤ) + k₀) % (q : ℤ)) = (a : ℤ) * (r : ℤ) + k₀ :=
      Int.mul_ediv_add_emod _ _
    have hnn : 0 ≤ ((a : ℤ) * (r : ℤ) + k₀) % (q : ℤ) := Int.emod_nonneg _ hq_z.ne'
    have hb_z : (b r : ℤ) = ((a : ℤ) * (r : ℤ) + k₀) % (q : ℤ) := Int.toNat_of_nonneg hnn
    set m_int : ℤ := (a : ℤ) * (j : ℤ) + (((a : ℤ) * (r : ℤ) + k₀) / (q : ℤ)) +
        (if 2 * b r ≤ q then 0 else 1)
    have hshift : (((j * q + r : ℕ) : ℝ) * α) =
        ((s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ) / (q : ℝ) + (m_int : ℝ) := by
      have hα_eq : α = (a : ℝ) / (q : ℝ) + θ := by simp [θ]
      have hη_eq : (j : ℝ) * (q : ℝ) ^ 2 * θ = (k₀ : ℝ) + η := by simp [η]
      have hsb : (s (b r) : ℝ) + (if 2 * b r ≤ q then (0 : ℝ) else (q : ℝ)) = (b r : ℝ) := by
        unfold s
        split_ifs <;> push_cast <;> ring
      have hdm_r : (q : ℝ) * ((((a : ℤ) * (r : ℤ) + k₀) / (q : ℤ) : ℤ) : ℝ) + (b r : ℝ) =
          (a : ℝ) * (r : ℝ) + (k₀ : ℝ) := by
        rw [← hb_z] at hdiv_mod
        exact_mod_cast hdiv_mod
      have hm_r : (m_int : ℝ) = (a : ℝ) * (j : ℝ) + ((((a : ℤ) * (r : ℤ) + k₀) / (q : ℤ) : ℤ) : ℝ) +
          (if 2 * b r ≤ q then (0 : ℝ) else 1) := by
        simp only [m_int, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        split_ifs <;> simp
      rw [hα_eq, hm_r]
      push_cast
      have h1 : ((j : ℝ) * (q : ℝ) + (r : ℝ)) * ((a : ℝ) / (q : ℝ) + θ) =
          (a : ℝ) * (j : ℝ) + ((a : ℝ) * (r : ℝ) + (j : ℝ) * (q : ℝ) ^ 2 * θ + (q : ℝ) * (r : ℝ) * θ) / (q : ℝ) := by
        field_simp [hq_pos.ne']
        ring
      rw [h1, hη_eq]
      have h2 : (a : ℝ) * (r : ℝ) + ((k₀ : ℝ) + η) + (q : ℝ) * (r : ℝ) * θ =
          ((s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ) +
            (q : ℝ) * (((((a : ℤ) * (r : ℤ) + k₀) / (q : ℤ) : ℤ) : ℝ) +
              (if 2 * b r ≤ q then (0 : ℝ) else 1)) := by
        split_ifs at hsb ⊢ <;> linarith
      rw [h2]
      field_simp [hq_pos.ne']
      ring
    have hqrθ : |(q : ℝ) * (r : ℝ) * θ| ≤ 1 := by
      have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q), abs_of_nonneg (Nat.cast_nonneg r)]
      calc (q : ℝ) * (r : ℝ) * |θ|
          ≤ (q : ℝ) * (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg q)) hθ (abs_nonneg _) (by positivity)
        _ = 1 := by field_simp [hq_pos.ne']
    have herr : |η + (q : ℝ) * (r : ℝ) * θ| ≤ 3 / 2 := by
      calc |η + (q : ℝ) * (r : ℝ) * θ|
          ≤ |η| + |(q : ℝ) * (r : ℝ) * θ| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 := add_le_add hη hqrθ
        _ = 3 / 2 := by norm_num
    have hs_abs : |(s (b r) : ℝ)| = ((s (b r)).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hnum_hi : |(s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ| ≤ (q : ℝ) / 2 := by
      have h1 : |(s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ| ≤
          |(s (b r) : ℝ)| + |η + (q : ℝ) * (r : ℝ) * θ| := by
        have : (s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ =
            (s (b r) : ℝ) + (η + (q : ℝ) * (r : ℝ) * θ) := by ring
        rw [this]
        exact abs_add_le _ _
      have hhi_r : 2 * ((s (b r)).natAbs : ℝ) + 3 ≤ (q : ℝ) := by exact_mod_cast hs_hi
      linarith
    have hnum_lo : ((s (b r)).natAbs : ℝ) / 2 ≤ |(s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ| := by
      have h1 : |(s (b r) : ℝ)| ≤ |(s (b r) : ℝ) + (η + (q : ℝ) * (r : ℝ) * θ)| + |η + (q : ℝ) * (r : ℝ) * θ| := by
        calc |(s (b r) : ℝ)|
            = |((s (b r) : ℝ) + (η + (q : ℝ) * (r : ℝ) * θ)) + (-(η + (q : ℝ) * (r : ℝ) * θ))| := by
              congr 1; ring
          _ ≤ |(s (b r) : ℝ) + (η + (q : ℝ) * (r : ℝ) * θ)| + |-(η + (q : ℝ) * (r : ℝ) * θ)| := abs_add_le _ _
          _ = |(s (b r) : ℝ) + (η + (q : ℝ) * (r : ℝ) * θ)| + |η + (q : ℝ) * (r : ℝ) * θ| := by rw [abs_neg]
      have h3r : (3 : ℝ) ≤ ((s (b r)).natAbs : ℝ) := by exact_mod_cast hs3
      have heq : (s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ =
          (s (b r) : ℝ) + (η + (q : ℝ) * (r : ℝ) * θ) := by ring
      rw [heq]
      linarith
    have hdist_ge : ((s (b r)).natAbs : ℝ) / (2 * (q : ℝ)) ≤
        distInt (((j * q + r : ℕ) : ℝ) * α) := by
      rw [hshift, distInt_add_int]
      have hfrac_le : |((s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ) / (q : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
        linarith
      have hfrac_ge := abs_le_distInt_of_abs_le_half hfrac_le
      rw [abs_div, abs_of_pos hq_pos] at hfrac_ge
      have hdiv_ge : ((s (b r)).natAbs : ℝ) / (2 * (q : ℝ)) ≤
          |(s (b r) : ℝ) + η + (q : ℝ) * (r : ℝ) * θ| / (q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hq_pos]
        nlinarith
      exact le_trans hdiv_ge hfrac_ge
    have hs_pos : (0 : ℝ) < ((s (b r)).natAbs : ℝ) := by exact_mod_cast (by omega : 0 < (s (b r)).natAbs)
    have hdist_pos : 0 < distInt (((j * q + r : ℕ) : ℝ) * α) :=
      lt_of_lt_of_le (by positivity) hdist_ge
    calc geoBound L (((j * q + r : ℕ) : ℝ) * α)
        ≤ 1 / (2 * distInt (((j * q + r : ℕ) : ℝ) * α)) := geoBound_le_inv L hdist_pos
      _ ≤ 1 / (2 * (((s (b r)).natAbs : ℝ) / (2 * (q : ℝ)))) := by
          rw [one_div_le_one_div (by positivity) (by positivity)]
          linarith
      _ = (q : ℝ) / ((s (b r)).natAbs : ℝ) := by
          field_simp [hq_pos.ne', hs_pos.ne']
  set G₁ : Finset ℕ := G.filter (fun r => 2 * b r ≤ q)
  set G₂ : Finset ℕ := G.filter (fun r => ¬ (2 * b r ≤ q))
  have hG_sum : ∑ r ∈ G, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤
      2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hsplitG : ∑ r ∈ G, geoBound L (((j * q + r : ℕ) : ℝ) * α) =
        (∑ r ∈ G₁, geoBound L (((j * q + r : ℕ) : ℝ) * α)) +
        (∑ r ∈ G₂, geoBound L (((j * q + r : ℕ) : ℝ) * α)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplitG]
    have hG1 : ∑ r ∈ G₁, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) := by
      have hle1 : ∑ r ∈ G₁, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤
          ∑ r ∈ G₁, (q : ℝ) * ((1 : ℝ) / ((b r : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrG : r ∈ G := (Finset.mem_filter.mp hr).1
        have h2 : 2 * b r ≤ q := (Finset.mem_filter.mp hr).2
        have hterm := hG_term r hrG
        have hs : (s (b r)).natAbs = b r := by simp only [s, if_pos h2, Int.natAbs_natCast]
        rw [hs] at hterm
        linarith [mul_one_div (q : ℝ) ((b r : ℕ) : ℝ)]
      have hG1_sub : G₁ ⊆ Finset.Icc 1 q :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have himg_sub : G₁.image b ⊆ Finset.Icc 1 q := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        have hrG : r ∈ G := (Finset.mem_filter.mp hr).1
        have h2 : 2 * b r ≤ q := (Finset.mem_filter.mp hr).2
        have hs3 : 3 ≤ (s (b r)).natAbs := (Finset.mem_filter.mp hrG).2.1
        have hs : (s (b r)).natAbs = b r := by simp only [s, if_pos h2, Int.natAbs_natCast]
        have hlt : b r < q := hb_lt r
        simp only [Finset.mem_Icc]
        omega
      have hsum_img : ∑ r ∈ G₁, (1 : ℝ) / ((b r : ℕ) : ℝ) =
          ∑ x ∈ G₁.image b, (1 : ℝ) / (x : ℝ) :=
        (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
          (fun r₁ hr₁ r₂ hr₂ h => hb_inj (hG1_sub hr₁) (hG1_sub hr₂) h)).symm
      calc ∑ r ∈ G₁, geoBound L (((j * q + r : ℕ) : ℝ) * α)
          ≤ (q : ℝ) * ∑ r ∈ G₁, (1 : ℝ) / ((b r : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; exact hle1
        _ = (q : ℝ) * ∑ x ∈ G₁.image b, (1 : ℝ) / (x : ℝ) := by rw [hsum_img]
        _ ≤ (q : ℝ) * ∑ x ∈ Finset.Icc 1 q, (1 : ℝ) / (x : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity)
              (Nat.cast_nonneg q)
        _ ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log_add_one q hq) (Nat.cast_nonneg q)
    have hG2 : ∑ r ∈ G₂, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) := by
      set f₂ : ℕ → ℕ := fun r => q - b r
      have hle2 : ∑ r ∈ G₂, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤
          ∑ r ∈ G₂, (q : ℝ) * ((1 : ℝ) / ((f₂ r : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrG : r ∈ G := (Finset.mem_filter.mp hr).1
        have h2 : ¬ (2 * b r ≤ q) := (Finset.mem_filter.mp hr).2
        have hlt : b r < q := hb_lt r
        have hterm := hG_term r hrG
        have hs : (s (b r)).natAbs = q - b r := by simp only [s, if_neg h2]; omega
        rw [hs] at hterm
        linarith [mul_one_div (q : ℝ) ((f₂ r : ℕ) : ℝ)]
      have hG2_sub : G₂ ⊆ Finset.Icc 1 q :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hf2_inj : Set.InjOn f₂ (G₂ : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hlt1 : b r₁ < q := hb_lt r₁
        have hlt2 : b r₂ < q := hb_lt r₂
        have hb_eq : b r₁ = b r₂ := by
          simp only [f₂] at heq
          omega
        exact hb_inj (hG2_sub hr₁) (hG2_sub hr₂) hb_eq
      have himg_sub : G₂.image f₂ ⊆ Finset.Icc 1 q := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        have hlt : b r < q := hb_lt r
        simp only [Finset.mem_Icc, f₂]
        omega
      have hsum_img : ∑ r ∈ G₂, (1 : ℝ) / ((f₂ r : ℕ) : ℝ) =
          ∑ x ∈ G₂.image f₂, (1 : ℝ) / (x : ℝ) :=
        (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
          (fun r₁ hr₁ r₂ hr₂ h => hf2_inj hr₁ hr₂ h)).symm
      calc ∑ r ∈ G₂, geoBound L (((j * q + r : ℕ) : ℝ) * α)
          ≤ (q : ℝ) * ∑ r ∈ G₂, (1 : ℝ) / ((f₂ r : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; exact hle2
        _ = (q : ℝ) * ∑ x ∈ G₂.image f₂, (1 : ℝ) / (x : ℝ) := by rw [hsum_img]
        _ ≤ (q : ℝ) * ∑ x ∈ Finset.Icc 1 q, (1 : ℝ) / (x : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity)
              (Nat.cast_nonneg q)
        _ ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log_add_one q hq) (Nat.cast_nonneg q)
    linarith
  linarith

private lemma sum_geoBound_small_H_le {q a : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {H : ℕ} (hH : 2 * H ≤ q) {L : ℝ} (_hL : 0 ≤ L) :
    ∑ h ∈ Finset.Icc 1 H, geoBound L ((h : ℝ) * α) ≤
      4 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  set θ : ℝ := α - (a : ℝ) / (q : ℝ)
  have hθ : |θ| ≤ 1 / (q : ℝ) ^ 2 := hα
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set b : ℕ → ℕ := fun h => (a * h) % q
  set s : ℕ → ℤ := fun x => if 2 * x ≤ q then (x : ℤ) else (x : ℤ) - (q : ℤ)
  have hb_pos : ∀ h ∈ Finset.Icc 1 H, 0 < b h := by
    intro h hh
    simp only [Finset.mem_Icc] at hh
    by_contra h0
    have hmod0 : (a * h) % q = 0 := by unfold b at h0; omega
    have hdvd : q ∣ a * h := Nat.dvd_of_mod_eq_zero hmod0
    have hdvd_h : q ∣ h := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hle : q ≤ h := Nat.le_of_dvd (by omega) hdvd_h
    omega
  have hb_lt : ∀ h, b h < q := fun h => Nat.mod_lt _ (by omega)
  have hb_inj : Set.InjOn b (Finset.Icc 1 H : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hh₁ hh₂
    have hdvd : (q : ℤ) ∣ (a : ℤ) * ((h₁ : ℤ) - (h₂ : ℤ)) := by
      have hmod : ((a : ℤ) * (h₁ : ℤ)) % (q : ℤ) = ((a : ℤ) * (h₂ : ℤ)) % (q : ℤ) := by
        exact_mod_cast heq
      have h1 := Int.mul_ediv_add_emod ((a : ℤ) * (h₁ : ℤ)) (q : ℤ)
      have h2 := Int.mul_ediv_add_emod ((a : ℤ) * (h₂ : ℤ)) (q : ℤ)
      refine ⟨((a : ℤ) * (h₁ : ℤ)) / (q : ℤ) - ((a : ℤ) * (h₂ : ℤ)) / (q : ℤ), ?_⟩
      linarith
    have hcop_z : IsCoprime (a : ℤ) (q : ℤ) :=
      (Int.isCoprime_iff_gcd_eq_one).mpr (by simpa using Nat.coprime_iff_gcd_eq_one.mp hcop)
    have hdvd_h : (q : ℤ) ∣ ((h₁ : ℤ) - (h₂ : ℤ)) := hcop_z.symm.dvd_of_dvd_mul_left hdvd
    rcases hdvd_h with ⟨t, ht⟩
    have h1 : -(q : ℤ) < (h₁ : ℤ) - (h₂ : ℤ) := by omega
    have h2 : (h₁ : ℤ) - (h₂ : ℤ) < (q : ℤ) := by omega
    have ht0 : t = 0 := by nlinarith
    subst ht0
    simp at ht
    omega
  have hterm : ∀ h ∈ Finset.Icc 1 H,
      geoBound L ((h : ℝ) * α) ≤ 2 * (q : ℝ) / ((s (b h)).natAbs : ℝ) := by
    intro h hh
    have hh_mem := hh
    simp only [Finset.mem_Icc] at hh
    have hb_p : 0 < b h := hb_pos h hh_mem
    have hb_l : b h < q := hb_lt h
    have hs_pos_nat : 1 ≤ (s (b h)).natAbs := by
      unfold s; split_ifs <;> omega
    have hs_pos : (0 : ℝ) < ((s (b h)).natAbs : ℝ) := by exact_mod_cast hs_pos_nat
    have hqhθ : |(q : ℝ) * (h : ℝ) * θ| ≤ 1 / 2 := by
      have h2h : 2 * (h : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * h ≤ q)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q), abs_of_nonneg (Nat.cast_nonneg h)]
      calc (q : ℝ) * (h : ℝ) * |θ|
          ≤ (q : ℝ) * ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q)) hθ (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hq_pos.ne']
    have hdiv_mod : q * ((a * h) / q) + b h = a * h := Nat.div_add_mod (a * h) q
    set m_int : ℤ := (((a * h) / q : ℕ) : ℤ) + (if 2 * b h ≤ q then 0 else 1)
    have hshift : (h : ℝ) * α = ((s (b h) : ℝ) + (q : ℝ) * (h : ℝ) * θ) / (q : ℝ) + (m_int : ℝ) := by
      have hα_eq : α = (a : ℝ) / (q : ℝ) + θ := by simp [θ]
      have hsb : (s (b h) : ℝ) + (if 2 * b h ≤ q then (0 : ℝ) else (q : ℝ)) = (b h : ℝ) := by
        unfold s; split_ifs <;> push_cast <;> ring
      have hdm_r : (q : ℝ) * (((a * h) / q : ℕ) : ℝ) + (b h : ℝ) = (a : ℝ) * (h : ℝ) := by
        exact_mod_cast hdiv_mod
      have hm_r : (m_int : ℝ) = (((a * h) / q : ℕ) : ℝ) + (if 2 * b h ≤ q then (0 : ℝ) else 1) := by
        simp only [m_int, Int.cast_add, Int.cast_natCast]
        split_ifs <;> simp
      rw [hα_eq, hm_r]
      have h1 : (h : ℝ) * ((a : ℝ) / (q : ℝ) + θ) =
          ((a : ℝ) * (h : ℝ) + (q : ℝ) * (h : ℝ) * θ) / (q : ℝ) := by
        field_simp [hq_pos.ne']
      rw [h1]
      have h2 : (a : ℝ) * (h : ℝ) + (q : ℝ) * (h : ℝ) * θ =
          ((s (b h) : ℝ) + (q : ℝ) * (h : ℝ) * θ) +
            (q : ℝ) * ((((a * h) / q : ℕ) : ℝ) + (if 2 * b h ≤ q then (0 : ℝ) else 1)) := by
        split_ifs at hsb ⊢ <;> linarith
      rw [h2]
      field_simp [hq_pos.ne']
    have hs_abs : |(s (b h) : ℝ)| = ((s (b h)).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hdist_ge : ((s (b h)).natAbs : ℝ) / (4 * (q : ℝ)) ≤ distInt ((h : ℝ) * α) := by
      rw [hshift, distInt_add_int]
      by_cases hmid : 2 * (s (b h)).natAbs + 1 ≤ q
      · have hhi_r : 2 * ((s (b h)).natAbs : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hmid
        have hfrac_le : |((s (b h) : ℝ) + (q : ℝ) * (h : ℝ) * θ) / (q : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
          have := abs_add_le (s (b h) : ℝ) ((q : ℝ) * (h : ℝ) * θ)
          linarith
        have hfrac_ge := abs_le_distInt_of_abs_le_half hfrac_le
        rw [abs_div, abs_of_pos hq_pos] at hfrac_ge
        have hlo : ((s (b h)).natAbs : ℝ) / 2 ≤ |(s (b h) : ℝ) + (q : ℝ) * (h : ℝ) * θ| := by
          have h1 := abs_sub_abs_le_abs_sub (s (b h) : ℝ) (-((q : ℝ) * (h : ℝ) * θ))
          simp only [sub_neg_eq_add, abs_neg] at h1
          have h1r : (1 : ℝ) ≤ ((s (b h)).natAbs : ℝ) := by exact_mod_cast hs_pos_nat
          linarith
        have hdiv_ge : ((s (b h)).natAbs : ℝ) / (4 * (q : ℝ)) ≤
            |(s (b h) : ℝ) + (q : ℝ) * (h : ℝ) * θ| / (q : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hq_pos]
          nlinarith
        exact le_trans hdiv_ge hfrac_ge
      · have hs_half : 2 * (s (b h)).natAbs = q := by
          unfold s at hmid ⊢
          split_ifs at hmid ⊢ <;> omega
        have h2b : 2 * b h = q := by
          unfold s at hs_half
          split_ifs at hs_half <;> omega
        have hsb_eq : (s (b h) : ℝ) = (q : ℝ) / 2 := by
          unfold s
          rw [if_pos (by omega : 2 * b h ≤ q)]
          have : (2 : ℝ) * (b h : ℝ) = (q : ℝ) := by exact_mod_cast h2b
          push_cast
          linarith
        have hq2_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hval : ((s (b h) : ℝ) + (q : ℝ) * (h : ℝ) * θ) / (q : ℝ) = 1 / 2 + (h : ℝ) * θ := by
          rw [hsb_eq]
          field_simp [hq_pos.ne']
        rw [hval]
        have hhθ_le : |(h : ℝ) * θ| ≤ 1 / 4 := by
          have h1 : |(h : ℝ) * θ| = |(q : ℝ) * (h : ℝ) * θ| / (q : ℝ) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hq_pos]
            field_simp [hq_pos.ne']
          rw [h1, div_le_iff₀ hq_pos]
          linarith
        have hdist_q : (1 / 4 : ℝ) ≤ distInt (1 / 2 + (h : ℝ) * θ) := by
          rcases le_total 0 ((h : ℝ) * θ) with h0 | h0
          · have hsub : 1 / 2 + (h : ℝ) * θ = (-(1 / 2) + (h : ℝ) * θ) + (1 : ℤ) := by push_cast; ring
            rw [hsub, distInt_add_int]
            have habs_le : |-(1 / 2) + (h : ℝ) * θ| ≤ 1 / 2 := by
              rw [abs_le]
              constructor <;> linarith [(abs_le.mp hhθ_le).1, (abs_le.mp hhθ_le).2]
            have hge := abs_le_distInt_of_abs_le_half habs_le
            have hval_abs : |-(1 / 2) + (h : ℝ) * θ| = 1 / 2 - (h : ℝ) * θ := by
              rw [abs_of_nonpos (by linarith [(abs_le.mp hhθ_le).2])]; ring
            linarith [(abs_le.mp hhθ_le).2]
          · have habs_le : |1 / 2 + (h : ℝ) * θ| ≤ 1 / 2 := by
              rw [abs_le]
              constructor <;> linarith [(abs_le.mp hhθ_le).1, (abs_le.mp hhθ_le).2]
            have hge := abs_le_distInt_of_abs_le_half habs_le
            have hval_abs : |1 / 2 + (h : ℝ) * θ| = 1 / 2 + (h : ℝ) * θ :=
              abs_of_nonneg (by linarith [(abs_le.mp hhθ_le).1])
            linarith [(abs_le.mp hhθ_le).1]
        have hs_eq_half : ((s (b h)).natAbs : ℝ) / (4 * (q : ℝ)) = 1 / 8 := by
          have : 2 * ((s (b h)).natAbs : ℝ) = (q : ℝ) := by exact_mod_cast hs_half
          field_simp [hq_pos.ne']
          linarith
        linarith
    have hdist_pos : 0 < distInt ((h : ℝ) * α) := lt_of_lt_of_le (by positivity) hdist_ge
    calc geoBound L ((h : ℝ) * α)
        ≤ 1 / (2 * distInt ((h : ℝ) * α)) := geoBound_le_inv L hdist_pos
      _ ≤ 1 / (2 * (((s (b h)).natAbs : ℝ) / (4 * (q : ℝ)))) := by
          rw [one_div_le_one_div (by positivity) (by positivity)]
          linarith
      _ = 2 * (q : ℝ) / ((s (b h)).natAbs : ℝ) := by
          field_simp [hq_pos.ne', hs_pos.ne']
          ring
  set G₁ : Finset ℕ := (Finset.Icc 1 H).filter (fun h => 2 * b h ≤ q)
  set G₂ : Finset ℕ := (Finset.Icc 1 H).filter (fun h => ¬ (2 * b h ≤ q))
  have hsplit : ∑ h ∈ Finset.Icc 1 H, geoBound L ((h : ℝ) * α) =
      (∑ h ∈ G₁, geoBound L ((h : ℝ) * α)) + (∑ h ∈ G₂, geoBound L ((h : ℝ) * α)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hG1 : ∑ h ∈ G₁, geoBound L ((h : ℝ) * α) ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hG1_sub : G₁ ⊆ Finset.Icc 1 H := Finset.filter_subset _ _
    have hle1 : ∑ h ∈ G₁, geoBound L ((h : ℝ) * α) ≤
        ∑ h ∈ G₁, (2 * (q : ℝ)) * ((1 : ℝ) / ((b h : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hmem : h ∈ Finset.Icc 1 H := hG1_sub hh
      have h2 : 2 * b h ≤ q := (Finset.mem_filter.mp hh).2
      have ht := hterm h hmem
      have hs : (s (b h)).natAbs = b h := by simp only [s, if_pos h2, Int.natAbs_natCast]
      rw [hs] at ht
      linarith [mul_one_div (2 * (q : ℝ)) ((b h : ℕ) : ℝ)]
    have himg_sub : G₁.image b ⊆ Finset.Icc 1 q := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      have hp := hb_pos h (hG1_sub hh)
      have hl := hb_lt h
      simp only [Finset.mem_Icc]
      omega
    have hsum_img : ∑ h ∈ G₁, (1 : ℝ) / ((b h : ℕ) : ℝ) = ∑ x ∈ G₁.image b, (1 : ℝ) / (x : ℝ) :=
      (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
        (fun h₁ hh₁ h₂ hh₂ heq => hb_inj (hG1_sub hh₁) (hG1_sub hh₂) heq)).symm
    calc ∑ h ∈ G₁, geoBound L ((h : ℝ) * α)
        ≤ 2 * (q : ℝ) * ∑ h ∈ G₁, (1 : ℝ) / ((b h : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; exact hle1
      _ = 2 * (q : ℝ) * ∑ x ∈ G₁.image b, (1 : ℝ) / (x : ℝ) := by rw [hsum_img]
      _ ≤ 2 * (q : ℝ) * ∑ x ∈ Finset.Icc 1 q, (1 : ℝ) / (x : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity) (by positivity)
      _ ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_log_add_one q (by omega)) (by positivity)
  have hG2 : ∑ h ∈ G₂, geoBound L ((h : ℝ) * α) ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    set f₂ : ℕ → ℕ := fun h => q - b h
    have hG2_sub : G₂ ⊆ Finset.Icc 1 H := Finset.filter_subset _ _
    have hle2 : ∑ h ∈ G₂, geoBound L ((h : ℝ) * α) ≤
        ∑ h ∈ G₂, (2 * (q : ℝ)) * ((1 : ℝ) / ((f₂ h : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hmem : h ∈ Finset.Icc 1 H := hG2_sub hh
      have h2 : ¬ (2 * b h ≤ q) := (Finset.mem_filter.mp hh).2
      have hl := hb_lt h
      have ht := hterm h hmem
      have hs : (s (b h)).natAbs = q - b h := by simp only [s, if_neg h2]; omega
      rw [hs] at ht
      linarith [mul_one_div (2 * (q : ℝ)) ((f₂ h : ℕ) : ℝ)]
    have hf2_inj : Set.InjOn f₂ (G₂ : Set ℕ) := by
      intro h₁ hh₁ h₂ hh₂ heq
      have hl1 := hb_lt h₁
      have hl2 := hb_lt h₂
      have hb_eq : b h₁ = b h₂ := by simp only [f₂] at heq; omega
      exact hb_inj (hG2_sub hh₁) (hG2_sub hh₂) hb_eq
    have himg_sub : G₂.image f₂ ⊆ Finset.Icc 1 q := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      have hl := hb_lt h
      simp only [Finset.mem_Icc, f₂]
      omega
    have hsum_img : ∑ h ∈ G₂, (1 : ℝ) / ((f₂ h : ℕ) : ℝ) = ∑ x ∈ G₂.image f₂, (1 : ℝ) / (x : ℝ) :=
      (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
        (fun h₁ hh₁ h₂ hh₂ heq => hf2_inj hh₁ hh₂ heq)).symm
    calc ∑ h ∈ G₂, geoBound L ((h : ℝ) * α)
        ≤ 2 * (q : ℝ) * ∑ h ∈ G₂, (1 : ℝ) / ((f₂ h : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; exact hle2
      _ = 2 * (q : ℝ) * ∑ x ∈ G₂.image f₂, (1 : ℝ) / (x : ℝ) := by rw [hsum_img]
      _ ≤ 2 * (q : ℝ) * ∑ x ∈ Finset.Icc 1 q, (1 : ℝ) / (x : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity) (by positivity)
      _ ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_log_add_one q (by omega)) (by positivity)
  linarith

private lemma sum_geoBound_le {q a : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (H : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∑ h ∈ Finset.Icc 1 H, geoBound L ((h : ℝ) * α) ≤
      27 * ((H : ℝ) * L / (q : ℝ)) + 4 * ((H : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
    linarith
  by_cases hsmall : 2 * H ≤ q
  · have h1 := sum_geoBound_small_H_le hq hcop hα hsmall hL
    have hnn : 0 ≤ 27 * ((H : ℝ) * L / (q : ℝ)) := by positivity
    have hadd : 4 * (q : ℝ) * (Real.log (q : ℝ) + 1) ≤
        4 * ((H : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
      have : 4 * (q : ℝ) ≤ 4 * ((H : ℝ) + (q : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) H]
      exact mul_le_mul_of_nonneg_right this hlogq_nn
    linarith
  · have hbig : q < 2 * H := by omega
    have hsub : Finset.Icc 1 H ⊆
        (Finset.range (H / q + 1) ×ˢ Finset.Icc 1 q).image (fun p => p.1 * q + p.2) := by
      intro h hh
      simp only [Finset.mem_Icc] at hh
      rw [Finset.mem_image]
      set j : ℕ := (h - 1) / q
      set r : ℕ := (h - 1) % q + 1
      refine ⟨(j, r), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        have hj_le : j ≤ H / q := Nat.div_le_div_right (by omega)
        have hr_lt : (h - 1) % q < q := Nat.mod_lt _ (by omega)
        exact ⟨by omega, ⟨by omega, by omega⟩⟩
      · have hdm : q * j + (h - 1) % q = h - 1 := Nat.div_add_mod (h - 1) q
        dsimp only
        rw [mul_comm j q]
        omega
    have hsum_blocks :
        ∑ h ∈ Finset.Icc 1 H, geoBound L ((h : ℝ) * α) ≤
          ∑ j ∈ Finset.range (H / q + 1),
            ∑ r ∈ Finset.Icc 1 q, geoBound L (((j * q + r : ℕ) : ℝ) * α) := by
      calc ∑ h ∈ Finset.Icc 1 H, geoBound L ((h : ℝ) * α)
          ≤ ∑ h ∈ (Finset.range (H / q + 1) ×ˢ Finset.Icc 1 q).image (fun p => p.1 * q + p.2),
              geoBound L ((h : ℝ) * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => geoBound_nonneg hL _
        _ ≤ ∑ p ∈ Finset.range (H / q + 1) ×ˢ Finset.Icc 1 q,
              geoBound L (((p.1 * q + p.2 : ℕ) : ℝ) * α) :=
            Finset.sum_image_le_of_nonneg fun _ _ => geoBound_nonneg hL _
        _ = ∑ j ∈ Finset.range (H / q + 1),
              ∑ r ∈ Finset.Icc 1 q, geoBound L (((j * q + r : ℕ) : ℝ) * α) :=
            Finset.sum_product _ _ _
    have hbound1 :
        ∑ j ∈ Finset.range (H / q + 1),
            ∑ r ∈ Finset.Icc 1 q, geoBound L (((j * q + r : ℕ) : ℝ) * α) ≤
          ((H / q + 1 : ℕ) : ℝ) * (9 * L + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
      calc ∑ j ∈ Finset.range (H / q + 1),
              ∑ r ∈ Finset.Icc 1 q, geoBound L (((j * q + r : ℕ) : ℝ) * α)
          ≤ ∑ _j ∈ Finset.range (H / q + 1), (9 * L + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
            Finset.sum_le_sum fun j _ => sum_geoBound_block_le (by omega) hcop hα j hL
        _ = ((H / q + 1 : ℕ) : ℝ) * (9 * L + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hHq_le : ((H / q + 1 : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) + 1 := by
      push_cast
      have : ((H / q : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        exact_mod_cast Nat.div_mul_le_self H q
      linarith
    have hHq_3 : (H : ℝ) / (q : ℝ) + 1 ≤ 3 * ((H : ℝ) / (q : ℝ)) := by
      have h1 : (q : ℝ) < 2 * (H : ℝ) := by exact_mod_cast hbig
      have h2 : (1 : ℝ) ≤ 2 * ((H : ℝ) / (q : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hq_pos]
        linarith
      linarith
    have hRHS_nn : 0 ≤ 9 * L + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by positivity
    have h2 : ((H / q + 1 : ℕ) : ℝ) * (9 * L + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) ≤
        ((H : ℝ) / (q : ℝ) + 1) * (9 * L) + ((H : ℝ) / (q : ℝ) + 1) * (2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_right hHq_le hRHS_nn
      linarith
    have hterm1 : ((H : ℝ) / (q : ℝ) + 1) * (9 * L) ≤ 27 * ((H : ℝ) * L / (q : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hHq_3 (by positivity : 0 ≤ 9 * L)
      have heq : 3 * ((H : ℝ) / (q : ℝ)) * (9 * L) = 27 * ((H : ℝ) * L / (q : ℝ)) := by ring
      linarith
    have hterm2 : ((H : ℝ) / (q : ℝ) + 1) * (2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) ≤
        4 * ((H : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
      have heq : ((H : ℝ) / (q : ℝ) + 1) * (2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) =
          2 * ((H : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
        field_simp [hq_pos.ne']
      rw [heq]
      have hnn : 0 ≤ ((H : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by positivity
      linarith
    linarith

end GeoSum

section Vaughan

private noncomputable def c2 (U V k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d => d ≤ U),
    (ArithmeticFunction.moebius d : ℝ) * (if k / d ≤ V then ArithmeticFunction.vonMangoldt (k / d) else 0)

private noncomputable def c3 (U r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors.filter (fun d => d ≤ U), (ArithmeticFunction.moebius d : ℝ)

private lemma abs_moebius_real_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private lemma abs_c2_le_log (U V k : ℕ) (hk : 1 ≤ k) : |c2 U V k| ≤ Real.log (k : ℝ) := by
  unfold c2
  calc |∑ d ∈ k.divisors.filter (fun d => d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) *
            (if k / d ≤ V then ArithmeticFunction.vonMangoldt (k / d) else 0)|
      ≤ ∑ d ∈ k.divisors.filter (fun d => d ≤ U),
          |(ArithmeticFunction.moebius d : ℝ) *
            (if k / d ≤ V then ArithmeticFunction.vonMangoldt (k / d) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt (k / d) := by
        have h1 : ∀ d ∈ k.divisors.filter (fun d => d ≤ U),
            |(ArithmeticFunction.moebius d : ℝ) *
              (if k / d ≤ V then ArithmeticFunction.vonMangoldt (k / d) else 0)| ≤
            ArithmeticFunction.vonMangoldt (k / d) := by
          intro d _
          rw [abs_mul]
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_real_le_one d
          have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt (k / d) :=
            ArithmeticFunction.vonMangoldt_nonneg
          split_ifs
          · rw [abs_of_nonneg hvm_nn]
            nlinarith
          · simp [hvm_nn]
        exact le_trans (Finset.sum_le_sum h1)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ s ∈ k.divisors, ArithmeticFunction.vonMangoldt s := by
        refine Finset.sum_bij (fun d _ => k / d) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Nat.mem_divisors] at hd ⊢
          exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Nat.mem_divisors] at hd₁ hd₂
          have h1 : d₁ * (k / d₁) = k := Nat.mul_div_cancel' hd₁.1
          have h2 : d₂ * (k / d₂) = k := Nat.mul_div_cancel' hd₂.1
          have hkd_pos : 0 < k / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1)
            (Nat.pos_of_dvd_of_pos hd₁.1 (by omega))
          rw [← heq] at h2
          exact Nat.eq_of_mul_eq_mul_right hkd_pos (h1.trans h2.symm)
        · intro s hs
          rw [Nat.mem_divisors] at hs
          refine ⟨k / s, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hs.1, hs.2⟩,
            Nat.div_div_self hs.1 (by omega)⟩
        · intro _ _; rfl
    _ = Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_sum

private lemma abs_c3_le_divisors (U r : ℕ) : |c3 U r| ≤ (r.divisors.card : ℝ) := by
  unfold c3
  calc |∑ d ∈ r.divisors.filter (fun d => d ≤ U), (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ r.divisors.filter (fun d => d ≤ U), |(ArithmeticFunction.moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ r.divisors, (1 : ℝ) := by
        refine le_trans (Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by norm_num)
    _ = (r.divisors.card : ℝ) := by simp

private lemma sum_moebius_divisors_eq (r : ℕ) (hr : 1 ≤ r) :
    ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) = if r = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f r) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply] at h
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one, ArithmeticFunction.one_apply] at h
  have hsum : ∑ x ∈ r.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
      ∑ d ∈ r.divisors, ArithmeticFunction.moebius d := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.mem_divisors] at hd
    have hpos : r / d ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) (Nat.pos_of_dvd_of_pos hd.1 (by omega))
      omega
    simp [hpos]
  rw [hsum] at h
  have hcast : ((∑ d ∈ r.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ((if r = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := congr_arg (fun z : ℤ => (z : ℝ)) h
  simpa [Int.cast_sum] using hcast

private lemma vaughan_pointwise (U V m : ℕ) (hU : 1 ≤ U) (hm : 1 ≤ m) :
    (if V < m then ArithmeticFunction.vonMangoldt m else 0) =
      (∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((m / d : ℕ) : ℝ)) -
      (∑ k ∈ m.divisors.filter (fun k => k ≤ U * V), c2 U V k) -
      (∑ r ∈ m.divisors.filter (fun r => U < r ∧ V < m / r),
          c3 U r * ArithmeticFunction.vonMangoldt (m / r)) := by
  have hT1 :
      ∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((m / d : ℕ) : ℝ) =
      ∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          ∑ s ∈ (m / d).divisors,
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt s := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
  have hT1_split :
      ∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          ∑ s ∈ (m / d).divisors,
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt s =
      (∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          ∑ s ∈ (m / d).divisors.filter (fun s => s ≤ V),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt s) +
      (∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          ∑ s ∈ (m / d).divisors.filter (fun s => ¬ (s ≤ V)),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hT2_eq :
      ∑ k ∈ m.divisors.filter (fun k => k ≤ U * V), c2 U V k =
      ∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          ∑ s ∈ (m / d).divisors.filter (fun s => s ≤ V),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt s := by
    unfold c2
    have hLHS : ∑ k ∈ m.divisors.filter (fun k => k ≤ U * V),
        ∑ d ∈ k.divisors.filter (fun d => d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) *
            (if k / d ≤ V then ArithmeticFunction.vonMangoldt (k / d) else 0) =
        ∑ k ∈ m.divisors.filter (fun k => k ≤ U * V),
          ∑ d ∈ k.divisors.filter (fun d => d ≤ U ∧ k / d ≤ V),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (k / d) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : ∀ d,
          (ArithmeticFunction.moebius d : ℝ) *
            (if k / d ≤ V then ArithmeticFunction.vonMangoldt (k / d) else 0) =
          if k / d ≤ V then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (k / d) else 0 := by
        intro d; split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_filter]
    rw [hLHS, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨hk_dvd, hm0⟩, _⟩, ⟨hd_dvd, hk0⟩, hdU, hkdV⟩
      have hd_dvd_m : d ∣ m := dvd_trans hd_dvd hk_dvd
      have hkd_dvd : k / d ∣ m / d := Nat.div_dvd_div hd_dvd hk_dvd
      have hmd0 : m / d ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_m)
          (Nat.pos_of_dvd_of_pos hd_dvd_m (by omega))
        omega
      exact ⟨⟨⟨hd_dvd_m, hm0⟩, hdU⟩, ⟨hkd_dvd, hmd0⟩, hkdV⟩
    · rintro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hd, hs⟩
      subst hd
      have h1 : d₁ * (k₁ / d₁) = k₁ := Nat.mul_div_cancel' hp₁.2.1.1
      have h2 : d₁ * (k₂ / d₁) = k₂ := Nat.mul_div_cancel' hp₂.2.1.1
      have hk : k₁ = k₂ := by rw [← h1, ← h2, hs]
      subst hk; rfl
    · rintro ⟨d, s⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨⟨hd_dvd, hm0⟩, hdU⟩, ⟨hs_dvd, hmd0⟩, hsV⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hds_dvd : d * s ∣ m := by
        have h1 : d * s ∣ d * (m / d) := Nat.mul_dvd_mul_left d hs_dvd
        rwa [Nat.mul_div_cancel' hd_dvd] at h1
      have hds_pos : d * s ≠ 0 := by
        have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd (Nat.pos_of_ne_zero hmd0)
        exact (Nat.mul_pos hd_pos hs_pos).ne'
      have hds_le : d * s ≤ U * V := Nat.mul_le_mul hdU hsV
      refine ⟨⟨d * s, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨hds_dvd, hm0⟩, hds_le⟩, ⟨dvd_mul_right d s, hds_pos⟩, hdU, ?_⟩
        rw [Nat.mul_div_cancel_left s hd_pos]
        exact hsV
      · simp [Nat.mul_div_cancel_left s hd_pos]
    · intro _ _; rfl
  have hrem_eq :
      ∑ d ∈ m.divisors.filter (fun d => d ≤ U),
          ∑ s ∈ (m / d).divisors.filter (fun s => ¬ (s ≤ V)),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt s =
      ∑ r ∈ m.divisors.filter (fun r => V < m / r),
          c3 U r * ArithmeticFunction.vonMangoldt (m / r) := by
    unfold c3
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨m / p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, s⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨hd_dvd, hm0⟩, hdU⟩, ⟨hs_dvd, hmd0⟩, hsV⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd (Nat.pos_of_ne_zero hmd0)
      have hds_dvd : d * s ∣ m := by
        have h1 := Nat.mul_dvd_mul_left d hs_dvd
        rwa [Nat.mul_div_cancel' hd_dvd] at h1
      have hs_dvd_m : s ∣ m := dvd_trans (dvd_mul_left s d) hds_dvd
      have hms_dvd_m : m / s ∣ m := Nat.div_dvd_of_dvd hs_dvd_m
      have hm_ms : m / (m / s) = s := Nat.div_div_self hs_dvd_m hm0
      have hd_dvd_ms : d ∣ m / s := by
        have h1 : d * s ∣ (m / s) * s := by rwa [Nat.div_mul_cancel hs_dvd_m]
        exact (Nat.mul_dvd_mul_iff_right hs_pos).mp h1
      have hms0 : m / s ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hs_dvd_m) hs_pos
        omega
      refine ⟨⟨⟨hms_dvd_m, hm0⟩, ?_⟩, ⟨hd_dvd_ms, hms0⟩, hdU⟩
      rw [hm_ms]
      omega
    · rintro ⟨d₁, s₁⟩ hp₁ ⟨d₂, s₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hms, hd⟩
      subst hd
      have hs1_dvd : s₁ ∣ m := dvd_trans hp₁.2.1.1 (Nat.div_dvd_of_dvd hp₁.1.1.1)
      have hs2_dvd : s₂ ∣ m := dvd_trans hp₂.2.1.1 (Nat.div_dvd_of_dvd hp₂.1.1.1)
      have hs : s₁ = s₂ := by
        have h1 := Nat.div_div_self hs1_dvd hp₁.1.1.2
        have h2 := Nat.div_div_self hs2_dvd hp₂.1.1.2
        rw [← h1, ← h2, hms]
      subst hs; rfl
    · rintro ⟨r, d⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨⟨hr_dvd, hm0⟩, hmrV⟩, ⟨hd_dvd, hr0⟩, hdU⟩
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hr_pos
      have hd_dvd_m : d ∣ m := dvd_trans hd_dvd hr_dvd
      have hmr_dvd : m / r ∣ m / d := by
        have h1 : d * (m / r) ∣ r * (m / r) := Nat.mul_dvd_mul_right hd_dvd (m / r)
        rw [Nat.mul_div_cancel' hr_dvd] at h1
        have h2 : d * (m / r) ∣ d * (m / d) := by rwa [Nat.mul_div_cancel' hd_dvd_m]
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h2
      have hmd0 : m / d ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_m) hd_pos
        omega
      refine ⟨⟨d, m / r⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨hd_dvd_m, hm0⟩, hdU⟩, ⟨hmr_dvd, hmd0⟩, by omega⟩
      · simp [Nat.div_div_self hr_dvd hm0]
    · rintro ⟨d, s⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
      have hs_dvd : s ∣ m := dvd_trans hp.2.1.1 (Nat.div_dvd_of_dvd hp.1.1.1)
      rw [Nat.div_div_self hs_dvd hp.1.1.2]
  have hsplit_r :
      ∑ r ∈ m.divisors.filter (fun r => V < m / r),
          c3 U r * ArithmeticFunction.vonMangoldt (m / r) =
      (∑ r ∈ m.divisors.filter (fun r => V < m / r ∧ U < r),
          c3 U r * ArithmeticFunction.vonMangoldt (m / r)) +
      (∑ r ∈ m.divisors.filter (fun r => V < m / r ∧ ¬ (U < r)),
          c3 U r * ArithmeticFunction.vonMangoldt (m / r)) := by
    have h := (Finset.sum_filter_add_sum_filter_not
      (m.divisors.filter (fun r => V < m / r)) (fun r => U < r)
      (fun r => c3 U r * ArithmeticFunction.vonMangoldt (m / r))).symm
    simpa [Finset.filter_filter] using h
  have hsmall_r :
      ∑ r ∈ m.divisors.filter (fun r => V < m / r ∧ ¬ (U < r)),
          c3 U r * ArithmeticFunction.vonMangoldt (m / r) =
      if V < m then ArithmeticFunction.vonMangoldt m else 0 := by
    have hterm : ∀ r ∈ m.divisors.filter (fun r => V < m / r ∧ ¬ (U < r)),
        c3 U r * ArithmeticFunction.vonMangoldt (m / r) =
        if r = 1 then ArithmeticFunction.vonMangoldt m else 0 := by
      intro r hr
      simp only [Finset.mem_filter, Nat.mem_divisors] at hr
      have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr.1.1 (by omega)
      have hrU : r ≤ U := by omega
      have hc3_eq : c3 U r = if r = 1 then 1 else 0 := by
        unfold c3
        have hfilt : r.divisors.filter (fun d => d ≤ U) = r.divisors := by
          ext d
          simp only [Finset.mem_filter, and_iff_left_iff_imp, Nat.mem_divisors]
          intro hd
          exact le_trans (Nat.le_of_dvd hr1 hd.1) hrU
        rw [hfilt]
        exact sum_moebius_divisors_eq r hr1
      rw [hc3_eq]
      split_ifs with h1
      · subst h1; simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hVm : V < m
    · rw [if_pos hVm, Finset.sum_eq_single 1]
      · simp
      · intro r _ hr1; rw [if_neg hr1]
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨one_dvd m, by omega⟩, by simpa using hVm, by omega⟩
    · rw [if_neg hVm]
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at hr
      split_ifs with h1
      · subst h1
        simp at hr
        omega
      · rfl
  have hfilt_comm :
      m.divisors.filter (fun r => U < r ∧ V < m / r) =
      m.divisors.filter (fun r => V < m / r ∧ U < r) := by
    ext r; simp only [Finset.mem_filter]; tauto
  rw [hT1, hT1_split, ← hT2_eq, hrem_eq, hsplit_r, hsmall_r, hfilt_comm]
  ring

private lemma vaughan_sum_identity (M U V : ℕ) (hU : 1 ≤ U) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt m : ℂ) * f m =
      (∑ m ∈ Finset.Icc 1 (min M V), (ArithmeticFunction.vonMangoldt m : ℂ) * f m) +
      (∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
          ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * f (d * n)) -
      (∑ k ∈ Finset.Icc 1 (U * V), (c2 U V k : ℂ) *
          ∑ l ∈ Finset.Icc 1 (M / k), f (k * l)) -
      (∑ r ∈ Finset.Icc (U + 1) (M / (V + 1)), (c3 U r : ℂ) *
          ∑ s ∈ Finset.Icc (V + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * f (r * s)) := by
  have hsplit_head :
      ∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt m : ℂ) * f m =
        (∑ m ∈ Finset.Icc 1 (min M V), (ArithmeticFunction.vonMangoldt m : ℂ) * f m) +
        (∑ m ∈ Finset.Icc 1 M, ((if V < m then ArithmeticFunction.vonMangoldt m else 0 : ℝ) : ℂ) * f m) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun m => m ≤ V)
      (fun m => (ArithmeticFunction.vonMangoldt m : ℂ) * f m)).symm
    have hf1 : (Finset.Icc 1 M).filter (fun m => m ≤ V) = Finset.Icc 1 (min M V) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
    rw [h1, hf1]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : V < m
    · rw [if_pos (by omega : ¬ m ≤ V), if_pos h]
    · rw [if_neg (by omega : ¬ ¬ m ≤ V), if_neg h]; simp
  have hS1 :
      ∑ m ∈ Finset.Icc 1 M,
          ((∑ d ∈ m.divisors.filter (fun d => d ≤ U),
              (ArithmeticFunction.moebius d : ℝ) * Real.log ((m / d : ℕ) : ℝ) : ℝ) : ℂ) * f m =
      ∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
          ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * f (d * n) := by
    have hswap := sum_divisors_swap M (fun d n =>
        if d ≤ U then (ArithmeticFunction.moebius d : ℂ) * (Real.log (n : ℝ) : ℂ) * f (d * n) else 0)
    have hL :
        ∑ m ∈ Finset.Icc 1 M,
            ((∑ d ∈ m.divisors.filter (fun d => d ≤ U),
                (ArithmeticFunction.moebius d : ℝ) * Real.log ((m / d : ℕ) : ℝ) : ℝ) : ℂ) * f m =
        ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          if d ≤ U then (ArithmeticFunction.moebius d : ℂ) * (Real.log ((m / d : ℕ) : ℝ) : ℂ) * f (d * (m / d)) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.mem_divisors] at hd
      split_ifs
      · rw [Nat.mul_div_cancel' hd.1]; push_cast; ring
      · simp
    rw [hL, hswap]
    have hR :
        ∑ d ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 (M / d),
            (if d ≤ U then (ArithmeticFunction.moebius d : ℂ) * (Real.log (n : ℝ) : ℂ) * f (d * n) else 0) =
        ∑ d ∈ Finset.Icc 1 (min M U), (ArithmeticFunction.moebius d : ℂ) *
            ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * f (d * n) := by
      have hterm : ∀ d ∈ Finset.Icc 1 M,
          ∑ n ∈ Finset.Icc 1 (M / d),
              (if d ≤ U then (ArithmeticFunction.moebius d : ℂ) * (Real.log (n : ℝ) : ℂ) * f (d * n) else 0) =
          if d ≤ U then
            (ArithmeticFunction.moebius d : ℂ) *
              ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * f (d * n)
          else 0 := by
        intro d _
        split_ifs
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hf : (Finset.Icc 1 M).filter (fun d => d ≤ U) = Finset.Icc 1 (min M U) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
      rw [hf]
    rw [hR]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right M U)) fun d hd hnot => ?_
    simp only [Finset.mem_Icc, le_min_iff] at hd hnot
    have hMd : M / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [hMd]
    simp
  have hS2 :
      ∑ m ∈ Finset.Icc 1 M,
          ((∑ k ∈ m.divisors.filter (fun k => k ≤ U * V), c2 U V k : ℝ) : ℂ) * f m =
      ∑ k ∈ Finset.Icc 1 (U * V), (c2 U V k : ℂ) *
          ∑ l ∈ Finset.Icc 1 (M / k), f (k * l) := by
    have hswap := sum_divisors_swap M (fun k l =>
        if k ≤ U * V then (c2 U V k : ℂ) * f (k * l) else 0)
    have hL :
        ∑ m ∈ Finset.Icc 1 M,
            ((∑ k ∈ m.divisors.filter (fun k => k ≤ U * V), c2 U V k : ℝ) : ℂ) * f m =
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ m.divisors,
          if k ≤ U * V then (c2 U V k : ℂ) * f (k * (m / k)) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.mem_divisors] at hk
      split_ifs
      · rw [Nat.mul_div_cancel' hk.1]
      · simp
    rw [hL, hswap]
    have hR :
        ∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (M / k),
            (if k ≤ U * V then (c2 U V k : ℂ) * f (k * l) else 0) =
        ∑ k ∈ Finset.Icc 1 (min M (U * V)), (c2 U V k : ℂ) *
            ∑ l ∈ Finset.Icc 1 (M / k), f (k * l) := by
      have hterm : ∀ k ∈ Finset.Icc 1 M,
          ∑ l ∈ Finset.Icc 1 (M / k),
              (if k ≤ U * V then (c2 U V k : ℂ) * f (k * l) else 0) =
          if k ≤ U * V then (c2 U V k : ℂ) * ∑ l ∈ Finset.Icc 1 (M / k), f (k * l) else 0 := by
        intro k _
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hf : (Finset.Icc 1 M).filter (fun k => k ≤ U * V) = Finset.Icc 1 (min M (U * V)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
      rw [hf]
    rw [hR]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right M (U * V))) fun k hk hnot => ?_
    simp only [Finset.mem_Icc, le_min_iff] at hk hnot
    have hMk : M / k = 0 := Nat.div_eq_of_lt (by omega)
    rw [hMk]
    simp
  have hS3 :
      ∑ m ∈ Finset.Icc 1 M,
          ((∑ r ∈ m.divisors.filter (fun r => U < r ∧ V < m / r),
              c3 U r * ArithmeticFunction.vonMangoldt (m / r) : ℝ) : ℂ) * f m =
      ∑ r ∈ Finset.Icc (U + 1) (M / (V + 1)), (c3 U r : ℂ) *
          ∑ s ∈ Finset.Icc (V + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * f (r * s) := by
    have hswap := sum_divisors_swap M (fun r s =>
        if U < r ∧ V < s then (c3 U r : ℂ) * (ArithmeticFunction.vonMangoldt s : ℂ) * f (r * s) else 0)
    have hL :
        ∑ m ∈ Finset.Icc 1 M,
            ((∑ r ∈ m.divisors.filter (fun r => U < r ∧ V < m / r),
                c3 U r * ArithmeticFunction.vonMangoldt (m / r) : ℝ) : ℂ) * f m =
        ∑ m ∈ Finset.Icc 1 M, ∑ r ∈ m.divisors,
          if U < r ∧ V < m / r then
            (c3 U r : ℂ) * (ArithmeticFunction.vonMangoldt (m / r) : ℂ) * f (r * (m / r))
          else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.mem_divisors] at hr
      split_ifs
      · rw [Nat.mul_div_cancel' hr.1]; push_cast; ring
      · simp
    rw [hL, hswap]
    have hinner : ∀ r ∈ Finset.Icc 1 M,
        ∑ s ∈ Finset.Icc 1 (M / r),
            (if U < r ∧ V < s then (c3 U r : ℂ) * (ArithmeticFunction.vonMangoldt s : ℂ) * f (r * s) else 0) =
        if U < r ∧ r ≤ M / (V + 1) then
          (c3 U r : ℂ) * ∑ s ∈ Finset.Icc (V + 1) (M / r),
            (ArithmeticFunction.vonMangoldt s : ℂ) * f (r * s)
        else 0 := by
      intro r hr
      simp only [Finset.mem_Icc] at hr
      by_cases hUr : U < r
      · by_cases hrM : r ≤ M / (V + 1)
        · rw [if_pos ⟨hUr, hrM⟩, Finset.mul_sum]
          have hterm : ∀ s ∈ Finset.Icc 1 (M / r),
              (if U < r ∧ V < s then (c3 U r : ℂ) * (ArithmeticFunction.vonMangoldt s : ℂ) * f (r * s) else 0) =
              if V < s then (c3 U r : ℂ) * ((ArithmeticFunction.vonMangoldt s : ℂ) * f (r * s)) else 0 := by
            intro s _
            by_cases hs : V < s
            · rw [if_pos ⟨hUr, hs⟩, if_pos hs]; ring
            · rw [if_neg (fun h => hs h.2), if_neg hs]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
          have hf : (Finset.Icc 1 (M / r)).filter (fun s => V < s) = Finset.Icc (V + 1) (M / r) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hf]
        · rw [if_neg (by tauto)]
          refine Finset.sum_eq_zero fun s hs => ?_
          simp only [Finset.mem_Icc] at hs
          split_ifs with h1
          · exfalso
            have hmul : r * (V + 1) ≤ M := by
              have h1' : s * r ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hs.2
              have h2' : (V + 1) * r ≤ s * r := Nat.mul_le_mul_right r (by omega)
              linarith
            have : r ≤ M / (V + 1) := (Nat.le_div_iff_mul_le (by omega : 0 < V + 1)).mpr hmul
            exact hrM this
          · rfl
      · rw [if_neg (by tauto)]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg (by tauto)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hf : (Finset.Icc 1 M).filter (fun r => U < r ∧ r ≤ M / (V + 1)) =
        Finset.Icc (U + 1) (M / (V + 1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hdiv_le : M / (V + 1) ≤ M := Nat.div_le_self M (V + 1)
      omega
    rw [hf]
  rw [hsplit_head]
  have hpt :
      ∑ m ∈ Finset.Icc 1 M, ((if V < m then ArithmeticFunction.vonMangoldt m else 0 : ℝ) : ℂ) * f m =
      (∑ m ∈ Finset.Icc 1 M,
          ((∑ d ∈ m.divisors.filter (fun d => d ≤ U),
              (ArithmeticFunction.moebius d : ℝ) * Real.log ((m / d : ℕ) : ℝ) : ℝ) : ℂ) * f m) -
      (∑ m ∈ Finset.Icc 1 M,
          ((∑ k ∈ m.divisors.filter (fun k => k ≤ U * V), c2 U V k : ℝ) : ℂ) * f m) -
      (∑ m ∈ Finset.Icc 1 M,
          ((∑ r ∈ m.divisors.filter (fun r => U < r ∧ V < m / r),
              c3 U r * ArithmeticFunction.vonMangoldt (m / r) : ℝ) : ℂ) * f m) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    rw [vaughan_pointwise U V m hU hm.1]
    push_cast
    ring
  rw [hpt, hS1, hS2, hS3]
  ring

end Vaughan

section Bounds

private lemma sum_dyadic_geoBound {q a : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (K N : ℕ) (hK : 1 ≤ K) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 1 K, geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) ≤
      ((Nat.log 2 K + 1 : ℕ) : ℝ) *
        (54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * (K : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsub : Finset.Icc 1 K ⊆
      (Finset.range (Nat.log 2 K + 1)).biUnion (fun j => Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 k, ?_, ?_⟩
    · simp only [Finset.mem_range]
      have := Nat.log_mono_right hk.2 (b := 2)
      omega
    · simp only [Finset.mem_Icc, le_min_iff]
      have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
      have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      exact ⟨h1, by omega, hk.2⟩
  have hdisj_dy : Set.PairwiseDisjoint (Finset.range (Nat.log 2 K + 1) : Set ℕ)
      (fun j => Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_Icc, le_min_iff] at hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ (j₁ + 1) := Nat.one_le_pow (j₁ + 1) 2 (by norm_num)
      omega
    · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ (j₂ + 1) := Nat.one_le_pow (j₂ + 1) 2 (by norm_num)
      omega
  have h1 : ∑ k ∈ Finset.Icc 1 K, geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) ≤
      ∑ j ∈ Finset.range (Nat.log 2 K + 1),
        ∑ k ∈ Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K),
          geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) := by
    calc ∑ k ∈ Finset.Icc 1 K, geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α)
        ≤ ∑ k ∈ (Finset.range (Nat.log 2 K + 1)).biUnion
            (fun j => Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K)),
            geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => geoBound_nonneg (by positivity) _
      _ = ∑ j ∈ Finset.range (Nat.log 2 K + 1),
            ∑ k ∈ Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K),
              geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) :=
          Finset.sum_biUnion hdisj_dy
  have hblock : ∀ j ∈ Finset.range (Nat.log 2 K + 1),
      ∑ k ∈ Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K),
          geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) ≤
        54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * (K : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    set D : ℕ := 2 ^ j
    have hD_pos : 0 < D := by positivity
    have hD_le_K : D ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ Nat.log 2 K))
      (Nat.pow_log_le_self 2 (by omega))
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hstep1 :
        ∑ k ∈ Finset.Icc D (min (2 * D - 1) K), geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) ≤
        ∑ k ∈ Finset.Icc 1 (2 * D), geoBound ((N : ℝ) / (D : ℝ)) ((k : ℝ) * α) := by
      have hmono : ∀ k ∈ Finset.Icc D (min (2 * D - 1) K),
          geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) ≤
            geoBound ((N : ℝ) / (D : ℝ)) ((k : ℝ) * α) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hdiv : (N : ℝ) / (k : ℝ) ≤ (N : ℝ) / (D : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) hD_pos_r (by exact_mod_cast hk.1)
        unfold geoBound
        split_ifs
        · exact hdiv
        · exact min_le_min_right _ hdiv
      have hsub2 : Finset.Icc D (min (2 * D - 1) K) ⊆ Finset.Icc 1 (2 * D) := by
        intro k hk
        simp only [Finset.mem_Icc, le_min_iff] at hk ⊢
        omega
      exact le_trans (Finset.sum_le_sum hmono)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => geoBound_nonneg (by positivity) _)
    have h2D_eq : 2 ^ (j + 1) = 2 * D := by simp only [D, pow_succ]; ring
    rw [h2D_eq]
    have hgeo := sum_geoBound_le hq hcop hα (2 * D) (by positivity : (0 : ℝ) ≤ (N : ℝ) / (D : ℝ))
    have hHL : ((2 * D : ℕ) : ℝ) * ((N : ℝ) / (D : ℝ)) / (q : ℝ) = 2 * ((N : ℝ) / (q : ℝ)) := by
      push_cast
      field_simp [hD_pos_r.ne', hq_pos.ne']
    rw [hHL] at hgeo
    have hDK : ((2 * D : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : 2 * D ≤ 2 * K)
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
      linarith
    have h4le : 4 * (((2 * D : ℕ) : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
        4 * (2 * (K : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogq_nn
    linarith [hstep1, hgeo, h4le]
  calc ∑ k ∈ Finset.Icc 1 K, geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α)
      ≤ ∑ j ∈ Finset.range (Nat.log 2 K + 1),
          (54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * (K : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)) :=
        le_trans h1 (Finset.sum_le_sum hblock)
    _ = ((Nat.log 2 K + 1 : ℕ) : ℝ) *
          (54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * (K : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma typeII_block_sq_le {q a : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (M U V D : ℕ) (hM : 2 ≤ M) (hD : 1 ≤ D) :
    ‖∑ r ∈ Finset.Icc (D + 1) (min (2 * D) (M / (V + 1))),
        (c3 U r : ℂ) * ∑ s ∈ Finset.Icc (V + 1) (M / r),
          (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ ^ 2 ≤
      2 * (D : ℝ) * (Real.log (2 * (D : ℝ)) + 1) ^ 3 * (Real.log (M : ℝ)) ^ 2 *
        ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
          (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1))) := by
  set Rset : Finset ℕ := Finset.Icc (D + 1) (min (2 * D) (M / (V + 1)))
  set g : ℕ → ℂ := fun r =>
    ∑ s ∈ Finset.Icc (V + 1) (M / r),
      (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)
  have hCS : ‖∑ r ∈ Rset, (c3 U r : ℂ) * g r‖ ^ 2 ≤
      (∑ r ∈ Rset, (c3 U r) ^ 2) * (∑ r ∈ Rset, ‖g r‖ ^ 2) := by
    have h1 : ‖∑ r ∈ Rset, (c3 U r : ℂ) * g r‖ ≤ ∑ r ∈ Rset, |c3 U r| * ‖g r‖ := by
      calc ‖∑ r ∈ Rset, (c3 U r : ℂ) * g r‖
          ≤ ∑ r ∈ Rset, ‖(c3 U r : ℂ) * g r‖ := norm_sum_le _ _
        _ = ∑ r ∈ Rset, |c3 U r| * ‖g r‖ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (∑ r ∈ Rset, |c3 U r| * ‖g r‖) ^ 2 ≤
        (∑ r ∈ Rset, |c3 U r| ^ 2) * (∑ r ∈ Rset, ‖g r‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Rset (fun r => |c3 U r|) (fun r => ‖g r‖)
    have hsq : ∑ r ∈ Rset, |c3 U r| ^ 2 = ∑ r ∈ Rset, (c3 U r) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => sq_abs _
    rw [hsq] at h2
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  have hc3_sum : ∑ r ∈ Rset, (c3 U r) ^ 2 ≤ 2 * (D : ℝ) * (Real.log (2 * (D : ℝ)) + 1) ^ 3 := by
    have hsub : Rset ⊆ Finset.Icc 1 (2 * D) := by
      intro r hr
      simp only [Rset, Finset.mem_Icc, le_min_iff] at hr ⊢
      omega
    calc ∑ r ∈ Rset, (c3 U r) ^ 2
        ≤ ∑ r ∈ Rset, (r.divisors.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← sq_abs (c3 U r)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_c3_le_divisors U r) 2
      _ ≤ ∑ r ∈ Finset.Icc 1 (2 * D), (r.divisors.card : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ ((2 * D : ℕ) : ℝ) * (Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 3 :=
          sum_divisors_card_sq_le (2 * D) (by omega)
      _ = 2 * (D : ℝ) * (Real.log (2 * (D : ℝ)) + 1) ^ 3 := by push_cast; ring
  have hg_sum : ∑ r ∈ Rset, ‖g r‖ ^ 2 ≤
      (Real.log (M : ℝ)) ^ 2 *
        ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
          (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1))) := by
    set Smax : ℕ := M / D
    have hRsub_s : ∀ r ∈ Rset, Finset.Icc (V + 1) (M / r) ⊆ Finset.Icc 1 Smax := by
      intro r hr s hs
      simp only [Rset, Finset.mem_Icc, le_min_iff] at hr
      simp only [Finset.mem_Icc] at hs ⊢
      have hdiv : M / r ≤ M / D := Nat.div_le_div_left (by omega) hD
      exact ⟨by omega, le_trans hs.2 hdiv⟩
    have hexpand : ((∑ r ∈ Rset, ‖g r‖ ^ 2 : ℝ) : ℂ) =
        ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
          (ArithmeticFunction.vonMangoldt s₁ : ℂ) * (ArithmeticFunction.vonMangoldt s₂ : ℂ) *
            ∑ r ∈ Rset.filter (fun r => V + 1 ≤ s₁ ∧ s₁ ≤ M / r ∧ V + 1 ≤ s₂ ∧ s₂ ≤ M / r),
              eC ((r : ℝ) * (((s₁ : ℝ) - (s₂ : ℝ)) * α)) := by
      have hnorm : ∀ r ∈ Rset, ((‖g r‖ ^ 2 : ℝ) : ℂ) =
          ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
            if V + 1 ≤ s₁ ∧ s₁ ≤ M / r ∧ V + 1 ≤ s₂ ∧ s₂ ≤ M / r then
              (ArithmeticFunction.vonMangoldt s₁ : ℂ) * (ArithmeticFunction.vonMangoldt s₂ : ℂ) *
                eC ((r : ℝ) * (((s₁ : ℝ) - (s₂ : ℝ)) * α))
            else 0 := by
        intro r hr
        rw [Complex.sq_norm, ← Complex.mul_conj]
        have hconj : starRingEnd ℂ (g r) =
            ∑ s₂ ∈ Finset.Icc (V + 1) (M / r),
              (ArithmeticFunction.vonMangoldt s₂ : ℂ) * eC (-(((r * s₂ : ℕ) : ℝ) * α)) := by
          unfold g
          rw [map_sum]
          refine Finset.sum_congr rfl fun s₂ _ => ?_
          rw [map_mul, Complex.conj_ofReal, ← eC_neg]
        rw [hconj]
        unfold g
        rw [Finset.sum_mul]
        have h1 :
            ∑ s₁ ∈ Finset.Icc (V + 1) (M / r),
              (ArithmeticFunction.vonMangoldt s₁ : ℂ) * eC (((r * s₁ : ℕ) : ℝ) * α) *
                ∑ s₂ ∈ Finset.Icc (V + 1) (M / r),
                  (ArithmeticFunction.vonMangoldt s₂ : ℂ) * eC (-(((r * s₂ : ℕ) : ℝ) * α)) =
            ∑ s₁ ∈ Finset.Icc (V + 1) (M / r), ∑ s₂ ∈ Finset.Icc (V + 1) (M / r),
              (ArithmeticFunction.vonMangoldt s₁ : ℂ) * (ArithmeticFunction.vonMangoldt s₂ : ℂ) *
                eC ((r : ℝ) * (((s₁ : ℝ) - (s₂ : ℝ)) * α)) := by
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₂ _ => ?_
          have hexp : eC (((r * s₁ : ℕ) : ℝ) * α) * eC (-(((r * s₂ : ℕ) : ℝ) * α)) =
              eC ((r : ℝ) * (((s₁ : ℝ) - (s₂ : ℝ)) * α)) := by
            rw [← eC_add]
            congr 1
            push_cast
            ring
          calc (ArithmeticFunction.vonMangoldt s₁ : ℂ) * eC (((r * s₁ : ℕ) : ℝ) * α) *
                ((ArithmeticFunction.vonMangoldt s₂ : ℂ) * eC (-(((r * s₂ : ℕ) : ℝ) * α)))
              = (ArithmeticFunction.vonMangoldt s₁ : ℂ) * (ArithmeticFunction.vonMangoldt s₂ : ℂ) *
                  (eC (((r * s₁ : ℕ) : ℝ) * α) * eC (-(((r * s₂ : ℕ) : ℝ) * α))) := by ring
            _ = _ := by rw [hexp]
        rw [h1]
        rw [← Finset.sum_subset (hRsub_s r hr)]
        · refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
          simp only [Finset.mem_Icc] at hs₁
          rw [← Finset.sum_subset (hRsub_s r hr)]
          · refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
            simp only [Finset.mem_Icc] at hs₂
            rw [if_pos ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩]
          · intro s₂ _ hnot
            simp only [Finset.mem_Icc] at hnot
            rw [if_neg (by tauto)]
        · intro s₁ _ hnot
          simp only [Finset.mem_Icc] at hnot
          refine Finset.sum_eq_zero fun s₂ _ => ?_
          rw [if_neg (by tauto)]
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hnorm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
    have hinner_geo : ∀ s₁ s₂ : ℕ, s₁ ∈ Finset.Icc 1 Smax → s₂ ∈ Finset.Icc 1 Smax →
        ‖∑ r ∈ Rset.filter (fun r => V + 1 ≤ s₁ ∧ s₁ ≤ M / r ∧ V + 1 ≤ s₂ ∧ s₂ ≤ M / r),
            eC ((r : ℝ) * (((s₁ : ℝ) - (s₂ : ℝ)) * α))‖ ≤
          geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) := by
      intro s₁ s₂ hs₁ hs₂
      simp only [Finset.mem_Icc] at hs₁ hs₂
      by_cases hV : V + 1 ≤ s₁ ∧ V + 1 ≤ s₂
      · set B_r : ℕ := min (min (2 * D) (M / (V + 1))) (min (M / s₁) (M / s₂))
        have hfilt : Rset.filter (fun r => V + 1 ≤ s₁ ∧ s₁ ≤ M / r ∧ V + 1 ≤ s₂ ∧ s₂ ≤ M / r) =
            Finset.Icc (D + 1) B_r := by
          ext r
          simp only [Rset, B_r, Finset.mem_filter, Finset.mem_Icc, le_min_iff]
          constructor
          · rintro ⟨⟨hr1, hr2, hr3⟩, _, h1, _, h2⟩
            have hr_pos : 0 < r := by omega
            have hs1_pos : 0 < s₁ := by omega
            have hs2_pos : 0 < s₂ := by omega
            have hm1 : r ≤ M / s₁ := (Nat.le_div_iff_mul_le hs1_pos).mpr
              (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr_pos).mp h1)
            have hm2 : r ≤ M / s₂ := (Nat.le_div_iff_mul_le hs2_pos).mpr
              (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr_pos).mp h2)
            exact ⟨hr1, ⟨hr2, hr3⟩, hm1, hm2⟩
          · rintro ⟨hr1, ⟨hr2, hr3⟩, hm1, hm2⟩
            have hr_pos : 0 < r := by omega
            have hs1_pos : 0 < s₁ := by omega
            have hs2_pos : 0 < s₂ := by omega
            have h1 : s₁ ≤ M / r := (Nat.le_div_iff_mul_le hr_pos).mpr
              (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hs1_pos).mp hm1)
            have h2 : s₂ ≤ M / r := (Nat.le_div_iff_mul_le hr_pos).mpr
              (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hs2_pos).mp hm2)
            exact ⟨⟨hr1, hr2, hr3⟩, hV.1, h1, hV.2, h2⟩
        rw [hfilt]
        have hcard : ((Finset.Icc (D + 1) B_r).card : ℝ) ≤ (D : ℝ) := by
          rw [Nat.card_Icc]
          have hB_le : B_r ≤ 2 * D := le_trans (min_le_left _ _) (min_le_left _ _)
          exact_mod_cast (by omega : B_r + 1 - (D + 1) ≤ D)
        exact norm_sum_exp_Icc_le_geoBound (D + 1) B_r (D : ℝ) hcard (((s₁ : ℝ) - (s₂ : ℝ)) * α)
      · have hemp : Rset.filter (fun r => V + 1 ≤ s₁ ∧ s₁ ≤ M / r ∧ V + 1 ≤ s₂ ∧ s₂ ≤ M / r) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; tauto
        rw [hemp, Finset.sum_empty, norm_zero]
        exact geoBound_nonneg (Nat.cast_nonneg D) _
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hvm_le : ∀ s ∈ Finset.Icc 1 Smax, ‖(ArithmeticFunction.vonMangoldt s : ℂ)‖ ≤ Real.log (M : ℝ) := by
      intro s hs
      simp only [Finset.mem_Icc] at hs
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hsM : s ≤ M := le_trans hs.2 (Nat.div_le_self M D)
      exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast hsM))
    have hnorm_sum : ∑ r ∈ Rset, ‖g r‖ ^ 2 ≤
        (Real.log (M : ℝ)) ^ 2 *
          ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
            geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) := by
      have hnn : 0 ≤ ∑ r ∈ Rset, ‖g r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm_eq : ∑ r ∈ Rset, ‖g r‖ ^ 2 = ‖((∑ r ∈ Rset, ‖g r‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hnorm_eq, hexpand]
      calc ‖∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
              (ArithmeticFunction.vonMangoldt s₁ : ℂ) * (ArithmeticFunction.vonMangoldt s₂ : ℂ) *
                ∑ r ∈ Rset.filter (fun r => V + 1 ≤ s₁ ∧ s₁ ≤ M / r ∧ V + 1 ≤ s₂ ∧ s₂ ≤ M / r),
                  eC ((r : ℝ) * (((s₁ : ℝ) - (s₂ : ℝ)) * α))‖
          ≤ ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
              ‖(ArithmeticFunction.vonMangoldt s₁ : ℂ) * (ArithmeticFunction.vonMangoldt s₂ : ℂ) *
                ∑ r ∈ Rset.filter (fun r => V + 1 ≤ s₁ ∧ s₁ ≤ M / r ∧ V + 1 ≤ s₂ ∧ s₂ ≤ M / r),
                  eC ((r : ℝ) * (((s₁ : ℝ) - (s₂ : ℝ)) * α))‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
              (Real.log (M : ℝ)) ^ 2 * geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) := by
            refine Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₂ hs₂ => ?_
            rw [norm_mul, norm_mul]
            have h1 := hvm_le s₁ hs₁
            have h2 := hvm_le s₂ hs₂
            have h3 := hinner_geo s₁ s₂ hs₁ hs₂
            have h12 : ‖(ArithmeticFunction.vonMangoldt s₁ : ℂ)‖ * ‖(ArithmeticFunction.vonMangoldt s₂ : ℂ)‖ ≤
                (Real.log (M : ℝ)) ^ 2 := by
              rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) hlogM_nn
            exact mul_le_mul h12 h3 (norm_nonneg _) (sq_nonneg _)
        _ = (Real.log (M : ℝ)) ^ 2 *
              ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
                geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) := by
            simp_rw [← Finset.mul_sum]
    have hdiag_off :
        ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
            geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) ≤
        (Smax : ℝ) * (D : ℝ) + 2 * (Smax : ℝ) * ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α) := by
      have hsplit2 : ∀ s₁ ∈ Finset.Icc 1 Smax,
          ∑ s₂ ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) ≤
            (D : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α) := by
        intro s₁ hs₁
        simp only [Finset.mem_Icc] at hs₁
        set Slt := (Finset.Icc 1 Smax).filter (fun s₂ => s₂ < s₁)
        set Seq := (Finset.Icc 1 Smax).filter (fun s₂ => s₂ = s₁)
        set Sgt := (Finset.Icc 1 Smax).filter (fun s₂ => s₁ < s₂)
        have hpart :
            ∑ s₂ ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) =
              (∑ s₂ ∈ Seq, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α)) +
              (∑ s₂ ∈ Slt, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α)) +
              (∑ s₂ ∈ Sgt, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α)) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Smax) (fun s₂ => s₂ = s₁)
            (fun s₂ => geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α))).symm
          have h2 := (Finset.sum_filter_add_sum_filter_not
            ((Finset.Icc 1 Smax).filter (fun s₂ => ¬ (s₂ = s₁))) (fun s₂ => s₂ < s₁)
            (fun s₂ => geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α))).symm
          have hf1 : ((Finset.Icc 1 Smax).filter (fun s₂ => ¬ (s₂ = s₁))).filter (fun s₂ => s₂ < s₁) = Slt := by
            ext s₂
            simp only [Slt, Finset.mem_filter]
            exact ⟨fun ⟨⟨hm, _⟩, hlt⟩ => ⟨hm, hlt⟩, fun ⟨hm, hlt⟩ => ⟨⟨hm, ne_of_lt hlt⟩, hlt⟩⟩
          have hf2 : ((Finset.Icc 1 Smax).filter (fun s₂ => ¬ (s₂ = s₁))).filter (fun s₂ => ¬ (s₂ < s₁)) = Sgt := by
            ext s₂
            simp only [Sgt, Finset.mem_filter]
            exact ⟨fun ⟨⟨hm, hne⟩, hnotlt⟩ => ⟨hm, by omega⟩, fun ⟨hm, hgt⟩ => ⟨⟨hm, by omega⟩, by omega⟩⟩
          rw [h1, h2, hf1, hf2]
          ring
        rw [hpart]
        have hSeq : ∑ s₂ ∈ Seq, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) ≤ (D : ℝ) := by
          have hcard : Seq.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun x hx y hy => ?_
            simp only [Seq, Finset.mem_filter] at hx hy
            omega
          calc ∑ s₂ ∈ Seq, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α)
              ≤ ∑ _s₂ ∈ Seq, (D : ℝ) := Finset.sum_le_sum fun _ _ => geoBound_le_left _ _
            _ = (Seq.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * (D : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg D)
            _ = (D : ℝ) := one_mul _
        have hSlt : ∑ s₂ ∈ Slt, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) ≤
            ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α) := by
          have hsum_img : ∑ s₂ ∈ Slt, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) =
              ∑ h ∈ Slt.image (fun s₂ => s₁ - s₂), geoBound (D : ℝ) ((h : ℝ) * α) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
              simp only [Slt, Finset.mem_filter] at hs₂
              congr 1
              have : ((s₁ - s₂ : ℕ) : ℝ) = (s₁ : ℝ) - (s₂ : ℝ) := Nat.cast_sub (le_of_lt hs₂.2)
              rw [this]
            · intro a ha b hb heq
              simp only [Finset.mem_coe, Slt, Finset.mem_filter] at ha hb
              dsimp only at heq
              omega
          rw [hsum_img]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => geoBound_nonneg (Nat.cast_nonneg D) _
          intro h hh
          rw [Finset.mem_image] at hh
          obtain ⟨s₂, hs₂, rfl⟩ := hh
          simp only [Slt, Finset.mem_filter, Finset.mem_Icc] at hs₂ ⊢
          omega
        have hSgt : ∑ s₂ ∈ Sgt, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) ≤
            ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α) := by
          have hsum_img : ∑ s₂ ∈ Sgt, geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α) =
              ∑ h ∈ Sgt.image (fun s₂ => s₂ - s₁), geoBound (D : ℝ) ((h : ℝ) * α) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
              simp only [Sgt, Finset.mem_filter] at hs₂
              have hcast : ((s₂ - s₁ : ℕ) : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := Nat.cast_sub (le_of_lt hs₂.2)
              have hneg : (((s₁ : ℝ) - (s₂ : ℝ)) * α) = -(((s₂ - s₁ : ℕ) : ℝ) * α) := by
                rw [hcast]; ring
              rw [hneg, geoBound_neg]
            · intro a ha b hb heq
              simp only [Finset.mem_coe, Sgt, Finset.mem_filter] at ha hb
              dsimp only at heq
              omega
          rw [hsum_img]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => geoBound_nonneg (Nat.cast_nonneg D) _
          intro h hh
          rw [Finset.mem_image] at hh
          obtain ⟨s₂, hs₂, rfl⟩ := hh
          simp only [Sgt, Finset.mem_filter, Finset.mem_Icc] at hs₂ ⊢
          omega
        linarith
      calc ∑ s₁ ∈ Finset.Icc 1 Smax, ∑ s₂ ∈ Finset.Icc 1 Smax,
              geoBound (D : ℝ) (((s₁ : ℝ) - (s₂ : ℝ)) * α)
          ≤ ∑ _s₁ ∈ Finset.Icc 1 Smax,
              ((D : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α)) :=
            Finset.sum_le_sum hsplit2
        _ = (Smax : ℝ) * ((D : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : Smax + 1 - 1 = Smax := Nat.add_sub_cancel Smax 1
            rw [hcard]
        _ = (Smax : ℝ) * (D : ℝ) + 2 * (Smax : ℝ) * ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α) := by
            ring
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hSmax_le : (Smax : ℝ) ≤ (M : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos]
      exact_mod_cast Nat.div_mul_le_self M D
    have hSD_le : (Smax : ℝ) * (D : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self M D
    have hgeo_S := sum_geoBound_le hq hcop hα Smax (Nat.cast_nonneg D)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
      linarith
    have hgeo_bound : ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α) ≤
        27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
      have h1 : (Smax : ℝ) * (D : ℝ) / (q : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right hSD_le hq_pos.le
      have h2 : 4 * ((Smax : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
          4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hlogq_nn
      linarith
    have h2S : 2 * (Smax : ℝ) * ∑ h ∈ Finset.Icc 1 Smax, geoBound (D : ℝ) ((h : ℝ) * α) ≤
        2 * ((M : ℝ) / (D : ℝ)) *
          (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)) := by
      refine mul_le_mul (by linarith) hgeo_bound
        (Finset.sum_nonneg fun _ _ => geoBound_nonneg (Nat.cast_nonneg D) _) (by positivity)
    refine le_trans hnorm_sum (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    linarith
  have hlogD_nn : 0 ≤ Real.log (2 * (D : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (D : ℝ) := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    linarith [Real.log_nonneg this]
  have hrhs_nn : 0 ≤ 2 * (D : ℝ) * (Real.log (2 * (D : ℝ)) + 1) ^ 3 := by positivity
  calc ‖∑ r ∈ Rset, (c3 U r : ℂ) * g r‖ ^ 2
      ≤ (∑ r ∈ Rset, (c3 U r) ^ 2) * (∑ r ∈ Rset, ‖g r‖ ^ 2) := hCS
    _ ≤ (2 * (D : ℝ) * (Real.log (2 * (D : ℝ)) + 1) ^ 3) *
          ((Real.log (M : ℝ)) ^ 2 *
            ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
              (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)))) :=
        mul_le_mul hc3_sum hg_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) hrhs_nn
    _ = 2 * (D : ℝ) * (Real.log (2 * (D : ℝ)) + 1) ^ 3 * (Real.log (M : ℝ)) ^ 2 *
          ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
            (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1))) := by
        ring

private lemma nat_log2_succ_le {N X : ℕ} (hX1 : 1 ≤ X) (hXN : X ≤ N) :
    ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (N : ℝ) + 2) := by
  have hpow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 X ≤ (N : ℝ) := by exact_mod_cast le_trans hpow hXN
  have hlog := Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith

private lemma vaughan_S1_bound {N M U q a : ℕ} (hN : 2 ^ 16 ≤ N) (hMN : M ≤ N)
    (hU1 : 1 ≤ U) (hUN : U ≤ N) (hq2 : 2 ≤ q) (hqN : q ≤ N) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16))
    (hq_ub : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((15 : ℝ) / 16))
    (hU_rpow : (U : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16)) :
    ‖∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
        ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC (((d * n : ℕ) : ℝ) * α)‖ ≤
      150 * (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by
  set L : ℝ := Real.log (N : ℝ) + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hL_ge3 : (3 : ℝ) ≤ L := by linarith
  have hlogq_le : Real.log (q : ℝ) + 1 ≤ L := by
    have := Real.log_le_log hq_pos (show (q : ℝ) ≤ (N : ℝ) by exact_mod_cast hqN)
    linarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
    linarith
  have h1 : ‖∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
        ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC (((d * n : ℕ) : ℝ) * α)‖ ≤
      Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 U, geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
    calc ‖∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
            ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC (((d * n : ℕ) : ℝ) * α)‖
        ≤ ∑ d ∈ Finset.Icc 1 U,
            ‖(ArithmeticFunction.moebius d : ℂ) *
              ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC (((d * n : ℕ) : ℝ) * α)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 U, Real.log (N : ℝ) * geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
          refine Finset.sum_le_sum fun d hd => ?_
          simp only [Finset.mem_Icc] at hd
          rw [norm_mul]
          have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact abs_moebius_real_le_one d
          have hsum_eq :
              ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC (((d * n : ℕ) : ℝ) * α) =
              ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC ((n : ℝ) * ((d : ℝ) * α)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            congr 2; push_cast; ring
          rw [hsum_eq]
          by_cases hMd : M / d = 0
          · rw [hMd]
            simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
              Finset.sum_empty, norm_zero, mul_zero]
            exact mul_nonneg (by linarith) (geoBound_nonneg (by positivity) _)
          · have hMd1 : 1 ≤ M / d := Nat.pos_of_ne_zero hMd
            have hinner := norm_sum_log_exp_le (M / d) hMd1 ((d : ℝ) * α)
            have hlog_le : Real.log ((M / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by exact_mod_cast hMd1)
                (by exact_mod_cast le_trans (Nat.div_le_self M d) hMN)
            have hMd_le : ((M / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              rw [le_div_iff₀ hd_pos]
              exact_mod_cast le_trans (Nat.div_mul_le_self M d) hMN
            have hgeo_mono : geoBound ((M / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
                geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
              unfold geoBound
              split_ifs
              · exact hMd_le
              · exact min_le_min_right _ hMd_le
            have hbound : ‖∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC ((n : ℝ) * ((d : ℝ) * α))‖ ≤
                Real.log (N : ℝ) * geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) :=
              le_trans hinner (mul_le_mul hlog_le hgeo_mono
                (geoBound_nonneg (Nat.cast_nonneg _) _) (by linarith))
            calc ‖(ArithmeticFunction.moebius d : ℂ)‖ *
                  ‖∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC ((n : ℝ) * ((d : ℝ) * α))‖
                ≤ 1 * (Real.log (N : ℝ) * geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α)) :=
                  mul_le_mul hmu hbound (norm_nonneg _) (by norm_num)
              _ = Real.log (N : ℝ) * geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := one_mul _
      _ = Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 U, geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
          rw [← Finset.mul_sum]
  have hdy := sum_dyadic_geoBound hq2 hcop hα U N hU1 (by omega)
  have hlogU : ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ 2 * L := nat_log2_succ_le hU1 hUN
  have hbrack :
      54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * (U : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
        70 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
    have h54 : 54 * ((N : ℝ) / (q : ℝ)) ≤ 54 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
      have : (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
        nlinarith [Real.rpow_pos_of_pos hN_pos ((15 : ℝ) / 16)]
      linarith
    have h4 : 4 * (2 * (U : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
        16 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
      have hsum : 2 * (U : ℝ) + (q : ℝ) ≤ 4 * (N : ℝ) ^ ((15 : ℝ) / 16) := by linarith
      calc 4 * (2 * (U : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)
          ≤ (4 * (4 * (N : ℝ) ^ ((15 : ℝ) / 16))) * L :=
            mul_le_mul (by linarith) hlogq_le hlogq_nn (by positivity)
        _ = 16 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by ring
    linarith
  have h15_31 : (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (N : ℝ) ^ ((31 : ℝ) / 32) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hL3_L4 : L ^ 3 ≤ L ^ 4 := by
    have : L ^ 3 * 1 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show L ^ 3 * L = L ^ 4 by ring]
  have hdy_le : ∑ d ∈ Finset.Icc 1 U, geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) ≤
      140 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 2 := by
    have hnn : 0 ≤ 54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * (U : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
      positivity
    calc ∑ d ∈ Finset.Icc 1 U, geoBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α)
        ≤ ((Nat.log 2 U + 1 : ℕ) : ℝ) *
            (54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * (U : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)) := hdy
      _ ≤ (2 * L) * (70 * (N : ℝ) ^ ((15 : ℝ) / 16) * L) :=
          mul_le_mul hlogU hbrack hnn (by positivity)
      _ = 140 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 2 := by ring
  calc ‖∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
          ∑ n ∈ Finset.Icc 1 (M / d), (Real.log (n : ℝ) : ℂ) * eC (((d * n : ℕ) : ℝ) * α)‖
      ≤ Real.log (N : ℝ) * (140 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 2) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hdy_le (by linarith))
    _ ≤ L * (140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h15_31 (by norm_num)) (by positivity))
          (by positivity) (by positivity)
    _ = 140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3 := by ring
    _ ≤ 150 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4 := by
        have h1' : 140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3 ≤ 140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4 :=
          mul_le_mul_of_nonneg_left hL3_L4 (by positivity)
        have hnn : 0 ≤ (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4 := by positivity
        linarith

private lemma vaughan_S2_bound {N M U q a : ℕ} (hN : 2 ^ 16 ≤ N) (hMN : M ≤ N)
    (hU1 : 1 ≤ U) (hUU_le : U * U ≤ N) (hq2 : 2 ≤ q) (hqN : q ≤ N) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16))
    (hq_ub : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((15 : ℝ) / 16))
    (hUU_rpow : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16)) :
    ‖∑ k ∈ Finset.Icc 1 (U * U), (c2 U U k : ℂ) *
        ∑ l ∈ Finset.Icc 1 (M / k), eC (((k * l : ℕ) : ℝ) * α)‖ ≤
      150 * (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by
  set L : ℝ := Real.log (N : ℝ) + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hL_ge3 : (3 : ℝ) ≤ L := by linarith
  have hlogq_le : Real.log (q : ℝ) + 1 ≤ L := by
    have := Real.log_le_log hq_pos (show (q : ℝ) ≤ (N : ℝ) by exact_mod_cast hqN)
    linarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
    linarith
  have h1 : ‖∑ k ∈ Finset.Icc 1 (U * U), (c2 U U k : ℂ) *
        ∑ l ∈ Finset.Icc 1 (M / k), eC (((k * l : ℕ) : ℝ) * α)‖ ≤
      Real.log (N : ℝ) * ∑ k ∈ Finset.Icc 1 (U * U), geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) := by
    calc ‖∑ k ∈ Finset.Icc 1 (U * U), (c2 U U k : ℂ) *
            ∑ l ∈ Finset.Icc 1 (M / k), eC (((k * l : ℕ) : ℝ) * α)‖
        ≤ ∑ k ∈ Finset.Icc 1 (U * U),
            ‖(c2 U U k : ℂ) * ∑ l ∈ Finset.Icc 1 (M / k), eC (((k * l : ℕ) : ℝ) * α)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (U * U), Real.log (N : ℝ) * geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hc2 : |c2 U U k| ≤ Real.log (N : ℝ) :=
            le_trans (abs_c2_le_log U U k hk.1)
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast le_trans hk.2 hUU_le))
          have hsum_eq :
              ∑ l ∈ Finset.Icc 1 (M / k), eC (((k * l : ℕ) : ℝ) * α) =
              ∑ l ∈ Finset.Icc 1 (M / k), eC ((l : ℝ) * ((k : ℝ) * α)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            congr 1; push_cast; ring
          rw [hsum_eq]
          have hcard : ((Finset.Icc 1 (M / k)).card : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            rw [le_div_iff₀ hk_pos]
            exact_mod_cast le_trans (Nat.div_mul_le_self M k) hMN
          have hinner := norm_sum_exp_Icc_le_geoBound 1 (M / k) ((N : ℝ) / (k : ℝ)) hcard ((k : ℝ) * α)
          exact mul_le_mul hc2 hinner (norm_nonneg _) (by linarith)
      _ = Real.log (N : ℝ) * ∑ k ∈ Finset.Icc 1 (U * U), geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) := by
          rw [← Finset.mul_sum]
  have hUU1 : 1 ≤ U * U := Nat.mul_pos hU1 hU1
  have hdy := sum_dyadic_geoBound hq2 hcop hα (U * U) N hUU1 (by omega)
  have hlogUU : ((Nat.log 2 (U * U) + 1 : ℕ) : ℝ) ≤ 2 * L := nat_log2_succ_le hUU1 hUU_le
  have hbrack :
      54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * ((U * U : ℕ) : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
        70 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
    have h54 : 54 * ((N : ℝ) / (q : ℝ)) ≤ 54 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
      have : (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
        nlinarith [Real.rpow_pos_of_pos hN_pos ((15 : ℝ) / 16)]
      linarith
    have h4 : 4 * (2 * ((U * U : ℕ) : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
        16 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by
      have hsum : 2 * ((U * U : ℕ) : ℝ) + (q : ℝ) ≤ 4 * (N : ℝ) ^ ((15 : ℝ) / 16) := by linarith
      calc 4 * (2 * ((U * U : ℕ) : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)
          ≤ (4 * (4 * (N : ℝ) ^ ((15 : ℝ) / 16))) * L :=
            mul_le_mul (by linarith) hlogq_le hlogq_nn (by positivity)
        _ = 16 * (N : ℝ) ^ ((15 : ℝ) / 16) * L := by ring
    linarith
  have h15_31 : (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (N : ℝ) ^ ((31 : ℝ) / 32) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hL3_L4 : L ^ 3 ≤ L ^ 4 := by
    have : L ^ 3 * 1 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show L ^ 3 * L = L ^ 4 by ring]
  have hdy_le : ∑ k ∈ Finset.Icc 1 (U * U), geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α) ≤
      140 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 2 := by
    have hnn : 0 ≤ 54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * ((U * U : ℕ) : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
      positivity
    calc ∑ k ∈ Finset.Icc 1 (U * U), geoBound ((N : ℝ) / (k : ℝ)) ((k : ℝ) * α)
        ≤ ((Nat.log 2 (U * U) + 1 : ℕ) : ℝ) *
            (54 * ((N : ℝ) / (q : ℝ)) + 4 * (2 * ((U * U : ℕ) : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)) := hdy
      _ ≤ (2 * L) * (70 * (N : ℝ) ^ ((15 : ℝ) / 16) * L) :=
          mul_le_mul hlogUU hbrack hnn (by positivity)
      _ = 140 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 2 := by ring
  calc ‖∑ k ∈ Finset.Icc 1 (U * U), (c2 U U k : ℂ) *
          ∑ l ∈ Finset.Icc 1 (M / k), eC (((k * l : ℕ) : ℝ) * α)‖
      ≤ Real.log (N : ℝ) * (140 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 2) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hdy_le (by linarith))
    _ ≤ L * (140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h15_31 (by norm_num)) (by positivity))
          (by positivity) (by positivity)
    _ = 140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3 := by ring
    _ ≤ 150 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4 := by
        have h1' : 140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3 ≤ 140 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4 :=
          mul_le_mul_of_nonneg_left hL3_L4 (by positivity)
        have hnn : 0 ≤ (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4 := by positivity
        linarith

private lemma vaughan_S3_block_bound {N M U D q a : ℕ} (hN : 2 ^ 16 ≤ N) (hMN : M ≤ N) (hM2 : 2 ≤ M)
    (hU4 : 4 ≤ U) (hD_ge_U : U ≤ D) (hD_le_R : D ≤ M / (U + 1)) (hq2 : 2 ≤ q) (hqN : q ≤ N)
    (hcop : Nat.Coprime a q) {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16))
    (hq_ub : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((15 : ℝ) / 16))
    (hU_lb : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (U : ℝ)) :
    ‖∑ r ∈ Finset.Icc (D + 1) (min (2 * D) (M / (U + 1))), (c3 U r : ℂ) *
      ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ ≤
      200 * (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 3 := by
  set L : ℝ := Real.log (N : ℝ) + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hD_pos : 1 ≤ D := by omega
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ))
    linarith
  have hlogq_le : Real.log (q : ℝ) + 1 ≤ L := by
    have := Real.log_le_log hq_pos (show (q : ℝ) ≤ (N : ℝ) by exact_mod_cast hqN)
    linarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
    linarith
  have hN_rpow_mono : ∀ {x y : ℝ}, x ≤ y → (N : ℝ) ^ x ≤ (N : ℝ) ^ y := fun hxy =>
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hxy
  have hsq := typeII_block_sq_le hq2 hcop hα M U U D hM2 hD_pos
  have hD_ub : (D : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (D : ℝ) ≤ (N : ℝ) / (U : ℝ) := by
      rw [le_div_iff₀ hU_pos]
      have hmul : D * U ≤ M := le_trans (Nat.mul_le_mul_right U hD_le_R)
        (le_trans (Nat.mul_le_mul_left (M / (U + 1)) (by omega : U ≤ U + 1)) (Nat.div_mul_le_self M (U + 1)))
      exact_mod_cast le_trans hmul hMN
    have h2 : (N : ℝ) / (U : ℝ) ≤ (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hU_lb
    have h3 : (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) = 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have hne : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hne]; linarith
    linarith
  have hD_lb : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (D : ℝ) :=
    le_trans hU_lb (by exact_mod_cast hD_ge_U)
  have h2D_le : 2 * D ≤ N := by
    have h1 : D * 2 ≤ D * (U + 1) := Nat.mul_le_mul_left D (by omega)
    have h2 : D * (U + 1) ≤ M := le_trans (Nat.mul_le_mul_right (U + 1) hD_le_R) (Nat.div_mul_le_self M (U + 1))
    omega
  have hlog2D : Real.log (2 * (D : ℝ)) + 1 ≤ L := by
    have hle : 2 * (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2D_le
    have := Real.log_le_log (by positivity) hle
    linarith
  have hlogM : Real.log (M : ℝ) ≤ L := by
    have := Real.log_le_log (show (0 : ℝ) < (M : ℝ) by exact_mod_cast (by omega : 0 < M))
      (show (M : ℝ) ≤ (N : ℝ) by exact_mod_cast hMN)
    linarith
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  have hND : (N : ℝ) * (D : ℝ) ≤ 2 * (N : ℝ) ^ ((31 : ℝ) / 16) := by
    calc (N : ℝ) * (D : ℝ)
        ≤ (N : ℝ) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hD_ub (Nat.cast_nonneg N)
      _ = 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by rw [Real.rpow_one]; ring
      _ = 2 * (N : ℝ) ^ ((7 : ℝ) / 4) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ 2 * (N : ℝ) ^ ((31 : ℝ) / 16) := mul_le_mul_of_nonneg_left (hN_rpow_mono (by norm_num)) (by norm_num)
  have hN2q : (N : ℝ) ^ 2 / (q : ℝ) ≤ (N : ℝ) ^ ((31 : ℝ) / 16) := by
    have heq : (N : ℝ) ^ 2 / (q : ℝ) = (N : ℝ) * ((N : ℝ) / (q : ℝ)) := by ring
    rw [heq]
    calc (N : ℝ) * ((N : ℝ) / (q : ℝ))
        ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 16) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hNq_le (Nat.cast_nonneg N)
      _ = (N : ℝ) ^ ((31 : ℝ) / 16) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hN2D : (N : ℝ) ^ 2 / (D : ℝ) ≤ 2 * (N : ℝ) ^ ((31 : ℝ) / 16) := by
    have h1 : (N : ℝ) ^ 2 / (D : ℝ) ≤ (N : ℝ) ^ 2 / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hD_lb
    have h2 : (N : ℝ) ^ 2 / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) = 2 * (N : ℝ) ^ ((7 : ℝ) / 4) := by
      have hne : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hadd : (N : ℝ) ^ ((7 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ 2 := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hne]; linarith
    have h3 : (N : ℝ) ^ ((7 : ℝ) / 4) ≤ (N : ℝ) ^ ((31 : ℝ) / 16) := hN_rpow_mono (by norm_num)
    linarith
  have hNq : (N : ℝ) * (q : ℝ) ≤ 2 * (N : ℝ) ^ ((31 : ℝ) / 16) := by
    calc (N : ℝ) * (q : ℝ)
        ≤ (N : ℝ) * (2 * (N : ℝ) ^ ((15 : ℝ) / 16)) := mul_le_mul_of_nonneg_left hq_ub (Nat.cast_nonneg N)
      _ = 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 16)) := by rw [Real.rpow_one]; ring
      _ = 2 * (N : ℝ) ^ ((31 : ℝ) / 16) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hinner_prod :
      (D : ℝ) * ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
        (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1))) ≤
      90 * (N : ℝ) ^ ((31 : ℝ) / 16) * L := by
    have hexp :
        (D : ℝ) * ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
          (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1))) =
        (M : ℝ) * (D : ℝ) + 54 * ((M : ℝ) ^ 2 / (q : ℝ)) +
          8 * ((M : ℝ) ^ 2 / (D : ℝ) + (M : ℝ) * (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
      field_simp [hD_pos_r.ne', hq_pos.ne']
      ring
    rw [hexp]
    have h1 : (M : ℝ) * (D : ℝ) ≤ (N : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_right hM_le_N hD_pos_r.le
    have h2 : (M : ℝ) ^ 2 / (q : ℝ) ≤ (N : ℝ) ^ 2 / (q : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_N 2) hq_pos.le
    have h3 : (M : ℝ) ^ 2 / (D : ℝ) ≤ (N : ℝ) ^ 2 / (D : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_N 2) hD_pos_r.le
    have h4 : (M : ℝ) * (q : ℝ) ≤ (N : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hM_le_N hq_pos.le
    have h5 : 8 * ((M : ℝ) ^ 2 / (D : ℝ) + (M : ℝ) * (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
        32 * (N : ℝ) ^ ((31 : ℝ) / 16) * L := by
      have hsum : (M : ℝ) ^ 2 / (D : ℝ) + (M : ℝ) * (q : ℝ) ≤ 4 * (N : ℝ) ^ ((31 : ℝ) / 16) := by linarith
      calc 8 * ((M : ℝ) ^ 2 / (D : ℝ) + (M : ℝ) * (q : ℝ)) * (Real.log (q : ℝ) + 1)
          ≤ (8 * (4 * (N : ℝ) ^ ((31 : ℝ) / 16))) * L :=
            mul_le_mul (by linarith) hlogq_le hlogq_nn (by positivity)
        _ = 32 * (N : ℝ) ^ ((31 : ℝ) / 16) * L := by ring
    have hN31_le : (N : ℝ) ^ ((31 : ℝ) / 16) ≤ (N : ℝ) ^ ((31 : ℝ) / 16) * L := by
      nlinarith [Real.rpow_pos_of_pos hN_pos ((31 : ℝ) / 16)]
    have hN31_nn : 0 ≤ (N : ℝ) ^ ((31 : ℝ) / 16) * L := by positivity
    linarith
  have hlog2D_nn : 0 ≤ Real.log (2 * (D : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (D : ℝ) := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      linarith
    linarith [Real.log_nonneg this]
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hfac : 2 * (Real.log (2 * (D : ℝ)) + 1) ^ 3 * (Real.log (M : ℝ)) ^ 2 ≤ 2 * L ^ 5 := by
    have h1 : (Real.log (2 * (D : ℝ)) + 1) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hlog2D_nn hlog2D 3
    have h2 : (Real.log (M : ℝ)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogM_nn hlogM 2
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    linarith [show L ^ 3 * L ^ 2 = L ^ 5 by ring]
  have hrearr :
      2 * (D : ℝ) * (Real.log (2 * (D : ℝ)) + 1) ^ 3 * (Real.log (M : ℝ)) ^ 2 *
        ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
          (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1))) =
      (2 * (Real.log (2 * (D : ℝ)) + 1) ^ 3 * (Real.log (M : ℝ)) ^ 2) *
        ((D : ℝ) * ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
          (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)))) := by
    ring
  have hinner_nn : 0 ≤ (D : ℝ) * ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
      (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1))) := by
    positivity
  have hpow_sq : ((N : ℝ) ^ ((31 : ℝ) / 32)) ^ 2 = (N : ℝ) ^ ((31 : ℝ) / 16) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  have hsq_final :
      ‖∑ r ∈ Finset.Icc (D + 1) (min (2 * D) (M / (U + 1))), (c3 U r : ℂ) *
        ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ ^ 2 ≤
      (200 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3) ^ 2 := by
    have hrhs_eq : (200 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3) ^ 2 =
        40000 * ((N : ℝ) ^ ((31 : ℝ) / 16) * L ^ 6) := by
      calc (200 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3) ^ 2
          = 40000 * (((N : ℝ) ^ ((31 : ℝ) / 32)) ^ 2 * L ^ 6) := by ring
        _ = 40000 * ((N : ℝ) ^ ((31 : ℝ) / 16) * L ^ 6) := by rw [hpow_sq]
    rw [hrhs_eq]
    calc ‖∑ r ∈ Finset.Icc (D + 1) (min (2 * D) (M / (U + 1))), (c3 U r : ℂ) *
          ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ ^ 2
        ≤ (2 * (Real.log (2 * (D : ℝ)) + 1) ^ 3 * (Real.log (M : ℝ)) ^ 2) *
            ((D : ℝ) * ((M : ℝ) + 2 * ((M : ℝ) / (D : ℝ)) *
              (27 * ((M : ℝ) / (q : ℝ)) + 4 * ((M : ℝ) / (D : ℝ) + (q : ℝ)) * (Real.log (q : ℝ) + 1)))) := by
          rw [← hrearr]; exact hsq
      _ ≤ (2 * L ^ 5) * (90 * (N : ℝ) ^ ((31 : ℝ) / 16) * L) :=
          mul_le_mul hfac hinner_prod hinner_nn (by positivity)
      _ = 180 * ((N : ℝ) ^ ((31 : ℝ) / 16) * L ^ 6) := by ring
      _ ≤ 40000 * ((N : ℝ) ^ ((31 : ℝ) / 16) * L ^ 6) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hsq_final
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

private lemma vaughan_S3_bound {N M U q a : ℕ} (hN : 2 ^ 16 ≤ N) (hMN : M ≤ N) (hM2 : 2 ≤ M)
    (hU4 : 4 ≤ U) (hq2 : 2 ≤ q) (hqN : q ≤ N) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16))
    (hq_ub : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((15 : ℝ) / 16))
    (hU_lb : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (U : ℝ)) :
    ‖∑ r ∈ Finset.Icc (U + 1) (M / (U + 1)), (c3 U r : ℂ) *
        ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ ≤
      600 * (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by
  set L : ℝ := Real.log (N : ℝ) + 2
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ))
    linarith
  set Rmax : ℕ := M / (U + 1)
  set J : ℕ := Nat.log 2 N + 1
  set block : ℕ → Finset ℕ := fun j => Finset.Icc (U * 2 ^ j + 1) (min (2 * (U * 2 ^ j)) Rmax)
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) block := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [block, Finset.mem_Icc, le_min_iff] at hr₁ hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 * (U * 2 ^ j₁) = U * 2 ^ (j₁ + 1) := by rw [pow_succ]; ring
      have : U * 2 ^ (j₁ + 1) ≤ U * 2 ^ j₂ := Nat.mul_le_mul_left U hpow
      omega
    · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 * (U * 2 ^ j₂) = U * 2 ^ (j₂ + 1) := by rw [pow_succ]; ring
      have : U * 2 ^ (j₂ + 1) ≤ U * 2 ^ j₁ := Nat.mul_le_mul_left U hpow
      omega
  have hcov : Finset.Icc (U + 1) Rmax = (Finset.range J).biUnion block := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, block, le_min_iff]
    constructor
    · rintro ⟨hr1, hr2⟩
      have hratio_pos : 1 ≤ (r - 1) / U := Nat.div_pos (by omega) (by omega)
      set j : ℕ := Nat.log 2 ((r - 1) / U)
      have hj_lt : j < J := by
        have hle : (r - 1) / U ≤ N := le_trans (Nat.div_le_self _ _) (by
          have : Rmax ≤ N := le_trans (Nat.div_le_self M (U + 1)) hMN
          omega)
        have := Nat.log_mono_right hle (b := 2)
        omega
      have hlo : 2 ^ j ≤ (r - 1) / U := Nat.pow_log_le_self 2 (by omega)
      have hhi : (r - 1) / U < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hlo_mul : U * 2 ^ j ≤ r - 1 := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mp hlo
        linarith
      have hhi_mul : r - 1 < U * 2 ^ (j + 1) := by
        by_contra hnot
        have : 2 ^ (j + 1) ≤ (r - 1) / U := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr (by linarith)
        omega
      have h2eq : 2 * (U * 2 ^ j) = U * 2 ^ (j + 1) := by rw [pow_succ]; ring
      exact ⟨j, hj_lt, by omega, by omega, hr2⟩
    · rintro ⟨j, _, h1, _, h2⟩
      have h1' : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have : U ≤ U * 2 ^ j := Nat.le_mul_of_pos_right U (by omega)
      exact ⟨by omega, h2⟩
  have hS3_split :
      ‖∑ r ∈ Finset.Icc (U + 1) Rmax, (c3 U r : ℂ) *
        ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ ≤
      ∑ j ∈ Finset.range J,
        ‖∑ r ∈ block j, (c3 U r : ℂ) *
          ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ := by
    rw [hcov, Finset.sum_biUnion hdisj]
    exact norm_sum_le _ _
  have hblock_bound : ∀ j ∈ Finset.range J,
      ‖∑ r ∈ block j, (c3 U r : ℂ) *
        ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖ ≤
      200 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3 := by
    intro j _
    set D : ℕ := U * 2 ^ j
    by_cases hemp : Rmax < D + 1
    · have h0 : block j = ∅ := by
        ext r; simp only [block, Finset.mem_Icc, le_min_iff, Finset.notMem_empty, iff_false]; omega
      rw [h0, Finset.sum_empty, norm_zero]
      positivity
    · have hD_le_R : D ≤ M / (U + 1) := by omega
      have hD_ge_U : U ≤ D := Nat.le_mul_of_pos_right U (Nat.one_le_pow j 2 (by norm_num))
      exact vaughan_S3_block_bound hN hMN hM2 hU4 hD_ge_U hD_le_R hq2 hqN hcop hα hNq_le hq_ub hU_lb
  have hJ_le : (J : ℝ) ≤ 2 * L := nat_log2_succ_le (by omega) le_rfl
  calc ‖∑ r ∈ Finset.Icc (U + 1) Rmax, (c3 U r : ℂ) *
          ∑ s ∈ Finset.Icc (U + 1) (M / r), (ArithmeticFunction.vonMangoldt s : ℂ) * eC (((r * s : ℕ) : ℝ) * α)‖
      ≤ ∑ _j ∈ Finset.range J, (200 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3) :=
        le_trans hS3_split (Finset.sum_le_sum hblock_bound)
    _ = (J : ℝ) * (200 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * L) * (200 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 3) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = 400 * ((N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4) := by ring
    _ ≤ 600 * ((N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 600 * (N : ℝ) ^ ((31 : ℝ) / 32) * L ^ 4 := by ring

private lemma vaughan_minor_bound {N M q a : ℕ} (hN : 2 ^ 16 ≤ N) (hMN : M ≤ N) (hM2 : 2 ≤ M)
    (hQlt : arcCutoff N < q) (hqle : q ≤ N / arcCutoff N) (hcop : Nat.Coprime a q)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖ ≤
      1000 * (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by
  set Q : ℕ := arcCutoff N
  set U : ℕ := Nat.sqrt (Nat.sqrt N)
  have hQ2 : 2 ≤ Q := by
    unfold Q arcCutoff
    have h1 : 2 ^ 8 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have h2 : 2 ^ 4 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
    have h3 : 2 ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hq2 : 2 ≤ q := by omega
  have hU4 : 4 ≤ U := by
    unfold U
    have h1 : 2 ^ 8 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hq_le_N : q ≤ N := le_trans hqle (Nat.div_le_self N Q)
  have hQ_pow16_gt : N < (Q + 1) ^ 16 := by
    unfold Q arcCutoff
    set a1 := Nat.sqrt N
    set a2 := Nat.sqrt a1
    set a3 := Nat.sqrt a2
    set a4 := Nat.sqrt a3
    have h4 : a3 < (a4 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt a3
    have h3 : a2 < (a3 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt a2
    have h2 : a1 < (a2 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt a1
    have h1 : N < (a1 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    have h43 : a3 + 1 ≤ (a4 + 1) ^ 2 := by omega
    have h42 : a2 + 1 ≤ (a4 + 1) ^ 4 := by
      have : a2 < ((a4 + 1) ^ 2) ^ 2 := lt_of_lt_of_le h3 (Nat.pow_le_pow_left h43 2)
      have heq : ((a4 + 1) ^ 2) ^ 2 = (a4 + 1) ^ 4 := by ring
      omega
    have h41 : a1 + 1 ≤ (a4 + 1) ^ 8 := by
      have : a1 < ((a4 + 1) ^ 4) ^ 2 := lt_of_lt_of_le h2 (Nat.pow_le_pow_left h42 2)
      have heq : ((a4 + 1) ^ 4) ^ 2 = (a4 + 1) ^ 8 := by ring
      omega
    have : N < ((a4 + 1) ^ 8) ^ 2 := lt_of_lt_of_le h1 (Nat.pow_le_pow_left h41 2)
    have heq : ((a4 + 1) ^ 8) ^ 2 = (a4 + 1) ^ 16 := by ring
    omega
  have hq_lb : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (q : ℝ) := by
    have h1 : (N : ℝ) ≤ (q : ℝ) ^ (16 : ℕ) := by
      have : Q + 1 ≤ q := by omega
      have hpow : (Q + 1) ^ 16 ≤ q ^ 16 := Nat.pow_le_pow_left this 16
      exact_mod_cast le_of_lt (lt_of_lt_of_le hQ_pow16_gt hpow)
    calc (N : ℝ) ^ ((1 : ℝ) / 16)
        ≤ ((q : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) h1 (by norm_num)
      _ = (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
  have hQ_lb : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (Q : ℝ) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ ((Q + 1 : ℕ) : ℝ) := by
      have hpow : (N : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) ^ (16 : ℕ) := by exact_mod_cast le_of_lt hQ_pow16_gt
      calc (N : ℝ) ^ ((1 : ℝ) / 16)
          ≤ (((Q + 1 : ℕ) : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hpow (by norm_num)
        _ = ((Q + 1 : ℕ) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    push_cast at h1; linarith
  have hq_ub : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((15 : ℝ) / 16) := by
    have h1 : (q : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      exact_mod_cast le_trans (Nat.mul_le_mul_right Q hqle) (Nat.div_mul_le_self N Q)
    have h2 : (N : ℝ) / (Q : ℝ) ≤ (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 16)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hQ_lb
    have h3 : (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 16)) = 2 * (N : ℝ) ^ ((15 : ℝ) / 16) := by
      have hne : (N : ℝ) ^ ((1 : ℝ) / 16) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hadd : (N : ℝ) ^ ((15 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 16) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hne]; linarith
    linarith
  have hU_pow4_le : U ^ 4 ≤ N := by
    unfold U
    have h2 : Nat.sqrt (Nat.sqrt N) ^ 2 ≤ Nat.sqrt N := by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
    have h1 : Nat.sqrt N ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h4 : (Nat.sqrt (Nat.sqrt N) ^ 2) ^ 2 ≤ N := le_trans (Nat.pow_le_pow_left h2 2) h1
    have heq : (Nat.sqrt (Nat.sqrt N) ^ 2) ^ 2 = Nat.sqrt (Nat.sqrt N) ^ 4 := by ring
    omega
  have hU_pow4_gt : N < (U + 1) ^ 4 := by
    unfold U
    have h2 : Nat.sqrt N < (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt N)
    have h1 : N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    have h2' : Nat.sqrt N + 1 ≤ (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by omega
    have h4 : N < ((Nat.sqrt (Nat.sqrt N) + 1) ^ 2) ^ 2 := lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2' 2)
    have heq : ((Nat.sqrt (Nat.sqrt N) + 1) ^ 2) ^ 2 = (Nat.sqrt (Nat.sqrt N) + 1) ^ 4 := by ring
    omega
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (U : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hU_pow4_le
    calc (U : ℝ) = ((U : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hU_pos.le]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hU_lb : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (U : ℝ) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ ((U + 1 : ℕ) : ℝ) := by
      have hpow : (N : ℝ) ≤ ((U + 1 : ℕ) : ℝ) ^ (4 : ℕ) := by exact_mod_cast le_of_lt hU_pow4_gt
      calc (N : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (((U + 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hpow (by norm_num)
        _ = ((U + 1 : ℕ) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hU2r : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 2 ≤ U)
    push_cast at h1; linarith
  have hUU_le : U * U ≤ N := by
    have h2 : U ^ 2 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega : 1 ≤ U) (by norm_num : 2 ≤ 4)
    have hsq : U * U = U ^ 2 := (sq U).symm
    omega
  have hU_leN : U ≤ N := le_trans (Nat.le_mul_of_pos_right U (by omega)) hUU_le
  have hUU_r : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : ((U * U : ℕ) : ℝ) = (U : ℝ) * (U : ℝ) := by push_cast; ring
    rw [h1]
    calc (U : ℝ) * (U : ℝ)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul hU_le hU_le hU_pos.le (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) := by
    rw [div_le_iff₀ hq_pos]
    calc (N : ℝ) = (N : ℝ) ^ ((15 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 16) := by
          rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ (N : ℝ) ^ ((15 : ℝ) / 16) * (q : ℝ) := mul_le_mul_of_nonneg_left hq_lb (by positivity)
  have hN_rpow_mono : ∀ {x y : ℝ}, x ≤ y → (N : ℝ) ^ x ≤ (N : ℝ) ^ y := by
    intro x y hxy
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hxy
  have hS0 :
      ‖∑ m ∈ Finset.Icc 1 (min M U), (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖ ≤
      (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have h1 : ‖∑ m ∈ Finset.Icc 1 (min M U), (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖ ≤
        (U : ℝ) * Real.log (N : ℝ) := by
      calc ‖∑ m ∈ Finset.Icc 1 (min M U), (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖
          ≤ ∑ m ∈ Finset.Icc 1 (min M U), ‖(ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 (min M U), Real.log (N : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            simp only [Finset.mem_Icc, le_min_iff] at hm
            rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast le_trans hm.2.1 hMN))
        _ = ((min M U : ℕ) : ℝ) * Real.log (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (U : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right M U) hlogN_nn
    have hU_small : (U : ℝ) ≤ (N : ℝ) ^ ((31 : ℝ) / 32) := le_trans hU_le (hN_rpow_mono (by norm_num))
    have hL4 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ) + 2) ^ 4 := by
      have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 2 := by linarith
      calc Real.log (N : ℝ) ≤ (Real.log (N : ℝ) + 2) ^ 1 := by simp
        _ ≤ (Real.log (N : ℝ) + 2) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    exact le_trans h1 (mul_le_mul hU_small hL4 hlogN_nn (by positivity))
  have hS1 := vaughan_S1_bound hN hMN (by omega) hU_leN hq2 hq_le_N hcop hα hNq_le hq_ub
    (le_trans hU_le (hN_rpow_mono (by norm_num)))
  have hS2 := vaughan_S2_bound hN hMN (by omega) hUU_le hq2 hq_le_N hcop hα hNq_le hq_ub
    (le_trans hUU_r (hN_rpow_mono (by norm_num)))
  have hS3 := vaughan_S3_bound hN hMN hM2 hU4 hq2 hq_le_N hcop hα hNq_le hq_ub hU_lb
  rw [vaughan_sum_identity M U U (by omega) (fun m => eC ((m : ℝ) * α))]
  have htri : ∀ a b c d : ℂ, ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    linarith [norm_sub_le (a + b - c) d, norm_sub_le (a + b) c, norm_add_le a b]
  have hsum4 := add_le_add (add_le_add (add_le_add hS0 hS1) hS2) hS3
  have hnn : 0 ≤ (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by positivity
  refine le_trans (htri _ _ _ _) (le_trans hsum4 ?_)
  linarith

private lemma bulk_sub_vonMangoldt_le (N : ℕ) (hN : 16 ≤ N) (α : ℝ) :
    ‖(∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)) -
      (∑ m ∈ Finset.Icc 1 (N - Nat.sqrt N),
        (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α))‖ ≤
      4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 2) ^ 2 := by
  set M : ℕ := N - Nat.sqrt N
  set Pset : Finset ℕ := (Finset.Icc (max 3 (Nat.sqrt N)) M).filter Nat.Prime
  have hPsub : Pset ⊆ Finset.Icc 1 M := by
    intro p hp
    simp only [Pset, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    omega
  have hP_eq :
      ∑ p ∈ Pset, (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α) =
      ∑ m ∈ Pset, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Pset, Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  rw [hP_eq]
  have hdiff_eq :
      (∑ m ∈ Pset, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)) -
      (∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)) =
      -(∑ m ∈ (Finset.Icc 1 M) \ Pset, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)) := by
    have hsplit := Finset.sum_sdiff hPsub (f := fun m => (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α))
    rw [← hsplit]
    ring
  rw [hdiff_eq, norm_neg]
  set Bad : Finset ℕ := ((Finset.Icc 1 M) \ Pset).filter IsPrimePow
  have hnorm1 :
      ‖∑ m ∈ (Finset.Icc 1 M) \ Pset, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖ ≤
      ∑ m ∈ Bad, Real.log (N : ℝ) := by
    have hsum_eq :
        ∑ m ∈ (Finset.Icc 1 M) \ Pset, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α) =
        ∑ m ∈ Bad, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α) := by
      rw [← Finset.sum_subset (Finset.filter_subset IsPrimePow ((Finset.Icc 1 M) \ Pset))]
      intro m _ hnot
      simp only [Finset.mem_filter] at hnot
      have hnotpp : ¬ IsPrimePow m := fun hpp => hnot ⟨by assumption, hpp⟩
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnotpp]
      simp
    rw [hsum_eq]
    calc ‖∑ m ∈ Bad, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖
        ≤ ∑ m ∈ Bad, ‖(ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Bad, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [Bad, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hm
          rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast (by omega : m ≤ N)))
  have hBad_sub : Bad ⊆
      Finset.Icc 1 (Nat.sqrt N) ∪
      ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2) := by
    intro m hm
    simp only [Bad, Pset, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨⟨hm1, hmM⟩, hnotP⟩, hpp⟩
    rw [Finset.mem_union]
    by_cases hsmall : m ≤ Nat.sqrt N
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hm1, hsmall⟩)
    · right
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
      have hp2 : 2 ≤ p := hp.two_le
      have hsqrt_ge4 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        simp only [pow_one] at hsmall hmM hnotP
        exact hnotP ⟨⟨by omega, hmM⟩, hp⟩
      have hpk_le : p ^ k ≤ N := by omega
      have hp_sq : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right (by omega) hk2) hpk_le
      have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
      have h2_pow : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_left hp2 k) hpk_le
      have hk_le : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2_pow
      rw [Finset.mem_image]
      exact ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hBad_card : Bad.card ≤ Nat.sqrt N * (Nat.log 2 N + 1) := by
    have c1 : (Finset.Icc 1 (Nat.sqrt N)).card = Nat.sqrt N := by rw [Nat.card_Icc]; omega
    have c2 : (((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2)).card ≤
        Nat.sqrt N * Nat.log 2 N := by
      calc (((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2)).card
          ≤ ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).card := Finset.card_image_le
        _ = (Finset.Icc 1 (Nat.sqrt N)).card * (Finset.Icc 2 (Nat.log 2 N)).card := Finset.card_product _ _
        _ ≤ Nat.sqrt N * Nat.log 2 N := by
            rw [c1, Nat.card_Icc]
            exact Nat.mul_le_mul_left _ (by omega)
    calc Bad.card
        ≤ (Finset.Icc 1 (Nat.sqrt N) ∪
            ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2)).card :=
          Finset.card_le_card hBad_sub
      _ ≤ (Finset.Icc 1 (Nat.sqrt N)).card +
            (((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2)).card :=
          Finset.card_union_le _ _
      _ ≤ Nat.sqrt N + Nat.sqrt N * Nat.log 2 N := by omega
      _ = Nat.sqrt N * (Nat.log 2 N + 1) := by ring
  have hlog2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog
    have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsq : ((Nat.sqrt N : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le N)
    calc (Nat.sqrt N : ℝ) = Real.sqrt ((Nat.sqrt N : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc ‖∑ m ∈ (Finset.Icc 1 M) \ Pset, (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)‖
      ≤ (Bad.card : ℝ) * Real.log (N : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using hnorm1
    _ ≤ ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1)) * Real.log (N : ℝ) := by
        have hcr : (Bad.card : ℝ) ≤ (Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1) := by exact_mod_cast hBad_card
        exact mul_le_mul_of_nonneg_right hcr hlogN_nn
    _ ≤ (Real.sqrt (N : ℝ) * (2 * (Real.log (N : ℝ) + 2))) * (Real.log (N : ℝ) + 2) := by
        have h1 : (Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1) ≤ Real.sqrt (N : ℝ) * (2 * (Real.log (N : ℝ) + 2)) :=
          mul_le_mul hsqrt_le (by linarith) (by positivity) (Real.sqrt_nonneg _)
        exact mul_le_mul h1 (by linarith) hlogN_nn (by positivity)
    _ ≤ 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 2) ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 2) ^ 2 := by positivity
        nlinarith

private lemma bulkEnergy_eq_norm_sq (n : ℕ) (α : ℝ) :
    (bulkCosSum n α) ^ 2 + (bulkSinSum n α) ^ 2 =
      ‖∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)‖ ^ 2 := by
  set S : ℂ := ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)
  have hshift : S * eC (-((n : ℝ) * α)) = (bulkCosSum n α : ℂ) + (bulkSinSum n α : ℂ) * Complex.I := by
    unfold S bulkCosSum bulkSinSum
    rw [Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc, ← eC_add]
    have harg : (p : ℝ) * α + -((n : ℝ) * α) = ((p : ℝ) - (n : ℝ)) * α := by ring
    rw [harg]
    unfold eC
    have h2 : 2 * Real.pi * Complex.I * ((((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) =
        ((2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hnorm_eq : ‖S‖ ^ 2 = ‖S * eC (-((n : ℝ) * α))‖ ^ 2 := by
    rw [norm_mul, norm_eC, mul_one]
  rw [hnorm_eq, hshift, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

end Bounds

private lemma solution_aux : OMA.R_mo_365621_R1_H3_R1_H2_R1.H2 := by
  have hdecay_real :
      Tendsto (fun x : ℝ => 1004 * (Real.log x + 2) ^ 4 / x ^ ((1 : ℝ) / 64)) Filter.atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 256)) Filter.atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 256 by norm_num)).tendsto_div_nhds_zero
    have hconst : Tendsto (fun x : ℝ => (2 : ℝ) / x ^ ((1 : ℝ) / 256)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have hsum : Tendsto (fun x : ℝ => (Real.log x + 2) / x ^ ((1 : ℝ) / 256)) Filter.atTop (𝓝 0) := by
      have h := hlog1.add hconst
      rw [add_zero] at h
      refine h.congr fun x => by ring
    have hpow : Tendsto (fun x : ℝ => ((Real.log x + 2) / x ^ ((1 : ℝ) / 256)) ^ 4) Filter.atTop (𝓝 0) := by
      simpa using hsum.pow 4
    have hmul : Tendsto (fun x : ℝ => 1004 * ((Real.log x + 2) / x ^ ((1 : ℝ) / 256)) ^ 4) Filter.atTop (𝓝 0) := by
      simpa using hpow.const_mul 1004
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 256)) 4, ← Real.rpow_mul (by linarith)]
    norm_num
    ring
  have hball := (Metric.tendsto_atTop.mp hdecay_real) 1 (by norm_num)
  obtain ⟨X₀, hX₀⟩ := hball
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge X₀
  refine ⟨max (2 ^ 15) N₁, fun n hn α q a hQlt hqle hcop hα => ?_⟩
  set N : ℕ := 2 * n
  have hN16 : 2 ^ 16 ≤ N := by
    have : 2 ^ 15 ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hNX : X₀ ≤ (N : ℝ) := by
    have : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N₁ ≤ N)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM2 : 2 ≤ N - Nat.sqrt N := by
    have hsq : Nat.sqrt N ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h2 : 2 * Nat.sqrt N < N := by nlinarith
    omega
  have hv := vaughan_minor_bound hN16 (Nat.sub_le N (Nat.sqrt N)) hM2 hQlt hqle hcop hα
  have hb := bulk_sub_vonMangoldt_le N (by omega) α
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ ((31 : ℝ) / 32) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hL_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 2 := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ))
    linarith
  have hL2_L4 : (Real.log (N : ℝ) + 2) ^ 2 ≤ (Real.log (N : ℝ) + 2) ^ 4 := by
    have : (Real.log (N : ℝ) + 2) ^ 2 * 1 ≤ (Real.log (N : ℝ) + 2) ^ 2 * (Real.log (N : ℝ) + 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith [show (Real.log (N : ℝ) + 2) ^ 2 * (Real.log (N : ℝ) + 2) ^ 2 = (Real.log (N : ℝ) + 2) ^ 4 by ring]
  have hbulk_norm :
      ‖∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)‖ ≤
      1004 * (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by
    set A := ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)
    set B := ∑ m ∈ Finset.Icc 1 (N - Nat.sqrt N),
        (ArithmeticFunction.vonMangoldt m : ℂ) * eC ((m : ℝ) * α)
    have htri : ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
      have : A = (A - B) + B := by ring
      calc ‖A‖ = ‖(A - B) + B‖ := by rw [← this]
        _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
    have hb2 : 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 2) ^ 2 ≤
        4 * (N : ℝ) ^ ((31 : ℝ) / 32) * (Real.log (N : ℝ) + 2) ^ 4 := by
      have hmul := mul_le_mul hsqrt_le hL2_L4 (sq_nonneg _) (by positivity)
      linarith
    linarith
  have hratio_le : 1004 * (Real.log (N : ℝ) + 2) ^ 4 / (N : ℝ) ^ ((1 : ℝ) / 64) ≤ 1 := by
    have hdist := hX₀ (N : ℝ) hNX
    have hnn : 0 ≤ 1004 * (Real.log (N : ℝ) + 2) ^ 4 / (N : ℝ) ^ ((1 : ℝ) / 64) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact le_of_lt hdist
  have hnorm_le :
      ‖∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)‖ ≤
      (N : ℝ) ^ ((63 : ℝ) / 64) := by
    have hpow_eq : (N : ℝ) ^ ((31 : ℝ) / 32) * (N : ℝ) ^ ((1 : ℝ) / 64) = (N : ℝ) ^ ((63 : ℝ) / 64) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hmul : 1004 * (Real.log (N : ℝ) + 2) ^ 4 ≤ (N : ℝ) ^ ((1 : ℝ) / 64) := by
      rwa [div_le_one (Real.rpow_pos_of_pos hN_pos _)] at hratio_le
    calc ‖∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)‖
        ≤ (N : ℝ) ^ ((31 : ℝ) / 32) * (1004 * (Real.log (N : ℝ) + 2) ^ 4) := by linarith
      _ ≤ (N : ℝ) ^ ((31 : ℝ) / 32) * (N : ℝ) ^ ((1 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (N : ℝ) ^ ((63 : ℝ) / 64) := hpow_eq
  change (bulkCosSum n α) ^ 2 + (bulkSinSum n α) ^ 2 ≤ ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32)
  rw [bulkEnergy_eq_norm_sq n α]
  have hsq : ((N : ℝ) ^ ((63 : ℝ) / 64)) ^ 2 = (N : ℝ) ^ ((63 : ℝ) / 32) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  calc ‖∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)‖ ^ 2
      ≤ ((N : ℝ) ^ ((63 : ℝ) / 64)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32) := hsq

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1.H2 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H2.solution_aux
