import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1
-- Credit: @bigdegenenergy
-- Reduces the linear independence measure for (1, pi, omega) to three modular components:
-- (H1) Qualitative Z-linear independence of 1, pi, and the half-lemniscate constant omega
--      (handles all bounded-height triples via finite compactness),
-- (H2) Explicit irrationality measure for the period ratio pi / omega
--      (handles the homogeneous case c = 0), and
-- (H3) Effective inhomogeneous linear independence measure for primitive normalized triples
--      (a, b, c) with 0 < a, b != 0, c != 0, gcd(a, b, c) = 1, and large exact height.

/-!
Reduction of the linear independence measure for `(1, pi, omega)` to qualitative linear
independence, an irrationality measure for `pi / omega` (the homogeneous case `c = 0`),
and a primitive normalized inhomogeneous linear independence measure (`0 < a`, `b != 0`,
`c != 0`, `gcd(a, gcd(b, c)) = 1`).
-/

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

open Real MeasureTheory

private lemma integrableOn_rpow_one_sub {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hint' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ p) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint.comp_sub_left 1).symm
  have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint'
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private lemma integrableOn_lemniscate :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have ht2 : t ^ 2 < 1 := by nlinarith
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
  have h1mt : 0 < 1 - t := by linarith
  have h1mt4 : 0 < 1 - t ^ 4 := by linarith
  have hle : 1 - t ≤ 1 - t ^ 4 := by
    have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
    linarith
  have hsqrt_le : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 4) := Real.sqrt_le_sqrt hle
  have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) hsqrt_le
  have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
      ← one_div]
  rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4)), ← hrpow]
  exact hdiv

private lemma omega_ge_one :
    (1 : ℝ) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hmono :
      (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
    refine MeasureTheory.setIntegral_mono_on hconst integrableOn_lemniscate measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2 : t ^ 2 < 1 := by nlinarith
    have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
    have h1mt4 : 0 < 1 - t ^ 4 := by linarith
    have hsq1 : Real.sqrt (1 - t ^ 4) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [pow_nonneg ht0.le 4])
    exact (le_div_iff₀ (Real.sqrt_pos.mpr h1mt4)).mpr (by linarith)
  have h1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  linarith

private lemma omega_le_two :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤ (2 : ℝ) := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hmono :
      (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 : ℝ) / 2) := by
    refine MeasureTheory.setIntegral_mono_on integrableOn_lemniscate hg measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2 : t ^ 2 < 1 := by nlinarith
    have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
    have h1mt : 0 < 1 - t := by linarith
    have hle : 1 - t ≤ 1 - t ^ 4 := by
      have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
      linarith
    have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) (Real.sqrt_le_sqrt hle)
    have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
        ← one_div]
    linarith
  have heval : (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 : ℝ) / 2)) = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [hsub, integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2))]
    norm_num
  linarith

private lemma nat_gcd_div_gcd (a b c : ℤ) (ha : a ≠ 0) :
    let g : ℕ := Int.gcd a (Int.gcd b c)
    1 ≤ g ∧
    (g : ℤ) ∣ a ∧ (g : ℤ) ∣ b ∧ (g : ℤ) ∣ c ∧
    Int.gcd (a / (g : ℤ)) (Int.gcd (b / (g : ℤ)) (c / (g : ℤ))) = 1 := by
  intro g
  have hg_pos : 0 < g := by
    dsimp [g]
    exact Nat.pos_of_ne_zero fun h0 => ha (Int.gcd_eq_zero_iff.mp h0).1
  have hg_dvd_a : (g : ℤ) ∣ a := Int.gcd_dvd_left a (Int.gcd b c)
  have hg_dvd_bc : g ∣ Int.gcd b c := by
    have h := Int.gcd_dvd_right a (Int.gcd b c)
    exact Int.natCast_dvd_natCast.mp h
  have hg_dvd_b : (g : ℤ) ∣ b :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd_bc) (Int.gcd_dvd_left b c)
  have hg_dvd_c : (g : ℤ) ∣ c :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd_bc) (Int.gcd_dvd_right b c)
  refine ⟨hg_pos, hg_dvd_a, hg_dvd_b, hg_dvd_c, ?_⟩
  set d : ℕ := Int.gcd (a / (g : ℤ)) (Int.gcd (b / (g : ℤ)) (c / (g : ℤ)))
  have hd_dvd_a' : (d : ℤ) ∣ a / (g : ℤ) := Int.gcd_dvd_left _ _
  have hd_dvd_bc' : d ∣ Int.gcd (b / (g : ℤ)) (c / (g : ℤ)) :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hd_dvd_b' : (d : ℤ) ∣ b / (g : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd_bc') (Int.gcd_dvd_left _ _)
  have hd_dvd_c' : (d : ℤ) ∣ c / (g : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd_bc') (Int.gcd_dvd_right _ _)
  have hgd_dvd_a : ((g * d : ℕ) : ℤ) ∣ a := by
    rw [Nat.cast_mul]
    rcases hd_dvd_a' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc a = (g : ℤ) * (a / (g : ℤ)) := (Int.mul_ediv_cancel' hg_dvd_a).symm
      _ = (g : ℤ) * ((d : ℤ) * k) := by rw [hk]
      _ = (g : ℤ) * (d : ℤ) * k := by ring
  have hgd_dvd_b : ((g * d : ℕ) : ℤ) ∣ b := by
    rw [Nat.cast_mul]
    rcases hd_dvd_b' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc b = (g : ℤ) * (b / (g : ℤ)) := (Int.mul_ediv_cancel' hg_dvd_b).symm
      _ = (g : ℤ) * ((d : ℤ) * k) := by rw [hk]
      _ = (g : ℤ) * (d : ℤ) * k := by ring
  have hgd_dvd_c : ((g * d : ℕ) : ℤ) ∣ c := by
    rw [Nat.cast_mul]
    rcases hd_dvd_c' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc c = (g : ℤ) * (c / (g : ℤ)) := (Int.mul_ediv_cancel' hg_dvd_c).symm
      _ = (g : ℤ) * ((d : ℤ) * k) := by rw [hk]
      _ = (g : ℤ) * (d : ℤ) * k := by ring
  have hgd_dvd_bc : g * d ∣ Int.gcd b c := by
    have h1 : g * d ∣ b.natAbs := Int.natCast_dvd.mp hgd_dvd_b
    have h2 : g * d ∣ c.natAbs := Int.natCast_dvd.mp hgd_dvd_c
    exact Nat.dvd_gcd h1 h2
  have hgd_dvd_g : g * d ∣ g := by
    have h1 : g * d ∣ a.natAbs := Int.natCast_dvd.mp hgd_dvd_a
    exact Nat.dvd_gcd h1 hgd_dvd_bc
  have hd_dvd_1 : d ∣ 1 := by
    rcases hgd_dvd_g with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : g * 1 = g * (d * k) := by
      calc g * 1 = g := mul_one g
        _ = g * d * k := hk
        _ = g * (d * k) := by ring
    exact Nat.mul_left_cancel hg_pos hmul
  exact Nat.dvd_one.mp hd_dvd_1

private lemma int_gcd_neg_all (a b c : ℤ) :
    Int.gcd (-a) (Int.gcd (-b) (-c)) = Int.gcd a (Int.gcd b c) := by
  simp [Int.gcd]

private lemma natAbs_ediv_le (x : ℤ) (g : ℕ) (hg : 1 ≤ g) (hdvd : (g : ℤ) ∣ x) :
    (x / (g : ℤ)).natAbs ≤ x.natAbs := by
  have hx : (g : ℤ) * (x / (g : ℤ)) = x := Int.mul_ediv_cancel' hdvd
  have habs : g * (x / (g : ℤ)).natAbs = x.natAbs := by
    have := congrArg Int.natAbs hx
    simpa [Int.natAbs_mul] using this
  calc (x / (g : ℤ)).natAbs = 1 * (x / (g : ℤ)).natAbs := (one_mul _).symm
    _ ≤ g * (x / (g : ℤ)).natAbs := Nat.mul_le_mul_right _ hg
    _ = x.natAbs := habs

/-- Pillar H1: Qualitative Z-linear independence of `1`, `pi`, and the half-lemniscate
constant `omega`. -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → (a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ) ≠ 0

/-- Pillar H2: Explicit irrationality measure for the period ratio `pi / omega`,
handling the homogeneous case `c = 0`. -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ N₀ : ℕ, ∀ (p : ℤ) (q : ℕ), N₀ ≤ q →
    (1 : ℝ) / (q : ℝ) ^ (8 * 10 ^ 9 : ℕ) ≤ |Real.pi / ω - (p : ℝ) / (q : ℝ)|

/-- Pillar H3: Effective inhomogeneous linear independence measure for primitive normalized
triples `(a, b, c)` with `0 < a`, `b ≠ 0`, `c ≠ 0`, `gcd(a, gcd(b, c)) = 1`,
`|a * pi + b * omega + c| < 1`, and large height `max(a, |b|, |c|)`. -/
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ M₀ : ℕ, ∀ (a b c : ℤ),
    0 < a →
    b ≠ 0 →
    c ≠ 0 →
    Int.gcd a (Int.gcd b c) = 1 →
    |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| < 1 →
    M₀ ≤ max a.natAbs (max b.natAbs c.natAbs) →
    (1 : ℝ) / ((max a.natAbs (max b.natAbs c.natAbs) : ℕ) : ℝ) ^ (9 * 10 ^ 9 : ℕ) ≤
      |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)|

theorem main : H1 → H2 → H3 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  have hω_ge1 : (1 : ℝ) ≤ ω := omega_ge_one
  have hω_le2 : ω ≤ (2 : ℝ) := omega_le_two
  have hω_pos : (0 : ℝ) < ω := by linarith
  rcases h2 with ⟨N₀, hH2⟩
  rcases h3 with ⟨M₀, hH3⟩
  let B₀ : ℕ := max (max M₀ (4 * N₀ + 10)) 2
  have hB₀_M₀ : M₀ ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB₀_N₀ : 4 * N₀ + 10 ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB₀_2 : 2 ≤ B₀ := le_max_right _ _
  -- Finite set of bounded triples with a != 0 and b != 0
  let box : Finset ℤ := Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)
  let S_small : Finset (ℤ × ℤ × ℤ) :=
    (box ×ˢ (box ×ˢ box)).filter (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0)
  have hmem_110 : ((1 : ℤ), ((1 : ℤ), (0 : ℤ))) ∈ S_small := by
    simp only [S_small, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩,
      by decide, by decide⟩
  have hS_ne : S_small.Nonempty := ⟨((1 : ℤ), ((1 : ℤ), (0 : ℤ))), hmem_110⟩
  let f : ℤ × ℤ × ℤ → ℝ := fun t => |(t.1 : ℝ) * Real.pi + (t.2.1 : ℝ) * ω + (t.2.2 : ℝ)|
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := Finset.exists_min_image S_small f hS_ne
  set δ : ℝ := f t_min
  have hδ_pos : 0 < δ := by
    have hfilt := (Finset.mem_filter.mp ht_min_mem).2
    have hne := h1 t_min.1 t_min.2.1 t_min.2.2 hfilt.1 hfilt.2
    exact abs_pos.mpr hne
  let H₁ : ℝ := max 1 (-(Real.log δ) / (9 * (10 : ℝ) ^ 9) + 1)
  refine ⟨H₁, ?_⟩
  intro H a b c hH ha hb haH hbH hcH
  have hH_ge1 : (1 : ℝ) ≤ H := le_trans (le_max_left _ _) hH
  have hH_pos : (0 : ℝ) < H := by linarith
  have hH_δ : -(Real.log δ) / (9 * (10 : ℝ) ^ 9) + 1 ≤ H := le_trans (le_max_right _ _) hH
  have hexp_le1 : Real.exp (-(9 * (10 : ℝ) ^ 9) * H) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hexp_le_δ : Real.exp (-(9 * (10 : ℝ) ^ 9) * H) ≤ δ := by
    have harg : -(9 * (10 : ℝ) ^ 9) * H ≤ Real.log δ := by
      have h1' : -(Real.log δ) ≤ (9 * (10 : ℝ) ^ 9) * H := by
        have hpos : (0 : ℝ) < 9 * (10 : ℝ) ^ 9 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hH_δ hpos.le
        have hcancel : (9 * (10 : ℝ) ^ 9) * (-(Real.log δ) / (9 * (10 : ℝ) ^ 9) + 1) =
            -(Real.log δ) + 9 * (10 : ℝ) ^ 9 := by
          field_simp [hpos.ne']
        linarith
      linarith
    calc Real.exp (-(9 * (10 : ℝ) ^ 9) * H)
        ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr harg
      _ = δ := Real.exp_log hδ_pos
  by_cases hbig : (1 : ℝ) ≤ |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)|
  · exact le_trans hexp_le1 hbig
  · push Not at hbig
    -- Divide out g = gcd(a, gcd(b, c)) >= 1
    set g : ℕ := Int.gcd a (Int.gcd b c)
    obtain ⟨hg_ge1, hg_a, hg_b, hg_c, hgcd_prim⟩ := nat_gcd_div_gcd a b c ha
    have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hg_ge1_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge1
    set a₁ : ℤ := a / (g : ℤ)
    set b₁ : ℤ := b / (g : ℤ)
    set c₁ : ℤ := c / (g : ℤ)
    have ha_eq : a = (g : ℤ) * a₁ := (Int.mul_ediv_cancel' hg_a).symm
    have hb_eq : b = (g : ℤ) * b₁ := (Int.mul_ediv_cancel' hg_b).symm
    have hc_eq : c = (g : ℤ) * c₁ := (Int.mul_ediv_cancel' hg_c).symm
    have ha₁_ne : a₁ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha_eq; exact ha ha_eq
    have hb₁_ne : b₁ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hb_eq; exact hb hb_eq
    have ha₁_le : a₁.natAbs ≤ a.natAbs := natAbs_ediv_le a g hg_ge1 hg_a
    have hb₁_le : b₁.natAbs ≤ b.natAbs := natAbs_ediv_le b g hg_ge1 hg_b
    have hc₁_le : c₁.natAbs ≤ c.natAbs := natAbs_ediv_le c g hg_ge1 hg_c
    -- Normalize sign so a2 > 0
    let a₂ : ℤ := if 0 < a₁ then a₁ else -a₁
    let b₂ : ℤ := if 0 < a₁ then b₁ else -b₁
    let c₂ : ℤ := if 0 < a₁ then c₁ else -c₁
    have ha₂_pos : 0 < a₂ := by
      dsimp [a₂]; split_ifs with h <;> omega
    have ha₂_ne : a₂ ≠ 0 := by omega
    have hb₂_ne : b₂ ≠ 0 := by
      dsimp [b₂]; split_ifs <;> omega
    have hgcd₂ : Int.gcd a₂ (Int.gcd b₂ c₂) = 1 := by
      dsimp [a₂, b₂, c₂]
      split_ifs
      · exact hgcd_prim
      · rw [int_gcd_neg_all]; exact hgcd_prim
    have ha₂_abs : a₂.natAbs ≤ a.natAbs := by
      dsimp [a₂]; split_ifs <;> simp [ha₁_le]
    have hb₂_abs : b₂.natAbs ≤ b.natAbs := by
      dsimp [b₂]; split_ifs <;> simp [hb₁_le]
    have hc₂_abs : c₂.natAbs ≤ c.natAbs := by
      dsimp [c₂]; split_ifs <;> simp [hc₁_le]
    have hval_eq :
        |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| =
          (g : ℝ) * |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω + (c₂ : ℝ)| := by
      have h1' : (a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ) =
          (g : ℝ) * ((a₁ : ℝ) * Real.pi + (b₁ : ℝ) * ω + (c₁ : ℝ)) := by
        rw [ha_eq, hb_eq, hc_eq]
        push_cast
        ring
      rw [h1', abs_mul, abs_of_pos hg_pos_r]
      congr 1
      dsimp [a₂, b₂, c₂]
      split_ifs
      · rfl
      · push_cast
        rw [show -(a₁ : ℝ) * Real.pi + -(b₁ : ℝ) * ω + -(c₁ : ℝ) =
            -((a₁ : ℝ) * Real.pi + (b₁ : ℝ) * ω + (c₁ : ℝ)) by ring, abs_neg]
    have hval_ge :
        |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω + (c₂ : ℝ)| ≤
          |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| := by
      rw [hval_eq]
      exact le_mul_of_one_le_left (abs_nonneg _) hg_ge1_r
    have hval₂_lt1 : |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω + (c₂ : ℝ)| < 1 :=
      lt_of_le_of_lt hval_ge hbig
    -- Bound exact height M = max(a2.natAbs, max(b2.natAbs, c2.natAbs)) <= exp H
    set M : ℕ := max a₂.natAbs (max b₂.natAbs c₂.natAbs)
    have hM_le_exp : (M : ℝ) ≤ Real.exp H := by
      have ha₂_exp : (a₂.natAbs : ℝ) ≤ Real.exp H := by
        calc (a₂.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha₂_abs
          _ = |(a : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ ≤ Real.exp H := haH
      have hb₂_exp : (b₂.natAbs : ℝ) ≤ Real.exp H := by
        calc (b₂.natAbs : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast hb₂_abs
          _ = |(b : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ ≤ Real.exp H := hbH
      have hc₂_exp : (c₂.natAbs : ℝ) ≤ Real.exp H := by
        calc (c₂.natAbs : ℝ) ≤ (c.natAbs : ℝ) := by exact_mod_cast hc₂_abs
          _ = |(c : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ ≤ Real.exp H := hcH
      dsimp [M]
      push_cast
      exact max_le ha₂_exp (max_le hb₂_exp hc₂_exp)
    -- Split by small M vs large M
    by_cases hM_small : M ≤ B₀
    · have ha₂_box : a₂ ∈ box := by
        have hle : a₂.natAbs ≤ B₀ := le_trans (le_max_left _ _) hM_small
        simp only [box, Finset.mem_Icc]
        omega
      have hb₂_box : b₂ ∈ box := by
        have hle : b₂.natAbs ≤ B₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_small
        simp only [box, Finset.mem_Icc]
        omega
      have hc₂_box : c₂ ∈ box := by
        have hle : c₂.natAbs ≤ B₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_small
        simp only [box, Finset.mem_Icc]
        omega
      have hmem : (a₂, (b₂, c₂)) ∈ S_small := by
        simp only [S_small, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha₂_box, ⟨hb₂_box, hc₂_box⟩⟩, ha₂_ne, hb₂_ne⟩
      have hge_δ : δ ≤ |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω + (c₂ : ℝ)| := ht_min_le _ hmem
      exact le_trans hexp_le_δ (le_trans hge_δ hval_ge)
    · push Not at hM_small
      by_cases hc₂_zero : c₂ = 0
      · -- Homogeneous case c2 = 0: apply H2
        have hhom_lt1 : |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω| < 1 := by
          simpa [hc₂_zero] using hval₂_lt1
        have ha₂_r_eq : (a₂ : ℝ) = (a₂.natAbs : ℝ) := by
          have h1 : a₂ = (a₂.natAbs : ℤ) := by omega
          conv_lhs => rw [h1]
          simp
        have hb₂_le_4a : b₂.natAbs ≤ 4 * a₂.natAbs + 1 := by
          have htri : |(b₂ : ℝ) * ω| ≤ |(a₂ : ℝ) * Real.pi| + 1 := by
            have h2 : |(b₂ : ℝ) * ω| ≤ |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω| + |(a₂ : ℝ) * Real.pi| := by
              have := abs_sub_le ((b₂ : ℝ) * ω) (-((a₂ : ℝ) * Real.pi)) 0
              rw [sub_zero, sub_zero, sub_neg_eq_add, abs_neg, add_comm ((b₂ : ℝ) * ω)] at this
              linarith
            linarith
          have hb_abs_le : |(b₂ : ℝ)| ≤ |(b₂ : ℝ) * ω| := by
            rw [abs_mul, abs_of_pos hω_pos]
            exact le_mul_of_one_le_right (abs_nonneg _) hω_ge1
          have ha_pi_le : |(a₂ : ℝ) * Real.pi| ≤ 4 * (a₂.natAbs : ℝ) := by
            rw [abs_mul, abs_of_pos Real.pi_pos, ha₂_r_eq, abs_of_nonneg (Nat.cast_nonneg _)]
            have hpi4 : Real.pi < 4 := Real.pi_lt_four
            nlinarith [Nat.cast_nonneg (α := ℝ) a₂.natAbs]
          have hreal : (b₂.natAbs : ℝ) ≤ 4 * (a₂.natAbs : ℝ) + 1 := by
            have hcast : (b₂.natAbs : ℝ) = |(b₂ : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            linarith
          exact_mod_cast hreal
        have hM_le_4a : M ≤ 4 * a₂.natAbs + 1 := by
          dsimp [M]
          rw [hc₂_zero, Int.natAbs_zero]
          omega
        have ha₂_ge_N₀ : N₀ ≤ a₂.natAbs := by omega
        have ha₂_nat_pos : (0 : ℝ) < (a₂.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < a₂.natAbs)
        have ha₂_nat_ge1 : (1 : ℝ) ≤ (a₂.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ a₂.natAbs)
        have hres := hH2 (-b₂) a₂.natAbs ha₂_ge_N₀
        have hident :
            |Real.pi / ω - ((-b₂ : ℤ) : ℝ) / (a₂.natAbs : ℝ)| =
              |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω| / ((a₂.natAbs : ℝ) * ω) := by
          have heq : Real.pi / ω - ((-b₂ : ℤ) : ℝ) / (a₂.natAbs : ℝ) =
              ((a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω) / ((a₂.natAbs : ℝ) * ω) := by
            rw [ha₂_r_eq]
            push_cast
            field_simp [hω_pos.ne', ha₂_nat_pos.ne']
            ring
          rw [heq, abs_div, abs_of_pos (mul_pos ha₂_nat_pos hω_pos)]
        rw [hident, le_div_iff₀ (mul_pos ha₂_nat_pos hω_pos)] at hres
        have ha₂_exp : (a₂.natAbs : ℝ) ≤ Real.exp H := by
          calc (a₂.natAbs : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left a₂.natAbs (max b₂.natAbs c₂.natAbs)
            _ ≤ Real.exp H := hM_le_exp
        have hpow_le : (a₂.natAbs : ℝ) ^ (8 * 10 ^ 9 : ℕ) ≤ Real.exp (8 * (10 : ℝ) ^ 9 * H) := by
          calc (a₂.natAbs : ℝ) ^ (8 * 10 ^ 9 : ℕ)
              ≤ (Real.exp H) ^ (8 * 10 ^ 9 : ℕ) := pow_le_pow_left₀ ha₂_nat_pos.le ha₂_exp _
            _ = Real.exp (((8 * 10 ^ 9 : ℕ) : ℝ) * H) := (Real.exp_nat_mul H _).symm
            _ = Real.exp (8 * (10 : ℝ) ^ 9 * H) := by push_cast; ring_nf
        have hlow : Real.exp (-(9 * (10 : ℝ) ^ 9) * H) ≤
            (1 : ℝ) / (a₂.natAbs : ℝ) ^ (8 * 10 ^ 9 : ℕ) := by
          have hexp_cmp : Real.exp (-(9 * (10 : ℝ) ^ 9) * H) ≤
              Real.exp (-(8 * (10 : ℝ) ^ 9 * H)) := by
            apply Real.exp_le_exp.mpr
            linarith
          have hinv : Real.exp (-(8 * (10 : ℝ) ^ 9 * H)) ≤
              (1 : ℝ) / (a₂.natAbs : ℝ) ^ (8 * 10 ^ 9 : ℕ) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (pow_pos ha₂_nat_pos _) hpow_le
          exact le_trans hexp_cmp hinv
        have hfac : (1 : ℝ) ≤ (a₂.natAbs : ℝ) * ω := one_le_mul_of_one_le_of_one_le ha₂_nat_ge1 hω_ge1
        have hval₂_hom : |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω + (c₂ : ℝ)| =
            |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω| := by
          simp [hc₂_zero]
        have hbound : Real.exp (-(9 * (10 : ℝ) ^ 9) * H) ≤
            |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω + (c₂ : ℝ)| := by
          rw [hval₂_hom]
          calc Real.exp (-(9 * (10 : ℝ) ^ 9) * H)
              ≤ (1 : ℝ) / (a₂.natAbs : ℝ) ^ (8 * 10 ^ 9 : ℕ) := hlow
            _ ≤ ((1 : ℝ) / (a₂.natAbs : ℝ) ^ (8 * 10 ^ 9 : ℕ)) * ((a₂.natAbs : ℝ) * ω) :=
                le_mul_of_one_le_right (by positivity) hfac
            _ ≤ |(a₂ : ℝ) * Real.pi + (b₂ : ℝ) * ω| := hres
        exact le_trans hbound hval_ge
      · -- Inhomogeneous primitive case c2 != 0: apply H3
        have hM_ge_M₀ : M₀ ≤ M := le_trans hB₀_M₀ hM_small.le
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hres := hH3 a₂ b₂ c₂ ha₂_pos hb₂_ne hc₂_zero hgcd₂ hval₂_lt1 hM_ge_M₀
        have hpow_le : (M : ℝ) ^ (9 * 10 ^ 9 : ℕ) ≤ Real.exp (9 * (10 : ℝ) ^ 9 * H) := by
          calc (M : ℝ) ^ (9 * 10 ^ 9 : ℕ)
              ≤ (Real.exp H) ^ (9 * 10 ^ 9 : ℕ) := pow_le_pow_left₀ hM_pos.le hM_le_exp _
            _ = Real.exp (((9 * 10 ^ 9 : ℕ) : ℝ) * H) := (Real.exp_nat_mul H _).symm
            _ = Real.exp (9 * (10 : ℝ) ^ 9 * H) := by push_cast; ring_nf
        have hlow : Real.exp (-(9 * (10 : ℝ) ^ 9) * H) ≤
            (1 : ℝ) / (M : ℝ) ^ (9 * 10 ^ 9 : ℕ) := by
          rw [show -(9 * (10 : ℝ) ^ 9) * H = -(9 * (10 : ℝ) ^ 9 * H) by ring, Real.exp_neg, one_div]
          exact inv_anti₀ (pow_pos hM_pos _) hpow_le
        exact le_trans (le_trans hlow hres) hval_ge

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
