import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib
/-!
The two-variable weighted congruence error after subtracting its continuous area.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
section
open Finset MeasureTheory Real
open scoped Interval SchwartzMap ContDiff
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff

structure ArithmeticInputs : Prop where
  primePowerWeil : ∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→
     letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
     ‖∑ u:ZMod (p^k),if IsUnit u then
       ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
     ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)
end
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head
end H1Head
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
def intervalFourier (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  ∑ j ∈ range L, ZMod.stdAddChar (m * ((A : ZMod q) + (j : ZMod q)))
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)
theorem intervalFourier_norm_le_length (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ ≤ L := by
  unfold intervalFourier
  simpa only [stdAddChar_norm, sum_const, card_range, nsmul_eq_mul, mul_one] using
    norm_sum_le (range L) (fun j ↦ ZMod.stdAddChar
      (m * ((A : ZMod q) + (j : ZMod q))))
theorem intervalFourier_eq_geom (A : ℤ) (L : ℕ) (m : ZMod q) :
    intervalFourier q A L m =
      ZMod.stdAddChar (m * (A : ZMod q)) *
        ∑ j ∈ range L, (ZMod.stdAddChar m) ^ j := by
  simp only [intervalFourier, mul_add, AddChar.map_add_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm m (j : ZMod q), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
theorem intervalFourier_norm_mul (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ * ‖ZMod.stdAddChar m - 1‖ ≤ 2 := by
  rw [intervalFourier_eq_geom, norm_mul, stdAddChar_norm, one_mul, ← norm_mul,
    geom_sum_mul]
  calc
    ‖ZMod.stdAddChar m ^ L - 1‖ ≤ ‖ZMod.stdAddChar m ^ L‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [norm_pow, stdAddChar_norm]; norm_num
private theorem sin_pi_mul_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  have half (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      2 * s ≤ Real.sin (Real.pi * s) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hs0)
      (show Real.pi * s ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact half t h0 ht
  · rw [min_eq_right (by linarith)]
    have h := half (1 - t) (by linarith) (by linarith)
    simpa only [mul_sub, mul_one, Real.sin_pi_sub] using h
theorem stdAddChar_sub_one_lower (k : ℕ) (hk : k ≤ q) :
    4 * min (k : ℝ) ((q : ℝ) - k) ≤
      (q : ℝ) * ‖ZMod.stdAddChar (k : ZMod q) - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
  have ht0 : 0 ≤ (k : ℝ) / q := by positivity
  have ht1 : (k : ℝ) / q ≤ 1 := (div_le_one hq).2 hkR
  have hs := sin_pi_mul_lower ht0 ht1
  have hs0 : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / q)) :=
    (mul_nonneg (by norm_num) (le_min ht0 (by linarith))).trans hs
  have he : ZMod.stdAddChar (k : ZMod q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / q) : ℝ) : ℂ)) := by
    rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * ((k : ℝ) / q) / 2 =
    Real.pi * ((k : ℝ) / q) by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  have hmin : min ((k : ℝ) / q) (1 - (k : ℝ) / q) =
      min (k : ℝ) ((q : ℝ) - k) / q := by
    rw [← min_div_div_right hq.le, sub_div, div_self hq.ne']
  rw [hmin] at hs
  have hh := mul_le_mul_of_nonneg_left hs hq.le
  field_simp at hh
  rw [show Real.pi * ((k : ℝ) / q) = (k : ℝ) * Real.pi / q by ring]
  nlinarith
theorem intervalFourier_norm_le_reciprocals (A : ℤ) (L k : ℕ)
    (hk0 : 0 < k) (hkq : k < q) :
    ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqk : (0 : ℝ) < (q : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkq)
  have hlow := stdAddChar_sub_one_lower k hkq.le
  have hu := intervalFourier_norm_mul A L (k : ZMod q)
  have hm := mul_le_mul_of_nonneg_left hlow
    (norm_nonneg (intervalFourier q A L (k : ZMod q)))
  have huq := mul_le_mul_of_nonneg_left hu hq.le
  rw [Nat.cast_sub hkq.le]
  by_cases hhalf : (k : ℝ) ≤ (q : ℝ) - k
  · rw [min_eq_left hhalf] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / k := by
      apply (le_div_iff₀ hk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right (le_of_not_ge hhalf)] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / ((q : ℝ) - k) := by
      apply (le_div_iff₀ hqk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_left (by positivity))
private theorem sum_zmod_eq_range (f : ZMod q → ℝ) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)
theorem intervalFourier_lone (A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ∑ m : ZMod q, ‖intervalFourier q A L m‖ ≤
      (q : ℝ) * (3 + 2 * Real.log q) := by
  have hq : 0 < q := NeZero.pos q
  rw [sum_zmod_eq_range, sum_range_eq_add_Ico _ hq]
  have hs : ∑ k ∈ Ico 1 q, ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * (2 * (harmonic q : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ Ico 1 q,
          (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) :=
        sum_le_sum fun k hk ↦ intervalFourier_norm_le_reciprocals A L k
          (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
      _ = (q : ℝ) * (2 * ∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) := by
        rw [← mul_sum, sum_add_distrib,
          sum_Ico_reflect (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
        ring
      _ ≤ _ := by
        gcongr
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ ↦ by positivity)
  have hzero : ‖intervalFourier q A L (0 : ZMod q)‖ ≤ (q : ℝ) :=
    (intervalFourier_norm_le_length A L 0).trans (by exact_mod_cast hL)
  have hh := harmonic_le_one_add_log q
  have hp := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ q by positivity)
  simp only [Nat.cast_zero]
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanCRT -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem stdAddChar_mul_modulus (q r : ℕ) [NeZero q] [NeZero r] (z : ℤ) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * (z : ZMod (q * r))) =
      ZMod.stdAddChar (z : ZMod q) := by
  rw [← Int.cast_natCast r, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp
theorem zmod_map_inv_of_isUnit {q r : ℕ} (f : ZMod q →+* ZMod r)
    {u : ZMod q} (hu : IsUnit u) : f u⁻¹ = (f u)⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  rw [ZMod.inv_coe_unit]
  exact (Units.coe_map_inv f.toMonoidHom v).symm.trans
    (ZMod.inv_coe_unit (Units.map f.toMonoidHom v)).symm
theorem stdAddChar_crt (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m * n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((m.gcdB n : ZMod m) * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) * (ZMod.chineseRemainder h z).2) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  have hab : (n : ℤ) * m.gcdB n + (m : ℤ) * m.gcdA n = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at hh
    simpa only [Nat.cast_one, add_comm] using hh.symm
  have he : (a : ZMod (m * n)) =
      (n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n)) +
      (m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n)) := by
    have hh := congrArg (fun t : ℤ ↦ (t : ZMod (m * n))) (congrArg (· * a) hab)
    push_cast at hh
    push_cast
    linear_combination -hh
  have hn : ZMod.stdAddChar
      ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) =
      ZMod.stdAddChar ((m.gcdA n * a : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast m, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  calc
    _ = ZMod.stdAddChar
        ((n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n))) *
        ZMod.stdAddChar
        ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) := by
      rw [← AddChar.map_add_eq_mul, ← he]
    _ = _ := by
      rw [stdAddChar_mul_modulus, hn]
      simp only [map_intCast, Int.cast_mul, Prod.fst_intCast, Prod.snd_intCast]
theorem completeKloosterman_crt (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) (a d : ℤ) :
    completeKloosterman (m * n) (a : ZMod (m * n)) d =
      completeKloosterman m ((a * m.gcdB n : ℤ) : ZMod m) (d * m.gcdB n) *
      completeKloosterman n ((a * m.gcdA n : ℤ) : ZMod n) (d * m.gcdA n) := by
  classical
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  have hu (u : ZMod (m * n)) : IsUnit u ↔ IsUnit (f u) ∧ IsUnit (g u) := by
    constructor
    · intro hh
      exact ⟨hh.map f, hh.map g⟩
    · intro hh
      have he : IsUnit (e u) := Prod.isUnit_iff.mpr hh
      simpa using he.map e.symm.toRingHom
  simp_rw [completeKloosterman_eq]
  rw [sum_mul]
  simp_rw [mul_sum]
  let F := fun p : ZMod m × ZMod n ↦
      (if IsUnit p.1 then ZMod.stdAddChar
        (((a * m.gcdB n : ℤ) : ZMod m) * p.1 +
          ((d * m.gcdB n : ℤ) : ZMod m) * p.1⁻¹) else 0) *
      (if IsUnit p.2 then ZMod.stdAddChar
        (((a * m.gcdA n : ℤ) : ZMod n) * p.2 +
          ((d * m.gcdA n : ℤ) : ZMod n) * p.2⁻¹) else 0)
  change _ = ∑ x : ZMod m, ∑ y : ZMod n, F (x, y)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv e.toEquiv
  intro u
  change (if IsUnit u then _ else _) =
    (if IsUnit (f u) then _ else _) * (if IsUnit (g u) then _ else _)
  by_cases hunit : IsUnit u
  · have hfg := (hu u).mp hunit
    simp only [hunit, hfg.1, hfg.2, if_true]
    rw [stdAddChar_crt m n h]
    change ZMod.stdAddChar ((m.gcdB n : ZMod m) *
        f ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) *
        g ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) = _
    simp only [map_add, map_mul, map_intCast, zmod_map_inv_of_isUnit _ hunit,
      Int.cast_mul]
    rw [show f u = (e.toEquiv u).1 from rfl, show g u = (e.toEquiv u).2 from rfl]
    congr 2 <;> ring
  · have hfg := not_and_or.mp (mt (hu u).mpr hunit)
    rcases hfg with hf | hg
    · simp [hunit, hf]
    · simp [hunit, hg]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
private theorem sum_comp_surjective_mul_card {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ x : G, F (f x)) =
      (Fintype.card G : ℂ) * ∑ y : H, F y := by
  have shift (y : H) : ∑ x : G, F (y * f x) = ∑ x : G, F (f x) := by
    obtain ⟨v, rfl⟩ := hf y
    have ht := Equiv.sum_comp (Equiv.mulLeft v) (fun x : G ↦ F (f x))
    change ∑ x : G, F (f (v * x)) = _ at ht
    simpa only [map_mul] using ht
  have shiftR (x : H) : ∑ y : H, F (y * x) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight x) F
  calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp only [shift, sum_const,
      card_univ, nsmul_eq_mul]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by
      simp_rw [shiftR]
      simp
theorem stdAddChar_mul_modulus_cast (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * z) =
      ZMod.stdAddChar (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  simpa only [map_intCast] using stdAddChar_mul_modulus q r z
theorem completeKloosterman_common_factor_mul (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    (q.totient : ℂ) *
        completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      ((q * r).totient : ℂ) * completeKloosterman q (a : ZMod q) d := by
  let h : q ∣ q * r := Nat.dvd_mul_right q r
  let f := ZMod.unitsMap h
  let F : (ZMod q)ˣ → ℂ := fun u ↦
    ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) + (d : ZMod q) * (↑u⁻¹ : ZMod q))
  have phase (u : (ZMod (q * r))ˣ) :
      ZMod.stdAddChar (((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) = F (f u) := by
    rw [show ((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r)) =
        (r : ZMod (q * r)) * ((a : ZMod (q * r)) * (↑u : ZMod (q * r)) +
          (d : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) by push_cast; ring]
    rw [stdAddChar_mul_modulus_cast]
    simp only [map_add, map_mul, map_intCast]
    rfl
  simp_rw [completeKloosterman_eq_sum_units, phase]
  simpa only [ZMod.card_units_eq_totient] using
    sum_comp_surjective_mul_card f (ZMod.unitsMap_surjective h) F
theorem completeKloosterman_common_factor (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      (((q * r).totient : ℂ) / (q.totient : ℂ)) *
        completeKloosterman q (a : ZMod q) d := by
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (mul_left_cancel₀ hq)
  rw [completeKloosterman_common_factor_mul]
  field_simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobalPrimePower -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_completeKloosterman_congr_modulus (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
theorem localGlobal_completeKloosterman_one (a d : ℤ) :
    completeKloosterman 1 (a : ZMod 1) d = 1 := by
  rw [completeKloosterman_eq_sum_units]
  have hz (z : ZMod 1) : z = 0 := Subsingleton.elim _ _
  simp [hz]
theorem localGlobal_prime_power_descent_norm (p k : ℕ) [Fact p.Prime] (a d : ℤ) :
    ‖completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
        (p * d)‖ ≤
      (p : ℝ) * ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ := by
  have hp : p.Prime := Fact.out
  have hφ : (p ^ (k + 1)).totient ≤ p * (p ^ k).totient := by
    cases k with
    | zero => simpa using Nat.totient_le p
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_succ]
      exact le_of_eq (by ring)
  have hpos : (0 : ℝ) < (p ^ k).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hs : completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
      (p * d) = ((p ^ (k + 1)).totient : ℂ) / ((p ^ k).totient : ℂ) *
        completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d := by
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_succ p k),
      completeKloosterman_common_factor]
    rw [pow_succ]
  rw [hs, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast hφ
theorem localGlobal_gcd_scale (p n : ℕ) (a d : ℤ) :
    (p * n).gcd ((p * a : ℤ).natAbs.gcd (p * d : ℤ).natAbs) =
      p * n.gcd (a.natAbs.gcd d.natAbs) := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
theorem localGlobal_sqrt_scale (p n g : ℕ) :
    Real.sqrt (p * g : ℕ) * Real.sqrt (p * n : ℕ) =
      (p : ℝ) * Real.sqrt g * Real.sqrt n := by
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  calc
    _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt g * Real.sqrt n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring
theorem completeKloosterman_prime_power_weil_of_primitive
    (p : ℕ) [Fact p.Prime]
    (hlocal : ∀ (k : ℕ) (a d : ℤ), (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (k : ℕ) (a d : ℤ) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k).gcd (a.natAbs.gcd d.natAbs)) *
        Real.sqrt (p ^ k : ℕ) := by
  induction k generalizing a d with
  | zero =>
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_zero p),
      localGlobal_completeKloosterman_one]
    simp
  | succ k ih =>
    by_cases hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d
    · apply (hlocal (k + 1) a d hprimitive).trans
      have hg : (1 : ℝ) ≤ Real.sqrt ((p ^ (k + 1)).gcd (a.natAbs.gcd d.natAbs)) :=
        Real.one_le_sqrt.mpr (by
          exact_mod_cast Nat.gcd_pos_of_pos_left (a.natAbs.gcd d.natAbs)
            (pow_pos (Fact.out : p.Prime).pos (k + 1)))
      have hs := mul_le_mul_of_nonneg_left hg
        (show (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p ^ (k + 1) : ℕ))
    · obtain ⟨a', rfl⟩ := (not_or.mp hprimitive).1 |> not_not.mp
      obtain ⟨d', rfl⟩ := (not_or.mp hprimitive).2 |> not_not.mp
      calc
        _ ≤ (p : ℝ) * ‖completeKloosterman (p ^ k) (a' : ZMod (p ^ k)) d'‖ :=
          localGlobal_prime_power_descent_norm p k a' d'
        _ ≤ (p : ℝ) * (((k + 1 : ℕ) : ℝ) *
            Real.sqrt ((p ^ k).gcd (a'.natAbs.gcd d'.natAbs)) *
            Real.sqrt (p ^ k : ℕ)) :=
          mul_le_mul_of_nonneg_left (ih a' d') (Nat.cast_nonneg p)
        _ = ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((p ^ (k + 1)).gcd
              ((p * a' : ℤ).natAbs.gcd (p * d' : ℤ).natAbs)) *
              Real.sqrt (p ^ (k + 1) : ℕ)) := by
          rw [pow_succ', localGlobal_gcd_scale, localGlobal_sqrt_scale]
          ring
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact_mod_cast Nat.le_succ k
theorem localGlobal_card_divisors_prime_power (p k : ℕ) [Fact p.Prime] :
    (p ^ k).divisors.card = k + 1 := by
  simp [Nat.divisors_prime_pow (Fact.out : p.Prime)]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobal -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_bezout_coprime (m n : ℕ) (h : m.Coprime n) :
    m.Coprime (m.gcdB n).natAbs ∧ n.Coprime (m.gcdA n).natAbs := by
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab m n).symm
  have hb : IsCoprime (m : ℤ) (m.gcdB n) :=
    ⟨m.gcdA n, (n : ℤ), by simpa only [mul_comm] using he⟩
  have ha : IsCoprime (n : ℤ) (m.gcdA n) :=
    ⟨m.gcdB n, (m : ℤ), by simpa only [mul_comm, add_comm] using he⟩
  constructor
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp hb
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp ha
theorem localGlobal_gcd_twist (q : ℕ) (b a d : ℤ) (hb : q.Coprime b.natAbs) :
    q.gcd ((a * b).natAbs.gcd (d * b).natAbs) = q.gcd (a.natAbs.gcd d.natAbs) := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_right]
  exact hb.symm.gcd_mul_right_cancel_right _
theorem localGlobal_gcd_coprime_mul (m n g : ℕ) (h : m.Coprime n) :
    (m * n).gcd g = m.gcd g * n.gcd g := by
  simpa only [Nat.gcd_comm] using h.gcd_mul g
theorem localGlobal_weil_envelope_mul (m n g : ℕ) (h : m.Coprime n) :
    ((m * n).divisors.card : ℝ) * Real.sqrt ((m * n).gcd g) * Real.sqrt (m * n : ℕ) =
      ((m.divisors.card : ℝ) * Real.sqrt (m.gcd g) * Real.sqrt m) *
        ((n.divisors.card : ℝ) * Real.sqrt (n.gcd g) * Real.sqrt n) := by
  rw [h.card_divisors_mul, localGlobal_gcd_coprime_mul m n g h]
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (m.gcd g)),
    Real.sqrt_mul (Nat.cast_nonneg m)]
  ring
theorem completeKloosterman_weil_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) * Real.sqrt q := by
  have hall : ∀ (q : ℕ) (_ : NeZero q) (a d : ℤ),
      ‖completeKloosterman q (a : ZMod q) d‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) *
          Real.sqrt q := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hq
      exact False.elim (hq.out rfl)
    · intro p k hp hq a d
      let : Fact p.Prime := ⟨hp⟩
      rw [localGlobal_card_divisors_prime_power]
      exact completeKloosterman_prime_power_weil_of_primitive p
        (fun k a d ↦ hlocal p k inferInstance a d) k a d
    · intro m n hm hn hmn hmBound hnBound hq a d
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have htwist := localGlobal_bezout_coprime m n hmn
      rw [completeKloosterman_crt m n hmn, norm_mul]
      have hleft := hmBound inferInstance (a * m.gcdB n) (d * m.gcdB n)
      have hright := hnBound inferInstance (a * m.gcdA n) (d * m.gcdA n)
      rw [localGlobal_gcd_twist m _ a d htwist.1] at hleft
      rw [localGlobal_gcd_twist n _ a d htwist.2] at hright
      rw [localGlobal_weil_envelope_mul m n _ hmn]
      exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
  exact hall q inferInstance a d
theorem completeKloosterman_weil_zmod_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q := by
  simpa only [Int.natAbs_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] using
    completeKloosterman_weil_of_primitive_prime_power hlocal q (m.val : ℤ) d
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
section
theorem completeKloosterman_prime_power_primitive_weil (hEst : ArithmeticInputs) (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ) :=
  by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [completeKloosterman_eq]
  exact hEst.primePowerWeil p k Fact.out a d hprimitive
end
section
theorem completeKloosterman_weil_zmod (hEst : ArithmeticInputs) (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  exact completeKloosterman_weil_zmod_of_primitive_prime_power
    (fun p k _ a d ↦ (completeKloosterman_prime_power_primitive_weil (hEst := hEst)) p k a d) q m d
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1ADivisorModes -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Head
noncomputable section
private theorem sum_withUnitMask (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    (∑ u : ZMod q, if IsUnit u then F u else 0) =
      ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
  · intro u _ v _ huv
    exact Units.ext huv
  · intro u hu
    obtain ⟨a, ha⟩ := (mem_filter.mp hu).2
    exact ⟨a, mem_univ _, ha⟩
  · intro _ _
    rfl
private theorem completeKloosterman_norm_le_totient (q : ℕ) [NeZero q]
    (s : ZMod q) (d : ℤ) :
    ‖completeKloosterman q s d‖ ≤ (q.totient : ℝ) := by
  classical
  rw [completeKloosterman_eq, sum_withUnitMask]
  have h := norm_sum_le (univ : Finset ((ZMod q)ˣ))
    (fun u : (ZMod q)ˣ => ZMod.stdAddChar
      (s * (u : ZMod q) + (d : ZMod q) * (u : ZMod q)⁻¹))
  simpa [stdAddChar_norm, ZMod.card_units_eq_totient] using h
def centeredDivisorMode (q : ℕ) [NeZero q] (a : ℤ) (s t : ZMod q) : ℂ :=
  completeKloosterman q s (a * (t.val : ℤ)) -
    completeKloosterman q s 0 * completeKloosterman q t 0 / (q.totient : ℂ)
section
theorem norm_centeredDivisorMode_le (hEst : ArithmeticInputs) (q : ℕ) [NeZero q] (a : ℤ) (s t : ZMod q) :
    ‖centeredDivisorMode q a s t‖ ≤
      2 * (q.divisors.card : ℝ) * Real.sqrt (q.gcd s.val) * Real.sqrt q := by
  let B := (q.divisors.card : ℝ) * Real.sqrt (q.gcd s.val) * Real.sqrt q
  have h₁ (d : ℤ) : ‖completeKloosterman q s d‖ ≤ B := by
    have hpos : 0 < q.gcd s.val :=
      Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
    have hdvd : q.gcd (s.val.gcd d.natAbs) ∣ q.gcd s.val :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have hle : (q.gcd (s.val.gcd d.natAbs) : ℝ) ≤ q.gcd s.val := by
      exact_mod_cast Nat.le_of_dvd hpos hdvd
    exact ((completeKloosterman_weil_zmod (hEst := hEst)) q s d).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle)
        (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h₂ : ‖completeKloosterman q s 0 * completeKloosterman q t 0 / (q.totient : ℂ)‖ ≤ B := by
    rw [norm_div, norm_mul, Complex.norm_natCast, mul_div_assoc]
    have hg : ‖completeKloosterman q t 0‖ / (q.totient : ℝ) ≤ 1 :=
      (div_le_one hφ).mpr (completeKloosterman_norm_le_totient q t 0)
    exact (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans (by simpa using h₁ 0)
  unfold centeredDivisorMode
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ B+B := add_le_add (h₁ _) h₂
    _ = _ := by dsimp [B]; ring
end
theorem centeredDivisorMode_zero_right (q : ℕ) [NeZero q] (a : ℤ) (s : ZMod q) :
    centeredDivisorMode q a s 0 = 0 := by
  have hK : completeKloosterman q 0 0 = (q.totient : ℂ) := by
    rw [completeKloosterman_eq, sum_withUnitMask]
    simp [ZMod.card_units_eq_totient]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp [centeredDivisorMode, hK, hφ]
end
end H1Head
end
/- H1ADivisorRectangle -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Head
noncomputable section
variable {q : ℕ} [NeZero q]
private def divisorUnitIndicator (u : ZMod q) : ℂ :=
  if IsUnit u then 1 else 0
def centeredDivisorKernel (a : ℤ) (u v : ZMod q) : ℂ :=
  (if u * v = (a : ZMod q) then 1 else 0) -
    divisorUnitIndicator u * divisorUnitIndicator v / (q.totient : ℂ)
private theorem sum_inverse_graph_row (a : ℤ) (ha : IsUnit (a : ZMod q))
    (u t : ZMod q) :
    (∑ v : ZMod q, ZMod.stdAddChar (t * v) *
      (if u * v = (a : ZMod q) then (1 : ℂ) else 0)) =
      if IsUnit u then ZMod.stdAddChar (t * ((a : ZMod q) * u⁻¹)) else 0 := by
  classical
  by_cases hu : IsUnit u
  · have hI : u * u⁻¹ = 1 := ZMod.mul_inv_of_unit u hu
    have hrel (v : ZMod q) : u * v = (a : ZMod q) ↔ v = (a : ZMod q) * u⁻¹ := by
      constructor
      · intro h
        calc
          v = v * (u * u⁻¹) := by rw [hI, mul_one]
          _ = (u * v) * u⁻¹ := by ring
          _ = _ := by rw [h]
      · intro h
        calc
          u * v = u * ((a : ZMod q) * u⁻¹) := by rw [h]
          _ = (a : ZMod q) * (u * u⁻¹) := by ring
          _ = _ := by rw [hI, mul_one]
    simp only [hrel, if_pos hu, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  · have hn (v : ZMod q) : u * v ≠ (a : ZMod q) := by
      intro he
      have hunit : IsUnit (u * v) := he.symm ▸ ha
      exact hu (IsUnit.mul_iff.mp hunit).1
    simp [hu, hn]
private theorem unitIndicator_character_sum (s : ZMod q) :
    (∑ u : ZMod q, ZMod.stdAddChar (s * u) * divisorUnitIndicator u) =
      completeKloosterman q s 0 := by
  rw [completeKloosterman_eq]
  apply sum_congr rfl
  intro u _
  by_cases hu : IsUnit u <;> simp [divisorUnitIndicator, hu]
def divisorGraphFourier (a : ℤ) (s t : ZMod q) : ℂ :=
  ∑ u : ZMod q, ∑ v : ZMod q,
    ZMod.stdAddChar (s * u + t * v) * centeredDivisorKernel a u v
theorem divisorGraphFourier_eq (a : ℤ) (ha : IsUnit (a : ZMod q)) (s t : ZMod q) :
    divisorGraphFourier a s t = centeredDivisorMode q a s t := by
  classical
  have hgraph :
      (∑ u : ZMod q, ∑ v : ZMod q, ZMod.stdAddChar (s*u+t*v) *
        (if u*v = (a : ZMod q) then (1 : ℂ) else 0)) =
        completeKloosterman q s (a * (t.val : ℤ)) := by
    rw [completeKloosterman_eq]
    apply sum_congr rfl
    intro u _
    simp only [AddChar.map_add_eq_mul, mul_assoc, ← mul_sum]
    rw [sum_inverse_graph_row a ha]
    by_cases hu : IsUnit u
    · simp only [hu, if_true, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      congr 2
      ring
    · simp [hu]
  have hcenter :
      (∑ u : ZMod q, ∑ v : ZMod q, ZMod.stdAddChar (s*u+t*v) *
        (divisorUnitIndicator u * divisorUnitIndicator v / (q.totient : ℂ))) =
      completeKloosterman q s 0 * completeKloosterman q t 0 / (q.totient : ℂ) := by
    have hterm (u v : ZMod q) :
        ZMod.stdAddChar (s*u+t*v) *
          (divisorUnitIndicator u * divisorUnitIndicator v / (q.totient : ℂ)) =
        ((ZMod.stdAddChar (s*u) * divisorUnitIndicator u) *
          (ZMod.stdAddChar (t*v) * divisorUnitIndicator v)) / (q.totient : ℂ) := by
      rw [AddChar.map_add_eq_mul]
      ring
    simp_rw [hterm, ← sum_div, ← mul_sum]
    rw [← sum_mul, unitIndicator_character_sum, unitIndicator_character_sum]
  simp only [divisorGraphFourier, centeredDivisorKernel, mul_sub, sum_sub_distrib,
    hgraph, hcenter, centeredDivisorMode]
theorem centeredDivisorMode_zero_left (a : ℤ) (ha : IsUnit (a : ZMod q)) (t : ZMod q) :
    centeredDivisorMode q a 0 t = 0 := by
  have hsymm (s t : ZMod q) : divisorGraphFourier a s t = divisorGraphFourier a t s := by
    unfold divisorGraphFourier
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    simp [centeredDivisorKernel, mul_comm, add_comm]
  rw [← divisorGraphFourier_eq a ha, hsymm, divisorGraphFourier_eq a ha,
    centeredDivisorMode_zero_right]
private theorem interval_completion (A : ℤ) (L : ℕ) (f : ZMod q → ℂ) :
    (∑ i ∈ range L, f ((A : ZMod q) + (i : ZMod q))) =
      (q : ℂ)⁻¹ * ∑ s : ZMod q, intervalFourier q A L s *
        (∑ u : ZMod q, ZMod.stdAddChar ((-s)*u) * f u) := by
  have hdf (s : ZMod q) :
      ZMod.dft f s = ∑ u : ZMod q, ZMod.stdAddChar ((-s)*u) * f u := by
    simp only [ZMod.dft_apply, smul_eq_mul, neg_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_comm u s]
  have hpoint (v : ZMod q) :
      f v = (q : ℂ)⁻¹ * ∑ s : ZMod q, ZMod.stdAddChar (s*v) *
        (∑ u : ZMod q, ZMod.stdAddChar ((-s)*u) * f u) := by
    have h := congrFun (ZMod.dft.symm_apply_apply f) v
    simpa only [ZMod.invDFT_apply, smul_eq_mul, hdf] using h.symm
  calc
    _ = ∑ i ∈ range L, (q : ℂ)⁻¹ * ∑ s : ZMod q,
        ZMod.stdAddChar (s*((A : ZMod q)+(i : ZMod q))) *
          (∑ u : ZMod q, ZMod.stdAddChar ((-s)*u) * f u) := by
      exact sum_congr rfl (fun i _ => hpoint _)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp_rw [← sum_mul]
      rfl
def divisorRectangle (q : ℕ) [NeZero q] (a A B : ℤ) (I J : ℕ) : ℂ :=
  ∑ i ∈ range I, ∑ j ∈ range J,
    centeredDivisorKernel a ((A : ZMod q) + (i : ZMod q)) ((B : ZMod q) + (j : ZMod q))
theorem divisorRectangle_completion (a A B : ℤ) (I J : ℕ) (ha : IsUnit (a : ZMod q)) :
    divisorRectangle q a A B I J = (q : ℂ)⁻¹ ^ 2 *
      ∑ t : ZMod q, intervalFourier q B J t *
        (∑ s : ZMod q, intervalFourier q A I s * centeredDivisorMode q a (-s) (-t)) := by
  let row (u t : ZMod q) :=
    ∑ v : ZMod q, ZMod.stdAddChar ((-t)*v) * centeredDivisorKernel a u v
  have hrow (s t : ZMod q) :
      (∑ u : ZMod q, ZMod.stdAddChar ((-s)*u) * row u t) =
        centeredDivisorMode q a (-s) (-t) := by
    rw [← divisorGraphFourier_eq a ha]
    simp only [row, divisorGraphFourier, mul_sum, AddChar.map_add_eq_mul, mul_assoc]
  have hlo (t : ZMod q) :
      (∑ i ∈ range I, row ((A : ZMod q) + (i : ZMod q)) t) =
        (q : ℂ)⁻¹ * ∑ s : ZMod q, intervalFourier q A I s *
          centeredDivisorMode q a (-s) (-t) := by
    rw [interval_completion A I (fun u => row u t)]
    simp_rw [hrow]
  unfold divisorRectangle
  calc
    _ = ∑ i ∈ range I, (q : ℂ)⁻¹ * ∑ t : ZMod q, intervalFourier q B J t *
          row ((A : ZMod q) + (i : ZMod q)) t := by
      exact sum_congr rfl (fun i _ =>
        interval_completion B J (centeredDivisorKernel a ((A : ZMod q) + (i : ZMod q))))
    _ = (q : ℂ)⁻¹ * ∑ t : ZMod q, intervalFourier q B J t *
          (∑ i ∈ range I, row ((A : ZMod q) + (i : ZMod q)) t) := by
      rw [← mul_sum, sum_comm]
      simp_rw [← mul_sum]
    _ = _ := by
      simp_rw [hlo, mul_left_comm (intervalFourier q B J _)]
      rw [← mul_sum, ← mul_assoc, pow_two]
end
end H1Head
end
/- H1ADivisorHarmonic -/
section
open Finset Real
namespace H1Head
private theorem reciprocal_multiples_le {d q : ℕ} (hd : 0 < d) :
    (∑ n ∈ (Icc 1 q).filter (fun n => d ∣ n), (n : ℝ)⁻¹) ≤
      (1+log q)/(d : ℝ) := by
  let S := (Icc 1 q).filter (fun n => d ∣ n)
  have hj (n : ℕ) (hn : n ∈ S) :
      d*(n/d) = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n : ℕ => n/d) S := by
    intro n hn m hm he
    change n / d = m / d at he
    calc
      n = d*(n/d) := (hj n hn).symm
      _ = d*(m/d) := by rw [he]
      _ = m := hj m hm
  have hsub : S.image (fun n => n/d) ⊆ Icc 1 q := by
    intro j hj'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj'
    have hi := mem_Icc.mp (mem_filter.mp hn).1
    have hpos : 1 ≤ n/d := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      have hc := hj n hn
      rw [hz, mul_zero] at hc
      exact (Nat.ne_of_gt hi.1) hc.symm
    exact mem_Icc.mpr ⟨hpos,(Nat.div_le_self n d).trans hi.2⟩
  have hsum : (∑ n ∈ S, (n : ℝ)⁻¹) =
      (d : ℝ)⁻¹ * ∑ j ∈ S.image (fun n => n/d), (j : ℝ)⁻¹ := by
    rw [mul_sum, sum_image hinj]
    apply sum_congr rfl
    intro n hn
    rw [← mul_inv, ← Nat.cast_mul, hj n hn]
  have hH : (∑ j ∈ Icc 1 q, (j : ℝ)⁻¹) ≤ 1+log q := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log q
  change (∑ n ∈ S, (n : ℝ)⁻¹) ≤ _
  rw [hsum]
  have hS := sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg j : 0 ≤ (j : ℝ)))
  calc
    _ ≤ (d : ℝ)⁻¹*(1+log q) :=
      mul_le_mul_of_nonneg_left (hS.trans hH) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [div_eq_mul_inv,mul_comm]
theorem sqrt_gcd_harmonic_le {q : ℕ} (hq : 0 < q) :
    (∑ n ∈ Icc 1 q, sqrt (q.gcd n)/(n : ℝ)) ≤
      (q.divisors.card : ℝ)*(1+log q) := by
  have hlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  calc
    _ ≤ ∑ n ∈ Icc 1 q, ∑ d ∈ q.divisors,
        if d ∣ n then sqrt (d : ℝ)/(n : ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      have hmem : q.gcd n ∈ q.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩
      have h := single_le_sum
        (f := fun d : ℕ => if d ∣ n then sqrt (d : ℝ)/(n : ℝ) else 0)
        (fun d _ => by split_ifs <;> positivity) hmem
      simpa only [if_pos (Nat.gcd_dvd_right q n)] using h
    _ = ∑ d ∈ q.divisors, sqrt (d : ℝ) *
        (∑ n ∈ (Icc 1 q).filter (fun n => d ∣ n), (n : ℝ)⁻¹) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [mul_sum, sum_filter]
      exact sum_congr rfl (fun n _ => by by_cases h : d ∣ n <;> simp [h,div_eq_mul_inv])
    _ ≤ ∑ _d ∈ q.divisors, (1+log q) := by
      apply sum_le_sum
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      have hdR : (0 : ℝ) < d := by positivity
      have hroot : sqrt (d : ℝ) ≤ d := by
        apply (sqrt_le_left hdR.le).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hd1) hdR.le]
      calc
        _ ≤ sqrt (d : ℝ)*((1+log q)/(d : ℝ)) :=
          mul_le_mul_of_nonneg_left (reciprocal_multiples_le hd0) (sqrt_nonneg _)
        _ ≤ 1+log q := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ hdR).mpr
          rw [mul_comm (1+log q)]
          exact mul_le_mul_of_nonneg_right hroot (by linarith)
    _ = _ := by
      simp [nsmul_eq_mul]
      ring
end H1Head
end
/- H1ADivisorRectangleBound -/
section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Head
noncomputable section
variable {q : ℕ} [NeZero q]
private theorem real_sum_zmod_eq_range (f : ZMod q → ℝ) :
    (∑ m : ZMod q, f m) = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)
private theorem reflected_gcd_harmonic (q : ℕ) :
    (∑ k ∈ Ico 1 q, sqrt (q.gcd k) / ((q-k : ℕ) : ℝ)) =
      ∑ k ∈ Ico 1 q, sqrt (q.gcd k) / (k : ℝ) := by
  refine sum_bij (fun k _ => q-k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro k hk l hl he
    have hkq := (mem_Ico.mp hk).2
    have hlq := (mem_Ico.mp hl).2
    omega
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    exact ⟨q-k,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro k hk
    rw [Nat.gcd_self_sub_right (mem_Ico.mp hk).2.le]
theorem divisorInterval_weightedFourier_le (A : ℤ) (I : ℕ) :
    (∑ s : ZMod q, if s = 0 then 0
      else ‖intervalFourier q A I s‖ * sqrt (q.gcd (-s).val)) ≤
      2*(q : ℝ)*(q.divisors.card : ℝ)*(1+log q) := by
  have hq := NeZero.pos q
  rw [real_sum_zmod_eq_range, sum_range_eq_add_Ico _ hq]
  simp only [Nat.cast_zero, eq_self, if_true, zero_add]
  have hp (k : ℕ) (hk : k ∈ Ico 1 q) :
      (if (k : ZMod q) = 0 then 0
        else ‖intervalFourier q A I (k : ZMod q)‖ * sqrt (q.gcd (-(k : ZMod q)).val)) ≤
        (q : ℝ) * (sqrt (q.gcd k)/(k : ℝ) +
          sqrt (q.gcd k) / ((q-k : ℕ) : ℝ)) := by
    obtain ⟨hk0,hkq⟩ := mem_Ico.mp hk
    have hv : (k : ZMod q).val = k := ZMod.val_natCast_of_lt hkq
    have hz : (k : ZMod q) ≠ 0 := by
      intro he
      have h := congrArg ZMod.val he
      rw [hv] at h
      simp at h
      omega
    letI : NeZero (k : ZMod q) := ⟨hz⟩
    rw [if_neg hz, ZMod.val_neg_of_ne_zero (k : ZMod q), hv,
      Nat.gcd_self_sub_right hkq.le]
    calc
      _ ≤ ((q : ℝ) * ((k : ℝ)⁻¹+((q-k : ℕ) : ℝ)⁻¹)) * sqrt (q.gcd k) :=
        mul_le_mul_of_nonneg_right (intervalFourier_norm_le_reciprocals A I k hk0 hkq)
          (sqrt_nonneg _)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hh :
      (∑ k ∈ Ico 1 q, sqrt (q.gcd k)/(k : ℝ)) ≤
        (q.divisors.card : ℝ)*(1+log q) := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)).trans
      (sqrt_gcd_harmonic_le hq)
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.le⟩
  calc
    _ ≤ ∑ k ∈ Ico 1 q, (q : ℝ) * (sqrt (q.gcd k)/(k : ℝ) +
          sqrt (q.gcd k)/((q-k : ℕ) : ℝ)) := sum_le_sum hp
    _ = (q : ℝ)*((∑ k ∈ Ico 1 q, sqrt (q.gcd k)/(k : ℝ)) +
          (∑ k ∈ Ico 1 q, sqrt (q.gcd k)/(k : ℝ))) := by
      rw [← mul_sum, sum_add_distrib, reflected_gcd_harmonic]
    _ ≤ (q : ℝ)*((q.divisors.card : ℝ)*(1+log q) +
          (q.divisors.card : ℝ)*(1+log q)) :=
      mul_le_mul_of_nonneg_left (add_le_add hh hh) (Nat.cast_nonneg _)
    _ = _ := by ring
section
theorem divisorRectangle_bound (hEst : ArithmeticInputs) (a A B : ℤ) (I J : ℕ)
    (ha : IsUnit (a : ZMod q)) (hJ : J ≤ q) :
    ‖divisorRectangle q a A B I J‖ ≤
      4*(q.divisors.card : ℝ)^2 * sqrt q * (1+log q)*(3+2*log q) := by
  let C : ℝ := 2*(q.divisors.card : ℝ)*sqrt q
  let G : ℝ := 2*(q : ℝ)*(q.divisors.card : ℝ)*(1+log q)
  let W (s : ZMod q) : ℝ :=
    if s = 0 then 0 else ‖intervalFourier q A I s‖ * sqrt (q.gcd (-s).val)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast NeZero.pos q)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hr (t : ZMod q) :
      ‖∑ s : ZMod q, intervalFourier q A I s * centeredDivisorMode q a (-s) (-t)‖ ≤
        C*G := by
    calc
      _ ≤ ∑ s : ZMod q, ‖intervalFourier q A I s‖ *
          ‖centeredDivisorMode q a (-s) (-t)‖ := by
        simpa only [norm_mul] using norm_sum_le
          (univ : Finset (ZMod q)) (fun s =>
            intervalFourier q A I s * centeredDivisorMode q a (-s) (-t))
      _ ≤ ∑ s : ZMod q, C * W s := by
        apply sum_le_sum
        intro s hs
        by_cases hz : s = 0
        · simp [W, hz, centeredDivisorMode_zero_left a ha]
        · have h := (norm_centeredDivisorMode_le (hEst := hEst)) q a (-s) (-t)
          simpa only [W, if_neg hz, C, mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_left h (norm_nonneg (intervalFourier q A I s))
      _ = C * ∑ s : ZMod q, W s := by rw [mul_sum]
      _ ≤ C*G := mul_le_mul_of_nonneg_left (divisorInterval_weightedFourier_le A I) hC
  have ht :
      ‖∑ t : ZMod q, intervalFourier q B J t *
          (∑ s : ZMod q, intervalFourier q A I s * centeredDivisorMode q a (-s) (-t))‖ ≤
        ((q : ℝ)*(3+2*log q))*(C*G) := by
    calc
      _ ≤ ∑ t : ZMod q, ‖intervalFourier q B J t‖ *
            ‖∑ s : ZMod q, intervalFourier q A I s * centeredDivisorMode q a (-s) (-t)‖ := by
        simpa only [norm_mul] using norm_sum_le (univ : Finset (ZMod q))
          (fun t => intervalFourier q B J t *
            (∑ s : ZMod q, intervalFourier q A I s * centeredDivisorMode q a (-s) (-t)))
      _ ≤ ∑ t : ZMod q, ‖intervalFourier q B J t‖ * (C*G) := by
        exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hr t) (norm_nonneg _)
      _ = (∑ t : ZMod q, ‖intervalFourier q B J t‖) * (C*G) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (intervalFourier_lone B J hJ) (mul_nonneg hC hG)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  calc
    _ ≤ ((q : ℝ)⁻¹)^2 * (((q : ℝ)*(3+2*log q))*(C*G)) := by
      rw [divisorRectangle_completion a A B I J ha, norm_mul, norm_pow, norm_inv,
        Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by
      dsimp [C,G]
      field_simp [hqR]
      <;> ring
end
private theorem intervalFourier_reduce_period (B : ℤ) (J : ℕ) (t : ZMod q) (ht : t ≠ 0) :
    intervalFourier q B J t = intervalFourier q B (J%q) t := by
  let ξ := ZMod.stdAddChar t
  have hpow : ξ ^ q = 1 := by
    dsimp [ξ]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp
  have hdiff : ξ-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply ht
    apply ZMod.injective_stdAddChar (N := q)
    simpa only [AddChar.map_zero_eq_one] using h
  have hgeom : ∑ j ∈ range q, ξ^j = 0 := by
    have hh : (∑ j ∈ range q, ξ^j)*(ξ-1) = 0 := by rw [geom_sum_mul, hpow, sub_self]
    exact (mul_eq_zero.mp hh).resolve_right hdiff
  have hp (m j : ℕ) : ξ^(m*q+j) = ξ^j := by
    rw [pow_add, Nat.mul_comm m q, pow_mul, hpow, one_pow, one_mul]
  have hblocks (m : ℕ) : (∑ j ∈ range (m*q), ξ^j) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      simpa only [hp] using hgeom
  have hj : J/q*q+J%q = J := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hsum : (∑ j ∈ range J, ξ^j) = ∑ j ∈ range (J%q), ξ^j := by
    conv_lhs => rw [← hj, sum_range_add, hblocks, zero_add]
    simp_rw [hp]
  rw [intervalFourier_eq_geom, intervalFourier_eq_geom]
  exact congrArg (ZMod.stdAddChar (t * (B : ZMod q)) * ·) hsum
theorem divisorRectangle_reduce_period (a A B : ℤ) (I J : ℕ)
    (ha : IsUnit (a : ZMod q)) :
    divisorRectangle q a A B I J = divisorRectangle q a A B I (J%q) := by
  rw [divisorRectangle_completion a A B I J ha, divisorRectangle_completion a A B I (J%q) ha]
  congr 1
  apply sum_congr rfl
  intro t ht0
  by_cases ht : t = 0
  · simp [ht, centeredDivisorMode_zero_right]
  · rw [intervalFourier_reduce_period B J t ht]
end
end H1Head
end
/- H1BTypeIIIAbelBoxes -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem complex_box_abel {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ) :
    (∑ n ∈ Ioc R Q, F n*W n) =
      (∑ n ∈ Ioc R Q, F n)*W Q +
        ∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [sum_Ioc_succ_top hRQ, sum_Ico_succ_top hRQ, sum_Ioc_succ_top hRQ, ih]
    ring
theorem complex_box_abel_norm_le {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k ∈ Icc R Q, ‖∑ n ∈ Ioc R k, F n‖ ≤ B) :
    ‖∑ n ∈ Ioc R Q, F n*W n‖ ≤
      B*(‖W Q‖ + ∑ k ∈ Ico R Q, ‖W k-W (k+1)‖) := by
  rw [complex_box_abel hRQ]
  calc
    _ ≤ ‖(∑ n ∈ Ioc R Q, F n)*W Q‖ +
        ‖∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1))‖ := norm_add_le _ _
    _ ≤ B*‖W Q‖ + ∑ k ∈ Ico R Q, B*‖W k-W (k+1)‖ := by
      simp only [norm_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (h Q (mem_Icc.mpr ⟨hRQ, le_rfl⟩)) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        obtain ⟨hkR,hkQ⟩ := mem_Ico.mp hk
        exact mul_le_mul_of_nonneg_right (h k (mem_Icc.mpr ⟨hkR,hkQ.le⟩)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]
end H1Tail.TypeIII
end
end
/- H1FrontWattAbel -/
section
open Finset H1Tail.TypeIII
namespace H1Head.Pascadi
noncomputable section
def wattAbelVariation (lo₁ hi₁ lo₂ hi₂ : ℕ) (w : ℕ → ℕ → ℂ) : ℝ :=
  ‖w hi₁ hi₂‖ +
    (∑ j ∈ Ico lo₂ hi₂, ‖w hi₁ j-w hi₁ (j+1)‖) +
    (∑ i ∈ Ico lo₁ hi₁, ‖w i hi₂-w (i+1) hi₂‖ +
      ∑ i ∈ Ico lo₁ hi₁, ∑ j ∈ Ico lo₂ hi₂,
        ‖(w i j-w (i+1) j)-(w i (j+1)-w (i+1) (j+1))‖)
theorem watt_abel_rectangle_norm_le {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) (g w : ℕ → ℕ → ℂ)
    {E : ℝ} (hE : 0 ≤ E)
    (hp : ∀ i ∈ Icc lo₁ hi₁, ∀ j ∈ Icc lo₂ hi₂,
      ‖∑ a ∈ Ioc lo₁ i, ∑ b ∈ Ioc lo₂ j, g a b‖ ≤ E) :
    ‖∑ a ∈ Ioc lo₁ hi₁, ∑ b ∈ Ioc lo₂ hi₂, g a b * w a b‖ ≤
      E*wattAbelVariation lo₁ hi₁ lo₂ hi₂ w := by
  let P (i j : ℕ) := ∑ a ∈ Ioc lo₁ i, g a j
  let R (w' : ℕ → ℂ) := ‖w' hi₂‖ + ∑ j ∈ Ico lo₂ hi₂, ‖w' j-w' (j+1)‖
  have hrow (i : ℕ) (hi : i ∈ Icc lo₁ hi₁) (w' : ℕ → ℂ) :
      ‖∑ b ∈ Ioc lo₂ hi₂, P i b*w' b‖ ≤ E*R w' := by
    apply complex_box_abel_norm_le h₂ _ _ E hE
    intro j hj
    dsimp [P]
    rw [sum_comm]
    exact hp i hi j hj
  have hh : hi₁ ∈ Icc lo₁ hi₁ := mem_Icc.mpr ⟨h₁,le_rfl⟩
  have hswap :
      (∑ a ∈ Ioc lo₁ hi₁, ∑ b ∈ Ioc lo₂ hi₂, g a b * w a b) =
        (∑ b ∈ Ioc lo₂ hi₂, P hi₁ b * w hi₁ b) +
        ∑ i ∈ Ico lo₁ hi₁, ∑ b ∈ Ioc lo₂ hi₂, P i b * (w i b-w (i+1) b) := by
    rw [sum_comm]
    simp_rw [complex_box_abel h₁]
    rw [sum_add_distrib]
    congr 1
    rw [sum_comm]
  calc
    _ ≤ ‖∑ b ∈ Ioc lo₂ hi₂, P hi₁ b*w hi₁ b‖ +
        ∑ i ∈ Ico lo₁ hi₁, ‖∑ b ∈ Ioc lo₂ hi₂, P i b*(w i b-w (i+1) b)‖ := by
      rw [hswap]
      exact (norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le ..))
    _ ≤ E*R (w hi₁) + ∑ i ∈ Ico lo₁ hi₁, E*R (fun j => w i j-w (i+1) j) := by
      refine add_le_add (hrow hi₁ hh _) (sum_le_sum fun i hi => ?_)
      have hi' := mem_Ico.mp hi
      exact hrow i (mem_Icc.mpr ⟨hi'.1,hi'.2.le⟩) _
    _ = _ := by
      simp only [← mul_sum, ← mul_add, wattAbelVariation, R, sum_add_distrib]
end
end H1Head.Pascadi
end
/- H1FrontWattDivisorDensity -/
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace H1Head.Pascadi
theorem watt_card_dvd_prefix {d N : ℕ} (hd : 0 < d) :
    ((Ioc 0 N).filter (fun j => d ∣ j)).card = N/d := by
  have heq : (Ioc 0 N).filter (fun j => d ∣ j) =
      (Ioc 0 (N/d)).image (d*·) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj, ⟨k, rfl⟩⟩ := mem_filter.mp hj
      obtain ⟨hpos,hup⟩ := mem_Ioc.mp hj
      have hk : 0 < k := (Nat.pos_of_ne_zero fun h => by simp [h] at hpos)
      have hkn : k ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
      exact mem_image.mpr ⟨k,mem_Ioc.mpr ⟨hk,hkn⟩,rfl⟩
    · intro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      obtain ⟨hpos,hup⟩ := mem_Ioc.mp hk
      have hkn := (Nat.le_div_iff_mul_le hd).mp hup
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hpos, by rwa [Nat.mul_comm]⟩,
        dvd_mul_right _ _⟩
  rw [heq, card_image_of_injOn, Nat.card_Ioc]
  · simp
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
theorem watt_rounded_divisor_density_error {N d : ℕ} (hpos : 0 < d) (a : ℝ) :
    |((N/d : ℕ) : ℝ)*a - (N : ℝ)*(a/(d : ℝ))| ≤ |a| := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hpos
  have hrem : (N : ℝ) / d = ((N/d : ℕ) : ℝ) + ((N%d : ℕ) : ℝ)/d := by
    have hN : ((N/d : ℕ) : ℝ)*(d : ℝ) + ((N%d : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.div_add_mod' N d
    apply (div_eq_iff hd'.ne').mpr
    field_simp
    linarith
  have hrem0 : (0 : ℝ) ≤ ((N%d : ℕ) : ℝ)/d := by positivity
  have hrem1 : ((N%d : ℕ) : ℝ)/d ≤ 1 :=
    (div_le_one hd').mpr (by exact_mod_cast (Nat.mod_lt N hpos).le)
  have hterm : ((N/d : ℕ) : ℝ)*a-(N : ℝ)*(a/(d : ℝ)) =
      -(((N%d : ℕ) : ℝ)/d)*a := by
    rw [show (N : ℝ)*(a/(d : ℝ)) = ((N : ℝ)/d)*a by ring,hrem]
    ring
  rw [hterm,abs_mul,abs_neg,abs_of_nonneg hrem0]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hrem1 (abs_nonneg a)
theorem watt_totient_ratio_divisor_sum {j : ℕ} (hj : 0 < j) :
    (j.totient : ℝ)/j = ∑ d ∈ j.divisors, (μ d : ℝ)/d := by
  have hMoebius := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (R := ℝ) (f := fun j => (j.totient : ℝ)) (g := fun j => (j : ℝ))).mp
      (fun j _ => by exact_mod_cast Nat.sum_totient j)
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [← hMoebius j hj,
    Nat.sum_divisorsAntidiagonal (fun m n => (μ m : ℝ)*(n : ℝ)),
    div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro d hd
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdvd hj).ne'
  have hprod : ((j/d : ℕ) : ℝ)*(d : ℝ) = j := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hdiv := (eq_div_iff hd').mpr hprod
  rw [hdiv]
  field_simp
end H1Head.Pascadi
end
/- H1FrontWattCoprimeInterval -/
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace H1Head.Pascadi
private theorem watt_coprime_indicator_eq_moebius {P n : ℕ} (hP : 0 < P) :
    (if n.Coprime P then (1 : ℝ) else 0) = ∑ d ∈ P.divisors, if d ∣ n then (μ d : ℝ) else 0 := by
  have hg := Nat.gcd_pos_of_pos_left n hP
  have hset : P.divisors.filter (fun d => d ∣ n) = (P.gcd n).divisors := by
    ext d
    simp [Nat.mem_divisors,show P ≠ 0 from hP.ne',show P.gcd n ≠ 0 from hg.ne',Nat.dvd_gcd_iff]
  have hsum := congrArg (fun f : ArithmeticFunction ℝ => f (P.gcd n))
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at hsum
  rw [← sum_filter,hset]
  simpa only [ArithmeticFunction.intCoe_apply,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm P n] using hsum.symm
private theorem watt_coprime_prefix_count_le {P : ℕ} (hP : 0 < P) (N : ℕ) :
    |(((Ioc 0 N).filter (fun n => n.Coprime P)).card : ℝ) -
        (N : ℝ)*((P.totient : ℝ)/P)| ≤ P.divisors.card := by
  classical
  have hEq : (((Ioc 0 N).filter (fun n => n.Coprime P)).card : ℝ) =
      ∑ d ∈ P.divisors, ((N/d : ℕ) : ℝ)*(μ d : ℝ) := by
    rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
    push_cast
    simp_rw [watt_coprime_indicator_eq_moebius hP]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,watt_card_dvd_prefix (Nat.pos_of_mem_divisors hd)]
  rw [hEq,watt_totient_ratio_divisor_sum hP,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ P.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact (watt_rounded_divisor_density_error (Nat.pos_of_mem_divisors hd) ((μ d : ℝ))).trans
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = _ := by simp
theorem watt_coprime_interval_count_le {P : ℕ} [NeZero P] (A : ℤ) (I : ℕ) :
    |(((range I).filter (fun i : ℕ => IsUnit ((A+i : ℤ) : ZMod P))).card : ℝ) -
        (I : ℝ)*((P.totient : ℝ)/P)| ≤ 2*(P.divisors.card : ℝ) := by
  classical
  let C (N : ℕ) := (((Ioc 0 N).filter (fun n => n.Coprime P)).card : ℝ)
  let a := (A : ZMod P).val+P-1
  have hP := NeZero.pos P
  have ha : a+1 = (A : ZMod P).val+P := by dsimp only [a]; omega
  let Q (s : Finset ℕ) := s.filter (fun n => n.Coprime P)
  have hmap : (Ioc a (a+I)).filter (fun n => n.Coprime P) =
      ((range I).filter (fun i : ℕ => IsUnit ((A+i : ℤ) : ZMod P))).map
        ⟨fun i => a+1+i,fun _ _ h => Nat.add_left_cancel h⟩ := by
    have hres (i : ℕ) : ((a+1+i : ℕ) : ZMod P) = ((A+i : ℤ) : ZMod P) := by
      rw [ha]
      simp only [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,Int.cast_add,Int.cast_natCast]
    have hcop (i : ℕ) : (a+1+i).Coprime P ↔ IsUnit ((A+i : ℤ) : ZMod P) := by
      rw [← ZMod.isUnit_iff_coprime,hres]
    ext n
    simp only [mem_filter,mem_Ioc,mem_map,mem_range]
    constructor
    · rintro ⟨⟨hna,hN⟩,hnp⟩
      let i := n-(a+1)
      have he : a+1+i = n := by dsimp only [i]; omega
      exact ⟨i,⟨by omega,(hcop i).mp (he ▸ hnp)⟩,he⟩
    · rintro ⟨i,⟨hi,hunit⟩,rfl⟩
      change (a < a+1+i ∧ a+1+i ≤ a+I) ∧ (a+1+i).Coprime P
      exact ⟨⟨by omega,by omega⟩,(hcop i).mpr hunit⟩
  have hSplit : Q (Ioc 0 a) ∪ Q (Ioc a (a+I)) = Q (Ioc 0 (a+I)) := by
    ext y
    simp only [Q,mem_filter,mem_Ioc,mem_union]
    omega
  have hDisj : Disjoint (Q (Ioc 0 a)) (Q (Ioc a (a+I))) := by
    apply disjoint_left.mpr
    intro y hy hY
    simp only [Q,mem_filter,mem_Ioc] at hy hY
    omega
  have hcount : (((range I).filter (fun i : ℕ => IsUnit ((A+i : ℤ) : ZMod P))).card : ℝ) =
      C (a+I)-C a := by
    have hh := congrArg card hSplit
    rw [card_union_of_disjoint hDisj] at hh
    change (Q (Ioc 0 a)).card+(Q (Ioc a (a+I))).card = (Q (Ioc 0 (a+I))).card at hh
    change (Q (Ioc 0 a)).card+((Ioc a (a+I)).filter (fun n => n.Coprime P)).card =
      (Q (Ioc 0 (a+I))).card at hh
    rw [hmap,card_map] at hh
    have hh' : ((Q (Ioc 0 a)).card : ℝ)+(((range I).filter (fun i : ℕ =>
        IsUnit ((A+i : ℤ) : ZMod P))).card : ℝ) = ((Q (Ioc 0 (a+I))).card : ℝ) := by exact_mod_cast hh
    linarith only [hh']
  let p := (P.totient : ℝ)/P
  rw [hcount,show C (a+I)-C a-(I : ℝ)*p = (C (a+I)-((a+I : ℕ) : ℝ)*p)-(C a-(a : ℝ)*p) by
    push_cast; ring]
  exact (abs_sub _ _).trans ((add_le_add (watt_coprime_prefix_count_le hP (a+I))
    (watt_coprime_prefix_count_le hP a)).trans_eq (by ring))
theorem watt_coprime_center_boundary_le {P : ℕ} [NeZero P] (A B : ℤ) (I J : ℕ) :
    let a := (((range I).filter (fun i : ℕ => IsUnit ((A+i : ℤ) : ZMod P))).card : ℝ)
    let b := (((range J).filter (fun j : ℕ => IsUnit ((B+j : ℤ) : ZMod P))).card : ℝ)
    let E := 2*(P.divisors.card : ℝ)
    |a*b/(P.totient : ℝ) - (I : ℝ)*(J : ℝ)*(P.totient : ℝ)/(P : ℝ)^2| ≤
      E*((I : ℝ)+J)/(P : ℝ)+E^2/(P.totient : ℝ) := by
  intro a b E
  let π := (P.totient : ℝ)/P
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hφ : 0 < (P.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos P))
  have hπ : 0 ≤ π := div_nonneg hφ.le hP.le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have ha : |a-(I : ℝ)*π| ≤ E := watt_coprime_interval_count_le A I
  have hb : |b-(J : ℝ)*π| ≤ E := watt_coprime_interval_count_le B J
  rw [show a*b/(P.totient : ℝ) - (I : ℝ)*(J : ℝ)*(P.totient : ℝ)/(P : ℝ)^2 =
    ((a-(I : ℝ)*π)*((J : ℝ)*π)+((I : ℝ)*π)*(b-(J : ℝ)*π)+(a-(I : ℝ)*π)*(b-(J : ℝ)*π))/(P.totient : ℝ) by
      dsimp only [π]; field_simp; ring]
  rw [abs_div,abs_of_pos hφ]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hφ.le).trans ?_
  simp only [abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg I) hπ),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg J) hπ)]
  calc
    _ ≤ (E*((J : ℝ)*π)+((I : ℝ)*π)*E+E*E)/(P.totient : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
        (mul_le_mul_of_nonneg_left hb (by positivity))) (mul_le_mul ha hb (abs_nonneg _) hE)) hφ.le
    _ = _ := by dsimp only [π]; field_simp; ring
end H1Head.Pascadi
end
/- H1FrontWattCoprimeRectangle -/
section
open Finset Real H1Head
namespace H1Head.Pascadi
noncomputable section
private theorem watt_divisor_rectangle_count {P : ℕ} [NeZero P] (a A B : ℤ) (I J : ℕ) :
    (∑ i ∈ range I, ∑ j ∈ range J, if ((A+i : ℤ) : ZMod P)*((B+j : ℤ) : ZMod P) = (a : ZMod P)
        then (1 : ℂ) else 0) = divisorRectangle P a A B I J +
      (((range I).filter (fun i : ℕ => IsUnit ((A+i : ℤ) : ZMod P))).card : ℂ)*
        (((range J).filter (fun j : ℕ => IsUnit ((B+j : ℤ) : ZMod P))).card : ℂ)/(P.totient : ℂ) := by
  let u (i : ℕ) : ℂ := if IsUnit ((A+i : ℤ) : ZMod P) then 1 else 0
  let v (j : ℕ) : ℂ := if IsUnit ((B+j : ℤ) : ZMod P) then 1 else 0
  let k (i j : ℕ) : ℂ := if ((A+i : ℤ) : ZMod P)*((B+j : ℤ) : ZMod P) = (a : ZMod P) then 1 else 0
  have hu : (∑ i ∈ range I, u i) = (((range I).filter (fun i : ℕ => IsUnit ((A+i : ℤ) : ZMod P))).card : ℂ) := by
    rw [card_eq_sum_ones,Nat.cast_sum]
    simp only [Nat.cast_one,u,sum_filter]
  have hv : (∑ j ∈ range J, v j) = (((range J).filter (fun j : ℕ => IsUnit ((B+j : ℤ) : ZMod P))).card : ℂ) := by
    rw [card_eq_sum_ones,Nat.cast_sum]
    simp only [Nat.cast_one,v,sum_filter]
  have he : divisorRectangle P a A B I J = ∑ i ∈ range I, ∑ j ∈ range J, (k i j-u i*v j/(P.totient : ℂ)) := by
    unfold divisorRectangle
    simp only [k,u,v,Int.cast_add,Int.cast_natCast]
    rfl
  rw [he,← hu,← hv,sum_mul_sum]
  simp only [sum_sub_distrib,sum_div]
  abel
section
theorem watt_primitive_rectangle_continuous_le (hEst : ArithmeticInputs) {P : ℕ} [NeZero P]
    (a A B : ℤ) (ha : IsUnit (a : ZMod P)) (I J : ℕ) :
    let E := 2*(P.divisors.card : ℝ)
    let Z := 4*(P.divisors.card : ℝ)^2*sqrt P*(1+log P)*(3+2*log P)
    ‖∑ i ∈ range I, ∑ j ∈ range J,
      ((if ((A+i : ℤ) : ZMod P)*((B+j : ℤ) : ZMod P) = (a : ZMod P) then 1 else 0) -
        ((P.totient : ℝ)/(P : ℝ)^2 : ℝ) : ℂ)‖ ≤
      Z+E*((I : ℝ)+J)/(P : ℝ)+E^2/(P.totient : ℝ) := by
  intro E Z
  let D := divisorRectangle P a A B I J
  let f := ((range I).filter (fun i : ℕ => IsUnit ((A+i : ℤ) : ZMod P))).card
  let g := ((range J).filter (fun j : ℕ => IsUnit ((B+j : ℤ) : ZMod P))).card
  let U : ℝ := (f : ℝ)*g/(P.totient : ℝ)-(I : ℝ)*J*(P.totient : ℝ)/(P : ℝ)^2
  have hD : ‖D‖ ≤ Z := by
    unfold D
    rw [divisorRectangle_reduce_period _ _ _ _ _ ha]
    exact (divisorRectangle_bound (hEst := hEst)) _ _ _ _ _ ha (Nat.mod_lt _ (NeZero.pos P)).le
  have hU : ‖(U : ℂ)‖ ≤ E*((I : ℝ)+J)/(P : ℝ)+E^2/(P.totient : ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact watt_coprime_center_boundary_le A B I J
  have hSum : (∑ i ∈ range I, ∑ j ∈ range J,
      ((if ((A+i : ℤ) : ZMod P)*((B+j : ℤ) : ZMod P) = (a : ZMod P) then 1 else 0) -
        ((P.totient : ℝ)/(P : ℝ)^2 : ℝ) : ℂ)) = D+(U : ℂ) := by
    simp only [sum_sub_distrib,watt_divisor_rectangle_count,sum_const,card_range,nsmul_eq_mul]
    dsimp only [D,U,f,g]
    push_cast
    ring
  rw [hSum]
  exact (norm_add_le ..).trans ((add_le_add hD hU).trans_eq (by ring))
end
section
theorem watt_weighted_primitive_continuous_le (hEst : ArithmeticInputs) (P : ℕ) [NeZero P]
    (a A B : ℤ) (ha : IsUnit (a : ZMod P)) (I J : ℕ) (w : ℕ → ℕ → ℂ) :
    let E := 2*(P.divisors.card : ℝ)
    let Z := 4*(P.divisors.card : ℝ)^2*sqrt P*(1+log P)*(3+2*log P)
    let k (i j : ℕ) : ℂ :=
      (if ((A+i-1 : ℤ) : ZMod P)*((B+j-1 : ℤ) : ZMod P) = (a : ZMod P) then 1 else 0) -
        ((P.totient : ℝ)/(P : ℝ)^2 : ℝ)
    ‖∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, k i j*w i j‖ ≤
      (Z+E*((I : ℝ)+J)/(P : ℝ)+E^2/(P.totient : ℝ))*wattAbelVariation 0 I 0 J w := by
  intro E Z k
  have hlog : 0 ≤ log (P : ℝ) := log_nonneg (by exact_mod_cast NeZero.pos P)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  apply watt_abel_rectangle_norm_le (Nat.zero_le I) (Nat.zero_le J) k w (by positivity)
  have hMap (n : ℕ) : Ioc 0 n = (range n).map ⟨Nat.succ,Nat.succ_injective⟩ := by
    ext i
    simp only [mem_Ioc,mem_map,Function.Embedding.coeFn_mk,mem_range]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨i-1,by omega,by omega⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨by omega,by omega⟩
  intro i hi j hj
  have hi' : (i : ℝ) ≤ I := by exact_mod_cast (mem_Icc.mp hi).2
  have hj' : (j : ℝ) ≤ J := by exact_mod_cast (mem_Icc.mp hj).2
  have h := (watt_primitive_rectangle_continuous_le (hEst := hEst)) a A B ha i j
  rw [hMap i,hMap j]
  simp only [sum_map,Function.Embedding.coeFn_mk,k,Int.natCast_succ,← add_assoc,add_sub_cancel_right]
  exact h.trans (by gcongr)
end
end
end H1Head.Pascadi
end
/- H1FrontWattSteppedRectangle -/
section
open Finset Real
namespace H1Head.Pascadi
noncomputable section
def wattStepLength (h A I : ℕ) := (A+I)/h - A/h
theorem watt_step_sum {h : ℕ} (hh : 0 < h) (A I : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Ioc 0 I, if h ∣ A+i then f ((A+i)/h) else 0) =
      ∑ n ∈ range (wattStepLength h A I), f (A/h+1+n) := by
  have hmem (i : ℕ) (hi : i ∈ (Ioc 0 I).filter (fun j => h ∣ A+j)) :
      A/h < (A+i)/h ∧ (A+i)/h ≤ (A+I)/h := by
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hi'⟩ := mem_Ioc.mp hi
    refine ⟨(Nat.div_lt_iff_lt_mul hh).mpr ?_,Nat.div_le_div_right (Nat.add_le_add_left hi' A)⟩
    rw [Nat.div_mul_cancel hd]
    omega
  rw [← sum_filter]
  apply sum_bij (fun i _ => (A+i)/h - (A/h+1))
  · intro i hi
    rw [mem_range,wattStepLength]
    have := hmem i hi
    omega
  · intro i hi j hj hij
    have h₁ := hmem i hi
    have h₂ := hmem j hj
    have he : (A+i)/h = (A+j)/h := by omega
    have he' := congrArg (· * h) he
    rw [Nat.div_mul_cancel (mem_filter.mp hi).2,Nat.div_mul_cancel (mem_filter.mp hj).2] at he'
    omega
  · intro n hn
    rw [mem_range,wattStepLength] at hn
    let x := A/h+1+n
    have hl : A < x*h := (Nat.div_lt_iff_lt_mul hh).mp (by unfold x; omega)
    have hr : x*h ≤ A+I := (Nat.le_div_iff_mul_le hh).mp (by unfold x; omega)
    have he : A+(x*h-A) = x*h := by omega
    refine ⟨x*h-A,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
      by rw [he]; exact dvd_mul_left _ _⟩,?_⟩
    rw [he,Nat.mul_div_cancel _ hh]
    unfold x
    omega
  · intro i hi
    congr 1
    have := hmem i hi
    omega
private theorem watt_step_rounding {h : ℕ} (hh : 0 < h) (A I : ℕ) :
    wattStepLength h A I ≤ I ∧ |(wattStepLength h A I : ℝ)-(I:ℝ)/h| ≤ 2 := by
  constructor
  · have he := watt_step_sum hh A I (fun _ => 1)
    rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range,mul_one,mul_one] at he
    have he' : ((Ioc 0 I).filter (fun j => h ∣ A+j)).card = wattStepLength h A I := by exact_mod_cast he
    rw [← he']
    exact (card_filter_le ..).trans_eq (by simp)
  · have hr (n : ℕ) : |((n/h:ℕ):ℝ)-(n:ℝ)/h| ≤ 1 := by
      simpa only [mul_one,abs_one,one_mul,div_eq_mul_inv] using
        watt_rounded_divisor_density_error (N := n) hh 1
    rw [wattStepLength,Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right A I))]
    have hd : (((A+I)/h:ℕ):ℝ)-((A/h:ℕ):ℝ)-(I:ℝ)/h =
        ((((A+I)/h:ℕ):ℝ)-((A+I:ℕ):ℝ)/h)-(((A/h:ℕ):ℝ)-(A:ℝ)/h) := by
      rw [Nat.cast_add]
      ring
    rw [hd]
    exact (abs_sub _ _).trans ((add_le_add (hr (A+I)) (hr A)).trans_eq (by norm_num))
private theorem watt_step_area_rounding {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (A B I J : ℕ) :
    |(wattStepLength h A I:ℝ)*wattStepLength k B J - (I:ℝ)*J/((h:ℝ)*k)| ≤
      2*((I:ℝ)+J) := by
  let X := (wattStepLength h A I:ℝ)
  let Y := (wattStepLength k B J:ℝ)
  have hY : Y ≤ (J:ℝ) := Nat.cast_le.mpr (watt_step_rounding hk B J).1
  have hX : (I:ℝ)/h ≤ I := div_le_self (by positivity) (by exact_mod_cast hh)
  have hY₀ : 0 ≤ Y := Nat.cast_nonneg _
  have hx₀ : 0 ≤ (I:ℝ)/h := by positivity
  rw [show X*Y-(I:ℝ)*J/((h:ℝ)*k) =
    (X-(I:ℝ)/h)*Y + (I:ℝ)/h*(Y-(J:ℝ)/k) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hY₀,abs_of_nonneg hx₀]
  exact (add_le_add
    (mul_le_mul (watt_step_rounding hh A I).2 hY hY₀ (by norm_num))
    (mul_le_mul hX (watt_step_rounding hk B J).2 (abs_nonneg _) (by positivity))).trans_eq (by ring)
def wattStepDensity (r h k : ℕ) : ℝ := ((r.totient:ℝ)/(r:ℝ)^2)/((h:ℝ)*k)
def wattStepError (r I J : ℕ) : ℝ :=
  let E := 2*(r.divisors.card : ℝ)
  let Z := 4*(r.divisors.card : ℝ)^2*sqrt r*(1+log r)*(3+2*log r)
  Z+E*((I:ℝ)+J)/(r:ℝ)+E^2/(r.totient:ℝ) + ((r.totient:ℝ)/(r:ℝ)^2)*(2*((I:ℝ)+J))
def wattStepKernel {r : ℕ} (h k A B : ℕ) (T : ZMod r) (i j : ℕ) : ℂ :=
  if h ∣ A+i ∧ k ∣ B+j ∧
    (((A+i)/h:ℕ):ZMod r)*(((B+j)/k:ℕ):ZMod r) = T then 1 else 0
private theorem watt_step_kernel_sum {r h k : ℕ} (hh : 0 < h) (hk : 0 < k) (A B I J : ℕ)
    (T : ZMod r) :
    (∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, wattStepKernel h k A B T i j) =
      ∑ m ∈ range (wattStepLength h A I), ∑ n ∈ range (wattStepLength k B J),
        if ((A/h+1+m:ℕ):ZMod r)*((B/k+1+n:ℕ):ZMod r) = T then (1:ℂ) else 0 := by
  let f (x y : ℕ) : ℂ := if (x:ZMod r)*(y:ZMod r) = T then 1 else 0
  let F (x : ℕ) := ∑ n ∈ range (wattStepLength k B J), f x (B/k+1+n)
  change _ = ∑ m ∈ range (wattStepLength h A I), F (A/h+1+m)
  rw [← watt_step_sum hh A I F]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : h ∣ A+i
  · rw [if_pos hi]
    unfold F
    rw [← watt_step_sum hk B J (f ((A+i)/h))]
    exact sum_congr rfl fun j _ => by by_cases hj : k ∣ B+j <;> simp [wattStepKernel,hi,hj,f]
  · simp [wattStepKernel,hi]
section
theorem watt_step_rectangle_le (hEst : ArithmeticInputs) {r h k : ℕ} [NeZero r] (hh : 0 < h) (hk : 0 < k)
    (A B I J : ℕ) (T : ZMod r) (hT : IsUnit T) :
    ‖∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J,
      (wattStepKernel h k A B T i j - (wattStepDensity r h k:ℂ))‖ ≤ wattStepError r I J := by
  let X := wattStepLength h A I
  let Y := wattStepLength k B J
  let ρ := (r.totient:ℝ)/(r:ℝ)^2
  let E := 2*(r.divisors.card : ℝ)
  let Z := 4*(r.divisors.card : ℝ)^2*sqrt r*(1+log r)*(3+2*log r)
  let S := ∑ m ∈ range X, ∑ n ∈ range Y,
    if ((A/h+1+m:ℕ):ZMod r)*((B/k+1+n:ℕ):ZMod r) = T then (1:ℂ) else 0
  let t : ℤ := T.val
  have ht : (t:ZMod r) = T := by simp [t]
  have hs : ‖S - (ρ:ℂ)*((X:ℂ)*Y)‖ ≤ Z+E*((X:ℝ)+Y)/(r:ℝ)+E^2/(r.totient:ℝ) := by
    have h := (watt_primitive_rectangle_continuous_le (hEst := hEst)) t ((A/h+1:ℕ):ℤ) ((B/k+1:ℕ):ℤ)
      (by rw [ht]; exact hT) X Y
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Int.cast_add,Int.cast_natCast,ht] at h
    unfold S ρ
    simp only [Nat.cast_add]
    simp only [Nat.cast_add] at h
    rwa [show ((r.totient:ℝ)/(r:ℝ)^2:ℝ) * ((X:ℂ)*Y) =
      (X:ℂ)*(Y*((r.totient:ℝ)/(r:ℝ)^2:ℝ)) by ring]
  have hx : (X:ℝ) ≤ I := by exact_mod_cast (watt_step_rounding hh A I).1
  have hy : (Y:ℝ) ≤ J := by exact_mod_cast (watt_step_rounding hk B J).1
  have hE : 0 ≤ E := by unfold E; positivity
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  simp only [sum_sub_distrib,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
  rw [watt_step_kernel_sum hh hk]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((ρ:ℂ)*((X:ℂ)*Y)) _).trans ?_
  change _ ≤ (Z+E*((I:ℝ)+J)/(r:ℝ)+E^2/(r.totient:ℝ)) + ρ*(2*((I:ℝ)+J))
  refine add_le_add (hs.trans (by gcongr)) ?_
  have he : (ρ:ℂ)*((X:ℂ)*Y) - (I:ℂ)*(J*(wattStepDensity r h k:ℂ)) =
      ((ρ*((X:ℝ)*Y-(I:ℝ)*J/((h:ℝ)*k)) : ℝ):ℂ) := by
    unfold wattStepDensity ρ
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left (watt_step_area_rounding hh hk A B I J) hρ
end
end
end H1Head.Pascadi
end
/- H1FrontWattProductDensity -/
section
open Finset
namespace H1Head.Pascadi
private theorem card_mod_eq_in_periods {v r k : ℕ} (hv : v < r) :
    ((range (r*k)).filter (fun b => b%r = v)).card = k := by
  have hr : 0 < r := Nat.zero_le v |>.trans_lt hv
  have hSet : (range (r*k)).filter (fun b => b%r = v) =
      (range k).image (fun t => v+r*t) := by
    ext b
    constructor
    · intro hb
      obtain ⟨hbk,heq⟩ := mem_filter.mp hb
      refine mem_image.mpr ⟨b/r,mem_range.mpr ?_,?_⟩
      · exact (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact mem_range.mp hbk)
      · simpa only [heq] using Nat.mod_add_div b r
    · intro hb
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, by simp [Nat.mod_eq_of_lt hv]⟩
      calc
        v+r*t < r+r*t := Nat.add_lt_add_right hv _
        _ = r*(t+1) := by rw [Nat.mul_add,mul_one,Nat.add_comm]
        _ ≤ r*k := Nat.mul_le_mul_left _ (mem_range.mp ht)
  rw [hSet,card_image_of_injOn,card_range]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel hab)
theorem watt_product_row_card {P : ℕ} (hP : 0 < P) (A D : ℕ) :
    ((range P).filter (fun B => A*B ≡ D [MOD P])).card =
      if A.gcd P ∣ D then A.gcd P else 0 := by
  let u := A.gcd P
  let r := P/u
  have hu : 0 < u := Nat.gcd_pos_of_pos_right A hP
  have huA : u ∣ A := Nat.gcd_dvd_left _ _
  have huP : u ∣ P := Nat.gcd_dvd_right _ _
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hP huP) hu
  by_cases hD : u ∣ D
  · have : NeZero r := ⟨hr.ne'⟩
    let e : (ZMod r)ˣ := ZMod.unitOfCoprime (A/u) (Nat.coprime_div_gcd_div_gcd hu)
    let z : ZMod r := (↑e⁻¹ : ZMod r) * ((D/u : ℕ) : ZMod r)
    have hrow (B : ℕ) : A*B ≡ D [MOD P] ↔ B%r = z.val := by
      have hcancel : A*B ≡ D [MOD P] ↔ (A/u)*B ≡ D/u [MOD r] := by
        have h := Nat.ModEq.mul_left_cancel_iff' (a := (A/u)*B) (b := D/u) (m := r) hu.ne'
        have hA : u*((A/u)*B) = A*B := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' huA]
        simpa only [hA,Nat.mul_div_cancel' hD,r,Nat.mul_div_cancel' huP] using h
      rw [hcancel, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← ZMod.val_natCast,
        (ZMod.val_injective r).eq_iff]
      change (e : ZMod r)*(B : ZMod r) = ((D/u : ℕ) : ZMod r) ↔ (B : ZMod r) = z
      constructor
      · intro h
        have hh := congrArg (fun w : ZMod r => (↑e⁻¹ : ZMod r)*w) h
        simpa only [← mul_assoc,Units.inv_mul,one_mul,z] using hh
      · intro h
        rw [h]
        simp only [z,← mul_assoc,Units.mul_inv,one_mul]
    change _ = if u ∣ D then u else 0
    simp only [if_pos hD,hrow]
    have hPr : r*u = P := Nat.div_mul_cancel huP
    simpa only [hPr] using card_mod_eq_in_periods (k := u) (ZMod.val_lt z)
  · change _ = if u ∣ D then u else 0
    rw [if_neg hD]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro B hB
    exact hD (((mem_filter.mp hB).2.dvd_iff huP).mp (dvd_mul_of_dvd_left huA _))
private theorem card_gcd_stratum {P u : ℕ} (hu : 0 < u) (huP : u ∣ P) :
    ((range P).filter (fun A => A.gcd P = u)).card = (P/u).totient := by
  let r := P/u
  have hP : u*r = P := Nat.mul_div_cancel' huP
  have hSet : (range P).filter (fun A => A.gcd P = u) =
      ((range r).filter (fun a => a.Coprime r)).image (u*·) := by
    ext A
    constructor
    · intro h
      obtain ⟨hAP,hg⟩ := mem_filter.mp h
      have huA : u ∣ A := hg ▸ Nat.gcd_dvd_left A P
      refine mem_image.mpr ⟨A/u, mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩, Nat.mul_div_cancel' huA⟩
      · have hlt := mem_range.mp hAP
        rw [← hP,← Nat.mul_div_cancel' huA] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      · simpa only [hg] using (Nat.coprime_div_gcd_div_gcd (m := A) (n := P) (hg ▸ hu : 0 < A.gcd P))
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨har,hc⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_range.mpr (hP ▸ Nat.mul_lt_mul_of_pos_left (mem_range.mp har) hu),?_⟩
      rw [← hP,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
  rw [hSet,card_image_of_injOn]
  · simp only [r, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hu h
theorem watt_product_period_count {P : ℕ} (hP : 0 < P) (D : ℕ) :
    (∑ A ∈ range P, ((range P).filter (fun B => A*B ≡ D [MOD P])).card) =
      ∑ u ∈ P.divisors, if u ∣ D then u*(P/u).totient else 0 := by
  classical
  have hMap (A : ℕ) (_ : A ∈ range P) : A.gcd P ∈ P.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hP.ne'⟩
  simp_rw [watt_product_row_card hP]
  rw [← sum_fiberwise_of_maps_to hMap (fun A => if A.gcd P ∣ D then A.gcd P else 0)]
  apply sum_congr rfl
  intro u hu
  have huP := (Nat.mem_divisors.mp hu).1
  have hu₀ := Nat.pos_of_dvd_of_pos huP hP
  by_cases hD : u ∣ D
  · rw [if_pos hD]
    calc
      _ = ∑ _A ∈ (range P).filter (fun A => A.gcd P = u), u := by
        exact sum_congr rfl (fun A hA => by rw [(mem_filter.mp hA).2,if_pos hD])
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_gcd_stratum hu₀ huP]; simp [Nat.mul_comm]
  · rw [if_neg hD]
    exact sum_eq_zero fun _ hA => by rw [(mem_filter.mp hA).2,if_neg hD]
end H1Head.Pascadi
end
/- H1FrontWattSwitchedDensityMean -/
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace H1Head.Pascadi
theorem watt_dvd_level_mul_iff {L j d : ℕ} (hL : 0 < L) :
    d ∣ L*j ↔ d/(d.gcd L) ∣ j := by
  let g := d.gcd L
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hL
  have hcop : (d/g).Coprime (L/g) := Nat.coprime_div_gcd_div_gcd hg
  have hd : g*(d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d L)
  have hLg : g*(L/g) = L := Nat.mul_div_cancel' (Nat.gcd_dvd_right d L)
  change d ∣ L*j ↔ d/g ∣ j
  calc
    _ ↔ d/g ∣ (L/g)*j := by
      have h : g*(d/g) ∣ g*((L/g)*j) ↔ d/g ∣ (L/g)*j := Nat.mul_dvd_mul_iff_left hg
      rwa [← Nat.mul_assoc,hd,hLg] at h
    _ ↔ _ := hcop.dvd_mul_left
end H1Head.Pascadi
end
/- H1FrontWattGlobalMean -/
section
open Finset MeasureTheory Real
open scoped Interval ArithmeticFunction.Moebius SchwartzMap FourierTransform
namespace H1Head.Pascadi
noncomputable section
def wattPeriodDensity (P A : ℕ) : ℝ :=
  ((∑ a ∈ range P, ((range P).filter (fun z => a*z ≡ A [MOD P])).card : ℕ) : ℝ) / P
theorem watt_period_density_le {P A : ℕ} (hP : 0 < P) (hA : 0 < A) :
    |wattPeriodDensity P A| ≤ (A.divisors.card : ℝ) := by
  have hc : (∑ a ∈ range P, ((range P).filter (fun z => a*z ≡ A [MOD P])).card) ≤
      A.divisors.card * P := by
    rw [watt_product_period_count hP,← sum_filter]
    let S := P.divisors.filter (fun u => u ∣ A)
    have hs : S ⊆ A.divisors := fun u hu => Nat.mem_divisors.mpr ⟨(mem_filter.mp hu).2,hA.ne'⟩
    calc
      _ ≤ ∑ _u ∈ S, P := by
        refine sum_le_sum (fun u hu => ?_)
        have hd := (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
        exact (Nat.mul_le_mul_left u (Nat.totient_le (P/u))).trans_eq (Nat.mul_div_cancel' hd)
      _ = S.card * P := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right P (card_le_card hs)
  unfold wattPeriodDensity
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (Nat.cast_pos.mpr hP)]
  exact_mod_cast hc
end
end H1Head.Pascadi
end
/- H1FrontWattScaledCongruence -/
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace H1Head.Pascadi
theorem watt_switched_gcd_mask (R L h j : ℕ) (hR : 0 < R) (hL : 0 < L) (hj : 0 < j)
    (hh : h ∣ R) :
    (if R.gcd (L*j) = h then (1 : ℝ) else 0) =
      ∑ d ∈ (R/h).divisors, if (h*d)/((h*d).gcd L) ∣ j then (μ d : ℝ) else 0 := by
  have h₀ := Nat.pos_of_dvd_of_pos hh hR
  have hr := Nat.div_pos (Nat.le_of_dvd hR hh) h₀
  simp_rw [← watt_dvd_level_mul_iff hL]
  by_cases hP : h ∣ L*j
  · have hP₀ := Nat.mul_pos hL hj
    have hQ : 0 < (L*j)/h := Nat.div_pos (Nat.le_of_dvd hP₀ hP) h₀
    let g := (R/h).gcd ((L*j)/h)
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
    have heq : R.gcd (L*j) = g*h := by
      dsimp only [g]
      rw [← Nat.gcd_mul_right,Nat.div_mul_cancel hh,Nat.div_mul_cancel hP]
    have hiff : R.gcd (L*j) = h ↔ g = 1 := by
      rw [heq]
      constructor
      · intro hh
        exact Nat.eq_of_mul_eq_mul_right h₀ (hh.trans (one_mul h).symm)
      · intro hg_one
        rw [hg_one, one_mul]
    have hcarrier : (R/h).divisors.filter (fun d => h*d ∣ L*j) = g.divisors := by
      ext d
      have hdvd : h*d ∣ L*j ↔ d ∣ (L*j)/h := by
        have he : h*d ∣ h*((L*j)/h) ↔ d ∣ (L*j)/h := Nat.mul_dvd_mul_iff_left h₀
        rwa [Nat.mul_div_cancel' hP] at he
      simp [Nat.mem_divisors,hdvd,show R/h ≠ 0 from hr.ne',show g ≠ 0 from hg.ne',g,Nat.dvd_gcd_iff]
    rw [← sum_filter,hcarrier]
    have hsum := congrArg (fun f : ArithmeticFunction ℝ => f g)
      (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
    rw [ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.one_apply] at hsum
    simpa only [hiff,ArithmeticFunction.intCoe_apply] using hsum.symm
  · have hn : R.gcd (L*j) ≠ h := fun h => hP (h ▸ Nat.gcd_dvd_right _ _)
    rw [if_neg hn]
    symm
    exact sum_eq_zero (fun d _ => if_neg (fun hd => hP ((dvd_mul_right h d).trans hd)))
end H1Head.Pascadi
end
/- H1FrontWattPrimitiveLayers -/
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace H1Head.Pascadi
noncomputable section
theorem watt_layer_mask {g A : ℕ} (hg : 0 < g) (hA : 0 < A) (B : ℕ) :
    (if g ∣ A*B then (1:ℝ) else 0) =
      ∑ u ∈ g.divisors, ∑ d ∈ (g/u).divisors,
        if u*d ∣ A ∧ g/u ∣ B then (μ d : ℝ) else 0 := by
  have hrow (u : ℕ) (hu : u ∈ g.divisors) :
      (∑ d ∈ (g/u).divisors, if u*d ∣ A ∧ g/u ∣ B then (μ d : ℝ) else 0) =
        if g.gcd A = u ∧ g/u ∣ B then (1 : ℝ) else 0 := by
    by_cases h : g/u ∣ B
    · simpa [h] using (watt_switched_gcd_mask g 1 u A hg (by decide) hA
        (Nat.mem_divisors.mp hu).1).symm
    · simp [h]
  rw [sum_congr rfl hrow, sum_eq_single_of_mem (g.gcd A)
    (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hg.ne'⟩)]
  · simp [watt_dvd_level_mul_iff hA]
  · intro u _ hn
    simp [Ne.symm hn]
theorem watt_layer_cancel {P D A B u d : ℕ} (hP : 0 < P) (σ : ℤ)
    (hu : u ∣ D.gcd P) (ha : u*d ∣ A) (hb : D.gcd P/u ∣ B) :
    let g := D.gcd P
    let r := P/g
    ((A:ℤ)*B ≡ σ*D [ZMOD (P:ℤ)]) ↔
      (d : ZMod r)*(((A/(u*d):ℕ) : ZMod r)*((B/(g/u):ℕ) : ZMod r)) =
        (σ : ZMod r)*((D/g:ℕ) : ZMod r) := by
  intro g r
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hP
  have hp : (g:ℤ)*(r:ℤ) = P := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right D P)
  have hD : (g:ℤ)*(σ*((D/g:ℕ) : ℤ)) = σ*D := by
    rw [mul_left_comm]
    congr 1
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left D P)
  have hAB : g*(d*(A/(u*d)*(B/(g/u)))) = A*B := by
    calc
      _ = (u*(g/u))*(d*(A/(u*d)*(B/(g/u)))) := by rw [Nat.mul_div_cancel' hu]
      _ = ((u*d)*(A/(u*d)))*((g/u)*(B/(g/u))) := by ring
      _ = A*B := by rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb]
  have hAB' : (g:ℤ)*((d:ℤ)*(((A/(u*d):ℕ):ℤ)*((B/(g/u):ℕ):ℤ))) = (A:ℤ)*B := by
    exact_mod_cast hAB
  have hc := Int.ModEq.mul_left_cancel_iff'
    (a := (d:ℤ)*(((A/(u*d):ℕ):ℤ)*((B/(g/u):ℕ):ℤ))) (b := σ*((D/g:ℕ) : ℤ))
    (m := (r:ℤ)) (Int.natCast_ne_zero.mpr hg.ne')
  rw [hAB',hD,hp] at hc
  rw [hc,← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul,Int.cast_natCast]
private theorem watt_layer_unit_iff {r d : ℕ} {T : ZMod r} (hT : IsUnit T) (x : ZMod r) :
    (d : ZMod r)*x = T ↔ d.Coprime r ∧ x = (d : ZMod r)⁻¹*T := by
  constructor
  · intro h
    have hd : IsUnit (d : ZMod r) := isUnit_of_mul_isUnit_left (h.symm ▸ hT : IsUnit ((d : ZMod r)*x))
    refine ⟨(ZMod.isUnit_iff_coprime _ _).mp hd,?_⟩
    rw [← h,← mul_assoc,ZMod.inv_mul_of_unit _ hd,one_mul]
  · rintro ⟨hd,rfl⟩
    rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _ hd,one_mul]
theorem watt_layer_target_unit {P D d : ℕ} (hP : 0 < P) {σ : ℤ}
    (hσ : IsUnit (σ : ZMod (P/(D.gcd P)))) (hd : d.Coprime (P/(D.gcd P))) :
    let g := D.gcd P
    let r := P/g
    IsUnit ((d : ZMod r)⁻¹*((σ : ZMod r)*((D/g:ℕ) : ZMod r))) := by
  intro g r
  have hD : IsUnit ((D/g:ℕ) : ZMod r) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hP))
  have hi : IsUnit ((d : ZMod r)⁻¹) := isUnit_of_mul_isUnit_right
    (show IsUnit ((d:ZMod r)*(d:ZMod r)⁻¹) by rw [ZMod.coe_mul_inv_eq_one _ hd]; exact isUnit_one)
  exact hi.mul (hσ.mul hD)
theorem watt_primitive_layer_expansion {P D A : ℕ} (hP : 0 < P) (hA : 0 < A) (B : ℕ)
    {σ : ℤ} (hσ : IsUnit (σ : ZMod (P/(D.gcd P)))) :
    let g := D.gcd P
    let r := P/g
    (if (A:ℤ)*B ≡ σ*D [ZMOD (P:ℤ)] then (1:ℝ) else 0) =
      ∑ u ∈ g.divisors, ∑ d ∈ (g/u).divisors,
        if d.Coprime r ∧ u*d ∣ A ∧ g/u ∣ B ∧
          ((A/(u*d):ℕ) : ZMod r)*((B/(g/u):ℕ) : ZMod r) =
            (d : ZMod r)⁻¹*((σ : ZMod r)*((D/g:ℕ) : ZMod r))
        then (μ d : ℝ) else 0 := by
  intro g r
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hP
  have hD : IsUnit ((D/g:ℕ) : ZMod r) := (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.coprime_div_gcd_div_gcd hg)
  have hmask :
      (if (A:ℤ)*B ≡ σ*D [ZMOD (P:ℤ)] then (1:ℝ) else 0) =
        (if (A:ℤ)*B ≡ σ*D [ZMOD (P:ℤ)] then (1:ℝ) else 0) *
          (if g ∣ A*B then (1:ℝ) else 0) := by
    split_ifs with h h'
    · simp
    · have hp : (g:ℤ) ∣ (P:ℤ) := by exact_mod_cast Nat.gcd_dvd_right D P
      have hd : (g:ℤ) ∣ (D:ℤ) := by exact_mod_cast Nat.gcd_dvd_left D P
      have hab := (h.of_dvd hp).dvd_iff.mpr (dvd_mul_of_dvd_right hd σ)
      exact (h' (by exact_mod_cast hab)).elim
    · simp
    · simp
  rw [hmask,watt_layer_mask hg hA,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases ha : u*d ∣ A
  · by_cases hb : g/u ∣ B
    · have h := (watt_layer_cancel hP σ (Nat.mem_divisors.mp hu).1 ha hb).trans
        (watt_layer_unit_iff (hσ.mul hD) _)
      simp only [h,ha,hb,true_and,if_true,ite_mul,one_mul,zero_mul]
      rfl
    · simp [hb]
  · simp [ha]
end
end H1Head.Pascadi
end
/- H1FrontWattLayerDensity -/
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace H1Head.Pascadi
noncomputable section
private theorem watt_ratio_prime_factors {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a.primeFactors = b.primeFactors) :
    (a.totient : ℝ)/a = (b.totient : ℝ)/b := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  suffices h : a.totient*b = b.totient*a by exact_mod_cast h
  have hp : 0 < ∏ p ∈ b.primeFactors, p := prod_pos fun _ => Nat.pos_of_mem_primeFactors
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [Nat.mul_right_comm,← he,Nat.totient_mul_prod_primeFactors,
    he,Nat.mul_right_comm b.totient,Nat.totient_mul_prod_primeFactors]
  ring
private theorem watt_coprime_divisor_set {v : ℕ} (hv : 0 < v) (r : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ∣ v ∧ m.Coprime r ∧
      v.divisors.filter (fun d => d.Coprime r) = m.divisors := by
  let S := v.divisors.filter (fun d => d.Coprime r)
  have hS : S.Nonempty := ⟨1,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hv.ne'⟩,Nat.coprime_one_left _⟩⟩
  let m := S.max' hS
  obtain ⟨hm,hc⟩ := mem_filter.mp (S.max'_mem hS)
  have hm₀ : 0 < m := Nat.pos_of_mem_divisors hm
  have hm' : m ∣ v := (Nat.mem_divisors.mp hm).1
  refine ⟨m,hm₀,hm',hc,?_⟩
  ext d
  constructor
  · intro hd
    obtain ⟨hd',hdc⟩ := mem_filter.mp hd
    have h₀ : 0 < d := Nat.pos_of_mem_divisors hd'
    have hl : d.lcm m ∈ S := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.mem_divisors.mp hd').1 hm',hv.ne'⟩,
        (hdc.mul_left hc).of_dvd_left (Nat.lcm_dvd_mul _ _)⟩
    have he : d.lcm m = m := le_antisymm (S.le_max' _ hl)
      (Nat.le_of_dvd (Nat.lcm_pos h₀ hm₀) (Nat.dvd_lcm_right _ _))
    exact Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left d m,hm₀.ne'⟩
  · intro hd
    have h := (Nat.mem_divisors.mp hd).1
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.trans hm',hv.ne'⟩,hc.of_dvd_left h⟩
theorem watt_relative_totient_ratio {v r : ℕ} (hv : 0 < v) (hr : 0 < r) :
    ((v*r).totient : ℝ)/((v*r:ℕ):ℝ) =
      ((r.totient : ℝ)/r) *
        ∑ d ∈ v.divisors.filter (fun d => d.Coprime r), (μ d : ℝ)/d := by
  obtain ⟨m,hm,hmv,hc,hset⟩ := watt_coprime_divisor_set hv r
  have he : (v*r).primeFactors = (m*r).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.mul_pos hv hr).ne',
      Nat.mem_primeFactors_of_ne_zero (Nat.mul_pos hm hr).ne']
    constructor
    · rintro ⟨hp,hp'⟩
      refine ⟨hp,?_⟩
      by_cases h : p ∣ r
      · exact dvd_mul_of_dvd_right h m
      · have hd : p ∈ v.divisors.filter (fun d => d.Coprime r) := mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(hp.dvd_mul.mp hp').resolve_right h,hv.ne'⟩,
            hp.coprime_iff_not_dvd.mpr h⟩
        rw [hset] at hd
        exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp hd).1 _
    · exact fun ⟨hp,hp'⟩ => ⟨hp,hp'.trans (mul_dvd_mul_right hmv r)⟩
  rw [watt_ratio_prime_factors (Nat.mul_pos hv hr) (Nat.mul_pos hm hr) he,
    hset,← watt_totient_ratio_divisor_sum hm,Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul]
  rw [mul_comm ((r.totient:ℝ)/r),div_mul_div_comm]
private theorem watt_layer_one_density {P g u : ℕ} (hP : 0 < P) (hgP : g ∣ P) (hu : u ∣ g) :
    let r := P/g
    let v := g/u
    ((u*(P/u).totient : ℕ) : ℝ)/P/P =
      ∑ d ∈ v.divisors.filter (fun d => d.Coprime r),
        (μ d : ℝ)*((r.totient:ℝ)/(r:ℝ)^2)/(((u*d:ℕ):ℝ)*(v:ℝ)) := by
  intro r v
  have hg := Nat.pos_of_dvd_of_pos hgP hP
  have hu₀ := Nat.pos_of_dvd_of_pos hu hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hg hu) hu₀
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hP hgP) hg
  have hP' : u*(v*r) = P := by
    rw [← Nat.mul_assoc,show u*v = g from Nat.mul_div_cancel' hu]
    exact Nat.mul_div_cancel' hgP
  have hv' : P/u = v*r := by rw [← hP',Nat.mul_div_cancel_left _ hu₀]
  have hp : (P:ℝ) = (u:ℝ)*((v:ℝ)*r) := by exact_mod_cast hP'.symm
  have ht := watt_relative_totient_ratio hv hr
  calc
    _ = (((v*r).totient : ℝ)/((v*r:ℕ):ℝ))/(P:ℝ) := by
      rw [hv',Nat.cast_mul,Nat.cast_mul,hp]
      field_simp
    _ = _ := by
      rw [ht,mul_sum,Finset.sum_div]
      apply sum_congr rfl
      intro d hd
      have hd' := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      rw [hp,Nat.cast_mul]
      field_simp
theorem watt_primitive_layers_density {P : ℕ} (hP : 0 < P) (D : ℕ) :
    let g := D.gcd P
    let r := P/g
    wattPeriodDensity P D / P =
      ∑ u ∈ g.divisors, ∑ d ∈ (g/u).divisors.filter (fun d => d.Coprime r),
        (μ d : ℝ)*((r.totient:ℝ)/(r:ℝ)^2)/(((u*d:ℕ):ℝ)*((g/u:ℕ):ℝ)) := by
  intro g r
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hP
  have he : P.divisors.filter (fun u => u ∣ D) = g.divisors := by
    ext u
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    simp only [hP.ne',hg.ne',ne_eq,not_false_eq_true,true_and,g,Nat.dvd_gcd_iff,and_comm]
  unfold wattPeriodDensity
  rw [watt_product_period_count hP,← sum_filter,he,Nat.cast_sum,Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro u hu
  exact watt_layer_one_density hP (Nat.gcd_dvd_right D P) (Nat.mem_divisors.mp hu).1
end
end H1Head.Pascadi
end
/- H1FrontWattNonunitRectangle -/
section
open Finset Real
open scoped ArithmeticFunction.Moebius
namespace H1Head.Pascadi
noncomputable section
def wattProductKernel (P D : ℕ) (σ : ℤ) (x y : ℕ) : ℂ :=
  if (x:ℤ)*y ≡ σ*D [ZMOD (P:ℤ)] then 1 else 0
def wattProductError (P D I J : ℕ) : ℝ :=
  ((D.gcd P).divisors.card:ℝ)^2 * wattStepError (P/(D.gcd P)) I J
def wattLayerTarget (P D : ℕ) (σ : ℤ) (d : ℕ) : ZMod (P/(D.gcd P)) :=
  (d : ZMod (P/(D.gcd P)))⁻¹ * ((σ : ZMod (P/(D.gcd P)))*((D/(D.gcd P):ℕ) : ZMod (P/(D.gcd P))))
private theorem watt_layer_centered_kernel {P D : ℕ} (hP : 0 < P) {σ : ℤ}
    (hσ : IsUnit (σ : ZMod (P/(D.gcd P)))) (A B i j : ℕ) (hi : 0 < i) :
    let g := D.gcd P
    let r := P/g
    wattProductKernel P D σ (A+i) (B+j) - ((wattPeriodDensity P D / P:ℝ):ℂ) =
      ∑ u ∈ g.divisors, ∑ d ∈ (g/u).divisors.filter (fun d => d.Coprime r),
        ((μ d:ℝ):ℂ) * (wattStepKernel (u*d) (g/u) A B (wattLayerTarget P D σ d) i j -
          (wattStepDensity r (u*d) (g/u):ℂ)) := by
  intro g r
  have hx : 0 < A+i := by omega
  have h := congrArg Complex.ofReal (watt_primitive_layer_expansion hP hx (B+j) hσ)
  simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_sum] at h
  unfold wattProductKernel
  rw [h,watt_primitive_layers_density hP D]
  simp only [Complex.ofReal_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro u hu
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  dsimp only [r,g]
  by_cases hc : d.Coprime (P/(D.gcd P))
  · simp only [if_pos hc,and_iff_right hc,mul_sub]
    congr 1
    · unfold wattStepKernel wattLayerTarget
      rw [mul_ite,mul_one,mul_zero]
    · unfold wattStepDensity
      push_cast
      ring
  · simp only [hc,false_and,if_false,sub_zero]
private theorem watt_nested_sum_comm {α : Type*} (U : Finset α) (I J : ℕ) (f : ℕ → ℕ → α → ℂ) :
    (∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, ∑ u ∈ U, f i j u) =
      ∑ u ∈ U, ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, f i j u := by
  rw [sum_comm (s := U)]
  exact sum_congr rfl fun _ _ => sum_comm
theorem watt_step_error_nonneg {r : ℕ} (hr : 0 < r) (I J : ℕ) : 0 ≤ wattStepError r I J := by
  have hlo : 0 ≤ log (r:ℝ) := log_nonneg (by exact_mod_cast hr)
  unfold wattStepError
  dsimp only
  positivity
theorem watt_product_error_mono (P D : ℕ) {i j I J : ℕ} (hi : i ≤ I) (hj : j ≤ J) :
    wattProductError P D i j ≤ wattProductError P D I J := by
  unfold wattProductError wattStepError
  dsimp only
  gcongr
section
theorem watt_product_rectangle_le (hEst : ArithmeticInputs) {P D : ℕ} (hP : 0 < P) {σ : ℤ}
    (hσ : IsUnit (σ : ZMod (P/(D.gcd P)))) (A B I J : ℕ) :
    ‖∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J,
      (wattProductKernel P D σ (A+i) (B+j) - ((wattPeriodDensity P D / P:ℝ):ℂ))‖ ≤
      wattProductError P D I J := by
  let g := D.gcd P
  let r := P/g
  let S (u : ℕ) := (g/u).divisors.filter (fun d => d.Coprime r)
  let K (u d i j : ℕ) :=
    wattStepKernel (u*d) (g/u) A B (wattLayerTarget P D σ d) i j - (wattStepDensity r (u*d) (g/u):ℂ)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hP
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hP (Nat.gcd_dvd_right D P)) hg
  let _ : NeZero r := ⟨hr.ne'⟩
  have he := watt_step_error_nonneg hr I J
  have hsum :
      (∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J,
        (wattProductKernel P D σ (A+i) (B+j) - ((wattPeriodDensity P D / P:ℝ):ℂ))) =
        ∑ u ∈ g.divisors, ∑ d ∈ S u, ((μ d:ℝ):ℂ) *
          ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, K u d i j := by
    calc
      _ = ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, ∑ u ∈ g.divisors, ∑ d ∈ S u,
          ((μ d:ℝ):ℂ)*K u d i j := by
        exact sum_congr rfl fun i hi => sum_congr rfl fun j _ =>
          watt_layer_centered_kernel hP hσ A B i j (mem_Ioc.mp hi).1
      _ = _ := by
        rw [watt_nested_sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [watt_nested_sum_comm]
        simp only [mul_sum]
  rw [hsum]
  calc
    _ ≤ ∑ _ ∈ g.divisors, (g.divisors.card:ℝ) * wattStepError r I J := by
      refine (norm_sum_le ..).trans (sum_le_sum fun u hu => ?_)
      have hu' := (Nat.mem_divisors.mp hu).1
      have hu₀ := Nat.pos_of_mem_divisors hu
      have hv : 0 < g/u := Nat.div_pos (Nat.le_of_dvd hg hu') hu₀
      have hsub : S u ⊆ g.divisors := by
        intro d hd
        have hd' := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
        exact Nat.mem_divisors.mpr ⟨hd'.trans (Nat.div_dvd_of_dvd hu'),hg.ne'⟩
      calc
        _ ≤ ∑ _ ∈ S u, wattStepError r I J := by
          refine (norm_sum_le ..).trans (sum_le_sum fun d hd => ?_)
          have hd₀ := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
          have hc := (mem_filter.mp hd).2
          have ht : IsUnit (wattLayerTarget P D σ d) := watt_layer_target_unit hP hσ hc
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
            (watt_step_rectangle_le (hEst := hEst) (r := r) (Nat.mul_pos hu₀ hd₀) hv A B I J _ ht)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) he
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc,← pow_two]; rfl
end
end
end H1Head.Pascadi
end
/- H1FrontWattQuadrature -/
section
open Finset MeasureTheory
open scoped Interval
namespace H1Head.Pascadi
noncomputable section
private theorem watt_lattice_continuous {f : ℝ → ℂ} {M R : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, ‖f x-f y‖ ≤ M*|x-y|) :
    ContinuousOn f (Set.Icc 0 R) := by
  have h : LipschitzOnWith ⟨M,hM⟩ f (Set.Icc 0 R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,Real.dist_eq]
    exact hf x hx y hy
  exact h.continuousOn
theorem watt_lattice_quadrature_le (n : ℕ) {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc 0 (n : ℝ), ∀ y ∈ Set.Icc 0 (n : ℝ), ‖f x-f y‖ ≤ M*|x-y|) :
    ‖(∑ i ∈ Ioc 0 n, f (i : ℝ)) - ∫ x in (0 : ℝ)..(n : ℝ), f x‖ ≤ (n : ℝ)*M := by
  have hc := watt_lattice_continuous hM hf
  let a (i : ℕ) := (i : ℝ)
  have hstep (i : ℕ) : a (i+1)-a i = 1 := by unfold a; push_cast; ring
  have hm (i : ℕ) : a i ≤ a (i+1) := by linarith [hstep i]
  have hsub (i : ℕ) (hi : i ∈ range n) : Set.Icc (a i) (a (i+1)) ⊆ Set.Icc 0 (n : ℝ) :=
    Set.Icc_subset_Icc (Nat.cast_nonneg i) (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hi)))
  have hi (i : ℕ) (h : i ∈ range n) : IntervalIntegrable f volume (a i) (a (i+1)) :=
    (hc.mono (hsub i h)).intervalIntegrable_of_Icc (hm i)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun i h => hi i (mem_range.mpr h))
  have hMap : Ioc 0 n = (range n).map ⟨Nat.succ,Nat.succ_injective⟩ := by
    ext i
    simp only [mem_Ioc,mem_map,Function.Embedding.coeFn_mk,mem_range]
    constructor
    · rintro ⟨_,_⟩
      exact ⟨i-1,by omega,by omega⟩
    · rintro ⟨k,h,rfl⟩
      exact ⟨by omega,by omega⟩
  have ha : a 0 = 0 := by simp [a]
  rw [ha] at hs
  rw [hMap,sum_map,← hs,← sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ range n, M := by
      refine (norm_sum_le ..).trans (sum_le_sum fun i hi' => ?_)
      have he : f (a (i+1))-(∫ x in a i..a (i+1), f x) =
          ∫ x in a i..a (i+1), f (a (i+1))-f x := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hi i hi'),
          intervalIntegral.integral_const,hstep,one_smul]
      change ‖f (a (i+1))-(∫ x in a i..a (i+1), f x)‖ ≤ M
      rw [he]
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (a := a i) (b := a (i+1)) (f := fun x => f (a (i+1))-f x) (fun x hx => by
          rw [Set.uIoc_of_le (hm i)] at hx
          have hx' := Set.Ioc_subset_Icc_self hx
          have hspan : |a (i+1)-x| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
            linarith only [hstep i,hx.1]
          exact (hf _ (hsub i hi' (Set.right_mem_Icc.mpr (hm i))) _ (hsub i hi' hx')).trans
            (mul_le_of_le_one_right hM hspan))
      simpa only [hstep,abs_one,mul_one] using hbound
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
theorem watt_rectangle_quadrature_le (I J : ℕ) (F : ℝ → ℝ → ℂ) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : ∀ x ∈ Set.Icc 0 (I : ℝ), ∀ x' ∈ Set.Icc 0 (I : ℝ), ∀ y ∈ Set.Icc 0 (J : ℝ),
      ‖F x y - F x' y‖ ≤ X*|x-x'|)
    (hy : ∀ x ∈ Set.Icc 0 (I : ℝ), ∀ y ∈ Set.Icc 0 (J : ℝ), ∀ y' ∈ Set.Icc 0 (J : ℝ),
      ‖F x y - F x y'‖ ≤ Y*|y-y'|) :
    ‖(∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, F (i : ℝ) (j : ℝ)) -
        ∫ x in (0 : ℝ)..(I : ℝ), ∫ y in (0 : ℝ)..(J : ℝ), F x y‖ ≤
      (I : ℝ)*(J : ℝ)*(X+Y) := by
  let g (x : ℝ) := ∫ y in (0 : ℝ)..(J : ℝ), F x y
  have hfi (x : ℝ) (h : x ∈ Set.Icc 0 (I : ℝ)) : IntervalIntegrable (F x) volume 0 J :=
    (watt_lattice_continuous hY (hy x h)).intervalIntegrable_of_Icc (Nat.cast_nonneg J)
  have hg (x : ℝ) (h : x ∈ Set.Icc 0 (I : ℝ)) (x' : ℝ) (h' : x' ∈ Set.Icc 0 (I : ℝ)) :
      ‖g x-g x'‖ ≤ ((J : ℝ)*X)*|x-x'| := by
    dsimp only [g]
    rw [← intervalIntegral.integral_sub (hfi x h) (hfi x' h')]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := X*|x-x'|)
      (a := 0) (b := (J : ℝ)) (f := fun y => F x y-F x' y) (fun y hy' => by
        rw [Set.uIoc_of_le (Nat.cast_nonneg J)] at hy'
        exact hx x h x' h' y (Set.Ioc_subset_Icc_self hy'))
    rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg J : (0 : ℝ) ≤ (J : ℝ))] at hb
    exact hb.trans_eq (by ring)
  have h₁ : ‖(∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, F (i : ℝ) (j : ℝ))-
      ∑ i ∈ Ioc 0 I, g i‖ ≤ (I : ℝ)*((J : ℝ)*Y) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _ ∈ Ioc 0 I, (J : ℝ)*Y := by
        refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
        exact watt_lattice_quadrature_le J hY
          (hy _ ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (mem_Ioc.mp hi).2⟩)
      _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  have h₂ := watt_lattice_quadrature_le I (mul_nonneg (Nat.cast_nonneg J) hX) hg
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ Ioc 0 I, g i) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))
end
end H1Head.Pascadi
end
/- H1S1MixedDifferenceBudget -/
section
open Finset MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
theorem norm_rectangular_difference_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f f₁ f₁₂ : ℝ → ℝ → E) {a b c d M : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h₁ : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, HasDerivAt (fun t => f t y) (f₁ x y) x)
    (h₁c : ∀ y ∈ Icc c d, ContinuousOn (fun x => f₁ x y) (Icc a b))
    (h₁₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (f₁ x) (f₁₂ x y) y)
    (h₁₂c : ∀ x ∈ Icc a b, ContinuousOn (f₁₂ x) (Icc c d))
    (hM : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ‖f₁₂ x y‖ ≤ M) :
    ‖(f b d-f a d)-(f b c-f a c)‖ ≤ (b-a)*(d-c)*M := by
  have hA (y : ℝ) (hy : y ∈ Icc c d) : IntervalIntegrable (fun x => f₁ x y) volume a b := by
    exact ((uIcc_of_le hab).symm ▸ h₁c y hy).intervalIntegrable
  have hB (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable (f₁₂ x) volume c d := by
    exact ((uIcc_of_le hcd).symm ▸ h₁₂c x hx).intervalIntegrable
  have h₀ (y : ℝ) (hy : y ∈ Icc c d) : (∫ x in a..b,f₁ x y) = f b y-f a y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => h₁ y hy x (uIcc_of_le hab ▸ hx)) (hA y hy)
  have hx₀ (x : ℝ) (hx : x ∈ Icc a b) : (∫ y in c..d,f₁₂ x y) = f₁ x d-f₁ x c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => h₁₂ x hx y (uIcc_of_le hcd ▸ hy)) (hB x hx)
  rw [← h₀ d ⟨hcd,le_rfl⟩,← h₀ c ⟨le_rfl,hcd⟩,
    ← intervalIntegral.integral_sub (hA d ⟨hcd,le_rfl⟩) (hA c ⟨le_rfl,hcd⟩)]
  have he : (∫ x in a..b,f₁ x d-f₁ x c) = ∫ x in a..b,∫ y in c..d,f₁₂ x y := by
    apply intervalIntegral.integral_congr
    exact fun x hx => (hx₀ x (uIcc_of_le hab ▸ hx)).symm
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M*(d-c))
    (f := fun x => ∫ y in c..d,f₁₂ x y) (fun x hx => by
      have hx' := Ioc_subset_Icc_self (uIoc_of_le hab ▸ hx)
      have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
        (f := f₁₂ x) (fun y hy => hM x hx' y (Ioc_subset_Icc_self (uIoc_of_le hcd ▸ hy)))
      simpa only [abs_of_nonneg (sub_nonneg.2 hcd)] using hinner)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h
  exact h.trans_eq (by ring)
end
end H1.ShortC2
end
/- H1FrontWattRectangleVariation -/
section
open Finset H1.ShortC2
namespace H1Head.Pascadi
noncomputable section
theorem watt_sampled_abel_variation_le {P N M : ℝ} (hP : 0 < P) (hN : 0 < N) (hM : 0 ≤ M)
    (A B : ℝ) (I J : ℕ) (hI : (I : ℝ) ≤ 2*P) (hJ : (J : ℝ) ≤ 2*N)
    (f f₁ f₂ f₁₂ : ℝ → ℝ → ℂ) :
    let x (i : ℕ) := (A+(i : ℝ))/P
    let y (j : ℕ) := (B+(j : ℝ))/N
    let X := Set.Icc (x 0) (x I)
    let Y := Set.Icc (y 0) (y J)
    (∀ u ∈ X, ∀ v ∈ Y, HasDerivAt (fun z => f z v) (f₁ u v) u) →
    (∀ u ∈ X, ∀ v ∈ Y, HasDerivAt (f u) (f₂ u v) v) →
    (∀ u ∈ X, ∀ v ∈ Y, HasDerivAt (f₁ u) (f₁₂ u v) v) →
    (∀ v ∈ Y, ContinuousOn (fun u => f₁ u v) X) →
    (∀ u ∈ X, ContinuousOn (f₁₂ u) Y) →
    (∀ u ∈ X, ∀ v ∈ Y, ‖f u v‖ ≤ M ∧ ‖f₁ u v‖ ≤ M ∧ ‖f₂ u v‖ ≤ M ∧ ‖f₁₂ u v‖ ≤ M) →
    wattAbelVariation 0 I 0 J (fun i j => f (x i) (y j)) ≤ 9*M := by
  intro x y X Y h₁ h₂ h₁₂ hc₁ hc₁₂ hB
  have hmX : Monotone x := fun i j h => div_le_div_of_nonneg_right
    (add_le_add_right (show (i : ℝ) ≤ j by exact_mod_cast h) A) hP.le
  have hmY : Monotone y := fun i j h => div_le_div_of_nonneg_right
    (add_le_add_right (show (i : ℝ) ≤ j by exact_mod_cast h) B) hN.le
  have hX (i : ℕ) (hi : i ≤ I) : x i ∈ X := ⟨hmX (Nat.zero_le _),hmX hi⟩
  have hY (j : ℕ) (hj : j ≤ J) : y j ∈ Y := ⟨hmY (Nat.zero_le _),hmY hj⟩
  have hxstep (i : ℕ) : x (i+1)-x i = P⁻¹ := by dsimp only [x]; push_cast; ring
  have hystep (j : ℕ) : y (j+1)-y j = N⁻¹ := by dsimp only [y]; push_cast; ring
  have h₀ := (hB _ (hX I le_rfl) _ (hY J le_rfl)).1
  have e₁ (i : ℕ) (hi : i < I) : ‖f (x i) (y J)-f (x (i+1)) (y J)‖ ≤ M/P := by
    rw [norm_sub_rev]
    have h := (convex_Icc (x 0) (x I)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (h₁ u hu _ (hY J le_rfl)).differentiableAt)
      (fun u hu => by rw [(h₁ u hu _ (hY J le_rfl)).deriv]; exact (hB u hu _ (hY J le_rfl)).2.1)
      (hX i hi.le) (hX (i+1) hi)
    simpa only [hxstep,Real.norm_of_nonneg (inv_nonneg.mpr hP.le),div_eq_mul_inv] using h
  have e₂ (j : ℕ) (hj : j < J) : ‖f (x I) (y j)-f (x I) (y (j+1))‖ ≤ M/N := by
    rw [norm_sub_rev]
    have h := (convex_Icc (y 0) (y J)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (h₂ _ (hX I le_rfl) v hv).differentiableAt)
      (fun v hv => by rw [(h₂ _ (hX I le_rfl) v hv).deriv]; exact (hB _ (hX I le_rfl) v hv).2.2.1)
      (hY j hj.le) (hY (j+1) hj)
    simpa only [hystep,Real.norm_of_nonneg (inv_nonneg.mpr hN.le),div_eq_mul_inv] using h
  have e₁₂ (i : ℕ) (hi : i < I) (j : ℕ) (hj : j < J) :
      ‖(f (x i) (y j)-f (x (i+1)) (y j))-(f (x i) (y (j+1))-f (x (i+1)) (y (j+1)))‖ ≤ M/(P*N) := by
    have hsX : Set.Icc (x i) (x (i+1)) ⊆ X := Set.Icc_subset_Icc (hX i hi.le).1 (hX (i+1) hi).2
    have hsY : Set.Icc (y j) (y (j+1)) ⊆ Y := Set.Icc_subset_Icc (hY j hj.le).1 (hY (j+1) hj).2
    have h := norm_rectangular_difference_le f f₁ f₁₂ (hmX (Nat.le_succ i)) (hmY (Nat.le_succ j))
      (fun v hv u hu => h₁ u (hsX hu) v (hsY hv)) (fun v hv => (hc₁ v (hsY hv)).mono hsX)
      (fun u hu v hv => h₁₂ u (hsX hu) v (hsY hv)) (fun u hu => (hc₁₂ u (hsX hu)).mono hsY)
      (fun u hu v hv => (hB u (hsX hu) v (hsY hv)).2.2.2)
    rw [hxstep,hystep] at h
    convert h using 1
    · congr 1
      abel
    · ring
  have hi₁ : (∑ i ∈ Ico 0 I, ‖f (x i) (y J)-f (x (i+1)) (y J)‖) ≤ (I : ℝ)*(M/P) := by
    simpa only [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul] using
      sum_le_sum (s := Ico 0 I) (fun i hi => e₁ i (mem_Ico.mp hi).2)
  have hj₁ : (∑ j ∈ Ico 0 J, ‖f (x I) (y j)-f (x I) (y (j+1))‖) ≤ (J : ℝ)*(M/N) := by
    simpa only [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul] using
      sum_le_sum (s := Ico 0 J) (fun j hj => e₂ j (mem_Ico.mp hj).2)
  have hij : (∑ i ∈ Ico 0 I, ∑ j ∈ Ico 0 J,
      ‖(f (x i) (y j)-f (x (i+1)) (y j))-(f (x i) (y (j+1))-f (x (i+1)) (y (j+1)))‖) ≤
      (I : ℝ)*((J : ℝ)*(M/(P*N))) := by
    simpa only [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul] using
      sum_le_sum (s := Ico 0 I) (fun i hi => sum_le_sum (s := Ico 0 J)
        (fun j hj => e₁₂ i (mem_Ico.mp hi).2 j (mem_Ico.mp hj).2))
  unfold wattAbelVariation
  calc
    _ ≤ M+(J : ℝ)*(M/N)+((I : ℝ)*(M/P)+(I : ℝ)*((J : ℝ)*(M/(P*N)))) :=
      add_le_add (add_le_add h₀ hj₁) (add_le_add hi₁ hij)
    _ ≤ M+(2*N)*(M/N)+((2*P)*(M/P)+(2*P)*((2*N)*(M/(P*N)))) := by
      gcongr
    _ = _ := by field_simp; ring
end
end H1Head.Pascadi
end
/- H1S1SchwartzReciprocal -/
section
open Filter Real
open scoped SchwartzMap ContDiff Topology
namespace H1.ShortC2
noncomputable section
def schwartzReciprocal (f : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ := if x = 0 then 0 else f x⁻¹
theorem norm_schwartzReciprocal_le (f : 𝓢(ℝ, ℂ)) (k : ℕ) (x : ℝ) :
    ‖schwartzReciprocal f x‖ ≤ SchwartzMap.seminorm ℂ k 0 f*|x|^k := by
  by_cases hx : x = 0
  · rw [schwartzReciprocal,if_pos hx,norm_zero]
    positivity
  · rw [schwartzReciprocal,if_neg hx]
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ f k x⁻¹
    rw [Real.norm_eq_abs,abs_inv,inv_pow] at h
    apply (div_le_iff₀ (pow_pos (abs_pos.2 hx) k)).1
    simpa only [div_eq_mul_inv,mul_comm] using h
private def schwartzReciprocalDerivative (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (-(y^2):ℝ)) (SchwartzMap.derivCLM ℝ ℂ f)
private theorem schwartzReciprocalDerivative_apply (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    schwartzReciprocalDerivative f y = -(y^2) • deriv f y := by
  unfold schwartzReciprocalDerivative
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),SchwartzMap.derivCLM_apply]
private theorem hasDerivAt_schwartzReciprocal_zero (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (schwartzReciprocal f) 0 0 := by
  apply hasDerivAt_iff_isLittleO_nhds_zero.2
  have hzero : schwartzReciprocal f 0 = 0 := if_pos rfl
  simp only [zero_add,hzero,sub_zero,smul_zero]
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  let A := SchwartzMap.seminorm ℂ 2 0 f
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hr : 0 < ε/(A+1) := div_pos hε (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with x hx
  have hx' : |x| * (A+1) ≤ ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
    exact (lt_div_iff₀ (by positivity : 0 < A+1)).1 hx |>.le
  have h : A * |x| ≤ ε := by nlinarith only [hx',abs_nonneg x]
  rw [Real.norm_eq_abs]
  exact (norm_schwartzReciprocal_le f 2 x).trans (by
    change A * |x|^2 ≤ ε * |x|
    exact (le_of_eq (by ring : A * |x|^2 = (A * |x|) * |x|)).trans (mul_le_mul_of_nonneg_right h (abs_nonneg x)))
private theorem hasDerivAt_schwartzReciprocal (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (schwartzReciprocal f) (schwartzReciprocal (schwartzReciprocalDerivative f) x) x := by
  by_cases hx : x = 0
  · subst x
    rw [show schwartzReciprocal (schwartzReciprocalDerivative f) 0 = 0 from if_pos rfl]
    exact hasDerivAt_schwartzReciprocal_zero f
  have h := (f.hasDerivAt x⁻¹).scomp x (hasDerivAt_inv hx)
  have hd : schwartzReciprocal (schwartzReciprocalDerivative f) x = (-(x^2)⁻¹) • deriv f x⁻¹ := by
    rw [schwartzReciprocal,if_neg hx,schwartzReciprocalDerivative_apply,inv_pow]
  rw [hd]
  apply h.congr_of_eventuallyEq
  have hOpen : IsOpen {y : ℝ | y ≠ 0} :=
    (isClosed_eq continuous_id continuous_const).isOpen_compl
  filter_upwards [hOpen.mem_nhds hx] with y hy
  exact if_neg hy
theorem schwartzReciprocal_smooth (f : 𝓢(ℝ, ℂ)) : ContDiff ℝ ∞ (schwartzReciprocal f) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing f with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 (fun x => (hasDerivAt_schwartzReciprocal f x).continuousAt))
  | succ k ih =>
    have hd : deriv (schwartzReciprocal f) = schwartzReciprocal (schwartzReciprocalDerivative f) :=
      funext (fun x => (hasDerivAt_schwartzReciprocal f x).deriv)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,hd]
    exact ⟨fun x => (hasDerivAt_schwartzReciprocal f x).differentiableAt,
      fun h => False.elim (by simp at h),ih _⟩
end
end H1.ShortC2
end
/- H1FrontWattSwitchedVariation -/
section
open Filter Set H1.ShortC2
open scoped SchwartzMap FourierTransform ContDiff Topology
namespace H1Head.Pascadi
noncomputable section
private theorem watt_contDiffOn_directional_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} {k : ℕ} (hf : ContDiffOn ℝ (k+1:ℕ) f U) (v : E) :
    ContDiffOn ℝ (k:ℕ) (fun z => fderiv ℝ f z v) U :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (by rw [Nat.cast_add,Nat.cast_one]))
theorem watt_complex_frequency_derivative_bounds {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set (H × ℝ × ℝ)} (hU : IsOpen U) {D : Set H} (hD : IsCompact D)
    (hSub : D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U)
    (f : H → ℝ → ℝ → ℂ) (hf : ContDiffOn ℝ (2:ℕ) (fun p : H × ℝ × ℝ => f p.1 p.2.1 p.2.2) U) :
    ∃ M ≥ 0, ∃ f₁ f₂ f₁₂ : H → ℝ → ℝ → ℂ, ∀ p ∈ D,
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (fun t => f p t y) (f₁ p x y) x) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f p x) (f₂ p x y) y) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f₁ p x) (f₁₂ p x y) y) ∧
      (∀ y ∈ Icc (1:ℝ) 2, ContinuousOn (fun x => f₁ p x y) (Icc (1:ℝ) 2)) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ContinuousOn (f₁₂ p x) (Icc (1:ℝ) 2)) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2,
        ‖f p x y‖ ≤ M ∧ ‖f₁ p x y‖ ≤ M ∧ ‖f₂ p x y‖ ≤ M ∧ ‖f₁₂ p x y‖ ≤ M) := by
  let v₁ : H × ℝ × ℝ := (0,1,0)
  let v₂ : H × ℝ × ℝ := (0,0,1)
  let F (p : H × ℝ × ℝ) := f p.1 p.2.1 p.2.2
  let F₁ (p : H × ℝ × ℝ) := fderiv ℝ F p v₁
  let F₂ (p : H × ℝ × ℝ) := fderiv ℝ F p v₂
  let F₁₂ (p : H × ℝ × ℝ) := fderiv ℝ F₁ p v₂
  have hF₁ : ContDiffOn ℝ (1:ℕ) F₁ U := watt_contDiffOn_directional_derivative hU (k := 1) hf v₁
  have hF₂ : ContDiffOn ℝ (1:ℕ) F₂ U := watt_contDiffOn_directional_derivative hU (k := 1) hf v₂
  have hF₁₂ : ContDiffOn ℝ (0:ℕ) F₁₂ U := watt_contDiffOn_directional_derivative hU (k := 0) hF₁ v₂
  let S := D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2)
  have hS : IsCompact S := hD.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M₀,hM₀⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono hSub)
  obtain ⟨M₁,hM₁⟩ := hS.exists_bound_of_continuousOn (hF₁.continuousOn.mono hSub)
  obtain ⟨M₂,hM₂⟩ := hS.exists_bound_of_continuousOn (hF₂.continuousOn.mono hSub)
  obtain ⟨M₁₂,hM₁₂⟩ := hS.exists_bound_of_continuousOn (hF₁₂.continuousOn.mono hSub)
  let M := max 0 (max (max M₀ M₁) (max M₂ M₁₂))
  refine ⟨M,le_max_left _ _,fun p x y => F₁ (p,x,y),fun p x y => F₂ (p,x,y),fun p x y => F₁₂ (p,x,y),?_⟩
  intro p hp
  have hMem (x y : ℝ) (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2) : (p,x,y) ∈ U := hSub ⟨hp,hx,hy⟩
  have hl (x y : ℝ) : HasDerivAt (fun t : ℝ => (p,t,y)) v₁ x := by
    let L := (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero,v₁] using ((L.hasFDerivAt (x := x)).add_const (p,0,y)).hasDerivAt
  have hr (x y : ℝ) : HasDerivAt (fun t : ℝ => (p,x,t)) v₂ y := by
    let L := (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero,v₂] using ((L.hasFDerivAt (x := y)).add_const (p,x,0)).hasDerivAt
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy
    exact ((hf.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt x (hl x y)
  · intro x hx y hy
    exact ((hf.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt y (hr x y)
  · intro x hx y hy
    exact ((hF₁.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt y (hr x y)
  · intro y hy
    exact hF₁.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx => hMem x y hx hy)
  · intro x hx
    exact hF₁₂.continuousOn.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => hMem x y hx hy)
  · intro x hx y hy
    have hs : (p,x,y) ∈ S := ⟨hp,hx,hy⟩
    have hb₀ : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb₁ : M₁ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb₂ : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hb₁₂ : M₁₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨(hM₀ _ hs).trans hb₀,(hM₁ _ hs).trans hb₁,
      (hM₂ _ hs).trans hb₂,(hM₁₂ _ hs).trans hb₁₂⟩
def wattChart (large : Bool) (φ : 𝓢(ℝ, ℂ)) (r x z : ℝ) : ℂ :=
  if large then schwartzReciprocal φ (r*z/x) else φ (r*x/z)
theorem watt_chart_choice (φ : 𝓢(ℝ, ℂ)) (a : ℝ) :
    ∃ large : Bool, ∃ r ∈ Icc (-1 : ℝ) 1, ∀ x z : ℝ, x ≠ 0 → z ≠ 0 →
      wattChart large φ r x z = φ (a*x/z) := by
  by_cases ha : |a| ≤ 1
  · exact ⟨false,a,abs_le.mp ha,fun _ _ _ _ => rfl⟩
  have ha' := lt_of_not_ge ha
  have ha₀ := abs_pos.mp (zero_lt_one.trans ha')
  have h : |a⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ ha'.le
  refine ⟨true,a⁻¹,abs_le.mp h,?_⟩
  intro x z hx hz
  have hn : a⁻¹*z/x ≠ 0 := div_ne_zero (mul_ne_zero (inv_ne_zero ha₀) hz) hx
  change schwartzReciprocal φ (a⁻¹*z/x) = _
  rw [schwartzReciprocal,if_neg hn]
  congr 1
  field_simp
theorem watt_chart_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (large : Bool) (φ : 𝓢(ℝ, ℂ)) {r x z : E → ℝ} {p : E}
    (hr : ContDiffAt ℝ ∞ r p) (hx : ContDiffAt ℝ ∞ x p) (hz : ContDiffAt ℝ ∞ z p)
    (hx₀ : x p ≠ 0) (hz₀ : z p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => wattChart large φ (r q) (x q) (z q)) p := by
  cases large
  · exact φ.smooth'.contDiffAt.comp p ((hr.mul hx).div hz hz₀)
  · exact (schwartzReciprocal_smooth φ).contDiffAt.comp p ((hr.mul hz).div hx hx₀)
abbrev WattSwitchParameters := ℝ × ℝ × ℝ × ℝ
def wattChartWeight (e : Bool × Bool) (φ χ : 𝓢(ℝ, ℂ)) (w₀ : ℝ → ℂ)
    (p : WattSwitchParameters) (x y : ℝ) : ℂ :=
  let z := p.2.2.1*x*y-p.2.2.2
  w₀ z / (z : ℂ) * wattChart e.1 φ p.1 x z * wattChart e.2 χ p.2.1 y z
def wattChartDomain : Set (WattSwitchParameters × ℝ × ℝ) :=
  {p | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0}
theorem watt_chart_domain_open : IsOpen wattChartDomain := by
  have h₁ : Continuous (fun p : WattSwitchParameters × ℝ × ℝ => p.2.1) := by fun_prop
  have h₂ : Continuous (fun p : WattSwitchParameters × ℝ × ℝ => p.2.2) := by fun_prop
  exact ((isClosed_eq h₁ continuous_const).isOpen_compl).inter
    ((isClosed_eq h₂ continuous_const).isOpen_compl)
theorem watt_chart_weight_smooth (e : Bool × Bool) (φ χ : 𝓢(ℝ, ℂ))
    {w₀ : ℝ → ℂ} (hw₀ : ContDiff ℝ ∞ w₀) {a : ℝ} (ha : 0 < a) (hs : ∀ z, z < a → w₀ z = 0) :
    ContDiffOn ℝ (2 : ℕ) (fun p : WattSwitchParameters × ℝ × ℝ =>
      wattChartWeight e φ χ w₀ p.1 p.2.1 p.2.2) wattChartDomain := by
  let Z (p : WattSwitchParameters × ℝ × ℝ) := p.1.2.2.1*p.2.1*p.2.2-p.1.2.2.2
  have hZ : ContDiff ℝ ∞ Z := by dsimp only [Z]; fun_prop
  intro p hp
  suffices h : ContDiffAt ℝ ∞ (fun q : WattSwitchParameters × ℝ × ℝ =>
      wattChartWeight e φ χ w₀ q.1 q.2.1 q.2.2) p from
    (h.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  by_cases hz : Z p = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hz' : Z p < a := by rwa [hz]
    filter_upwards [hZ.continuous.continuousAt (x := p) (Iio_mem_nhds hz')] with q hq
    change Z q < a at hq
    simp only [wattChartWeight,show w₀ (q.1.2.2.1*q.2.1*q.2.2-q.1.2.2.2) = 0 from hs _ hq,
      zero_div,zero_mul]
  have h₁ := watt_chart_smooth e.1 φ (r := fun q : WattSwitchParameters × ℝ × ℝ => q.1.1)
    (x := fun q => q.2.1) (p := p) (by fun_prop) (by fun_prop) hZ.contDiffAt hp.1 hz
  have h₂ := watt_chart_smooth e.2 χ (r := fun q : WattSwitchParameters × ℝ × ℝ => q.1.2.1)
    (x := fun q => q.2.2) (p := p) (by fun_prop) (by fun_prop) hZ.contDiffAt hp.2 hz
  have hd := Complex.ofRealCLM.contDiff.contDiffAt.comp p (hZ.contDiffAt.inv hz)
  have ht := (((hw₀.contDiffAt.comp p hZ.contDiffAt).mul hd).mul h₁).mul h₂
  simpa only [wattChartWeight,Function.comp_def,Complex.ofRealCLM_apply,
    Pi.inv_apply,Complex.ofReal_inv,div_eq_mul_inv,Z] using ht
def wattSwitchWeight (φ χ : 𝓢(ℝ, ℂ)) (w₀ : ℝ → ℂ) (a b γ δ x y : ℝ) : ℂ :=
  let z := γ*x*y-δ
  w₀ z / (z : ℂ) * φ (a*x/z) * χ (b*y/z)
def wattChartBox (R : ℝ) : Set WattSwitchParameters :=
  Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R))
theorem watt_chart_box_compact (R : ℝ) : IsCompact (wattChartBox R) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
theorem watt_chart_variation (e : Bool × Bool) (φ χ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {w₀ : ℝ → ℂ} (hw₀ : ContDiff ℝ ∞ w₀) {a : ℝ} (ha : 0 < a) (hs : ∀ z, z < a → w₀ z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ p ∈ wattChartBox R, ∀ (A B P N : ℝ) (I J : ℕ),
      0 < P → 0 < N → (I : ℝ) ≤ 2*P → (J : ℝ) ≤ 2*N →
      Icc ((A+(0:ℕ))/P) ((A+(I : ℝ))/P) ⊆ Icc (1:ℝ) 2 →
      Icc ((B+(0:ℕ))/N) ((B+(J : ℝ))/N) ⊆ Icc (1:ℝ) 2 →
      wattAbelVariation 0 I 0 J (fun i j => wattChartWeight e φ χ w₀ p
        ((A+(i : ℝ))/P) ((B+(j : ℝ))/N)) ≤ M := by
  have hSub : wattChartBox R ×ˢ (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) ⊆ wattChartDomain :=
    fun _ h => ⟨(zero_lt_one.trans_le h.2.1.1).ne',(zero_lt_one.trans_le h.2.2.1).ne'⟩
  obtain ⟨M,hM,f₁,f₂,f₁₂,h⟩ := watt_complex_frequency_derivative_bounds
    watt_chart_domain_open (watt_chart_box_compact R) hSub (wattChartWeight e φ χ w₀)
    (watt_chart_weight_smooth e φ χ hw₀ ha hs)
  refine ⟨9*M,by positivity,?_⟩
  intro p hp A B P N I J hP hN hI hJ hx hy
  obtain ⟨h₁,h₂,h₁₂,hc₁,hc₁₂,hB⟩ := h p hp
  exact watt_sampled_abel_variation_le hP hN hM A B I J hI hJ (wattChartWeight e φ χ w₀ p)
    (f₁ p) (f₂ p) (f₁₂ p) (fun x hX y hY => h₁ x (hx hX) y (hy hY))
    (fun x hX y hY => h₂ x (hx hX) y (hy hY)) (fun x hX y hY => h₁₂ x (hx hX) y (hy hY))
    (fun y hY => (hc₁ y (hy hY)).mono hx) (fun x hX => (hc₁₂ x (hx hX)).mono hy)
    (fun x hX y hY => hB x (hx hX) y (hy hY))
theorem watt_switched_variation_le (φ χ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {w₀ : ℝ → ℂ} (hw₀ : ContDiff ℝ ∞ w₀) {a₀ : ℝ} (ha₀ : 0 < a₀) (hs : ∀ z, z < a₀ → w₀ z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ (a b γ δ A B P N : ℝ) (I J : ℕ),
      |γ| ≤ R → |δ| ≤ R → 0 < A → 0 < B → 0 < P → 0 < N →
      (I : ℝ) ≤ 2*P → (J : ℝ) ≤ 2*N →
      Icc ((A+(0:ℕ))/P) ((A+(I : ℝ))/P) ⊆ Icc (1:ℝ) 2 →
      Icc ((B+(0:ℕ))/N) ((B+(J : ℝ))/N) ⊆ Icc (1:ℝ) 2 →
      wattAbelVariation 0 I 0 J (fun i j => wattSwitchWeight φ χ w₀ a b γ δ
        ((A+(i : ℝ))/P) ((B+(j : ℝ))/N)) ≤ M := by
  choose M hM hV using fun e : Bool × Bool => watt_chart_variation e φ χ R hw₀ ha₀ hs
  obtain ⟨U,hU⟩ := (Set.finite_range M).bddAbove
  refine ⟨U,(hM (false,false)).trans (hU (Set.mem_range_self _)),?_⟩
  intro a b γ δ A B P N I J hγ hδ hA hB hP hN hI hJ hx hy
  obtain ⟨e₁,r,hr,h₁⟩ := watt_chart_choice φ a
  obtain ⟨e₂,s,hs',h₂⟩ := watt_chart_choice χ b
  let e := (e₁,e₂)
  let p : WattSwitchParameters := (r,s,γ,δ)
  have hp : p ∈ wattChartBox R := ⟨hr,hs',abs_le.mp hγ,abs_le.mp hδ⟩
  have hEq : (fun i j : ℕ => wattSwitchWeight φ χ w₀ a b γ δ ((A+(i:ℝ))/P) ((B+(j:ℝ))/N)) =
      (fun i j : ℕ => wattChartWeight e φ χ w₀ p ((A+(i:ℝ))/P) ((B+(j:ℝ))/N)) := by
    funext i j
    let x := (A+(i:ℝ))/P
    let y := (B+(j:ℝ))/N
    let z := γ*x*y-δ
    have hx₀ : 0 < x := by unfold x; positivity
    have hy₀ : 0 < y := by unfold y; positivity
    change w₀ z / (z : ℂ) * φ (a*x/z)*χ (b*y/z) =
      w₀ z / (z : ℂ) * wattChart e₁ φ r x z * wattChart e₂ χ s y z
    by_cases hz : z = 0
    · simp only [hz,Complex.ofReal_zero,div_zero,zero_mul]
    · rw [h₁ x z hx₀.ne' hz,h₂ y z hy₀.ne' hz]
  rw [hEq]
  exact (hV e p hp A B P N I J hP hN hI hJ hx hy).trans (hU (Set.mem_range_self _))
open Finset in
section
theorem watt_switched_smooth_rectangle_le (hEst : ArithmeticInputs) (φ χ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {w₀ : ℝ → ℂ} (hw₀ : ContDiff ℝ ∞ w₀) {a₀ : ℝ} (ha₀ : 0 < a₀) (hs : ∀ z, z < a₀ → w₀ z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ (d : ℕ) [NeZero d] (t L₁ L₂ : ℤ), IsUnit (t : ZMod d) →
      ∀ (a b γ δ A B P N : ℝ) (I J : ℕ),
      |γ| ≤ R → |δ| ≤ R → 0 < A → 0 < B → 0 < P → 0 < N →
      (I : ℝ) ≤ 2*P → (J : ℝ) ≤ 2*N →
      Set.Icc ((A+(0:ℕ))/P) ((A+(I : ℝ))/P) ⊆ Set.Icc (1:ℝ) 2 →
      Set.Icc ((B+(0:ℕ))/N) ((B+(J : ℝ))/N) ⊆ Set.Icc (1:ℝ) 2 →
      let E := 2*(d.divisors.card : ℝ)
      let Z := 4*(d.divisors.card : ℝ)^2*Real.sqrt d*(1+Real.log d)*(3+2*Real.log d)
      let k (i j : ℕ) : ℂ :=
        (if ((L₁+i-1 : ℤ) : ZMod d)*((L₂+j-1 : ℤ) : ZMod d) = (t : ZMod d) then 1 else 0) -
          ((d.totient : ℝ)/(d : ℝ)^2 : ℝ)
      ‖∑ i ∈ Finset.Ioc 0 I, ∑ j ∈ Finset.Ioc 0 J,
        k i j*wattSwitchWeight φ χ w₀ a b γ δ ((A+(i:ℝ))/P) ((B+(j:ℝ))/N)‖ ≤
        (Z+E*((I : ℝ)+J)/(d : ℝ)+E^2/(d.totient : ℝ))*M := by
  obtain ⟨M,hM,hV⟩ := watt_switched_variation_le φ χ R hw₀ ha₀ hs
  refine ⟨M,hM,?_⟩
  intro d hd t L₁ L₂ ht a b γ δ A B P N I J hγ hδ hA hB hP hN hI hJ hx hy E Z k
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos d)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  exact ((watt_weighted_primitive_continuous_le (hEst := hEst)) d t L₁ L₂ ht I J _).trans
    (mul_le_mul_of_nonneg_left (hV a b γ δ A B P N I J hγ hδ hA hB hP hN hI hJ hx hy)
      (by positivity))
end
end
end H1Head.Pascadi
end
/- H1FrontWattContinuousRectangle -/
section
open Finset MeasureTheory Real
open scoped Interval SchwartzMap ContDiff
namespace H1Head.Pascadi
noncomputable section
private def wattUnitLipschitz (f : ℝ → ℝ → ℂ) (M : ℝ) : Prop :=
  (∀ x ∈ Set.Icc (1:ℝ) 2, ∀ s ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2,
    ‖f x y - f s y‖ ≤ M*|x-s|) ∧
  (∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2, ∀ t ∈ Set.Icc (1:ℝ) 2,
    ‖f x y - f x t‖ ≤ M*|y-t|)
private theorem watt_chart_lipschitz (e : Bool × Bool) (φ χ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {l : ℝ} (hl : 0 < l) (hs : ∀ z, z < l → w z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ p ∈ wattChartBox R, wattUnitLipschitz (wattChartWeight e φ χ w p) M := by
  have hSub : wattChartBox R ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2) ⊆ wattChartDomain :=
    fun _ h => ⟨(zero_lt_one.trans_le h.2.1.1).ne',(zero_lt_one.trans_le h.2.2.1).ne'⟩
  obtain ⟨M,hM,f₁,f₂,f₁₂,h⟩ := watt_complex_frequency_derivative_bounds
    watt_chart_domain_open (watt_chart_box_compact R) hSub (wattChartWeight e φ χ w)
    (watt_chart_weight_smooth e φ χ hw hl hs)
  refine ⟨M,hM,?_⟩
  intro p hp
  obtain ⟨h₁,h₂,_,_,_,hB⟩ := h p hp
  constructor
  · intro x hx s hS y hy
    have h := (convex_Icc (1 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (h₁ z hz y hy).differentiableAt)
      (fun z hz => by rw [(h₁ z hz y hy).deriv]; exact (hB z hz y hy).2.1) hS hx
    simpa only [Real.norm_eq_abs] using h
  · intro x hx y hy t ht
    have h := (convex_Icc (1 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (h₂ x hx z hz).differentiableAt)
      (fun z hz => by rw [(h₂ x hx z hz).deriv]; exact (hB x hx z hz).2.2.1) ht hy
    simpa only [Real.norm_eq_abs] using h
private theorem watt_switch_lipschitz (φ χ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {l : ℝ} (hl : 0 < l) (hs : ∀ z, z < l → w z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ (a b γ δ : ℝ), |γ| ≤ R → |δ| ≤ R →
      wattUnitLipschitz (wattSwitchWeight φ χ w a b γ δ) M := by
  choose M hM hV using fun e : Bool × Bool => watt_chart_lipschitz e φ χ R hw hl hs
  obtain ⟨U,hU⟩ := (Set.finite_range M).bddAbove
  refine ⟨U,(hM (false,false)).trans (hU (Set.mem_range_self _)),?_⟩
  intro a b γ δ hγ hδ
  obtain ⟨e₁,r,hr,h₁⟩ := watt_chart_choice φ a
  obtain ⟨e₂,s,hs',h₂⟩ := watt_chart_choice χ b
  let e := (e₁,e₂)
  let p : WattSwitchParameters := (r,s,γ,δ)
  have hp : p ∈ wattChartBox R := ⟨hr,hs',abs_le.mp hγ,abs_le.mp hδ⟩
  have hEq (x y : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) (hy : y ∈ Set.Icc (1:ℝ) 2) :
      wattSwitchWeight φ χ w a b γ δ x y = wattChartWeight e φ χ w p x y := by
    let z := γ*x*y-δ
    change w z / (z : ℂ) * φ (a*x/z)*χ (b*y/z) =
      w z / (z : ℂ) * wattChart e₁ φ r x z * wattChart e₂ χ s y z
    by_cases hz : z = 0
    · simp only [hz,Complex.ofReal_zero,div_zero,zero_mul]
    · rw [h₁ x z (zero_lt_one.trans_le hx.1).ne' hz,h₂ y z (zero_lt_one.trans_le hy.1).ne' hz]
  have hU' : M e ≤ U := hU (Set.mem_range_self _)
  constructor
  · intro x hx x' hx' y hy
    rw [hEq x y hx hy,hEq x' y hx' hy]
    exact ((hV e p hp).1 x hx x' hx' y hy).trans (mul_le_mul_of_nonneg_right hU' (abs_nonneg _))
  · intro x hx y hy y' hy'
    rw [hEq x y hx hy,hEq x y' hx hy']
    exact ((hV e p hp).2 x hx y hy y' hy').trans (mul_le_mul_of_nonneg_right hU' (abs_nonneg _))
private theorem watt_normalized_quadrature_le (I J : ℕ) (A B : ℝ) {P N M : ℝ}
    (hP : 0 < P) (hN : 0 < N) (hM : 0 ≤ M)
    (hx : Set.Icc ((A+(0:ℕ))/P) ((A+(I:ℝ))/P) ⊆ Set.Icc (1:ℝ) 2)
    (hy : Set.Icc ((B+(0:ℕ))/N) ((B+(J:ℝ))/N) ⊆ Set.Icc (1:ℝ) 2)
    (f : ℝ → ℝ → ℂ) (hf : wattUnitLipschitz f M) :
    let F (x y : ℝ) := f ((A+x)/P) ((B+y)/N)
    ‖(∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, F i j) -
      ∫ x in (0:ℝ)..(I:ℝ), ∫ y in (0:ℝ)..(J:ℝ), F x y‖ ≤
      (I:ℝ)*(J:ℝ)*(M/P+M/N) := by
  intro F
  have hX (x : ℝ) (h : x ∈ Set.Icc 0 (I:ℝ)) : (A+x)/P ∈ Set.Icc (1:ℝ) 2 := by
    apply hx
    rw [Nat.cast_zero]
    exact ⟨div_le_div_of_nonneg_right (add_le_add le_rfl h.1) hP.le,
      div_le_div_of_nonneg_right (add_le_add le_rfl h.2) hP.le⟩
  have hY (y : ℝ) (h : y ∈ Set.Icc 0 (J:ℝ)) : (B+y)/N ∈ Set.Icc (1:ℝ) 2 := by
    apply hy
    rw [Nat.cast_zero]
    exact ⟨div_le_div_of_nonneg_right (add_le_add le_rfl h.1) hN.le,
      div_le_div_of_nonneg_right (add_le_add le_rfl h.2) hN.le⟩
  refine watt_rectangle_quadrature_le I J F (div_nonneg hM hP.le) (div_nonneg hM hN.le) ?_ ?_
  · intro x h x' h' y hy'
    refine (hf.1 _ (hX x h) _ (hX x' h') _ (hY y hy')).trans_eq ?_
    rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos hP]
    ring
  · intro x h y h' y' h''
    refine (hf.2 _ (hX x h) _ (hY y h') _ (hY y' h'')).trans_eq ?_
    rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos hN]
    ring
section
theorem watt_primitive_area_rectangle_le (hEst : ArithmeticInputs) (φ χ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {l : ℝ} (hl : 0 < l) (hs : ∀ z, z < l → w z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ (d : ℕ) [NeZero d] (t L₁ L₂ : ℤ), IsUnit (t : ZMod d) →
      ∀ (a b γ δ A B P N : ℝ) (I J : ℕ),
      |γ| ≤ R → |δ| ≤ R → 0 < A → 0 < B → 0 < P → 0 < N →
      (I : ℝ) ≤ 2*P → (J : ℝ) ≤ 2*N →
      Set.Icc ((A+(0:ℕ))/P) ((A+(I : ℝ))/P) ⊆ Set.Icc (1:ℝ) 2 →
      Set.Icc ((B+(0:ℕ))/N) ((B+(J : ℝ))/N) ⊆ Set.Icc (1:ℝ) 2 →
      let E := 2*(d.divisors.card : ℝ)
      let Z := 4*(d.divisors.card : ℝ)^2*Real.sqrt d*(1+Real.log d)*(3+2*Real.log d)
      let r := (d.totient : ℝ)/(d : ℝ)^2
      let F (x y : ℝ) := wattSwitchWeight φ χ w a b γ δ ((A+x)/P) ((B+y)/N)
      let k (i j : ℕ) : ℂ :=
        if ((L₁+i-1 : ℤ) : ZMod d)*((L₂+j-1 : ℤ) : ZMod d) = (t : ZMod d) then 1 else 0
      ‖(∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, k i j*F i j) -
        (r : ℂ)*(∫ x in (0:ℝ)..(I:ℝ), ∫ y in (0:ℝ)..(J:ℝ), F x y)‖ ≤
        (Z+E*((I:ℝ)+J)/(d:ℝ)+E^2/(d.totient:ℝ)+r*((I:ℝ)*J*(P⁻¹+N⁻¹)))*M := by
  obtain ⟨M₁,hM₁,hW⟩ := (watt_switched_smooth_rectangle_le (hEst := hEst)) φ χ R hw hl hs
  obtain ⟨M₂,hM₂,hL⟩ := watt_switch_lipschitz φ χ R hw hl hs
  let M := max M₁ M₂
  refine ⟨M,hM₁.trans (le_max_left _ _),?_⟩
  intro d hd t L₁ L₂ ht a b γ δ A B P N I J hγ hδ hA hB hP hN hI hJ hx hy E Z r F k
  have hLog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos d)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  let U := Z+E*((I:ℝ)+J)/(d:ℝ)+E^2/(d.totient:ℝ)
  let V := (I:ℝ)*J*(P⁻¹+N⁻¹)
  let S := ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, F i j
  let T := ∫ x in (0:ℝ)..(I:ℝ), ∫ y in (0:ℝ)..(J:ℝ), F x y
  let W := ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, k i j*F i j
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hfirst : ‖W-(r : ℂ)*S‖ ≤ U*M₁ := by
    have he : W-(r : ℂ)*S = ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, (k i j-(r:ℂ))*F i j := by
      simp only [W,S,sub_mul,sum_sub_distrib,mul_sum]
    rw [he]
    exact hW d t L₁ L₂ ht a b γ δ A B P N I J hγ hδ hA hB hP hN hI hJ hx hy
  have hsecond : ‖S-T‖ ≤ V*M₂ := by
    refine (watt_normalized_quadrature_le I J A B hP hN hM₂ hx hy _
      (hL a b γ δ hγ hδ)).trans_eq ?_
    dsimp only [V]
    ring
  change ‖W-(r : ℂ)*T‖ ≤ (U+r*V)*M
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((r:ℂ)*S) _).trans ?_
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,add_mul,mul_assoc r V M]
  exact add_le_add (hfirst.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hU))
    (mul_le_mul_of_nonneg_left (hsecond.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hV)) hr)
end
end
end H1Head.Pascadi
end
/- H1FrontWattProductArea -/
section
open Finset MeasureTheory Real
open scoped Interval SchwartzMap ContDiff
namespace H1Head.Pascadi
noncomputable section
section
theorem watt_product_weighted_rectangle_le (hEst : ArithmeticInputs) {P D : ℕ} (hP : 0 < P) {σ : ℤ}
    (hσ : IsUnit (σ : ZMod (P/(D.gcd P)))) (A B I J : ℕ) (W : ℕ → ℕ → ℂ) :
    ‖∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J,
      (wattProductKernel P D σ (A+i) (B+j) - ((wattPeriodDensity P D / P:ℝ):ℂ))*W i j‖ ≤
      wattProductError P D I J * wattAbelVariation 0 I 0 J W := by
  have hr := Nat.div_pos (Nat.le_of_dvd hP (Nat.gcd_dvd_right D P)) (Nat.gcd_pos_of_pos_right D hP)
  apply watt_abel_rectangle_norm_le (Nat.zero_le _) (Nat.zero_le _)
    (fun i j => wattProductKernel P D σ (A+i) (B+j) - ((wattPeriodDensity P D / P:ℝ):ℂ)) W
    (mul_nonneg (sq_nonneg _) (watt_step_error_nonneg hr _ _))
  exact fun i hi j hj => ((watt_product_rectangle_le (hEst := hEst)) hP hσ A B i j).trans
    (watt_product_error_mono P D (mem_Icc.mp hi).2 (mem_Icc.mp hj).2)
end
private theorem watt_product_density_sq {P : ℕ} (hP : 0 < P) (D : ℕ) :
    |wattPeriodDensity P D/P| ≤ ((D.gcd P).divisors.card:ℝ)^2/(P/(D.gcd P):ℕ) := by
  let g := D.gcd P
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hP
  have hr := Nat.div_pos (Nat.le_of_dvd hP (Nat.gcd_dvd_right D P)) hg
  have he : wattPeriodDensity P D = wattPeriodDensity P g := by
    unfold wattPeriodDensity
    rw [watt_product_period_count hP,watt_product_period_count hP]
    congr 2
    apply sum_congr rfl
    intro u hu
    have h : u ∣ g ↔ u ∣ D := by rw [Nat.dvd_gcd_iff]; simp [(Nat.mem_divisors.mp hu).1]
    simp only [h]
  have ht : (1:ℝ) ≤ g.divisors.card := by
    exact_mod_cast show 0 < g.divisors.card from
      card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hg.ne'⟩⟩
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg P : (0:ℝ) ≤ P),he]
  have hb : |wattPeriodDensity P g| ≤ (g.divisors.card:ℝ)^2 := by
    rw [pow_two]
    exact (watt_period_density_le hP hg).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ht)
  exact (div_le_div_of_nonneg_right hb (Nat.cast_nonneg P)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr (Nat.div_le_self _ _)))
private theorem watt_step_error_lower {r : ℕ} (hr : 0 < r) (I J : ℕ) :
    8 + 2*((I:ℝ)+J)/(r:ℝ) ≤ wattStepError r I J := by
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht : (1:ℝ) ≤ r.divisors.card := by
    exact_mod_cast show 0 < r.divisors.card from
      card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hr.ne'⟩⟩
  have hl : 0 ≤ log (r:ℝ) := log_nonneg hr₁
  have hs : 1 ≤ sqrt (r:ℝ) := by simpa using Real.sqrt_le_sqrt hr₁
  unfold wattStepError
  dsimp only
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by positivity)) (by positivity)
  · calc
      (8:ℝ) ≤ 4*1^2*1*(1+0)*(3+2*0) := by norm_num
      _ ≤ _ := by gcongr
  · have ht' : (2:ℝ) ≤ 2*(r.divisors.card:ℝ) := le_mul_of_one_le_right (by norm_num) ht
    gcongr
private theorem watt_area_budget {P : ℕ} (hP : 0 < P) (D I J : ℕ)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hI : (I:ℝ) ≤ 2*X) (hJ : (J:ℝ) ≤ 2*Y) :
    |wattPeriodDensity P D / P| * (16 + 2*((I:ℝ)+J) + (I:ℝ)*J*(X⁻¹+Y⁻¹)) ≤
      2*wattProductError P D I J := by
  let g := D.gcd P
  let r := P/g
  let T := (g.divisors.card:ℝ)^2
  let S := (I:ℝ)+J
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hP (Nat.gcd_dvd_right D P))
    (Nat.gcd_pos_of_pos_right D hP)
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hT : 0 ≤ T := sq_nonneg _
  have hi : (I:ℝ)*X⁻¹ ≤ 2 := by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hX).mpr hI
  have hj : (J:ℝ)*Y⁻¹ ≤ 2 := by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hY).mpr hJ
  have hi' := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  have hj' := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg I : (0:ℝ) ≤ I)
  calc
    _ ≤ T/(r:ℝ)*(16+4*S) := by
      refine mul_le_mul (watt_product_density_sq hP D) ?_ (by positivity) (by positivity)
      unfold S
      linarith only [hi',hj']
    _ = T*(16/(r:ℝ)+4*S/r) := by ring
    _ ≤ T*(2*(8+2*S/(r:ℝ))) := by
      rw [show 2*(8+2*S/(r:ℝ)) = 16+4*S/r by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add (div_le_self (by norm_num) hr₁) le_rfl) hT
    _ ≤ T*(2*wattStepError r I J) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (watt_step_error_lower hr I J)
        (by norm_num)) hT
    _ = _ := by unfold wattProductError; rw [mul_left_comm]
section
theorem watt_product_area_rectangle_le (hEst : ArithmeticInputs) (φ χ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {l : ℝ} (hl : 0 < l) (hs : ∀ z, z < l → w z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ (P D : ℕ) (σ : ℤ), 0 < P → IsUnit (σ : ZMod (P/(D.gcd P))) →
      ∀ (a b γ δ X Y : ℝ) (A B I J : ℕ),
      |γ| ≤ R → |δ| ≤ R → 0 < A → 0 < B → 0 < X → 0 < Y →
      (I : ℝ) ≤ 2*X → (J : ℝ) ≤ 2*Y →
      Set.Icc (((A:ℝ)+(0:ℕ))/X) (((A:ℝ)+(I : ℝ))/X) ⊆ Set.Icc (1:ℝ) 2 →
      Set.Icc (((B:ℝ)+(0:ℕ))/Y) (((B:ℝ)+(J : ℝ))/Y) ⊆ Set.Icc (1:ℝ) 2 →
      let F (x y : ℝ) := wattSwitchWeight φ χ w a b γ δ (((A:ℝ)+x)/X) (((B:ℝ)+y)/Y)
      ‖(∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, wattProductKernel P D σ (A+i) (B+j)*F i j) -
        ((wattPeriodDensity P D / P : ℝ):ℂ)*(∫ x in (0:ℝ)..(I:ℝ), ∫ y in (0:ℝ)..(J:ℝ), F x y)‖ ≤
        wattProductError P D I J * M := by
  obtain ⟨V,hV,hvar⟩ := watt_switched_variation_le φ χ R hw hl hs
  obtain ⟨Q,hQ,hquad⟩ := (watt_primitive_area_rectangle_le (hEst := hEst)) φ χ R hw hl hs
  refine ⟨V+2*Q,by positivity,?_⟩
  intro P D σ hP hσ a b γ δ X Y A B I J hγ hδ hA hB hX hY hI hJ hx hy F
  let ρ := wattPeriodDensity P D / P
  let E := wattProductError P D I J
  let S := ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, F i j
  let T := ∫ x in (0:ℝ)..(I:ℝ), ∫ y in (0:ℝ)..(J:ℝ), F x y
  let W := ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J, wattProductKernel P D σ (A+i) (B+j)*F i j
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hE : 0 ≤ E :=
    mul_nonneg (sq_nonneg _) (watt_step_error_nonneg
      (Nat.div_pos (Nat.le_of_dvd hP (Nat.gcd_dvd_right D P)) (Nat.gcd_pos_of_pos_right D hP)) I J)
  have hW : ‖W-(ρ:ℂ)*S‖ ≤ E*V := by
    have he : W-(ρ:ℂ)*S = ∑ i ∈ Ioc 0 I, ∑ j ∈ Ioc 0 J,
        (wattProductKernel P D σ (A+i) (B+j) - (ρ:ℂ))*F i j := by
      simp only [W,S,sub_mul,sum_sub_distrib,mul_sum]
    rw [he]
    exact ((watt_product_weighted_rectangle_le (hEst := hEst)) hP hσ A B I J (fun i j => F i j)).trans
      (mul_le_mul_of_nonneg_left (hvar a b γ δ A B X Y I J hγ hδ hA' hB' hX hY hI hJ hx hy) hE)
  have hST : ‖S-T‖ ≤ (16 + 2*((I:ℝ)+J) + (I:ℝ)*J*(X⁻¹+Y⁻¹))*Q := by
    have h := hquad 1 1 1 1 (by simp) a b γ δ A B X Y I J hγ hδ hA' hB' hX hY hI hJ hx hy
    have he (i j : ℕ) : ((1+i-1 : ℤ):ZMod 1)*((1+j-1 : ℤ):ZMod 1) = ((1:ℤ):ZMod 1) :=
      Subsingleton.elim _ _
    simp only [he,if_true,one_mul] at h
    norm_num [Nat.divisors_one] at h
    unfold S T F
    refine h.trans_eq ?_
    ring
  change ‖W-(ρ:ℂ)*T‖ ≤ E*(V+2*Q)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((ρ:ℂ)*S) _).trans ?_
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_add]
  refine add_le_add hW ((mul_le_mul_of_nonneg_left hST (abs_nonneg ρ)).trans ?_)
  rw [← mul_assoc,← mul_assoc,mul_comm E 2]
  exact mul_le_mul_of_nonneg_right (watt_area_budget hP D I J hX hY hI hJ) hQ
end
end
end H1Head.Pascadi
end

open Finset MeasureTheory Real
open scoped Interval SchwartzMap ContDiff
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro hW f g R w l hw hl hs
  let hEst : ArithmeticInputs := ⟨hW⟩
  obtain ⟨M,hM,hbound⟩ := (H1Head.Pascadi.watt_product_area_rectangle_le (hEst := hEst)) f g R hw hl
    (fun z hz => hs z hz)
  refine ⟨M,hM,?_⟩
  intro P D A B Z J σ a b γ δ X Y d r hP hσ hγ hδ hA hB hX hY hI hJ hc hd
  have h := hbound P D σ hP hσ a b γ δ X Y A B Z J hγ hδ hA hB hX hY hI hJ
    (by simpa only [Nat.cast_zero,add_zero] using hc)
    (by simpa only [Nat.cast_zero,add_zero] using hd)
  simpa only [H1Head.Pascadi.wattSwitchWeight,H1Head.Pascadi.wattProductKernel,
    H1Head.Pascadi.wattPeriodDensity,H1Head.Pascadi.wattProductError,H1Head.Pascadi.wattStepError,
    Nat.cast_add,Int.cast_natCast] using h

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
