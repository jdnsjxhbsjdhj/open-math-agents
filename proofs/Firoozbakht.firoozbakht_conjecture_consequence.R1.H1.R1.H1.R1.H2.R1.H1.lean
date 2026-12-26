import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1.H1`:
`∀ t : ℝ, 0 ≤ t → t ≤ 2200000 → Chebyshev.psi t ≤ (102 / 100 : ℝ) * t + 5`.

Structure:
1. Fast 6-digit integer log upper bound `logHi6` (no bignum exponentiation).
2. Small range `0 ≤ t ≤ 20000`: direct kernel-checked upper sum on `vonMangoldt` via 4 chunks of 5000.
3. Upper range `20000 ≤ t ≤ 2228224`: 17-segment bitset sieve + SWAR popcount (`W=64` on seg 0,
   `W=512` on segs 1..16) proving `Chebyshev.theta t ≤ (101 / 100 : ℝ) * t` on `[20000, 2228224]`.
4. Combination via Mathlib's Costa-Pereira inequality `Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H1

open Real Finset ArithmeticFunction Chebyshev

/- == Part 0: Fast 6-Digit Certified Log Upper Bound == -/

private def logHi6 (n : ℕ) : ℕ :=
  let e := n.log2
  let p2 := 1 <<< e
  if 2 * n ≤ 3 * p2 then
    let q := (1000000 * (n - p2)) / (n + p2) + 1
    let q2 := (q * q) / 1000000 + 1
    let q3 := (q2 * q) / 1000000 + 1
    e * 693148 + 2 * q + q3
  else
    let p2n := 2 * p2
    let q := (1000000 * (p2n - n)) / (p2n + n)
    (e + 1) * 693148 - 2 * q

private lemma le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add hb (a := a)
    linarith
  have hr : (a : ℝ) < ((a / b + 1 : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hlt
  have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact ((div_lt_iff₀ hbp).mpr hr).le

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hle : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hr : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
  have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact (le_div_iff₀ hbp).mpr hr

private lemma log_ratio_le3 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 5) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3 := by
  let g : ℝ → ℝ := fun u => 2 * u + u ^ 3 - (Real.log (1 + u) - Real.log (1 - u))
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    dsimp [g]
    fun_prop (disch := assumption)
  have hderiv_at : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt g ((2 + 3 * u ^ 2) - ((1 + u)⁻¹ + (1 - u)⁻¹)) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id' u).const_add 1)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu2).comp u
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring))
    have hdp : HasDerivAt (fun x : ℝ => 2 * x + x ^ 3) (2 + 3 * u ^ 2) u := by
      have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
        simpa using hasDerivAt_pow 3 u
      exact h1.fun_add h3
    exact (hdp.fun_sub (hd1.fun_sub hd2)).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := by
    intro u hu; rw [interior_Icc] at hu
    exact (hderiv_at u hu).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ u ∈ interior (Set.Icc 0 t), 0 ≤ deriv g u := by
    intro u hu; rw [interior_Icc] at hu; rw [(hderiv_at u hu).deriv]
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hp2 : 0 < 1 - u := by linarith [hu.2]
    have hu5 : u ≤ 1 / 5 := (le_of_lt hu.2).trans ht1
    have hsq : 3 * u ^ 2 ≤ 1 := by nlinarith [hu.1]
    have heq : (2 + 3 * u ^ 2) - ((1 + u)⁻¹ + (1 - u)⁻¹) =
        u ^ 2 * (1 - 3 * u ^ 2) / ((1 + u) * (1 - u)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    rw [heq]
    exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (mul_nonneg hp1.le hp2.le)
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hderiv_nn
  have hle : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  rw [hg0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [g] at hle
  linarith

private lemma two_mul_le_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    dsimp [g]
    fun_prop (disch := assumption)
  have hderiv_at : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt g ((1 + u)⁻¹ + (1 - u)⁻¹ - 2) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id' u).const_add 1)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu2).comp u
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring))
    have hd3 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    exact ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := by
    intro u hu; rw [interior_Icc] at hu
    exact (hderiv_at u hu).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ u ∈ interior (Set.Icc 0 t), 0 ≤ deriv g u := by
    intro u hu; rw [interior_Icc] at hu; rw [(hderiv_at u hu).deriv]
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hp2 : 0 < 1 - u := by linarith [hu.2]
    have heq : (1 + u)⁻¹ + (1 - u)⁻¹ - 2 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    rw [heq]; positivity
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hderiv_nn
  have hle : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  rw [hg0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [g] at hle
  linarith

private lemma le_logHi6 {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (logHi6 n : ℝ) / 1000000 := by
  unfold logHi6
  set e := n.log2
  set p2 := 1 <<< e
  have hp2_nat : p2 = 2 ^ e := by simp [p2, Nat.shiftLeft_eq]
  have hp2_le : p2 ≤ n := by rw [hp2_nat]; exact Nat.log2_self_le (by omega)
  have hn_lt : n < 2 * p2 := by
    rw [hp2_nat, ← Nat.pow_succ']
    exact Nat.lt_log2_self
  have hp2_pos : 0 < p2 := by rw [hp2_nat]; exact Nat.two_pow_pos e
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp2_r : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr hp2_pos
  have hp2_eq : (p2 : ℝ) = (2 : ℝ) ^ e := by rw [hp2_nat]; push_cast; rfl
  have hlog2 : Real.log 2 ≤ (693148 / 1000000 : ℝ) :=
    le_of_lt (Real.log_two_lt_d9.trans (by norm_num : (0.6931471808 : ℝ) < 693148 / 1000000))
  dsimp only
  split_ifs with hcase
  · set q := (1000000 * (n - p2)) / (n + p2) + 1
    set q2 := (q * q) / 1000000 + 1
    set q3 := (q2 * q) / 1000000 + 1
    set t : ℝ := ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))
    have hnp_r : (0 : ℝ) < (n : ℝ) + (p2 : ℝ) := by linarith
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp2_le)) hnp_r.le
    have ht5 : t ≤ 1 / 5 := by
      have hcaseR : (2 : ℝ) * (n : ℝ) ≤ 3 * (p2 : ℝ) := by exact_mod_cast hcase
      dsimp [t]
      rw [div_le_div_iff₀ hnp_r (by norm_num)]
      linarith
    have hratio : (1 + t) / (1 - t) = (n : ℝ) / (p2 : ℝ) := by
      dsimp [t]
      have hu : 1 + ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (n : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      have hd : 1 - ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (p2 : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      rw [hu, hd]; field_simp [hnp_r.ne', hp2_r.ne']
    have hlog_sub : Real.log ((1 + t) / (1 - t)) = Real.log (n : ℝ) - (e : ℝ) * Real.log 2 := by
      rw [hratio, Real.log_div hn_r.ne' hp2_r.ne', hp2_eq, Real.log_pow]
    have hle3 := log_ratio_le3 ht0 ht5
    rw [hlog_sub] at hle3
    have hq_ge : t ≤ (q : ℝ) / 1000000 := by
      have hdiv := le_nat_div_add_one (1000000 * (n - p2)) (n + p2) (by omega)
      have hsub : ((n - p2 : ℕ) : ℝ) = (n : ℝ) - (p2 : ℝ) := Nat.cast_sub hp2_le
      push_cast [hsub] at hdiv
      dsimp [t, q]
      have : (1000000 : ℝ) * ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) =
          1000000 * (((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))) := by ring
      rw [this] at hdiv
      push_cast
      linarith
    have hq2_ge : t ^ 2 ≤ (q2 : ℝ) / 1000000 := by
      have hdiv := le_nat_div_add_one (q * q) 1000000 (by decide)
      push_cast at hdiv
      have hsq : t ^ 2 ≤ ((q : ℝ) / 1000000) ^ 2 := pow_le_pow_left₀ ht0 hq_ge 2
      dsimp [q2]
      push_cast
      nlinarith
    have hq3_ge : t ^ 3 ≤ (q3 : ℝ) / 1000000 := by
      have hdiv := le_nat_div_add_one (q2 * q) 1000000 (by decide)
      push_cast at hdiv
      have hmul : t ^ 3 ≤ ((q2 : ℝ) / 1000000) * ((q : ℝ) / 1000000) := by
        calc
          t ^ 3 = t ^ 2 * t := by ring
          _ ≤ ((q2 : ℝ) / 1000000) * ((q : ℝ) / 1000000) :=
            mul_le_mul hq2_ge hq_ge ht0 (by positivity)
      dsimp [q3]
      push_cast
      linarith
    have he_mul : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (693148 / 1000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
    push_cast
    linarith
  · set p2n := 2 * p2
    set q := (1000000 * (p2n - n)) / (p2n + n)
    set t : ℝ := ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ))
    have hp2n_r : (0 : ℝ) < (p2n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnp_r : (0 : ℝ) < (p2n : ℝ) + (n : ℝ) := by linarith
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn_lt.le)) hnp_r.le
    have ht1 : t < 1 := by
      dsimp [t]; rw [div_lt_one hnp_r]; linarith
    have hratio : (1 + t) / (1 - t) = (p2n : ℝ) / (n : ℝ) := by
      dsimp [t]
      have hu : 1 + ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ)) = 2 * (p2n : ℝ) / ((p2n : ℝ) + (n : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      have hd : 1 - ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ)) = 2 * (n : ℝ) / ((p2n : ℝ) + (n : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      rw [hu, hd]; field_simp [hnp_r.ne', hn_r.ne']
    have hlog_sub : Real.log ((1 + t) / (1 - t)) = ((e + 1 : ℕ) : ℝ) * Real.log 2 - Real.log (n : ℝ) := by
      rw [hratio, Real.log_div hp2n_r.ne' hn_r.ne']
      have hp2n_eq : (p2n : ℝ) = (2 : ℝ) ^ (e + 1) := by
        dsimp [p2n]; rw [Nat.cast_mul, Nat.cast_ofNat, hp2_eq, pow_succ]; ring
      rw [hp2n_eq, Real.log_pow]
    have hge2 := two_mul_le_log_ratio ht0 ht1
    rw [hlog_sub] at hge2
    have hq_le : (q : ℝ) / 1000000 ≤ t := by
      have hdiv := nat_div_le_real (1000000 * (p2n - n)) (p2n + n) (by omega)
      have hsub : ((p2n - n : ℕ) : ℝ) = (p2n : ℝ) - (n : ℝ) := Nat.cast_sub hn_lt.le
      push_cast [hsub] at hdiv
      dsimp [t, q]
      have : (1000000 : ℝ) * ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ)) =
          1000000 * (((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ))) := by ring
      rw [this] at hdiv
      linarith
    have he_mul : ((e + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((e + 1 : ℕ) : ℝ) * (693148 / 1000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    have hsub_cast : (((e + 1) * 693148 : ℕ) : ℝ) - ((2 * q : ℕ) : ℝ) ≤
        ((((e + 1) * 693148 - 2 * q : ℕ) : ℝ)) := by
      by_cases hle : 2 * q ≤ (e + 1) * 693148
      · rw [Nat.cast_sub hle]
      · have h0 : (e + 1) * 693148 - 2 * q = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0, Nat.cast_zero]
        have : (((e + 1) * 693148 : ℕ) : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast le_of_not_ge hle
        linarith
    push_cast at hge2 he_mul hsub_cast ⊢
    linarith

/- == Part 1: Small Range [0, 20000] for Chebyshev.psi == -/

private def isPowOf (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 1 => true
  | fuel + 1, m => if m % p == 0 then isPowOf p fuel (m / p) else false

private def wHi6 (n : ℕ) : ℕ :=
  if 2 ≤ n ∧ isPowOf n.minFac 15 n then logHi6 n.minFac else 0

private def checkSmall : ℕ → ℕ → ℕ → Option ℕ
  | _, 0, shi => some shi
  | k, count + 1, shi =>
    let shi' := shi + wHi6 k
    if shi' ≤ 10000 * (102 * k + 500) then
      checkSmall (k + 1) count shi'
    else none

private lemma isPowOf_pow {p fuel k : ℕ} (hp : 2 ≤ p) (hk : k < fuel) :
    isPowOf p fuel (p ^ k) = true := by
  induction k generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => simp [isPowOf]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hge2 : 2 ≤ p ^ (k + 1) := by
        calc
          2 ≤ p := hp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, p ^ (k + 1) = m + 2 := ⟨p ^ (k + 1) - 2, by omega⟩
      rw [hm]
      simp only [isPowOf]
      have hmod : (m + 2) % p = 0 := by
        rw [← hm, pow_succ]
        exact Nat.mul_mod_left _ _
      have hdiv : (m + 2) / p = p ^ k := by
        rw [← hm, pow_succ]
        exact Nat.mul_div_cancel _ (by omega)
      simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv]
      exact ih (by omega)

private lemma vonMangoldt_le_wHi6 {n : ℕ} (hn : n ≤ 20000) :
    Λ n ≤ (wHi6 n : ℝ) / 1000000 := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases hpp : IsPrimePow n
  · rw [if_pos hpp]
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk_pos, hpk⟩ := hpp
    have hp2 : 2 ≤ p := hp.two_le
    have hn2 : 2 ≤ n := by
      rw [← hpk]
      calc
        2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk_pos
    have hmin : n.minFac = p := by
      rw [← hpk]
      have hne1 : p ^ k ≠ 1 := by omega
      have hpm : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hdvd : (p ^ k).minFac ∣ p := hpm.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hpm.ne_one
    have hk15 : k < 15 := by
      by_contra hge
      push Not at hge
      have hpow : 2 ^ 15 ≤ p ^ k := by
        calc
          2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
          _ ≤ p ^ k := Nat.pow_le_pow_left hp2 k
      rw [hpk] at hpow
      norm_num at hpow
      omega
    have hcond : 2 ≤ n ∧ isPowOf n.minFac 15 n = true := by
      refine ⟨hn2, ?_⟩
      rw [hmin, ← hpk]
      exact isPowOf_pow hp2 hk15
    have hwhi : wHi6 n = logHi6 p := by
      dsimp [wHi6]
      rw [if_pos hcond, hmin]
    rw [hmin, hwhi]
    exact le_logHi6 (by omega)
  · rw [if_neg hpp]
    positivity

private lemma checkSmall_sound :
    ∀ (count k shi out : ℕ),
      k + count ≤ 20001 →
      shi = ∑ j ∈ Finset.range k, wHi6 j →
      checkSmall k count shi = some out →
      out = ∑ j ∈ Finset.range (k + count), wHi6 j ∧
      ∀ n, k ≤ n → n < k + count →
        psi (n : ℝ) ≤ (102 / 100 : ℝ) * (n : ℝ) + 5 := by
  intro count
  induction count with
  | zero =>
    intro k shi out _ hshi hres
    simp only [checkSmall, Option.some.injEq] at hres
    subst hres
    exact ⟨by simpa using hshi, fun n h1 h2 => by omega⟩
  | succ count ih =>
    intro k shi out hbound hshi hres
    unfold checkSmall at hres
    dsimp only at hres
    by_cases hchk : shi + wHi6 k ≤ 10000 * (102 * k + 500)
    · rw [if_pos hchk] at hres
      have hshi' : shi + wHi6 k = ∑ j ∈ Finset.range (k + 1), wHi6 j := by
        rw [Finset.sum_range_succ, ← hshi]
      have hnext := ih (k + 1) (shi + wHi6 k) out (by omega) hshi' hres
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext.1, ?_⟩
      intro n hkn hnlt
      by_cases hnk : n = k
      · subst hnk
        have hpsi : psi (n : ℝ) ≤ ((shi + wHi6 n : ℕ) : ℝ) / 1000000 := by
          rw [Chebyshev.psi, Nat.floor_natCast, hshi', Nat.cast_sum, Finset.sum_div]
          calc
            ∑ j ∈ Finset.Ioc 0 n, Λ j ≤ ∑ j ∈ Finset.Ioc 0 n, (wHi6 j : ℝ) / 1000000 := by
              apply Finset.sum_le_sum
              intro j hj
              simp only [Finset.mem_Ioc] at hj
              exact vonMangoldt_le_wHi6 (by omega)
            _ ≤ ∑ j ∈ Finset.range (n + 1), (wHi6 j : ℝ) / 1000000 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro j hj
                simp only [Finset.mem_Ioc, Finset.mem_range] at hj ⊢
                omega
              · intro j _ _
                positivity
        have hchkR : ((shi + wHi6 n : ℕ) : ℝ) ≤ (10000 : ℝ) * ((102 : ℝ) * (n : ℝ) + 500) := by
          exact_mod_cast hchk
        linarith
      · exact hnext.2 n (by omega) (by omega)
    · rw [if_neg hchk] at hres
      simp at hres

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def small_0 : PLift (checkSmall 0 5001 0 = some 4998337462) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def small_1 : PLift (checkSmall 5001 5000 4998337462 = some 10014075187) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def small_2 : PLift (checkSmall 10001 5000 10014075187 = some 14992258636) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def small_3 : PLift (checkSmall 15001 5000 14992258636 = some 19977740845) := ⟨by decide +kernel⟩

private lemma psi_le_small {t : ℝ} (ht0 : 0 ≤ t) (ht20k : t ≤ 20000) :
    psi t ≤ (102 / 100 : ℝ) * t + 5 := by
  have h0 := checkSmall_sound 5001 0 0 4998337462 (by decide) (by simp) small_0.down
  have h1 := checkSmall_sound 5000 5001 4998337462 10014075187 (by decide) h0.1 small_1.down
  have h2 := checkSmall_sound 5000 10001 10014075187 14992258636 (by decide) h1.1 small_2.down
  have h3 := checkSmall_sound 5000 15001 14992258636 19977740845 (by decide) h2.1 small_3.down
  set n := ⌊t⌋₊
  have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hn_le : n ≤ 20000 := by
    have : (n : ℝ) ≤ (20000 : ℕ) := hn_le_t.trans (by norm_num [ht20k])
    exact_mod_cast this
  have hpsi_n : psi (n : ℝ) ≤ (102 / 100 : ℝ) * (n : ℝ) + 5 := by
    by_cases c0 : n < 5001
    · exact h0.2 n (by omega) c0
    · by_cases c1 : n < 10001
      · exact h1.2 n (by omega) c1
      · by_cases c2 : n < 15001
        · exact h2.2 n (by omega) c2
        · exact h3.2 n (by omega) (by omega)
  have heq : psi t = psi (n : ℝ) := Chebyshev.psi_eq_psi_coe_floor t
  rw [heq]
  linarith

/- == Part 2: Bitset Sieve Upper Bound for Chebyshev.theta on [20000, 2228224] == -/

private abbrev Bit (word i : ℕ) := word.testBit i = true

private lemma or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]

private lemma shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i - s) := by
  simp [Bit]

private def rep2 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    let x := rep2 p d
    x ||| (x <<< (p <<< d))

private lemma rep2_bit_only (p d i : ℕ) (h : Bit (rep2 p d) i) :
    ∃ j < 2 ^ d, i = p * j := by
  induction d generalizing i with
  | zero =>
    simp only [rep2, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero] at h ⊢
    exact ⟨0, by omega, by omega⟩
  | succ d ih =>
    rw [rep2, or_bit, shift_bit, Nat.shiftLeft_eq] at h
    rcases h with h1 | ⟨hle, h2⟩
    · rcases ih i h1 with ⟨j, hj, rfl⟩
      exact ⟨j, by rw [Nat.pow_succ]; omega, rfl⟩
    · rcases ih (i - p * 2 ^ d) h2 with ⟨j, hj, hq⟩
      refine ⟨2 ^ d + j, by rw [Nat.pow_succ]; omega, ?_⟩
      rw [Nat.mul_add]; omega

private def markOne (d width p start mask : ℕ) : ℕ :=
  let i0 := p * p / 2
  let s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  if s < width then mask ||| (rep2 p d <<< s) else mask

private lemma markOne_only_comp {d width p start mask i : ℕ}
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (h : Bit (markOne d width p start mask) i) :
    Bit mask i ∨ ¬ (2 * (start + i) + 1).Prime := by
  unfold markOne at h
  set i0 := p * p / 2
  set s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  change Bit (if s < width then mask ||| (rep2 p d <<< s) else mask) i at h
  split_ifs at h with hs
  · rw [or_bit] at h
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [shift_bit] at h
      rcases h with ⟨hle, hrep⟩
      rcases rep2_bit_only p d (i - s) hrep with ⟨k, _, hik⟩
      have hi_eq : i = s + p * k := by omega
      have hline : ∃ j : ℕ, start + i = i0 + p * j := by
        by_cases hst : start ≤ i0
        · refine ⟨k, ?_⟩
          have hs_eq : s = i0 - start := if_pos hst
          omega
        · have hs_eq : s = (p - (start - i0) % p) % p := if_neg hst
          set r := (start - i0) % p
          set q := (start - i0) / p
          have hdm : p * q + r = start - i0 := Nat.div_add_mod (start - i0) p
          have hrlt : r < p := Nat.mod_lt _ (by omega)
          by_cases hr0 : r = 0
          · have hs0 : s = 0 := by rw [hs_eq, hr0, Nat.sub_zero, Nat.mod_self]
            refine ⟨q + k, ?_⟩
            rw [Nat.mul_add]; omega
          · have hsr : s = p - r := by rw [hs_eq]; exact Nat.mod_eq_of_lt (by omega)
            refine ⟨q + 1 + k, ?_⟩
            have hmul : p * (q + 1 + k) = p * q + p + p * k := by ring
            omega
      rcases hline with ⟨j, hj⟩
      have hsqodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
      have hfact : 2 * (start + i) + 1 = p * (p + 2 * j) := by
        have h2i0 : 2 * i0 + 1 = p * p := by dsimp [i0]; omega
        calc 2 * (start + i) + 1 = 2 * (i0 + p * j) + 1 := by rw [hj]
          _ = (2 * i0 + 1) + 2 * (p * j) := by ring
          _ = p * p + 2 * (p * j) := by rw [h2i0]
          _ = p * (p + 2 * j) := by ring
      rw [hfact]
      exact Nat.not_prime_mul (by omega) (by omega)
  · exact Or.inl h

private def markBucket (d width : ℕ) (ps : List ℕ) (start mask : ℕ) : ℕ :=
  ps.foldl (fun m p => markOne d width p start m) mask

private lemma markBucket_only_comp (d width : ℕ) (ps : List ℕ) (start mask i : ℕ)
    (hps : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1)
    (h : Bit (markBucket d width ps start mask) i) :
    Bit mask i ∨ ¬ (2 * (start + i) + 1).Prime := by
  induction ps generalizing mask with
  | nil => exact Or.inl h
  | cons q qs ih =>
    rcases ih _ (fun p hp => hps p (List.mem_cons_of_mem _ hp)) h with h1 | h2
    · exact markOne_only_comp (hps q List.mem_cons_self).1 (hps q List.mem_cons_self).2 h1
    · exact Or.inr h2

private def sieveBuckets (width : ℕ) (bks : List (ℕ × List ℕ)) (start : ℕ) : ℕ :=
  bks.foldl (fun mask bk => markBucket bk.1 width bk.2 start mask) (if start = 0 then 1 else 0)

private lemma marked_not_primeSeg {bks : List (ℕ × List ℕ)} {width start i : ℕ}
    (hbks : ∀ bk ∈ bks, ∀ p ∈ bk.2, 3 ≤ p ∧ p % 2 = 1)
    (hx : (sieveBuckets width bks start).testBit i = true) :
    ¬ (2 * (start + i) + 1).Prime := by
  unfold sieveBuckets at hx
  have hstep : ∀ (bs : List (ℕ × List ℕ)) (mask : ℕ),
      (∀ bk ∈ bs, ∀ p ∈ bk.2, 3 ≤ p ∧ p % 2 = 1) →
      Bit (bs.foldl (fun m bk => markBucket bk.1 width bk.2 start m) mask) i →
      Bit mask i ∨ ¬ (2 * (start + i) + 1).Prime := by
    intro bs
    induction bs with
    | nil => intro mask _ hm; exact Or.inl hm
    | cons bk rest ih =>
      intro mask hok hm
      rcases ih _ (fun b hb => hok b (List.mem_cons_of_mem _ hb)) hm with h1 | h2
      · exact markBucket_only_comp bk.1 width bk.2 start mask i (hok bk List.mem_cons_self) h1
      · exact Or.inr h2
  rcases hstep bks _ hbks hx with h0 | hcomp
  · split_ifs at h0 with hst
    · subst hst
      simp only [Bit, Nat.testBit_one_eq_true_iff_self_eq_zero] at h0
      subst h0
      norm_num
    · simp [Bit] at h0
  · exact hcomp

/- == SWAR Parallel Popcount == -/

private def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private lemma pop_divide (left right word : ℕ) :
    population (left + right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private lemma pop_card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1 : ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

private lemma pop_le_width (width word : ℕ) : population width word ≤ width := by
  rw [pop_card_eq]
  exact (Finset.card_filter_le _ _).trans (by simp)

private def lane (w x j : ℕ) : ℕ := (x >>> (j * w)) % (1 <<< w)

private def makeMask (w : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w) - 1
  | k + 1 =>
    let m := makeMask w k
    m ||| (m <<< (w <<< (k + 1)))

private lemma or_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n := by
  have heq : (a ||| b) % 2 ^ n = a ||| b := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_lor]
    by_cases hi : i < n
    · simp [hi]
    · have ha' : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hb' : b.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, ha', hb']
  rw [← heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

private lemma makeMask_lt (w k : ℕ) : makeMask w k < 2 ^ (w * 2 ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [makeMask, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ (0 + 1) = 2 := by decide
    rw [hpow]
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hle : 2 ^ w ≤ 2 ^ (w * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ k ih =>
    rw [makeMask, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    set S := w * 2 ^ (k + 1)
    have hexp : w * 2 ^ (k + 1 + 1) = S + S := by simp only [S, Nat.pow_succ]; ring
    have hlo : makeMask w k < 2 ^ (S + S) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    have hhi : makeMask w k * 2 ^ S < 2 ^ (S + S) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos S)
    rw [hexp]
    exact or_lt_two_pow hlo hhi

private lemma makeMask_testBit (w : ℕ) (hw : 0 < w) :
    ∀ (k i : ℕ), i < w * 2 ^ (k + 1) →
      (makeMask w k).testBit i = decide ((i / w) % 2 = 0) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [makeMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    have hlt : i < 2 * w := by simpa [Nat.pow_one, Nat.mul_comm] using hi
    by_cases h : i < w
    · have hd : i / w = 0 := Nat.div_eq_of_lt h
      simp [h, hd]
    · have hd : i / w = 1 := by
        have h1 : 1 ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        have h2 : i / w < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      simp [h, hd]
  | succ k ih =>
    intro i hi
    rw [makeMask, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    set S := w * 2 ^ (k + 1)
    have hS : w * 2 ^ (k + 1 + 1) = S + S := by simp only [S, Nat.pow_succ]; ring
    by_cases hlt : i < S
    · have hge : ¬ (S ≤ i) := by omega
      simp [hge, ih i hlt]
    · have hge : S ≤ i := by omega
      have hm_false : (makeMask w k).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (makeMask_lt w k) (Nat.pow_le_pow_right (by decide) hge))
      have hi' : i - S < S := by omega
      rw [hm_false, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (i - S) hi']
      have hdiv : i / w = (i - S) / w + 2 ^ (k + 1) := by
        have hrew : i = (i - S) + w * 2 ^ (k + 1) := by omega
        conv_lhs => rw [hrew]
        rw [Nat.add_mul_div_left _ _ hw]
      rw [hdiv, Nat.add_mod]
      have heven : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      rw [heven, Nat.add_zero, Nat.mod_mod]

private lemma base_add_digit {B : ℕ} (hB : 0 < B) :
    ∀ (j a b : ℕ), (∀ r ≤ j, (a / B ^ r) % B + (b / B ^ r) % B < B) →
      ((a + b) / B ^ j) % B = (a / B ^ j) % B + (b / B ^ j) % B ∧
      (a + b) / B ^ (j + 1) = a / B ^ (j + 1) + b / B ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro a b hcond
    have h0 := hcond 0 le_rfl
    simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one] at h0 ⊢
    have ha := Nat.div_add_mod a B
    have hb := Nat.div_add_mod b B
    have hq : (a + b) / B = a / B + b / B := by
      have heq : a + b = (a % B + b % B) + B * (a / B + b / B) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
    have hr : (a + b) % B = a % B + b % B := by
      have hab := Nat.div_add_mod (a + b) B
      rw [hq] at hab
      linarith
    exact ⟨hr, hq⟩
  | succ j ih =>
    intro a b hcond
    have hprev := ih a b (fun r hr => hcond r (by omega))
    have hstep := hcond (j + 1) le_rfl
    set a' := a / B ^ (j + 1)
    set b' := b / B ^ (j + 1)
    have hsum : (a + b) / B ^ (j + 1) = a' + b' := hprev.2
    have hq : (a' + b') / B = a' / B + b' / B := by
      have ha' := Nat.div_add_mod a' B
      have hb' := Nat.div_add_mod b' B
      have heq : a' + b' = (a' % B + b' % B) + B * (a' / B + b' / B) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hstep, zero_add]
    have hmod : (a' + b') % B = a' % B + b' % B := by
      have ha' := Nat.div_add_mod a' B
      have hb' := Nat.div_add_mod b' B
      have hab' := Nat.div_add_mod (a' + b') B
      rw [hq] at hab'
      linarith
    refine ⟨by rw [hsum]; exact hmod, ?_⟩
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [hsum]
    exact hq

private def swarStep (w k : ℕ) (x : ℕ) : ℕ :=
  let m := makeMask w k
  (x &&& m) + ((x >>> w) &&& m)

private lemma lane_eq_div_mod (w x j : ℕ) : lane w x j = (x / 2 ^ (j * w)) % 2 ^ w := by
  simp [lane, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

private lemma lane_and_makeMask_even {w k x j : ℕ} (hw : 0 < w) (hj : j < 2 ^ k) :
    lane (2 * w) (x &&& makeMask w k) j = lane w x (2 * j) := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_and]
  by_cases hb1 : b < w
  · have hb2 : b < 2 * w := by omega
    have hidx : j * (2 * w) + b < w * 2 ^ (k + 1) := by
      have h2 : j * 2 + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      nlinarith
    have hdiv : (j * (2 * w) + b) / w = 2 * j := by
      have hrew : j * (2 * w) + b = b + w * (2 * j) := by ring
      rw [hrew, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hb1, zero_add]
    rw [makeMask_testBit w hw k _ hidx, hdiv]
    have heq : j * (2 * w) + b = 2 * j * w + b := by ring
    simp [hb1, hb2, heq]
  · by_cases hb2 : b < 2 * w
    · have hidx : j * (2 * w) + b < w * 2 ^ (k + 1) := by
        have h2 : j * 2 + 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        nlinarith
      have hdiv : (j * (2 * w) + b) / w = 2 * j + 1 := by
        have hrew : j * (2 * w) + b = (b - w) + w * (2 * j + 1) := by
          have : w ≤ b := by omega
          have : b = (b - w) + w := by omega
          linarith
        rw [hrew, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega : b - w < w), zero_add]
      rw [makeMask_testBit w hw k _ hidx, hdiv]
      simp [hb1, hb2]
    · simp [hb1, hb2]

private lemma two_mul_lt_two_pow_two_mul {w : ℕ} (hw : 1 ≤ w) : 2 * w < 2 ^ (2 * w) := by
  induction w with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; decide
    · have hih := ih (by omega)
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.pow_add]
      omega

private lemma swarStep_lane {w k x j : ℕ} (hw : 1 ≤ w) (hj : j < 2 ^ k)
    (hinv : ∀ r < 2 ^ (k + 1), lane w x r ≤ w) :
    lane (2 * w) (swarStep w k x) j = lane w x (2 * j) + lane w x (2 * j + 1) := by
  unfold swarStep
  set m := makeMask w k
  set a := x &&& m
  set b := (x >>> w) &&& m
  have hw0 : 0 < w := by omega
  have hB : 0 < 2 ^ (2 * w) := Nat.two_pow_pos (2 * w)
  have hpow : ∀ r : ℕ, (2 ^ (2 * w)) ^ r = 2 ^ (r * (2 * w)) := by
    intro r; rw [← Nat.pow_mul, Nat.mul_comm]
  have hcond : ∀ r ≤ j,
      (a / (2 ^ (2 * w)) ^ r) % 2 ^ (2 * w) + (b / (2 ^ (2 * w)) ^ r) % 2 ^ (2 * w) < 2 ^ (2 * w) := by
    intro r hr
    rw [hpow r, ← lane_eq_div_mod, ← lane_eq_div_mod]
    have hrlt : r < 2 ^ k := lt_of_le_of_lt hr hj
    have ha : lane (2 * w) a r = lane w x (2 * r) := lane_and_makeMask_even hw0 hrlt
    have hb : lane (2 * w) b r = lane w x (2 * r + 1) := by
      rw [lane_and_makeMask_even hw0 hrlt]
      simp only [lane, ← Nat.shiftRight_add]
      congr 2; ring
    rw [ha, hb]
    have h1 : lane w x (2 * r) ≤ w := hinv (2 * r) (by rw [Nat.pow_succ]; omega)
    have h2 : lane w x (2 * r + 1) ≤ w := hinv (2 * r + 1) (by rw [Nat.pow_succ]; omega)
    have hlt := two_mul_lt_two_pow_two_mul hw
    omega
  have hres := (base_add_digit hB j a b hcond).1
  rw [lane_eq_div_mod, ← hpow j, hres, hpow j, ← lane_eq_div_mod, ← lane_eq_div_mod]
  rw [lane_and_makeMask_even hw0 hj, lane_and_makeMask_even hw0 hj]
  congr 1
  simp only [lane, ← Nat.shiftRight_add]
  congr 2; ring

private def swarIter : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | s + 1, w, k, x => swarIter s (2 * w) (k - 1) (swarStep w k x)

private lemma swarIter_exact (orig : ℕ) :
    ∀ (s w k x : ℕ), 1 ≤ w → s ≤ k + 1 →
      (∀ r < 2 ^ (k + 1), lane w x r = population w (orig >>> (r * w))) →
      ∀ j < 2 ^ (k + 1 - s),
        lane (w * 2 ^ s) (swarIter s w k x) j = population (w * 2 ^ s) (orig >>> (j * (w * 2 ^ s))) := by
  intro s
  induction s with
  | zero =>
    intro w k x _ _ hbase j hj
    simpa [swarIter] using hbase j hj
  | succ s ih =>
    intro w k x hw hsk hbase j hj
    unfold swarIter
    have hinv : ∀ r < 2 ^ (k + 1), lane w x r ≤ w := fun r hr => by
      rw [hbase r hr]; exact pop_le_width w _
    have hstep : ∀ r < 2 ^ k,
        lane (2 * w) (swarStep w k x) r = population (2 * w) (orig >>> (r * (2 * w))) := by
      intro r hr
      rw [swarStep_lane hw hr hinv, hbase (2 * r) (by rw [Nat.pow_succ]; omega),
        hbase (2 * r + 1) (by rw [Nat.pow_succ]; omega)]
      rw [show 2 * w = w + w by ring, pop_divide w w, ← Nat.shiftRight_add]
      congr 2
      · ring
      · congr 1; ring
    by_cases hk0 : k = 0
    · subst hk0
      have hs0 : s = 0 := by omega
      subst hs0
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [swarIter, Nat.mul_comm] using hstep 0 (by decide)
    · have hkm : k - 1 + 1 = k := by omega
      have hih := ih (2 * w) (k - 1) (swarStep w k x) (by omega) (by omega) (by
        intro r hr; rw [hkm] at hr; exact hstep r hr) j (by
          have : k - 1 + 1 - s = k + 1 - (s + 1) := by omega
          rw [this]; exact hj)
      have hmul : 2 * w * 2 ^ s = w * 2 ^ (s + 1) := by rw [Nat.pow_succ]; ring
      simpa only [hmul] using hih

private lemma lane1_eq_pop1 (x r : ℕ) : lane 1 x r = population 1 (x >>> (r * 1)) := by
  unfold lane population
  simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_one, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.pow_one, Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  have hmod : (x >>> r) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ((x >>> r) % 2) <;> decide

private lemma swarIter_lane_gen (s k : ℕ) (hs : s ≤ k + 1) (x : ℕ) {j : ℕ} (hj : j < 2 ^ (k + 1 - s)) :
    lane (2 ^ s) (swarIter s 1 k x) j = population (2 ^ s) (x >>> (j * 2 ^ s)) := by
  have h := swarIter_exact x s 1 k x (by decide) hs (fun r _ => lane1_eq_pop1 x r) j hj
  simpa using h

private lemma card_false_W (W word : ℕ) :
    ((Finset.range W).filter (fun i => word.testBit i = false)).card =
      W - population W word := by
  have h1 : population W word = ((Finset.range W).filter (fun i => word.testBit i = true)).card :=
    pop_card_eq W word
  have hdisj : Disjoint ((Finset.range W).filter (fun i => word.testBit i = false))
      ((Finset.range W).filter (fun i => word.testBit i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    rw [hi1.2] at hi2
    exact Bool.false_ne_true hi2.2
  have hunion : ((Finset.range W).filter (fun i => word.testBit i = false)) ∪
      ((Finset.range W).filter (fun i => word.testBit i = true)) = Finset.range W := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    cases word.testBit i <;> simp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, ← h1] at hsum
  omega

private lemma and_mask_eq_lane {s : ℕ} (hs : 3 ≤ s) (popped : ℕ)
    (hle : lane (2 ^ s) popped 0 ≤ 2 ^ s) :
    popped &&& (2 * 2 ^ s - 1) = lane (2 ^ s) popped 0 := by
  have hs1 : s + 1 ≤ 2 ^ s := by
    clear popped hle
    induction s with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> decide
      · have := ih (by omega); rw [Nat.pow_succ]; omega
  have hmod : popped &&& (2 * 2 ^ s - 1) = popped % 2 ^ (s + 1) := by
    rw [show 2 * 2 ^ s = 2 ^ (s + 1) by rw [Nat.pow_succ]; ring, Nat.and_two_pow_sub_one_eq_mod]
  have hlane : lane (2 ^ s) popped 0 = popped % 2 ^ (2 ^ s) := by
    simp [lane, Nat.shiftLeft_eq]
  rw [hmod, hlane]
  have hlt : popped % 2 ^ (2 ^ s) < 2 ^ (s + 1) := by
    rw [← hlane, Nat.pow_succ]
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    omega
  have hdvd : 2 ^ (s + 1) ∣ 2 ^ (2 ^ s) := Nat.pow_dvd_pow 2 hs1
  rw [← Nat.mod_mod_of_dvd popped hdvd, Nat.mod_eq_of_lt hlt]

/- == One-Sided Theta Step == -/

private lemma theta_step_upper {W st word : ℕ} (hW : 1 ≤ W)
    (hcomp : ∀ i < W, word.testBit i = true → ¬ (2 * (st + i) + 1).Prime) :
    theta ((2 * (st + W) : ℕ) : ℝ) - theta ((2 * st : ℕ) : ℝ) ≤
      (((if st = 0 then 693148 else 0) + (W - population W word) * logHi6 (2 * (st + W)) : ℕ) : ℝ) /
        1000000 := by
  set L := 2 * st
  set R := 2 * (st + W)
  have hthetaL : theta (L : ℝ) = ∑ p ∈ (Finset.Ioc 0 L).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
  have hthetaR : theta (R : ℝ) = ∑ p ∈ (Finset.Ioc 0 R).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
  have hdisj : Disjoint ((Finset.Ioc 0 L).filter Nat.Prime) ((Finset.Ioc L R).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hunion : ((Finset.Ioc 0 L).filter Nat.Prime) ∪ ((Finset.Ioc L R).filter Nat.Prime) =
      (Finset.Ioc 0 R).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]; dsimp [L, R]; omega
    · simp [hp]
  have hdiff : theta (R : ℝ) - theta (L : ℝ) =
      ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [hthetaR, hthetaL, ← hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  let F := (Finset.range W).filter (fun i => word.testBit i = false)
  let S := F.image (fun i => 2 * (st + i) + 1)
  have hinj : Function.Injective (fun i : ℕ => 2 * (st + i) + 1) := by
    intro a b hab; dsimp only at hab; omega
  have hcard : S.card = W - population W word := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_false_W W word
  have hlog_hi : Real.log (R : ℝ) ≤ (logHi6 R : ℝ) / 1000000 :=
    le_logHi6 (by dsimp [R]; omega)
  have hS_hi : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * ((logHi6 R : ℝ) / 1000000) := by
    calc
      ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ _p ∈ S, ((logHi6 R : ℝ) / 1000000) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_image] at hp
        rcases hp with ⟨i, hi, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_range] at hi
        have hle_R : 2 * (st + i) + 1 ≤ R := by dsimp [R]; omega
        exact (Real.log_le_log (by positivity) (by exact_mod_cast hle_R)).trans hlog_hi
      _ = (S.card : ℝ) * ((logHi6 R : ℝ) / 1000000) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hodd_mem : ∀ p, L < p → p ≤ R → p.Prime → p % 2 = 1 → p ∈ S := by
    intro p hpL hpR hpr hodd
    rw [Finset.mem_image]
    refine ⟨(p - 1) / 2 - st, ?_, by dsimp [L] at hpL; omega⟩
    simp only [F, Finset.mem_filter, Finset.mem_range]
    have hi : (p - 1) / 2 - st < W := by dsimp [L, R] at *; omega
    refine ⟨hi, ?_⟩
    cases hb : word.testBit ((p - 1) / 2 - st) with
    | false => rfl
    | true =>
      exfalso
      have hnp := hcomp _ hi hb
      have heq : 2 * (st + ((p - 1) / 2 - st)) + 1 = p := by dsimp [L] at hpL; omega
      rw [heq] at hnp
      exact hnp hpr
  by_cases hst0 : st = 0
  · subst hst0
    have h2_notin : 2 ∉ S := by
      intro h2
      rw [Finset.mem_image] at h2
      rcases h2 with ⟨i, _, hi⟩
      omega
    have hsub : (Finset.Ioc L R).filter Nat.Prime ⊆ insert 2 S := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      simp only [Finset.mem_insert]
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        have hodd : p % 2 = 1 := by
          rcases hp.2.eq_two_or_odd with rfl | ho
          · contradiction
          · exact ho
        exact hodd_mem p hp.1.1 hp.1.2 hp.2 hodd
    have hsum_le : ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ p ∈ insert 2 S, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      simp only [Finset.mem_insert] at hp
      rcases hp with rfl | hpS
      · exact Real.log_nonneg (by norm_num)
      · rw [Finset.mem_image] at hpS
        rcases hpS with ⟨i, _, rfl⟩
        exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * (0 + i) + 1 by omega))
    rw [Finset.sum_insert h2_notin] at hsum_le
    rw [if_pos rfl]
    rw [hcard] at hS_hi
    have h2hi : Real.log ((2 : ℕ) : ℝ) ≤ (693148 : ℝ) / 1000000 := by
      have h2 := Real.log_two_lt_d9
      norm_num
      linarith
    calc
      ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ)
          ≤ Real.log ((2 : ℕ) : ℝ) + ∑ p ∈ S, Real.log (p : ℝ) := hsum_le
      _ ≤ (693148 : ℝ) / 1000000 + ((W - population W word : ℕ) : ℝ) * ((logHi6 R : ℝ) / 1000000) :=
          add_le_add h2hi hS_hi
      _ = (((693148 + (W - population W word) * logHi6 R : ℕ) : ℝ)) / 1000000 := by
          push_cast; ring
  · have hsub : (Finset.Ioc L R).filter Nat.Prime ⊆ S := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hodd : p % 2 = 1 := by
        rcases hp.2.eq_two_or_odd with rfl | ho
        · dsimp [L] at hp; omega
        · exact ho
      exact hodd_mem p hp.1.1 hp.1.2 hp.2 hodd
    have hsum_le : ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ p ∈ S, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hpS _
      rw [Finset.mem_image] at hpS
      rcases hpS with ⟨i, _, rfl⟩
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * (st + i) + 1 by omega))
    rw [if_neg hst0, zero_add]
    rw [hcard] at hS_hi
    rw [← mul_div_assoc] at hS_hi
    push_cast
    linarith

/- == Binary-Tree Block Verifier (parameterized by block log-width s) == -/

private def checkPoppedHi (W : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, st, popped, acc =>
    let cnt := W - (popped &&& (2 * W - 1))
    let R := 2 * (st + W)
    let acc' := acc + (if st = 0 then 693148 else 0) + cnt * logHi6 R
    let L := 2 * st
    if 19968 ≤ L ∧ ¬ (acc' ≤ 10000 * 101 * L) then none else some acc'
  | d + 1, st, popped, acc =>
    let half := W <<< d
    match checkPoppedHi W d st (popped % (1 <<< half)) acc with
    | none => none
    | some acc1 => checkPoppedHi W d (st + half) (popped >>> half) acc1

private lemma checkPoppedHi_sound {s : ℕ} (hs : 3 ≤ s) :
    ∀ (d st orig popped acc out : ℕ),
      (19968 ≤ 2 * st ∨ (2 ^ s ∣ 9984 ∧ 2 ^ s ∣ st)) →
      (∀ i < 2 ^ s * 2 ^ d, orig.testBit i = true → ¬ (2 * (st + i) + 1).Prime) →
      (∀ j < 2 ^ d, lane (2 ^ s) popped j = population (2 ^ s) (orig >>> (j * 2 ^ s))) →
      theta ((2 * st : ℕ) : ℝ) ≤ (acc : ℝ) / 1000000 →
      checkPoppedHi (2 ^ s) d st popped acc = some out →
      theta ((2 * (st + 2 ^ s * 2 ^ d) : ℕ) : ℝ) ≤ (out : ℝ) / 1000000 ∧
      ∀ t : ℝ, (20000 : ℝ) ≤ t → ((2 * st : ℕ) : ℝ) ≤ t →
        t ≤ ((2 * (st + 2 ^ s * 2 ^ d) : ℕ) : ℝ) → theta t ≤ (101 / 100 : ℝ) * t := by
  intro d
  induction d with
  | zero =>
    intro st orig popped acc out halign hcomp hlanes hinv hres
    unfold checkPoppedHi at hres
    dsimp only at hres
    set acc' := acc + (if st = 0 then 693148 else 0) +
      (2 ^ s - (popped &&& (2 * 2 ^ s - 1))) * logHi6 (2 * (st + 2 ^ s))
    by_cases hbad : 19968 ≤ 2 * st ∧ ¬ (acc' ≤ 10000 * 101 * (2 * st))
    · rw [if_pos hbad] at hres
      simp at hres
    · rw [if_neg hbad, Option.some.injEq] at hres
      have hl0 : lane (2 ^ s) popped 0 = population (2 ^ s) orig := by
        simpa using hlanes 0 (by decide)
      have hle : lane (2 ^ s) popped 0 ≤ 2 ^ s := by rw [hl0]; exact pop_le_width (2 ^ s) orig
      have hand : popped &&& (2 * 2 ^ s - 1) = population (2 ^ s) orig := by
        rw [← hl0]
        exact and_mask_eq_lane hs popped hle
      have hWpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hstep := theta_step_upper (W := 2 ^ s) (st := st) (word := orig) hWpos
        (fun i hi hb => hcomp i (by simpa using hi) hb)
      have hout_eq : out = acc + ((if st = 0 then 693148 else 0) +
          (2 ^ s - population (2 ^ s) orig) * logHi6 (2 * (st + 2 ^ s))) := by
        rw [← hres]
        dsimp [acc']
        rw [hand, Nat.add_assoc]
      have htheta_out : theta ((2 * (st + 2 ^ s * 2 ^ 0) : ℕ) : ℝ) ≤ (out : ℝ) / 1000000 := by
        simp only [Nat.pow_zero, Nat.mul_one]
        rw [hout_eq, Nat.cast_add, add_div]
        linarith
      refine ⟨htheta_out, ?_⟩
      intro t ht20k htL htR
      simp only [Nat.pow_zero, Nat.mul_one] at htR htheta_out
      by_cases hL : 19968 ≤ 2 * st
      · have hchk : out ≤ 10000 * 101 * (2 * st) := by
          rw [← hres]
          by_contra hnot
          exact hbad ⟨hL, hnot⟩
        have hchkR : (out : ℝ) ≤ (10000 : ℝ) * 101 * ((2 * st : ℕ) : ℝ) := by
          exact_mod_cast hchk
        have hmono : theta t ≤ theta ((2 * (st + 2 ^ s) : ℕ) : ℝ) := theta_mono htR
        linarith
      · have hRle : 2 * (st + 2 ^ s) ≤ 19968 := by
          rcases halign with hge | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          · omega
          · have hba : b < a := by
              by_contra hnot
              have : 2 ^ s * a ≤ 2 ^ s * b := Nat.mul_le_mul_left _ (by omega)
              omega
            have hle1 : 2 ^ s * (b + 1) ≤ 2 ^ s * a := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hle1
            omega
        have hRleR : ((2 * (st + 2 ^ s) : ℕ) : ℝ) ≤ (19968 : ℝ) := by exact_mod_cast hRle
        linarith
  | succ d ih =>
    intro st orig popped acc out halign hcomp hlanes hinv hres
    unfold checkPoppedHi at hres
    dsimp only at hres
    set W := 2 ^ s
    set half := W <<< d
    have hhalf_eq : half = W * 2 ^ d := by simp [half, Nat.shiftLeft_eq]
    cases h1 : checkPoppedHi W d st (popped % (1 <<< half)) acc with
    | none => rw [h1] at hres; simp at hres
    | some acc1 =>
      rw [h1] at hres
      have hlanes1 : ∀ j < 2 ^ d,
          lane W (popped % (1 <<< half)) j = population W (orig >>> (j * W)) := by
        intro j hj
        have heq_lane : lane W (popped % (1 <<< half)) j = lane W popped j := by
          apply Nat.eq_of_testBit_eq
          intro b
          simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow,
            Nat.testBit_shiftRight]
          by_cases hb : b < W
          · have hlt : j * W + b < half := by rw [hhalf_eq]; nlinarith
            simp [hb, hlt]
          · simp [hb]
        rw [heq_lane]
        exact hlanes j (by rw [Nat.pow_succ]; omega)
      have hcomp1 : ∀ i < W * 2 ^ d, orig.testBit i = true → ¬ (2 * (st + i) + 1).Prime := by
        intro i hi hb
        exact hcomp i (by rw [Nat.pow_succ]; nlinarith) hb
      have hr1 := ih st orig (popped % (1 <<< half)) acc acc1 halign hcomp1 hlanes1 hinv h1
      have halign2 : 19968 ≤ 2 * (st + half) ∨ (2 ^ s ∣ 9984 ∧ 2 ^ s ∣ st + half) := by
        rcases halign with hge | ⟨h9, hst⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨h9, ?_⟩
          rw [hhalf_eq]
          exact dvd_add hst (dvd_mul_right (2 ^ s) (2 ^ d))
      have hcomp2 : ∀ i < W * 2 ^ d, (orig >>> half).testBit i = true →
          ¬ (2 * (st + half + i) + 1).Prime := by
        intro i hi hb
        rw [Nat.testBit_shiftRight] at hb
        have hrew : st + half + i = st + (half + i) := by omega
        rw [hrew]
        exact hcomp (half + i) (by rw [hhalf_eq, Nat.pow_succ]; nlinarith) hb
      have hlanes2 : ∀ j < 2 ^ d,
          lane W (popped >>> half) j = population W ((orig >>> half) >>> (j * W)) := by
        intro j hj
        have hlane_shift : lane W (popped >>> half) j = lane W popped (2 ^ d + j) := by
          simp only [lane, ← Nat.shiftRight_add]
          congr 2
          rw [hhalf_eq]; ring
        rw [hlane_shift, hlanes (2 ^ d + j) (by rw [Nat.pow_succ]; omega), ← Nat.shiftRight_add]
        congr 2
        rw [hhalf_eq]; ring
      have hinv2 : theta ((2 * (st + half) : ℕ) : ℝ) ≤ (acc1 : ℝ) / 1000000 := by
        rw [hhalf_eq]; exact hr1.1
      have hr2 := ih (st + half) (orig >>> half) (popped >>> half) acc1 out halign2 hcomp2 hlanes2 hinv2 hres
      have htot : st + half + W * 2 ^ d = st + W * 2 ^ (d + 1) := by
        rw [hhalf_eq, Nat.pow_succ]; ring
      rw [htot] at hr2
      refine ⟨hr2.1, ?_⟩
      intro t ht20k htL htR
      by_cases hmid : t ≤ ((2 * (st + W * 2 ^ d) : ℕ) : ℝ)
      · exact hr1.2 t ht20k htL hmid
      · have hge : ((2 * (st + half) : ℕ) : ℝ) ≤ t := by
          rw [hhalf_eq]; exact le_of_not_ge hmid
        exact hr2.2 t ht20k hge htR

private def primeBuckets : List (ℕ × List ℕ) := [
  (15, [3]),
  (14, [5, 7]),
  (13, [11, 13]),
  (12, [17, 19, 23, 29, 31]),
  (11, [37, 41, 43, 47, 53, 59, 61]),
  (10, [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]),
  (9, [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]),
  (8, [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]),
  (7, [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]),
  (6, [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493])
]

private lemma buckets_odd_ge3 :
    primeBuckets.all (fun bk => bk.2.all (fun p => decide (3 ≤ p ∧ p % 2 = 1))) = true := by
  decide +kernel

private lemma buckets_only_odd_ge3 :
    ∀ bk ∈ primeBuckets, ∀ p ∈ bk.2, 3 ≤ p ∧ p % 2 = 1 := by
  intro bk hbk p hp
  have hbk_ok := List.all_eq_true.mp buckets_odd_ge3 bk hbk
  exact of_decide_eq_true (List.all_eq_true.mp hbk_ok p hp)

private def runSegHi (s d seg acc : ℕ) : Option ℕ :=
  let st := seg * 65536
  let mask := sieveBuckets 65536 primeBuckets st
  let popped := swarIter s 1 15 mask
  checkPoppedHi (2 ^ s) d st popped acc

private lemma runSegHi_sound {s d seg acc out : ℕ}
    (hs : 3 ≤ s) (hsd : s + d = 16)
    (halign : 2 * (seg * 65536) ≥ 19968 ∨ (2 ^ s ∣ 9984 ∧ 2 ^ s ∣ seg * 65536))
    (hinv : theta ((2 * (seg * 65536) : ℕ) : ℝ) ≤ (acc : ℝ) / 1000000)
    (hrun : runSegHi s d seg acc = some out) :
    theta ((2 * ((seg + 1) * 65536) : ℕ) : ℝ) ≤ (out : ℝ) / 1000000 ∧
    ∀ t : ℝ, (20000 : ℝ) ≤ t → ((2 * (seg * 65536) : ℕ) : ℝ) ≤ t →
      t ≤ ((2 * ((seg + 1) * 65536) : ℕ) : ℝ) → theta t ≤ (101 / 100 : ℝ) * t := by
  set st := seg * 65536
  set mask := sieveBuckets 65536 primeBuckets st
  have hpow : 2 ^ s * 2 ^ d = 65536 := by
    rw [← Nat.pow_add, hsd]
  have hcomp : ∀ i < 2 ^ s * 2 ^ d, mask.testBit i = true → ¬ (2 * (st + i) + 1).Prime := by
    intro i _ hbit
    exact marked_not_primeSeg buckets_only_odd_ge3 hbit
  have hlanes : ∀ j < 2 ^ d,
      lane (2 ^ s) (swarIter s 1 15 mask) j = population (2 ^ s) (mask >>> (j * 2 ^ s)) := by
    intro j hj
    exact swarIter_lane_gen s 15 (by omega) mask (by rwa [show 15 + 1 - s = d by omega])
  have hr := checkPoppedHi_sound hs d st mask (swarIter s 1 15 mask) acc out halign hcomp hlanes hinv hrun
  have heq : st + 2 ^ s * 2 ^ d = (seg + 1) * 65536 := by rw [hpow]; dsimp [st]; ring
  rw [heq] at hr
  exact hr

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_0 : PLift (runSegHi 6 10 0 0 = some 130770141781) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_1 : PLift (runSegHi 9 7 1 130770141781 = some 261582086332) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_2 : PLift (runSegHi 9 7 2 261582086332 = some 392777253323) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_3 : PLift (runSegHi 9 7 3 392777253323 = some 523837258293) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_4 : PLift (runSegHi 9 7 4 523837258293 = some 654547220354) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_5 : PLift (runSegHi 9 7 5 654547220354 = some 785631474338) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_6 : PLift (runSegHi 9 7 6 785631474338 = some 916738189540) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_7 : PLift (runSegHi 9 7 7 916738189540 = some 1047516871732) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_8 : PLift (runSegHi 9 7 8 1047516871732 = some 1178955884531) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_9 : PLift (runSegHi 9 7 9 1178955884531 = some 1309775447540) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_10 : PLift (runSegHi 9 7 10 1309775447540 = some 1440814189200) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_11 : PLift (runSegHi 9 7 11 1440814189200 = some 1571879400336) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_12 : PLift (runSegHi 9 7 12 1571879400336 = some 1702750323742) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_13 : PLift (runSegHi 9 7 13 1702750323742 = some 1833828859206) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_14 : PLift (runSegHi 9 7 14 1833828859206 = some 1965120361862) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_15 : PLift (runSegHi 9 7 15 1965120361862 = some 2095927137773) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private def seg_16 : PLift (runSegHi 9 7 16 2095927137773 = some 2227019394460) := ⟨by decide +kernel⟩

private lemma theta_le_large {t : ℝ} (ht20k : 20000 ≤ t) (hthi : t ≤ 2200000) :
    theta t ≤ (101 / 100 : ℝ) * t := by
  have h0 := runSegHi_sound (s := 6) (d := 10) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide⟩) (by simp) seg_0.down
  have h1 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h0.1 seg_1.down
  have h2 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h1.1 seg_2.down
  have h3 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h2.1 seg_3.down
  have h4 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h3.1 seg_4.down
  have h5 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h4.1 seg_5.down
  have h6 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h5.1 seg_6.down
  have h7 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h6.1 seg_7.down
  have h8 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h7.1 seg_8.down
  have h9 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h8.1 seg_9.down
  have h10 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h9.1 seg_10.down
  have h11 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h10.1 seg_11.down
  have h12 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h11.1 seg_12.down
  have h13 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h12.1 seg_13.down
  have h14 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h13.1 seg_14.down
  have h15 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h14.1 seg_15.down
  have h16 := runSegHi_sound (s := 9) (d := 7) (by decide) (by decide) (Or.inl (by decide)) h15.1 seg_16.down
  by_cases c0 : t ≤ ((2 * ((0 + 1) * 65536) : ℕ) : ℝ)
  · exact h0.2 t ht20k (by norm_num; linarith) c0
  by_cases c1 : t ≤ ((2 * ((1 + 1) * 65536) : ℕ) : ℝ)
  · exact h1.2 t ht20k (le_of_not_ge c0) c1
  by_cases c2 : t ≤ ((2 * ((2 + 1) * 65536) : ℕ) : ℝ)
  · exact h2.2 t ht20k (le_of_not_ge c1) c2
  by_cases c3 : t ≤ ((2 * ((3 + 1) * 65536) : ℕ) : ℝ)
  · exact h3.2 t ht20k (le_of_not_ge c2) c3
  by_cases c4 : t ≤ ((2 * ((4 + 1) * 65536) : ℕ) : ℝ)
  · exact h4.2 t ht20k (le_of_not_ge c3) c4
  by_cases c5 : t ≤ ((2 * ((5 + 1) * 65536) : ℕ) : ℝ)
  · exact h5.2 t ht20k (le_of_not_ge c4) c5
  by_cases c6 : t ≤ ((2 * ((6 + 1) * 65536) : ℕ) : ℝ)
  · exact h6.2 t ht20k (le_of_not_ge c5) c6
  by_cases c7 : t ≤ ((2 * ((7 + 1) * 65536) : ℕ) : ℝ)
  · exact h7.2 t ht20k (le_of_not_ge c6) c7
  by_cases c8 : t ≤ ((2 * ((8 + 1) * 65536) : ℕ) : ℝ)
  · exact h8.2 t ht20k (le_of_not_ge c7) c8
  by_cases c9 : t ≤ ((2 * ((9 + 1) * 65536) : ℕ) : ℝ)
  · exact h9.2 t ht20k (le_of_not_ge c8) c9
  by_cases c10 : t ≤ ((2 * ((10 + 1) * 65536) : ℕ) : ℝ)
  · exact h10.2 t ht20k (le_of_not_ge c9) c10
  by_cases c11 : t ≤ ((2 * ((11 + 1) * 65536) : ℕ) : ℝ)
  · exact h11.2 t ht20k (le_of_not_ge c10) c11
  by_cases c12 : t ≤ ((2 * ((12 + 1) * 65536) : ℕ) : ℝ)
  · exact h12.2 t ht20k (le_of_not_ge c11) c12
  by_cases c13 : t ≤ ((2 * ((13 + 1) * 65536) : ℕ) : ℝ)
  · exact h13.2 t ht20k (le_of_not_ge c12) c13
  by_cases c14 : t ≤ ((2 * ((14 + 1) * 65536) : ℕ) : ℝ)
  · exact h14.2 t ht20k (le_of_not_ge c13) c14
  by_cases c15 : t ≤ ((2 * ((15 + 1) * 65536) : ℕ) : ℝ)
  · exact h15.2 t ht20k (le_of_not_ge c14) c15
  · exact h16.2 t ht20k (le_of_not_ge c15) (hthi.trans (by norm_num))

/- == Part 3: Combine Small Range + Large Theta via Costa-Pereira == -/

private lemma rpow_inv_le_of_le_pow {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hn : 0 < n)
    (h : x ≤ b ^ n) : x ^ (n : ℝ)⁻¹ ≤ b := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := Real.rpow_le_rpow hx h (inv_nonneg.mpr hnR.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_inv_cancel₀ hnR.ne', Real.rpow_one] at h1
  exact h1

private lemma rpow_inv_le_div {x c : ℝ} {n : ℕ} (hx : 0 < x) (hc : 0 < c) (hn : 2 ≤ n)
    (h : c ^ n ≤ x ^ (n - 1)) : x ^ (n : ℝ)⁻¹ ≤ x / c := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1 := Real.rpow_le_rpow (pow_nonneg hc.le n) h (inv_nonneg.mpr hnR.le)
  rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hnR.ne', Real.rpow_one] at h1
  rw [← Real.rpow_natCast x (n - 1), ← Real.rpow_mul hx.le] at h1
  have hexp : (n : ℝ)⁻¹ + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ = 1 := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hsub]
    field_simp [hnR.ne']
    ring
  rw [le_div_iff₀ hc]
  calc
    x ^ (n : ℝ)⁻¹ * c ≤ x ^ (n : ℝ)⁻¹ * x ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le _)
    _ = x ^ ((n : ℝ)⁻¹ + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := (Real.rpow_add hx _ _).symm
    _ = x := by rw [hexp, Real.rpow_one]

theorem main_proof :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro t ht0 hthi
  by_cases hs : t ≤ 20000
  · exact psi_le_small ht0 hs
  · have ht20k : (20000 : ℝ) ≤ t := le_of_not_ge hs
    have htpos : 0 < t := by linarith
    have hth := theta_le_large ht20k hthi
    have hcp := psi_sub_theta_le_psi_add_psi_add_psi t
    have ht2_le : t ^ (2 : ℝ)⁻¹ ≤ 20000 :=
      rpow_inv_le_of_le_pow ht0 (by norm_num) (by decide) (hthi.trans (by norm_num))
    have ht3_le : t ^ (3 : ℝ)⁻¹ ≤ 20000 :=
      rpow_inv_le_of_le_pow ht0 (by norm_num) (by decide) (hthi.trans (by norm_num))
    have ht5_le : t ^ (5 : ℝ)⁻¹ ≤ 20000 :=
      rpow_inv_le_of_le_pow ht0 (by norm_num) (by decide) (hthi.trans (by norm_num))
    have hp2 := psi_le_small (Real.rpow_nonneg ht0 _) ht2_le
    have hp3 := psi_le_small (Real.rpow_nonneg ht0 _) ht3_le
    have hp5 := psi_le_small (Real.rpow_nonneg ht0 _) ht5_le
    have hb2 : t ^ (2 : ℝ)⁻¹ ≤ t / 141 :=
      rpow_inv_le_div htpos (by norm_num) (by decide) (by norm_num; linarith)
    have hb3 : t ^ (3 : ℝ)⁻¹ ≤ t / 730 :=
      rpow_inv_le_div htpos (by norm_num) (by decide)
        (calc (730 : ℝ) ^ 3 ≤ (20000 : ℝ) ^ 2 := by norm_num
          _ ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht20k 2)
    have hb5 : t ^ (5 : ℝ)⁻¹ ≤ t / 2700 :=
      rpow_inv_le_div htpos (by norm_num) (by decide)
        (calc (2700 : ℝ) ^ 5 ≤ (20000 : ℝ) ^ 4 := by norm_num
          _ ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht20k 4)
    linarith

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H1.main_proof
