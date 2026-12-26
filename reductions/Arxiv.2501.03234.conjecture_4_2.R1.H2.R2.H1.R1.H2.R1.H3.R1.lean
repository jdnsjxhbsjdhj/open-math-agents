import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.H2.R1.H3`.

For every prime `p = 2 * M + 1` with `M >= 50000` and `p % 3 = 1`, we prove:
1. the exact modular-inverse cotangent reciprocity identity rewriting the large-modulus dual
   tangent tail (`15 <= K < M`, i.e. odd `29 < k <= 2 * M`) as the bilinear sum
   `2 * sum_{k odd in (29, 2 M]} (cot(pi k / (2 p)) / k) *`
   `      sum_{n odd in (0, k - 1]} cot(pi n / (2 k)) * invSign p n k`,
   where `invSign p n k = 1` if `((n : ZMod p) * (k : ZMod p)⁻¹).val` is odd and `-1` otherwise;
2. an unconditional elementary upper bound `<= (1 / 32) * p` on the magnitude of the
   high-frequency corner `M < n < k <= 2 * M`, eliminating that entire region directly.

Splitting the remaining domain at `L = Nat.sqrt (2 * M + 1)` leaves three clean,
load-bearing hypotheses:
* `H1`: small moduli `29 < k <= L`, `0 < n < k`;
* `H2`: large moduli `L < k <= 2 * M`, small frequencies `0 < n <= L` (swapped to outer `n`,
  inner `k`);
* `H3`: intermediate frequencies `L < n <= M` and `n < k <= 2 * M`.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H3_R1

/-- Small moduli `29 < k <= sqrt p`, `0 < n < k` (both odd). -/
def H1 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M → (2 * M + 1) % 3 = 1 →
    (3 / 4 : ℝ) * ((1 / 4 : ℝ) - 14 / (3 * Real.pi ^ 2)) * ((2 * M + 1 : ℕ) : ℝ) *
        Real.log ((2 * M + 1 : ℕ) : ℝ) +
      (29 / 32 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ≤
      2 *
        ∑ k ∈ (Ioc 29 (Nat.sqrt (2 * M + 1))).filter Odd,
          (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
          ∑ n ∈ (Ioc 0 (k - 1)).filter Odd,
            Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) *
            (if Odd (((n : ZMod (2 * M + 1)) * (k : ZMod (2 * M + 1))⁻¹).val) then (1 : ℝ) else -1)

/-- Large moduli `sqrt p < k <= 2 * M`, small frequencies `0 < n <= sqrt p` (swapped to outer `n`,
inner `k`). -/
def H2 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M → (2 * M + 1) % 3 = 1 →
    (3 / 16 : ℝ) * ((1 / 4 : ℝ) - 14 / (3 * Real.pi ^ 2)) * ((2 * M + 1 : ℕ) : ℝ) *
        Real.log ((2 * M + 1 : ℕ) : ℝ) +
      (1 / 4 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ≤
      2 *
        ∑ n ∈ (Ioc 0 (Nat.sqrt (2 * M + 1))).filter Odd,
          ∑ k ∈ (Ioc (Nat.sqrt (2 * M + 1)) (2 * M)).filter Odd,
            (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
            (Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) *
              (if Odd (((n : ZMod (2 * M + 1)) * (k : ZMod (2 * M + 1))⁻¹).val) then (1 : ℝ) else -1))

/-- Intermediate frequencies `sqrt p < n <= M` and `n < k <= 2 * M`. -/
def H3 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M → (2 * M + 1) % 3 = 1 →
    (1 / 16 : ℝ) * ((1 / 4 : ℝ) - 14 / (3 * Real.pi ^ 2)) * ((2 * M + 1 : ℕ) : ℝ) *
        Real.log ((2 * M + 1 : ℕ) : ℝ) ≤
      2 *
        ∑ k ∈ (Ioc (Nat.sqrt (2 * M + 1)) (2 * M)).filter Odd,
          (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
          ∑ n ∈ (Ioc (Nat.sqrt (2 * M + 1)) (min M (k - 1))).filter Odd,
            Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) *
            (if Odd (((n : ZMod (2 * M + 1)) * (k : ZMod (2 * M + 1))⁻¹).val) then (1 : ℝ) else -1)

section InversionAndCorner

private def halfSgn (k : ℕ) (x : ZMod k) : ℝ :=
  if x = 0 then 0 else if x.val ≤ k / 2 then 1 else -1

private noncomputable def tanMod (k : ℕ) (x : ZMod k) : ℝ :=
  Real.tan (Real.pi * (x.val : ℝ) / (k : ℝ))

private def invSign (p n k : ℕ) : ℝ :=
  if Odd (((n : ZMod p) * (k : ZMod p)⁻¹).val) then 1 else -1

private lemma halfSgn_neg (k : ℕ) [NeZero k] (hk : Odd k) (x : ZMod k) :
    halfSgn k (-x) = -halfSgn k x := by
  by_cases hx : x = 0
  · simp [halfSgn, hx]
  · let : NeZero x := ⟨hx⟩
    have hn : (-x : ZMod k) ≠ 0 := neg_ne_zero.mpr hx
    have hv := ZMod.val_lt x
    have hz : 0 < x.val := ZMod.val_pos.mpr hx
    have hpar := Nat.odd_iff.mp hk
    have hneg : (-x).val = k - x.val := ZMod.val_neg_of_ne_zero x
    by_cases hs : x.val ≤ k / 2
    · have hns : ¬ k - x.val ≤ k / 2 := by omega
      simp only [halfSgn, if_neg hx, if_neg hn, hneg, if_pos hs, if_neg hns]
    · have hns : k - x.val ≤ k / 2 := by omega
      simp only [halfSgn, if_neg hx, if_neg hn, hneg, if_neg hs, if_pos hns, neg_neg]

private lemma tan_mod_nat (k N : ℕ) (hk : 0 < k) :
    Real.tan (Real.pi * (N : ℝ) / (k : ℝ)) = Real.tan (Real.pi * ((N % k : ℕ) : ℝ) / (k : ℝ)) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hk
  have hcast : (N : ℝ) = ((N % k : ℕ) : ℝ) + (k : ℝ) * ((N / k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div N k).symm
  have harg : Real.pi * (N : ℝ) / (k : ℝ) =
      Real.pi * ((N % k : ℕ) : ℝ) / (k : ℝ) + ((N / k : ℕ) : ℝ) * Real.pi := by
    rw [hcast]
    field_simp [hkR]
  rw [harg, Real.tan_add_nat_mul_pi]

private lemma tanMod_natCast (k N : ℕ) [NeZero k] :
    tanMod k (N : ZMod k) = Real.tan (Real.pi * (N : ℝ) / (k : ℝ)) := by
  unfold tanMod
  rw [ZMod.val_natCast]
  exact (tan_mod_nat k N (Nat.pos_of_ne_zero (NeZero.ne k))).symm

private lemma tanMod_neg (k : ℕ) [NeZero k] (x : ZMod k) :
    tanMod k (-x) = -tanMod k x := by
  by_cases hx : x = 0
  · simp [tanMod, hx]
  · let : NeZero x := ⟨hx⟩
    have hv := ZMod.val_lt x
    have hneg : (-x).val = k - x.val := ZMod.val_neg_of_ne_zero x
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
    have harg : Real.pi * ((k - x.val : ℕ) : ℝ) / (k : ℝ) =
        Real.pi - Real.pi * (x.val : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hv.le]
      field_simp [hkR]
    unfold tanMod
    rw [hneg, harg, Real.tan_pi_sub]

private lemma sum_zmod_eq_range_real (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    (∑ s : ZMod q, f s) = ∑ j ∈ range q, f (j : ZMod q) := by
  symm
  refine sum_bij (fun j _ => (j : ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro i hi j hj he
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hv
  · intro s _
    exact ⟨s.val, mem_range.mpr (ZMod.val_lt s), ZMod.natCast_zmod_val s⟩
  · intro _ _; rfl

private lemma sum_even_symm (K : ℕ) (f : ZMod (2 * K + 1) → ℝ)
    (h0 : f 0 = 0) (hr : ∀ x, f (-x) = f x) :
    (∑ x : ZMod (2 * K + 1), f x) = 2 * ∑ j ∈ Ico 1 (K + 1), f (j : ZMod (2 * K + 1)) := by
  rw [sum_zmod_eq_range_real]
  have hA := sum_range_add_sum_Ico (fun j => f (j : ZMod (2 * K + 1))) (show 1 ≤ 2 * K + 1 by omega)
  simp only [sum_range_one, Nat.cast_zero, h0, zero_add] at hA
  have hB := sum_Ico_consecutive (fun j => f (j : ZMod (2 * K + 1)))
    (show 1 ≤ K + 1 by omega) (show K + 1 ≤ 2 * K + 1 by omega)
  have hC : ∑ j ∈ Ico (K + 1) (2 * K + 1), f (j : ZMod (2 * K + 1)) =
      ∑ j ∈ Ico 1 (K + 1), f (j : ZMod (2 * K + 1)) := by
    apply sum_bij (fun j _ => 2 * K + 1 - j)
    · intro j hj
      obtain ⟨h1, h2⟩ := mem_Ico.mp hj
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i hi j hj he
      obtain ⟨_, _⟩ := mem_Ico.mp hi
      obtain ⟨_, _⟩ := mem_Ico.mp hj
      omega
    · intro j hj
      obtain ⟨h1, h2⟩ := mem_Ico.mp hj
      exact ⟨2 * K + 1 - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      obtain ⟨h1, h2⟩ := mem_Ico.mp hj
      have hcast : ((2 * K + 1 - j : ℕ) : ZMod (2 * K + 1)) = -(j : ZMod (2 * K + 1)) := by
        rw [Nat.cast_sub h2.le, ZMod.natCast_self, zero_sub]
      rw [hcast, hr]
  linarith

private lemma half_sum_unit_swap (K : ℕ) (U : (ZMod (2 * K + 1))ˣ)
    (f g : ZMod (2 * K + 1) → ℝ)
    (hf : ∀ x, f (-x) = -f x) (hg : ∀ x, g (-x) = -g x) :
    (∑ j ∈ Ico 1 (K + 1), f ((U : ZMod (2 * K + 1)) * (j : ZMod (2 * K + 1))) *
      g (j : ZMod (2 * K + 1))) =
    ∑ j ∈ Ico 1 (K + 1), f (j : ZMod (2 * K + 1)) *
      g ((↑(U⁻¹) : ZMod (2 * K + 1)) * (j : ZMod (2 * K + 1))) := by
  have hg0 : g 0 = 0 := by have h := hg 0; rw [neg_zero] at h; linarith
  have hA := sum_even_symm K (fun x => f ((U : ZMod (2 * K + 1)) * x) * g x)
    (by rw [mul_zero, hg0, mul_zero])
    (fun x => by rw [mul_neg, hf, hg, neg_mul_neg])
  have hB := sum_even_symm K (fun x => f x * g ((↑(U⁻¹) : ZMod (2 * K + 1)) * x))
    (by rw [mul_zero, hg0, mul_zero])
    (fun x => by rw [mul_neg, hf, hg, neg_mul_neg])
  have hfull : (∑ x : ZMod (2 * K + 1), f ((U : ZMod (2 * K + 1)) * x) * g x) =
      ∑ x : ZMod (2 * K + 1), f x * g ((↑(U⁻¹) : ZMod (2 * K + 1)) * x) := by
    calc
      _ = ∑ x : ZMod (2 * K + 1),
            (fun y : ZMod (2 * K + 1) => f y * g ((↑(U⁻¹) : ZMod (2 * K + 1)) * y)) (U.mulLeft x) := by
          apply sum_congr rfl
          intro x _
          change f ((U : ZMod (2 * K + 1)) * x) * g x =
            f ((U : ZMod (2 * K + 1)) * x) * g ((↑(U⁻¹) : ZMod (2 * K + 1)) * ((U : ZMod (2 * K + 1)) * x))
          rw [U.inv_mul_cancel_left]
      _ = _ := Equiv.sum_comp U.mulLeft (fun y : ZMod (2 * K + 1) => f y * g ((↑(U⁻¹) : ZMod (2 * K + 1)) * y))
  linarith

private lemma halfSgn_of_mem_Ico (K j : ℕ) (hj : j ∈ Ico 1 (K + 1)) :
    halfSgn (2 * K + 1) (j : ZMod (2 * K + 1)) = 1 := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hj
  have hjk : j < 2 * K + 1 := by omega
  have hv : (j : ZMod (2 * K + 1)).val = j := ZMod.val_natCast_of_lt hjk
  have hnz : (j : ZMod (2 * K + 1)) ≠ 0 := by
    intro h0
    have ht := congrArg ZMod.val h0
    rw [hv, ZMod.val_zero] at ht
    omega
  have hle : j ≤ (2 * K + 1) / 2 := by omega
  simp only [halfSgn, if_neg hnz, hv, if_pos hle]

private lemma tanMod_sub_eq_cot (K s : ℕ) (hs : s < K) :
    tanMod (2 * K + 1) ((K - s : ℕ) : ZMod (2 * K + 1)) =
      Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * K + 1 : ℕ) : ℝ))) := by
  have hkR : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((K - s : ℕ) : ℝ) = (K : ℝ) - (s : ℝ) := Nat.cast_sub hs.le
  have harg : Real.pi * ((K - s : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ) =
      Real.pi / 2 - Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * K + 1 : ℕ) : ℝ)) := by
    rw [hcast]
    push_cast
    field_simp [hkR]
    ring
  rw [tanMod_natCast, harg, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]

private lemma sign_reciprocity (M K n : ℕ) (hp : (2 * M + 1).Prime) (hKM : K < M)
    (hnOdd : Odd n) (hnk : n < 2 * K + 1)
    (u : ZMod (2 * K + 1)) (hu : ((2 * (2 * M + 1) : ℕ) : ZMod (2 * K + 1)) * u = 1) :
    -halfSgn (2 * K + 1) (u * (n : ZMod (2 * K + 1))) = invSign (2 * M + 1) n (2 * K + 1) := by
  let p := 2 * M + 1
  let k := 2 * K + 1
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := by rcases hnOdd with ⟨t, rfl⟩; omega
  have hkp : k < p := by dsimp [p, k]; omega
  have hnp : n < p := hnk.trans hkp
  have hk0 : 0 < k := by dsimp [k]; omega
  have hk_nz : (k : ZMod p) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hkp, ZMod.val_zero] at hv
    omega
  have hn_nz : (n : ZMod p) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hnp, ZMod.val_zero] at hv
    omega
  let r : ℕ := ((n : ZMod p) * (k : ZMod p)⁻¹).val
  have hr_nz : (n : ZMod p) * (k : ZMod p)⁻¹ ≠ 0 := mul_ne_zero hn_nz (inv_ne_zero hk_nz)
  have hr0 : 0 < r := ZMod.val_pos.mpr hr_nz
  have hrp : r < p := ZMod.val_lt _
  let w : ℕ := if Odd r then r else r + p
  have hw0 : 0 < w := by dsimp [w]; split_ifs <;> omega
  have hwlt : w < 2 * p := by dsimp [w]; split_ifs <;> omega
  have hwOdd : Odd w := by
    dsimp [w]
    split_ifs with hrO
    · exact hrO
    · have hrE : Even r := Nat.not_odd_iff_even.mp hrO
      have hpO : Odd p := ⟨M, rfl⟩
      exact hrE.add_odd hpO
  have hkw_mod_p : (k * w) % p = n := by
    have hz : ((k * w : ℕ) : ZMod p) = (n : ZMod p) := by
      have hwz : (w : ZMod p) = (r : ZMod p) := by
        dsimp [w]
        split_ifs
        · rfl
        · rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [Nat.cast_mul, hwz]
      dsimp [r]
      rw [ZMod.natCast_zmod_val, mul_comm (n : ZMod p), ← mul_assoc, mul_inv_cancel₀ hk_nz, one_mul]
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hnp] at hv
  have hkw_ge : n ≤ k * w := by
    have : k ≤ k * w := Nat.le_mul_of_pos_right k hw0
    omega
  have hp_dvd : p ∣ k * w - n := by
    have hdm := Nat.div_add_mod (k * w) p
    rw [hkw_mod_p] at hdm
    exact ⟨k * w / p, by omega⟩
  have h2_dvd : 2 ∣ k * w - n := by
    have hkO : Odd k := ⟨K, rfl⟩
    have hkwO : Odd (k * w) := hkO.mul hwOdd
    have h1 := Nat.odd_iff.mp hkwO
    have h2 := Nat.odd_iff.mp hnOdd
    omega
  have h2p_dvd : 2 * p ∣ k * w - n := by
    have hcop : Nat.Coprime 2 p := by
      rw [Nat.coprime_two_left]
      exact ⟨M, rfl⟩
    exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  rcases h2p_dvd with ⟨j, hj_eq⟩
  have hEq : n + 2 * p * j = k * w := by omega
  have hj0 : 0 < j := by
    have hkw1 : k ≤ k * w := Nat.le_mul_of_pos_right k hw0
    by_contra h
    have hjz : j = 0 := by omega
    rw [hjz, mul_zero, add_zero] at hEq
    omega
  have hjlt : j < k := by
    have hkw2 : k * w < k * (2 * p) := Nat.mul_lt_mul_of_pos_left hwlt hk0
    by_contra h
    have hle : k ≤ j := by omega
    have hm : 2 * p * k ≤ 2 * p * j := Nat.mul_le_mul_left (2 * p) hle
    nlinarith
  have hE : (n : ZMod k) + ((2 * p : ℕ) : ZMod k) * (j : ZMod k) = 0 := by
    have hc := congrArg (fun a : ℕ => (a : ZMod k)) hEq
    have hz : ((k * w : ℕ) : ZMod k) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hz] at hc
    simpa only [Nat.cast_add, Nat.cast_mul] using hc
  have hphase : (j : ZMod k) = -(u * (n : ZMod k)) := by
    linear_combination u * hE - (j : ZMod k) * hu
  have hsgn : halfSgn k (j : ZMod k) = -halfSgn k (u * (n : ZMod k)) := by
    rw [hphase, halfSgn_neg k ⟨K, rfl⟩]
  rw [← hsgn]
  have hjval : (j : ZMod k).val = j := ZMod.val_natCast_of_lt hjlt
  have hjnz : (j : ZMod k) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [hjval, ZMod.val_zero] at hv
    omega
  have hkhalf : k / 2 = K := by dsimp [k]; omega
  unfold invSign
  change halfSgn k (j : ZMod k) = if Odd r then (1 : ℝ) else -1
  simp only [halfSgn, if_neg hjnz, hjval, hkhalf]
  by_cases hrO : Odd r
  · rw [if_pos hrO]
    have hwr : w = r := if_pos hrO
    have hwp : w < p := hwr ▸ hrp
    have hkw_lt : k * w < k * p := Nat.mul_lt_mul_of_pos_left hwp hk0
    have hjle : j ≤ K := by
      have : 2 * p * j < (2 * K + 1) * p := by dsimp [k] at hkw_lt hEq; omega
      have h2j : 2 * j < 2 * K + 1 := by nlinarith [hp.pos]
      omega
    rw [if_pos hjle]
  · rw [if_neg hrO]
    have hwr : w = r + p := if_neg hrO
    have hwp : p + 1 ≤ w := by omega
    have hkw_ge' : k * (p + 1) ≤ k * w := Nat.mul_le_mul_left k hwp
    have hjgt : ¬ j ≤ K := by
      have : (2 * K + 1) * p < 2 * p * j := by dsimp [k] at hkw_ge' hEq hnk; nlinarith
      have h2j : 2 * K + 1 < 2 * j := by nlinarith [hp.pos]
      omega
    rw [if_neg hjgt]

private lemma sum_odd_Ioc_eq_range (K : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (Ioc 0 (2 * K)).filter Odd, f n) = ∑ s ∈ range K, f (2 * s + 1) := by
  symm
  refine sum_bij (fun s _ => 2 * s + 1) ?_ ?_ ?_ ?_
  · intro s hs
    have hsK := mem_range.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨s, by omega⟩⟩
  · intro _ _ _ _ h; omega
  · intro n hn
    obtain ⟨hI, hO⟩ := mem_filter.mp hn
    obtain ⟨h0, hle⟩ := mem_Ioc.mp hI
    have hpar := Nat.odd_iff.mp hO
    exact ⟨n / 2, mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma sum_odd_Ioc_29_eq_Ico (M : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ (Ioc 29 (2 * M)).filter Odd, f k) = ∑ K ∈ Ico 15 M, f (2 * K + 1) := by
  symm
  refine sum_bij (fun K _ => 2 * K + 1) ?_ ?_ ?_ ?_
  · intro K hK
    obtain ⟨h1, h2⟩ := mem_Ico.mp hK
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨K, by omega⟩⟩
  · intro _ _ _ _ h; omega
  · intro k hk
    obtain ⟨hI, hO⟩ := mem_filter.mp hk
    obtain ⟨h1, hle⟩ := mem_Ioc.mp hI
    have hpar := Nat.odd_iff.mp hO
    exact ⟨k / 2, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

theorem tan_sum_eq_cot_invSign (M K : ℕ) (hp : (2 * M + 1).Prime) (hKM : K < M) :
    (∑ j ∈ range K, Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
        ((2 * K + 1 : ℕ) : ℝ))) =
    ∑ n ∈ (Ioc 0 (2 * K)).filter Odd,
      Real.cot (Real.pi * (n : ℝ) / (2 * ((2 * K + 1 : ℕ) : ℝ))) *
        (if Odd (((n : ZMod (2 * M + 1)) * ((2 * K + 1 : ℕ) : ZMod (2 * M + 1))⁻¹).val)
          then (1 : ℝ) else -1) := by
  let p := 2 * M + 1
  let k := 2 * K + 1
  have hcop2 : Nat.Coprime 2 k := by rw [Nat.coprime_two_left]; exact ⟨K, rfl⟩
  have hcopp : Nat.Coprime p k :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by dsimp [k]; omega) (by dsimp [p, k]; omega))
  have hcop : Nat.Coprime (2 * p) k := hcop2.mul_left hcopp
  let u : ZMod k := ((2 * p : ℕ) : ZMod k)⁻¹
  have hu : ((2 * p : ℕ) : ZMod k) * u = 1 := ZMod.coe_mul_inv_eq_one (2 * p) hcop
  have hpu : (p : ZMod k) * (2 * u) = 1 := by
    calc
      (p : ZMod k) * (2 * u) = ((2 * p : ℕ) : ZMod k) * u := by push_cast; ring
      _ = 1 := hu
  let U : (ZMod k)ˣ := ⟨(p : ZMod k), 2 * u, hpu, (mul_comm _ _).trans hpu⟩
  have hshift :
      (∑ j ∈ range K, Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))) =
      ∑ j ∈ Ico 1 (K + 1), tanMod k ((U : ZMod k) * (j : ZMod k)) * halfSgn k (j : ZMod k) := by
    refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
    · intro _ _ _ _ h; omega
    · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj; exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjmem : j + 1 ∈ Ico 1 (K + 1) := mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
      rw [halfSgn_of_mem_Ico K (j + 1) hjmem, mul_one]
      change Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ)) =
        tanMod k ((p : ZMod k) * ((j + 1 : ℕ) : ZMod k))
      rw [← Nat.cast_mul, tanMod_natCast]
      push_cast
      congr 1
      ring
  rw [hshift, half_sum_unit_swap K U (tanMod k) (halfSgn k) (tanMod_neg k) (halfSgn_neg k ⟨K, rfl⟩)]
  rw [sum_odd_Ioc_eq_range]
  refine sum_bij (fun j _ => K - j) ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj; exact mem_range.mpr (by omega)
  · intro i hi j hj he
    obtain ⟨_, _⟩ := mem_Ico.mp hi
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    omega
  · intro s hs; have hsK := mem_range.mp hs
    exact ⟨K - s, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := mem_Ico.mp hj
    set s := K - j
    have hsK : s < K := by omega
    have hj_eq : j = K - s := by omega
    have h2j : (2 : ZMod k) * (j : ZMod k) = -((2 * s + 1 : ℕ) : ZMod k) := by
      have hNat : 2 * j + (2 * s + 1) = k := by dsimp [k]; omega
      have hZ := congrArg (fun a : ℕ => (a : ZMod k)) hNat
      rw [ZMod.natCast_self] at hZ
      push_cast at hZ ⊢
      linear_combination hZ
    have hmul : (↑(U⁻¹) : ZMod k) * (j : ZMod k) = -(u * ((2 * s + 1 : ℕ) : ZMod k)) := by
      change (2 * u) * (j : ZMod k) = -(u * ((2 * s + 1 : ℕ) : ZMod k))
      calc
        (2 * u) * (j : ZMod k) = u * ((2 : ZMod k) * (j : ZMod k)) := by ring
        _ = u * (-((2 * s + 1 : ℕ) : ZMod k)) := by rw [h2j]
        _ = -(u * ((2 * s + 1 : ℕ) : ZMod k)) := by ring
    have htan : tanMod k (j : ZMod k) =
        Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) := by
      rw [hj_eq]
      exact tanMod_sub_eq_cot K s hsK
    rw [htan, hmul, halfSgn_neg k ⟨K, rfl⟩,
      sign_reciprocity M K (2 * s + 1) hp hKM ⟨s, rfl⟩ (by omega) u hu]
    rfl

private lemma Btail_eq_bilinear (M : ℕ) (hp : (2 * M + 1).Prime) :
    2 *
      ∑ K ∈ Ico 15 M,
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
          ((2 * K + 1 : ℕ) : ℝ)) *
        ∑ j ∈ range K,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
            ((2 * K + 1 : ℕ) : ℝ)) =
    2 *
      ∑ k ∈ (Ioc 29 (2 * M)).filter Odd,
        (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
        ∑ n ∈ (Ioc 0 (k - 1)).filter Odd,
          Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k := by
  congr 1
  rw [sum_odd_Ioc_29_eq_Ico]
  apply sum_congr rfl
  intro K hK
  have hKM : K < M := (mem_Ico.mp hK).2
  rw [tan_sum_eq_cot_invSign M K hp hKM, show 2 * K + 1 - 1 = 2 * K by omega]
  rfl

private lemma bilinear_four_way_split (M : ℕ) (hM : 50000 ≤ M) :
    let p := 2 * M + 1
    let L := Nat.sqrt p
    let w1 (k : ℕ) : ℝ := Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ)
    let g (k n : ℕ) : ℝ := Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign p n k
    (∑ k ∈ (Ioc 29 (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) =
      (∑ k ∈ (Ioc 29 L).filter Odd, w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) +
      (∑ n ∈ (Ioc 0 L).filter Odd, ∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * g k n) +
      (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc L (min M (k - 1))).filter Odd, g k n) +
      (∑ k ∈ (Ioc M (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n) := by
  dsimp only
  set p := 2 * M + 1
  set L := Nat.sqrt p
  let w1 (k : ℕ) : ℝ := Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ)
  let g (k n : ℕ) : ℝ := Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign p n k
  have hL29 : 29 ≤ L := by
    have : 29 * 29 ≤ p := by dsimp [p]; omega
    exact Nat.le_sqrt.mpr this
  have hLM : L ≤ M := by
    have hlt : L < M + 1 := Nat.sqrt_lt'.mpr (by dsimp [p]; nlinarith)
    omega
  have hL2M : L ≤ 2 * M := by omega
  have hsplit_k :
      (∑ k ∈ (Ioc 29 (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) =
      (∑ k ∈ (Ioc 29 L).filter Odd, w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) +
      (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) := by
    have h := sum_Ioc_consecutive
      (fun k => if Odd k then w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n else 0) hL29 hL2M
    simpa only [sum_filter] using h.symm
  have hinner_split : ∀ k ∈ (Ioc L (2 * M)).filter Odd,
      (∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) =
      (∑ n ∈ (Ioc 0 L).filter Odd, g k n) +
      (∑ n ∈ (Ioc L (min M (k - 1))).filter Odd, g k n) +
      (∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n) := by
    intro k hk
    have hkL : L < k := (mem_Ioc.mp (mem_filter.mp hk).1).1
    have hLk : L ≤ k - 1 := by omega
    have h1 : (∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) =
        (∑ n ∈ (Ioc 0 L).filter Odd, g k n) + (∑ n ∈ (Ioc L (k - 1)).filter Odd, g k n) := by
      have h := sum_Ioc_consecutive (fun n => if Odd n then g k n else 0) (Nat.zero_le L) hLk
      simpa only [sum_filter] using h.symm
    rw [h1]
    by_cases hMk : M ≤ k - 1
    · rw [min_eq_left hMk]
      have h2 := sum_Ioc_consecutive (fun n => if Odd n then g k n else 0) hLM hMk
      simp only [← sum_filter] at h2
      linarith
    · have hkM : k - 1 ≤ M := by omega
      rw [min_eq_right hkM, Ioc_eq_empty_of_le hkM, filter_empty, sum_empty, add_zero]
  have hlarge :
      (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) =
      (∑ n ∈ (Ioc 0 L).filter Odd, ∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * g k n) +
      (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc L (min M (k - 1))).filter Odd, g k n) +
      (∑ k ∈ (Ioc M (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n) := by
    have hsum1 :
        (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc 0 (k - 1)).filter Odd, g k n) =
        (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc 0 L).filter Odd, g k n) +
        (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc L (min M (k - 1))).filter Odd, g k n) +
        (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n) := by
      calc
        _ = ∑ k ∈ (Ioc L (2 * M)).filter Odd,
              (w1 k * ∑ n ∈ (Ioc 0 L).filter Odd, g k n +
               w1 k * ∑ n ∈ (Ioc L (min M (k - 1))).filter Odd, g k n +
               w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n) := by
            apply sum_congr rfl
            intro k hk
            rw [hinner_split k hk]
            ring
        _ = _ := by rw [sum_add_distrib, sum_add_distrib]
    have hswap :
        (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc 0 L).filter Odd, g k n) =
        ∑ n ∈ (Ioc 0 L).filter Odd, ∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * g k n := by
      simp_rw [mul_sum]
      exact sum_comm
    have hcorner :
        (∑ k ∈ (Ioc L (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n) =
        ∑ k ∈ (Ioc M (2 * M)).filter Odd, w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n := by
      have h := sum_Ioc_consecutive
        (fun k => if Odd k then w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n else 0)
        hLM (show M ≤ 2 * M by omega)
      rw [← sum_filter, ← sum_filter, ← sum_filter] at h
      have hzero :
          (∑ k ∈ (Ioc L M).filter Odd, w1 k * ∑ n ∈ (Ioc M (k - 1)).filter Odd, g k n) = 0 := by
        apply sum_eq_zero
        intro k hk
        have hkM : k ≤ M := (mem_Ioc.mp (mem_filter.mp hk).1).2
        rw [Ioc_eq_empty_of_le (show k - 1 ≤ M by omega), filter_empty, sum_empty, mul_zero]
      rw [← h, hzero, zero_add]
    rw [hsum1, hswap, hcorner]
  rw [hsplit_k, hlarge]
  ring

private lemma cot_nonneg_and_le {x : ℝ} (hx1 : Real.pi / 4 ≤ x) (hx2 : x < Real.pi / 2) :
    0 ≤ Real.cot x ∧ Real.cot x ≤ Real.sqrt 2 * (Real.pi / 2 - x) := by
  have hpi := Real.pi_pos
  have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin x := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx2.le hx1
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsin_pos : 0 < Real.sin x := by linarith
  have hcos_nonneg : 0 ≤ Real.cos x :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hx2⟩).le
  have hcos_le : Real.cos x ≤ Real.pi / 2 - x := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le (by linarith)
  rw [Real.cot_eq_cos_div_sin]
  refine ⟨div_nonneg hcos_nonneg hsin_pos.le, ?_⟩
  rw [div_le_iff₀ hsin_pos]
  have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have h1 : (Real.pi / 2 - x) * 1 ≤ (Real.pi / 2 - x) * (Real.sqrt 2 * Real.sin x) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hsin_ge hsq2.le
    linarith
  linarith

private lemma sum_two_succ (d : ℕ) :
    ∑ r ∈ range d, (2 * ((r + 1 : ℕ) : ℝ)) = (d : ℝ) * ((d : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_sq_succ (D : ℕ) :
    ∑ s ∈ range D, (((s + 1 : ℕ) : ℝ) ^ 2) =
      (D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 6 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_mul_sq_succ (D : ℕ) :
    ∑ s ∈ range D, ((s : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) =
      (D : ℝ) * ((D : ℝ) - 1) * ((D : ℝ) + 1) * (3 * (D : ℝ) + 2) / 12 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_weighted_sq (D : ℕ) :
    ∑ r ∈ range D, (2 * ((r + 1 : ℕ) : ℝ) * (2 * ((D - r : ℕ) : ℝ)) ^ 2) =
      (2 / 3 : ℝ) * (D : ℝ) * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) + 2) := by
  have hrew :
      ∑ r ∈ range D, (2 * ((r + 1 : ℕ) : ℝ) * (2 * ((D - r : ℕ) : ℝ)) ^ 2) =
      8 * ∑ s ∈ range D, (((D : ℝ) - (s : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ 2) := by
    rw [mul_sum]
    refine sum_bij (fun r _ => D - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; have := mem_range.mp hr; exact mem_range.mpr (by omega)
    · intro r1 hr1 r2 hr2 he
      have := mem_range.mp hr1
      have := mem_range.mp hr2
      omega
    · intro s hs; have := mem_range.mp hs
      exact ⟨D - 1 - s, mem_range.mpr (by omega), by omega⟩
    · intro r hr
      have hrD := mem_range.mp hr
      have h1 : D - 1 - r + 1 = D - r := by omega
      have h2 : ((D - 1 - r : ℕ) : ℝ) = (D : ℝ) - 1 - (r : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [h1, h2]
      push_cast
      ring
  rw [hrew]
  have hsplit :
      ∑ s ∈ range D, (((D : ℝ) - (s : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ 2) =
      (D : ℝ) * (∑ s ∈ range D, (((s + 1 : ℕ) : ℝ) ^ 2)) -
      ∑ s ∈ range D, ((s : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    ring
  rw [hsplit, sum_sq_succ, sum_mul_sq_succ]
  ring

private lemma inner_corner_bound (M k : ℕ) (hM : 1 ≤ M) (hk_lo : M < k) (hk_hi : k ≤ 2 * M)
    (hk_odd : Odd k) :
    |∑ n ∈ (Ioc M (k - 1)).filter Odd,
      Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k| ≤
    (Real.sqrt 2 * Real.pi / (8 * (k : ℝ))) * ((k - M : ℕ) : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpi := Real.pi_pos
  have hterm : ∀ n ∈ (Ioc M (k - 1)).filter Odd,
      |Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k| ≤
      (Real.sqrt 2 * Real.pi / (2 * (k : ℝ))) * ((k - n : ℕ) : ℝ) := by
    intro n hn
    obtain ⟨hI, _⟩ := mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp hI
    have hx1 : Real.pi / 4 ≤ Real.pi * (n : ℝ) / (2 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h2n : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show k ≤ 2 * n by omega)
      nlinarith
    have hx2 : Real.pi * (n : ℝ) / (2 * (k : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hnk : (n : ℝ) < (k : ℝ) := by exact_mod_cast (show n < k by omega)
      nlinarith
    obtain ⟨hc_nn, hc_le⟩ := cot_nonneg_and_le hx1 hx2
    have hsig : |invSign (2 * M + 1) n k| = 1 := by
      unfold invSign
      split_ifs <;> norm_num
    rw [abs_mul, hsig, mul_one, abs_of_nonneg hc_nn]
    have hdiff : Real.pi / 2 - Real.pi * (n : ℝ) / (2 * (k : ℝ)) =
        Real.pi * ((k - n : ℕ) : ℝ) / (2 * (k : ℝ)) := by
      rw [Nat.cast_sub (by omega)]
      field_simp [ne_of_gt hk_pos]
    rw [hdiff] at hc_le
    calc
      Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ)))
          ≤ Real.sqrt 2 * (Real.pi * ((k - n : ℕ) : ℝ) / (2 * (k : ℝ))) := hc_le
      _ = (Real.sqrt 2 * Real.pi / (2 * (k : ℝ))) * ((k - n : ℕ) : ℝ) := by ring
  let d : ℕ := (k - M - 1) / 2
  have hsum_kn :
      ∑ n ∈ (Ioc M (k - 1)).filter Odd, ((k - n : ℕ) : ℝ) =
      ∑ r ∈ range d, (2 * ((r + 1 : ℕ) : ℝ)) := by
    refine sum_bij (fun n _ => (k - n) / 2 - 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hI, hnO⟩ := mem_filter.mp hn
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
      have hk2 := Nat.odd_iff.mp hk_odd
      have hn2 := Nat.odd_iff.mp hnO
      exact mem_range.mpr (by dsimp [d]; omega)
    · intro n1 hn1 n2 hn2 he
      obtain ⟨hI1, hnO1⟩ := mem_filter.mp hn1
      obtain ⟨hI2, hnO2⟩ := mem_filter.mp hn2
      obtain ⟨_, _⟩ := mem_Ioc.mp hI1
      obtain ⟨_, _⟩ := mem_Ioc.mp hI2
      have hk2 := Nat.odd_iff.mp hk_odd
      have h1 := Nat.odd_iff.mp hnO1
      have h2 := Nat.odd_iff.mp hnO2
      omega
    · intro r hr
      have hrd : r < d := mem_range.mp hr
      have hk2 := Nat.odd_iff.mp hk_odd
      refine ⟨k - 2 * (r + 1), mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [d] at hrd; omega, by omega⟩,
        Nat.odd_iff.mpr (by dsimp [d] at hrd; omega)⟩, by dsimp [d] at hrd; omega⟩
    · intro n hn
      obtain ⟨hI, hnO⟩ := mem_filter.mp hn
      obtain ⟨_, _⟩ := mem_Ioc.mp hI
      have hk2 := Nat.odd_iff.mp hk_odd
      have hn2 := Nat.odd_iff.mp hnO
      have hnat : k - n = 2 * ((k - n) / 2 - 1 + 1) := by omega
      exact_mod_cast hnat
  have hd_le : 4 * ((d : ℝ) * ((d : ℝ) + 1)) ≤ ((k - M : ℕ) : ℝ) ^ 2 := by
    have h2d : 2 * d + 1 ≤ k - M := by dsimp [d]; omega
    have h2dR : 2 * (d : ℝ) + 1 ≤ ((k - M : ℕ) : ℝ) := by exact_mod_cast h2d
    nlinarith
  calc
    |∑ n ∈ (Ioc M (k - 1)).filter Odd,
        Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k|
        ≤ ∑ n ∈ (Ioc M (k - 1)).filter Odd,
            |Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Ioc M (k - 1)).filter Odd,
          (Real.sqrt 2 * Real.pi / (2 * (k : ℝ))) * ((k - n : ℕ) : ℝ) :=
      sum_le_sum hterm
    _ = (Real.sqrt 2 * Real.pi / (2 * (k : ℝ))) *
          ∑ n ∈ (Ioc M (k - 1)).filter Odd, ((k - n : ℕ) : ℝ) := by rw [mul_sum]
    _ = (Real.sqrt 2 * Real.pi / (2 * (k : ℝ))) * ((d : ℝ) * ((d : ℝ) + 1)) := by
      rw [hsum_kn, sum_two_succ]
    _ ≤ (Real.sqrt 2 * Real.pi / (2 * (k : ℝ))) * (((k - M : ℕ) : ℝ) ^ 2 / 4) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (Real.sqrt 2 * Real.pi / (8 * (k : ℝ))) * ((k - M : ℕ) : ℝ) ^ 2 := by ring

private lemma corner_lower (M : ℕ) (hM : 50000 ≤ M) :
    -(1 / 32 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ≤
      2 *
        ∑ k ∈ (Ioc M (2 * M)).filter Odd,
          (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
          ∑ n ∈ (Ioc M (k - 1)).filter Odd,
            Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k := by
  let p := 2 * M + 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp [p]; positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hpi := Real.pi_pos
  have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have houter : ∀ k ∈ (Ioc M (2 * M)).filter Odd,
      |(Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ)) *
        ∑ n ∈ (Ioc M (k - 1)).filter Odd,
          Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign p n k| ≤
      (Real.pi ^ 2 / (8 * (p : ℝ) * (M : ℝ) ^ 2)) *
        (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) := by
    intro k hk
    obtain ⟨hI, hkO⟩ := mem_filter.mp hk
    obtain ⟨hk_lo, hk_hi⟩ := mem_Ioc.mp hI
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hx1 : Real.pi / 4 ≤ Real.pi * (k : ℝ) / (2 * (p : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h2k : (p : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show p ≤ 2 * k by dsimp [p]; omega)
      nlinarith
    have hx2 : Real.pi * (k : ℝ) / (2 * (p : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hkp : (k : ℝ) < (p : ℝ) := by exact_mod_cast (show k < p by dsimp [p]; omega)
      nlinarith
    obtain ⟨hc_nn, hc_le⟩ := cot_nonneg_and_le hx1 hx2
    have hdiff : Real.pi / 2 - Real.pi * (k : ℝ) / (2 * (p : ℝ)) =
        Real.pi * ((p - k : ℕ) : ℝ) / (2 * (p : ℝ)) := by
      rw [Nat.cast_sub (by dsimp [p]; omega)]
      field_simp [ne_of_gt hp_pos]
    rw [hdiff] at hc_le
    have hw1_nn : 0 ≤ Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ) :=
      div_nonneg hc_nn hk_pos.le
    have hw1_le : Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ) ≤
        (Real.sqrt 2 * Real.pi / (2 * (p : ℝ) * (k : ℝ))) * ((p - k : ℕ) : ℝ) := by
      calc
        Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ)
            ≤ (Real.sqrt 2 * (Real.pi * ((p - k : ℕ) : ℝ) / (2 * (p : ℝ)))) / (k : ℝ) :=
          div_le_div_of_nonneg_right hc_le hk_pos.le
        _ = (Real.sqrt 2 * Real.pi / (2 * (p : ℝ) * (k : ℝ))) * ((p - k : ℕ) : ℝ) := by ring
    have hin := inner_corner_bound M k (by omega) hk_lo hk_hi hkO
    have hk_ge_M : (M : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo.le
      nlinarith
    rw [abs_mul, abs_of_nonneg hw1_nn]
    calc
      _ ≤ ((Real.sqrt 2 * Real.pi / (2 * (p : ℝ) * (k : ℝ))) * ((p - k : ℕ) : ℝ)) *
            ((Real.sqrt 2 * Real.pi / (8 * (k : ℝ))) * ((k - M : ℕ) : ℝ) ^ 2) :=
        mul_le_mul hw1_le hin (abs_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.pi ^ 2 / (16 * (p : ℝ) * (k : ℝ) ^ 2)) *
            (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) := by ring
      _ = (Real.pi ^ 2 / (8 * (p : ℝ) * (k : ℝ) ^ 2)) *
            (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) := by
        rw [hsq2_sq]
        ring
      _ ≤ (Real.pi ^ 2 / (8 * (p : ℝ) * (M : ℝ) ^ 2)) *
            (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  let D : ℕ := M / 2
  have hsum_k :
      ∑ k ∈ (Ioc M (2 * M)).filter Odd, (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) ≤
      ∑ r ∈ range D, (2 * ((r + 1 : ℕ) : ℝ) * (2 * ((D - r : ℕ) : ℝ)) ^ 2) := by
    have hbij :
        ∑ k ∈ (Ioc M (2 * M)).filter Odd, (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) =
        ∑ r ∈ range D, ((2 * (r + 1) : ℕ) : ℝ) * ((M + 1 - 2 * (r + 1) : ℕ) : ℝ) ^ 2 := by
      refine sum_bij (fun k _ => (p - k) / 2 - 1) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hI, hkO⟩ := mem_filter.mp hk
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
        have hk2 := Nat.odd_iff.mp hkO
        exact mem_range.mpr (by dsimp [p, D]; omega)
      · intro k1 hk1 k2 hk2 he
        obtain ⟨hI1, hkO1⟩ := mem_filter.mp hk1
        obtain ⟨hI2, hkO2⟩ := mem_filter.mp hk2
        obtain ⟨_, _⟩ := mem_Ioc.mp hI1
        obtain ⟨_, _⟩ := mem_Ioc.mp hI2
        have h1 := Nat.odd_iff.mp hkO1
        have h2 := Nat.odd_iff.mp hkO2
        dsimp [p] at he
        omega
      · intro r hr
        have hrD : r < D := mem_range.mp hr
        refine ⟨p - 2 * (r + 1), mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [p, D] at hrD ⊢; omega,
          by dsimp [p, D] at hrD ⊢; omega⟩,
          Nat.odd_iff.mpr (by dsimp [p, D] at hrD ⊢; omega)⟩, by dsimp [p, D] at hrD ⊢; omega⟩
      · intro k hk
        obtain ⟨hI, hkO⟩ := mem_filter.mp hk
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
        have hk2 := Nat.odd_iff.mp hkO
        have e1 : p - k = 2 * ((p - k) / 2 - 1 + 1) := by dsimp [p]; omega
        have e2 : k - M = M + 1 - 2 * ((p - k) / 2 - 1 + 1) := by dsimp [p]; omega
        conv_lhs => rw [e1, e2]
    rw [hbij]
    apply sum_le_sum
    intro r hr
    have hrD : r < D := mem_range.mp hr
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hle : ((M + 1 - 2 * (r + 1) : ℕ) : ℝ) ≤ 2 * ((D - r : ℕ) : ℝ) := by
      have hnat : M + 1 - 2 * (r + 1) ≤ 2 * (D - r) := by dsimp [D]; omega
      exact_mod_cast hnat
    have hnn : (0 : ℝ) ≤ ((M + 1 - 2 * (r + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hD_bound :
      (2 / 3 : ℝ) * (D : ℝ) * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) + 2) ≤
        ((M : ℝ) + 2) ^ 4 / 24 := by
    have h2D : 2 * (D : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * D ≤ M by dsimp [D]; omega)
    have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
    have h1 : (D : ℝ) * ((D : ℝ) + 2) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (D : ℝ) * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) + 2) ≤ ((D : ℝ) + 1) ^ 4 := by
      have : 0 ≤ ((D : ℝ) + 1) ^ 2 := sq_nonneg _
      nlinarith
    have h3 : ((D : ℝ) + 1) ^ 4 ≤ (((M : ℝ) + 2) / 2) ^ 4 := by
      have hbase : (D : ℝ) + 1 ≤ ((M : ℝ) + 2) / 2 := by linarith
      exact pow_le_pow_left₀ (by linarith) hbase 4
    have h4 : (((M : ℝ) + 2) / 2) ^ 4 = ((M : ℝ) + 2) ^ 4 / 16 := by ring
    linarith
  have habs_inner :
      |∑ k ∈ (Ioc M (2 * M)).filter Odd,
        (Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ)) *
        ∑ n ∈ (Ioc M (k - 1)).filter Odd,
          Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign p n k| ≤
      (Real.pi ^ 2 / (192 * (p : ℝ) * (M : ℝ) ^ 2)) * ((M : ℝ) + 2) ^ 4 := by
    calc
      _ ≤ ∑ k ∈ (Ioc M (2 * M)).filter Odd,
            |(Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ)) *
              ∑ n ∈ (Ioc M (k - 1)).filter Odd,
                Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign p n k| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (Ioc M (2 * M)).filter Odd,
            (Real.pi ^ 2 / (8 * (p : ℝ) * (M : ℝ) ^ 2)) *
              (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) :=
        sum_le_sum houter
      _ = (Real.pi ^ 2 / (8 * (p : ℝ) * (M : ℝ) ^ 2)) *
            ∑ k ∈ (Ioc M (2 * M)).filter Odd, (((p - k : ℕ) : ℝ) * ((k - M : ℕ) : ℝ) ^ 2) := by
        rw [mul_sum]
      _ ≤ (Real.pi ^ 2 / (8 * (p : ℝ) * (M : ℝ) ^ 2)) *
            ((2 / 3 : ℝ) * (D : ℝ) * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← sum_weighted_sq D]
        exact hsum_k
      _ ≤ (Real.pi ^ 2 / (8 * (p : ℝ) * (M : ℝ) ^ 2)) * (((M : ℝ) + 2) ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left hD_bound (by positivity)
      _ = (Real.pi ^ 2 / (192 * (p : ℝ) * (M : ℝ) ^ 2)) * ((M : ℝ) + 2) ^ 4 := by ring
  have hM50 : (50000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hp2M : 2 * (M : ℝ) ≤ (p : ℝ) := by
    have : 2 * M ≤ p := by dsimp [p]; omega
    exact_mod_cast this
  have hratio : ((M : ℝ) + 2) ^ 4 ≤ (1001 / 1000 : ℝ) * ((M : ℝ) ^ 4) := by
    have h1 : (M : ℝ) + 2 ≤ (10001 / 10000 : ℝ) * (M : ℝ) := by linarith
    have h2 : ((M : ℝ) + 2) ^ 4 ≤ ((10001 / 10000 : ℝ) * (M : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by linarith) h1 4
    have h3 : ((10001 / 10000 : ℝ) ^ 4 : ℝ) ≤ 1001 / 1000 := by norm_num
    calc
      ((M : ℝ) + 2) ^ 4 ≤ (10001 / 10000 : ℝ) ^ 4 * (M : ℝ) ^ 4 := by
        simpa only [mul_pow] using h2
      _ ≤ (1001 / 1000 : ℝ) * (M : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg hM_pos.le 4)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have h1 : Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2 := pow_le_pow_left₀ hpi.le hpi_lt.le 2
    norm_num at h1 ⊢
    linarith
  have hfinal :
      2 * ((Real.pi ^ 2 / (192 * (p : ℝ) * (M : ℝ) ^ 2)) * ((M : ℝ) + 2) ^ 4) ≤
        (1 / 32 : ℝ) * (p : ℝ) := by
    have hM2_pos : 0 < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
    have hstep1 :
        2 * ((Real.pi ^ 2 / (192 * (p : ℝ) * (M : ℝ) ^ 2)) * ((M : ℝ) + 2) ^ 4) ≤
        (1001 / 96000 : ℝ) * Real.pi ^ 2 * ((M : ℝ) ^ 2 / (p : ℝ)) := by
      calc
        _ ≤ 2 * ((Real.pi ^ 2 / (192 * (p : ℝ) * (M : ℝ) ^ 2)) *
              ((1001 / 1000 : ℝ) * (M : ℝ) ^ 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (1001 / 96000 : ℝ) * Real.pi ^ 2 * ((M : ℝ) ^ 2 / (p : ℝ)) := by
          field_simp [ne_of_gt hp_pos, ne_of_gt hM_pos]
          ring
    have hM2p : (M : ℝ) ^ 2 / (p : ℝ) ≤ (p : ℝ) / 4 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    have hstep2 :
        (1001 / 96000 : ℝ) * Real.pi ^ 2 * ((M : ℝ) ^ 2 / (p : ℝ)) ≤
          (1001 / 384000 : ℝ) * Real.pi ^ 2 * (p : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hM2p (by positivity : (0 : ℝ) ≤ (1001 / 96000 : ℝ) * Real.pi ^ 2)
      linarith
    have hstep3 : (1001 / 384000 : ℝ) * Real.pi ^ 2 ≤ 1 / 32 := by nlinarith
    have hstep4 := mul_le_mul_of_nonneg_right hstep3 hp_pos.le
    linarith
  have hle :
      |2 * ∑ k ∈ (Ioc M (2 * M)).filter Odd,
        (Real.cot (Real.pi * (k : ℝ) / (2 * (p : ℝ))) / (k : ℝ)) *
        ∑ n ∈ (Ioc M (k - 1)).filter Odd,
          Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign p n k| ≤
      (1 / 32 : ℝ) * (p : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left habs_inner (by norm_num : (0 : ℝ) ≤ 2)).trans hfinal
  have hneg := (abs_le.mp hle).1
  simpa only [neg_mul] using hneg

end InversionAndCorner

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 M hp hM hmod
  rw [Btail_eq_bilinear M hp]
  have hsp := bilinear_four_way_split M hM
  dsimp only [invSign] at hsp
  have hmul :
      2 * ∑ k ∈ (Ioc 29 (2 * M)).filter Odd,
          (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
          ∑ n ∈ (Ioc 0 (k - 1)).filter Odd,
            Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k =
      2 * ∑ k ∈ (Ioc 29 (Nat.sqrt (2 * M + 1))).filter Odd,
          (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
          ∑ n ∈ (Ioc 0 (k - 1)).filter Odd,
            Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) *
            (if Odd (((n : ZMod (2 * M + 1)) * (k : ZMod (2 * M + 1))⁻¹).val) then (1 : ℝ) else -1) +
      2 * ∑ n ∈ (Ioc 0 (Nat.sqrt (2 * M + 1))).filter Odd,
          ∑ k ∈ (Ioc (Nat.sqrt (2 * M + 1)) (2 * M)).filter Odd,
            (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
            (Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) *
              (if Odd (((n : ZMod (2 * M + 1)) * (k : ZMod (2 * M + 1))⁻¹).val) then (1 : ℝ) else -1)) +
      2 * ∑ k ∈ (Ioc (Nat.sqrt (2 * M + 1)) (2 * M)).filter Odd,
          (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
          ∑ n ∈ (Ioc (Nat.sqrt (2 * M + 1)) (min M (k - 1))).filter Odd,
            Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) *
            (if Odd (((n : ZMod (2 * M + 1)) * (k : ZMod (2 * M + 1))⁻¹).val) then (1 : ℝ) else -1) +
      2 * ∑ k ∈ (Ioc M (2 * M)).filter Odd,
          (Real.cot (Real.pi * (k : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) / (k : ℝ)) *
          ∑ n ∈ (Ioc M (k - 1)).filter Odd,
            Real.cot (Real.pi * (n : ℝ) / (2 * (k : ℝ))) * invSign (2 * M + 1) n k := by
    dsimp only [invSign]
    rw [hsp]
    ring
  rw [hmul]
  have b1 := h1 M hp hM hmod
  have b2 := h2 M hp hM hmod
  have b3 := h3 M hp hM hmod
  have b4 := corner_lower M hM
  linarith

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H3_R1
