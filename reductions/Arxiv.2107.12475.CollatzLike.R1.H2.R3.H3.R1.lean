import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.

We extend the bounded verification window from 100000 to 9565938 (2 * 3 ^ 14),
extend the infinite 3-adic valuation families around 0 from w <= 81 to w <= 500,
and add the shifted 3-adic valuation families around 2 and 8 up to w <= 500.

For remaining exponents above 9565938, we prove 3-adic lifting digit filters up to
23 ternary digits above the valuation around 0, 2, and 8 (including intermediate
filters plugging the valuation gap between 7 and 13 around 0), deepen the low-digit
filter to 16 digits, deepen the leading-digit filter to 8 digits, and split the
remaining 10xxx leading prefixes into 100xx (H3) and 101xx (H4).
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)

/-- Bounded exponents in (100000, 9565938] in the sixteen residue classes modulo 162. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000 < n → n ≤ 9565938 →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Infinite 3-adic families around 0, 2, and 8 with 3-free part at most 500. -/
def H2 : Prop :=
  ∀ v w : ℕ, w ≤ 500 → w % 3 ≠ 0 →
    (8 < 2 * (3 ^ v * w) → 2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w)))) ∧
    (8 < 2 + 2 * (3 ^ v * w) → 2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w)))) ∧
    (8 < 8 + 2 * (3 ^ v * w) → 2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))))

/-- Remaining exponents above 9565938 whose leading ternary digits start with 100. -/
def H3 : Prop :=
  ∀ n : ℕ, 9565938 < n →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v0 := padicValNat 3 (n / 2)
    let w0 := n / 2 / 3 ^ v0
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    500 < w0 → 500 < w2 → 500 < w8 →
    (∀ i < 16, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (7 ≤ v0 → ∀ i < 8, ((2851 * w0) % 3 ^ 8) / 3 ^ i % 3 ≠ 2) →
    (11 ≤ v0 → ∀ i < 12, ((455560 * w0) % 3 ^ 12) / 3 ^ i % 3 ≠ 2) →
    (22 ≤ v0 → ∀ i < 23, ((73457824903 * w0) % 3 ^ 23) / 3 ^ i % 3 ≠ 2) →
    (3 ≤ v2 → w2 % 81 ∈ ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ)) →
    (22 ≤ v2 → ∀ i < 23, ((11401763131 * w2) % 3 ^ 23) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < 6, ((127 * w8) % 729) / 3 ^ i % 3 ≠ 2) →
    (22 ≤ v8 → ∀ i < 23, ((70710588595 * w8) % 3 ^ 23) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({81, 82, 84, 85} : Finset ℕ) →
    (∀ i < 8, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 7)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Remaining exponents above 9565938 whose leading ternary digits start with 101. -/
def H4 : Prop :=
  ∀ n : ℕ, 9565938 < n →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v0 := padicValNat 3 (n / 2)
    let w0 := n / 2 / 3 ^ v0
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    500 < w0 → 500 < w2 → 500 < w8 →
    (∀ i < 16, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (7 ≤ v0 → ∀ i < 8, ((2851 * w0) % 3 ^ 8) / 3 ^ i % 3 ≠ 2) →
    (11 ≤ v0 → ∀ i < 12, ((455560 * w0) % 3 ^ 12) / 3 ^ i % 3 ≠ 2) →
    (22 ≤ v0 → ∀ i < 23, ((73457824903 * w0) % 3 ^ 23) / 3 ^ i % 3 ≠ 2) →
    (3 ≤ v2 → w2 % 81 ∈ ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ)) →
    (22 ≤ v2 → ∀ i < 23, ((11401763131 * w2) % 3 ^ 23) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < 6, ((127 * w8) % 729) / 3 ^ i % 3 ≠ 2) →
    (22 ≤ v8 → ∀ i < 23, ((70710588595 * w8) % 3 ^ 23) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({90, 91, 93, 94} : Finset ℕ) →
    (∀ i < 8, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 7)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (2 ^ n)

theorem threeFreeNotDiv3 {j : ℕ} (hj : j ≠ 0) :
    (j / 3 ^ padicValNat 3 j) % 3 ≠ 0 := by
  intro h
  have hfac : 3 ^ padicValNat 3 j * (j / 3 ^ padicValNat 3 j) = j :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdiv : 3 ^ (padicValNat 3 j + 1) ∣ j := by
    conv_rhs => rw [← hfac]
    rw [pow_succ]
    exact mul_dvd_mul_left (3 ^ padicValNat 3 j) (Nat.dvd_of_mod_eq_zero h)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle : padicValNat 3 j + 1 ≤ padicValNat 3 j := (padicValNat_dvd_iff_le hj).mp hdiv
  omega

private def unitStep (v u : ℕ) : ℕ :=
  u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3

private def reducedUnit : ℕ → ℕ
  | 0 => 1
  | v + 1 => unitStep v (reducedUnit v) % 3 ^ 23

private theorem fourPowStep (v u : ℕ) :
    (1 + 3 ^ (v + 1) * u) ^ 3 = 1 + 3 ^ (v + 2) * unitStep v u := by
  unfold unitStep
  rw [show 2 * v + 1 = v + (v + 1) by omega, pow_add 3 v (v + 1)]
  simp only [pow_succ]
  ring

private theorem fourPowUnit (v : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u ∧ u ≡ reducedUnit v [MOD 3 ^ 23] := by
  induction v with
  | zero => exact ⟨1, by norm_num, Nat.ModEq.refl _⟩
  | succ v ih =>
    obtain ⟨u, hpow, hu⟩ := ih
    refine ⟨unitStep v u, ?_, ?_⟩
    · rw [pow_succ 3 v, pow_mul, hpow, fourPowStep]
    · have hstep : unitStep v u ≡ unitStep v (reducedUnit v) [MOD 3 ^ 23] :=
        (hu.add ((Nat.ModEq.refl _).mul (hu.pow 2))).add
          ((Nat.ModEq.refl _).mul (hu.pow 3))
      exact hstep.trans (Nat.mod_modEq _ _).symm

private theorem reducedUnitModStable (k v0 : ℕ) (hk : k ≤ 23) (hv0 : v0 + 1 = k) :
    ∀ v : ℕ, v0 ≤ v → reducedUnit v % 3 ^ k = reducedUnit v0 % 3 ^ k := by
  intro v hv
  induction v with
  | zero =>
    have h0 : v0 = 0 := by omega
    rw [h0]
  | succ v ih =>
    by_cases heq : v + 1 = v0
    · rw [heq]
    have hv' : v0 ≤ v := by omega
    rw [reducedUnit, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hk), unitStep]
    obtain ⟨a, ha⟩ := Nat.pow_dvd_pow 3 (show k ≤ v + 1 by omega)
    obtain ⟨b, hb⟩ := Nat.pow_dvd_pow 3 (show k ≤ 2 * v + 1 by omega)
    rw [ha, hb, mul_assoc, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    exact ih hv'

private theorem oneAddPow (a : ℕ) : ∀ w : ℕ, ∃ c, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := oneAddPow a w
    exact ⟨w + c + a * c, by rw [pow_succ, hc]; ring⟩

private theorem shiftedValDigit (m v w k c i : ℕ)
    (hm : m < 3 ^ (v + 1)) (hk : k ≤ v + 1) (hk23 : k ≤ 23) (hi : i < k)
    (hc : (m * reducedUnit v) % 3 ^ k = c % 3 ^ k)
    (hdigit : ((c * w) % 3 ^ k) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (m * 4 ^ (3 ^ v * w)) := by
  obtain ⟨u, hu, hum23⟩ := fourPowUnit v
  have hum : u ≡ reducedUnit v [MOD 3 ^ k] := hum23.of_dvd (Nat.pow_dvd_pow 3 hk23)
  let a : ℕ := 3 ^ (v + 1)
  obtain ⟨d, hd⟩ := oneAddPow (a * u) w
  let t : ℕ := m * u * w + a * (m * u ^ 2 * d)
  have he : m * 4 ^ (3 ^ v * w) = m + a * t := by
    rw [pow_mul, hu, show 3 ^ (v + 1) = a from rfl, hd]
    dsimp only [t]
    ring
  have hq : (m * 4 ^ (3 ^ v * w)) / a = t := by
    rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add]
  have hadvd : 3 ^ k ∣ a := Nat.pow_dvd_pow 3 hk
  have ht : t % 3 ^ k = (c * w) % 3 ^ k := by
    have hx : a * (m * u ^ 2 * d) ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr hadvd).mul (Nat.ModEq.refl (m * u ^ 2 * d))
    have hmu : m * u ≡ c [MOD 3 ^ k] :=
      ((Nat.ModEq.refl m).mul hum).trans hc
    have hmuw : m * u * w ≡ c * w [MOD 3 ^ k] := hmu.mul (Nat.ModEq.refl w)
    change t ≡ c * w [MOD 3 ^ k]
    simpa only [add_zero] using hmuw.add hx
  apply digitTwo (i := v + 1 + i)
  rw [pow_add, ← Nat.div_div_eq_div_mul, hq, digitModPow t k i hi, ht]
  exact hdigit

private theorem coeff0Mod8 : (1 * reducedUnit 7) % 3 ^ 8 = 2851 % 3 ^ 8 := by
  decide +kernel

private theorem coeff0Mod12 : (1 * reducedUnit 11) % 3 ^ 12 = 455560 % 3 ^ 12 := by
  decide +kernel

private theorem coeff0Mod15 : (1 * reducedUnit 14) % 3 ^ 15 = 5769970 % 3 ^ 15 := by
  decide +kernel

private theorem coeff0Mod23 :
    (1 * reducedUnit 22) % 3 ^ 23 = 73457824903 % 3 ^ 23 := by
  decide +kernel

private theorem coeff2Mod4 : (4 * reducedUnit 3) % 3 ^ 4 = 64 % 3 ^ 4 := by
  decide +kernel

private theorem coeff2Mod15 : (4 * reducedUnit 14) % 3 ^ 15 = 8730973 % 3 ^ 15 := by
  decide +kernel

private theorem coeff2Mod23 :
    (4 * reducedUnit 22) % 3 ^ 23 = 11401763131 % 3 ^ 23 := by
  decide +kernel

private theorem coeff8Mod6 : (256 * reducedUnit 5) % 3 ^ 6 = 127 % 3 ^ 6 := by
  decide +kernel

private theorem coeff8Mod15 :
    (256 * reducedUnit 14) % 3 ^ 15 = 13523806 % 3 ^ 15 := by
  decide +kernel

private theorem coeff8Mod23 :
    (256 * reducedUnit 22) % 3 ^ 23 = 70710588595 % 3 ^ 23 := by
  decide +kernel

theorem valDigit0_8 (v w i : ℕ) (hv : 7 ≤ v) (hi : i < 8)
    (hdigit : ((2851 * w) % 3 ^ 8) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 * (3 ^ v * w)) = 1 * 4 ^ (3 ^ v * w) := by
    rw [one_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  have hc : (1 * reducedUnit v) % 3 ^ 8 = 2851 % 3 ^ 8 := by
    rw [Nat.mul_mod, reducedUnitModStable 8 7 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff0Mod8
  exact shiftedValDigit 1 v w 8 2851 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit0_12 (v w i : ℕ) (hv : 11 ≤ v) (hi : i < 12)
    (hdigit : ((455560 * w) % 3 ^ 12) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 * (3 ^ v * w)) = 1 * 4 ^ (3 ^ v * w) := by
    rw [one_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  have hc : (1 * reducedUnit v) % 3 ^ 12 = 455560 % 3 ^ 12 := by
    rw [Nat.mul_mod, reducedUnitModStable 12 11 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff0Mod12
  exact shiftedValDigit 1 v w 12 455560 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit0_15 (v w i : ℕ) (hv : 14 ≤ v) (hi : i < 15)
    (hdigit : ((5769970 * w) % 3 ^ 15) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 * (3 ^ v * w)) = 1 * 4 ^ (3 ^ v * w) := by
    rw [one_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  have hc : (1 * reducedUnit v) % 3 ^ 15 = 5769970 % 3 ^ 15 := by
    rw [Nat.mul_mod, reducedUnitModStable 15 14 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff0Mod15
  exact shiftedValDigit 1 v w 15 5769970 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit0_23 (v w i : ℕ) (hv : 22 ≤ v) (hi : i < 23)
    (hdigit : ((73457824903 * w) % 3 ^ 23) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 * (3 ^ v * w)) = 1 * 4 ^ (3 ^ v * w) := by
    rw [one_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  have hc : (1 * reducedUnit v) % 3 ^ 23 = 73457824903 % 3 ^ 23 := by
    rw [Nat.mul_mod, reducedUnitModStable 23 22 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff0Mod23
  exact shiftedValDigit 1 v w 23 73457824903 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit2_4 (v w i : ℕ) (hv : 3 ≤ v) (hi : i < 4)
    (hdigit : ((64 * w) % 81) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_succ_of_le hv)))
  have hc : (4 * reducedUnit v) % 3 ^ 4 = 64 % 3 ^ 4 := by
    rw [Nat.mul_mod, reducedUnitModStable 4 3 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff2Mod4
  exact shiftedValDigit 4 v w 4 64 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit2_15 (v w i : ℕ) (hv : 14 ≤ v) (hi : i < 15)
    (hdigit : ((8730973 * w) % 3 ^ 15) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 14) (Nat.le_succ_of_le hv)))
  have hc : (4 * reducedUnit v) % 3 ^ 15 = 8730973 % 3 ^ 15 := by
    rw [Nat.mul_mod, reducedUnitModStable 15 14 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff2Mod15
  exact shiftedValDigit 4 v w 15 8730973 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit2_23 (v w i : ℕ) (hv : 22 ≤ v) (hi : i < 23)
    (hdigit : ((11401763131 * w) % 3 ^ 23) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 22) (Nat.le_succ_of_le hv)))
  have hc : (4 * reducedUnit v) % 3 ^ 23 = 11401763131 % 3 ^ 23 := by
    rw [Nat.mul_mod, reducedUnitModStable 23 22 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff2Mod23
  exact shiftedValDigit 4 v w 23 11401763131 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit8_6 (v w i : ℕ) (hv : 5 ≤ v) (hi : i < 6)
    (hdigit : ((127 * w) % 729) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6)
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hv))
  have hc : (256 * reducedUnit v) % 3 ^ 6 = 127 % 3 ^ 6 := by
    rw [Nat.mul_mod, reducedUnitModStable 6 5 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff8Mod6
  exact shiftedValDigit 256 v w 6 127 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit8_15 (v w i : ℕ) (hv : 14 ≤ v) (hi : i < 15)
    (hdigit : ((13523806 * w) % 3 ^ 15) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 6 ≤ 14) (Nat.le_succ_of_le hv)))
  have hc : (256 * reducedUnit v) % 3 ^ 15 = 13523806 % 3 ^ 15 := by
    rw [Nat.mul_mod, reducedUnitModStable 15 14 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff8Mod15
  exact shiftedValDigit 256 v w 15 13523806 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit8_23 (v w i : ℕ) (hv : 22 ≤ v) (hi : i < 23)
    (hdigit : ((70710588595 * w) % 3 ^ 23) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 6 ≤ 22) (Nat.le_succ_of_le hv)))
  have hc : (256 * reducedUnit v) % 3 ^ 23 = 70710588595 % 3 ^ 23 := by
    rw [Nat.mul_mod, reducedUnitModStable 23 22 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff8Mod23
  exact shiftedValDigit 256 v w 23 70710588595 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

private def w2Mod81Test (r : ℕ) : Prop :=
  r % 3 = 0 ∨ r ∈ ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ) ∨
    ∃ i ∈ Finset.range 4, ((64 * r) % 81) / 3 ^ i % 3 = 2

private theorem w2Mod81Cases (r : ℕ) (hr : r < 81) : w2Mod81Test r := by
  have ha : ∀ x ∈ Finset.range 41, w2Mod81Test x := by
    unfold w2Mod81Test
    decide +kernel
  have hb : ∀ x ∈ Finset.Icc 41 80, w2Mod81Test x := by
    unfold w2Mod81Test
    decide +kernel
  by_cases h : r < 41
  · exact ha r (Finset.mem_range.mpr h)
  · exact hb r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3.H3 := by
  intro hSmall hFam hLow hHigh n h100k hr _ _ _ hpref5
  by_cases hn : n ≤ 9565938
  · exact hSmall n h100k hn hr
  have hgt : 9565938 < n := Nat.lt_of_not_le hn
  have heven : n % 2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  let j0 : ℕ := n / 2
  let v0 : ℕ := padicValNat 3 j0
  let w0 : ℕ := j0 / 3 ^ v0
  have hj0pos : j0 ≠ 0 := by dsimp only [j0]; omega
  have hfac0 : 3 ^ v0 * w0 = j0 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec0 : 2 * (3 ^ v0 * w0) = n := by rw [hfac0]; dsimp only [j0]; omega
  have hw0_3 : w0 % 3 ≠ 0 := threeFreeNotDiv3 hj0pos
  by_cases hw0 : w0 ≤ 500
  · rw [← hdec0]
    exact (hFam v0 w0 hw0 hw0_3).1 (by omega)
  let j2 : ℕ := (n - 2) / 2
  let v2 : ℕ := padicValNat 3 j2
  let w2 : ℕ := j2 / 3 ^ v2
  have hj2pos : j2 ≠ 0 := by dsimp only [j2]; omega
  have hfac2 : 3 ^ v2 * w2 = j2 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec2 : 2 + 2 * (3 ^ v2 * w2) = n := by rw [hfac2]; dsimp only [j2]; omega
  have hw2_3 : w2 % 3 ≠ 0 := threeFreeNotDiv3 hj2pos
  by_cases hw2 : w2 ≤ 500
  · rw [← hdec2]
    exact (hFam v2 w2 hw2 hw2_3).2.1 (by omega)
  let j8 : ℕ := (n - 8) / 2
  let v8 : ℕ := padicValNat 3 j8
  let w8 : ℕ := j8 / 3 ^ v8
  have hj8pos : j8 ≠ 0 := by dsimp only [j8]; omega
  have hfac8 : 3 ^ v8 * w8 = j8 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec8 : 8 + 2 * (3 ^ v8 * w8) = n := by rw [hfac8]; dsimp only [j8]; omega
  have hw8_3 : w8 % 3 ≠ 0 := threeFreeNotDiv3 hj8pos
  by_cases hw8 : w8 ≤ 500
  · rw [← hdec8]
    exact (hFam v8 w8 hw8 hw8_3).2.2 (by omega)
  by_contra hno
  have htail16 (i : ℕ) (_ : i < 16) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have hv0_8 (hv : 7 ≤ v0) (i : ℕ) (hi : i < 8)
      (hd : ((2851 * w0) % 3 ^ 8) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_8 v0 w0 i hv hi hd
  have hv0_12 (hv : 11 ≤ v0) (i : ℕ) (hi : i < 12)
      (hd : ((455560 * w0) % 3 ^ 12) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_12 v0 w0 i hv hi hd
  have hv0_23 (hv : 22 ≤ v0) (i : ℕ) (hi : i < 23)
      (hd : ((73457824903 * w0) % 3 ^ 23) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_23 v0 w0 i hv hi hd
  have hv2_4 (hv : 3 ≤ v2) : w2 % 81 ∈ ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ) := by
    rcases w2Mod81Cases (w2 % 81) (Nat.mod_lt _ (by decide)) with h0 | hmem | ⟨i, hi, hdig⟩
    · exfalso; apply hw2_3; omega
    · exact hmem
    · exfalso
      apply hno
      rw [← hdec2]
      have hd : ((64 * w2) % 81) / 3 ^ i % 3 = 2 := by
        rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hdig
      exact valDigit2_4 v2 w2 i hv (Finset.mem_range.mp hi) hd
  have hv2_23 (hv : 22 ≤ v2) (i : ℕ) (hi : i < 23)
      (hd : ((11401763131 * w2) % 3 ^ 23) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_23 v2 w2 i hv hi hd
  have hv8_6 (hv : 5 ≤ v8) (i : ℕ) (hi : i < 6)
      (hd : ((127 * w8) % 729) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_6 v8 w8 i hv hi hd
  have hv8_23 (hv : 22 ≤ v8) (i : ℕ) (hi : i < 23)
      (hd : ((70710588595 * w8) % 3 ^ 23) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_23 v8 w8 i hv hi hd
  have htop8 (i : ℕ) (_ : i < 8)
      (hi : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 7)) / 3 ^ i % 3 = 2) : False := by
    apply hno
    apply digitTwo (i := (Nat.log 3 (2 ^ n) - 7) + i)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact hi
  have hsplit :
      (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({81, 82, 84, 85} : Finset ℕ) ∨
      (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({90, 91, 93, 94} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpref5 ⊢
    rcases hpref5 with h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rcases hsplit with hp3 | hp4
  · exact hno (hLow n hgt hr (Nat.lt_of_not_ge hw0) (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail16 hv0_8 hv0_12 hv0_23 hv2_4 hv2_23 hv8_6 hv8_23 hp3 htop8)
  · exact hno (hHigh n hgt hr (Nat.lt_of_not_ge hw0) (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail16 hv0_8 hv0_12 hv0_23 hv2_4 hv2_23 hv8_6 hv8_23 hp4 htop8)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
