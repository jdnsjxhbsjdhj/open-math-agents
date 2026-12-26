import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.

We extend the bounded verification window from 86093442 (2 * 3 ^ 16) to
258280326 (2 * 3 ^ 17) in the sixteen residue classes modulo 162, and extend
the infinite 3-adic valuation families around 0, 2, and 8 from 3-free part
w <= 5000 to w <= 19500 (for which n > 258280326 forces valuation v >= 9).

For remaining exponents above 258280326, we prove 3-adic lifting digit filters
up to 40 ternary digits above the valuations around 0, 2, and 8 (adding
intermediate 20-digit and 25-digit levels alongside the 10-, 15-, and 30-digit
levels), deepen the low-digit filter to 24 digits, deepen the leading-digit
filter to 16 digits, and split the remaining 1000x leading prefixes into
10000x (243, 244 in H3) and 10001x (246, 247 in H4).
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
  (threeFreeNotDiv3 valDigit0_15 valDigit2_15 valDigit8_15)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1
  (valDigit0_10 valDigit0_20 valDigit0_30
   valDigit2_8 valDigit2_10 valDigit2_20 valDigit2_30
   valDigit8_10 valDigit8_20 valDigit8_30)

/-- Bounded exponents in (86093442, 258280326] in the sixteen residue classes modulo 162. -/
def H1 : Prop :=
  ∀ n : ℕ, 86093442 < n → n ≤ 258280326 →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Infinite 3-adic families around 0, 2, and 8 with v >= 9 and 5000 < w <= 19500. -/
def H2 : Prop :=
  ∀ v w : ℕ, 9 ≤ v → 5000 < w → w ≤ 19500 → w % 3 ≠ 0 →
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) ∧
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) ∧
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w)))

/-- Remaining exponents above 258280326 whose leading ternary digits start with 10000. -/
def H3 : Prop :=
  ∀ n : ℕ, 258280326 < n →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v0 := padicValNat 3 (n / 2)
    let w0 := n / 2 / 3 ^ v0
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    19500 < w0 → 19500 < w2 → 19500 < w8 →
    (∀ i < 24, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v0 → ∀ i < 10, ((42217 * w0) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v0 → ∀ i < 15, ((5769970 * w0) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (19 ≤ v0 → ∀ i < 20, ((235352482 * w0) % 3 ^ 20) / 3 ^ i % 3 ≠ 2) →
    (24 ≤ v0 → ∀ i < 25, ((73457824903 * w0) % 3 ^ 25) / 3 ^ i % 3 ≠ 2) →
    (29 ≤ v0 → ∀ i < 30, ((28881270545965 * w0) % 3 ^ 30) / 3 ^ i % 3 ≠ 2) →
    (39 ≤ v0 → ∀ i < 40, ((7397285475167095237 * w0) % 3 ^ 40) / 3 ^ i % 3 ≠ 2) →
    (7 ≤ v2 → ∀ i < 8, ((4843 * w2) % 3 ^ 8) / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v2 → ∀ i < 10, ((50770 * w2) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v2 → ∀ i < 15, ((8730973 * w2) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (19 ≤ v2 → ∀ i < 20, ((941409928 * w2) % 3 ^ 20) / 3 ^ i % 3 ≠ 2) →
    (24 ≤ v2 → ∀ i < 25, ((293831299612 * w2) % 3 ^ 25) / 3 ^ i % 3 ≠ 2) →
    (29 ≤ v2 → ∀ i < 30, ((115525082183860 * w2) % 3 ^ 30) / 3 ^ i % 3 ≠ 2) →
    (39 ≤ v2 → ∀ i < 40, ((5273810982554523346 * w2) % 3 ^ 40) / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v8 → ∀ i < 10, ((1585 * w8) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v8 → ∀ i < 15, ((13523806 * w8) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (19 ≤ v8 → ∀ i < 20, ((974900575 * w8) % 3 ^ 20) / 3 ^ i % 3 ≠ 2) →
    (24 ≤ v8 → ∀ i < 25, ((164853767422 * w8) % 3 ^ 25) / 3 ^ i % 3 ≠ 2) →
    (29 ≤ v8 → ∀ i < 30, ((187415636454325 * w8) % 3 ^ 30) / 3 ^ i % 3 ≠ 2) →
    (39 ≤ v8 → ∀ i < 40, ((9266935488952416517 * w8) % 3 ^ 40) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 5)) ∈ ({243, 244} : Finset ℕ) →
    (∀ i < 16, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 15)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Remaining exponents above 258280326 whose leading ternary digits start with 10001. -/
def H4 : Prop :=
  ∀ n : ℕ, 258280326 < n →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v0 := padicValNat 3 (n / 2)
    let w0 := n / 2 / 3 ^ v0
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    19500 < w0 → 19500 < w2 → 19500 < w8 →
    (∀ i < 24, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v0 → ∀ i < 10, ((42217 * w0) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v0 → ∀ i < 15, ((5769970 * w0) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (19 ≤ v0 → ∀ i < 20, ((235352482 * w0) % 3 ^ 20) / 3 ^ i % 3 ≠ 2) →
    (24 ≤ v0 → ∀ i < 25, ((73457824903 * w0) % 3 ^ 25) / 3 ^ i % 3 ≠ 2) →
    (29 ≤ v0 → ∀ i < 30, ((28881270545965 * w0) % 3 ^ 30) / 3 ^ i % 3 ≠ 2) →
    (39 ≤ v0 → ∀ i < 40, ((7397285475167095237 * w0) % 3 ^ 40) / 3 ^ i % 3 ≠ 2) →
    (7 ≤ v2 → ∀ i < 8, ((4843 * w2) % 3 ^ 8) / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v2 → ∀ i < 10, ((50770 * w2) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v2 → ∀ i < 15, ((8730973 * w2) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (19 ≤ v2 → ∀ i < 20, ((941409928 * w2) % 3 ^ 20) / 3 ^ i % 3 ≠ 2) →
    (24 ≤ v2 → ∀ i < 25, ((293831299612 * w2) % 3 ^ 25) / 3 ^ i % 3 ≠ 2) →
    (29 ≤ v2 → ∀ i < 30, ((115525082183860 * w2) % 3 ^ 30) / 3 ^ i % 3 ≠ 2) →
    (39 ≤ v2 → ∀ i < 40, ((5273810982554523346 * w2) % 3 ^ 40) / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v8 → ∀ i < 10, ((1585 * w8) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v8 → ∀ i < 15, ((13523806 * w8) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (19 ≤ v8 → ∀ i < 20, ((974900575 * w8) % 3 ^ 20) / 3 ^ i % 3 ≠ 2) →
    (24 ≤ v8 → ∀ i < 25, ((164853767422 * w8) % 3 ^ 25) / 3 ^ i % 3 ≠ 2) →
    (29 ≤ v8 → ∀ i < 30, ((187415636454325 * w8) % 3 ^ 30) / 3 ^ i % 3 ≠ 2) →
    (39 ≤ v8 → ∀ i < 40, ((9266935488952416517 * w8) % 3 ^ 40) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 5)) ∈ ({246, 247} : Finset ℕ) →
    (∀ i < 16, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 15)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (2 ^ n)

theorem val_ge_nine_of_bound {s v w n : ℕ} (hs : s ≤ 8) (hw : w ≤ 19500)
    (hgt : 258280326 < n) (hdec : s + 2 * (3 ^ v * w) = n) : 9 ≤ v := by
  by_contra hv
  have hpow : 3 ^ v ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  have h38 : 3 ^ 8 = 6561 := by norm_num
  have hmul : 3 ^ v * w ≤ 6561 * 19500 := Nat.mul_le_mul (h38 ▸ hpow) hw
  omega

private def unitStep (v u : ℕ) : ℕ :=
  u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3

private def reducedUnit : ℕ → ℕ
  | 0 => 1
  | v + 1 => unitStep v (reducedUnit v) % 3 ^ 40

private theorem fourPowStep (v u : ℕ) :
    (1 + 3 ^ (v + 1) * u) ^ 3 = 1 + 3 ^ (v + 2) * unitStep v u := by
  unfold unitStep
  rw [show 2 * v + 1 = v + (v + 1) by omega, pow_add 3 v (v + 1)]
  simp only [pow_succ]
  ring

private theorem fourPowUnit (v : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u ∧ u ≡ reducedUnit v [MOD 3 ^ 40] := by
  induction v with
  | zero => exact ⟨1, by norm_num, Nat.ModEq.refl _⟩
  | succ v ih =>
    obtain ⟨u, hpow, hu⟩ := ih
    refine ⟨unitStep v u, ?_, ?_⟩
    · rw [pow_succ 3 v, pow_mul, hpow, fourPowStep]
    · have hstep : unitStep v u ≡ unitStep v (reducedUnit v) [MOD 3 ^ 40] :=
        (hu.add ((Nat.ModEq.refl _).mul (hu.pow 2))).add
          ((Nat.ModEq.refl _).mul (hu.pow 3))
      exact hstep.trans (Nat.mod_modEq _ _).symm

private theorem reducedUnitModStable (k v0 : ℕ) (hk : k ≤ 40) (hv0 : v0 + 1 = k) :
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
    (hm : m < 3 ^ (v + 1)) (hk : k ≤ v + 1) (hk40 : k ≤ 40) (hi : i < k)
    (hc : (m * reducedUnit v) % 3 ^ k = c % 3 ^ k)
    (hdigit : ((c * w) % 3 ^ k) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (m * 4 ^ (3 ^ v * w)) := by
  obtain ⟨u, hu, hum40⟩ := fourPowUnit v
  have hum : u ≡ reducedUnit v [MOD 3 ^ k] := hum40.of_dvd (Nat.pow_dvd_pow 3 hk40)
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

private theorem coeff0Mod25 :
    (1 * reducedUnit 24) % 3 ^ 25 = 73457824903 % 3 ^ 25 := by
  decide +kernel

private theorem coeff0Mod40 :
    (1 * reducedUnit 39) % 3 ^ 40 = 7397285475167095237 % 3 ^ 40 := by
  decide +kernel

private theorem coeff2Mod25 :
    (4 * reducedUnit 24) % 3 ^ 25 = 293831299612 % 3 ^ 25 := by
  decide +kernel

private theorem coeff2Mod40 :
    (4 * reducedUnit 39) % 3 ^ 40 = 5273810982554523346 % 3 ^ 40 := by
  decide +kernel

private theorem coeff8Mod25 :
    (256 * reducedUnit 24) % 3 ^ 25 = 164853767422 % 3 ^ 25 := by
  decide +kernel

private theorem coeff8Mod40 :
    (256 * reducedUnit 39) % 3 ^ 40 = 9266935488952416517 % 3 ^ 40 := by
  decide +kernel

theorem valDigit0_25 (v w i : ℕ) (hv : 24 ≤ v) (hi : i < 25)
    (hdigit : ((73457824903 * w) % 3 ^ 25) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 * (3 ^ v * w)) = 1 * 4 ^ (3 ^ v * w) := by
    rw [one_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  have hc : (1 * reducedUnit v) % 3 ^ 25 = 73457824903 % 3 ^ 25 := by
    rw [Nat.mul_mod, reducedUnitModStable 25 24 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff0Mod25
  exact shiftedValDigit 1 v w 25 73457824903 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit0_40 (v w i : ℕ) (hv : 39 ≤ v) (hi : i < 40)
    (hdigit : ((7397285475167095237 * w) % 3 ^ 40) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 * (3 ^ v * w)) = 1 * 4 ^ (3 ^ v * w) := by
    rw [one_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  have hc : (1 * reducedUnit v) % 3 ^ 40 = 7397285475167095237 % 3 ^ 40 := by
    rw [Nat.mul_mod, reducedUnitModStable 40 39 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff0Mod40
  exact shiftedValDigit 1 v w 40 7397285475167095237 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit2_25 (v w i : ℕ) (hv : 24 ≤ v) (hi : i < 25)
    (hdigit : ((293831299612 * w) % 3 ^ 25) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 24) (Nat.le_succ_of_le hv)))
  have hc : (4 * reducedUnit v) % 3 ^ 25 = 293831299612 % 3 ^ 25 := by
    rw [Nat.mul_mod, reducedUnitModStable 25 24 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff2Mod25
  exact shiftedValDigit 4 v w 25 293831299612 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit2_40 (v w i : ℕ) (hv : 39 ≤ v) (hi : i < 40)
    (hdigit : ((5273810982554523346 * w) % 3 ^ 40) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 39) (Nat.le_succ_of_le hv)))
  have hc : (4 * reducedUnit v) % 3 ^ 40 = 5273810982554523346 % 3 ^ 40 := by
    rw [Nat.mul_mod, reducedUnitModStable 40 39 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff2Mod40
  exact shiftedValDigit 4 v w 40 5273810982554523346 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit8_25 (v w i : ℕ) (hv : 24 ≤ v) (hi : i < 25)
    (hdigit : ((164853767422 * w) % 3 ^ 25) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 6 ≤ 24) (Nat.le_succ_of_le hv)))
  have hc : (256 * reducedUnit v) % 3 ^ 25 = 164853767422 % 3 ^ 25 := by
    rw [Nat.mul_mod, reducedUnitModStable 25 24 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff8Mod25
  exact shiftedValDigit 256 v w 25 164853767422 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit8_40 (v w i : ℕ) (hv : 39 ≤ v) (hi : i < 40)
    (hdigit : ((9266935488952416517 * w) % 3 ^ 40) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 6 ≤ 39) (Nat.le_succ_of_le hv)))
  have hc : (256 * reducedUnit v) % 3 ^ 40 = 9266935488952416517 % 3 ^ 40 := by
    rw [Nat.mul_mod, reducedUnitModStable 40 39 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff8Mod40
  exact shiftedValDigit 256 v w 40 9266935488952416517 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1.H3 := by
  intro hSmall hFam hLow hHigh n h86m hr
  dsimp only
  intro hw0_5k hw2_5k hw8_5k _ _ _ _ _ _ _ _ _ _ hpref5 _
  by_cases hn : n ≤ 258280326
  · exact hSmall n h86m hn hr
  have hgt : 258280326 < n := Nat.lt_of_not_le hn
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
  by_cases hw0 : w0 ≤ 19500
  · have hv0 : 9 ≤ v0 := val_ge_nine_of_bound (s := 0) (by decide) hw0 hgt (by omega)
    rw [← hdec0]
    exact (hFam v0 w0 hv0 hw0_5k hw0 hw0_3).1
  let j2 : ℕ := (n - 2) / 2
  let v2 : ℕ := padicValNat 3 j2
  let w2 : ℕ := j2 / 3 ^ v2
  have hj2pos : j2 ≠ 0 := by dsimp only [j2]; omega
  have hfac2 : 3 ^ v2 * w2 = j2 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec2 : 2 + 2 * (3 ^ v2 * w2) = n := by rw [hfac2]; dsimp only [j2]; omega
  have hw2_3 : w2 % 3 ≠ 0 := threeFreeNotDiv3 hj2pos
  by_cases hw2 : w2 ≤ 19500
  · have hv2 : 9 ≤ v2 := val_ge_nine_of_bound (s := 2) (by decide) hw2 hgt hdec2
    rw [← hdec2]
    exact (hFam v2 w2 hv2 hw2_5k hw2 hw2_3).2.1
  let j8 : ℕ := (n - 8) / 2
  let v8 : ℕ := padicValNat 3 j8
  let w8 : ℕ := j8 / 3 ^ v8
  have hj8pos : j8 ≠ 0 := by dsimp only [j8]; omega
  have hfac8 : 3 ^ v8 * w8 = j8 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec8 : 8 + 2 * (3 ^ v8 * w8) = n := by rw [hfac8]; dsimp only [j8]; omega
  have hw8_3 : w8 % 3 ≠ 0 := threeFreeNotDiv3 hj8pos
  by_cases hw8 : w8 ≤ 19500
  · have hv8 : 9 ≤ v8 := val_ge_nine_of_bound (s := 8) (by decide) hw8 hgt hdec8
    rw [← hdec8]
    exact (hFam v8 w8 hv8 hw8_5k hw8 hw8_3).2.2
  by_contra hno
  have htail24 (i : ℕ) (_ : i < 24) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have hv0_10 (hv : 9 ≤ v0) (i : ℕ) (hi : i < 10)
      (hd : ((42217 * w0) % 3 ^ 10) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_10 v0 w0 i hv hi hd
  have hv0_15 (hv : 14 ≤ v0) (i : ℕ) (hi : i < 15)
      (hd : ((5769970 * w0) % 3 ^ 15) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_15 v0 w0 i hv hi hd
  have hv0_20 (hv : 19 ≤ v0) (i : ℕ) (hi : i < 20)
      (hd : ((235352482 * w0) % 3 ^ 20) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_20 v0 w0 i hv hi hd
  have hv0_25 (hv : 24 ≤ v0) (i : ℕ) (hi : i < 25)
      (hd : ((73457824903 * w0) % 3 ^ 25) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_25 v0 w0 i hv hi hd
  have hv0_30 (hv : 29 ≤ v0) (i : ℕ) (hi : i < 30)
      (hd : ((28881270545965 * w0) % 3 ^ 30) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_30 v0 w0 i hv hi hd
  have hv0_40 (hv : 39 ≤ v0) (i : ℕ) (hi : i < 40)
      (hd : ((7397285475167095237 * w0) % 3 ^ 40) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec0]; exact valDigit0_40 v0 w0 i hv hi hd
  have hv2_8 (hv : 7 ≤ v2) (i : ℕ) (hi : i < 8)
      (hd : ((4843 * w2) % 3 ^ 8) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_8 v2 w2 i hv hi hd
  have hv2_10 (hv : 9 ≤ v2) (i : ℕ) (hi : i < 10)
      (hd : ((50770 * w2) % 3 ^ 10) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_10 v2 w2 i hv hi hd
  have hv2_15 (hv : 14 ≤ v2) (i : ℕ) (hi : i < 15)
      (hd : ((8730973 * w2) % 3 ^ 15) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_15 v2 w2 i hv hi hd
  have hv2_20 (hv : 19 ≤ v2) (i : ℕ) (hi : i < 20)
      (hd : ((941409928 * w2) % 3 ^ 20) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_20 v2 w2 i hv hi hd
  have hv2_25 (hv : 24 ≤ v2) (i : ℕ) (hi : i < 25)
      (hd : ((293831299612 * w2) % 3 ^ 25) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_25 v2 w2 i hv hi hd
  have hv2_30 (hv : 29 ≤ v2) (i : ℕ) (hi : i < 30)
      (hd : ((115525082183860 * w2) % 3 ^ 30) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_30 v2 w2 i hv hi hd
  have hv2_40 (hv : 39 ≤ v2) (i : ℕ) (hi : i < 40)
      (hd : ((5273810982554523346 * w2) % 3 ^ 40) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_40 v2 w2 i hv hi hd
  have hv8_10 (hv : 9 ≤ v8) (i : ℕ) (hi : i < 10)
      (hd : ((1585 * w8) % 3 ^ 10) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_10 v8 w8 i hv hi hd
  have hv8_15 (hv : 14 ≤ v8) (i : ℕ) (hi : i < 15)
      (hd : ((13523806 * w8) % 3 ^ 15) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_15 v8 w8 i hv hi hd
  have hv8_20 (hv : 19 ≤ v8) (i : ℕ) (hi : i < 20)
      (hd : ((974900575 * w8) % 3 ^ 20) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_20 v8 w8 i hv hi hd
  have hv8_25 (hv : 24 ≤ v8) (i : ℕ) (hi : i < 25)
      (hd : ((164853767422 * w8) % 3 ^ 25) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_25 v8 w8 i hv hi hd
  have hv8_30 (hv : 29 ≤ v8) (i : ℕ) (hi : i < 30)
      (hd : ((187415636454325 * w8) % 3 ^ 30) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_30 v8 w8 i hv hi hd
  have hv8_40 (hv : 39 ≤ v8) (i : ℕ) (hi : i < 40)
      (hd : ((9266935488952416517 * w8) % 3 ^ 40) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_40 v8 w8 i hv hi hd
  have htop16 (i : ℕ) (_ : i < 16)
      (hi : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 15)) / 3 ^ i % 3 = 2) : False := by
    apply hno
    apply digitTwo (i := (Nat.log 3 (2 ^ n) - 15) + i)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact hi
  have hlog5 : 5 ≤ Nat.log 3 (2 ^ n) := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      3 ^ 5 ≤ 2 ^ 8 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hq6div : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 5)) / 3 =
      2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2
    omega
  have hq6mod : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 5)) % 3 ≠ 2 := by
    intro h2
    exact hno (digitTwo h2)
  have hsplit :
      (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 5)) ∈ ({243, 244} : Finset ℕ) ∨
      (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 5)) ∈ ({246, 247} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpref5 ⊢
    rcases hpref5 with h81 | h82
    · left
      omega
    · right
      omega
  rcases hsplit with hp3 | hp4
  · exact hno (hLow n hgt hr (Nat.lt_of_not_ge hw0) (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail24 hv0_10 hv0_15 hv0_20 hv0_25 hv0_30 hv0_40
      hv2_8 hv2_10 hv2_15 hv2_20 hv2_25 hv2_30 hv2_40
      hv8_10 hv8_15 hv8_20 hv8_25 hv8_30 hv8_40 hp3 htop16)
  · exact hno (hHigh n hgt hr (Nat.lt_of_not_ge hw0) (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail24 hv0_10 hv0_15 hv0_20 hv0_25 hv0_30 hv0_40
      hv2_8 hv2_10 hv2_15 hv2_20 hv2_25 hv2_30 hv2_40
      hv8_10 hv8_15 hv8_20 hv8_25 hv8_30 hv8_40 hp4 htop16)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1
