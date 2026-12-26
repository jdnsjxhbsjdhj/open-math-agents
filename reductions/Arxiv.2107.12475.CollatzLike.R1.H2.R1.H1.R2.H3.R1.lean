import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.

We extend the bounded verification window from 200000 to 28697814 (2 * 3 ^ 15) in the
fourteen residue classes modulo 162, and extend the infinite 3-adic valuation families
around 2 and 8 from 3-free part w <= 200 to w <= 1000.

For remaining exponents above 28697814, we prove shifted 3-adic lifting digit filters up
to 26 ternary digits above the valuations around 2 and 8 (plugging intermediate valuation
gaps at v >= 7 around 2 and v >= 9 around 8), deepen the low-digit filter to 18 digits,
deepen the leading-digit filter to 10 digits, and split the remaining 10xxx leading
prefixes into 100xx (H3) and 101xx (H4).
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

/-- Bounded exponents in (200000, 28697814] in the fourteen residue classes modulo 162. -/
def H1 : Prop :=
  ∀ n : ℕ, 200000 < n → n ≤ 28697814 →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Infinite 3-adic families around 2 and 8 with 3-free part at most 1000. -/
def H2 : Prop :=
  ∀ v w : ℕ, w ≤ 1000 → w % 3 ≠ 0 →
    (8 < 2 + 2 * (3 ^ v * w) → 2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w)))) ∧
    (8 < 8 + 2 * (3 ^ v * w) → 2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))))

/-- Remaining exponents above 28697814 whose leading ternary digits start with 100. -/
def H3 : Prop :=
  ∀ n : ℕ, 28697814 < n →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    1000 < w2 → 1000 < w8 →
    (∀ i < 18, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (3 ≤ v2 → w2 % 81 ∈ ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ)) →
    (7 ≤ v2 → ∀ i < 8, ((4843 * w2) % 3 ^ 8) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v2 → ∀ i < 15, ((8730973 * w2) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (25 ≤ v2 → ∀ i < 26, ((1141119909055 * w2) % 3 ^ 26) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < 6, ((127 * w8) % 729) / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v8 → ∀ i < 10, ((1585 * w8) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v8 → ∀ i < 15, ((13523806 * w8) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (25 ≤ v8 → ∀ i < 26, ((1859430986308 * w8) % 3 ^ 26) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({81, 82, 84, 85} : Finset ℕ) →
    (∀ i < 10, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 9)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Remaining exponents above 28697814 whose leading ternary digits start with 101. -/
def H4 : Prop :=
  ∀ n : ℕ, 28697814 < n →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    1000 < w2 → 1000 < w8 →
    (∀ i < 18, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (3 ≤ v2 → w2 % 81 ∈ ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ)) →
    (7 ≤ v2 → ∀ i < 8, ((4843 * w2) % 3 ^ 8) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v2 → ∀ i < 15, ((8730973 * w2) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (25 ≤ v2 → ∀ i < 26, ((1141119909055 * w2) % 3 ^ 26) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < 6, ((127 * w8) % 729) / 3 ^ i % 3 ≠ 2) →
    (9 ≤ v8 → ∀ i < 10, ((1585 * w8) % 3 ^ 10) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ v8 → ∀ i < 15, ((13523806 * w8) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (25 ≤ v8 → ∀ i < 26, ((1859430986308 * w8) % 3 ^ 26) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({90, 91, 93, 94} : Finset ℕ) →
    (∀ i < 10, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 9)) / 3 ^ i % 3 ≠ 2) →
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
  | v + 1 => unitStep v (reducedUnit v) % 3 ^ 26

private theorem fourPowStep (v u : ℕ) :
    (1 + 3 ^ (v + 1) * u) ^ 3 = 1 + 3 ^ (v + 2) * unitStep v u := by
  unfold unitStep
  rw [show 2 * v + 1 = v + (v + 1) by omega, pow_add 3 v (v + 1)]
  simp only [pow_succ]
  ring

private theorem fourPowUnit (v : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u ∧ u ≡ reducedUnit v [MOD 3 ^ 26] := by
  induction v with
  | zero => exact ⟨1, by norm_num, Nat.ModEq.refl _⟩
  | succ v ih =>
    obtain ⟨u, hpow, hu⟩ := ih
    refine ⟨unitStep v u, ?_, ?_⟩
    · rw [pow_succ 3 v, pow_mul, hpow, fourPowStep]
    · have hstep : unitStep v u ≡ unitStep v (reducedUnit v) [MOD 3 ^ 26] :=
        (hu.add ((Nat.ModEq.refl _).mul (hu.pow 2))).add
          ((Nat.ModEq.refl _).mul (hu.pow 3))
      exact hstep.trans (Nat.mod_modEq _ _).symm

private theorem reducedUnitModStable (k v0 : ℕ) (hk : k ≤ 26) (hv0 : v0 + 1 = k) :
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
    (hm : m < 3 ^ (v + 1)) (hk : k ≤ v + 1) (hk26 : k ≤ 26) (hi : i < k)
    (hc : (m * reducedUnit v) % 3 ^ k = c % 3 ^ k)
    (hdigit : ((c * w) % 3 ^ k) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (m * 4 ^ (3 ^ v * w)) := by
  obtain ⟨u, hu, hum26⟩ := fourPowUnit v
  have hum : u ≡ reducedUnit v [MOD 3 ^ k] := hum26.of_dvd (Nat.pow_dvd_pow 3 hk26)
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

private theorem coeff2Mod8 : (4 * reducedUnit 7) % 3 ^ 8 = 4843 % 3 ^ 8 := by
  decide +kernel

private theorem coeff2Mod15 : (4 * reducedUnit 14) % 3 ^ 15 = 8730973 % 3 ^ 15 := by
  decide +kernel

private theorem coeff2Mod26 :
    (4 * reducedUnit 25) % 3 ^ 26 = 1141119909055 % 3 ^ 26 := by
  decide +kernel

private theorem coeff8Mod10 : (256 * reducedUnit 9) % 3 ^ 10 = 1585 % 3 ^ 10 := by
  decide +kernel

private theorem coeff8Mod15 : (256 * reducedUnit 14) % 3 ^ 15 = 13523806 % 3 ^ 15 := by
  decide +kernel

private theorem coeff8Mod26 :
    (256 * reducedUnit 25) % 3 ^ 26 = 1859430986308 % 3 ^ 26 := by
  decide +kernel

theorem valDigit2_8 (v w i : ℕ) (hv : 7 ≤ v) (hi : i < 8)
    (hdigit : ((4843 * w) % 3 ^ 8) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 7) (Nat.le_succ_of_le hv)))
  have hc : (4 * reducedUnit v) % 3 ^ 8 = 4843 % 3 ^ 8 := by
    rw [Nat.mul_mod, reducedUnitModStable 8 7 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff2Mod8
  exact shiftedValDigit 4 v w 8 4843 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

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

theorem valDigit2_26 (v w i : ℕ) (hv : 25 ≤ v) (hi : i < 26)
    (hdigit : ((1141119909055 * w) % 3 ^ 26) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 25) (Nat.le_succ_of_le hv)))
  have hc : (4 * reducedUnit v) % 3 ^ 26 = 1141119909055 % 3 ^ 26 := by
    rw [Nat.mul_mod, reducedUnitModStable 26 25 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff2Mod26
  exact shiftedValDigit 4 v w 26 1141119909055 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem valDigit8_10 (v w i : ℕ) (hv : 9 ≤ v) (hi : i < 10)
    (hdigit : ((1585 * w) % 3 ^ 10) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 6 ≤ 9) (Nat.le_succ_of_le hv)))
  have hc : (256 * reducedUnit v) % 3 ^ 10 = 1585 % 3 ^ 10 := by
    rw [Nat.mul_mod, reducedUnitModStable 10 9 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff8Mod10
  exact shiftedValDigit 256 v w 10 1585 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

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

theorem valDigit8_26 (v w i : ℕ) (hv : 25 ≤ v) (hi : i < 26)
    (hdigit : ((1859430986308 * w) % 3 ^ 26) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6)
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 6 ≤ 25) (Nat.le_succ_of_le hv)))
  have hc : (256 * reducedUnit v) % 3 ^ 26 = 1859430986308 % 3 ^ 26 := by
    rw [Nat.mul_mod, reducedUnitModStable 26 25 (by decide) rfl v hv, ← Nat.mul_mod]
    exact coeff8Mod26
  exact shiftedValDigit 256 v w 26 1859430986308 i hm (Nat.succ_le_succ hv) (by decide) hi hc hdigit

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2.H3 := by
  intro hSmall hFam hLow hHigh n h200k hr _ _ _ hv2_4 hv2_15 hv8_6 hv8_15 hpref5
  by_cases hn : n ≤ 28697814
  · exact hSmall n h200k hn hr
  have hgt : 28697814 < n := Nat.lt_of_not_le hn
  have heven : n % 2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  let j2 : ℕ := (n - 2) / 2
  let v2 : ℕ := padicValNat 3 j2
  let w2 : ℕ := j2 / 3 ^ v2
  have hj2pos : j2 ≠ 0 := by dsimp only [j2]; omega
  have hfac2 : 3 ^ v2 * w2 = j2 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec2 : 2 + 2 * (3 ^ v2 * w2) = n := by rw [hfac2]; dsimp only [j2]; omega
  have hw2_3 : w2 % 3 ≠ 0 := threeFreeNotDiv3 hj2pos
  by_cases hw2 : w2 ≤ 1000
  · rw [← hdec2]
    exact (hFam v2 w2 hw2 hw2_3).1 (by omega)
  let j8 : ℕ := (n - 8) / 2
  let v8 : ℕ := padicValNat 3 j8
  let w8 : ℕ := j8 / 3 ^ v8
  have hj8pos : j8 ≠ 0 := by dsimp only [j8]; omega
  have hfac8 : 3 ^ v8 * w8 = j8 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec8 : 8 + 2 * (3 ^ v8 * w8) = n := by rw [hfac8]; dsimp only [j8]; omega
  have hw8_3 : w8 % 3 ≠ 0 := threeFreeNotDiv3 hj8pos
  by_cases hw8 : w8 ≤ 1000
  · rw [← hdec8]
    exact (hFam v8 w8 hw8 hw8_3).2 (by omega)
  by_contra hno
  have htail18 (i : ℕ) (_ : i < 18) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have hv2_8 (hv : 7 ≤ v2) (i : ℕ) (hi : i < 8)
      (hd : ((4843 * w2) % 3 ^ 8) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_8 v2 w2 i hv hi hd
  have hv2_26 (hv : 25 ≤ v2) (i : ℕ) (hi : i < 26)
      (hd : ((1141119909055 * w2) % 3 ^ 26) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_26 v2 w2 i hv hi hd
  have hv8_10 (hv : 9 ≤ v8) (i : ℕ) (hi : i < 10)
      (hd : ((1585 * w8) % 3 ^ 10) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_10 v8 w8 i hv hi hd
  have hv8_26 (hv : 25 ≤ v8) (i : ℕ) (hi : i < 26)
      (hd : ((1859430986308 * w8) % 3 ^ 26) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_26 v8 w8 i hv hi hd
  have htop10 (i : ℕ) (_ : i < 10)
      (hi : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 9)) / 3 ^ i % 3 = 2) : False := by
    apply hno
    apply digitTwo (i := (Nat.log 3 (2 ^ n) - 9) + i)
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
  · exact hno (hLow n hgt hr (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail18 hv2_4 hv2_8 hv2_15 hv2_26 hv8_6 hv8_10 hv8_15 hv8_26 hp3 htop10)
  · exact hno (hHigh n hgt hr (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail18 hv2_4 hv2_8 hv2_15 hv2_26 hv8_6 hv8_10 hv8_15 hv8_26 hp4 htop10)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1
