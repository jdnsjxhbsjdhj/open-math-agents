import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H3.

We extend the bounded verification window from 774840978 (2 * 3 ^ 18) to
2324522934 (2 * 3 ^ 19) in the fourteen residue classes modulo 162, and extend
the infinite 3-adic valuation families around 2 and 8 from 3-free part
w <= 59000 to w <= 177000 (for which n > 2324522934 forces valuation v >= 9).

For remaining exponents above 2324522934, we strengthen the unified shifted
3-adic lifting digit filters around 2 (for every v2 >= 1) and 8 (for every
v8 >= 5) up to 60 ternary digits above the shifted valuation with no valuation
gaps, deepen the low-digit filter to 32 digits, deepen the leading-digit filter
to 20 digits, and split the remaining leading six-digit prefix 243 (100000 in
base 3) by its seventh leading ternary digit into 729 (1000000, H3) and 730
(1000001, H4).
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1 (threeFreeNotDiv3)

/-- Bounded exponents in (774840978, 2324522934] in the fourteen residue classes modulo 162. -/
def H1 : Prop :=
  ∀ n : ℕ, 774840978 < n → n ≤ 2324522934 →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Infinite 3-adic families around 2 and 8 with v >= 9 and 59000 < w <= 177000. -/
def H2 : Prop :=
  ∀ v w : ℕ, 9 ≤ v → 59000 < w → w ≤ 177000 → w % 3 ≠ 0 →
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) ∧
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w)))

/-- Remaining exponents above 2324522934 whose leading seven ternary digits are 1000000. -/
def H3 : Prop :=
  ∀ n : ℕ, 2324522934 < n →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    177000 < w2 → 177000 < w8 →
    (∀ i < 32, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (1 ≤ v2 → ∀ i < min (v2 + 1) 60, (31150784595343336730756329411 * w2) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < min (v8 + 1) 60, (1265775166811985596566721857 * w8) / 3 ^ i % 3 ≠ 2) →
    2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 729 →
    (∀ i < 20, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 19)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Remaining exponents above 2324522934 whose leading seven ternary digits are 1000001. -/
def H4 : Prop :=
  ∀ n : ℕ, 2324522934 < n →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    177000 < w2 → 177000 < w8 →
    (∀ i < 32, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (1 ≤ v2 → ∀ i < min (v2 + 1) 60, (31150784595343336730756329411 * w2) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < min (v8 + 1) 60, (1265775166811985596566721857 * w8) / 3 ^ i % 3 ≠ 2) →
    2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 730 →
    (∀ i < 20, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 19)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (2 ^ n)

theorem val_ge_nine_of_bound {s v w n : ℕ} (hs : s ≤ 8) (hw : w ≤ 177000)
    (hgt : 2324522934 < n) (hdec : s + 2 * (3 ^ v * w) = n) : 9 ≤ v := by
  by_contra hv
  have hpow : 3 ^ v ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  have h38 : 3 ^ 8 = 6561 := by norm_num
  have hmul : 3 ^ v * w ≤ 6561 * 177000 := Nat.mul_le_mul (h38 ▸ hpow) hw
  omega

private def unitStep (v u : ℕ) : ℕ :=
  u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3

private def reducedUnit : ℕ → ℕ
  | 0 => 1
  | v + 1 => unitStep v (reducedUnit v) % 3 ^ 60

private theorem fourPowStep (v u : ℕ) :
    (1 + 3 ^ (v + 1) * u) ^ 3 = 1 + 3 ^ (v + 2) * unitStep v u := by
  unfold unitStep
  rw [show 2 * v + 1 = v + (v + 1) by omega, pow_add 3 v (v + 1)]
  simp only [pow_succ]
  ring

private theorem fourPowUnit (v : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u ∧ u ≡ reducedUnit v [MOD 3 ^ 60] := by
  induction v with
  | zero => exact ⟨1, by norm_num, Nat.ModEq.refl _⟩
  | succ v ih =>
    obtain ⟨u, hpow, hu⟩ := ih
    refine ⟨unitStep v u, ?_, ?_⟩
    · rw [pow_succ 3 v, pow_mul, hpow, fourPowStep]
    · have hstep : unitStep v u ≡ unitStep v (reducedUnit v) [MOD 3 ^ 60] :=
        (hu.add ((Nat.ModEq.refl _).mul (hu.pow 2))).add
          ((Nat.ModEq.refl _).mul (hu.pow 3))
      exact hstep.trans (Nat.mod_modEq _ _).symm

private theorem reducedUnitModStable (k v0 : ℕ) (hk : k ≤ 60) (hv0 : v0 + 1 = k) :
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
    (hm : m < 3 ^ (v + 1)) (hk : k ≤ v + 1) (hk60 : k ≤ 60) (hi : i < k)
    (hc : (m * reducedUnit v) % 3 ^ k = c % 3 ^ k)
    (hdigit : ((c * w) % 3 ^ k) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (m * 4 ^ (3 ^ v * w)) := by
  obtain ⟨u, hu, hum60⟩ := fourPowUnit v
  have hum : u ≡ reducedUnit v [MOD 3 ^ k] := hum60.of_dvd (Nat.pow_dvd_pow 3 hk60)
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

private theorem coeff2Mod60 :
    (4 * reducedUnit 59) % 3 ^ 60 = 31150784595343336730756329411 % 3 ^ 60 := by
  decide +kernel

private theorem coeff8Mod60 :
    (256 * reducedUnit 59) % 3 ^ 60 = 1265775166811985596566721857 % 3 ^ 60 := by
  decide +kernel

theorem valDigit2_le60 (v w i : ℕ) (hv : 1 ≤ v) (hi : i < min (v + 1) 60)
    (hdigit : (31150784595343336730756329411 * w) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hi_v : i < v + 1 := lt_of_lt_of_le hi (min_le_left _ _)
  have hi_60 : i < 60 := lt_of_lt_of_le hi (min_le_right _ _)
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 4 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hstab : reducedUnit v % 3 ^ (i + 1) = reducedUnit 59 % 3 ^ (i + 1) := by
    rw [reducedUnitModStable (i + 1) i (by omega) rfl v (by omega),
      reducedUnitModStable (i + 1) i (by omega) rfl 59 (by omega)]
  have hdvd : 3 ^ (i + 1) ∣ 3 ^ 60 := Nat.pow_dvd_pow 3 (by omega)
  have hc60 : (4 * reducedUnit 59) % 3 ^ (i + 1) =
      31150784595343336730756329411 % 3 ^ (i + 1) := by
    rw [← Nat.mod_mod_of_dvd (4 * reducedUnit 59) hdvd,
      ← Nat.mod_mod_of_dvd 31150784595343336730756329411 hdvd, coeff2Mod60]
  have hc : (4 * reducedUnit v) % 3 ^ (i + 1) =
      31150784595343336730756329411 % 3 ^ (i + 1) := by
    rw [Nat.mul_mod, hstab, ← Nat.mul_mod]
    exact hc60
  have hdig' : ((31150784595343336730756329411 * w) % 3 ^ (i + 1)) / 3 ^ i % 3 = 2 := by
    rw [← digitModPow (31150784595343336730756329411 * w) (i + 1) i (by omega)]
    exact hdigit
  exact shiftedValDigit 4 v w (i + 1) 31150784595343336730756329411 i hm
    (by omega) (by omega) (by omega) hc hdig'

theorem valDigit8_le60 (v w i : ℕ) (hv : 5 ≤ v) (hi : i < min (v + 1) 60)
    (hdigit : (1265775166811985596566721857 * w) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hi_v : i < v + 1 := lt_of_lt_of_le hi (min_le_left _ _)
  have hi_60 : i < 60 := lt_of_lt_of_le hi (min_le_right _ _)
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 256 < 3 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
  have hstab : reducedUnit v % 3 ^ (i + 1) = reducedUnit 59 % 3 ^ (i + 1) := by
    rw [reducedUnitModStable (i + 1) i (by omega) rfl v (by omega),
      reducedUnitModStable (i + 1) i (by omega) rfl 59 (by omega)]
  have hdvd : 3 ^ (i + 1) ∣ 3 ^ 60 := Nat.pow_dvd_pow 3 (by omega)
  have hc60 : (256 * reducedUnit 59) % 3 ^ (i + 1) =
      1265775166811985596566721857 % 3 ^ (i + 1) := by
    rw [← Nat.mod_mod_of_dvd (256 * reducedUnit 59) hdvd,
      ← Nat.mod_mod_of_dvd 1265775166811985596566721857 hdvd, coeff8Mod60]
  have hc : (256 * reducedUnit v) % 3 ^ (i + 1) =
      1265775166811985596566721857 % 3 ^ (i + 1) := by
    rw [Nat.mul_mod, hstab, ← Nat.mul_mod]
    exact hc60
  have hdig' : ((1265775166811985596566721857 * w) % 3 ^ (i + 1)) / 3 ^ i % 3 = 2 := by
    rw [← digitModPow (1265775166811985596566721857 * w) (i + 1) i (by omega)]
    exact hdigit
  exact shiftedValDigit 256 v w (i + 1) 1265775166811985596566721857 i hm
    (by omega) (by omega) (by omega) hc hdig'

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hSmall hFam hLow hHigh n h774m hr
  dsimp only
  intro hw2_59k hw8_59k _ _ _ hpref6 _
  by_cases hn : n ≤ 2324522934
  · exact hSmall n h774m hn hr
  have hgt : 2324522934 < n := Nat.lt_of_not_le hn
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
  by_cases hw2 : w2 ≤ 177000
  · have hv2 : 9 ≤ v2 := val_ge_nine_of_bound (s := 2) (by decide) hw2 hgt hdec2
    rw [← hdec2]
    exact (hFam v2 w2 hv2 hw2_59k hw2 hw2_3).1
  let j8 : ℕ := (n - 8) / 2
  let v8 : ℕ := padicValNat 3 j8
  let w8 : ℕ := j8 / 3 ^ v8
  have hj8pos : j8 ≠ 0 := by dsimp only [j8]; omega
  have hfac8 : 3 ^ v8 * w8 = j8 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec8 : 8 + 2 * (3 ^ v8 * w8) = n := by rw [hfac8]; dsimp only [j8]; omega
  have hw8_3 : w8 % 3 ≠ 0 := threeFreeNotDiv3 hj8pos
  by_cases hw8 : w8 ≤ 177000
  · have hv8 : 9 ≤ v8 := val_ge_nine_of_bound (s := 8) (by decide) hw8 hgt hdec8
    rw [← hdec8]
    exact (hFam v8 w8 hv8 hw8_59k hw8 hw8_3).2
  by_contra hno
  have htail32 (i : ℕ) (_ : i < 32) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have hv2_60 (hv : 1 ≤ v2) (i : ℕ) (hi : i < min (v2 + 1) 60)
      (hd : (31150784595343336730756329411 * w2) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec2]; exact valDigit2_le60 v2 w2 i hv hi hd
  have hv8_60 (hv : 5 ≤ v8) (i : ℕ) (hi : i < min (v8 + 1) 60)
      (hd : (1265775166811985596566721857 * w8) / 3 ^ i % 3 = 2) : False := by
    apply hno; rw [← hdec8]; exact valDigit8_le60 v8 w8 i hv hi hd
  have htop20 (i : ℕ) (_ : i < 20)
      (hi : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 19)) / 3 ^ i % 3 = 2) : False := by
    apply hno
    apply digitTwo (i := (Nat.log 3 (2 ^ n) - 19) + i)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact hi
  have hlog6 : 6 ≤ Nat.log 3 (2 ^ n) := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      3 ^ 6 ≤ 2 ^ 10 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv7 : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6)) / 3 = 243 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ,
      show Nat.log 3 (2 ^ n) - 6 + 1 = Nat.log 3 (2 ^ n) - 5 by omega]
    exact hpref6
  have hq : 2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 729 ∨
      2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 730 ∨
      2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 731 := by
    omega
  rcases hq with hp3 | hp4 | hp5
  · exact hno (hLow n hgt hr (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail32 hv2_60 hv8_60 hp3 htop20)
  · exact hno (hHigh n hgt hr (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail32 hv2_60 hv8_60 hp4 htop20)
  · apply hno
    apply digitTwo (i := Nat.log 3 (2 ^ n) - 6)
    omega

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
