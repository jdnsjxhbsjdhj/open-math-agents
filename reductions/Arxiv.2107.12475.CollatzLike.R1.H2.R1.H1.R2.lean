import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the fourteen open classes modulo 162 where v_3(n / 2) is at most 2.

Even though v_3(n / 2) is bounded in these fourteen classes, the shifted valuations
v_3((n - 2) / 2) and v_3((n - 8) / 2) around the exceptional exponents 2 and 8 are
unbounded. Since 2 ^ 2 = 4 and 2 ^ 8 = 256 are smaller than 3 ^ (v + 1) once v is at
least 1 (around 2) or at least 5 (around 8), lifting the exponent gives exact base-3
digits immediately above the shifted valuation with no carry.

This splits the target into four hypotheses:
* H1: bounded exponents up to 200000 in the fourteen classes.
* H2: infinite 3-adic families around 2 and 8 with 3-free part at most 200.
* H3 and H4: remaining exponents above 200000 filtered by the bottom 12 digits,
  shifted 3-adic valuation filters around 2 and 8, and the top 5 ternary digits
  (starting with 10 in H3 and with 11 in H4).
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2

/-- Bounded range up to 200000 in the fourteen residue classes modulo 162. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 200000 →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Infinite 3-adic families around 2 and 8 with 3-free part at most 200. -/
def H2 : Prop :=
  ∀ v w : ℕ, w ≤ 200 → w % 3 ≠ 0 →
    (8 < 2 + 2 * (3 ^ v * w) → 2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w)))) ∧
    (8 < 8 + 2 * (3 ^ v * w) → 2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))))

/-- Remaining exponents above 200000 whose leading five ternary digits start with 10. -/
def H3 : Prop :=
  ∀ n : ℕ, 200000 < n →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    200 < (n - 2) / 2 / 3 ^ padicValNat 3 ((n - 2) / 2) →
    200 < (n - 8) / 2 / 3 ^ padicValNat 3 ((n - 8) / 2) →
    (∀ i : ℕ, i < 12 → 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (3 ≤ padicValNat 3 ((n - 2) / 2) →
      ((n - 2) / 2 / 3 ^ padicValNat 3 ((n - 2) / 2)) % 81 ∈
        ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ)) →
    (14 ≤ padicValNat 3 ((n - 2) / 2) →
      ∀ i : ℕ, i < 15 →
        ((8730973 * ((n - 2) / 2 / 3 ^ padicValNat 3 ((n - 2) / 2))) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ padicValNat 3 ((n - 8) / 2) →
      ∀ i : ℕ, i < 6 →
        ((127 * ((n - 8) / 2 / 3 ^ padicValNat 3 ((n - 8) / 2))) % 729) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ padicValNat 3 ((n - 8) / 2) →
      ∀ i : ℕ, i < 15 →
        ((13523806 * ((n - 8) / 2 / 3 ^ padicValNat 3 ((n - 8) / 2))) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({81, 82, 84, 85, 90, 91, 93, 94} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Remaining exponents above 200000 whose leading five ternary digits start with 11. -/
def H4 : Prop :=
  ∀ n : ℕ, 200000 < n →
    n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    200 < (n - 2) / 2 / 3 ^ padicValNat 3 ((n - 2) / 2) →
    200 < (n - 8) / 2 / 3 ^ padicValNat 3 ((n - 8) / 2) →
    (∀ i : ℕ, i < 12 → 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (3 ≤ padicValNat 3 ((n - 2) / 2) →
      ((n - 2) / 2 / 3 ^ padicValNat 3 ((n - 2) / 2)) % 81 ∈
        ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ)) →
    (14 ≤ padicValNat 3 ((n - 2) / 2) →
      ∀ i : ℕ, i < 15 →
        ((8730973 * ((n - 2) / 2 / 3 ^ padicValNat 3 ((n - 2) / 2))) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ padicValNat 3 ((n - 8) / 2) →
      ∀ i : ℕ, i < 6 →
        ((127 * ((n - 8) / 2 / 3 ^ padicValNat 3 ((n - 8) / 2))) % 729) / 3 ^ i % 3 ≠ 2) →
    (14 ≤ padicValNat 3 ((n - 8) / 2) →
      ∀ i : ℕ, i < 15 →
        ((13523806 * ((n - 8) / 2 / 3 ^ padicValNat 3 ((n - 8) / 2))) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({108, 109, 111, 112, 117, 118, 120, 121} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

theorem digitTwo {m i : ℕ} (h : m / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 m := by
  have hd := Nat.getD_digits m i (b := 3) (by norm_num)
  rw [h] at hd
  have hi : i < (Nat.digits 3 m).length := by
    by_contra! hge
    rw [List.getD_eq_default _ _ hge] at hd
    contradiction
  rw [List.getD_eq_getElem _ _ hi] at hd
  exact hd ▸ List.getElem_mem hi

theorem digitModPow (m k i : ℕ) (hi : i < k) :
    m / 3 ^ i % 3 = (m % 3 ^ k) / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (m % 3 ^ k),
    Nat.mod_mod_of_dvd _ hd]

private def unitStep (v u : ℕ) : ℕ :=
  u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3

private def reducedUnit : ℕ → ℕ
  | 0 => 1
  | v + 1 => unitStep v (reducedUnit v) % 3 ^ 15

private theorem fourPowStep (v u : ℕ) :
    (1 + 3 ^ (v + 1) * u) ^ 3 = 1 + 3 ^ (v + 2) * unitStep v u := by
  unfold unitStep
  rw [show 2 * v + 1 = v + (v + 1) by omega, pow_add 3 v (v + 1)]
  simp only [pow_succ]
  ring

private theorem fourPowUnit (v : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u ∧ u ≡ reducedUnit v [MOD 3 ^ 15] := by
  induction v with
  | zero => exact ⟨1, by norm_num, Nat.ModEq.refl _⟩
  | succ v ih =>
    obtain ⟨u, hpow, hu⟩ := ih
    refine ⟨unitStep v u, ?_, ?_⟩
    · rw [pow_succ 3 v, pow_mul, hpow, fourPowStep]
    · have hstep : unitStep v u ≡ unitStep v (reducedUnit v) [MOD 3 ^ 15] :=
        (hu.add ((Nat.ModEq.refl _).mul (hu.pow 2))).add
          ((Nat.ModEq.refl _).mul (hu.pow 3))
      exact hstep.trans (Nat.mod_modEq _ _).symm

private theorem reducedUnitModStable (k : ℕ) (hk1 : 1 ≤ k) (hk15 : k ≤ 15) :
    ∀ v : ℕ, k - 1 ≤ v → reducedUnit v % 3 ^ k = reducedUnit (k - 1) % 3 ^ k := by
  intro v hv
  induction v with
  | zero =>
    have hk : k - 1 = 0 := by omega
    rw [hk]
  | succ v ih =>
    by_cases heq : v + 1 = k - 1
    · rw [heq]
    have hv' : k - 1 ≤ v := by omega
    rw [reducedUnit, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hk15), unitStep]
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
    (hm : m < 3 ^ (v + 1)) (hk : k ≤ v + 1) (hk15 : k ≤ 15) (hi : i < k)
    (hc : (m * reducedUnit v) % 3 ^ k = c % 3 ^ k)
    (hdigit : ((c * w) % 3 ^ k) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (m * 4 ^ (3 ^ v * w)) := by
  obtain ⟨u, hu, hum15⟩ := fourPowUnit v
  have hum : u ≡ reducedUnit v [MOD 3 ^ k] := hum15.of_dvd (Nat.pow_dvd_pow 3 hk15)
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

private theorem coeff2Mod4 : (4 * (reducedUnit 3 % 3 ^ 4)) % 3 ^ 4 = 64 % 3 ^ 4 := by
  decide +kernel

private theorem coeff2Mod15 : (4 * (reducedUnit 14 % 3 ^ 15)) % 3 ^ 15 = 8730973 % 3 ^ 15 := by
  decide +kernel

private theorem coeff8Mod6 : (256 * (reducedUnit 5 % 3 ^ 6)) % 3 ^ 6 = 127 % 3 ^ 6 := by
  decide +kernel

private theorem coeff8Mod15 : (256 * (reducedUnit 14 % 3 ^ 15)) % 3 ^ 15 = 13523806 % 3 ^ 15 := by
  decide +kernel

theorem medValDigit2 (v w i : ℕ) (hv : 3 ≤ v) (hi : i < 4)
    (hdigit : ((64 * w) % 81) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) := by
    calc
      4 < 3 ^ 4 := by decide
      _ ≤ 3 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (4 * reducedUnit v) % 3 ^ 4 = 64 % 3 ^ 4 := by
    rw [Nat.mul_mod, reducedUnitModStable 4 (by decide) (by decide) v (by omega), ← Nat.mul_mod]
    exact coeff2Mod4
  exact shiftedValDigit 4 v w 4 64 i hm (by omega) (by decide) hi hc hdigit

theorem highValDigit2 (v w i : ℕ) (hv : 14 ≤ v) (hi : i < 15)
    (hdigit : ((8730973 * w) % 3 ^ 15) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = 4 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow]
  have hm : 4 < 3 ^ (v + 1) := by
    calc
      4 < 3 ^ 15 := by decide
      _ ≤ 3 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (4 * reducedUnit v) % 3 ^ 15 = 8730973 % 3 ^ 15 := by
    rw [Nat.mul_mod, reducedUnitModStable 15 (by decide) (by decide) v (by omega), ← Nat.mul_mod]
    exact coeff2Mod15
  exact shiftedValDigit 4 v w 15 8730973 i hm (by omega) (by decide) hi hc hdigit

theorem medValDigit8 (v w i : ℕ) (hv : 5 ≤ v) (hi : i < 6)
    (hdigit : ((127 * w) % 729) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) := by
    calc
      256 < 3 ^ 6 := by decide
      _ ≤ 3 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (256 * reducedUnit v) % 3 ^ 6 = 127 % 3 ^ 6 := by
    rw [Nat.mul_mod, reducedUnitModStable 6 (by decide) (by decide) v (by omega), ← Nat.mul_mod]
    exact coeff8Mod6
  exact shiftedValDigit 256 v w 6 127 i hm (by omega) (by decide) hi hc hdigit

theorem highValDigit8 (v w i : ℕ) (hv : 14 ≤ v) (hi : i < 15)
    (hdigit : ((13523806 * w) % 3 ^ 15) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = 256 * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow]
  have hm : 256 < 3 ^ (v + 1) := by
    calc
      256 < 3 ^ 15 := by decide
      _ ≤ 3 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (256 * reducedUnit v) % 3 ^ 15 = 13523806 % 3 ^ 15 := by
    rw [Nat.mul_mod, reducedUnitModStable 15 (by decide) (by decide) v (by omega), ← Nat.mul_mod]
    exact coeff8Mod15
  exact shiftedValDigit 256 v w 15 13523806 i hm (by omega) (by decide) hi hc hdigit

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

private theorem prefixRange (m : ℕ) (hm : 81 ≤ m) :
    81 ≤ m / 3 ^ (Nat.log 3 m - 4) ∧ m / 3 ^ (Nat.log 3 m - 4) < 243 := by
  have hlog : 4 ≤ Nat.log 3 m := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have he : Nat.log 3 m = (Nat.log 3 m - 4) + 4 := by omega
  have hlow := Nat.pow_log_le_self 3 (x := m) (by omega)
  have hhigh := Nat.lt_pow_succ_log_self (b := 3) (by decide) m
  have hlo : 81 * 3 ^ (Nat.log 3 m - 4) ≤ m := by
    convert hlow using 1
    conv_rhs => rw [he, pow_add, mul_comm]
    rfl
  have hhi : m < 243 * 3 ^ (Nat.log 3 m - 4) := by
    convert hhigh using 1
    conv_rhs => rw [Nat.succ_eq_add_one, he, Nat.add_assoc, pow_add, mul_comm]
    rfl
  exact ⟨(Nat.le_div_iff_mul_le (by positivity)).2 hlo,
    (Nat.div_lt_iff_lt_mul (by positivity)).2 hhi⟩

private def prefixTest (p : ℕ) : Prop :=
  p ∈ ({81, 82, 84, 85, 90, 91, 93, 94} : Finset ℕ) ∨
  p ∈ ({108, 109, 111, 112, 117, 118, 120, 121} : Finset ℕ) ∨
  ∃ i ∈ Finset.range 5, p / 3 ^ i % 3 = 2

private theorem prefixCases (p : ℕ) (hl : 81 ≤ p) (hu : p < 243) : prefixTest p := by
  have ha : ∀ x ∈ Finset.Icc 81 134, prefixTest x := by
    unfold prefixTest
    decide +kernel
  have hb : ∀ x ∈ Finset.Icc 135 188, prefixTest x := by
    unfold prefixTest
    decide +kernel
  have hc : ∀ x ∈ Finset.Icc 189 242, prefixTest x := by
    unfold prefixTest
    decide +kernel
  by_cases h1 : p ≤ 134
  · exact ha p (Finset.mem_Icc.mpr ⟨hl, h1⟩)
  by_cases h2 : p ≤ 188
  · exact hb p (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  exact hc p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1.H1 := by
  intro hSmall hFam hLowPrefix hHighPrefix n h8 hr
  by_cases hn : n ≤ 200000
  · exact hSmall n h8 hn hr
  have hgt : 200000 < n := Nat.lt_of_not_le hn
  have heven : n % 2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  let j2 : ℕ := (n - 2) / 2
  let v2 : ℕ := padicValNat 3 j2
  let w2 : ℕ := j2 / 3 ^ v2
  have hj2pos : j2 ≠ 0 := by dsimp only [j2]; omega
  have hfac2 : 3 ^ v2 * w2 = j2 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec2 : 2 + 2 * (3 ^ v2 * w2) = n := by rw [hfac2]; dsimp only [j2]; omega
  have hw2_3 : w2 % 3 ≠ 0 := by
    intro h
    have hdiv : 3 ^ (v2 + 1) ∣ j2 := by
      rw [← hfac2, pow_succ]
      exact mul_dvd_mul_left (3 ^ v2) (Nat.dvd_of_mod_eq_zero h)
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hle : v2 + 1 ≤ v2 := (padicValNat_dvd_iff_le hj2pos).mp hdiv
    omega
  by_cases hw2 : w2 ≤ 200
  · rw [← hdec2]
    exact (hFam v2 w2 hw2 hw2_3).1 (hdec2.symm ▸ h8)
  let j8 : ℕ := (n - 8) / 2
  let v8 : ℕ := padicValNat 3 j8
  let w8 : ℕ := j8 / 3 ^ v8
  have hj8pos : j8 ≠ 0 := by dsimp only [j8]; omega
  have hfac8 : 3 ^ v8 * w8 = j8 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec8 : 8 + 2 * (3 ^ v8 * w8) = n := by rw [hfac8]; dsimp only [j8]; omega
  have hw8_3 : w8 % 3 ≠ 0 := by
    intro h
    have hdiv : 3 ^ (v8 + 1) ∣ j8 := by
      rw [← hfac8, pow_succ]
      exact mul_dvd_mul_left (3 ^ v8) (Nat.dvd_of_mod_eq_zero h)
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hle : v8 + 1 ≤ v8 := (padicValNat_dvd_iff_le hj8pos).mp hdiv
    omega
  by_cases hw8 : w8 ≤ 200
  · rw [← hdec8]
    exact (hFam v8 w8 hw8 hw8_3).2 (hdec8.symm ▸ h8)
  by_contra hno
  have htail (i : ℕ) (_ : i < 12) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have hmed2 (hv : 3 ≤ v2) : w2 % 81 ∈ ({4, 19, 22, 28, 31, 46, 55, 76} : Finset ℕ) := by
    rcases w2Mod81Cases (w2 % 81) (Nat.mod_lt _ (by decide)) with h0 | hmem | ⟨i, hi, hdig⟩
    · exfalso; apply hw2_3; omega
    · exact hmem
    · exfalso
      apply hno
      rw [← hdec2]
      have hd : ((64 * w2) % 81) / 3 ^ i % 3 = 2 := by
        rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hdig
      exact medValDigit2 v2 w2 i hv (Finset.mem_range.mp hi) hd
  have hhigh2 (hv : 14 ≤ v2) (i : ℕ) (hi : i < 15)
      (hd : ((8730973 * w2) % 3 ^ 15) / 3 ^ i % 3 = 2) : False := by
    apply hno
    rw [← hdec2]
    exact highValDigit2 v2 w2 i hv hi hd
  have hmed8 (hv : 5 ≤ v8) (i : ℕ) (hi : i < 6)
      (hd : ((127 * w8) % 729) / 3 ^ i % 3 = 2) : False := by
    apply hno
    rw [← hdec8]
    exact medValDigit8 v8 w8 i hv hi hd
  have hhigh8 (hv : 14 ≤ v8) (i : ℕ) (hi : i < 15)
      (hd : ((13523806 * w8) % 3 ^ 15) / 3 ^ i % 3 = 2) : False := by
    apply hno
    rw [← hdec8]
    exact highValDigit8 v8 w8 i hv hi hd
  have hm : 81 ≤ (2 : ℕ) ^ n := by
    calc
      81 ≤ 2 ^ 7 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  let k := Nat.log 3 (2 ^ n) - 4
  obtain ⟨hl, hu⟩ := prefixRange (2 ^ n) hm
  rcases prefixCases (2 ^ n / 3 ^ k) hl hu with hp | hp | ⟨i, _, hi⟩
  · exact hno (hLowPrefix n hgt hr (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail hmed2 hhigh2 hmed8 hhigh8 hp)
  · exact hno (hHighPrefix n hgt hr (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail hmed2 hhigh2 hmed8 hhigh8 hp)
  · apply hno
    apply digitTwo (i := k + i)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact hi

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2
