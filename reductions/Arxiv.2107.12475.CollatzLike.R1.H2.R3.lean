import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The finite range and exponents with small 3-free part have separate hypotheses.
For the remaining exponents, the bottom twelve and top five ternary digits
give independent filters. For valuations at least fourteen, a further fifteen
digits immediately above the valuation come from a fixed modular coefficient.
The leading five digits must start with 10 or 11
in base three, with all their other digits in {0, 1}.
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

/-- The bounded range in the sixteen original classes. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 100000 →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Exponents whose half has 3-free part at most 81. -/
def H2 : Prop :=
  ∀ v w : ℕ, w ≤ 81 → w % 3 ≠ 0 → 8 < 2 * (3 ^ v * w) →
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w)))

/-- Remaining exponents whose leading ternary digits start with 10. -/
def H3 : Prop :=
  ∀ n : ℕ, 100000 < n →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    81 < n / 2 / 3 ^ padicValNat 3 (n / 2) →
    (∀ i : ℕ, i < 12 → 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (14 ≤ padicValNat 3 (n / 2) →
      ∀ i : ℕ, i < 15 →
        ((5769970 * (n / 2 / 3 ^ padicValNat 3 (n / 2))) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
    (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 4)) ∈ ({81, 82, 84, 85, 90, 91, 93, 94} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Remaining exponents whose leading ternary digits start with 11. -/
def H4 : Prop :=
  ∀ n : ℕ, 100000 < n →
    n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
    81 < n / 2 / 3 ^ padicValNat 3 (n / 2) →
    (∀ i : ℕ, i < 12 → 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (14 ≤ padicValNat 3 (n / 2) →
      ∀ i : ℕ, i < 15 →
        ((5769970 * (n / 2 / 3 ^ padicValNat 3 (n / 2))) % 3 ^ 15) / 3 ^ i % 3 ≠ 2) →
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

private theorem reducedUnitStable (v : ℕ) (hv : 14 ≤ v) : reducedUnit v = 5769970 := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases h : v = 13
    · subst v
      decide +kernel
    have hv' : 14 ≤ v := by omega
    rw [reducedUnit, ih hv', unitStep]
    have ha : 3 ^ 15 ∣ (3 : ℕ) ^ (v + 1) := Nat.pow_dvd_pow 3 (by omega)
    have hb : 3 ^ 15 ∣ (3 : ℕ) ^ (2 * v + 1) := Nat.pow_dvd_pow 3 (by omega)
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    rw [ha, hb, mul_assoc, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    decide +kernel

private theorem oneAddPow (a : ℕ) : ∀ w : ℕ, ∃ c, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := oneAddPow a w
    exact ⟨w + c + a * c, by rw [pow_succ, hc]; ring⟩

theorem digitModPow (m k i : ℕ) (hi : i < k) :
    m / 3 ^ i % 3 = (m % 3 ^ k) / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (m % 3 ^ k),
    Nat.mod_mod_of_dvd _ hd]

theorem highValDigit (v w i : ℕ) (hv : 14 ≤ v) (hi : i < 15)
    (hdigit : ((5769970 * w) % 3 ^ 15) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (4 ^ (3 ^ v * w)) := by
  obtain ⟨u, hu, hum⟩ := fourPowUnit v
  rw [reducedUnitStable v hv] at hum
  let a : ℕ := 3 ^ (v + 1)
  obtain ⟨c, hc⟩ := oneAddPow (a * u) w
  let t : ℕ := u * w + a * u ^ 2 * c
  have he : 4 ^ (3 ^ v * w) = 1 + a * t := by
    rw [pow_mul, hu, show 3 ^ (v + 1) = a from rfl, hc]
    dsimp only [t]
    ring
  have ha : 1 < a := Nat.one_lt_pow (by omega) (by decide)
  have hq : 4 ^ (3 ^ v * w) / a = t := by
    rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  have hadvd : 3 ^ 15 ∣ a := Nat.pow_dvd_pow 3 (by omega)
  have ht : t % 3 ^ 15 = (5769970 * w) % 3 ^ 15 := by
    have hx : a * u ^ 2 * c ≡ 0 [MOD 3 ^ 15] := by
      simpa only [zero_mul] using
        ((Nat.modEq_zero_iff_dvd.mpr hadvd).mul (Nat.ModEq.refl (u ^ 2))).mul (Nat.ModEq.refl c)
    change t ≡ 5769970 * w [MOD 3 ^ 15]
    simpa only [add_zero] using (hum.mul (Nat.ModEq.refl w)).add hx
  apply digitTwo (i := v + 1 + i)
  rw [pow_add, ← Nat.div_div_eq_div_mul, hq, digitModPow t 15 i hi, ht]
  exact hdigit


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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2107_12475_CollatzLike_R1.H2 := by
  intro small unit lowPrefix highPrefix n h8 hr
  by_cases hn : n ≤ 100000
  · exact small n h8 hn hr
  have heven : n = 2 * (n / 2) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  let v := padicValNat 3 (n / 2)
  let w := n / 2 / 3 ^ v
  have hfactor : 3 ^ v * w = n / 2 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdecomp : n = 2 * (3 ^ v * w) := by rw [hfactor]; exact heven
  have hwpos : 0 < n / 2 := by omega
  have hw3 : w % 3 ≠ 0 := by
    intro h
    have hdiv : 3 ^ (v + 1) ∣ n / 2 := by
      rw [← hfactor, pow_succ]
      exact mul_dvd_mul_left (3 ^ v) (Nat.dvd_of_mod_eq_zero h)
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le (by omega : n / 2 ≠ 0)).mp hdiv
    omega
  by_cases hw : w ≤ 81
  · rw [hdecomp]
    exact unit v w hw hw3 (hdecomp ▸ h8)
  by_contra hno
  have htail (i : ℕ) (_ : i < 12) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have hshift (hv : 14 ≤ v) (i : ℕ) (hi : i < 15)
      (hd : ((5769970 * w) % 3 ^ 15) / 3 ^ i % 3 = 2) : False := by
    apply hno
    rw [hdecomp, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact highValDigit v w i hv hi hd
  have hm : 81 ≤ (2 : ℕ) ^ n := by
    calc
      81 ≤ 2 ^ 7 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  let k := Nat.log 3 (2 ^ n) - 4
  obtain ⟨hl, hu⟩ := prefixRange (2 ^ n) hm
  rcases prefixCases (2 ^ n / 3 ^ k) hl hu with hp | hp | ⟨i, _, hi⟩
  · exact hno (lowPrefix n (by omega) hr (Nat.lt_of_not_ge hw) htail hshift hp)
  · exact hno (highPrefix n (by omega) hr (Nat.lt_of_not_ge hw) htail hshift hp)
  · apply hno
    apply digitTwo (i := k + i)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact hi

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3
