import OMAStatements.S_mo_387488
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.WittVector.Compare

namespace Mo387488Disproof

namespace DworkArith

/-- A rational number `q` is `2`-integral (`q ∈ ℤ_{(2)}`) iff its reduced denominator is odd. -/
def TwoInt (q : ℚ) : Prop := Odd q.den

/-- Fractional `2`-adic valuation bound `4 * v₂(q) ≥ m`, encoded purely by `TwoInt (q^4 / 2^m)`. -/
def TwoDiv4 (m : ℕ) (q : ℚ) : Prop := TwoInt (q ^ 4 / (2 : ℚ) ^ m)

lemma natCast_odd {n : ℕ} (h : Odd n) : Odd (n : ℤ) := by
  rcases h with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

lemma twoInt_intCast (a : ℤ) : TwoInt (a : ℚ) := by
  rw [TwoInt, Rat.den_intCast]; exact odd_one

lemma twoInt_zero : TwoInt 0 := twoInt_intCast 0
lemma twoInt_one : TwoInt 1 := twoInt_intCast 1

lemma twoInt_div_int {a b : ℤ} (hb : Odd b) : TwoInt ((a : ℚ) / (b : ℚ)) := by
  have hb0 : b ≠ 0 := by rintro rfl; exact Int.not_odd_zero hb
  have hba : Odd b.natAbs := Int.natAbs_odd.mpr hb
  set q := (a : ℚ) / (b : ℚ)
  have hmul : q.num * b = a * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) * (b : ℚ) = (a : ℚ) := by
      rw [Rat.num_div_den]; exact div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hb0)
    have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h2 : ((q.num * b : ℤ) : ℚ) = ((a * q.den : ℤ) : ℚ) := by
      push_cast; field_simp at h1; linarith
    exact Int.cast_injective h2
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact q.reduced.symm
  have hdvd : (q.den : ℤ) ∣ b := hcop.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  exact Odd.of_dvd_nat hba (Int.natCast_dvd.mp hdvd)

lemma twoInt_iff (q : ℚ) : TwoInt q ↔ ∃ a b : ℤ, Odd b ∧ q = (a : ℚ) / (b : ℚ) :=
  ⟨fun h => ⟨q.num, q.den, natCast_odd h, (Rat.num_div_den q).symm⟩,
   fun ⟨_, _, hb, hq⟩ => hq ▸ twoInt_div_int hb⟩

lemma twoInt_neg {q : ℚ} (hq : TwoInt q) : TwoInt (-q) := by
  rw [TwoInt, Rat.den_neg_eq_den]; exact hq

lemma twoInt_add {p q : ℚ} (hp : TwoInt p) (hq : TwoInt q) : TwoInt (p + q) := by
  rcases (twoInt_iff p).mp hp with ⟨a, b, hb, rfl⟩
  rcases (twoInt_iff q).mp hq with ⟨c, d, hd, rfl⟩
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hb)
  have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hd)
  have heq : (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℤ) : ℚ) / ((b * d : ℤ) : ℚ) := by
    push_cast; rw [div_add_div _ _ hb0 hd0]; ring
  rw [heq]; exact twoInt_div_int (hb.mul hd)

lemma twoInt_sub {p q : ℚ} (hp : TwoInt p) (hq : TwoInt q) : TwoInt (p - q) := by
  rw [sub_eq_add_neg]; exact twoInt_add hp (twoInt_neg hq)

lemma twoInt_mul {p q : ℚ} (hp : TwoInt p) (hq : TwoInt q) : TwoInt (p * q) := by
  rcases (twoInt_iff p).mp hp with ⟨a, b, hb, rfl⟩
  rcases (twoInt_iff q).mp hq with ⟨c, d, hd, rfl⟩
  have heq : ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℤ) : ℚ) / ((b * d : ℤ) : ℚ) := by
    push_cast; exact div_mul_div_comm _ _ _ _
  rw [heq]; exact twoInt_div_int (hb.mul hd)

lemma twoInt_pow {q : ℚ} (hq : TwoInt q) (n : ℕ) : TwoInt (q ^ n) := by
  induction n with
  | zero => simpa using twoInt_one
  | succ n ih => rw [pow_succ]; exact twoInt_mul ih hq

lemma twoInt_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, TwoInt (f i)) :
    TwoInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twoInt_zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact twoInt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma twoInt_fermat {q : ℚ} (hq : TwoInt q) : TwoInt ((q - q ^ 2) / 2) := by
  rcases (twoInt_iff q).mp hq with ⟨a, b, hb, rfl⟩
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hb)
  have heven : Even (a * (b - a)) := by
    rcases Int.even_or_odd a with ha | ha
    · exact ha.mul_right (b - a)
    · exact (hb.sub_odd ha).mul_left a
  rcases heven with ⟨k, hk⟩
  have heq : ((a : ℚ) / b - ((a : ℚ) / b) ^ 2) / 2 = (k : ℚ) / ((b * b : ℤ) : ℚ) := by
    have hk' : (a : ℚ) * (b - a) = 2 * k := by exact_mod_cast (by linarith : a * (b - a) = 2 * k)
    push_cast; field_simp; linarith
  rw [heq]; exact twoInt_div_int (hb.mul hb)

/-- Every nonzero integer factors as `2 ^ e * u` with `Odd u`. -/
lemma int_two_factor {z : ℤ} (hz : z ≠ 0) : ∃ (e : ℕ) (u : ℤ), Odd u ∧ z = 2 ^ e * u := by
  suffices ∀ n : ℕ, 0 < n → ∃ (e : ℕ) (v : ℕ), Odd v ∧ n = 2 ^ e * v by
    rcases this z.natAbs (Int.natAbs_pos.mpr hz) with ⟨e, v, hv, hnv⟩
    rcases Int.natAbs_eq z with h | h
    · exact ⟨e, v, natCast_odd hv, by exact_mod_cast h.trans (by exact_mod_cast hnv)⟩
    · refine ⟨e, -(v : ℤ), (natCast_odd hv).neg, ?_⟩
      have h' : (z.natAbs : ℤ) = 2 ^ e * (v : ℤ) := by exact_mod_cast hnv
      linarith
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | hodd
    · rcases ih r (by omega) (by omega) with ⟨e, v, hv, hrv⟩
      exact ⟨e + 1, v, hv, by rw [pow_succ', mul_assoc, ← hrv]; omega⟩
    · exact ⟨0, n, hodd, by simp⟩

/-- Exact characterization: `TwoDiv4 m q` iff `q = 0` or `q = 2^e * (u / v)` with `Odd u`, `Odd v`,
and `m ≤ 4 * e` (with `e : ℕ`). -/
lemma twoDiv4_iff (m : ℕ) (q : ℚ) :
    TwoDiv4 m q ↔ q = 0 ∨ ∃ (e : ℕ) (u v : ℤ), Odd u ∧ Odd v ∧ m ≤ 4 * e ∧
      q = (2 : ℚ) ^ e * (u : ℚ) / (v : ℚ) := by
  constructor
  · intro h
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
      rcases int_two_factor hnum0 with ⟨en, u, hu, hqn⟩
      rcases int_two_factor (Int.natCast_ne_zero.mpr q.den_nz) with ⟨ed, v, hv, hqd⟩
      have hqeq : q = (2 : ℚ) ^ (en : ℤ) / (2 : ℚ) ^ (ed : ℤ) * ((u : ℚ) / (v : ℚ)) := by
        conv_lhs => rw [← Rat.num_div_den q]
        have h1 : (q.num : ℚ) = (2 : ℚ) ^ en * (u : ℚ) := by exact_mod_cast hqn
        have h2 : (q.den : ℚ) = (2 : ℚ) ^ ed * (v : ℚ) := by exact_mod_cast hqd
        rw [h1, h2, zpow_natCast, zpow_natCast]; ring
      -- From `TwoInt (q^4 / 2^m)`, deduce `m + 4 * ed ≤ 4 * en`
      rcases (twoInt_iff _).mp h with ⟨a, b, hb, hab⟩
      have hcross : (u ^ 4 * b : ℤ) * (2 : ℤ) ^ (4 * en) =
          (a * v ^ 4 : ℤ) * (2 : ℤ) ^ (m + 4 * ed) := by
        have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hv)
        have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hb)
        have h2e : ((2 : ℚ) ^ ed) ≠ 0 := by positivity
        have h2m : ((2 : ℚ) ^ m) ≠ 0 := by positivity
        have hq4 : q ^ 4 / (2 : ℚ) ^ m =
            (u : ℚ) ^ 4 * (2 : ℚ) ^ (4 * en) / ((v : ℚ) ^ 4 * (2 : ℚ) ^ (m + 4 * ed)) := by
          rw [hqeq, zpow_natCast, zpow_natCast]
          field_simp; ring
        rw [hq4] at hab
        have hq' : ((u ^ 4 * b * 2 ^ (4 * en) : ℤ) : ℚ) =
            ((a * v ^ 4 * 2 ^ (m + 4 * ed) : ℤ) : ℚ) := by
          push_cast; field_simp at hab; linarith
        exact Int.cast_injective hq'
      have hle : m + 4 * ed ≤ 4 * en := by
        by_contra hlt
        rw [not_le] at hlt
        rcases Nat.exists_eq_add_of_lt hlt with ⟨k, hk⟩
        have hdvd : (2 : ℤ) ∣ u ^ 4 * b := by
          have h2 : (u ^ 4 * b) * (2 : ℤ) ^ (4 * en) =
              (a * v ^ 4 * 2 ^ k * 2) * (2 : ℤ) ^ (4 * en) := by
            calc (u ^ 4 * b) * 2 ^ (4 * en) = (a * v ^ 4) * 2 ^ (m + 4 * ed) := hcross
              _ = (a * v ^ 4) * 2 ^ (4 * en + k + 1) := by rw [hk]
              _ = (a * v ^ 4 * 2 ^ k * 2) * 2 ^ (4 * en) := by ring
          have h3 := mul_right_cancel₀ (pow_ne_zero (4 * en) (by norm_num : (2 : ℤ) ≠ 0)) h2
          exact ⟨a * v ^ 4 * 2 ^ k, by linarith⟩
        have hodd : Odd (u ^ 4 * b) := (hu.pow).mul hb
        rcases hodd with ⟨t, ht⟩
        rcases hdvd with ⟨s, hs⟩
        omega
      have hed : ed ≤ en := by omega
      refine ⟨en - ed, u, v, hu, hv, by omega, ?_⟩
      rw [hqeq, zpow_natCast, zpow_natCast]
      have hsub : (2 : ℚ) ^ en = (2 : ℚ) ^ (en - ed) * (2 : ℚ) ^ ed := by
        rw [← pow_add, Nat.sub_add_cancel hed]
      rw [hsub]
      have h2ed : (2 : ℚ) ^ ed ≠ 0 := by positivity
      field_simp
  · rintro (rfl | ⟨e, u, v, _, hv, hm, rfl⟩)
    · simp [TwoDiv4, twoInt_zero]
    · have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hv)
      have heq : ((2 : ℚ) ^ e * u / v) ^ 4 / (2 : ℚ) ^ m =
          (((2 : ℤ) ^ (4 * e - m) * u ^ 4 : ℤ) : ℚ) / ((v ^ 4 : ℤ) : ℚ) := by
        have hsub : (2 : ℚ) ^ (4 * e) = (2 : ℚ) ^ (4 * e - m) * (2 : ℚ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        push_cast
        rw [div_pow, mul_pow, ← pow_mul, mul_comm e 4, hsub]
        have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
        field_simp
      rw [TwoDiv4, heq]
      exact twoInt_div_int hv.pow

lemma twoDiv4_zero (m : ℕ) : TwoDiv4 m 0 := (twoDiv4_iff m 0).mpr (Or.inl rfl)

lemma twoDiv4_of_twoInt_div_pow {m e : ℕ} {q : ℚ} (hm : m ≤ 4 * e)
    (hq : TwoInt (q / (2 : ℚ) ^ e)) : TwoDiv4 m q := by
  have heq : q ^ 4 / (2 : ℚ) ^ m = (q / (2 : ℚ) ^ e) ^ 4 * ((2 : ℤ) ^ (4 * e - m) : ℚ) := by
    have hsub : (2 : ℚ) ^ (4 * e) = (2 : ℚ) ^ (4 * e - m) * (2 : ℚ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    push_cast; rw [div_pow, ← pow_mul, mul_comm e 4, hsub]
    have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
    have h2k : (2 : ℚ) ^ (4 * e - m) ≠ 0 := by positivity
    field_simp
  rw [TwoDiv4, heq]
  exact twoInt_mul (twoInt_pow hq 4) (twoInt_pow (twoInt_intCast 2) (4 * e - m))

lemma twoDiv4_to_twoInt_div_pow {m r : ℕ} {q : ℚ} (h : TwoDiv4 m q) (hr : 4 * r ≤ m) :
    TwoInt (q / (2 : ℚ) ^ r) := by
  rcases (twoDiv4_iff m q).mp h with rfl | ⟨e, u, v, _, hv, hm, rfl⟩
  · simpa using twoInt_zero
  · have hre : r ≤ e := by omega
    have heq : (2 : ℚ) ^ e * u / v / (2 : ℚ) ^ r =
        (((2 : ℤ) ^ (e - r) * u : ℤ) : ℚ) / (v : ℚ) := by
      have hsub : (2 : ℚ) ^ e = (2 : ℚ) ^ (e - r) * (2 : ℚ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hre]
      push_cast; rw [hsub]
      have h2r : (2 : ℚ) ^ r ≠ 0 := by positivity
      field_simp
    rw [heq]; exact twoInt_div_int hv

lemma twoDiv4_neg {m : ℕ} {q : ℚ} (hq : TwoDiv4 m q) : TwoDiv4 m (-q) := by
  rw [TwoDiv4, Even.neg_pow ⟨2, rfl⟩]; exact hq

lemma twoDiv4_mul {m₁ m₂ : ℕ} {q₁ q₂ : ℚ} (h₁ : TwoDiv4 m₁ q₁) (h₂ : TwoDiv4 m₂ q₂) :
    TwoDiv4 (m₁ + m₂) (q₁ * q₂) := by
  have heq : (q₁ * q₂) ^ 4 / (2 : ℚ) ^ (m₁ + m₂) =
      (q₁ ^ 4 / (2 : ℚ) ^ m₁) * (q₂ ^ 4 / (2 : ℚ) ^ m₂) := by
    rw [mul_pow, pow_add, div_mul_div_comm]
  rw [TwoDiv4, heq]; exact twoInt_mul h₁ h₂

lemma twoDiv4_add {m : ℕ} {q₁ q₂ : ℚ} (h₁ : TwoDiv4 m q₁) (h₂ : TwoDiv4 m q₂) :
    TwoDiv4 m (q₁ + q₂) := by
  rcases (twoDiv4_iff m q₁).mp h₁ with rfl | ⟨e₁, u₁, v₁, _, hv₁, hm₁, rfl⟩
  · simpa using h₂
  rcases (twoDiv4_iff m q₂).mp h₂ with rfl | ⟨e₂, u₂, v₂, _, hv₂, hm₂, rfl⟩
  · simpa using h₁
  set e := min e₁ e₂
  have he₁ : e ≤ e₁ := Nat.min_le_left e₁ e₂
  have he₂ : e ≤ e₂ := Nat.min_le_right e₁ e₂
  refine twoDiv4_of_twoInt_div_pow (e := e) (by omega) ?_
  have h1 : (2 : ℚ) ^ e₁ * u₁ / v₁ / (2 : ℚ) ^ e =
      (((2 : ℤ) ^ (e₁ - e) * u₁ : ℤ) : ℚ) / (v₁ : ℚ) := by
    have hs : (2 : ℚ) ^ e₁ = (2 : ℚ) ^ (e₁ - e) * (2 : ℚ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he₁]
    push_cast; rw [hs]; field_simp
  have h2 : (2 : ℚ) ^ e₂ * u₂ / v₂ / (2 : ℚ) ^ e =
      (((2 : ℤ) ^ (e₂ - e) * u₂ : ℤ) : ℚ) / (v₂ : ℚ) := by
    have hs : (2 : ℚ) ^ e₂ = (2 : ℚ) ^ (e₂ - e) * (2 : ℚ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he₂]
    push_cast; rw [hs]; field_simp
  rw [add_div, h1, h2]
  exact twoInt_add (twoInt_div_int hv₁) (twoInt_div_int hv₂)

lemma twoDiv4_sum {ι : Type} (m : ℕ) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, TwoDiv4 m (f i)) : TwoDiv4 m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twoDiv4_zero m
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact twoDiv4_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `2`-adic exponent `v₂(n!) = ⌊n/2⌋ + v₂(⌊n/2⌋!)`. -/
def factTwo : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) / 2 + factTwo ((n + 1) / 2)

lemma factTwo_eq (n : ℕ) : factTwo n = if n = 0 then 0 else n / 2 + factTwo (n / 2) := by
  cases n <;> simp [factTwo]

lemma factTwo_le {n : ℕ} (hn : 1 ≤ n) : factTwo n + 1 ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [factTwo_eq, if_neg (by omega)]
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this; simp [factTwo]
    · have := ih (n / 2) (by omega) (by omega); omega

lemma factTwo_two_pow (r : ℕ) : factTwo (2 ^ r) + 1 = 2 ^ r := by
  induction r with
  | zero => norm_num [factTwo]
  | succ r ih =>
    have hpos : 2 ^ (r + 1) ≠ 0 := by positivity
    have hdiv : 2 ^ (r + 1) / 2 = 2 ^ r := by rw [pow_succ]; omega
    rw [factTwo_eq, if_neg hpos, hdiv]; omega

lemma even_factorial_odd (m : ℕ) :
    ∃ u : ℕ, Odd u ∧ (2 * m).factorial = 2 ^ m * m.factorial * u := by
  induction m with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ m ih =>
    rcases ih with ⟨u, hu, hfac⟩
    refine ⟨u * (2 * m + 1), hu.mul ⟨m, rfl⟩, ?_⟩
    have hstep : (2 * (m + 1)).factorial = (2 * m).factorial * (2 * m + 1) * (2 * (m + 1)) := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [hstep, hfac, Nat.factorial_succ, pow_succ]; ring

lemma factorial_factor (n : ℕ) : ∃ u : ℕ, Odd u ∧ n.factorial = 2 ^ factTwo n * u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨1, odd_one, by simp [factTwo]⟩
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : n = 2 * m := by omega
      rcases even_factorial_odd m with ⟨u₁, hu₁, hf₁⟩
      rcases ih m (by omega) with ⟨u₂, hu₂, hf₂⟩
      refine ⟨u₂ * u₁, hu₂.mul hu₁, ?_⟩
      have hft : factTwo n = m + factTwo m := by
        rw [factTwo_eq, if_neg hn0, show n / 2 = m by omega]
      rw [hft, pow_add, h2m, hf₁, hf₂]; ring
    · rcases even_factorial_odd m with ⟨u₁, hu₁, hf₁⟩
      rcases ih m (by omega) with ⟨u₂, hu₂, hf₂⟩
      refine ⟨u₂ * u₁ * (2 * m + 1), (hu₂.mul hu₁).mul ⟨m, rfl⟩, ?_⟩
      have hft : factTwo n = m + factTwo m := by
        rw [factTwo_eq, if_neg hn0, show n / 2 = m by omega]
      rw [hft, hm, Nat.factorial_succ, hf₁, hf₂, pow_add]; ring

lemma twoInt_two_pow_div_factorial {c j : ℕ} (hc : 1 ≤ c) (hj : 1 ≤ j) :
    TwoInt (((2 : ℚ) ^ (c * j) / (j.factorial : ℚ)) / (2 : ℚ) ^ ((c - 1) * j + 1)) := by
  rcases factorial_factor j with ⟨u, hu, hfj⟩
  have hle : (c - 1) * j + 1 + factTwo j ≤ c * j := by
    have hft := factTwo_le hj
    have hcj : c * j = (c - 1) * j + j := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    omega
  have heq : ((2 : ℚ) ^ (c * j) / (j.factorial : ℚ)) / (2 : ℚ) ^ ((c - 1) * j + 1) =
      (((2 : ℤ) ^ (c * j - ((c - 1) * j + 1 + factTwo j)) : ℤ) : ℚ) / ((u : ℤ) : ℚ) := by
    rw [hfj]; push_cast
    have hs : (2 : ℚ) ^ (c * j) =
        (2 : ℚ) ^ (c * j - ((c - 1) * j + 1 + factTwo j)) *
          (2 : ℚ) ^ ((c - 1) * j + 1) * (2 : ℚ) ^ factTwo j := by
      rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel hle]
    rw [hs]; field_simp
  rw [heq]; exact twoInt_div_int (natCast_odd hu)

/-! ### Uniqueness of first-order linear ODEs `F' = S * F` in `PowerSeries ℚ` -/

lemma powerSeries_eq_of_deriv {F G S : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff (R := ℚ) F = PowerSeries.constantCoeff (R := ℚ) G)
    (hF : ∀ m : ℕ, (m + 1 : ℚ) * PowerSeries.coeff (R := ℚ) (m + 1) F = PowerSeries.coeff (R := ℚ) m (S * F))
    (hG : ∀ m : ℕ, (m + 1 : ℚ) * PowerSeries.coeff (R := ℚ) (m + 1) G = PowerSeries.coeff (R := ℚ) m (S * G)) :
    F = G := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simpa using h0
    · have hmul : PowerSeries.coeff (R := ℚ) m (S * F) = PowerSeries.coeff (R := ℚ) m (S * G) := by
        simp only [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hlt : ij.2 < m + 1 := by
          have := Finset.mem_antidiagonal.mp hij; omega
        rw [ih ij.2 hlt]
      have hne : (m + 1 : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne ((hF m).trans (hmul.trans (hG m).symm))

lemma powerSeries_coeff_eq_of_deriv_lt {F G S : PowerSeries ℚ} {N : ℕ}
    (h0 : PowerSeries.coeff (R := ℚ) 0 F = PowerSeries.coeff (R := ℚ) 0 G)
    (hF : ∀ m < N, (m + 1 : ℚ) * PowerSeries.coeff (R := ℚ) (m + 1) F = PowerSeries.coeff (R := ℚ) m (S * F))
    (hG : ∀ m < N, (m + 1 : ℚ) * PowerSeries.coeff (R := ℚ) (m + 1) G = PowerSeries.coeff (R := ℚ) m (S * G)) :
    ∀ n ≤ N, PowerSeries.coeff (R := ℚ) n F = PowerSeries.coeff (R := ℚ) n G := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · exact h0
    · have hm : m < N := by omega
      have hmul : PowerSeries.coeff (R := ℚ) m (S * F) = PowerSeries.coeff (R := ℚ) m (S * G) := by
        simp only [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hle : ij.2 ≤ m := by have := Finset.mem_antidiagonal.mp hij; omega
        rw [ih ij.2 (by omega) (by omega)]
      have hne : (m + 1 : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne ((hF m hm).trans (hmul.trans (hG m hm).symm))

lemma deriv_coeff (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (R := ℚ) m (PowerSeries.derivative ℚ F) =
      (m + 1 : ℚ) * PowerSeries.coeff (R := ℚ) (m + 1) F := by
  rw [PowerSeries.coeff_derivative, mul_comm]

/-- Indicator of powers of `2`. -/
def isPow2 : ℕ → Bool
  | 0 => false
  | 1 => true
  | n + 2 => if (n + 2) % 2 = 0 then isPow2 ((n + 2) / 2) else false

def isPow2Ge2 : ℕ → Bool
  | 0 => false
  | 1 => false
  | n + 2 => isPow2 (n + 2)

lemma isPow2_eq_true (n : ℕ) : isPow2 n = true ↔ ∃ k : ℕ, 2 ^ k = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ⟨fun h => by simp [isPow2] at h, fun ⟨k, hk⟩ => absurd hk (Nat.ne_of_gt (by positivity))⟩
    · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp [isPow2]⟩
    · simp only [isPow2]
      split_ifs with hev
      · rw [ih ((m + 2) / 2) (by omega)]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ']; omega⟩
        · rintro ⟨_ | k, hk⟩
          · omega
          · exact ⟨k, by rw [pow_succ'] at hk; omega⟩
      · simp only [false_iff]
        rintro ⟨_ | k, hk⟩
        · omega
        · rw [pow_succ'] at hk; omega

lemma isPow2Ge2_eq_true (n : ℕ) : isPow2Ge2 n = true ↔ (∃ k : ℕ, 2 ^ k = n) ∧ 2 ≤ n := by
  rcases n with _ | _ | m
  · rw [isPow2Ge2]; exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => by omega⟩
  · rw [isPow2Ge2]; exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => by omega⟩
  · simp only [isPow2Ge2, isPow2_eq_true]; exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩

/-- Coefficients of the `2`-typical Artin-Hasse exponential `E₂(X) = exp(∑_{k≥0} X^{2^k} / 2^k)`. -/
def ahCoeff : ℕ → ℚ
  | 0 => 1
  | m + 1 =>
    (1 / (m + 1 : ℚ)) *
      ∑ j : Fin (m + 1), if isPow2 (m + 1 - j.1) then ahCoeff j.1 else 0

lemma ahCoeff_zero : ahCoeff 0 = 1 := by rw [ahCoeff]

lemma ahCoeff_succ (m : ℕ) :
    ahCoeff (m + 1) = (1 / (m + 1 : ℚ)) *
      ∑ j ∈ Finset.range (m + 1), if isPow2 (m + 1 - j) then ahCoeff j else 0 := by
  rw [ahCoeff]; congr 1; exact Fin.sum_univ_eq_sum_range (fun j => if isPow2 (m + 1 - j) then ahCoeff j else 0) (m + 1)

noncomputable def ahPS : PowerSeries ℚ := PowerSeries.mk ahCoeff
noncomputable def ahLogDeriv : PowerSeries ℚ :=
  PowerSeries.mk fun m => if isPow2 (m + 1) then 1 else 0
noncomputable def exp2PS : PowerSeries ℚ :=
  PowerSeries.mk fun n => (2 : ℚ) ^ n / (n.factorial : ℚ)
noncomputable def ahSqVarPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then ahCoeff (n / 2) else 0

lemma ahPS_deriv : PowerSeries.derivative ℚ ahPS = ahLogDeriv * ahPS := by
  ext m
  rw [deriv_coeff, ahPS, PowerSeries.coeff_mk, ahCoeff_succ, ← mul_assoc, one_div,
    mul_inv_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0), one_mul]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [ahLogDeriv, PowerSeries.coeff_mk, show m + 1 - (m - j) = j + 1 by omega]
  split_ifs <;> ring

lemma exp2PS_deriv : PowerSeries.derivative ℚ exp2PS = 2 * exp2PS := by
  ext m
  have hmul : PowerSeries.coeff (R := ℚ) m (2 * exp2PS) = 2 * PowerSeries.coeff (R := ℚ) m exp2PS := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from map_ofNat (PowerSeries.C) 2,
      PowerSeries.coeff_C_mul]
  rw [deriv_coeff, hmul, exp2PS, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Nat.factorial_succ, pow_succ', Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (m + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

lemma ahSqVarPS_deriv :
    PowerSeries.derivative ℚ ahSqVarPS =
      (PowerSeries.mk fun m => if isPow2Ge2 (m + 1) then (2 : ℚ) else 0) *
        ahSqVarPS := by
  ext m
  rw [deriv_coeff, ahSqVarPS, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hodd : (m + 1) % 2 = 0
  · rcases Nat.dvd_of_mod_eq_zero hodd with ⟨r, hr⟩
    have hrpos : 1 ≤ r := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨q, rfl⟩
    have hm1 : m + 1 = 2 * (q + 1) := hr
    have hdiv : (m + 1) / 2 = q + 1 := by omega
    rw [if_pos hodd, hdiv, ahCoeff_succ]
    have hq1 : (q + 1 : ℚ) ≠ 0 := by positivity
    have hlhs : (m + 1 : ℚ) * (1 / (q + 1 : ℚ) *
        ∑ j ∈ Finset.range (q + 1), if isPow2 (q + 1 - j) then ahCoeff j else 0) =
        2 * ∑ j ∈ Finset.range (q + 1), if isPow2 (q + 1 - j) then ahCoeff j else 0 := by
      have hm1q : (m + 1 : ℚ) = 2 * (q + 1 : ℚ) := by exact_mod_cast hm1
      rw [hm1q]; field_simp
    rw [hlhs, Finset.mul_sum]
    -- Keep only even second coordinates `ij.2 = 2 * j` with `j ≤ q`
    have hsum :
        (∑ ij ∈ Finset.antidiagonal m,
          (if isPow2Ge2 (ij.1 + 1) = true then (2 : ℚ) else 0) *
            (if ij.2 % 2 = 0 then ahCoeff (ij.2 / 2) else 0)) =
        ∑ j ∈ Finset.range (q + 1),
          (if isPow2Ge2 (m - 2 * j + 1) = true then (2 : ℚ) else 0) *
            ahCoeff j := by
      symm
      have hflt : (∑ j ∈ Finset.range (q + 1),
          (if isPow2Ge2 (m - 2 * j + 1) = true then (2 : ℚ) else 0) * ahCoeff j) =
          ∑ ij ∈ (Finset.antidiagonal m).filter (fun p => p.2 % 2 = 0),
            (if isPow2Ge2 (ij.1 + 1) = true then (2 : ℚ) else 0) *
              (if ij.2 % 2 = 0 then ahCoeff (ij.2 / 2) else 0) := by
        refine Finset.sum_nbij (fun j => (m - 2 * j, 2 * j)) ?_ ?_ ?_ ?_
        · intro j hj; have := Finset.mem_range.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩
        · intro j₁ _ j₂ _ h; have := congrArg Prod.snd h; dsimp at this; omega
        · intro ⟨a, b⟩ hab
          rcases Finset.mem_filter.mp hab with ⟨hab', hb⟩
          have := Finset.mem_antidiagonal.mp hab'
          exact ⟨b / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by ext <;> dsimp <;> omega⟩
        · intro j _; simp
      rw [hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      split_ifs <;> simp
    simp only [PowerSeries.coeff_mk]
    rw [hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjq : j < q + 1 := Finset.mem_range.mp hj
    have hdiff : m - 2 * j + 1 = 2 * (q + 1 - j) := by omega
    have hiff : isPow2Ge2 (2 * (q + 1 - j)) = isPow2 (q + 1 - j) := by
      apply Bool.eq_iff_iff.mpr
      rw [isPow2Ge2_eq_true, isPow2_eq_true, and_iff_left (by omega)]
      constructor
      · rintro ⟨_ | k, hk⟩
        · omega
        · exact ⟨k, by rw [pow_succ'] at hk; omega⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ', hk]⟩
    rw [hdiff, hiff]
    cases isPow2 (q + 1 - j) <;> simp
  · rw [if_neg hodd, mul_zero]; symm
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    simp only [PowerSeries.coeff_mk]
    by_cases hb : b % 2 = 0
    · have haodd : (a + 1) % 2 = 1 := by omega
      have hfalse : isPow2Ge2 (a + 1) = false := by
        by_contra ht
        simp only [Bool.not_eq_false, isPow2Ge2_eq_true] at ht
        rcases ht with ⟨⟨_ | k, hk⟩, h2⟩
        · omega
        · rw [pow_succ'] at hk; omega
      simp [hfalse]
    · simp [hb]

lemma ahPS_sq : ahPS * ahPS = exp2PS * ahSqVarPS := by
  refine powerSeries_eq_of_deriv (S := (2 : PowerSeries ℚ) * ahLogDeriv) ?_ ?_ ?_
  · simp [ahPS, exp2PS, ahSqVarPS, ahCoeff_zero]
  · intro m
    rw [← deriv_coeff, Derivation.leibniz, ahPS_deriv]; simp only [smul_eq_mul]
    congr 1; ring
  · intro m
    rw [← deriv_coeff, Derivation.leibniz, exp2PS_deriv, ahSqVarPS_deriv]; simp only [smul_eq_mul]
    have hS : (2 : PowerSeries ℚ) +
        (PowerSeries.mk fun n => if isPow2Ge2 (n + 1) then (2 : ℚ) else 0) =
        (2 : PowerSeries ℚ) * ahLogDeriv := by
      ext n
      have h2eq : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := (map_ofNat PowerSeries.C 2).symm
      have h2c : PowerSeries.coeff (R := ℚ) n (2 : PowerSeries ℚ) = if n = 0 then 2 else 0 := by
        rw [h2eq, PowerSeries.coeff_C]
      have h2m : PowerSeries.coeff (R := ℚ) n ((2 : PowerSeries ℚ) * ahLogDeriv) =
          2 * PowerSeries.coeff (R := ℚ) n ahLogDeriv := by
        rw [h2eq, PowerSeries.coeff_C_mul]
      rw [map_add, h2c, h2m, PowerSeries.coeff_mk, ahLogDeriv, PowerSeries.coeff_mk]
      rcases n with _ | n
      · simp [isPow2, isPow2Ge2]
      · have hge : isPow2Ge2 (n + 1 + 1) = isPow2 (n + 1 + 1) := rfl
        simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add, hge]
        cases isPow2 (n + 1 + 1) <;> simp
    rw [← hS]; congr 1; ring

/-- Integrality of the `2`-typical Artin-Hasse exponential: `ahCoeff n ∈ ℤ_{(2)}` for all `n`. -/
theorem twoInt_ahCoeff (n : ℕ) : TwoInt (ahCoeff n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n'
    · rw [ahCoeff_zero]; exact twoInt_one
    set m := n' + 1
    have hm : 1 ≤ m := Nat.succ_pos n'
    have hcoeff := congrArg (PowerSeries.coeff (R := ℚ) m) ahPS_sq
    simp only [PowerSeries.coeff_mul, ahPS, exp2PS, ahSqVarPS, PowerSeries.coeff_mk] at hcoeff
    -- LHS = 2 * ahCoeff m + ∑_{j=1}^{m-1} ahCoeff j * ahCoeff (m - j)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    have hlhs :
        (∑ j ∈ Finset.range (m + 1), ahCoeff j * ahCoeff (m - j)) =
          2 * ahCoeff m + ∑ j ∈ Finset.Ico 1 m, ahCoeff j * ahCoeff (m - j) := by
      rw [Finset.sum_range_succ, show m - m = 0 by omega, ahCoeff_zero, mul_one]
      have h0 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), Nat.sub_zero, ahCoeff_zero, one_mul]; ring
    rw [hlhs] at hcoeff
    by_cases hmev : m % 2 = 0
    · set r := m / 2
      have hmr : m = 2 * r := by omega
      have hrm : r < m := by omega
      have hmid :
          (∑ j ∈ Finset.Ico 1 m, ahCoeff j * ahCoeff (m - j)) =
            ahCoeff r ^ 2 + 2 * ∑ j ∈ Finset.Ico 1 r, ahCoeff j * ahCoeff (m - j) := by
        have hsplit : Finset.Ico 1 m =
            Finset.Ico 1 r ∪ (insert r (Finset.Ico (r + 1) m)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_union (by
            refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
            simp only [Finset.mem_Ico, Finset.mem_insert] at hj1 hj2; omega),
          Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), show m - r = r by omega, ← sq]
        have hsym : (∑ j ∈ Finset.Ico (r + 1) m, ahCoeff j * ahCoeff (m - j)) =
            ∑ j ∈ Finset.Ico 1 r, ahCoeff j * ahCoeff (m - j) := by
          refine Finset.sum_nbij (fun j => m - j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega))
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; dsimp only at h; omega
          · intro j hj
            have hj2 := Finset.mem_Ico.mp hj
            exact ⟨m - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
          · intro j hj; simp only [Finset.mem_Ico] at hj
            rw [show m - (m - j) = j by omega, mul_comm]
        rw [hsym]; ring
      have hrhs :
          (∑ j ∈ Finset.range (m + 1),
            (2 : ℚ) ^ j / (j.factorial : ℚ) *
              (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0)) =
          ahCoeff r + ∑ j ∈ Finset.Ico 1 (m + 1),
            (2 : ℚ) ^ j / (j.factorial : ℚ) *
              (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0) := by
        have h0 : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h0, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), Nat.sub_zero, if_pos hmev]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]; rfl
      have heq : ahCoeff m =
          (ahCoeff r - ahCoeff r ^ 2) / 2 -
            (∑ j ∈ Finset.Ico 1 r, ahCoeff j * ahCoeff (m - j)) +
            ∑ j ∈ Finset.Ico 1 (m + 1),
              (((2 : ℚ) ^ j / (j.factorial : ℚ)) / 2) *
                (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0) := by
        rw [hmid, hrhs] at hcoeff
        have hdiv2 : (∑ j ∈ Finset.Ico 1 (m + 1),
            (((2 : ℚ) ^ j / (j.factorial : ℚ)) / 2) *
              (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0)) =
            (1 / 2 : ℚ) * ∑ j ∈ Finset.Ico 1 (m + 1),
              (2 : ℚ) ^ j / (j.factorial : ℚ) *
                (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdiv2]; linarith
      rw [heq]
      refine twoInt_add (twoInt_sub (twoInt_fermat (ih r hrm)) ?_) ?_
      · refine twoInt_sum _ _ fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        exact twoInt_mul (ih j (by omega)) (ih (m - j) (by omega))
      · refine twoInt_sum _ _ fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        refine twoInt_mul ?_ ?_
        · simpa using twoInt_two_pow_div_factorial (c := 1) (j := j) le_rfl hj.1
        · split_ifs
          · exact ih ((m - j) / 2) (by omega)
          · exact twoInt_zero
    · have hpair :
          (∑ j ∈ Finset.Ico 1 m, ahCoeff j * ahCoeff (m - j)) =
            2 * ∑ j ∈ Finset.Ico 1 ((m + 1) / 2), ahCoeff j * ahCoeff (m - j) := by
        have hsplit : Finset.Ico 1 m =
            Finset.Ico 1 ((m + 1) / 2) ∪ Finset.Ico ((m + 1) / 2) m := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        rw [hsplit, Finset.sum_union (by
          refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
          simp only [Finset.mem_Ico] at hj1 hj2; omega)]
        have hsym : (∑ j ∈ Finset.Ico ((m + 1) / 2) m, ahCoeff j * ahCoeff (m - j)) =
            ∑ j ∈ Finset.Ico 1 ((m + 1) / 2), ahCoeff j * ahCoeff (m - j) := by
          refine Finset.sum_nbij (fun j => m - j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega))
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; dsimp only at h; omega
          · intro j hj
            have hj2 := Finset.mem_Ico.mp hj
            exact ⟨m - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
          · intro j hj; simp only [Finset.mem_Ico] at hj
            rw [show m - (m - j) = j by omega, mul_comm]
        rw [hsym]; ring
      have hrhs :
          (∑ j ∈ Finset.range (m + 1),
            (2 : ℚ) ^ j / (j.factorial : ℚ) *
              (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0)) =
          ∑ j ∈ Finset.Ico 1 (m + 1),
            (2 : ℚ) ^ j / (j.factorial : ℚ) *
              (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0) := by
        have h0 : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h0, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), Nat.sub_zero, if_neg hmev]; simp only [mul_zero, zero_add]
      have heq : ahCoeff m =
          -(∑ j ∈ Finset.Ico 1 ((m + 1) / 2), ahCoeff j * ahCoeff (m - j)) +
            ∑ j ∈ Finset.Ico 1 (m + 1),
              (((2 : ℚ) ^ j / (j.factorial : ℚ)) / 2) *
                (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0) := by
        rw [hpair, hrhs] at hcoeff
        have hdiv2 : (∑ j ∈ Finset.Ico 1 (m + 1),
            (((2 : ℚ) ^ j / (j.factorial : ℚ)) / 2) *
              (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0)) =
            (1 / 2 : ℚ) * ∑ j ∈ Finset.Ico 1 (m + 1),
              (2 : ℚ) ^ j / (j.factorial : ℚ) *
                (if (m - j) % 2 = 0 then ahCoeff ((m - j) / 2) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdiv2]; linarith
      rw [heq]
      refine twoInt_add (twoInt_neg ?_) ?_
      · refine twoInt_sum _ _ fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        exact twoInt_mul (ih j (by omega)) (ih (m - j) (by omega))
      · refine twoInt_sum _ _ fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        refine twoInt_mul ?_ ?_
        · simpa using twoInt_two_pow_div_factorial (c := 1) (j := j) le_rfl hj.1
        · split_ifs
          · exact ih ((m - j) / 2) (by omega)
          · exact twoInt_zero

/-! ### Dwork Frobenius series `g(t) = exp(-2t + 2t²)` and `g⁻¹(t) = exp(2t - 2t²)` -/

def dworkG : ℕ → ℚ
  | 0 => 1
  | 1 => -2
  | m + 2 => (1 / (m + 2 : ℚ)) * (-2 * dworkG (m + 1) + 4 * dworkG m)

def dworkGInv : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | m + 2 => (1 / (m + 2 : ℚ)) * (2 * dworkGInv (m + 1) - 4 * dworkGInv m)

noncomputable def dworkGPS : PowerSeries ℚ := PowerSeries.mk dworkG
noncomputable def dworkGInvPS : PowerSeries ℚ := PowerSeries.mk dworkGInv

lemma dworkG_ode (m : ℕ) :
    (m + 1 : ℚ) * dworkG (m + 1) = -2 * dworkG m + if m = 0 then 0 else 4 * dworkG (m - 1) := by
  rcases m with _ | m
  · simp [dworkG]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show dworkG (m + 1 + 1) = (1 / (m + 2 : ℚ)) * (-2 * dworkG (m + 1) + 4 * dworkG m) from rfl]; push_cast
    have hne : (m + 2 : ℚ) ≠ 0 := by positivity
    have heq : (m + 1 + 1 : ℚ) = (m + 2 : ℚ) := by ring
    rw [heq]; field_simp

lemma dworkGInv_ode (m : ℕ) :
    (m + 1 : ℚ) * dworkGInv (m + 1) =
      2 * dworkGInv m - if m = 0 then 0 else 4 * dworkGInv (m - 1) := by
  rcases m with _ | m
  · simp [dworkGInv]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show dworkGInv (m + 1 + 1) = (1 / (m + 2 : ℚ)) * (2 * dworkGInv (m + 1) - 4 * dworkGInv m) from rfl]; push_cast
    have hne : (m + 2 : ℚ) ≠ 0 := by positivity
    have heq : (m + 1 + 1 : ℚ) = (m + 2 : ℚ) := by ring
    rw [heq]; field_simp

lemma dworkGPS_deriv :
    PowerSeries.derivative ℚ dworkGPS = (-2 + 4 * PowerSeries.X) * dworkGPS := by
  ext m
  have h1 : PowerSeries.coeff (R := ℚ) m ((-2 : PowerSeries ℚ) * dworkGPS) = -2 * dworkG m := by
    rw [show (-2 : PowerSeries ℚ) = PowerSeries.C (-2 : ℚ) by rw [map_neg, map_ofNat], PowerSeries.coeff_C_mul,
      dworkGPS, PowerSeries.coeff_mk]
  have h2 : PowerSeries.coeff (R := ℚ) m ((4 * PowerSeries.X : PowerSeries ℚ) * dworkGPS) =
      if m = 0 then 0 else 4 * dworkG (m - 1) := by
    rw [mul_assoc, show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat _ 4).symm,
      PowerSeries.coeff_C_mul]
    rcases m with _ | m <;> simp [dworkGPS]
  rw [deriv_coeff, dworkGPS, PowerSeries.coeff_mk, dworkG_ode, ← h1, ← h2, ← map_add, ← add_mul]; rfl

lemma dworkGInvPS_deriv :
    PowerSeries.derivative ℚ dworkGInvPS = (2 - 4 * PowerSeries.X) * dworkGInvPS := by
  ext m
  have h1 : PowerSeries.coeff (R := ℚ) m ((2 : PowerSeries ℚ) * dworkGInvPS) = 2 * dworkGInv m := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat _ 2).symm,
      PowerSeries.coeff_C_mul, dworkGInvPS, PowerSeries.coeff_mk]
  have h2 : PowerSeries.coeff (R := ℚ) m ((4 * PowerSeries.X : PowerSeries ℚ) * dworkGInvPS) =
      if m = 0 then 0 else 4 * dworkGInv (m - 1) := by
    rw [mul_assoc, show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat _ 4).symm,
      PowerSeries.coeff_C_mul]
    rcases m with _ | m <;> simp [dworkGInvPS]
  rw [deriv_coeff, dworkGInvPS, PowerSeries.coeff_mk, dworkGInv_ode, ← h1, ← h2, ← map_sub, ← sub_mul]; rfl

theorem dworkGPS_mul_inv : dworkGPS * dworkGInvPS = 1 := by
  refine powerSeries_eq_of_deriv (S := 0) ?_ ?_ ?_
  · simp [dworkGPS, dworkGInvPS, dworkG, dworkGInv]
  · intro m
    rw [← deriv_coeff, Derivation.leibniz, dworkGPS_deriv, dworkGInvPS_deriv, zero_mul]
    simp only [smul_eq_mul]
    have hz : dworkGPS * ((2 - 4 * PowerSeries.X) * dworkGInvPS) +
        dworkGInvPS * ((-2 + 4 * PowerSeries.X) * dworkGPS) = 0 := by ring
    rw [hz]
  · intro m; simp

/-- `exp(-2^{2^k - k} X^{2^k})` for `k ≥ 2`. -/
noncomputable def corrFactor (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 ^ k = 0 then
      (-(2 : ℚ) ^ (2 ^ k - k)) ^ (n / 2 ^ k) / ((n / 2 ^ k).factorial : ℚ)
    else 0

lemma three_mul_two_pow_ge {k : ℕ} (hk : 2 ≤ k) : 4 * k + 4 ≤ 3 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2; norm_num
    · have := ih (by omega); rw [pow_succ]; omega

lemma corrFactor_twoDiv4 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    TwoDiv4 n (PowerSeries.coeff (R := ℚ) n (corrFactor k)) := by
  rw [corrFactor, PowerSeries.coeff_mk]
  split_ifs with hdvd
  · set j := n / 2 ^ k
    have hnj : n = j * 2 ^ k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)).symm
    rcases eq_or_ne j 0 with hj0 | hj0
    · simp [hj0, hnj, TwoDiv4, twoInt_one]
    have hc : 1 ≤ 2 ^ k - k := by
      have := three_mul_two_pow_ge hk; omega
    have hsign : (-(2 : ℚ) ^ (2 ^ k - k)) ^ j / (j.factorial : ℚ) =
        (-1 : ℚ) ^ j * ((2 : ℚ) ^ ((2 ^ k - k) * j) / (j.factorial : ℚ)) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_div_assoc]
    rw [hsign]
    refine twoDiv4_of_twoInt_div_pow (e := (2 ^ k - k - 1) * j + 1) ?_ ?_
    · have h3 := three_mul_two_pow_ge hk
      have h4 : 2 ^ k ≤ 4 * (2 ^ k - k - 1) := by omega
      calc n = j * 2 ^ k := hnj
        _ ≤ j * (4 * (2 ^ k - k - 1)) := Nat.mul_le_mul_left j h4
        _ ≤ 4 * ((2 ^ k - k - 1) * j + 1) := by linarith
    · rw [mul_div_assoc]
      exact twoInt_mul (twoInt_pow (twoInt_intCast (-1)) j)
        (twoInt_two_pow_div_factorial hc (Nat.pos_of_ne_zero hj0))
  · exact twoDiv4_zero n

lemma corrFactor_deriv {k : ℕ} :
    PowerSeries.derivative ℚ (corrFactor k) =
      (-(2 : ℚ) ^ (2 ^ k) : ℚ) • (PowerSeries.X ^ (2 ^ k - 1) * corrFactor k) := by
  have hkpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hkle : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  ext m
  rw [deriv_coeff, corrFactor, PowerSeries.coeff_mk, map_smul, smul_eq_mul]
  by_cases hdvd : (m + 1) % 2 ^ k = 0
  · set j := (m + 1) / 2 ^ k
    have hmj : m + 1 = j * 2 ^ k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)).symm
    have hjpos : 1 ≤ j := by
      rcases j with _ | j
      · simp at hmj
      · omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨q, hjq⟩
    have hmj' : m + 1 = (q + 1) * 2 ^ k := by rw [hjq] at hmj; exact hmj
    have h1pow : 2 ^ k ≤ (q + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
    have hsub : 2 ^ k - 1 ≤ m := by omega
    rw [if_pos hdvd, hjq, PowerSeries.coeff_X_pow_mul']
    rw [if_pos hsub, PowerSeries.coeff_mk]
    have hmq : m - (2 ^ k - 1) = q * 2 ^ k := by have : (q + 1) * 2 ^ k = q * 2 ^ k + 2 ^ k := Nat.succ_mul q (2 ^ k); omega
    have hmod : (q * 2 ^ k) % 2 ^ k = 0 := Nat.mul_mod_left q (2 ^ k)
    have hdiv : (q * 2 ^ k) / 2 ^ k = q := Nat.mul_div_left q (by positivity)
    rw [hmq, if_pos hmod, hdiv]
    change (m + 1 : ℚ) * ((-(2 : ℚ) ^ (2 ^ k - k)) ^ (q + 1) / ((q + 1).factorial : ℚ)) = _
    have hm1q : (m + 1 : ℚ) = (q + 1 : ℚ) * (2 : ℚ) ^ k := by
      have : m + 1 = (q + 1) * 2 ^ k := hmj'
      exact_mod_cast this
    have h2pow : (2 : ℚ) ^ k * (2 : ℚ) ^ (2 ^ k - k) = (2 : ℚ) ^ (2 ^ k) := by
      rw [← pow_add, Nat.add_sub_of_le hkle]
    rw [hm1q, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hq1 : (q + 1 : ℚ) ≠ 0 := by positivity
    have hqf : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    field_simp
    push_cast; rw [← h2pow]; ring
  · rw [if_neg hdvd, mul_zero, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [PowerSeries.coeff_mk, if_neg, mul_zero]
      intro hmod
      apply hdvd
      have : m + 1 = (m - (2 ^ k - 1)) + 2 ^ k := by omega
      rw [this, Nat.add_mod_right]; exact hmod
    · simp

lemma twoDiv4_mul_series {F G : PowerSeries ℚ}
    (hF : ∀ n, TwoDiv4 n (PowerSeries.coeff (R := ℚ) n F))
    (hG : ∀ n, TwoDiv4 n (PowerSeries.coeff (R := ℚ) n G)) (n : ℕ) :
    TwoDiv4 n (PowerSeries.coeff (R := ℚ) n (F * G)) := by
  rw [PowerSeries.coeff_mul]
  refine twoDiv4_sum n _ _ fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij]
  exact twoDiv4_mul (hF ij.1) (hG ij.2)

noncomputable def ahScaled : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-2 : ℚ) ^ n * ahCoeff n

lemma ahScaled_deriv :
    PowerSeries.derivative ℚ ahScaled =
      (PowerSeries.mk fun m => if isPow2 (m + 1) then (-2 : ℚ) ^ (m + 1) else 0) * ahScaled := by
  ext m
  have h := congrArg (fun q => (-2 : ℚ) ^ (m + 1) * q)
    (congrArg (PowerSeries.coeff (R := ℚ) m) ahPS_deriv)
  simp only [deriv_coeff, ahPS, ahLogDeriv, PowerSeries.coeff_mul, PowerSeries.coeff_mk] at h
  rw [deriv_coeff, ahScaled, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  calc (m + 1 : ℚ) * ((-2 : ℚ) ^ (m + 1) * ahCoeff (m + 1))
      = (-2 : ℚ) ^ (m + 1) * ((m + 1 : ℚ) * ahCoeff (m + 1)) := by ring
    _ = (-2 : ℚ) ^ (m + 1) * ∑ ij ∈ Finset.antidiagonal m,
          (if isPow2 (ij.1 + 1) = true then 1 else 0) * ahCoeff ij.2 := h
    _ = ∑ ij ∈ Finset.antidiagonal m,
          (if isPow2 (ij.1 + 1) = true then (-2 : ℚ) ^ (ij.1 + 1) else 0) *
            ((-2 : ℚ) ^ ij.2 * ahCoeff ij.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hs : m + 1 = (ij.1 + 1) + ij.2 := by
          have := Finset.mem_antidiagonal.mp hij; omega
        rw [hs, pow_add]; split_ifs <;> ring
    _ = _ := Finset.sum_congr rfl fun p _ => by simp only [PowerSeries.coeff_mk]

noncomputable def corrProd : ℕ → PowerSeries ℚ
  | 0 => 1
  | K + 1 => corrProd K * corrFactor (K + 2)

lemma corrProd_twoDiv4 (K : ℕ) : ∀ n, TwoDiv4 n (PowerSeries.coeff (R := ℚ) n (corrProd K)) := by
  induction K with
  | zero =>
    intro n
    rcases n with _ | n
    · simp [corrProd, TwoDiv4, twoInt_one]
    · simp [corrProd, twoDiv4_zero]
  | succ K ih =>
    exact twoDiv4_mul_series ih (corrFactor_twoDiv4 (by omega))

lemma corrProd_deriv (K : ℕ) :
    PowerSeries.derivative ℚ (corrProd K) =
      -(∑ k ∈ Finset.range K,
          ((2 : ℚ) ^ (2 ^ (k + 2))) • (PowerSeries.X ^ (2 ^ (k + 2) - 1) : PowerSeries ℚ)) *
        corrProd K := by
  induction K with
  | zero => simp [corrProd]
  | succ K ih =>
    rw [corrProd, Derivation.leibniz, ih, corrFactor_deriv, Finset.sum_range_succ]; simp only [smul_eq_mul]
    simp only [Algebra.smul_def, map_neg, map_pow, map_ofNat]
    ring

/-- Main valuation theorem for Dwork's Frobenius factor `g(t) = exp(-2t + 2t²)`:
`4 * v₂(dworkG n) ≥ n` for every `n : ℕ`. -/
theorem dworkG_twoDiv4 (n : ℕ) : TwoDiv4 n (dworkG n) := by
  set F := ahScaled * corrProd n
  have hEq : dworkG n = PowerSeries.coeff (R := ℚ) n F := by
    rw [show dworkG n = PowerSeries.coeff (R := ℚ) n dworkGPS by simp [dworkGPS]]
    refine powerSeries_coeff_eq_of_deriv_lt (F := dworkGPS) (G := F)
      (S := -2 + 4 * PowerSeries.X) (N := n) ?_ ?_ ?_ n le_rfl
    · have hc0 : ∀ K, PowerSeries.constantCoeff (R := ℚ) (corrProd K) = 1 := by
        intro K; induction K with
        | zero => simp [corrProd]
        | succ K ih => simp [corrProd, ih, corrFactor]
      simp [dworkGPS, dworkG, F, ahScaled, ahCoeff_zero, hc0 n]
    · intro m _; rw [← deriv_coeff, dworkGPS_deriv]
    · intro m hm
      rw [← deriv_coeff]
      have hd : PowerSeries.derivative ℚ F =
          ((PowerSeries.mk fun r => if isPow2 (r + 1) then (-2 : ℚ) ^ (r + 1) else 0) -
            ∑ k ∈ Finset.range n,
              ((2 : ℚ) ^ (2 ^ (k + 2))) • (PowerSeries.X ^ (2 ^ (k + 2) - 1) : PowerSeries ℚ)) *
            F := by
        change PowerSeries.derivative ℚ (ahScaled * corrProd n) = _
        rw [Derivation.leibniz, ahScaled_deriv, corrProd_deriv]; simp only [smul_eq_mul]; ring
      rw [hd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
      congr 1
      have ham : a < n := by have := Finset.mem_antidiagonal.mp hab; omega
      rw [map_sub, PowerSeries.coeff_mk, map_sum]
      have hX : ∀ r : ℕ, PowerSeries.coeff (R := ℚ) r (-2 + 4 * PowerSeries.X : PowerSeries ℚ) =
          if r = 0 then -2 else if r = 1 then 4 else 0 := by
        intro r
        rw [map_add, show (-2 : PowerSeries ℚ) = PowerSeries.C (-2 : ℚ) by rw [map_neg, map_ofNat],
          show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat _ 4).symm,
          PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        rcases r with _ | _ | r <;> simp
      rw [hX a]
      rcases a with _ | _ | a'
      · have hp : isPow2 1 = true := (isPow2_eq_true 1).mpr ⟨0, rfl⟩
        have hs : (∑ k ∈ Finset.range n,
            PowerSeries.coeff (R := ℚ) 0 (((2 : ℚ) ^ 2 ^ (k + 2)) •
              (PowerSeries.X ^ (2 ^ (k + 2) - 1) : PowerSeries ℚ))) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : 2 ^ (k + 2) - 1 ≠ 0 := by
            have : 4 ≤ 2 ^ (k + 2) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          simp [PowerSeries.coeff_X_pow, hne.symm]
        rw [hs]; simp [hp]
      · have hp : isPow2 2 = true := (isPow2_eq_true 2).mpr ⟨1, rfl⟩
        have hs : (∑ k ∈ Finset.range n,
            PowerSeries.coeff (R := ℚ) 1 (((2 : ℚ) ^ 2 ^ (k + 2)) •
              (PowerSeries.X ^ (2 ^ (k + 2) - 1) : PowerSeries ℚ))) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : 1 ≠ 2 ^ (k + 2) - 1 := by
            have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          simp [PowerSeries.coeff_X_pow, hne]
        rw [hs]; simp [hp]; norm_num
      · set r := a' + 3
        dsimp only
        by_cases hp : isPow2 r = true
        · rcases (isPow2_eq_true r).mp hp with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            rcases k with _ | _ | k <;> simp_all <;> omega
          set j := k - 2
          have hkj : k = j + 2 := by omega
          have hjn : j < n := by
            have : k < 2 ^ k := Nat.lt_two_pow_self
            omega
          have hs : (∑ i ∈ Finset.range n,
              PowerSeries.coeff (R := ℚ) (a' + 1 + 1)
                (((2 : ℚ) ^ 2 ^ (i + 2)) •
                  (PowerSeries.X ^ (2 ^ (i + 2) - 1) : PowerSeries ℚ))) =
              (2 : ℚ) ^ r := by
            rw [Finset.sum_eq_single j]
            · simp only [map_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
              have heq : a' + 1 + 1 = 2 ^ (j + 2) - 1 := by rw [← hkj, hk]; omega
              rw [if_pos heq, mul_one, ← hkj, hk]
            · intro i _ hij
              simp only [map_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
              have hne : a' + 1 + 1 ≠ 2 ^ (i + 2) - 1 := by
                intro heq
                have h2 : 2 ^ (i + 2) = 2 ^ (j + 2) := by
                  have h1 : 1 ≤ 2 ^ (i + 2) := Nat.one_le_two_pow
                  have h2 : a' + 1 + 1 = 2 ^ (j + 2) - 1 := by rw [← hkj, hk]; omega
                  have h3 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
                  omega
                have := Nat.pow_right_injective (by norm_num : 1 < 2) h2
                omega
              rw [if_neg hne, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr hjn) hnot
          have heven : (-2 : ℚ) ^ r = (2 : ℚ) ^ r :=
            Even.neg_pow ⟨2 ^ (k - 1), by
              rw [← hk, ← two_mul, ← pow_succ', show k - 1 + 1 = k by omega]⟩ 2
          rw [if_pos hp, heven, hs]; simp
        · have hs : (∑ i ∈ Finset.range n,
              PowerSeries.coeff (R := ℚ) (a' + 1 + 1)
                (((2 : ℚ) ^ 2 ^ (i + 2)) •
                  (PowerSeries.X ^ (2 ^ (i + 2) - 1) : PowerSeries ℚ))) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            simp only [map_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
            have hne : a' + 1 + 1 ≠ 2 ^ (i + 2) - 1 := by
              intro heq
              apply hp
              refine (isPow2_eq_true r).mpr ⟨i + 2, ?_⟩
              have : 1 ≤ 2 ^ (i + 2) := Nat.one_le_two_pow
              omega
            rw [if_neg hne, mul_zero]
          rw [if_neg hp, hs]; simp
  rw [hEq]
  refine twoDiv4_mul_series ?_ (corrProd_twoDiv4 n) n
  intro m
  rw [ahScaled, PowerSeries.coeff_mk]
  refine twoDiv4_of_twoInt_div_pow (e := m) (by omega) ?_
  have heq : (-2 : ℚ) ^ m * ahCoeff m / (2 : ℚ) ^ m = (-1 : ℚ) ^ m * ahCoeff m := by
    have : (-2 : ℚ) ^ m = (-1 : ℚ) ^ m * (2 : ℚ) ^ m := by rw [← mul_pow]; norm_num
    rw [this]; field_simp
  rw [heq]
  exact twoInt_mul (twoInt_pow (twoInt_intCast (-1)) m) (twoInt_ahCoeff m)

/-- Valuation theorem for the inverse Dwork factor `g⁻¹(t) = exp(2t - 2t²) = g(-t) * exp(-4t²)`:
`4 * v₂(dworkGInv n) ≥ n` for every `n : ℕ`. -/
theorem dworkGInv_twoDiv4 (n : ℕ) : TwoDiv4 n (dworkGInv n) := by
  let gNeg : PowerSeries ℚ := PowerSeries.mk fun m => (-1 : ℚ) ^ m * dworkG m
  let expNeg4 : PowerSeries ℚ :=
    PowerSeries.mk fun m => if m % 2 = 0 then (-4 : ℚ) ^ (m / 2) / ((m / 2).factorial : ℚ) else 0
  have hgNegD : PowerSeries.derivative ℚ gNeg = (2 + 4 * PowerSeries.X) * gNeg := by
    ext m
    rw [deriv_coeff, show PowerSeries.coeff (R := ℚ) (m + 1) gNeg = (-1 : ℚ) ^ (m + 1) * dworkG (m + 1) from PowerSeries.coeff_mk _ _]
    have h1 : (m + 1 : ℚ) * ((-1 : ℚ) ^ (m + 1) * dworkG (m + 1)) =
        (-1 : ℚ) ^ (m + 1) * ((m + 1 : ℚ) * dworkG (m + 1)) := by ring
    rw [h1, dworkG_ode, add_mul, map_add]
    have hc1 : PowerSeries.coeff (R := ℚ) m ((2 : PowerSeries ℚ) * gNeg) =
        2 * ((-1 : ℚ) ^ m * dworkG m) := by
      rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul]; exact congrArg (2 * ·) (PowerSeries.coeff_mk _ _)
    have hc2 : PowerSeries.coeff (R := ℚ) m ((4 * PowerSeries.X : PowerSeries ℚ) * gNeg) =
        if m = 0 then 0 else 4 * ((-1 : ℚ) ^ (m - 1) * dworkG (m - 1)) := by
      rw [mul_assoc]
      have hc : PowerSeries.coeff (R := ℚ) m ((4 : PowerSeries ℚ) * (PowerSeries.X * gNeg)) =
          4 * PowerSeries.coeff (R := ℚ) m (PowerSeries.X * gNeg) := by
        rw [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat _ 4).symm, PowerSeries.coeff_C_mul]
      rw [hc]
      rcases m with _ | m <;> simp [gNeg, PowerSeries.coeff_mk]
    rw [hc1, hc2]
    rcases m with _ | m
    · simp
    · simp [pow_succ]; ring
  have hexpD : PowerSeries.derivative ℚ expNeg4 = (-8 * PowerSeries.X) * expNeg4 := by
    ext m
    have hc : PowerSeries.coeff (R := ℚ) m ((-8 * PowerSeries.X) * expNeg4) =
        -8 * PowerSeries.coeff (R := ℚ) m (PowerSeries.X * expNeg4) := by
      rw [mul_assoc, show (-8 : PowerSeries ℚ) = PowerSeries.C (-8 : ℚ) by rw [map_neg, map_ofNat],
        PowerSeries.coeff_C_mul]
    calc PowerSeries.coeff (R := ℚ) m ((PowerSeries.derivative ℚ) expNeg4)
        = (m + 1 : ℚ) * (if (m + 1) % 2 = 0 then (-4 : ℚ) ^ ((m + 1) / 2) / (((m + 1) / 2).factorial : ℚ) else 0) := by
          rw [deriv_coeff]; exact congrArg _ (PowerSeries.coeff_mk _ _)
      _ = -8 * PowerSeries.coeff (R := ℚ) m (PowerSeries.X * expNeg4) := by
          clear hc
          rcases m with _ | m
          · simp
          · simp only [PowerSeries.coeff_succ_X_mul, show ∀ k, PowerSeries.coeff (R := ℚ) k expNeg4 = _ from fun k => PowerSeries.coeff_mk k _]
            by_cases hmod : m % 2 = 0
            · have hmod2 : (m + 2) % 2 = 0 := by omega
              set q := m / 2
              have hdiv2 : (m + 2) / 2 = q + 1 := by omega
              rw [show m + 1 + 1 = m + 2 from rfl]
              rw [if_pos hmod2, if_pos hmod, hdiv2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
              have hm2q : (m + 1 + 1 : ℚ) = 2 * (q + 1 : ℚ) := by
                have : m + 1 + 1 = 2 * (q + 1) := by omega
                exact_mod_cast this
              push_cast at hm2q ⊢
              rw [hm2q]
              have hq1 : (q + 1 : ℚ) ≠ 0 := by positivity
              have hqf : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
              field_simp; ring
            · have hmod2 : (m + 1 + 1) % 2 ≠ 0 := by omega
              rw [if_neg hmod2, if_neg hmod]; ring
      _ = PowerSeries.coeff (R := ℚ) m ((-8 * PowerSeries.X) * expNeg4) := hc.symm
  have hEq : dworkGInvPS = gNeg * expNeg4 := by
    refine powerSeries_eq_of_deriv (S := 2 - 4 * PowerSeries.X) ?_ ?_ ?_
    · simp [dworkGInvPS, dworkGInv, gNeg, expNeg4, dworkG]
    · intro m; rw [← deriv_coeff, dworkGInvPS_deriv]
    · intro m
      rw [← deriv_coeff, Derivation.leibniz, hgNegD, hexpD]; simp only [smul_eq_mul]
      congr 1; ring
  have hc := congrArg (PowerSeries.coeff (R := ℚ) n) hEq
  rw [dworkGInvPS, PowerSeries.coeff_mk] at hc
  rw [hc]
  refine twoDiv4_mul_series ?_ ?_ n
  · intro m
    rw [show PowerSeries.coeff (R := ℚ) m gNeg = _ from PowerSeries.coeff_mk m _]
    have hsign : (-1 : ℚ) ^ m * dworkG m = dworkG m ∨ (-1 : ℚ) ^ m * dworkG m = -dworkG m := by
      rcases neg_one_pow_eq_or ℚ m with h | h <;> [left; right] <;> simp [h]
    rcases hsign with h | h <;> rw [h]
    · exact dworkG_twoDiv4 m
    · exact twoDiv4_neg (dworkG_twoDiv4 m)
  · intro m
    rw [show PowerSeries.coeff (R := ℚ) m expNeg4 = _ from PowerSeries.coeff_mk m _]
    split_ifs with hmod
    · set j := m / 2
      have hmj : m = 2 * j := by omega
      rcases eq_or_ne j 0 with hj0 | hj0
      · simp [hj0, hmj, TwoDiv4, twoInt_one]
      refine twoDiv4_of_twoInt_div_pow (e := j + 1) (by omega) ?_
      have hs : (-4 : ℚ) ^ j / (j.factorial : ℚ) / (2 : ℚ) ^ (j + 1) =
          (-1 : ℚ) ^ j * (((2 : ℚ) ^ (2 * j) / (j.factorial : ℚ)) / (2 : ℚ) ^ ((2 - 1) * j + 1)) := by
        have h4 : (-4 : ℚ) ^ j = (-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * j) := by
          rw [pow_mul, ← mul_pow]; norm_num
        rw [h4, show (2 - 1) * j + 1 = j + 1 by omega]; ring
      rw [hs]
      exact twoInt_mul (twoInt_pow (twoInt_intCast (-1)) j)
        (twoInt_two_pow_div_factorial (c := 2) (by omega) (Nat.pos_of_ne_zero hj0))
    · exact twoDiv4_zero m

end DworkArith

open scoped TensorProduct

noncomputable instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The `2`-typical Witt ring `W(𝔽₂) ≅ ℤ₂`. -/
private abbrev W2 : Type := WittVector 2 (ZMod 2)

/-- Ring isomorphism `W(𝔽₂) ≃+* ℤ₂`. -/
private noncomputable def w2Equiv : W2 ≃+* ℤ_[2] := WittVector.equiv 2

/-- Injective ring homomorphism `W(𝔽₂) →+* ℚ₂`. -/
private noncomputable def w2ToQ2 : W2 →+* ℚ_[2] :=
  (PadicInt.Coe.ringHom (p := 2)).comp w2Equiv.toRingHom

private lemma w2ToQ2_injective : Function.Injective w2ToQ2 :=
  Subtype.val_injective.comp w2Equiv.injective

private lemma isUnit_z2_of_odd {b : ℤ} (hb : Odd b) : IsUnit (b : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have hndvd : ¬ (2 : ℤ) ∣ b := by
    rcases hb with ⟨k, rfl⟩; intro ⟨s, hs⟩; omega
  have hge : ¬ ‖(b : ℤ_[2])‖ < 1 := by rwa [PadicInt.norm_int_lt_one_iff_dvd]
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hge)

private lemma isUnit_w2_of_odd {b : ℤ} (hb : Odd b) : IsUnit (b : W2) := by
  have hu : IsUnit (w2Equiv.symm (b : ℤ_[2])) := (isUnit_z2_of_odd hb).map w2Equiv.symm.toMonoidHom
  simpa using hu

private lemma not_isUnit_two_z2 : ¬ IsUnit (2 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]; norm_num

private lemma two_dvd_w2_iff (w : W2) :
    (2 : W2) ∣ w ↔ WittVector.constantCoeff w = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  · intro h0
    by_cases hlt : ‖w2Equiv w‖ < 1
    · have hdvd : (2 : ℤ_[2]) ∣ w2Equiv w := PadicInt.norm_lt_one_iff_dvd (w2Equiv w) |>.mp hlt
      exact ⟨w2Equiv.symm (Classical.choose hdvd),
        w2Equiv.injective (by
          rw [map_mul, map_ofNat, RingEquiv.apply_symm_apply]
          exact Classical.choose_spec hdvd)⟩
    · have h1 : ‖w2Equiv w‖ = 1 :=
        le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
      have hu : IsUnit w := by
        have := (PadicInt.isUnit_iff.mpr h1).map w2Equiv.symm.toMonoidHom
        simpa using this
      have hcu : IsUnit (WittVector.constantCoeff w) :=
        hu.map (WittVector.constantCoeff (p := 2) (R := ZMod 2)).toMonoidHom
      rw [h0] at hcu
      exact absurd hcu not_isUnit_zero

private lemma z2_ringHom_eq_id (f : ℤ_[2] →+* ℤ_[2]) (z : ℤ_[2]) : f z = z := by
  by_contra hne
  have hpos : 0 < ‖f z - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  -- Pick `n` such that `2^{-n} < ‖f z - z‖`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n < ‖f z - z‖ :=
    exists_pow_lt_of_lt_one hpos (by norm_num)
  -- Approximate `z` modulo `2^n` by an integer `a = (PadicInt.toZModPow n z).val`
  let a : ℕ := (PadicInt.toZModPow n z).val
  have hmod : PadicInt.toZModPow n (z - (a : ℤ_[2])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hdvd : (2 : ℤ_[2]) ^ n ∣ z - (a : ℤ_[2]) :=
    Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow (p := 2) n) ▸ RingHom.mem_ker.mpr hmod)
  rcases hdvd with ⟨c, hc⟩
  have hdiff : f z - z = (2 : ℤ_[2]) ^ n * (f c - c) := by
    have hfz : f z = (a : ℤ_[2]) + (2 : ℤ_[2]) ^ n * f c := by
      have hz : z = (a : ℤ_[2]) + (2 : ℤ_[2]) ^ n * c := eq_add_of_sub_eq' hc
      conv_lhs => rw [hz]
      rw [map_add, map_natCast, map_mul, map_pow, map_ofNat]
    have hz : z = (a : ℤ_[2]) + (2 : ℤ_[2]) ^ n * c := eq_add_of_sub_eq' hc
    calc f z - z = ((a : ℤ_[2]) + (2 : ℤ_[2]) ^ n * f c) - ((a : ℤ_[2]) + (2 : ℤ_[2]) ^ n * c) := by
          rw [hfz, hz]
      _ = (2 : ℤ_[2]) ^ n * (f c - c) := by ring
  have hle : ‖f z - z‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    rw [hdiff, norm_mul, norm_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
    simpa only [Nat.cast_ofNat, mul_one] using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (f c - c)) (by positivity)
  linarith

private lemma w2_frobenius_eq_id (w : W2) : WittVector.frobenius w = w := by
  let f : ℤ_[2] →+* ℤ_[2] :=
    w2Equiv.toRingHom.comp ((WittVector.frobenius (p := 2) (R := ZMod 2)).comp w2Equiv.symm.toRingHom)
  have h := z2_ringHom_eq_id f (w2Equiv w)
  simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] at h
  exact w2Equiv.injective h

/-! ### Embedding `ℤ_{(2)} ⊂ ℚ` into `W(𝔽₂)` -/

private noncomputable def ratToW2 (q : ℚ) : W2 :=
  if h : Odd q.den then
    (q.num : W2) * ↑(IsUnit.unit (isUnit_w2_of_odd (b := (q.den : ℤ))
      (let ⟨k, hk⟩ := h; ⟨k, by exact_mod_cast hk⟩)))⁻¹
  else 0

private lemma ratToW2_spec {q : ℚ} (hq : Odd q.den) :
    ratToW2 q * (q.den : W2) = (q.num : W2) := by
  have hodd : Odd (q.den : ℤ) := let ⟨k, hk⟩ := hq; ⟨k, by exact_mod_cast hk⟩
  set u := IsUnit.unit (isUnit_w2_of_odd hodd)
  have hden : (q.den : W2) = (u : W2) := by simp [u]
  rw [ratToW2, dif_pos hq, mul_assoc]
  have hinv : (↑u⁻¹ : W2) * (q.den : W2) = 1 := by
    rw [hden]; exact Units.inv_mul u
  rw [hinv, mul_one]

private lemma w2ToQ2_ratToW2 {q : ℚ} (hq : Odd q.den) : w2ToQ2 (ratToW2 q) = (q : ℚ_[2]) := by
  have hd0 : (q.den : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  apply mul_right_cancel₀ hd0
  have h1 := congrArg w2ToQ2 (ratToW2_spec hq)
  rw [map_mul, map_natCast, map_intCast] at h1
  rw [h1, show (q : ℚ_[2]) = (q.num : ℚ_[2]) / (q.den : ℚ_[2]) by rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den], div_mul_cancel₀ _ hd0]

private lemma ratToW2_intCast (a : ℤ) : ratToW2 (a : ℚ) = (a : W2) :=
  w2ToQ2_injective (by rw [w2ToQ2_ratToW2 (by simp), Rat.cast_intCast, map_intCast])

private lemma ratToW2_add {p q : ℚ} (hp : Odd p.den) (hq : Odd q.den) (hpq : Odd (p + q).den) :
    ratToW2 (p + q) = ratToW2 p + ratToW2 q :=
  w2ToQ2_injective (by
    rw [w2ToQ2_ratToW2 hpq, map_add, w2ToQ2_ratToW2 hp, w2ToQ2_ratToW2 hq, Rat.cast_add])

private lemma ratToW2_mul {p q : ℚ} (hp : Odd p.den) (hq : Odd q.den) (hpq : Odd (p * q).den) :
    ratToW2 (p * q) = ratToW2 p * ratToW2 q :=
  w2ToQ2_injective (by
    rw [w2ToQ2_ratToW2 hpq, map_mul, w2ToQ2_ratToW2 hp, w2ToQ2_ratToW2 hq, Rat.cast_mul])

private lemma ratToW2_dvd_pow {q : ℚ} {n : ℕ} (hq : Odd q.den)
    (hdiv : Odd (q / (2 : ℚ) ^ n).den) : (2 : W2) ^ n ∣ ratToW2 q := by
  refine ⟨ratToW2 (q / (2 : ℚ) ^ n), w2ToQ2_injective ?_⟩
  rw [w2ToQ2_ratToW2 hq, map_mul, map_pow, map_ofNat, w2ToQ2_ratToW2 hdiv,
    Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero n (by norm_num : (2 : ℚ_[2]) ≠ 0))]

/-! ### Special fiber and Frobenius lift on `Polynomial W(𝔽₂)` -/

private noncomputable instance instSmoothF2Poly :
    Algebra.Smooth (ZMod 2) (Polynomial (ZMod 2)) :=
  ⟨Algebra.FormallySmooth.polynomial (ZMod 2),
   Algebra.FinitePresentation.polynomial (ZMod 2) (ZMod 2)⟩

private noncomputable instance instSmoothW2Poly :
    Algebra.Smooth W2 (Polynomial W2) :=
  ⟨Algebra.FormallySmooth.polynomial W2, Algebra.FinitePresentation.polynomial W2 W2⟩

private noncomputable def modTwoPolyHom : Polynomial W2 →+* Polynomial (ZMod 2) :=
  Polynomial.mapRingHom (WittVector.constantCoeff (p := 2) (R := ZMod 2))

private lemma modTwoPolyHom_surjective : Function.Surjective modTwoPolyHom :=
  Polynomial.map_surjective _ fun x => ⟨(x.val : W2), by simp⟩

private lemma ker_modTwoPolyHom :
    RingHom.ker modTwoPolyHom = Ideal.span {(2 : Polynomial W2)} := by
  ext P
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hP
    have hcoeff : ∀ i : ℕ, ∃ c : W2, P.coeff i = (2 : W2) * c := fun i => by
      apply (two_dvd_w2_iff (P.coeff i)).mpr
      have := congrArg (fun Q => Q.coeff i) hP
      simpa [modTwoPolyHom] using this
    choose c hc using hcoeff
    refine ⟨∑ i ∈ P.support, Polynomial.monomial i (c i), ?_⟩
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_ofNat_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i (fun j _ hji => if_neg hji) (fun h => absurd hi h), if_pos rfl, hc i]
    · rw [Finset.sum_eq_zero fun j hj => if_neg (fun hji : j = i => hi (hji ▸ hj)),
        mul_zero, Polynomial.notMem_support_iff.mp hi]
  · rintro ⟨Q, rfl⟩
    rw [map_mul, map_ofNat]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
    rw [h2, zero_mul]

private noncomputable def specialFiberEquiv :
    (Polynomial W2 ⧸ Ideal.span {(2 : Polynomial W2)}) ≃+* Polynomial (ZMod 2) :=
  (Ideal.quotEquivOfEq ker_modTwoPolyHom.symm).trans
    (RingHom.quotientKerEquivOfSurjective modTwoPolyHom_surjective)

private noncomputable def frobPoly : Polynomial W2 →+* Polynomial W2 :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

private lemma frobPoly_mod_two (P : Polynomial W2) :
    (2 : Polynomial W2) ∣ frobPoly P - P ^ 2 := by
  rw [← Ideal.mem_span_singleton, ← ker_modTwoPolyHom, RingHom.mem_ker, map_sub, sub_eq_zero]
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    have hch : (modTwoPolyHom (f + g)) ^ 2 = modTwoPolyHom f ^ 2 + modTwoPolyHom g ^ 2 := by
      rw [map_add, add_sq, show (2 : Polynomial (ZMod 2)) = 0 from CharP.cast_eq_zero _ 2,
        zero_mul, zero_mul, add_zero]
    rw [map_add, map_add, hf, hg, map_pow, map_pow, map_pow, ← hch]
  | monomial n w =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [frobPoly, Polynomial.coe_eval₂RingHom, map_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, ← pow_mul, modTwoPolyHom, Polynomial.coe_mapRingHom,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, mul_pow, mul_comm 2 n]
    congr 1
    have hsq : ∀ x : ZMod 2, x ^ 2 = x := fun x => by
      have hlt : x.val < 2 := x.val_lt
      have hv : x.val = 0 ∨ x.val = 1 := by omega
      rcases hv with h0 | h1
      · have hx : x = 0 := Fin.ext h0; rw [hx]; norm_num
      · have hx : x = 1 := Fin.ext h1; rw [hx]; norm_num
    rw [← map_pow, hsq]

/-! ### Kähler differentials of `Polynomial W(𝔽₂)` over `W(𝔽₂)` -/

private noncomputable def polyDerivW2 : Derivation W2 (Polynomial W2) (Polynomial W2) :=
  Polynomial.derivative'

private noncomputable def dtA : KaehlerDifferential W2 (Polynomial W2) :=
  KaehlerDifferential.D W2 (Polynomial W2) Polynomial.X

private lemma kaehlerD_poly_eq (P : Polynomial W2) :
    KaehlerDifferential.D W2 (Polynomial W2) P = Polynomial.derivative P • dtA := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, add_smul, hf, hg]
  | monomial n w =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    have hcw : Polynomial.C w = algebraMap W2 (Polynomial W2) w := rfl
    rw [hcw, ← Algebra.smul_def, Derivation.map_smul, algebra_compatible_smul (Polynomial W2) w, ← hcw]
    rcases n with _ | m
    · simp [Derivation.map_one_eq_zero]
    · rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (Polynomial W2), smul_smul, smul_smul]
      change _ = _ • (KaehlerDifferential.D W2 (Polynomial W2) Polynomial.X)
      congr 1; simp only [map_mul, map_natCast]

private noncomputable def kaehlerPolyEquiv :
    KaehlerDifferential W2 (Polynomial W2) ≃ₗ[Polynomial W2] Polynomial W2 :=
  { toLinearMap := Derivation.liftKaehlerDifferential polyDerivW2
    invFun := LinearMap.toSpanSingleton (Polynomial W2) _ dtA
    left_inv := fun ω => by
      have hmem : ω ∈ Submodule.span (Polynomial W2)
          (Set.range (KaehlerDifferential.D W2 (Polynomial W2))) := by
        rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
      refine Submodule.span_induction (p := fun η _ =>
          LinearMap.toSpanSingleton (Polynomial W2) _ dtA
            (Derivation.liftKaehlerDifferential polyDerivW2 η) = η)
        (fun _ h => by
          rcases h with ⟨P, rfl⟩
          rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.toSpanSingleton_apply]
          exact (kaehlerD_poly_eq P).symm)
        (by simp)
        (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
        (fun a _ _ hx => by rw [map_smul, map_smul, hx]) hmem
    right_inv := fun P => by
      simp [LinearMap.toSpanSingleton_apply, polyDerivW2, dtA] }

/-! ### Nonzero `ℤ₂` factorization and `2`-adic coordinates -/

private lemma z2_factor {z : ℤ_[2]} (hz : z ≠ 0) :
    ∃ (e : ℕ) (u : ℤ_[2]), IsUnit u ∧ z = (2 : ℤ_[2]) ^ e * u := by
  exact ⟨z.valuation, PadicInt.unitCoeff hz, (PadicInt.unitCoeff hz).isUnit,
    by rw [mul_comm]; exact PadicInt.unitCoeff_spec hz⟩

private lemma q2_eq_z2_div_pow (x : ℚ_[2]) :
    ∃ (z : ℤ_[2]) (k : ℕ), x = (z : ℚ_[2]) / (2 : ℚ_[2]) ^ k := by
  by_cases hx : ‖x‖ ≤ 1
  · exact ⟨⟨x, hx⟩, 0, by simp⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x‖ * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by linarith : 0 < ‖x‖)) (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨k, ?_⟩
      have hpos : 0 < ‖x‖ := by linarith
      calc ‖x‖ * (2 : ℝ)⁻¹ ^ k ≤ ‖x‖ * ‖x‖⁻¹ :=
            mul_le_mul_of_nonneg_left (le_of_lt hk) (le_of_lt hpos)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
    have hnorm : ‖x * (2 : ℚ_[2]) ^ k‖ ≤ 1 := by
      rw [norm_mul, norm_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl, Padic.norm_p]; simpa using hk
    refine ⟨⟨x * (2 : ℚ_[2]) ^ k, hnorm⟩, k, ?_⟩
    change x = x * (2 : ℚ_[2]) ^ k / (2 : ℚ_[2]) ^ k
    rw [mul_div_cancel_right₀ _ (pow_ne_zero k (by norm_num : (2 : ℚ_[2]) ≠ 0))]

/-! ### Rank-1 free module over `L0.AlgRing ≃+* ℚ₂[X]` -/

private noncomputable def polyW2ToQ2 : Polynomial W2 →+* Polynomial ℚ_[2] :=
  Polynomial.mapRingHom w2ToQ2

private lemma polyW2ToQ2_two_isUnit : IsUnit (polyW2ToQ2 (2 : Polynomial W2)) := by
  rw [map_ofNat]
  exact ⟨⟨2, Polynomial.C (2⁻¹ : ℚ_[2]),
    by rw [show (2 : Polynomial ℚ_[2]) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]; norm_num,
    by rw [show (2 : Polynomial ℚ_[2]) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]; norm_num⟩,
    rfl⟩

private noncomputable def algRingHom :
    Localization.Away (2 : Polynomial W2) →+* Polynomial ℚ_[2] :=
  IsLocalization.Away.lift (2 : Polynomial W2) polyW2ToQ2_two_isUnit

private lemma algRingHom_bijective : Function.Bijective algRingHom := by
  let φ := algRingHom
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero] at hxy ⊢
    rw [← map_sub] at hxy
    obtain ⟨⟨P, ⟨_, n, rfl⟩⟩, hP⟩ := IsLocalization.surj (Submonoid.powers (2 : Polynomial W2)) (x - y)
    have hφP : polyW2ToQ2 P = 0 := by
      have h1 := congrArg φ hP
      rw [map_mul, hxy, zero_mul] at h1
      rw [show φ = algRingHom from rfl, algRingHom, IsLocalization.Away.lift_eq] at h1
      exact h1.symm
    have hP0 : P = 0 := Polynomial.ext fun i => w2ToQ2_injective (by
      rw [Polynomial.coeff_zero, map_zero]
      have := congrArg (fun Q => Q.coeff i) hφP
      simpa [polyW2ToQ2] using this)
    have hu2 : IsUnit (algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2))
        ((2 : Polynomial W2) ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : Polynomial W2)) (2 : Polynomial W2)).pow n
    apply hu2.mul_left_cancel
    change (x - y) * algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2)) ((2 : Polynomial W2) ^ n) = _ at hP
    rw [mul_comm, hP, hP0, map_zero, mul_zero]
  · intro Q
    have hcoeff : ∀ i : ℕ, ∃ (z : ℤ_[2]) (k : ℕ), Q.coeff i = (z : ℚ_[2]) / (2 : ℚ_[2]) ^ k :=
      fun i => q2_eq_z2_div_pow (Q.coeff i)
    choose z k hzk using hcoeff
    let K : ℕ := Q.support.sup k
    let P : Polynomial W2 :=
      ∑ i ∈ Q.support,
        Polynomial.monomial i (w2Equiv.symm ((2 : ℤ_[2]) ^ (K - k i) * z i))
    let sK : Submonoid.powers (2 : Polynomial W2) := ⟨(2 : Polynomial W2) ^ K, K, rfl⟩
    refine ⟨Localization.mk P sK, ?_⟩
    have hmul : (2 : Polynomial ℚ_[2]) ^ K *
        φ (Localization.mk P sK) =
        (2 : Polynomial ℚ_[2]) ^ K * Q := by
      have hspec : algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2))
          ((2 : Polynomial W2) ^ K) *
          Localization.mk P sK =
          algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2)) P := by
        rw [Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' _ P sK
      have h1 := congrArg φ hspec
      rw [map_mul, show φ = algRingHom from rfl, algRingHom, IsLocalization.Away.lift_eq,
        IsLocalization.Away.lift_eq, map_pow, map_ofNat] at h1
      rw [show φ = algRingHom from rfl, algRingHom, h1]
      refine Polynomial.ext fun i => ?_
      rw [show (2 : Polynomial ℚ_[2]) ^ K * Q = Polynomial.C ((2 : ℚ_[2]) ^ K) * Q by
        rw [map_pow, map_ofNat], Polynomial.coeff_C_mul]
      change (Polynomial.map w2ToQ2 P).coeff i = (2 : ℚ_[2]) ^ K * Q.coeff i
      simp only [Polynomial.coeff_map, P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hi : i ∈ Q.support
      · rw [Finset.sum_eq_single i (fun j _ hji => if_neg hji) (fun h => absurd hi h),
          if_pos rfl]
        have hle : k i ≤ K := Finset.le_sup hi
        simp only [w2ToQ2, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, map_mul, map_pow, map_ofNat]
        rw [hzk i]
        have hsub : (2 : ℚ_[2]) ^ K = (2 : ℚ_[2]) ^ (K - k i) * (2 : ℚ_[2]) ^ k i := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2k : (2 : ℚ_[2]) ^ k i ≠ 0 := pow_ne_zero (k i) (by norm_num : (2 : ℚ_[2]) ≠ 0)
        change (2 : ℚ_[2]) ^ (K - k i) * (z i : ℚ_[2]) =
          (2 : ℚ_[2]) ^ K * ((z i : ℚ_[2]) / (2 : ℚ_[2]) ^ k i)
        rw [hsub]; field_simp
      · rw [Finset.sum_eq_zero fun j hj => if_neg (fun hji : j = i => hi (hji ▸ hj)), map_zero,
          Polynomial.notMem_support_iff.mp hi, mul_zero]
    exact mul_left_cancel₀ (pow_ne_zero K (by intro h2; have := congrArg (fun R => R.coeff 0) h2; norm_num at this)) hmul

private noncomputable def algRingEquiv :
    Localization.Away (2 : Polynomial W2) ≃+* Polynomial ℚ_[2] :=
  RingEquiv.ofBijective algRingHom algRingHom_bijective

private lemma algRingEquiv_algebraMap (P : Polynomial W2) :
    algRingEquiv (algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2)) P) =
      polyW2ToQ2 P :=
  IsLocalization.Away.lift_eq (2 : Polynomial W2) polyW2ToQ2_two_isUnit P

private lemma poly_frob_omega_zero {ω : Polynomial ℚ_[2]}
    (h : ω = 2 * Polynomial.X * ω.comp (Polynomial.X ^ 2)) : ω = 0 := by
  by_contra hne
  have hX2 : (Polynomial.X ^ 2 : Polynomial ℚ_[2]).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hcomp_ne : ω.comp (Polynomial.X ^ 2) ≠ 0 := fun hc => by
    have hdeg := Polynomial.natDegree_comp (p := ω) (q := Polynomial.X ^ 2)
    by_cases hd0 : ω.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hc
      exact hne (Polynomial.eq_C_of_natDegree_eq_zero hd0 |>.trans hc)
    · rw [hc, Polynomial.natDegree_zero, hX2] at hdeg; omega
  have h2X_ne : (2 * Polynomial.X : Polynomial ℚ_[2]) ≠ 0 := by
    intro hc
    have := congrArg (fun P => P.coeff 1) hc
    norm_num [show (2 : Polynomial ℚ_[2]) = Polynomial.C 2 from rfl] at this
  have hdeg2X : (2 * Polynomial.X : Polynomial ℚ_[2]).natDegree = 1 := by
    rw [show (2 : Polynomial ℚ_[2]) = Polynomial.C 2 from rfl,
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
  have hdeg := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul h2X_ne hcomp_ne, hdeg2X, Polynomial.natDegree_comp, hX2] at hdeg
  omega

private lemma free_rank_one_of_proj {R S : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing S] [Nontrivial S] [Algebra R S]
    (E : Type) [AddCommGroup E] [Module R E] [Module.Finite R E] [Module.Projective R E]
    (ψ : (S ⊗[R] E) ≃ₗ[S] S) : Nonempty (R ≃ₗ[R] E) := by
  have : Module.IsTorsionFree R E := by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination R (id : E → E)) (LinearMap.id : E →ₗ[R] E)
      (fun x => ⟨Finsupp.single x 1, by simp⟩)
    have hinj : Function.Injective s := fun x y hxy => by
      have h1 := congrArg (Finsupp.linearCombination R (id : E → E)) hxy
      have hx : Finsupp.linearCombination R (id : E → E) (s x) = x := LinearMap.congr_fun hs x
      have hy : Finsupp.linearCombination R (id : E → E) (s y) = y := LinearMap.congr_fun hs y
      exact hx.symm.trans (h1.trans hy)
    exact ⟨fun {r} hr {x y} hxy => hinj (smul_right_injective (E →₀ R) hr.ne_zero (by simpa using congrArg s hxy))⟩
  have : Module.Free R E := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis R E
  let _ : Fintype (Module.Free.ChooseBasisIndex R E) := Module.Free.ChooseBasisIndex.fintype R E
  let n := Fintype.card (Module.Free.ChooseBasisIndex R E)
  let eR : E ≃ₗ[R] (Fin n → R) := b.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let eS1 : (S ⊗[R] E) ≃ₗ[S] (S ⊗[R] (Fin n → R)) := eR.baseChange R S E (Fin n → R)
  let fwd : (S ⊗[R] (Fin n → R)) →ₗ[S] (Fin n → S) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s =>
          { toFun := fun v i => s * algebraMap R S (v i)
            map_add' := fun v w => funext fun i => by simp [mul_add]
            map_smul' := fun r v => funext fun i => by simp [Algebra.smul_def]; ring }
        map_add' := fun s t => LinearMap.ext fun v => funext fun i => add_mul s t _
        map_smul' := fun r s => LinearMap.ext fun v => funext fun i => mul_assoc r s _ }
  let bwd : (Fin n → S) →ₗ[S] (S ⊗[R] (Fin n → R)) :=
    { toFun := fun w => ∑ i : Fin n, w i ⊗ₜ[R] Pi.single i (1 : R)
      map_add' := fun w₁ w₂ => by simp [Finset.sum_add_distrib, TensorProduct.add_tmul]
      map_smul' := fun s w => by simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  let eS2 : (S ⊗[R] (Fin n → R)) ≃ₗ[S] (Fin n → S) :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun z => by
        refine TensorProduct.induction_on z (by simp) (fun s v => ?_)
          (fun x y hx hy => by change bwd (fwd (x + y)) = x + y; rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy)
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
          ext j; simp [Pi.single_apply]
        change ∑ i : Fin n, (s * algebraMap R S (v i)) ⊗ₜ[R] Pi.single i (1 : R) = s ⊗ₜ[R] v
        conv_rhs => rw [hv, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      right_inv := fun w => funext fun j => by
        change fwd (∑ i : Fin n, w i ⊗ₜ[R] Pi.single i (1 : R)) j = w j
        rw [map_sum, Finset.sum_apply]
        simp [fwd, Pi.single_apply] }
  let eS : (Fin n → S) ≃ₗ[S] (Fin 1 → S) :=
    eS2.symm.trans (eS1.symm.trans (ψ.trans (LinearEquiv.funUnique (Fin 1) S S).symm))
  have hn : n = 1 := by
    have hfr := LinearEquiv.finrank_eq eS
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    exact hfr
  exact ⟨(LinearEquiv.funUnique (Fin 1) R R).symm.trans
    ((LinearEquiv.funCongrLeft R R (finCongr hn)).trans eR.symm)⟩

open OMA.S_mo_387488

private noncomputable abbrev liftA1 :
    SmoothAffineFrobeniusLift 2 (ZMod 2) (Polynomial (ZMod 2)) where
  A := Polynomial W2
  specialFiber := specialFiberEquiv
  specialFiber_algebraMap w := by
    change modTwoPolyHom (Polynomial.C w) = Polynomial.C (WittVector.constantCoeff w)
    simp [modTwoPolyHom]
  frob := frobPoly
  frob_algebraMap w := by
    rw [w2_frobenius_eq_id]
    change frobPoly (Polynomial.C w) = Polynomial.C w
    simp [frobPoly]
  frob_mod_p := frobPoly_mod_two

private lemma mem_pIdeal_pow_iff (n : ℕ) (P : Polynomial W2) :
    P ∈ liftA1.pIdeal ^ n ↔ ∀ m : ℕ, (2 : W2) ^ n ∣ P.coeff m := by
  change P ∈ Ideal.span {(2 : Polynomial W2)} ^ n ↔ _
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨Q, rfl⟩ m
    refine ⟨Q.coeff m, ?_⟩
    rw [show (2 : Polynomial W2) ^ n * Q = Polynomial.C ((2 : W2) ^ n) * Q by
      rw [map_pow, map_ofNat], Polynomial.coeff_C_mul]
  · intro h
    choose c hc using h
    refine ⟨∑ m ∈ P.support, Polynomial.monomial m (c m), ?_⟩
    refine Polynomial.ext fun m => ?_
    rw [show (2 : Polynomial W2) ^ n * ∑ k ∈ P.support, Polynomial.monomial k (c k) =
        Polynomial.C ((2 : W2) ^ n) * ∑ k ∈ P.support, Polynomial.monomial k (c k) by
      rw [map_pow, map_ofNat], Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m (fun j _ hjm => if_neg hjm) (fun h' => absurd hm h'),
        if_pos rfl, hc m]
    · rw [Finset.sum_eq_zero fun j hj => if_neg (fun hjm : j = m => hm (hjm ▸ hj)),
        mul_zero, Polynomial.notMem_support_iff.mp hm]

private lemma frobPoly_deriv (P : Polynomial W2) :
    Polynomial.derivative (frobPoly P) =
      frobPoly (Polynomial.derivative P) * (2 * Polynomial.X) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, add_mul]
  | monomial m w =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [frobPoly, Polynomial.coe_eval₂RingHom, map_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, ← pow_mul, Polynomial.derivative_C_mul_X_pow, map_natCast]
    rcases m with _ | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel, pow_succ]
      push_cast; ring

private noncomputable def baseDPhiA1 :
    KaehlerDifferential W2 liftA1.A →+ KaehlerDifferential W2 liftA1.A where
  toFun ω := (frobPoly (kaehlerPolyEquiv ω) * (2 * Polynomial.X)) • dtA
  map_zero' := by rw [map_zero, map_zero, zero_mul, zero_smul]
  map_add' ω₁ ω₂ := by rw [map_add, map_add, add_mul, add_smul]

private lemma baseDPhiA1_smul_D (a b : liftA1.A) :
    baseDPhiA1 (a • KaehlerDifferential.D W2 liftA1.A b) =
      liftA1.frob a • KaehlerDifferential.D W2 liftA1.A (liftA1.frob b) := by
  change (frobPoly (kaehlerPolyEquiv (a • KaehlerDifferential.D W2 (Polynomial W2) b)) *
      (2 * Polynomial.X)) • dtA =
    frobPoly a • KaehlerDifferential.D W2 (Polynomial W2) (frobPoly b)
  have hk : kaehlerPolyEquiv (a • KaehlerDifferential.D W2 (Polynomial W2) b) =
      a * Polynomial.derivative b := by
    rw [map_smul, smul_eq_mul]
    congr 1
    exact Derivation.liftKaehlerDifferential_comp_D polyDerivW2 b
  rw [hk, map_mul, mul_assoc, ← frobPoly_deriv, kaehlerD_poly_eq, smul_smul]

private lemma addHom_mapsTo_pIdeal_pow {M N : Type} [AddCommGroup M] [Module liftA1.A M]
    [AddCommGroup N] [Module liftA1.A N] (g : M →+ N) (n : ℕ) {x : M}
    (hx : x ∈ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A M)) :
    g x ∈ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A N) := by
  refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun _ _ h₁ h₂ => by
    rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
  change r ∈ Ideal.span {(2 : liftA1.A)} ^ n at hr
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
  rcases hr with ⟨c, rfl⟩
  have hgm : g (((2 : liftA1.A) ^ n * c) • m) = ((2 : liftA1.A) ^ n) • g (c • m) := by
    rw [mul_smul, show (2 : liftA1.A) ^ n = ((2 ^ n : ℕ) : liftA1.A) by push_cast; rfl, Nat.cast_smul_eq_nsmul liftA1.A, map_nsmul, ← Nat.cast_smul_eq_nsmul liftA1.A, Nat.cast_pow]
  rw [hgm]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  change (2 : liftA1.A) ^ n ∈ Ideal.span {(2 : liftA1.A)} ^ n
  rw [Ideal.span_singleton_pow]
  exact Ideal.subset_span rfl

private noncomputable def mapAdicA1Quot {M N : Type} [AddCommGroup M] [Module liftA1.A M]
    [AddCommGroup N] [Module liftA1.A N] (g : M →+ N) (n : ℕ) :
    (M ⧸ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A M)) →+
      (N ⧸ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A N)) :=
  QuotientAddGroup.lift (liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A M)).toAddSubgroup
    ((Submodule.mkQ (liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A N))).toAddMonoidHom.comp g)
    fun _ ha => (Submodule.Quotient.mk_eq_zero _).mpr (addHom_mapsTo_pIdeal_pow g n ha)

private noncomputable def mapAdicA1 {M N : Type} [AddCommGroup M] [Module liftA1.A M]
    [AddCommGroup N] [Module liftA1.A N] (g : M →+ N) :
    AdicCompletion liftA1.pIdeal M →+ AdicCompletion liftA1.pIdeal N where
  toFun x :=
    ⟨fun n => mapAdicA1Quot g n (x.val n),
     fun {m n} hmn => by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      have hprop : Submodule.Quotient.mk a = x.val m := by
        rw [← x.property hmn, ← ha]; rfl
      change (AdicCompletion.transitionMap liftA1.pIdeal N hmn) (mapAdicA1Quot g n (x.val n)) =
        mapAdicA1Quot g m (x.val m)
      rw [← ha, ← hprop]; rfl⟩
  map_zero' := Subtype.ext (funext fun n => (mapAdicA1Quot g n).map_zero)
  map_add' x y := Subtype.ext (funext fun n => (mapAdicA1Quot g n).map_add (x.val n) (y.val n))

private lemma mapAdicA1_eval {M N : Type} [AddCommGroup M] [Module liftA1.A M]
    [AddCommGroup N] [Module liftA1.A N] (g : M →+ N) (n : ℕ)
    (x : AdicCompletion liftA1.pIdeal M) (a : M)
    (ha : AdicCompletion.eval liftA1.pIdeal M n x = Submodule.Quotient.mk a) :
    AdicCompletion.eval liftA1.pIdeal N n (mapAdicA1 g x) = Submodule.Quotient.mk (g a) := by
  change mapAdicA1Quot g n (x.val n) = Submodule.Quotient.mk (g a)
  change x.val n = Submodule.Quotient.mk a at ha
  rw [ha]; rfl

private lemma map_powers_two_smul (R : Type) [CommRing R] {M N : Type} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (g : M →+ N)
    (s : Submonoid.powers ((2 : ℕ) : R)) (x : M) :
    g (s.1 • x) = s.1 • g x := by
  rcases s.2 with ⟨n, hn⟩
  dsimp only at hn
  rw [← hn, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul R, map_nsmul,
    ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]

private lemma formalFrobA1_mapsTo (n : ℕ) {a : liftA1.A}
    (ha : a ∈ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A liftA1.A)) :
    liftA1.frob a ∈ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A liftA1.A) := by
  rw [smul_eq_mul, Ideal.mul_top] at ha ⊢
  change a ∈ Ideal.span {(2 : liftA1.A)} ^ n at ha
  change liftA1.frob a ∈ Ideal.span {(2 : liftA1.A)} ^ n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
  rcases ha with ⟨c, rfl⟩
  exact ⟨liftA1.frob c, by rw [map_mul, map_pow, map_ofNat]⟩

private noncomputable def formalFrobA1Quot (n : ℕ) :
    (liftA1.A ⧸ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A liftA1.A)) →+
      (liftA1.A ⧸ liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A liftA1.A)) :=
  QuotientAddGroup.lift (liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A liftA1.A)).toAddSubgroup
    ((Submodule.mkQ (liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A liftA1.A))).toAddMonoidHom.comp
      liftA1.frob.toAddMonoidHom)
    fun _ ha => (Submodule.Quotient.mk_eq_zero _).mpr (formalFrobA1_mapsTo n ha)

private noncomputable def formalFrobA1 : liftA1.FormalRing →+* liftA1.FormalRing where
  toFun x :=
    ⟨fun n => formalFrobA1Quot n (x.val n), fun {m n} hmn => by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      have hp : Submodule.Quotient.mk a = x.val m := by
        rw [← x.property hmn, ← ha]; rfl
      change (AdicCompletion.transitionMap liftA1.pIdeal liftA1.A hmn)
        (formalFrobA1Quot n (x.val n)) = formalFrobA1Quot m (x.val m)
      rw [← ha, ← hp]; rfl⟩
  map_one' := Subtype.ext (funext fun n => by
    change formalFrobA1Quot n (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1
    change Submodule.Quotient.mk (liftA1.frob 1) = Submodule.Quotient.mk 1
    rw [map_one])
  map_mul' x y := Subtype.ext (funext fun n => by
    change formalFrobA1Quot n (x.val n * y.val n) =
      formalFrobA1Quot n (x.val n) * formalFrobA1Quot n (y.val n)
    exact Quotient.inductionOn₂' (x.val n) (y.val n) fun a b =>
      congrArg (Submodule.Quotient.mk (p := liftA1.pIdeal ^ n • (⊤ : Submodule liftA1.A liftA1.A)))
        (liftA1.frob.map_mul a b))
  map_zero' := Subtype.ext (funext fun n => (formalFrobA1Quot n).map_zero)
  map_add' x y := Subtype.ext (funext fun n => (formalFrobA1Quot n).map_add (x.val n) (y.val n))

private noncomputable def formalDA1 : liftA1.FormalRing →+ liftA1.FormalOmega :=
  mapAdicA1 (KaehlerDifferential.D W2 liftA1.A).toAddMonoidHom

private noncomputable def formalDPhiA1 : liftA1.FormalOmega →+ liftA1.FormalOmega :=
  mapAdicA1 baseDPhiA1

private noncomputable def rigFrobA1 : liftA1.RigRing →+* liftA1.RigRing :=
  IsLocalization.Away.lift (2 : liftA1.FormalRing)
    (g := (algebraMap liftA1.FormalRing liftA1.RigRing).comp formalFrobA1)
    (by
      change IsUnit (algebraMap liftA1.FormalRing liftA1.RigRing (formalFrobA1 2))
      rw [map_ofNat]
      exact IsLocalization.Away.algebraMap_isUnit (S := liftA1.RigRing) (2 : liftA1.FormalRing))

private noncomputable def locTwoLiftFun (R : Type) [CommRing R] {N : Type}
    [AddCommGroup N] [Module R N] (f : R →+ N)
    (z : Localization (Submonoid.powers ((2 : ℕ) : R))) :
    LocalizedModule (Submonoid.powers ((2 : ℕ) : R)) N :=
  Localization.liftOn z (fun x s => LocalizedModule.mk (f x) s) fun {a c b d} h => by
    rcases Localization.r_iff_exists.mp h with ⟨u, hu⟩
    refine LocalizedModule.mk_eq.mpr ⟨u, ?_⟩
    simp only [Submonoid.smul_def]
    rw [← map_powers_two_smul R f d a, ← map_powers_two_smul R f u,
      ← map_powers_two_smul R f b c, ← map_powers_two_smul R f u]
    exact congrArg f hu

private noncomputable def locTwoLift (R : Type) [CommRing R] {N : Type}
    [AddCommGroup N] [Module R N] (f : R →+ N) :
    Localization (Submonoid.powers ((2 : ℕ) : R)) →+
      LocalizedModule (Submonoid.powers ((2 : ℕ) : R)) N where
  toFun := locTwoLiftFun R f
  map_zero' := by
    rw [show (0 : Localization (Submonoid.powers ((2 : ℕ) : R))) = Localization.mk 0 1 by
      rw [Localization.mk_one_eq_algebraMap, map_zero]]
    change LocalizedModule.mk (f 0) 1 = 0
    rw [map_zero, LocalizedModule.zero_mk]
  map_add' z₁ z₂ := by
    refine Localization.induction_on z₁ fun ⟨a, b⟩ =>
      Localization.induction_on z₂ fun ⟨c, d⟩ => ?_
    rw [Localization.add_mk]
    change LocalizedModule.mk (f (b.1 * c + d.1 * a)) (b * d) =
      LocalizedModule.mk (f a) b + LocalizedModule.mk (f c) d
    rw [LocalizedModule.mk_add_mk, map_add, add_comm]
    congr 1
    simp only [Submonoid.smul_def]
    rw [← smul_eq_mul (a := d.1), ← smul_eq_mul (a := b.1),
      map_powers_two_smul R f d a, map_powers_two_smul R f b c]

private noncomputable def locModTwoLiftFun (R : Type) [CommRing R] {M N : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →+ N)
    (z : LocalizedModule (Submonoid.powers ((2 : ℕ) : R)) M) :
    LocalizedModule (Submonoid.powers ((2 : ℕ) : R)) N :=
  LocalizedModule.liftOn z (fun x => LocalizedModule.mk (f x.1) x.2)
    fun ⟨ω₁, s₁⟩ ⟨ω₂, s₂⟩ ⟨u, hu⟩ => LocalizedModule.mk_eq.mpr ⟨u, by
      simp only [Submonoid.smul_def] at hu ⊢
      rw [← map_powers_two_smul R f s₂ ω₁, ← map_powers_two_smul R f u,
        ← map_powers_two_smul R f s₁ ω₂, ← map_powers_two_smul R f u]
      exact congrArg f hu⟩

private noncomputable def locModTwoLift (R : Type) [CommRing R] {M N : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →+ N) :
    LocalizedModule (Submonoid.powers ((2 : ℕ) : R)) M →+
      LocalizedModule (Submonoid.powers ((2 : ℕ) : R)) N where
  toFun := locModTwoLiftFun R f
  map_zero' := by
    rw [show (0 : LocalizedModule (Submonoid.powers ((2 : ℕ) : R)) M) =
        LocalizedModule.mk 0 1 from (LocalizedModule.zero_mk 1).symm]
    change LocalizedModule.mk (f 0) 1 = 0
    rw [map_zero, LocalizedModule.zero_mk]
  map_add' z₁ z₂ := by
    induction z₁ using LocalizedModule.induction_on with
    | h ω₁ s₁ =>
    induction z₂ using LocalizedModule.induction_on with
    | h ω₂ s₂ =>
    rw [LocalizedModule.mk_add_mk]
    change LocalizedModule.mk (f (s₂ • ω₁ + s₁ • ω₂)) (s₁ * s₂) =
      LocalizedModule.mk (f ω₁) s₁ + LocalizedModule.mk (f ω₂) s₂
    rw [LocalizedModule.mk_add_mk, map_add]
    simp only [Submonoid.smul_def]
    rw [map_powers_two_smul R f s₂ ω₁, map_powers_two_smul R f s₁ ω₂]

private noncomputable def rigDA1 : liftA1.RigRing →+ liftA1.RigOmega :=
  locTwoLift liftA1.FormalRing formalDA1

private noncomputable def rigDPhiA1 : liftA1.RigOmega →+ liftA1.RigOmega :=
  locModTwoLift liftA1.FormalRing formalDPhiA1

private lemma formalDA1_leibniz (x y : liftA1.FormalRing) :
    formalDA1 (x * y) = x • formalDA1 y + y • formalDA1 x := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
  have hxy : AdicCompletion.eval liftA1.pIdeal liftA1.A n (x * y) =
      Submodule.Quotient.mk (a * b) := by
    change x.val n * y.val n = _; rw [← ha, ← hb]; rfl
  have h1 := mapAdicA1_eval (KaehlerDifferential.D W2 liftA1.A).toAddMonoidHom n (x * y) (a * b) hxy
  have hx := mapAdicA1_eval (KaehlerDifferential.D W2 liftA1.A).toAddMonoidHom n x a ha.symm
  have hy := mapAdicA1_eval (KaehlerDifferential.D W2 liftA1.A).toAddMonoidHom n y b hb.symm
  change AdicCompletion.eval liftA1.pIdeal (KaehlerDifferential W2 liftA1.A) n (mapAdicA1 (KaehlerDifferential.D W2 liftA1.A).toAddMonoidHom (x * y)) =
    AdicCompletion.eval liftA1.pIdeal _ n (x • formalDA1 y + y • formalDA1 x)
  rw [h1, map_add]
  have hsm1 : AdicCompletion.eval liftA1.pIdeal _ n (x • formalDA1 y) =
      Submodule.Quotient.mk (a • KaehlerDifferential.D W2 liftA1.A b) := by
    change x.val n • (formalDA1 y).val n = _
    change (formalDA1 y).val n = _ at hy
    rw [← ha, hy]; rfl
  have hsm2 : AdicCompletion.eval liftA1.pIdeal _ n (y • formalDA1 x) =
      Submodule.Quotient.mk (b • KaehlerDifferential.D W2 liftA1.A a) := by
    change y.val n • (formalDA1 x).val n = _
    change (formalDA1 x).val n = _ at hx
    rw [← hb, hx]; rfl
  rw [hsm1, hsm2, ← Submodule.Quotient.mk_add]
  exact congrArg Submodule.Quotient.mk ((KaehlerDifferential.D W2 liftA1.A).leibniz a b)

private lemma loc_mk_smul_mk {R M : Type} [CommRing R] {S : Submonoid R}
    [AddCommGroup M] [Module R M] (a : R) (sa : S) (ω : M) (sb : S) :
    Localization.mk a sa • LocalizedModule.mk ω sb = LocalizedModule.mk (a • ω) (sa * sb) := by
  have h1 : algebraMap R (Localization S) sa.1 •
      (Localization.mk a sa • LocalizedModule.mk ω sb) =
      LocalizedModule.mk (a • ω) sb := by
    rw [smul_smul, Localization.mk_eq_mk', IsLocalization.mk'_spec',
      IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
  have h2 : algebraMap R (Localization S) sa.1 •
      LocalizedModule.mk (a • ω) (sa * sb) =
      LocalizedModule.mk (a • ω) sb := by
    rw [IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, mul_smul]
    exact smul_comm (sb : R) (sa : R) (a • ω)
  exact (IsLocalization.map_units (Localization S) sa).smul_left_cancel.mp (h1.trans h2.symm)

private lemma rigDA1_leibniz (r s : liftA1.RigRing) :
    rigDA1 (r * s) = r • rigDA1 s + s • rigDA1 r := by
  refine Localization.induction_on r fun ⟨x, sx⟩ =>
    Localization.induction_on s fun ⟨y, sy⟩ => ?_
  rw [Localization.mk_mul]
  change LocalizedModule.mk (formalDA1 (x * y)) (sx * sy) =
    Localization.mk x sx • LocalizedModule.mk (formalDA1 y) sy +
      Localization.mk y sy • LocalizedModule.mk (formalDA1 x) sx

  rw [formalDA1_leibniz, loc_mk_smul_mk, loc_mk_smul_mk, LocalizedModule.mk_add_mk]
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  simp only [one_smul, smul_add]
  congr 1
  · rw [mul_smul]
  · rw [mul_smul, show sy * sx = sx * sy from mul_comm sy sx]

private lemma liftDerHelper {B S R M : Type} [CommRing B] [CommRing S] [Algebra B S]
    [CommRing R] [AddCommGroup M] [Module R M] (φ : S →+* R) (δ : S →+ M)
    (hB : ∀ b : B, δ (algebraMap B S b) = 0)
    (hleib : ∀ s₁ s₂ : S, δ (s₁ * s₂) = φ s₁ • δ s₂ + φ s₂ • δ s₁) :
    ∃ g : KaehlerDifferential B S →+ M,
      (∀ (s : S) (ω : KaehlerDifferential B S), g (s • ω) = φ s • g ω) ∧
      (∀ s : S, g (KaehlerDifferential.D B S s) = δ s) := by
  let _ : Module B (ScalarTwist φ M) :=
    Module.compHom (ScalarTwist φ M) (algebraMap B S)
  let _ : IsScalarTower B S (ScalarTwist φ M) :=
    ⟨fun b s x => congrArg ScalarTwist.mk (by
      change φ (b • s) • x.of = φ (algebraMap B S b) • (φ s • x.of)
      rw [Algebra.smul_def, map_mul, mul_smul])⟩
  let der : Derivation B S (ScalarTwist φ M) :=
    { toLinearMap :=
        { toFun := fun s => ⟨δ s⟩
          map_add' := fun s₁ s₂ => congrArg ScalarTwist.mk (δ.map_add s₁ s₂)
          map_smul' := fun b s => congrArg ScalarTwist.mk (by
            change δ (b • s) = φ (algebraMap B S b) • δ s
            rw [Algebra.smul_def, hleib, hB b, smul_zero, add_zero]) }
      map_one_eq_zero' := congrArg ScalarTwist.mk (by
        rw [← (algebraMap B S).map_one, hB 1])
      leibniz' := fun s₁ s₂ => congrArg ScalarTwist.mk (hleib s₁ s₂) }
  let L := Derivation.liftKaehlerDifferential der
  refine ⟨{ toFun := fun ω => (L ω).of
            map_zero' := congrArg ScalarTwist.of L.map_zero
            map_add' := fun ω₁ ω₂ => congrArg ScalarTwist.of (L.map_add ω₁ ω₂) },
    fun s ω => congrArg ScalarTwist.of (L.map_smul s ω),
    fun s => congrArg ScalarTwist.of (Derivation.liftKaehlerDifferential_comp_D der s)⟩

private lemma exists_algDPhiA1 :
    ∃ f : liftA1.AlgOmega →+ liftA1.AlgOmega,
      (∀ (s : liftA1.AlgRing) (ω : liftA1.AlgOmega), f (s • ω) = liftA1.algFrob s • f ω) ∧
      (∀ s : liftA1.AlgRing, f (liftA1.algD s) = liftA1.algD (liftA1.algFrob s)) :=
  liftDerHelper (B := W2) (S := liftA1.AlgRing) (R := liftA1.AlgRing)
    (M := liftA1.AlgOmega) liftA1.algFrob (liftA1.algD.comp liftA1.algFrob.toAddMonoidHom)
    (fun w => by
      change KaehlerDifferential.D W2 liftA1.AlgRing
        (liftA1.algFrob (algebraMap W2 liftA1.AlgRing w)) = 0
      have hw : liftA1.algFrob (algebraMap W2 liftA1.AlgRing w) =
          algebraMap W2 liftA1.AlgRing w := by
        change liftA1.algFrob (algebraMap liftA1.A liftA1.AlgRing (algebraMap W2 liftA1.A w)) = _
        rw [SmoothAffineFrobeniusLift.algFrob, IsLocalization.Away.lift_eq,
          RingHom.comp_apply, liftA1.frob_algebraMap, w2_frobenius_eq_id]
        rfl
      rw [hw]; exact (KaehlerDifferential.D W2 liftA1.AlgRing).map_algebraMap w)
    (fun s₁ s₂ => by
      change KaehlerDifferential.D W2 liftA1.AlgRing (liftA1.algFrob (s₁ * s₂)) = _
      rw [map_mul]; exact (KaehlerDifferential.D W2 liftA1.AlgRing).leibniz _ _)

private lemma exists_algToRigA1 :
    ∃ f : liftA1.AlgOmega →+ liftA1.RigOmega,
      (∀ (s : liftA1.AlgRing) (ω : liftA1.AlgOmega), f (s • ω) = liftA1.algToRig s • f ω) ∧
      (∀ s : liftA1.AlgRing, f (liftA1.algD s) = rigDA1 (liftA1.algToRig s)) :=
  liftDerHelper (B := W2) (S := liftA1.AlgRing) (R := liftA1.RigRing)
    (M := liftA1.RigOmega) liftA1.algToRig (rigDA1.comp liftA1.algToRig.toAddMonoidHom)
    (fun w => by
      change rigDA1 (liftA1.algToRig (algebraMap liftA1.A liftA1.AlgRing (algebraMap W2 liftA1.A w))) = 0
      rw [SmoothAffineFrobeniusLift.algToRig, IsLocalization.Away.lift_eq, RingHom.comp_apply,
        ← Localization.mk_one_eq_algebraMap]
      change LocalizedModule.mk (formalDA1 (algebraMap liftA1.A liftA1.FormalRing (algebraMap W2 liftA1.A w))) 1 = 0
      have hz : formalDA1 (algebraMap liftA1.A liftA1.FormalRing (algebraMap W2 liftA1.A w)) = 0 := by
        refine Subtype.ext (funext fun n => ?_)
        have h := mapAdicA1_eval (KaehlerDifferential.D W2 liftA1.A).toAddMonoidHom n
          (algebraMap liftA1.A liftA1.FormalRing (algebraMap W2 liftA1.A w))
          (algebraMap W2 liftA1.A w) rfl
        have hdw : (KaehlerDifferential.D W2 liftA1.A).toAddMonoidHom (algebraMap W2 liftA1.A w) = 0 := (KaehlerDifferential.D W2 liftA1.A).map_algebraMap w
        rw [hdw, Submodule.Quotient.mk_zero] at h
        exact h
      rw [hz, LocalizedModule.zero_mk])
    (fun s₁ s₂ => by
      change rigDA1 (liftA1.algToRig (s₁ * s₂)) = _
      rw [map_mul]; exact rigDA1_leibniz _ _)

private noncomputable def diffA1 : liftA1.InducedDifferentialData where
  algDPhi := Classical.choose exists_algDPhiA1
  algDPhi_smul := (Classical.choose_spec exists_algDPhiA1).1
  algDPhi_d := (Classical.choose_spec exists_algDPhiA1).2
  formalFrob := formalFrobA1
  formalFrob_eval n x a ha := by
    change formalFrobA1Quot n (x.val n) = Submodule.Quotient.mk (liftA1.frob a)
    change x.val n = Submodule.Quotient.mk a at ha
    rw [ha]; rfl
  rigFrob := rigFrobA1
  rigFrob_algebraMap x := IsLocalization.Away.lift_eq (2 : liftA1.FormalRing) _ x
  formalD := formalDA1
  formalD_eval := mapAdicA1_eval _
  rigD := rigDA1
  rigD_mk _ _ := rfl
  formalDPhi := formalDPhiA1
  formalDPhi_eval n ω a b hω := by
    rw [formalDPhiA1, mapAdicA1_eval baseDPhiA1 n ω _ hω, baseDPhiA1_smul_D]
  rigDPhi := rigDPhiA1
  rigDPhi_mk _ _ := rfl
  algToRigOmega := Classical.choose exists_algToRigA1
  algToRigOmega_smul := (Classical.choose_spec exists_algToRigA1).1
  algToRigOmega_d := (Classical.choose_spec exists_algToRigA1).2

/-! ### Continuous differential coordinates and Dwork's convergent `F`-isocrystal on `Sp ℚ₂⟨t⟩` -/

private noncomputable def formalOmegaEquiv :
    liftA1.FormalOmega ≃ₗ[liftA1.FormalRing] liftA1.FormalRing where
  toFun := mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom
  map_add' := (mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom).map_add
  map_smul' x ω := Subtype.ext (funext fun n => by
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (ω.val n)
    have hsm : AdicCompletion.eval liftA1.pIdeal _ n (x • ω) = Submodule.Quotient.mk (a • η) := by
      change x.val n • ω.val n = _; rw [← ha, ← hη]; rfl
    have h1 := mapAdicA1_eval kaehlerPolyEquiv.toLinearMap.toAddMonoidHom n (x • ω) (a • η) hsm
    have h2 := mapAdicA1_eval kaehlerPolyEquiv.toLinearMap.toAddMonoidHom n ω η hη.symm
    change AdicCompletion.eval liftA1.pIdeal liftA1.A n (mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom _) =
      x.val n * (mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom ω).val n
    change (mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom ω).val n = _ at h2
    rw [h1, ← ha, h2]
    change Submodule.Quotient.mk (kaehlerPolyEquiv (a • η)) =
      Submodule.Quotient.mk (a * kaehlerPolyEquiv η)
    rw [kaehlerPolyEquiv.map_smul]; rfl)
  invFun := mapAdicA1 kaehlerPolyEquiv.symm.toLinearMap.toAddMonoidHom
  left_inv ω := Subtype.ext (funext fun n => by
    obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (ω.val n)
    have h1 := mapAdicA1_eval kaehlerPolyEquiv.toLinearMap.toAddMonoidHom n ω η hη.symm
    have h2 := mapAdicA1_eval kaehlerPolyEquiv.symm.toLinearMap.toAddMonoidHom n _ _ h1
    change AdicCompletion.eval liftA1.pIdeal (KaehlerDifferential W2 liftA1.A) n (mapAdicA1 kaehlerPolyEquiv.symm.toLinearMap.toAddMonoidHom _) = ω.val n
    rw [h2, ← hη]; exact congrArg Submodule.Quotient.mk (kaehlerPolyEquiv.symm_apply_apply η))
  right_inv x := Subtype.ext (funext fun n => by
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have h1 := mapAdicA1_eval kaehlerPolyEquiv.symm.toLinearMap.toAddMonoidHom n x a ha.symm
    have h2 := mapAdicA1_eval kaehlerPolyEquiv.toLinearMap.toAddMonoidHom n _ _ h1
    change AdicCompletion.eval liftA1.pIdeal liftA1.A n (mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom _) = x.val n
    rw [h2, ← ha]; exact congrArg Submodule.Quotient.mk (kaehlerPolyEquiv.apply_symm_apply a))

private noncomputable def dtF : liftA1.FormalOmega :=
  AdicCompletion.of liftA1.pIdeal (KaehlerDifferential W2 liftA1.A) dtA

private lemma formalOmegaEquiv_dtF : formalOmegaEquiv dtF = 1 :=
  Subtype.ext (funext fun n => by
    have h1 := mapAdicA1_eval kaehlerPolyEquiv.toLinearMap.toAddMonoidHom n dtF dtA rfl
    change (AdicCompletion.eval liftA1.pIdeal liftA1.A n)
      (mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom dtF) = Submodule.Quotient.mk 1
    rw [h1]
    have hdt : kaehlerPolyEquiv dtA = 1 := by
      change Derivation.liftKaehlerDifferential polyDerivW2 dtA = 1
      simp [dtA, polyDerivW2]
    exact congrArg Submodule.Quotient.mk hdt)

private noncomputable def dtR : liftA1.RigOmega :=
  LocalizedModule.mk dtF 1

private noncomputable def locModToLocFun {R M : Type} [CommRing R] {S : Submonoid R}
    [AddCommGroup M] [Module R M] (e : M →ₗ[R] R) (z : LocalizedModule S M) : Localization S :=
  LocalizedModule.liftOn z (fun x => Localization.mk (e x.1) x.2)
    fun ⟨ω₁, s₁⟩ ⟨ω₂, s₂⟩ ⟨u, hu⟩ =>
      Localization.mk_eq_mk_iff.mpr <| Localization.r_iff_exists.mpr ⟨u, by
        have h1 := congrArg e hu
        simp only [Submonoid.smul_def, map_smul, smul_eq_mul] at h1
        exact h1⟩

private noncomputable def locModToLoc {R M : Type} [CommRing R] {S : Submonoid R}
    [AddCommGroup M] [Module R M] (e : M →ₗ[R] R) :
    LocalizedModule S M →ₗ[Localization S] Localization S where
  toFun := locModToLocFun e
  map_add' z₁ z₂ := by
    induction z₁ using LocalizedModule.induction_on with
    | h ω₁ s₁ =>
    induction z₂ using LocalizedModule.induction_on with
    | h ω₂ s₂ =>
    rw [LocalizedModule.mk_add_mk]
    change Localization.mk (e (s₂ • ω₁ + s₁ • ω₂)) (s₁ * s₂) =
      Localization.mk (e ω₁) s₁ + Localization.mk (e ω₂) s₂
    rw [Localization.add_mk, map_add, Submonoid.smul_def, Submonoid.smul_def,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_comm]
  map_smul' r z := by
    refine Localization.induction_on r fun ⟨x, sx⟩ => ?_
    induction z using LocalizedModule.induction_on with
    | h ω sω =>
    rw [RingHom.id_apply, loc_mk_smul_mk]
    change Localization.mk (e (x • ω)) (sx * sω) = Localization.mk x sx * Localization.mk (e ω) sω
    rw [Localization.mk_mul, map_smul, smul_eq_mul]

private lemma locModToLoc_mk {R M : Type} [CommRing R] {S : Submonoid R}
    [AddCommGroup M] [Module R M] (e : M →ₗ[R] R) (ω : M) (s : S) :
    locModToLoc e (LocalizedModule.mk ω s) = Localization.mk (e ω) s := rfl

private noncomputable def rigOmegaToRing : liftA1.RigOmega →ₗ[liftA1.RigRing] liftA1.RigRing :=
  locModToLoc formalOmegaEquiv.toLinearMap

private lemma rigOmegaToRing_dtR : rigOmegaToRing dtR = 1 := by
  change locModToLoc formalOmegaEquiv.toLinearMap (LocalizedModule.mk dtF 1) = 1
  rw [locModToLoc_mk, LinearEquiv.coe_coe, formalOmegaEquiv_dtF, Localization.mk_one_eq_algebraMap, map_one]

private lemma rigOmega_eq_smul_dtR (η : liftA1.RigOmega) :
    η = rigOmegaToRing η • dtR := by
  induction η using LocalizedModule.induction_on with
  | h ω s =>
  change LocalizedModule.mk ω s =
    locModToLoc formalOmegaEquiv.toLinearMap (LocalizedModule.mk ω s) • LocalizedModule.mk dtF 1
  rw [locModToLoc_mk, LinearEquiv.coe_coe, loc_mk_smul_mk, mul_one]
  congr 1
  apply formalOmegaEquiv.injective
  rw [map_smul, formalOmegaEquiv_dtF, smul_eq_mul, mul_one]

private lemma smul_dtR_injective {r₁ r₂ : liftA1.RigRing} (h : r₁ • dtR = r₂ • dtR) : r₁ = r₂ := by
  have := congrArg rigOmegaToRing h
  simpa only [map_smul, rigOmegaToRing_dtR, smul_eq_mul, mul_one] using this

private noncomputable def derivForm : liftA1.FormalRing →+ liftA1.FormalRing :=
  formalOmegaEquiv.toLinearMap.toAddMonoidHom.comp diffA1.formalD

private lemma derivForm_eval (n : ℕ) (x : liftA1.FormalRing) (P : Polynomial W2)
    (hP : AdicCompletion.eval liftA1.pIdeal liftA1.A n x = Submodule.Quotient.mk P) :
    AdicCompletion.eval liftA1.pIdeal liftA1.A n (derivForm x) =
      Submodule.Quotient.mk (Polynomial.derivative P) := by
  have hd := diffA1.formalD_eval n x P hP
  have h2 := mapAdicA1_eval kaehlerPolyEquiv.toLinearMap.toAddMonoidHom n (diffA1.formalD x) _ hd
  change AdicCompletion.eval liftA1.pIdeal liftA1.A n
    (mapAdicA1 kaehlerPolyEquiv.toLinearMap.toAddMonoidHom (diffA1.formalD x)) = _
  rw [h2]
  change Submodule.Quotient.mk (kaehlerPolyEquiv (KaehlerDifferential.D W2 (Polynomial W2) P)) = _
  congr 1
  exact Derivation.liftKaehlerDifferential_comp_D polyDerivW2 P

private noncomputable def derivRig : liftA1.RigRing →+ liftA1.RigRing :=
  rigOmegaToRing.toAddMonoidHom.comp diffA1.rigD

private lemma rigD_eq_derivRig_smul (r : liftA1.RigRing) :
    diffA1.rigD r = derivRig r • dtR :=
  rigOmega_eq_smul_dtR (diffA1.rigD r)

private lemma derivRig_mk (x : liftA1.FormalRing) (s : Submonoid.powers (2 : liftA1.FormalRing)) :
    derivRig (Localization.mk x s) = Localization.mk (derivForm x) s := by
  change rigOmegaToRing (diffA1.rigD (Localization.mk x s)) = _
  rw [diffA1.rigD_mk]; rfl

private lemma derivRig_leibniz (r s : liftA1.RigRing) :
    derivRig (r * s) = r * derivRig s + s * derivRig r := by
  have hreq : diffA1.rigD = rigDA1 := AddMonoidHom.ext fun z =>
    Localization.induction_on z fun ⟨x, sx⟩ => (diffA1.rigD_mk x sx).trans rfl
  change rigOmegaToRing (diffA1.rigD (r * s)) = _
  rw [hreq, rigDA1_leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hreq]; rfl

private noncomputable def xForm : liftA1.FormalRing :=
  algebraMap liftA1.A liftA1.FormalRing Polynomial.X

private noncomputable def xRig : liftA1.RigRing :=
  algebraMap liftA1.FormalRing liftA1.RigRing xForm

private lemma derivRig_xRig : derivRig xRig = 1 := by
  rw [xRig, ← Localization.mk_one_eq_algebraMap, derivRig_mk]
  have hf : derivForm xForm = 1 := by
    refine Subtype.ext (funext fun n => ?_)
    have h := derivForm_eval n xForm Polynomial.X rfl
    rw [Polynomial.derivative_X] at h
    exact h
  rw [hf, Localization.mk_one_eq_algebraMap, map_one]

private lemma formalDPhi_dtF : diffA1.formalDPhi dtF = ((2 : liftA1.FormalRing) * xForm) • dtF := by
  refine Subtype.ext (funext fun n => ?_)
  have h1 : AdicCompletion.eval liftA1.pIdeal _ n dtF =
      Submodule.Quotient.mk ((1 : liftA1.A) • KaehlerDifferential.D W2 liftA1.A Polynomial.X) := by
    rw [one_smul]; rfl
  have h2 := diffA1.formalDPhi_eval n dtF 1 Polynomial.X h1
  have hfX : liftA1.frob Polynomial.X = Polynomial.X ^ 2 := by
    change frobPoly Polynomial.X = _; simp [frobPoly]
  rw [map_one, one_smul, hfX, kaehlerD_poly_eq, Polynomial.derivative_X_pow] at h2
  have h2x : Polynomial.C ((2 : ℕ) : W2) * Polynomial.X ^ (2 - 1) = 2 * Polynomial.X := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, map_natCast, Nat.cast_ofNat]
  rw [h2x] at h2
  exact h2

private lemma formalDPhi_smul (x : liftA1.FormalRing) (ω : liftA1.FormalOmega) :
    diffA1.formalDPhi (x • ω) = diffA1.formalFrob x • diffA1.formalDPhi ω := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (ω.val n)
  have hsm : AdicCompletion.eval liftA1.pIdeal _ n (x • ω) = Submodule.Quotient.mk (a • η) := by
    change x.val n • ω.val n = _; rw [← ha, ← hη]; rfl
  have h1 := mapAdicA1_eval baseDPhiA1 n (x • ω) (a • η) hsm
  have h2 := mapAdicA1_eval baseDPhiA1 n ω η hη.symm
  have h3 := diffA1.formalFrob_eval n x a ha.symm
  have hb : baseDPhiA1 (a • η) = liftA1.frob a • baseDPhiA1 η := by
    change (frobPoly (kaehlerPolyEquiv (a • η)) * (2 * Polynomial.X)) • dtA =
      frobPoly a • ((frobPoly (kaehlerPolyEquiv η) * (2 * Polynomial.X)) • dtA)
    rw [map_smul, smul_eq_mul, map_mul, mul_assoc, smul_smul]
  have hdpeq : diffA1.formalDPhi = formalDPhiA1 := rfl
  rw [hdpeq]
  change AdicCompletion.eval liftA1.pIdeal (KaehlerDifferential W2 liftA1.A) n
      (mapAdicA1 baseDPhiA1 (x • ω)) =
    (diffA1.formalFrob x).val n • (formalDPhiA1 ω).val n
  change (diffA1.formalFrob x).val n = _ at h3
  change (formalDPhiA1 ω).val n = _ at h2
  rw [h1, hb, h3, h2]; rfl

private lemma rigDPhi_smul (r : liftA1.RigRing) (η : liftA1.RigOmega) :
    diffA1.rigDPhi (r • η) = diffA1.rigFrob r • diffA1.rigDPhi η := by
  obtain ⟨x, sx, rfl⟩ : ∃ x sx, Localization.mk x sx = r :=
    Localization.induction_on r fun ⟨x, sx⟩ => ⟨x, sx, rfl⟩
  obtain ⟨ω, sω, rfl⟩ : ∃ ω sω, LocalizedModule.mk ω sω = η :=
    Quotient.inductionOn' η fun ⟨ω, sω⟩ => ⟨ω, sω, rfl⟩
  have hfsx : diffA1.formalFrob sx.1 = sx.1 := by
    rcases sx.2 with ⟨n, hsn⟩; rw [← hsn, map_pow, map_natCast]
  have hfr : diffA1.rigFrob (Localization.mk x sx) = Localization.mk (diffA1.formalFrob x) sx := by
    have hu : IsUnit (algebraMap liftA1.FormalRing liftA1.RigRing sx.1) :=
      IsLocalization.map_units liftA1.RigRing sx
    apply hu.mul_left_cancel
    have hsp1 : algebraMap liftA1.FormalRing liftA1.RigRing sx.1 * Localization.mk x sx =
        algebraMap liftA1.FormalRing liftA1.RigRing x := by
      rw [Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' _ x sx
    have hsp2 : algebraMap liftA1.FormalRing liftA1.RigRing sx.1 *
        Localization.mk (diffA1.formalFrob x) sx =
        algebraMap liftA1.FormalRing liftA1.RigRing (diffA1.formalFrob x) := by
      rw [Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' _ (diffA1.formalFrob x) sx
    rw [hsp2, ← diffA1.rigFrob_algebraMap x, ← hsp1, map_mul, diffA1.rigFrob_algebraMap sx.1, hfsx]
  have hsm := loc_mk_smul_mk x sx ω sω
  rw [hsm, diffA1.rigDPhi_mk, diffA1.rigDPhi_mk]
  rw [formalDPhi_smul, hfr, loc_mk_smul_mk]

private lemma rigDPhi_dtR : diffA1.rigDPhi dtR = ((2 : liftA1.RigRing) * xRig) • dtR := by
  change diffA1.rigDPhi (LocalizedModule.mk dtF 1) = _
  rw [diffA1.rigDPhi_mk]
  rw [formalDPhi_dtF]
  have h : (2 : liftA1.RigRing) * xRig =
      Localization.mk ((2 : liftA1.FormalRing) * xForm) 1 := by
    rw [Localization.mk_one_eq_algebraMap, map_mul, map_ofNat]; rfl
  change _ = _ • LocalizedModule.mk dtF 1
  rw [h, loc_mk_smul_mk, mul_one]

private lemma rigDPhi_d (r : liftA1.RigRing) :
    diffA1.rigDPhi (diffA1.rigD r) = diffA1.rigD (diffA1.rigFrob r) := by
  refine Localization.induction_on r fun ⟨x, sx⟩ => ?_
  have hfd : diffA1.formalDPhi (diffA1.formalD x) = diffA1.formalD (diffA1.formalFrob x) := by
    refine Subtype.ext (funext fun n => ?_)
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have h1 := diffA1.formalD_eval n x a ha.symm
    have h1' : AdicCompletion.eval liftA1.pIdeal _ n (diffA1.formalD x) =
        Submodule.Quotient.mk ((1 : liftA1.A) • KaehlerDifferential.D W2 liftA1.A a) := by
      rw [one_smul]; exact h1
    have h2 := diffA1.formalDPhi_eval n (diffA1.formalD x) 1 a h1'
    rw [map_one, one_smul] at h2
    have h3 := diffA1.formalFrob_eval n x a ha.symm
    have h4 := diffA1.formalD_eval n (diffA1.formalFrob x) (liftA1.frob a) h3
    exact h2.trans h4.symm
  have hfsx : diffA1.formalFrob sx.1 = sx.1 := by
    rcases sx.2 with ⟨n, hsn⟩; rw [← hsn, map_pow, map_natCast]
  have hfr : diffA1.rigFrob (Localization.mk x sx) = Localization.mk (diffA1.formalFrob x) sx := by
    have hu : IsUnit (algebraMap liftA1.FormalRing liftA1.RigRing sx.1) :=
      IsLocalization.map_units liftA1.RigRing sx
    apply hu.mul_left_cancel
    have h1 : algebraMap liftA1.FormalRing liftA1.RigRing sx.1 *
        diffA1.rigFrob (Localization.mk x sx) =
        diffA1.rigFrob (algebraMap liftA1.FormalRing liftA1.RigRing x) := by
      rw [← hfsx, ← diffA1.rigFrob_algebraMap sx.1, ← map_mul,
        Localization.mk_eq_mk', IsLocalization.mk'_spec']
    have h2 : algebraMap liftA1.FormalRing liftA1.RigRing sx.1 *
        Localization.mk (diffA1.formalFrob x) sx =
        diffA1.rigFrob (algebraMap liftA1.FormalRing liftA1.RigRing x) := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_spec', diffA1.rigFrob_algebraMap]
    exact h1.trans h2.symm
  rw [diffA1.rigD_mk, diffA1.rigDPhi_mk, hfd, hfr, diffA1.rigD_mk]

/-! ### Construction of `g(t) = exp(-2t + 2t²)` and `g⁻¹(t)` in `liftA1.FormalRing` -/

private noncomputable def truncSeries (c : ℕ → ℚ) (n : ℕ) : Polynomial W2 :=
  ∑ m ∈ Finset.range (4 * n), Polynomial.monomial m (ratToW2 (c m))

private lemma coeff_truncSeries (c : ℕ → ℚ) (n m : ℕ) :
    (truncSeries c n).coeff m = if m < 4 * n then ratToW2 (c m) else 0 := by
  simp only [truncSeries, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hm : m < 4 * n
  · rw [if_pos hm, Finset.sum_eq_single m (fun j _ hjm => if_neg hjm)
      (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl]
  · rw [if_neg hm, Finset.sum_eq_zero fun j hj =>
      if_neg (by have := Finset.mem_range.mp hj; omega)]

private lemma twoInt_of_twoDiv4 {m : ℕ} {q : ℚ} (h : DworkArith.TwoDiv4 m q) : Odd q.den := by
  simpa [DworkArith.TwoInt] using DworkArith.twoDiv4_to_twoInt_div_pow h (r := 0) (by omega)

private lemma dvd_ratToW2_of_twoDiv4 {m n : ℕ} {q : ℚ} (h : DworkArith.TwoDiv4 m q)
    (hmn : 4 * n ≤ m) : (2 : W2) ^ n ∣ ratToW2 q :=
  ratToW2_dvd_pow (twoInt_of_twoDiv4 h) (DworkArith.twoDiv4_to_twoInt_div_pow h hmn)

private noncomputable def mkFormalSeries (c : ℕ → ℚ) (hc : ∀ m, DworkArith.TwoDiv4 m (c m)) :
    liftA1.FormalRing :=
  ⟨fun n => Submodule.Quotient.mk (truncSeries c n), fun {m n} hmn => by
    change Submodule.Quotient.mk (p := liftA1.pIdeal ^ m • ⊤) (truncSeries c n) =
      Submodule.Quotient.mk (p := liftA1.pIdeal ^ m • ⊤) (truncSeries c m)
    rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, mem_pIdeal_pow_iff]
    intro k
    rw [Polynomial.coeff_sub, coeff_truncSeries, coeff_truncSeries]
    by_cases hkm : k < 4 * m
    · rw [if_pos (by omega : k < 4 * n), if_pos hkm, sub_self]; exact dvd_zero _
    · rw [if_neg hkm, sub_zero]
      split_ifs
      · exact dvd_ratToW2_of_twoDiv4 (hc k) (by omega)
      · exact dvd_zero _⟩

private noncomputable def gForm : liftA1.FormalRing :=
  mkFormalSeries DworkArith.dworkG DworkArith.dworkG_twoDiv4

private noncomputable def giForm : liftA1.FormalRing :=
  mkFormalSeries DworkArith.dworkGInv DworkArith.dworkGInv_twoDiv4

private lemma gForm_mul_giForm : gForm * giForm = 1 := by
  refine Subtype.ext (funext fun n => ?_)
  change Submodule.Quotient.mk (p := liftA1.pIdeal ^ n • ⊤)
      (truncSeries DworkArith.dworkG n * truncSeries DworkArith.dworkGInv n) =
    Submodule.Quotient.mk (p := liftA1.pIdeal ^ n • ⊤) 1
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, mem_pIdeal_pow_iff]
  intro k
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_one]
  by_cases hk : k < 4 * n
  · have hsum :
        (∑ ij ∈ Finset.antidiagonal k,
          (truncSeries DworkArith.dworkG n).coeff ij.1 *
            (truncSeries DworkArith.dworkGInv n).coeff ij.2) =
        ratToW2 (∑ ij ∈ Finset.antidiagonal k,
          DworkArith.dworkG ij.1 * DworkArith.dworkGInv ij.2) := by
      have hterm : ∀ ij ∈ Finset.antidiagonal k,
          (truncSeries DworkArith.dworkG n).coeff ij.1 *
            (truncSeries DworkArith.dworkGInv n).coeff ij.2 =
          ratToW2 (DworkArith.dworkG ij.1 * DworkArith.dworkGInv ij.2) := by
        intro ij hij
        have hs := Finset.mem_antidiagonal.mp hij
        rw [coeff_truncSeries, coeff_truncSeries, if_pos (by omega), if_pos (by omega),
          ratToW2_mul (twoInt_of_twoDiv4 (DworkArith.dworkG_twoDiv4 ij.1))
            (twoInt_of_twoDiv4 (DworkArith.dworkGInv_twoDiv4 ij.2))
            (DworkArith.twoInt_mul (twoInt_of_twoDiv4 (DworkArith.dworkG_twoDiv4 ij.1))
              (twoInt_of_twoDiv4 (DworkArith.dworkGInv_twoDiv4 ij.2)))]
      rw [Finset.sum_congr rfl hterm]
      have hratSum : ∀ (s : Finset (ℕ × ℕ)),
          (∑ ij ∈ s, ratToW2 (DworkArith.dworkG ij.1 * DworkArith.dworkGInv ij.2)) =
            ratToW2 (∑ ij ∈ s, DworkArith.dworkG ij.1 * DworkArith.dworkGInv ij.2) ∧
          DworkArith.TwoInt (∑ ij ∈ s, DworkArith.dworkG ij.1 * DworkArith.dworkGInv ij.2) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using ⟨(ratToW2_intCast 0).symm, DworkArith.twoInt_zero⟩
        | @insert a s has ih =>
          have ha : DworkArith.TwoInt (DworkArith.dworkG a.1 * DworkArith.dworkGInv a.2) :=
            DworkArith.twoInt_mul (twoInt_of_twoDiv4 (DworkArith.dworkG_twoDiv4 a.1))
              (twoInt_of_twoDiv4 (DworkArith.dworkGInv_twoDiv4 a.2))
          rw [Finset.sum_insert has, Finset.sum_insert has, ih.1,
            ratToW2_add ha ih.2 (DworkArith.twoInt_add ha ih.2)]
          exact ⟨rfl, DworkArith.twoInt_add ha ih.2⟩
      exact (hratSum _).1
    have hps := congrArg (PowerSeries.coeff (R := ℚ) k) DworkArith.dworkGPS_mul_inv
    simp only [PowerSeries.coeff_mul, DworkArith.dworkGPS, DworkArith.dworkGInvPS,
      PowerSeries.coeff_mk, PowerSeries.coeff_one] at hps
    rw [hsum, hps]
    rcases k with _ | k
    · simp only [↓reduceIte, show ratToW2 1 = 1 from by simpa using ratToW2_intCast 1, sub_self, dvd_zero]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero, show ratToW2 0 = 0 from by simpa using ratToW2_intCast 0, dvd_zero]
  · by_cases hn0 : n = 0
    · subst hn0; simp [pow_zero]
    have hk0 : k ≠ 0 := by omega
    rw [if_neg hk0, sub_zero]
    refine Finset.dvd_sum fun ij hij => ?_
    have hs := Finset.mem_antidiagonal.mp hij
    rw [coeff_truncSeries, coeff_truncSeries]
    split_ifs
    · have hi := DworkArith.dworkG_twoDiv4 ij.1
      have hj := DworkArith.dworkGInv_twoDiv4 ij.2
      have hij4 := hs ▸ DworkArith.twoDiv4_mul hi hj
      rw [← ratToW2_mul (twoInt_of_twoDiv4 hi) (twoInt_of_twoDiv4 hj) (twoInt_of_twoDiv4 hij4)]
      exact dvd_ratToW2_of_twoDiv4 hij4 (by omega)
    · simp
    · simp
    · simp

private lemma gForm_ode :
    derivForm gForm + (2 : liftA1.FormalRing) * gForm =
      (4 : liftA1.FormalRing) * xForm * gForm := by
  refine Subtype.ext (funext fun n => ?_)
  set P := truncSeries DworkArith.dworkG (n + 1)
  have hev : AdicCompletion.eval liftA1.pIdeal liftA1.A n gForm = Submodule.Quotient.mk P := by
    have hp := gForm.property (Nat.le_succ n)
    exact hp.symm
  have hd := derivForm_eval n gForm P hev
  change AdicCompletion.eval liftA1.pIdeal liftA1.A n
      (derivForm gForm + (2 : liftA1.FormalRing) * gForm) =
    AdicCompletion.eval liftA1.pIdeal liftA1.A n
      ((4 : liftA1.FormalRing) * xForm * gForm)
  have hlhs : AdicCompletion.eval liftA1.pIdeal liftA1.A n
      (derivForm gForm + (2 : liftA1.FormalRing) * gForm) =
      Submodule.Quotient.mk (Polynomial.derivative P + 2 * P) := by
    change (derivForm gForm).val n + (2 : liftA1.FormalRing).val n * gForm.val n = _
    change (derivForm gForm).val n = _ at hd
    change gForm.val n = _ at hev
    rw [hd, hev]; rfl
  have hrhs : AdicCompletion.eval liftA1.pIdeal liftA1.A n
      ((4 : liftA1.FormalRing) * xForm * gForm) =
      Submodule.Quotient.mk (4 * Polynomial.X * P) := by
    change (4 : liftA1.FormalRing).val n * xForm.val n * gForm.val n = _
    change gForm.val n = _ at hev
    rw [hev]; rfl
  rw [hlhs, hrhs, Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, mem_pIdeal_pow_iff]
  intro k
  have hc4X : (4 * Polynomial.X * P).coeff k = if k = 0 then 0 else 4 * P.coeff (k - 1) := by
    rw [mul_assoc, show (4 : Polynomial W2) = Polynomial.C 4 from (map_ofNat _ 4).symm,
      Polynomial.coeff_C_mul]
    rcases k with _ | k
    · simp
    · simp [Polynomial.coeff_X_mul]
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_derivative,
    show (2 * P).coeff k = 2 * P.coeff k by
      rw [show (2 : Polynomial W2) = Polynomial.C 2 from (map_ofNat _ 2).symm,
        Polynomial.coeff_C_mul],
    hc4X]
  by_cases hk : k < 4 * n
  · have hk1 : k + 1 < 4 * (n + 1) := by omega
    have hk0 : k < 4 * (n + 1) := by omega
    have hode := DworkArith.dworkG_ode k
    have hw : P.coeff (k + 1) * ((k : W2) + 1) + 2 * P.coeff k -
        (if k = 0 then 0 else 4 * P.coeff (k - 1)) = 0 := by
      apply w2ToQ2_injective
      rw [map_zero, map_sub, map_add, map_mul, map_add, map_natCast, map_one, map_mul, map_ofNat]
      simp only [P, coeff_truncSeries, if_pos hk1, if_pos hk0]
      rw [w2ToQ2_ratToW2 (twoInt_of_twoDiv4 (DworkArith.dworkG_twoDiv4 (k + 1))),
        w2ToQ2_ratToW2 (twoInt_of_twoDiv4 (DworkArith.dworkG_twoDiv4 k))]
      rcases k with _ | k'
      · simp only [↓reduceIte, map_zero, sub_zero]
        have h0 : (1 : ℚ) * DworkArith.dworkG 1 + 2 * DworkArith.dworkG 0 = 0 := by
          have := DworkArith.dworkG_ode 0; simp at this; linarith
        have h0' := congrArg (Rat.cast (K := ℚ_[2])) h0
        push_cast at h0' ⊢; linear_combination h0'
      · have hkm : k' < 4 * (n + 1) := by omega
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, if_pos hkm, map_mul,
          map_ofNat, w2ToQ2_ratToW2 (twoInt_of_twoDiv4 (DworkArith.dworkG_twoDiv4 k'))]
        have h1 : ((k' + 1 : ℕ) + 1 : ℚ) * DworkArith.dworkG (k' + 1 + 1) +
            2 * DworkArith.dworkG (k' + 1) - 4 * DworkArith.dworkG k' = 0 := by
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hode; linarith
        have h1' := congrArg (Rat.cast (K := ℚ_[2])) h1
        push_cast at h1' ⊢; linear_combination h1'
    rw [hw]; exact dvd_zero _
  · refine dvd_sub (dvd_add ?_ ?_) ?_
    · simp only [P, coeff_truncSeries]
      split_ifs
      · exact dvd_mul_of_dvd_left
          (dvd_ratToW2_of_twoDiv4 (DworkArith.dworkG_twoDiv4 (k + 1)) (by omega)) _
      · simp
    · simp only [P, coeff_truncSeries]
      split_ifs
      · exact dvd_mul_of_dvd_right
          (dvd_ratToW2_of_twoDiv4 (DworkArith.dworkG_twoDiv4 k) (by omega)) _
      · simp
    · split_ifs with hk0
      · exact dvd_zero _
      · simp only [P, coeff_truncSeries]
        split_ifs
        · rcases n with _ | n'
          · simp [pow_zero]
          · have hdvd1 : (2 : W2) ^ n' ∣ ratToW2 (DworkArith.dworkG (k - 1)) :=
              dvd_ratToW2_of_twoDiv4 (DworkArith.dworkG_twoDiv4 (k - 1)) (by omega)
            rcases hdvd1 with ⟨c, hc⟩
            exact ⟨2 * c, by rw [hc, pow_succ']; ring⟩
        · simp

private noncomputable def gRig : liftA1.RigRing :=
  algebraMap liftA1.FormalRing liftA1.RigRing gForm

private noncomputable def giRig : liftA1.RigRing :=
  algebraMap liftA1.FormalRing liftA1.RigRing giForm

private lemma gRig_mul_giRig : gRig * giRig = 1 := by
  rw [gRig, giRig, ← map_mul, gForm_mul_giForm, map_one]

private lemma gRig_ode : derivRig gRig + 2 * gRig = 4 * xRig * gRig := by
  have h1 : derivRig gRig = algebraMap liftA1.FormalRing liftA1.RigRing (derivForm gForm) := by
    have hmk : ∀ y : liftA1.FormalRing, algebraMap liftA1.FormalRing liftA1.RigRing y =
        Localization.mk y 1 := fun y => (@Localization.mk_one_eq_algebraMap liftA1.FormalRing _ (Submonoid.powers ((2 : ℕ) : liftA1.FormalRing)) y).symm
    rw [gRig, hmk gForm, derivRig_mk, ← hmk (derivForm gForm)]
  rw [h1, gRig, xRig]
  have h := congrArg (algebraMap liftA1.FormalRing liftA1.RigRing) gForm_ode
  simpa only [map_add, map_mul, map_ofNat] using h

/-- Dwork's rank-`1` convergent `F`-isocrystal `𝒟 = (ℚ₂⟨t⟩, d + 2 dt, exp(-2t + 2t²))` on the
closed unit disc `Sp ℚ₂⟨t⟩`, the rigid generic fiber of `Â¹_{ℤ₂}`. -/
private noncomputable def dworkConn :
    liftA1.RigRing →+ (liftA1.RigRing ⊗[liftA1.RigRing] liftA1.RigOmega) where
  toFun r := (1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((derivRig r + 2 * r) • dtR)
  map_zero' := by simp
  map_add' r s := by
    rw [map_add, show derivRig r + derivRig s + 2 * (r + s) =
      (derivRig r + 2 * r) + (derivRig s + 2 * s) by ring, add_smul, TensorProduct.tmul_add]

private noncomputable def dworkFrob : liftA1.RigRing →+ liftA1.RigRing where
  toFun r := diffA1.rigFrob r * gRig
  map_zero' := by simp
  map_add' r s := by rw [map_add, add_mul]

private lemma dworkFrob_smul (r e : liftA1.RigRing) :
    dworkFrob (r • e) = diffA1.rigFrob r • dworkFrob e := by
  change diffA1.rigFrob (r * e) * gRig = diffA1.rigFrob r * (diffA1.rigFrob e * gRig)
  rw [map_mul, mul_assoc]

private noncomputable def dworkIsoc : liftA1.ConvergentFIsocrystal diffA1 where
  Carrier := liftA1.RigRing
  projective := Module.Projective.of_free
  conn := dworkConn
  leibniz r e := by
    change (1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((derivRig (r * e) + 2 * (r * e)) • dtR) =
      r • ((1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((derivRig e + 2 * e) • dtR)) +
        e ⊗ₜ[liftA1.RigRing] diffA1.rigD r
    have h1 : r • ((1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((derivRig e + 2 * e) • dtR)) =
        (1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((r * (derivRig e + 2 * e)) • dtR) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        show r = r • (1 : liftA1.RigRing) from (mul_one r).symm,
        TensorProduct.smul_tmul, smul_smul, smul_eq_mul, mul_one]
    have h2 : e ⊗ₜ[liftA1.RigRing] diffA1.rigD r =
        (1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((e * derivRig r) • dtR) := by
      rw [rigD_eq_derivRig_smul, show e = e • (1 : liftA1.RigRing) from (mul_one e).symm,
        TensorProduct.smul_tmul, smul_smul]
      congr 2; rw [smul_eq_mul, mul_one]
    rw [h1, h2, ← TensorProduct.tmul_add, ← add_smul, derivRig_leibniz]
    congr 2; ring
  integrable θ₁ θ₂ θ₁₂ hbr e := by
    have hcov : ∀ (θ : liftA1.RigOmega →ₗ[liftA1.RigRing] liftA1.RigRing) (u : liftA1.RigRing),
        covDeriv dworkConn θ u = θ dtR * (derivRig u + 2 * u) := fun θ u => by
      change (TensorProduct.rid liftA1.RigRing liftA1.RigRing)
        ((1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] θ ((derivRig u + 2 * u) • dtR)) = _
      rw [TensorProduct.rid_tmul, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    have hθd : ∀ (θ : liftA1.RigOmega →ₗ[liftA1.RigRing] liftA1.RigRing) (r : liftA1.RigRing),
        θ (diffA1.rigD r) = θ dtR * derivRig r := fun θ r => by
      rw [rigD_eq_derivRig_smul, map_smul, smul_eq_mul, mul_comm]
    have hc12 : θ₁₂ dtR = θ₁ dtR * derivRig (θ₂ dtR) - θ₂ dtR * derivRig (θ₁ dtR) := by
      have hx := hbr xRig
      simp only [hθd, derivRig_xRig, mul_one] at hx
      exact hx
    simp only [hcov, map_add, derivRig_leibniz, hc12]
    ring
  frob := dworkFrob
  frob_smul := dworkFrob_smul
  frob_bijective := by
    let inv : liftA1.RigRing → ScalarTwist diffA1.rigFrob liftA1.RigRing ⊗[liftA1.RigRing] liftA1.RigRing :=
      fun r => ⟨r * giRig⟩ ⊗ₜ[liftA1.RigRing] 1
    have hinv_add : ∀ a b, inv (a + b) = inv a + inv b := fun a b => by
      simp only [inv, add_mul, ← TensorProduct.add_tmul]; rfl
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z => ?_, fun r => ?_⟩
    · refine TensorProduct.induction_on z
        (by simp only [map_zero, inv, zero_mul]; exact @TensorProduct.zero_tmul liftA1.RigRing _ (ScalarTwist diffA1.rigFrob liftA1.RigRing) liftA1.RigRing _ _ _ _ (1 : liftA1.RigRing))
        (fun s e => ?_)
        (fun u v hu hv => by rw [map_add, hinv_add, hu, hv])
      change (⟨(s.of * (diffA1.rigFrob e * gRig)) * giRig⟩ :
          ScalarTwist diffA1.rigFrob liftA1.RigRing) ⊗ₜ[liftA1.RigRing] 1 = _
      have hcancel : s.of * (diffA1.rigFrob e * gRig) * giRig = diffA1.rigFrob e * s.of := by
        calc s.of * (diffA1.rigFrob e * gRig) * giRig
            = diffA1.rigFrob e * s.of * (gRig * giRig) := by ring
          _ = diffA1.rigFrob e * s.of := by rw [gRig_mul_giRig, mul_one]
      rw [hcancel]
      have hsm : (⟨diffA1.rigFrob e * s.of⟩ : ScalarTwist diffA1.rigFrob liftA1.RigRing) =
          e • s := rfl
      rw [hsm, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    · change (r * giRig) * (diffA1.rigFrob 1 * gRig) = r
      rw [map_one, one_mul, mul_assoc, mul_comm giRig gRig, gRig_mul_giRig, mul_one]
  frob_horizontal frobT hfrobT e := by
    change dworkConn (dworkFrob e) =
      frobT ((1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((derivRig e + 2 * e) • dtR))
    rw [hfrobT 1 ((derivRig e + 2 * e) • dtR)]
    have hf1 : dworkFrob 1 = gRig := by change diffA1.rigFrob 1 * gRig = gRig; rw [map_one, one_mul]
    have hdp : diffA1.rigDPhi ((derivRig e + 2 * e) • dtR) =
        derivRig (diffA1.rigFrob e) • dtR +
          (2 * diffA1.rigFrob e) • ((2 * xRig) • dtR) := by
      rw [add_smul, map_add, ← rigD_eq_derivRig_smul e, rigDPhi_d e,
        rigD_eq_derivRig_smul (diffA1.rigFrob e), rigDPhi_smul, rigDPhi_dtR, map_mul, map_ofNat]
    rw [hf1, hdp]
    have hsm : gRig ⊗ₜ[liftA1.RigRing]
        (derivRig (diffA1.rigFrob e) • dtR +
          (2 * diffA1.rigFrob e) • ((2 * xRig) • dtR)) =
        (1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing]
          ((gRig * derivRig (diffA1.rigFrob e) +
            diffA1.rigFrob e * (4 * xRig * gRig)) • dtR) := by
      have hg : gRig = gRig • (1 : liftA1.RigRing) := (mul_one gRig).symm
      have hsub : gRig • (derivRig (diffA1.rigFrob e) • dtR +
          (2 * diffA1.rigFrob e) • ((2 * xRig) • dtR)) =
          (gRig * derivRig (diffA1.rigFrob e) + diffA1.rigFrob e * (4 * xRig * gRig)) • dtR := by
        rw [smul_add, smul_smul, smul_smul, smul_smul, ← add_smul]
        exact congrArg (· • dtR) (by ring)
      conv_lhs => rw [hg]
      rw [TensorProduct.smul_tmul, hsub]
    rw [hsm]
    change (1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing]
      ((derivRig (diffA1.rigFrob e * gRig) + 2 * (diffA1.rigFrob e * gRig)) • dtR) = _
    congr 2
    rw [derivRig_leibniz]
    have hode := gRig_ode
    calc diffA1.rigFrob e * derivRig gRig + gRig * derivRig (diffA1.rigFrob e) +
          2 * (diffA1.rigFrob e * gRig)
        = gRig * derivRig (diffA1.rigFrob e) +
          diffA1.rigFrob e * (derivRig gRig + 2 * gRig) := by ring
      _ = gRig * derivRig (diffA1.rigFrob e) +
          diffA1.rigFrob e * (4 * xRig * gRig) := by rw [hode]


/-! ### Tate power-series coefficient functionals `coeffRig m : liftA1.RigRing →+ ℚ₂` -/

private lemma exists_coeffForm (m : ℕ) (x : liftA1.FormalRing) :
    ∃ z : ℤ_[2], ∀ (n : ℕ) (P : Polynomial W2),
      AdicCompletion.eval liftA1.pIdeal liftA1.A n x = Submodule.Quotient.mk P →
      (2 : ℤ_[2]) ^ n ∣ z - w2Equiv (P.coeff m) := by
  have hrep : ∀ n : ℕ, ∃ P : Polynomial W2,
      AdicCompletion.eval liftA1.pIdeal liftA1.A n x = Submodule.Quotient.mk P :=
    fun n => ⟨Classical.choose (Submodule.Quotient.mk_surjective _ (x.val n)),
      (Classical.choose_spec (Submodule.Quotient.mk_surjective _ (x.val n))).symm⟩
  choose P hP using hrep
  have hcompat : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → (n : ℕ) → (Q : Polynomial W2) →
      AdicCompletion.eval liftA1.pIdeal liftA1.A n₁ x = Submodule.Quotient.mk Q →
      (2 : ℤ_[2]) ^ n₁ ∣ w2Equiv ((P n₂).coeff m) - w2Equiv (Q.coeff m) := by
    intro n₁ n₂ hle _ Q hQ
    have htr := x.property hle
    have hP2 : x.val n₂ = Submodule.Quotient.mk (P n₂) := hP n₂
    rw [hP2] at htr
    have heq : Submodule.Quotient.mk (p := liftA1.pIdeal ^ n₁ • ⊤) (P n₂) =
        Submodule.Quotient.mk Q := htr.trans hQ
    rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, mem_pIdeal_pow_iff] at heq
    rcases heq m with ⟨c, hc⟩
    refine ⟨w2Equiv c, ?_⟩
    rw [← map_sub, ← Polynomial.coeff_sub, hc, map_mul, map_pow, map_ofNat]
  let seq : ℕ → ℤ_[2] := fun n => w2Equiv ((P n).coeff m)
  have hnorm : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → ‖seq n₂ - seq n₁‖ ≤ (2 : ℝ)⁻¹ ^ n₁ := by
    intro n₁ n₂ hle
    rcases hcompat hle n₁ (P n₁) (hP n₁) with ⟨c, hc⟩
    change ‖w2Equiv ((P n₂).coeff m) - w2Equiv ((P n₁).coeff m)‖ ≤ _
    rw [hc, norm_mul, norm_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
    simpa only [Nat.cast_ofNat, mul_one] using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖seq a - seq b‖ ≤ (2 : ℝ)⁻¹ ^ N := by
      rcases le_total a b with hab | hba
      · rw [norm_sub_rev]
        exact (hnorm hab).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) ha)
      · exact (hnorm hba).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hb)
    exact lt_of_le_of_lt hle hN
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, fun n Q hQ => ?_⟩
  have hle : ‖z - w2Equiv (Q.coeff m)‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    refine le_of_tendsto (hz.sub_const (w2Equiv (Q.coeff m))).norm ?_
    rw [Filter.eventually_atTop]
    refine ⟨n, fun N hN => ?_⟩
    rcases hcompat hN n Q hQ with ⟨c, hc⟩
    change ‖w2Equiv ((P N).coeff m) - w2Equiv (Q.coeff m)‖ ≤ _
    rw [hc, norm_mul, norm_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
    simpa only [Nat.cast_ofNat, mul_one] using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
  have hle' : ‖z - w2Equiv (Q.coeff m)‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
    simpa [zpow_neg, zpow_natCast, inv_pow] using hle
  have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (z - w2Equiv (Q.coeff m)) n).mp hle'
  rw [Ideal.mem_span_singleton, Nat.cast_ofNat] at hmem
  exact hmem

private lemma z2_eq_of_forall_pow_dvd {z₁ z₂ : ℤ_[2]}
    (h : ∀ n : ℕ, (2 : ℤ_[2]) ^ n ∣ z₁ - z₂) : z₁ = z₂ := by
  by_contra hne
  have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
  rcases h n with ⟨c, hc⟩
  have hle : ‖z₁ - z₂‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    rw [hc, norm_mul, norm_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
    simpa only [Nat.cast_ofNat, mul_one] using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
  linarith

private noncomputable def coeffForm (m : ℕ) : liftA1.FormalRing →+ ℤ_[2] where
  toFun x := Classical.choose (exists_coeffForm m x)
  map_zero' := z2_eq_of_forall_pow_dvd fun n => by
    have h := Classical.choose_spec (exists_coeffForm m 0) n 0 rfl
    simpa using h
  map_add' x y := z2_eq_of_forall_pow_dvd fun n => by
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    obtain ⟨Q, hQ⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
    have hxy : AdicCompletion.eval liftA1.pIdeal liftA1.A n (x + y) =
        Submodule.Quotient.mk (P + Q) := by
      change x.val n + y.val n = _; rw [← hP, ← hQ]; rfl
    have h1 := Classical.choose_spec (exists_coeffForm m (x + y)) n (P + Q) hxy
    have h2 := Classical.choose_spec (exists_coeffForm m x) n P hP.symm
    have h3 := Classical.choose_spec (exists_coeffForm m y) n Q hQ.symm
    rw [Polynomial.coeff_add, map_add] at h1
    have hdiff : Classical.choose (exists_coeffForm m (x + y)) -
        (Classical.choose (exists_coeffForm m x) + Classical.choose (exists_coeffForm m y)) =
        (Classical.choose (exists_coeffForm m (x + y)) - (w2Equiv (P.coeff m) + w2Equiv (Q.coeff m))) -
          ((Classical.choose (exists_coeffForm m x) - w2Equiv (P.coeff m)) +
            (Classical.choose (exists_coeffForm m y) - w2Equiv (Q.coeff m))) := by ring
    rw [hdiff]
    exact dvd_sub h1 (dvd_add h2 h3)

private lemma coeffForm_spec (m n : ℕ) (x : liftA1.FormalRing) (P : Polynomial W2)
    (hP : AdicCompletion.eval liftA1.pIdeal liftA1.A n x = Submodule.Quotient.mk P) :
    (2 : ℤ_[2]) ^ n ∣ coeffForm m x - w2Equiv (P.coeff m) :=
  Classical.choose_spec (exists_coeffForm m x) n P hP

private lemma coeffForm_one_zero : coeffForm 0 1 = 1 :=
  z2_eq_of_forall_pow_dvd fun n => by
    simpa using coeffForm_spec 0 n 1 1 rfl

private lemma coeffForm_decay (x : liftA1.FormalRing) (n : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, (2 : ℤ_[2]) ^ n ∣ coeffForm m x := by
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  refine ⟨P.natDegree + 1, fun m hm => ?_⟩
  have h := coeffForm_spec m n x P hP.symm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, sub_zero] at h
  exact h

private lemma eq_zero_of_coeffForm (x : liftA1.FormalRing) (h : ∀ m, coeffForm m x = 0) :
    x = 0 := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  change x.val n = 0
  rw [← hP, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top, mem_pIdeal_pow_iff]
  intro m
  have hm := coeffForm_spec m n x P hP.symm
  rw [h m, zero_sub, dvd_neg] at hm
  rcases hm with ⟨c, hc⟩
  exact ⟨w2Equiv.symm c, w2Equiv.injective (by
    rw [hc, map_mul, map_pow, map_ofNat, RingEquiv.apply_symm_apply])⟩

private lemma coeffForm_derivForm (m : ℕ) (x : liftA1.FormalRing) :
    coeffForm m (derivForm x) = (m + 1 : ℤ_[2]) * coeffForm (m + 1) x :=
  z2_eq_of_forall_pow_dvd fun n => by
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have h1 := coeffForm_spec m n (derivForm x) (Polynomial.derivative P)
      (derivForm_eval n x P hP.symm)
    have h2 := coeffForm_spec (m + 1) n x P hP.symm
    rw [Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one, mul_comm] at h1
    have hdiff : coeffForm m (derivForm x) - ((m : ℤ_[2]) + 1) * coeffForm (m + 1) x =
        (coeffForm m (derivForm x) - ((m : ℤ_[2]) + 1) * w2Equiv (P.coeff (m + 1))) -
          ((m : ℤ_[2]) + 1) * (coeffForm (m + 1) x - w2Equiv (P.coeff (m + 1))) := by ring
    rw [hdiff]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)

private lemma coeffForm_powers_mul (m : ℕ) (s : Submonoid.powers (2 : liftA1.FormalRing))
    (x : liftA1.FormalRing) :
    ((coeffForm m (s.1 * x) : ℤ_[2]) : ℚ_[2]) =
      (2 : ℚ_[2]) ^ (Classical.choose s.2) * (coeffForm m x : ℚ_[2]) := by
  set k := Classical.choose s.2
  have hk : (2 : liftA1.FormalRing) ^ k = s.1 := Classical.choose_spec s.2
  have h1 : coeffForm m (s.1 * x) = (2 : ℤ_[2]) ^ k * coeffForm m x := by
    rw [← hk, show (2 : liftA1.FormalRing) ^ k = ((2 ^ k : ℕ) : liftA1.FormalRing) by push_cast; rfl,
      ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]; push_cast; rfl
  rw [h1, PadicInt.coe_mul, PadicInt.coe_pow]; rfl

private lemma coeffForm_two_pow (j : ℕ) :
    coeffForm 0 ((2 : liftA1.FormalRing) ^ j) = (2 : ℤ_[2]) ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact coeffForm_one_zero
  | succ j ih =>
    rw [pow_succ', pow_succ', two_mul, map_add, ih, two_mul]

private noncomputable def locTwoToQ2Fun {R : Type} [CommRing R]
    (cf : R →+ ℤ_[2])
    (hcf : ∀ (s : Submonoid.powers (2 : R)) (x : R),
      (cf (s.1 * x) : ℚ_[2]) = (2 : ℚ_[2]) ^ (Classical.choose s.2) * (cf x : ℚ_[2]))
    (r : Localization (Submonoid.powers ((2 : ℕ) : R))) : ℚ_[2] :=
  Localization.liftOn r
    (fun x s => (cf x : ℚ_[2]) / (2 : ℚ_[2]) ^ (Classical.choose s.2))
    fun {a c b d} h => by
      rcases Localization.r_iff_exists.mp h with ⟨u, hu⟩
      have hc := congrArg (fun t => (cf t : ℚ_[2])) hu
      have hcf' : ∀ (s : Submonoid.powers ((2 : ℕ) : R)) (x : R),
          (cf (s.1 * x) : ℚ_[2]) = (2 : ℚ_[2]) ^ (Classical.choose s.2) * (cf x : ℚ_[2]) :=
        fun s x => hcf ⟨s.1, by simp⟩ x
      rw [hcf' u, hcf' d, hcf' u, hcf' b] at hc
      have hu0 : (2 : ℚ_[2]) ^ (Classical.choose u.2) ≠ 0 :=
        pow_ne_zero _ (by norm_num : (2 : ℚ_[2]) ≠ 0)
      have hb0 : (2 : ℚ_[2]) ^ (Classical.choose b.2) ≠ 0 :=
        pow_ne_zero _ (by norm_num : (2 : ℚ_[2]) ≠ 0)
      have hd0 : (2 : ℚ_[2]) ^ (Classical.choose d.2) ≠ 0 :=
        pow_ne_zero _ (by norm_num : (2 : ℚ_[2]) ≠ 0)
      have hc' := mul_left_cancel₀ hu0 hc
      rw [div_eq_div_iff hb0 hd0]; linear_combination hc'

private noncomputable def locTwoToQ2 {R : Type} [CommRing R]
    (cf : R →+ ℤ_[2])
    (hcf : ∀ (s : Submonoid.powers (2 : R)) (x : R),
      (cf (s.1 * x) : ℚ_[2]) = (2 : ℚ_[2]) ^ (Classical.choose s.2) * (cf x : ℚ_[2]))
    (cf0 : R →+ ℤ_[2])
    (hpow : ∀ j : ℕ, cf0 ((2 : R) ^ j) = (2 : ℤ_[2]) ^ j) :
    Localization (Submonoid.powers ((2 : ℕ) : R)) →+ ℚ_[2] where
  toFun := locTwoToQ2Fun cf hcf
  map_zero' := by
    rw [show (0 : Localization (Submonoid.powers ((2 : ℕ) : R))) = Localization.mk 0 1 by
      rw [Localization.mk_one_eq_algebraMap, map_zero]]
    change (cf 0 : ℚ_[2]) / _ = 0
    rw [map_zero, PadicInt.coe_zero, zero_div]
  map_add' r₁ r₂ := by
    refine Localization.induction_on r₁ fun ⟨a, b⟩ =>
      Localization.induction_on r₂ fun ⟨c, d⟩ => ?_
    rw [Localization.add_mk]
    change (cf (b.1 * c + d.1 * a) : ℚ_[2]) / (2 : ℚ_[2]) ^ (Classical.choose (b * d).2) =
      (cf a : ℚ_[2]) / (2 : ℚ_[2]) ^ (Classical.choose b.2) +
        (cf c : ℚ_[2]) / (2 : ℚ_[2]) ^ (Classical.choose d.2)
    have hbc : (cf (b.1 * c) : ℚ_[2]) = (2 : ℚ_[2]) ^ (Classical.choose b.2) * (cf c : ℚ_[2]) :=
      hcf ⟨b.1, by simp⟩ c
    have hda : (cf (d.1 * a) : ℚ_[2]) = (2 : ℚ_[2]) ^ (Classical.choose d.2) * (cf a : ℚ_[2]) :=
      hcf ⟨d.1, by simp⟩ a
    rw [map_add, PadicInt.coe_add, hbc, hda]
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
    set jb := Classical.choose b.2
    set jd := Classical.choose d.2
    set jbd := Classical.choose (b * d).2
    have hmul : (2 : R) ^ jbd = (2 : R) ^ (jb + jd) := by
      have h1 : ((2 : ℕ) : R) ^ jbd = (b * d).1 := Classical.choose_spec (b * d).2
      have h2 : ((2 : ℕ) : R) ^ jb = b.1 := Classical.choose_spec b.2
      have h3 : ((2 : ℕ) : R) ^ jd = d.1 := Classical.choose_spec d.2
      simp only [Nat.cast_ofNat] at h1 h2 h3
      rw [h1, pow_add, h2, h3]; rfl
    have hpeq : (2 : ℚ_[2]) ^ jbd = (2 : ℚ_[2]) ^ jb * (2 : ℚ_[2]) ^ jd := by
      have h0 := congrArg (fun t => (cf0 t : ℚ_[2])) hmul
      rw [hpow, hpow, pow_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow,
        PadicInt.coe_pow] at h0
      simpa only [h2c] using h0
    have hb0 : (2 : ℚ_[2]) ^ jb ≠ 0 := pow_ne_zero _ (by norm_num : (2 : ℚ_[2]) ≠ 0)
    have hd0 : (2 : ℚ_[2]) ^ jd ≠ 0 := pow_ne_zero _ (by norm_num : (2 : ℚ_[2]) ≠ 0)
    rw [hpeq, div_add_div _ _ hb0 hd0]
    congr 1; ring

private noncomputable def coeffRig (m : ℕ) : liftA1.RigRing →+ ℚ_[2] :=
  locTwoToQ2 (coeffForm m) (coeffForm_powers_mul m) (coeffForm 0) coeffForm_two_pow

private lemma coeffRig_one_zero : coeffRig 0 1 = 1 := by
  rw [show (1 : liftA1.RigRing) = Localization.mk 1 1 by
    rw [Localization.mk_one_eq_algebraMap, map_one]]
  change (coeffForm 0 1 : ℚ_[2]) / (2 : ℚ_[2]) ^ (Classical.choose (1 : Submonoid.powers (2 : liftA1.FormalRing)).2) = 1
  have hk : Classical.choose (1 : Submonoid.powers (2 : liftA1.FormalRing)).2 = 0 := by
    have h := congrArg (coeffForm 0)
      (Classical.choose_spec (1 : Submonoid.powers (2 : liftA1.FormalRing)).2)
    simp only [Submonoid.coe_one, coeffForm_two_pow, coeffForm_one_zero] at h
    by_contra hne
    rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨j, hj⟩
    rw [hj, pow_succ'] at h
    exact not_isUnit_two_z2 (IsUnit.of_mul_eq_one _ h)
  rw [hk, pow_zero, div_one, coeffForm_one_zero, PadicInt.coe_one]

private lemma nontrivial_rigRing : Nontrivial liftA1.RigRing :=
  ⟨⟨1, 0, fun h => by
    have := congrArg (coeffRig 0) h
    rw [coeffRig_one_zero, map_zero] at this
    exact one_ne_zero this⟩⟩

private lemma eq_zero_of_coeffRig (r : liftA1.RigRing) (h : ∀ m, coeffRig m r = 0) : r = 0 := by
  obtain ⟨x, s, rfl⟩ : ∃ x s, Localization.mk x s = r :=
    Localization.induction_on r fun ⟨x, s⟩ => ⟨x, s, rfl⟩
  have hx : x = 0 := eq_zero_of_coeffForm x fun m => by
    have hm : (coeffForm m x : ℚ_[2]) / (2 : ℚ_[2]) ^ (Classical.choose s.2) = 0 := h m
    have h2 : (2 : ℚ_[2]) ^ (Classical.choose s.2) ≠ 0 :=
      pow_ne_zero _ (by norm_num : (2 : ℚ_[2]) ≠ 0)
    have h0 : (coeffForm m x : ℚ_[2]) = 0 := (div_eq_zero_iff.mp hm).resolve_right h2
    exact Subtype.val_injective h0
  rw [hx, Localization.mk_zero]

private lemma coeffRig_derivRig (m : ℕ) (r : liftA1.RigRing) :
    coeffRig m (derivRig r) = (m + 1 : ℚ_[2]) * coeffRig (m + 1) r :=
  Localization.induction_on r fun ⟨x, s⟩ => by
    rw [derivRig_mk]
    change (coeffForm m (derivForm x) : ℚ_[2]) / _ =
      (m + 1 : ℚ_[2]) * ((coeffForm (m + 1) x : ℚ_[2]) / _)
    rw [coeffForm_derivForm, PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_natCast, PadicInt.coe_one, mul_div_assoc]

/-- No nonzero element `h ∈ ℚ₂⟨t⟩` satisfies `h' + 2 h = 0`, because `exp(-2t)` diverges on the
closed unit disc (`v₂((-2)^{2^r} / (2^r)!) = 1 ↛ +∞`). -/
private lemma rig_exp_neg_two_eq_zero {h : liftA1.RigRing} (hode : derivRig h + 2 * h = 0) :
    h = 0 := by
  apply eq_zero_of_coeffRig h
  have hrec : ∀ m : ℕ, (m.factorial : ℚ_[2]) * coeffRig m h = (-2 : ℚ_[2]) ^ m * coeffRig 0 h := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := congrArg (coeffRig m) hode
      have h2 : coeffRig m (2 * h) = 2 * coeffRig m h := by
        rw [two_mul, map_add, two_mul]
      rw [map_add, map_zero, coeffRig_derivRig, h2] at hm
      have hstep : ((m : ℚ_[2]) + 1) * coeffRig (m + 1) h = (-2 : ℚ_[2]) * coeffRig m h := by
        linear_combination hm
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc ((m : ℚ_[2]) + 1) * (m.factorial : ℚ_[2]) * coeffRig (m + 1) h
          = (m.factorial : ℚ_[2]) * (((m : ℚ_[2]) + 1) * coeffRig (m + 1) h) := by ring
        _ = (-2 : ℚ_[2]) * ((m.factorial : ℚ_[2]) * coeffRig m h) := by rw [hstep]; ring
        _ = (-2 : ℚ_[2]) ^ (m + 1) * coeffRig 0 h := by rw [ih, pow_succ']; ring
  have ha0 : coeffRig 0 h = 0 := by
    by_contra hne
    obtain ⟨x, s, rfl⟩ : ∃ x s, Localization.mk x s = h :=
      Localization.induction_on h fun ⟨x, s⟩ => ⟨x, s, rfl⟩
    set k := Classical.choose s.2
    obtain ⟨z₀, k₀, hz₀⟩ := q2_eq_z2_div_pow (coeffRig 0 (Localization.mk x s))
    have hz₀_ne : z₀ ≠ 0 := by
      rintro rfl; simp at hz₀; exact hne hz₀
    obtain ⟨e₀, u₀, hu₀, rfl⟩ := z2_factor hz₀_ne
    let n : ℕ := e₀ + k + 2
    obtain ⟨M, hM⟩ := coeffForm_decay x n
    have hpowM : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
    set m := 2 ^ M
    rcases hM m hpowM with ⟨z, hz⟩
    rcases DworkArith.factorial_factor m with ⟨v, hv, hfm⟩
    have hft : DworkArith.factTwo m + 1 = m := DworkArith.factTwo_two_pow M
    have ham : coeffRig m (Localization.mk x s) =
        (2 : ℚ_[2]) ^ n * (z : ℚ_[2]) / (2 : ℚ_[2]) ^ k := by
      change (coeffForm m x : ℚ_[2]) / (2 : ℚ_[2]) ^ k = _
      rw [hz]; push_cast; rfl
    have heq := hrec m
    rw [ham, hz₀, hfm] at heq
    have h2k : (2 : ℚ_[2]) ^ k ≠ 0 := pow_ne_zero k (by norm_num : (2 : ℚ_[2]) ≠ 0)
    have h2k0 : (2 : ℚ_[2]) ^ k₀ ≠ 0 := pow_ne_zero k₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)
    have hneg : (-2 : ℚ_[2]) ^ m = (-1 : ℚ_[2]) ^ m * (2 : ℚ_[2]) ^ m := by
      rw [← mul_pow]; norm_num
    have hzq : (((2 : ℤ_[2]) ^ (DworkArith.factTwo m + n + k₀) * ((v : ℤ_[2]) * z) : ℤ_[2]) : ℚ_[2]) =
        (((2 : ℤ_[2]) ^ (m + e₀ + k) * ((-1 : ℤ_[2]) ^ m * u₀) : ℤ_[2]) : ℚ_[2]) := by
      push_cast at heq ⊢
      rw [hneg] at heq
      rw [pow_add, pow_add, pow_add, pow_add]
      field_simp at heq
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
      simp only [h2c] at heq ⊢
      linear_combination heq
    have hz2 : (2 : ℤ_[2]) ^ (DworkArith.factTwo m + n + k₀) * ((v : ℤ_[2]) * z) =
        (2 : ℤ_[2]) ^ (m + e₀ + k) * ((-1 : ℤ_[2]) ^ m * u₀) :=
      Subtype.val_injective hzq
    have hexp : DworkArith.factTwo m + n + k₀ = (m + e₀ + k) + (k₀ + 1) := by omega
    rw [hexp, pow_add, mul_assoc] at hz2
    have hcancel := mul_left_cancel₀ (pow_ne_zero (m + e₀ + k) (by norm_num : (2 : ℤ_[2]) ≠ 0)) hz2
    have hdvd2 : (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) ^ m * u₀ :=
      ⟨(2 : ℤ_[2]) ^ k₀ * ((v : ℤ_[2]) * z), by rw [← hcancel, pow_succ]; ring⟩
    have hu_prod : IsUnit ((-1 : ℤ_[2]) ^ m * u₀) :=
      ((isUnit_one.neg).pow m).mul hu₀
    exact not_isUnit_two_z2 (isUnit_of_dvd_unit hdvd2 hu_prod)
  intro m
  have hm := hrec m
  rw [ha0, mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-! ### Every algebraic rank-`1` `F`-connection on `𝔸¹_{ℚ₂}` has trivial connection -/

private lemma exists_algOmegaToPoly :
    ∃ g : liftA1.AlgOmega →+ Polynomial ℚ_[2],
      (∀ (r : liftA1.AlgRing) (ω : liftA1.AlgOmega), g (r • ω) = algRingEquiv r * g ω) ∧
      (∀ r : liftA1.AlgRing, g (liftA1.algD r) = Polynomial.derivative (algRingEquiv r)) :=
  liftDerHelper (B := W2) (S := liftA1.AlgRing) (R := Polynomial ℚ_[2])
    (M := Polynomial ℚ_[2]) algRingEquiv.toRingHom
    (Polynomial.derivative.toAddMonoidHom.comp algRingEquiv.toRingHom.toAddMonoidHom)
    (fun w => by
      change Polynomial.derivative
        (algRingEquiv (algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2))
          (Polynomial.C w))) = 0
      rw [algRingEquiv_algebraMap]
      simp [polyW2ToQ2])
    (fun r s => by
      change Polynomial.derivative (algRingEquiv (r * s)) =
        algRingEquiv r * Polynomial.derivative (algRingEquiv s) +
          algRingEquiv s * Polynomial.derivative (algRingEquiv r)
      rw [map_mul, Polynomial.derivative_mul]; ring)

private noncomputable def algOmegaToPoly : liftA1.AlgOmega →+ Polynomial ℚ_[2] :=
  Classical.choose exists_algOmegaToPoly

private lemma algOmegaToPoly_smul (r : liftA1.AlgRing) (ω : liftA1.AlgOmega) :
    algOmegaToPoly (r • ω) = algRingEquiv r * algOmegaToPoly ω :=
  (Classical.choose_spec exists_algOmegaToPoly).1 r ω

private lemma algOmegaToPoly_d (r : liftA1.AlgRing) :
    algOmegaToPoly (liftA1.algD r) = Polynomial.derivative (algRingEquiv r) :=
  (Classical.choose_spec exists_algOmegaToPoly).2 r

private noncomputable def dtAlg : liftA1.AlgOmega :=
  liftA1.algD (algebraMap liftA1.A liftA1.AlgRing Polynomial.X)

private lemma algRingEquiv_X :
    algRingEquiv (algebraMap liftA1.A liftA1.AlgRing Polynomial.X) = Polynomial.X := by
  change algRingEquiv (algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2))
    Polynomial.X) = Polynomial.X
  rw [algRingEquiv_algebraMap]; simp [polyW2ToQ2]

private lemma algRingEquiv_frob (r : liftA1.AlgRing) :
    algRingEquiv (liftA1.algFrob r) = (algRingEquiv r).comp (Polynomial.X ^ 2) := by
  refine Localization.induction_on r fun ⟨P, s⟩ => ?_
  rcases s.2 with ⟨n, hsn⟩
  have hP : ∀ Q : Polynomial W2,
      algRingEquiv (liftA1.algFrob (algebraMap liftA1.A liftA1.AlgRing Q)) =
        (algRingEquiv (algebraMap liftA1.A liftA1.AlgRing Q)).comp (Polynomial.X ^ 2) := by
    intro Q
    rw [SmoothAffineFrobeniusLift.algFrob, IsLocalization.Away.lift_eq, RingHom.comp_apply]
    change algRingEquiv (algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2))
        (frobPoly Q)) =
      (algRingEquiv (algebraMap (Polynomial W2) (Localization.Away (2 : Polynomial W2)) Q)).comp _
    rw [algRingEquiv_algebraMap, algRingEquiv_algebraMap]
    clear r P s n hsn
    induction Q using Polynomial.induction_on' with
    | add f g hf hg => simp [map_add, Polynomial.add_comp, hf, hg]
    | monomial m w =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [frobPoly, polyW2ToQ2, ← pow_mul]
  have hspec : algebraMap liftA1.A liftA1.AlgRing ((2 : Polynomial W2) ^ n) *
      Localization.mk P s = algebraMap liftA1.A liftA1.AlgRing P := by
    have hsn' : ((2 : Polynomial W2) ^ n) = s.1 := by simpa using hsn
    rw [hsn', Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' _ P s
  have h2 : algRingEquiv (algebraMap liftA1.A liftA1.AlgRing ((2 : Polynomial W2) ^ n)) =
      (2 : Polynomial ℚ_[2]) ^ n := by
    rw [map_pow, map_ofNat, map_pow, map_ofNat]
  have h2ne : (2 : Polynomial ℚ_[2]) ^ n ≠ 0 :=
    pow_ne_zero n (by intro hc; have := congrArg (fun R => R.coeff 0) hc; norm_num at this)
  apply mul_left_cancel₀ h2ne
  have hlhs : (2 : Polynomial ℚ_[2]) ^ n *
      algRingEquiv (liftA1.algFrob (Localization.mk P s)) =
      algRingEquiv (liftA1.algFrob (algebraMap liftA1.A liftA1.AlgRing P)) := by
    rw [← hspec, map_mul, map_mul,
      show liftA1.algFrob (algebraMap liftA1.A liftA1.AlgRing ((2 : Polynomial W2) ^ n)) =
        (2 : liftA1.AlgRing) ^ n by rw [map_pow, map_ofNat, map_pow, map_ofNat],
      map_pow, map_ofNat]
  have hrhs : (2 : Polynomial ℚ_[2]) ^ n *
      (algRingEquiv (Localization.mk P s)).comp (Polynomial.X ^ 2) =
      (algRingEquiv (algebraMap liftA1.A liftA1.AlgRing P)).comp (Polynomial.X ^ 2) := by
    rw [← hspec, map_mul, h2, Polynomial.mul_comp,
      show ((2 : Polynomial ℚ_[2]) ^ n).comp (Polynomial.X ^ 2) = (2 : Polynomial ℚ_[2]) ^ n by
        rw [Polynomial.pow_comp, show (2 : Polynomial ℚ_[2]) = Polynomial.C 2 from rfl,
          Polynomial.C_comp]]
  rw [hlhs, hrhs, hP P]

private lemma algOmega_eq_smul_dtAlg (ω : liftA1.AlgOmega) :
    ω = algRingEquiv.symm (algOmegaToPoly ω) • dtAlg := by
  have hd : ∀ r : liftA1.AlgRing,
      liftA1.algD r = algRingEquiv.symm (Polynomial.derivative (algRingEquiv r)) • dtAlg := by
    intro r
    set Q := algRingEquiv r
    have hr : r = algRingEquiv.symm Q := (algRingEquiv.symm_apply_apply r).symm
    rw [hr]
    induction Q using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, map_add, map_add, map_add, add_smul, hf, hg]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow, map_mul,
        map_pow, ← algRingEquiv_X, RingEquiv.symm_apply_apply]
      have hC : liftA1.algD (algRingEquiv.symm (Polynomial.C c)) = 0 := by
        obtain ⟨z, k, rfl⟩ := q2_eq_z2_div_pow c
        have hspec : (2 : liftA1.AlgRing) ^ k *
            algRingEquiv.symm (Polynomial.C ((z : ℚ_[2]) / (2 : ℚ_[2]) ^ k)) =
            algebraMap W2 liftA1.AlgRing (w2Equiv.symm z) := by
          apply algRingEquiv.injective
          rw [map_mul, map_pow, map_ofNat, RingEquiv.apply_symm_apply]
          change _ = algRingEquiv (algebraMap (Polynomial W2) _ (Polynomial.C (w2Equiv.symm z)))
          rw [algRingEquiv_algebraMap]
          simp only [polyW2ToQ2, Polynomial.coe_mapRingHom, Polynomial.map_C, w2ToQ2,
            RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
            RingEquiv.apply_symm_apply, show (2 : Polynomial ℚ_[2]) ^ k =
              Polynomial.C ((2 : ℚ_[2]) ^ k) by rw [map_pow, map_ofNat], ← Polynomial.C_mul]
          congr 1; exact mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (2 : ℚ_[2]) ≠ 0))
        have hd0 : liftA1.algD ((2 : liftA1.AlgRing) ^ k *
            algRingEquiv.symm (Polynomial.C ((z : ℚ_[2]) / (2 : ℚ_[2]) ^ k))) = 0 := by
          rw [hspec]; exact (KaehlerDifferential.D W2 liftA1.AlgRing).map_algebraMap _
        have hleib : liftA1.algD ((2 : liftA1.AlgRing) ^ k *
            algRingEquiv.symm (Polynomial.C ((z : ℚ_[2]) / (2 : ℚ_[2]) ^ k))) =
            ((2 : liftA1.AlgRing) ^ k) •
              liftA1.algD (algRingEquiv.symm (Polynomial.C ((z : ℚ_[2]) / (2 : ℚ_[2]) ^ k))) := by
          rw [show (2 : liftA1.AlgRing) ^ k = ((2 ^ k : ℕ) : liftA1.AlgRing) by push_cast; rfl,
            ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul liftA1.AlgRing]
        rw [hleib] at hd0
        have hu : IsUnit ((2 : liftA1.AlgRing) ^ k) := by
          have h2 : IsUnit (algebraMap liftA1.A liftA1.AlgRing ((2 : ℕ) : liftA1.A)) :=
            IsLocalization.Away.algebraMap_isUnit (S := liftA1.AlgRing) ((2 : ℕ) : liftA1.A)
          rw [map_natCast] at h2
          exact h2.pow k
        exact (hu.smul_eq_zero).mp hd0
      change (KaehlerDifferential.D W2 liftA1.AlgRing) _ = _
      rw [Derivation.leibniz, show (KaehlerDifferential.D W2 liftA1.AlgRing)
        (algRingEquiv.symm (Polynomial.C c)) = 0 from hC, smul_zero, add_zero]
      rcases m with _ | k
      · simp
      · rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul liftA1.AlgRing, smul_smul, smul_smul]
        change _ = _ • dtAlg
        congr 1
        apply algRingEquiv.injective
        rw [map_mul, map_mul, map_natCast, map_pow, algRingEquiv_X, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]
        simp only [Nat.add_sub_cancel, map_mul, map_natCast]
  let f : liftA1.AlgOmega →ₗ[liftA1.AlgRing] liftA1.AlgOmega :=
    { toFun := fun η => algRingEquiv.symm (algOmegaToPoly η) • dtAlg
      map_add' := fun η₁ η₂ => by rw [map_add, map_add, add_smul]
      map_smul' := fun r η => by
        simp [algOmegaToPoly_smul, map_mul, mul_smul] }
  have hmem : ω ∈ Submodule.span liftA1.AlgRing
      (Set.range (KaehlerDifferential.D W2 liftA1.AlgRing)) := by
    rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun η _ => η = f η)
    (fun _ h => by
      rcases h with ⟨r, rfl⟩
      change liftA1.algD r = algRingEquiv.symm (algOmegaToPoly (liftA1.algD r)) • dtAlg
      rw [algOmegaToPoly_d, ← hd r])
    (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact congrArg₂ (· + ·) hx hy)
    (fun a _ _ hx => by rw [map_smul]; exact congrArg (a • ·) hx) hmem

private lemma algDPhi_dtAlg :
    diffA1.algDPhi dtAlg = algRingEquiv.symm (2 * Polynomial.X) • dtAlg := by
  rw [dtAlg, diffA1.algDPhi_d, algOmega_eq_smul_dtAlg (liftA1.algD _), algOmegaToPoly_d,
    algRingEquiv_frob, algRingEquiv_X, Polynomial.X_comp, Polynomial.derivative_X_pow]
  congr 2; rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, map_natCast, Nat.cast_ofNat]

private lemma frob_gen_isUnit {R Ω : Type} [CommRing R] [AddCommGroup Ω] [Module R Ω]
    {phi : R →+* R} {d : R →+ Ω} {dPhi : Ω →+ Ω}
    (E : FConnection R Ω d phi dPhi) (eEq : R ≃ₗ[R] E.Carrier) :
    IsUnit (eEq.symm (E.frob (eEq 1))) := by
  set e₀ : E.Carrier := eEq 1
  set g₀ : R := eEq.symm (E.frob e₀)
  have hfrob_e0 : E.frob e₀ = g₀ • e₀ := by
    rw [← map_smul, smul_eq_mul, mul_one]; exact (eEq.apply_symm_apply _).symm
  obtain ⟨z, hz⟩ := E.frob_bijective.2 e₀
  have hz' : eEq.symm (frobLinearize phi E.frob E.frob_smul z) = 1 := by
    rw [hz]; exact eEq.symm_apply_apply 1
  have hdvd : ∃ q : R, eEq.symm (frobLinearize phi E.frob E.frob_smul z) = q * g₀ := by
    refine TensorProduct.induction_on z ⟨0, by simp⟩ (fun s e => ?_)
      (fun u v ⟨qu, hqu⟩ ⟨qv, hqv⟩ => ⟨qu + qv, by rw [map_add, map_add, hqu, hqv, add_mul]⟩)
    have he : e = eEq.symm e • e₀ := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    refine ⟨s.of * phi (eEq.symm e), ?_⟩
    change eEq.symm (s.of • E.frob e) = _
    conv_lhs => rw [he]
    rw [E.frob_smul, hfrob_e0, smul_smul, smul_smul, map_smul,
      show eEq.symm e₀ = 1 from eEq.symm_apply_apply 1, smul_eq_mul, mul_one, mul_assoc]
  rcases hdvd with ⟨q, hq⟩
  rw [hq, mul_comm] at hz'
  exact IsUnit.of_mul_eq_one q hz'

private lemma rank1_frob_conn_eq {R Ω : Type} [CommRing R] [AddCommGroup Ω] [Module R Ω]
    {phi : R →+* R} {d : R →+ Ω} {dPhi : Ω →+ Ω}
    (hdPhi : ∀ (r : R) (η : Ω), dPhi (r • η) = phi r • dPhi η)
    (E : FConnection R Ω d phi dPhi) (eEq : R ≃ₗ[R] E.Carrier) :
    ∃ (η₀ : Ω), E.conn (eEq 1) = eEq 1 ⊗ₜ[R] η₀ ∧
      eEq.symm (E.frob (eEq 1)) • η₀ + d (eEq.symm (E.frob (eEq 1))) =
        eEq.symm (E.frob (eEq 1)) • dPhi η₀ := by
  let e₀ : E.Carrier := eEq 1
  let g₀ : R := eEq.symm (E.frob e₀)
  let projE : (E.Carrier ⊗[R] Ω) →ₗ[R] Ω :=
    (TensorProduct.lid R Ω).toLinearMap.comp (LinearMap.rTensor Ω eEq.symm.toLinearMap)
  have hpe : ∀ η : Ω, projE (e₀ ⊗ₜ[R] η) = η := fun η => by
    simp [projE, e₀]
  have hconn : E.conn e₀ = e₀ ⊗ₜ[R] projE (E.conn e₀) := by
    refine TensorProduct.induction_on (E.conn e₀) (by simp) (fun e η => ?_)
      (fun u v hu hv => by rw [map_add, TensorProduct.tmul_add, ← hu, ← hv])
    have he : e = eEq.symm e • e₀ := by
      change e = eEq.symm e • eEq 1
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    have hproj_tmul : projE (e ⊗ₜ[R] η) = eEq.symm e • η := by
      conv_lhs => rw [he]
      rw [TensorProduct.smul_tmul, hpe]
    rw [hproj_tmul, ← TensorProduct.smul_tmul, ← he]
  have hfrob : E.frob e₀ = g₀ • e₀ := by
    change E.frob e₀ = g₀ • eEq 1
    rw [← map_smul, smul_eq_mul, mul_one]; exact (eEq.apply_symm_apply _).symm
  let frobT : (E.Carrier ⊗[R] Ω) →+ (E.Carrier ⊗[R] Ω) :=
    TensorProduct.liftAddHom
      { toFun := fun e =>
          { toFun := fun η => E.frob e ⊗ₜ[R] dPhi η
            map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
            map_add' := fun η₁ η₂ => by rw [map_add, TensorProduct.tmul_add] }
        map_zero' := AddMonoidHom.ext fun η => by
          change E.frob 0 ⊗ₜ[R] dPhi η = 0
          rw [map_zero, TensorProduct.zero_tmul]
        map_add' := fun e₁ e₂ => AddMonoidHom.ext fun η => by
          change E.frob (e₁ + e₂) ⊗ₜ[R] dPhi η =
            E.frob e₁ ⊗ₜ[R] dPhi η + E.frob e₂ ⊗ₜ[R] dPhi η
          rw [map_add, TensorProduct.add_tmul] }
      fun r e η => by
        change E.frob (r • e) ⊗ₜ[R] dPhi η = E.frob e ⊗ₜ[R] dPhi (r • η)
        rw [E.frob_smul, TensorProduct.smul_tmul, hdPhi]
  have hh := E.frob_horizontal frobT (fun _ _ => rfl) e₀
  rw [hfrob, E.leibniz, hconn] at hh
  have hfT : frobT (e₀ ⊗ₜ[R] projE (E.conn e₀)) = e₀ ⊗ₜ[R] (g₀ • dPhi (projE (E.conn e₀))) := by
    change E.frob e₀ ⊗ₜ[R] dPhi (projE (E.conn e₀)) = _
    rw [hfrob, TensorProduct.smul_tmul]
  rw [hfT] at hh
  refine ⟨projE (E.conn e₀), hconn, ?_⟩
  have hp := congrArg projE hh
  rw [map_add, map_smul, hpe, hpe, hpe] at hp
  exact hp

private lemma exists_ext_addHom {R Ω S ΩS M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup Ω] [Module R Ω] [AddCommGroup ΩS] [Module S ΩS]
    [AddCommGroup M] [Module R M] (ι : Ω →+ ΩS)
    (hι : ∀ (a : R) (η : Ω), ι (a • η) = algebraMap R S a • ι η) :
    ∃ ext : (M ⊗[R] Ω) →+ ((S ⊗[R] M) ⊗[S] ΩS),
      ∀ (e : M) (η : Ω), ext (e ⊗ₜ[R] η) = ((1 : S) ⊗ₜ[R] e) ⊗ₜ[S] ι η :=
  ⟨TensorProduct.liftAddHom
    { toFun := fun e =>
        { toFun := fun η => ((1 : S) ⊗ₜ[R] e) ⊗ₜ[S] ι η
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun η₁ η₂ => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun η => by
        change ((1 : S) ⊗ₜ[R] (0 : M)) ⊗ₜ[S] ι η = 0
        rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
      map_add' := fun e₁ e₂ => AddMonoidHom.ext fun η => by
        change ((1 : S) ⊗ₜ[R] (e₁ + e₂)) ⊗ₜ[S] ι η =
          ((1 : S) ⊗ₜ[R] e₁) ⊗ₜ[S] ι η + ((1 : S) ⊗ₜ[R] e₂) ⊗ₜ[S] ι η
        rw [TensorProduct.tmul_add, TensorProduct.add_tmul] }
    fun a e η => by
      change ((1 : S) ⊗ₜ[R] (a • e)) ⊗ₜ[S] ι η = ((1 : S) ⊗ₜ[R] e) ⊗ₜ[S] ι (a • η)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        show (algebraMap R S a) ⊗ₜ[R] e = algebraMap R S a • ((1 : S) ⊗ₜ[R] e) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        TensorProduct.smul_tmul, hι],
   fun _ _ => rfl⟩

private lemma rank1_equiv_gen_ne_zero {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Nontrivial S] [AddCommGroup M] [Module R M]
    (eEq : R ≃ₗ[R] M) (ψ : (S ⊗[R] M) ≃ₗ[S] S) :
    ψ ((1 : S) ⊗ₜ[R] eEq 1) ≠ 0 := by
  intro hh0
  obtain ⟨z, hz⟩ := ψ.surjective 1
  have hmul : ∃ s : S, ψ z = s * ψ ((1 : S) ⊗ₜ[R] eEq 1) := by
    refine TensorProduct.induction_on z ⟨0, by simp⟩ (fun s e => ?_)
      (fun u v ⟨su, hsu⟩ ⟨sv, hsv⟩ => ⟨su + sv, by rw [map_add, hsu, hsv, add_mul]⟩)
    have he : e = eEq.symm e • eEq 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    refine ⟨s * algebraMap R S (eEq.symm e), ?_⟩
    conv_lhs => rw [he]
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm (algebraMap R S _) s,
      show (s * algebraMap R S (eEq.symm e)) ⊗ₜ[R] eEq 1 =
        (s * algebraMap R S (eEq.symm e)) • ((1 : S) ⊗ₜ[R] eEq 1) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]
  rcases hmul with ⟨s, hs⟩
  rw [hz, hh0, mul_zero] at hs
  exact one_ne_zero hs

private lemma poly_isUnit_eq_C {P : Polynomial ℚ_[2]} (hu : IsUnit P) :
    ∃ c : ℚ_[2], (Polynomial.C c : Polynomial ℚ_[2]) ≠ 0 ∧ P = Polynomial.C c := by
  have hgc : P = Polynomial.C (P.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
  exact ⟨P.coeff 0, fun h0 => not_isUnit_zero ((hgc.trans h0) ▸ hu), hgc⟩

private lemma algOmegaToPoly_dtAlg : algOmegaToPoly dtAlg = 1 := by
  rw [dtAlg, algOmegaToPoly_d, algRingEquiv_X, Polynomial.derivative_X]

private lemma algOmegaToPoly_dPhi (η : liftA1.AlgOmega) :
    algOmegaToPoly (diffA1.algDPhi η) =
      2 * Polynomial.X * (algOmegaToPoly η).comp (Polynomial.X ^ 2) := by
  have hη : η = algRingEquiv.symm (algOmegaToPoly η) • dtAlg := algOmega_eq_smul_dtAlg η
  conv_lhs => rw [hη]
  rw [diffA1.algDPhi_smul, algDPhi_dtAlg, algOmegaToPoly_smul, algOmegaToPoly_smul,
    algRingEquiv_frob, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    algOmegaToPoly_dtAlg, mul_one, mul_comm]

private lemma alg_fconn_horiz_imp_zero {g₀ : liftA1.AlgRing} {η₀ : liftA1.AlgOmega}
    (hg : IsUnit g₀) (hh : g₀ • η₀ + liftA1.algD g₀ = g₀ • diffA1.algDPhi η₀) :
    η₀ = 0 := by
  obtain ⟨c, hCne, hgc⟩ := poly_isUnit_eq_C (hg.map algRingEquiv)
  have hp := congrArg algOmegaToPoly hh
  rw [map_add, algOmegaToPoly_smul, algOmegaToPoly_d, algOmegaToPoly_smul,
    hgc, Polynomial.derivative_C, add_zero, algOmegaToPoly_dPhi] at hp
  have hω0 : algOmegaToPoly η₀ = 0 := poly_frob_omega_zero (mul_left_cancel₀ hCne hp)
  rw [algOmega_eq_smul_dtAlg η₀, hω0, map_zero, zero_smul]

private lemma alg_fconn_conn_zero (E : liftA1.AlgFConnection diffA1)
    (eEq : liftA1.AlgRing ≃ₗ[liftA1.AlgRing] E.Carrier) :
    E.conn (eEq 1) = 0 := by
  obtain ⟨η₀, hconn, hhoriz⟩ := rank1_frob_conn_eq diffA1.algDPhi_smul E eEq
  rw [hconn, alg_fconn_horiz_imp_zero (frob_gen_isUnit E eEq) hhoriz, TensorProduct.tmul_zero]

private lemma rigD_one_zero : diffA1.rigD 1 = 0 := by
  rw [rigD_eq_derivRig_smul]
  have h1 : derivRig 1 = 0 := by
    have h2 := derivRig_leibniz 1 1
    rw [mul_one, one_mul] at h2
    exact add_eq_left.mp h2.symm
  rw [h1, zero_smul]

private lemma one_tmul_eq_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x : M} (h : (1 : R) ⊗ₜ[R] x = 0) : x = 0 := by
  have hl := congrArg (TensorProduct.lid R M) h
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at hl
  exact hl

private lemma dworkConn_eq_zero_imp {h : liftA1.RigRing} (hh : dworkIsoc.conn h = 0) :
    h = 0 := by
  have hdc : dworkIsoc.conn h =
      (1 : liftA1.RigRing) ⊗ₜ[liftA1.RigRing] ((derivRig h + 2 * h) • dtR) := rfl
  rw [hdc] at hh
  exact rig_exp_neg_two_eq_zero
    (smul_dtR_injective ((one_tmul_eq_zero hh).trans (zero_smul liftA1.RigRing dtR).symm))

private lemma horiz_conn_one_zero {R Ω S ΩS M N : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup Ω] [Module R Ω] [AddCommGroup ΩS] [Module S ΩS]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (connM : M →+ (M ⊗[R] Ω)) (connN : N →+ (N ⊗[S] ΩS))
    (rigD : S →+ ΩS) (hd1 : rigD 1 = 0)
    (ι : Ω →+ ΩS) (hι : ∀ (a : R) (η : Ω), ι (a • η) = algebraMap R S a • ι η)
    (ψ : (S ⊗[R] M) →ₗ[S] N)
    (hiso : ∀ (ext : (M ⊗[R] Ω) →+ ((S ⊗[R] M) ⊗[S] ΩS)),
      (∀ (e : M) (ω : Ω), ext (e ⊗ₜ[R] ω) = ((1 : S) ⊗ₜ[R] e) ⊗ₜ[S] ι ω) →
      ∀ (s : S) (e : M),
        connN (ψ (s ⊗ₜ[R] e)) =
          LinearMap.rTensor ΩS ψ (s • ext (connM e) + (1 : S) ⊗ₜ[R] e ⊗ₜ[S] rigD s))
    (e₀ : M) (he₀ : connM e₀ = 0) :
    connN (ψ ((1 : S) ⊗ₜ[R] e₀)) = 0 := by
  obtain ⟨ext, hext⟩ := exists_ext_addHom (S := S) (M := M) ι hι
  have hh := hiso ext hext 1 e₀
  rw [he₀, map_zero, smul_zero, hd1, TensorProduct.tmul_zero, add_zero, map_zero] at hh
  exact hh

private lemma not_equiv_liftA1 : ¬ liftA1.AnalytificationIsEquivalence diffA1 := by
  intro heq
  obtain ⟨E, ψ, hiso, _⟩ := heq.2.2 dworkIsoc
  have : IsDomain liftA1.AlgRing := algRingEquiv.toMulEquiv.isDomain (Polynomial ℚ_[2])
  have : IsPrincipalIdealRing liftA1.AlgRing :=
    IsPrincipalIdealRing.of_surjective algRingEquiv.symm.toRingHom algRingEquiv.symm.surjective
  have : Nontrivial liftA1.RigRing := nontrivial_rigRing
  let _ : Algebra liftA1.AlgRing liftA1.RigRing :=
    SmoothAffineFrobeniusLift.instAlgebraAlgRig liftA1
  obtain ⟨eEq⟩ := free_rank_one_of_proj (R := liftA1.AlgRing) (S := liftA1.RigRing) E.Carrier ψ
  have hh : dworkIsoc.conn (ψ ((1 : liftA1.RigRing) ⊗ₜ[liftA1.AlgRing] eEq 1)) = 0 :=
    horiz_conn_one_zero E.conn dworkIsoc.conn diffA1.rigD rigD_one_zero
      diffA1.algToRigOmega diffA1.algToRigOmega_smul ψ.toLinearMap hiso
      (eEq 1) (alg_fconn_conn_zero E eEq)
  exact rank1_equiv_gen_ne_zero eEq ψ (dworkConn_eq_zero_imp hh)

end Mo387488Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387488.main) := fun hmain =>
  Mo387488Disproof.not_equiv_liftA1
    (hmain 2 (ZMod 2) (Polynomial (ZMod 2)) Mo387488Disproof.liftA1 Mo387488Disproof.diffA1)
