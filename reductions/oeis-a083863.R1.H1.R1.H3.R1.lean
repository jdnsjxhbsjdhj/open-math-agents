import OMAReductions.R_oeis_a083863_R1_H1_R1
import Mathlib

/-
Reduction of oeis-a083863.R1.H1.R1.H3 (257 surviving residue classes mod 3^12 = 531441
for the Lagarias-Sloane recurrence b(0) = n/3, b(k+1) = b(k) * floor(b(k))).

Let g(N) = N * (N / 3). While 3 does not divide g^[j](n) for j < k, we have
b n k = (g^[k](n) : ℚ) / 3, and the first j with 3 ∣ g^[j](n) produces an integer b n j.
Furthermore, g satisfies exact 3-adic congruence preservation:
  a ≡ b [MOD 3^(e+1)] → g a ≡ g b [MOD 3^e],
and by induction g^[j](n % 3^K) % 3 = g^[j](n) % 3 for all j < K.

At step j = 12 (mod 3^13), each of the 257 classes in H3 splits into exactly one
terminating class (g^[12](n) % 3 = 0) and two surviving classes (1 and 2).
Imposing survival for all j < 36 (24 additional 3-adic steps beyond 3^12, depending only
on n % 3^36) eliminates 1 - (2/3)^24 = 99.9940% of H3, and we split the remaining
classes cleanly by g^[12](n) % 3 = 1 (H1) versus g^[12](n) % 3 = 2 (H2).
-/

namespace OMA.R_oeis_a083863_R1_H1_R1_H3_R1

open OMA.S_oeis_a083863

/-- Integer numerator map for the approximate-squaring recurrence `b(k+1) = b(k) * ⌊b(k)⌋`. -/
private def g (N : ℕ) : ℕ := N * (N / 3)

private lemma g_modEq {a b e : ℕ} (h : a % 3 ^ (e + 1) = b % 3 ^ (e + 1)) :
    g a % 3 ^ e = g b % 3 ^ e := by
  have hdiv : a / 3 % 3 ^ e = b / 3 % 3 ^ e := by
    have hpow : 3 ^ (e + 1) = 3 * 3 ^ e := by ring
    rw [hpow] at h
    have ha := Nat.div_div_eq_div_mul a 3 (3 ^ e)
    have hb := Nat.div_div_eq_div_mul b 3 (3 ^ e)
    have hq : a % (3 * 3 ^ e) / 3 = b % (3 * 3 ^ e) / 3 := congrArg (· / 3) h
    have hm1 : a % (3 * 3 ^ e) / 3 = a / 3 % 3 ^ e := by
      have := Nat.mod_mul_right_div_self a 3 (3 ^ e)
      exact this
    have hm2 : b % (3 * 3 ^ e) / 3 = b / 3 % 3 ^ e := Nat.mod_mul_right_div_self b 3 (3 ^ e)
    rw [← hm1, ← hm2, hq]
  have hamod : a % 3 ^ e = b % 3 ^ e := by
    have hdvd : 3 ^ e ∣ 3 ^ (e + 1) := ⟨3, by ring⟩
    calc a % 3 ^ e = a % 3 ^ (e + 1) % 3 ^ e := (Nat.mod_mod_of_dvd a hdvd).symm
      _ = b % 3 ^ (e + 1) % 3 ^ e := by rw [h]
      _ = b % 3 ^ e := Nat.mod_mod_of_dvd b hdvd
  unfold g
  rw [Nat.mul_mod, hamod, hdiv, ← Nat.mul_mod]

lemma g_iter_modEq {a b j e : ℕ} (h : a % 3 ^ (j + e) = b % 3 ^ (j + e)) :
    g^[j] a % 3 ^ e = g^[j] b % 3 ^ e := by
  induction j generalizing e with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply g_modEq
    apply ih
    rwa [show j + (e + 1) = j + 1 + e by omega]

/-- For every `j < K`, `g^[j] n % 3` depends only on `n % 3 ^ K`. -/
theorem g_iter_mod_three (K n j : ℕ) (hj : j < K) :
    g^[j] n % 3 = g^[j] (n % 3 ^ K) % 3 := by
  have h1 : n % 3 ^ (j + 1) = (n % 3 ^ K) % 3 ^ (j + 1) := by
    have hdvd : 3 ^ (j + 1) ∣ 3 ^ K := Nat.pow_dvd_pow 3 (by omega)
    exact (Nat.mod_mod_of_dvd n hdvd).symm
  have h2 := g_iter_modEq (e := 1) h1
  simpa using h2

private lemma floor_nat_div_three (a : ℕ) :
    Int.floor ((a : ℚ) / 3) = ((a / 3 : ℕ) : ℤ) := by
  have hpos : (0 : ℚ) < 3 := by norm_num
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hpos]
    exact_mod_cast (Nat.div_mul_le_self a 3)
  · rw [div_lt_iff₀ hpos]
    have hlt : a < (a / 3 + 1) * 3 := by
      have := Nat.div_add_mod a 3
      have := Nat.mod_lt a (by decide : 0 < 3)
      omega
    exact_mod_cast hlt

private lemma b_eq_g_div_three (n k : ℕ) :
    b n k = ((g^[k] n : ℕ) : ℚ) / 3 := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    rw [b, ih, floor_nat_div_three, Function.iterate_succ_apply', g, Int.cast_natCast, Nat.cast_mul]
    ring

private lemma reaches_of_zero {n : ℕ} (h : ∃ k : ℕ, g^[k] n % 3 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ((g^[k] n / 3 : ℕ) : ℤ), ?_⟩
  rw [b_eq_g_div_three]
  have hdvd : 3 ∣ g^[k] n := Nat.dvd_of_mod_eq_zero hk
  have heq : g^[k] n = 3 * (g^[k] n / 3) := (Nat.mul_div_cancel' hdvd).symm
  conv_lhs => rw [heq]
  rw [Nat.cast_mul, Int.cast_natCast]
  push_cast
  ring

/-- The 257 surviving residue classes of `oeis-a083863.R1.H1.R1.H3` modulo `3^12 = 531441`. -/
private def baseClasses : List ℕ := [420961,125716,480010,224131,401278,106033,460327,33862,388156,151960,506254,289741,466888,348790,525937,259123,436270,141025,318172,42610,219757,101659,278806,16366,370660,134464,311611,232879,410026,114781,291928,200803,377950,318901,496048,102388,279535,161437,338584,36778,391072,95827,272974,56461,233608,115510,292657,32404,386698,91453,268600,52087,229234,111136,288283,38965,393259,157063,334210,58648,235795,117697,471991,29524,206671,88573,442867,108256,462550,167305,344452,36085,213232,154183,508477,55768,232915,351013,528160,261346,438493,320395,497542,44833,221980,103882,458176,71077,248224,130126,307273,90760,445054,149809,326956,28066,382360,323311,500458,106798,283945,165847,520141,14944,192091,133042,487336,34627,211774,329872,507019,84928,262075,321124,498271,45562,222709,163660,340807,196465,373612,78367,255514,58684,412978,117733,472027,81310,258457,140359,494653,219091,396238,160042,514336,28822,205969,87871,265018,48505,402799,107554,284701,4765,181912,63814,240961,24448,378742,83497,260644,195034,372181,254083,431230,37570,391864,155668,509962,27364,381658,145462,499756,47047,401341,106096,283243,92974,270121,152023,329170,112657,466951,171706,348853,265747,442894,147649,324796,49234,403528,167332,344479,252625,429772,311674,488821,114844,469138,351040,528187,178312,355459,60214,414508,20848,375142,79897,434191,243922,421069,302971,480118,106141,460435,342337,519484,9913,187060,128011,305158,29596,206743,265792,442939,36157,213304,154255,331402,114889,469183,173938,528232,238090,415237,119992,297139,21577,375871,139675,316822,8455,185602,67504,244651,28138,382432,87187,264334,4081,358375,122179,476473,23764,378058,82813,259960,207472,384619,325570,502717,109057,286204,168106,345253,199534,376681]

/-- Remaining `H3` classes surviving 36 steps of `g` (mod `3^36`) with `g^[12] n % 3 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 531441 ∈ baseClasses →
    (∀ j < 36, g^[j] n % 3 ≠ 0) → g^[12] n % 3 = 1 →
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Remaining `H3` classes surviving 36 steps of `g` (mod `3^36`) with `g^[12] n % 3 = 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 531441 ∈ baseClasses →
    (∀ j < 36, g^[j] n % 3 ≠ 0) → g^[12] n % 3 = 2 →
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a083863_R1_H1_R1.H3 := by
  intro h1 h2 n hn hmem
  by_cases hsurv : ∀ j < 36, g^[j] n % 3 ≠ 0
  · have h12 : g^[12] n % 3 ≠ 0 := hsurv 12 (by omega)
    have hlt : g^[12] n % 3 < 3 := Nat.mod_lt _ (by omega)
    rcases (by omega : g^[12] n % 3 = 1 ∨ g^[12] n % 3 = 2) with h1_12 | h2_12
    · exact h1 n hn hmem hsurv h1_12
    · exact h2 n hn hmem hsurv h2_12
  · push Not at hsurv
    obtain ⟨j, _, hj0⟩ := hsurv
    exact reaches_of_zero ⟨j, hj0⟩

end OMA.R_oeis_a083863_R1_H1_R1_H3_R1
