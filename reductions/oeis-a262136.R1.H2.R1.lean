import OMAReductions.R_oeis_a262136_R1
import Mathlib

-- Reduction oeis-a262136.R1.H2.R1 of step oeis-a262136.R1.H2
-- Credit: @para1lel

/-
# Reduction `oeis-a262136.R1.H2.R1`

Reduction of Part (ii) of Zhi-Wei Sun's generalized alternating reciprocal-power fractional-part
conjecture (`OMA.R_oeis_a262136_R1.H2`) to three mutually orthogonal, strictly necessary
Diophantine hypotheses (`H1`, `H2`, `H3`).

Unconditional results proved in this file for all `v < u`, `0 < m`, `Nat.gcd u v = 1`,
`1 < max u m`, and `r ≤ 1`:
1. Exact alternating-series Leibniz brackets for `Q u v m a b = T u v m 1 a b` (`1 ≤ a ≤ b`):
   `0 < Q u v m a b ≤ 1 / (u * a - v)^m` (strict `<` for `a < b`), `Q u v m a (a + 1) ≤ Q u v m a b`,
   and general interval splitting with sign factor `(-1)^(p + 1 - a)`.
2. Unconditional fractional-part rigidity: `Int.fract (T u v m r j k) = Int.fract (T u v m r s t)`
   for distinct admissible pairs forces exact equality `T u v m r j k = T u v m r s t`, excludes
   the unit case `(1, 1)` when `u - v = 1`, and reduces (up to swapping) to `j < s`, `2 ≤ u * j - v`,
   `3 ≤ u * s - v`, `Q u v m j k = Q u v m s t` (and `j % 2 = s % 2` when `r = 0`).
3. Unconditional coprime-power obliteration of all 2-term vs 1-term collisions:
   `Q u v m a (a + 1) ≠ 1 / (u * c - v)^m` whenever `1 < max u m`, proved via
   `Nat.Coprime (B^m - A^m) (A^m * B^m)` forcing `B^m - A^m = 1`, impossible for `u ≥ 2` or `m ≥ 2`.
4. Unconditional strict-monotonicity elimination of all 2-term vs 2-term collisions:
   `Q u v m a (a + 1) ≠ Q u v m c (c + 1)` for `a < c`, proved via exact `geom_sum₂` expansion.
5. Unconditional convexity elimination of all disjoint length-3 collisions:
   `1 / (u * (a + 1) - v)^m < Q u v m a (a + 2)` via `2 * B^m ≤ (B + u)^m + (B - u)^m`,
   ruling out `Q u v m a (a + 2) = Q u v m c d` for all `a + 2 < c ≤ d`.
6. Unconditional exact 2-adic valuation theorem for all `Odd u` and all `m ≥ 1`:
   every interval `[a, b]` has a unique `i0` maximizing `v2 (u * i - v)`, forcing
   `2^(m * v2 (u * i0 - v)) * M * Q u v m a b` to be an odd integer. Consequently:
   - Any equal-value pair `Q u v m a b = Q u v m c d` with `Odd u` has identical 2-adic
     divisibility spectra across `[a, b]` and `[c, d]`.
   - Any `r = 1` opposite-parity overlapping equality `Q u v m j k = Q u v m s t` with `k = t`,
     `Odd u`, and `2 ≤ m` is impossible (since `Q j (s - 1) = 2 * Q s k` forces `m ∣ 1`).
7. Complete cancellation of all `r = 0` and same-parity `r = 1` overlapping collisions to
   disjoint equal-value pairs `Q u v m a b = Q u v m c d` (`a < b < c ≤ d`).

Remaining open content is split orthogonally into:
- `H1`: Disjoint short-vs-long AP collisions (`(b = a + 1 ∧ c + 2 ≤ d) ∨ (a + 3 ≤ b ∧ d ≤ c + 1)`)
  with matching 2-adic spectrum when `Odd u`.
- `H2`: Disjoint long-vs-long AP collisions (`a + 3 ≤ b < c`, `c + 2 ≤ d`) with matching 2-adic
  spectrum when `Odd u`.
- `H3`: Opposite-parity overlapping `r = 1` collisions (`1 ≤ j < s ≤ k`, `s ≤ t`, `Odd (s - j)`,
  excluding the unconditionally proved `Odd u ∧ 2 ≤ m ∧ k = t` case).
-/

namespace OMA.R_oeis_a262136_R1_H2_R1

open scoped BigOperators

/-- Disjoint short-vs-long AP collisions: no disjoint pair `[a, b]` and `[c, d]` where either
`b = a + 1` and `c + 2 ≤ d`, or `a + 3 ≤ b` and `d ≤ c + 1`, has equal `r = 1` alternating
reciprocal-power sums (with matching 2-adic spectrum whenever `Odd u`). -/
def H1 : Prop :=
  ∀ u v m : ℕ, v < u → 0 < m → Nat.gcd u v = 1 → 1 < max u m →
    ∀ a b c d : ℕ, 1 ≤ a → 2 ≤ u * a - v → a < b → b < c → c ≤ d →
      ((b = a + 1 ∧ c + 2 ≤ d) ∨ (a + 3 ≤ b ∧ d ≤ c + 1)) →
      (Odd u → ∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ u * i - v) ↔
        (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ u * i - v)) →
      OMA.S_oeis_a262136.T u v m 1 a b ≠ OMA.S_oeis_a262136.T u v m 1 c d

/-- Disjoint long-vs-long AP collisions: no disjoint pair `[a, b]` (length at least 4) and
`[c, d]` (length at least 3) has equal `r = 1` alternating reciprocal-power sums (with matching
2-adic spectrum whenever `Odd u`). -/
def H2 : Prop :=
  ∀ u v m : ℕ, v < u → 0 < m → Nat.gcd u v = 1 → 1 < max u m →
    ∀ a b c d : ℕ, 1 ≤ a → 2 ≤ u * a - v → a + 3 ≤ b → b < c → c + 2 ≤ d →
      (Odd u → ∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ u * i - v) ↔
        (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ u * i - v)) →
      OMA.S_oeis_a262136.T u v m 1 a b ≠ OMA.S_oeis_a262136.T u v m 1 c d

/-- Opposite-parity overlapping `r = 1` collisions: no overlapping pair `[j, k]` and `[s, t]`
with `1 ≤ j < s ≤ k`, `s ≤ t`, `2 ≤ u * j - v`, `Odd (s - j)`, and `¬ (Odd u ∧ 2 ≤ m ∧ k = t)`
has equal `r = 1` alternating reciprocal-power sums. -/
def H3 : Prop :=
  ∀ u v m : ℕ, v < u → 0 < m → Nat.gcd u v = 1 → 1 < max u m →
    ∀ j k s t : ℕ, 1 ≤ j → 2 ≤ u * j - v → j < s → s ≤ k → s ≤ t → Odd (s - j) →
      ¬ (Odd u ∧ 2 ≤ m ∧ k = t) →
      OMA.S_oeis_a262136.T u v m 1 j k ≠ OMA.S_oeis_a262136.T u v m 1 s t

section

private abbrev T (u v m r j k : ℕ) : ℚ := OMA.S_oeis_a262136.T u v m r j k

private abbrev Q (u v m a b : ℕ) : ℚ := T u v m 1 a b

private def dval (u v i : ℕ) : ℕ := u * i - v

private lemma dval_pos {u v i : ℕ} (hvu : v < u) (hi : 1 ≤ i) : 1 ≤ dval u v i := by
  dsimp [dval]
  have : u ≤ u * i := Nat.le_mul_of_pos_right u hi
  omega

private lemma dval_succ {u v i : ℕ} (hvu : v < u) (hi : 1 ≤ i) :
    dval u v (i + 1) = dval u v i + u := by
  dsimp [dval]
  have : u ≤ u * i := Nat.le_mul_of_pos_right u hi
  have : u * (i + 1) = u * i + u := by ring
  omega

private lemma dval_strictMono {u v i j : ℕ} (hvu : v < u) (hi : 1 ≤ i) (hij : i < j) :
    dval u v i < dval u v j := by
  dsimp [dval]
  have h1 : u ≤ u * i := Nat.le_mul_of_pos_right u hi
  have h2 : u * i < u * j := Nat.mul_lt_mul_of_pos_left hij (by omega)
  omega

private lemma dval_sub {u v i j : ℕ} (hvu : v < u) (hi : 1 ≤ i) (hij : i ≤ j) :
    dval u v j - dval u v i = u * (j - i) := by
  dsimp [dval]
  have h1 : u ≤ u * i := Nat.le_mul_of_pos_right u hi
  have h2 : u * i ≤ u * j := Nat.mul_le_mul_left u hij
  have h3 : u * i + u * (j - i) = u * j := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hij]
  omega

private lemma dval_coprime_u {u v i : ℕ} (hvu : v < u) (hgcd : Nat.gcd u v = 1) (hi : 1 ≤ i) :
    Nat.Coprime (dval u v i) u := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rw [← hgcd]
  refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
  have hd1 : Nat.gcd (dval u v i) u ∣ dval u v i := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (dval u v i) u ∣ u := Nat.gcd_dvd_right _ _
  have hmul : Nat.gcd (dval u v i) u ∣ u * i := dvd_mul_of_dvd_left hd2 i
  have hsub : u * i - dval u v i = v := by
    dsimp [dval]
    have : u ≤ u * i := Nat.le_mul_of_pos_right u hi
    omega
  have hres := Nat.dvd_sub hmul hd1
  rwa [hsub] at hres

private lemma dval_coprime_succ {u v i : ℕ} (hvu : v < u) (hgcd : Nat.gcd u v = 1) (hi : 1 ≤ i) :
    Nat.Coprime (dval u v i) (dval u v (i + 1)) := by
  rw [dval_succ hvu hi]
  have h := dval_coprime_u hvu hgcd hi
  simpa [Nat.Coprime, Nat.gcd_add_self_right] using h

private lemma neg_one_pow_mul_self (a : ℕ) : (-1 : ℚ) ^ a * (-1 : ℚ) ^ a = 1 := by
  rw [← mul_pow]
  norm_num

private lemma T_zero_eq_mul_Q (u v m a b : ℕ) :
    T u v m 0 a b = (-1 : ℚ) ^ a * Q u v m a b := by
  unfold Q T OMA.S_oeis_a262136.T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hai : a ≤ i := (Finset.mem_Icc.mp hi).1
  simp only [zero_mul, one_mul, Nat.sub_zero]
  rw [mul_div_assoc', ← pow_add, Nat.add_sub_of_le hai]

private lemma Q_self (u v m a : ℕ) :
    Q u v m a a = 1 / ((dval u v a : ℕ) : ℚ) ^ m := by
  unfold Q T OMA.S_oeis_a262136.T dval
  simp

private lemma Q_split {u v m a p b : ℕ} (hap : a ≤ p) (hpb : p < b) :
    Q u v m a b = Q u v m a p + (-1 : ℚ) ^ (p + 1 - a) * Q u v m (p + 1) b := by
  unfold Q T OMA.S_oeis_a262136.T
  have hunion : Finset.Icc a b = Finset.Icc a p ∪ Finset.Icc (p + 1) b := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc a p) (Finset.Icc (p + 1) b) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpi : p + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  simp only [one_mul]
  rw [mul_div_assoc', ← pow_add]
  have hexp : p + 1 - a + (i - (p + 1)) = i - a := by omega
  rw [hexp]

private lemma Q_split_one {u v m a b : ℕ} (hab : a < b) :
    Q u v m a b = 1 / ((dval u v a : ℕ) : ℚ) ^ m - Q u v m (a + 1) b := by
  rw [Q_split le_rfl hab, Q_self]
  have h1 : a + 1 - a = 1 := by omega
  rw [h1, pow_one]
  ring

private lemma Q_pair {u v m a : ℕ} :
    Q u v m a (a + 1) =
      1 / ((dval u v a : ℕ) : ℚ) ^ m - 1 / ((dval u v (a + 1) : ℕ) : ℚ) ^ m := by
  rw [Q_split_one (by omega : a < a + 1), Q_self]

private lemma Q_split_two {u v m a b : ℕ} (hab : a + 2 ≤ b) :
    Q u v m a b = Q u v m a (a + 1) + Q u v m (a + 2) b := by
  rw [Q_split (by omega : a ≤ a + 1) (by omega : a + 1 < b)]
  have h2 : a + 1 + 1 - a = 2 := by omega
  rw [h2]
  norm_num

private lemma Q_pair_pos {u v m a : ℕ} (hvu : v < u) (hm : 0 < m) (ha : 1 ≤ a) :
    0 < Q u v m a (a + 1) := by
  rw [Q_pair]
  have hpos : (0 : ℚ) < ((dval u v a : ℕ) : ℚ) ^ m := by
    have : (0 : ℚ) < (dval u v a : ℚ) := by exact_mod_cast dval_pos hvu ha
    positivity
  have hlt : ((dval u v a : ℕ) : ℚ) ^ m < ((dval u v (a + 1) : ℕ) : ℚ) ^ m := by
    have hlt_base : (dval u v a : ℚ) < (dval u v (a + 1) : ℚ) := by
      exact_mod_cast dval_strictMono hvu ha (by omega)
    exact pow_lt_pow_left₀ hlt_base (Nat.cast_nonneg _) (by omega)
  have hdiv := one_div_lt_one_div_of_lt hpos hlt
  linarith

private lemma Q_pos {u v m : ℕ} (hvu : v < u) (hm : 0 < m) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → 0 < Q u v m a b := by
  intro a b
  induction hlen : b - a using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    intro ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Q_self]
      have : (0 : ℚ) < (dval u v a : ℚ) := by exact_mod_cast dval_pos hvu ha
      positivity
    · rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hlt2
      · exact Q_pair_pos hvu hm ha
      · rw [Q_split_two (by omega : a + 2 ≤ b)]
        have h1 := Q_pair_pos hvu hm ha
        have h2 := ih (b - (a + 2)) (by omega) rfl (by omega) (by omega)
        linarith

private lemma Q_le_inv {u v m a b : ℕ} (hvu : v < u) (hm : 0 < m) (ha : 1 ≤ a) (hab : a ≤ b) :
    Q u v m a b ≤ 1 / ((dval u v a : ℕ) : ℚ) ^ m := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Q_self]
  · rw [Q_split_one hlt]
    have hpos := Q_pos hvu hm (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b)
    linarith

private lemma abs_T_eq_Q {u v m r a b : ℕ} (hvu : v < u) (hm : 0 < m) (hr : r ≤ 1)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    |T u v m r a b| = Q u v m a b := by
  have hr_cases : r = 0 ∨ r = 1 := by omega
  rcases hr_cases with rfl | rfl
  · rw [T_zero_eq_mul_Q, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Q_pos hvu hm ha hab)]
  · exact abs_of_pos (Q_pos hvu hm ha hab)

/- Fractional-part rigidity -/

private lemma adm2_dval_ge_two_or_one_one {u v j k : ℕ} (hvu : v < u)
    (hadm : OMA.S_oeis_a262136.Adm2 u v j k) :
    (u - v = 1 ∧ j = 1 ∧ k = 1) ∨ (2 ≤ dval u v j ∧ 1 ≤ j ∧ j ≤ k) := by
  rcases hadm with ⟨hj1, hjk, hguard⟩
  by_cases huv1 : u - v = 1
  · by_cases hj1' : j = 1
    · by_cases hk1 : k = 1
      · exact Or.inl ⟨huv1, hj1', hk1⟩
      · exfalso
        have := hguard (by omega) huv1
        omega
    · right
      refine ⟨?_, hj1, hjk⟩
      dsimp [dval]
      have : u * 2 ≤ u * j := Nat.mul_le_mul_left u (by omega)
      omega
  · right
    refine ⟨?_, hj1, hjk⟩
    dsimp [dval]
    have : u ≤ u * j := Nat.le_mul_of_pos_right u hj1
    omega

private lemma abs_T_le_inv_two {u v m r a b : ℕ} (hvu : v < u) (hm : 0 < m) (hr : r ≤ 1)
    (ha : 1 ≤ a) (hd : 2 ≤ dval u v a) (hab : a ≤ b) :
    |T u v m r a b| ≤ 1 / 2 := by
  rw [abs_T_eq_Q hvu hm hr ha hab]
  have h1 := Q_le_inv hvu hm ha hab
  have hpow : (2 : ℚ) ≤ ((dval u v a : ℕ) : ℚ) ^ m := by
    have h2d : (2 : ℚ) ≤ (dval u v a : ℚ) := by exact_mod_cast hd
    have h1m : (dval u v a : ℚ) ≤ (dval u v a : ℚ) ^ m := by
      simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ dval u v a) hm
    exact h2d.trans h1m
  have h2 : (1 : ℚ) / ((dval u v a : ℕ) : ℚ) ^ m ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith

private lemma abs_T_le_inv_three {u v m r a b : ℕ} (hvu : v < u) (hm : 0 < m) (hr : r ≤ 1)
    (ha : 1 ≤ a) (hd : 3 ≤ dval u v a) (hab : a ≤ b) :
    |T u v m r a b| ≤ 1 / 3 := by
  rw [abs_T_eq_Q hvu hm hr ha hab]
  have h1 := Q_le_inv hvu hm ha hab
  have hpow : (3 : ℚ) ≤ ((dval u v a : ℕ) : ℚ) ^ m := by
    have h3d : (3 : ℚ) ≤ (dval u v a : ℚ) := by exact_mod_cast hd
    have h1m : (dval u v a : ℚ) ≤ (dval u v a : ℚ) ^ m := by
      simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ dval u v a) hm
    exact h3d.trans h1m
  have h2 : (1 : ℚ) / ((dval u v a : ℕ) : ℚ) ^ m ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith

private lemma fract_T_ne_zero_of_dval_ge_two {u v m r a b : ℕ} (hvu : v < u) (hm : 0 < m)
    (hr : r ≤ 1) (ha : 1 ≤ a) (hd : 2 ≤ dval u v a) (hab : a ≤ b) :
    Int.fract (T u v m r a b) ≠ 0 := by
  intro h0
  rw [Int.fract_eq_zero_iff] at h0
  rcases h0 with ⟨z, hz⟩
  have habs := abs_T_le_inv_two hvu hm hr ha hd hab
  have hne : T u v m r a b ≠ 0 := by
    intro hzero
    have hq := abs_T_eq_Q hvu hm hr ha hab
    rw [hzero, abs_zero] at hq
    exact (Q_pos hvu hm ha hab).ne' hq.symm
  have hbd := abs_le.mp habs
  have hz_lt : (z : ℚ) < 1 := by linarith
  have hz_gt : (-1 : ℚ) < (z : ℚ) := by linarith
  have hz1 : z < 1 := by exact_mod_cast hz_lt
  have hz2 : -1 < z := by exact_mod_cast hz_gt
  have hz0 : z = 0 := by omega
  subst hz0
  exact hne (by simpa using hz.symm)

private lemma fract_T_one_one_eq_zero {u v m r : ℕ} (huv1 : u - v = 1) (hr : r ≤ 1) :
    Int.fract (T u v m r 1 1) = 0 := by
  have hd1 : dval u v 1 = 1 := by dsimp [dval]; omega
  have hr_cases : r = 0 ∨ r = 1 := by omega
  rcases hr_cases with rfl | rfl
  · rw [T_zero_eq_mul_Q, Q_self, hd1]
    norm_num
  · rw [show T u v m 1 1 1 = Q u v m 1 1 from rfl, Q_self, hd1]
    norm_num

private lemma eq_of_fract_eq_of_abs_sub_lt_one {x y : ℚ} (hdiff : |x - y| < 1)
    (hf : Int.fract x = Int.fract y) : x = y := by
  have hsub : x - y = ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) := by
    have h1 : Int.fract x = x - (⌊x⌋ : ℚ) := rfl
    have h2 : Int.fract y = y - (⌊y⌋ : ℚ) := rfl
    push_cast
    linarith
  have hbd := abs_lt.mp hdiff
  have hlt1 : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) < 1 := by linarith
  have hgt1 : (-1 : ℚ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) := by linarith
  have hz1 : ⌊x⌋ - ⌊y⌋ < 1 := by exact_mod_cast hlt1
  have hz2 : -1 < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast hgt1
  have hz0 : ⌊x⌋ - ⌊y⌋ = 0 := by omega
  rw [hz0, Int.cast_zero] at hsub
  linarith

/- Unconditional coprime-power obliteration of all 2-term vs 1-term collisions -/

private lemma pow_sub_gt_one {A u m : ℕ} (hA : 2 ≤ A) (hu : 1 ≤ u) (hm : 1 ≤ m)
    (hmax : 1 < max u m) : 1 < (A + u) ^ m - A ^ m := by
  have hle : A ^ m ≤ (A + u) ^ m := Nat.pow_le_pow_left (by omega) m
  have hcases : 2 ≤ u ∨ 2 ≤ m := by
    by_contra h
    push Not at h
    have : max u m ≤ 1 := max_le (by omega) (by omega)
    omega
  rcases hcases with hu2 | hm2
  · have hstep : ∀ k : ℕ, 1 ≤ k → A ^ k + 2 ≤ (A + u) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp; omega
        · have ih' := ih (by omega)
          have h1 : A ^ k * A + 2 * A ≤ (A + u) ^ k * A := by
            have := Nat.mul_le_mul_right A ih'
            linarith
          have h2 : (A + u) ^ k * A ≤ (A + u) ^ k * (A + u) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [pow_succ, pow_succ]
          omega
    have := hstep m hm
    omega
  · have hstep : ∀ k : ℕ, 2 ≤ k → A ^ k + 2 ≤ (A + u) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 1 with rfl | hk1
        · change A ^ 2 + 2 ≤ (A + u) ^ 2
          have : (A + u) ^ 2 = A ^ 2 + 2 * A * u + u ^ 2 := by ring
          nlinarith
        · have ih' := ih (by omega)
          have h1 : A ^ k * A + 2 * A ≤ (A + u) ^ k * A := by
            have := Nat.mul_le_mul_right A ih'
            linarith
          have h2 : (A + u) ^ k * A ≤ (A + u) ^ k * (A + u) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [pow_succ, pow_succ]
          omega
    have := hstep m hm2
    omega

private lemma Q_pair_ne_unit {u v m a c : ℕ} (hvu : v < u) (hm : 0 < m)
    (hgcd : Nat.gcd u v = 1) (hmax : 1 < max u m) (ha : 1 ≤ a) (hd : 2 ≤ dval u v a)
    (hc : 1 ≤ c) :
    Q u v m a (a + 1) ≠ 1 / ((dval u v c : ℕ) : ℚ) ^ m := by
  intro heq
  rw [Q_pair] at heq
  set A := dval u v a
  set B := dval u v (a + 1)
  set C := dval u v c
  have hB_eq : B = A + u := dval_succ hvu ha
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hC_pos : 0 < C := dval_pos hvu hc
  have hA_lt_B : A < B := by omega
  have hAm_lt_Bm : A ^ m < B ^ m := Nat.pow_lt_pow_left hA_lt_B (by omega)
  have hAq : ((A : ℚ) ^ m) ≠ 0 := by positivity
  have hBq : ((B : ℚ) ^ m) ≠ 0 := by positivity
  have hCq : ((C : ℚ) ^ m) ≠ 0 := by positivity
  have hrat : ((B : ℚ) ^ m - (A : ℚ) ^ m) * (C : ℚ) ^ m = (A : ℚ) ^ m * (B : ℚ) ^ m := by
    field_simp [hAq, hBq, hCq] at heq
    linarith
  have hnat : (B ^ m - A ^ m) * C ^ m = A ^ m * B ^ m := by
    have hsub : (((B ^ m - A ^ m : ℕ) : ℚ)) = (B : ℚ) ^ m - (A : ℚ) ^ m := by
      rw [Nat.cast_sub hAm_lt_Bm.le]
      push_cast
      rfl
    have hrat' : (((B ^ m - A ^ m) * C ^ m : ℕ) : ℚ) = ((A ^ m * B ^ m : ℕ) : ℚ) := by
      push_cast
      rw [hsub]
      exact hrat
    exact_mod_cast hrat'
  have hcopAB : Nat.Coprime A B := dval_coprime_succ hvu hgcd ha
  have hcopAmBm : Nat.Coprime (A ^ m) (B ^ m) := hcopAB.pow m m
  have hcop_diff_A : Nat.Coprime (B ^ m - A ^ m) (A ^ m) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcopAmBm.gcd_eq_one]
    refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
    have h1 := Nat.gcd_dvd_left (B ^ m - A ^ m) (A ^ m)
    have h2 := Nat.gcd_dvd_right (B ^ m - A ^ m) (A ^ m)
    have hadd : (B ^ m - A ^ m) + A ^ m = B ^ m := Nat.sub_add_cancel hAm_lt_Bm.le
    have hres := dvd_add h1 h2
    rwa [hadd] at hres
  have hcop_diff_B : Nat.Coprime (B ^ m - A ^ m) (B ^ m) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcopAmBm.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 := Nat.gcd_dvd_left (B ^ m - A ^ m) (B ^ m)
    have h2 := Nat.gcd_dvd_right (B ^ m - A ^ m) (B ^ m)
    have hsub' : B ^ m - (B ^ m - A ^ m) = A ^ m := Nat.sub_sub_self hAm_lt_Bm.le
    have hres := Nat.dvd_sub h2 h1
    rwa [hsub'] at hres
  have hcop_prod : Nat.Coprime (B ^ m - A ^ m) (A ^ m * B ^ m) :=
    hcop_diff_A.mul_right hcop_diff_B
  have hdvd : (B ^ m - A ^ m) ∣ A ^ m * B ^ m := ⟨C ^ m, hnat.symm⟩
  have heq1 : B ^ m - A ^ m = 1 :=
    Nat.eq_one_of_dvd_one (by rw [← hcop_prod.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) hdvd)
  have hgt1 : 1 < B ^ m - A ^ m := by
    rw [hB_eq]
    exact pow_sub_gt_one hd (by omega) hm hmax
  omega

/- Unconditional strict-monotonicity elimination of all 2-term vs 2-term collisions -/

private lemma Q_pair_strictAnti {u v m a c : ℕ} (hvu : v < u) (hm : 0 < m)
    (ha : 1 ≤ a) (hac : a < c) :
    Q u v m c (c + 1) < Q u v m a (a + 1) := by
  rw [Q_pair, Q_pair]
  have expand : ∀ x : ℕ, 1 ≤ x →
      (1 : ℚ) / (x : ℚ) ^ m - 1 / ((x + u : ℕ) : ℚ) ^ m =
        (u : ℚ) * ∑ i ∈ Finset.range m,
          1 / ((x : ℚ) ^ (i + 1) * ((x + u : ℕ) : ℚ) ^ (m - i)) := by
    intro x hx
    have hx_ne : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have hxu_ne : ((x + u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : x + u ≠ 0)
    have hgeom :
        ((x + u : ℕ) : ℚ) ^ m - (x : ℚ) ^ m =
          (u : ℚ) * ∑ i ∈ Finset.range m, ((x + u : ℕ) : ℚ) ^ i * (x : ℚ) ^ (m - 1 - i) := by
      have h := geom_sum₂_mul ((x + u : ℕ) : ℚ) (x : ℚ) m
      have hdiff : ((x + u : ℕ) : ℚ) - (x : ℚ) = (u : ℚ) := by push_cast; ring
      rw [hdiff, mul_comm] at h
      exact h.symm
    have hfrac :
        (1 : ℚ) / (x : ℚ) ^ m - 1 / ((x + u : ℕ) : ℚ) ^ m =
          (((x + u : ℕ) : ℚ) ^ m - (x : ℚ) ^ m) / ((x : ℚ) ^ m * ((x + u : ℕ) : ℚ) ^ m) := by
      field_simp [hx_ne, hxu_ne]
    rw [hfrac, hgeom, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have h1 : (x : ℚ) ^ m = (x : ℚ) ^ (m - 1 - i) * (x : ℚ) ^ (i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : ((x + u : ℕ) : ℚ) ^ m = ((x + u : ℕ) : ℚ) ^ i * ((x + u : ℕ) : ℚ) ^ (m - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, h2]
    have hxm1 : (x : ℚ) ^ (m - 1 - i) ≠ 0 := pow_ne_zero _ hx_ne
    have hxi1 : (x : ℚ) ^ (i + 1) ≠ 0 := pow_ne_zero _ hx_ne
    have hxui : ((x + u : ℕ) : ℚ) ^ i ≠ 0 := pow_ne_zero _ hxu_ne
    have hxumi : ((x + u : ℕ) : ℚ) ^ (m - i) ≠ 0 := pow_ne_zero _ hxu_ne
    field_simp [hxm1, hxi1, hxui, hxumi]
  rw [dval_succ hvu ha, dval_succ hvu (by omega : 1 ≤ c),
    expand (dval u v a) (dval_pos hvu ha),
    expand (dval u v c) (dval_pos hvu (by omega : 1 ≤ c))]
  have hu_pos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (by omega : 0 < u)
  refine mul_lt_mul_of_pos_left ?_ hu_pos
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun i hi => ?_
  have him : i < m := Finset.mem_range.mp hi
  have hda : (0 : ℚ) < (dval u v a : ℚ) := by exact_mod_cast dval_pos hvu ha
  have hdau : (0 : ℚ) < ((dval u v a + u : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < dval u v a + u by have := dval_pos hvu ha; omega)
  have hlt1 : (dval u v a : ℚ) < (dval u v c : ℚ) := by
    exact_mod_cast dval_strictMono hvu ha hac
  have hlt2 : ((dval u v a + u : ℕ) : ℚ) < ((dval u v c + u : ℕ) : ℚ) := by
    have : dval u v a + u < dval u v c + u := by
      have := dval_strictMono hvu ha hac; omega
    exact_mod_cast this
  have hp1 : (dval u v a : ℚ) ^ (i + 1) < (dval u v c : ℚ) ^ (i + 1) :=
    pow_lt_pow_left₀ hlt1 hda.le (by omega)
  have hp2 : ((dval u v a + u : ℕ) : ℚ) ^ (m - i) < ((dval u v c + u : ℕ) : ℚ) ^ (m - i) :=
    pow_lt_pow_left₀ hlt2 hdau.le (by omega)
  have hden_pos : (0 : ℚ) < (dval u v a : ℚ) ^ (i + 1) * ((dval u v a + u : ℕ) : ℚ) ^ (m - i) := by
    positivity
  have hden_lt :
      (dval u v a : ℚ) ^ (i + 1) * ((dval u v a + u : ℕ) : ℚ) ^ (m - i) <
        (dval u v c : ℚ) ^ (i + 1) * ((dval u v c + u : ℕ) : ℚ) ^ (m - i) :=
    mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

/- Unconditional convexity elimination of all disjoint length-3 collisions -/

private lemma two_mul_pow_le_add_pow {B u : ℚ} (hBu : 0 ≤ B - u) (hu : 0 ≤ u) :
    ∀ m : ℕ, 2 * B ^ m ≤ (B + u) ^ m + (B - u) ^ m := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hB : 0 ≤ B := by linarith
    have hle : (B - u) ^ m ≤ (B + u) ^ m :=
      pow_le_pow_left₀ hBu (by linarith) m
    have h1 : 0 ≤ u * ((B + u) ^ m - (B - u) ^ m) := mul_nonneg hu (by linarith)
    have h2 : 2 * B ^ (m + 1) ≤ B * ((B + u) ^ m + (B - u) ^ m) := by
      have := mul_le_mul_of_nonneg_left ih hB
      linarith [show 2 * B ^ (m + 1) = B * (2 * B ^ m) by ring]
    have hid :
        (B + u) ^ (m + 1) + (B - u) ^ (m + 1) =
          B * ((B + u) ^ m + (B - u) ^ m) + u * ((B + u) ^ m - (B - u) ^ m) := by ring
    linarith

private lemma Q_len3_gt {u v m a : ℕ} (hvu : v < u) (hm : 0 < m) (ha : 1 ≤ a) :
    1 / ((dval u v (a + 1) : ℕ) : ℚ) ^ m < Q u v m a (a + 2) := by
  rw [Q_split_two (by omega : a + 2 ≤ a + 2), Q_pair, Q_self]
  set B : ℚ := (dval u v (a + 1) : ℚ)
  set U : ℚ := (u : ℚ)
  have hA_eq : (dval u v a : ℚ) = B - U := by
    have h := dval_succ hvu ha
    have hq : (dval u v (a + 1) : ℚ) = (dval u v a : ℚ) + (u : ℚ) := by exact_mod_cast h
    dsimp [B, U]; linarith
  have hC_eq : (dval u v (a + 2) : ℚ) = B + U := by
    have h := dval_succ hvu (by omega : 1 ≤ a + 1)
    have hq : (dval u v (a + 2) : ℚ) = (dval u v (a + 1) : ℚ) + (u : ℚ) := by exact_mod_cast h
    dsimp [B, U]; linarith
  rw [hA_eq, hC_eq]
  have hU_pos : 0 < U := by dsimp [U]; exact_mod_cast (by omega : 0 < u)
  have hBU_pos : 0 < B - U := by rw [← hA_eq]; exact_mod_cast dval_pos hvu ha
  have hB_pos : 0 < B := by linarith
  have hBpU_pos : 0 < B + U := by linarith
  have htarget : 2 / B ^ m < 1 / (B - U) ^ m + 1 / (B + U) ^ m := by
    have hsq_lt : (B - U) * (B + U) < B ^ 2 := by nlinarith
    have hpow_lt : ((B - U) * (B + U)) ^ m < (B ^ 2) ^ m :=
      pow_lt_pow_left₀ hsq_lt (by positivity) (by omega)
    have hpow_lt' : (B - U) ^ m * (B + U) ^ m < B ^ m * B ^ m := by
      have h1 : ((B - U) * (B + U)) ^ m = (B - U) ^ m * (B + U) ^ m := mul_pow _ _ _
      have h2 : (B ^ 2) ^ m = B ^ m * B ^ m := by rw [← pow_mul, mul_comm, pow_mul, sq]
      linarith
    have hconv := two_mul_pow_le_add_pow hBU_pos.le hU_pos.le m
    have hcross : 2 * ((B - U) ^ m * (B + U) ^ m) < B ^ m * ((B + U) ^ m + (B - U) ^ m) := by
      have h1 : 2 * ((B - U) ^ m * (B + U) ^ m) < B ^ m * (2 * B ^ m) := by linarith
      have h2 : B ^ m * (2 * B ^ m) ≤ B ^ m * ((B + U) ^ m + (B - U) ^ m) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
      linarith
    have hden1 : (0 : ℚ) < B ^ m := by positivity
    have hden2 : (0 : ℚ) < (B - U) ^ m * (B + U) ^ m := by positivity
    have hadd :
        1 / (B - U) ^ m + 1 / (B + U) ^ m =
          ((B + U) ^ m + (B - U) ^ m) / ((B - U) ^ m * (B + U) ^ m) := by
      field_simp [hBU_pos.ne', hBpU_pos.ne']
    rw [hadd, div_lt_div_iff₀ hden1 hden2]
    linarith
  have h2B : (2 : ℚ) / B ^ m = 1 / B ^ m + 1 / B ^ m := by ring
  linarith

/- Exact 2-adic valuation theorem for all Odd u and all m >= 1 -/

private def v2 (n : ℕ) : ℕ := n.factorization 2

private def oddPart (n : ℕ) : ℕ := n / 2 ^ v2 n

private lemma two_pow_v2_dvd (n : ℕ) : 2 ^ v2 n ∣ n :=
  Nat.ordProj_dvd n 2

private lemma two_pow_v2_mul_oddPart (n : ℕ) : 2 ^ v2 n * oddPart n = n :=
  Nat.mul_div_cancel' (two_pow_v2_dvd n)

private lemma odd_oddPart {n : ℕ} (hn : 1 ≤ n) : Odd (oddPart n) := by
  have hndvd : ¬ (2 ∣ oddPart n) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  exact Nat.odd_iff.mpr (by omega)

private lemma pow_two_dvd_iff_le_v2 {n e : ℕ} (hn : 1 ≤ n) :
    2 ^ e ∣ n ↔ e ≤ v2 n :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)

private lemma exists_unique_max_v2_ap {u v a b : ℕ} (hvu : v < u) (hu_odd : Odd u)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ i0 ∈ Finset.Icc a b, ∀ i ∈ Finset.Icc a b, i ≠ i0 → v2 (dval u v i) < v2 (dval u v i0) := by
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) (fun i => v2 (dval u v i)) hne
  refine ⟨i0, hi0, fun i hi hne_i => ?_⟩
  have hle : v2 (dval u v i) ≤ v2 (dval u v i0) := hmax i hi
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    set e := v2 (dval u v i0)
    have hstep : ∀ x y : ℕ, x ∈ Finset.Icc a b → y ∈ Finset.Icc a b → x < y →
        v2 (dval u v x) = e → v2 (dval u v y) = e → False := by
      intro x y hx hy hxy hvx hvy
      have hx_pos : 1 ≤ x := by have := (Finset.mem_Icc.mp hx).1; omega
      have hy_pos : 1 ≤ y := by have := (Finset.mem_Icc.mp hy).1; omega
      have hdx_pos : 1 ≤ dval u v x := dval_pos hvu hx_pos
      have hdy_pos : 1 ≤ dval u v y := dval_pos hvu hy_pos
      set mx := oddPart (dval u v x)
      set my := oddPart (dval u v y)
      have hmx_odd : Odd mx := odd_oddPart hdx_pos
      have hmy_odd : Odd my := odd_oddPart hdy_pos
      have hdx_eq : 2 ^ e * mx = dval u v x := by
        dsimp [mx]; rw [← hvx]; exact two_pow_v2_mul_oddPart (dval u v x)
      have hdy_eq : 2 ^ e * my = dval u v y := by
        dsimp [my]; rw [← hvy]; exact two_pow_v2_mul_oddPart (dval u v y)
      have hdx_lt_dy : dval u v x < dval u v y := dval_strictMono hvu hx_pos hxy
      have hmx_lt_my : mx < my := by
        have hpow : 0 < 2 ^ e := Nat.two_pow_pos e
        nlinarith
      have hsub_d : dval u v y - dval u v x = u * (y - x) := dval_sub hvu hx_pos hxy.le
      have hsub_m : u * (y - x) = 2 ^ e * (my - mx) := by
        have h1 : 2 ^ e * mx + 2 ^ e * (my - mx) = 2 ^ e * my := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hmx_lt_my.le]
        omega
      have heven_diff : Even (my - mx) := by
        rcases hmx_odd with ⟨tx, htx⟩
        rcases hmy_odd with ⟨ty, hty⟩
        exact ⟨ty - tx, by omega⟩
      have h2e1_dvd_prod : 2 ^ (e + 1) ∣ u * (y - x) := by
        rcases heven_diff with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [hsub_m, ht, pow_succ]
        ring
      have hcop_u : Nat.Coprime (2 ^ (e + 1)) u := by
        refine Nat.Coprime.pow_left (e + 1) ?_
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          rcases hu_odd with ⟨t, ht⟩; omega)
      have h2e1_dvd_yx : 2 ^ (e + 1) ∣ y - x := hcop_u.dvd_of_dvd_mul_left h2e1_dvd_prod
      have h2e1_le : 2 ^ (e + 1) ≤ y - x := Nat.le_of_dvd (by omega) h2e1_dvd_yx
      let k := x + 2 ^ e
      have hk_mem : k ∈ Finset.Icc a b := by
        have hx_mem := Finset.mem_Icc.mp hx
        have hy_mem := Finset.mem_Icc.mp hy
        have hpow_le : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        rw [Finset.mem_Icc]
        dsimp [k]
        omega
      have hdk_eq : dval u v k = 2 ^ e * (mx + u) := by
        have h1 : dval u v k - dval u v x = u * 2 ^ e := by
          have := dval_sub hvu hx_pos (show x ≤ k by dsimp [k]; omega)
          have hksub : k - x = 2 ^ e := by dsimp [k]; omega
          rwa [hksub] at this
        have hle' : dval u v x ≤ dval u v k :=
          (dval_strictMono hvu hx_pos (show x < k by dsimp [k]; have := Nat.two_pow_pos e; omega)).le
        have h2 : dval u v k = dval u v x + u * 2 ^ e := by omega
        rw [h2, ← hdx_eq]
        ring
      have h2e1_dvd_dk : 2 ^ (e + 1) ∣ dval u v k := by
        have hev : Even (mx + u) := hmx_odd.add_odd hu_odd
        rcases hev with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [hdk_eq, ht, pow_succ]
        ring
      have hdk_pos : 1 ≤ dval u v k := dval_pos hvu (by have := (Finset.mem_Icc.mp hk_mem).1; omega)
      have hv_ge : e + 1 ≤ v2 (dval u v k) := (pow_two_dvd_iff_le_v2 hdk_pos).mp h2e1_dvd_dk
      have hv_le : v2 (dval u v k) ≤ e := hmax k hk_mem
      omega
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · exact hstep i i0 hi hi0 hlt heq rfl
    · exact hstep i0 i hi0 hi hgt rfl heq

private lemma odd_prod_oddPart_pow {u v m : ℕ} {s : Finset ℕ} (hvu : v < u)
    (hs : ∀ i ∈ s, 1 ≤ i) :
    Odd (∏ i ∈ s, (oddPart (dval u v i)) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hodd_x : Odd ((oddPart (dval u v x)) ^ m) :=
      (odd_oddPart (dval_pos hvu (hs x (Finset.mem_insert_self x t)))).pow
    exact hodd_x.mul (ih fun y hy => hs y (Finset.mem_insert_of_mem hy))

private lemma odd_int_mul_Q {u v m a b i0 : ℕ} (hvu : v < u) (hm : 0 < m)
    (ha : 1 ≤ a) (hi0 : i0 ∈ Finset.Icc a b)
    (hmax : ∀ i ∈ Finset.Icc a b, i ≠ i0 → v2 (dval u v i) < v2 (dval u v i0)) :
    let e := v2 (dval u v i0)
    let M := ∏ i ∈ Finset.Icc a b, (oddPart (dval u v i)) ^ m
    Odd M ∧ ∃ z : ℤ, Odd z ∧ ((2 ^ (m * e) * M : ℕ) : ℚ) * Q u v m a b = (z : ℚ) := by
  intro e M
  have hM_odd : Odd M := odd_prod_oddPart_pow hvu fun i hi => by
    have := (Finset.mem_Icc.mp hi).1; omega
  refine ⟨hM_odd, ?_⟩
  let qNat : ℕ → ℕ := fun i =>
    2 ^ (m * (e - v2 (dval u v i))) * (M / (oddPart (dval u v i)) ^ m)
  let termZ : ℕ → ℤ := fun i => (-1 : ℤ) ^ (i - a) * (qNat i : ℤ)
  have hterm_eq : ∀ i ∈ Finset.Icc a b,
      ((2 ^ (m * e) * M : ℕ) : ℚ) * ((-1 : ℚ) ^ (i - a) / ((dval u v i : ℕ) : ℚ) ^ m) =
        (termZ i : ℚ) := by
    intro i hi
    have hi_pos : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    have hdi_pos : 1 ≤ dval u v i := dval_pos hvu hi_pos
    have hvi : v2 (dval u v i) ≤ e := by
      by_cases h : i = i0
      · subst h; exact le_rfl
      · exact (hmax i hi h).le
    have hdvd_M : (oddPart (dval u v i)) ^ m ∣ M :=
      Finset.dvd_prod_of_mem (fun j => (oddPart (dval u v j)) ^ m) hi
    have hnat_mul : 2 ^ (m * e) * M = (dval u v i) ^ m * qNat i := by
      have h1 : 2 ^ (m * e) = 2 ^ (m * v2 (dval u v i)) * 2 ^ (m * (e - v2 (dval u v i))) := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hvi]
      have h2 : (oddPart (dval u v i)) ^ m * (M / (oddPart (dval u v i)) ^ m) = M :=
        Nat.mul_div_cancel' hdvd_M
      have h3 : 2 ^ (m * v2 (dval u v i)) * (oddPart (dval u v i)) ^ m = (dval u v i) ^ m := by
        rw [mul_comm m (v2 (dval u v i)), pow_mul, ← mul_pow, two_pow_v2_mul_oddPart]
      dsimp [qNat]
      calc 2 ^ (m * e) * M
          = (2 ^ (m * v2 (dval u v i)) * 2 ^ (m * (e - v2 (dval u v i)))) *
              ((oddPart (dval u v i)) ^ m * (M / (oddPart (dval u v i)) ^ m)) := by rw [h1, h2]
        _ = (2 ^ (m * v2 (dval u v i)) * (oddPart (dval u v i)) ^ m) *
              (2 ^ (m * (e - v2 (dval u v i))) * (M / (oddPart (dval u v i)) ^ m)) := by ring
        _ = (dval u v i) ^ m *
              (2 ^ (m * (e - v2 (dval u v i))) * (M / (oddPart (dval u v i)) ^ m)) := by rw [h3]
    have hdi_ne : ((dval u v i : ℕ) : ℚ) ^ m ≠ 0 := by
      have : (dval u v i : ℚ) ≠ 0 := by exact_mod_cast (by omega : dval u v i ≠ 0)
      positivity
    have hq_mul : ((2 ^ (m * e) * M : ℕ) : ℚ) = ((dval u v i : ℕ) : ℚ) ^ m * (qNat i : ℚ) := by
      have hcast : ((2 ^ (m * e) * M : ℕ) : ℚ) = (((dval u v i) ^ m * qNat i : ℕ) : ℚ) := by
        exact_mod_cast hnat_mul
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    rw [hq_mul]
    dsimp [termZ]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    field_simp [hdi_ne]
  refine ⟨∑ i ∈ Finset.Icc a b, termZ i, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ hi0]
    have hodd0 : Odd (termZ i0) := by
      dsimp [termZ]
      have hq0 : qNat i0 = M / (oddPart (dval u v i0)) ^ m := by
        dsimp [qNat]
        have he0 : e - v2 (dval u v i0) = 0 := Nat.sub_self _
        rw [he0, mul_zero, pow_zero, one_mul]
      rw [hq0]
      have hdvd0 : (oddPart (dval u v i0)) ^ m ∣ M :=
        Finset.dvd_prod_of_mem (fun j => (oddPart (dval u v j)) ^ m) hi0
      have hq_odd : Odd (M / (oddPart (dval u v i0)) ^ m) := by
        have hmul : (oddPart (dval u v i0)) ^ m * (M / (oddPart (dval u v i0)) ^ m) = M :=
          Nat.mul_div_cancel' hdvd0
        rw [← hmul] at hM_odd
        exact (Nat.odd_mul.mp hM_odd).2
      have hq_oddZ : Odd ((M / (oddPart (dval u v i0)) ^ m : ℕ) : ℤ) := by
        rcases hq_odd with ⟨t, ht⟩
        exact ⟨t, by exact_mod_cast ht⟩
      have hsign : Odd ((-1 : ℤ) ^ (i0 - a)) := by
        rcases Nat.even_or_odd (i0 - a) with hev | hodd
        · rw [hev.neg_one_pow]; exact odd_one
        · rw [hodd.neg_one_pow]; exact ⟨-1, by norm_num⟩
      exact hsign.mul hq_oddZ
    have heven_rest : Even (∑ i ∈ (Finset.Icc a b).erase i0, termZ i) := by
      have hterm_even : ∀ i ∈ (Finset.Icc a b).erase i0, Even (termZ i) := by
        intro i hi
        have hi_mem : i ∈ Finset.Icc a b := Finset.mem_of_mem_erase hi
        have hi_ne : i ≠ i0 := Finset.ne_of_mem_erase hi
        have hlt : v2 (dval u v i) < e := hmax i hi_mem hi_ne
        have hpos_exp : 0 < m * (e - v2 (dval u v i)) := Nat.mul_pos hm (by omega)
        have h2dvd : 2 ∣ 2 ^ (m * (e - v2 (dval u v i))) :=
          dvd_pow_self 2 (by omega)
        rcases h2dvd with ⟨k, hk⟩
        dsimp [termZ]
        have hnat_eq : qNat i = 2 * (k * (M / (oddPart (dval u v i)) ^ m)) := by
          dsimp [qNat]; rw [hk]; ring
        refine ⟨(-1 : ℤ) ^ (i - a) * ((k * (M / (oddPart (dval u v i)) ^ m) : ℕ) : ℤ), ?_⟩
        rw [hnat_eq, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hsum_even : ∀ S : Finset ℕ, (∀ i ∈ S, Even (termZ i)) → Even (∑ i ∈ S, termZ i) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | insert x t hx ih =>
          rw [Finset.sum_insert hx]
          exact (hS x (Finset.mem_insert_self x t)).add
            (ih fun y hy => hS y (Finset.mem_insert_of_mem hy))
      exact hsum_even _ hterm_even
    exact hodd0.add_even heven_rest
  · unfold Q T OMA.S_oeis_a262136.T
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simpa only [one_mul, dval] using hterm_eq i hi

private lemma two_pow_dvd_iff_eq_of_Q_eq {u v m a b c d : ℕ} (hvu : v < u) (hm : 0 < m)
    (hu_odd : Odd u) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d)
    (heq : Q u v m a b = Q u v m c d) :
    ∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ u * i - v) ↔
      (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ u * i - v) := by
  obtain ⟨i0, hi0, hmax1⟩ := exists_unique_max_v2_ap hvu hu_odd ha hab
  obtain ⟨j0, hj0, hmax2⟩ := exists_unique_max_v2_ap hvu hu_odd hc hcd
  have h1 := odd_int_mul_Q hvu hm ha hi0 hmax1
  have h2 := odd_int_mul_Q hvu hm hc hj0 hmax2
  dsimp only at h1 h2
  obtain ⟨hM1_odd, z1, hz1_odd, hz1_eq⟩ := h1
  obtain ⟨hM2_odd, z2, hz2_odd, hz2_eq⟩ := h2
  set e1 := v2 (dval u v i0)
  set e2 := v2 (dval u v j0)
  set M1 := ∏ i ∈ Finset.Icc a b, (oddPart (dval u v i)) ^ m
  set M2 := ∏ i ∈ Finset.Icc c d, (oddPart (dval u v i)) ^ m
  have he_eq : e1 = e2 := by
    have hM1Z : Odd (M1 : ℤ) := by rcases hM1_odd with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
    have hM2Z : Odd (M2 : ℤ) := by rcases hM2_odd with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hme : m * e1 < m * e2 := Nat.mul_lt_mul_of_pos_left hlt hm
      have hpow : (2 : ℚ) ^ (m * e2) = (2 : ℚ) ^ (m * e2 - m * e1) * (2 : ℚ) ^ (m * e1) := by
        rw [← pow_add, Nat.sub_add_cancel hme.le]
      have hlhs : ((2 ^ (m * e2) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
          ((((2 ^ (m * e2 - m * e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 : ℤ) : ℚ) := by
        have hstep : ((2 ^ (m * e2) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
            ((2 ^ (m * e2 - m * e1) : ℕ) : ℚ) * (M2 : ℚ) *
              (((2 ^ (m * e1) * M1 : ℕ) : ℚ) * Q u v m a b) := by
          push_cast; rw [hpow]; ring
        rw [hstep, hz1_eq]; push_cast; ring
      have hrhs : ((2 ^ (m * e2) * (M1 * M2) : ℕ) : ℚ) * Q u v m c d =
          (((M1 : ℤ) * z2 : ℤ) : ℚ) := by
        have hstep : ((2 ^ (m * e2) * (M1 * M2) : ℕ) : ℚ) * Q u v m c d =
            (M1 : ℚ) * (((2 ^ (m * e2) * M2 : ℕ) : ℚ) * Q u v m c d) := by
          push_cast; ring
        rw [hstep, hz2_eq]; push_cast; ring
      have hZ : ((2 ^ (m * e2 - m * e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 = (M1 : ℤ) * z2 :=
        Int.cast_injective (α := ℚ) (by rw [← hlhs, ← hrhs, heq])
      have hevenL : Even (((2 ^ (m * e2 - m * e1) : ℕ) : ℤ) * (M2 : ℤ) * z1) := by
        have h2d : 2 ∣ 2 ^ (m * e2 - m * e1) := dvd_pow_self 2 (by omega)
        rcases h2d with ⟨k, hk⟩
        refine ⟨(k : ℤ) * (M2 : ℤ) * z1, ?_⟩
        rw [hk]; push_cast; ring
      have hoddR : Odd ((M1 : ℤ) * z2) := hM1Z.mul hz2_odd
      rw [hZ] at hevenL
      exact (Int.not_even_iff_odd.mpr hoddR) hevenL
    · have hme : m * e2 < m * e1 := Nat.mul_lt_mul_of_pos_left hgt hm
      have hpow : (2 : ℚ) ^ (m * e1) = (2 : ℚ) ^ (m * e1 - m * e2) * (2 : ℚ) ^ (m * e2) := by
        rw [← pow_add, Nat.sub_add_cancel hme.le]
      have hlhs : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
          (((M2 : ℤ) * z1 : ℤ) : ℚ) := by
        have hstep : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
            (M2 : ℚ) * (((2 ^ (m * e1) * M1 : ℕ) : ℚ) * Q u v m a b) := by
          push_cast; ring
        rw [hstep, hz1_eq]; push_cast; ring
      have hrhs : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * Q u v m c d =
          ((((2 ^ (m * e1 - m * e2) : ℕ) : ℤ) * (M1 : ℤ) * z2 : ℤ) : ℚ) := by
        have hstep : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * Q u v m c d =
            ((2 ^ (m * e1 - m * e2) : ℕ) : ℚ) * (M1 : ℚ) *
              (((2 ^ (m * e2) * M2 : ℕ) : ℚ) * Q u v m c d) := by
          push_cast; rw [hpow]; ring
        rw [hstep, hz2_eq]; push_cast; ring
      have hZ : (M2 : ℤ) * z1 = ((2 ^ (m * e1 - m * e2) : ℕ) : ℤ) * (M1 : ℤ) * z2 :=
        Int.cast_injective (α := ℚ) (by rw [← hlhs, ← hrhs, heq])
      have hoddL : Odd ((M2 : ℤ) * z1) := hM2Z.mul hz1_odd
      have hevenR : Even (((2 ^ (m * e1 - m * e2) : ℕ) : ℤ) * (M1 : ℤ) * z2) := by
        have h2d : 2 ∣ 2 ^ (m * e1 - m * e2) := dvd_pow_self 2 (by omega)
        rcases h2d with ⟨k, hk⟩
        refine ⟨(k : ℤ) * (M1 : ℤ) * z2, ?_⟩
        rw [hk]; push_cast; ring
      rw [← hZ] at hevenR
      exact (Int.not_even_iff_odd.mpr hoddL) hevenR
  intro e
  have hiff1 : (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ dval u v i) ↔ e ≤ e1 := by
    constructor
    · rintro ⟨i, hi, hdvd⟩
      have hi_pos : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hle := (pow_two_dvd_iff_le_v2 (dval_pos hvu hi_pos)).mp hdvd
      by_cases h : i = i0
      · subst h; exact hle
      · exact hle.trans (hmax1 i hi h).le
    · intro hle
      have hi0_pos : 1 ≤ i0 := by have := (Finset.mem_Icc.mp hi0).1; omega
      exact ⟨i0, hi0, (pow_two_dvd_iff_le_v2 (dval_pos hvu hi0_pos)).mpr hle⟩
  have hiff2 : (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ dval u v i) ↔ e ≤ e2 := by
    constructor
    · rintro ⟨j, hj, hdvd⟩
      have hj_pos : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hle := (pow_two_dvd_iff_le_v2 (dval_pos hvu hj_pos)).mp hdvd
      by_cases h : j = j0
      · subst h; exact hle
      · exact hle.trans (hmax2 j hj h).le
    · intro hle
      have hj0_pos : 1 ≤ j0 := by have := (Finset.mem_Icc.mp hj0).1; omega
      exact ⟨j0, hj0, (pow_two_dvd_iff_le_v2 (dval_pos hvu hj0_pos)).mpr hle⟩
  dsimp [dval] at hiff1 hiff2
  rw [hiff1, hiff2, he_eq]

/-- Unconditional 2-adic elimination of `Q u v m a b = 2 * Q u v m c d` whenever `Odd u` and
`2 ≤ m` (since matching 2-adic valuations forces `m * e2 = m * e1 + 1`, contradicting `2 ≤ m`). -/
private lemma Q_ne_two_mul_Q {u v m a b c d : ℕ} (hvu : v < u) (hm : 2 ≤ m)
    (hu_odd : Odd u) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d) :
    Q u v m a b ≠ 2 * Q u v m c d := by
  intro heq
  obtain ⟨i0, hi0, hmax1⟩ := exists_unique_max_v2_ap hvu hu_odd ha hab
  obtain ⟨j0, hj0, hmax2⟩ := exists_unique_max_v2_ap hvu hu_odd hc hcd
  have h1 := odd_int_mul_Q (m := m) hvu (by omega) ha hi0 hmax1
  have h2 := odd_int_mul_Q (m := m) hvu (by omega) hc hj0 hmax2
  dsimp only at h1 h2
  obtain ⟨hM1_odd, z1, hz1_odd, hz1_eq⟩ := h1
  obtain ⟨hM2_odd, z2, hz2_odd, hz2_eq⟩ := h2
  set e1 := v2 (dval u v i0)
  set e2 := v2 (dval u v j0)
  set M1 := ∏ i ∈ Finset.Icc a b, (oddPart (dval u v i)) ^ m
  set M2 := ∏ i ∈ Finset.Icc c d, (oddPart (dval u v i)) ^ m
  have hM1Z : Odd (M1 : ℤ) := by rcases hM1_odd with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
  have hM2Z : Odd (M2 : ℤ) := by rcases hM2_odd with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
  have hne : m * e1 + 1 ≠ m * e2 := by
    intro h
    have hdvd : m ∣ 1 := by
      have : m * (e2 - e1) = 1 := by
        have hle : e1 ≤ e2 := by nlinarith
        rw [Nat.mul_sub]
        omega
      exact ⟨e2 - e1, this.symm⟩
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- m * e1 + 1 < m * e2 -> multiply Q a b = 2 * Q c d by 2^(m * e2 - 1) * M1 * M2
    have hpow : (2 : ℚ) ^ (m * e2 - 1) =
        (2 : ℚ) ^ (m * e2 - 1 - m * e1) * (2 : ℚ) ^ (m * e1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpow2 : (2 : ℚ) ^ (m * e2 - 1) * 2 = (2 : ℚ) ^ (m * e2) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hlhs : ((2 ^ (m * e2 - 1) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
        ((((2 ^ (m * e2 - 1 - m * e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 : ℤ) : ℚ) := by
      have hstep : ((2 ^ (m * e2 - 1) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
          ((2 ^ (m * e2 - 1 - m * e1) : ℕ) : ℚ) * (M2 : ℚ) *
            (((2 ^ (m * e1) * M1 : ℕ) : ℚ) * Q u v m a b) := by
        push_cast; rw [hpow]; ring
      rw [hstep, hz1_eq]; push_cast; ring
    have hrhs : ((2 ^ (m * e2 - 1) * (M1 * M2) : ℕ) : ℚ) * (2 * Q u v m c d) =
        (((M1 : ℤ) * z2 : ℤ) : ℚ) := by
      have hstep : ((2 ^ (m * e2 - 1) * (M1 * M2) : ℕ) : ℚ) * (2 * Q u v m c d) =
          (M1 : ℚ) * (((2 ^ (m * e2) * M2 : ℕ) : ℚ) * Q u v m c d) := by
        push_cast; rw [← hpow2]; ring
      rw [hstep, hz2_eq]; push_cast; ring
    have hZ : ((2 ^ (m * e2 - 1 - m * e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 = (M1 : ℤ) * z2 :=
      Int.cast_injective (α := ℚ) (by rw [← hlhs, ← hrhs, heq])
    have hevenL : Even (((2 ^ (m * e2 - 1 - m * e1) : ℕ) : ℤ) * (M2 : ℤ) * z1) := by
      have h2d : 2 ∣ 2 ^ (m * e2 - 1 - m * e1) := dvd_pow_self 2 (by omega)
      rcases h2d with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (M2 : ℤ) * z1, ?_⟩
      rw [hk]; push_cast; ring
    have hoddR : Odd ((M1 : ℤ) * z2) := hM1Z.mul hz2_odd
    rw [hZ] at hevenL
    exact (Int.not_even_iff_odd.mpr hoddR) hevenL
  · -- m * e2 < m * e1 + 1 -> m * e2 <= m * e1 -> multiply Q a b = 2 * Q c d by 2^(m * e1) * M1 * M2
    have hpow : (2 : ℚ) ^ (m * e1) * 2 =
        (2 : ℚ) ^ (m * e1 + 1 - m * e2) * (2 : ℚ) ^ (m * e2) := by
      rw [← pow_succ, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hlhs : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
        (((M2 : ℤ) * z1 : ℤ) : ℚ) := by
      have hstep : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * Q u v m a b =
          (M2 : ℚ) * (((2 ^ (m * e1) * M1 : ℕ) : ℚ) * Q u v m a b) := by
        push_cast; ring
      rw [hstep, hz1_eq]; push_cast; ring
    have hrhs : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * (2 * Q u v m c d) =
        ((((2 ^ (m * e1 + 1 - m * e2) : ℕ) : ℤ) * (M1 : ℤ) * z2 : ℤ) : ℚ) := by
      have hstep : ((2 ^ (m * e1) * (M1 * M2) : ℕ) : ℚ) * (2 * Q u v m c d) =
          ((2 ^ (m * e1 + 1 - m * e2) : ℕ) : ℚ) * (M1 : ℚ) *
            (((2 ^ (m * e2) * M2 : ℕ) : ℚ) * Q u v m c d) := by
        push_cast
        have hassoc :
            (2 : ℚ) ^ (m * e1) * ((M1 : ℚ) * (M2 : ℚ)) * (2 * Q u v m c d) =
              ((2 : ℚ) ^ (m * e1) * 2) * (M1 : ℚ) * ((M2 : ℚ) * Q u v m c d) := by ring
        rw [hassoc, hpow]
        ring
      rw [hstep, hz2_eq]; push_cast; ring
    have hZ : (M2 : ℤ) * z1 = ((2 ^ (m * e1 + 1 - m * e2) : ℕ) : ℤ) * (M1 : ℤ) * z2 :=
      Int.cast_injective (α := ℚ) (by rw [← hlhs, ← hrhs, heq])
    have hoddL : Odd ((M2 : ℤ) * z1) := hM2Z.mul hz1_odd
    have hevenR : Even (((2 ^ (m * e1 + 1 - m * e2) : ℕ) : ℤ) * (M1 : ℤ) * z2) := by
      have h2d : 2 ∣ 2 ^ (m * e1 + 1 - m * e2) := dvd_pow_self 2 (by omega)
      rcases h2d with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (M1 : ℤ) * z2, ?_⟩
      rw [hk]; push_cast; ring
    rw [← hZ] at hevenR
    exact (Int.not_even_iff_odd.mpr hoddL) hevenR

/- Master handler for any disjoint equal-value pair Q u v m a b = Q u v m c d (a <= b < c <= d) -/

private lemma disjoint_Q_elim (h1 : H1) (h2 : H2) {u v m a b c d : ℕ}
    (hvu : v < u) (hm : 0 < m) (hgcd : Nat.gcd u v = 1) (hmax : 1 < max u m)
    (ha : 1 ≤ a) (hd : 2 ≤ dval u v a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (heq : Q u v m a b = Q u v m c d) : False := by
  have hspec : Odd u → ∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ u * i - v) ↔
      (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ u * i - v) := fun hu_odd =>
    two_pow_dvd_iff_eq_of_Q_eq hvu hm hu_odd ha hab (by omega) hcd heq
  -- Rule out b = a unconditionally
  rcases eq_or_lt_of_le hab with rfl | hab1
  · rw [Q_self] at heq
    have hle := Q_le_inv hvu hm (by omega : 1 ≤ c) hcd
    have hlt : (1 : ℚ) / ((dval u v c : ℕ) : ℚ) ^ m < 1 / ((dval u v a : ℕ) : ℚ) ^ m := by
      apply one_div_lt_one_div_of_lt
      · have : (0 : ℚ) < (dval u v a : ℚ) := by exact_mod_cast dval_pos hvu ha
        positivity
      · exact pow_lt_pow_left₀ (by exact_mod_cast dval_strictMono hvu ha hbc)
          (Nat.cast_nonneg _) (by omega)
    linarith
  -- Rule out b = a + 1
  rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hab2
  · rcases eq_or_lt_of_le hcd with rfl | hcd1
    · rw [Q_self] at heq
      exact Q_pair_ne_unit hvu hm hgcd hmax ha hd (by omega) heq
    · rcases eq_or_lt_of_le (show c + 1 ≤ d by omega) with rfl | hcd2
      · exact (Q_pair_strictAnti hvu hm ha (by omega : a < c)).ne' heq
      · exact h1 u v m hvu hm hgcd hmax a (a + 1) c d ha hd (by omega) hbc hcd
          (Or.inl ⟨rfl, by omega⟩) hspec heq
  -- Rule out b = a + 2 unconditionally via convexity
  rcases eq_or_lt_of_le (show a + 2 ≤ b by omega) with rfl | hab3
  · have hgt := Q_len3_gt (m := m) hvu hm ha
    have hle := Q_le_inv hvu hm (by omega : 1 ≤ c) hcd
    have hlt : (1 : ℚ) / ((dval u v c : ℕ) : ℚ) ^ m <
        1 / ((dval u v (a + 1) : ℕ) : ℚ) ^ m := by
      apply one_div_lt_one_div_of_lt
      · have : (0 : ℚ) < (dval u v (a + 1) : ℚ) := by exact_mod_cast dval_pos hvu (by omega)
        positivity
      · exact pow_lt_pow_left₀ (by exact_mod_cast dval_strictMono hvu (by omega) (by omega))
          (Nat.cast_nonneg _) (by omega)
    linarith
  -- Now a + 3 <= b: split on d <= c + 1 (H1) vs c + 2 <= d (H2)
  rcases le_or_gt d (c + 1) with hd_short | hd_long
  · exact h1 u v m hvu hm hgcd hmax a b c d ha hd (by omega) hbc hcd
      (Or.inr ⟨by omega, hd_short⟩) hspec heq
  · exact h2 u v m hvu hm hgcd hmax a b c d ha hd (by omega) hbc (by omega) hspec heq

/- Handler for any equal-value pair Q u v m j k = Q u v m s t with j < s -/

private lemma ordered_Q_elim (h1 : H1) (h2 : H2) (h3 : H3) {u v m j k s t : ℕ}
    (hvu : v < u) (hm : 0 < m) (hgcd : Nat.gcd u v = 1) (hmax : 1 < max u m)
    (hj : 1 ≤ j) (hdj : 2 ≤ dval u v j) (hjk : j ≤ k) (hst : s ≤ t) (hjs : j < s)
    (heq : Q u v m j k = Q u v m s t) : False := by
  by_cases hks : k < s
  · exact disjoint_Q_elim h1 h2 hvu hm hgcd hmax hj hdj hjk hks hst heq
  · push Not at hks
    rcases Nat.even_or_odd (s - j) with hev | hodd
    · -- Same-parity overlap: Q j k = Q j (s - 1) + Q s k
      have hsp1 := Q_split (u := u) (v := v) (m := m) (by omega : j ≤ s - 1) (by omega : s - 1 < k)
      have hs1 : s - 1 + 1 = s := by omega
      rw [hs1, hev.neg_one_pow, one_mul] at hsp1
      have hkt : k ≠ t := by
        intro hkt_eq
        subst hkt_eq
        have h0 : Q u v m j (s - 1) = 0 := by linarith
        exact (Q_pos hvu hm hj (by omega)).ne' h0
      rcases lt_or_gt_of_ne hkt with hlt | hgt
      · have hsp2 := Q_split (u := u) (v := v) (m := m) hks hlt
        have hdiff : Q u v m j (s - 1) = (-1 : ℚ) ^ (k + 1 - s) * Q u v m (k + 1) t := by
          linarith
        rcases Nat.even_or_odd (k + 1 - s) with hke | hko
        · rw [hke.neg_one_pow, one_mul] at hdiff
          exact disjoint_Q_elim h1 h2 hvu hm hgcd hmax hj hdj (by omega) (by omega) (by omega) hdiff
        · rw [hko.neg_one_pow, neg_one_mul] at hdiff
          have hpos1 := Q_pos (u := u) (v := v) (m := m) hvu hm hj (by omega : j ≤ s - 1)
          have hpos2 := Q_pos (u := u) (v := v) (m := m) hvu hm (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ t)
          linarith
      · have hsp2 := Q_split (u := u) (v := v) (m := m) hst hgt
        have hdiff : Q u v m j (s - 1) = -((-1 : ℚ) ^ (t + 1 - s) * Q u v m (t + 1) k) := by
          linarith
        rcases Nat.even_or_odd (t + 1 - s) with hte | hto
        · rw [hte.neg_one_pow, one_mul] at hdiff
          have hpos1 := Q_pos (u := u) (v := v) (m := m) hvu hm hj (by omega : j ≤ s - 1)
          have hpos2 := Q_pos (u := u) (v := v) (m := m) hvu hm (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ k)
          linarith
        · rw [hto.neg_one_pow, neg_one_mul, neg_neg] at hdiff
          exact disjoint_Q_elim h1 h2 hvu hm hgcd hmax hj hdj (by omega) (by omega) (by omega) hdiff
    · -- Opposite-parity overlap: check unconditional Odd u ∧ 2 ≤ m ∧ k = t case first, else H3
      by_cases hspec_kt : Odd u ∧ 2 ≤ m ∧ k = t
      · rcases hspec_kt with ⟨hu_odd, hm2, rfl⟩
        have hsp1 := Q_split (u := u) (v := v) (m := m) (by omega : j ≤ s - 1) (by omega : s - 1 < k)
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1, hodd.neg_one_pow, neg_one_mul] at hsp1
        have h2q : Q u v m j (s - 1) = 2 * Q u v m s k := by linarith
        exact Q_ne_two_mul_Q hvu hm2 hu_odd hj (by omega) (by omega) hst h2q
      · exact h3 u v m hvu hm hgcd hmax j k s t hj hdj hjs hks hst hodd hspec_kt heq

end

/-- Main reduction: `H1`, `H2`, and `H3` imply Part (ii) of Zhi-Wei Sun's conjecture
(`OMA.R_oeis_a262136_R1.H2`). -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a262136_R1.H2 := by
  intro h1 h2 h3 u v m hvu hm hgcd hmax r hr j k s t hadm1 hadm2 hne hfract
  -- First eliminate any (1, 1) case when u - v = 1 unconditionally
  have hge2_1 : 2 ≤ dval u v j ∧ 1 ≤ j ∧ j ≤ k := by
    rcases adm2_dval_ge_two_or_one_one hvu hadm1 with ⟨huv1, rfl, rfl⟩ | h
    · exfalso
      rcases adm2_dval_ge_two_or_one_one hvu hadm2 with ⟨_, rfl, rfl⟩ | ⟨hds, hs1, hst⟩
      · exact hne rfl
      · rw [fract_T_one_one_eq_zero huv1 hr] at hfract
        exact fract_T_ne_zero_of_dval_ge_two hvu hm hr hs1 hds hst hfract.symm
    · exact h
  have hge2_2 : 2 ≤ dval u v s ∧ 1 ≤ s ∧ s ≤ t := by
    rcases adm2_dval_ge_two_or_one_one hvu hadm2 with ⟨huv1, rfl, rfl⟩ | h
    · exfalso
      rw [fract_T_one_one_eq_zero huv1 hr] at hfract
      exact fract_T_ne_zero_of_dval_ge_two hvu hm hr hge2_1.2.1 hge2_1.1 hge2_1.2.2 hfract
    · exact h
  -- Reduce by symmetry to j <= s
  have hordered : ∀ a b c d : ℕ, 2 ≤ dval u v a → 1 ≤ a → a ≤ b →
      2 ≤ dval u v c → 1 ≤ c → c ≤ d → a ≤ c → (a, b) ≠ (c, d) →
      Int.fract (T u v m r a b) = Int.fract (T u v m r c d) → False := by
    intro a b c d hda ha hab hdc hc hcd hac hne' hf'
    rcases eq_or_lt_of_le hac with rfl | hlt
    · -- a = c: same sign for both r = 0 and r = 1, so |T a b - T a d| < 1/2 < 1
      have hsub_lt : |T u v m r a b - T u v m r a d| < 1 := by
        have h1' := abs_T_le_inv_two hvu hm hr ha hda hab
        have h2' := abs_T_le_inv_two hvu hm hr ha hda hcd
        have hr_cases : r = 0 ∨ r = 1 := by omega
        rcases hr_cases with rfl | rfl
        · rw [T_zero_eq_mul_Q, T_zero_eq_mul_Q, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul]
          have hp1 := Q_pos hvu hm ha hab
          have hp2 := Q_pos hvu hm ha hcd
          have hq1 : Q u v m a b ≤ 1 / 2 := by
            rwa [abs_T_eq_Q hvu hm (by omega : 0 ≤ 1) ha hab] at h1'
          have hq2 : Q u v m a d ≤ 1 / 2 := by
            rwa [abs_T_eq_Q hvu hm (by omega : 0 ≤ 1) ha hcd] at h2'
          rw [abs_lt]
          constructor <;> linarith
        · have hp1 := Q_pos hvu hm ha hab
          have hp2 := Q_pos hvu hm ha hcd
          have hq1 : Q u v m a b ≤ 1 / 2 := by
            rwa [abs_T_eq_Q hvu hm le_rfl ha hab] at h1'
          have hq2 : Q u v m a d ≤ 1 / 2 := by
            rwa [abs_T_eq_Q hvu hm le_rfl ha hcd] at h2'
          rw [abs_lt]
          constructor <;> linarith
      have hTeq : T u v m r a b = T u v m r a d := eq_of_fract_eq_of_abs_sub_lt_one hsub_lt hf'
      have hQeq : Q u v m a b = Q u v m a d := by
        have := congrArg abs hTeq
        rwa [abs_T_eq_Q hvu hm hr ha hab, abs_T_eq_Q hvu hm hr ha hcd] at this
      have hbd : b ≠ d := fun h => hne' (by rw [h])
      rcases lt_or_gt_of_ne hbd with hlt' | hgt'
      · have hsp := Q_split (u := u) (v := v) (m := m) hab hlt'
        have h0 : (-1 : ℚ) ^ (b + 1 - a) * Q u v m (b + 1) d = 0 := by linarith
        have hq0 : Q u v m (b + 1) d = 0 := by
          rcases mul_eq_zero.mp h0 with hpow0 | hq0
          · exact absurd hpow0 (pow_ne_zero _ (by norm_num))
          · exact hq0
        exact (Q_pos hvu hm (by omega) (by omega)).ne' hq0
      · have hsp := Q_split (u := u) (v := v) (m := m) hcd hgt'
        have h0 : (-1 : ℚ) ^ (d + 1 - a) * Q u v m (d + 1) b = 0 := by linarith
        have hq0 : Q u v m (d + 1) b = 0 := by
          rcases mul_eq_zero.mp h0 with hpow0 | hq0
          · exact absurd hpow0 (pow_ne_zero _ (by norm_num))
          · exact hq0
        exact (Q_pos hvu hm (by omega) (by omega)).ne' hq0
    · -- a < c: dval c >= 3, so |T a b - T c d| <= 1/2 + 1/3 = 5/6 < 1
      have hdc3 : 3 ≤ dval u v c := by
        have := dval_strictMono hvu ha hlt
        omega
      have h1' := abs_T_le_inv_two hvu hm hr ha hda hab
      have h2' := abs_T_le_inv_three hvu hm hr hc hdc3 hcd
      have hsub_lt : |T u v m r a b - T u v m r c d| < 1 := by
        have htri : |T u v m r a b - T u v m r c d| ≤ |T u v m r a b| + |T u v m r c d| :=
          abs_sub _ _
        linarith
      have hTeq : T u v m r a b = T u v m r c d := eq_of_fract_eq_of_abs_sub_lt_one hsub_lt hf'
      have hQeq : Q u v m a b = Q u v m c d := by
        have := congrArg abs hTeq
        rwa [abs_T_eq_Q hvu hm hr ha hab, abs_T_eq_Q hvu hm hr hc hcd] at this
      exact ordered_Q_elim h1 h2 h3 hvu hm hgcd hmax ha hda hab hcd hlt hQeq
  rcases le_or_gt j s with hjs | hsj
  · exact hordered j k s t hge2_1.1 hge2_1.2.1 hge2_1.2.2 hge2_2.1 hge2_2.2.1 hge2_2.2.2
      hjs hne hfract
  · exact hordered s t j k hge2_2.1 hge2_2.2.1 hge2_2.2.2 hge2_1.1 hge2_1.2.1 hge2_1.2.2
      hsj.le (Ne.symm hne) hfract.symm

end OMA.R_oeis_a262136_R1_H2_R1
