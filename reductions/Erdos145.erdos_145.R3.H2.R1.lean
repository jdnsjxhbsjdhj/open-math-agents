import OMAReductions.R_Erdos145_erdos_145_R3
import Mathlib

/-!
Decomposition of arbitrary integer squarefree-gap moments into a large-prime-square
witness part and a smooth-witnessed dyadic residual.

For each exponent m >= 2, gaps containing a multiple of p^2 with
(s (n+1) - s n)^m * (floor (log2 p) + 1) <= p are handled unconditionally by H1.
The remaining gaps have every interior non-squarefree integer divisible by p^2 for
some prime p < (2^(k+1))^m * (floor (log2 p) + 1), pack into smooth-covered
squarefree-free intervals via H2, and sum geometrically under H3.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1

open Filter Finset Erdos145 Classical
open scoped Topology BigOperators

/-- Unconditional large prime-square witness bound for every integer moment m >= 2. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ y : ℝ, 0 ≤ y →
    let large (n : ℕ) : Prop :=
      ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
        (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p
    ∑ n ∈ ((A y).filter (fun n => s (n + 1) ≤ ⌊y⌋₊)).filter large,
      ((s (n + 1) - s n : ℕ) : ℝ) ^ m ≤ 8 * y

/-- Dyadic packing of non-large-witnessed gaps into smoothly-covered non-squarefree intervals. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, 1 ≤ x → ∀ k : ℕ,
    let large (n : ℕ) : Prop :=
      ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
        (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    2 ^ k * ((A x).filter (fun n => ¬ large n ∧ Nat.log 2 (s (n + 1) - s n) = k)).card ≤
      2 * smoothBad.card

/-- Uniform dyadic decay of smoothly-covered non-squarefree intervals. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

private lemma cast_gap (n : ℕ) :
    ((s (n + 1) - s n : ℕ) : ℝ) = (s (n + 1) - s n : ℝ) :=
  Nat.cast_sub ((Nat.nth_strictMono Nat.squarefree_infinite).monotone (Nat.le_succ n))

/-- Every squarefree gap starting at or below x is completed by 2x via Bertrand's postulate. -/
private lemma next_le_double {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ A x) :
    s (n + 1) ≤ ⌊2 * x⌋₊ := by
  have hfloor : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
  have hleft : s n ≤ ⌊x⌋₊ := (mem_Icc.mp (mem_preimage.mp hn)).2
  have hnext : s (n + 1) ≤ p := by
    by_contra! h
    have hback : p ≤ s n := Nat.le_nth_of_lt_nth_succ h hp.squarefree
    omega
  apply (Nat.le_floor_iff (by linarith : 0 ≤ 2 * x)).2
  have hnat := hnext.trans hle
  have hreal : (s (n + 1) : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
  linarith [Nat.floor_le (by linarith : 0 ≤ x)]

theorem main : H1 → H2 → H3 → OMA.R_Erdos145_erdos_145_R3.H2 := by
  intro hLarge hPack hSmooth m hm
  obtain ⟨C, hC, hEv⟩ := hSmooth m hm
  refine ⟨16 + 4 * (2 : ℝ) ^ m * C, by positivity, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpos : (0 : ℝ) < x := by linarith
  let g (n : ℕ) : ℕ := s (n + 1) - s n
  let large (n : ℕ) : Prop :=
    ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
      (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p
  let bin (n : ℕ) : ℕ := Nat.log 2 (g n)
  let R := (A x).filter (fun n => ¬ large n)
  let L := (A x).filter large
  have hsub : L ⊆ ((A (2 * x)).filter (fun n => s (n + 1) ≤ ⌊2 * x⌋₊)).filter large := by
    intro n hn
    obtain ⟨hnA, hnL⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, next_le_double hx1 hnA⟩, hnL⟩
    apply mem_preimage.mpr
    exact mem_Icc.mpr ⟨Nat.zero_le _, ((mem_Icc.mp (mem_preimage.mp hnA)).2).trans
      (Nat.floor_mono (by linarith : x ≤ 2 * x))⟩
  have hLargeSum : ∑ n ∈ L, ((g n : ℕ) : ℝ) ^ m ≤ 16 * x := by
    calc
      ∑ n ∈ L, ((g n : ℕ) : ℝ) ^ m
          ≤ ∑ n ∈ ((A (2 * x)).filter (fun n => s (n + 1) ≤ ⌊2 * x⌋₊)).filter large,
              ((g n : ℕ) : ℝ) ^ m :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 8 * (2 * x) := hLarge m hm (2 * x) (by linarith)
      _ = 16 * x := by ring
  have hBlock (k : ℕ) :
      ∑ n ∈ R.filter (fun n => bin n = k), ((g n : ℕ) : ℝ) ^ m ≤
        (2 * (2 : ℝ) ^ m * C * x) * ((1 / 2 : ℝ) ^ k) := by
    let S := (A x).filter (fun n => ¬ large n ∧ bin n = k)
    have hSeq : R.filter (fun n => bin n = k) = S := by
      ext n
      simp only [R, S, mem_filter, and_assoc]
    rw [hSeq]
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    have hp : (2 : ℝ) ^ k * (S.card : ℝ) ≤ 2 * (smoothBad.card : ℝ) := by
      exact_mod_cast hPack m hm x hx1 k
    have hs : ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x := hx k
    have hscaled : ((2 : ℝ) * (2 : ℝ) ^ m) ^ k * (S.card : ℝ) ≤ 2 * C * x := by
      rw [mul_pow]
      have h1 := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ k by positivity)
      linarith only [h1, hs]
    have hterm : ∀ n ∈ S, ((g n : ℕ) : ℝ) ^ m ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k := by
      intro n hn
      have hk : Nat.log 2 (g n) = k := (mem_filter.mp hn).2.2
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g n)
      rw [hk, pow_succ] at hlt
      have hle : ((g n : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * 2 := by exact_mod_cast hlt.le
      calc
        ((g n : ℕ) : ℝ) ^ m ≤ ((2 : ℝ) ^ k * 2) ^ m := pow_le_pow_left₀ (by positivity) hle m
        _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
          ring
    calc
      ∑ n ∈ S, ((g n : ℕ) : ℝ) ^ m
          ≤ ∑ _n ∈ S, (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k := sum_le_sum hterm
      _ = (S.card : ℝ) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k) := by rw [sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k) * (((2 : ℝ) * (2 : ℝ) ^ m) ^ k * (S.card : ℝ)) := by
        rw [mul_pow, div_pow, one_pow]
        field_simp
      _ ≤ ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k) * (2 * C * x) :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = (2 * (2 : ℝ) ^ m * C * x) * ((1 / 2 : ℝ) ^ k) := by ring
  have hResSum : ∑ n ∈ R, ((g n : ℕ) : ℝ) ^ m ≤ 4 * (2 : ℝ) ^ m * C * x := by
    let T := R.image bin
    have htot := sum_le_sum (s := T) (fun k _ => hBlock k)
    rw [sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem bin hn), ← mul_sum] at htot
    have hgeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum T (fun i _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] at hgeom
    calc
      ∑ n ∈ R, ((g n : ℕ) : ℝ) ^ m
          ≤ (2 * (2 : ℝ) ^ m * C * x) * (1 - (1 / 2 : ℝ))⁻¹ :=
            htot.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ = 4 * (2 : ℝ) ^ m * C * x := by ring
  have hSplit :
      ∑ n ∈ A x, ((g n : ℕ) : ℝ) ^ m =
        ∑ n ∈ L, ((g n : ℕ) : ℝ) ^ m + ∑ n ∈ R, ((g n : ℕ) : ℝ) ^ m := by
    exact (sum_filter_add_sum_filter_not (A x) large (fun n => ((g n : ℕ) : ℝ) ^ m)).symm
  have hTotal : ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ m ≤ (16 + 4 * (2 : ℝ) ^ m * C) * x := by
    simp_rw [← cast_gap]
    change ∑ n ∈ A x, ((g n : ℕ) : ℝ) ^ m ≤ _
    linarith only [hSplit, hLargeSum, hResSum]
  calc
    1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ m
        ≤ 1 / x * ((16 + 4 * (2 : ℝ) ^ m * C) * x) :=
          mul_le_mul_of_nonneg_left hTotal (by positivity)
    _ = 16 + 4 * (2 : ℝ) ^ m * C := by field_simp

end OMA.R_Erdos145_erdos_145_R3_H2_R1
