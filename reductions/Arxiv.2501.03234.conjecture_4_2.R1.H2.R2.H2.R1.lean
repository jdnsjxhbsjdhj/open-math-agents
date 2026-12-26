import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2
import Mathlib

-- Reduction Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H2.R1
-- Credit: @bigdegenenergy

/-!
Cotangent head-tail reduction for primes `p >= 100000` with `p % 3 = 2`

Using `inverse_decomposition` from the parent reduction, the target inequality
`p + 1 < 2 * R(p)` for primes `p >= 100000` with `p % 3 = 2` is equivalent to
`2 * p < S(p)`.

This file proves the exact discrete Fourier / cotangent representation of `S(p)`
for every odd prime `p = 2 * M + 1`:

  `S(2 * M + 1) = (2 / (2 * M + 1)) * sum_{K < M} cot(pi * (2 * K + 1) / (2 * p)) *`
  `                 sum_{s < M} cot(pi * (2 * K + 1) * (2 * s + 1) / (2 * p))`.

Separating the `K = 0` head term from the `1 <= K < M` tail reduces the target to
three clean, load-bearing components:
* `H1`: logarithmic lower bound `(4 / pi^2) * p * log p` on the `K = 0` head term;
* `H2`: cotangent-to-tangent reciprocity lower bound for each `1 <= K < M`;
* `H3`: effective weighted tangent-sum lower bound `pi / 2 - log p / pi` on the tail.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1

open Finset

/-- Main cotangent head term exceeds `(4 / pi^2) * (2 * M + 1) * log (2 * M + 1)`. -/
def H1 : Prop :=
  ∀ M : ℕ, 50000 ≤ M →
    (4 / Real.pi ^ 2) * ((2 * M + 1 : ℕ) : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) <
      (2 / ((2 * M + 1 : ℕ) : ℝ)) * Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ Finset.range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))

/-- Cotangent-to-tangent reciprocity lower bound for each `1 <= K < M`. -/
def H2 : Prop :=
  ∀ M K : ℕ, 1 ≤ K → K < M →
    (((2 * M + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) *
        (∑ j ∈ Finset.range K,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) ≤
      ∑ s ∈ Finset.range M,
        Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))

/-- Effective lower bound on the weighted tangent remainder for primes `p >= 100000`, `p % 3 = 2`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p → p % 3 = 2 →
    Real.pi / 2 - Real.log (p : ℝ) / Real.pi ≤
      ∑ K ∈ Finset.Ico 1 (p / 2),
        ((Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)))) *
        (∑ j ∈ Finset.range K,
          Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) /
        ((2 * K + 1 : ℕ) : ℝ) ^ 2

section Proof

private theorem refl_aux {p h j : ℕ} (hp : p.Prime)
    (hh : h ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  obtain ⟨hh1, hhp⟩ := mem_Ico.mp hh
  obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact absurd (Nat.le_of_dvd hh1 hd) (by omega)
    · exact absurd (Nat.le_of_dvd hj1 hd) (by omega)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by rw [← add_mul, Nat.sub_add_cancel hhp.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  have key : p * (q1 + q2) + (h * j % p + (p - h) * j % p) = p * j := by
    linarith [hsum, e1, e2]
  have hlt : q1 + q2 < j := by
    by_contra hc; rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc; rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

private theorem S_eq_floor_sum {p : ℕ} (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  have href : ∀ g : ℕ → ℤ, ∑ h ∈ Ico 1 p, g h = ∑ h ∈ Ico 1 p, g (p - h) := by
    intro g
    rw [Finset.sum_Ico_reflect g 1 (by omega)]
    congr 1; ext x; simp only [mem_Ico]; omega
  rw [href]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro j hj
  have hfl : ⌊(((p - a : ℕ) : ℚ) * (j : ℚ)) / (p : ℚ)⌋₊ = (p - a) * j / p := by
    rw [← Nat.cast_mul, Nat.floor_div_eq_div]
  rw [hfl]
  have hr := refl_aux hp ha hj
  have he : j + 1 + (p - a) * j / p = a * j / p + 2 * ((p - a) * j / p + 1) := by omega
  rw [he, pow_add, pow_mul]
  simp

private theorem row_even_zero {p a : ℕ} (hp : p.Prime) (ha : a ∈ Ico 1 p) (he : Even a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) = 0 := by
  have href : ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ) ^ (a * j / p)) 1 (by omega)]
    congr 1; ext x; simp only [mem_Ico]; omega
  have hneg : ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) =
      -(∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hr := refl_aux hp hj ha
    rw [mul_comm (p - j) a, mul_comm j a] at hr
    obtain ⟨b, hb⟩ := he
    have ha1 : 1 ≤ a := (mem_Ico.mp ha).1
    have hpow : (-1 : ℤ) ^ (a * (p - j) / p) * (-1 : ℤ) ^ (a * j / p) = -1 := by
      rw [← pow_add, show a * (p - j) / p + a * j / p = 2 * (b - 1) + 1 by omega,
        pow_succ, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℤ (a * j / p) with h | h <;> simp [h] at hpow ⊢ <;> omega
  omega

private theorem split_Ico_odd_even {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ a ∈ Ico 1 (2 * M + 1), f a =
      (∑ s ∈ range M, f (2 * s + 1)) + ∑ s ∈ range M, f (2 * s + 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih,
      sum_range_succ, sum_range_succ]
    ac_rfl

private theorem floor_sign_odd {M s j : ℕ} :
    (-1 : ℤ) ^ ((2 * s + 1) * j / (2 * M + 1)) =
      (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % (2 * M + 1)) := by
  set p := 2 * M + 1
  set a := 2 * s + 1
  have hodd_p : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow ⟨M, rfl⟩
  have hodd_a : (-1 : ℤ) ^ a = -1 := Odd.neg_one_pow ⟨s, rfl⟩
  have hprod : (-1 : ℤ) ^ (a * j / p) * (-1 : ℤ) ^ (a * j % p) = (-1 : ℤ) ^ j := calc
    _ = ((-1 : ℤ) ^ p) ^ (a * j / p) * (-1 : ℤ) ^ (a * j % p) := by rw [hodd_p]
    _ = (-1 : ℤ) ^ (p * (a * j / p) + a * j % p) := by rw [← pow_mul, ← pow_add]
    _ = (-1 : ℤ) ^ (a * j) := by rw [Nat.div_add_mod]
    _ = ((-1 : ℤ) ^ a) ^ j := by rw [pow_mul]
    _ = (-1 : ℤ) ^ j := by rw [hodd_a]
  rcases neg_one_pow_eq_or ℤ (a * j % p) with h | h <;> rw [h] at hprod ⊢ <;> linarith

private theorem S_eq_odd_mod_sum {M : ℕ} (hp : (2 * M + 1).Prime) :
    Arxiv.«2501.03234».S (2 * M + 1) =
      ∑ s ∈ range M, ∑ j ∈ Ico 1 (2 * M + 1),
        (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % (2 * M + 1)) := by
  rw [S_eq_floor_sum hp, split_Ico_odd_even]
  have hev : ∑ s ∈ range M, ∑ j ∈ Ico 1 (2 * M + 1),
      (-1 : ℤ) ^ ((2 * s + 2) * j / (2 * M + 1)) = 0 := by
    apply sum_eq_zero
    intro s hs
    have hs' := mem_range.mp hs
    exact row_even_zero hp (mem_Ico.mpr ⟨by omega, by omega⟩) ⟨s + 1, by omega⟩
  rw [hev, add_zero]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro j _
  exact floor_sign_odd

private noncomputable def rootOfUnity (p : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))

private theorem rootOfUnity_zero (p : ℕ) : rootOfUnity p 0 = 1 := by
  simp [rootOfUnity]

private theorem rootOfUnity_add (p : ℕ) (m n : ℤ) :
    rootOfUnity p (m + n) = rootOfUnity p m * rootOfUnity p n := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem rootOfUnity_pow (p : ℕ) (m : ℤ) (k : ℕ) :
    (rootOfUnity p m) ^ k = rootOfUnity p (m * k) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem rootOfUnity_mul_p {p : ℕ} (hp : 0 < p) (q : ℤ) :
    rootOfUnity p ((p : ℤ) * q) = 1 := by
  unfold rootOfUnity
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have he : 2 * (Real.pi : ℂ) * Complex.I * (((p : ℤ) * q : ℤ) : ℂ) / (p : ℂ) =
      (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hpC]
  rw [he, Complex.exp_eq_one_iff]
  exact ⟨q, rfl⟩

private theorem rootOfUnity_mod {p : ℕ} (hp : 0 < p) (k a : ℕ) :
    rootOfUnity p ((k : ℤ) * ((a % p : ℕ) : ℤ)) = rootOfUnity p ((k : ℤ) * (a : ℤ)) := by
  have hd : (a : ℤ) = (a % p : ℕ) + (p : ℤ) * (a / p : ℕ) := by
    have h := Nat.mod_add_div a p
    exact_mod_cast h.symm
  have he : (k : ℤ) * (a : ℤ) = (k : ℤ) * ((a % p : ℕ) : ℤ) + (p : ℤ) * ((k : ℤ) * (a / p : ℕ)) := by
    rw [hd]; ring
  rw [he, rootOfUnity_add, rootOfUnity_mul_p hp, mul_one]

private theorem rootOfUnity_eq_one_iff {p : ℕ} (hp : 0 < p) (m : ℤ) :
    rootOfUnity p m = 1 ↔ (p : ℤ) ∣ m := by
  unfold rootOfUnity
  rw [Complex.exp_eq_one_iff]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (m : ℂ) / (p : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (p : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
    have h2 : (m : ℂ) = ((p : ℤ) * n : ℤ) := by
      push_cast
      exact (div_eq_iff hpC).mp h1 |>.trans (mul_comm _ _)
    exact ⟨n, Int.cast_injective h2⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast; field_simp [hpC]

private theorem orthog_rootOfUnity {p : ℕ} (hp : 0 < p) {u v : ℕ}
    (hu : u < p) (hv : v < p) :
    ∑ k ∈ range p, rootOfUnity p ((k : ℤ) * ((u : ℤ) - (v : ℤ))) =
      if u = v then (p : ℂ) else 0 := by
  by_cases huv : u = v
  · subst huv
    simp [rootOfUnity_zero]
  · rw [if_neg huv]
    set r := rootOfUnity p ((u : ℤ) - (v : ℤ))
    have hterm : ∀ k ∈ range p, rootOfUnity p ((k : ℤ) * ((u : ℤ) - (v : ℤ))) = r ^ k := by
      intro k _
      rw [rootOfUnity_pow, mul_comm]
    rw [sum_congr rfl hterm]
    have hr1 : r ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (rootOfUnity_eq_one_iff hp _).mp h
      have hne : (u : ℤ) - (v : ℤ) ≠ 0 := by omega
      have hn0 : n ≠ 0 := by intro h0; rw [h0, mul_zero] at hn; exact hne hn
      have habs : (p : ℤ) ≤ |(u : ℤ) - (v : ℤ)| := by
        rw [hn, abs_mul, abs_of_pos (by exact_mod_cast hp)]
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
        nlinarith
      have hlt : |(u : ℤ) - (v : ℤ)| < (p : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      omega
    have hrp : r ^ p = 1 := by
      rw [rootOfUnity_pow, mul_comm]
      exact rootOfUnity_mul_p hp _
    have hmul := geom_sum_mul r p
    rw [hrp, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)

private theorem alt_sum_Ico_odd_zero (M : ℕ) :
    ∑ x ∈ Ico 1 (2 * M + 1), (-1 : ℂ) ^ x = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih]
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring, pow_succ, pow_mul, pow_mul]
    norm_num

private theorem dft_sign (M : ℕ) (m : ℤ) :
    ∑ x ∈ Ico 1 (2 * M + 1), (-1 : ℂ) ^ x * rootOfUnity (2 * M + 1) (m * (x : ℤ)) =
      -Complex.I * Complex.tan ((Real.pi : ℂ) * (m : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) := by
  set p := 2 * M + 1
  have hp : 0 < p := by dsimp [p]; omega
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  by_cases hd : (p : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hd
    have hterm : ∀ x ∈ Ico 1 p,
        (-1 : ℂ) ^ x * rootOfUnity p ((p : ℤ) * q * (x : ℤ)) = (-1 : ℂ) ^ x := by
      intro x _
      rw [mul_assoc, rootOfUnity_mul_p hp, mul_one]
    rw [sum_congr rfl hterm, alt_sum_Ico_odd_zero M]
    have harg : (Real.pi : ℂ) * (((p : ℤ) * q : ℤ) : ℂ) / (p : ℂ) = (q : ℂ) * Real.pi := by
      push_cast; field_simp [hpC]
    rw [harg, Complex.tan_int_mul_pi, mul_zero]
  · set ζ := rootOfUnity p m
    set z := -ζ
    have hterm : ∀ x ∈ Ico 1 p, (-1 : ℂ) ^ x * rootOfUnity p (m * (x : ℤ)) = z ^ x := by
      intro x _
      rw [← rootOfUnity_pow, ← mul_pow, neg_one_mul]
    rw [sum_congr rfl hterm]
    have hzp : z ^ p = -1 := by
      have hodd : (-1 : ℂ) ^ p = -1 := Odd.neg_one_pow ⟨M, rfl⟩
      calc
        z ^ p = ((-1 : ℂ) * ζ) ^ p := by rw [neg_one_mul]
        _ = (-1 : ℂ) ^ p * ζ ^ p := mul_pow _ _ _
        _ = (-1 : ℂ) * rootOfUnity p ((p : ℤ) * m) := by
          rw [hodd, rootOfUnity_pow, mul_comm m (p : ℤ)]
        _ = -1 := by rw [rootOfUnity_mul_p hp, mul_one]
    have hz1 : z ≠ 1 := by
      intro hz
      have hζneg : ζ = -1 := by
        have : -ζ = 1 := hz
        linear_combination -this
      have hsq : rootOfUnity p (2 * m) = 1 := by
        have : rootOfUnity p (2 * m) = ζ * ζ := by
          rw [show (2 * m : ℤ) = m + m by ring, rootOfUnity_add]
        rw [this, hζneg]; norm_num
      obtain ⟨q, hq⟩ := (rootOfUnity_eq_one_iff hp (2 * m)).mp hsq
      have hq2 : (2 : ℤ) ∣ q := by
        have : (2 : ℤ) ∣ (p : ℤ) * q := ⟨m, hq.symm⟩
        have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
          refine ⟨-(M : ℤ), 1, ?_⟩
          dsimp [p]; ring
        exact hcop.dvd_of_dvd_mul_left this
      obtain ⟨r, rfl⟩ := hq2
      apply hd
      exact ⟨r, by linarith⟩
    have hgeom : (∑ x ∈ Ico 1 p, z ^ x) * (1 + ζ) = 1 - ζ := by
      have hg := geom_sum_mul z p
      rw [hzp, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp, pow_zero] at hg
      have h1 : (∑ x ∈ Ico 1 p, z ^ x) * (z - 1) = -1 - z := by linear_combination hg
      have hzdef : z = -ζ := rfl
      rw [hzdef] at h1
      linear_combination -h1
    set θ : ℂ := (Real.pi : ℂ) * (m : ℂ) / (p : ℂ)
    have hζexp : ζ = Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
      unfold ζ rootOfUnity
      rw [← Complex.exp_add]
      congr 1; dsimp [θ]; ring
    have hexp_ne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hinv : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hplus : 1 + ζ = 2 * Complex.exp (θ * Complex.I) * Complex.cos θ := by
      rw [hζexp, Complex.cos]
      have : Complex.exp (-(θ * Complex.I)) = Complex.exp (-θ * Complex.I) := by
        congr 1; ring
      rw [← this]
      linear_combination -hinv
    have hminus : 1 - ζ = -2 * Complex.I * Complex.exp (θ * Complex.I) * Complex.sin θ := by
      rw [hζexp, Complex.sin]
      have : Complex.exp (-(θ * Complex.I)) = Complex.exp (-θ * Complex.I) := by
        congr 1; ring
      rw [← this]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        1 - Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I)
            = -(Complex.I * Complex.I) *
                (Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) -
                  Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I)) := by
              rw [hI2, hinv]; ring
        _ = -2 * Complex.I * Complex.exp (θ * Complex.I) *
              ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I / 2) := by
              ring
    have hplus_ne : 1 + ζ ≠ 0 := by
      intro h0
      apply hz1
      have : z = -ζ := rfl
      linear_combination -h0 + this
    have hcos_ne : Complex.cos θ ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hplus
      exact hplus_ne hplus
    rw [Complex.tan_eq_sin_div_cos]
    apply mul_right_cancel₀ hplus_ne
    rw [hgeom, hplus, hminus]
    field_simp [hcos_ne]

private theorem row_eq_tan_sum {M a : ℕ} (hp : (2 * M + 1).Prime) (ha : a ∈ Ico 1 (2 * M + 1)) :
    ((∑ j ∈ Ico 1 (2 * M + 1), (-1 : ℤ) ^ j * (-1 : ℤ) ^ (a * j % (2 * M + 1)) : ℤ) : ℂ) =
      (1 / ((2 * M + 1 : ℕ) : ℂ)) *
        ∑ k ∈ Ico 1 (2 * M + 1),
          Complex.tan ((Real.pi : ℂ) * (k : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) *
            Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) := by
  set p := 2 * M + 1
  have hp0 : 0 < p := hp.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp0)
  obtain ⟨ha1, hap⟩ := mem_Ico.mp ha
  have hmul_p : (p : ℂ) * ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ (a * j % p) : ℤ) : ℂ) =
      ∑ k ∈ Ico 1 p,
        Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ)) := by
    have h1 : (p : ℂ) * ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ (a * j % p) : ℤ) : ℂ) =
        ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ y * (if a * j % p = y then (p : ℂ) else 0) := by
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
      have hnd : ¬ p ∣ a * j := by
        intro hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact absurd (Nat.le_of_dvd ha1 hd) (by omega)
        · exact absurd (Nat.le_of_dvd hj1 hd) (by omega)
      have hmem : a * j % p ∈ Ico 1 p :=
        mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)), Nat.mod_lt _ hp0⟩
      rw [sum_eq_single (a * j % p)]
      · simp; ring
      · intro y _ hy; simp [Ne.symm hy]
      · intro hnot; exact (hnot hmem).elim
    have h2 : ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ y * (if a * j % p = y then (p : ℂ) else 0) =
        ∑ k ∈ range p,
          (∑ j ∈ Ico 1 p, (-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
          (∑ y ∈ Ico 1 p, (-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) := by
      have hsub : ∀ j ∈ Ico 1 p, ∀ y ∈ Ico 1 p,
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ y * (if a * j % p = y then (p : ℂ) else 0) =
          ∑ k ∈ range p,
            ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
            ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) := by
        intro j _ y hy
        rw [← orthog_rootOfUnity hp0 (Nat.mod_lt _ hp0) (mem_Ico.mp hy).2, mul_sum]
        apply sum_congr rfl
        intro k _
        have hre : rootOfUnity p ((k : ℤ) * (((a * j % p : ℕ) : ℤ) - (y : ℤ))) =
            rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ)) *
              rootOfUnity p ((-(k : ℤ)) * (y : ℤ)) := by
          rw [mul_sub, sub_eq_add_neg, rootOfUnity_add, rootOfUnity_mod hp0 k (a * j)]
          congr 1 <;> [ (congr 1; push_cast; ring); (congr 1; ring) ]
        rw [hre]; ring
      calc
        _ = ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p, ∑ k ∈ range p,
              ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
              ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) :=
          sum_congr rfl fun j hj => sum_congr rfl fun y hy => hsub j hj y hy
        _ = ∑ j ∈ Ico 1 p, ∑ k ∈ range p, ∑ y ∈ Ico 1 p,
              ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
              ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) :=
          sum_congr rfl fun _ _ => sum_comm
        _ = ∑ k ∈ range p, ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
              ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
              ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro k _
          rw [sum_mul]
          apply sum_congr rfl
          intro j _
          rw [mul_sum]
    rw [h1, h2]
    have h3 : ∀ k ∈ range p,
        (∑ j ∈ Ico 1 p, (-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
        (∑ y ∈ Ico 1 p, (-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) =
        Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ)) := by
      intro k _
      rw [dft_sign M ((k : ℤ) * (a : ℤ)), dft_sign M (-(k : ℤ))]
      have hneg : (Real.pi : ℂ) * ((-(k : ℤ) : ℤ) : ℂ) / (p : ℂ) =
          -((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) := by push_cast; ring
      have hmul : (Real.pi : ℂ) * (((k : ℤ) * (a : ℤ) : ℤ) : ℂ) / (p : ℂ) =
          (Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ) := by push_cast; ring
      rw [hneg, hmul, Complex.tan_neg]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
        Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ))) * hI2
    rw [sum_congr rfl h3, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp0]
    simp [Complex.tan_zero]
  rw [← hmul_p]
  field_simp [hpC]

private theorem tan_real_cast (x : ℝ) : (Real.tan x : ℂ) = Complex.tan (x : ℂ) := by
  rw [Real.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos]
  simp [Complex.ofReal_sin, Complex.ofReal_cos]

private theorem S_eq_tan_sum {M : ℕ} (hp : (2 * M + 1).Prime) :
    (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      (1 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Ico 1 (2 * M + 1),
          Real.tan (Real.pi * (k : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) *
            ∑ s ∈ range M,
              Real.tan (Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) := by
  set p := 2 * M + 1
  apply Complex.ofReal_injective
  rw [S_eq_odd_mod_sum hp]
  push_cast
  have hrows : ∑ s ∈ range M,
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % p) : ℤ) : ℂ) =
      ∑ s ∈ range M, (1 / (p : ℂ)) * ∑ k ∈ Ico 1 p,
        Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.tan ((Real.pi : ℂ) * (((2 * s + 1) * k : ℕ) : ℂ) / (p : ℂ)) := by
    apply sum_congr rfl
    intro s hs
    have hs' := mem_range.mp hs
    exact row_eq_tan_sum hp (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hcast : ∀ s ∈ range M,
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % p) : ℤ) : ℂ) =
        ∑ j ∈ Ico 1 p, (-1 : ℂ) ^ j * (-1 : ℂ) ^ ((2 * s + 1) * j % p) := by
    intro s _; push_cast; rfl
  rw [← sum_congr rfl hcast, hrows, ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← mul_sum]
  push_cast
  rfl

private theorem real_tan_pi_sub (x : ℝ) : Real.tan (Real.pi - x) = -Real.tan x := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, div_neg,
    ← Real.tan_eq_sin_div_cos]

private theorem real_tan_odd_pi_div_two_sub (s : ℕ) (x : ℝ) :
    Real.tan ((s : ℝ) * Real.pi + Real.pi / 2 - x) = Real.cot x := by
  have he : (s : ℝ) * Real.pi + Real.pi / 2 - x = (Real.pi / 2 - x) + (s : ℝ) * Real.pi := by ring
  rw [he, Real.tan_add_nat_mul_pi, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]

private theorem S_eq_cot_sum {M : ℕ} (hp : (2 * M + 1).Prime) :
    (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ K ∈ range M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
            ∑ s ∈ range M,
              Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) /
                (2 * ((2 * M + 1 : ℕ) : ℝ))) := by
  set p := 2 * M + 1
  have hpR : (p : ℝ) ≠ 0 := by dsimp [p]; positivity
  rw [S_eq_tan_sum hp]
  let g (k : ℕ) : ℝ :=
    Real.tan (Real.pi * (k : ℝ) / (p : ℝ)) *
      ∑ s ∈ range M, Real.tan (Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ))
  change (1 / (p : ℝ)) * ∑ k ∈ Ico 1 p, g k = _
  have hsplit : ∑ k ∈ Ico 1 p, g k = (∑ k ∈ Ico 1 (M + 1), g k) + ∑ k ∈ Ico (M + 1) p, g k := by
    rw [sum_Ico_consecutive g (by omega : 1 ≤ M + 1) (by dsimp [p]; omega)]
  have hsym : ∀ k ∈ Ico 1 (M + 1), g (p - k) = g k := by
    intro k hk
    have hkp : k ≤ p := by have := (mem_Ico.mp hk).2; dsimp [p]; omega
    dsimp [g]
    have ha1 : Real.pi * ((p - k : ℕ) : ℝ) / (p : ℝ) = Real.pi - Real.pi * (k : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub hkp]; field_simp [hpR]
    rw [ha1, real_tan_pi_sub]
    have hinner : ∑ s ∈ range M, Real.tan (Real.pi * (((2 * s + 1) * (p - k) : ℕ) : ℝ) / (p : ℝ)) =
        -(∑ s ∈ range M, Real.tan (Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ))) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro s _
      have ha2 : Real.pi * (((2 * s + 1) * (p - k) : ℕ) : ℝ) / (p : ℝ) =
          (Real.pi - Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ)) + ((2 * s : ℕ) : ℝ) * Real.pi := by
        rw [Nat.cast_mul, Nat.cast_sub hkp]
        push_cast; field_simp [hpR]; ring
      rw [ha2, Real.tan_add_nat_mul_pi, real_tan_pi_sub]
    rw [hinner]; ring
  have hhi : ∑ k ∈ Ico (M + 1) p, g k = ∑ k ∈ Ico 1 (M + 1), g k := by
    have href := Finset.sum_Ico_reflect g 1 (m := M + 1) (n := p) (by dsimp [p]; omega)
    have he1 : p + 1 - (M + 1) = M + 1 := by dsimp [p]; omega
    have he2 : p + 1 - 1 = p := by omega
    rw [he1, he2] at href
    rw [← href]
    exact sum_congr rfl hsym
  have hreindex : ∑ k ∈ Ico 1 (M + 1), g k =
      ∑ K ∈ range M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (p : ℝ))) := by
    apply Finset.sum_bij (fun k _ => M - k)
    · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro k1 hk1 k2 hk2 he; rw [mem_Ico] at hk1 hk2; omega
    · intro K hK
      rw [mem_range] at hK
      exact ⟨M - K, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_Ico] at hk
      set K := M - k
      have hk_eq : (2 * k : ℕ) + (2 * K + 1) = p := by dsimp [K, p]; omega
      have hkR : 2 * (k : ℝ) = (p : ℝ) - ((2 * K + 1 : ℕ) : ℝ) := by
        have : (2 * (k : ℝ)) + ((2 * K + 1 : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast hk_eq
        linarith
      dsimp [g]
      have ht1 : Real.tan (Real.pi * (k : ℝ) / (p : ℝ)) =
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) := by
        have ha : Real.pi * (k : ℝ) / (p : ℝ) =
            Real.pi / 2 - Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) := by
          field_simp [hpR]; nlinarith [hkR]
        rw [ha, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]
      rw [ht1]
      congr 1
      apply sum_congr rfl
      intro s _
      have ha2 : Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ) =
          (s : ℝ) * Real.pi + Real.pi / 2 -
            Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (p : ℝ)) := by
        push_cast at hkR ⊢
        field_simp [hpR]
        nlinarith [hkR]
      rw [ha2, real_tan_odd_pi_div_two_sub s]
  rw [hsplit, hhi, ← two_mul, hreindex]
  ring

private theorem cot_nonneg_of_Ioo {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi / 2) :
    0 ≤ Real.cot x := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩).le
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).le

end Proof

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2.H2 := by
  intro h1 h2 h3 p hp hbig hmod
  have hprime : p.Prime := Fact.out
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  set M := p / 2
  have hp_eq : 2 * M + 1 = p := by
    have := Nat.odd_iff.mp hodd
    have := Nat.mod_add_div p 2
    omega
  have hM50 : 50000 ≤ M := by omega
  have hpM : (2 * M + 1).Prime := by rwa [hp_eq]
  have hcot := S_eq_cot_sum hpM
  have hsplit : ∑ K ∈ range M,
      Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) /
            (2 * ((2 * M + 1 : ℕ) : ℝ))) =
      Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) +
      ∑ K ∈ Ico 1 M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) /
              (2 * ((2 * M + 1 : ℕ) : ℝ))) := by
    rw [← sum_range_add_sum_Ico _ (show 1 ≤ M by omega), sum_range_one]
    simp
  rw [hsplit, mul_add] at hcot
  have hhead : (4 / Real.pi ^ 2) * ((2 * M + 1 : ℕ) : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) <
      (2 / ((2 * M + 1 : ℕ) : ℝ)) * (Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) := by
    have h1' := h1 M hM50
    linarith [mul_assoc (2 / ((2 * M + 1 : ℕ) : ℝ))
      (Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))))
      (∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))))]
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
  have htail_step : ∀ K ∈ Ico 1 M,
      (4 * (p : ℝ) / Real.pi) *
        (((Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)))) *
        (∑ j ∈ range K,
          Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) /
        ((2 * K + 1 : ℕ) : ℝ) ^ 2) ≤
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) /
              (2 * ((2 * M + 1 : ℕ) : ℝ)))) := by
    intro K hK
    obtain ⟨hK1, hKM⟩ := mem_Ico.mp hK
    have hK_pos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
    have harg_pos : 0 < Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) := by positivity
    have harg_lt : Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hlt : ((2 * K + 1 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 * K + 1 < p by omega)
      nlinarith [Real.pi_pos]
    have hcot_nn : 0 ≤ Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) :=
      cot_nonneg_of_Ioo harg_pos harg_lt
    have hrec := h2 M K hK1 hKM
    rw [hp_eq] at hrec ⊢
    have hmul := mul_le_mul_of_nonneg_left hrec
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ)) hcot_nn)
    have halg : (4 * (p : ℝ) / Real.pi) *
        (((Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)))) *
        (∑ j ∈ range K,
          Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) /
        ((2 * K + 1 : ℕ) : ℝ) ^ 2) =
        (2 / (p : ℝ) * Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)))) *
          ((p : ℝ) / ((2 * K + 1 : ℕ) : ℝ) *
            ∑ j ∈ range K,
              Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) := by
      field_simp [ne_of_gt hpR_pos, ne_of_gt hK_pos, Real.pi_ne_zero]
      ring
    rw [halg]
    simpa only [mul_assoc] using hmul
  have htail_sum := sum_le_sum htail_step
  rw [← mul_sum, ← mul_sum] at htail_sum
  have h3' := h3 p hprime hbig hmod
  have htail_lb : (4 * (p : ℝ) / Real.pi) * (Real.pi / 2 - Real.log (p : ℝ) / Real.pi) ≤
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
            ∑ s ∈ range M,
              Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) /
                (2 * ((2 * M + 1 : ℕ) : ℝ))) :=
    (mul_le_mul_of_nonneg_left h3' (by positivity : (0 : ℝ) ≤ 4 * (p : ℝ) / Real.pi)).trans htail_sum
  rw [hp_eq] at hcot hhead htail_lb
  have hcancel : (4 / Real.pi ^ 2) * (p : ℝ) * Real.log (p : ℝ) +
      (4 * (p : ℝ) / Real.pi) * (Real.pi / 2 - Real.log (p : ℝ) / Real.pi) = 2 * (p : ℝ) := by
    field_simp [Real.pi_ne_zero]
    ring
  have hS_real : 2 * (p : ℝ) < (Arxiv.«2501.03234».S p : ℝ) := by
    linarith [hcot, hhead, htail_lb, hcancel]
  have hS_int : 2 * (p : ℤ) < Arxiv.«2501.03234».S p := by exact_mod_cast hS_real
  have hid := OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2.inverse_decomposition (p := p) hodd (by omega)
  have hne1 : p % 3 ≠ 1 := by omega
  simp only [if_neg hne1, add_zero] at hid
  linarith only [hS_int, hid]

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1
