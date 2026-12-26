import OMAReductions.R_mo_466230_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Discrete Circle Method Reduction of Binary Twin-Prime Sums mod 6

We decompose `OMA.R_mo_466230_R1.H2` (for every `m > 4204` with `m % 6 = 4`, either `m` or
`m - 6` is a sum of two lower twin primes) into four hypotheses via exact discrete Fourier
orthogonality on `ZMod (N + 1)` with logarithmic major arcs `Q(N) = ⌊(log N)^2⌋₊`:

* `H1`: Finite binary verification for `4204 < m ≤ 30004` with `m % 6 = 4`.
* `H2`: Unconditional convergence and uniform positivity (`4 ≤ S4 m`) of the 4-tuple
  Hardy-Littlewood singular series `S4 m` for every `m % 6 = 4`.
* `H3`: Logarithmic major-arc lower bound for the pair `(m, m - 6)` when `30004 < m`, `m % 6 = 4`.
* `H4`: Minor-arc cancellation bound for the pair `(m, m - 6)` when `30004 < m`, `m % 6 = 4`.
-/

namespace OMA.R_mo_466230_R1_H2_R1

open Finset Real Complex

/-- Finite binary twin-prime sums for `4204 < m ≤ 30004`, `m % 6 = 4`. -/
def H1 : Prop :=
  ∀ m : ℕ, 4204 < m → m ≤ 30004 → m % 6 = 4 →
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m

/-- Convergence and uniform lower bound `4 ≤ S4 m` for the 4-tuple Hardy-Littlewood singular
series of `(n, n + 2, m - n, m - n + 2)` when `m % 6 = 4`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 6 = 4 →
    let f (p : Nat.Primes) : ℝ :=
      if 5 ≤ (p : ℕ) then
        (1 - (({0, (p : ℕ) - 2, m % (p : ℕ), (m + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 4
      else 1
    Multipliable f ∧ (4 : ℝ) ≤ (27 / 2 : ℝ) * ∏' p : Nat.Primes, f p

/-- Discrete circle-method logarithmic major-arc lower bound for the pair `(m, m - 6)`. -/
def H3 : Prop :=
  ∀ m : ℕ, 30004 < m → m % 6 = 4 →
    let S4 (N : ℕ) : ℝ :=
      (27 / 2 : ℝ) * ∏' p : Nat.Primes,
        if 5 ≤ (p : ℕ) then
          (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
            (1 - 1 / (p : ℝ)) ^ 4
        else 1
    let isMaj (N a : ℕ) : Prop :=
      let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
      ∃ q ∈ Icc 1 Q, ∃ b ∈ Icc 0 q, Nat.Coprime b q ∧
        |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)
    let T (N a : ℕ) : ℝ :=
      let S : ℂ := ∑ n ∈ range (N + 1),
        ((if n.Prime ∧ (n + 2).Prime then (Real.log (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))
      (S ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ))).re /
        ((N + 1 : ℕ) : ℝ)
    (1 / 2 : ℝ) * (S4 m * (m : ℝ) + S4 (m - 6) * ((m - 6 : ℕ) : ℝ)) ≤
      (∑ a ∈ (range (m + 1)).filter (isMaj m), T m a) +
      (∑ a ∈ (range (m - 6 + 1)).filter (isMaj (m - 6)), T (m - 6) a)

/-- Discrete circle-method minor-arc cancellation bound for the pair `(m, m - 6)`. -/
def H4 : Prop :=
  ∀ m : ℕ, 30004 < m → m % 6 = 4 →
    let S4 (N : ℕ) : ℝ :=
      (27 / 2 : ℝ) * ∏' p : Nat.Primes,
        if 5 ≤ (p : ℕ) then
          (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
            (1 - 1 / (p : ℝ)) ^ 4
        else 1
    let isMaj (N a : ℕ) : Prop :=
      let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
      ∃ q ∈ Icc 1 Q, ∃ b ∈ Icc 0 q, Nat.Coprime b q ∧
        |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)
    let T (N a : ℕ) : ℝ :=
      let S : ℂ := ∑ n ∈ range (N + 1),
        ((if n.Prime ∧ (n + 2).Prime then (Real.log (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))
      (S ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ))).re /
        ((N + 1 : ℕ) : ℝ)
    |(∑ a ∈ (range (m + 1)).filter (fun a => ¬ isMaj m a), T m a) +
      (∑ a ∈ (range (m - 6 + 1)).filter (fun a => ¬ isMaj (m - 6) a), T (m - 6) a)| ≤
      (9 / 20 : ℝ) * (S4 m * (m : ℝ) + S4 (m - 6) * ((m - 6 : ℕ) : ℝ))

lemma geom_root_orthog (N : ℕ) (k : ℤ) (hklo : -(N : ℤ) ≤ k) (hkhi : k ≤ (N : ℤ)) :
    (∑ a ∈ range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / ((N + 1 : ℕ) : ℂ))) =
      if k = 0 then ((N + 1 : ℕ) : ℂ) else 0 := by
  split_ifs with hk0
  · subst hk0
    simp
  · let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((N + 1 : ℕ) : ℂ))
    have hpow : ∀ a : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / ((N + 1 : ℕ) : ℂ)) = z ^ a := by
      intro a
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · norm_num
          · exact_mod_cast Real.pi_ne_zero
        · exact Complex.I_ne_zero
      have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have hdiv : (k : ℂ) / ((N + 1 : ℕ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc
          2 * ↑Real.pi * Complex.I * (↑k / ↑(N + 1))
              = 2 * ↑Real.pi * Complex.I * ↑k / ↑(N + 1) := by ring
          _ = ↑n * (2 * ↑Real.pi * Complex.I) := hn
          _ = 2 * ↑Real.pi * Complex.I * ↑n := by ring
      have hmul : (k : ℂ) = (n : ℂ) * ((N + 1 : ℕ) : ℂ) := (div_eq_iff hN1).mp hdiv
      have hkz : k = n * ((N + 1 : ℕ) : ℤ) := by
        exact_mod_cast hmul
      have hkz' : k = n * ((N : ℤ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hkz
      have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
      have hne0 : n ≠ 0 := by
        intro hn0
        subst hn0
        simp at hkz'
        exact hk0 hkz'
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have : n ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ n := by omega
        nlinarith
    have hz_pow : z ^ (N + 1) = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have hexp : ((N + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / ((N + 1 : ℕ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN1]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [geom_sum_eq hz_ne, hz_pow, sub_self, zero_div]

lemma discrete_fourier_conv (N : ℕ) (w : ℕ → ℝ) :
    (∑ a ∈ range (N + 1),
      ((∑ n ∈ range (N + 1), (w n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))) ^ 2 *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ))).re /
      ((N + 1 : ℕ) : ℝ)) =
    ∑ n ∈ range (N + 1), w n * w (N - n) := by
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hN1_pos.ne'
  have hsum_c :
      (∑ a ∈ range (N + 1),
        (∑ n ∈ range (N + 1), (w n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ))) =
      ((N + 1 : ℕ) : ℂ) * ∑ n ∈ range (N + 1), ((w n * w (N - n) : ℝ) : ℂ) := by
    have hstep1 : ∀ a : ℕ,
        (∑ n ∈ range (N + 1), (w n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ)) =
        ∑ p ∈ range (N + 1), ∑ q ∈ range (N + 1),
          ((w p * w q : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((p : ℤ) + (q : ℤ) - (N : ℤ) : ℤ) : ℂ) /
              ((N + 1 : ℕ) : ℂ)) := by
      intro a
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Complex.ofReal_mul]
      have hexp :
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * ↑p / ↑(N + 1)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * ↑q / ↑(N + 1)) *
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑N / ↑(N + 1)) =
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * (↑p + ↑q - ↑N) / ↑(N + 1)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      calc
        (w p : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * ↑p / ↑(N + 1)) *
            ((w q : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * ↑q / ↑(N + 1))) *
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑N / ↑(N + 1))
            = (w p : ℂ) * (w q : ℂ) *
                (Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * ↑p / ↑(N + 1)) *
                  Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * ↑q / ↑(N + 1)) *
                  Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑N / ↑(N + 1))) := by ring
        _ = (w p : ℂ) * (w q : ℂ) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * (↑p + ↑q - ↑N) / ↑(N + 1)) := by
              rw [hexp]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ range (N + 1),
        (∑ a ∈ range (N + 1), ∑ q ∈ range (N + 1),
          ((w p * w q : ℝ) : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * (((p : ℤ) + (q : ℤ) - (N : ℤ) : ℤ) : ℂ) /
              ((N + 1 : ℕ) : ℂ))) =
        ((N + 1 : ℕ) : ℂ) * ((w p * w (N - p) : ℝ) : ℂ) := by
      intro p hp
      rw [Finset.mem_range] at hp
      rw [Finset.sum_comm]
      have hterm : ∀ q ∈ range (N + 1),
          (∑ a ∈ range (N + 1),
            ((w p * w q : ℝ) : ℂ) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑a * (((p : ℤ) + (q : ℤ) - (N : ℤ) : ℤ) : ℂ) /
                ((N + 1 : ℕ) : ℂ))) =
          if q = N - p then ((w p * w q : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) else 0 := by
        intro q hq
        rw [Finset.mem_range] at hq
        rw [← Finset.mul_sum]
        rw [geom_root_orthog N ((p : ℤ) + (q : ℤ) - (N : ℤ)) (by omega) (by omega)]
        have hiff : ((p : ℤ) + (q : ℤ) - (N : ℤ) = 0) ↔ q = N - p := by omega
        simp [hiff]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : N - p ∈ range (N + 1) := by
        rw [Finset.mem_range]
        omega
      simp [hmem, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [← Finset.sum_div]
  have hre :
      (∑ a ∈ range (N + 1),
        ((∑ n ∈ range (N + 1), (w n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))) ^ 2 *
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ))).re) =
      ((N + 1 : ℕ) : ℝ) * ∑ n ∈ range (N + 1), w n * w (N - n) := by
    have h1 := congrArg Complex.re hsum_c
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, sub_zero, zero_mul] at h1
    simpa using h1
  rw [hre, mul_div_cancel_left₀ _ hN1_ne]

lemma exists_twin_of_conv_pos (N : ℕ)
    (hpos : (0 : ℝ) < ∑ n ∈ range (N + 1),
      (if n.Prime ∧ (n + 2).Prime then (Real.log (n : ℝ)) ^ 2 else 0) *
      (if (N - n).Prime ∧ (N - n + 2).Prime then (Real.log ((N - n : ℕ) : ℝ)) ^ 2 else 0)) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = N := by
  by_contra hnone
  push Not at hnone
  have hzero :
      (∑ n ∈ range (N + 1),
        (if n.Prime ∧ (n + 2).Prime then (Real.log (n : ℝ)) ^ 2 else 0) *
        (if (N - n).Prime ∧ (N - n + 2).Prime then (Real.log ((N - n : ℕ) : ℝ)) ^ 2 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    by_cases h1 : n.Prime ∧ (n + 2).Prime
    · by_cases h2 : (N - n).Prime ∧ (N - n + 2).Prime
      · exact False.elim (hnone n (N - n) h1.1 h1.2 h2.1 h2.2 (by omega))
      · simp [h2]
    · simp [h1]
  linarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_466230_R1.H2 := by
  intro h1 h2 h3 h4 m hm4204 hm6
  by_cases hle : m ≤ 30004
  · exact Or.inl (h1 m hm4204 hle hm6)
  · have hm30 : 30004 < m := by omega
    have hm6' : (m - 6) % 6 = 4 := by omega
    let S4 (N : ℕ) : ℝ :=
      (27 / 2 : ℝ) * ∏' p : Nat.Primes,
        if 5 ≤ (p : ℕ) then
          (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
            (1 - 1 / (p : ℝ)) ^ 4
        else 1
    let isMaj (N a : ℕ) : Prop :=
      let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
      ∃ q ∈ Icc 1 Q, ∃ b ∈ Icc 0 q, Nat.Coprime b q ∧
        |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)
    let T (N a : ℕ) : ℝ :=
      let S : ℂ := ∑ n ∈ range (N + 1),
        ((if n.Prime ∧ (n + 2).Prime then (Real.log (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))
      (S ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / ((N + 1 : ℕ) : ℂ))).re /
        ((N + 1 : ℕ) : ℝ)
    let w (n : ℕ) : ℝ := if n.Prime ∧ (n + 2).Prime then (Real.log (n : ℝ)) ^ 2 else 0
    have hS4_m : (4 : ℝ) ≤ S4 m := (h2 m hm6).2
    have hS4_m6 : (4 : ℝ) ≤ S4 (m - 6) := (h2 (m - 6) hm6').2
    have hmaj : (1 / 2 : ℝ) * (S4 m * (m : ℝ) + S4 (m - 6) * ((m - 6 : ℕ) : ℝ)) ≤
        (∑ a ∈ (range (m + 1)).filter (isMaj m), T m a) +
        (∑ a ∈ (range (m - 6 + 1)).filter (isMaj (m - 6)), T (m - 6) a) := h3 m hm30 hm6
    have hmin : |(∑ a ∈ (range (m + 1)).filter (fun a => ¬ isMaj m a), T m a) +
        (∑ a ∈ (range (m - 6 + 1)).filter (fun a => ¬ isMaj (m - 6) a), T (m - 6) a)| ≤
        (9 / 20 : ℝ) * (S4 m * (m : ℝ) + S4 (m - 6) * ((m - 6 : ℕ) : ℝ)) := h4 m hm30 hm6
    have hmin_ge := (abs_le.mp hmin).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm6_pos : (0 : ℝ) < ((m - 6 : ℕ) : ℝ) := by
      have : 0 < m - 6 := by omega
      positivity
    have hdenom_pos : (0 : ℝ) < S4 m * (m : ℝ) + S4 (m - 6) * ((m - 6 : ℕ) : ℝ) := by
      nlinarith
    have hsplit_m :
        (∑ a ∈ (range (m + 1)).filter (isMaj m), T m a) +
        (∑ a ∈ (range (m + 1)).filter (fun a => ¬ isMaj m a), T m a) =
        ∑ a ∈ range (m + 1), T m a :=
      Finset.sum_filter_add_sum_filter_not (range (m + 1)) (isMaj m) (T m)
    have hsplit_m6 :
        (∑ a ∈ (range (m - 6 + 1)).filter (isMaj (m - 6)), T (m - 6) a) +
        (∑ a ∈ (range (m - 6 + 1)).filter (fun a => ¬ isMaj (m - 6) a), T (m - 6) a) =
        ∑ a ∈ range (m - 6 + 1), T (m - 6) a :=
      Finset.sum_filter_add_sum_filter_not (range (m - 6 + 1)) (isMaj (m - 6)) (T (m - 6))
    have hconv_m : ∑ a ∈ range (m + 1), T m a = ∑ n ∈ range (m + 1), w n * w (m - n) :=
      discrete_fourier_conv m w
    have hconv_m6 : ∑ a ∈ range (m - 6 + 1), T (m - 6) a =
        ∑ n ∈ range (m - 6 + 1), w n * w (m - 6 - n) :=
      discrete_fourier_conv (m - 6) w
    have hsum_pos : (0 : ℝ) <
        (∑ n ∈ range (m + 1), w n * w (m - n)) +
        (∑ n ∈ range (m - 6 + 1), w n * w (m - 6 - n)) := by
      linarith
    rcases lt_or_ge (0 : ℝ) (∑ n ∈ range (m + 1), w n * w (m - n)) with hpos1 | hle1
    · exact Or.inl (exists_twin_of_conv_pos m hpos1)
    · exact Or.inr (exists_twin_of_conv_pos (m - 6) (by linarith))

end OMA.R_mo_466230_R1_H2_R1
