import OMAReductions.R_Green2_green_2_R3

/-!
# Phase separation for slowly growing integer sumsets (`Green2.green_2.R3.H2`)

We prove `OMA.R_Green2_green_2_R3.H2` by elementary finite-grid Fourier averaging over
`Finset.range M` for a sufficiently large modulus `M : ℕ`:
1. Pigeonhole doubling scales yield `P = j • V` (`1 ≤ j ≤ 8 r`) with `8 |P + V| ≤ 9 |P|`,
   and `R = i • P`, `H = R + P` (`1 ≤ i ≤ 32 r`) with `32 |H| ≤ 33 |R|` and `8 |H| ≤ |S|`.
2. On phases `b_k = k / M`, finite geometric-sum orthogonality gives exact Parseval identities
   for `H`, `H \ R`, `|P| • 1_H - 1_R * 1_P`, and the triple correlation `|H^|^2 * S^`.
3. Any good phase (`|P^(b)| > |P| / 3`) satisfies `|e(b u) - 1| < 3/4 < sqrt(2 - sqrt(2))`
   for every `u ∈ V`, excluding `Int.fract (b * u) ∈ [1/8, 7/8]`.
4. Bad phases carry at most `|H| / 8` of the total `|H^|^2` weight, while the weighted average
   of `∑_{x ∈ S} (1 - cos (2 π b_k x))` is at least `(7/8) |S| |H|`. Subtracting at most
   `(1/4) |S| |H|` from bad phases leaves at least `(5/8) |S| |H|` on good phases, forcing a
   good phase `b_k` with `16 * |S_mid| ≥ |S|`.
-/

namespace Green2R3H2

open Finset
open scoped Pointwise Classical

/- ### Part 1: Sumset monotonicity and pigeonhole doubling scales -/

private lemma zero_mem_nsmul {V : Finset ℤ} (h0 : (0 : ℤ) ∈ V) : ∀ n : ℕ, (0 : ℤ) ∈ n • V
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul]
    simpa using Finset.add_mem_add (zero_mem_nsmul h0 n) h0

private lemma subset_add_of_zero_mem {A V : Finset ℤ} (h0 : (0 : ℤ) ∈ V) : A ⊆ A + V := by
  intro x hx
  simpa using Finset.add_mem_add hx h0

private lemma nsmul_mono_of_zero_mem {V : Finset ℤ} (h0 : (0 : ℤ) ∈ V) {m n : ℕ}
    (hmn : m ≤ n) : m • V ⊆ n • V := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, succ_nsmul]
    exact (ih (Nat.le_add_right m k)).trans (subset_add_of_zero_mem h0)

private lemma pigeonhole_ratio (f : ℕ → ℕ) (a b t : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 1 ≤ t)
    (hle : a ^ t * f t ≤ b ^ t * f 0) :
    ∃ k < t, a * f (k + 1) ≤ b * f k := by
  by_contra h
  push Not at h
  have hpow : ∀ m ≤ t, 1 ≤ m → b ^ m * f 0 < a ^ m * f m := by
    intro m hm hm1
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simpa using h 0 (by omega)
      · have ih' := ih (by omega) hmpos
        have hstep := h m (by omega)
        calc b ^ (m + 1) * f 0
            = b * (b ^ m * f 0) := by ring
          _ < b * (a ^ m * f m) := Nat.mul_lt_mul_of_pos_left ih' hb
          _ = a ^ m * (b * f m) := by ring
          _ < a ^ m * (a * f (m + 1)) :=
              Nat.mul_lt_mul_of_pos_left hstep (Nat.pos_of_ne_zero (pow_ne_zero m ha.ne'))
          _ = a ^ (m + 1) * f (m + 1) := by ring
  exact Nat.not_lt_of_ge hle (hpow t le_rfl ht)

private lemma exists_doubling_pair {S V : Finset ℤ} (h0 : (0 : ℤ) ∈ V) {r : ℕ} (hr : 1 ≤ r)
    (hSV : S.card ≤ 2 ^ r * V.card) (hbig : 8 * ((264 * r ^ 2) • V).card ≤ S.card) :
    ∃ P R H : Finset ℤ,
      0 ∈ P ∧ 0 ∈ R ∧ 0 ∈ H ∧
      H = R + P ∧
      R ⊆ H ∧
      P ⊆ P + V ∧
      8 * (P + V).card ≤ 9 * P.card ∧
      32 * H.card ≤ 33 * R.card ∧
      8 * H.card ≤ S.card := by
  have h8r : 8 * r + 1 ≤ 264 * r ^ 2 := by nlinarith
  have h1le : 8 ^ (8 * r) * ((8 * r + 1) • V).card ≤ 9 ^ (8 * r) * (1 • V).card := by
    have hcard1 : ((8 * r + 1) • V).card ≤ ((264 * r ^ 2) • V).card :=
      Finset.card_le_card (nsmul_mono_of_zero_mem h0 h8r)
    have hcard2 : ((8 * r + 1) • V).card ≤ 2 ^ r * V.card := by
      have : ((264 * r ^ 2) • V).card ≤ S.card := by omega
      exact hcard1.trans (this.trans hSV)
    have hpow : 8 ^ (8 * r) * 2 ^ r ≤ 9 ^ (8 * r) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) r
    calc 8 ^ (8 * r) * ((8 * r + 1) • V).card
        ≤ 8 ^ (8 * r) * (2 ^ r * V.card) := Nat.mul_le_mul_left _ hcard2
      _ = (8 ^ (8 * r) * 2 ^ r) * V.card := by ring
      _ ≤ 9 ^ (8 * r) * V.card := Nat.mul_le_mul_right _ hpow
      _ = 9 ^ (8 * r) * (1 • V).card := by rw [one_nsmul]
  obtain ⟨k₁, hk₁, hPstep⟩ :=
    pigeonhole_ratio (fun k => ((k + 1) • V).card) 8 9 (8 * r) (by decide) (by decide)
      (by omega) (by simpa using h1le)
  set j : ℕ := k₁ + 1
  set P : Finset ℤ := j • V
  have hj1 : 1 ≤ j := by omega
  have hj8 : j ≤ 8 * r := by omega
  have h0P : (0 : ℤ) ∈ P := zero_mem_nsmul h0 j
  have hVP : V.card ≤ P.card := by
    have : 1 • V ⊆ j • V := nsmul_mono_of_zero_mem h0 hj1
    rw [one_nsmul] at this
    exact Finset.card_le_card this
  have hPV : 8 * (P + V).card ≤ 9 * P.card := by
    rwa [succ_nsmul] at hPstep
  have h32j : (32 * r + 1) * j ≤ 264 * r ^ 2 := by
    calc (32 * r + 1) * j ≤ (32 * r + 1) * (8 * r) := Nat.mul_le_mul_left _ hj8
      _ = 256 * r ^ 2 + 8 * r := by ring
      _ ≤ 264 * r ^ 2 := by nlinarith
  have h2le : 32 ^ (32 * r) * ((32 * r + 1) • P).card ≤ 33 ^ (32 * r) * (1 • P).card := by
    have hmul : (32 * r + 1) • P = ((32 * r + 1) * j) • V := by
      rw [mul_nsmul']
    have hcard1 : ((32 * r + 1) • P).card ≤ ((264 * r ^ 2) • V).card := by
      rw [hmul]
      exact Finset.card_le_card (nsmul_mono_of_zero_mem h0 h32j)
    have hcard2 : ((32 * r + 1) • P).card ≤ 2 ^ r * P.card := by
      have hleS : ((264 * r ^ 2) • V).card ≤ S.card := by omega
      exact (hcard1.trans (hleS.trans hSV)).trans (Nat.mul_le_mul_left _ hVP)
    have hpow : 32 ^ (32 * r) * 2 ^ r ≤ 33 ^ (32 * r) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) r
    calc 32 ^ (32 * r) * ((32 * r + 1) • P).card
        ≤ 32 ^ (32 * r) * (2 ^ r * P.card) := Nat.mul_le_mul_left _ hcard2
      _ = (32 ^ (32 * r) * 2 ^ r) * P.card := by ring
      _ ≤ 33 ^ (32 * r) * P.card := Nat.mul_le_mul_right _ hpow
      _ = 33 ^ (32 * r) * (1 • P).card := by rw [one_nsmul]
  obtain ⟨k₂, hk₂, hRstep⟩ :=
    pigeonhole_ratio (fun k => ((k + 1) • P).card) 32 33 (32 * r) (by decide) (by decide)
      (by omega) (by simpa using h2le)
  set i : ℕ := k₂ + 1
  set R : Finset ℤ := i • P
  set H : Finset ℤ := R + P
  have hi32 : i ≤ 32 * r := by omega
  have h0R : (0 : ℤ) ∈ R := zero_mem_nsmul h0P i
  have h0H : (0 : ℤ) ∈ H := by simpa using Finset.add_mem_add h0R h0P
  have hH33 : 32 * H.card ≤ 33 * R.card := by
    rwa [succ_nsmul] at hRstep
  have hHS : 8 * H.card ≤ S.card := by
    have hHmul : H = ((i + 1) * j) • V := by
      change i • (j • V) + j • V = _
      rw [← succ_nsmul, mul_nsmul']
    have hle : (i + 1) * j ≤ 264 * r ^ 2 := by
      have : i + 1 ≤ 32 * r + 1 := by omega
      exact (Nat.mul_le_mul_right j this).trans h32j
    have hHcard : H.card ≤ ((264 * r ^ 2) • V).card := by
      rw [hHmul]
      exact Finset.card_le_card (nsmul_mono_of_zero_mem h0 hle)
    exact (Nat.mul_le_mul_left 8 hHcard).trans hbig
  exact ⟨P, R, H, h0P, h0R, h0H, rfl, subset_add_of_zero_mem h0P,
    subset_add_of_zero_mem h0, hPV, hH33, hHS⟩

/- ### Part 2: Finite-grid exponential sums, orthogonality, and Parseval -/

private noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_sub (s t : ℝ) : e (s - t) = e s * star (e t) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (t : ℂ)) =
      -(2 * Real.pi * Complex.I * (t : ℂ)) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma e_fract (t : ℝ) : e t = e (Int.fract t) := by
  have h : t = (⌊t⌋ : ℝ) + Int.fract t := by
    unfold Int.fract
    ring
  conv_lhs => rw [h]
  rw [e_add, e_int, one_mul]

private lemma e_nat_mul (k : ℕ) (t : ℝ) : e ((k : ℝ) * t) = (e t) ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma re_e (t : ℝ) : (e t).re = Real.cos (2 * Real.pi * t) := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private lemma im_e (t : ℝ) : (e t).im = Real.sin (2 * Real.pi * t) := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

private lemma norm_sq_e_sub_one (t : ℝ) :
    ‖e t - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * t) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
    re_e, im_e]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  nlinarith

private lemma ortho_sum {M : ℕ} (hM : 0 < M) {d : ℤ} (hd : d.natAbs < M) :
    (∑ k ∈ Finset.range M, e (((k : ℝ) / (M : ℝ)) * (d : ℝ))) =
      if d = 0 then (M : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [e_zero]
  · rw [if_neg hd0]
    set ζ : ℂ := e ((d : ℝ) / (M : ℝ))
    have hterm : ∀ k : ℕ, e (((k : ℝ) / (M : ℝ)) * (d : ℝ)) = ζ ^ k := by
      intro k
      rw [show ((k : ℝ) / (M : ℝ)) * (d : ℝ) = (k : ℝ) * ((d : ℝ) / (M : ℝ)) by ring]
      exact e_nat_mul k _
    simp_rw [hterm]
    have hζne : ζ ≠ 1 := by
      intro h1
      unfold ζ e at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (((d : ℝ) / (M : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hn
      have heqC : (((d : ℝ) / (M : ℝ) : ℝ) : ℂ) = (n : ℂ) :=
        mul_right_cancel₀ hpi hmul
      have heqR : (d : ℝ) / (M : ℝ) = (n : ℝ) := by
        exact_mod_cast heqC
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hdR : (d : ℝ) = (n : ℝ) * (M : ℝ) := (div_eq_iff hMne).mp heqR
      have hdZ : d = n * (M : ℤ) := by exact_mod_cast hdR
      have hnat : d.natAbs = n.natAbs * M := by
        rw [hdZ, Int.natAbs_mul, Int.natAbs_natCast]
      have hn0 : n.natAbs ≠ 0 := by
        intro hn0
        rw [hn0, zero_mul] at hnat
        exact hd0 (Int.natAbs_eq_zero.mp hnat)
      have : M ≤ d.natAbs := by
        rw [hnat]
        exact Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hn0)
      omega
    rw [geom_sum_eq hζne]
    have hζM : ζ ^ M = 1 := by
      rw [← e_nat_mul]
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      rw [mul_div_cancel₀ _ hMne]
      exact e_int d
    rw [hζM, sub_self, zero_div]

private noncomputable def ft (A : Finset ℤ) (f : ℤ → ℝ) (b : ℝ) : ℂ :=
  ∑ x ∈ A, (f x : ℂ) * e (b * (x : ℝ))

private noncomputable def fhat (A : Finset ℤ) (b : ℝ) : ℂ :=
  ∑ x ∈ A, e (b * (x : ℝ))

private lemma ft_ones (A : Finset ℤ) (b : ℝ) : ft A (fun _ => 1) b = fhat A b := by
  simp [ft, fhat]

private lemma parseval {M : ℕ} (hM : 0 < M) (A : Finset ℤ) (f : ℤ → ℝ)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs < M) :
    (∑ k ∈ Finset.range M, ‖ft A f ((k : ℝ) / (M : ℝ))‖ ^ 2) =
      (M : ℝ) * ∑ x ∈ A, (f x) ^ 2 := by
  have hnorm : ∀ b : ℝ, (‖ft A f b‖ ^ 2 : ℝ) = (ft A f b * star (ft A f b)).re := by
    intro b
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hnorm]
  rw [← Complex.re_sum]
  have hsum :
      (∑ k ∈ Finset.range M, ft A f ((k : ℝ) / (M : ℝ)) * star (ft A f ((k : ℝ) / (M : ℝ)))) =
        (M : ℂ) * ∑ x ∈ A, ((f x : ℂ) ^ 2) := by
    have hexp : ∀ k : ℕ,
        ft A f ((k : ℝ) / (M : ℝ)) * star (ft A f ((k : ℝ) / (M : ℝ))) =
          ∑ x ∈ A, ∑ y ∈ A,
            ((f x : ℂ) * (f y : ℂ)) * e (((k : ℝ) / (M : ℝ)) * ((x - y : ℤ) : ℝ)) := by
      intro k
      unfold ft
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      have he : e (((k : ℝ) / (M : ℝ)) * ((x - y : ℤ) : ℝ)) =
          e (((k : ℝ) / (M : ℝ)) * (x : ℝ)) * star (e (((k : ℝ) / (M : ℝ)) * (y : ℝ))) := by
        rw [← e_sub]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ A,
        (∑ k ∈ Finset.range M, ∑ y ∈ A,
          ((f x : ℂ) * (f y : ℂ)) * e (((k : ℝ) / (M : ℝ)) * ((x - y : ℤ) : ℝ))) =
          (M : ℂ) * (f x : ℂ) ^ 2 := by
      intro x hx
      rw [Finset.sum_comm]
      have hy : ∀ y ∈ A,
          (∑ k ∈ Finset.range M,
            ((f x : ℂ) * (f y : ℂ)) * e (((k : ℝ) / (M : ℝ)) * ((x - y : ℤ) : ℝ))) =
            if y = x then (M : ℂ) * (f x : ℂ) ^ 2 else 0 := by
        intro y hyA
        rw [← Finset.mul_sum, ortho_sum hM (hsep x hx y hyA)]
        by_cases hxy : y = x
        · subst hxy
          simp [sq, mul_comm]
        · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          simp [hxy, hne]
      rw [Finset.sum_congr rfl hy, Finset.sum_ite_eq' A x, if_pos hx]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum]
  have hcast : (M : ℂ) * ∑ x ∈ A, ((f x : ℂ) ^ 2) =
      (((M : ℝ) * ∑ x ∈ A, (f x) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

private lemma parseval_fhat {M : ℕ} (hM : 0 < M) (A : Finset ℤ)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs < M) :
    (∑ k ∈ Finset.range M, ‖fhat A ((k : ℝ) / (M : ℝ))‖ ^ 2) =
      (M : ℝ) * (A.card : ℝ) := by
  have h := parseval hM A (fun _ => 1) hsep
  simp only [ft_ones, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

private lemma triple_sum_le {M : ℕ} (hM : 0 < M) (H S : Finset ℤ)
    (hsep : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x ∈ S, (h₁ - h₂ + x).natAbs < M) :
    (∑ k ∈ Finset.range M, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 *
        (fhat S ((k : ℝ) / (M : ℝ))).re) ≤
      (M : ℝ) * (H.card : ℝ) ^ 2 := by
  have hterm : ∀ b : ℝ,
      ‖fhat H b‖ ^ 2 * (fhat S b).re = (fhat H b * star (fhat H b) * fhat S b).re := by
    intro b
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  simp_rw [hterm]
  rw [← Complex.re_sum]
  have hsum :
      (∑ k ∈ Finset.range M,
          fhat H ((k : ℝ) / (M : ℝ)) * star (fhat H ((k : ℝ) / (M : ℝ))) *
            fhat S ((k : ℝ) / (M : ℝ))) =
        (M : ℂ) * ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          (if h₂ - h₁ ∈ S then (1 : ℂ) else 0) := by
    have hexp : ∀ k : ℕ,
        fhat H ((k : ℝ) / (M : ℝ)) * star (fhat H ((k : ℝ) / (M : ℝ))) *
            fhat S ((k : ℝ) / (M : ℝ)) =
          ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ x ∈ S,
            e (((k : ℝ) / (M : ℝ)) * ((h₁ - h₂ + x : ℤ) : ℝ)) := by
      intro k
      unfold fhat
      rw [star_sum, Finset.sum_mul]
      conv_lhs => arg 1; arg 2; ext h₁; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have he1 : e (((k : ℝ) / (M : ℝ)) * ((h₁ - h₂ : ℤ) : ℝ)) =
          e (((k : ℝ) / (M : ℝ)) * (h₁ : ℝ)) * star (e (((k : ℝ) / (M : ℝ)) * (h₂ : ℝ))) := by
        rw [← e_sub]
        congr 1
        push_cast
        ring
      have he2 : e (((k : ℝ) / (M : ℝ)) * ((h₁ - h₂ + x : ℤ) : ℝ)) =
          e (((k : ℝ) / (M : ℝ)) * ((h₁ - h₂ : ℤ) : ℝ)) *
            e (((k : ℝ) / (M : ℝ)) * (x : ℝ)) := by
        rw [← e_add]
        congr 1
        push_cast
        ring
      rw [he2, he1]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
    rw [Finset.sum_comm]
    have hx : ∀ x ∈ S,
        (∑ k ∈ Finset.range M, e (((k : ℝ) / (M : ℝ)) * ((h₁ - h₂ + x : ℤ) : ℝ))) =
          if x = h₂ - h₁ then (M : ℂ) else 0 := by
      intro x hxS
      rw [ortho_sum hM (hsep h₁ hh₁ h₂ hh₂ x hxS)]
      have hiff : h₁ - h₂ + x = 0 ↔ x = h₂ - h₁ := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl hx, Finset.sum_ite_eq' S (h₂ - h₁)]
    split_ifs <;> simp
  rw [hsum]
  have hcast :
      ((M : ℂ) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (if h₂ - h₁ ∈ S then (1 : ℂ) else 0)).re =
        (M : ℝ) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (if h₂ - h₁ ∈ S then (1 : ℝ) else 0) := by
    have : ((M : ℂ) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (if h₂ - h₁ ∈ S then (1 : ℂ) else 0)) =
        (((M : ℝ) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (if h₂ - h₁ ∈ S then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      split_ifs <;> simp
    rw [this, Complex.ofReal_re]
  rw [hcast]
  have hle1 : (∑ h₁ ∈ H, ∑ h₂ ∈ H, (if h₂ - h₁ ∈ S then (1 : ℝ) else 0)) ≤ (H.card : ℝ) ^ 2 := by
    calc (∑ h₁ ∈ H, ∑ h₂ ∈ H, (if h₂ - h₁ ∈ S then (1 : ℝ) else 0))
        ≤ ∑ _h₁ ∈ H, ∑ _h₂ ∈ H, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (H.card : ℝ) ^ 2 := by simp [sq]
  exact mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg M)

/- ### Part 3: Trigonometry on `Int.fract` -/

private lemma cos_le_sqrt_two_div_two {t : ℝ} (hlo : (1 : ℝ) / 8 ≤ t) (hhi : t ≤ 7 / 8) :
    Real.cos (2 * Real.pi * t) ≤ Real.sqrt 2 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.cos_pi_div_four]
  rcases le_total t (1 / 2) with hle | hge
  · exact Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  · have hsym : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi - 2 * Real.pi * t) := by
      rw [Real.cos_two_pi_sub]
    rw [hsym]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)

private lemma cos_ge_two_thirds_outside {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hout : ¬ ((1 : ℝ) / 8 ≤ t ∧ t ≤ 7 / 8)) :
    (2 : ℝ) / 3 ≤ Real.cos (2 * Real.pi * t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : (2 : ℝ) / 3 ≤ Real.sqrt 2 / 2 := by
    have h4 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
      rw [show (4 : ℝ) / 3 = Real.sqrt (16 / 9) by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t) := by
    rcases lt_or_ge t (1 / 8) with hlt | hge
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    · have hgt : 7 / 8 < t := by
        by_contra hle
        push Not at hle
        exact hout ⟨hge, hle⟩
      have hsym : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi - 2 * Real.pi * t) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  rw [Real.cos_pi_div_four] at hcos
  exact hsqrt.trans hcos

private lemma nine_sixteenths_lt_norm_sq_e_sub_one {x : ℝ}
    (hlo : (1 : ℝ) / 8 ≤ Int.fract x) (hhi : Int.fract x ≤ 7 / 8) :
    (9 : ℝ) / 16 < ‖e x - 1‖ ^ 2 := by
  rw [e_fract x, norm_sq_e_sub_one]
  have hcos := cos_le_sqrt_two_div_two hlo hhi
  have hsqrt : Real.sqrt 2 < 23 / 16 := by
    rw [show (23 : ℝ) / 16 = Real.sqrt (529 / 256) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 16)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma one_sub_cos_le_third_outside {x : ℝ}
    (hout : ¬ ((1 : ℝ) / 8 ≤ Int.fract x ∧ Int.fract x ≤ 7 / 8)) :
    1 - Real.cos (2 * Real.pi * x) ≤ 1 / 3 := by
  have hcos_eq : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * Int.fract x) := by
    rw [← re_e, e_fract x, re_e]
  rw [hcos_eq]
  have hge := cos_ge_two_thirds_outside (Int.fract_nonneg x) (Int.fract_lt_one x) hout
  linarith

/- ### Part 4: Good-phase exclusion and bad-phase L^2 bound -/

private lemma good_phase_excludes_V {P V : Finset ℤ} (hPVsub : P ⊆ P + V)
    (hPV : 8 * (P + V).card ≤ 9 * P.card) {b : ℝ}
    (hgood : (P.card : ℝ) / 3 < ‖fhat P b‖) :
    ∀ u ∈ V, ¬ ((1 : ℝ) / 8 ≤ Int.fract (b * (u : ℝ)) ∧ Int.fract (b * (u : ℝ)) ≤ 7 / 8) := by
  intro u hu hmid
  have hPu_sub : P.image (fun x => x + u) ⊆ P + V := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.add_mem_add hx hu
  have hPu_card : (P.image (fun x => x + u)).card = P.card :=
    Finset.card_image_of_injective P (add_left_injective u)
  have hshift : (e (b * (u : ℝ)) - 1) * fhat P b =
      (∑ y ∈ P.image (fun x => x + u) \ P, e (b * (y : ℝ))) -
        (∑ y ∈ P \ P.image (fun x => x + u), e (b * (y : ℝ))) := by
    have hmul : e (b * (u : ℝ)) * fhat P b = ∑ y ∈ P.image (fun x => x + u), e (b * (y : ℝ)) := by
      unfold fhat
      rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => add_left_injective u h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e_add]
      congr 1
      push_cast
      ring
    rw [sub_mul, one_mul, hmul]
    set Q := P.image (fun x => x + u)
    have hQ : (∑ y ∈ Q, e (b * (y : ℝ))) =
        (∑ y ∈ Q \ P, e (b * (y : ℝ))) + (∑ y ∈ Q ∩ P, e (b * (y : ℝ))) := by
      have heq : Q \ (Q ∩ P) = Q \ P := by ext x; simp
      rw [← heq, Finset.sum_sdiff_eq_sub (Finset.inter_subset_left (s₁ := Q) (s₂ := P))]
      ring
    have hP : (∑ y ∈ P, e (b * (y : ℝ))) =
        (∑ y ∈ P \ Q, e (b * (y : ℝ))) + (∑ y ∈ Q ∩ P, e (b * (y : ℝ))) := by
      have heq : P \ (Q ∩ P) = P \ Q := by ext x; simp
      rw [← heq, Finset.sum_sdiff_eq_sub (Finset.inter_subset_right (s₁ := Q) (s₂ := P))]
      ring
    unfold fhat
    rw [hQ, hP]
    ring
  have hnorm_le : ‖e (b * (u : ℝ)) - 1‖ * ‖fhat P b‖ ≤ (P.card : ℝ) / 4 := by
    rw [← norm_mul, hshift]
    have h1 : ‖∑ y ∈ P.image (fun x => x + u) \ P, e (b * (y : ℝ))‖ ≤
        ((P.image (fun x => x + u) \ P).card : ℝ) := by
      calc ‖∑ y ∈ P.image (fun x => x + u) \ P, e (b * (y : ℝ))‖
          ≤ ∑ y ∈ P.image (fun x => x + u) \ P, ‖e (b * (y : ℝ))‖ := norm_sum_le _ _
        _ = ((P.image (fun x => x + u) \ P).card : ℝ) := by simp [norm_e]
    have h2 : ‖∑ y ∈ P \ P.image (fun x => x + u), e (b * (y : ℝ))‖ ≤
        ((P \ P.image (fun x => x + u)).card : ℝ) := by
      calc ‖∑ y ∈ P \ P.image (fun x => x + u), e (b * (y : ℝ))‖
          ≤ ∑ y ∈ P \ P.image (fun x => x + u), ‖e (b * (y : ℝ))‖ := norm_sum_le _ _
        _ = ((P \ P.image (fun x => x + u)).card : ℝ) := by simp [norm_e]
    have hcard_eq : (P \ P.image (fun x => x + u)).card = (P.image (fun x => x + u) \ P).card := by
      set Q := P.image (fun x => x + u)
      have hA := Finset.card_sdiff_add_card_inter P Q
      have hB := Finset.card_sdiff_add_card_inter Q P
      rw [Finset.inter_comm] at hB
      omega
    have hcard_sub : (P.image (fun x => x + u) \ P).card ≤ ((P + V) \ P).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff hPu_sub Subset.rfl)
    have hcard_PV : 8 * ((P + V) \ P).card ≤ P.card := by
      rw [Finset.card_sdiff_of_subset hPVsub]
      have : P.card ≤ (P + V).card := Finset.card_le_card hPVsub
      omega
    have hcard_R : (((P.image (fun x => x + u) \ P).card : ℝ) +
        ((P \ P.image (fun x => x + u)).card : ℝ)) ≤ (P.card : ℝ) / 4 := by
      rw [hcard_eq]
      have hnat : 4 * (2 * (P.image (fun x => x + u) \ P).card) ≤ P.card := by omega
      have hreal : (4 : ℝ) * (2 * ((P.image (fun x => x + u) \ P).card : ℝ)) ≤ (P.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans hcard_R)
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    by_contra hle
    push Not at hle
    have hP0 : P.card = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    have hPempty : P = ∅ := Finset.card_eq_zero.mp hP0
    subst hPempty
    simp [fhat] at hgood
  have hlt : ‖e (b * (u : ℝ)) - 1‖ < 3 / 4 := by
    have h1 : ‖e (b * (u : ℝ)) - 1‖ * ((P.card : ℝ) / 3) ≤ ‖e (b * (u : ℝ)) - 1‖ * ‖fhat P b‖ :=
      mul_le_mul_of_nonneg_left hgood.le (norm_nonneg _)
    have h2 : ‖e (b * (u : ℝ)) - 1‖ * ((P.card : ℝ) / 3) ≤ (P.card : ℝ) / 4 := h1.trans hnorm_le
    -- Actually strictly less when ‖e - 1‖ > 0:
    have hpos_e : 0 < ‖e (b * (u : ℝ)) - 1‖ := by
      have hsq := nine_sixteenths_lt_norm_sq_e_sub_one hmid.1 hmid.2
      nlinarith [norm_nonneg (e (b * (u : ℝ)) - 1)]
    have h1s : ‖e (b * (u : ℝ)) - 1‖ * ((P.card : ℝ) / 3) < ‖e (b * (u : ℝ)) - 1‖ * ‖fhat P b‖ :=
      mul_lt_mul_of_pos_left hgood hpos_e
    have h2s : ‖e (b * (u : ℝ)) - 1‖ * ((P.card : ℝ) / 3) < (P.card : ℝ) / 4 :=
      lt_of_lt_of_le h1s hnorm_le
    nlinarith
  have hsq_lt : ‖e (b * (u : ℝ)) - 1‖ ^ 2 < 9 / 16 := by
    nlinarith [norm_nonneg (e (b * (u : ℝ)) - 1)]
  linarith [nine_sixteenths_lt_norm_sq_e_sub_one hmid.1 hmid.2]

private lemma conv_parseval_bound {M : ℕ} (hM : 0 < M) {P R H : Finset ℤ}
    (hH : H = R + P) (hRH : R ⊆ H) (h32 : 32 * H.card ≤ 33 * R.card)
    (hsep : ∀ x ∈ H, ∀ y ∈ H, (x - y).natAbs < M) :
    (∑ k ∈ Finset.range M,
        ‖(P.card : ℂ) * fhat H ((k : ℝ) / (M : ℝ)) -
          fhat R ((k : ℝ) / (M : ℝ)) * fhat P ((k : ℝ) / (M : ℝ))‖ ^ 2) ≤
      (M : ℝ) * ((P.card : ℝ) ^ 2 * (H.card : ℝ) / 32) := by
  let c : ℤ → ℕ := fun h => ((R ×ˢ P).filter fun p => p.1 + p.2 = h).card
  have hmaps : ∀ p ∈ R ×ˢ P, p.1 + p.2 ∈ H := by
    intro p hp
    rw [hH]
    exact Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  have hRP : ∀ b : ℝ, fhat R b * fhat P b = ft H (fun h => (c h : ℝ)) b := by
    intro b
    unfold fhat ft
    rw [Finset.sum_mul]
    have h1 : (∑ x ∈ R, e (b * (x : ℝ)) * ∑ y ∈ P, e (b * (y : ℝ))) =
        ∑ p ∈ R ×ˢ P, e (b * ((p.1 + p.2 : ℤ) : ℝ)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← e_add]
      congr 1
      push_cast
      ring
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hfib : (∑ p ∈ (R ×ˢ P).filter (fun p => p.1 + p.2 = h), e (b * ((p.1 + p.2 : ℤ) : ℝ))) =
        ∑ _p ∈ (R ×ˢ P).filter (fun p => p.1 + p.2 = h), e (b * (h : ℝ)) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hfib, Finset.sum_const, nsmul_eq_mul]
    simp [c]
  have hdiff : ∀ b : ℝ,
      (P.card : ℂ) * fhat H b - fhat R b * fhat P b =
        ft H (fun h => (P.card : ℝ) - (c h : ℝ)) b := by
    intro b
    rw [hRP b]
    unfold fhat ft
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast
    ring
  simp_rw [hdiff]
  rw [parseval hM H (fun h => (P.card : ℝ) - (c h : ℝ)) hsep]
  have hc_le : ∀ h ∈ H, c h ≤ P.card := by
    intro h _
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro p₁ hp₁ p₂ hp₂ hsnd
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      ext
      · omega
      · exact hsnd
  have hc_sum : ∑ h ∈ H, c h = R.card * P.card := by
    rw [← Finset.card_product R P]
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hL2 : (∑ h ∈ H, ((P.card : ℝ) - (c h : ℝ)) ^ 2) ≤ (P.card : ℝ) ^ 2 * (H.card : ℝ) / 32 := by
    have hterm_le : ∀ h ∈ H, ((P.card : ℝ) - (c h : ℝ)) ^ 2 ≤
        (P.card : ℝ) * ((P.card : ℝ) - (c h : ℝ)) := by
      intro h hh
      have hle : (c h : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hc_le h hh
      have hnn : (0 : ℝ) ≤ (c h : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_c : (∑ h ∈ H, (c h : ℝ)) = (R.card : ℝ) * (P.card : ℝ) := by
      exact_mod_cast hc_sum
    have hHR : (H.card : ℝ) - (R.card : ℝ) ≤ (H.card : ℝ) / 32 := by
      have hRle : R.card ≤ H.card := Finset.card_le_card hRH
      have hnat : 32 * (H.card - R.card) ≤ H.card := by omega
      have hreal : (32 : ℝ) * ((H.card : ℝ) - (R.card : ℝ)) ≤ (H.card : ℝ) := by
        have : ((H.card - R.card : ℕ) : ℝ) = (H.card : ℝ) - (R.card : ℝ) :=
          Nat.cast_sub hRle
        rw [← this]
        exact_mod_cast hnat
      linarith
    calc (∑ h ∈ H, ((P.card : ℝ) - (c h : ℝ)) ^ 2)
        ≤ ∑ h ∈ H, (P.card : ℝ) * ((P.card : ℝ) - (c h : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (P.card : ℝ) * ∑ h ∈ H, ((P.card : ℝ) - (c h : ℝ)) := by rw [← Finset.mul_sum]
      _ = (P.card : ℝ) * ((H.card : ℝ) * (P.card : ℝ) - (R.card : ℝ) * (P.card : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_c]
      _ = (P.card : ℝ) ^ 2 * ((H.card : ℝ) - (R.card : ℝ)) := by ring
      _ ≤ (P.card : ℝ) ^ 2 * ((H.card : ℝ) / 32) :=
            mul_le_mul_of_nonneg_left hHR (sq_nonneg _)
      _ = (P.card : ℝ) ^ 2 * (H.card : ℝ) / 32 := by ring
  exact mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg M)

private lemma fhat_sdiff {R H : Finset ℤ} (hRH : R ⊆ H) (b : ℝ) :
    fhat H b - fhat R b = fhat (H \ R) b := by
  unfold fhat
  rw [Finset.sum_sdiff_eq_sub hRH]

private lemma bad_phase_weight_bound {M : ℕ} (hM : 0 < M) {P R H : Finset ℤ}
    (h0P : (0 : ℤ) ∈ P) (hH : H = R + P) (hRH : R ⊆ H) (h32 : 32 * H.card ≤ 33 * R.card)
    (hsep : ∀ x ∈ H, ∀ y ∈ H, (x - y).natAbs < M) :
    let bad := (Finset.range M).filter fun (k : ℕ) => ‖fhat P ((k : ℝ) / (M : ℝ))‖ ≤ (P.card : ℝ) / 3
    (∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2) ≤ (M : ℝ) * ((H.card : ℝ) / 8) := by
  intro bad
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    have : 0 < P.card := Finset.card_pos.mpr ⟨0, h0P⟩
    exact_mod_cast this
  have hpt : ∀ k ∈ bad,
      ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 ≤
        (3 / (P.card : ℝ) ^ 2) *
          ‖(P.card : ℂ) * fhat H ((k : ℝ) / (M : ℝ)) -
            fhat R ((k : ℝ) / (M : ℝ)) * fhat P ((k : ℝ) / (M : ℝ))‖ ^ 2 +
          ‖fhat (H \ R) ((k : ℝ) / (M : ℝ))‖ ^ 2 := by
    intro k hk
    set b : ℝ := (k : ℝ) / (M : ℝ)
    have hPbad : ‖fhat P b‖ ≤ (P.card : ℝ) / 3 := (Finset.mem_filter.mp hk).2
    have hRle : ‖fhat R b‖ ≤ ‖fhat H b‖ + ‖fhat (H \ R) b‖ := by
      have heq : fhat R b = fhat H b - fhat (H \ R) b := by
        rw [← fhat_sdiff hRH b]; ring
      rw [heq]
      exact norm_sub_le _ _
    have htri : (P.card : ℝ) * ‖fhat H b‖ ≤
        ‖(P.card : ℂ) * fhat H b - fhat R b * fhat P b‖ + ‖fhat R b‖ * ‖fhat P b‖ := by
      have heq : (P.card : ℂ) * fhat H b =
          ((P.card : ℂ) * fhat H b - fhat R b * fhat P b) + fhat R b * fhat P b := by ring
      have h1 := norm_add_le ((P.card : ℂ) * fhat H b - fhat R b * fhat P b) (fhat R b * fhat P b)
      rw [← heq, norm_mul, norm_mul, Complex.norm_natCast] at h1
      exact h1
    have hRP_le : ‖fhat R b‖ * ‖fhat P b‖ ≤ ((P.card : ℝ) / 3) * (‖fhat H b‖ + ‖fhat (H \ R) b‖) := by
      calc ‖fhat R b‖ * ‖fhat P b‖
          ≤ (‖fhat H b‖ + ‖fhat (H \ R) b‖) * ((P.card : ℝ) / 3) :=
            mul_le_mul hRle hPbad (norm_nonneg _) (by positivity)
        _ = ((P.card : ℝ) / 3) * (‖fhat H b‖ + ‖fhat (H \ R) b‖) := by ring
    have hlin : (2 / 3 : ℝ) * (P.card : ℝ) * ‖fhat H b‖ ≤
        ‖(P.card : ℂ) * fhat H b - fhat R b * fhat P b‖ +
          ((P.card : ℝ) / 3) * ‖fhat (H \ R) b‖ := by
      linarith
    set A : ℝ := ‖(P.card : ℂ) * fhat H b - fhat R b * fhat P b‖
    set B : ℝ := ((P.card : ℝ) / 3) * ‖fhat (H \ R) b‖
    have hsq : ((2 / 3 : ℝ) * (P.card : ℝ) * ‖fhat H b‖) ^ 2 ≤ (A + B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have hcs : (A + B) ^ 2 ≤ (4 / 3 : ℝ) * A ^ 2 + 4 * B ^ 2 := by
      nlinarith [sq_nonneg (A - 3 * B)]
    have hcomb : (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 * ‖fhat H b‖ ^ 2 ≤
        (4 / 3 : ℝ) * A ^ 2 + (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 * ‖fhat (H \ R) b‖ ^ 2 := by
      have h1 : ((2 / 3 : ℝ) * (P.card : ℝ) * ‖fhat H b‖) ^ 2 =
          (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 * ‖fhat H b‖ ^ 2 := by ring
      have h2 : 4 * B ^ 2 = (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 * ‖fhat (H \ R) b‖ ^ 2 := by
        dsimp only [B]; ring
      linarith
    have hP2pos : (0 : ℝ) < (P.card : ℝ) ^ 2 := sq_pos_of_pos hPpos
    have hmul : (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 * ‖fhat H b‖ ^ 2 ≤
        (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 *
          ((3 / (P.card : ℝ) ^ 2) * A ^ 2 + ‖fhat (H \ R) b‖ ^ 2) := by
      have hsimpl : (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 *
          ((3 / (P.card : ℝ) ^ 2) * A ^ 2 + ‖fhat (H \ R) b‖ ^ 2) =
          (4 / 3 : ℝ) * A ^ 2 + (4 / 9 : ℝ) * (P.card : ℝ) ^ 2 * ‖fhat (H \ R) b‖ ^ 2 := by
        field_simp
        ring
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hsub : bad ⊆ Finset.range M := Finset.filter_subset _ _
  have hsum_bad :
      (∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2) ≤
        (3 / (P.card : ℝ) ^ 2) *
          (∑ k ∈ Finset.range M,
            ‖(P.card : ℂ) * fhat H ((k : ℝ) / (M : ℝ)) -
              fhat R ((k : ℝ) / (M : ℝ)) * fhat P ((k : ℝ) / (M : ℝ))‖ ^ 2) +
          (∑ k ∈ Finset.range M, ‖fhat (H \ R) ((k : ℝ) / (M : ℝ))‖ ^ 2) := by
    calc (∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2)
        ≤ ∑ k ∈ bad,
            ((3 / (P.card : ℝ) ^ 2) *
              ‖(P.card : ℂ) * fhat H ((k : ℝ) / (M : ℝ)) -
                fhat R ((k : ℝ) / (M : ℝ)) * fhat P ((k : ℝ) / (M : ℝ))‖ ^ 2 +
              ‖fhat (H \ R) ((k : ℝ) / (M : ℝ))‖ ^ 2) := Finset.sum_le_sum hpt
      _ = (3 / (P.card : ℝ) ^ 2) *
            (∑ k ∈ bad,
              ‖(P.card : ℂ) * fhat H ((k : ℝ) / (M : ℝ)) -
                fhat R ((k : ℝ) / (M : ℝ)) * fhat P ((k : ℝ) / (M : ℝ))‖ ^ 2) +
            (∑ k ∈ bad, ‖fhat (H \ R) ((k : ℝ) / (M : ℝ))‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
              (by positivity))
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
  have hconv := conv_parseval_bound hM hH hRH h32 hsep
  have hsep_sdiff : ∀ x ∈ H \ R, ∀ y ∈ H \ R, (x - y).natAbs < M :=
    fun x hx y hy => hsep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hsdiff := parseval_fhat hM (H \ R) hsep_sdiff
  have hHR_card : ((H \ R).card : ℝ) ≤ (H.card : ℝ) / 32 := by
    rw [Finset.card_sdiff_of_subset hRH]
    have hRle : R.card ≤ H.card := Finset.card_le_card hRH
    have hnat : 32 * (H.card - R.card) ≤ H.card := by omega
    have hreal : (32 : ℝ) * ((H.card - R.card : ℕ) : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hterm1 :
      (3 / (P.card : ℝ) ^ 2) *
        (∑ k ∈ Finset.range M,
          ‖(P.card : ℂ) * fhat H ((k : ℝ) / (M : ℝ)) -
            fhat R ((k : ℝ) / (M : ℝ)) * fhat P ((k : ℝ) / (M : ℝ))‖ ^ 2) ≤
        (M : ℝ) * (3 * (H.card : ℝ) / 32) := by
    have hP2ne : (P.card : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hPpos).ne'
    calc (3 / (P.card : ℝ) ^ 2) * _
        ≤ (3 / (P.card : ℝ) ^ 2) * ((M : ℝ) * ((P.card : ℝ) ^ 2 * (H.card : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = (M : ℝ) * (3 * (H.card : ℝ) / 32) := by field_simp
  have hterm2 :
      (∑ k ∈ Finset.range M, ‖fhat (H \ R) ((k : ℝ) / (M : ℝ))‖ ^ 2) ≤
        (M : ℝ) * ((H.card : ℝ) / 32) := by
    rw [hsdiff]
    exact mul_le_mul_of_nonneg_left hHR_card (Nat.cast_nonneg M)
  linarith

/- ### Part 5: Choosing a sufficiently large grid modulus `M` -/

private lemma exists_large_modulus (H S : Finset ℤ) :
    ∃ M : ℕ, 0 < M ∧
      (∀ x ∈ H, ∀ y ∈ H, (x - y).natAbs < M) ∧
      (∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x ∈ S, (h₁ - h₂ + x).natAbs < M) := by
  let B : ℕ := (H ∪ S).sup Int.natAbs + 1
  refine ⟨4 * B, by omega, ?_, ?_⟩
  · intro x hx y hy
    have hxB : x.natAbs < B :=
      Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left S hx))
    have hyB : y.natAbs < B :=
      Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left S hy))
    have hle : (x - y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_sub_le x y
    omega
  · intro h₁ hh₁ h₂ hh₂ x hx
    have h1B : h₁.natAbs < B :=
      Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left S hh₁))
    have h2B : h₂.natAbs < B :=
      Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left S hh₂))
    have hxB : x.natAbs < B :=
      Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (Finset.mem_union_right H hx))
    have hle1 : (h₁ - h₂ + x).natAbs ≤ (h₁ - h₂).natAbs + x.natAbs := Int.natAbs_add_le _ _
    have hle2 : (h₁ - h₂).natAbs ≤ h₁.natAbs + h₂.natAbs := Int.natAbs_sub_le _ _
    omega

/- ### Part 6: Main assembly -/

private theorem h2_proof : OMA.R_Green2_green_2_R3.H2 := by
  intro S V h0 r hr hSV hbig
  obtain ⟨P, R, H, h0P, _h0R, h0H, hH, hRH, hPVsub, hPV, h32, hHS⟩ :=
    exists_doubling_pair h0 hr hSV hbig
  obtain ⟨M, hM, hsepH, hsepHS⟩ := exists_large_modulus H S
  let bad := (Finset.range M).filter fun (k : ℕ) => ‖fhat P ((k : ℝ) / (M : ℝ))‖ ≤ (P.card : ℝ) / 3
  let good := (Finset.range M).filter fun (k : ℕ) => (P.card : ℝ) / 3 < ‖fhat P ((k : ℝ) / (M : ℝ))‖
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro k hkg hkb
    have h1 := (Finset.mem_filter.mp hkg).2
    have h2 := (Finset.mem_filter.mp hkb).2
    linarith
  have hunion : good ∪ bad = Finset.range M := by
    ext k
    simp only [good, bad, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      rcases lt_or_ge ((P.card : ℝ) / 3) ‖fhat P ((k : ℝ) / (M : ℝ))‖ with hlt | hge
      · exact Or.inl ⟨hk, hlt⟩
      · exact Or.inr ⟨hk, hge⟩
  -- Weighted average of ∑_{x ∈ S} (1 - cos (2π b_k x)) over all k ∈ range M
  let G : ℕ → ℝ := fun k => ∑ x ∈ S, (1 - Real.cos (2 * Real.pi * (((k : ℝ) / (M : ℝ)) * (x : ℝ))))
  have hG_eq : ∀ k : ℕ, G k = (S.card : ℝ) - (fhat S ((k : ℝ) / (M : ℝ))).re := by
    intro k
    dsimp only [G]
    unfold fhat
    rw [Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun x _ => (re_e _).symm
  have hG_le : ∀ k : ℕ, G k ≤ 2 * (S.card : ℝ) := by
    intro k
    dsimp only [G]
    calc (∑ x ∈ S, (1 - Real.cos (2 * Real.pi * (((k : ℝ) / (M : ℝ)) * (x : ℝ)))))
        ≤ ∑ _x ∈ S, (2 : ℝ) := Finset.sum_le_sum fun x _ => by
          linarith [Real.neg_one_le_cos (2 * Real.pi * (((k : ℝ) / (M : ℝ)) * (x : ℝ)))]
      _ = 2 * (S.card : ℝ) := by simp [mul_comm]
  have htotal_ge :
      (M : ℝ) * ((7 / 8 : ℝ) * (S.card : ℝ) * (H.card : ℝ)) ≤
        ∑ k ∈ Finset.range M, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k := by
    have hexp :
        (∑ k ∈ Finset.range M, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k) =
          (S.card : ℝ) * (∑ k ∈ Finset.range M, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2) -
            (∑ k ∈ Finset.range M,
              ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * (fhat S ((k : ℝ) / (M : ℝ))).re) := by
      simp_rw [hG_eq, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hexp, parseval_fhat hM H hsepH]
    have htr := triple_sum_le hM H S hsepHS
    have hHS_R : (8 : ℝ) * (H.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hHS
    have hH2 : (H.card : ℝ) ^ 2 ≤ (1 / 8 : ℝ) * (S.card : ℝ) * (H.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) H.card]
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hbad_le :
      (∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k) ≤
        (M : ℝ) * ((1 / 4 : ℝ) * (S.card : ℝ) * (H.card : ℝ)) := by
    have hbw := bad_phase_weight_bound hM h0P hH hRH h32 hsepH
    calc (∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k)
        ≤ ∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * (2 * (S.card : ℝ)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hG_le k) (sq_nonneg _)
      _ = (2 * (S.card : ℝ)) * (∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (2 * (S.card : ℝ)) * ((M : ℝ) * ((H.card : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left hbw (by positivity)
      _ = (M : ℝ) * ((1 / 4 : ℝ) * (S.card : ℝ) * (H.card : ℝ)) := by ring
  have hgood_ge :
      (M : ℝ) * ((5 / 8 : ℝ) * (S.card : ℝ) * (H.card : ℝ)) ≤
        ∑ k ∈ good, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k := by
    have hsplit :
        (∑ k ∈ Finset.range M, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k) =
          (∑ k ∈ good, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k) +
            (∑ k ∈ bad, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k) := by
      rw [← hunion, Finset.sum_union hdisj]
    linarith
  -- Some k ∈ good must satisfy S.card ≤ 16 * |S_mid(b_k)|
  by_contra hnone
  push Not at hnone
  have hgood_all : ∀ k ∈ good, G k ≤ (11 / 24 : ℝ) * (S.card : ℝ) := by
    intro k hk
    set b : ℝ := (k : ℝ) / (M : ℝ)
    have hgoodk : (P.card : ℝ) / 3 < ‖fhat P b‖ := (Finset.mem_filter.mp hk).2
    have hexcl := good_phase_excludes_V hPVsub hPV hgoodk
    have hsmall_nat :
        16 * (S.filter fun (x : ℤ) => 1 / 8 ≤ Int.fract (b * (x : ℝ)) ∧
            Int.fract (b * (x : ℝ)) ≤ 7 / 8).card < S.card :=
      hnone b (fun u hu hlo => lt_of_not_ge fun hhi => hexcl u hu ⟨hlo, hhi⟩)
    set Smid := S.filter fun (x : ℤ) => 1 / 8 ≤ Int.fract (b * (x : ℝ)) ∧
        Int.fract (b * (x : ℝ)) ≤ 7 / 8
    set Sout := S.filter fun (x : ℤ) => ¬ (1 / 8 ≤ Int.fract (b * (x : ℝ)) ∧
        Int.fract (b * (x : ℝ)) ≤ 7 / 8)
    have hSsplit : G k =
        (∑ x ∈ Smid, (1 - Real.cos (2 * Real.pi * (b * (x : ℝ))))) +
          (∑ x ∈ Sout, (1 - Real.cos (2 * Real.pi * (b * (x : ℝ))))) := by
      dsimp only [G, Smid, Sout, b]
      exact (Finset.sum_filter_add_sum_filter_not S _ _).symm
    have hmid_le : (∑ x ∈ Smid, (1 - Real.cos (2 * Real.pi * (b * (x : ℝ))))) ≤
        2 * (Smid.card : ℝ) := by
      calc _ ≤ ∑ _x ∈ Smid, (2 : ℝ) := Finset.sum_le_sum fun x _ => by
              linarith [Real.neg_one_le_cos (2 * Real.pi * (b * (x : ℝ)))]
        _ = 2 * (Smid.card : ℝ) := by simp [mul_comm]
    have hout_le : (∑ x ∈ Sout, (1 - Real.cos (2 * Real.pi * (b * (x : ℝ))))) ≤
        (1 / 3 : ℝ) * (S.card : ℝ) := by
      calc _ ≤ ∑ _x ∈ Sout, (1 / 3 : ℝ) := Finset.sum_le_sum fun x hx =>
              one_sub_cos_le_third_outside (Finset.mem_filter.mp hx).2
        _ = (1 / 3 : ℝ) * (Sout.card : ℝ) := by simp [mul_comm]
        _ ≤ (1 / 3 : ℝ) * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_left
                (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S))
                (by norm_num)
    have hsmall_R : (16 : ℝ) * (Smid.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hsmall_nat.le
    linarith
  have hgood_ub :
      (∑ k ∈ good, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k) ≤
        (M : ℝ) * ((11 / 24 : ℝ) * (S.card : ℝ) * (H.card : ℝ)) := by
    have hgood_w : (∑ k ∈ good, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2) ≤ (M : ℝ) * (H.card : ℝ) := by
      rw [← parseval_fhat hM H hsepH]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    calc (∑ k ∈ good, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * G k)
        ≤ ∑ k ∈ good, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2 * ((11 / 24 : ℝ) * (S.card : ℝ)) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hgood_all k hk) (sq_nonneg _)
      _ = ((11 / 24 : ℝ) * (S.card : ℝ)) * (∑ k ∈ good, ‖fhat H ((k : ℝ) / (M : ℝ))‖ ^ 2) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((11 / 24 : ℝ) * (S.card : ℝ)) * ((M : ℝ) * (H.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hgood_w (by positivity)
      _ = (M : ℝ) * ((11 / 24 : ℝ) * (S.card : ℝ) * (H.card : ℝ)) := by ring
  have hHpos : (0 : ℝ) < (H.card : ℝ) := by
    have : 0 < H.card := Finset.card_pos.mpr ⟨0, h0H⟩
    exact_mod_cast this
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 0 < S.card := by
      have : 0 < H.card := Finset.card_pos.mpr ⟨0, h0H⟩
      omega
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hprod : (0 : ℝ) < (M : ℝ) * (S.card : ℝ) * (H.card : ℝ) := by positivity
  nlinarith

end Green2R3H2

theorem OMA.solution : OMA.R_Green2_green_2_R3.H2 :=
  Green2R3H2.h2_proof
