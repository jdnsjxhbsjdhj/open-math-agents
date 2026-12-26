import OMAReductions.R_Arxiv_2501_03234_conjecture_4_3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Cotangent decomposition of `Arxiv.2501.03234.conjecture_4_3.R1.H2`

For an odd prime `p = 2 * M + 1`, we prove the exact trigonometric identity
expressing `S(p)` via discrete Fourier inversion on `ZMod (2 * p)`:

  `S(p) = C0(M) + R(M)`

where `C0(M) = (2 / p) * cot(pi / (2 * p)) * sum_{s < M} cot(pi * (2 * s + 1) / (2 * p))`
is the leading (`K = 0`) cotangent term and `R(M)` is the sum over `1 ≤ K < M`.

* `H1` (analytic lower bound on `C0(M)`): for all `M ≥ 50000`, `(9 / 2) * (2 * M + 1) < C0(M)`.
  (At `M = 50000`, `C0(M) / p ≈ 4.9979`, and elementary calculus `cot x ≥ 1 / x - x / 2`
  together with the parent harmonic bound gives `> 4.60 > 9 / 2`.)
* `H2` (relative remainder bound): for prime `p = 2 * M + 1` with `M ≥ 50000`,
  `-(1 / 3) * C0(M) ≤ R(M)`. Asymptotically `R(M) / C0(M) → 0`, and numerical probes
  including smooth adversarial primes `p ≡ -1 (mod 2 * lcm(1..19))` stay above `-0.21`.

Combining `H1` and `H2` yields `(2 / 3) * C0(M) ≤ S(p)` and hence `3 * p < S(p)`.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1

/-- Lower bound on the leading cotangent main term for odd moduli `2 * M + 1 ≥ 100001`. -/
def H1 : Prop :=
  ∀ M : ℕ, 50000 ≤ M →
    (9 / 2 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) <
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))

/-- Lower bound on the off-diagonal cotangent remainder relative to the leading term. -/
def H2 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M →
    -(1 / 3 : ℝ) *
      ((2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) ≤
    (2 / ((2 * M + 1 : ℕ) : ℝ)) *
      ∑ K ∈ Ico 1 M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))

section CotangentDecomposition

private def floorRow (a b : ℕ) : ℤ :=
  ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b)

private lemma quotient_refl_coprime (b h j : ℕ) (hb : 0 < b) (hh : h ≤ b) (hnd : ¬ b ∣ h * j) :
    (b - h) * j / b + h * j / b + 1 = j := by
  have hsum : (b - h) * j + h * j = b * j := by
    rw [← add_mul, Nat.sub_add_cancel hh]
  have hpos : 0 < h * j % b := Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have hq := Nat.add_div (a := (b - h) * j) (b := h * j) hb
  rw [hsum, Nat.mul_div_cancel_left _ hb] at hq
  by_cases hc : b ≤ (b - h) * j % b + h * j % b
  · simpa only [if_pos hc] using hq.symm
  · simp only [if_neg hc, add_zero] at hq
    have hx := Nat.div_add_mod ((b - h) * j) b
    have hy := Nat.div_add_mod (h * j) b
    have hz : (b - h) * j % b + h * j % b = 0 := by nlinarith [hsum]
    omega

private lemma quotient_refl_prime (p a j : ℕ) (hp : p.Prime)
    (ha : a ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (p - a) * j / p + a * j / p + 1 = j := by
  simp only [mem_Ico] at ha hj
  apply quotient_refl_coprime p a j hp.pos ha.2.le
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact (not_le_of_gt ha.2) (Nat.le_of_dvd ha.1 hd)
  · exact (not_le_of_gt hj.2) (Nat.le_of_dvd hj.1 hd)

private lemma sum_Ico_refl_int (p : ℕ) (f : ℕ → ℤ) :
    (∑ a ∈ Ico 1 p, f (p - a)) = ∑ a ∈ Ico 1 p, f a := by
  simpa using (Finset.sum_Ico_reflect f 1 (m := p) (n := p) (by omega))

private lemma S_eq_floorRows (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, floorRow a p := by
  unfold Arxiv.«2501.03234».S
  rw [← sum_Ico_refl_int p (fun a => Arxiv.«2501.03234».S' a p)]
  apply sum_congr rfl
  intro a ha
  unfold Arxiv.«2501.03234».S' floorRow
  apply sum_congr rfl
  intro j hj
  rw [show ⌊((p - a : ℕ) * j : ℚ) / p⌋₊ = (p - a) * j / p by
    rw [← Nat.cast_mul, Nat.floor_div_eq_div]]
  have hq := quotient_refl_prime p a j hp ha hj
  have he : j + 1 + (p - a) * j / p = a * j / p + 2 * ((p - a) * j / p + 1) := by omega
  rw [he, pow_add, pow_mul]
  simp

private lemma floorRow_even_zero (a p : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) (he : Even a) :
    floorRow a p = 0 := by
  have hpair : (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p)) =
      - ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hq := quotient_refl_prime p j a hp hj ha
    rw [mul_comm (p - j) a, mul_comm j a] at hq
    have hpar : Even (a * (p - j) / p + a * j / p + 1) := by rw [hq]; exact he
    have hmod : (a * (p - j) / p + a * j / p) % 2 = 1 := by
      rw [Nat.even_iff] at hpar; omega
    by_cases h0 : (a * j / p) % 2 = 0
    · have h1 : (a * (p - j) / p) % 2 = 1 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h0, h1]
    · have h1 : (a * j / p) % 2 = 1 := by omega
      have hv : (a * (p - j) / p) % 2 = 0 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h1, hv]
  have hs : floorRow a p = -floorRow a p := by
    calc
      _ = ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) :=
        (sum_Ico_refl_int p (fun j => (-1 : ℤ) ^ (a * j / p))).symm
      _ = _ := hpair
  omega

private lemma sum_filter_even_refl (p : ℕ) (hp : Odd p) (f : ℕ → ℤ) :
    (∑ j ∈ (Ico 1 p).filter Even, f j) = ∑ j ∈ (Ico 1 p).filter Odd, f (p - j) := by
  apply Finset.sum_bij (fun j _ => p - j)
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj ⊢
    have hpmod := Nat.odd_iff.mp hp
    have hjmod := Nat.even_iff.mp hj.2
    exact ⟨⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
  · intro j hj k hk he
    simp only [mem_filter, mem_Ico] at hj hk
    omega
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    refine ⟨p - j, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    have hpmod := Nat.odd_iff.mp hp
    have hjmod := Nat.odd_iff.mp hj.2
    exact ⟨⟨by omega, by omega⟩, Nat.even_iff.mpr (by omega)⟩
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    congr 1; omega

private lemma floorRow_odd_twice (a p : ℕ) (hp : p.Prime) (hop : Odd p)
    (ha : a ∈ Ico 1 p) (hoa : Odd a) :
    floorRow a p = 2 * ∑ j ∈ (Ico 1 p).filter Odd, (-1 : ℤ) ^ (a * j / p) := by
  have he : (∑ j ∈ (Ico 1 p).filter Even, (-1 : ℤ) ^ (a * j / p)) =
      ∑ j ∈ (Ico 1 p).filter Odd, (-1 : ℤ) ^ (a * j / p) := by
    rw [sum_filter_even_refl p hop]
    apply sum_congr rfl
    intro j hj
    have hq := quotient_refl_prime p j a hp (mem_filter.mp hj).1 ha
    rw [mul_comm (p - j) a, mul_comm j a] at hq
    have hm := Nat.odd_iff.mp hoa
    have hmod : (a * (p - j) / p) % 2 = (a * j / p) % 2 := by omega
    conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
    conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
    rw [hmod]
  have hs := Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd (fun j => (-1 : ℤ) ^ (a * j / p))
  simp only [Nat.not_odd_iff_even] at hs
  unfold floorRow
  linarith

private lemma S_eq_twice_odd_double (p : ℕ) (hp : p.Prime) (hop : Odd p) :
    Arxiv.«2501.03234».S p =
      2 * ∑ a ∈ (Ico 1 p).filter Odd, ∑ j ∈ (Ico 1 p).filter Odd,
        (-1 : ℤ) ^ (a * j / p) := by
  rw [S_eq_floorRows p hp]
  have hf : (∑ a ∈ (Ico 1 p).filter (fun a => ¬ Odd a), floorRow a p) = 0 := by
    apply sum_eq_zero
    intro a ha
    exact floorRow_even_zero a p hp (mem_filter.mp ha).1
      (Nat.not_odd_iff_even.mp (mem_filter.mp ha).2)
  have hs := Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd (fun a => floorRow a p)
  rw [hf, add_zero] at hs
  rw [← hs, mul_sum]
  apply sum_congr rfl
  intro a ha
  exact floorRow_odd_twice a p hp hop (mem_filter.mp ha).1 (mem_filter.mp ha).2

private lemma sum_odd_Ico_eq_range {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℕ → G) :
    (∑ a ∈ (Ico 1 (2 * M + 1)).filter Odd, f a) = ∑ s ∈ range M, f (2 * s + 1) := by
  classical
  symm
  refine sum_bij (fun s _ => 2 * s + 1) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := mem_range.mp hs; omega⟩, ⟨s, by omega⟩⟩
  · intro s _ t _ he; omega
  · intro a ha
    obtain ⟨haI, haO⟩ := mem_filter.mp ha
    have hpar := Nat.odd_iff.mp haO
    refine ⟨a / 2, mem_range.mpr (by simp only [mem_Ico] at haI; omega), by omega⟩
  · intro _ _; rfl

private def dft {F : Type*} [CommRing F] [Fintype F] (ψ : AddChar F ℂ) (f : F → ℂ) (s : F) : ℂ :=
  ∑ r : F, f r * ψ (-s * r)

private lemma dft_inversion {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (f : F → ℂ) (x : F) :
    (∑ s : F, dft ψ f s * ψ (s * x)) = (Fintype.card F : ℂ) * f x := by
  classical
  unfold dft
  simp only [sum_mul]
  calc
    (∑ s : F, ∑ r : F, (f r * ψ (-s * r)) * ψ (s * x)) =
        ∑ r : F, ∑ s : F, (f r * ψ (-s * r)) * ψ (s * x) := sum_comm
    _ = ∑ r : F, f r * (∑ s : F, ψ (s * (x - r))) := by
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2; ring
    _ = ∑ r : F, f r * (if x - r = 0 then (Fintype.card F : ℂ) else 0) := by
      simp_rw [AddChar.sum_mulShift _ hψ, Nat.cast_ite, Nat.cast_zero]
    _ = (Fintype.card F : ℂ) * f x := by simp [sub_eq_zero, mul_comm]

private def posHalf (p : ℕ) : Finset (ZMod (2 * p)) :=
  (Ico 1 p).image (fun r : ℕ => (r : ZMod (2 * p)))

private noncomputable def sqWave (p : ℕ) (x : ZMod (2 * p)) : ℂ := by
  classical
  exact (if x ∈ posHalf p then (1 : ℂ) else 0) - (if -x ∈ posHalf p then (1 : ℂ) else 0)

private lemma mem_posHalf_iff (p : ℕ) (hp : 0 < p) (x : ZMod (2 * p)) :
    x ∈ posHalf p ↔ 1 ≤ x.val ∧ x.val < p := by
  let : NeZero (2 * p) := ⟨by omega⟩
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    have hrp : r < 2 * p := by have := (mem_Ico.mp hr).2; omega
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hrp, mem_Ico] using hr
  · intro hx
    exact mem_image.mpr ⟨x.val, mem_Ico.mpr hx, ZMod.natCast_zmod_val x⟩

private lemma sqWave_re_eq_sign (p n : ℕ) (hp : 0 < p) (hn : ¬ p ∣ n) :
    (sqWave p (n : ZMod (2 * p))).re = (-1 : ℝ) ^ (n / p) := by
  let : NeZero (2 * p) := ⟨by omega⟩
  have hrlt : n % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
  have hm : (n % (2 * p)) % p = n % p := Nat.mod_mod_of_dvd _ (dvd_mul_left p 2)
  have hn0 : n % p ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hr0 : 0 < n % (2 * p) := by
    by_contra h
    have hz : n % (2 * p) = 0 := by omega
    rw [hz, Nat.zero_mod] at hm
    exact hn0 hm.symm
  have hrp : n % (2 * p) ≠ p := by
    intro h; rw [h, Nat.mod_self] at hm; exact hn0 hm.symm
  have hdiv2 : n / p = (n % (2 * p)) / p + 2 * (n / (2 * p)) := by
    calc
      n / p = (n % (2 * p) + p * (2 * (n / (2 * p)))) / p := by
        congr 1
        have := Nat.mod_add_div n (2 * p)
        linarith
      _ = _ := Nat.add_mul_div_left _ _ hp
  have hsign : (-1 : ℝ) ^ (n / p) = (-1 : ℝ) ^ ((n % (2 * p)) / p) := by
    rw [hdiv2, pow_add, pow_mul]; norm_num
  rw [hsign]
  set x : ZMod (2 * p) := (n : ZMod (2 * p))
  have hxval : x.val = n % (2 * p) := by simp [x, ZMod.val_natCast]
  have hx0 : x ≠ 0 := by intro h; rw [h, ZMod.val_zero] at hxval; omega
  let : NeZero x := ⟨hx0⟩
  have hneg : (-x).val = 2 * p - x.val := ZMod.val_neg_of_ne_zero x
  by_cases hsmall : n % (2 * p) < p
  · rw [Nat.div_eq_of_lt hsmall, pow_zero]
    have hmem : x ∈ posHalf p := (mem_posHalf_iff p hp x).mpr ⟨by omega, by omega⟩
    have hnmem : -x ∉ posHalf p := by rw [mem_posHalf_iff p hp (-x), hneg]; omega
    simp [sqWave, hmem, hnmem]
  · have hlarge : p < n % (2 * p) := by omega
    have hdiv : (n % (2 * p)) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv, pow_one]
    have hmem : x ∉ posHalf p := by rw [mem_posHalf_iff p hp x]; omega
    have hnmem : -x ∈ posHalf p := (mem_posHalf_iff p hp (-x)).mpr ⟨by omega, by omega⟩
    simp [sqWave, hmem, hnmem]

private noncomputable def theta (M a : ℕ) : ℝ :=
  Real.pi * (a : ℝ) / ((2 * (2 * M + 1) : ℕ) : ℝ)

private lemma exp_theta_pow (M a : ℕ) :
    (Complex.exp (2 * Complex.I * (theta M a : ℂ))) ^ (2 * M + 1) = (-1 : ℂ) ^ a := by
  rw [← Complex.exp_nat_mul]
  have hm : (2 * (M : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * M + 1 ≠ 0 by omega)
  have he : ((2 * M + 1 : ℕ) : ℂ) * (2 * Complex.I * (theta M a : ℂ)) =
      (a : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    unfold theta; push_cast; field_simp [hm]
  rw [he, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma geom_sum_mul {R : Type*} [CommRing R] (z : R) (N : ℕ) :
    (1 - z) * (∑ r ∈ range N, z ^ r) = 1 - z ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma geom_sum_div (z : ℂ) (N : ℕ) (hz : z ≠ 1) :
    (∑ r ∈ range N, z ^ r) = (1 - z ^ N) / (1 - z) := by
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hz))).mpr
  simpa only [mul_comm] using geom_sum_mul z N

private lemma cot_ratio_of_exp (x : ℝ) (hd : 1 - Complex.exp (2 * Complex.I * (x : ℂ)) ≠ 0) :
    (1 + Complex.exp (2 * Complex.I * (x : ℂ))) / (1 - Complex.exp (2 * Complex.I * (x : ℂ))) =
      Complex.I * (Real.cot x : ℂ) := by
  have hc : (Real.cot x : ℂ) =
      (Complex.exp (2 * Complex.I * (x : ℂ)) + 1) /
        (Complex.I * (1 - Complex.exp (2 * Complex.I * (x : ℂ)))) := by
    simpa only [Complex.ofReal_cot] using Complex.cot_eq_exp_ratio (x : ℂ)
  rw [hc]; field_simp [hd, Complex.I_ne_zero]; ring

private lemma dft_sqWave_eval (M a : ℕ) :
    dft ZMod.stdAddChar (sqWave (2 * M + 1)) (a : ZMod (2 * (2 * M + 1))) =
      if Odd a then -2 * Complex.I * (Real.cot (theta M a) : ℂ) else 0 := by
  classical
  let p := 2 * M + 1
  let : NeZero (2 * p) := ⟨by omega⟩
  set s : ZMod (2 * p) := (a : ZMod (2 * p))
  have hneg : (∑ r : ZMod (2 * p), if -r ∈ posHalf p then ZMod.stdAddChar (-s * r) else 0) =
      ∑ r : ZMod (2 * p), if r ∈ posHalf p then ZMod.stdAddChar (s * r) else 0 := by
    simpa only [Equiv.neg_apply, mul_neg, neg_mul] using
      Equiv.sum_comp (Equiv.neg (ZMod (2 * p)))
        (fun r : ZMod (2 * p) => if r ∈ posHalf p then ZMod.stdAddChar (s * r) else 0)
  have hdiff : dft ZMod.stdAddChar (sqWave p) s =
      (∑ r ∈ posHalf p, ZMod.stdAddChar (-s * r)) - (∑ r ∈ posHalf p, ZMod.stdAddChar (s * r)) := by
    unfold dft sqWave
    simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, hneg]
    simp [Finset.sum_ite_mem]
  have himg (t : ZMod (2 * p)) :
      (∑ r ∈ posHalf p, ZMod.stdAddChar (t * r)) =
        (∑ r ∈ range p, (ZMod.stdAddChar t) ^ r) - 1 := by
    unfold posHalf
    rw [sum_image]
    · have h1 : (∑ r ∈ Ico 1 p, ZMod.stdAddChar (t * (r : ZMod (2 * p)))) =
          ∑ r ∈ Ico 1 p, (ZMod.stdAddChar t) ^ r := by
        apply sum_congr rfl
        intro r _
        have he : t * (r : ZMod (2 * p)) = r • t := by simp [nsmul_eq_mul, mul_comm]
        rw [he, AddChar.map_nsmul_eq_pow]
      rw [h1]
      have h2 := sum_range_add_sum_Ico (fun r : ℕ => (ZMod.stdAddChar t) ^ r) (show 1 ≤ p by omega)
      simp only [sum_range_one, pow_zero] at h2
      linear_combination h2
    · intro r hr u hu he
      have hrp : r < 2 * p := by have := (mem_Ico.mp hr).2; omega
      have hup : u < 2 * p := by have := (mem_Ico.mp hu).2; omega
      have hv := congrArg ZMod.val he
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hup] using hv
  rw [hdiff, himg (-s), himg s, AddChar.map_neg_eq_inv]
  have hchar : (ZMod.stdAddChar : AddChar (ZMod (2 * p)) ℂ) s =
      Complex.exp (2 * Complex.I * (theta M a : ℂ)) := by
    have hcoe : (ZMod.stdAddChar : AddChar (ZMod (2 * p)) ℂ) (a : ZMod (2 * p)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / ((2 * p : ℕ) : ℂ)) := by
      simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := 2 * p) (a : ℤ))
    rw [hcoe]
    congr 1; unfold theta; dsimp only [p]; push_cast; ring
  rw [hchar]
  set z : ℂ := Complex.exp (2 * Complex.I * (theta M a : ℂ))
  have hzpow : z ^ p = (-1 : ℂ) ^ a := exp_theta_pow M a
  have hsub : ((∑ r ∈ range p, (z⁻¹) ^ r) - 1) - ((∑ r ∈ range p, z ^ r) - 1) =
      (∑ r ∈ range p, (z⁻¹) ^ r) - (∑ r ∈ range p, z ^ r) := by ring
  rw [hsub]
  by_cases ha : Odd a
  · rw [if_pos ha]
    have hzm : z ^ p = -1 := by rw [hzpow, ha.neg_one_pow]
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hz1 : z ≠ 1 := by intro h; rw [h, one_pow] at hzm; norm_num at hzm
    have hi1 : z⁻¹ ≠ 1 := by
      intro h; apply hz1
      simpa only [inv_inv, inv_one] using congrArg Inv.inv h
    have hiN : (z⁻¹) ^ p = -1 := by rw [inv_pow, hzm]; norm_num
    rw [geom_sum_div z⁻¹ p hi1, geom_sum_div z p hz1, hiN, hzm]
    have hd : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hdi : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hi1)
    have hrat : (1 - (-1)) / (1 - z⁻¹) - (1 - (-1)) / (1 - z) = -2 * ((1 + z) / (1 - z)) := by
      field_simp [hd, hdi, hz0]; ring
    rw [hrat, cot_ratio_of_exp (theta M a) hd]; ring
  · rw [if_neg ha]
    have hze : z ^ p = 1 := by rw [hzpow, (Nat.not_odd_iff_even.mp ha).neg_one_pow]
    by_cases hz1 : z = 1
    · simp [hz1]
    · have hi1 : z⁻¹ ≠ 1 := by
        intro h; apply hz1
        simpa only [inv_inv, inv_one] using congrArg Inv.inv h
      have hiN : (z⁻¹) ^ p = 1 := by rw [inv_pow, hze, inv_one]
      rw [geom_sum_div z⁻¹ p hi1, geom_sum_div z p hz1, hiN, hze]
      simp

private lemma sum_sin_odd_eq_cot_half (M a : ℕ) (ha : Odd a) :
    (∑ s ∈ range M, Real.sin (Real.pi * (a : ℝ) * ((2 * s + 1 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ))) =
      Real.cot (theta M a) / 2 := by
  set z : ℂ := Complex.exp (2 * Complex.I * (theta M a : ℂ))
  have hroot : z ^ (2 * M + 1) = -1 := by rw [exp_theta_pow, ha.neg_one_pow]
  have hz1 : z ≠ 1 := by intro h; rw [h, one_pow] at hroot; norm_num at hroot
  have him : (∑ s ∈ range M, z ^ (2 * s + 1)).im = Real.cot (theta M a) / 2 := by
    by_cases hzm : z = -1
    · have hc : (Real.cot (theta M a) : ℂ) = 0 := by
        rw [Complex.ofReal_cot, Complex.cot_eq_exp_ratio]
        change (z + 1) / (Complex.I * (1 - z)) = 0
        simp [hzm]
      have hcR : Real.cot (theta M a) = 0 := Complex.ofReal_injective hc
      have hs : ∀ s : ℕ, z ^ (2 * s + 1) = -1 := fun s => by
        rw [hzm, pow_add, pow_mul]; norm_num
      simp [hs, hcR]
    · have hsum : (∑ s ∈ range M, z ^ (2 * s + 1)) = 1 / (1 - z) := by
        have hminus : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
        have hplus : 1 + z ≠ 0 := by intro h; apply hzm; linear_combination h
        have h1 : (∑ s ∈ range M, z ^ (2 * s + 1)) = z * ∑ s ∈ range M, (z ^ 2) ^ s := by
          rw [mul_sum]
          apply sum_congr rfl
          intro s _; rw [pow_add, pow_one, pow_mul]; ring
        have h2 : (1 - z ^ 2) * ∑ s ∈ range M, z ^ (2 * s + 1) = z - z ^ (2 * M + 1) := by
          rw [h1, mul_left_comm, geom_sum_mul, pow_add, pow_mul, pow_one]; ring
        rw [hroot, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring] at h2
        have h3 : (1 - z) * ∑ s ∈ range M, z ^ (2 * s + 1) = 1 := by
          apply mul_right_cancel₀ hplus
          calc
            ((1 - z) * ∑ s ∈ range M, z ^ (2 * s + 1)) * (1 + z) =
                ((1 - z) * (1 + z)) * ∑ s ∈ range M, z ^ (2 * s + 1) := by ring
            _ = z - (-1) := h2
            _ = 1 * (1 + z) := by ring
        apply (eq_div_iff hminus).mpr
        simpa only [mul_comm] using h3
      rw [hsum]
      have hd : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
      have hC : (1 + z) / (1 - z) = Complex.I * (Real.cot (theta M a) : ℂ) :=
        cot_ratio_of_exp (theta M a) hd
      have he : 1 / (1 - z) = (1 + Complex.I * (Real.cot (theta M a) : ℂ)) / 2 := by
        rw [← hC]; field_simp [hd]; ring
      have hi := congrArg Complex.im he
      simpa only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
        Complex.div_ofNat_im] using hi
  rw [Complex.im_sum] at him
  rw [← him]
  apply sum_congr rfl
  intro s _
  dsimp only [z]
  rw [← Complex.exp_nat_mul]
  have he : ((2 * s + 1 : ℕ) : ℂ) * (2 * Complex.I * (theta M a : ℂ)) =
      (((Real.pi * (a : ℝ) * ((2 * s + 1 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I := by
    unfold theta
    have hm : (2 * (M : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * M + 1 ≠ 0 by omega)
    push_cast; field_simp [hm]
  rw [he, Complex.exp_ofReal_mul_I_im]

private lemma sum_zmod_eq_range {E : Type*} [AddCommMonoid E] (q : ℕ) [NeZero q] (f : ZMod q → E) :
    (∑ s : ZMod q, f s) = ∑ j ∈ range q, f (j : ZMod q) := by
  classical
  symm
  refine sum_bij (fun j _ => (j : ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro i hi j hj he
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hv
  · intro s _
    exact ⟨s.val, mem_range.mpr (ZMod.val_lt s), ZMod.natCast_zmod_val s⟩
  · intro _ _; rfl

private lemma sqWave_re_fourier (M r : ℕ) :
    ((2 * (2 * M + 1) : ℕ) : ℝ) * (sqWave (2 * M + 1) (r : ZMod (2 * (2 * M + 1)))).re =
      ∑ a ∈ range (2 * (2 * M + 1)), if Odd a then
        2 * Real.cot (theta M a) *
          Real.sin (2 * Real.pi * (a : ℝ) * (r : ℝ) / ((2 * (2 * M + 1) : ℕ) : ℝ)) else 0 := by
  classical
  let q := 2 * (2 * M + 1)
  let : NeZero q := ⟨by omega⟩
  have hi := dft_inversion ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar q)
    (sqWave (2 * M + 1)) (r : ZMod q)
  rw [sum_zmod_eq_range] at hi
  have hterm : ∀ a : ℕ,
      (dft ZMod.stdAddChar (sqWave (2 * M + 1)) (a : ZMod q) *
        ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))).re =
      if Odd a then 2 * Real.cot (theta M a) *
        Real.sin (2 * Real.pi * (a : ℝ) * (r : ℝ) / (q : ℝ)) else 0 := by
    intro a
    rw [dft_sqWave_eval]
    split_ifs with ha
    · have hchar : (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ((a : ZMod q) * (r : ZMod q)) =
          Complex.exp (((2 * Real.pi * (a : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← Nat.cast_mul]
        have hcoe : (ZMod.stdAddChar : AddChar (ZMod q) ℂ) (((a * r : ℕ) : ZMod q)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * r : ℕ) : ℂ) / (q : ℂ)) := by
          simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := q) ((a * r : ℕ) : ℤ))
        rw [hcoe]; congr 1; push_cast; ring
      rw [hchar, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im]
      norm_num
    · simp
  have hR := congrArg Complex.re hi
  rw [Complex.re_sum] at hR
  simp only [hterm, ZMod.card, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hR
  exact hR.symm

private lemma cot_sum_full (M : ℕ) (hp : (2 * M + 1).Prime) :
    ((2 * M + 1 : ℕ) : ℝ) * (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      ∑ v ∈ range (2 * (2 * M + 1)), if Odd v then
        Real.cot (theta M v) * ∑ s ∈ range M, Real.cot (theta M ((2 * s + 1) * v)) else 0 := by
  classical
  have hS : (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      2 * ∑ s ∈ range M, ∑ t ∈ range M,
        (sqWave (2 * M + 1) ((((2 * s + 1) * (2 * t + 1) : ℕ) : ZMod (2 * (2 * M + 1))))).re := by
    have h1 := congrArg (fun z : ℤ => (z : ℝ))
      (S_eq_twice_odd_double (2 * M + 1) hp ⟨M, by omega⟩)
    push_cast at h1
    rw [h1, sum_odd_Ico_eq_range]
    congr 1
    apply sum_congr rfl
    intro s hs
    rw [sum_odd_Ico_eq_range]
    apply sum_congr rfl
    intro t ht
    have hs' := mem_range.mp hs
    have ht' := mem_range.mp ht
    have hnd : ¬ (2 * M + 1) ∣ (2 * s + 1) * (2 * t + 1) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact (not_le_of_gt (show 2 * s + 1 < 2 * M + 1 by omega)) (Nat.le_of_dvd (by omega) h)
      · exact (not_le_of_gt (show 2 * t + 1 < 2 * M + 1 by omega)) (Nat.le_of_dvd (by omega) h)
    exact (sqWave_re_eq_sign (2 * M + 1) ((2 * s + 1) * (2 * t + 1)) hp.pos hnd).symm
  rw [hS]
  calc
    ((2 * M + 1 : ℕ) : ℝ) * (2 * ∑ s ∈ range M, ∑ t ∈ range M,
        (sqWave (2 * M + 1) ((((2 * s + 1) * (2 * t + 1) : ℕ) : ZMod (2 * (2 * M + 1))))).re) =
        ∑ s ∈ range M, ∑ t ∈ range M, ((2 * (2 * M + 1) : ℕ) : ℝ) *
          (sqWave (2 * M + 1) ((((2 * s + 1) * (2 * t + 1) : ℕ) : ZMod (2 * (2 * M + 1))))).re := by
      simp_rw [← mul_sum]; push_cast; ring
    _ = ∑ s ∈ range M, ∑ t ∈ range M, ∑ v ∈ range (2 * (2 * M + 1)), if Odd v then
        2 * Real.cot (theta M v) *
          Real.sin (2 * Real.pi * (v : ℝ) * (((2 * s + 1) * (2 * t + 1) : ℕ) : ℝ) /
            ((2 * (2 * M + 1) : ℕ) : ℝ)) else 0 := by
      apply sum_congr rfl; intro s _
      apply sum_congr rfl; intro t _
      exact sqWave_re_fourier M ((2 * s + 1) * (2 * t + 1))
    _ = ∑ s ∈ range M, ∑ v ∈ range (2 * (2 * M + 1)), if Odd v then
        Real.cot (theta M v) * Real.cot (theta M ((2 * s + 1) * v)) else 0 := by
      apply sum_congr rfl; intro s _
      rw [sum_comm]
      apply sum_congr rfl; intro v _
      by_cases ho : Odd v
      · simp only [if_pos ho, ← mul_sum]
        have he : ∀ t : ℕ, 2 * Real.pi * (v : ℝ) * (((2 * s + 1) * (2 * t + 1) : ℕ) : ℝ) /
              ((2 * (2 * M + 1) : ℕ) : ℝ) =
            Real.pi * (((2 * s + 1) * v : ℕ) : ℝ) * ((2 * t + 1 : ℕ) : ℝ) /
              ((2 * M + 1 : ℕ) : ℝ) := by
          intro t; push_cast
          have hm : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm]
        simp_rw [he]
        rw [sum_sin_odd_eq_cot_half M ((2 * s + 1) * v) ((show Odd (2 * s + 1) from ⟨s, by omega⟩).mul ho)]
        ring
      · simp [ho]
    _ = ∑ v ∈ range (2 * (2 * M + 1)), ∑ s ∈ range M, if Odd v then
        Real.cot (theta M v) * Real.cot (theta M ((2 * s + 1) * v)) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro v _
      split_ifs with h
      · rw [mul_sum]
      · simp

private lemma cot_nat_mul_pi_sub (k : ℕ) (x : ℝ) :
    Real.cot ((k : ℝ) * Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_sub, Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  simp only [zero_mul, add_zero]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> simp [neg_div, div_neg]

private lemma cot_reflect_term (M K : ℕ) (hKM : K < M) :
    let p := 2 * M + 1
    Real.cot (theta M (2 * p - (2 * K + 1))) *
      (∑ s ∈ range M, Real.cot (theta M ((2 * s + 1) * (2 * p - (2 * K + 1))))) =
    Real.cot (theta M (2 * K + 1)) *
      (∑ s ∈ range M, Real.cot (theta M ((2 * s + 1) * (2 * K + 1)))) := by
  dsimp only
  have hp0 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  have h1 : theta M (2 * (2 * M + 1) - (2 * K + 1)) =
      (1 : ℕ) * Real.pi - theta M (2 * K + 1) := by
    unfold theta
    have hle : 2 * K + 1 ≤ 2 * (2 * M + 1) := by omega
    rw [Nat.cast_sub hle]; push_cast
    field_simp [hp0]
  have h2 (s : ℕ) : theta M ((2 * s + 1) * (2 * (2 * M + 1) - (2 * K + 1))) =
      ((2 * s + 1 : ℕ) : ℝ) * Real.pi - theta M ((2 * s + 1) * (2 * K + 1)) := by
    unfold theta
    have hle : 2 * K + 1 ≤ 2 * (2 * M + 1) := by omega
    rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast
    field_simp [hp0]
  rw [h1, cot_nat_mul_pi_sub]
  have hsum : (∑ s ∈ range M, Real.cot (theta M ((2 * s + 1) * (2 * (2 * M + 1) - (2 * K + 1))))) =
      - ∑ s ∈ range M, Real.cot (theta M ((2 * s + 1) * (2 * K + 1))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro s _
    rw [h2 s, cot_nat_mul_pi_sub]
  rw [hsum]; ring

private lemma S_cot_decomp (M : ℕ) (hp : (2 * M + 1).Prime) :
    (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        (∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) +
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) := by
  classical
  set p := 2 * M + 1
  have hM1 : 1 ≤ M := by have := hp.two_le; omega
  have hfull := cot_sum_full M hp
  let g (v : ℕ) : ℝ :=
    Real.cot (theta M v) * ∑ s ∈ range M, Real.cot (theta M ((2 * s + 1) * v))
  have hsplit : (∑ v ∈ range (2 * p), if Odd v then g v else 0) =
      (∑ v ∈ range p, if Odd v then g v else 0) +
      (if Odd p then g p else 0) +
      (∑ v ∈ Ico (p + 1) (2 * p), if Odd v then g v else 0) := by
    rw [show 2 * p = (p + 1) + (p - 1) by omega]
    have h1 := sum_range_add_sum_Ico (fun v => if Odd v then g v else 0) (show p + 1 ≤ 2 * p by omega)
    rw [show p + 1 + (p - 1) = 2 * p by omega]
    rw [← h1, sum_range_succ]
  have hmid : g p = 0 := by
    dsimp [g, theta]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have harg : Real.pi * (p : ℝ) / ((2 * (2 * M + 1) : ℕ) : ℝ) = Real.pi / 2 := by
      dsimp only [p]; push_cast
      have hm0 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm0]
    rw [harg, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, zero_mul]
  have hlow : (∑ v ∈ range p, if Odd v then g v else 0) = ∑ K ∈ range M, g (2 * K + 1) := by
    rw [← sum_filter]
    have hset : (range p).filter Odd = (Ico 1 p).filter Odd := by
      ext v; simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨hv, ho⟩
        have : v ≠ 0 := by rintro rfl; simp at ho
        exact ⟨⟨by omega, hv⟩, ho⟩
      · rintro ⟨⟨_, hv⟩, ho⟩; exact ⟨hv, ho⟩
    rw [hset]
    exact sum_odd_Ico_eq_range M g
  have hhi : (∑ v ∈ Ico (p + 1) (2 * p), if Odd v then g v else 0) =
      ∑ K ∈ range M, g (2 * K + 1) := by
    rw [← sum_filter]
    symm
    refine sum_bij (fun K _ => 2 * p - (2 * K + 1)) ?_ ?_ ?_ ?_
    · intro K hK
      have hKM := mem_range.mp hK
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
    · intro K1 hK1 K2 hK2 he
      have := mem_range.mp hK1; have := mem_range.mp hK2; omega
    · intro v hv
      obtain ⟨hvI, hvO⟩ := mem_filter.mp hv
      have hvo := Nat.odd_iff.mp hvO
      simp only [mem_Ico] at hvI
      refine ⟨(2 * p - v - 1) / 2, mem_range.mpr (by omega), by omega⟩
    · intro K hK
      exact (cot_reflect_term M K (mem_range.mp hK)).symm
  have hsum : ((p : ℝ) * (Arxiv.«2501.03234».S p : ℝ)) = 2 * ∑ K ∈ range M, g (2 * K + 1) := by
    change ((p : ℝ) * (Arxiv.«2501.03234».S p : ℝ)) = ∑ v ∈ range (2 * p), if Odd v then g v else 0 at hfull
    rw [hfull, hsplit, hmid, if_pos ⟨M, by omega⟩, add_zero, hlow, hhi]; ring
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hdiv : (Arxiv.«2501.03234».S p : ℝ) = (2 / (p : ℝ)) * ∑ K ∈ range M, g (2 * K + 1) := by
    apply mul_left_cancel₀ hp0
    calc
      (p : ℝ) * (Arxiv.«2501.03234».S p : ℝ) = 2 * ∑ K ∈ range M, g (2 * K + 1) := hsum
      _ = (p : ℝ) * ((2 / (p : ℝ)) * ∑ K ∈ range M, g (2 * K + 1)) := by field_simp [hp0]
  rw [hdiv, ← sum_range_add_sum_Ico (fun K => g (2 * K + 1)) hM1, sum_range_one, mul_add]
  have hK0 : (2 / (p : ℝ)) * g (2 * 0 + 1) =
      (2 / (p : ℝ)) * Real.cot (Real.pi / (2 * (p : ℝ))) *
        ∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) := by
    dsimp [g, theta, p]
    push_cast
    simp only [mul_one, mul_assoc]
  rw [hK0]
  congr 1
  congr 1
  apply sum_congr rfl
  intro K _
  dsimp [g, theta, p]
  congr 1
  · congr 1; push_cast; ring
  · apply sum_congr rfl
    intro s _
    congr 1
    push_cast; ring

end CotangentDecomposition

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_3_R1.H2 := by
  intro h1 h2 p hp hbig _
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨M, rfl⟩ := hodd
  have hM : 50000 ≤ M := by omega
  have hdecomp := S_cot_decomp M hp
  have hlead := h1 M hM
  have hrem := h2 M hp hM
  have hgt : (3 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) < (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) := by
    linarith
  exact_mod_cast hgt

end OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1
