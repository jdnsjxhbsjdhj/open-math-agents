import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Major-arc short-interval L1 cancellation for the Liouville function from
Matomaki-Radziwill-Tao Theorem A.1 and uniform non-pretentiousness of
Liouville twisted by Dirichlet characters.

We reduce the major-arc target `H2` to:
1. `H1`: Matomaki-Radziwill-Tao Theorem A.1 (arXiv:1503.05121, Appendix A)
   for 1-bounded completely multiplicative functions on intervals of length
   `10 <= h <= exp(sqrt(log X))`.
2. `H2`: Uniform non-pretentiousness of `liouville * chi` for every
   Dirichlet character `chi` of modulus `d >= 1`.

In `main`, for any fixed `e > 0` and major-arc modulus bound `Q`:
- When `Q = 0`, the major-arc hypothesis is vacuous.
- When `Q >= 1`, we split `[0, 2N)` into a small initial segment `[0, Z0)`
  of size at most `(e / 16) * N` and finitely many dyadic intervals
  `[Z0 * 2^j, 2 * Z0 * 2^j)` covering `[Z0, 2N)`.
- We choose a sub-block length `L <= min(m, exp(sqrt(log(N / (Q * 2^K) - 2))))`
  small enough relative to `m / Q` that the phase `e(beta * r)` varies little
  on each block of length `L`, while `L` remains bounded below by a large
  constant `L0(e, Q)` for `m >= M` and large `N`.
- Grouping each block by `d = gcd(n, q)` and residue classes coprime to `q / d`,
  applying Dirichlet character Parseval and Cauchy-Schwarz reduces to `H1`
  applied to `liouville * chi` on `[Z', 2Z']` and `[2Z', 4Z']`, where `H2`
  supplies the non-pretentiousness lower bound.

The finite residue and character Parseval machinery is adapted from
`Erdos67.erdos_67.R1.H1.R1.H1.R1`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1

open Finset Filter
open scoped BigOperators

/-- Matomaki-Radziwill-Tao, Theorem A.1 (arXiv:1503.05121, Appendix A):
L2 short-interval mean square bound for non-pretentious 1-bounded completely
multiplicative functions `f` with `10 <= h <= exp(sqrt(log X))`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
      C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Uniform non-pretentiousness of Liouville twisted by any Dirichlet character:
for every modulus `d >= 1`, character `chi mod d`, and threshold `M`, for all
sufficiently large `X`, the pretentious distance from `liouville * chi` to
`n ↦ n^(it)` is at least `M` uniformly for `|t| <= X`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ χ : DirichletCharacter ℂ d, ∀ M : ℝ,
    ∀ᶠ X : ℝ in Filter.atTop, ∀ t : ℝ, |t| ≤ X →
      M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 + (χ (p : ZMod d) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)

/- Dirichlet character orthogonality and Parseval -/

lemma char_orth {n : ℕ} [NeZero n] (x y : ZMod n) :
    ∑ χ : DirichletCharacter ℂ n, χ x * star (χ y) =
      if IsUnit y ∧ y = x then (n.totient : ℂ) else 0 := by
  by_cases hy : IsUnit y
  · have hst : ∀ χ : DirichletCharacter ℂ n, star (χ y) = χ y⁻¹ := by
      intro χ
      have h1 : χ y * χ y⁻¹ = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit y hy, map_one]
      have hn : ‖χ y‖ = 1 := by
        obtain ⟨u, rfl⟩ := hy
        exact DirichletCharacter.unit_norm_eq_one χ u
      have : star (χ y) = (χ y)⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
      rw [this, eq_comm]
      exact eq_inv_of_mul_eq_one_right h1
    simp_rw [hst]
    rw [Finset.sum_congr rfl (fun χ _ => mul_comm (χ x) (χ y⁻¹))]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
    simp [hy]
  · have : ∀ χ : DirichletCharacter ℂ n, χ y = 0 := fun χ => χ.map_nonunit hy
    simp [this, hy]

lemma parseval_cx {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ n, (∑ m ∈ J, F m * χ (m : ZMod n)) * star (∑ m ∈ J, F m * χ (m : ZMod n)) =
      n.totient * ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit,
        (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) *
          star (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) := by
  have lhs : ∀ χ : DirichletCharacter ℂ n,
      (∑ m ∈ J, F m * χ (m : ZMod n)) * star (∑ m ∈ J, F m * χ (m : ZMod n)) =
        ∑ m ∈ J, ∑ m' ∈ J, (F m * star (F m')) * (χ (m : ZMod n) * star (χ (m' : ZMod n))) := by
    intro χ
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [star_mul']; ring
  simp_rw [lhs]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (DirichletCharacter ℂ n)))]
  simp_rw [← Finset.mul_sum, char_orth]
  have rhs : ∀ b : ZMod n,
      (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) *
          star (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) =
        ∑ m ∈ J, ∑ m' ∈ J, if (m : ZMod n) = b ∧ (m' : ZMod n) = b then F m * star (F m') else 0 := by
    intro b
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
    split_ifs with h1 <;> simp [h1]
  simp_rw [rhs]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_filter]
  by_cases hu : IsUnit (m' : ZMod n) ∧ (m' : ZMod n) = m
  · rw [if_pos hu, Finset.sum_eq_single (m' : ZMod n)]
    · rw [if_pos hu.1, if_pos ⟨hu.2.symm, rfl⟩]; ring
    · intro b _ hb
      split_ifs with h1 h2 <;> simp_all
    · simp
  · rw [if_neg hu, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with h1 h2
    · exfalso; apply hu; rw [h2.1, h2.2]; exact ⟨h1, rfl⟩
    · simp
    · simp

lemma char_parseval {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ n, ‖∑ m ∈ J, F m * χ (m : ZMod n)‖ ^ 2 =
      n.totient * ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit,
        ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖ ^ 2 := by
  have hsq : ∀ w : ℂ, (‖w‖ ^ 2 : ℝ) = (w * star w).re := by
    intro w; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hsq]
  rw [← Complex.re_sum, parseval_cx, ← Complex.re_sum]
  simp

lemma card_units_filter_le (n : ℕ) [NeZero n] :
    ((univ : Finset (ZMod n)).filter IsUnit).card ≤ n.totient := by
  classical
  have hsub : (univ : Finset (ZMod n)).filter IsUnit ⊆
      Finset.image (Units.val : (ZMod n)ˣ → ZMod n) (Finset.univ : Finset (ZMod n)ˣ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨u, rfl⟩ := hx.2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod n)ˣ).card := Finset.card_image_le
    _ = n.totient := by rw [Finset.card_univ, ZMod.card_units_eq_totient]

lemma char_cs {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit,
        ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖ ≤
      Real.sqrt (∑ χ : DirichletCharacter ℂ n, ‖∑ m ∈ J, F m * χ (m : ZMod n)‖ ^ 2) := by
  rw [char_parseval]
  set s := (univ : Finset (ZMod n)).filter IsUnit
  have h1 := sq_sum_le_card_mul_sum_sq (s := s)
    (f := fun b => ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖)
  have h2 : (s.card : ℝ) ≤ n.totient := by exact_mod_cast card_units_filter_le n
  have h3 : 0 ≤ ∑ b ∈ s, ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _ : (0 : ℝ) ≤ _)]
  apply Real.sqrt_le_sqrt
  calc _ ≤ _ := h1
    _ ≤ _ := by gcongr

lemma range_coprime_sum_eq {n : ℕ} [NeZero n] (J : Finset ℕ) (Φ : Finset ℕ → ℝ) :
    ∑ b ∈ (range n).filter (fun b => Nat.Coprime b n), Φ (J.filter (fun m => m % n = b)) =
      ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit, Φ (J.filter (fun m : ℕ => (m : ZMod n) = b)) := by
  apply Finset.sum_nbij' (fun b : ℕ => (b : ZMod n)) (fun x : ZMod n => x.val)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ZMod.isUnit_iff_coprime b n).2 hb.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hx
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ZMod.val_cast_of_lt hb.1
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    congr 1
    ext m
    simp only [Finset.mem_filter, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb.1]

lemma char_cs_range {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ b ∈ (range n).filter (fun b => Nat.Coprime b n), ‖∑ m ∈ J.filter (fun m => m % n = b), F m‖ ≤
      Real.sqrt (∑ χ : DirichletCharacter ℂ n, ‖∑ m ∈ J, F m * χ (m : ZMod n)‖ ^ 2) := by
  rw [range_coprime_sum_eq J (fun s => ‖∑ m ∈ s, F m‖)]
  exact char_cs J F

/- Finite interval and major-arc block splitting -/

lemma ioc_div_split (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N L d : ℕ) (hd : 0 < d) :
    ‖∑ m ∈ Ioc (N / d) ((N + L) / d), f m‖ ≤ ‖∑ m ∈ Ioc (N / d) (N / d + L / d), f m‖ + 1 := by
  rw [Nat.add_div hd]
  split_ifs
  · rw [Finset.sum_Ioc_succ_top (Nat.le_add_right _ _)]
    exact (norm_add_le _ _).trans (by gcongr; exact hf _)
  · simp

lemma fiber_sum (F : ℕ → ℝ) (hF : ∀ u, 0 ≤ F u) (S T : Finset ℕ) (c d : ℕ) (hd : 0 < d)
    (hmap : ∀ n ∈ S, (n + c) / d ∈ T) : ∑ n ∈ S, F ((n + c) / d) ≤ d * ∑ u ∈ T, F u := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.1 hn).2]), Finset.sum_const,
    nsmul_eq_mul]
  have hc : (S.filter (fun n => (n + c) / d = u)).card ≤ (range d).card := by
    apply Finset.card_le_card_of_injOn (fun n => (n + c) % d)
    · intro n _
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.mod_lt _ hd
    · intro n hn n' hn' he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn hn'
      have e1 := Nat.div_add_mod (n + c) d
      have e2 := Nat.div_add_mod (n' + c) d
      simp only at he
      rw [hn.2, he] at e1
      rw [hn'.2] at e2
      omega
  rw [Finset.card_range] at hc
  have : ((S.filter (fun n => (n + c) / d = u)).card : ℝ) ≤ d := by exact_mod_cast hc
  exact mul_le_mul_of_nonneg_right this (hF u)

lemma int_to_sum (f : ℕ → ℂ) (Z h : ℕ) :
    ∫ x in (Z : ℝ)..(2 * (Z : ℝ)), ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Icc ⌈x⌉₊ ⌊x + (h : ℝ)⌋₊, f n‖ ^ 2 =
      ∑ u ∈ Ico Z (2 * Z), ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 := by
  set F : ℝ → ℝ := fun x => ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Icc ⌈x⌉₊ ⌊x + (h : ℝ)⌋₊, f n‖ ^ 2 with hFdef
  set c : ℕ → ℝ := fun u => ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 with hcdef
  have hF : ∀ u : ℕ, ∀ x ∈ Set.Ioo (u : ℝ) (u + 1), F x = c u := by
    intro u x hx
    have h1 : ⌈x⌉₊ = u + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h2 : ⌊x + (h : ℝ)⌋₊ = u + h := by
      rw [Nat.floor_eq_iff (by linarith [hx.1, (Nat.cast_nonneg u : (0 : ℝ) ≤ u), (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h3 : Icc (u + 1) (u + h) = Ioc u (u + h) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    simp only [hFdef, hcdef, h1, h2, h3]
  have key : ∀ u : ℕ, IntervalIntegrable F MeasureTheory.volume (u : ℝ) ((u : ℝ) + 1) ∧
      ∫ x in (u : ℝ)..((u : ℝ) + 1), F x = c u := by
    intro u
    have hle : (u : ℝ) ≤ u + 1 := by linarith
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, integrableOn_Ioc_iff_integrableOn_Ioo]
      refine (MeasureTheory.integrableOn_const (C := c u) ?_).congr_fun
        (fun x hx => (hF u x hx).symm) measurableSet_Ioo
      simp
    · rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (hF u)]
      simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := F)
    (a := fun k : ℕ => ((Z + k : ℕ) : ℝ)) (n := Z) (fun k _ => by
      have := (key (Z + k)).1
      simpa [Nat.cast_add, add_assoc] using this)
  have e0 : ((Z + 0 : ℕ) : ℝ) = Z := by simp
  have eZ : ((Z + Z : ℕ) : ℝ) = 2 * Z := by push_cast; ring
  simp only [e0, eZ] at hsum
  rw [← hsum, Finset.sum_Ico_eq_sum_range, show 2 * Z - Z = Z by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (key (Z + k)).2
  rw [show (((Z + (k + 1) : ℕ)) : ℝ) = ((Z + k : ℕ) : ℝ) + 1 by push_cast; ring]
  exact this

lemma periodic_shift (ψ : ℕ → ℂ) (q : ℕ) (hper : ∀ m, ψ (m + q) = ψ m) (x t : ℕ) :
    ψ (x + q * t) = ψ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [show x + q * (t + 1) = (x + q * t) + q by ring, hper, ih]

lemma residue_decomp (g : ℕ → ℂ) (hmul : ∀ m n, g (m * n) = g m * g n) (hb : ∀ n, ‖g n‖ ≤ 1)
    (ψ : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (hper : ∀ m, ψ (m + q) = ψ m) (hψ : ∀ m, ‖ψ m‖ ≤ 1)
    (A B : ℕ) :
    ‖∑ m ∈ Ioc A B, g m * ψ m‖ ≤ ∑ d ∈ q.divisors,
      ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
        ‖∑ m ∈ (Ioc (A / d) (B / d)).filter (fun m => m % (q / d) = b), g m‖ := by
  have hmaps : ∀ m ∈ Ioc A B, Nat.gcd m q ∈ q.divisors := fun m _ =>
    Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right m q, hq.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  set q' := q / d with hq'
  have hqq : q = d * q' := (Nat.mul_div_cancel' hdq).symm
  have hq'0 : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have step2 : ∑ m ∈ (Ioc A B).filter (fun m => Nat.gcd m q = d), g m * ψ m =
      ∑ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => Nat.Coprime m' q'), g (d * m') * ψ (d * m') := by
    apply Finset.sum_nbij' (fun m : ℕ => m / d) (fun m' : ℕ => d * m')
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      have hdm : d ∣ m := h3 ▸ Nat.gcd_dvd_left m q
      refine ⟨⟨Nat.div_lt_div_of_lt_of_dvd hdm h1, Nat.div_le_div_right h2⟩, ?_⟩
      have := Nat.coprime_div_gcd_div_gcd (m := m) (n := q) (by rw [h3]; exact hd0)
      rwa [h3] at this
    · intro m' hm'
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hm' ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := (Nat.div_lt_iff_lt_mul hd0).1 h1; linarith [mul_comm m' d]
      · have := (Nat.le_div_iff_mul_le hd0).1 h2; linarith [mul_comm m' d]
      · rw [hqq, Nat.gcd_mul_left, h3, mul_one]
    · intro m hm
      simp only [Finset.mem_filter] at hm
      have hdm : d ∣ m := hm.2 ▸ Nat.gcd_dvd_left m q
      exact Nat.mul_div_cancel' hdm
    · intro m' _
      exact Nat.mul_div_cancel_left m' hd0
    · intro m hm
      simp only [Finset.mem_filter] at hm
      have hdm : d ∣ m := hm.2 ▸ Nat.gcd_dvd_left m q
      rw [Nat.mul_div_cancel' hdm]
  rw [step2]
  have hmaps2 : ∀ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => Nat.Coprime m' q'),
      m' % q' ∈ (range q').filter (fun b => Nat.Coprime b q') := by
    intro m' hm'
    simp only [Finset.mem_filter, Finset.mem_range] at hm' ⊢
    refine ⟨Nat.mod_lt _ hq'0, ?_⟩
    have := hm'.2
    unfold Nat.Coprime at this ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm, this]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hbm => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hbm
  have hset : ((Ioc (A / d) (B / d)).filter (fun m' => Nat.Coprime m' q')).filter
      (fun m' => m' % q' = b) = (Ioc (A / d) (B / d)).filter (fun m' => m' % q' = b) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro m' _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have := hbm.2
      rw [← h] at this
      unfold Nat.Coprime at this ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm] at this
      exact this
  rw [hset]
  have hconst : ∀ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => m' % q' = b),
      g (d * m') * ψ (d * m') = (g d * ψ (d * b)) * g m' := by
    intro m' hm'
    simp only [Finset.mem_filter] at hm'
    have : d * m' = d * b + q * (m' / q') := by
      conv_lhs => rw [← Nat.mod_add_div m' q', hm'.2]
      rw [hqq]; ring
    rw [this, periodic_shift ψ q hper, ← this, hmul]
    ring
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, norm_mul]
  have h1 : ‖g d * ψ (d * b)‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖g d‖ * ‖ψ (d * b)‖ ≤ 1 * 1 := by
          gcongr
          · exact hb d
          · exact hψ _
      _ = 1 := one_mul _
  calc _ ≤ 1 * ‖∑ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => m' % q' = b), g m'‖ := by
        gcongr
    _ = _ := one_mul _

lemma blocks_split (F : ℕ → ℂ) (L K : ℕ) :
    ∑ j ∈ Ioc 0 (K * L), F j = ∑ k ∈ range K, ∑ j ∈ Ioc (k * L) (k * L + L), F j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, show (K + 1) * L = K * L + L by ring,
      Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.le_add_right _ _)]

lemma blocks (v w : ℕ → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) (H L : ℕ) (hL : 0 < L)
    (δ : ℝ) (hδ : ∀ k j : ℕ, k * L < j → j ≤ k * L + L → ‖w j - w (k * L)‖ ≤ δ) :
    ‖∑ j ∈ Icc 1 H, v j * w j‖ ≤
      ∑ k ∈ range (H / L), ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ + (H / L : ℕ) * L * δ + L := by
  have hIcc : Icc 1 H = Ioc 0 H := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hKL : H / L * L ≤ H := Nat.div_mul_le_self H L
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hKL, blocks_split]
  have hblock : ∀ k : ℕ, ‖∑ j ∈ Ioc (k * L) (k * L + L), v j * w j‖ ≤
      ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ + L * δ := by
    intro k
    have e : ∑ j ∈ Ioc (k * L) (k * L + L), v j * w j =
        w (k * L) * ∑ j ∈ Ioc (k * L) (k * L + L), v j +
          ∑ j ∈ Ioc (k * L) (k * L + L), v j * (w j - w (k * L)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ 1 * ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ := by gcongr; exact hw _
        _ = _ := one_mul _
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Ioc (k * L) (k * L + L), ‖v j * (w j - w (k * L))‖
          ≤ ∑ j ∈ Ioc (k * L) (k * L + L), δ := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Ioc] at hj
            rw [norm_mul]
            calc _ ≤ 1 * δ := by
                  gcongr
                  · exact hv j
                  · exact hδ k j hj.1 hj.2
              _ = δ := one_mul _
        _ = L * δ := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.add_sub_cancel_left]
  have hrem : ‖∑ j ∈ Ioc (H / L * L) H, v j * w j‖ ≤ L := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Ioc (H / L * L) H, ‖v j * w j‖ ≤ ∑ j ∈ Ioc (H / L * L) H, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc _ ≤ (1 : ℝ) * 1 := by
                gcongr
                · exact hv j
                · exact hw j
            _ = 1 := one_mul _
      _ ≤ L := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          have := Nat.mod_add_div H L
          have h2 := Nat.mod_lt H hL
          have : H - H / L * L ≤ L := by
            have : H / L * L = L * (H / L) := mul_comm _ _
            omega
          exact_mod_cast this
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ k ∈ range (H / L), ∑ j ∈ Ioc (k * L) (k * L + L), v j * w j‖ ≤
      ∑ k ∈ range (H / L), ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ + (H / L : ℕ) * L * δ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hblock k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  linarith

lemma exp_phase_diff (β x y : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * β * x) - Complex.exp (2 * Real.pi * Complex.I * β * y)‖ ≤
      2 * Real.pi * |β| * |x - y| := by
  have e : Complex.exp (2 * Real.pi * Complex.I * β * x) - Complex.exp (2 * Real.pi * Complex.I * β * y) =
      Complex.exp (2 * Real.pi * Complex.I * β * y) *
        (Complex.exp (Complex.I * ((2 * Real.pi * β * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul]
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * β * y)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I * β * y : ℂ) = ((2 * Real.pi * β * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos]

lemma per_n_bound (g : ℕ → ℂ) (hmul : ∀ m n, g (m * n) = g m * g n) (hb : ∀ n, ‖g n‖ ≤ 1)
    (q : ℕ) (hq : 0 < q) (a : ℤ) (α : ℝ) (H L : ℕ) (hL : 0 < L) (n : ℕ) :
    ‖∑ j ∈ Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
      ∑ k ∈ range (H / L), ∑ d ∈ q.divisors,
        ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
          ‖∑ m ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun m => m % (q / d) = b), g m‖ +
      (H / L : ℕ) * L * (2 * Real.pi * |α - a / q| * L) + L := by
  set β : ℝ := α - a / q with hβ
  set θ : ℝ := (a : ℝ) / q with hθ
  set ψ : ℕ → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I * θ * ((m : ℝ) : ℂ)) with hψdef
  set v : ℕ → ℂ := fun j => g (n + j) * ψ (n + j) with hvdef
  set w : ℕ → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * β * ((j : ℝ) : ℂ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * θ * ((n : ℝ) : ℂ))) with hwdef
  have hnorm_exp : ∀ r : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
    intro r
    rw [show (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hψ1 : ∀ m, ‖ψ m‖ ≤ 1 := by
    intro m
    simp only [hψdef]
    rw [show (2 * Real.pi * Complex.I * θ * ((m : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((θ * m : ℝ) : ℂ) by
      push_cast; ring, hnorm_exp]
  have hw1 : ∀ j, ‖w j‖ ≤ 1 := by
    intro j
    simp only [hwdef]
    rw [norm_mul,
      show (2 * Real.pi * Complex.I * β * ((j : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((β * j : ℝ) : ℂ) by
        push_cast; ring,
      show -(2 * Real.pi * Complex.I * θ * ((n : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((-(θ * n)) : ℝ) by
        push_cast; ring, hnorm_exp, hnorm_exp, one_mul]
  have hv1 : ∀ j, ‖v j‖ ≤ 1 := by
    intro j
    simp only [hvdef]
    rw [norm_mul]
    calc _ ≤ (1 : ℝ) * 1 := by
          gcongr
          · exact hb _
          · exact hψ1 _
      _ = 1 := one_mul _
  have hper : ∀ m, ψ (m + q) = ψ m := by
    intro m
    simp only [hψdef]
    have : (2 * Real.pi * Complex.I * θ * (((m + q : ℕ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * θ * ((m : ℝ) : ℂ) + (a : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [hθ]
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      field_simp
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hδ : ∀ k j : ℕ, k * L < j → j ≤ k * L + L → ‖w j - w (k * L)‖ ≤ 2 * Real.pi * |β| * L := by
    intro k j h1 h2
    simp only [hwdef]
    rw [← sub_mul, norm_mul,
      show -(2 * Real.pi * Complex.I * θ * ((n : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((-(θ * n)) : ℝ) by
        push_cast; ring, hnorm_exp, mul_one]
    refine (exp_phase_diff β j ((k * L : ℕ) : ℝ)).trans ?_
    have h1' : ((k * L : ℕ) : ℝ) < j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ ((k * L : ℕ) : ℝ) + L := by exact_mod_cast h2
    have : |(j : ℝ) - ((k * L : ℕ) : ℝ)| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    gcongr
  have heq : ∀ j, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) = v j * w j := by
    intro j
    simp only [hvdef, hwdef, hψdef]
    have e4 : ∀ x y z w' : ℂ, x * y * (z * w') = x * (y * z * w') := by intros; ring
    rw [e4, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [hβ, hθ]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => heq j)]
  refine (blocks v w hv1 hw1 H L hL _ hδ).trans ?_
  gcongr with k hk
  have hshift : ∑ j ∈ Ioc (k * L) (k * L + L), v j = ∑ m ∈ Ioc (n + k * L) (n + k * L + L), g m * ψ m := by
    apply Finset.sum_nbij' (fun j : ℕ => n + j) (fun m : ℕ => m - n)
    · intro j hj; simp only [Finset.mem_Ioc] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_Ioc] at hm ⊢; omega
    · intro j _; simp
    · intro m hm; simp only [Finset.mem_Ioc] at hm; omega
    · intro j _; rfl
  rw [hshift]
  exact residue_decomp g hmul hb ψ q hq hper hψ1 (n + k * L) (n + k * L + L)

/- Linking `H1` and `H2` to the dyadic short-interval bound -/

lemma exp_sqrt_log_mono (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.exp (Real.sqrt (Real.log a)) ≤ Real.exp (Real.sqrt (Real.log b)) :=
  Real.exp_le_exp.2 (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hab))

lemma H1_block (C X₀ : ℝ)
    (hH1 : ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ M : ℝ, 1 ≤ M →
      (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
      (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)))
    (f : ℕ → ℂ) (hf1 : f 1 = 1) (hfm : ∀ m n : ℕ, f (m * n) = f m * f n) (hfb : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (Z h : ℕ) (hX₀ : X₀ ≤ Z) (h10 : 10 ≤ h) (hZ10 : 10 ≤ Z)
    (hhZ : (h : ℝ) ≤ Real.exp (Real.sqrt (Real.log Z))) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ t : ℝ, |t| ≤ Z → M ≤ ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) :
    ∑ u ∈ Ico Z (2 * Z), ‖∑ n ∈ Ioc u (u + h), f n‖ ^ 2 ≤
      (h : ℝ) ^ 2 * Z * (C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log Z ^ (1 / 50 : ℝ))) := by
  have hZpos : (0 : ℝ) < Z := by
    have : (10 : ℝ) ≤ Z := by exact_mod_cast hZ10
    linarith
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have key := hH1 Z h hX₀ (by exact_mod_cast h10) hhZ f hf1 hfm hfb M hM1
    (by simpa [Nat.floor_natCast] using hM)
  rw [int_to_sum] at key
  have e : ∀ u, ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 =
      ‖∑ n ∈ Ioc u (u + h), f n‖ ^ 2 / (h : ℝ) ^ 2 := by
    intro u
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hhpos]
    ring
  simp_rw [e, ← Finset.sum_div] at key
  set S := ∑ u ∈ Ico Z (2 * Z), ‖∑ n ∈ Ioc u (u + h), f n‖ ^ 2
  have : S = (h : ℝ) ^ 2 * Z * (1 / (Z : ℝ) * (S / (h : ℝ) ^ 2)) := by
    field_simp
  rw [this]
  gcongr

lemma sqrt_add_le' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma sum_sqrt_le (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) :
    ∑ n ∈ s, Real.sqrt (x n) ≤ Real.sqrt (s.card * ∑ n ∈ s, x n) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun n => Real.sqrt (x n))
  simp only [Real.sq_sqrt (hx _)] at h1
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun n _ => Real.sqrt_nonneg (x n))]
  exact Real.sqrt_le_sqrt h1

lemma card_chars_le (q₀ : ℕ) [NeZero q₀] :
    (Fintype.card (DirichletCharacter ℂ q₀) : ℝ) ≤ q₀ := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact_mod_cast Nat.totient_le q₀

lemma avg_kd (C X₀ : ℝ)
    (hH1 : ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ M : ℝ, 1 ≤ M →
      (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
      (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)))
    (g : ℕ → ℂ) (hg1 : g 1 = 1) (hmul : ∀ m n : ℕ, g (m * n) = g m * g n) (hb : ∀ n : ℕ, ‖g n‖ ≤ 1)
    (q₀ : ℕ) [NeZero q₀] (d L c Y Z : ℕ) (hd : 0 < d)
    (hmap : ∀ n ∈ Ico Y (2 * Y), (n + c) / d ∈ Ico Z (2 * (2 * Z)))
    (hdZ : d * Z ≤ Y) (hX₀ : X₀ ≤ Z) (h10 : 10 ≤ L / d) (hZ10 : 10 ≤ Z)
    (hhZ : ((L / d : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log Z)))
    (M : ℝ) (hM1 : 1 ≤ M) (E : ℝ)
    (hM : ∀ χ : DirichletCharacter ℂ q₀, ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) → ∀ t : ℝ, |t| ≤ Z' →
      M ≤ ∑ p ∈ (Finset.Icc 1 Z').filter Nat.Prime,
        (1 - (g p * χ (p : ZMod q₀) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ))
    (hE : ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) →
      C * (Real.exp (-M) * M + Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 / Real.log ((L / d : ℕ) : ℝ) ^ 2 +
          1 / Real.log Z' ^ (1 / 50 : ℝ)) ≤ E) :
    ∑ n ∈ Ico Y (2 * Y), ∑ b ∈ (range q₀).filter (fun b => Nat.Coprime b q₀),
        ‖∑ m ∈ (Ioc ((n + c) / d) ((n + c + L) / d)).filter (fun m => m % q₀ = b), g m‖ ≤
      Y * ((L / d : ℕ) : ℝ) * Real.sqrt (6 * q₀ * E) + Y * Real.sqrt (2 * q₀) := by
  set h := L / d with hh
  set F : DirichletCharacter ℂ q₀ → ℕ → ℝ :=
    fun χ u => ‖∑ m ∈ Ioc u (u + h), g m * χ (m : ZMod q₀)‖ ^ 2 with hFdef
  set N : ℝ := (Fintype.card (DirichletCharacter ℂ q₀) : ℝ) with hNdef
  have hN : N ≤ q₀ := card_chars_le q₀
  have hF0 : ∀ χ u, 0 ≤ F χ u := fun χ u => by positivity
  have hf1 : ∀ χ : DirichletCharacter ℂ q₀, (fun m : ℕ => g m * χ (m : ZMod q₀)) 1 = 1 := by
    intro χ; simp [hg1]
  have hfm : ∀ χ : DirichletCharacter ℂ q₀, ∀ m n : ℕ,
      (fun m : ℕ => g m * χ (m : ZMod q₀)) (m * n) =
        (fun m : ℕ => g m * χ (m : ZMod q₀)) m * (fun m : ℕ => g m * χ (m : ZMod q₀)) n := by
    intro χ m n; simp only [hmul, Nat.cast_mul, map_mul]; ring
  have hfb : ∀ χ : DirichletCharacter ℂ q₀, ∀ n : ℕ, ‖(fun m : ℕ => g m * χ (m : ZMod q₀)) n‖ ≤ 1 := by
    intro χ n
    simp only [norm_mul]
    calc _ ≤ (1 : ℝ) * 1 := by
          gcongr
          · exact hb n
          · exact DirichletCharacter.norm_le_one χ _
      _ = 1 := one_mul _
  have hblock : ∀ χ : DirichletCharacter ℂ q₀, ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) →
      ∑ u ∈ Ico Z' (2 * Z'), F χ u ≤ (h : ℝ) ^ 2 * Z' * E := by
    intro χ Z' hZ'
    have hZZ' : Z ≤ Z' := by rcases hZ' with rfl | rfl <;> omega
    have hZZ'r : (Z : ℝ) ≤ Z' := by exact_mod_cast hZZ'
    have := H1_block C X₀ hH1 _ (hf1 χ) (hfm χ) (hfb χ) Z' h (hX₀.trans hZZ'r) h10 (by omega)
      (hhZ.trans (exp_sqrt_log_mono _ _ (by exact_mod_cast (show 1 ≤ Z by omega)) hZZ'r))
      M hM1 (fun t ht => by simpa [mul_assoc] using hM χ Z' hZ' t ht)
    refine this.trans ?_
    gcongr
    exact hE Z' hZ'
  have hE0 : 0 ≤ E := by
    have h1 := hblock 1 Z (Or.inl rfl)
    have h2 : 0 ≤ ∑ u ∈ Ico Z (2 * Z), F 1 u := Finset.sum_nonneg fun u _ => hF0 1 u
    have h3 : (0 : ℝ) < (h : ℝ) ^ 2 * Z := by
      have : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
      positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have hfour : ∀ χ : DirichletCharacter ℂ q₀,
      ∑ u ∈ Ico Z (2 * (2 * Z)), F χ u ≤ 3 * (h : ℝ) ^ 2 * Z * E := by
    intro χ
    rw [← Finset.sum_Ico_consecutive _ (by omega : Z ≤ 2 * Z) (by omega : 2 * Z ≤ 2 * (2 * Z))]
    have h1 := hblock χ Z (Or.inl rfl)
    have h2 := hblock χ (2 * Z) (Or.inr rfl)
    push_cast at h2
    linarith
  have hpt : ∀ n, ∑ b ∈ (range q₀).filter (fun b => Nat.Coprime b q₀),
        ‖∑ m ∈ (Ioc ((n + c) / d) ((n + c + L) / d)).filter (fun m => m % q₀ = b), g m‖ ≤
      Real.sqrt (2 * ∑ χ, F χ ((n + c) / d)) + Real.sqrt (2 * N) := by
    intro n
    refine (char_cs_range (Ioc ((n + c) / d) ((n + c + L) / d)) g).trans ?_
    refine le_trans ?_ (sqrt_add_le' _ _ (by positivity) (by positivity))
    apply Real.sqrt_le_sqrt
    have : ∀ χ : DirichletCharacter ℂ q₀,
        ‖∑ m ∈ Ioc ((n + c) / d) ((n + c + L) / d), g m * χ (m : ZMod q₀)‖ ^ 2 ≤
          2 * F χ ((n + c) / d) + 2 := by
      intro χ
      have h1 := ioc_div_split (fun m => g m * χ (m : ZMod q₀)) (hfb χ) (n + c) L d hd
      rw [← hh] at h1
      have h0 := norm_nonneg (∑ m ∈ Ioc ((n + c) / d) ((n + c + L) / d), g m * χ (m : ZMod q₀))
      simp only [hFdef]
      set x := ‖∑ m ∈ Ioc ((n + c) / d) ((n + c) / d + h), g m * χ (m : ZMod q₀)‖
      nlinarith [mul_self_le_mul_self h0 h1, sq_nonneg (x - 1)]
    calc _ ≤ ∑ χ : DirichletCharacter ℂ q₀, (2 * F χ ((n + c) / d) + 2) := Finset.sum_le_sum fun χ _ => this χ
      _ = 2 * ∑ χ, F χ ((n + c) / d) + 2 * N := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            hNdef]; ring
  refine (Finset.sum_le_sum fun n _ => hpt n).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    show 2 * Y - Y = Y by omega]
  have hsN : Real.sqrt (2 * N) ≤ Real.sqrt (2 * q₀) := Real.sqrt_le_sqrt (by linarith)
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hmain : ∑ n ∈ Ico Y (2 * Y), Real.sqrt (2 * ∑ χ, F χ ((n + c) / d)) ≤
      Y * (h : ℝ) * Real.sqrt (6 * q₀ * E) := by
    refine (sum_sqrt_le _ _ (fun n => by positivity)).trans ?_
    rw [Nat.card_Ico, show 2 * Y - Y = Y by omega]
    have hC : ∑ n ∈ Ico Y (2 * Y), 2 * ∑ χ, F χ ((n + c) / d) ≤ 2 * (N * (3 * (h : ℝ) ^ 2 * Y * E)) := by
      rw [← Finset.mul_sum]
      gcongr
      rw [Finset.sum_comm]
      calc ∑ χ : DirichletCharacter ℂ q₀, ∑ n ∈ Ico Y (2 * Y), F χ ((n + c) / d)
          ≤ ∑ χ : DirichletCharacter ℂ q₀, (d : ℝ) * (3 * (h : ℝ) ^ 2 * Z * E) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            refine (fiber_sum (F χ) (hF0 χ) _ _ c d hd hmap).trans ?_
            gcongr
            exact hfour χ
        _ ≤ ∑ χ : DirichletCharacter ℂ q₀, 3 * (h : ℝ) ^ 2 * Y * E := by
            refine Finset.sum_le_sum fun χ _ => ?_
            have : (d : ℝ) * Z ≤ Y := by exact_mod_cast hdZ
            have h3 : 0 ≤ 3 * (h : ℝ) ^ 2 * E := by positivity
            nlinarith
        _ = N * (3 * (h : ℝ) ^ 2 * Y * E) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc Real.sqrt (Y * ∑ n ∈ Ico Y (2 * Y), 2 * ∑ χ, F χ ((n + c) / d))
        ≤ Real.sqrt ((Y * h) ^ 2 * (6 * q₀ * E)) := by
          apply Real.sqrt_le_sqrt
          have h4 : 0 ≤ 3 * (h : ℝ) ^ 2 * Y * E := by positivity
          calc _ ≤ (Y : ℝ) * (2 * (N * (3 * (h : ℝ) ^ 2 * Y * E))) := by gcongr
            _ ≤ (Y : ℝ) * (2 * (q₀ * (3 * (h : ℝ) ^ 2 * Y * E))) := by gcongr
            _ = _ := by ring
      _ = Y * h * Real.sqrt (6 * q₀ * E) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have : (Y : ℝ) * Real.sqrt (2 * N) ≤ Y * Real.sqrt (2 * q₀) := by gcongr
  linarith

lemma divisors_harmonic (q L : ℕ) :
    ∑ d ∈ q.divisors, ((L / d : ℕ) : ℝ) ≤ L * (1 + Real.log q) := by
  have h1 : ∀ d ∈ q.divisors, ((L / d : ℕ) : ℝ) ≤ L * (1 / (d : ℝ)) := by
    intro d _
    rw [mul_one_div]
    exact Nat.cast_div_le
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  have hsub : q.divisors ⊆ Icc 1 q := by
    intro d hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  calc ∑ d ∈ q.divisors, 1 / (d : ℝ) ≤ ∑ d ∈ Icc 1 q, 1 / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic q : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        simp only [one_div]
    _ ≤ 1 + Real.log q := harmonic_le_one_add_log q

/- Elementary real and dyadic helpers -/

lemma log_log_sq_div_le {h : ℝ} (hh : 3 ≤ h) :
    Real.log (Real.log h) ^ 2 / Real.log h ^ 2 ≤ 4 / Real.log h := by
  have hlog1 : 1 ≤ Real.log h := by
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlogpos : 0 < Real.log h := by linarith
  have hll0 : 0 ≤ Real.log (Real.log h) := Real.log_nonneg hlog1
  have hll_le : Real.log (Real.log h) ≤ 2 * Real.sqrt (Real.log h) := by
    have hsq : Real.log (Real.log h) = 2 * Real.log (Real.sqrt (Real.log h)) := by
      have : Real.log h = Real.sqrt (Real.log h) ^ 2 := (Real.sq_sqrt hlogpos.le).symm
      conv_lhs => rw [this, Real.log_pow]
      ring
    rw [hsq]
    have hself := Real.log_le_self (Real.sqrt_nonneg (Real.log h))
    linarith
  have hsq_le : Real.log (Real.log h) ^ 2 ≤ 4 * Real.log h := by
    have := mul_self_le_mul_self hll0 hll_le
    rw [← sq, ← sq] at this
    calc Real.log (Real.log h) ^ 2 ≤ (2 * Real.sqrt (Real.log h)) ^ 2 := this
      _ = 4 * Real.sqrt (Real.log h) ^ 2 := by ring
      _ = 4 * Real.log h := by rw [Real.sq_sqrt hlogpos.le]
  rw [div_le_div_iff₀ (sq_pos_of_pos hlogpos) hlogpos]
  nlinarith

lemma exp_neg_mul_le {M : ℝ} (hM : 0 < M) :
    Real.exp (-M) * M ≤ 2 / M := by
  have hpow : M ^ 2 / 2 ≤ Real.exp M := by
    have h := Real.sum_le_exp_of_nonneg hM.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hexp : Real.exp (-M) = (Real.exp M)⁻¹ := Real.exp_neg M
  rw [hexp, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos M) hM]
  nlinarith

lemma liouville_mul_char_pretentious (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) (p : ℕ)
    (hp : p.Prime) :
    (1 - ((ArithmeticFunction.liouville p : ℂ) * χ (p : ZMod d) *
        Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) =
      (1 + (χ (p : ZMod d) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) := by
  have hlp : ArithmeticFunction.liouville p = -1 := by
    rw [ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]
    norm_num
  rw [hlp]
  simp [sub_eq_add_neg]

lemma sum_dyadic_cover (Φ : ℕ → ℝ) (hΦ : ∀ n, 0 ≤ Φ n) (Z₀ K b N : ℕ)
    (hZ₀ : 1 ≤ Z₀) (hN : 2 * N ≤ Z₀ * 2 ^ (K + 1)) (hb : b ≤ N) :
    ∑ n ∈ Ico b (b + N), Φ n ≤
      (∑ n ∈ Ico 0 Z₀, Φ n) + ∑ j ∈ range (K + 1), ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n := by
  have hsub : Ico b (b + N) ⊆ Ico 0 (Z₀ * 2 ^ (K + 1)) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn ⊢
    omega
  have h1 : ∑ n ∈ Ico b (b + N), Φ n ≤ ∑ n ∈ Ico 0 (Z₀ * 2 ^ (K + 1)), Φ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hΦ _)
  have hsplit : ∑ n ∈ Ico 0 (Z₀ * 2 ^ (K + 1)), Φ n =
      (∑ n ∈ Ico 0 Z₀, Φ n) + ∑ n ∈ Ico Z₀ (Z₀ * 2 ^ (K + 1)), Φ n := by
    have hle : Z₀ ≤ Z₀ * 2 ^ (K + 1) := Nat.le_mul_of_pos_right Z₀ (by positivity)
    exact (Finset.sum_Ico_consecutive Φ (Nat.zero_le Z₀) hle).symm
  have hdyad : ∀ m : ℕ, ∑ n ∈ Ico Z₀ (Z₀ * 2 ^ m), Φ n =
      ∑ j ∈ range m, ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1' : Z₀ ≤ Z₀ * 2 ^ m := Nat.le_mul_of_pos_right Z₀ (by positivity)
      have h2' : Z₀ * 2 ^ m ≤ Z₀ * 2 ^ (m + 1) := by
        rw [pow_succ]; nlinarith
      rw [← show Z₀ * 2 ^ (m + 1) = 2 * (Z₀ * 2 ^ m) by rw [pow_succ]; ring]
      exact (Finset.sum_Ico_consecutive Φ h1' h2').symm
  rw [hsplit, hdyad (K + 1)] at h1
  exact h1

lemma sum_dyadic_geom (Z₀ m : ℕ) :
    ∑ j ∈ range m, ((Z₀ * 2 ^ j : ℕ) : ℝ) ≤ (Z₀ * 2 ^ m : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    linarith

lemma sum_dyadic_blocks_le (m L q : ℕ) (hq : 0 < q) (a : ℤ) (α : ℝ)
    (hL : 0 < L)
    (Y : ℕ) (S_avg : ℝ)
    (hbound : ∑ n ∈ Ico Y (2 * Y),
      ∑ k ∈ range ((2 * m) / L), ∑ d ∈ q.divisors,
        ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
          ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
            (ArithmeticFunction.liouville u : ℂ)‖ ≤
      S_avg) :
    ∑ n ∈ Ico Y (2 * Y), ‖∑ j ∈ Icc 1 (2 * m),
      (ArithmeticFunction.liouville (n + j) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
      S_avg + (Y : ℝ) * (((2 * m) / L : ℕ) : ℝ) * L * (2 * Real.pi * |α - a / q| * L) +
        (Y : ℝ) * L := by
  have hg1 : ∀ n, ‖(ArithmeticFunction.liouville n : ℂ)‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp [ArithmeticFunction.liouville_apply hn]
  have hgm : ∀ u v : ℕ, (ArithmeticFunction.liouville (u * v) : ℂ) =
      (ArithmeticFunction.liouville u : ℂ) * (ArithmeticFunction.liouville v : ℂ) := by
    intro u v
    rw [ArithmeticFunction.liouville_apply_mul]
    push_cast
    ring
  have hpt : ∀ n ∈ Ico Y (2 * Y),
      ‖∑ j ∈ Icc 1 (2 * m),
        (ArithmeticFunction.liouville (n + j) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        (∑ k ∈ range ((2 * m) / L), ∑ d ∈ q.divisors,
          ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
            ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
              (ArithmeticFunction.liouville u : ℂ)‖) +
          (((2 * m) / L : ℕ) : ℝ) * L * (2 * Real.pi * |α - a / q| * L) + L := by
    intro n _
    exact per_n_bound (fun u => (ArithmeticFunction.liouville u : ℂ)) hgm hg1 q hq a α (2 * m) L hL n
  calc ∑ n ∈ Ico Y (2 * Y), ‖∑ j ∈ Icc 1 (2 * m),
        (ArithmeticFunction.liouville (n + j) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖
      ≤ ∑ n ∈ Ico Y (2 * Y),
          ((∑ k ∈ range ((2 * m) / L), ∑ d ∈ q.divisors,
            ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
              ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
                (ArithmeticFunction.liouville u : ℂ)‖) +
            (((2 * m) / L : ℕ) : ℝ) * L * (2 * Real.pi * |α - a / q| * L) + L) :=
        Finset.sum_le_sum hpt
    _ = (∑ n ∈ Ico Y (2 * Y), ∑ k ∈ range ((2 * m) / L), ∑ d ∈ q.divisors,
          ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
            ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
              (ArithmeticFunction.liouville u : ℂ)‖) +
          (Y : ℝ) * (((2 * m) / L : ℕ) : ℝ) * L * (2 * Real.pi * |α - a / q| * L) + (Y : ℝ) * L := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, show 2 * Y - Y = Y by omega,
          nsmul_eq_mul]
        ring
    _ ≤ _ := by linarith

/- Main Reduction Theorem -/

private lemma dyadic_block_bound (C X₀ e : ℝ) (Q q m L Y : ℕ) (a : ℤ) (α : ℝ)
    (E M₁ W_cap X_np δ₁ : ℝ) (L₀_log L₀_rem L₀ : ℕ)
    (he : 0 < e) (hCpos : 0 < C) (hQpos : 0 < Q) (hq1 : 1 ≤ q) (hqQ : q ≤ Q)
    (hmpos : 0 < m) (hL_pos : 0 < L) (h2m_le_Y : 2 * m ≤ Y)
    (hEpos : 0 < E) (hE_bound : (1 + Real.log Q) * Real.sqrt (6 * Q * E) ≤ e / 64)
    (hM₁_ge1 : 1 ≤ M₁) (hM₁_err : C * (Real.exp (-M₁) * M₁) ≤ E / 3)
    (hL_ge_L₀ : L₀ ≤ L) (hL₀_10Q : 10 * Q ≤ L₀)
    (hL₀_log : L₀_log ≤ L₀) (hL₀_log_def : L₀_log = Q * (Nat.ceil (Real.exp (12 * C / E)) + 3))
    (hL₀_rem : L₀_rem ≤ L₀) (hL₀_rem_def : L₀_rem = Nat.ceil (128 * Q * Real.sqrt (2 * Q) / e) + 1)
    (hL_le_delta_m : (L : ℝ) ≤ δ₁ * (m : ℝ))
    (hδ₁_le : δ₁ ≤ e / (128 * Real.pi * Q)) (_hδ₁_pos : 0 < δ₁)
    (hL_le_exp : (L : ℝ) ≤ Real.exp (Real.sqrt (Real.log W_cap)))
    (hW_ge_10 : 10 ≤ W_cap) (hW_ge_X0 : X₀ ≤ W_cap) (hW_ge_Xnp : X_np ≤ W_cap)
    (hW_ge_log50 : Real.exp ((3 * C / E) ^ 50) ≤ W_cap)
    (hY_div_W : ∀ d : ℕ, 1 ≤ d → d ≤ Q → W_cap ≤ ((Y / d : ℕ) : ℝ))
    (hH1 : ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ M : ℝ, 1 ≤ M →
      (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
      (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)))
    (hX_np : ∀ X : ℝ, X_np ≤ X → ∀ d ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ d, ∀ t : ℝ, |t| ≤ X →
      M₁ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 + (χ (p : ZMod d) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ))
    (hα_arc : |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (m : ℝ)) :
    ∑ n ∈ Ico Y (2 * Y), ‖∑ j ∈ Icc 1 (2 * m), (ArithmeticFunction.liouville (n + j) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
      (e / 8) * (m : ℝ) * (Y : ℝ) := by
  have hQrpos : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hkd : ∀ k ∈ range ((2 * m) / L), ∀ d ∈ q.divisors,
      ∑ n ∈ Ico Y (2 * Y), ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
        ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
          (ArithmeticFunction.liouville u : ℂ)‖ ≤
        (Y : ℝ) * ((L / d : ℕ) : ℝ) * Real.sqrt (6 * ((q / d : ℕ) : ℝ) * E) +
          (Y : ℝ) * Real.sqrt (2 * ((q / d : ℕ) : ℝ)) := by
    intro k hk d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdQ : d ≤ Q := (Nat.le_of_dvd (by omega) hdq).trans hqQ
    set q₀ : ℕ := q / d with hq₀def
    have hq₀1 : 1 ≤ q₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd1
    have hq₀Q : q₀ ≤ Q := (Nat.div_le_self q d).trans hqQ
    have : NeZero q₀ := ⟨by omega⟩
    set Z' : ℕ := Y / d with hZ'def
    have hW_Z' : W_cap ≤ (Z' : ℝ) := hY_div_W d hd1 hdQ
    have hZ'10 : 10 ≤ Z' := by
      have : (10 : ℝ) ≤ (Z' : ℝ) := hW_ge_10.trans hW_Z'
      exact_mod_cast this
    have hkL : k * L < 2 * m := by
      have hklt : k < (2 * m) / L := Finset.mem_range.1 hk
      calc k * L < ((2 * m) / L) * L := Nat.mul_lt_mul_of_pos_right hklt hL_pos
        _ ≤ 2 * m := Nat.div_mul_le_self (2 * m) L
    have hmap : ∀ n ∈ Ico Y (2 * Y), (n + k * L) / d ∈ Ico Z' (2 * (2 * Z')) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn ⊢
      refine ⟨Nat.div_le_div_right (by omega : Y ≤ n + k * L), ?_⟩
      rw [Nat.div_lt_iff_lt_mul hd1]
      have hYlt : Y < (Z' + 1) * d := by
        have h := Nat.lt_div_mul_add (a := Y) (b := d) hd1
        rw [← hZ'def] at h
        linarith
      have : 3 * (Z' + 1) ≤ 4 * Z' := by omega
      calc n + k * L < 3 * Y := by omega
        _ < 3 * ((Z' + 1) * d) := by gcongr
        _ = 3 * (Z' + 1) * d := by ring
        _ ≤ (2 * (2 * Z')) * d := Nat.mul_le_mul_right d (by omega : 3 * (Z' + 1) ≤ 2 * (2 * Z'))
    have hdZ : d * Z' ≤ Y := by
      rw [mul_comm]; exact Nat.div_mul_le_self Y d
    have hX₀Z' : X₀ ≤ (Z' : ℝ) := hW_ge_X0.trans hW_Z'
    have hL_d_10 : 10 ≤ L / d := by
      have h10Q : 10 * Q ≤ L := hL₀_10Q.trans hL_ge_L₀
      have h10d : 10 * d ≤ L := (Nat.mul_le_mul_left 10 hdQ).trans h10Q
      exact (Nat.le_div_iff_mul_le hd1).2 (by linarith)
    have hhZ' : ((L / d : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log (Z' : ℝ))) := by
      have h1 : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L d
      have h2 : Real.exp (Real.sqrt (Real.log W_cap)) ≤ Real.exp (Real.sqrt (Real.log (Z' : ℝ))) :=
        exp_sqrt_log_mono W_cap Z' (by linarith) hW_Z'
      exact h1.trans (hL_le_exp.trans h2)
    have hM_cond : ∀ χ : DirichletCharacter ℂ q₀, ∀ Z'' : ℕ, (Z'' = Z' ∨ Z'' = 2 * Z') →
        ∀ t : ℝ, |t| ≤ Z'' →
          M₁ ≤ ∑ p ∈ (Finset.Icc 1 Z'').filter Nat.Prime,
            (1 - ((ArithmeticFunction.liouville p : ℂ) * χ (p : ZMod q₀) *
              Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
      intro χ Z'' hZ'' t ht
      have hZ'le : Z' ≤ Z'' := by rcases hZ'' with rfl | rfl <;> omega
      have hXnp_le : X_np ≤ (Z'' : ℝ) := hW_ge_Xnp.trans (hW_Z'.trans (by exact_mod_cast hZ'le))
      have hnp := hX_np Z'' hXnp_le q₀ (Finset.mem_Icc.2 ⟨hq₀1, hq₀Q⟩) χ t ht
      rw [Nat.floor_natCast] at hnp
      refine hnp.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun p hp => ?_
      have hprime : p.Prime := (Finset.mem_filter.1 hp).2
      rw [liouville_mul_char_pretentious q₀ χ t p hprime]
    have hE_cond : ∀ Z'' : ℕ, (Z'' = Z' ∨ Z'' = 2 * Z') →
        C * (Real.exp (-M₁) * M₁ +
          Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 / Real.log ((L / d : ℕ) : ℝ) ^ 2 +
          1 / Real.log (Z'' : ℝ) ^ (1 / 50 : ℝ)) ≤ E := by
      intro Z'' hZ''
      have hZ'le : Z' ≤ Z'' := by rcases hZ'' with rfl | rfl <;> omega
      have hLd_ge : (3 : ℝ) ≤ ((L / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ L / d)
      have hlog_err : C * (Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 /
          Real.log ((L / d : ℕ) : ℝ) ^ 2) ≤ E / 3 := by
        have h1 := log_log_sq_div_le hLd_ge
        have h2 : (L / d : ℕ) ≥ Nat.ceil (Real.exp (12 * C / E)) + 1 := by
          have hLlog : L₀_log ≤ L := hL₀_log.trans hL_ge_L₀
          have hmul : d * (Nat.ceil (Real.exp (12 * C / E)) + 1) ≤ L := by
            have : d * (Nat.ceil (Real.exp (12 * C / E)) + 1) ≤ Q * (Nat.ceil (Real.exp (12 * C / E)) + 3) :=
              Nat.mul_le_mul hdQ (by omega)
            rw [← hL₀_log_def] at this
            exact this.trans hLlog
          exact (Nat.le_div_iff_mul_le hd1).2 (by linarith)
        have hexp : Real.exp (12 * C / E) ≤ ((L / d : ℕ) : ℝ) := by
          have : (Nat.ceil (Real.exp (12 * C / E)) : ℝ) ≤ ((L / d : ℕ) : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (Real.exp (12 * C / E)) ≤ L / d)
          exact (Nat.le_ceil _).trans this
        have hlog_ge : 12 * C / E ≤ Real.log ((L / d : ℕ) : ℝ) := by
          rw [← Real.log_exp (12 * C / E)]
          exact Real.log_le_log (Real.exp_pos _) hexp
        have hlog_pos : 0 < Real.log ((L / d : ℕ) : ℝ) := by
          have : 0 < 12 * C / E := by positivity
          linarith
        have h4 : 4 / Real.log ((L / d : ℕ) : ℝ) ≤ E / (3 * C) := by
          rw [div_le_div_iff₀ hlog_pos (by positivity)]
          have : 12 * C ≤ Real.log ((L / d : ℕ) : ℝ) * E := (div_le_iff₀ hEpos).1 hlog_ge
          linarith
        calc C * (Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 / Real.log ((L / d : ℕ) : ℝ) ^ 2)
            ≤ C * (4 / Real.log ((L / d : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 hCpos.le
          _ ≤ C * (E / (3 * C)) := mul_le_mul_of_nonneg_left h4 hCpos.le
          _ = E / 3 := by field_simp
      have hZ''_ge : Real.exp ((3 * C / E) ^ 50) ≤ (Z'' : ℝ) :=
        hW_ge_log50.trans (hW_Z'.trans (by exact_mod_cast hZ'le))
      have hX_err : C * (1 / Real.log (Z'' : ℝ) ^ (1 / 50 : ℝ)) ≤ E / 3 := by
        have h1 : (3 * C / E) ^ 50 ≤ Real.log (Z'' : ℝ) := by
          rw [← Real.log_exp ((3 * C / E) ^ 50)]
          exact Real.log_le_log (Real.exp_pos _) hZ''_ge
        have h3CE_pos : 0 < 3 * C / E := by positivity
        have h2 : 3 * C / E ≤ Real.log (Z'' : ℝ) ^ (1 / 50 : ℝ) := by
          calc 3 * C / E = ((3 * C / E) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul h3CE_pos.le]
                norm_num
            _ ≤ Real.log (Z'' : ℝ) ^ (1 / 50 : ℝ) :=
                Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        have hpow_pos : 0 < Real.log (Z'' : ℝ) ^ (1 / 50 : ℝ) := lt_of_lt_of_le h3CE_pos h2
        rw [mul_one_div, div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 3)]
        have : 3 * C ≤ Real.log (Z'' : ℝ) ^ (1 / 50 : ℝ) * E := (div_le_iff₀ hEpos).1 h2
        linarith
      rw [mul_add, mul_add]
      linarith [hM₁_err, hlog_err, hX_err]
    have hg_one : (ArithmeticFunction.liouville 1 : ℂ) = 1 := by
      simp [ArithmeticFunction.liouville_apply_one]
    have hg_mul : ∀ u v : ℕ, (ArithmeticFunction.liouville (u * v) : ℂ) =
        (ArithmeticFunction.liouville u : ℂ) * (ArithmeticFunction.liouville v : ℂ) := by
      intro u v; rw [ArithmeticFunction.liouville_apply_mul]; push_cast; ring
    have hg_bd : ∀ u : ℕ, ‖(ArithmeticFunction.liouville u : ℂ)‖ ≤ 1 := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · simp [ArithmeticFunction.liouville_apply hu]
    exact avg_kd C X₀ hH1 (fun u => (ArithmeticFunction.liouville u : ℂ)) hg_one hg_mul hg_bd
      q₀ d L (k * L) Y Z' hd1 hmap hdZ hX₀Z' hL_d_10 hZ'10 hhZ' M₁ hM₁_ge1 E hM_cond hE_cond
  have hS_avg : ∑ n ∈ Ico Y (2 * Y),
      ∑ k ∈ range ((2 * m) / L), ∑ d ∈ q.divisors,
        ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
          ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
            (ArithmeticFunction.liouville u : ℂ)‖ ≤
      (e / 16) * (m : ℝ) * (Y : ℝ) := by
    rw [Finset.sum_comm]
    have hk_sum : ∀ k ∈ range ((2 * m) / L),
        ∑ n ∈ Ico Y (2 * Y), ∑ d ∈ q.divisors,
          ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
            ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
              (ArithmeticFunction.liouville u : ℂ)‖ ≤
        (Y : ℝ) * (L : ℝ) * (1 + Real.log q) * Real.sqrt (6 * (Q : ℝ) * E) +
          (Y : ℝ) * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ)) := by
      intro k hk
      rw [Finset.sum_comm]
      calc ∑ d ∈ q.divisors, ∑ n ∈ Ico Y (2 * Y),
            ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
              ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
                (ArithmeticFunction.liouville u : ℂ)‖
          ≤ ∑ d ∈ q.divisors,
              ((Y : ℝ) * ((L / d : ℕ) : ℝ) * Real.sqrt (6 * ((q / d : ℕ) : ℝ) * E) +
                (Y : ℝ) * Real.sqrt (2 * ((q / d : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun d hd => hkd k hk d hd
        _ ≤ ∑ d ∈ q.divisors,
              ((Y : ℝ) * ((L / d : ℕ) : ℝ) * Real.sqrt (6 * (Q : ℝ) * E) +
                (Y : ℝ) * Real.sqrt (2 * (Q : ℝ))) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hqd : ((q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
              exact_mod_cast (Nat.div_le_self q d).trans hqQ
            gcongr
        _ = (Y : ℝ) * Real.sqrt (6 * (Q : ℝ) * E) * (∑ d ∈ q.divisors, ((L / d : ℕ) : ℝ)) +
              ((q.divisors.card : ℝ) * ((Y : ℝ) * Real.sqrt (2 * (Q : ℝ)))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            ring
        _ ≤ (Y : ℝ) * Real.sqrt (6 * (Q : ℝ) * E) * ((L : ℝ) * (1 + Real.log q)) +
              (Q : ℝ) * ((Y : ℝ) * Real.sqrt (2 * (Q : ℝ))) := by
            have hcard : (q.divisors.card : ℝ) ≤ Q := by
              have h1 : q.divisors ⊆ Icc 1 q := fun d hd =>
                Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
              have h2 : q.divisors.card ≤ (Icc 1 q).card := Finset.card_le_card h1
              rw [Nat.card_Icc] at h2
              exact_mod_cast (h2.trans (by omega : q + 1 - 1 ≤ Q))
            have hharm := divisors_harmonic q L
            gcongr
        _ = (Y : ℝ) * (L : ℝ) * (1 + Real.log q) * Real.sqrt (6 * (Q : ℝ) * E) +
              (Y : ℝ) * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ)) := by ring
    have hq_log : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (Q : ℝ) :=
      add_le_add (le_refl 1) (Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hqQ))
    have hmain_term : (((2 * m) / L : ℕ) : ℝ) *
        ((Y : ℝ) * (L : ℝ) * (1 + Real.log q) * Real.sqrt (6 * (Q : ℝ) * E)) ≤
        (e / 32) * (m : ℝ) * (Y : ℝ) := by
      have hK_mul : (((2 * m) / L : ℕ) : ℝ) * (L : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (2 * m) L
      calc (((2 * m) / L : ℕ) : ℝ) *
            ((Y : ℝ) * (L : ℝ) * (1 + Real.log q) * Real.sqrt (6 * (Q : ℝ) * E))
          = ((((2 * m) / L : ℕ) : ℝ) * (L : ℝ)) * (Y : ℝ) *
              ((1 + Real.log q) * Real.sqrt (6 * (Q : ℝ) * E)) := by ring
        _ ≤ (2 * (m : ℝ)) * (Y : ℝ) * ((1 + Real.log Q) * Real.sqrt (6 * (Q : ℝ) * E)) := by
            gcongr
        _ ≤ (2 * (m : ℝ)) * (Y : ℝ) * (e / 64) := by gcongr
        _ = (e / 32) * (m : ℝ) * (Y : ℝ) := by ring
    have hrem_term : (((2 * m) / L : ℕ) : ℝ) * ((Y : ℝ) * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ))) ≤
        (e / 32) * (m : ℝ) * (Y : ℝ) := by
      have hK_le : (((2 * m) / L : ℕ) : ℝ) ≤ 2 * (m : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hL_pos)]
        exact_mod_cast Nat.div_mul_le_self (2 * m) L
      have hL_rem : (L₀_rem : ℝ) ≤ (L : ℝ) := by exact_mod_cast (hL₀_rem.trans hL_ge_L₀)
      have hL_rem' : 128 * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ)) / e ≤ (L : ℝ) := by
        rw [hL₀_rem_def] at hL_rem
        exact (Nat.le_ceil _).trans (le_trans (by exact_mod_cast Nat.le_succ _) hL_rem)
      have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hquot : 2 * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ)) / (L : ℝ) ≤ e / 64 := by
        rw [div_le_div_iff₀ hL_posR (by norm_num : (0 : ℝ) < 64)]
        have : 128 * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ)) ≤ e * (L : ℝ) := by
          linarith [(div_le_iff₀ he).1 hL_rem']
        linarith
      calc (((2 * m) / L : ℕ) : ℝ) * ((Y : ℝ) * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ)))
          ≤ (2 * (m : ℝ) / (L : ℝ)) * ((Y : ℝ) * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ))) := by
            gcongr
        _ = (m : ℝ) * (Y : ℝ) * (2 * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ)) / (L : ℝ)) := by ring
        _ ≤ (m : ℝ) * (Y : ℝ) * (e / 64) := by gcongr
        _ ≤ (e / 32) * (m : ℝ) * (Y : ℝ) := by nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (Y : ℝ) by positivity]
    calc ∑ k ∈ range ((2 * m) / L), ∑ n ∈ Ico Y (2 * Y), ∑ d ∈ q.divisors,
          ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
            ‖∑ u ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun u => u % (q / d) = b),
              (ArithmeticFunction.liouville u : ℂ)‖
        ≤ ∑ _k ∈ range ((2 * m) / L),
            ((Y : ℝ) * (L : ℝ) * (1 + Real.log q) * Real.sqrt (6 * (Q : ℝ) * E) +
              (Y : ℝ) * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ))) := Finset.sum_le_sum hk_sum
      _ = (((2 * m) / L : ℕ) : ℝ) *
            ((Y : ℝ) * (L : ℝ) * (1 + Real.log q) * Real.sqrt (6 * (Q : ℝ) * E)) +
            (((2 * m) / L : ℕ) : ℝ) * ((Y : ℝ) * (Q : ℝ) * Real.sqrt (2 * (Q : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
      _ ≤ (e / 32) * (m : ℝ) * (Y : ℝ) + (e / 32) * (m : ℝ) * (Y : ℝ) :=
          add_le_add hmain_term hrem_term
      _ = (e / 16) * (m : ℝ) * (Y : ℝ) := by ring
  have hblock_full := sum_dyadic_blocks_le m L q (by omega) a α hL_pos Y _ hS_avg
  have hβ_bound : 2 * Real.pi * |α - a / q| * (L : ℝ) ≤ e / 64 := by
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hα' : |α - a / q| ≤ (Q : ℝ) / ((q : ℝ) * (m : ℝ)) := by
      have h1 : |((q : ℝ) * α - (a : ℝ)) / (q : ℝ)| ≤ ((Q : ℝ) / (m : ℝ)) / (q : ℝ) := by
        rw [abs_div, abs_of_pos hqR]
        exact div_le_div_of_nonneg_right hα_arc hqR.le
      have h2 : ((q : ℝ) * α - (a : ℝ)) / (q : ℝ) = α - a / q := by
        field_simp [hqR.ne']
      rw [h2] at h1
      exact h1.trans (le_of_eq (by rw [div_div, mul_comm (m : ℝ) (q : ℝ)]))
    have hL_d : (L : ℝ) ≤ (e / (128 * Real.pi * Q)) * (m : ℝ) :=
      hL_le_delta_m.trans (mul_le_mul_of_nonneg_right hδ₁_le hmR.le)
    calc 2 * Real.pi * |α - a / q| * (L : ℝ)
        ≤ 2 * Real.pi * ((Q : ℝ) / ((q : ℝ) * (m : ℝ))) * ((e / (128 * Real.pi * Q)) * (m : ℝ)) := by
          gcongr
      _ ≤ 2 * Real.pi * ((Q : ℝ) / (1 * (m : ℝ))) * ((e / (128 * Real.pi * Q)) * (m : ℝ)) := by
          gcongr
      _ = e / 64 := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi, hQrpos.ne', hmR.ne']
          ring
  have herr1 : (Y : ℝ) * (((2 * m) / L : ℕ) : ℝ) * (L : ℝ) * (2 * Real.pi * |α - a / q| * (L : ℝ)) ≤
      (e / 32) * (m : ℝ) * (Y : ℝ) := by
    have hK_mul : (((2 * m) / L : ℕ) : ℝ) * (L : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 * m) L
    calc (Y : ℝ) * (((2 * m) / L : ℕ) : ℝ) * (L : ℝ) * (2 * Real.pi * |α - a / q| * (L : ℝ))
        = (Y : ℝ) * ((((2 * m) / L : ℕ) : ℝ) * (L : ℝ)) * (2 * Real.pi * |α - a / q| * (L : ℝ)) := by ring
      _ ≤ (Y : ℝ) * (2 * (m : ℝ)) * (e / 64) := by gcongr
      _ = (e / 32) * (m : ℝ) * (Y : ℝ) := by ring
  have herr2 : (Y : ℝ) * (L : ℝ) ≤ (e / 32) * (m : ℝ) * (Y : ℝ) := by
    have hL_e : (L : ℝ) ≤ (e / (128 * Real.pi * Q)) * (m : ℝ) :=
      hL_le_delta_m.trans (mul_le_mul_of_nonneg_right hδ₁_le hmR.le)
    have h_pi_Q : e / (128 * Real.pi * Q) ≤ e / 32 := by
      refine div_le_div_of_nonneg_left he.le (by norm_num) ?_
      have hpi3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
      nlinarith
    have hL_32 : (L : ℝ) ≤ (e / 32) * (m : ℝ) :=
      hL_e.trans (mul_le_mul_of_nonneg_right h_pi_Q hmR.le)
    calc (Y : ℝ) * (L : ℝ) ≤ (Y : ℝ) * ((e / 32) * (m : ℝ)) := by gcongr
      _ = (e / 32) * (m : ℝ) * (Y : ℝ) := by ring
  linarith [hblock_full, herr1, herr2]

private lemma phi_le (m n : ℕ) (α : ℝ) :
    ‖∑ j ∈ Icc 1 (2 * m), (ArithmeticFunction.liouville (n + j) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤ 2 * (m : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Icc 1 (2 * m),
        ‖(ArithmeticFunction.liouville (n + j) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖
      ≤ ∑ _j ∈ Icc 1 (2 * m), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hnorm_exp : ‖Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ = 1 := by
          rw [show (2 * Real.pi * Complex.I * α * (j : ℂ)) =
            ((2 * Real.pi * α * j : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hnorm_exp, mul_one]
        by_cases h0 : n + j = 0
        · simp [h0]
        · simp [ArithmeticFunction.liouville_apply h0]
    _ = 2 * (m : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [show 2 * m + 1 - 1 = 2 * m by omega]

private lemma reindex_liouville (N m b : ℕ) (α : ℝ) :
    (∑ x ∈ range N, ‖∑ r ∈ range (2 * m),
      (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) *
        Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) =
      ∑ n ∈ Ico b (b + N), ‖∑ j ∈ Icc 1 (2 * m),
        (ArithmeticFunction.liouville (n + j) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ := by
  have hterm : ∀ x : ℕ, ‖∑ r ∈ range (2 * m),
      (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) *
        Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ =
      ‖∑ j ∈ Icc 1 (2 * m), (ArithmeticFunction.liouville ((b + x) + j) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ := by
    intro x
    have hfactor : ∑ r ∈ range (2 * m),
        (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I) =
        Complex.exp (-(2 * Real.pi * Complex.I * α)) *
          ∑ j ∈ Icc 1 (2 * m), (ArithmeticFunction.liouville ((b + x) + j) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) := by
      rw [Finset.mul_sum]
      have hIcc : Icc 1 (2 * m) = Ico 1 (2 * m + 1) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range, show 2 * m + 1 - 1 = 2 * m by omega]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show b + x + (1 + r) = b + x + r + 1 by ring]
      have e1 : Complex.exp (-(2 * Real.pi * Complex.I * α)) *
          ((ArithmeticFunction.liouville (b + x + r + 1) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * α * ((1 + r : ℕ) : ℂ))) =
          (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * α)) *
              Complex.exp (2 * Real.pi * Complex.I * α * ((1 + r : ℕ) : ℂ))) := by ring
      rw [e1, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfactor, norm_mul]
    have hunit : ‖Complex.exp (-(2 * Real.pi * Complex.I * α))‖ = 1 := by
      rw [show -(2 * Real.pi * Complex.I * α) = ((- (2 * Real.pi * α) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit, one_mul]
  calc ∑ x ∈ range N, ‖∑ r ∈ range (2 * m),
        (ArithmeticFunction.liouville (b + x + r + 1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖
      = ∑ x ∈ range N, ‖∑ j ∈ Icc 1 (2 * m),
          (ArithmeticFunction.liouville ((b + x) + j) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ n ∈ Ico b (b + N), ‖∑ j ∈ Icc 1 (2 * m),
          (ArithmeticFunction.liouville (n + j) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ := by
        rw [Finset.sum_Ico_eq_sum_range, show b + N - b = N by omega]

private lemma exists_major_arc_params (e C : ℝ) (Q : ℕ) (he : 0 < e) (hCpos : 0 < C) (hQpos : 0 < Q) :
    ∃ (K₁ : ℕ) (E M₁ : ℝ) (L₀_log L₀_rem L₀ : ℕ) (δ₁ : ℝ) (M : ℕ),
      32 / e ≤ (2 : ℝ) ^ K₁ ∧
      0 < E ∧
      (1 + Real.log Q) * Real.sqrt (6 * Q * E) ≤ e / 64 ∧
      1 ≤ M₁ ∧
      C * (Real.exp (-M₁) * M₁) ≤ E / 3 ∧
      L₀_log = Q * (Nat.ceil (Real.exp (12 * C / E)) + 3) ∧
      L₀_rem = Nat.ceil (128 * Q * Real.sqrt (2 * Q) / e) + 1 ∧
      10 * Q ≤ L₀ ∧
      L₀_log ≤ L₀ ∧
      L₀_rem ≤ L₀ ∧
      0 < L₀ ∧
      0 < δ₁ ∧
      δ₁ ≤ 1 / 2 ∧
      δ₁ ≤ e / (128 * Real.pi * Q) ∧
      0 < M ∧
      ((L₀ : ℝ) + 1) ≤ δ₁ * (M : ℝ) := by
  let K₁ : ℕ := Nat.ceil (Real.log (32 / e) / Real.log 2) + 1
  have hK₁pow : 32 / e ≤ (2 : ℝ) ^ K₁ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases h32 : 32 / e ≤ 1
    · exact h32.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    · push Not at h32
      have hceil : Real.log (32 / e) / Real.log 2 ≤ (K₁ : ℝ) := by
        have := Nat.le_ceil (Real.log (32 / e) / Real.log 2)
        have : (Nat.ceil (Real.log (32 / e) / Real.log 2) : ℝ) ≤ (K₁ : ℝ) := by
          exact_mod_cast Nat.le_succ _
        linarith
      have hmul : Real.log (32 / e) ≤ (K₁ : ℝ) * Real.log 2 := by
        rwa [div_le_iff₀ hlog2] at hceil
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hmul
      calc 32 / e = Real.exp (Real.log (32 / e)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log ((2 : ℝ) ^ (K₁ : ℝ))) := Real.exp_le_exp.2 hmul
        _ = (2 : ℝ) ^ (K₁ : ℝ) := Real.exp_log (by positivity)
        _ = (2 : ℝ) ^ K₁ := Real.rpow_natCast 2 K₁
  let E : ℝ := (e / (64 * (1 + Real.log Q))) ^ 2 / (6 * Q)
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQpos)
  have hEpos : 0 < E := by positivity
  have hE_bound : (1 + Real.log Q) * Real.sqrt (6 * Q * E) ≤ e / 64 := by
    have h1 : 6 * (Q : ℝ) * E = (e / (64 * (1 + Real.log Q))) ^ 2 := by
      dsimp [E]
      field_simp
    rw [h1, Real.sqrt_sq (by positivity)]
    have : 1 + Real.log Q ≠ 0 := by linarith
    field_simp
    exact le_rfl
  let M₁ : ℝ := max 1 (6 * C / E)
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hM₁_pos : 0 < M₁ := by linarith
  have hM₁_err : C * (Real.exp (-M₁) * M₁) ≤ E / 3 := by
    have h1 := exp_neg_mul_le hM₁_pos
    have h2 : 6 * C / E ≤ M₁ := le_max_right _ _
    have h3 : C * (2 / M₁) ≤ E / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ hM₁_pos (by norm_num : (0 : ℝ) < 3)]
      have : 6 * C ≤ M₁ * E := (div_le_iff₀ hEpos).1 h2
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hCpos.le).trans h3
  let L₀_log : ℕ := Q * (Nat.ceil (Real.exp (12 * C / E)) + 3)
  let L₀_rem : ℕ := Nat.ceil (128 * Q * Real.sqrt (2 * Q) / e) + 1
  let L₀ : ℕ := max (10 * Q) (max L₀_log L₀_rem)
  have hL₀_pos : 0 < L₀ := by
    have : 10 * Q ≤ L₀ := le_max_left _ _
    omega
  let δ₁ : ℝ := min (1 / 2) (e / (128 * Real.pi * Q))
  have hδ₁pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  let M : ℕ := Nat.ceil (((L₀ : ℝ) + 1) / δ₁) + 1
  have hM_pos : 0 < M := by positivity
  have hM_ineq : ((L₀ : ℝ) + 1) ≤ δ₁ * (M : ℝ) := by
    have hceil : ((L₀ : ℝ) + 1) / δ₁ ≤ (M : ℝ) := by
      dsimp [M]
      have := Nat.le_ceil (((L₀ : ℝ) + 1) / δ₁)
      push_cast
      linarith
    exact ((div_le_iff₀ hδ₁pos).1 hceil).trans (le_of_eq (mul_comm _ _))
  exact ⟨K₁, E, M₁, L₀_log, L₀_rem, L₀, δ₁, M, hK₁pow, hEpos, hE_bound, hM₁_ge1, hM₁_err,
    rfl, rfl, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), hL₀_pos, hδ₁pos, min_le_left _ _,
    min_le_right _ _, hM_pos, hM_ineq⟩

private lemma y_div_w_ge (N D₀ K₁ Z₀ Y d Q : ℕ) (W_cap : ℝ)
    (hZ₀def : Z₀ = N / 2 ^ K₁) (hY_ge_Z₀ : Z₀ ≤ Y)
    (hD₀def : D₀ = Q * 2 ^ (K₁ + 1)) (hWcapdef : W_cap = (N : ℝ) / (D₀ : ℝ) - 2)
    (hd1 : 1 ≤ d) (hdQ : d ≤ Q) :
    W_cap ≤ ((Y / d : ℕ) : ℝ) := by
  have h1 : (N : ℝ) / (2 : ℝ) ^ K₁ - 1 ≤ (Z₀ : ℝ) := by
    have hlt : N < (Z₀ + 1) * 2 ^ K₁ := by
      have h := Nat.lt_div_mul_add (a := N) (b := 2 ^ K₁) (by positivity)
      rw [← hZ₀def] at h
      linarith only [h]
    have hltR : (N : ℝ) < ((Z₀ : ℝ) + 1) * (2 : ℝ) ^ K₁ := by exact_mod_cast hlt
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K₁)).2 hltR
    linarith only [this]
  have h2 : (Z₀ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge_Z₀
  have h3 : (Y : ℝ) / (d : ℝ) - 1 ≤ ((Y / d : ℕ) : ℝ) := by
    have hlt : Y < (Y / d + 1) * d := by
      have h := Nat.lt_div_mul_add (a := Y) (b := d) hd1
      linarith only [h]
    have hltR : (Y : ℝ) < (((Y / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < d)).2 hltR
    linarith only [this]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hQpos : 0 < Q := lt_of_lt_of_le hd1 hdQ
  have hdiv_ge : (N : ℝ) / (D₀ : ℝ) ≤ ((N : ℝ) / (2 : ℝ) ^ K₁) / (d : ℝ) := by
    have hD₀eq : (D₀ : ℝ) = (Q : ℝ) * (2 : ℝ) * (2 : ℝ) ^ K₁ := by
      rw [hD₀def, pow_succ]; push_cast; ring
    rw [div_div, hD₀eq]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hdQ' : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
    have hQ0 : (0 : ℝ) ≤ Q := by positivity
    calc (2 : ℝ) ^ K₁ * (d : ℝ) = (d : ℝ) * (2 : ℝ) ^ K₁ := mul_comm _ _
      _ ≤ ((Q : ℝ) * 2) * (2 : ℝ) ^ K₁ :=
        mul_le_mul_of_nonneg_right (by linarith only [hdQ', hQ0]) (by positivity)
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have h4 : (N : ℝ) / (2 : ℝ) ^ K₁ - 1 ≤ (Y : ℝ) := by linarith only [h1, h2]
  have h5 : ((N : ℝ) / (2 : ℝ) ^ K₁ - 1) / (d : ℝ) ≤ (Y : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right h4 hdR.le
  have h6 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1R hdR.le
  have h7 : ((N : ℝ) / (2 : ℝ) ^ K₁ - 1) / (d : ℝ) =
      ((N : ℝ) / (2 : ℝ) ^ K₁) / (d : ℝ) - 1 / (d : ℝ) := by ring
  linarith only [hWcapdef, h3, hdiv_ge, h5, h6, h7]

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1.H2 := by
  intro hMRT hNonPret e he Q
  by_cases hQ0 : Q = 0
  · refine ⟨1, Filter.Eventually.of_forall fun N m _ _ _ b _ α hα => ?_⟩
    rcases hα with ⟨q, hq1, hqQ, _⟩
    omega
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
  obtain ⟨C, hCpos, X₀, hH1⟩ := hMRT
  obtain ⟨K₁, E, M₁, L₀_log, L₀_rem, L₀, δ₁, M,
    hK₁pow, hEpos, hE_bound, hM₁_ge1, hM₁_err, hL₀logdef, hL₀remdef,
    hL₀_10Q, hL₀_log, hL₀_rem, hL₀_pos, hδ₁pos, hδ₁_half, hδ₁_le, _hM_pos, hM_ineq⟩ :=
    exists_major_arc_params e C Q he hCpos hQpos
  -- Step 2: Obtain uniform `atTop` threshold from `H2` over all `1 <= d <= Q` and `chi mod d`.
  have hNP_all : ∀ᶠ X : ℝ in Filter.atTop,
      ∀ d ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ d, ∀ t : ℝ, |t| ≤ X →
        M₁ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 + (χ (p : ZMod d) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
    rw [Finset.eventually_all]
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have : NeZero d := ⟨by omega⟩
    rw [Filter.eventually_all]
    intro χ
    exact hNonPret d hd1 χ M₁
  obtain ⟨X_np, hX_np⟩ := Filter.eventually_atTop.1 hNP_all
  -- Step 3: Set `N` threshold so `Z' >= N / (Q * 2^K₁) - 2` satisfies all asymptotic bounds.
  obtain ⟨D₀, hD₀def⟩ : ∃ D₀ : ℕ, D₀ = Q * 2 ^ (K₁ + 1) := ⟨_, rfl⟩
  have hD₀pos : 0 < D₀ := by rw [hD₀def]; positivity
  obtain ⟨X_req, hXreq_eq⟩ : ∃ X_req : ℝ, X_req = max 10 (max X₀ (max X_np
    (max (Real.exp ((3 * C / E) ^ 50)) (Real.exp (Real.log ((M : ℝ) + 1) ^ 2))))) := ⟨_, rfl⟩
  have hXreq10 : 10 ≤ X_req := by rw [hXreq_eq]; exact le_max_left _ _
  have hXreq_X0 : X₀ ≤ X_req := by rw [hXreq_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hXreq_Xnp : X_np ≤ X_req := by
    rw [hXreq_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hXreq_log50 : Real.exp ((3 * C / E) ^ 50) ≤ X_req := by
    rw [hXreq_eq]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hXreq_M : Real.exp (Real.log ((M : ℝ) + 1) ^ 2) ≤ X_req := by
    rw [hXreq_eq]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨N_min, hNmin_eq⟩ : ∃ N_min : ℕ, N_min = max ((4 * 2 ^ (K₁ + 1)) ^ 2) (D₀ * (Nat.ceil (X_req + 3) + 2)) := ⟨_, rfl⟩
  refine ⟨M, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N_min, fun N hN => ?_⟩
  intro m hm hmpos hmsq b hb α hα
  rcases hα with ⟨q, hq1, hqQ, a, hα_arc⟩
  have hN_pow : (4 * 2 ^ (K₁ + 1)) ^ 2 ≤ N := by rw [hNmin_eq] at hN; exact (le_max_left _ _).trans hN
  have hN_req : D₀ * (Nat.ceil (X_req + 3) + 2) ≤ N := by rw [hNmin_eq] at hN; exact (le_max_right _ _).trans hN
  obtain ⟨Z₀, hZ₀def⟩ : ∃ Z₀ : ℕ, Z₀ = N / 2 ^ K₁ := ⟨_, rfl⟩
  have hZ₀_ge1 : 1 ≤ Z₀ := by
    have h1 : 2 ^ K₁ ≤ N := by
      have h2 : 2 ^ K₁ ≤ (4 * 2 ^ (K₁ + 1)) ^ 2 := by
        have h3 : 2 ^ K₁ ≤ 4 * 2 ^ (K₁ + 1) := by
          calc 2 ^ K₁ ≤ 2 ^ K₁ * 8 := Nat.le_mul_of_pos_right _ (by positivity)
            _ = 4 * 2 ^ (K₁ + 1) := by rw [pow_succ]; ring
        exact h3.trans (Nat.le_self_pow (by norm_num) _)
      omega
    rw [hZ₀def]
    exact Nat.div_pos h1 (by positivity)
  have h2N_le : 2 * N ≤ Z₀ * 2 ^ (K₁ + 2) := by
    have hdiv : N < (Z₀ + 1) * 2 ^ K₁ := by
      have h := Nat.lt_div_mul_add (a := N) (b := 2 ^ K₁) (by positivity)
      rw [← hZ₀def] at h
      linarith
    have h2Z : Z₀ + 1 ≤ 2 * Z₀ := by omega
    have hNlt : N < 2 * Z₀ * 2 ^ K₁ := hdiv.trans_le (Nat.mul_le_mul_right _ h2Z)
    calc 2 * N ≤ 2 * (2 * Z₀ * 2 ^ K₁) := by linarith
      _ = Z₀ * 2 ^ (K₁ + 2) := by rw [pow_succ, pow_succ]; ring
  have h2m_le_Z₀ : 2 * m ≤ Z₀ := by
    have hsq1 : (4 * 2 ^ (K₁ + 1) * m) ^ 2 ≤ N ^ 2 := by
      calc (4 * 2 ^ (K₁ + 1) * m) ^ 2 = (4 * 2 ^ (K₁ + 1)) ^ 2 * (m * m) := by ring
        _ ≤ N * N := Nat.mul_le_mul hN_pow hmsq
        _ = N ^ 2 := by ring
    have h4m : 4 * 2 ^ (K₁ + 1) * m ≤ N := by nlinarith
    have hpow : 2 ^ (K₁ + 1) = 2 * 2 ^ K₁ := by rw [pow_succ]; ring
    rw [hpow] at h4m
    have : 2 * m * 2 ^ K₁ ≤ N := by linarith
    rw [hZ₀def]
    exact (Nat.le_div_iff_mul_le (by positivity)).2 this
  -- Define `W_cap = (N : ℝ) / D₀ - 2` and verify `X_req <= W_cap`.
  obtain ⟨W_cap, hWcapdef⟩ : ∃ W_cap : ℝ, W_cap = (N : ℝ) / (D₀ : ℝ) - 2 := ⟨_, rfl⟩
  have hXreq_le_W : X_req ≤ W_cap := by
    have h1 : ((D₀ * (Nat.ceil (X_req + 3) + 2) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_req
    have hD₀r : (0 : ℝ) < D₀ := by exact_mod_cast hD₀pos
    have h2 : X_req + 3 ≤ (N : ℝ) / (D₀ : ℝ) := by
      rw [le_div_iff₀ hD₀r]
      have hceil : X_req + 3 ≤ Nat.ceil (X_req + 3) := Nat.le_ceil _
      push_cast at h1
      nlinarith
    linarith
  have hW_ge_10 : 10 ≤ W_cap := hXreq10.trans hXreq_le_W
  have hW_ge_X0 : X₀ ≤ W_cap := hXreq_X0.trans hXreq_le_W
  have hW_ge_Xnp : X_np ≤ W_cap := hXreq_Xnp.trans hXreq_le_W
  have hW_ge_log50 : Real.exp ((3 * C / E) ^ 50) ≤ W_cap := hXreq_log50.trans hXreq_le_W
  have hW_ge_M : Real.exp (Real.log ((M : ℝ) + 1) ^ 2) ≤ W_cap := hXreq_M.trans hXreq_le_W
  -- Step 4: Define `B` and `L`, verify `L >= L₀`, `L <= delta1 * m`, and `L <= exp(sqrt(log W_cap))`.
  obtain ⟨H_cap, hHcapdef⟩ : ∃ H_cap : ℕ, H_cap = Nat.floor (Real.exp (Real.sqrt (Real.log W_cap))) := ⟨_, rfl⟩
  have hM_le_Hcap : M ≤ H_cap := by
    have hM1r : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hl0 : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg hM1r
    have hlog1 : Real.log ((M : ℝ) + 1) ^ 2 ≤ Real.log W_cap := by
      rw [← Real.log_exp (Real.log ((M : ℝ) + 1) ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hW_ge_M
    have hlog2 : Real.log ((M : ℝ) + 1) ≤ Real.sqrt (Real.log W_cap) := by
      rw [← Real.sqrt_sq hl0]
      exact Real.sqrt_le_sqrt hlog1
    have hexp : (M : ℝ) + 1 ≤ Real.exp (Real.sqrt (Real.log W_cap)) := by
      calc (M : ℝ) + 1 = Real.exp (Real.log ((M : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.sqrt (Real.log W_cap)) := Real.exp_le_exp.2 hlog2
    rw [hHcapdef]
    exact Nat.le_floor (by linarith)
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = min m H_cap := ⟨_, rfl⟩
  have hM_le_B : M ≤ B := by rw [hBdef]; exact le_min hm hM_le_Hcap
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = Nat.floor (δ₁ * (B : ℝ)) := ⟨_, rfl⟩
  have hL_ge_L₀ : L₀ ≤ L := by
    have h2 : δ₁ * (M : ℝ) ≤ δ₁ * (B : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hM_le_B) hδ₁pos.le
    rw [hLdef]
    exact Nat.le_floor (by linarith)
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL_ge_L₀
  have hL_le_delta_m : (L : ℝ) ≤ δ₁ * (m : ℝ) := by
    have h1 : (L : ℝ) ≤ δ₁ * (B : ℝ) := by rw [hLdef]; exact Nat.floor_le (by positivity)
    have h2 : (B : ℝ) ≤ (m : ℝ) := by rw [hBdef]; exact_mod_cast min_le_left m H_cap
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hδ₁pos.le)
  have hL_le_exp : (L : ℝ) ≤ Real.exp (Real.sqrt (Real.log W_cap)) := by
    have h1 : (L : ℝ) ≤ δ₁ * (B : ℝ) := by rw [hLdef]; exact Nat.floor_le (by positivity)
    have h2 : δ₁ ≤ 1 := hδ₁_half.trans (by norm_num)
    have h3 : (B : ℝ) ≤ H_cap := by rw [hBdef]; exact_mod_cast min_le_right m H_cap
    have h4 : (H_cap : ℝ) ≤ Real.exp (Real.sqrt (Real.log W_cap)) := by
      rw [hHcapdef]; exact Nat.floor_le (by positivity)
    calc (L : ℝ) ≤ δ₁ * (B : ℝ) := h1
      _ ≤ 1 * (B : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (B : ℝ) := one_mul _
      _ ≤ (H_cap : ℝ) := h3
      _ ≤ Real.exp (Real.sqrt (Real.log W_cap)) := h4
  -- Step 5: Re-index the sum over `x in range N` to `n = b + x in Ico b (b + N)`.
  let Φ : ℕ → ℝ := fun n =>
    ‖∑ j ∈ Icc 1 (2 * m), (ArithmeticFunction.liouville (n + j) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖
  have hΦ0 : ∀ n, 0 ≤ Φ n := fun _ => norm_nonneg _
  have hΦ_le : ∀ n, Φ n ≤ 2 * (m : ℝ) := fun n => phi_le m n α
  rw [reindex_liouville N m b α]
  -- Step 6: Dyadic cover of `Ico b (b + N)`.
  have hcover := sum_dyadic_cover Φ hΦ0 Z₀ (K₁ + 1) b N hZ₀_ge1 h2N_le hb
  -- Head bound on `Ico 0 Z₀`.
  have hhead : ∑ n ∈ Ico 0 Z₀, Φ n ≤ (e / 16) * (m : ℝ) * (N : ℝ) := by
    calc ∑ n ∈ Ico 0 Z₀, Φ n ≤ ∑ _n ∈ Ico 0 Z₀, 2 * (m : ℝ) := Finset.sum_le_sum fun n _ => hΦ_le n
      _ = (Z₀ : ℝ) * (2 * (m : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (2 : ℝ) ^ K₁) * (2 * (m : ℝ)) := by
          gcongr
          rw [le_div_iff₀ (by positivity), hZ₀def]
          exact_mod_cast Nat.div_mul_le_self N (2 ^ K₁)
      _ = (2 / (2 : ℝ) ^ K₁) * (m : ℝ) * (N : ℝ) := by ring
      _ ≤ (e / 16) * (m : ℝ) * (N : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
          have : 32 ≤ (2 : ℝ) ^ K₁ * e := (div_le_iff₀ he).1 hK₁pow
          linarith only [this]
  -- Step 7: Bound each dyadic block `Ico Y (2 * Y)` for `Y = Z₀ * 2^j`, `j < K₁ + 2`.
  have hdyad_bound : ∀ j ∈ range (K₁ + 2),
      ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n ≤
        (e / 8) * (m : ℝ) * ((Z₀ * 2 ^ j : ℕ) : ℝ) := by
    intro j _hj
    obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ, Y = Z₀ * 2 ^ j := ⟨_, rfl⟩
    rw [← hYdef]
    have hY_ge_Z₀ : Z₀ ≤ Y := by rw [hYdef]; exact Nat.le_mul_of_pos_right Z₀ (by positivity)
    have h2m_le_Y : 2 * m ≤ Y := h2m_le_Z₀.trans hY_ge_Z₀
    have hY_div_W : ∀ d : ℕ, 1 ≤ d → d ≤ Q → W_cap ≤ ((Y / d : ℕ) : ℝ) := fun d hd1 hdQ =>
      y_div_w_ge N D₀ K₁ Z₀ Y d Q W_cap hZ₀def hY_ge_Z₀ hD₀def hWcapdef hd1 hdQ
    dsimp only [Φ]
    exact dyadic_block_bound C X₀ e Q q m L Y a α E M₁ W_cap X_np δ₁ L₀_log L₀_rem L₀
      he hCpos hQpos hq1 hqQ hmpos hL_pos h2m_le_Y hEpos hE_bound hM₁_ge1 hM₁_err
      hL_ge_L₀ hL₀_10Q hL₀_log hL₀logdef hL₀_rem hL₀remdef hL_le_delta_m
      hδ₁_le hδ₁pos hL_le_exp hW_ge_10 hW_ge_X0 hW_ge_Xnp hW_ge_log50
      hY_div_W hH1 hX_np hα_arc
  -- Step 8: Sum over all dyadic intervals and combine with the head bound.
  have htail : ∑ j ∈ range (K₁ + 2), ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n ≤
      (e / 2) * (m : ℝ) * (N : ℝ) := by
    calc ∑ j ∈ range (K₁ + 2), ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n
        ≤ ∑ j ∈ range (K₁ + 2), (e / 8) * (m : ℝ) * ((Z₀ * 2 ^ j : ℕ) : ℝ) :=
          Finset.sum_le_sum hdyad_bound
      _ = (e / 8) * (m : ℝ) * ∑ j ∈ range (K₁ + 2), ((Z₀ * 2 ^ j : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (e / 8) * (m : ℝ) * ((Z₀ * 2 ^ (K₁ + 2) : ℕ) : ℝ) := by
          gcongr
          exact sum_dyadic_geom Z₀ (K₁ + 2)
      _ ≤ (e / 8) * (m : ℝ) * (4 * (N : ℝ)) := by
          gcongr
          have h1 : Z₀ * 2 ^ (K₁ + 2) = 4 * (Z₀ * 2 ^ K₁) := by rw [pow_succ, pow_succ]; ring
          have h2 : Z₀ * 2 ^ K₁ ≤ N := by rw [hZ₀def]; exact Nat.div_mul_le_self N (2 ^ K₁)
          exact_mod_cast (show Z₀ * 2 ^ (K₁ + 2) ≤ 4 * N by omega)
      _ = (e / 2) * (m : ℝ) * (N : ℝ) := by ring
  have hmn_nonneg : 0 ≤ (m : ℝ) * (N : ℝ) := by positivity
  have h_emN : (e / 16) * (m : ℝ) * (N : ℝ) + (e / 2) * (m : ℝ) * (N : ℝ) ≤ e * (m : ℝ) * (N : ℝ) := by
    nlinarith only [he, hmn_nonneg]
  change ∑ n ∈ Ico b (b + N), Φ n ≤ e * (m : ℝ) * (N : ℝ)
  have hcover' : ∑ n ∈ Ico b (b + N), Φ n ≤
      (∑ n ∈ Ico 0 Z₀, Φ n) + ∑ j ∈ range (K₁ + 2), ∑ n ∈ Ico (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j)), Φ n :=
    hcover
  linarith only [hcover', hhead, htail, h_emN]

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1
