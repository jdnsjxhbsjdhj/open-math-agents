import OMAReductions.R_oeis_a135430_R1
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Proof of `oeis-a135430.R1.H1` (Mordell 1917: Multiplicativity of Ramanujan's `τ` function)

We prove that Ramanujan's `τ` function (`∑_{n ≥ 1} τ(n) q^n = q ∏_{m ≥ 1} (1 - q^m)^24`) is
multiplicative: `tau (m * n) = tau m * tau n` for all coprime positive integers `m, n`.

Proof outline (adapting the level-5 Hecke eigenform architecture of our PR #330747 for
`oeis-a030210.R1.H1` to the weight-12 level-1 cusp form `Δ(z) = η(z)^24`):
1. Establish `Δ(z + 1) = Δ(z)` and `Δ(-1/z) = z^12 Δ(z)` from Mathlib's
   `ModularForm.eta_comp_eq_csqrt_I_inv`, and deduce weight-12 `SL₂(ℤ)`-modularity for all
   `(a, b, c, d)` with `a * d - b * c = 1` by Euclidean descent on `|c|`.
2. Define the weight-12 level-1 Hecke operator
   `TpF p z = p^11 * Δ(p * z) + p⁻¹ * ∑_{j < p} Δ((z + j) / p)` for every prime `p`,
   and prove `TpF p` is holomorphic on `ℍ` and weight-12 `SL₂(ℤ)`-modular via the `p + 1`
   right-coset bijection for determinant-`p` integer matrices.
3. Match the `q`-expansion of `Δ(z)` on `‖q‖ < 1/2` to `tau0 n` (`0` at `0`, `tau n` at `n ≥ 1`),
   deduce the `q`-expansion of `g = TpF p - tau p * Δ` has zero `q^0` and `q^1` terms, so
   `h = g / Δ` is holomorphic, `SL₂(ℤ)`-invariant, and vanishes as `Im z → ∞`.
4. Reduce every point of `ℍ` into `{|Re w| ≤ 1/2, Im w ≥ 1/2}` via `ModularGroup.exists_smul_mem_fd`,
   apply the maximum modulus principle to conclude `h ≡ 0`, extract the Hecke recurrence
   `tau (p * n) + (if p ∣ n then p^11 * tau (n / p) else 0) = tau p * tau n`, and deduce
   multiplicativity for all coprime positive `m, n` by induction on prime powers and prime factors.
-/

namespace OMA.P_oeis_a135430_R1_H1

open Complex Filter Topology Function
open scoped Real BigOperators Modular NNReal

section Mobius

/-- Möbius transformation `(a*z + b) / (c*z + d)` on `ℂ`. -/
private noncomputable def mob (a b c d : ℤ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))

private lemma denom_ne_zero_of_im_pos {c d : ℤ} (hcd : c ≠ 0 ∨ d ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    (c : ℂ) * z + (d : ℂ) ≠ 0 := by
  intro h
  have him : ((c : ℂ) * z + (d : ℂ)).im = 0 := by rw [h]; simp
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
  have hc0 : c = 0 := by
    by_contra hc
    have hcr : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    exact (mul_ne_zero hcr hz.ne') him
  subst hc0
  have hd0 : d ≠ 0 := hcd.resolve_left (by simp)
  simp only [Int.cast_zero, zero_mul, zero_add] at h
  exact Int.cast_ne_zero.mpr hd0 h

private lemma mob_denom_ne_zero {a b c d : ℤ} (hdet : 0 < a * d - b * c) {z : ℂ} (hz : 0 < z.im) :
    (c : ℂ) * z + (d : ℂ) ≠ 0 := by
  apply denom_ne_zero_of_im_pos _ hz
  by_cases hc : c = 0
  · right
    intro hd
    rw [hc, hd] at hdet
    omega
  · exact Or.inl hc

private lemma mob_im_pos {a b c d : ℤ} (hdet : 0 < a * d - b * c) {z : ℂ} (hz : 0 < z.im) :
    0 < (mob a b c d z).im := by
  have hden := mob_denom_ne_zero hdet hz
  have hnsq : 0 < Complex.normSq ((c : ℂ) * z + (d : ℂ)) := Complex.normSq_pos.mpr hden
  unfold mob
  rw [Complex.div_im, ← sub_div]
  have hnum : ((a : ℂ) * z + (b : ℂ)).im * ((c : ℂ) * z + (d : ℂ)).re -
      ((a : ℂ) * z + (b : ℂ)).re * ((c : ℂ) * z + (d : ℂ)).im =
      ((a * d - b * c : ℤ) : ℝ) * z.im := by
    simp only [add_im, add_re, mul_im, mul_re, intCast_re, intCast_im, zero_mul, add_zero, sub_zero,
      Int.cast_sub, Int.cast_mul]
    ring
  rw [hnum]
  have hdetr : (0 : ℝ) < ((a * d - b * c : ℤ) : ℝ) := by exact_mod_cast hdet
  exact div_pos (mul_pos hdetr hz) hnsq

private lemma mob_comp {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h1 : 0 < a₁ * d₁ - b₁ * c₁) (h2 : 0 < a₂ * d₂ - b₂ * c₂)
    {z : ℂ} (hz : 0 < z.im) :
    mob a₁ b₁ c₁ d₁ (mob a₂ b₂ c₂ d₂ z) =
      mob (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
          (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) z := by
  have hd2 : (c₂ : ℂ) * z + (d₂ : ℂ) ≠ 0 := mob_denom_ne_zero h2 hz
  have hdet12 : 0 < (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) -
      (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) := by
    have : (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) -
        (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) =
        (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by ring
    rw [this]
    exact mul_pos h1 h2
  have hd12 : ((c₁ * a₂ + d₁ * c₂ : ℤ) : ℂ) * z + ((c₁ * b₂ + d₁ * d₂ : ℤ) : ℂ) ≠ 0 :=
    mob_denom_ne_zero hdet12 hz
  have hd1 : (c₁ : ℂ) * mob a₂ b₂ c₂ d₂ z + (d₁ : ℂ) ≠ 0 :=
    mob_denom_ne_zero h1 (mob_im_pos h2 hz)
  unfold mob at hd1 ⊢
  push_cast at hd12 ⊢
  rw [div_eq_div_iff hd1 hd12]
  have hL : ((a₁ : ℂ) * ((a₂ : ℂ) * z + (b₂ : ℂ)) / ((c₂ : ℂ) * z + (d₂ : ℂ)) + (b₁ : ℂ)) *
      ((c₂ : ℂ) * z + (d₂ : ℂ)) =
      (((a₁ : ℂ) * (a₂ : ℂ) + (b₁ : ℂ) * (c₂ : ℂ)) * z +
        ((a₁ : ℂ) * (b₂ : ℂ) + (b₁ : ℂ) * (d₂ : ℂ))) := by
    rw [add_mul, div_mul_cancel₀ _ hd2]; ring
  have hR : ((c₁ : ℂ) * ((a₂ : ℂ) * z + (b₂ : ℂ)) / ((c₂ : ℂ) * z + (d₂ : ℂ)) + (d₁ : ℂ)) *
      ((c₂ : ℂ) * z + (d₂ : ℂ)) =
      (((c₁ : ℂ) * (a₂ : ℂ) + (d₁ : ℂ) * (c₂ : ℂ)) * z +
        ((c₁ : ℂ) * (b₂ : ℂ) + (d₁ : ℂ) * (d₂ : ℂ))) := by
    rw [add_mul, div_mul_cancel₀ _ hd2]; ring
  apply mul_right_cancel₀ hd2
  calc ((a₁ : ℂ) * (((a₂ : ℂ) * z + (b₂ : ℂ)) / ((c₂ : ℂ) * z + (d₂ : ℂ))) + (b₁ : ℂ)) *
        (((c₁ : ℂ) * (a₂ : ℂ) + (d₁ : ℂ) * (c₂ : ℂ)) * z +
          ((c₁ : ℂ) * (b₂ : ℂ) + (d₁ : ℂ) * (d₂ : ℂ))) * ((c₂ : ℂ) * z + (d₂ : ℂ))
      = (((a₁ : ℂ) * ((a₂ : ℂ) * z + (b₂ : ℂ)) / ((c₂ : ℂ) * z + (d₂ : ℂ)) + (b₁ : ℂ)) *
          ((c₂ : ℂ) * z + (d₂ : ℂ))) *
        (((c₁ : ℂ) * (a₂ : ℂ) + (d₁ : ℂ) * (c₂ : ℂ)) * z +
          ((c₁ : ℂ) * (b₂ : ℂ) + (d₁ : ℂ) * (d₂ : ℂ))) := by ring
    _ = (((a₁ : ℂ) * (a₂ : ℂ) + (b₁ : ℂ) * (c₂ : ℂ)) * z +
          ((a₁ : ℂ) * (b₂ : ℂ) + (b₁ : ℂ) * (d₂ : ℂ))) *
        (((c₁ : ℂ) * ((a₂ : ℂ) * z + (b₂ : ℂ)) / ((c₂ : ℂ) * z + (d₂ : ℂ)) + (d₁ : ℂ)) *
          ((c₂ : ℂ) * z + (d₂ : ℂ))) := by rw [hL, hR]
    _ = (((a₁ : ℂ) * (a₂ : ℂ) + (b₁ : ℂ) * (c₂ : ℂ)) * z +
          ((a₁ : ℂ) * (b₂ : ℂ) + (b₁ : ℂ) * (d₂ : ℂ))) *
        ((c₁ : ℂ) * (((a₂ : ℂ) * z + (b₂ : ℂ)) / ((c₂ : ℂ) * z + (d₂ : ℂ))) + (d₁ : ℂ)) *
        ((c₂ : ℂ) * z + (d₂ : ℂ)) := by ring

private lemma mob_denom_comp {c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h2 : 0 < a₂ * d₂ - b₂ * c₂) {z : ℂ} (hz : 0 < z.im) :
    ((c₁ : ℂ) * mob a₂ b₂ c₂ d₂ z + (d₁ : ℂ)) * ((c₂ : ℂ) * z + (d₂ : ℂ)) =
      ((c₁ * a₂ + d₁ * c₂ : ℤ) : ℂ) * z + ((c₁ * b₂ + d₁ * d₂ : ℤ) : ℂ) := by
  have hd2 := mob_denom_ne_zero h2 hz
  unfold mob
  push_cast
  rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hd2]
  ring

private lemma mob_neg {a b c d : ℤ} (z : ℂ) :
    mob (-a) (-b) (-c) (-d) z = mob a b c d z := by
  unfold mob
  push_cast
  have h1 : -(a : ℂ) * z + -(b : ℂ) = -((a : ℂ) * z + (b : ℂ)) := by ring
  have h2 : -(c : ℂ) * z + -(d : ℂ) = -((c : ℂ) * z + (d : ℂ)) := by ring
  rw [h1, h2, neg_div_neg_eq]

private lemma mob_add_int (k : ℤ) (z : ℂ) : mob 1 k 0 1 z = z + (k : ℂ) := by
  simp [mob]

end Mobius


section EtaAndDelta

open ModularForm

private lemma eta4_T (z : ℂ) : η (z + 1) ^ 4 = cexp (π * I / 3) * η z ^ 4 := by
  unfold ModularForm.eta
  have hprod : (∏' n : ℕ, (1 - ModularForm.eta_q n (z + 1))) =
      ∏' n : ℕ, (1 - ModularForm.eta_q n z) := by
    congr 1
    ext n
    simp only [ModularForm.eta_q_eq_cexp]
    congr 1
    have hper : 2 * ↑π * I * ((n : ℂ) + 1) * (z + 1) =
        2 * ↑π * I * ((n : ℂ) + 1) * z + ((n + 1 : ℕ) : ℂ) * (2 * ↑π * I) := by
      push_cast; ring
    rw [hper, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  rw [hprod, mul_pow, mul_pow]
  have hq : (Periodic.qParam 24 (z + 1)) ^ 4 = cexp (π * I / 3) * (Periodic.qParam 24 z) ^ 4 := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hq, mul_assoc]

private lemma eta4_S {z : ℂ} (hz : 0 < z.im) : η (-1 / z) ^ 4 = -(z ^ 2) * η z ^ 4 := by
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hcomp : η (-1 / z) = (Complex.sqrt I)⁻¹ * (Complex.sqrt z * η z) := by
    simpa [Function.comp, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using
      ModularForm.eta_comp_eq_csqrt_I_inv hz
  have hsq : ∀ w : ℂ, w ≠ 0 → Complex.sqrt w ^ 4 = w ^ 2 := by
    intro w hw
    change (w ^ ((2 : ℂ)⁻¹)) ^ 4 = w ^ 2
    rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have hmul : (4 : ℕ) * (Complex.log w * (2 : ℂ)⁻¹) = (2 : ℕ) * Complex.log w := by push_cast; ring
    rw [hmul, Complex.exp_nat_mul, Complex.exp_log hw]
  rw [hcomp, mul_pow, mul_pow, inv_pow, hsq z hz_ne, hsq I Complex.I_ne_zero, Complex.I_sq]
  ring

/-- The weight-12 level-1 cusp form `F(z) = Δ(z) = η(z)^24`. -/
private noncomputable def F (z : ℂ) : ℂ := η z ^ 24

private lemma F_ne_zero {z : ℂ} (hz : 0 < z.im) : F z ≠ 0 :=
  pow_ne_zero 24 (ModularForm.eta_ne_zero hz)

private lemma differentiableAt_F {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ F z :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 24

private lemma F_T (z : ℂ) : F (z + 1) = F z := by
  unfold F
  have h24 : ∀ w : ℂ, w ^ 24 = (w ^ 4) ^ 6 := fun w => by ring
  rw [h24, h24, eta4_T, mul_pow]
  have hexp : cexp (π * I / 3) ^ 6 = 1 := by
    rw [← Complex.exp_nat_mul]
    have : ((6 : ℕ) : ℂ) * (π * I / 3) = 2 * π * I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  rw [hexp, one_mul]

private lemma F_T_int (k : ℤ) (z : ℂ) : F (z + (k : ℂ)) = F z := by
  have hsub : ∀ w : ℂ, F (w - 1) = F w := fun w => by
    calc F (w - 1) = F (w - 1 + 1) := (F_T (w - 1)).symm
      _ = F w := by rw [sub_add_cancel]
  have hnat : ∀ n : ℕ, F (z + (n : ℂ)) = F z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, F_T, ih]
  have hneg : ∀ n : ℕ, F (z - (n : ℂ)) = F z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← sub_sub, hsub, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [Int.cast_natCast]; exact hnat n
  · rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]; exact hneg n

private lemma F_S {z : ℂ} (hz : 0 < z.im) : F (-1 / z) = z ^ 12 * F z := by
  unfold F
  have h24 : ∀ w : ℂ, w ^ 24 = (w ^ 4) ^ 6 := fun w => by ring
  rw [h24, h24, eta4_S hz, mul_pow]
  have hpow : (-(z ^ 2)) ^ 6 = z ^ 12 := by ring
  rw [hpow]

/-- Weight-12 modularity of `F = Δ` under all of `SL₂(ℤ)` by Euclidean descent on `|c|`. -/
private lemma F_sl2z : ∀ (n : ℕ) (a b c d : ℤ),
    c.natAbs = n → a * d - b * c = 1 → ∀ z : ℂ, 0 < z.im →
    F (mob a b c d z) = ((c : ℂ) * z + (d : ℂ)) ^ 12 * F z := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c d hcn hdet z hz
    by_cases hc0 : c = 0
    · subst hc0
      have had : a * d = 1 := by linarith
      have hcases : (a = 1 ∧ d = 1) ∨ (a = -1 ∧ d = -1) := by
        have h1 : a ∣ 1 := ⟨d, had.symm⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with rfl | rfl
        · left; exact ⟨rfl, by linarith⟩
        · right; exact ⟨rfl, by linarith⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [mob, Int.cast_one, one_mul, Int.cast_zero, zero_mul, zero_add, div_one,
          one_pow]
        exact F_T_int b z
      · have hmob : mob (-1) b 0 (-1) z = z + ((-b : ℤ) : ℂ) := by
          unfold mob; push_cast; ring
        rw [hmob, F_T_int (-b) z]
        simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, zero_add]
        have : (-1 : ℂ) ^ 12 = 1 := by norm_num
        rw [this, one_mul]
    · by_cases hd0 : d = 0
      · subst hd0
        have hbc : b * c = -1 := by linarith
        have hcases : (b = -1 ∧ c = 1) ∨ (b = 1 ∧ c = -1) := by
          have h1 : c ∣ 1 := ⟨-b, by linarith⟩
          rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with rfl | rfl
          · left; exact ⟨by linarith, rfl⟩
          · right; exact ⟨by linarith, rfl⟩
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
          have hmob : mob a (-1) 1 0 z = (-1 / z) + (a : ℂ) := by
            unfold mob; push_cast; field_simp [hz_ne]; ring
          rw [hmob, F_T_int a (-1 / z), F_S hz]
          simp
        · have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
          have hmob : mob a 1 (-1) 0 z = (-1 / z) + ((-a : ℤ) : ℂ) := by
            unfold mob; push_cast; field_simp [hz_ne]; ring
          rw [hmob, F_T_int (-a) (-1 / z), F_S hz]
          simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Int.cast_zero, add_zero]
          have : (-z) ^ 12 = z ^ 12 := by ring
          rw [this]
      · -- Both `c ≠ 0` and `d ≠ 0`: Euclidean step using `S` and `T^k`
        by_cases hlt : d.natAbs < c.natAbs
        · -- Swap via `z ↦ -1 / z`: `(-b, a; -d, c) * (0, -1; 1, 0) = (a, b; c, d)`
          have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
          have hS_im : 0 < (-1 / z).im := by
            have : -1 / z = mob 0 (-1) 1 0 z := by simp [mob]
            rw [this]; exact mob_im_pos (by decide) hz
          have hmob : mob a b c d z = mob (-b) a (-d) c (-1 / z) := by
            have h1 : -1 / z = mob 0 (-1) 1 0 z := by simp [mob]
            rw [h1, mob_comp (by linarith) (by decide) hz]
            congr 1 <;> ring
          rw [hmob, ih (-d).natAbs (by rw [Int.natAbs_neg]; omega) (-b) a (-d) c rfl (by linarith) (-1 / z) hS_im, F_S hz]
          have hden : (((-d : ℤ) : ℂ) * (-1 / z) + (c : ℂ)) ^ 12 * z ^ 12 =
              ((c : ℂ) * z + (d : ℂ)) ^ 12 := by
            rw [← mul_pow]
            have hin : (((-d : ℤ) : ℂ) * (-1 / z) + (c : ℂ)) * z = (c : ℂ) * z + (d : ℂ) := by
              push_cast; field_simp [hz_ne]; ring
            rw [hin]
          rw [← mul_assoc, hden]
        · -- `c.natAbs ≤ d.natAbs`: `q = d / c`, `r = d % c`, `r.natAbs < c.natAbs`
          let q : ℤ := d / c
          let r : ℤ := d % c
          have hdiv : c * q + r = d := Int.mul_ediv_add_emod d c
          have hr_lt : r.natAbs < c.natAbs := by
            have hr_nn : 0 ≤ r := Int.emod_nonneg d hc0
            have hr_b : r < (c.natAbs : ℤ) := Int.emod_lt d hc0
            have : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr_nn
            omega
          have hdet_r : (-(b - a * q)) * c - a * (-r) = 1 := by
            linear_combination hdet + a * hdiv
          have hz_q_im : 0 < (z + (q : ℂ)).im := by simp [hz]
          have hz_q_ne : z + (q : ℂ) ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp at this; linarith
          have hS_im : 0 < (-1 / (z + (q : ℂ))).im := by
            have : -1 / (z + (q : ℂ)) = mob 0 (-1) 1 0 (z + (q : ℂ)) := by simp [mob]
            rw [this]; exact mob_im_pos (by decide) hz_q_im
          have hmob : mob a b c d z = mob (-(b - a * q)) a (-r) c (-1 / (z + (q : ℂ))) := by
            have h1 : -1 / (z + (q : ℂ)) = mob 0 (-1) 1 q z := by simp [mob]
            rw [h1, mob_comp (by linarith) (by omega) hz]
            congr 1
            · ring
            · ring
            · ring
            · linear_combination -hdiv
          rw [hmob, ih (-r).natAbs (by rw [Int.natAbs_neg]; omega) (-(b - a * q)) a (-r) c rfl hdet_r
            (-1 / (z + (q : ℂ))) hS_im, F_S hz_q_im, F_T_int q z]
          have hden : (((-r : ℤ) : ℂ) * (-1 / (z + (q : ℂ))) + (c : ℂ)) ^ 12 * (z + (q : ℂ)) ^ 12 =
              ((c : ℂ) * z + (d : ℂ)) ^ 12 := by
            rw [← mul_pow]
            have hr_eq : (r : ℂ) = (d : ℂ) - (c : ℂ) * (q : ℂ) := by
              have : r = d - c * q := by linarith
              exact_mod_cast this
            have hin : (((-r : ℤ) : ℂ) * (-1 / (z + (q : ℂ))) + (c : ℂ)) * (z + (q : ℂ)) =
                (c : ℂ) * z + (d : ℂ) := by
              push_cast; rw [hr_eq]; field_simp [hz_q_ne]; ring
            rw [hin]
          rw [← mul_assoc, hden]

end EtaAndDelta

section HeckeOperator

/-- Weight-12 slash action of a positive-determinant integer matrix `(A, B, C, D)` on `F`. -/
private noncomputable def slash12 (A B C D : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((A * D - B * C : ℤ) : ℂ) ^ 11 * (((C : ℂ) * z + (D : ℂ)) ^ 12)⁻¹ * f (mob A B C D z)

/-- The `p + 1` Hecke coset matrices: `none ↦ [[p, 0], [0, 1]]`, `some j ↦ [[1, j], [0, p]]`. -/
private def heckeMat (p : ℕ) : Option (Fin p) → ℤ × ℤ × ℤ × ℤ
  | none => (p, 0, 0, 1)
  | some j => (1, j.1, 0, p)

private lemma heckeMat_det {p : ℕ} (x : Option (Fin p)) :
    let m := heckeMat p x
    m.1 * m.2.2.2 - m.2.1 * m.2.2.1 = p := by
  cases x with
  | none => simp [heckeMat]
  | some j => simp [heckeMat]

/-- The weight-12 Hecke operator `T_p Δ` for prime `p`. -/
private noncomputable def TpF (p : ℕ) (z : ℂ) : ℂ :=
  (p : ℂ) ^ 11 * F ((p : ℂ) * z) + (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F ((z + (j : ℂ)) / p)

private lemma TpF_eq_sum_slash12 {p : ℕ} (hp : 0 < p) (z : ℂ) :
    TpF p z = ∑ x : Option (Fin p),
      slash12 (heckeMat p x).1 (heckeMat p x).2.1 (heckeMat p x).2.2.1 (heckeMat p x).2.2.2 F z := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Fintype.sum_option]
  unfold TpF
  congr 1
  · simp [slash12, heckeMat, mob]
  · unfold slash12 heckeMat mob
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (((1 : ℤ) * (p : ℤ) - (j : ℤ) * (0 : ℤ) : ℤ) : ℂ) ^ 11 *
        ((((0 : ℤ) : ℂ) * z + ((p : ℤ) : ℂ)) ^ 12)⁻¹ *
        F ((((1 : ℤ) : ℂ) * z + ((j : ℤ) : ℂ)) / (((0 : ℤ) : ℂ) * z + ((p : ℤ) : ℂ)))),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, mul_zero, sub_zero, zero_add,
      Int.cast_natCast]
    have hcoeff : (p : ℂ)⁻¹ = (p : ℂ) ^ 11 * ((p : ℂ) ^ 12)⁻¹ := by
      field_simp [hp0]
    rw [hcoeff]

private lemma differentiableAt_TpF {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (TpF p) z := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h1 : DifferentiableAt ℂ (fun w => (p : ℂ) ^ 11 * F ((p : ℂ) * w)) z := by
    have him : 0 < ((p : ℂ) * z).im := by simpa [mul_im] using mul_pos hpR hz
    exact ((differentiableAt_F him).comp z (differentiableAt_id.const_mul (p : ℂ))).const_mul _
  have h2 : DifferentiableAt ℂ (fun w => (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F ((w + (j : ℂ)) / p)) z := by
    apply DifferentiableAt.const_mul
    have hsum : ∀ j ∈ Finset.range p, DifferentiableAt ℂ (fun w => F ((w + (j : ℂ)) / (p : ℂ))) z := by
      intro j _
      have him : 0 < ((z + (j : ℂ)) / (p : ℂ)).im := by
        rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
        simpa using div_pos hz hpR
      exact (differentiableAt_F him).comp z
        ((differentiableAt_id.add (differentiableAt_const _)).div_const (p : ℂ))
    exact DifferentiableAt.fun_sum hsum
  exact h1.add h2

/-- Decomposition of any integer matrix `(A, B, C, D)` with `det = p` as `γ * heckeMat p y`
with `γ ∈ SL₂(ℤ)`. -/
private lemma hecke_right_coset {p : ℕ} (hp : p.Prime)
    (A B C D : ℤ) (hdet : A * D - B * C = p) :
    ∃ (y : Option (Fin p)) (a b c d : ℤ),
      a * d - b * c = 1 ∧
      let m := heckeMat p y
      A = a * m.1 + b * m.2.2.1 ∧ B = a * m.2.1 + b * m.2.2.2 ∧
      C = c * m.1 + d * m.2.2.1 ∧ D = c * m.2.1 + d * m.2.2.2 := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hC_div : (p : ℤ) ∣ C
  · by_cases hA_div : (p : ℤ) ∣ A
    · rcases hA_div with ⟨a, rfl⟩
      rcases hC_div with ⟨c, rfl⟩
      refine ⟨none, a, B, c, D, ?_, by simp [heckeMat]; ring, by simp [heckeMat],
        by simp [heckeMat]; ring, by simp [heckeMat]⟩
      have : (p : ℤ) * (a * D - B * c) = (p : ℤ) * 1 := by linarith
      exact mul_left_cancel₀ (by omega) this
    · have hD_div : (p : ℤ) ∣ D := by
        have hAD : (p : ℤ) ∣ A * D := by
          rcases hC_div with ⟨c, rfl⟩
          exact ⟨1 + B * c, by linarith⟩
        exact (hp_prime_int.dvd_or_dvd hAD).resolve_left hA_div
      have hcopA : IsCoprime A (p : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have hnd : ¬ p ∣ A.natAbs := fun hd => hA_div (Int.natCast_dvd.mpr hd)
        have hgcd : Nat.gcd A.natAbs p = 1 := (hp.coprime_iff_not_dvd.mpr hnd).symm
        exact hgcd
      rcases hcopA with ⟨u, v, huv⟩
      let j0 : ℤ := (u * B) % p
      have hj0_nn : 0 ≤ j0 := Int.emod_nonneg _ (by omega)
      have hj0_lt : j0 < p := Int.emod_lt_of_pos _ hp_pos
      let j : Fin p := ⟨j0.toNat, by omega⟩
      have hj_cast : (j.1 : ℤ) = j0 := Int.toNat_of_nonneg hj0_nn
      have hBj : (p : ℤ) ∣ B - A * j0 := by
        have hmod : (p : ℤ) ∣ u * B - j0 := ⟨(u * B) / p, by
          have := Int.mul_ediv_add_emod (u * B) p; linarith⟩
        rcases hmod with ⟨t, ht⟩
        exact ⟨B * v + A * t, by linear_combination -B * huv + A * ht⟩
      rcases hBj with ⟨b, hb⟩
      have hDj : (p : ℤ) ∣ D - C * j0 := dvd_sub hD_div (dvd_mul_of_dvd_left hC_div j0)
      rcases hDj with ⟨d, hd⟩
      refine ⟨some j, A, b, C, d, ?_, by simp [heckeMat], ?_, by simp [heckeMat], ?_⟩
      · have : (p : ℤ) * (A * d - b * C) = (p : ℤ) * 1 := by
          calc (p : ℤ) * (A * d - b * C) = A * ((p : ℤ) * d) - ((p : ℤ) * b) * C := by ring
            _ = A * (D - C * j0) - (B - A * j0) * C := by rw [← hd, ← hb]
            _ = A * D - B * C := by ring
            _ = (p : ℤ) * 1 := by linarith
        exact mul_left_cancel₀ (by omega) this
      · simp only [heckeMat, hj_cast]; linarith
      · simp only [heckeMat, hj_cast]; linarith
  · have hcopC : IsCoprime C (p : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hnd : ¬ p ∣ C.natAbs := fun hd => hC_div (Int.natCast_dvd.mpr hd)
      have hgcd : Nat.gcd C.natAbs p = 1 := (hp.coprime_iff_not_dvd.mpr hnd).symm
      exact hgcd
    rcases hcopC with ⟨u, v, huv⟩
    let j0 : ℤ := (u * D) % p
    have hj0_nn : 0 ≤ j0 := Int.emod_nonneg _ (by omega)
    have hj0_lt : j0 < p := Int.emod_lt_of_pos _ hp_pos
    let j : Fin p := ⟨j0.toNat, by omega⟩
    have hj_cast : (j.1 : ℤ) = j0 := Int.toNat_of_nonneg hj0_nn
    have hDj : (p : ℤ) ∣ D - C * j0 := by
      have hmod : (p : ℤ) ∣ u * D - j0 := ⟨(u * D) / p, by
        have := Int.mul_ediv_add_emod (u * D) p; linarith⟩
      rcases hmod with ⟨t, ht⟩
      exact ⟨D * v + C * t, by linear_combination -D * huv + C * ht⟩
    rcases hDj with ⟨d, hd⟩
    have hCBj : (p : ℤ) ∣ C * (B - A * j0) := by
      refine ⟨A * d - 1, ?_⟩
      linear_combination A * hd - hdet
    have hBj : (p : ℤ) ∣ B - A * j0 := (hp_prime_int.dvd_or_dvd hCBj).resolve_left hC_div
    rcases hBj with ⟨b, hb⟩
    refine ⟨some j, A, b, C, d, ?_, by simp [heckeMat], ?_, by simp [heckeMat], ?_⟩
    · have : (p : ℤ) * (A * d - b * C) = (p : ℤ) * 1 := by
        calc (p : ℤ) * (A * d - b * C) = A * ((p : ℤ) * d) - ((p : ℤ) * b) * C := by ring
          _ = A * (D - C * j0) - (B - A * j0) * C := by rw [← hd, ← hb]
          _ = A * D - B * C := by ring
          _ = (p : ℤ) * 1 := by linarith
      exact mul_left_cancel₀ (by omega) this
    · simp only [heckeMat, hj_cast]; linarith
    · simp only [heckeMat, hj_cast]; linarith

private lemma heckeMat_coset_unique {p : ℕ} (hp : p.Prime)
    (y₁ y₂ : Option (Fin p)) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ)
    (h1 : a₁ * d₁ - b₁ * c₁ = 1) (h2 : a₂ * d₂ - b₂ * c₂ = 1)
    (hA : a₁ * (heckeMat p y₁).1 + b₁ * (heckeMat p y₁).2.2.1 =
          a₂ * (heckeMat p y₂).1 + b₂ * (heckeMat p y₂).2.2.1)
    (hB : a₁ * (heckeMat p y₁).2.1 + b₁ * (heckeMat p y₁).2.2.2 =
          a₂ * (heckeMat p y₂).2.1 + b₂ * (heckeMat p y₂).2.2.2)
    (hC : c₁ * (heckeMat p y₁).1 + d₁ * (heckeMat p y₁).2.2.1 =
          c₂ * (heckeMat p y₂).1 + d₂ * (heckeMat p y₂).2.2.1)
    (hD : c₁ * (heckeMat p y₁).2.1 + d₁ * (heckeMat p y₁).2.2.2 =
          c₂ * (heckeMat p y₂).2.1 + d₂ * (heckeMat p y₂).2.2.2) :
    y₁ = y₂ := by
  have hp_gt1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  cases y₁ with
  | none =>
    cases y₂ with
    | none => rfl
    | some j =>
      simp only [heckeMat, mul_zero, add_zero, mul_one] at hA hB hC hD
      have hdiv : (p : ℤ) ∣ a₂ * d₂ - b₂ * c₂ := by
        refine ⟨a₁ * d₂ - b₂ * c₁, ?_⟩
        linear_combination -d₂ * hA + b₂ * hC
      rw [h2] at hdiv
      have := Int.le_of_dvd (by decide) hdiv
      omega
  | some j₁ =>
    cases y₂ with
    | none =>
      simp only [heckeMat, mul_zero, add_zero, mul_one] at hA hB hC hD
      have hdiv : (p : ℤ) ∣ a₁ * d₁ - b₁ * c₁ := by
        refine ⟨a₂ * d₁ - b₁ * c₂, ?_⟩
        linear_combination d₁ * hA - b₁ * hC
      rw [h1] at hdiv
      have := Int.le_of_dvd (by decide) hdiv
      omega
    | some j₂ =>
      simp only [heckeMat, mul_zero, add_zero, mul_one] at hA hB hC hD
      have hdiv : (p : ℤ) ∣ (j₁.1 : ℤ) - (j₂.1 : ℤ) := by
        refine ⟨d₁ * (b₂ - b₁) - b₁ * (d₂ - d₁), ?_⟩
        have h1' : a₁ * ((j₁.1 : ℤ) - (j₂.1 : ℤ)) = (p : ℤ) * (b₂ - b₁) := by
          linear_combination hB - (j₂.1 : ℤ) * hA
        have h2' : c₁ * ((j₁.1 : ℤ) - (j₂.1 : ℤ)) = (p : ℤ) * (d₂ - d₁) := by
          linear_combination hD - (j₂.1 : ℤ) * hC
        linear_combination d₁ * h1' - b₁ * h2' - ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * h1
      rcases hdiv with ⟨t, ht⟩
      have hlt1 : (j₁.1 : ℤ) < p := by exact_mod_cast j₁.2
      have hlt2 : (j₂.1 : ℤ) < p := by exact_mod_cast j₂.2
      have ht0 : t = 0 := by nlinarith
      subst ht0
      have hj : j₁.1 = j₂.1 := by omega
      exact congrArg some (Fin.ext hj)

/-- `T_p Δ` is weight-12 modular under all `γ ∈ SL₂(ℤ)` for every prime `p`. -/
private lemma TpF_sl2z {p : ℕ} (hp : p.Prime)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    TpF p (mob a b c d z) = ((c : ℂ) * z + (d : ℂ)) ^ 12 * TpF p z := by
  have hp_pos := hp.pos
  have hdecomp : ∀ x : Option (Fin p),
      ∃ (y : Option (Fin p)) (a' b' c' d' : ℤ),
        a' * d' - b' * c' = 1 ∧
        let mx := heckeMat p x
        let my := heckeMat p y
        mx.1 * a + mx.2.1 * c = a' * my.1 + b' * my.2.2.1 ∧
        mx.1 * b + mx.2.1 * d = a' * my.2.1 + b' * my.2.2.2 ∧
        mx.2.2.1 * a + mx.2.2.2 * c = c' * my.1 + d' * my.2.2.1 ∧
        mx.2.2.1 * b + mx.2.2.2 * d = c' * my.2.1 + d' * my.2.2.2 := by
    intro x
    let mx := heckeMat p x
    apply hecke_right_coset hp
    have : (mx.1 * a + mx.2.1 * c) * (mx.2.2.1 * b + mx.2.2.2 * d) -
        (mx.1 * b + mx.2.1 * d) * (mx.2.2.1 * a + mx.2.2.2 * c) =
        (mx.1 * mx.2.2.2 - mx.2.1 * mx.2.2.1) * (a * d - b * c) := by ring
    rw [this, heckeMat_det x, hdet, mul_one]
  choose perm a' b' c' d' hdet' hA' hB' hC' hD' using hdecomp
  have hperm_inj : Function.Injective perm := by
    intro x₁ x₂ hpeq
    let A1 := d' x₁ * (heckeMat p x₁).1 + (-b' x₁) * (heckeMat p x₁).2.2.1
    let B1 := d' x₁ * (heckeMat p x₁).2.1 + (-b' x₁) * (heckeMat p x₁).2.2.2
    let C1 := (-c' x₁) * (heckeMat p x₁).1 + a' x₁ * (heckeMat p x₁).2.2.1
    let D1 := (-c' x₁) * (heckeMat p x₁).2.1 + a' x₁ * (heckeMat p x₁).2.2.2
    let A2 := d' x₂ * (heckeMat p x₂).1 + (-b' x₂) * (heckeMat p x₂).2.2.1
    let B2 := d' x₂ * (heckeMat p x₂).2.1 + (-b' x₂) * (heckeMat p x₂).2.2.2
    let C2 := (-c' x₂) * (heckeMat p x₂).1 + a' x₂ * (heckeMat p x₂).2.2.1
    let D2 := (-c' x₂) * (heckeMat p x₂).2.1 + a' x₂ * (heckeMat p x₂).2.2.2
    have hmul_eq : ∀ x,
        let my := heckeMat p (perm x)
        (d' x * (heckeMat p x).1 + (-b' x) * (heckeMat p x).2.2.1) * a +
          (d' x * (heckeMat p x).2.1 + (-b' x) * (heckeMat p x).2.2.2) * c = my.1 ∧
        (d' x * (heckeMat p x).1 + (-b' x) * (heckeMat p x).2.2.1) * b +
          (d' x * (heckeMat p x).2.1 + (-b' x) * (heckeMat p x).2.2.2) * d = my.2.1 ∧
        ((-c' x) * (heckeMat p x).1 + a' x * (heckeMat p x).2.2.1) * a +
          ((-c' x) * (heckeMat p x).2.1 + a' x * (heckeMat p x).2.2.2) * c = my.2.2.1 ∧
        ((-c' x) * (heckeMat p x).1 + a' x * (heckeMat p x).2.2.1) * b +
          ((-c' x) * (heckeMat p x).2.1 + a' x * (heckeMat p x).2.2.2) * d = my.2.2.2 := by
      intro x
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination d' x * hA' x - b' x * hC' x + (heckeMat p (perm x)).1 * hdet' x
      · linear_combination d' x * hB' x - b' x * hD' x + (heckeMat p (perm x)).2.1 * hdet' x
      · linear_combination -c' x * hA' x + a' x * hC' x + (heckeMat p (perm x)).2.2.1 * hdet' x
      · linear_combination -c' x * hB' x + a' x * hD' x + (heckeMat p (perm x)).2.2.2 * hdet' x
    have hm1 := hmul_eq x₁
    have hm2 := hmul_eq x₂
    rw [hpeq] at hm1
    have hA12 : A1 = A2 := by
      dsimp only [A1, A2]
      linear_combination d * (hm1.1 - hm2.1) - c * (hm1.2.1 - hm2.2.1) - (A1 - A2) * hdet
    have hB12 : B1 = B2 := by
      dsimp only [B1, B2]
      linear_combination -b * (hm1.1 - hm2.1) + a * (hm1.2.1 - hm2.2.1) - (B1 - B2) * hdet
    have hC12 : C1 = C2 := by
      dsimp only [C1, C2]
      linear_combination d * (hm1.2.2.1 - hm2.2.2.1) - c * (hm1.2.2.2 - hm2.2.2.2) - (C1 - C2) * hdet
    have hD12 : D1 = D2 := by
      dsimp only [D1, D2]
      linear_combination -b * (hm1.2.2.1 - hm2.2.2.1) + a * (hm1.2.2.2 - hm2.2.2.2) - (D1 - D2) * hdet
    exact heckeMat_coset_unique hp x₁ x₂
      (d' x₁) (-b' x₁) (-c' x₁) (a' x₁) (d' x₂) (-b' x₂) (-c' x₂) (a' x₂)
      (by linarith [hdet' x₁]) (by linarith [hdet' x₂]) hA12 hB12 hC12 hD12
  have hperm_bij : Function.Bijective perm := Finite.injective_iff_bijective.mp hperm_inj
  have hterm : ∀ x : Option (Fin p),
      slash12 (heckeMat p x).1 (heckeMat p x).2.1 (heckeMat p x).2.2.1 (heckeMat p x).2.2.2 F
        (mob a b c d z) =
      ((c : ℂ) * z + (d : ℂ)) ^ 12 *
        slash12 (heckeMat p (perm x)).1 (heckeMat p (perm x)).2.1
          (heckeMat p (perm x)).2.2.1 (heckeMat p (perm x)).2.2.2 F z := by
    intro x
    set mx := heckeMat p x
    set my := heckeMat p (perm x)
    have hdet_mx_eq : mx.1 * mx.2.2.2 - mx.2.1 * mx.2.2.1 = p := heckeMat_det x
    have hdet_my_eq : my.1 * my.2.2.2 - my.2.1 * my.2.2.1 = p := heckeMat_det (perm x)
    have hdet_mx : 0 < mx.1 * mx.2.2.2 - mx.2.1 * mx.2.2.1 := by
      rw [hdet_mx_eq]; exact_mod_cast hp_pos
    have hdet_my : 0 < my.1 * my.2.2.2 - my.2.1 * my.2.2.1 := by
      rw [hdet_my_eq]; exact_mod_cast hp_pos
    have hw_im : 0 < (mob a b c d z).im := mob_im_pos (by omega) hz
    have hu_im : 0 < (mob my.1 my.2.1 my.2.2.1 my.2.2.2 z).im := mob_im_pos hdet_my hz
    have hmob_eq : mob mx.1 mx.2.1 mx.2.2.1 mx.2.2.2 (mob a b c d z) =
        mob (a' x) (b' x) (c' x) (d' x) (mob my.1 my.2.1 my.2.2.1 my.2.2.2 z) := by
      rw [mob_comp hdet_mx (by omega) hz, mob_comp (by linarith [hdet' x]) hdet_my hz]
      congr 1 <;> [exact hA' x; exact hB' x; exact hC' x; exact hD' x]
    have hF_eq := F_sl2z (c' x).natAbs (a' x) (b' x) (c' x) (d' x) rfl (hdet' x)
      (mob my.1 my.2.1 my.2.2.1 my.2.2.2 z) hu_im
    have hden1 := mob_denom_comp (c₁ := mx.2.2.1) (d₁ := mx.2.2.2)
      (a₂ := a) (b₂ := b) (c₂ := c) (d₂ := d) (by omega) hz
    have hden2 := mob_denom_comp (c₁ := c' x) (d₁ := d' x)
      (a₂ := my.1) (b₂ := my.2.1) (c₂ := my.2.2.1) (d₂ := my.2.2.2) hdet_my hz
    have hden_eq : ((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) * ((c : ℂ) * z + (d : ℂ)) =
        ((c' x : ℂ) * mob my.1 my.2.1 my.2.2.1 my.2.2.2 z + (d' x : ℂ)) *
        ((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) := by
      rw [hden1, hden2, hC' x, hD' x]
    have hd_mx : (mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ) ≠ 0 :=
      mob_denom_ne_zero hdet_mx hw_im
    have hd_my : (my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ) ≠ 0 :=
      mob_denom_ne_zero hdet_my hz
    unfold slash12
    rw [hdet_mx_eq, hdet_my_eq, hmob_eq, hF_eq]
    have h12 : (((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12)⁻¹ *
        ((c' x : ℂ) * mob my.1 my.2.1 my.2.2.1 my.2.2.2 z + (d' x : ℂ)) ^ 12 =
        ((c : ℂ) * z + (d : ℂ)) ^ 12 * (((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12)⁻¹ := by
      have h12' : ((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12 *
          ((c : ℂ) * z + (d : ℂ)) ^ 12 =
          ((c' x : ℂ) * mob my.1 my.2.1 my.2.2.1 my.2.2.2 z + (d' x : ℂ)) ^ 12 *
          ((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12 := by
        rw [← mul_pow, ← mul_pow, hden_eq]
      have hmx12 : ((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12 ≠ 0 := pow_ne_zero 12 hd_mx
      have hmy12 : ((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12 ≠ 0 := pow_ne_zero 12 hd_my
      apply mul_left_cancel₀ hmx12
      apply mul_right_cancel₀ hmy12
      calc ((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12 *
            ((((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12)⁻¹ *
              ((c' x : ℂ) * mob my.1 my.2.1 my.2.2.1 my.2.2.2 z + (d' x : ℂ)) ^ 12) *
            ((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12
          = ((c' x : ℂ) * mob my.1 my.2.1 my.2.2.1 my.2.2.2 z + (d' x : ℂ)) ^ 12 *
            ((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12 := by
            rw [← mul_assoc, mul_inv_cancel₀ hmx12, one_mul]
        _ = ((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12 *
            ((c : ℂ) * z + (d : ℂ)) ^ 12 := h12'.symm
        _ = ((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12 *
            (((c : ℂ) * z + (d : ℂ)) ^ 12 * (((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12)⁻¹) *
            ((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12 := by
            rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hmy12, mul_one]
    calc ((p : ℤ) : ℂ) ^ 11 * (((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12)⁻¹ *
          (((c' x : ℂ) * mob my.1 my.2.1 my.2.2.1 my.2.2.2 z + (d' x : ℂ)) ^ 12 *
            F (mob my.1 my.2.1 my.2.2.1 my.2.2.2 z))
        = ((p : ℤ) : ℂ) ^ 11 * ((((mx.2.2.1 : ℂ) * mob a b c d z + (mx.2.2.2 : ℂ)) ^ 12)⁻¹ *
          ((c' x : ℂ) * mob my.1 my.2.1 my.2.2.1 my.2.2.2 z + (d' x : ℂ)) ^ 12) *
          F (mob my.1 my.2.1 my.2.2.1 my.2.2.2 z) := by ring
      _ = ((c : ℂ) * z + (d : ℂ)) ^ 12 *
          (((p : ℤ) : ℂ) ^ 11 * (((my.2.2.1 : ℂ) * z + (my.2.2.2 : ℂ)) ^ 12)⁻¹ *
            F (mob my.1 my.2.1 my.2.2.1 my.2.2.2 z)) := by rw [h12]; ring
  rw [TpF_eq_sum_slash12 hp_pos, TpF_eq_sum_slash12 hp_pos, Finset.mul_sum]
  calc ∑ x : Option (Fin p), slash12 (heckeMat p x).1 (heckeMat p x).2.1
          (heckeMat p x).2.2.1 (heckeMat p x).2.2.2 F (mob a b c d z)
      = ∑ x : Option (Fin p), ((c : ℂ) * z + (d : ℂ)) ^ 12 *
          slash12 (heckeMat p (perm x)).1 (heckeMat p (perm x)).2.1
          (heckeMat p (perm x)).2.2.1 (heckeMat p (perm x)).2.2.2 F z := by
        exact Finset.sum_congr rfl (fun x _ => hterm x)
    _ = ∑ y : Option (Fin p), ((c : ℂ) * z + (d : ℂ)) ^ 12 *
          slash12 (heckeMat p y).1 (heckeMat p y).2.1
          (heckeMat p y).2.2.1 (heckeMat p y).2.2.2 F z :=
        Fintype.sum_bijective perm hperm_bij _ _ (fun _ => rfl)

end HeckeOperator

section QExpansion

open OMA.S_oeis_a135430

private noncomputable def tau0 (n : ℕ) : ℤ :=
  if n = 0 then 0 else tau n

private lemma tau0_zero : tau0 0 = 0 := by simp [tau0]

private lemma tau0_one : tau0 1 = 1 := by
  simp [tau0, OMA.R_oeis_a135430_R1.tau_one]

/-- The analytic `q`-function `Fq(q) = q * (∏_{k≥1} (1 - q^k))^24`. -/
private noncomputable def Fq (q : ℂ) : ℂ :=
  q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24

private lemma F_eq_Fq {z : ℂ} (_hz : 0 < z.im) :
    F z = Fq (cexp (2 * π * I * z)) := by
  unfold F Fq ModularForm.eta
  have hq : (Periodic.qParam 24 z) ^ 24 = cexp (2 * π * I * z) := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h1 : (∏' n : ℕ, (1 - ModularForm.eta_q n z)) =
      ∏' n : ℕ, (1 - cexp (2 * π * I * z) ^ (n + 1)) := by
    congr 1; ext n; rw [ModularForm.eta_q_eq_pow]
  rw [mul_pow, hq, h1]

private lemma differentiableOn_Fq : DifferentiableOn ℂ Fq (Metric.ball (0 : ℂ) 1) := by
  have h1 : DifferentiableOn ℂ (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow
  exact differentiableOn_id.mul (h1.pow 24)

/-- Truncated polynomial in `Polynomial ℤ` whose `n`-th coefficient is `tau0 n`. -/
private noncomputable def etaPoly (N : ℕ) : Polynomial ℤ :=
  Polynomial.X * ∏ m ∈ Finset.range N, (1 - Polynomial.X ^ (m + 1) : Polynomial ℤ) ^ 24

private lemma etaPoly_coeff_eq {N n : ℕ} (hn : n ≤ N) :
    (etaPoly N).coeff n = tau0 n := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [etaPoly, tau0]
  · unfold etaPoly tau0
    rw [if_neg hn0]
    have hshift : ∀ M : ℕ, (Polynomial.X *
        ∏ m ∈ Finset.range M, (1 - Polynomial.X ^ (m + 1) : Polynomial ℤ) ^ 24).coeff n =
        (∏ m ∈ Finset.range M, (1 - Polynomial.X ^ (m + 1) : Polynomial ℤ) ^ 24).coeff (n - 1) := by
      intro M
      cases n with
      | zero => exact (hn0 rfl).elim
      | succ k => simp [Polynomial.coeff_X_mul]
    rw [hshift N]
    unfold tau
    induction N, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [Finset.prod_range_succ, mul_comm]
      have hstep : ∀ (k : ℕ) (P : Polynomial ℤ), n - 1 < k →
          ((1 - Polynomial.X ^ k) * P).coeff (n - 1) = P.coeff (n - 1) := by
        intro k P hnk
        rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
        simp [show ¬ k ≤ n - 1 by omega]
      have hpow : ∀ (e k : ℕ) (P : Polynomial ℤ), n - 1 < k →
          ((1 - Polynomial.X ^ k) ^ e * P).coeff (n - 1) = P.coeff (n - 1) := by
        intro e
        induction e with
        | zero => intro _ _ _; simp
        | succ e' ihe =>
          intro k P hnk
          rw [pow_succ', mul_assoc, hstep k _ hnk, ihe k P hnk]
      rw [hpow 24 (m + 1) _ (by omega), ih]

/-- Tail bound for infinite products: `‖(∏' m, (1 - q^(m + N + 1))) - 1‖ ≤ 8 * ‖q‖^(N+1)` for `‖q‖ ≤ 1/4`. -/
private lemma norm_tprod_tail_sub_one {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) (N : ℕ) :
    ‖(∏' m : ℕ, (1 - q ^ (m + N + 1))) - 1‖ ≤ 8 * ‖q‖ ^ (N + 1) := by
  have hq_lt : ‖q‖ < 1 := by linarith
  have hsum_norm : Summable (fun m : ℕ => ‖q ^ (m + N + 1)‖) := by
    have h1 : Summable (fun m : ℕ => ‖q‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq_lt
    refine (h1.mul_left (‖q‖ ^ (N + 1))).congr (fun m => ?_)
    rw [norm_pow, ← pow_add]
    congr 1; omega
  have htsum_le : ∑' m : ℕ, ‖q ^ (m + N + 1)‖ ≤ 2 * ‖q‖ ^ (N + 1) := by
    have heq : (fun m : ℕ => ‖q ^ (m + N + 1)‖) = fun m => ‖q‖ ^ (N + 1) * ‖q‖ ^ m := by
      ext m; rw [norm_pow, ← pow_add]; congr 1; omega
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq_lt]
    have h1 : (1 - ‖q‖)⁻¹ ≤ (2 : ℝ) := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith [pow_nonneg (norm_nonneg q) (N + 1)]
  -- Bound finite products `‖(∏_{m < M} (1 - q^(m+N+1))) - 1‖ ≤ exp(∑_{m < M} ‖q^(m+N+1)‖) - 1`
  have hfin : ∀ M : ℕ, ‖(∏ m ∈ Finset.range M, (1 - q ^ (m + N + 1))) - 1‖ ≤
      Real.exp (∑ m ∈ Finset.range M, ‖q ^ (m + N + 1)‖) - 1 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      set P := ∏ m ∈ Finset.range M, (1 - q ^ (m + N + 1))
      set a := q ^ (M + N + 1)
      set S := ∑ m ∈ Finset.range M, ‖q ^ (m + N + 1)‖
      have hdecomp : P * (1 - a) - 1 = (P - 1) - (P - 1) * a - a := by ring
      have h1 : ‖P * (1 - a) - 1‖ ≤ ‖P - 1‖ * (1 + ‖a‖) + ‖a‖ := by
        calc ‖P * (1 - a) - 1‖ = ‖(P - 1) * (1 - a) - a‖ := by ring_nf
          _ ≤ ‖(P - 1) * (1 - a)‖ + ‖a‖ := norm_sub_le _ _
          _ = ‖P - 1‖ * ‖1 - a‖ + ‖a‖ := by rw [norm_mul]
          _ ≤ ‖P - 1‖ * (1 + ‖a‖) + ‖a‖ := by
              gcongr
              calc ‖1 - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
                _ = 1 + ‖a‖ := by simp
      have hexp_a : 1 + ‖a‖ ≤ Real.exp ‖a‖ := by linarith [Real.add_one_le_exp ‖a‖]
      have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hexpS : 1 ≤ Real.exp S := Real.one_le_exp hS_nn
      calc ‖P * (1 - a) - 1‖ ≤ ‖P - 1‖ * (1 + ‖a‖) + ‖a‖ := h1
        _ ≤ (Real.exp S - 1) * (1 + ‖a‖) + ‖a‖ := by gcongr
        _ ≤ Real.exp S * (1 + ‖a‖) - 1 := by linarith
        _ ≤ Real.exp S * Real.exp ‖a‖ - 1 := by gcongr
        _ = Real.exp (S + ‖a‖) - 1 := by rw [Real.exp_add]
  -- Pass to limit `M → ∞`
  have hmult : Multipliable (fun m : ℕ => 1 - q ^ (m + N + 1)) := by
    apply multipliable_one_add_of_summable (f := fun m => -q ^ (m + N + 1))
    simpa [summable_norm_iff] using hsum_norm
  have hlim1 : Tendsto (fun M => ‖(∏ m ∈ Finset.range M, (1 - q ^ (m + N + 1))) - 1‖) atTop
      (𝓝 ‖(∏' m : ℕ, (1 - q ^ (m + N + 1))) - 1‖) :=
    ((hmult.hasProd.tendsto_prod_nat.sub_const 1).norm)
  have hlim2 : Tendsto (fun M => Real.exp (∑ m ∈ Finset.range M, ‖q ^ (m + N + 1)‖) - 1) atTop
      (𝓝 (Real.exp (∑' m : ℕ, ‖q ^ (m + N + 1)‖) - 1)) :=
    ((Real.continuous_exp.tendsto _).comp hsum_norm.hasSum.tendsto_sum_nat).sub_const 1
  have hle_exp : ‖(∏' m : ℕ, (1 - q ^ (m + N + 1))) - 1‖ ≤
      Real.exp (∑' m : ℕ, ‖q ^ (m + N + 1)‖) - 1 :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hfin)
  have hS_small : ∑' m : ℕ, ‖q ^ (m + N + 1)‖ ≤ 1 / 2 := by
    have hpow : ‖q‖ ^ (N + 1) ≤ (1 / 4 : ℝ) := by
      calc ‖q‖ ^ (N + 1) ≤ (1 / 4 : ℝ) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg q) hq _
        _ ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := pow_one _
    linarith
  -- For `0 ≤ x ≤ 1/2`, `exp x - 1 ≤ 2 * x` (actually `exp x ≤ 1 + 2x` via `Real.exp_bound` or `1/(1-x)`)
  have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp x - 1 ≤ 2 * x := by
    intro x hx0 hx1
    have hinv : Real.exp (-x) ≥ 1 - x := by linarith [Real.add_one_le_exp (-x)]
    have hpos : 0 < 1 - x := by linarith
    have hle : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg]
      exact inv_anti₀ hpos hinv
    have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
      have hprod : 1 ≤ (1 - x) * (2 * x + 1) := by nlinarith
      have hinv_le : (1 - x)⁻¹ ≤ 2 * x + 1 := (inv_le_iff_one_le_mul₀' hpos).mpr hprod
      linarith
    linarith
  have hS_nn : 0 ≤ ∑' m : ℕ, ‖q ^ (m + N + 1)‖ := tsum_nonneg (fun _ => norm_nonneg _)
  calc ‖(∏' m : ℕ, (1 - q ^ (m + N + 1))) - 1‖
      ≤ Real.exp (∑' m : ℕ, ‖q ^ (m + N + 1)‖) - 1 := hle_exp
    _ ≤ 2 * ∑' m : ℕ, ‖q ^ (m + N + 1)‖ := hexp_lin _ hS_nn hS_small
    _ ≤ 2 * (2 * ‖q‖ ^ (N + 1)) := by linarith
    _ ≤ 8 * ‖q‖ ^ (N + 1) := by nlinarith [pow_nonneg (norm_nonneg q) (N + 1)]

private lemma tprod_eq_prod_mul_tprod_shift {f : ℕ → ℂ} (N : ℕ)
    (hf : Multipliable f) (hshift : Multipliable (fun m : ℕ => f (m + N))) :
    (∏' n : ℕ, f n) = (∏ n ∈ Finset.range N, f n) * (∏' m : ℕ, f (m + N)) := by
  have h1 : Tendsto (fun M : ℕ => ∏ n ∈ Finset.range (M + N), f n) atTop (𝓝 (∏' n : ℕ, f n)) :=
    hf.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat N)
  have h2 : Tendsto (fun M : ℕ => (∏ n ∈ Finset.range N, f n) * ∏ m ∈ Finset.range M, f (m + N))
      atTop (𝓝 ((∏ n ∈ Finset.range N, f n) * ∏' m : ℕ, f (m + N))) :=
    tendsto_const_nhds.mul hshift.hasProd.tendsto_prod_nat
  have heq : (fun M : ℕ => ∏ n ∈ Finset.range (M + N), f n) =
      (fun M : ℕ => (∏ n ∈ Finset.range N, f n) * ∏ m ∈ Finset.range M, f (m + N)) := by
    ext M
    rw [add_comm M N, Finset.prod_range_add]
    congr 1; apply Finset.prod_congr rfl; intro m _; rw [add_comm]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma norm_pow_sub_one_le {w : ℂ} (hw : ‖w - 1‖ ≤ 1) :
    ∀ k : ℕ, ‖w ^ k - 1‖ ≤ (k : ℝ) * 2 ^ k * ‖w - 1‖ := by
  intro k
  have hwn : ‖w‖ ≤ 2 := by
    have := norm_add_le (w - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : w ^ (k + 1) - 1 = w * (w ^ k - 1) + (w - 1) := by ring
    rw [heq]
    have htri : ‖w * (w ^ k - 1) + (w - 1)‖ ≤ ‖w‖ * ‖w ^ k - 1‖ + ‖w - 1‖ := by
      calc ‖w * (w ^ k - 1) + (w - 1)‖ ≤ ‖w * (w ^ k - 1)‖ + ‖w - 1‖ := norm_add_le _ _
        _ = ‖w‖ * ‖w ^ k - 1‖ + ‖w - 1‖ := by rw [norm_mul]
    have h1 : ‖w‖ * ‖w ^ k - 1‖ ≤ 2 * ((k : ℝ) * 2 ^ k * ‖w - 1‖) :=
      mul_le_mul hwn ih (norm_nonneg _) (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 ^ k * 2 := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      linarith
    push_cast
    rw [pow_succ]
    nlinarith [norm_nonneg (w - 1)]

/-- `Fq q` agrees with `∑ k ≤ N, tau0 k * q^k` up to `O(‖q‖^(N+1))` for `‖q‖ ≤ 1/16`. -/
private lemma Fq_sub_partial_isBigO (N : ℕ) :
    ∃ C : ℝ, ∀ q : ℂ, ‖q‖ ≤ 1 / 16 →
      ‖Fq q - ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * q ^ k‖ ≤ C * ‖q‖ ^ (N + 1) := by
  have hsplit : ∀ q : ℂ, ‖q‖ ≤ 1 / 16 →
      Fq q = (Polynomial.aeval q (etaPoly N)) * (∏' m : ℕ, (1 - q ^ (m + N + 1))) ^ 24 := by
    intro q hq
    have hq_lt : ‖q‖ < 1 := by linarith
    have hm1 := ModularForm.multipliable_one_sub_pow hq_lt
    have hshift : Multipliable (fun m : ℕ => 1 - q ^ (m + N + 1)) := by
      apply multipliable_one_add_of_summable (f := fun m => -q ^ (m + N + 1))
      refine ((summable_geometric_of_lt_one (norm_nonneg q) hq_lt).mul_left
        (‖q‖ ^ (N + 1))).congr (fun m => ?_)
      rw [norm_neg, norm_pow, ← pow_add, show N + 1 + m = m + N + 1 by omega]
    have hs1 : (∏' n : ℕ, (1 - q ^ (n + 1))) =
        (∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) * (∏' m : ℕ, (1 - q ^ (m + N + 1))) :=
      tprod_eq_prod_mul_tprod_shift N hm1 hshift
    have hP : Polynomial.aeval q (etaPoly N) = q * (∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) ^ 24 := by
      unfold etaPoly
      rw [map_mul, Polynomial.aeval_X, map_prod, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun n _ => ?_
      simp
    unfold Fq
    rw [hs1, mul_pow, hP]
    ring
  let D := (etaPoly N).natDegree
  let C_P : ℝ := ∑ k ∈ Finset.range (D + 1), ‖((etaPoly N).coeff k : ℂ)‖
  have hCP_nn : 0 ≤ C_P := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hP_bdd : ∀ q : ℂ, ‖q‖ ≤ 1 / 16 → ‖Polynomial.aeval q (etaPoly N)‖ ≤ C_P := by
    intro q hq
    rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul]
    calc ‖∑ k ∈ Finset.range (D + 1), ((etaPoly N).coeff k : ℂ) * q ^ k‖
        ≤ ∑ k ∈ Finset.range (D + 1), ‖((etaPoly N).coeff k : ℂ) * q ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (D + 1), ‖((etaPoly N).coeff k : ℂ)‖ := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) (by linarith))
  have hP_trunc : ∀ q : ℂ, ‖q‖ ≤ 1 / 16 →
      ‖Polynomial.aeval q (etaPoly N) - ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * q ^ k‖ ≤
        C_P * ‖q‖ ^ (N + 1) := by
    intro q hq
    rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul]
    have hcoeff_eq : ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * q ^ k =
        ∑ k ∈ Finset.range (N + 1), ((etaPoly N).coeff k : ℂ) * q ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [etaPoly_coeff_eq (by simp only [Finset.mem_range] at hk; omega)]
    rw [hcoeff_eq]
    by_cases hDN : D ≤ N
    · have hsum_eq : ∑ k ∈ Finset.range (D + 1), ((etaPoly N).coeff k : ℂ) * q ^ k =
          ∑ k ∈ Finset.range (N + 1), ((etaPoly N).coeff k : ℂ) * q ^ k := by
        apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hDN 1))
        intro k _ hk
        have hgt : D < k := by simp only [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp
      change ‖∑ k ∈ Finset.range (D + 1), ((etaPoly N).coeff k : ℂ) * q ^ k -
        ∑ k ∈ Finset.range (N + 1), ((etaPoly N).coeff k : ℂ) * q ^ k‖ ≤ C_P * ‖q‖ ^ (N + 1)
      rw [hsum_eq, sub_self, norm_zero]
      exact mul_nonneg hCP_nn (pow_nonneg (norm_nonneg q) _)
    · have hsub : Finset.range (N + 1) ⊆ Finset.range (D + 1) :=
        Finset.range_mono (Nat.add_le_add_right (Nat.le_of_not_ge hDN) 1)
      change ‖∑ k ∈ Finset.range (D + 1), ((etaPoly N).coeff k : ℂ) * q ^ k -
        ∑ k ∈ Finset.range (N + 1), ((etaPoly N).coeff k : ℂ) * q ^ k‖ ≤ C_P * ‖q‖ ^ (N + 1)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      calc ‖∑ k ∈ Finset.range (D + 1) \ Finset.range (N + 1), ((etaPoly N).coeff k : ℂ) * q ^ k‖
          ≤ ∑ k ∈ Finset.range (D + 1) \ Finset.range (N + 1),
              ‖((etaPoly N).coeff k : ℂ) * q ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (D + 1) \ Finset.range (N + 1),
              ‖((etaPoly N).coeff k : ℂ)‖ * ‖q‖ ^ k := by
            apply Finset.sum_congr rfl; intro k _; rw [norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range (D + 1) \ Finset.range (N + 1),
              ‖((etaPoly N).coeff k : ℂ)‖ * ‖q‖ ^ (N + 1) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkge : N + 1 ≤ k := by simp only [Finset.mem_sdiff, Finset.mem_range] at hk; omega
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg q) (by linarith) hkge) (norm_nonneg _)
        _ = (∑ k ∈ Finset.range (D + 1) \ Finset.range (N + 1), ‖((etaPoly N).coeff k : ℂ)‖) *
              ‖q‖ ^ (N + 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ C_P * ‖q‖ ^ (N + 1) := by
            gcongr
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => norm_nonneg _)
  let K : ℝ := (24 : ℝ) * 2 ^ 24 * 8
  refine ⟨C_P + C_P * K, fun q hq => ?_⟩
  have hq4 : ‖q‖ ≤ 1 / 4 := by linarith
  set t1 := ∏' m : ℕ, (1 - q ^ (m + N + 1))
  have ht1 : ‖t1 - 1‖ ≤ 8 * ‖q‖ ^ (N + 1) := norm_tprod_tail_sub_one hq4 N
  have ht1_le1 : ‖t1 - 1‖ ≤ 1 := by
    have hpow : ‖q‖ ^ (N + 1) ≤ (1 / 16 : ℝ) := by
      calc ‖q‖ ^ (N + 1) ≤ (1 / 16 : ℝ) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg q) hq _
        _ ≤ (1 / 16 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 16 := pow_one _
    linarith
  have htail : ‖t1 ^ 24 - 1‖ ≤ K * ‖q‖ ^ (N + 1) := by
    have h1 := norm_pow_sub_one_le ht1_le1 24
    have h2 : (24 : ℝ) * 2 ^ 24 * ‖t1 - 1‖ ≤ K * ‖q‖ ^ (N + 1) := by
      dsimp only [K]
      nlinarith
    exact h1.trans h2
  rw [hsplit q hq]
  have hdecomp : Polynomial.aeval q (etaPoly N) * t1 ^ 24 -
      ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * q ^ k =
      (Polynomial.aeval q (etaPoly N) - ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * q ^ k) +
      Polynomial.aeval q (etaPoly N) * (t1 ^ 24 - 1) := by ring
  rw [hdecomp]
  calc ‖(Polynomial.aeval q (etaPoly N) - ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * q ^ k) +
        Polynomial.aeval q (etaPoly N) * (t1 ^ 24 - 1)‖
      ≤ ‖Polynomial.aeval q (etaPoly N) - ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * q ^ k‖ +
        ‖Polynomial.aeval q (etaPoly N) * (t1 ^ 24 - 1)‖ := norm_add_le _ _
    _ ≤ C_P * ‖q‖ ^ (N + 1) + C_P * (K * ‖q‖ ^ (N + 1)) := by
        gcongr
        · exact hP_trunc q hq
        · rw [norm_mul]
          exact mul_le_mul (hP_bdd q hq) htail (norm_nonneg _) hCP_nn
    _ = (C_P + C_P * K) * ‖q‖ ^ (N + 1) := by ring

private lemma powerSeries_coeff_eq_zero_of_isBigO {d : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ q : ℂ, ‖q‖ < r → Summable (fun n : ℕ => d n * q ^ n))
    (N : ℕ) (C : ℝ)
    (hO : ∀ t : ℝ, 0 < t → t < r → ‖∑' n : ℕ, d n * (t : ℂ) ^ n‖ ≤ C * t ^ (N + 1)) :
    ∀ k : ℕ, k ≤ N → d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkN
    have hprev : ∀ j < k, d j = 0 := fun j hj => ih j hj (by omega)
    -- Bound tail `∑' m, d (k + 1 + m) * t^m` using summability at `r / 2`
    have hr2_pos : 0 < r / 2 := by linarith
    have hsum_r2 : Summable (fun n : ℕ => ‖d n * ((r / 2 : ℝ) : ℂ) ^ n‖) := by
      have h1 := (hsum ((3 * r / 4 : ℝ) : ℂ) (by simp [abs_of_pos hr]; linarith)).tendsto_cofinite_zero
      -- Use geometric domination from boundedness of `d n * (3r/4)^n`
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖d n * ((3 * r / 4 : ℝ) : ℂ) ^ n‖ ≤ M := by
        have hlim := (hsum ((3 * r / 4 : ℝ) : ℂ)
          (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)).tendsto_atTop_zero
        have hev := hlim.eventually (Metric.ball_mem_nhds 0 one_pos)
        rw [Filter.eventually_atTop] at hev
        obtain ⟨K, hK⟩ := hev
        refine ⟨max 1 ((Finset.range (K + 1)).sum (fun n => ‖d n * ((3 * r / 4 : ℝ) : ℂ) ^ n‖)),
          by positivity, fun n => ?_⟩
        by_cases hn : n < K + 1
        · have hle : ‖d n * ((3 * r / 4 : ℝ) : ℂ) ^ n‖ ≤
              ∑ j ∈ Finset.range (K + 1), ‖d j * ((3 * r / 4 : ℝ) : ℂ) ^ j‖ :=
            Finset.single_le_sum (f := fun j => ‖d j * ((3 * r / 4 : ℝ) : ℂ) ^ j‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)
          exact le_trans hle (le_max_right _ _)
        · have hlt := hK n (by omega)
          rw [dist_zero_right] at hlt
          exact le_trans hlt.le (le_max_left _ _)
      obtain ⟨M, hM0, hM⟩ := hbdd
      have hgeom : Summable (fun n : ℕ => M * (2 / 3 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
      have h1 := hM n
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ 3 * r / 4),
        Real.norm_of_nonneg (by linarith : 0 ≤ r / 2)] at h1 ⊢
      have heq : (r / 2 : ℝ) ^ n = (2 / 3 : ℝ) ^ n * (3 * r / 4 : ℝ) ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [heq]
      calc ‖d n‖ * ((2 / 3 : ℝ) ^ n * (3 * r / 4 : ℝ) ^ n)
          = (‖d n‖ * (3 * r / 4 : ℝ) ^ n) * (2 / 3 : ℝ) ^ n := by ring
        _ ≤ M * (2 / 3 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
    -- For `0 < t < r / 2`, divide `∑' n, d n * t^n` by `t^k`
    let B : ℝ := ∑' m : ℕ, ‖d (k + 1 + m)‖ * (r / 2) ^ m
    have hB_sum : Summable (fun m : ℕ => ‖d (k + 1 + m)‖ * (r / 2) ^ m) := by
      have hshift := (summable_nat_add_iff (k + 1)).mpr hsum_r2
      have hr2_ne : (r / 2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hr2_pos.ne'
      refine (hshift.mul_left ((r / 2 : ℝ) ^ (k + 1))⁻¹).congr (fun m => ?_)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
      rw [show m + (k + 1) = (k + 1) + m by omega, pow_add]
      field_simp [hr2_ne]
      ring
    have hdk_le : ∀ t : ℝ, 0 < t → t < r / 2 → ‖d k‖ ≤ (C * (r / 2) ^ (N - k) + B) * t := by
      intro t ht0 htr2
      have htr : t < r := by linarith
      have hst := hsum (t : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact htr)
      have hsplit1 := (hst.sum_add_tsum_nat_add (k + 1)).symm
      have hsum_k : ∑ n ∈ Finset.range (k + 1), d n * (t : ℂ) ^ n = d k * (t : ℂ) ^ k := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
          rw [hprev j (Finset.mem_range.mp hj), zero_mul]), zero_add]
      rw [hsum_k] at hsplit1
      have htail_eq : ∑' m : ℕ, d (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)) =
          (t : ℂ) ^ k * ((t : ℂ) * ∑' m : ℕ, d (k + 1 + m) * (t : ℂ) ^ m) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1; ext m
        rw [show m + (k + 1) = k + 1 + m by omega, pow_add, pow_add, pow_one]
        ring
      have htail_sum : Summable (fun m : ℕ => ‖d (k + 1 + m) * (t : ℂ) ^ m‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hB_sum
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        gcongr
      have htail_norm : ‖∑' m : ℕ, d (k + 1 + m) * (t : ℂ) ^ m‖ ≤ B := by
        calc ‖∑' m : ℕ, d (k + 1 + m) * (t : ℂ) ^ m‖
            ≤ ∑' m : ℕ, ‖d (k + 1 + m) * (t : ℂ) ^ m‖ := norm_tsum_le_tsum_norm htail_sum
          _ ≤ ∑' m : ℕ, ‖d (k + 1 + m)‖ * (r / 2) ^ m := by
              refine htail_sum.tsum_le_tsum (fun m => ?_) hB_sum
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
              gcongr
      have htot := hO t ht0 htr
      rw [hsplit1, htail_eq] at htot
      have htk_pos : 0 < t ^ k := pow_pos ht0 k
      have htri : ‖d k * (t : ℂ) ^ k‖ ≤
          ‖d k * (t : ℂ) ^ k + (t : ℂ) ^ k * ((t : ℂ) * ∑' m, d (k + 1 + m) * (t : ℂ) ^ m)‖ +
          ‖(t : ℂ) ^ k * ((t : ℂ) * ∑' m, d (k + 1 + m) * (t : ℂ) ^ m)‖ := by
        have := norm_add_le
          (d k * (t : ℂ) ^ k + (t : ℂ) ^ k * ((t : ℂ) * ∑' m, d (k + 1 + m) * (t : ℂ) ^ m))
          (-((t : ℂ) ^ k * ((t : ℂ) * ∑' m, d (k + 1 + m) * (t : ℂ) ^ m)))
        simpa [add_neg_cancel_right] using this
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le] at htri
      have hpow_split : t ^ (N + 1) = t ^ k * (t ^ (N - k) * t) := by
        rw [show N + 1 = k + ((N - k) + 1) by omega, pow_add, pow_add, pow_one]
      have hCN : C * t ^ (N + 1) ≤ C * (r / 2) ^ (N - k) * t * t ^ k := by
        rw [hpow_split]
        by_cases hC0 : 0 ≤ C
        · have h1 : t ^ (N - k) ≤ (r / 2) ^ (N - k) := pow_le_pow_left₀ ht0.le htr2.le _
          have h2 : t ^ k * (t ^ (N - k) * t) ≤ (r / 2) ^ (N - k) * t * t ^ k := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ht0.le) htk_pos.le
            linarith
          have := mul_le_mul_of_nonneg_left h2 hC0
          linarith
        · -- Even if `C < 0`, `0 ≤ C * t^(N+1)` gives contradiction, so `0 ≤ C`!
          exfalso
          have hnn : 0 ≤ C * (t ^ k * (t ^ (N - k) * t)) :=
            le_trans (norm_nonneg _) (hpow_split ▸ htot)
          have hpos : 0 < t ^ k * (t ^ (N - k) * t) := by positivity
          nlinarith
      have hmain : ‖d k‖ * t ^ k ≤ (C * (r / 2) ^ (N - k) + B) * t * t ^ k := by
        have hb : t ^ k * (t * ‖∑' m, d (k + 1 + m) * (t : ℂ) ^ m‖) ≤ B * t * t ^ k := by
          nlinarith [mul_pos htk_pos ht0]
        linarith
      exact le_of_mul_le_mul_right hmain htk_pos
    -- Let `t → 0⁺`
    by_contra hne
    have hpos : 0 < ‖d k‖ := norm_pos_iff.mpr hne
    let K := max 1 (|C * (r / 2) ^ (N - k) + B| + 1)
    let t := min (r / 4) (‖d k‖ / (2 * K))
    have ht0 : 0 < t := lt_min (by linarith) (div_pos hpos (by positivity))
    have htr2 : t < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hdk_le t ht0 htr2
    have hK_ge : C * (r / 2) ^ (N - k) + B ≤ K := by
      exact le_trans (le_abs_self _) (le_trans (by linarith) (le_max_right _ _))
    have ht_le : t ≤ ‖d k‖ / (2 * K) := min_le_right _ _
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : (C * (r / 2) ^ (N - k) + B) * t ≤ K * (‖d k‖ / (2 * K)) := by
      exact le_trans (mul_le_mul_of_nonneg_right hK_ge ht0.le)
        (mul_le_mul_of_nonneg_left ht_le hK_pos.le)
    have h3 : K * (‖d k‖ / (2 * K)) = ‖d k‖ / 2 := by field_simp [hK_pos.ne']
    linarith

/-- `Fq q = ∑' n, (etaCoeff n : ℂ) * q^n` with absolute convergence on `‖q‖ < 1/2`. -/
private lemma Fq_hasSum :
    ∀ q : ℂ, ‖q‖ < 1 / 2 →
      HasSum (fun n : ℕ => (tau0 n : ℂ) * q ^ n) (Fq q) ∧
      Summable (fun n : ℕ => ‖(tau0 n : ℂ) * q ^ n‖) := by
  let R : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hR : (0 : ℝ≥0) < R := by exact_mod_cast (show (0 : ℝ) < 1 / 2 by norm_num)
  have hdiff : DifferentiableOn ℂ Fq (Metric.closedBall 0 (R : ℝ)) :=
    differentiableOn_Fq.mono (Metric.closedBall_subset_ball (show (R : ℝ) < 1 by change (1 / 2 : ℝ) < 1; norm_num))
  have hfps := hdiff.hasFPowerSeriesOnBall hR
  let c : ℕ → ℂ := fun n => cauchyPowerSeries Fq 0 (R : ℝ) n (fun _ => 1)
  have hc_hasSum : ∀ q : ℂ, ‖q‖ < 1 / 2 → HasSum (fun n : ℕ => c n * q ^ n) (Fq q) := by
    intro q hq
    have hmem : q ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        show (R : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) by
          rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; rfl]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hq
    have hs := hfps.hasSum hmem
    simp only [zero_add] at hs
    refine hs.congr_fun (fun n => ?_)
    have h1 : cauchyPowerSeries Fq 0 (R : ℝ) n (fun _ => q) =
        q ^ n * c n := by
      dsimp only [c]
      have hsmul := (cauchyPowerSeries Fq 0 (R : ℝ) n).map_smul_univ (fun _ => q) (fun _ => (1 : ℂ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsmul
      exact hsmul
    rw [h1, mul_comm]
  -- Show `c n = tau0 n` for every `n : ℕ`
  have hc_eq : ∀ n : ℕ, c n = (tau0 n : ℂ) := by
    intro N
    obtain ⟨C, hC⟩ := Fq_sub_partial_isBigO N
    let d : ℕ → ℂ := fun n => c n - (if n ≤ N then (tau0 n : ℂ) else 0)
    have hd_sum : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable (fun n : ℕ => d n * q ^ n) := by
      intro q hq
      have h1 := (hc_hasSum q hq).summable
      have h2 : Summable (fun n : ℕ => (if n ≤ N then (tau0 n : ℂ) else 0) * q ^ n) := by
        apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
        intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        rw [if_neg (by omega), zero_mul]
      simpa [d, sub_mul] using h1.sub h2
    have hd_O : ∀ t : ℝ, 0 < t → t < 1 / 16 → ‖∑' n : ℕ, d n * (t : ℂ) ^ n‖ ≤ C * t ^ (N + 1) := by
      intro t ht0 ht4
      have ht2 : ‖(t : ℂ)‖ < 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; linarith
      have h1 := (hc_hasSum (t : ℂ) ht2).tsum_eq
      have h2 : ∑' n : ℕ, (if n ≤ N then (tau0 n : ℂ) else 0) * (t : ℂ) ^ n =
          ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * (t : ℂ) ^ k := by
        rw [tsum_eq_sum (s := Finset.range (N + 1))]
        · apply Finset.sum_congr rfl
          intro k hk
          rw [if_pos (by simp only [Finset.mem_range] at hk; omega)]
        · intro n hn
          rw [if_neg (by simp only [Finset.mem_range] at hn; omega), zero_mul]
      have hsum2 : Summable (fun n : ℕ => (if n ≤ N then (tau0 n : ℂ) else 0) * (t : ℂ) ^ n) := by
        apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
        intro n hn; rw [if_neg (by simp only [Finset.mem_range] at hn; omega), zero_mul]
      have hsub : ∑' n : ℕ, d n * (t : ℂ) ^ n =
          Fq (t : ℂ) - ∑ k ∈ Finset.range (N + 1), (tau0 k : ℂ) * (t : ℂ) ^ k := by
        simp only [d, sub_mul]
        rw [Summable.tsum_sub (hc_hasSum (t : ℂ) ht2).summable hsum2, h1, h2]
      rw [hsub]
      have hnorm_t : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hCt := hC (t : ℂ) (by rw [hnorm_t]; linarith)
      rwa [hnorm_t] at hCt
    have hzero := powerSeries_coeff_eq_zero_of_isBigO (r := 1 / 16) (by norm_num)
      (fun q hq => hd_sum q (by linarith)) N C hd_O N le_rfl
    dsimp only [d] at hzero
    rw [if_pos le_rfl] at hzero
    exact sub_eq_zero.mp hzero
  -- Conclude `HasSum` and absolute summability on `‖q‖ < 1/2`
  intro q hq
  have hhas : HasSum (fun n : ℕ => (tau0 n : ℂ) * q ^ n) (Fq q) := by
    simpa [hc_eq] using hc_hasSum q hq
  refine ⟨hhas, ?_⟩
  let r₀ : ℝ := (‖q‖ + 1 / 2) / 2
  have hr₀_gt : ‖q‖ < r₀ := by dsimp only [r₀]; linarith
  have hr₀_lt : r₀ < 1 / 2 := by dsimp only [r₀]; linarith
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg q) hr₀_gt
  have hsum_r0 := (hc_hasSum (r₀ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt)).summable
  have hlim := hsum_r0.tendsto_atTop_zero
  have hev := hlim.eventually (Metric.ball_mem_nhds 0 one_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let M := max 1 ((Finset.range (K + 1)).sum (fun n => ‖c n * (r₀ : ℂ) ^ n‖))
  have hM : ∀ n : ℕ, ‖c n * (r₀ : ℂ) ^ n‖ ≤ M := by
    intro n
    by_cases hn : n < K + 1
    · have hle : ‖c n * (r₀ : ℂ) ^ n‖ ≤ ∑ j ∈ Finset.range (K + 1), ‖c j * (r₀ : ℂ) ^ j‖ :=
        Finset.single_le_sum (f := fun j => ‖c j * (r₀ : ℂ) ^ j‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)
      exact le_trans hle (le_max_right _ _)
    · have hlt := hK n (by omega)
      rw [dist_zero_right] at hlt
      exact le_trans hlt.le (le_max_left _ _)
  have hratio_lt : ‖q‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀_gt
  have hgeom : Summable (fun n : ℕ => M * (‖q‖ / r₀) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [← hc_eq n, norm_mul, norm_pow]
  have hn := hM n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le] at hn
  have hpow : ‖q‖ ^ n = r₀ ^ n * (‖q‖ / r₀) ^ n := by
    rw [← mul_pow]; congr 1; field_simp [hr₀_pos.ne']
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (by positivity)


/-- The Hecke coefficient `b_p(n) = tau0(p*n) + (if p ∣ n then p^11 * tau0(n/p) else 0)`. -/
private noncomputable def heckeCoeff (p n : ℕ) : ℝ :=
  (tau0 (p * n) : ℝ) + (if p ∣ n then (p : ℝ) ^ 11 * tau0 (n / p) else 0)

private lemma TpF_hasSum {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : (p : ℝ) ≤ z.im) :
    HasSum (fun n : ℕ => (heckeCoeff p n : ℂ) * cexp (2 * π * I * z) ^ n) (TpF p z) ∧
    Summable (fun n : ℕ => ‖(heckeCoeff p n : ℂ) * cexp (2 * π * I * z) ^ n‖) := by
  have hp_pos := hp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hz_pos : 0 < z.im := lt_of_lt_of_le hpR hz
  let q := cexp (2 * π * I * z)
  have hnorm_exp_small : ∀ y : ℝ, 1 ≤ y → Real.exp (-2 * π * y) < 1 / 2 := by
    intro y hy
    have h1 : (2 : ℝ) ≤ 2 * π * y := by nlinarith [Real.pi_gt_three]
    have h2 : Real.exp (2 * π * y) > 2 := by
      have := Real.add_one_le_exp (2 * π * y)
      linarith
    rw [show -2 * π * y = -(2 * π * y) by ring, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hq_lt : ‖q‖ < 1 / 2 := by
    have hnq : ‖q‖ = Real.exp (-2 * π * z.im) := by
      simp [q, Complex.norm_exp, mul_re]
    rw [hnq]
    have hp1 : (1 : ℝ) ≤ z.im := le_trans (by exact_mod_cast hp.one_lt.le) hz
    exact hnorm_exp_small z.im hp1
  have hqp_lt : ‖q ^ p‖ < 1 / 2 := by
    rw [norm_pow]
    calc ‖q‖ ^ p ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) (by linarith) hp_pos
      _ = ‖q‖ := pow_one _
      _ < 1 / 2 := hq_lt
  -- Part 1: `(p : ℂ)^3 * F (p * z) = ∑' n, (if p ∣ n then p^3 * a(n/p) else 0) * q^n`
  have hpz_im : 0 < ((p : ℂ) * z).im := by simpa [mul_im] using mul_pos hpR hz_pos
  have hF_pz : F ((p : ℂ) * z) = Fq (q ^ p) := by
    rw [F_eq_Fq hpz_im]
    congr 1
    simp only [q, ← Complex.exp_nat_mul]
    congr 1; ring
  have h1_base := Fq_hasSum (q ^ p) hqp_lt
  have h1_hasSum : HasSum
      (fun n : ℕ => (if p ∣ n then ((p : ℂ) ^ 11 * (tau0 (n / p) : ℂ)) else 0) * q ^ n)
      ((p : ℂ) ^ 11 * F ((p : ℂ) * z)) := by
    rw [hF_pz]
    have hmul := h1_base.1.mul_left ((p : ℂ) ^ 11)
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp_pos h
    rw [← Function.Injective.hasSum_iff hinj]
    · refine hmul.congr_fun (fun m => ?_)
      simp only [Function.comp, dvd_mul_right, ↓reduceIte, Nat.mul_div_right m hp_pos, pow_mul]
      ring
    · intro n hn
      have hnd : ¬ p ∣ n := by
        rintro ⟨m, rfl⟩
        exact hn ⟨m, rfl⟩
      rw [if_neg hnd, zero_mul]
  have h1_abs : Summable
      (fun n : ℕ => ‖(if p ∣ n then ((p : ℂ) ^ 11 * (tau0 (n / p) : ℂ)) else 0) * q ^ n‖) := by
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp_pos h
    rw [← Function.Injective.summable_iff hinj]
    · refine (h1_base.2.mul_left ‖(p : ℂ) ^ 11‖).congr (fun m => ?_)
      simp only [Function.comp, dvd_mul_right, ↓reduceIte, Nat.mul_div_right m hp_pos, pow_mul,
        norm_mul, mul_assoc]
    · intro n hn
      have hnd : ¬ p ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
      rw [if_neg hnd, zero_mul, norm_zero]
  -- Part 2: `(p : ℂ)⁻¹ * ∑_{j < p} F((z + j)/p) = ∑' n, tau0 (p * n) * q^n`
  have hqj_lt : ∀ j : ℕ, ‖cexp (2 * π * I * ((z + (j : ℂ)) / p))‖ < 1 / 2 := by
    intro j
    have him : ((z + (j : ℂ)) / (p : ℂ)).im = z.im / (p : ℝ) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]; simp
    have hnorm : ‖cexp (2 * π * I * ((z + (j : ℂ)) / p))‖ = Real.exp (-2 * π * (z.im / p)) := by
      rw [Complex.norm_exp]
      have : (2 * ↑π * I * ((z + (j : ℂ)) / (p : ℂ))).re = -2 * π * (z.im / p) := by
        rw [show (2 : ℂ) * ↑π * I * ((z + (j : ℂ)) / (p : ℂ)) =
            (2 * π * I) * ((z + (j : ℂ)) / (p : ℂ)) by ring, mul_re]
        simp [him]
      rw [this]
    rw [hnorm]
    exact hnorm_exp_small (z.im / p) ((one_le_div hpR).mpr hz)
  have hsum_j : ∀ j : ℕ,
      HasSum (fun m : ℕ => (tau0 m : ℂ) * cexp (2 * π * I * ((z + (j : ℂ)) / p)) ^ m)
        (F ((z + (j : ℂ)) / p)) := by
    intro j
    have him : 0 < ((z + (j : ℂ)) / (p : ℂ)).im := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      simpa using div_pos hz_pos hpR
    rw [F_eq_Fq him]
    exact (Fq_hasSum _ (hqj_lt j)).1
  have h2_raw : HasSum
      (fun m : ℕ => (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
        (tau0 m : ℂ) * cexp (2 * π * I * ((z + (j : ℂ)) / p)) ^ m)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F ((z + (j : ℂ)) / p)) :=
    (hasSum_sum fun j _ => hsum_j j).mul_left (p : ℂ)⁻¹
  -- Roots of unity orthogonality: `(1/p) ∑_{j<p} exp(2πi j m / p) = if p ∣ m then 1 else 0`
  have horth : ∀ m : ℕ,
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, cexp (2 * π * I * ((z + (j : ℂ)) / p)) ^ m =
        if p ∣ m then q ^ (m / p) else 0 := by
    intro m
    let w0 := cexp (2 * π * I * (z / p))
    let ζ := cexp (2 * π * I * (m : ℂ) / p)
    have hterm : ∀ j : ℕ, cexp (2 * π * I * ((z + (j : ℂ)) / p)) ^ m = w0 ^ m * ζ ^ j := by
      intro j
      simp only [w0, ζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; field_simp [hpC]
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hpm : p ∣ m
    · rw [if_pos hpm]
      rcases hpm with ⟨k, rfl⟩
      have hζ1 : ζ = 1 := by
        dsimp only [ζ]
        have : 2 * ↑π * I * ((p * k : ℕ) : ℂ) / (p : ℂ) = (k : ℕ) * (2 * ↑π * I) := by
          push_cast; field_simp [hpC]
        rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hζ1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.mul_div_right k hp_pos]
      have hw0 : w0 ^ (p * k) = q ^ k := by
        simp only [w0, q, ← Complex.exp_nat_mul]
        congr 1; push_cast; field_simp [hpC]
      rw [hw0]
      field_simp [hpC]
    · rw [if_neg hpm]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2pi : (2 * ↑π * I : ℂ) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
        have hm_eq : (m : ℂ) = (k : ℂ) * (p : ℂ) := by
          have h' : (m : ℂ) / (p : ℂ) = (k : ℂ) := by
            apply mul_left_cancel₀ h2pi
            calc 2 * ↑π * I * ((m : ℂ) / (p : ℂ)) = 2 * ↑π * I * (m : ℂ) / (p : ℂ) := by ring
              _ = (k : ℂ) * (2 * ↑π * I) := hk
              _ = 2 * ↑π * I * (k : ℂ) := by ring
          exact (div_eq_iff hpC).mp h'
        have hm_int : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hm_eq
        have hd : (p : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
        exact hpm (Int.natCast_dvd_natCast.mp hd)
      have hζp : ζ ^ p = 1 := by
        simp only [ζ, ← Complex.exp_nat_mul]
        have : (p : ℂ) * (2 * ↑π * I * (m : ℂ) / (p : ℂ)) = (m : ℕ) * (2 * ↑π * I) := by
          field_simp [hpC]
        rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hsum0 : ∑ j ∈ Finset.range p, ζ ^ j = 0 := by
        have hgeom := geom_sum_mul ζ p
        rw [hζp, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
      rw [hsum0, mul_zero, mul_zero]
  have h2_hasSum : HasSum (fun n : ℕ => (tau0 (p * n) : ℂ) * q ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F ((z + (j : ℂ)) / p)) := by
    have h2_simp : HasSum
        (fun m : ℕ => if p ∣ m then (tau0 m : ℂ) * q ^ (m / p) else 0)
        ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F ((z + (j : ℂ)) / p)) := by
      refine h2_raw.congr_fun (fun m => ?_)
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (p : ℂ)⁻¹ (tau0 m : ℂ), mul_assoc, horth m]
      split_ifs <;> ring
    have hinj : Function.Injective (fun n : ℕ => p * n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp_pos h
    have hback := (Function.Injective.hasSum_iff hinj (f := fun m : ℕ =>
      if p ∣ m then (tau0 m : ℂ) * q ^ (m / p) else 0) ?_).mpr h2_simp
    · refine hback.congr_fun (fun n => ?_)
      simp [Nat.mul_div_right n hp_pos]
    · intro m hm
      have hnd : ¬ p ∣ m := by rintro ⟨n, rfl⟩; exact hm ⟨n, rfl⟩
      rw [if_neg hnd]
  have h2_abs : Summable (fun n : ℕ => ‖(tau0 (p * n) : ℂ) * q ^ n‖) := by
    have h0_abs := (Fq_hasSum _ (hqj_lt 0)).2
    have hnorm0 : ‖cexp (2 * π * I * ((z + (0 : ℕ)) / p))‖ ^ p = ‖q‖ := by
      rw [← norm_pow, ← Complex.exp_nat_mul]
      congr 1; simp only [Nat.cast_zero, add_zero, q]; congr 1; field_simp [hpC]
    have hinj : Function.Injective (fun n : ℕ => p * n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp_pos h
    refine (h0_abs.comp_injective hinj).congr (fun n => ?_)
    simp only [Function.comp, norm_mul, norm_pow, pow_mul, hnorm0]
  -- Combine Part 1 and Part 2
  refine ⟨?_, ?_⟩
  · have hadd := h1_hasSum.add h2_hasSum
    unfold TpF
    refine hadd.congr_fun (fun n => ?_)
    dsimp only [heckeCoeff, q]
    split_ifs <;> push_cast <;> ring
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h2_abs.add h1_abs)
    have hrew : (heckeCoeff p n : ℂ) * q ^ n =
        (tau0 (p * n) : ℂ) * q ^ n +
        (if p ∣ n then ((p : ℂ) ^ 11 * (tau0 (n / p) : ℂ)) else 0) * q ^ n := by
      dsimp only [heckeCoeff]
      split_ifs <;> push_cast <;> ring
    rw [hrew]
    exact norm_add_le _ _


end QExpansion

section FundamentalDomainAndMaxModulus

open OMA.S_oeis_a135430

/-- Every `z ∈ ℍ` can be mapped by `SL₂(ℤ)` to a point `w ∈ ℍ` with `|w.re| ≤ 1/2` and `1/2 ≤ w.im`. -/
private lemma reduce_to_strip (h : ℂ → ℂ)
    (hG : ∀ a b c d : ℤ, a * d - b * c = 1 → ∀ z : ℂ, 0 < z.im → h (mob a b c d z) = h z)
    {z : ℂ} (hz : 0 < z.im) :
    ∃ w : ℂ, 0 < w.im ∧ |w.re| ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ w.im ∧ h w = h z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  let w0 : UpperHalfPlane := g • τ
  have hw0_im_sq : 3 ≤ 4 * w0.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  have hw0_im : (1 : ℝ) / 2 ≤ w0.im := by
    have hpos : 0 < w0.im := w0.im_pos
    nlinarith
  let M := g⁻¹
  let a : ℤ := M 0 0
  let b : ℤ := M 0 1
  let c : ℤ := M 1 0
  let d : ℤ := M 1 1
  have hdet : a * d - b * c = 1 := by
    have hM : Matrix.det (M : Matrix (Fin 2) (Fin 2) ℤ) = 1 := M.det_coe
    rw [Matrix.det_fin_two] at hM
    exact hM
  have hz_eq : z = mob a b c d (w0 : ℂ) := by
    have hτ : τ = M • w0 := by simp [M, w0]
    have hcoe := congrArg (UpperHalfPlane.coe : UpperHalfPlane → ℂ) hτ
    simpa [τ, mob, a, b, c, d, UpperHalfPlane.specialLinearGroup_apply, UpperHalfPlane.num,
      UpperHalfPlane.denom] using hcoe
  let k : ℤ := -round (w0 : ℂ).re
  refine ⟨(w0 : ℂ) + (k : ℂ), by simp [w0.im_pos], ?_, by simp; linarith, ?_⟩
  · simp only [add_re, k, Int.cast_neg, neg_re, intCast_re]
    rw [← sub_eq_add_neg]
    exact abs_sub_round (w0 : ℂ).re
  · have h1 := hG 1 k 0 1 (by omega) (w0 : ℂ) w0.im_pos
    rw [mob_add_int] at h1
    rw [h1, hz_eq, hG a b c d hdet (w0 : ℂ) w0.im_pos]

/-- Maximum modulus principle: a holomorphic `SL₂(ℤ)`-invariant function on `ℍ` that vanishes as
`Im z → ∞` is identically zero. -/
private lemma eq_zero_of_invariant_and_tendsto_zero (h : ℂ → ℂ)
    (hdiff : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hG : ∀ a b c d : ℤ, a * d - b * c = 1 → ∀ z : ℂ, 0 < z.im → h (mob a b c d z) = h z)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → ‖h z‖ < ε) :
    ∀ z : ℂ, 0 < z.im → h z = 0 := by
  intro z0 hz0
  by_contra hnz0
  have hpos : 0 < ‖h z0‖ := norm_pos_iff.mpr hnz0
  obtain ⟨Y0, hY0⟩ := hdecay ‖h z0‖ hpos
  let Y : ℝ := max Y0 1
  let K : Set ℂ := {w : ℂ | |w.re| ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ w.im ∧ w.im ≤ Y}
  have hK_sub : K ⊆ {z : ℂ | 0 < z.im} := fun w hw => by
    change 0 < w.im; dsimp only [K] at hw; linarith [hw.2.1]
  have hK_compact : IsCompact K := by
    have hK_eq : K = Complex.equivRealProdCLM.symm ''
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc ((1 : ℝ) / 2) Y) := by
      ext w
      constructor
      · intro hw
        refine ⟨(w.re, w.im), ⟨abs_le.mp hw.1, hw.2⟩, ?_⟩
        apply Complex.ext <;> simp
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨by simpa using abs_le.mpr hx, by simpa using hy⟩
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK_ne : K.Nonempty := ⟨I, by simp [K, Y]; norm_num⟩
  have hcont : ContinuousOn (fun w => ‖h w‖) K := (hdiff.mono hK_sub).continuousOn.norm
  obtain ⟨w0, hw0_K, hw0_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  have hz0_le : ‖h z0‖ ≤ ‖h w0‖ := by
    obtain ⟨w, _, hw_re, hw_im, hhw⟩ := reduce_to_strip h hG hz0
    by_cases hwY : w.im ≤ Y
    · rw [← hhw]; exact hw0_max ⟨hw_re, hw_im, hwY⟩
    · have hlt := hY0 w (le_trans (le_max_left _ _) (le_of_not_ge hwY))
      rw [hhw] at hlt
      linarith
  have hglobal : IsMaxOn (norm ∘ h) {z : ℂ | 0 < z.im} w0 := by
    intro z hz
    obtain ⟨w, _, hw_re, hw_im, hhw⟩ := reduce_to_strip h hG hz
    change ‖h z‖ ≤ ‖h w0‖
    rw [← hhw]
    by_cases hwY : w.im ≤ Y
    · exact hw0_max ⟨hw_re, hw_im, hwY⟩
    · have hlt := hY0 w (le_trans (le_max_left _ _) (le_of_not_ge hwY))
      linarith
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconn : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hopen hdiff (hK_sub hw0_K) hglobal
  have hYI_mem : (Y : ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
    change 0 < ((Y : ℂ) * I).im; simp [Y]
  have hYI_eq : h ((Y : ℂ) * I) = h w0 := hconst hYI_mem
  have hYI_lt : ‖h ((Y : ℂ) * I)‖ < ‖h z0‖ := by apply hY0; simp [Y]
  rw [hYI_eq] at hYI_lt
  linarith

/-- Decay `‖g z / Δ z‖ → 0` as `z.im → ∞` for `g z = TpF p z - tau0 p * Δ z`. -/
private lemma quotient_decay {p : ℕ} (hp : p.Prime) :
    ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im →
      ‖(TpF p z - (tau0 p : ℂ) * F z) / F z‖ < ε := by
  let d : ℕ → ℂ := fun n => (heckeCoeff p n : ℂ) - (tau0 p : ℂ) * (tau0 n : ℂ)
  have hd0 : d 0 = 0 := by simp [d, heckeCoeff, tau0_zero]
  have hd1 : d 1 = 0 := by
    have hnd : ¬ p ∣ 1 := by simpa using hp.ne_one
    simp [d, heckeCoeff, hnd, tau0_one]
  let rp : ℝ := Real.exp (-2 * π * (p : ℝ))
  have hrp_pos : 0 < rp := Real.exp_pos _
  have hsum_d : Summable (fun n : ℕ => ‖d n‖ * rp ^ n) := by
    have hTp := (TpF_hasSum hp (z := (p : ℂ) * I) (by simp)).2
    have hq_norm : ‖cexp (2 * π * I * ((p : ℂ) * I))‖ = rp := by
      rw [Complex.norm_exp]; simp [rp]
    have hq_lt : ‖cexp (2 * π * I * ((p : ℂ) * I))‖ < 1 / 2 := by
      rw [hq_norm]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have h1 : (2 : ℝ) ≤ 2 * π * (p : ℝ) := by nlinarith [Real.pi_gt_three]
      have h2 : 2 < Real.exp (2 * π * (p : ℝ)) := by linarith [Real.add_one_le_exp (2 * π * (p : ℝ))]
      dsimp only [rp]
      rw [show -2 * π * (p : ℝ) = -(2 * π * (p : ℝ)) by ring, Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have hF := (Fq_hasSum _ hq_lt).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (hTp.add (hF.mul_left ‖(tau0 p : ℂ)‖))
    have h1 : ‖d n * cexp (2 * π * I * ((p : ℂ) * I)) ^ n‖ ≤
        ‖(heckeCoeff p n : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ n‖ +
        ‖(tau0 p : ℂ)‖ * ‖(tau0 n : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ n‖ := by
      have heq : d n * cexp (2 * π * I * ((p : ℂ) * I)) ^ n =
          (heckeCoeff p n : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ n -
          (tau0 p : ℂ) * ((tau0 n : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ n) := by
        dsimp only [d]; ring
      rw [heq, ← norm_mul]
      exact norm_sub_le _ _
    simpa only [norm_mul, norm_pow, hq_norm] using h1
  let M : ℝ := ∑' m : ℕ, ‖d (m + 2)‖ * rp ^ m
  have hM_sum : Summable (fun m : ℕ => ‖d (m + 2)‖ * rp ^ m) := by
    have hshift := (summable_nat_add_iff 2).mpr hsum_d
    refine (hshift.mul_left (rp ^ 2)⁻¹).congr (fun m => ?_)
    rw [pow_add]
    field_simp [pow_ne_zero 2 hrp_pos.ne']
  have hM_nn : 0 ≤ M := tsum_nonneg (fun _ => by positivity)
  intro ε hε
  let Y : ℝ := max (max (p : ℝ) 2) ((Real.log ((2 : ℝ) ^ 24 * (M + 1) / ε)) / (2 * π) + 1)
  refine ⟨Y, fun z hz => ?_⟩
  have hzp : (p : ℝ) ≤ z.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hz2 : (2 : ℝ) ≤ z.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hz_pos : 0 < z.im := by linarith
  let q := cexp (2 * π * I * z)
  have hq_norm : ‖q‖ = Real.exp (-2 * π * z.im) := by simp [q, Complex.norm_exp, mul_re]
  have hq_pos : 0 < ‖q‖ := by rw [hq_norm]; exact Real.exp_pos _
  have hq_le_rp : ‖q‖ ≤ rp := by
    rw [hq_norm]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hq_le_16 : ‖q‖ ≤ 1 / 16 := by
    rw [hq_norm]
    have h1 : (12 : ℝ) ≤ 2 * π * z.im := by nlinarith [Real.pi_gt_three]
    have h2 : (16 : ℝ) ≤ Real.exp (2 * π * z.im) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (2 * π * z.im) := Real.exp_le_exp.mpr (by linarith)
    rw [show -2 * π * z.im = -(2 * π * z.im) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hg_bound : ‖TpF p z - (tau0 p : ℂ) * F z‖ ≤ M * ‖q‖ ^ 2 := by
    have hTp := (TpF_hasSum hp hzp).1
    have hF := (Fq_hasSum q (by linarith)).1
    rw [← F_eq_Fq hz_pos] at hF
    have hsub : HasSum (fun n : ℕ => d n * q ^ n) (TpF p z - (tau0 p : ℂ) * F z) := by
      refine (hTp.sub (hF.mul_left (tau0 p : ℂ))).congr_fun fun n => ?_
      dsimp only [d]; ring
    have hsum_norm : Summable (fun n : ℕ => ‖d n * q ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_d
      rw [norm_mul, norm_pow]; gcongr
    have hshift_eq : ∑' n : ℕ, d n * q ^ n = ∑' m : ℕ, d (m + 2) * q ^ (m + 2) := by
      have h1 := (hsub.summable.sum_add_tsum_nat_add 2).symm
      rw [h1, Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, zero_mul, zero_mul,
        add_zero, zero_add]
    rw [← hsub.tsum_eq, hshift_eq]
    have hshift_norm : Summable (fun m : ℕ => ‖d (m + 2) * q ^ (m + 2)‖) :=
      (summable_nat_add_iff 2).mpr hsum_norm
    calc ‖∑' m : ℕ, d (m + 2) * q ^ (m + 2)‖
        ≤ ∑' m : ℕ, ‖d (m + 2) * q ^ (m + 2)‖ := norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' m : ℕ, (‖d (m + 2)‖ * rp ^ m) * ‖q‖ ^ 2 := by
          refine hshift_norm.tsum_le_tsum (fun m => ?_) (hM_sum.mul_right (‖q‖ ^ 2))
          rw [norm_mul, norm_pow, pow_add, mul_assoc]
          have : ‖q‖ ^ m ≤ rp ^ m := pow_le_pow_left₀ (norm_nonneg q) hq_le_rp m
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right this (sq_nonneg _)) (norm_nonneg _)
      _ = M * ‖q‖ ^ 2 := tsum_mul_right
  have hF_lb : ‖q‖ / (2 : ℝ) ^ 24 ≤ ‖F z‖ := by
    rw [F_eq_Fq hz_pos]
    unfold Fq
    rw [norm_mul, norm_pow]
    have ht := norm_tprod_tail_sub_one (q := q) (by linarith) 0
    simp only [zero_add, add_zero, pow_one] at ht
    have hge_half : (1 / 2 : ℝ) ≤ ‖∏' m : ℕ, (1 - q ^ (m + 1))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (∏' m : ℕ, (1 - q ^ (m + 1)))
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hpow24 : (1 / 2 : ℝ) ^ 24 ≤ ‖∏' m : ℕ, (1 - q ^ (m + 1))‖ ^ 24 :=
      pow_le_pow_left₀ (by norm_num) hge_half 24
    have hmul := mul_le_mul_of_nonneg_left hpow24 hq_pos.le
    calc ‖q‖ / (2 : ℝ) ^ 24 = ‖q‖ * (1 / 2 : ℝ) ^ 24 := by ring
      _ ≤ ‖q‖ * ‖∏' m : ℕ, (1 - q ^ (m + 1))‖ ^ 24 := hmul
  have hF_pos : 0 < ‖F z‖ := norm_pos_iff.mpr (F_ne_zero hz_pos)
  rw [norm_div]
  have hstep1 : ‖TpF p z - (tau0 p : ℂ) * F z‖ / ‖F z‖ ≤ (2 : ℝ) ^ 24 * M * ‖q‖ := by
    rw [div_le_iff₀ hF_pos]
    calc ‖TpF p z - (tau0 p : ℂ) * F z‖ ≤ M * ‖q‖ ^ 2 := hg_bound
      _ = ((2 : ℝ) ^ 24 * M * ‖q‖) * (‖q‖ / (2 : ℝ) ^ 24) := by ring
      _ ≤ ((2 : ℝ) ^ 24 * M * ‖q‖) * ‖F z‖ := by
          exact mul_le_mul_of_nonneg_left hF_lb (by positivity)
  have hlog_bd : (Real.log ((2 : ℝ) ^ 24 * (M + 1) / ε)) / (2 * π) + 1 ≤ z.im :=
    le_trans (le_max_right _ _) hz
  have h2pi_pos : 0 < 2 * π := by linarith [Real.pi_pos]
  have hq_small : ‖q‖ < ε / ((2 : ℝ) ^ 24 * (M + 1)) := by
    rw [hq_norm]
    have hlt : Real.log ((2 : ℝ) ^ 24 * (M + 1) / ε) < 2 * π * z.im := by
      have := (div_le_iff₀ h2pi_pos).mp (by linarith : Real.log ((2 : ℝ) ^ 24 * (M + 1) / ε) / (2 * π) ≤ z.im - 1)
      nlinarith
    have hexp_lt : (2 : ℝ) ^ 24 * (M + 1) / ε < Real.exp (2 * π * z.im) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 24 * (M + 1) / ε)]
      exact Real.exp_lt_exp.mpr hlt
    rw [show -2 * π * z.im = -(2 * π * z.im) by ring, Real.exp_neg]
    have hinv := inv_lt_inv₀ (Real.exp_pos _) (by positivity : (0 : ℝ) < (2 : ℝ) ^ 24 * (M + 1) / ε) |>.mpr hexp_lt
    simpa [inv_div] using hinv
  have hstep2 : (2 : ℝ) ^ 24 * M * ‖q‖ < ε := by
    calc (2 : ℝ) ^ 24 * M * ‖q‖ < (2 : ℝ) ^ 24 * (M + 1) * ‖q‖ := by nlinarith
      _ < (2 : ℝ) ^ 24 * (M + 1) * (ε / ((2 : ℝ) ^ 24 * (M + 1))) :=
          mul_lt_mul_of_pos_left hq_small (by positivity)
      _ = ε := by field_simp
  linarith

end FundamentalDomainAndMaxModulus

section Mordell

open OMA.S_oeis_a135430

/-- Hecke eigenform recurrence for Ramanujan's `τ`:
`tau (p * n) + (if p ∣ n then p^11 * tau (n / p) else 0) = tau p * tau n` for every prime `p`
and every `n ≥ 1`. -/
private theorem hecke_recurrence (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    tau (p * n) + (if p ∣ n then (p : ℤ) ^ 11 * tau (n / p) else 0) = tau p * tau n := by
  let g : ℂ → ℂ := fun z => TpF p z - (tau0 p : ℂ) * F z
  let h : ℂ → ℂ := fun z => g z / F z
  have hdiff : DifferentiableOn ℂ h {z : ℂ | 0 < z.im} := by
    intro z hz
    have hgz : DifferentiableAt ℂ g z :=
      (differentiableAt_TpF hp.pos hz).sub ((differentiableAt_F hz).const_mul _)
    exact (hgz.div (differentiableAt_F hz) (F_ne_zero hz)).differentiableWithinAt
  have hG : ∀ a b c d : ℤ, a * d - b * c = 1 → ∀ z : ℂ, 0 < z.im → h (mob a b c d z) = h z := by
    intro a b c d hdet z hz
    have hTp := TpF_sl2z hp a b c d hdet hz
    have hF := F_sl2z c.natAbs a b c d rfl hdet z hz
    have hden : ((c : ℂ) * z + (d : ℂ)) ^ 12 ≠ 0 :=
      pow_ne_zero 12 (mob_denom_ne_zero (a := a) (b := b) (c := c) (d := d) (by omega) hz)
    dsimp only [h, g]
    rw [hTp, hF]
    have hnum : ((c : ℂ) * z + (d : ℂ)) ^ 12 * TpF p z -
        (tau0 p : ℂ) * (((c : ℂ) * z + (d : ℂ)) ^ 12 * F z) =
        ((c : ℂ) * z + (d : ℂ)) ^ 12 * (TpF p z - (tau0 p : ℂ) * F z) := by ring
    rw [hnum, mul_div_mul_left _ _ hden]
  have hh0 : ∀ z : ℂ, 0 < z.im → h z = 0 :=
    eq_zero_of_invariant_and_tendsto_zero h hdiff hG (quotient_decay hp)
  have hg0 : ∀ z : ℂ, 0 < z.im → g z = 0 := by
    intro z hz
    have := hh0 z hz
    dsimp only [h] at this
    exact (div_eq_zero_iff.mp this).resolve_right (F_ne_zero hz)
  let d : ℕ → ℂ := fun k => (heckeCoeff p k : ℂ) - (tau0 p : ℂ) * (tau0 k : ℂ)
  let rp : ℝ := Real.exp (-2 * π * (p : ℝ))
  have hrp_pos : 0 < rp := Real.exp_pos _
  have hrp_lt : rp < 1 / 2 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have h1 : (2 : ℝ) ≤ 2 * π * (p : ℝ) := by nlinarith [Real.pi_gt_three]
    have h2 : 2 < Real.exp (2 * π * (p : ℝ)) := by linarith [Real.add_one_le_exp (2 * π * (p : ℝ))]
    dsimp only [rp]
    rw [show -2 * π * (p : ℝ) = -(2 * π * (p : ℝ)) by ring, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hd_sum : ∀ q : ℂ, ‖q‖ < rp → Summable (fun k : ℕ => d k * q ^ k) := by
    intro q hq
    have hTp := (TpF_hasSum hp (z := (p : ℂ) * I) (by simp)).2
    have hq_norm : ‖cexp (2 * π * I * ((p : ℂ) * I))‖ = rp := by
      rw [Complex.norm_exp]; simp [rp]
    have hF := (Fq_hasSum _ (by rw [hq_norm]; exact hrp_lt)).2
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hTp.add (hF.mul_left ‖(tau0 p : ℂ)‖))
    have hle : ‖d k * q ^ k‖ ≤ ‖d k * cexp (2 * π * I * ((p : ℂ) * I)) ^ k‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hq_norm]; gcongr
    have htri : ‖d k * cexp (2 * π * I * ((p : ℂ) * I)) ^ k‖ ≤
        ‖(heckeCoeff p k : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ k‖ +
        ‖(tau0 p : ℂ)‖ * ‖(tau0 k : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ k‖ := by
      have heq : d k * cexp (2 * π * I * ((p : ℂ) * I)) ^ k =
          (heckeCoeff p k : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ k -
          (tau0 p : ℂ) * ((tau0 k : ℂ) * cexp (2 * π * I * ((p : ℂ) * I)) ^ k) := by
        dsimp only [d]; ring
      rw [heq, ← norm_mul]
      exact norm_sub_le _ _
    exact le_trans hle htri
  have hd_zero_eval : ∀ t : ℝ, 0 < t → t < rp →
      ‖∑' k : ℕ, d k * (t : ℂ) ^ k‖ ≤ 0 * t ^ (n + 1) := by
    intro t ht0 htrp
    let y : ℝ := -Real.log t / (2 * π)
    have hyp : (p : ℝ) ≤ y := by
      have hlog : Real.log t < -2 * π * (p : ℝ) := by
        rw [← Real.log_exp (-2 * π * (p : ℝ))]
        exact Real.log_lt_log ht0 htrp
      have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
      rw [le_div_iff₀ hpi]
      linarith
    have hy_pos : 0 < y := lt_of_lt_of_le (by exact_mod_cast hp.pos) hyp
    let z : ℂ := (y : ℂ) * I
    have hz_im : z.im = y := by simp [z]
    have hq_eq : cexp (2 * π * I * z) = (t : ℂ) := by
      have hexp : 2 * ↑π * I * z = (Real.log t : ℂ) := by
        simp only [z, y]
        have hpi : (2 * π : ℂ) ≠ 0 :=
          mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
        push_cast
        have : (2 : ℂ) * ↑π * I * (-(Real.log t : ℂ) / (2 * ↑π) * I) = (Real.log t : ℂ) := by
          field_simp [hpi]
          rw [Complex.I_sq]
          ring
        exact this
      rw [hexp, ← Complex.ofReal_exp, Real.exp_log ht0]
    have hTp := (TpF_hasSum hp (z := z) (by rw [hz_im]; exact hyp)).1
    have hq_lt : ‖cexp (2 * π * I * z)‖ < 1 / 2 := by
      rw [hq_eq, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have hF := (Fq_hasSum _ hq_lt).1
    rw [← F_eq_Fq (by rw [hz_im]; exact hy_pos)] at hF
    have hsub := hTp.sub (hF.mul_left (tau0 p : ℂ))
    have hsum_eq : ∑' k : ℕ, d k * (t : ℂ) ^ k = g z := by
      dsimp only [g]
      rw [← hsub.tsum_eq]
      congr 1; ext k; rw [hq_eq]; dsimp only [d]; ring
    rw [hsum_eq, hg0 z (by rw [hz_im]; exact hy_pos), norm_zero, zero_mul]
  have hdn := powerSeries_coeff_eq_zero_of_isBigO hrp_pos hd_sum n 0 hd_zero_eval n le_rfl
  have hdn_real : heckeCoeff p n - (tau0 p : ℝ) * (tau0 n : ℝ) = 0 := by
    have : ((heckeCoeff p n - (tau0 p : ℝ) * (tau0 n : ℝ) : ℝ) : ℂ) = 0 := by
      simpa [d] using hdn
    exact Complex.ofReal_eq_zero.mp this
  unfold heckeCoeff at hdn_real
  have hpn_ne : p * n ≠ 0 := Nat.mul_ne_zero hp.ne_zero hn.ne'
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hn_ne : n ≠ 0 := hn.ne'
  have hint_eq : ((tau (p * n) + (if p ∣ n then (p : ℤ) ^ 11 * tau (n / p) else 0) : ℤ) : ℝ) =
      ((tau p * tau n : ℤ) : ℝ) := by
    by_cases hpn : p ∣ n
    · have hdiv_ne : n / p ≠ 0 := by
        have hle := Nat.le_of_dvd hn hpn
        exact Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, hle⟩
      simp only [hpn, ↓reduceIte, tau0, hpn_ne, hp_ne, hn_ne, hdiv_ne] at hdn_real ⊢
      push_cast
      linarith
    · simp only [hpn, ↓reduceIte, tau0, hpn_ne, hp_ne, hn_ne] at hdn_real ⊢
      push_cast
      linarith
  exact_mod_cast hint_eq

private lemma tau_prime_pow_mul {p : ℕ} (hp : p.Prime) :
    ∀ (k n : ℕ), 0 < n → ¬ p ∣ n → tau (p ^ k * n) = tau (p ^ k) * tau n := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro n _ _
    simp [OMA.R_oeis_a135430_R1.tau_one]
  | one =>
    intro n hn hnd
    have h := hecke_recurrence p hp n hn
    simp only [hnd, ↓reduceIte, add_zero] at h
    simpa [pow_one] using h
  | more k ih0 ih1 =>
    intro n hn hnd
    have hpos1 : 0 < p ^ (k + 1) * n := Nat.mul_pos (pow_pos hp.pos _) hn
    have hpos2 : 0 < p ^ (k + 1) := pow_pos hp.pos _
    have h1 := hecke_recurrence p hp (p ^ (k + 1) * n) hpos1
    have h2 := hecke_recurrence p hp (p ^ (k + 1)) hpos2
    have hd1 : p ∣ p ^ (k + 1) * n := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) n
    have hd2 : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv1 : p ^ (k + 1) * n / p = p ^ k * n := by
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ hp.pos]
    have hdiv2 : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ', Nat.mul_div_right _ hp.pos]
    have hmul1 : p * (p ^ (k + 1) * n) = p ^ (k + 2) * n := by ring
    have hmul2 : p * p ^ (k + 1) = p ^ (k + 2) := by ring
    simp only [hd1, ↓reduceIte, hdiv1, hmul1] at h1
    simp only [hd2, ↓reduceIte, hdiv2, hmul2] at h2
    rw [ih0 n hn hnd, ih1 n hn hnd] at h1
    linear_combination h1 - h2 * tau n

theorem main : OMA.R_oeis_a135430_R1.H1 := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => intro _ hm; omega
  | one =>
    intro n _ _ _
    simp [OMA.R_oeis_a135430_R1.tau_one]
  | prime_pow p k hp hk =>
    intro n _ hn hcop
    have hnd : ¬ p ∣ n := by
      intro hd
      have hpd : p ∣ p ^ k := dvd_pow_self p (by omega)
      have hgcd : p ∣ Nat.gcd (p ^ k) n := Nat.dvd_gcd hpd hd
      rw [hcop.gcd_eq_one] at hgcd
      exact hp.ne_one (Nat.dvd_one.mp hgcd)
    exact tau_prime_pow_mul hp k n hn hnd
  | coprime a b ha hb hab iha ihb =>
    intro n _ hn hcop
    have hcop_an : Nat.Coprime a n := (Nat.coprime_mul_iff_left.mp hcop).1
    have hcop_bn : Nat.Coprime b n := (Nat.coprime_mul_iff_left.mp hcop).2
    have hcop_a_bn : Nat.Coprime a (b * n) := hab.mul_right hcop_an
    have h1 := iha (b * n) (by omega) (by positivity) hcop_a_bn
    have h2 := ihb n (by omega) hn hcop_bn
    have h3 := iha b (by omega) (by omega) hab
    rw [mul_assoc, h1, h2, h3]
    ring

end Mordell

end OMA.P_oeis_a135430_R1_H1

theorem OMA.solution : OMA.R_oeis_a135430_R1.H1 :=
  OMA.P_oeis_a135430_R1_H1.main
