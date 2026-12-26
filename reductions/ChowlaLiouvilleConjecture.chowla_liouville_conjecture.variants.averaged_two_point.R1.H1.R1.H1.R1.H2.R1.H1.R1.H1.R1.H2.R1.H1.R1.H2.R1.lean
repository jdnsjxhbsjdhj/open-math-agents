import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Outer range `1 <= |t| <= X/h` of the sifted Dirichlet polynomial mean square:
conjugation symmetry plus the Matomaki-Radziwill small / large prime polynomial split.

The parent leaf bounds the sum of the integrals of `|D|^2` over `[1, X/h]` and over
`[-X/h, -1]`, where `D` is the Dirichlet polynomial of the sifted function `kept`.

* Symmetry (proved here): with `g = conj o f` (again completely multiplicative,
  1-bounded, and non-pretentious, since the hypothesis at `t` for `g` is the hypothesis
  at `-t` for `f`), the sifted polynomial of `g` at `t` is the conjugate of the sifted
  polynomial of `f` at `-t`. So the negative range for `f` is the positive range for `g`,
  and it is enough to bound the positive range `(1, X/h]` for every admissible `f`.
* Split (Matomaki-Radziwill, Annals 2016, Section 8): let `Q` be the prime polynomial
  `sum f(p) p^(-1-it)` over the first sieve interval `[(log h)^480, h]`.
  - `H1`: the integral over the points of `(1, X/h]` where `|Q| <= 1/log h`
    (here Ramare's identity factors `D` through `Q`, and the factor `Q` is small).
  - `H2`: the integral over the points where `|Q| > 1/log h`
    (here the set is small by a large values estimate for `Q`).

The integrand is nonnegative, so each hypothesis is a direct consequence of the parent
statement; neither is false. `main` glues the two sets and the two signs.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Positive outer range, points where the first prime polynomial is small. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) → ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    let kept : ℕ → ℂ := (fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (f n) 0)
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, kept n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    let Q : ℝ → ℂ := fun t =>
      ∑ p ∈ (Finset.Icc ⌈Real.log h ^ (480 : ℕ)⌉₊ ⌊h⌋₊).filter Nat.Prime,
        f p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖Q t‖ ≤ 1 / Real.log h}, ‖D t‖ ^ 2) ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Positive outer range, points where the first prime polynomial is large. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) → ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    let kept : ℕ → ℂ := (fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (f n) 0)
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, kept n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    let Q : ℝ → ℂ := fun t =>
      ∑ p ∈ (Finset.Icc ⌈Real.log h ^ (480 : ℕ)⌉₊ ⌊h⌋₊).filter Nat.Prime,
        f p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in Set.Ioc 1 (X / h) \ {t : ℝ | ‖Q t‖ ≤ 1 / Real.log h}, ‖D t‖ ^ 2) ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

theorem cpow_conj_neg (n : ℕ) (t : ℝ) :
    (starRingEnd ℂ) ((n : ℂ) ^ (-(1 + ((-t : ℝ) : ℂ) * Complex.I))) =
      (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
  have h := Complex.cpow_conj (n : ℂ) (-(1 + ((-t : ℝ) : ℂ) * Complex.I))
    (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast] at h
  rw [← h]
  congr 1
  simp [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem re_conj_twist (z : ℂ) (t : ℝ) (p : ℕ) :
    (1 - ((starRingEnd ℂ) z * Complex.exp (-Complex.I * t * Real.log (p : ℝ)))).re =
    (1 - (z * Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) * Real.log (p : ℝ)))).re := by
  have : (starRingEnd ℂ) z * Complex.exp (-Complex.I * t * Real.log (p : ℝ)) =
      (starRingEnd ℂ) (z * Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) * Real.log (p : ℝ))) := by
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rw [this, Complex.sub_re, Complex.sub_re, Complex.conj_re]

theorem cont_poly (S : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0) (a : ℕ → ℂ) :
    Continuous fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hS n hn
  apply Continuous.mul continuous_const
  apply Continuous.const_cpow _ (Or.inl hn0)
  fun_prop

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, hA1, X1, h1⟩ ⟨A2, hA2, X2, h2⟩
  refine ⟨2 * (A1 + A2), by positivity, max (max X1 X2) 3, ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd kept D
  have hX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hE : 0 ≤ (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
    have hM0 : 0 ≤ Real.exp (-M) * M := by
      have : (0 : ℝ) ≤ M := by linarith
      positivity
    have hlogXp : 0 < Real.log X := Real.log_pos (by linarith)
    have hS0 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) :=
      div_nonneg zero_le_one (Real.rpow_nonneg hlogXp.le _)
    have hr0 : 0 ≤ (Real.log (Real.log h) / Real.log h) ^ 2 := sq_nonneg _
    linarith
  let keptOf : (ℕ → ℂ) → ℕ → ℂ := fun g n => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (g n) 0
  let DOf : (ℕ → ℂ) → ℝ → ℂ := fun g t =>
    ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, keptOf g n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
  let QOf : (ℕ → ℂ) → ℝ → ℂ := fun g t =>
    ∑ p ∈ (Finset.Icc ⌈Real.log h ^ (480 : ℕ)⌉₊ ⌊h⌋₊).filter Nat.Prime,
      g p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
  have hDc : ∀ g : ℕ → ℂ, Continuous fun t : ℝ => ‖DOf g t‖ ^ 2 := by
    intro g
    apply Continuous.pow
    apply Continuous.norm
    apply cont_poly
    intro n hn
    have hc : ⌈X⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
    have : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      rw [Nat.ceil_eq_zero] at h0
      linarith)
    omega
  have hQc : ∀ g : ℕ → ℂ, Continuous fun t : ℝ => ‖QOf g t‖ := by
    intro g
    apply Continuous.norm
    apply cont_poly
    intro p hp
    exact (Finset.mem_filter.mp hp).2.ne_zero
  have pos : ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) →
      (∀ n : ℕ, ‖g n‖ ≤ 1) →
      (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (g p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
      (∫ t in (1 : ℝ)..(X / h), ‖DOf g t‖ ^ 2) ≤ (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
    intro g hg1 hgm hgb hgd
    have l1 : (∫ t in Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖QOf g t‖ ≤ 1 / Real.log h},
        ‖DOf g t‖ ^ 2) ≤ A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) :=
      h1 X h hX1 hh hhX g hg1 hgm hgb M hM hgd
    have l2 : (∫ t in Set.Ioc 1 (X / h) \ {t : ℝ | ‖QOf g t‖ ≤ 1 / Real.log h},
        ‖DOf g t‖ ^ 2) ≤ A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) :=
      h2 X h hX2 hh hhX g hg1 hgm hgb M hM hgd
    have hring : (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) = A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) + A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
    rw [hring]
    by_cases hle : 1 ≤ X / h
    · rw [intervalIntegral.integral_of_le hle]
      have hmeas : MeasurableSet {t : ℝ | ‖QOf g t‖ ≤ 1 / Real.log h} :=
        (isClosed_le (hQc g) continuous_const).measurableSet
      have hint : IntegrableOn (fun t : ℝ => ‖DOf g t‖ ^ 2) (Set.Ioc 1 (X / h)) :=
        (hDc g).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← integral_inter_add_sdiff hmeas hint]
      linarith
    · rw [not_le] at hle
      rw [intervalIntegral.integral_symm]
      have h0 : 0 ≤ ∫ t in (X / h)..1, ‖DOf g t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hle.le (fun t _ => sq_nonneg _)
      have : 0 ≤ (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) :=
        mul_nonneg (by linarith) hE
      linarith
  let fc : ℕ → ℂ := fun n => (starRingEnd ℂ) (f n)
  have lpos : (∫ t in (1 : ℝ)..(X / h), ‖DOf f t‖ ^ 2) ≤ (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) :=
    pos f hf1 hmul hf hd
  have lneg0 : (∫ t in (1 : ℝ)..(X / h), ‖DOf fc t‖ ^ 2) ≤ (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
    apply pos fc
    · simp [fc, hf1]
    · intro m n
      simp [fc, hmul m n, map_mul]
    · intro n
      simpa [fc, Complex.norm_conj] using hf n
    · intro t ht
      have := hd (-t) (by rw [abs_neg]; exact ht)
      refine this.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun p _ => ?_)
      congr 1
      exact (re_conj_twist (f p) t p).symm
  have hD : ∀ t : ℝ, ‖DOf f (-t)‖ ^ 2 = ‖DOf fc t‖ ^ 2 := by
    intro t
    rw [← Complex.norm_conj (DOf f (-t))]
    congr 2
    simp only [DOf, map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, cpow_conj_neg n t]
    congr 1
    simp only [keptOf, fc]
    split_ifs <;> simp
  have hneg : (∫ t in (-(X / h))..(-1), ‖DOf f t‖ ^ 2) =
      ∫ t in (1 : ℝ)..(X / h), ‖DOf fc t‖ ^ 2 := by
    rw [← intervalIntegral.integral_comp_neg (fun t => ‖DOf f t‖ ^ 2)]
    simp only [hD]
  show (∫ t in (1 : ℝ)..(X / h), ‖DOf f t‖ ^ 2) + (∫ t in (-(X / h))..(-1), ‖DOf f t‖ ^ 2) ≤ _
  rw [hneg]
  have : 2 * (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) = (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) + (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
  rw [this]
  linarith

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
