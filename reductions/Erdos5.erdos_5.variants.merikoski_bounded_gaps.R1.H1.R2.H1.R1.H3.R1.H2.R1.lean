import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the total Maynard-Tao sieve weight asymptotic
(`OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1_H3_R1.H2`)
into the two steps of Maynard, Lemma 5.1 (arXiv:1311.4600):

* `H1`: Diagonalization. Expand the square, count `n` in the residue classes by the
  Chinese Remainder Theorem, and diagonalize with `y_r = F (log r / log R)`. The total
  weight is `(N / W) * sum_{u in D} y_u ^ 2 / phi (prod u)` up to relative error `η`.
* `H2`: Smooth sum. The diagonal sum `sum_{u in D} y_u ^ 2 / phi (prod u)` is
  `(phi (W Z) / (W Z) * log R) ^ k * I` up to relative error `η`.

`main` multiplies the two relative errors with `τ = min (1/2) (η/3)`.
-/

open Filter Real Finset MeasureTheory
open ArithmeticFunction (moebius)
open Nat (Coprime ModEq)
open scoped Topology BigOperators Classical

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1_H3_R1_H2_R1

/-- Hypothesis 1: diagonalization of the total sieve weight. -/
def H1 : Prop :=
  ∀ (K' : ℕ) (θ : ℝ) (F : (Fin (9 * (K' + 1)) → ℝ) → ℝ),
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let I := ∫ t : Fin (9 * (K' + 1)) → ℝ, (F t) ^ 2 ∂Measure.pi fun _ => μ
  0 < θ → θ < 1 / 4 → ContDiff ℝ (⊤ : ℕ∞) F → (∀ t, 0 ≤ F t) →
  (∀ σ : Equiv.Perm _, ∀ t, F (t ∘ σ) = F t) → (∀ t, (∀ i, 0 ≤ t i) → 1 ≤ ∑ i, t i → F t = 0) →
  0 < I → ∀ c η : ℝ, 0 < c → 0 < η →
  ∃ ε_max : ℝ, 0 < ε_max ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_max → ∀ᶠ N : ℕ in atTop,
  ∀ Z : ℕ, (Z = 1 ∨ Z.Prime ∧ c * log (log (N : ℝ)) ≤ Z) →
  let W := ∏ p ∈ (Iic ⌊ε * log (N : ℝ)⌋₊).filter fun p => p.Prime ∧ p ≠ Z, p
  let R := ⌊(N : ℝ) ^ θ⌋₊
  let D := (Fintype.piFinset fun _ : Fin (9 * (K' + 1)) => Icc 1 R).filter fun d =>
    (∏ i, d i) ≤ R ∧ Squarefree (∏ i, d i) ∧ Coprime (∏ i, d i) (W * Z)
  let lam d := if d ∈ D then (moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
    ∑ r ∈ D.filter fun r => ∀ i, d i ∣ r i, F (fun i => log (r i) / log R) / (∏ i, r i).totient else 0
  ∀ h : Fin 9 × Fin (K' + 1) → ℕ, h.Injective → (∀ a, h a ≤ N) →
  (∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) →
  ∀ v₀ : ℕ, (∀ a, Coprime (v₀ + h a) W) →
  let w n := (∑ d ∈ D.filter fun d => ∀ i, d i ∣ n + h (finProdFinEquiv.symm i), lam d) ^ 2
  let S := (Ioc N (2 * N)).filter (ModEq W · v₀)
  let B := ((N : ℝ) / W) * ∑ u ∈ D, F (fun i => log (u i) / log R) ^ 2 / (∏ i, u i).totient
  |(∑ n ∈ S, w n) - B| ≤ η * B

/-- Hypothesis 2: asymptotic of the diagonal smooth sum. -/
def H2 : Prop :=
  ∀ (K' : ℕ) (θ : ℝ) (F : (Fin (9 * (K' + 1)) → ℝ) → ℝ),
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let I := ∫ t : Fin (9 * (K' + 1)) → ℝ, (F t) ^ 2 ∂Measure.pi fun _ => μ
  0 < θ → θ < 1 / 4 → ContDiff ℝ (⊤ : ℕ∞) F → (∀ t, 0 ≤ F t) →
  (∀ σ : Equiv.Perm _, ∀ t, F (t ∘ σ) = F t) → (∀ t, (∀ i, 0 ≤ t i) → 1 ≤ ∑ i, t i → F t = 0) →
  0 < I → ∀ c η : ℝ, 0 < c → 0 < η →
  ∃ ε_max : ℝ, 0 < ε_max ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_max → ∀ᶠ N : ℕ in atTop,
  ∀ Z : ℕ, (Z = 1 ∨ Z.Prime ∧ c * log (log (N : ℝ)) ≤ Z) →
  let W := ∏ p ∈ (Iic ⌊ε * log (N : ℝ)⌋₊).filter fun p => p.Prime ∧ p ≠ Z, p
  let R := ⌊(N : ℝ) ^ θ⌋₊
  let D := (Fintype.piFinset fun _ : Fin (9 * (K' + 1)) => Icc 1 R).filter fun d =>
    (∏ i, d i) ≤ R ∧ Squarefree (∏ i, d i) ∧ Coprime (∏ i, d i) (W * Z)
  let B := ((N : ℝ) / W) * ∑ u ∈ D, F (fun i => log (u i) / log R) ^ 2 / (∏ i, u i).totient
  let M1 := ((N : ℝ) / W) * ((((W * Z).totient : ℝ) / (W * Z : ℕ) * log R) ^ (9 * (K' + 1))) * I
  |B / M1 - 1| ≤ η

/-- Two relative errors combine to a relative error of at most `3 τ`. -/
lemma combine {a b c τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hA : |a - b| ≤ τ * b)
    (hB : |b / c - 1| ≤ τ) : |a / c - 1| ≤ 3 * τ := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [div_zero, zero_sub, abs_neg, abs_one] at hB
    linarith
  have hb : 0 ≤ b := by
    have h0 : τ * 0 ≤ τ * b := by rw [mul_zero]; exact (abs_nonneg _).trans hA
    exact le_of_mul_le_mul_left h0 hτ
  have hbc : |b / c| ≤ 1 + τ := by
    have h1 := abs_sub_abs_le_abs_sub (b / c) 1
    rw [abs_one] at h1
    linarith
  have h2 : |(a - b) / c| ≤ τ * |b / c| := by
    rw [abs_div, abs_div, abs_of_nonneg hb, ← mul_div_assoc]
    gcongr
  have h3 : a / c - 1 = (a - b) / c + (b / c - 1) := by
    field_simp
    ring
  rw [h3]
  have h4 := abs_add_le ((a - b) / c) (b / c - 1)
  have h5 : τ * |b / c| ≤ τ * (1 + τ) := mul_le_mul_of_nonneg_left hbc hτ.le
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1_H3_R1.H2 := by
  intro hA hB K' θ F μ I hθ0 hθ14 hF hFnn hFsym hFsupp hI c η hc hη
  have hτ : 0 < min (1 / 2 : ℝ) (η / 3) := lt_min (by norm_num) (by linarith)
  have hτ1 : min (1 / 2 : ℝ) (η / 3) < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hτη : 3 * min (1 / 2 : ℝ) (η / 3) ≤ η := by
    have := min_le_right (1 / 2 : ℝ) (η / 3)
    linarith
  obtain ⟨e1, he1, hA'⟩ := hA K' θ F hθ0 hθ14 hF hFnn hFsym hFsupp hI c _ hc hτ
  obtain ⟨e2, he2, hB'⟩ := hB K' θ F hθ0 hθ14 hF hFnn hFsym hFsupp hI c _ hc hτ
  refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
  intro ε hε hεle
  filter_upwards [hA' ε hε (hεle.trans (min_le_left _ _)),
    hB' ε hε (hεle.trans (min_le_right _ _))] with N hAN hBN
  intro Z hZ W R D lam h hinj hle hsm v₀ hv₀ w S M1
  have hA1 : |(∑ n ∈ S, w n) - ((N : ℝ) / W) *
      ∑ u ∈ D, F (fun i => log (u i) / log R) ^ 2 / (∏ i, u i).totient| ≤
      min (1 / 2 : ℝ) (η / 3) * (((N : ℝ) / W) *
      ∑ u ∈ D, F (fun i => log (u i) / log R) ^ 2 / (∏ i, u i).totient) :=
    hAN Z hZ h hinj hle hsm v₀ hv₀
  have hB1 : |(((N : ℝ) / W) *
      ∑ u ∈ D, F (fun i => log (u i) / log R) ^ 2 / (∏ i, u i).totient) / M1 - 1| ≤
      min (1 / 2 : ℝ) (η / 3) :=
    hBN Z hZ
  exact (combine hτ hτ1 hA1 hB1).trans hτη

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1_H3_R1_H2_R1
