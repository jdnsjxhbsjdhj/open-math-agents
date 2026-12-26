import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Change of twist by Abel summation, as in the proof of Lemma A.7 in Matomäki, Radziwiłł,
and Tao, An averaged form of Chowla's conjecture, arXiv:1503.05121v3, Appendix A.
Write `b n = a n * n ^ (-i c)` and `w n = n ^ (i (c - t))`. Then the sum with twist `t` is
the sum of `b n * w n`. Put `β = S m / m` and `E n = S n - n β`. Summation by parts gives
`S t m - V * S c m = β * (∑ w n - m V) - ∑ E n * (w (n + 1) - w n)`.
The first part is the power sum estimate H2. Since `|w (n + 1) - w n| ≤ |c - t| / n`, the
second part is at most `|c - t|` times the averaged Lipschitz sum of H1.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

noncomputable section

private theorem icc_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    (∑ n ∈ Icc 1 k, g n) = ∑ n ∈ range k, g (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private theorem abel_range (E w : ℕ → ℂ) (hE : E 0 = 0) (k : ℕ) :
    (∑ n ∈ range k, (E (n + 1) - E n) * w (n + 1)) =
      E k * w k - ∑ n ∈ range k, E n * (w (n + 1) - w n) := by
  induction k with
  | zero => simp [hE]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private theorem step_bound (δ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖Complex.exp ((δ * Real.log ((n + 1 : ℕ) : ℝ) : ℝ) * Complex.I) -
      Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)‖ ≤ |δ| / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := δ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) with hx
  have hsplit : Complex.exp ((δ * Real.log ((n + 1 : ℕ) : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) * Complex.exp (Complex.I * x) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hx]
    push_cast
    ring
  rw [hsplit, show Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) *
      Complex.exp (Complex.I * x) - Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) * (Complex.exp (Complex.I * x) - 1) by ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    rw [sub_nonneg]
    apply Real.log_le_log hnr
    push_cast
    linarith
  have hlog1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hnr.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    push_cast
    field_simp
    linarith
  rw [Real.norm_eq_abs, hx, abs_mul, abs_of_nonneg hlog0]
  calc
    _ ≤ |δ| * (1 / n) := mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _)
    _ = _ := by ring

private theorem glue (b : ℕ → ℂ) (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ 1) (δ : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (A Bw : ℝ)
    (hE : (∑ n ∈ Icc 1 m, ‖(∑ k ∈ Icc 1 n, b k) - (n : ℂ) * ((∑ k ∈ Icc 1 m, b k) / (m : ℂ))‖ /
      (n : ℝ)) ≤ A)
    (hW : ‖(∑ n ∈ Icc 1 m, Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) -
        (m : ℂ) * (Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) /
          (1 + (δ : ℂ) * Complex.I))‖ ≤ Bw) :
    ‖(∑ n ∈ Icc 1 m, b n * Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) -
      (Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) / (1 + (δ : ℂ) * Complex.I)) *
        (∑ k ∈ Icc 1 m, b k)‖ ≤ Bw + |δ| * A := by
  set Bs : ℕ → ℂ := fun k => ∑ n ∈ Icc 1 k, b n with hBs
  set w : ℕ → ℂ := fun n => Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) with hw
  set V : ℂ := Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) / (1 + (δ : ℂ) * Complex.I)
    with hV
  set β : ℂ := Bs m / (m : ℂ) with hβ
  set E : ℕ → ℂ := fun k => Bs k - (k : ℂ) * β with hEdef
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hE0 : E 0 = 0 := by simp [hEdef, hBs]
  have hEm : E m = 0 := by
    simp only [hEdef, hβ]
    field_simp
    ring
  have hBsucc (n : ℕ) : Bs (n + 1) = Bs n + b (n + 1) := by
    simp only [hBs]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hbE (n : ℕ) : b (n + 1) = (E (n + 1) - E n) + β := by
    simp only [hEdef]
    rw [hBsucc n]
    push_cast
    ring
  have hβnorm : ‖β‖ ≤ 1 := by
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hsum : ‖Bs m‖ ≤ m := by
      simp only [hBs]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun n hn => hb n (Finset.mem_Icc.mp hn).1).trans ?_
      simp
    simp only [hβ, norm_div, Complex.norm_natCast]
    rw [div_le_one hmr]
    exact hsum
  have hident : (∑ n ∈ Icc 1 m, b n * w n) - V * Bs m =
      β * ((∑ n ∈ Icc 1 m, w n) - (m : ℂ) * V) -
        ∑ n ∈ range m, E n * (w (n + 1) - w n) := by
    have h1 : (∑ n ∈ Icc 1 m, b n * w n) = ∑ n ∈ range m, b (n + 1) * w (n + 1) :=
      icc_range (fun n => b n * w n) m
    have h2 : (∑ n ∈ Icc 1 m, w n) = ∑ n ∈ range m, w (n + 1) := icc_range w m
    have h3 : (∑ n ∈ range m, b (n + 1) * w (n + 1)) =
        β * (∑ n ∈ range m, w (n + 1)) +
          ∑ n ∈ range m, (E (n + 1) - E n) * w (n + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hbE n]
      ring
    have hBm : Bs m = (m : ℂ) * β := by
      simp only [hβ]
      field_simp
    rw [h1, h3, abel_range E w hE0 m, hEm, h2, hBm]
    ring
  have hsumE : ‖∑ n ∈ range m, E n * (w (n + 1) - w n)‖ ≤ |δ| * A := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (n : ℕ) : ‖E n * (w (n + 1) - w n)‖ ≤ |δ| * (‖E n‖ / (n : ℝ)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hE0]
      · rw [norm_mul]
        have hs : ‖w (n + 1) - w n‖ ≤ |δ| / n := by
          simpa only [hw] using step_bound δ n hn
        calc
          _ ≤ ‖E n‖ * (|δ| / n) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
          _ = _ := by ring
    refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : (∑ n ∈ range m, ‖E n‖ / (n : ℝ)) ≤ ∑ n ∈ range (m + 1), ‖E n‖ / (n : ℝ) := by
      rw [Finset.sum_range_succ]
      have : 0 ≤ ‖E m‖ / (m : ℝ) := by positivity
      linarith
    refine hle.trans ?_
    rw [Finset.sum_range_succ', hE0, norm_zero, zero_div, add_zero]
    have hconv := icc_range (fun n => ‖E n‖ / (n : ℝ)) m
    rw [← hconv]
    simpa only [hEdef, hβ, hBs, Nat.cast_add, Nat.cast_one] using hE
  change ‖(∑ n ∈ Icc 1 m, b n * w n) - V * Bs m‖ ≤ Bw + |δ| * A
  rw [hident]
  refine (norm_sub_le _ _).trans ?_
  have hfirst : ‖β * ((∑ n ∈ Icc 1 m, w n) - (m : ℂ) * V)‖ ≤ Bw := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖(∑ n ∈ Icc 1 m, w n) - (m : ℂ) * V‖ :=
        mul_le_mul_of_nonneg_right hβnorm (norm_nonneg _)
      _ ≤ Bw := by rw [one_mul]; exact hW
  linarith

/-- Averaged Lipschitz estimate for the sifted sums at the minimizing twist:
the normalized sums `S n / n` of the first `n` terms stay close to `S m / m` on average over `n ≤ m`.
This is the sifted form of the Lipschitz bound of Granville and Soundararajan used in
Matomäki, Radziwiłł, and Tao, arXiv:1503.05121v3, Appendix A. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ c : ℝ, c ∈ Set.Icc (-X) X → IsMinOn d (Set.Icc (-X) X) c →
    let r := Real.log X ^ (1 / 16 : ℝ)
    let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
      Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
    let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a (n : ℕ) := @ite ℂ
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    let S (m : ℕ) :=
      ∑ n ∈ Icc 1 m, a n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))
    1 ≤ d c → d c < Real.log (Real.log X) / 8 →
      ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
        (∑ n ∈ Icc 1 m, ‖S n - (n : ℂ) * (S m / (m : ℂ))‖ / (n : ℝ)) ≤
          C * (m : ℝ) * r⁻¹ ^ 2

/-- The power sum `∑ n ^ (i δ)` over `n ≤ m` against its integral `m ^ (1 + i δ) / (1 + i δ)`,
for twists `|δ| ≤ (log X) ^ (1/16)` and `m` of size `X`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ δ : ℝ, |δ| ≤ Real.log X ^ (1 / 16 : ℝ) →
    ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ‖(∑ n ∈ Icc 1 m, Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) -
        (m : ℂ) * (Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) /
          (1 + (δ : ℂ) * Complex.I))‖ ≤ C * (m : ℝ) * (Real.log X ^ (1 / 16 : ℝ))⁻¹

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C₁, hC₁, X₁, h₁⟩ ⟨C₂, hC₂, X₂, h₂⟩
  refine ⟨C₁ + C₂, by positivity, max X₁ (max X₂ 3), ?_⟩
  intro X h hX hh hhX hbig f hf1 hmul hf d c hc hmin r P Q a S hd1 hd2 t ht htc m hm1 hm2
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : X₂ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hr : 0 < r := Real.rpow_pos_of_pos hlogX _
  have hm : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  let b : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))
  have hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ 1 := by
    intro n hn
    have hnpos : 0 < n := hn
    have ha : ‖a n‖ ≤ 1 := by
      simp only [a]
      split_ifs
      · exact hf n
      · simp
    simp only [b, norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Real.rpow_zero]
    simpa using ha
  have k1 : (∑ n ∈ Icc 1 m, ‖(∑ k ∈ Icc 1 n, b k) - (n : ℂ) * ((∑ k ∈ Icc 1 m, b k) / (m : ℂ))‖ /
      (n : ℝ)) ≤ C₁ * (m : ℝ) * r⁻¹ ^ 2 :=
    h₁ X h hX1 hh hhX hbig f hf1 hmul hf c hc hmin hd1 hd2 m hm1 hm2
  have hδ : |c - t| ≤ Real.log X ^ (1 / 16 : ℝ) := by rw [abs_sub_comm]; exact htc
  have k2 := h₂ X hX2 (c - t) hδ m hm1 hm2
  have hg := glue b hb (c - t) m hm _ _ k1 k2
  have hSt : S t m = ∑ n ∈ Icc 1 m, b n *
      Complex.exp (((c - t) * Real.log (n : ℝ) : ℝ) * Complex.I) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (show n ≠ 0 by omega)
    simp only [b]
    rw [mul_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_add]
    congr 1
    rw [← Complex.natCast_log]
    push_cast
    ring
  have hSc : S c m = ∑ k ∈ Icc 1 m, b k := rfl
  rw [hSt, hSc]
  refine hg.trans ?_
  have hfin : |c - t| * (C₁ * (m : ℝ) * r⁻¹ ^ 2) ≤ C₁ * (m : ℝ) * r⁻¹ := by
    have hmr : (0 : ℝ) ≤ C₁ * m := by positivity
    have hct : |c - t| * r⁻¹ ^ 2 ≤ r⁻¹ := by
      calc
        _ ≤ r * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hδ (by positivity)
        _ = r⁻¹ := by field_simp
    calc
      _ = (C₁ * m) * (|c - t| * r⁻¹ ^ 2) := by ring
      _ ≤ (C₁ * m) * r⁻¹ := mul_le_mul_of_nonneg_left hct hmr
      _ = _ := by ring
  change C₂ * (m : ℝ) * r⁻¹ + |c - t| * (C₁ * (m : ℝ) * r⁻¹ ^ 2) ≤ (C₁ + C₂) * (m : ℝ) * r⁻¹
  nlinarith only [hfin]

end

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
