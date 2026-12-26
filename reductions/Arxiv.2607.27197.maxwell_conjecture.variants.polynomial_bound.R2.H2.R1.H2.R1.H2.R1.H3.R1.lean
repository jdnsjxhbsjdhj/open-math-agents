import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Decompose the local ill-conditioned site-free ball bound into three steps:
1. Exact affine and charge normalization to the unit ball B(0, 1) with all
   charges strictly outside the closed unit ball and unit field-magnitude
   normalization at the origin, preserving nondegeneracy and ill-conditioning.
2. Strictly interior localization inside the normalized unit ball: a single
   site-free ball with clearance factor 2 captures a 1 / (K * n^p) fraction
   of the equilibria.
3. Strictly interior half-ball polynomial bound: for n >= 2 charges strictly
   outside the closed unit ball with unit origin normalization, the number of
   ill-conditioned nondegenerate equilibria in B(0, 1/2) is polynomially
   bounded in n.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H3_R1

open Arxiv.«2607.27197»

private lemma not_good_mono {n L M : ℕ} (hLM : L ≤ M)
    (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3))
    (h : ¬ (∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
      (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤
        (2 : ℝ) ^ M * dist x (a j) *
          ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖)) :
    ¬ (∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
      (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤
        (2 : ℝ) ^ L * dist x (a j) *
          ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖) := by
  intro hL
  apply h
  intro v j
  exact (hL v j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hLM)
      dist_nonneg) (norm_nonneg _))

/-- Exact affine and charge normalization: translating c to 0, scaling lengths
by R⁻¹ (for 0 < r ≤ R < min_j dist c (a j)), and rescaling charges to unit
field-magnitude sum at 0 maps T ∩ B(c, r) bijectively into B(0, r / R) while
preserving injectivity, nonzero charges, nondegenerate equilibria, and any
pointwise ill-conditioning threshold L. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
      (T : Finset (EuclideanSpace ℝ (Fin 3))) (L : ℕ),
      Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      (∀ x ∈ T, ¬ (∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤
          (2 : ℝ) ^ L * dist x (a j) *
            ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖)) →
      ∀ (c : EuclideanSpace ℝ (Fin 3)) (r R : ℝ), c ∈ T → 0 < r → r ≤ R →
        (∀ j, R < dist c (a j)) →
        ∃ (q' : Fin n → ℝ) (a' : Fin n → EuclideanSpace ℝ (Fin 3))
          (T' : Finset (EuclideanSpace ℝ (Fin 3))),
          Function.Injective a' ∧ (∀ j, q' j ≠ 0) ∧
          (∀ j, 1 < ‖a' j‖) ∧
          (∑ i, |q' i| / ‖a' i‖ ^ 2) = 1 ∧
          (0 : EuclideanSpace ℝ (Fin 3)) ∈ T' ∧
          (∀ x ∈ T', ‖x‖ < r / R) ∧
          (∀ x ∈ T', x ∈ nondegenerateEquilibria q' a') ∧
          (∀ x ∈ T', ¬ (∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
            (∑ i, |q' i| / dist x (a' i) ^ 2) * ‖v‖ ≤
              (2 : ℝ) ^ L * dist x (a' j) *
                ‖fderiv ℝ (fun y => ∑ i, q' i • ((‖y - a' i‖ ^ 3)⁻¹ • (y - a' i))) x v‖)) ∧
          ((T : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball c r).encard = (T'.card : ℕ∞)

/-- Strictly interior localization: inside the normalized unit ball with all
charges outside the closed unit ball, a site-free ball with clearance factor 2
captures at least a 1 / (K * n^p) fraction of any finite set of nondegenerate
equilibria. -/
def H2 : Prop :=
  ∃ K p : ℕ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
      (T : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ j, 1 < ‖a j‖) →
      (∑ i, |q i| / ‖a i‖ ^ 2) = 1 →
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ T →
      (∀ x ∈ T, ‖x‖ < 1) →
      (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), c ∈ T ∧ 0 < r ∧
        (∀ j, 2 * r < dist c (a j)) ∧
        (T.card : ℕ∞) ≤
          (((K * n ^ p : ℕ) : ℕ∞) *
            ((T : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball c r).encard)

/-- Strictly interior half-ball polynomial bound: for n >= 2 charges strictly
outside the closed unit ball with unit origin normalization, the number of
ill-conditioned nondegenerate equilibria inside B(0, 1/2) is at most C * n^d. -/
def H3 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 2 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
      (T : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ j, 1 < ‖a j‖) →
      (∑ i, |q i| / ‖a i‖ ^ 2) = 1 →
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ T →
      (∀ x ∈ T, ‖x‖ < (1 : ℝ) / 2) →
      (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      (∀ x ∈ T, ¬ (∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤
          (2 : ℝ) ^ (C * n ^ d) * dist x (a j) *
            ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖)) →
      T.card ≤ C * n ^ d

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1.H3 := by
  rintro hNorm ⟨K, p, hKpos, hLoc⟩ ⟨C₂, d₂, hInt⟩
  refine ⟨K * C₂, p + d₂, ?_⟩
  intro n hn2 q a T ha hq hTnd _hint hTbad c r hcT hr hclear
  have hn1 : 1 ≤ n := by omega
  have hLle : C₂ * n ^ d₂ ≤ (K * C₂) * n ^ (p + d₂) := by
    have hK1 : C₂ ≤ K * C₂ := Nat.le_mul_of_pos_left C₂ hKpos
    have hpow : n ^ d₂ ≤ n ^ (p + d₂) := Nat.pow_le_pow_right hn1 (Nat.le_add_left d₂ p)
    exact Nat.mul_le_mul hK1 hpow
  have hTbad2 : ∀ x ∈ T, ¬ (∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
      (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤
        (2 : ℝ) ^ (C₂ * n ^ d₂) * dist x (a j) *
          ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖) :=
    fun x hx => not_good_mono hLle q a x (hTbad x hx)
  obtain ⟨q₁, a₁, T₁, ha₁, hq₁, ha₁gt, hq₁norm, h0₁, hT₁ball, hT₁nd, hT₁bad, hcard₁⟩ :=
    hNorm n hn2 q a T (C₂ * n ^ d₂) ha hq hTnd hTbad2 c r r hcT hr le_rfl hclear
  have hT₁unit : ∀ x ∈ T₁, ‖x‖ < 1 := by
    intro x hx
    simpa [div_self hr.ne'] using hT₁ball x hx
  obtain ⟨c', r', hc'T₁, hr', hclear', hcov'⟩ :=
    hLoc n hn2 q₁ a₁ T₁ ha₁ hq₁ ha₁gt hq₁norm h0₁ hT₁unit hT₁nd
  obtain ⟨q₂, a₂, T₂, ha₂, hq₂, ha₂gt, hq₂norm, h0₂, hT₂ball, hT₂nd, hT₂bad, hcard₂⟩ :=
    hNorm n hn2 q₁ a₁ T₁ (C₂ * n ^ d₂) ha₁ hq₁ hT₁nd hT₁bad c' r' (2 * r')
      hc'T₁ hr' (by linarith) hclear'
  have hT₂half : ∀ x ∈ T₂, ‖x‖ < (1 : ℝ) / 2 := by
    intro x hx
    have hdiv : r' / (2 * r') = (1 : ℝ) / 2 := by
      have hr'ne : r' ≠ 0 := hr'.ne'
      field_simp
    simpa [hdiv] using hT₂ball x hx
  have hbound₂ : T₂.card ≤ C₂ * n ^ d₂ :=
    hInt n hn2 q₂ a₂ T₂ ha₂ hq₂ ha₂gt hq₂norm h0₂ hT₂half hT₂nd hT₂bad
  calc
    ((T : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball c r).encard
      = (T₁.card : ℕ∞) := hcard₁
    _ ≤ (((K * n ^ p : ℕ) : ℕ∞) *
          ((T₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball c' r').encard) := hcov'
    _ = (((K * n ^ p : ℕ) : ℕ∞) * (T₂.card : ℕ∞)) := by rw [hcard₂]
    _ ≤ (((K * n ^ p : ℕ) : ℕ∞) * ((C₂ * n ^ d₂ : ℕ) : ℕ∞)) := by gcongr
    _ = (((K * n ^ p) * (C₂ * n ^ d₂) : ℕ) : ℕ∞) := by norm_cast
    _ = ((K * C₂ * n ^ (p + d₂) : ℕ) : ℕ∞) := by
        congr 1
        rw [pow_add]
        ring

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H3_R1
