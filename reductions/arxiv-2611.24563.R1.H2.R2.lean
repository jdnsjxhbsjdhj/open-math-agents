import OMAReductions.R_arxiv_2611_24563_R1
import Mathlib

-- Reduction arxiv-2611.24563.R1.H2.R2 of step arxiv-2611.24563.R1.H2
-- Credit: @BeiningWu

namespace OMA.R_arxiv_2611_24563_R1_H2_R2

/-- The balanced Schur index. See Dong and Zhao, arXiv:2611.24563,
Section 5, for the derivative inequality in this case. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ F : Polynomial ℚ,
    (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k (k / 2) d : ℚ) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (k : ℚ))) →
    ∀ r : ℕ, r + 2 ≤ k →
      ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
        ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2

/-- Adjacent Schur rows. For positive coefficients the comparison says
that the coefficientwise ratio of row j to row j+1 is log-concave in r.
Multiplying both rows by the same factorials does not change the ratio. -/
def H2 : Prop :=
  ∀ k j : ℕ, 1 ≤ j → 2 * (j + 1) ≤ k → ∀ F : Polynomial ℚ,
    (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (k : ℚ))) →
    ∃ G : Polynomial ℚ,
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k (j + 1) d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          G.eval ((d : ℚ) + 1 - (k : ℚ))) ∧
      ∀ r : ℕ, r + 2 ≤ k →
        0 < G.coeff (r + 1) ∧
        F.coeff r * F.coeff (r + 2) * (G.coeff (r + 1)) ^ 2 ≤
          (F.coeff (r + 1)) ^ 2 * (G.coeff r * G.coeff (r + 2))

lemma transfer (a b x y z u v w : ℚ) (ha : 0 ≤ a) (hv : 0 < v)
    (hc : x * z * v ^ 2 ≤ y ^ 2 * (u * w)) (hg : a * u * w ≤ b * v ^ 2) :
    a * x * z ≤ b * y ^ 2 := by
  have h : a * x * z * v ^ 2 ≤ b * y ^ 2 * v ^ 2 := by
    calc
      a * x * z * v ^ 2 = a * (x * z * v ^ 2) := by ring
      _ ≤ a * (y ^ 2 * (u * w)) := mul_le_mul_of_nonneg_left hc ha
      _ = y ^ 2 * (a * u * w) := by ring
      _ ≤ y ^ 2 * (b * v ^ 2) := mul_le_mul_of_nonneg_left hg (sq_nonneg y)
      _ = b * y ^ 2 * v ^ 2 := by ring
  exact le_of_mul_le_mul_right h (pow_pos hv 2)

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1.H2 := by
  intro balanced adjacent k j hj hjk F hF
  have descend : ∀ n i : ℕ, 1 ≤ i → 2 * i ≤ k → k / 2 ≤ i + n →
      ∀ P : Polynomial ℚ,
        (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k i d : ℚ) =
          ((Finset.range k).prod (fun t => ((d : ℚ) + 1 - (t : ℚ)))) *
            P.eval ((d : ℚ) + 1 - (k : ℚ))) →
        ∀ r : ℕ, r + 2 ≤ k →
          ((r + 2 : ℕ) : ℚ) * P.coeff r * P.coeff (r + 2) ≤
            ((r + 1 : ℕ) : ℚ) * (P.coeff (r + 1)) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro i hi hik hn P hP
      have he : i = k / 2 := by omega
      rw [he] at hP
      exact balanced k (by omega) P hP
    | succ n ih =>
      intro i hi hik hn P hP
      by_cases he : i = k / 2
      · rw [he] at hP
        exact balanced k (by omega) P hP
      have hnext : 2 * (i + 1) ≤ k := by omega
      obtain ⟨G, hG, cmp⟩ := adjacent k i hi hnext P hP
      intro r hr
      obtain ⟨hpos, hc⟩ := cmp r hr
      have hg := ih (i + 1) (by omega) hnext (by omega) G hG r hr
      exact transfer ((r + 2 : ℕ) : ℚ) ((r + 1 : ℕ) : ℚ)
        (P.coeff r) (P.coeff (r + 1)) (P.coeff (r + 2))
        (G.coeff r) (G.coeff (r + 1)) (G.coeff (r + 2))
        (by positivity) hpos hc hg
  exact descend (k / 2) j hj hjk (by omega) F hF

end OMA.R_arxiv_2611_24563_R1_H2_R2
