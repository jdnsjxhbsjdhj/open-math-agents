import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3
import Mathlib

/-!
# Classification of solutions to `(u + v - 1)^2 = (r + 4) * u * v`

Proof of `OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.H1` via Vieta jumping.
Given `2 ≤ u ≤ v` satisfying `(u + v - 1)^2 = (r + 4) * u * v`, the complementary root
`w = (r + 2) * u + 2 - v` satisfies `w * v = (u - 1)^2`, hence `1 ≤ w < u` and
`(w + u - 1)^2 = (r + 4) * w * u`. When `w = 1`, we get the base solution `(r + 4, (r + 3)^2)`
(`i = 0`); when `w ≥ 2`, strong induction on `u` gives index `i` for `(w, u)` and `i + 1`
recovers `(u, v)`.
-/

namespace Arxiv160103081H1

private def row (r : ℕ) : ℕ → ℕ × ℕ := fun i =>
  Nat.rec (motive := fun _ => ℕ × ℕ) (r + 4, r ^ 2 + 5 * r + 5)
    (fun _ p => (p.1 + p.2, p.2 + r * (p.1 + p.2) + 2)) i

private lemma row_zero (r : ℕ) : row r 0 = (r + 4, r ^ 2 + 5 * r + 5) := rfl

private lemma row_succ (r i : ℕ) :
    row r (i + 1) = ((row r i).1 + (row r i).2,
      (row r i).2 + r * ((row r i).1 + (row r i).2) + 2) := rfl

private lemma vieta_classify (r : ℕ) :
    ∀ u : ℕ, ∀ v : ℕ, 2 ≤ u → u ≤ v →
      ((u : ℤ) + v - 1) ^ 2 = (r + 4 : ℤ) * u * v →
      ∃ i : ℕ, u = (row r i).1 ∧ v = (row r i).1 + (row r i).2 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v hu huv heq
    set wZ : ℤ := ((r : ℤ) + 2) * u + 2 - v
    have hmulZ : wZ * (v : ℤ) = ((u : ℤ) - 1) ^ 2 := by
      dsimp only [wZ]
      nlinarith only [heq]
    have hvpos : (0 : ℤ) < v := by omega
    have hu1pos : (0 : ℤ) < ((u : ℤ) - 1) ^ 2 := by nlinarith only [hu]
    have hwpos : 0 < wZ := by nlinarith only [hmulZ, hvpos, hu1pos]
    have hwlt : wZ < u := by
      have h1 : ((u : ℤ) - 1) ^ 2 < (u : ℤ) * v := by nlinarith only [hu, huv]
      nlinarith only [hmulZ, hvpos, h1]
    set w : ℕ := wZ.toNat
    have hw_cast : (w : ℤ) = wZ := Int.toNat_of_nonneg (le_of_lt hwpos)
    have hw_ge1 : 1 ≤ w := by omega
    have hw_ltu : w < u := by omega
    have hweq : ((w : ℤ) + u - 1) ^ 2 = (r + 4 : ℤ) * w * u := by
      rw [hw_cast]
      have hsub : wZ * (v : ℤ) = ((u : ℤ) - 1) ^ 2 := hmulZ
      have hv_eq : (v : ℤ) = ((r : ℤ) + 2) * u + 2 - wZ := by dsimp only [wZ]; ring
      rw [hv_eq] at hsub
      nlinarith only [hsub]
    by_cases hw1 : w = 1
    · refine ⟨0, ?_, ?_⟩
      · have heq1 : ((1 : ℤ) + u - 1) ^ 2 = (r + 4 : ℤ) * 1 * u := by
          simpa [hw1] using hweq
        have huZ : (u : ℤ) = r + 4 := by
          have hu0 : (u : ℤ) ≠ 0 := by omega
          nlinarith only [heq1, hu]
        rw [row_zero]
        omega
      · have heq1 : ((1 : ℤ) + u - 1) ^ 2 = (r + 4 : ℤ) * 1 * u := by
          simpa [hw1] using hweq
        have huZ : (u : ℤ) = r + 4 := by nlinarith only [heq1, hu]
        have hvZ : (v : ℤ) = ((r : ℤ) + 2) * u + 2 - 1 := by
          have : wZ = 1 := by rw [← hw_cast, hw1]; rfl
          dsimp only [wZ] at this
          omega
        rw [row_zero]
        have hv_calc : (v : ℤ) = (r + 4 : ℤ) + (r ^ 2 + 5 * r + 5) := by
          rw [huZ] at hvZ
          linarith only [hvZ]
        zify
        exact hv_calc
    · have hw_ge2 : 2 ≤ w := by omega
      obtain ⟨i, hwu, huv'⟩ := ih w hw_ltu u hw_ge2 (le_of_lt hw_ltu) hweq
      refine ⟨i + 1, ?_, ?_⟩
      · rw [row_succ]
        exact huv'
      · rw [row_succ]
        have hvZ : (v : ℤ) = ((r : ℤ) + 2) * u + 2 - w := by
          rw [hw_cast]
          dsimp only [wZ]
          ring
        zify
        have h1 : ((row r i).1 : ℤ) = w := by exact_mod_cast hwu.symm
        have h2 : ((row r i).1 : ℤ) + (row r i).2 = u := by exact_mod_cast huv'.symm
        nlinarith only [hvZ, h1, h2]

end Arxiv160103081H1

theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.H1 := by
  intro r u v hu huv heq
  exact Arxiv160103081H1.vieta_classify r u v hu huv heq
