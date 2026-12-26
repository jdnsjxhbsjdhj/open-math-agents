import OMAStatements.S_optimal_qutrit_projective_simulability
import Mathlib

/-!
Reduction of `optimal-qutrit-projective-simulability` by proving the visibility
bounds `1 / 6 < c < 5 / 6`, the trace normalization `∑ a, (E a).trace = 3`,
and the exact `N = 1` base case (`E 0 = 1`), then splitting `N ≥ 2` into three
outcome-count regimes:
* `H1`: binary qutrit POVMs (`N = 2`);
* `H2`: small POVMs (`3 ≤ N ≤ 9`, including the extremal Hesse SIC-POVM at `N = 9`);
* `H3`: many-outcome POVMs (`10 ≤ N`).
-/

namespace OMA.R_optimal_qutrit_projective_simulability_R1

open OMA.S_optimal_qutrit_projective_simulability
open Matrix
open scoped ComplexOrder

private lemma c_bounds : (1 / 6 : ℝ) < c ∧ c < 5 / 6 := by
  unfold c
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_lt : Real.cos (Real.pi / 9) < 1 := by
    have hne : Real.cos (Real.pi / 9) ≠ 1 := by
      intro heq
      have hsin : Real.sin (Real.pi / 9) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsq := Real.sin_sq_add_cos_sq (Real.pi / 9)
      rw [heq] at hsq
      nlinarith
    exact lt_of_le_of_ne (Real.cos_le_one _) hne
  constructor <;> linarith

private lemma sum_trace_eq_three {N : ℕ} (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ)
    (hsum : ∑ a, E a = 1) : ∑ a, (E a).trace = 3 := by
  calc ∑ a, (E a).trace = (∑ a, E a).trace := by rw [← Matrix.trace_sum]
    _ = (1 : Matrix (Fin 3) (Fin 3) ℂ).trace := by rw [hsum]
    _ = 3 := by simp [Matrix.trace_one]

private lemma base_one (E : Fin 1 → Matrix (Fin 3) (Fin 3) ℂ)
    (hsum : ∑ a, E a = 1) :
    ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin 1 → Fin L → Matrix (Fin 3) (Fin 3) ℂ),
      0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
      (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
      (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
      (∀ l, ∑ a, P a l = 1) ∧
      ∀ a, (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) • (((E a).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        ∑ l, (p l : ℂ) • P a l := by
  have hE0 : E 0 = 1 := by simpa using hsum
  refine ⟨1, fun _ => 1, fun _ _ => 1, by omega, fun _ => by norm_num, by simp, ?_, ?_, ?_, ?_⟩
  · intro _ _; simp
  · intro a b _ hab; exact absurd (Subsingleton.elim a b) hab
  · intro _; simp
  · intro a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    rw [hE0]
    have htr : ((1 : Matrix (Fin 3) (Fin 3) ℂ).trace / 3) = 1 := by
      simp [Matrix.trace_one]
    rw [htr, one_smul, ← add_smul]
    simp

/-- Binary qutrit POVMs (`N = 2`). -/
def H1 : Prop :=
  ∀ E : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ,
    (∀ a, (E a).PosSemidef) → ∑ a, E a = 1 →
    ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin 2 → Fin L → Matrix (Fin 3) (Fin 3) ℂ),
      0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
      (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
      (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
      (∀ l, ∑ a, P a l = 1) ∧
      ∀ a, (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) • (((E a).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        ∑ l, (p l : ℂ) • P a l

/-- Small qutrit POVMs (`3 ≤ N ≤ 9`, including the Hesse SIC-POVM at `N = 9`). -/
def H2 : Prop :=
  ∀ (N : ℕ), 3 ≤ N → N ≤ 9 → ∀ E : Fin N → Matrix (Fin 3) (Fin 3) ℂ,
    (∀ a, (E a).PosSemidef) → ∑ a, E a = 1 →
    ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin N → Fin L → Matrix (Fin 3) (Fin 3) ℂ),
      0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
      (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
      (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
      (∀ l, ∑ a, P a l = 1) ∧
      ∀ a, (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) • (((E a).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        ∑ l, (p l : ℂ) • P a l

/-- Many-outcome qutrit POVMs (`10 ≤ N`). -/
def H3 : Prop :=
  ∀ (N : ℕ), 10 ≤ N → ∀ E : Fin N → Matrix (Fin 3) (Fin 3) ℂ,
    (∀ a, (E a).PosSemidef) → ∑ a, E a = 1 →
    ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin N → Fin L → Matrix (Fin 3) (Fin 3) ℂ),
      0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
      (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
      (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
      (∀ l, ∑ a, P a l = 1) ∧
      ∀ a, (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) • (((E a).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        ∑ l, (p l : ℂ) • P a l

theorem main : H1 → H2 → H3 → type_of% @OMA.S_optimal_qutrit_projective_simulability.main := by
  intro h1 h2 h3 N hN E hE hsum
  have _ := c_bounds
  have _ := sum_trace_eq_three E hsum
  by_cases hN1 : N = 1
  · subst hN1; exact base_one E hsum
  · by_cases hN2 : N = 2
    · subst hN2; exact h1 E hE hsum
    · by_cases hN9 : N ≤ 9
      · exact h2 N (by omega) hN9 E hE hsum
      · exact h3 N (by omega) E hE hsum

end OMA.R_optimal_qutrit_projective_simulability_R1
