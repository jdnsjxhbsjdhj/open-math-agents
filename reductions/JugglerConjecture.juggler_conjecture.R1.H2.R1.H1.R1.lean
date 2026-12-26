import OMAReductions.R_JugglerConjecture_juggler_conjecture_R1_H2_R1

/-!
# Even-start elimination via shift invariance and strong descent for Juggler bounded returns

Refines `OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1.H1` by proving unconditionally:
1. Bounded return (`∃ B, ∀ t, ∃ k ≥ t, jugglerStep^[k] n ≤ B`) is invariant under prepending a
   step (`BoundedReturn (jugglerStep n) → BoundedReturn n`).
2. Every even integer `n > 1` strictly descends under one Juggler step:
   `0 < jugglerStep n ∧ jugglerStep n < n`.
3. By strong induction, every even starting value `n > 1000` unconditionally reduces either to an
   odd starting value `m > 1000` (`H1`) or to the finite positive core `1 ≤ m ≤ 1000` (`H2`).
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1_H1_R1

open JugglerConjecture

private lemma jugglerStep_pos_and_lt_of_even {n : ℕ} (hn : 1 < n) (heven : Even n) :
    0 < jugglerStep n ∧ jugglerStep n < n := by
  have hstep : jugglerStep n = ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
    simp only [jugglerStep, if_pos heven]
  rw [hstep]
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : 0 < ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
    have hge1 : 1 ≤ ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊ :=
      (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow h1 (by norm_num))
    omega
  have hlt : ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊ < n := by
    refine (Nat.floor_lt (Real.rpow_nonneg hnn _)).mpr ?_
    have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hposr : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hnn _
    nlinarith
  exact ⟨hpos, hlt⟩

private lemma boundedReturn_of_step {n : ℕ}
    (h : ∃ B : ℕ, ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ jugglerStep^[k] (jugglerStep n) ≤ B) :
    ∃ B : ℕ, ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ jugglerStep^[k] n ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun t => ?_⟩
  obtain ⟨k, hk, hle⟩ := hB t
  refine ⟨k + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  exact hle

/-- Odd starting values above `1000` visit some bounded interval arbitrarily late. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → Odd n →
    ∃ B : ℕ, ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ jugglerStep^[k] n ≤ B

/-- Every positive integer in the finite core `1 ≤ n ≤ 1000` visits some bounded interval
arbitrarily late. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 →
    ∃ B : ℕ, ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ jugglerStep^[k] n ≤ B

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1.H1 := by
  intro hodd hcore n hn
  have hall : ∀ m : ℕ, 0 < m →
      ∃ B : ℕ, ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ jugglerStep^[k] m ≤ B := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm_pos
      by_cases hle : m ≤ 1000
      · exact hcore m hm_pos hle
      · have hgt : 1000 < m := by omega
        by_cases he : Even m
        · obtain ⟨hstep_pos, hstep_lt⟩ := jugglerStep_pos_and_lt_of_even (by omega) he
          exact boundedReturn_of_step (ih (jugglerStep m) hstep_lt hstep_pos)
        · exact hodd m hgt (Nat.not_even_iff_odd.mp he)
  exact hall n (by omega)

end OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1_H1_R1
