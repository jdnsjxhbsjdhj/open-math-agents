import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Binary cube-free words of each length: prefixes of the Thue-Morse word. The lemmas on the
Thue-Morse word are from the proof of
`BoundedBurnsideProblem.bounded_burnside_problem.R1.H1.R1.H1` in this repository.
-/

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2

/-- The Thue–Morse word. -/
def tm (n : ℕ) : Bool :=
  if h : n = 0 then false else if n % 2 = 0 then tm (n / 2) else !tm (n / 2)
termination_by n
decreasing_by all_goals omega

theorem tm_even (j : ℕ) : tm (2 * j) = tm j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · rw [tm, dif_neg (by omega), if_pos (by omega)]
    congr 1
    omega

theorem tm_odd (j : ℕ) : tm (2 * j + 1) = !tm j := by
  rw [tm, dif_neg (by omega), if_neg (by omega)]
  congr 2
  omega

/-- Consecutive positions `2 j` and `2 j + 1` carry different letters. -/
theorem tm_pair (m : ℕ) (hm : m % 2 = 0) : tm m ≠ tm (m + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
  rw [tm_even, tm_odd]
  cases tm j <;> simp

/-- A cube of period `p` starting at position `i`. -/
def Cube (i p : ℕ) : Prop := ∀ k < 2 * p, tm (i + k) = tm (i + k + p)

theorem bool_trans {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem no_cube : ∀ p : ℕ, 0 < p → ∀ i : ℕ, ¬ Cube i p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp i hc
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
    · -- even period: halve
      have hq0 : 0 < q := by omega
      apply ih q (by omega) hq0 ((i + 1) / 2)
      intro k hk
      rcases Nat.even_or_odd i with ⟨a, ha⟩ | ⟨a, ha⟩
      · have h1 := hc (2 * k) (by omega)
        have e1 : i + 2 * k = 2 * ((i + 1) / 2 + k) := by omega
        have e2 : i + 2 * k + p = 2 * ((i + 1) / 2 + k + q) := by omega
        rw [e2, e1, tm_even, tm_even] at h1
        exact h1
      · have h1 := hc (2 * k + 1) (by omega)
        have e1 : i + (2 * k + 1) = 2 * ((i + 1) / 2 + k) := by omega
        have e2 : i + (2 * k + 1) + p = 2 * ((i + 1) / 2 + k + q) := by omega
        rw [e2, e1, tm_even, tm_even] at h1
        exact h1
    · rcases Nat.eq_zero_or_pos q with rfl | hq1
      · -- period 1
        have h0 := hc 0 (by omega)
        have h1 := hc 1 (by omega)
        rcases Nat.even_or_odd i with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact tm_pair i (by omega) (by simpa [hq] using h0)
        · exact tm_pair (i + 1) (by omega) (by simpa [hq, add_assoc] using h1)
      · -- odd period at least 3: alternation, then a cube of period 2
        have halt : ∀ m, i + p ≤ m → m + 2 ≤ i + 3 * p → tm m ≠ tm (m + 1) := by
          intro m hm1 hm2
          rcases Nat.even_or_odd m with ⟨c, hc'⟩ | ⟨c, hc'⟩
          · exact tm_pair m (by omega)
          · have hA := hc (m - p - i) (by omega)
            have hB := hc (m - p - i + 1) (by omega)
            have e1 : i + (m - p - i) = m - p := by omega
            have e2 : i + (m - p - i) + p = m := by omega
            have e3 : i + (m - p - i + 1) = m - p + 1 := by omega
            have e4 : i + (m - p - i + 1) + p = m + 1 := by omega
            rw [e2, e1] at hA
            rw [e4, e3] at hB
            rw [← hA, ← hB]
            exact tm_pair (m - p) (by omega)
        apply ih 2 (by omega) (by norm_num) (i + p)
        intro k hk
        have h1 := halt (i + p + k) (by omega) (by omega)
        have h2 := halt (i + p + k + 1) (by omega) (by omega)
        exact bool_trans h1 h2

/-- The letter `t j` as an element of `Fin 2`. -/
def letter (b : Bool) : Fin 2 := if b then 1 else 0

theorem letter_inj {a b : Bool} (h : letter a = letter b) : a = b := by
  cases a <;> cases b <;> simp_all [letter]

/-- The Thue–Morse prefix of length `n`. -/
def word (n : ℕ) : List (Fin 2) := (List.range n).map (fun j => letter (tm j))

theorem word_get (n j : ℕ) (hj : j < n) : (word n)[j]? = some (letter (tm j)) := by
  simp [word, hj]

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2

open OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro m
  refine ⟨word m, by simp [word], fun i b hb hib => ?_⟩
  by_contra hall
  push Not at hall
  apply no_cube b hb i
  intro k hk
  have h1 := hall k hk
  rw [word_get m _ (by omega), word_get m _ (by omega)] at h1
  exact letter_inj (Option.some_injective _ h1)
