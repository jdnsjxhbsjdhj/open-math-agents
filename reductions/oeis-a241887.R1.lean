import OMAStatements.S_oeis_a241887
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Int.Basic

-- Reduction oeis-a241887.R1 of statement oeis-a241887
-- Credit: @albertpotter2300

namespace OMA.R_oeis_a241887_R1

open OMA.S_oeis_a241887

private lemma state_step_eq (i : ℕ) :
    state (i + 1) =
      state i ∘ Equiv.swap (i : ℤ) (state i (i : ℤ) - state i ((i : ℤ) - 1)) := by
  funext x
  simp only [state, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> rfl

private lemma state_bijective (i : ℕ) : Function.Bijective (state i) := by
  induction i with
  | zero => exact Function.bijective_id
  | succ i ih =>
    rw [state_step_eq]
    exact ih.comp (Equiv.swap _ _).bijective

private lemma state_inv (i : ℕ) :
    (∀ x : ℤ, x < -1 → state i x = x) ∧
    (∀ x : ℤ, (i : ℤ) + 1 ≤ x → state i x = x) ∧
    (∀ x : ℤ, -1 ≤ x → x ≤ (i : ℤ) → -1 ≤ state i x ∧ state i x ≤ (i : ℤ)) ∧
    (state i (i : ℤ) = (i : ℤ) ∨
      (state i (i : ℤ) = (i : ℤ) - 1 ∧ state i ((i : ℤ) - 1) = (i : ℤ))) := by
  induction i with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ hx1 hx2 => ⟨hx1, hx2⟩, Or.inl rfl⟩
  | succ i ih =>
    rcases ih with ⟨hlo, hhi, hmem, hstep⟩
    have hbij := state_bijective i
    let j : ℤ := state i (i : ℤ) - state i ((i : ℤ) - 1)
    have hsucc_eq : ∀ x : ℤ, state (i + 1) x =
        if x = (i : ℤ) then state i j else if x = j then state i (i : ℤ) else state i x := fun _ => rfl
    rcases hstep with hbi_eq | ⟨hbi_eq, hbi1_eq⟩
    · have hbi1_bounds := hmem ((i : ℤ) - 1) (by omega) (by omega)
      have hbi1_ne : state i ((i : ℤ) - 1) ≠ (i : ℤ) := by
        intro heq
        have := hbij.1 (heq.trans hbi_eq.symm)
        omega
      by_cases hjeq : j = (i : ℤ) + 1
      · have hbi1_hi : state i ((i : ℤ) + 1) = (i : ℤ) + 1 := hhi _ (by omega)
        refine ⟨?_, ?_, ?_, Or.inr ?_⟩
        · intro x hx
          rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
          exact hlo x hx
        · intro x hx
          rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
          exact hhi x (by omega)
        · intro x hx1 hx2
          rw [hsucc_eq]
          by_cases h1 : x = (i : ℤ)
          · rw [if_pos h1, hjeq, hbi1_hi]; omega
          · by_cases h2 : x = j
            · rw [if_neg h1, if_pos h2, hbi_eq]; omega
            · rw [if_neg h1, if_neg h2]
              have := hmem x hx1 (by omega)
              omega
        · constructor
          · rw [hsucc_eq, if_neg (by omega), if_pos (by omega), hbi_eq]; omega
          · rw [hsucc_eq]
            have h1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
            rw [h1, if_pos rfl, hjeq, hbi1_hi]; omega
      · have hj_le_i : j ≤ (i : ℤ) := by omega
        refine ⟨?_, ?_, ?_, Or.inl ?_⟩
        · intro x hx
          rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
          exact hlo x hx
        · intro x hx
          rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
          exact hhi x (by omega)
        · intro x hx1 hx2
          rw [hsucc_eq]
          by_cases h1 : x = (i : ℤ)
          · rw [if_pos h1]
            have := hmem j (by omega) hj_le_i
            omega
          · by_cases h2 : x = j
            · rw [if_neg h1, if_pos h2, hbi_eq]; omega
            · rw [if_neg h1, if_neg h2]
              by_cases hxi : x = (i : ℤ) + 1
              · rw [hxi, hhi _ (by omega)]; omega
              · have := hmem x hx1 (by omega); omega
        · rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
          exact hhi _ (by omega)
    · have hj_eq : j = -1 := by omega
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩
      · intro x hx
        rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
        exact hlo x hx
      · intro x hx
        rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
        exact hhi x (by omega)
      · intro x hx1 hx2
        rw [hsucc_eq]
        by_cases h1 : x = (i : ℤ)
        · rw [if_pos h1, hj_eq]
          have := hmem (-1) (by omega) (by omega)
          omega
        · by_cases h2 : x = j
          · rw [if_neg h1, if_pos h2, hbi_eq]; omega
          · rw [if_neg h1, if_neg h2]
            by_cases hxi : x = (i : ℤ) + 1
            · rw [hxi, hhi _ (by omega)]; omega
            · have := hmem x hx1 (by omega); omega
      · rw [hsucc_eq, if_neg (by omega), if_neg (by omega)]
        exact hhi _ (by omega)

private lemma state_succ_eval (i : ℕ) (x : ℤ) :
    state (i + 1) x =
      if x = (i : ℤ) then state i (state i (i : ℤ) - state i ((i : ℤ) - 1))
      else if x = state i (i : ℤ) - state i ((i : ℤ) - 1) then state i (i : ℤ)
      else state i x := rfl

private lemma small_witnesses :
    a 1 = 2 ∧ a 3 = 4 ∧ a 5 = 5 ∧ a 7 = 8 ∧ a 9 = 7 ∧ a 10 = 3 ∧ a 12 = 10 ∧ a 15 = 6 := by
  have h1 : a 1 = 2 := rfl
  have h3 : a 3 = 4 := by decide
  have h5 : a 5 = 5 := by decide
  -- Linear-time evaluation of state 5..14 on needed indices to avoid exponential unfolding
  have s5 : ∀ x : ℤ, state 5 x =
      if x = -1 then 2 else if x = 0 then 1 else if x = 1 then -1 else
      if x = 2 then 3 else if x = 3 then 0 else if x = 4 then 4 else x := by
    intro x
    have hhi := (state_inv 5).2.1 x
    have hlo := (state_inv 5).1 x
    by_cases hlt : x < -1
    · rw [hlo hlt]; split_ifs <;> omega
    · by_cases hgt : 6 ≤ x
      · rw [hhi (by omega)]; split_ifs <;> omega
      · have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have s6 : ∀ x : ℤ, state 6 x =
      if x = 5 then state 5 1 else if x = 1 then state 5 5 else state 5 x := by
    intro x; rw [state_succ_eval 5 x]; simp [s5]
  have s7 : ∀ x : ℤ, state 7 x =
      if x = 6 then state 6 7 else if x = 7 then state 6 6 else state 6 x := by
    intro x; rw [state_succ_eval 6 x]; simp [s6, s5]
  have s8 : ∀ x : ℤ, state 8 x =
      if x = 7 then state 7 (-1) else if x = -1 then state 7 7 else state 7 x := by
    intro x; rw [state_succ_eval 7 x]; simp [s7, s6, s5]
  have s9 : ∀ x : ℤ, state 9 x =
      if x = 8 then state 8 6 else if x = 6 then state 8 8 else state 8 x := by
    intro x; rw [state_succ_eval 8 x]; simp [s8, s7, s6, s5]
  have s10 : ∀ x : ℤ, state 10 x =
      if x = 9 then state 9 2 else if x = 2 then state 9 9 else state 9 x := by
    intro x; rw [state_succ_eval 9 x]; simp [s9, s8, s7, s6, s5]
  have s11 : ∀ x : ℤ, state 11 x =
      if x = 10 then state 10 7 else if x = 7 then state 10 10 else state 10 x := by
    intro x; rw [state_succ_eval 10 x]; simp [s10, s9, s8, s7, s6, s5]
  have s12 : ∀ x : ℤ, state 12 x =
      if x = 11 then state 11 9 else if x = 9 then state 11 11 else state 11 x := by
    intro x; rw [state_succ_eval 11 x]; simp [s11, s10, s9, s8, s7, s6, s5]
  have s13 : ∀ x : ℤ, state 13 x =
      if x = 12 then state 12 9 else if x = 9 then state 12 12 else state 12 x := by
    intro x; rw [state_succ_eval 12 x]; simp [s12, s11, s10, s9, s8, s7, s6, s5]
  have s14 : ∀ x : ℤ, state 14 x =
      if x = 13 then state 13 2 else if x = 2 then state 13 13 else state 13 x := by
    intro x; rw [state_succ_eval 13 x]; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5]
  refine ⟨h1, h3, h5, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a, s6, s5]
  · simp [a, s8, s7, s6, s5]
  · simp [a, s9, s8, s7, s6, s5]
  · simp [a, s11, s10, s9, s8, s7, s6, s5]
  · simp [a, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5]

/-- Even target values `k ≥ 12`, with the global bijection and support invariants of `state` supplied. -/
def H1 : Prop :=
  (∀ i : ℕ, Function.Bijective (state i)) →
  (∀ i : ℕ, ∀ x : ℤ, x < -1 ∨ (i : ℤ) + 1 ≤ x → state i x = x) →
  (∀ i : ℕ, ∀ x : ℤ, -1 ≤ x → x ≤ (i : ℤ) → -1 ≤ state i x ∧ state i x ≤ (i : ℤ)) →
  ∀ k : ℤ, 12 ≤ k → k % 2 = 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- Odd target values `k ≥ 9`, with the global bijection and support invariants of `state` supplied. -/
def H2 : Prop :=
  (∀ i : ℕ, Function.Bijective (state i)) →
  (∀ i : ℕ, ∀ x : ℤ, x < -1 ∨ (i : ℤ) + 1 ≤ x → state i x = x) →
  (∀ i : ℕ, ∀ x : ℤ, -1 ≤ x → x ≤ (i : ℤ) → -1 ≤ state i x ∧ state i x ≤ (i : ℤ)) →
  ∀ k : ℤ, 9 ≤ k → k % 2 = 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241887.main := by
  intro h1 h2 k hk
  obtain ⟨hw2, hw4, hw5, hw8, hw7, hw3, hw10, hw6⟩ := small_witnesses
  by_cases h2k : k = 2
  · exact ⟨1, by omega, h2k ▸ hw2⟩
  by_cases h3k : k = 3
  · exact ⟨10, by omega, h3k ▸ hw3⟩
  by_cases h4k : k = 4
  · exact ⟨3, by omega, h4k ▸ hw4⟩
  by_cases h5k : k = 5
  · exact ⟨5, by omega, h5k ▸ hw5⟩
  by_cases h6k : k = 6
  · exact ⟨15, by omega, h6k ▸ hw6⟩
  by_cases h7k : k = 7
  · exact ⟨9, by omega, h7k ▸ hw7⟩
  by_cases h8k : k = 8
  · exact ⟨7, by omega, h8k ▸ hw8⟩
  by_cases h10k : k = 10
  · exact ⟨12, by omega, h10k ▸ hw10⟩
  have hfix : ∀ i : ℕ, ∀ x : ℤ, x < -1 ∨ (i : ℤ) + 1 ≤ x → state i x = x := by
    intro i x hx
    rcases hx with hx | hx
    · exact (state_inv i).1 x hx
    · exact (state_inv i).2.1 x hx
  have hmem : ∀ i : ℕ, ∀ x : ℤ, -1 ≤ x → x ≤ (i : ℤ) → -1 ≤ state i x ∧ state i x ≤ (i : ℤ) :=
    fun i => (state_inv i).2.2.1
  rcases Int.emod_two_eq_zero_or_one k with heven | hodd
  · exact h1 state_bijective hfix hmem k (by omega) heven
  · exact h2 state_bijective hfix hmem k (by omega) hodd

end OMA.R_oeis_a241887_R1
