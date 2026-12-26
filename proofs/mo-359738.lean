import OMAStatements.S_mo_359738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ htors
    refine ⟨fun h _ _ a _ => h a, fun h a => ?_⟩
    have key : ∀ n : ℕ, 1 ≤ n → ∀ a : A, n • a = 0 → a = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn a ha
        by_cases h1 : n = 1
        · subst h1
          simpa using ha
        · have hp := Nat.minFac_prime h1
          obtain ⟨m, hm⟩ := Nat.minFac_dvd n
          have hm0 : 1 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · rw [h0, Nat.mul_zero] at hm
              omega
            · exact h0
          have hlt : m < n := by
            have := hp.two_le
            nlinarith
          refine ih m hlt hm0 a (h _ hp (m • a) ⟨1, ?_⟩)
          rw [pow_one, ← mul_nsmul', ← hm]
          exact ha
    obtain ⟨n, hn, hna⟩ := htors a
    exact key n hn a hna
  · intro cd r
    refine ⟨⟨fun h => ⟨by omega, fun _ => by omega⟩, fun ⟨h1, h2⟩ => ?_⟩, fun h => by omega⟩
    rcases Nat.even_or_odd cd with he | ho
    · have := h2 he
      omega
    · obtain ⟨k, hk⟩ := ho
      omega
  · intro r
    omega
