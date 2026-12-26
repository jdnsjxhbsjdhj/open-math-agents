import OMAReductions.R_oeis_a271861_R1

-- Step oeis-a271861.R1.H1: hypothesis H1 of reduction oeis-a271861.R1
-- Credit: @derek1403
-- Each step composes with the reflection of one block, an injective map, so every state is
-- injective. Step n + 1 only moves positions >= n + 2, so position i + 1 is fixed after step i:
-- term i = state j (i + 1) for all j >= i. Injectivity of state j then separates terms.

open OMA.S_oeis_a271861 in
theorem OMA.solution : OMA.R_oeis_a271861_R1.H1 := by
  unfold OMA.R_oeis_a271861_R1.H1
  have inj : ∀ n, Function.Injective (state n) := by
    intro n
    induction n with
    | zero => exact fun x y h => h
    | succ n ih =>
      intro x y h
      simp only [state] at h
      split_ifs at h with hx hy hy
      · have := ih h; omega
      · have := ih h; omega
      · have := ih h; omega
      · exact ih h
  have stable : ∀ i d, state (i + d) (i + 1) = state i (i + 1) := by
    intro i d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← ih, show i + (d + 1) = (i + d) + 1 by omega]
      simp only [state]
      rw [if_neg (by omega)]
  have key : ∀ a b, a ≤ b → term a = term b → a = b := by
    intro a b hab h
    unfold term at h
    rw [← stable a (b - a), show a + (b - a) = b by omega] at h
    have := inj b h
    omega
  intro a b h
  rcases le_total a b with hab | hab
  · exact key a b hab h
  · exact (key b a hab h.symm).symm
