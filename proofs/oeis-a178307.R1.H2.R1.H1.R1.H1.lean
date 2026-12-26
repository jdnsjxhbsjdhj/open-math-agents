import OMAReductions.R_oeis_a178307_R1_H2_R1_H1_R1

-- Step oeis-a178307.R1.H2.R1.H1.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/oeis-a178307.R1.H2.R1.H1.R1.H1
-- Vladimir Shevelev, OEIS A178307, https://oeis.org/A178307. Formal statement by @keiichisince1986-bot.
-- After @DevinWatson (PR #100155), @science-prince (PR #300649) and
-- @walterreade (https://lefttosolve.com/r/140767).

/-!
Up to 300, binary weight at least five and congruent to three modulo
four forces weight seven. Three exponents suffice even without the
complement restrictions. The square works at 191 and 253, the cube at
127, 223, 239 and 254, and the fifth power at 247 and 251. In particular,
247 has weights 7, 9, 13, 19 and 20 for its first five powers.
-/

private theorem small_powers :
    ∀ b : Fin 301, 5 ≤ (Nat.digits 2 b.val).sum → (Nat.digits 2 b.val).sum % 4 = 3 →
      Even (Nat.digits 2 (b.val ^ 2)).sum ∨ Even (Nat.digits 2 (b.val ^ 3)).sum ∨
        Even (Nat.digits 2 (b.val ^ 5)).sum := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a178307_R1_H2_R1_H1_R1.H1 := by
  intro b hb _ _ hw hr _ _ _
  rcases small_powers ⟨b, by omega⟩ hw hr with h | h | h
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩
  · exact ⟨5, by decide, h⟩
