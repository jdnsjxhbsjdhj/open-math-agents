import OMAReductions.R_oeis_a329453_R1

-- Credit: @xmx-114514
-- Shortened by @JasonZhu314 using induction on the prefix inclusion.
open OMA.S_oeis_a329453

theorem OMA.solution : OMA.R_oeis_a329453_R1.H2 := by
  intro h
  have len (k : ℕ) : (terms k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [terms, ih]
  have read (i k : ℕ) (hi : i + 1 ≤ k) : (terms k).getD i 0 = a i := by
    induction hi with
    | refl => rfl
    | @step k hk ih =>
      rw [terms, List.getD_append _ _ _ _ (by rw [len]; exact hk), ih]
  apply Function.Injective.of_lt_imp_ne
  intro i k lt eq
  obtain ⟨f, hf, hp, hk⟩ := Nat.sInf_mem (h k)
  apply lt.ne
  apply hf.1
  rw [hp i lt, read i k lt, eq, a, terms, List.getD_append_right _ _ _ _ (len k).le,
    len, Nat.sub_self, ← hk]
  rfl
