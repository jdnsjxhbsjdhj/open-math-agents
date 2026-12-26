import OMAStatements.S_oeis_a091677
-- 268532863 < 269237759 is palindrome-free for 14 steps, and its 14th iterate is by computation (rfl) the 17th iterate
-- of the claimed minimum 269237759 and the 45th iterate of 26, so it is a smaller candidate.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091677.main) := fun h => by
  have H := h (26, 269237759) (by decide)
  have := @H.2 268532863 ⟨by simp, fun _ => by
    iterate 14 cases ‹ℕ›; decide
    exact H.1.2.1 (_+17), 14, 45, rfl⟩
  omega
