import FormalConjectures.Paper.StrongSensitivityConjecture

/-! For `n = 4 * m`, the sensitivity at `x` is an explicit function of the weight `w` of `x`:
`w` if `w = 2 * m` or `2 * m + 2`, `4 * m - w` if `w = 2 * m - 1` or `2 * m + 1`, and `0` otherwise.
Earlier proofs: @niclorusso (original), shortened by @science-prince. -/

open Finset StrongSensitivityConjecture

theorem OMA.solution : type_of% @StrongSensitivityConjecture.nisanExample_sensitivity := by
  rintro _ ⟨m, rfl⟩ _
  have N (x : Fin (4 * m) → Bool) :
      nisanExample _ x = decide (#{j | x j} = 2 * m ∨ #{j | x j} = 2 * m + 1) := by
    simp [nisanExample, show (4 * m : ℚ) / 2 = 2 * m by ring]
    norm_cast
  have h (x : Fin (4 * m) → Bool) : let w := #{j | x j}
      sensitivityAt (nisanExample _) x =
        if w = 2 * m ∨ w = 2 * m + 2 then w else
        if w + 1 = 2 * m ∨ w = 2 * m + 1 then 4 * m - w else 0 := by
    have k i : #{j | flip x {i} j} = if x i then #{j | x j} - 1 else #{j | x j} + 1 := by
      split <;> [rw [← card_erase_of_mem (a := i) (by simpa)];
        rw [← card_insert_of_notMem (a := i) (by simp_all)]] <;>
        congr <;> grind [StrongSensitivityConjecture.flip]
    have c : #{j | ¬x j} = 4 * m - #{j | x j} := by
      grind [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    simp only [sensitivityAt, N, k]
    split_ifs <;> [skip; rw [← c]; rw [← card_empty]] <;> congr <;> grind
  refine (Finset.sup_le fun x _ => ?_).antisymm
    (.trans ?_ (le_sup (mem_univ fun i => decide (i.1 < 2 * m + 2))))
  · grind
  · simp [h, Fin.card_filter_val_lt]
    grind
