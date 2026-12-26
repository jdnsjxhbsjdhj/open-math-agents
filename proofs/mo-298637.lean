import OMAStatements.S_mo_298637

/-!
Source: https://mathoverflow.net/questions/298637
Credit: @Kay0k1

Picard–Lefschetz orbit test in an integral intersection lattice. Each signed rank-one transformation with the specified vanishing self-pairing preserves the form, so every word preserves the square. For even middle dimension this restricts a vanishing sphere orbit. No classification of general Lagrangian supports.
-/

open OMA.S_mo_298637

theorem OMA.solution : type_of% @OMA.S_mo_298637.main := by
  intro V _ B s e hs sym vs
  induction vs with
  | nil => intro _ x y; rfl
  | cons v vs ih =>
    intro hv x y
    have iso : ∀ a b, B (twist B s v a) (twist B s v b) = B a b := by
      intro a b
      simp only [twist, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [hv v (by simp), sym v b]
      linear_combination -s * (1 + e) * B a v * B b v * hs
    rw [word, word, iso, ih (fun w hw => hv w (by simp [hw]))]
