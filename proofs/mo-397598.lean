import OMAStatements.S_mo_397598

open OMA.S_mo_397598

theorem OMA.solution : type_of% @OMA.S_mo_397598.main := by
  intro G inst fin c hc
  have shift (f : G → ℤ) (x : G) : ∑ z, f (x+z) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.addLeft x) f
  constructor
  · intro x y
    have h : ∑ z : G, (c x y + c (x+y) z) = ∑ z : G, (c y z + c x (y+z)) :=
      Finset.sum_congr rfl fun z _ => hc x y z
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, shift (c x) y] at h
    unfold row
    linarith
  · intro b x
    unfold row
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, shift b x]
    ring
