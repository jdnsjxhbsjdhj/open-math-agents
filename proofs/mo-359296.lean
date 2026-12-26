import OMAStatements.S_mo_359296
import Mathlib.Data.Nat.Choose.Lucas

theorem OMA.solution : type_of% @OMA.S_mo_359296.main := by
  intro m hm
  dsimp only
  have hInterval : Finset.Ioo 0 m = Finset.Icc 1 (m - 1) := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_Icc]
    omega
  rw [hInterval]
  constructor
  · intro p t hp ht he
    have hPow : IsPrimePow m := ⟨p, t, hp.prime, by omega, he.symm⟩
    rw [Choose.gcd_choose_eq_minFac_of_isPrimePow hPow, he]
    exact hp.pow_minFac (by omega)
  · exact Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega)
