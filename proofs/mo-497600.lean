import OMAStatements.S_mo_497600

open OMA.S_mo_497600

theorem OMA.solution : type_of% @OMA.S_mo_497600.main := by
  intro K H inst add p cp I fin cl h
  constructor
  · intro f
    apply (h _).mpr
    simp [derivCoeff]
  · intro n
    rw [← CharP.intCast_eq_zero_iff K p]
    constructor
    · intro hz
      simpa only [derivCoeff, mul_one] using hz (fun _ => 1)
    · intro hz f
      unfold derivCoeff
      rw [hz, zero_mul]
