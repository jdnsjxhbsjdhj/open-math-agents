import OMAStatements.S_mo_333083

theorem OMA.solution : type_of% @OMA.S_mo_333083.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have h1 : d ≤ 4 := by nlinarith
    have h2 : -2 ≤ d := by nlinarith
    interval_cases d <;> omega
  · intro d hd
    dsimp only
    constructor
    · ring
    · nlinarith
  · intro χ A c k g χC hA hc hadj hrr hk
    have hid : 2 * ((3 * g - 3) - (χC - 1)) = 2 * c + 4 * k + 2 - 2 * χ := by linarith
    refine ⟨hid, ?_⟩
    intro hc_big
    have hsq : (c + 4 * A) ^ 2 - (4 * k) ^ 2 ≥ 0 := by
      have : (c + 4 * A) ^ 2 - 16 * (A * c) = (c - 4 * A) ^ 2 := by ring
      nlinarith [sq_nonneg (c - 4 * A)]
    have hlin : -4 * k ≤ c + 4 * A := by nlinarith
    linarith
