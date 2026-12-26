import OMAStatements.S_mo_433715

/-!
# Proof for mo-433715
-/

open OMA.S_mo_433715

theorem OMA.solution : type_of% @OMA.S_mo_433715.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Graded Serre duality equivalence
    intro d hO hω hd hSD
    constructor
    · intro h m hm j hj
      have hi1 : 1 ≤ d - j := by omega
      have hid : d - j ≤ d := by omega
      have h1 := h m hm (d - j) hi1 hid
      rw [hSD m (d - j) hi1 hid, show d - (d - j) = j by omega] at h1
      exact h1
    · intro h m hm i hi1 hid
      rw [hSD m i hi1 hid]
      exact h m hm (d - i) (by omega)
  · -- (2) Separation witness for every d >= 2
    intro d hd
    let hO : ℤ → ℕ → ℕ := fun m j => if m = -1 ∧ j = d - 1 then 1 else 0
    let hω : ℤ → ℕ → ℕ := fun m i => hO (-m) (d - i)
    refine ⟨hO, hω, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro m hm i _ _
      simp only [hO]
      have : m ≠ -1 := by omega
      simp [this]
    · simp only [hω, hO]
      have : d - (d - 1) = 1 := by omega
      simp
    · simp only [hω, hO]
      simp
  · -- (3) Disjointness of twist ranges
    intro m m' hm hm'
    omega
