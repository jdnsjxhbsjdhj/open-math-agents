import OMAStatements.S_mo_423338

open OMA.S_mo_423338

namespace OMA.P_mo_423338

theorem level_zero : L 0 = ∅ := by
  rw [L, Ordinal.limitRecOn_zero]

theorem admissible_zero : Admissible 0 := by
  unfold Admissible
  rw [level_zero]
  constructor <;> simp

theorem equality_levy (b : Bool) (n : ℕ) : Levy b n (.eq 0 0) := by
  induction n generalizing b with
  | zero => exact Levy.delta0 b trivial
  | succ n ih => exact Levy.up b (ih (!b))

theorem no_reflection_zero (n : ℕ) (A : Set Ordinal.{0}) :
    ¬ PiReflectingOn (n + 1) 0 A := by
  intro h
  have hPi : IsPi (n + 1) (.all (.eq 0 0)) :=
    Levy.all (equality_levy false (n + 1))
  have hFree : (Formula.all (.eq 0 0)).FreeBelow ([] : List ZFSet.{0}).length := by
    simp [Formula.FreeBelow]
  have hSat : Sat (L 0) (val []) (.all (.eq 0 0)) := by
    simp [Sat]
  obtain ⟨γ, _, hγ, _, _⟩ := h _ [] hPi hFree (by simp) hSat
  simpa using hγ

end OMA.P_mo_423338

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423338.main) := by
  open OMA.P_mo_423338 in
  intro h
  apply no_reflection_zero 2 (Set.Iio 0)
  exact h 0 admissible_zero (fun A _ hA => (no_reflection_zero 1 A hA).elim)
