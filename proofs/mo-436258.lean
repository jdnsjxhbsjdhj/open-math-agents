import OMAStatements.S_mo_436258

open OMA.S_mo_436258


theorem OMA.solution : type_of% @OMA.S_mo_436258.main := by
  intro C M U _ _ _ i j ex closedVan openVan
  have inj (n : ℕ) (h : ∀ y, i n y = 0) : Function.Injective (j n) := by
    intro x y he
    have hz : j n (x - y) = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨z, r⟩ := (ex n _).mp hz
    exact sub_eq_zero.mp (r.symm.trans (h z))
  constructor
  · intro n hn
    have mono := inj n (fun y => by rw [closedVan n hn y, map_zero])
    exact ⟨fun x y => mono ((openVan n hn _).trans (openVan n hn _).symm)⟩
  · refine ⟨?_, inj 0⟩
    intro mono y
    apply mono
    rw [map_zero]
    exact (ex 0 _).mpr ⟨y, rfl⟩
