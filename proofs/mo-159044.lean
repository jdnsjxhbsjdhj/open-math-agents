import OMAStatements.S_mo_159044

open OMA.S_mo_159044 CategoryTheory

/- Two-open Mayer–Vietoris obstruction for integral cycle classes. Given local lifts on two base opens, global realization is equivalent to membership of their overlap discrepancy in the difference of the images of the fiber restriction kernels. Exactness and local cycle lifts are inputs. -/

theorem OMA.solution : type_of% @OMA.S_mo_159044.main := by
  intro G A B C D E _ _ _ _ _ _ u v r s f g a b mv
  constructor
  · rintro ⟨z, hz, hw⟩
    have e := (mv (u z) (v z)).mpr ⟨z, rfl, rfl⟩
    refine ⟨a - u z, b - v z, ?_, ?_, ?_⟩
    · rw [map_sub, hz, sub_self]
    · rw [map_sub, hw, sub_self]
    · rw [map_sub, map_sub, e]
      abel
  · rintro ⟨x, y, hx, hy, h⟩
    have e : r (a - x) = s (b - y) := by
      rw [map_sub, map_sub]
      have e := sub_eq_zero.mpr h
      calc
        r a - r x = (r a - s b - (r x - s y)) + (s b - s y) := by abel
        _ = s b - s y := by rw [e, zero_add]
    obtain ⟨z, hu, hv⟩ := (mv _ _).mp e
    exact ⟨z, by rw [hu, map_sub, hx, sub_zero], by rw [hv, map_sub, hy, sub_zero]⟩
