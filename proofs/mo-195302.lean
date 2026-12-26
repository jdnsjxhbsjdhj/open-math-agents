import OMAStatements.S_mo_195302

/-!
Source: https://mathoverflow.net/questions/195302
Credit: @Kay0k1

Degree-one obstruction for the complex of MO 195254. In an abstract
real form model, wedge with alpha kills every function multiple of alpha.
Assuming arbitrarily many point-interpolating multiples (geometrically
from disjoint bump functions and transverse evaluations), the degree-one
kernel has infinite dimension. There are no incoming boundaries in this
degree. The smooth bump construction and higher Reeb groups are omitted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_195302.main := by
  intro V W U _ _ _ _ _ _ wedge d multiple ev hw he hf
  let K := LinearMap.ker (d.comp wedge)
  let v : ℕ → K := fun i => ⟨multiple i, by change d (wedge (multiple i)) = 0; rw [hw, map_zero]⟩
  have li : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g rel i hi
    have e := congrArg ((ev i).comp K.subtype) rel
    rw [map_sum, map_zero] at e
    simpa [map_smul, v, he, hi] using e
  let : Finite ℕ := li.finite
  exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) (Set.toFinite _)
