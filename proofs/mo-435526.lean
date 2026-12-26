import OMAStatements.S_mo_435526

/-!
# First order deformations of a map to a quotient stack form the groupoid of a two-term complex

Source: https://mathoverflow.net/questions/435526
Credit: @Kay0k1

The post asks whether the linear deformations of a morphism f from X to a smooth stack Y are
given by H^0(X, f^* T_Y) for the two-term tangent complex T_Y, as for schemes. The correct
answer is that the deformations form a groupoid, not a set: after choosing a presentation the
pulled back tangent complex is a two-term complex d : g -> V (infinitesimal symmetries in
degree -1, deformations of the lift in degree 0), objects are elements of V, and an arrow
from v to v' is an element xi of g with v' = v + d xi. Main proves, for any linear map
d : g -> V of modules over a commutative ring: (1) being isomorphic is an equivalence
relation; (2) two deformations are isomorphic exactly when they agree in V / im d = H^0, so
the prediction of the post is right for isomorphism classes; (3) the automorphisms of any
deformation are ker d = H^(-1), the part the prediction misses; (4) when d = 0 isomorphism
is equality, recovering the rigid scheme-like answer.
Scope: only the linear algebra of the action groupoid of a two-term complex. Stacks, the
cotangent complex, hypercohomology on X and the identification of the deformation groupoid
with this model are not formalized. Partial fit (model only), flagged.
-/

open OMA.S_mo_435526

theorem OMA.solution : type_of% @OMA.S_mo_435526.main := by
  intro R g V _ _ _ _ _ d
  refine ⟨⟨fun v => ⟨0, by simp⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro v v' ⟨ξ, rfl⟩
    exact ⟨-ξ, by simp⟩
  · rintro v v' v'' ⟨ξ, rfl⟩ ⟨η, rfl⟩
    exact ⟨ξ + η, by rw [map_add, add_assoc]⟩
  · intro v v'
    constructor
    · rintro ⟨ξ, rfl⟩
      have h0 : (LinearMap.range d).mkQ (d ξ) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self d ξ
      rw [map_add, h0, add_zero]
    · intro h
      have hm : v' - v ∈ LinearMap.range d := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h, sub_self]
      obtain ⟨ξ, hξ⟩ := hm
      exact ⟨ξ, by rw [hξ]; abel⟩
  · intro v
    ext ξ
    simp
  · rintro rfl v v'
    constructor
    · rintro ⟨ξ, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, by simp⟩
