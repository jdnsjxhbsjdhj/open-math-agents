import Mathlib

/-!
# Three-colorability encoded via equations in S3

Source: https://mathoverflow.net/questions/198774

A simple graph `G` on a vertex type `V` admits a proper 3-coloring with colors
in `ZMod 3` if and only if a system of group equations in `Equiv.Perm (ZMod 3)`
is solvable: there exist a non-identity element `c` of cube one, an assignment
`f : V → Equiv.Perm (ZMod 3)` of cube-one elements, and for every edge `u ~ v`
a conjugating element `g` sending `f u * (f v)⁻¹` to `c`.
-/

namespace OMA.S_mo_198774

def IsSolvable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (c : Equiv.Perm (ZMod 3)) (f : V → Equiv.Perm (ZMod 3)),
    c ≠ 1 ∧ c ^ 3 = 1 ∧
      (∀ v, f v ^ 3 = 1) ∧
      ∀ u v, G.Adj u v → ∃ g : Equiv.Perm (ZMod 3), g * (f u * (f v)⁻¹) * g⁻¹ = c

theorem main :
    ∀ {V : Type*} (G : SimpleGraph V),
      (∃ col : V → ZMod 3, ∀ u v, G.Adj u v → col u ≠ col v) ↔ IsSolvable G := by
  sorry

end OMA.S_mo_198774
