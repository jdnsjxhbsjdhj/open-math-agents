import Mathlib

namespace OMA.S_mo_228838

/- Three strand braid model on first homology of the punctured torus page. The two lifted positive twists satisfy the braid relation, negative letters undo them, and a full twist acts by minus identity. This verifies the homological word calculus only. It does not construct a Legendrian surgery diagram. -/
abbrev V := ℤ × ℤ
def a (v : V) : V := (v.1+v.2,v.2)
def ai (v : V) : V := (v.1-v.2,v.2)
def b (v : V) : V := (v.1,v.2-v.1)
def bi (v : V) : V := (v.1,v.2+v.1)
def pairing (v w : V) := v.1*w.2-v.2*w.1

theorem main :
    ∀ v : ℤ × ℤ,
      a (ai v) = v ∧ ai (a v) = v ∧ b (bi v) = v ∧ bi (b v) = v ∧
      a (b (a v)) = b (a (b v)) ∧ a (b (a (b (a (b v))))) = -v ∧
      ∀ w, pairing (a v) (a w) = pairing v w ∧ pairing (b v) (b w) = pairing v w := by
  sorry

end OMA.S_mo_228838
