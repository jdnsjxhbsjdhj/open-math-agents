import Mathlib

namespace OMA.S_mo_231101

/- Generic quartic numerical Mukai lattice in coordinates (r,cH,s), H² = 4. The structure sheaf reflection and tensor by O(1) preserve the norm. Their product has exact order four. This gives a numerical relation only, without identifying the shift or presenting the derived group. -/
abbrev V := ℤ × ℤ × ℤ
def q (v : V) := 4*v.2.1^2 - 2*v.1*v.2.2
def tw (v : V) : V := (-v.2.2,v.2.1,-v.1)
def line (v : V) : V := (v.1,v.2.1+v.1,v.2.2+4*v.2.1+2*v.1)
def step (v : V) := tw (line v)

theorem main :
    (∀ v, q (tw v) = q v ∧ q (line v) = q v ∧ tw (tw v) = v ∧
      (step^[4]) v = v) ∧
    ∀ n : ℕ, 0 < n → n < 4 → ∃ v, (step^[n]) v ≠ v := by
  sorry

end OMA.S_mo_231101
