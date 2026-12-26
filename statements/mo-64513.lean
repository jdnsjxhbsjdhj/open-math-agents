import Mathlib

/- Charge lattice obstruction to recovering chamber order from an unordered count. For two integral symplectic transvections the ordered monodromies commute exactly at zero Dirac pairing. This includes the pairing two case of interest in pure SU(2). No identification of the instanton function with such counts or physical wall crossing is assumed or proved. -/
namespace OMA.S_mo_64513

def det (u v : ℤ × ℤ) := u.1 * v.2 - u.2 * v.1
def twist (u w : ℤ × ℤ) := (w.1 + det u w * u.1, w.2 + det u w * u.2)

theorem main : ∀ (u v : ℤ × ℤ),
    (∀ w, twist u (twist v w) = twist v (twist u w)) ↔ det u v = 0 := by
  sorry

end OMA.S_mo_64513
