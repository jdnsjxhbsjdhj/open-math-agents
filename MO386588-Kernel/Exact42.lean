import Upper
import Single

namespace MO386588

theorem noThree42 : ¬ Possible 42 3 :=
  impossible (by decide) (by decide) (by decide +kernel) s0

theorem exact42 : Exact 42 4 := by
  apply minimal (r := 3) _ noThree42
  exact verified (f := paint 42) (by decide) (by decide +kernel)

#print axioms s0
#print axioms noThree42
#print axioms exact42
end MO386588
