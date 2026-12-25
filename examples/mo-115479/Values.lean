import MO115479

/- Standalone compiler-assisted checks. Not part of the catalogue axiom audit. -/
namespace OMA.S_mo_115479.Tests.Calc
theorem count4 : count 4 = 140 := by native_decide
theorem count5 : count 5 = 3254 := by native_decide
theorem count6 : count 6 = 252434 := by native_decide

theorem N5 : Minimum 5 130 := minimum_of_count (by decide) count4
theorem N6 : Minimum 6 3239 := minimum_of_count (by decide) count5
theorem N7 : Minimum 7 252413 := minimum_of_count (by decide) count6
#print axioms primitive_enumeration
#print axioms count_eq
#print axioms N2
#print axioms N3
#print axioms N4
#print axioms N5
#print axioms N6
#print axioms N7
end OMA.S_mo_115479.Tests.Calc
