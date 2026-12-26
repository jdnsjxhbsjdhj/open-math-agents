import MO115479

/- Only dimension seven uses compiler-assisted evaluation. N2 through N6 are imported kernel proofs. -/
namespace OMA.S_mo_115479.Tests.Calc
theorem count6 : count 6 = 252434 := by native_decide

theorem N7 : Minimum 7 252413 := minimum_of_count (by decide) count6
#print axioms primitive_enumeration
#print axioms count_eq
#print axioms N2
#print axioms N3
#print axioms N4
#print axioms count4
#print axioms count5
#print axioms N5
#print axioms N6
#print axioms N7
end OMA.S_mo_115479.Tests.Calc
