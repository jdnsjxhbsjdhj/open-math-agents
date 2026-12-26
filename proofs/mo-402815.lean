import OMAStatements.S_mo_402815
import Mathlib

/-- Both equivalences are in Mathlib: monoid objects in types are monoids, and monoid objects in R-modules are R-algebras. -/
theorem OMA.solution : type_of% @OMA.S_mo_402815.main :=
  ⟨⟨monTypeEquivalenceMon⟩, fun _ _ => ⟨ModuleCat.monModuleEquivalenceAlgebra⟩⟩
