import OMAStatements.S_mo_124197
import Mathlib
-- Credit: @pankajarm

namespace OMA.X274w2A
open OMA.S_mo_124197

abbrev yac : Shape := (true,true,false,true)
abbrev ybc : Shape := (true,false,true,true)

theorem acHelper (C : Calc) (x1 x2 x3 x4 x5 : C.D full) :
    C.mul (C.mul (C.mul x1 x2) (C.mul x3 x4)) x5 =
      C.mul (C.mul (C.mul x4 x2) x5) (C.mul x3 x1) := by
  let _ : CommSemigroup (C.D full) :=
    { mul := C.mul, mul_assoc := C.assoc, mul_comm := C.comm }
  exact (by ac_rfl : (x1 * x2) * (x3 * x4) * x5 = (x4 * x2) * x5 * (x3 * x1))

end OMA.X274w2A

open OMA.S_mo_124197 OMA.X274w2A in
theorem OMA.solution : type_of% @OMA.S_mo_124197.main := by
  intro C Q₁ Q₂ P A B
  set U1 := C.mul (C.up a ya rfl A) Q₁
  set U2 := C.mul (C.up b yb rfl B) Q₂
  have h1 : C.up y yc rfl (C.down y ya rfl U1) = C.down yc yac rfl (C.up ya yac rfl U1) :=
    C.base (i := y) (j := ya) (k := yc) (l := yac) rfl rfl rfl rfl U1
  have h2 : C.up y yc rfl (C.down y yb rfl U2) = C.down yc ybc rfl (C.up yb ybc rfl U2) :=
    C.base (i := y) (j := yb) (k := yc) (l := ybc) rfl rfl rfl rfl U2
  have h3 : ∀ V : C.D ybc, C.up yc yac rfl (C.down yc ybc rfl V) =
      C.down yac full rfl (C.up ybc full rfl V) := fun V =>
    C.base (i := yc) (j := ybc) (k := yac) (l := full) rfl rfl rfl rfl V
  rw [C.tensor, h1, h2, C.proj, h3, C.comm (C.up ya yac rfl U1), C.proj, C.proj, C.proj]
  simp (disch := decide) only [C.push, C.pull, C.tensor, U1, U2, kernel, C.proj]
  congr 1
  exact acHelper C _ _ _ _ _
