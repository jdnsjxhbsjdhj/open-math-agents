import OMAStatements.S_mo_222438

open OMA.S_mo_222438

namespace OMA.P_mo_222438

def bAll : Dif Bool := ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩

def bCont : Dif Bool := ⟨fun p => Continuous p, fun _ _ => continuous_const,
  fun hp hg => hp.comp hg.continuous, fun h => continuous_iff_continuousAt.2 fun x =>
    let ⟨_, hq, he⟩ := h x
    hq.continuousAt.congr he.symm⟩

theorem not_cont : ¬ Continuous (fun x : E 1 => if x 0 = 0 then true else false) := by
  intro hc
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (E 1)) hc
    (x := 0) (y := EuclideanSpace.single 0 1)
  simp at h

end OMA.P_mo_222438

open OMA.P_mo_222438 in
theorem OMA.solution : type_of% @OMA.S_mo_222438.main := by
  rintro ⟨Ω, O, t, h⟩
  obtain ⟨c, _, k⟩ := h Bool Bool bCont bAll id (fun _ _ => trivial) fun _ _ h => h
  obtain ⟨g, hg, (rfl : g = id)⟩ := (k Bool bAll id fun _ _ => trivial).2
    ((k Bool bCont id fun _ _ => trivial).1 ⟨id, fun _ h => h, rfl⟩)
  exact not_cont (hg (n := 1) _ trivial)
