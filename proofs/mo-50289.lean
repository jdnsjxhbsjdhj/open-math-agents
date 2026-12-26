import OMAStatements.S_mo_50289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50289.main := by
  refine ⟨?_, ?_⟩
  · intro k _ T T2 base sc ad e h1 h0 hmul hzr hzl hcomm hassoc hsa has
    letI : Zero T := ⟨base⟩
    letI : Add T := ⟨fun s t => ad (e.symm (s, t))⟩
    letI : Neg T := ⟨fun t => sc (-1) t⟩
    letI A : AddCommGroup T :=
      { add_assoc := hassoc
        zero_add := hzl
        add_zero := hzr
        add_comm := hcomm
        nsmul := nsmulRec
        zsmul := zsmulRec
        neg_add_cancel := fun t => by
          change ad (e.symm (sc (-1) t, t)) = base
          have h := has (-1) 1 t
          rw [h1, neg_add_cancel, h0] at h
          exact h.symm }
    letI M : Module k T :=
      { smul := sc
        one_smul := h1
        mul_smul := hmul
        smul_zero := fun c => by
          change sc c base = base
          have h := hmul c 0 base
          rw [mul_zero, h0] at h
          exact h.symm
        smul_add := hsa
        add_smul := has
        zero_smul := h0 }
    exact ⟨A, M, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro OL EndR Endk _ _ _ red hred a b h
    ext x
    exact hred (RingHom.congr_fun h x)
