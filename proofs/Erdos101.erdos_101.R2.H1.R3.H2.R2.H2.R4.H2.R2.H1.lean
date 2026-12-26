import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R2
import Mathlib
-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R2.H1 := by
  intro S T hinj
  have hg : Set.InjOn (fun t : S × S × S => (t.1, t.2.1)) (T : Set (S × S × S)) := by
    intro a ha b hb hab
    apply hinj ha hb
    simp only [Prod.mk.injEq] at hab
    simpa only [hab.1, hab.2]
  simpa [Fintype.card_prod, sq] using
    (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hg)
