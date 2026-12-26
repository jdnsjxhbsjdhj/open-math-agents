import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1
import Mathlib

/-!
Pigeonhole. The interval `Icc 1 N` splits into the `q` colour classes of `c`. If every class
had fewer than `N / q` points, the classes together would have fewer than `N` points.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1.H1 := by
  intro N q c
  have hq : 0 < q := Fin.pos (c 0)
  have : NeZero q := ⟨hq.ne'⟩
  by_contra hcon
  push Not at hcon
  have hlt : ∀ t : Fin q, q * ((Finset.Icc 1 N).filter (fun x => c x = t)).card < N := by
    intro t
    by_contra h
    push Not at h
    obtain ⟨x, hx, hne⟩ := hcon t _ (Finset.filter_subset _ _) h
    exact hne (Finset.mem_filter.mp hx).2
  have hsum : ∑ t : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = t)).card = N := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.Icc 1 N)
      (t := Finset.univ) (fun x _ => Finset.mem_univ _)
    rw [← h]
    simp
  have hlt2 : ∑ t : Fin q, q * ((Finset.Icc 1 N).filter (fun x => c x = t)).card
      < ∑ _t : Fin q, N :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hlt t)
  rw [← Finset.mul_sum, hsum] at hlt2
  simp at hlt2
