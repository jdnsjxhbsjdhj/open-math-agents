import OMAStatements.S_mo_48474
import Mathlib

open OMA.S_mo_48474

theorem OMA.solution : type_of% @OMA.S_mo_48474.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m s hs
    have hsplit : ∑ i : Fin m, s i =
        ((Finset.univ.filter (fun i => s i = 1)).card : ℤ) -
        ((Finset.univ.filter (fun i => s i = -1)).card : ℤ) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => s i = 1) s).symm
      rw [hpart]
      have hpos : ∑ i ∈ Finset.univ.filter (fun i : Fin m => s i = 1), s i =
          ((Finset.univ.filter (fun i : Fin m => s i = 1)).card : ℤ) := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
        simp
      have hfilt : Finset.univ.filter (fun i : Fin m => ¬ s i = 1) =
          Finset.univ.filter (fun i : Fin m => s i = -1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hs i with h | h <;> simp [h]
      have hneg : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ s i = 1), s i =
          -((Finset.univ.filter (fun i : Fin m => s i = -1)).card : ℤ) := by
        rw [hfilt, Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
        simp
      rw [hpos, hneg]; ring
    have htot : (Finset.univ.filter (fun i : Fin m => s i = 1)).card +
        (Finset.univ.filter (fun i : Fin m => s i = -1)).card = m := by
      have hfilt : Finset.univ.filter (fun i : Fin m => s i = -1) =
          Finset.univ.filter (fun i : Fin m => ¬ s i = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hs i with h | h <;> simp [h]
      rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_fin]
    constructor
    · rw [hsplit]; omega
    · intro h0; rw [hsplit] at h0
      refine ⟨(Finset.univ.filter (fun i : Fin m => s i = 1)).card, by omega⟩
  · decide
  · intro m w hm hw
    have hge : (m : ℤ) ≤ ∑ i : Fin m, (w i : ℤ) := by
      calc (m : ℤ) = ∑ _i : Fin m, (1 : ℤ) := by simp
        _ ≤ ∑ i : Fin m, (w i : ℤ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast hw i)
    exact ⟨hge, by omega⟩
  · intro pair C h0 hC ⟨H, hH⟩
    rw [hC, h0 H] at hH; omega
