import OMAStatements.S_mo_473933
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_473933.main := by
  intro H w q a b c k s W C J
  have h : ∀ n, W n - C n = J n := by
    intro n
    simp only [W, C, J, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [OMA.S_mo_473933.second, OMA.S_mo_473933.third]
    ring
  refine ⟨h, fun u hu => ⟨hu.congr fun n => (h n).symm, fun v => ⟨fun hW => ?_, fun hC => ?_⟩⟩⟩
  · have h1 := hW.sub hu
    rw [add_sub_cancel_left] at h1
    exact h1.congr fun n => by rw [← h n]; ring
  · exact (hu.add hC).congr fun n => by rw [← h n]; ring
