import OMAStatements.S_mo_317122
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_317122

theorem bochner {V : Type*} {d : ℕ} (adj : V → Finset V) (interior : Finset V)
    (u : V → Fin d → ℝ) (h : IsHarmonicMap adj interior u) (v : V) (hv : v ∈ interior) :
    ∑ w ∈ adj v, (sqNorm (u w) - sqNorm (u v)) =
      ∑ w ∈ adj v, ∑ i : Fin d, (u w i - u v i) ^ 2 := by
  have h1 : ∀ w ∈ adj v, sqNorm (u w) - sqNorm (u v) =
      ∑ i : Fin d, (u w i - u v i) ^ 2 + ∑ i : Fin d, 2 * u v i * (u w i - u v i) := by
    intro w _
    unfold sqNorm
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ w ∈ adj v, ∑ i : Fin d, 2 * u v i * (u w i - u v i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, h v hv i, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2, add_zero]

end OMA_Helpers

open OMA.S_mo_317122 in
theorem OMA.solution : type_of% @OMA.S_mo_317122.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V d adj interior u h v hv
    exact OMA_Helpers.bochner adj interior u h v hv
  · intro V d adj interior u h v hv hmax w hw
    have hb := OMA_Helpers.bochner adj interior u h v hv
    have hle : ∑ w ∈ adj v, (sqNorm (u w) - sqNorm (u v)) ≤ 0 :=
      Finset.sum_nonpos fun w hw => sub_nonpos.mpr (hmax w hw)
    have hnn : ∀ w ∈ adj v, 0 ≤ ∑ i : Fin d, (u w i - u v i) ^ 2 :=
      fun w _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    have h0 := le_antisymm (hb ▸ hle) (Finset.sum_nonneg hnn)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 w hw
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h1 i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  · intro V _ _ adj interior u M h hr hb v
    by_contra hv
    push Not at hv
    have : Nonempty V := ⟨v⟩
    obtain ⟨m, hm⟩ := Finite.exists_max u
    have hmM : M < u m := lt_of_lt_of_le hv (hm v)
    have hint : ∀ x, u x = u m → x ∈ interior := by
      intro x hx
      by_contra hc
      linarith [hb x hc]
    obtain ⟨b, hbi, hpath⟩ := hr m (hint m rfl)
    have key : u b = u m := by
      clear hbi
      induction hpath with
      | refl => rfl
      | @tail x y _ hxy ih =>
        have hs := h x (hint x ih)
        have := (Finset.sum_eq_zero_iff_of_nonpos
          (fun w _ => by linarith [hm w])).mp hs y hxy
        linarith
    exact hbi (hint b key)
