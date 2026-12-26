import OMAStatements.S_mo_268215
import Mathlib

namespace OMA_Helpers

lemma mk_eq {R : Type} [CommRing R] (Z : PowerSeries R) :
    PowerSeries.mk (fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) Z) =
      PowerSeries.derivative R Z := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_derivative]
  push_cast
  ring

lemma coeff_mul_mk {R : Type} [CommRing R] (Z : PowerSeries R) (f : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (Z * PowerSeries.mk f) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) Z * f k := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_268215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ Z N _
    rw [PowerSeries.ext_iff]
    refine forall_congr' fun n => ?_
    rw [PowerSeries.coeff_mk, OMA_Helpers.coeff_mul_mk]
  · intro R _ _ Z N M hZ h1 h2 n
    have hu : IsUnit Z := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hZ]
      exact isUnit_one
    have h := congrArg (PowerSeries.coeff n) (hu.mul_left_cancel (h1.symm.trans h2))
    simpa only [PowerSeries.coeff_mk] using h
  · intro R _ _ Z1 Z2 N1 N2 h1 h2
    have hs : PowerSeries.mk (fun n => N1 (n + 1) + N2 (n + 1)) =
        PowerSeries.mk (fun n => N1 (n + 1)) + PowerSeries.mk (fun n => N2 (n + 1)) := by
      ext n
      simp
    rw [OMA_Helpers.mk_eq] at h1 h2 ⊢
    rw [Derivation.leibniz, h1, h2, hs]
    simp only [smul_eq_mul]
    ring
  · intro R _ _ c
    ext n
    rw [OMA_Helpers.coeff_mul_mk]
    simp only [PowerSeries.coeff_mk]
    rw [Finset.sum_congr rfl (g := fun _ => c ^ (n + 1))]
    · simp
    · intro k hk
      have := Finset.mem_range.mp hk
      rw [← pow_add]
      congr 1
      omega
  · intro R S _ _ _ _ μ Z N h
    have h' := congrArg (PowerSeries.map μ) h
    rw [map_mul] at h'
    convert h' using 1
    · ext n
      simp
    · congr 1
