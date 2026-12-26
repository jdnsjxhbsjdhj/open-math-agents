import OMAStatements.S_mo_352135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352135.main := by
  intro S l hl
  have key : ∀ (A : Type) [AddCommGroup A] (x : A), (∀ d ∈ S, d • x = 0) → (S.gcd id) • x = 0 := by
    intro A _ x h
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact Finset.dvd_gcd fun d hd => addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h d hd)
  refine ⟨?_, key, ?_⟩
  · rw [Finset.dvd_gcd_iff]
    simp
  · intro A _ x hnd hk h
    obtain ⟨k, hk⟩ := hk
    have h1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (key A x h)
    have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk
    have hc : Nat.Coprime (l ^ k) (S.gcd id) :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hl).mpr hnd)
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc h2 h1)
