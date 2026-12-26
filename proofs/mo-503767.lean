import OMAStatements.S_mo_503767
import Mathlib

open OMA.S_mo_503767

theorem OMA.solution : type_of% @OMA.S_mo_503767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k L _ _ _ σ d m B A
    constructor
    · exact (RingHom.map_det σ.toRingHom B).symm
    · rw [show A.map (algebraMap k L) = (algebraMap k L).mapMatrix A from rfl,
        ← RingHom.map_det (algebraMap k L) A, ← map_pow, σ.commutes]
  · intro G _ N _ _ I K hI hK g C
    exact ⟨by rw [hI g K C, hI g C C], by rw [← hI g K C, hK g]⟩
  · intro ρ0 k0 ρ Ksq steps hρ0 hk0 hstep hρ_pos
    have hinv : ∀ t ≤ steps, ρ t + t = ρ0 ∧ 1 ≤ ρ t ∧ Ksq t = k0 + (t : ℤ) := by
      intro t ht
      induction t with
      | zero => exact ⟨by omega, by omega, by simp [hk0]⟩
      | succ t ih =>
        obtain ⟨hsum, _, hksq⟩ := ih (by omega)
        obtain ⟨h1, h2, h3⟩ := hstep t (by omega)
        exact ⟨by omega, h1, by push_cast; linarith⟩
    obtain ⟨hsum, hge1, hksq⟩ := hinv steps le_rfl
    exact ⟨by omega, hksq⟩
  · intro p hp k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, ZMod.pow_card]
