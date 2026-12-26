import OMAStatements.S_mo_343296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343296.main := by
  intro M _ σ τ α ζ c k hζ hα hτζ hs hσζ hσα
  constructor
  · have h1 : α = (σ.symm ζ) ^ k * σ.symm α := by
      have h := congrArg σ.symm hσα
      rwa [σ.symm_apply_apply, map_mul, map_pow] at h
    have h2 : ζ * α = (σ.symm ζ) ^ k * τ (σ.symm α) := by
      have h := congrArg τ h1
      rwa [map_mul, map_pow, hs, hα] at h
    have h3 : ζ ^ c * (ζ ^ k * α) = ζ ^ k * σ (τ (σ.symm α)) := by
      have h := congrArg σ h2
      rwa [map_mul, map_mul, map_pow, σ.apply_symm_apply, hσζ, hσα] at h
    apply mul_left_cancel₀ (pow_ne_zero k hζ)
    rw [← h3]
    ring
  · clear hσζ
    induction c with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hτζ, hα]
      ring
