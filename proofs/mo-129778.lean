import OMAStatements.S_mo_129778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129778.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ W₁ Q _ _ _ _ _ _ p hp
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hs' : ∀ q, p (s q) = q := fun q => LinearMap.congr_fun hs q
    let r : W₁ →ₗ[R] LinearMap.ker p :=
      LinearMap.codRestrict (LinearMap.ker p) (LinearMap.id - s.comp p) (fun w => by
        simp [LinearMap.mem_ker, hs'])
    have hr : ∀ w, ((r w : LinearMap.ker p) : W₁) = w - s (p w) := fun w => rfl
    refine ⟨⟨s, hs⟩, ⟨LinearEquiv.ofLinear (r.prod p)
      ((LinearMap.ker p).subtype.coprod s) ?_ ?_⟩, ?_⟩
    · apply LinearMap.ext
      rintro ⟨⟨x, hx⟩, q⟩
      have hx' : p x = 0 := hx
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp [hr, hs', hx']
      · simp [hs', hx']
    · apply LinearMap.ext
      intro w
      simp [hr]
    · refine Module.Projective.of_split (LinearMap.ker p).subtype r ?_
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      have hx' : p x = 0 := hx
      apply Subtype.ext
      simp [hr, hx']
  · intro k _ W₁ Q _ _ _ _ _ p hp
    have h := LinearMap.finrank_range_add_finrank_ker p
    rw [LinearMap.range_eq_top.mpr hp, finrank_top] at h
    omega
  · intro g n h
    unfold OMA.S_mo_129778.IsStableCurve at h
    unfold OMA.S_mo_129778.logCanDeg
    push_cast
    constructor <;> omega
  · norm_num [OMA.S_mo_129778.IsStableCurve, OMA.S_mo_129778.logCanDeg]
