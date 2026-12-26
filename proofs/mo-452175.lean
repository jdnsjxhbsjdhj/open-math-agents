import OMAStatements.S_mo_452175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452175.main := by
  constructor
  · intro K W M _ _ _ _ _ ρ hcard
    dsimp only
    let invSub : Submodule K M :=
      { carrier := {x | ∀ w : W, ρ w x = x}
        add_mem' := fun hx hy w ↦ by rw [map_add, hx w, hy w]
        zero_mem' := fun w ↦ map_zero (ρ w)
        smul_mem' := fun r _ hx w ↦ by rw [map_smul, hx w] }
    let R : Module.End K M := (Fintype.card W : K)⁻¹ • ∑ w : W, ρ w
    have hRapp : ∀ x : M, R x = (Fintype.card W : K)⁻¹ • ∑ w : W, ρ w x := fun x ↦ by
      simp [R, LinearMap.smul_apply, LinearMap.sum_apply]
    have hinv : ∀ (w : W) (x : M), ρ w (R x) = R x := fun w x ↦ by
      rw [hRapp, map_smul, map_sum]
      congr 1
      have hmul : ∑ u : W, ρ w (ρ u x) = ∑ u : W, ρ (w * u) x :=
        Finset.sum_congr rfl fun u _ ↦ by rw [map_mul]; rfl
      rw [hmul]
      exact Equiv.sum_comp (Equiv.mulLeft w) (fun u : W ↦ ρ u x)
    have hfix : ∀ x : M, x ∈ invSub → R x = x := fun x hx ↦ by
      rw [hRapp]
      have hsum : ∑ w : W, ρ w x = (Fintype.card W : K) • x := by
        calc ∑ w : W, ρ w x = ∑ _w : W, x := Finset.sum_congr rfl fun w _ ↦ hx w
          _ = Fintype.card W • x := by rw [Finset.sum_const, Finset.card_univ]
          _ = (Fintype.card W : K) • x := (Nat.cast_smul_eq_nsmul K (Fintype.card W) x).symm
      rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]
    have hidem : R.comp R = R := LinearMap.ext fun x ↦ hfix (R x) (fun w ↦ hinv w x)
    have hrng : LinearMap.range R = invSub := by
      ext x; exact ⟨by rintro ⟨y, rfl⟩ w; exact hinv w y, fun hx ↦ ⟨x, hfix x hx⟩⟩
    have hcompl : IsCompl invSub (LinearMap.ker R) := by
      constructor
      · rw [disjoint_iff]
        ext x; constructor
        · rintro ⟨hxi, hxk⟩
          have h1 : R x = x := hfix x hxi
          have h2 : R x = 0 := hxk
          rw [h1] at h2; exact h2
        · intro hx; rw [show x = 0 from hx]; exact ⟨invSub.zero_mem, map_zero R⟩
      · rw [codisjoint_iff]
        ext x; constructor
        · intro _; trivial
        · intro _
          refine Submodule.mem_sup.mpr ⟨R x, fun w ↦ hinv w x, x - R x, ?_, by abel⟩
          change R (x - R x) = 0
          rw [map_sub, show R (R x) = R x from congrArg (fun f : Module.End K M ↦ f x) hidem, sub_self]
    exact ⟨hinv, hfix, hidem, hrng, hcompl⟩
  · rintro ⟨R, heq, hdiag, hfix⟩
    have h1 := heq (1, 0)
    have h2 : R (0, 1) = R (1, 0) := by
      rw [h1]; ext
      · exact (hdiag (1, 0)).symm
      · exact hdiag (1, 0)
    have hadd : R (1, 1) = R (1, 0) + R (0, 1) := by
      rw [← map_add]; congr 1
    have h11 : R (1, 1) = (1, 1) := hfix 1
    rw [h11, h2] at hadd
    have hf : (1 : ZMod 2) = (R (1, 0)).1 + (R (1, 0)).1 := congrArg Prod.fst hadd
    have h2z : ∀ c : ZMod 2, c + c = 0 := fun c ↦ by fin_cases c <;> decide
    rw [h2z] at hf
    exact (by decide : (1 : ZMod 2) ≠ 0) hf
