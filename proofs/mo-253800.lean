import OMAStatements.S_mo_253800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253800.main := by
  intro L _ σ hσ h2
  have hp : ∀ x : L, x + σ x ∈ OMA.S_mo_253800.plusSub σ := fun x => by
    change σ (x + σ x) = x + σ x
    rw [map_add, hσ, add_comm]
  have hm : ∀ x : L, x - σ x ∈ OMA.S_mo_253800.minusSub σ := fun x => by
    change σ (x - σ x) = -(x - σ x)
    rw [map_sub, hσ, neg_sub]
  refine ⟨?_, fun x => ⟨hp x, hm x, by abel⟩, ?_⟩
  · intro x hx hy
    change σ x = x at hx
    change σ x = -x at hy
    apply h2
    rw [two_zsmul]
    nth_rewrite 1 [← hx]
    rw [hy, neg_add_cancel]
  · intro f lam mu hl hmu
    have key : ∀ x : L, (2 : ℤ) • f x = (lam + mu) • x + (lam - mu) • σ x := fun x => by
      have h1 := hl _ (hp x)
      have h3 := hmu _ (hm x)
      rw [map_add] at h1
      rw [map_sub] at h3
      have h4 : (2 : ℤ) • f x = (f x + f (σ x)) + (f x - f (σ x)) := by abel
      rw [h4, h1, h3]
      module
    refine ⟨key, ?_⟩
    rintro ⟨x, hx⟩
    have he : Even (lam - mu) := by
      by_contra ho
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp ho
      apply hx (f x - (mu + k) • x - k • σ x)
      have hlam : lam = mu + 2 * k + 1 := by linarith
      rw [smul_sub, smul_sub, key x, hlam]
      module
    refine ⟨he, ?_⟩
    obtain ⟨k, hk⟩ := he
    refine ⟨mu + k, k, fun y => ?_⟩
    have hlam : lam = mu + 2 * k := by linarith
    apply sub_eq_zero.mp
    apply h2
    rw [smul_sub, key y, hlam]
    module
