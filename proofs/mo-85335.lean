import OMAStatements.S_mo_85335
import Mathlib

open OMA.S_mo_85335 in
theorem OMA.solution : type_of% @OMA.S_mo_85335.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ b f u ⟨c, t, hc, h0, h1⟩ hu ⟨μ, hμ⟩
    have hx : ∀ x : V, x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
      intro x
      have h := b.sum_repr x
      rw [Fin.sum_univ_two] at h
      exact h.symm
    have hβ : b.repr u 1 ≠ 0 := by
      intro h
      apply hu (b.repr u 0)
      have h2 := hx u
      rw [h, zero_smul, add_zero] at h2
      exact h2
    have hf : ∀ x : V, f x = c • x + (b.repr x 1 * t) • b 0 := by
      intro x
      have h2 : f x = f (b.repr x 0 • b 0 + b.repr x 1 • b 1) := congrArg f (hx x)
      have h3 : c • x = c • (b.repr x 0 • b 0 + b.repr x 1 • b 1) := congrArg (c • ·) (hx x)
      rw [h2, h3, map_add, map_smul, map_smul, h0, h1]
      module
    have e := hf u
    rw [hμ] at e
    have e1 := congrArg (fun v => b.repr v 1) e
    have e0 := congrArg (fun v => b.repr v 0) e
    simp at e1 e0
    have hmc : μ = c := by
      rcases e1 with h | h
      · exact h
      · exact absurd h hβ
    have ht : t = 0 := by
      rw [hmc] at e0
      have : b.repr u 1 * t = 0 := by linear_combination -e0
      exact (mul_eq_zero.mp this).resolve_left hβ
    refine ⟨c, fun x => ?_⟩
    rw [hf x, ht, mul_zero, zero_smul, add_zero]
  · intro K V _ _ _ b
    let g : V →ₗ[K] V := (b.coord 1).smulRight (b 0)
    have hg : ∀ x, g x = b.repr x 1 • b 0 := fun x => rfl
    have hgg : ∀ x, g (g x) = 0 := by
      intro x
      rw [hg (g x), hg x]
      simp
    have g0 : g (b 0) = 0 := by rw [hg]; simp
    have g1 : g (b 1) = b 0 := by rw [hg]; simp
    refine ⟨LinearMap.id + g, ?_, ⟨1, 1, one_ne_zero, ?_, ?_⟩, ?_⟩
    · refine Function.bijective_iff_has_inverse.mpr ⟨fun x => x - g x, ?_, ?_⟩
      · intro x
        simp [hgg]
      · intro x
        simp [hgg]
    · simp [g0]
    · simp [g1]
    · rintro ⟨c, hc⟩
      have h1 := hc (b 1)
      rw [LinearMap.add_apply, g1] at h1
      have h2 := congrArg (fun v => b.repr v 0) h1
      simp at h2
  · intro K _ _
    have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩
      simp only [shift, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      ring
    · rintro c ⟨x, y, z⟩
      simp only [shift, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, and_true]
      ring
    · rintro ⟨x, y, z⟩
      simp only [shift, Prod.mk.injEq, and_true]
      linear_combination z * h3
    · rintro ⟨x, y, z⟩
      simp only [shift, cubic]
      linear_combination (-(x ^ 2 * z) - x * z ^ 2) * h3
    · rintro ⟨x, y, z⟩ hc hg
      simp only [grad, Prod.mk_eq_zero] at hg
      simp only [cubic] at hc
      obtain ⟨a, -, d⟩ := hg
      have hz : z = 0 := by
        have : z ^ 2 = 0 := by linear_combination a + x ^ 2 * h3
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      subst hz
      have hy : y = 0 := by
        have : y ^ 2 = 0 := by linear_combination d
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      subst hy
      have hx : x = 0 := by
        have : x ^ 3 = 0 := by linear_combination -hc
        exact pow_eq_zero_iff (three_ne_zero) |>.mp this
      subst hx
      rfl
    · simp [cubic]
    · simp [Tangent, grad]
    · rintro ⟨c, hc⟩
      simp at hc
    · exact ⟨1, 0, one_ne_zero, by simp [shift], by simp [shift]⟩
    · simp [cubic]
    · rintro ⟨c, hc⟩
      simp [shift] at hc
