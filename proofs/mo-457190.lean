import OMAStatements.S_mo_457190


theorem OMA.solution : type_of% @OMA.S_mo_457190.main := by
  intro a ha
  refine ⟨fun x y hxy => Real.exp_lt_exp.mpr (by nlinarith), fun x y => ?_⟩
  rw [mul_add, Real.exp_add]

namespace OMA.S_mo_457190.Law

variable {I : Type*} {f : I → ℝ → ℝ}

theorem test_iff (hf : ∀ i, StrictMono (f i)) (K : ℝ → ℝ → ℝ) :
    Test f K ↔ ∃ b c, ∀ x y, K x y = f b x * f c y := by
  constructor
  · rintro ⟨hd, hk, b, c, hbc, hu, hv⟩
    refine ⟨b, c, fun x y => mul_left_cancel₀ hd.ne' ?_⟩
    rw [hk, ← hu, ← hv, ← hbc]
    ring
  · rintro ⟨b, c, hk⟩
    have hu (x) : scale (f c) * f b x = u K x := by
      simp only [u, scale, hk]
      ring
    have hv (y) : scale (f b) * f c y = v K y := by
      simp only [v, scale, hk]
      ring
    have hd : scale (f b) * scale (f c) = delta K := by
      unfold delta scale
      rw [← hu, ← hu]
      unfold scale
      ring
    refine ⟨?_, ?_, b, c, hd, hu, hv⟩
    · rw [← hd]
      exact mul_pos (sub_pos.mpr (hf b zero_lt_one)) (sub_pos.mpr (hf c zero_lt_one))
    · intro x y
      rw [hk, ← hd, ← hu, ← hv]
      ring

/-- All common laws, with no continuity or common-image assumption. -/
theorem admits_iff (hf : ∀ i, StrictMono (f i)) (o : I) (F : ℝ → ℝ → ℝ) :
    Admits f F ↔ ∃ i j, F = candidate f o i j ∧
      ∀ a, Test f (fun x y => f a (candidate f o i j x y)) := by
  constructor
  · intro h
    obtain ⟨i, j, hij⟩ := h o
    have he : F = candidate f o i j := by
      funext x y
      unfold candidate
      rw [← hij, Function.leftInverse_invFun (hf o).injective]
    refine ⟨i, j, he, fun a => ?_⟩
    rw [← he, test_iff hf]
    exact h a
  · rintro ⟨i, j, rfl, ht⟩ a
    exact (test_iff hf _).mp (ht a)

theorem exists_iff (hf : ∀ i, StrictMono (f i)) (o : I) :
    (∃ F, Admits f F) ↔ ∃ i j, ∀ a, Test f (fun x y => f a (candidate f o i j x y)) := by
  simp_rw [admits_iff hf o]
  exact ⟨by rintro ⟨_, i, j, _, h⟩; exact ⟨i, j, h⟩,
    by rintro ⟨i, j, h⟩; exact ⟨_, i, j, rfl, h⟩⟩

end OMA.S_mo_457190.Law
