import OMAStatements.S_mo_371075
import Mathlib

-- ID: mo-371075
-- UTC: 2026-12-25T12:16:28Z
-- SHA: 19edc093270cfcfc87c947de0bb3ad14e44dbde8
-- Model: GPT-6

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_371075.main := by
  classical
  intro N _ _ _ B sym H K _ hodge hK ι C meet ample orth p adj
  -- Transfer negativity to the orthogonal complement of K over the integers.
  have neg : ∀ D, B K D = 0 → D ≠ 0 → B D D < 0 := by
    intro D hd hn
    by_cases h : B H D = 0
    · exact hodge D h hn
    let E := B H K • D - B H D • K
    have he : B H E = 0 := by simp [E, mul_comm]
    have en : E ≠ 0 := by
      intro ez
      have hh := congrArg (B K) ez
      simp [E, hd, h, hK.ne'] at hh
    have lt := hodge E he en
    simp only [E, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, sym D K, hd] at lt
    by_contra! hdd
    nlinarith only [lt, mul_nonneg (sq_nonneg (B H K)) hdd,
      mul_nonneg (sq_nonneg (B H D)) hK.le]
  have sp : Submodule.span ℤ (Set.range C) ≤ LinearMap.ker (B K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact orth i
  have sq : ∀ i, B (C i) (C i) = -2 ∧ p i = 0 := by
    intro i
    have hn : C i ≠ 0 := by
      intro hi
      simpa [hi] using ample i
    have := neg _ (orth i) hn
    specialize adj i
    rw [orth] at adj
    omega
  -- Absolute values preserve diagonal terms and can only increase cross terms.
  have li : LinearIndependent ℤ C := by
    apply linearIndependent_iff'.mpr
    intro s f hf i hi
    by_contra hfi
    let D := ∑ j ∈ s, |f j| • C j
    have pos : 0 < B H D := by
      simp only [D, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (abs_nonneg _) (ample j).le)
        ⟨i, hi, mul_pos (abs_pos.mpr hfi) (ample i)⟩
    have dn : D ≠ 0 := by intro e; simp [e] at pos
    have dk : B K D = 0 := by simp [D, map_sum, orth]
    have ge : B (∑ j ∈ s, f j • C j) (∑ j ∈ s, f j • C j) ≤ B D D := by
      simp only [D, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simp only [← mul_assoc, ← abs_mul]
      by_cases e : a = b
      · subst b
        rw [abs_of_nonneg (mul_self_nonneg _)]
      · exact mul_le_mul_of_nonneg_right (le_abs_self _) (meet b a (Ne.symm e))
    rw [hf, map_zero] at ge
    exact (neg D dk dn).not_ge ge
  refine ⟨sq, ?_, li, ?_, fun D hD => neg D (sp hD)⟩
  · intro i j hij
    have nz : C i + C j ≠ 0 := by
      intro e
      have h := congrArg (B H) e
      rw [map_add, map_zero] at h
      exact (add_pos (ample i) (ample j)).ne' h
    have h := neg _ (by rw [map_add, orth, orth, add_zero]) nz
    simp only [map_add, LinearMap.add_apply, (sq i).1, (sq j).1,
      sym (C j) (C i)] at h
    have := meet i j hij
    omega
  · have : Finite ι := li.finite
    let _ := Fintype.ofFinite ι
    let v : Option ι → N := fun t => Option.elim t K C
    have extli : LinearIndependent ℤ v := by
      apply Fintype.linearIndependent_iff.mpr
      intro g hg
      rw [Fintype.sum_option] at hg
      change g none • K + ∑ i, g (some i) • C i = 0 at hg
      have hk := congrArg (B K) hg
      have h0 : g none = 0 := by
        simpa [map_sum, orth, smul_eq_mul, hK.ne'] using hk
      rw [h0, zero_smul, zero_add] at hg
      rintro (_ | i)
      · exact h0
      · exact Fintype.linearIndependent_iff.mp li (fun j => g (some j)) hg i
    exact ⟨inferInstance, by simpa [Nat.card_eq_fintype_card] using
      extli.fintype_card_le_finrank⟩
