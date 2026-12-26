import OMAStatements.S_mo_96739

open OMA.S_mo_96739

theorem OMA.solution : type_of% @OMA.S_mo_96739.main := by
  have dir : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (G : ℕ → Subalgebra ℝ B), Monotone G →
      (∀ y, ∃ l, y ∈ G l) → ∀ s : Finset B, ∃ l, (s : Set B) ⊆ G l := by
    intro B _ _ G mono ex s
    choose l hl using ex
    exact ⟨s.sup l, fun y hy => mono (Finset.le_sup (Finset.mem_coe.mp hy)) (hl y)⟩
  have mono : Monotone level := fun a b h =>
    MvPolynomial.supported_mono (Set.Iio_subset_Iio h)
  have exh : ∀ x : P, ∃ l, x ∈ level l := by
    intro x
    refine ⟨x.vars.sup id + 1, ?_⟩
    rw [level, MvPolynomial.mem_supported]
    intro i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  refine ⟨?_, ?_, mono, exh, ?_, ?_, ?_⟩
  · intro A B _ _ _ _ F G hm ex k hfg f
    obtain ⟨s, hs⟩ := hfg
    classical
    obtain ⟨l, hl⟩ := dir B G hm ex (s.image f)
    refine ⟨l, ?_⟩
    rw [← hs, AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    simpa using hl
  · intro A _ _ F hm ex k hfg D
    obtain ⟨s, hs⟩ := hfg
    classical
    obtain ⟨l, hl⟩ := dir A F hm ex (s ∪ s.image D)
    refine ⟨l, fun x hx => ?_⟩
    rw [← hs] at hx
    have hsl : ∀ y ∈ s, y ∈ F l := fun y hy => hl (by simp [hy])
    have hD : ∀ y ∈ s, D y ∈ F l := fun y hy =>
      hl (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem D hy)))
    have key : x ∈ F l ∧ D x ∈ F l := by
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact ⟨hsl y hy, hD y hy⟩
      | algebraMap c =>
        refine ⟨(F l).algebraMap_mem c, ?_⟩
        rw [D.map_algebraMap]
        exact (F l).zero_mem
      | add y z _ _ hy hz =>
        refine ⟨(F l).add_mem hy.1 hz.1, ?_⟩
        rw [map_add]; exact (F l).add_mem hy.2 hz.2
      | mul y z _ _ hy hz =>
        refine ⟨(F l).mul_mem hy.1 hz.1, ?_⟩
        rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        exact (F l).add_mem ((F l).mul_mem hy.1 hz.2) ((F l).mul_mem hz.1 hy.2)
    exact key.2
  · intro k
    classical
    refine ⟨(Finset.range k).image MvPolynomial.X, ?_⟩
    rw [level, MvPolynomial.supported_eq_adjoin_X]
    simp
  · intro s
    refine ⟨MvPolynomial.rename s, fun k l => ?_⟩
    rw [MvPolynomial.rename_X, level, MvPolynomial.mem_supported, MvPolynomial.vars_X]
    simp
  · intro u
    refine ⟨MvPolynomial.mkDerivation ℝ u, fun k => MvPolynomial.mkDerivation_X ℝ u k, ?_⟩
    intro D hD
    apply MvPolynomial.derivation_ext
    intro k
    rw [hD, MvPolynomial.mkDerivation_X]
