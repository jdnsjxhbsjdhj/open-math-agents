import OMAStatements.S_mo_417135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417135.main := by
  refine ⟨fun ι V _ _ B c f hB h2 hint hinv =>
    ⟨fun h => ?_, fun h i => h.1 _ (Submodule.subset_span ⟨i, rfl⟩)⟩, fun n hn k => ?_⟩
  · have A : ∀ g : V →ₗ[ℝ] ℝ, (∀ i, ∃ m : ℤ, g (c i) = m) →
        ∀ v ∈ Submodule.span ℤ (Set.range c), ∃ m : ℤ, g v = m := fun g h v hv =>
      Submodule.span_induction (fun | _, ⟨i, rfl⟩ => h i) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simp [ha, hb]⟩)
        (fun n _ _ ⟨a, ha⟩ => ⟨n * a, by simp [ha]⟩) hv
    have hI : ∀ u ∈ Submodule.span ℤ (Set.range c), ∀ v ∈ Submodule.span ℤ (Set.range c),
        ∃ m : ℤ, B u v = m := fun u hu v hv => A (B.flip v) (fun i => by
      obtain ⟨m, hm⟩ := h i
      obtain ⟨n, hn⟩ := A (f i) (hint · i) v hv
      use n * m
      have := hinv i (c i) v
      simp [h2, hm, hn] at this ⊢
      linarith) u hu
    exact ⟨fun v hv => Submodule.span_induction (fun | _, ⟨i, rfl⟩ => h i) ⟨0, by simp⟩
      (fun x y hx hy ⟨a, ha⟩ ⟨b, hb⟩ => let ⟨d, hd⟩ := hI x hx y hy
        ⟨a + b + d, by simp [ha, hb, hd, hB.eq y x]; ring⟩)
      (fun n _ _ ⟨a, ha⟩ => ⟨n * n * a, by simp [ha]; ring⟩) hv, hI⟩
  · have ht : ∀ i j : Fin n, i ≠ j → ((Matrix.single i i (1 : ℝ) - Matrix.single j j 1) *
        (Matrix.single i i 1 - Matrix.single j j 1)).trace = 2 := fun i j hij => by
      norm_num [sub_mul, mul_sub, hij, hij.symm]
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    exact ⟨fun h => let ⟨m, hm⟩ := h _ _ hne; ⟨m, by rw [ht _ _ hne] at hm; linarith⟩,
      fun ⟨m, hm⟩ i j hij => ⟨m, by rw [ht i j hij, hm, mul_comm]⟩⟩
