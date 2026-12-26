import FormalConjectures.ErdosProblems.«1114»

open Finset Polynomial

theorem OMA.solution : type_of% @Erdos1114.erdos_1114.variants.rolle := by
  intro N a d t f g r
  choose c u v using fun k : Fin N =>
    exists_hasDerivAt_eq_zero (a := a + d * k) (b := a + d * (k + 1))
      (by linarith) f.continuous.continuousOn
      (by rw [r k k.2.le, ← Nat.cast_succ, r (k + 1) k.2]) fun x _ ↦ f.hasDerivAt x
  have s {k : ℕ} {x : ℝ} (m : x ∈ Set.Ioo (a+d*k) (a+d*(k+1))) :
      ⌊(x-a)/d⌋₊ = k := Nat.floor_eq_on_Ico k _ ⟨(le_div_iff₀ t).2 (by linarith [m.1]),
        (div_lt_iff₀ t).2 (by linarith [m.2])⟩
  have i : Function.Injective c := fun i j h ↦ Fin.ext (by rw [← s (u i), ← s (u j), h])
  have w : f.derivative ≠ 0 := by simp [g]
  have e : univ.image c = f.derivative.roots.toFinset :=
    eq_of_subset_of_card_le (by simpa [subset_iff, mem_roots w] using v) <| by
      simpa [card_image_of_injective _ i, natDegree_derivative, g] using
        (Multiset.toFinset_card_le _).trans (card_roots' f.derivative)
  simp [Finset.ext_iff, mem_roots w] at e
  refine ⟨fun k hk ↦ ⟨_, ⟨u ⟨k, hk⟩, v _⟩, fun y ⟨l, z⟩ ↦ ?_⟩, fun x m ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := (e _).2 z
    exact congrArg c (Fin.ext ((s (u j)).symm.trans (s l)))
  · obtain ⟨k, rfl⟩ := (e _).2 m
    exact ⟨k, k.2, u k⟩
