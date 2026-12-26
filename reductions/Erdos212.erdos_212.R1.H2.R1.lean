import OMAReductions.R_Erdos212_erdos_212_R1

namespace OMA.R_Erdos212_erdos_212_R1_H2_R1

/-- A countable family of nondegenerate closed rational boxes refining every test disk.
One can enumerate rational centres and use half-width 1/(3k). -/
def H1 : Prop :=
  ∃ a b : ℕ → ℚ × ℚ,
    (∀ i : ℕ, (a i).1 < (b i).1 ∧ (a i).2 < (b i).2) ∧
    ∀ p q : ℚ, ∀ k : ℕ, 1 ≤ k → ∃ i : ℕ, ∀ x y : ℝ,
      (a i).1 ≤ x → x ≤ (b i).1 → (a i).2 ≤ y → y ≤ (b i).2 →
      (x - p) ^ 2 + (y - q) ^ 2 < 1 / (k : ℝ) ^ 2

/-- Finite rational feasibility. Fix the distance menus before receiving any
finite batch of edges and positive rational error tolerances. Only finitely
many coordinates of the assignment are inspected. -/
def H2 : Prop :=
  ∀ a b : ℕ → ℚ × ℚ, (∀ i : ℕ, (a i).1 < (b i).1 ∧ (a i).2 < (b i).2) →
    ∃ D : ℕ → ℕ → Finset ℚ,
    ∀ F : Finset (ℕ × ℕ × {e : ℚ // 0 < e}), ∃ z : ℕ → ℚ × ℚ,
      (∀ i : ℕ, a i ≤ z i ∧ z i ≤ b i) ∧
      ∀ t ∈ F, ∃ r ∈ D t.1 t.2.1,
        |((z t.1).1 - (z t.2.1).1)^2 + ((z t.1).2 - (z t.2.1).2)^2 - r^2| ≤ t.2.2.val

theorem main : H1 → H2 → OMA.R_Erdos212_erdos_212_R1.H2 := by
  rintro ⟨a, b, hab, hd⟩ h
  obtain ⟨D, hf⟩ := h a b hab
  let castPoint : ℚ × ℚ → ℝ × ℝ := fun p => (p.1, p.2)
  let K := Set.Icc (castPoint ∘ a) (castPoint ∘ b)
  have hk : IsCompact K := isCompact_Icc
  let E := ℕ × ℕ × {e : ℚ // 0 < e}
  let d : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i j z =>
    ((z i).1 - (z j).1)^2 + ((z i).2 - (z j).2)^2
  let C : E → Set (ℕ → ℝ × ℝ) := fun t =>
    ⋃ r ∈ D t.1 t.2.1, {z | |d t.1 t.2.1 z - (r : ℝ)^2| ≤ (t.2.2.val : ℝ)}
  have hc : ∀ t : E, IsClosed (C t) := by
    intro t
    apply isClosed_biUnion_finset
    intro r _
    unfold d
    exact isClosed_le (by fun_prop) continuous_const
  have hfin : ∀ F : Finset E, (K ∩ ⋂ t ∈ F, C t).Nonempty := by
    intro F
    obtain ⟨z, hz, he⟩ := hf F
    refine ⟨castPoint ∘ z, ⟨?_, ?_⟩, Set.mem_iInter₂.mpr ?_⟩
    · intro i
      exact ⟨Rat.cast_le.mpr (hz i).1.1, Rat.cast_le.mpr (hz i).1.2⟩
    · intro i
      exact ⟨Rat.cast_le.mpr (hz i).2.1, Rat.cast_le.mpr (hz i).2.2⟩
    · intro t ht
      obtain ⟨r, hr, hle⟩ := he t ht
      refine Set.mem_iUnion₂.mpr ⟨r, hr, ?_⟩
      simp only [Set.mem_setOf_eq, d, Function.comp_apply, castPoint]
      exact_mod_cast hle
  obtain ⟨z, hz, hall⟩ := hk.inter_iInter_nonempty C hc hfin
  refine ⟨fun i => (z i).1, fun i => (z i).2, ?_, ?_⟩
  · intro p q k hk'
    obtain ⟨i, hi⟩ := hd p q k hk'
    exact ⟨i, hi _ _ (hz.1 i).1 (hz.2 i).1 (hz.1 i).2 (hz.2 i).2⟩
  · intro i j
    let S := (fun r : ℚ => (r : ℝ)^2) '' (↑(D i j) : Set ℚ)
    have hs : IsClosed S := ((D i j).finite_toSet.image _).isClosed
    have hm : d i j z ∈ S := by
      rw [← hs.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨e, he, he'⟩ := exists_rat_btwn hε
      have ep : 0 < e := by exact_mod_cast he
      have ht := Set.mem_iInter.mp hall (i, j, ⟨e, ep⟩)
      obtain ⟨r, hr, hle⟩ := Set.mem_iUnion₂.mp ht
      exact ⟨(r : ℝ)^2, ⟨r, hr, rfl⟩, by rw [Real.dist_eq]; exact lt_of_le_of_lt hle he'⟩
    obtain ⟨r, _, hr⟩ := hm
    refine ⟨|r|, abs_nonneg _, ?_⟩
    rw [Rat.cast_abs, sq_abs]
    exact hr.symm

end OMA.R_Erdos212_erdos_212_R1_H2_R1
