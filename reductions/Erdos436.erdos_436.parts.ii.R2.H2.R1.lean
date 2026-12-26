import OMAReductions.R_Erdos436_erdos_436_parts_ii_R2

namespace OMA.R_Erdos436_erdos_436_parts_ii_R2_H2_R1

open Filter Erdos436

/-- Finite-field input. Take discrete logarithms modulo gcd(k,p-1), then
embed that cyclic group in ZMod k by multiplying by k / gcd(k,p-1). -/
def H1 : Prop :=
  ∀ (k p : ℕ), 3 ≤ k → p.Prime → ∃ f : ℕ → ZMod k,
    (∀ a b : ℕ, 0 < a → 0 < b → a * b < p → f (a * b) = f a + f b) ∧
    (∀ a : ℕ, 0 < a → a < p → f a = 0 → IsPowerResidue k p a)

/-- Qualitative recurrence for one completely additive coloring. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∀ f : ℕ → ZMod k,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ i < 3, f (n + i) = 0

theorem main : H1 → H2 → OMA.R_Erdos436_erdos_436_parts_ii_R2.H2 := by
  classical
  intro fieldInput recurrence k hk ho
  letI : NeZero k := ⟨by omega⟩
  -- Each coloring has a finite certificate, either a failed equation or a run.
  have cert (f : ℕ → ZMod k) : ∃ B : ℕ, ∀ g : ℕ → ZMod k,
      (∀ j ≤ B, g j = f j) →
      (∀ a b : ℕ, 0 < a → 0 < b → a * b ≤ B → g (a * b) = g a + g b) →
      ∃ n : ℕ, 1 ≤ n ∧ n + 2 ≤ B ∧ ∀ i < 3, g (n + i) = 0 := by
    by_cases h : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b
    · obtain ⟨n, hn, hz⟩ := recurrence k hk ho f h
      refine ⟨n + 2, fun g he _ => ⟨n, hn, le_rfl, ?_⟩⟩
      intro i hi
      exact (he _ (by omega : n + i ≤ n + 2)).trans (hz i hi)
    · push Not at h
      obtain ⟨a, b, ha, hb, hne⟩ := h
      refine ⟨a * b + a + b, ?_⟩
      intro g he hg
      exfalso
      apply hne
      rw [← he (a * b) (by omega), ← he a (by omega), ← he b (by omega)]
      exact hg a b ha hb (by omega)
  choose B hB using cert
  let U (f : ℕ → ZMod k) := {g : ℕ → ZMod k | ∀ j ≤ B f, g j = f j}
  have op (f : ℕ → ZMod k) : IsOpen (U f) := by
    have eq : U f = ⋂ j ∈ Finset.range (B f + 1),
        {g : ℕ → ZMod k | g j = f j} := by
      ext g
      simp [U, Nat.lt_succ_iff]
    rw [eq]
    apply isOpen_biInter_finset
    intro j _
    change IsOpen ((fun g : ℕ → ZMod k => g j) ⁻¹' ({f j} : Set (ZMod k)))
    exact IsOpen.preimage (continuous_apply j) (isOpen_discrete _)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U op
    (fun f _ => Set.mem_iUnion.mpr ⟨f, fun _ _ => rfl⟩)
  refine ⟨s.sup B, ?_⟩
  filter_upwards [eventually_gt_atTop (s.sup B)] with p hp
  intro hprime
  obtain ⟨g, hg, hz⟩ := fieldInput k p hk hprime
  obtain ⟨f, hf, he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ g))
  have hlt : B f < p := lt_of_le_of_lt (Finset.le_sup hf) hp
  obtain ⟨n, hn, hnB, hr⟩ := hB f g he
    (fun a b ha hb hab => hg a b ha hb (lt_of_le_of_lt hab hlt))
  have run : ∀ i < 3, IsPowerResidue k p (n + i) :=
    fun i hi => hz _ (by omega) (by omega) (hr i hi)
  have hn' : n ≤ s.sup B := le_trans (by omega : n ≤ B f) (Finset.le_sup hf)
  exact le_trans (iInf₂_le n ⟨hn, run⟩ : r k 3 p ≤ (n : ℕ∞)) (by exact_mod_cast hn')

end OMA.R_Erdos436_erdos_436_parts_ii_R2_H2_R1
