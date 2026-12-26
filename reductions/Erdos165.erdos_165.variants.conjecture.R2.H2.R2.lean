import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R2

open Filter SimpleGraph

/-- The average-degree Shearer estimate in the large-order regime.
Here the mean degree d must be at least k to the power 1-o(1)
by the elementary greedy bound, so log d can be replaced by log k
up to a relative error. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → G.IndepSetFree k →
      (k : ℝ)^2 ≤ ((n : ℝ) + 1) * (2 * Real.log k) →
      (((n : ℝ) + 1) * (2 * Real.log k))^2 ≤
        (1 + ε) * k * (4 * (∑ x : Fin n, ((G.neighborSet x).ncard : ℝ)) * Real.log k)

/-- A sparsity conjecture for critical graphs with disjoint witnesses.
Only the regime of mean degree above k/2 needs this additional input. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → G.IndepSetFree k →
      (∀ x y : Fin n, G.Adj x y → ∃ U : Finset (Fin n),
    U.card = k ∧ x ∈ U ∧ y ∈ U ∧
    ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      (∀ S : Finset (Fin n), G.IsIndepSet S →
        ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T) →
      (n : ℝ) * k < 2 * (∑ x : Fin n, ((G.neighborSet x).ncard : ℝ)) →
      4 * (∑ x : Fin n, ((G.neighborSet x).ncard : ℝ)) * Real.log k ≤ (1 + ε) * (k : ℝ)^3

lemma critical_of_minimal {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hm : Minimal (fun H : SimpleGraph (Fin n) ↦ H.IndepSetFree k) G) :
    (∀ x y : Fin n, G.Adj x y → ∃ U : Finset (Fin n),
    U.card = k ∧ x ∈ U ∧ y ∈ U ∧
    ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
  intro x y hxy
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => G.Adj a b ∧ ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))
    symm := by
      constructor
      rintro a b ⟨h, hn⟩
      exact ⟨h.symm, by tauto⟩
    loopless := by
      constructor
      exact fun a h => h.1.ne rfl }
  have hle : F ≤ G := fun _ _ h => h.1
  have hn : ¬ F.IndepSetFree k := by
    intro hf
    have he := hm.eq_of_le hf hle
    have h : F.Adj x y := he.symm ▸ hxy
    exact h.2 (.inl ⟨rfl, rfl⟩)
  simp only [IndepSetFree, not_forall, not_not] at hn
  obtain ⟨U, hu⟩ := hn
  have unique : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a ha b hb hab
    exact of_not_not fun h => hu.isIndepSet ha hb hab.ne ⟨hab, h⟩
  have both : x ∈ U ∧ y ∈ U := by
    by_contra h
    refine hm.prop U ⟨?_, hu.card_eq⟩
    intro a ha b hb _ hab
    rcases unique a ha b hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h ⟨ha, hb⟩
    · exact h ⟨hb, ha⟩
  exact ⟨U, hu.card_eq, both.1, both.2, unique⟩

theorem main : H1 → H2 → OMA.R_Erdos165_erdos_165_variants_conjecture_R2.H2 := by
  intro hs hd ε he
  filter_upwards [hs ε he, hd ε he, eventually_ge_atTop (2 : ℕ)] with k hs' hd' hk
  intro n G ht hm hw
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl := Real.log_pos hk'
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * Real.log k)]
  by_contra! h
  have base : (k : ℝ)^2 ≤ ((n : ℝ) + 1) * (2 * Real.log k) := by
    exact le_trans (by nlinarith [mul_nonneg he.le (sq_nonneg (k : ℝ))] :
      (k : ℝ)^2 ≤ (1 + ε) * (k : ℝ)^2) h.le
  have bound := hs' n G ht hm.prop base
  have dense : (n : ℝ) * k < 2 * (∑ x : Fin n, ((G.neighborSet x).ncard : ℝ)) := by
    by_contra! low
    have aux := mul_le_mul_of_nonneg_left low
      (show 0 ≤ (1 + ε) * (k : ℝ) * (2 * Real.log k) by positivity)
    have gap := mul_lt_mul_of_pos_left h
      (show 0 < ((n : ℝ) + 1) * (2 * Real.log k) by positivity)
    linarith only [bound, aux, gap, show 0 < (1 + ε) * (k : ℝ)^2 * (2 * Real.log k) by positivity]
  have cap := hd' n G ht hm.prop (critical_of_minimal hm) hw dense
  have aux := mul_le_mul_of_nonneg_left cap
    (show 0 ≤ (1 + ε) * (k : ℝ) by positivity)
  have gap := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)
  linarith only [bound, aux, gap]

end OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R2
