import OMAReductions.R_Erdos568_erdos_568_R1

/-!
# Exact Discharge of `k ≤ 1` and Small-Order Split (`k = 2` vs. `3 ≤ k`) for `Erdos568.erdos_568.R1.H2`

Unconditionally discharges `k = 0` and `k = 1` with `C₀ = 1`:
- For `k = 0`, `Fin.elim0` embeds `G` into any graph `C` vacuously.
- For `k = 1`, if `n = 0` then `Fin.elim0` embeds `H` into the complement of `C`; if `1 ≤ n`,
  the minimum-degree hypothesis `∀ v, ∃ w, H.Adj v w` produces at least one ordered edge
  `p.1 < p.2 ∧ H.Adj p.1 p.2`, so `1 ≤ 1 * |E(H)|` and the constant map `fun _ => ⟨0, _⟩`
  injectively embeds the edgeless 1-vertex graph `G` into `C`.

Splits the remaining cases `2 ≤ k` cleanly into:
- `H1`: 2-vertex graphs `k = 2`;
- `H2`: graphs of order `3 ≤ k`.
-/

namespace OMA.R_Erdos568_erdos_568_R1_H2_R2

open scoped Classical

/-- Two-vertex Ramsey linearity (`k = 2`). -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 2)),
    (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin 2 → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
    (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin 2 → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
        (∃ f : Fin 2 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

/-- Graphs of order `3 ≤ k`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), 3 ≤ k →
    (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
    (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
        (∃ f : Fin k → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
          Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

theorem main : H1 → H2 → OMA.R_Erdos568_erdos_568_R1.H2 := by
  classical
  intro h1 h2 k G hT hK
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨1, le_rfl, fun _ _ _ _ =>
      Or.inl ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, le_rfl, fun n H hmin C => ?_⟩
      by_cases hn0 : n = 0
      · subst hn0
        exact Or.inr ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      · have hpos : 0 < (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
          obtain ⟨w, hw⟩ := hmin ⟨0, by omega⟩
          have hne : (⟨0, by omega⟩ : Fin n) ≠ w := H.ne_of_adj hw
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Finset.card_pos.mpr ⟨(⟨0, by omega⟩, w),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hw⟩⟩
          · exact Finset.card_pos.mpr ⟨(w, ⟨0, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hw.symm⟩⟩
        refine Or.inl ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b, fun u v huv => ?_⟩
        exact absurd (Subsingleton.elim u v ▸ huv) (G.loopless.irrefl v)
    · by_cases hk2 : k = 2
      · subst hk2
        exact h1 G hT hK
      · exact h2 k G (by omega) hT hK

end OMA.R_Erdos568_erdos_568_R1_H2_R2
