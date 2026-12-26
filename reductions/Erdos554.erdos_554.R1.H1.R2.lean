import OMAReductions.R_Erdos554_erdos_554_R1

namespace OMA.R_Erdos554_erdos_554_R1_H1_R2
open Filter SimpleGraph
open scoped Topology

/-- A finite forcing problem. A possible route is to find a set of size
R_k avoiding four of the k+4 colours in any cycle-free colouring.
The linear cost for deleting four colours is the new conjectural input. -/
def H1 : Prop := ∀ n : ℕ, n = 2 ∨ n = 3 → ∃ D : ℕ, ∀ᶠ k : ℕ in atTop,
  ∀ C : TopEdgeLabeling
    (Fin (D * (k + 4) * multicolourGraphRamsey k (cycleGraph (2 * n + 1))))
    (Fin (k + 4)), ∃ i, (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i)

/-- The triangle construction estimate, shared with the long-cycle argument. -/
def H2 : Prop := ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
  (c * (k : ℝ) ^ (1 / 3 : ℝ) / Real.log k) ^ k ≤
    (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)

/-- Absorb the finitely many initial values in a single exponential base. -/
lemma growth (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ᶠ k : ℕ in atTop, f (k + 4) ≤ d * (↑(k + 4) : ℝ) * f k) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ k : ℕ, 1 ≤ k →
      f k ≤ a ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 4 : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨b, hb⟩ := ((Set.finite_Iic (N + 4)).image f).bddAbove
  let a := max 1 (max b d)
  have ha : 1 ≤ a := le_max_left _ _
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  refine ⟨a, ha0, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    by_cases hs : k ≤ N + 4
    · have hfb : f k ≤ b := hb ⟨k, hs, rfl⟩
      have hba : b ≤ a := (le_max_left b d).trans (le_max_right _ _)
      exact (hfb.trans hba).trans ((le_self_pow₀ ha (by omega : k ≠ 0)).trans
        (le_mul_of_one_le_right (pow_nonneg ha0 _)
          (Real.one_le_rpow hk' (by positivity))))
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 4 := ⟨k - 4, by omega⟩
    have hda : d ≤ a := (le_max_right b d).trans (le_max_right _ _)
    have hd4 : d ≤ a ^ 4 := hda.trans (le_self_pow₀ ha (by decide))
    have hp : (j : ℝ) ^ ((j : ℝ) * (1 / 4 : ℝ)) ≤
        (↑(j + 4) : ℝ) ^ ((j : ℝ) * (1 / 4 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : j ≤ j + 4))
        (by positivity)
    refine (hN j (by omega)).trans ?_
    calc
      _ ≤ a ^ 4 * (↑(j + 4) : ℝ) *
          (a ^ j * (↑(j + 4) : ℝ) ^ ((j : ℝ) * (1 / 4 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hd4 (by positivity))
          ((ih j (by omega) (by omega)).trans
            (mul_le_mul_of_nonneg_left hp (pow_nonneg ha0 _))) (hf j) (by positivity)
      _ = _ := by
        rw [pow_add, show (↑(j + 4) : ℝ) * (1 / 4 : ℝ) =
          (j : ℝ) * (1 / 4 : ℝ) + 1 by push_cast; ring,
          Real.rpow_add (by positivity : (0 : ℝ) < ↑(j + 4)), Real.rpow_one]
        ring

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_R1.H1 := by
  intro hcycle htriangle n hn
  obtain ⟨D, hD⟩ := hcycle n hn
  obtain ⟨c, hc, hl⟩ := htriangle
  let f := fun k : ℕ => (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ)
  have hf : ∀ k, 0 ≤ f k := fun _ => Nat.cast_nonneg _
  have step : ∀ᶠ k : ℕ in atTop, f (k + 4) ≤ (D : ℝ) * ↑(k + 4) * f k := by
    filter_upwards [hD] with k hk
    have hu : multicolourGraphRamsey (k + 4) (cycleGraph (2 * n + 1)) ≤
        D * (k + 4) * multicolourGraphRamsey k (cycleGraph (2 * n + 1)) :=
      Nat.sInf_le hk
    dsimp [f]
    exact_mod_cast hu
  obtain ⟨a, ha, hu⟩ := growth f hf D (Nat.cast_nonneg _) step
  apply Bound554.ratio_tendsto_zero_of_power_log_bounds _ _
    (r := 1 / 4) (s := 1 / 3) ha hc (by norm_num)
  filter_upwards [hl, eventually_ge_atTop 1] with k hk hk'
  exact ⟨hf k, hu k hk', hk⟩

end OMA.R_Erdos554_erdos_554_R1_H1_R2
