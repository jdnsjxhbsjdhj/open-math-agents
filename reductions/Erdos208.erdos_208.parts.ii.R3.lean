import FormalConjectures.ErdosProblems.«208»

/-!
Splits the squarefree-gap upper bound across even (`n = 2 * k`) and odd (`n = 2 * k + 1`)
indices and recombines the vanishing error sequences by interleaving.
-/

namespace OMA.R_Erdos208_erdos_208_parts_ii_R3

open Filter Real Erdos208.erdos208

/-- Squarefree-gap upper bound along even indices `n = 2 * k`. -/
def H1 : Prop :=
  ∃ (c : ℕ → ℝ), c =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k in atTop,
    (s (2 * k + 1) - s (2 * k) : ℝ) ≤
      (1 + c k) * (π ^ 2 / 6) * log (s (2 * k)) / log (log (s (2 * k)))

/-- Squarefree-gap upper bound along odd indices `n = 2 * k + 1`. -/
def H2 : Prop :=
  ∃ (c : ℕ → ℝ), c =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k in atTop,
    (s (2 * k + 2) - s (2 * k + 1) : ℝ) ≤
      (1 + c k) * (π ^ 2 / 6) * log (s (2 * k + 1)) / log (log (s (2 * k + 1)))

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.parts.ii := by
  intro h1 h2
  obtain ⟨c1, hc1, hE⟩ := h1
  obtain ⟨c2, hc2, hO⟩ := h2
  classical
  let c : ℕ → ℝ := fun n => if Even n then c1 (n / 2) else c2 (n / 2)
  refine ⟨c, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff] at hc1 hc2 ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hc1 hε)
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hc2 hε)
    refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k) / 2 = k := by omega
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [c, hev, hdiv] using hN1 k (by omega)
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simpa [c, hnev, hdiv] using hN2 k (by omega)
  · obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hE
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hO
    refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k) / 2 = k := by omega
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [c, hev, hdiv] using hN1 k (by omega)
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simpa [c, hnev, hdiv] using hN2 k (by omega)

end OMA.R_Erdos208_erdos_208_parts_ii_R3
