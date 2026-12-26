import FormalConjectures.ErdosProblems.«463»

/-!
Splits Erdős Problem 463 across even (`n = 2 * k`) and odd (`n = 2 * k + 1`) cutoffs
and recombines the diverging shift functions by parity interleaving.
-/

namespace OMA.R_Erdos463_erdos_463_R3

open Filter

/-- Composite-witness shift function along even cutoffs `n = 2 * k`. -/
def H1 : Prop :=
  ∃ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop),
    ∀ᶠ k in atTop,
      ∃ m, m.Composite ∧
        2 * k + f k < m ∧ m < 2 * k + m.minFac

/-- Composite-witness shift function along odd cutoffs `n = 2 * k + 1`. -/
def H2 : Prop :=
  ∃ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop),
    ∀ᶠ k in atTop,
      ∃ m, m.Composite ∧
        (2 * k + 1) + f k < m ∧ m < (2 * k + 1) + m.minFac

theorem main : H1 → H2 → type_of% @Erdos463.erdos_463 := by
  intro h1 h2
  obtain ⟨f1, hf1, hE⟩ := h1
  obtain ⟨f2, hf2, hO⟩ := h2
  classical
  let f : ℕ → ℕ := fun n => if Even n then f1 (n / 2) else f2 (n / 2)
  refine ⟨f, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop] at hf1 hf2 ⊢
    intro b
    obtain ⟨N1, hN1⟩ := hf1 b
    obtain ⟨N2, hN2⟩ := hf2 b
    refine ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k) / 2 = k := by omega
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [f, hev, hdiv] using hN1 k (by omega)
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simpa [f, hnev, hdiv] using hN2 k (by omega)
  · obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hE
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hO
    refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k) / 2 = k := by omega
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [f, hev, hdiv] using hN1 k (by omega)
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simpa [f, hnev, hdiv] using hN2 k (by omega)

end OMA.R_Erdos463_erdos_463_R3
