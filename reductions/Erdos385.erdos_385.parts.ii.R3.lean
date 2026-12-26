import FormalConjectures.ErdosProblems.«385»

/-!
Splits the divergence `F n - n → ∞` across even (`n = 2 * k`) and odd (`n = 2 * k + 1`) inputs.
-/

namespace OMA.R_Erdos385_erdos_385_parts_ii_R3

open Filter Erdos385

/-- Divergence along even inputs `n = 2 * k`. -/
def H1 : Prop :=
  atTop.Tendsto (fun k : ℕ ↦ F (2 * k) - 2 * k) atTop

/-- Divergence along odd inputs `n = 2 * k + 1`. -/
def H2 : Prop :=
  atTop.Tendsto (fun k : ℕ ↦ F (2 * k + 1) - (2 * k + 1)) atTop

theorem main : H1 → H2 → type_of% @Erdos385.erdos_385.parts.ii := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Filter.tendsto_atTop_atTop] at h1 h2 ⊢
  intro b
  obtain ⟨N1, hN1⟩ := h1 b
  obtain ⟨N2, hN2⟩ := h2 b
  refine ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_Erdos385_erdos_385_parts_ii_R3
