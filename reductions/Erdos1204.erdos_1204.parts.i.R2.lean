import FormalConjectures.ErdosProblems.«1204»

/-!
Splits the asymptotic equivalence `A(k) ~ k log k` across even (`k = 2 * m`) and odd
(`k = 2 * m + 1`) admissible-set cardinalities.
-/

namespace OMA.R_Erdos1204_erdos_1204_parts_i_R2

open Filter Asymptotics Erdos1204

/-- Asymptotic equivalence along even `k = 2 * m`. -/
def H1 : Prop :=
  (fun m : ℕ ↦ (A (2 * m) : ℝ)) ~[atTop] fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) * Real.log (2 * m : ℕ)

/-- Asymptotic equivalence along odd `k = 2 * m + 1`. -/
def H2 : Prop :=
  (fun m : ℕ ↦ (A (2 * m + 1) : ℝ)) ~[atTop]
    fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) * Real.log (2 * m + 1 : ℕ)

theorem main : H1 → H2 → type_of% @Erdos1204.erdos_1204.parts.i := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold Asymptotics.IsEquivalent at h1 h2 ⊢
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 hc)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 hc)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun k hk => ?_⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simpa only [Pi.sub_apply] using hN1 m (by omega)
  · simpa only [Pi.sub_apply] using hN2 m (by omega)

end OMA.R_Erdos1204_erdos_1204_parts_i_R2
