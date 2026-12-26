import FormalConjectures.ErdosProblems.«726»

/-!
Splits the asymptotic equivalence in Erdős Problem 726 across even and odd integers
`n = 2 * k` and `n = 2 * k + 1`.
-/

namespace OMA.R_Erdos726_erdos_726_R2

open Nat Filter Finset
open scoped Topology Asymptotics

/-- Asymptotic equivalence along even integers. -/
def H1 : Prop :=
  (fun k : ℕ ↦ ∑ p ∈ (range (2 * k + 1)).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) / 2 < (((2 * k) % p : ℕ) : ℝ)),
    (1 : ℝ) / (p : ℝ))
  ~[atTop] (fun k : ℕ ↦ Real.log (Real.log ((2 * k : ℕ) : ℝ)) / 2)

/-- Asymptotic equivalence along odd integers. -/
def H2 : Prop :=
  (fun k : ℕ ↦ ∑ p ∈ (range (2 * k + 2)).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) / 2 < (((2 * k + 1) % p : ℕ) : ℝ)),
    (1 : ℝ) / (p : ℝ))
  ~[atTop] (fun k : ℕ ↦ Real.log (Real.log ((2 * k + 1 : ℕ) : ℝ)) / 2)

theorem main : H1 → H2 → type_of% @Erdos726.erdos_726 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold Asymptotics.IsEquivalent at h1 h2 ⊢
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 hc)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 hc)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simpa only [Pi.sub_apply] using hN1 k (by omega)
  · simpa only [Pi.sub_apply] using hN2 k (by omega)

end OMA.R_Erdos726_erdos_726_R2
