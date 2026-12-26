import FormalConjectures.ErdosProblems.«626»

/-!
Unconditionally discharges `m ≤ 2` using `Erdos626.h_of_le_two` (yielding `log n / log n = 1 → 1`),
and splits `3 ≤ m` across odd (`H1`) and even (`H2`) girth thresholds.
-/

namespace OMA.R_Erdos626_erdos_626_parts_ii_R3

open Filter Erdos626
open scoped Topology

/-- Odd girth thresholds `3 ≤ m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → Odd m → ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (h m n : ℝ) / Real.log n) atTop (𝓝 L)

/-- Even girth thresholds `4 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (h m n : ℝ) / Real.log n) atTop (𝓝 L)

theorem main : H1 → H2 → type_of% @Erdos626.erdos_626.parts.ii := by
  intro h1 h2 m
  by_cases hm2 : m ≤ 2
  · refine ⟨1, ?_⟩
    refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := (1 : ℝ)))
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
    dsimp only
    rw [Erdos626.h_of_le_two m n hm2]
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact (div_self hlog_pos.ne').symm
  · rcases Nat.even_or_odd m with hev | hodd
    · have ⟨_m_eo, _hm_eo⟩ := hev
      exact h2 m (by omega) hev
    · have ⟨_m_eo, _hm_eo⟩ := hodd
      exact h1 m (by omega) hodd

end OMA.R_Erdos626_erdos_626_parts_ii_R3
