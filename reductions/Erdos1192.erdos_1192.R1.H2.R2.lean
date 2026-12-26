import OMAReductions.R_Erdos1192_erdos_1192_R1

namespace OMA.R_Erdos1192_erdos_1192_R1_H2_R2

open Erdos1192 Filter Finset
open scoped Topology

-- Locality follows by bounding each coordinate by the sum of the tuple.
def H1 : Prop :=
  ∀ (A B : Set ℕ) (r n : ℕ), (∀ k ≤ n, k ∈ A ↔ k ∈ B) →
    f_r A r n = f_r B r n

-- Finite feasibility. Only the threshold and energy constant must be uniform.
-- The witnesses for distinct horizons need not agree anywhere.
def H2 : Prop :=
  ∀ r ≥ 3, ∃ N C : ℕ, ∀ L : ℕ, ∃ S : Finset ℕ, S ⊆ range (L + 1) ∧
    ∀ x ≤ L, N ≤ x → 0 < f_r (↑S) r x ∧
      (∑ n ∈ range (x + 1), f_r (↑S) r n ^ 2) ≤ C * x

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R1.H2 := by
  classical
  intro localize finiteBasis r hr
  obtain ⟨N, C, h⟩ := finiteBasis r hr
  choose S hS using h
  let bits : ℕ → ℕ → Fin 2 := fun L k => if k ∈ S L then 1 else 0
  obtain ⟨b, φ, hφ, hb⟩ := CompactSpace.tendsto_subseq bits
  let A : Set ℕ := {k | b k = 1}
  have bound (x : ℕ) (hx : N ≤ x) :
      0 < f_r A r x ∧ (∑ n ∈ range (x + 1), f_r A r n ^ 2) ≤ C * x := by
    have agree : ∀ᶠ j in atTop, ∀ k ∈ range (x + 1), bits (φ j) k = b k := by
      apply (eventually_all_finset _).2
      intro k _
      exact (tendsto_pi_nhds.mp hb k).eventually (isOpen_discrete {b k} |>.mem_nhds rfl)
    obtain ⟨j, hj, hj'⟩ := (agree.and (eventually_ge_atTop x)).exists
    have eqn (n : ℕ) (hn : n ≤ x) : f_r A r n = f_r (↑(S (φ j))) r n := by
      apply localize
      intro k hk
      change b k = 1 ↔ k ∈ S (φ j)
      rw [← hj k (mem_range.mpr (by omega))]
      simp [bits]
    obtain ⟨hp, he⟩ := (hS (φ j)).2 x (hj'.trans (hφ.id_le j)) hx
    rw [eqn x le_rfl]
    refine ⟨hp, le_trans (le_of_eq (sum_congr rfl ?_)) he⟩
    intro n hn
    rw [eqn n (Nat.le_of_lt_succ (mem_range.mp hn))]
  refine ⟨A, ?_, Asymptotics.isBigO_iff.mpr ⟨(C : ℝ), ?_⟩⟩
  · filter_upwards [eventually_ge_atTop N] with x hx using (bound x hx).1
  · filter_upwards [eventually_ge_atTop N] with x hx
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    rw [abs_of_nonneg (by positivity : 0 ≤ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2)]
    exact_mod_cast (bound x hx).2

end OMA.R_Erdos1192_erdos_1192_R1_H2_R2
