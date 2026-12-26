import OMAStatements.S_mo_156965
import Mathlib

open OMA.S_mo_156965

theorem OMA.solution : type_of% @OMA.S_mo_156965.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Real codimension-2 sphere bubbling identity
    intro m g1 g2 n1 n2 c1a c1b
    unfold gwVdim; ring
  · -- (2) Multiple-cover virtual dimension jump >= 2 (real)
    intro m d c1 hd hc1
    unfold gwVdim; nlinarith
  · -- (3) Semi-positivity: CY, Fano/monotone, and automatic for dim_R <= 6
    intro H m ω c1
    exact ⟨fun h0 A _ _ => by rw [h0 A],
      fun hfano A hω _ => (hfano A hω).le,
      fun hm A _ hle => by omega⟩
  · -- (4) Bubble count energy bound k * eps <= E
    intro k E ε e hsum hlb
    calc (k : ℝ) * ε
        = ∑ _i : Fin k, ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, e i := Finset.sum_le_sum fun i _ => hlb i
      _ = E := hsum
