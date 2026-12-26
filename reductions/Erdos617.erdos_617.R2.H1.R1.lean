import OMAReductions.R_Erdos617_erdos_617_R2

/-!
Split H1 at r = 300.
-/

namespace OMA.R_Erdos617_erdos_617_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → Odd r → 3 ≤ r → ∀ (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    (∃ k₀ : Fin r, ∃ v₀ : Fin (r ^ 2 + 1),
      ((univ : Finset (Fin (r ^ 2 + 1))).filter (fun u => u ≠ v₀ ∧ c s(v₀, u) = k₀)).card ≤ r) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → Odd r → 3 ≤ r → ∀ (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    (∃ k₀ : Fin r, ∃ v₀ : Fin (r ^ 2 + 1),
      ((univ : Finset (Fin (r ^ 2 + 1))).filter (fun u => u ≠ v₀ ∧ c s(v₀, u) = k₀)).card ≤ r) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R2.H1 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_Erdos617_erdos_617_R2_H1_R1
