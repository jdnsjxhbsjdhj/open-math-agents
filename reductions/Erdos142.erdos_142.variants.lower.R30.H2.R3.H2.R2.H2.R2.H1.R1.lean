import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C J : ℕ, ∀ j ≥ J, ∀ n : ℕ, [NeZero n] → ∀ S : Finset (ZMod n),
      n ≤ S.card * 2 ^ j →
      n ^ 2 ≤ ((S ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)).card * 2 ^ (j ^ C)

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C J : ℕ, ∀ j ≥ J, ∀ n : ℕ, [NeZero n] → ∀ S : Finset (ZMod n),
      n ≤ S.card * 2 ^ j →
      n ^ 2 ≤ ((S ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)).card * 2 ^ (j ^ C)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2_H1_R1
