import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1

open Erdos1113

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k.IsSierpinskiNumber → ¬ k.IsPerfectPower →
    ¬ (k ≡ 78557 [MOD 70050435]) → HasFinitePrimeCoveringSet k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k.IsSierpinskiNumber → ¬ k.IsPerfectPower →
    ¬ (k ≡ 78557 [MOD 70050435]) → HasFinitePrimeCoveringSet k

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1
