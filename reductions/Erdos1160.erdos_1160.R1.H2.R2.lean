import OMAReductions.R_Erdos1160_erdos_1160_R1

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R2

open OMA.R_Erdos1160_erdos_1160_R1 Erdos1160

def H1 : Prop := ∀ n : ℕ, g n ≤ g (2 * n)

def H2 : Prop :=
  ∀ n m : ℕ, 2 ≤ m → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    g n ≤ g (2 ^ m)

/-- By direct-product cancellation the difference counts classes
without a direct factor of order two. Compare only these classes. -/
def H3 : Prop :=
  ∀ n m : ℕ, 2 ≤ m → 2 ^ (m - 1) < n → n < 2 ^ m →
    g (2 * n) - g n ≤ g (2 * 2 ^ m) - g (2 ^ m)

lemma doubling : H1 := g_le_g_two_mul

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R1.H2 := by
  intro splitCount oddBound freshBound n m hm hn lo hi
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    obtain ⟨k, rfl⟩ := hn
    rw [Nat.succ_sub_one, show 2 ^ m = 2 * 2 ^ (m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at lo
    rw [pow_succ'] at hi
    have lower : 2 ^ (m - 1) < k := by omega
    have upper : k < 2 ^ m := by omega
    have old : g k ≤ g (2 ^ m) := by
      rcases Nat.even_or_odd k with evenK | oddK
      · have m3 : 3 ≤ m := by
          by_contra h
          have e : m = 2 := by omega
          subst m
          obtain ⟨j, hj⟩ := evenK
          norm_num at lower upper
          omega
        exact ih k m3 evenK lower upper
      · exact oddBound k m (by omega) oddK lower upper
    rw [← two_mul, pow_succ']
    have extra := freshBound k m (by omega) lower upper
    have mono := splitCount (2 ^ m)
    omega

end OMA.R_Erdos1160_erdos_1160_R1_H2_R2
