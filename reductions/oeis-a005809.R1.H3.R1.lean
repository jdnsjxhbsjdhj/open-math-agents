import OMAReductions.R_oeis_a005809_R1

/-!
Split H3 interval 102 ≤ n at n = 402.
-/

namespace OMA.R_oeis_a005809_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n ≤ 402 → n%2=1 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i => p^i ≤ n%p^i + (2*n)%p^i)).card =
        if p=3 then 1 else 0) →
    (Nat.choose (3*n) n ≡ 3 [MOD n^3]) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 402 < n → n%2=1 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i => p^i ≤ n%p^i + (2*n)%p^i)).card =
        if p=3 then 1 else 0) →
    (Nat.choose (3*n) n ≡ 3 [MOD n^3]) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a005809_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 402
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a005809_R1_H3_R1
