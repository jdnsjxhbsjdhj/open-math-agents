import OMAReductions.R_oeis_a245569_R1_H4_R1

-- Step oeis-a245569.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a245569.R1.H4.R1
-- Credit: @Furanmai
-- H1 := ∀ n : ℕ, 50000 < n → n ≤ 51000 → (n % 42 = 1 ∨ n % 42 = 7) →     ((n % 4 = 1 ∧ n % 5 ≤ 1) ∨ (n % 4 = 3 ∧ n % 5 ≤ 2)) →     Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) →     ¬ (364 ∣ n) → ¬ (1755 ∣ n) →     (∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →       (n / p ^ padicValNat p n) % p ^ 2 ≤         p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p)) →     (∀ pk ∈ ([(3, 7), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2)] : List (ℕ × ℕ)),       ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →         ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →     ∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧       (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j

/- In this interval the residue conditions leave just 24 candidates.
Checking the first eight powers of three suffices for all of them. -/
set_option maxRecDepth 4000 in
private theorem borrowTable :
    ∀ q : Fin 25, ∀ b : Bool,
      let n := 42 * (1190 + q.val) + (if b then 7 else 1)
      50000 < n → n ≤ 51000 →
      ((n % 4 = 1 ∧ n % 5 ≤ 1) ∨ (n % 4 = 3 ∧ n % 5 ≤ 2)) →
      ∃ i j : Fin 9, 1 ≤ i.val ∧ i.val < j.val ∧
        (2 ^ n - 1) % 3 ^ i.val < n % 3 ^ i.val ∧
        (2 ^ n - 1) % 3 ^ j.val < n % 3 ^ j.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a245569_R1_H4_R1.H1 := by
  intro n hlo hhi hr hsmall _ _ _ _ _
  have hrep : ∃ q : Fin 25, ∃ b : Bool,
      42 * (1190 + q.val) + (if b then 7 else 1) = n := by
    rcases hr with h | h
    · refine ⟨⟨n / 42 - 1190, by omega⟩, false, ?_⟩
      change 42 * (1190 + (n / 42 - 1190)) + 1 = n
      omega
    · refine ⟨⟨n / 42 - 1190, by omega⟩, true, ?_⟩
      change 42 * (1190 + (n / 42 - 1190)) + 7 = n
      omega
  obtain ⟨q, b, heq⟩ := hrep
  have ht := borrowTable q b
  rw [heq] at ht
  obtain ⟨i, j, hi, hij, h₁, h₂⟩ := ht hlo hhi hsmall
  exact ⟨3, i.val, j.val, Nat.prime_three, hi, hij, h₁, h₂⟩

