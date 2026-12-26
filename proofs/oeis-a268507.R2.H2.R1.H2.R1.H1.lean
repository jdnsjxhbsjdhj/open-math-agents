import OMAReductions.R_oeis_a268507_R2_H2_R1_H2_R1

-- Step oeis-a268507.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a268507.R2.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 815 < n → n ≤ 1115 → Squarefree n → n % 24 = 23 →     ∃ c : ℕ, c ^ 2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧       ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 →         Even (padicValNat q (3*n-c^2))

/-!
The values n = 23 mod 24 in (815, 1115] are 839, 863, ..., 1103 (twelve of them). For each an
explicit c is given with 3 n - c ^ 2 in {17, 89, 260, 29, 101, 173, 449, 317, 389}: these numbers
have no divisor q = 3 mod 4 at all (checked by the kernel), so the last condition is vacuous.
-/

namespace OMA.A268507Leaf

theorem key (n c : ℕ) (h1 : c ^ 2 ≤ 3 * n) (h2 : 12 * n ≤ 5 * c ^ 2)
    (h3 : ∀ q < 3 * n - c ^ 2 + 1, q % 4 = 3 → ¬ q ∣ 3 * n - c ^ 2) :
    ∃ c : ℕ, c ^ 2 ≤ 3 * n ∧ 12 * n ≤ 5 * c ^ 2 ∧
      ∀ q ∈ (3 * n - c ^ 2).primeFactors, q % 4 = 3 → Even (padicValNat q (3 * n - c ^ 2)) := by
  refine ⟨c, h1, h2, fun q hq hq3 => ?_⟩
  exfalso
  obtain ⟨-, hd, hne⟩ := Nat.mem_primeFactors.mp hq
  exact h3 q (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd; omega) hq3 hd

end OMA.A268507Leaf

theorem OMA.solution : OMA.R_oeis_a268507_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ h24
  have : n = 839 ∨ n = 863 ∨ n = 887 ∨ n = 911 ∨ n = 935 ∨ n = 959 ∨ n = 983 ∨ n = 1007 ∨
      n = 1031 ∨ n = 1055 ∨ n = 1079 ∨ n = 1103 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.A268507Leaf.key _ 50 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 50 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 49 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 52 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 52 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 52 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 50 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 52 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 52 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 56 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 56 (by norm_num) (by norm_num) (by decide +kernel)
  · exact OMA.A268507Leaf.key _ 56 (by norm_num) (by norm_num) (by decide +kernel)
