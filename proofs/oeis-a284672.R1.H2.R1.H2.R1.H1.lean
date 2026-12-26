import OMAReductions.R_oeis_a284672_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a284672.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284672.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ k : ℕ, 10000 < k → k ≤ 11000 → Odd k →     k % 500000000000 ∉ ([     89, 257, 337, 439, 465, 469, 585, 715, 731, 935, 1111, 1233, 1281, 1353,     1521, 1789, 1847, 2261, 2285, 2605, 2671, 2757, 2831, 3005, 3009, 3163, 3317, 3385,     3485, 3535, 3605, 3639, 3643, 3889, 3893, 3959, 3971, 3985, 4051, 4111, 4131, 4207,     4231, 4349, 4351, 4353, 4383, 4403, 4673, 4793, 4831, 4909, 4959, 4977, 5291, 5301,     5513, 5619, 5671, 5721, 5881, 5907, 6089, 6187, 6189, 6541, 6637, 6857, 6915, 6935,     7105, 7145, 7153, 7255, 7337, 7355, 7457, 7491, 7499, 7511, 7605, 7613, 7633, 7855,     7859, 7889, 7951, 8039, 8059, 8129, 8135, 8139] : List ℕ) → Pan k

namespace OddPowers284672

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/366682 (via LTS Wiki)
-- Credit: @survexman for the low-digit scanner and soundness lemmas.
/-! Digit scans for `7 ^ k`: `low f n` lists the last (at most `f`) decimal digits of `n`;
`scanB` collects them into a bit mask and stops once all ten digits were seen. -/

def low : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: low f (n / 10)

def scanB : Nat → Nat → Nat → Bool
  | 0, _, mask => mask == 1023
  | f + 1, n, mask => mask == 1023 || ((n != 0) && scanB f (n / 10) (mask ||| 2 ^ (n % 10)))

theorem full : ∀ d, d < 10 → Nat.testBit 1023 d = true := by decide

theorem scanB_sound : ∀ (f n mask : Nat), scanB f n mask = true →
    ∀ d, d < 10 → mask.testBit d = true ∨ d ∈ low f n := by
  intro f
  induction f with
  | zero =>
    intro n mask h d hd
    simp only [scanB, beq_iff_eq] at h
    subst h
    exact Or.inl (full d hd)
  | succ f ih =>
    intro n mask h d hd
    simp only [scanB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨hn, hs⟩
    · subst h
      exact Or.inl (full d hd)
    · simp only [low, hn, if_false]
      rcases ih (n / 10) _ hs d hd with h1 | h1
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons.mpr (Or.inl (of_decide_eq_true h1).symm))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h1))

theorem low_sub : ∀ (f n d : ℕ), d ∈ low f n → d ∈ Nat.digits 10 n
  | 0, n, d, h => by simp [low] at h
  | f + 1, n, d, h => by
    by_cases hn : n = 0
    · simp [low, hn] at h
    · simp only [low, hn, if_false] at h
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
      rcases List.mem_cons.mp h with h1 | h1
      · exact List.mem_cons.mpr (Or.inl h1)
      · exact List.mem_cons.mpr (Or.inr (low_sub f (n / 10) d h1))


-- Restrict the certificate to the odd exponents by writing k = 10001 + 2i.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem odd_scan : ∀ i : ℕ, i < 500 → scanB 114 (7 ^ (10001 + 2*i)) 0 = true := by
  decide +kernel

theorem odd_cover (k : ℕ) (hl : 10000 < k) (hu : k ≤ 11000) (ho : Odd k) :
    OMA.S_oeis_a284672.Pan k := by
  obtain ⟨t,ht⟩ := ho
  have h := odd_scan (t - 5000) (by omega)
  rw [show 10001 + 2*(t - 5000) = k by omega] at h
  intro d hd
  rcases scanB_sound 114 _ 0 h d hd with h0 | hmem
  · simp at h0
  · exact low_sub 114 _ d hmem

end OddPowers284672

theorem OMA.solution : OMA.R_oeis_a284672_R1_H2_R1_H2_R1.H1 := by
  intro k hl hu ho _
  exact OddPowers284672.odd_cover k hl hu ho
