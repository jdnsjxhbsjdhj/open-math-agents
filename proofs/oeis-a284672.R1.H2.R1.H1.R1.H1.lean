import OMAReductions.R_oeis_a284672_R1_H2_R1_H1_R1
import Mathlib

namespace A284672PanW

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

theorem pB_10001 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 10001)) 0 = true := by
  decide +kernel

theorem pB_10501 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 10501)) 0 = true := by
  decide +kernel

theorem cover : ∀ k, 10000 < k → k ≤ 11000 → scanB 150 (7 ^ k) 0 = true := by
  intro k h1 h2
  by_cases hc : k < 10501
  · have h := pB_10001 (k - 10001) (by omega)
    rw [show k - 10001 + 10001 = k by omega] at h
    exact h
  have h := pB_10501 (k - 10501) (by omega)
  rw [show k - 10501 + 10501 = k by omega] at h
  exact h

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

theorem pan_of_scan (k : ℕ) (h : scanB 150 (7 ^ k) 0 = true) :
    OMA.S_oeis_a284672.Pan k := by
  intro d hd
  rcases scanB_sound 150 _ 0 h d hd with h1 | h1
  · simp at h1
  · exact low_sub 150 _ d h1

end A284672PanW

theorem OMA.solution : OMA.R_oeis_a284672_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a284672_R1_H2_R1_H1_R1.H1
  intro k h1 h2 _ _
  exact A284672PanW.pan_of_scan k (A284672PanW.cover k h1 h2)
