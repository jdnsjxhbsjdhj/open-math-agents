import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

/-!
# A ternary digit two when the 3-free part of the half-exponent is small

Step Arxiv.2107.12475.CollatzLike.R1.H2.R3.H2.
Credit: @MonMothma1ABY.

Erdős's question on ternary digits, https://doi.org/10.2307/2689842.
We use @marcusbuffett's first reduction and @bigdegenenergy's R3 lemmas
digitTwo, digitModPow and highValDigit. See also @Antamansid's note #2506457
on ternary blocks and Robert I. Saye's finite search, https://arxiv.org/abs/2202.13256.

For v below 14, repeated cubing modulo 3^32 suffices. From v = 14 onward,
R3 gives a fixed fifteen-digit block depending only on w.
-/

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

namespace TernaryBlock

/-- The low 32 ternary digits of 4^(3^v). -/
def low : ℕ → ℕ
  | 0 => 4
  | v + 1 => (low v)^3 % 3^32

lemma low_correct (v : ℕ) : 4^(3^v) ≡ low v [MOD 3^32] := by
  induction v with
  | zero => simp [low, Nat.ModEq]
  | succ v ih =>
    rw [pow_succ 3 v, pow_mul, low]
    exact (ih.pow 3).trans (Nat.mod_modEq _ _).symm

set_option maxHeartbeats 1600000 in
lemma low_table : ∀ v < 14, ∀ w < 82, w % 3 ≠ 0 → 8 < 2 * (3^v * w) →
    ∃ i < 32, (low v ^ w % 3^32) / 3^i % 3 = 2 := by
  decide +kernel

lemma high_table : ∀ w < 82, w % 3 ≠ 0 →
    ∃ i < 15, (5769970 * w % 3^15) / 3^i % 3 = 2 := by
  decide +kernel

end TernaryBlock

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3.H2 := by
  intro v w hw hw3 h
  rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
  rcases lt_or_ge v 14 with hv | hv
  · obtain ⟨i, hi, hd⟩ := TernaryBlock.low_table v hv w (by omega) hw3 h
    have hm : 4^(3^v*w) % 3^32 = TernaryBlock.low v ^ w % 3^32 := by
      rw [pow_mul]
      exact (TernaryBlock.low_correct v).pow w
    apply digitTwo (i := i)
    rw [digitModPow _ 32 i hi, hm]
    exact hd
  · obtain ⟨i, hi, hd⟩ := TernaryBlock.high_table w (by omega) hw3
    exact highValDigit v w i hv hi hd
