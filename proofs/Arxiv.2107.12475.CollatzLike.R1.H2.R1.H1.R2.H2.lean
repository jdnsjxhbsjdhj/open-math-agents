import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2
import Mathlib

/-!
Proof of the infinite 3-adic families around 2 and 8 with 3-free part at most 200.
For valuations below 14, modular exponentiation modulo 3 ^ 24 checks all pairs in
chunks of at most 51 values. For valuations at least 14, the reduction's shifted
lifting theorems reduce both families to a fixed 15-digit modular multiplication.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2
  (digitTwo digitModPow highValDigit2 highValDigit8)

def powTwoMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powTwoMod m fuel (n / 2)
    (t * t * (if n % 2 = 0 then 1 else 2)) % m

theorem powTwoMod_eq (m fuel n : ℕ) (h : n < 2 ^ fuel) :
    powTwoMod m fuel n = 2 ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powTwoMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powTwoMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else 2) = (2 : ℕ) ^ (n % 2) := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh <;> simp [hh]
    rw [hbit]
    calc
      _ = (2 ^ (n / 2) * 2 ^ (n / 2) * 2 ^ (n % 2)) % m :=
        ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)
      _ = 2 ^ n % m := by rw [← pow_add, ← pow_add]; congr 2; omega

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private def highBlock (W : Finset ℕ) : Prop :=
  ∀ w ∈ W, w % 3 = 0 ∨
    (hasTwo 15 ((8730973 * w) % 3 ^ 15) = true ∧
      hasTwo 15 ((13523806 * w) % 3 ^ 15) = true)

private theorem highA : highBlock (Finset.range 51) := by
  unfold highBlock
  decide +kernel

private theorem highB : highBlock (Finset.Icc 51 100) := by
  unfold highBlock
  decide +kernel

private theorem highC : highBlock (Finset.Icc 101 150) := by
  unfold highBlock
  decide +kernel

private theorem highD : highBlock (Finset.Icc 151 200) := by
  unfold highBlock
  decide +kernel

private theorem highAll (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      (hasTwo 15 ((8730973 * w) % 3 ^ 15) = true ∧
        hasTwo 15 ((13523806 * w) % 3 ^ 15) = true) := by
  by_cases h1 : w < 51
  · exact highA w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact highB w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact highC w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact highD w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private def lowBlock (v : ℕ) (W : Finset ℕ) : Prop :=
  ∀ w ∈ W, w % 3 = 0 ∨
    ((2 + 2 * (3 ^ v * w) ≤ 8 ∨
        hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ v * w))) = true) ∧
     (8 + 2 * (3 ^ v * w) ≤ 8 ∨
        hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ v * w))) = true))

private theorem low0A : lowBlock 0 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low0B : lowBlock 0 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low0C : lowBlock 0 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low0D : lowBlock 0 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low0 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 0 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 0 * w))) = true) ∧
       (8 + 2 * (3 ^ 0 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 0 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low0A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low0B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low0C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low0D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low1A : lowBlock 1 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low1B : lowBlock 1 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low1C : lowBlock 1 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low1D : lowBlock 1 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low1 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 1 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 1 * w))) = true) ∧
       (8 + 2 * (3 ^ 1 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 1 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low1A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low1B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low1C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low1D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low2A : lowBlock 2 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low2B : lowBlock 2 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low2C : lowBlock 2 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low2D : lowBlock 2 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low2 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 2 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 2 * w))) = true) ∧
       (8 + 2 * (3 ^ 2 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 2 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low2A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low2B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low2C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low2D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low3A : lowBlock 3 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low3B : lowBlock 3 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low3C : lowBlock 3 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low3D : lowBlock 3 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low3 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 3 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 3 * w))) = true) ∧
       (8 + 2 * (3 ^ 3 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 3 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low3A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low3B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low3C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low3D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low4A : lowBlock 4 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low4B : lowBlock 4 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low4C : lowBlock 4 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low4D : lowBlock 4 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low4 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 4 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 4 * w))) = true) ∧
       (8 + 2 * (3 ^ 4 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 4 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low4A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low4B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low4C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low4D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low5A : lowBlock 5 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low5B : lowBlock 5 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low5C : lowBlock 5 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low5D : lowBlock 5 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low5 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 5 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 5 * w))) = true) ∧
       (8 + 2 * (3 ^ 5 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 5 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low5A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low5B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low5C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low5D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low6A : lowBlock 6 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low6B : lowBlock 6 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low6C : lowBlock 6 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low6D : lowBlock 6 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low6 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 6 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 6 * w))) = true) ∧
       (8 + 2 * (3 ^ 6 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 6 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low6A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low6B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low6C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low6D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low7A : lowBlock 7 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low7B : lowBlock 7 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low7C : lowBlock 7 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low7D : lowBlock 7 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low7 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 7 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 7 * w))) = true) ∧
       (8 + 2 * (3 ^ 7 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 7 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low7A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low7B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low7C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low7D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low8A : lowBlock 8 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low8B : lowBlock 8 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low8C : lowBlock 8 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low8D : lowBlock 8 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low8 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 8 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 8 * w))) = true) ∧
       (8 + 2 * (3 ^ 8 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 8 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low8A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low8B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low8C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low8D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low9A : lowBlock 9 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low9B : lowBlock 9 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low9C : lowBlock 9 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low9D : lowBlock 9 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low9 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 9 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 9 * w))) = true) ∧
       (8 + 2 * (3 ^ 9 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 9 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low9A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low9B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low9C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low9D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low10A : lowBlock 10 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low10B : lowBlock 10 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low10C : lowBlock 10 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low10D : lowBlock 10 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low10 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 10 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 10 * w))) = true) ∧
       (8 + 2 * (3 ^ 10 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 10 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low10A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low10B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low10C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low10D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low11A : lowBlock 11 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low11B : lowBlock 11 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low11C : lowBlock 11 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low11D : lowBlock 11 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low11 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 11 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 11 * w))) = true) ∧
       (8 + 2 * (3 ^ 11 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 11 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low11A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low11B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low11C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low11D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low12A : lowBlock 12 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low12B : lowBlock 12 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low12C : lowBlock 12 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low12D : lowBlock 12 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low12 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 12 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 12 * w))) = true) ∧
       (8 + 2 * (3 ^ 12 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 12 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low12A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low12B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low12C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low12D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem low13A : lowBlock 13 (Finset.range 51) := by
  unfold lowBlock
  decide +kernel

private theorem low13B : lowBlock 13 (Finset.Icc 51 100) := by
  unfold lowBlock
  decide +kernel

private theorem low13C : lowBlock 13 (Finset.Icc 101 150) := by
  unfold lowBlock
  decide +kernel

private theorem low13D : lowBlock 13 (Finset.Icc 151 200) := by
  unfold lowBlock
  decide +kernel

private theorem low13 (w : ℕ) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ 13 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ 13 * w))) = true) ∧
       (8 + 2 * (3 ^ 13 * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ 13 * w))) = true)) := by
  by_cases h1 : w < 51
  · exact low13A w (Finset.mem_range.mpr h1)
  by_cases h2 : w ≤ 100
  · exact low13B w (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : w ≤ 150
  · exact low13C w (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  exact low13D w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private theorem lowAll (v w : ℕ) (hv : v < 14) (hw : w ≤ 200) :
    w % 3 = 0 ∨
      ((2 + 2 * (3 ^ v * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (2 + 2 * (3 ^ v * w))) = true) ∧
       (8 + 2 * (3 ^ v * w) ≤ 8 ∨
          hasTwo 24 (powTwoMod (3 ^ 24) 30 (8 + 2 * (3 ^ v * w))) = true)) := by
  interval_cases v
  · exact low0 w hw
  · exact low1 w hw
  · exact low2 w hw
  · exact low3 w hw
  · exact low4 w hw
  · exact low5 w hw
  · exact low6 w hw
  · exact low7 w hw
  · exact low8 w hw
  · exact low9 w hw
  · exact low10 w hw
  · exact low11 w hw
  · exact low12 w hw
  · exact low13 w hw

theorem finiteFamilies : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2.H2 := by
  intro v w hw hunit
  by_cases hv : v < 14
  · have hboth := (lowAll v w hv hw).resolve_left hunit
    have hpow : 3 ^ v ≤ (3 : ℕ) ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    constructor
    · intro h8
      have ht := hboth.1.resolve_left (by omega)
      have hn : 2 + 2 * (3 ^ v * w) < 2 ^ 30 := by
        calc
          2 + 2 * (3 ^ v * w) ≤ 2 + 2 * (3 ^ 13 * 200) := by
            have := Nat.mul_le_mul hpow hw
            omega
          _ < 2 ^ 30 := by decide
      rw [powTwoMod_eq _ _ _ hn] at ht
      obtain ⟨i, hi, hd⟩ := hasTwoSound _ _ ht
      apply digitTwo (i := i)
      rw [digitModPow _ 24 _ hi]
      exact hd
    · intro h8
      have ht := hboth.2.resolve_left (by omega)
      have hn : 8 + 2 * (3 ^ v * w) < 2 ^ 30 := by
        calc
          8 + 2 * (3 ^ v * w) ≤ 8 + 2 * (3 ^ 13 * 200) := by
            have := Nat.mul_le_mul hpow hw
            omega
          _ < 2 ^ 30 := by decide
      rw [powTwoMod_eq _ _ _ hn] at ht
      obtain ⟨i, hi, hd⟩ := hasTwoSound _ _ ht
      apply digitTwo (i := i)
      rw [digitModPow _ 24 _ hi]
      exact hd
  · have hboth := (highAll w hw).resolve_left hunit
    constructor
    · intro _
      obtain ⟨i, hi, hd⟩ := hasTwoSound _ _ hboth.1
      exact highValDigit2 v w i (by omega) hi hd
    · intro _
      obtain ⟨i, hi, hd⟩ := hasTwoSound _ _ hboth.2
      exact highValDigit8 v w i (by omega) hi hd

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H2.finiteFamilies
