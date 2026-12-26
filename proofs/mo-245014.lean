import OMAStatements.S_mo_245014
import Mathlib

open OMA.S_mo_245014

namespace SeriesProof

lemma xd (f : Series) (i : ℕ) : xMul (dOp f) i = (i : ℤ) * f i := by
  cases i <;> simp [xMul, dOp]

lemma hc (l : ℤ) (f : Series) (i : ℕ) :
    hOp l f i = (l - 2 * i) * f i := by
  simp only [hOp, pSub, pScale, xd]
  ring

lemma fc (l : ℤ) (f : Series) (i : ℕ) :
    fOp l f (i+1) = (l - i) * f i := by
  change l * f i - xMul (dOp f) i = _
  rw [xd]
  ring

lemma fz (l : ℤ) (f : Series) : fOp l f 0 = 0 := by
  simp [fOp, pSub, pScale, xMul]

lemma leib (n : ℕ) (f : Series) (hn : 1 ≤ n) :
    dOp (xPowMul n f) =
      pAdd (pScale (n : ℤ) (xPowMul (n - 1) f)) (xPowMul n (dOp f)) := by
  obtain _ | m := n
  · omega
  funext i
  by_cases h : i < m
  · simp [dOp, xPowMul, pAdd, pScale, h, show i < m+1 by omega]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  cases j with
  | zero => simp [dOp, xPowMul, pAdd, pScale]
  | succ j =>
    have h₁ : m + 1 ≤ m + (j+1) := by omega
    have h₂ : m + (j+1) - (m+1) = j := by omega
    simp [dOp, xPowMul, pAdd, pScale, Nat.not_lt.mpr h₁, h₂] <;> ring

lemma shifts (m n : ℕ) (f : Series) :
    xPowMul m (xPowMul n f) = xPowMul n (xPowMul m f) := by
  funext i
  simp only [xPowMul, Nat.sub_sub, Nat.add_comm m n]
  split_ifs <;> first | rfl | omega

lemma shiftSub (n : ℕ) (f g : Series) :
    xPowMul n (pSub f g) = pSub (xPowMul n f) (xPowMul n g) := by
  funext i
  simp only [xPowMul, pSub]
  split <;> simp

lemma flat (n k : ℕ) (hn : 1 ≤ n) :
    fermatOp n ((k * n : ℕ) : ℤ) (oneMinusXPow n k) = zeroSeries := by
  induction k with
  | zero =>
    have h : dOp unitSeries = zeroSeries := by
      funext i
      simp [dOp, unitSeries, zeroSeries]
    funext i
    simp [oneMinusXPow, fermatOp, h, pAdd, pSub, pScale, xPowMul, zeroSeries]
  | succ k ih =>
    let f := oneMinusXPow n k
    let a : ℤ := ↑((k+1)*n : ℕ)
    have hd : dOp (oneMinusXPow n (k+1)) = pScale (-a) (xPowMul (n-1) f) := by
      change dOp (pSub f (xPowMul n f)) = _
      have ds : ∀ g : Series, dOp (pSub f g) = pSub (dOp f) (dOp g) := by
        intro g
        funext i
        simp [dOp, pSub, mul_sub]
      rw [ds, leib n f hn]
      funext i
      have hi := congrFun ih i
      change dOp f i - xPowMul n (dOp f) i + ↑(k*n : ℕ) * xPowMul (n-1) f i = 0 at hi
      simp only [pSub, pAdd, pScale, a, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at *
      linear_combination hi
    have sc : ∀ g : Series, xPowMul n (pScale (-a) g) = pScale (-a) (xPowMul n g) := by
      intro g
      funext i
      simp only [xPowMul, pScale]
      split <;> simp
    unfold fermatOp
    rw [hd, sc, oneMinusXPow, shiftSub, shifts (n-1) n]
    funext i
    simp only [pAdd, pSub, pScale, zeroSeries, a, f]
    ring

lemma van (x : ℤ) (m : ℕ) (h : intPow x m = 0) : x = 0 := by
  induction m with
  | zero => simp [intPow] at h
  | succ m ih =>
    rw [intPow, mul_eq_zero] at h
    exact h.elim id ih

end SeriesProof

open SeriesProof

theorem OMA.solution : type_of% @OMA.S_mo_245014.main := by
  refine ⟨⟨?_, leib⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, flat⟩⟩
  · intro f
    funext i
    change (↑(i+1 : ℕ) : ℤ) * f i - xMul (dOp f) i = f i
    rw [xd, Nat.cast_add, Nat.cast_one]
    ring
  · intro l f
    funext i
    simp only [commOp, pSub, pScale, eOp, dOp, hc, Nat.cast_add, Nat.cast_one]
    ring
  · intro l f
    funext i
    cases i <;> simp [commOp, pSub, pScale, hc, fc, fz] <;> ring
  · intro l f
    funext i
    cases i <;> simp [commOp, pSub, eOp, dOp, hc, fc, fz] <;> ring
  · intro l f
    funext i
    cases i <;> simp [casimirOp, pAdd, pScale, eOp, dOp, hc, fc, fz] <;> ring
  · intro l f hf
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp [eOp, dOp, hf (i+1) (by omega)]
    · intro i hi
      simp [hc, hf i hi]
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        rw [fc]
        by_cases h : l = i
        · simp [h]
        · simp [hf i (by omega)]
  · intro n x y z hn hx hy hz
    have hn' : (n : ℤ) ≠ 0 := by omega
    rw [neg_eq_zero] at hz
    exact ⟨van x _ ((mul_eq_zero.mp hx).resolve_left hn'),
      van y _ ((mul_eq_zero.mp hy).resolve_left hn'),
      van z _ ((mul_eq_zero.mp hz).resolve_left hn')⟩
  · intro n x y z hn
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, intPow]
      ring
  · intro n x y z
    constructor
    · ring
    constructor <;> ring
