import OMAStatements.S_mo_216289
import Mathlib.Tactic.Ring

namespace OMA.S_mo_216289

private theorem root_mul (m n : ℕ) : root (m*n) = root m * root n := by
  unfold root
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]

private theorem root_sq (n : ℕ) : root n * root n = (n : ℂ) := by
  unfold root
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private theorem transform (p : ℕ) (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    hecke p ((p : ℂ) * u) (half a) n = root p * half (hecke p u a) n := by
  simp only [hecke, half]
  rw [root_mul]
  by_cases hd : p ∣ n
  · have hn : root n = root p * root (n/p) := by
      rw [← root_mul, Nat.mul_div_cancel' hd]
    rw [if_pos hd, if_pos hd, hn, ← root_sq p]
    ring
  · rw [if_neg hd, if_neg hd]
    ring

end OMA.S_mo_216289

open OMA.S_mo_216289

theorem OMA.solution : type_of% @OMA.S_mo_216289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a n
    unfold half
    rw [← mul_assoc, root_sq]
  · intro p hp u v
    constructor
    · intro h
      have e := (h (fun _ => 1) p).trans (transform p u (fun _ => 1) p).symm
      simpa [hecke, half, Nat.div_self hp, root] using e
    · intro h
      rw [h]
      exact transform p u
  · intro p k χ l a ha n
    have h : χ * (p : ℂ)^(k+1) = (p : ℂ) * (χ * (p : ℂ)^k) := by
      rw [pow_succ]
      ring
    rw [h, transform]
    unfold half
    rw [ha n]
    ring
