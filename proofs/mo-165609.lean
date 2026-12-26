import OMAStatements.S_mo_165609
import Mathlib

open OMA.S_mo_165609

theorem OMA.solution : type_of% @OMA.S_mo_165609.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) finrank ker A = finrank coker A for endomorphism of finite-dim space
    intro K _ V _ _ _ A
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range A)
    omega
  · -- (2) Wang-sequence Euler characteristic vanishes identically
    intro n r
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have hA : (∑ k : Fin (n + 2), (-1 : ℤ) ^ k.val *
        (if h : k.val < n + 1 then (r ⟨k.val, h⟩ : ℤ) else 0)) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val * (r j : ℤ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero,
        add_zero, Fin.eta]
      refine Finset.sum_congr rfl fun x _ => by simp [Nat.le_of_lt_succ x.isLt]
    have hB : (∑ k : Fin (n + 2), (-1 : ℤ) ^ k.val *
        (if h : 1 ≤ k.val then (r ⟨k.val - 1, by omega⟩ : ℤ) else 0)) =
        -∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val * (r j : ℤ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬(1 ≤ (0 : ℕ)) by omega, ↓reduceDIte, mul_zero, zero_add,
        Fin.val_succ, Nat.le_add_left, Nat.add_sub_cancel, Fin.eta, pow_succ]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB, add_neg_cancel]
  · -- (3) Vanishing Pontryagin homomorphism obstructs generation
    intro Ω _ p M hvan ⟨x, hx⟩ htop
    have : x ∈ M := htop ▸ AddSubgroup.mem_top x
    exact hx (hvan x this)
  · -- (4) Lashof torsion arithmetic at n == 12 (mod 16)
    refine ⟨by decide, by decide, by decide, by decide, fun x => ?_⟩
    ext i
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [← two_mul, h2]
