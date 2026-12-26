import OMAReductions.R_OeisA228425_conjecture_2_R2_H1_R1
import Mathlib

-- Test for proper factors up to sqrt(7 * 2000 - 2). The same small
-- divisors also certify compositeness for the polygonal sums below.
private def passes (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113].all
    fun d => decide (1 < d → d < n → n % d ≠ 0)

private theorem passes_of_prime {n : ℕ} (h : n.Prime) : passes n = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  intro hd hlt hmod
  exact hlt.ne' ((h.dvd_iff_eq hd.ne').mp (Nat.dvd_of_mod_eq_zero hmod))

-- Only seven parameters pass the sieve. Give a failing partition size for each.
private def sizeFor (k : ℕ) : ℕ :=
  if k = 1185 then 12 else if k = 1425 then 20 else
  if k = 1275 ∨ k = 1635 then 9 else 7

theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R2_H1_R1.H1 := by
  intro k hlo hhi hmod h₁ h₂ h₃ h₄
  have check : ∀ i : Fin 166, let k := 1005 + 6 * i.val
      passes (k + 2) → passes (7 * k - 2) →
      (passes (2 * k + 1) ∨ passes (3 * k - 2)) →
      (passes (6 * k - 1) ∨ passes (6 * k - 7)) →
      let n := sizeFor k
      1 < n ∧ ∀ x : Fin n, 0 < x.val →
        passes (Nat.polygonalNumber k x.val + Nat.polygonalNumber (k + 1) (n - x.val)) = false := by
    decide +kernel
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 166 ∧ k = 1005 + 6 * i :=
    ⟨(k - 1005) / 6, by omega, by omega⟩
  have h := check ⟨i, hi⟩ (passes_of_prime h₁) (passes_of_prime h₂)
    (h₃.imp passes_of_prime passes_of_prime) (h₄.imp passes_of_prime passes_of_prime)
  refine ⟨sizeFor (1005 + 6 * i), h.1, ?_⟩
  intro x y hx hy hxy hp
  have hxlt : x < sizeFor (1005 + 6 * i) := by omega
  have bad := h.2 ⟨x, hxlt⟩ hx
  change passes (Nat.polygonalNumber (1005 + 6 * i) x +
    Nat.polygonalNumber (1005 + 6 * i + 1) (sizeFor (1005 + 6 * i) - x)) = false at bad
  rw [← hxy, Nat.add_sub_cancel_left, passes_of_prime hp] at bad
  exact Bool.noConfusion bad
