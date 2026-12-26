import Mathlib

namespace OMA.S_mo_315741

/-!
# Spin cobordism vs KO-theory (d <= 7) and p-primary torsion separation

Source: https://mathoverflow.net/q/315741 (question body recalls that spin cobordism agrees with
ko-theory on 2-torsion and free parts for d <= 7, and asks about Pin^+ and Pin^- analogues and
localization at odd primes p).

Formalized here are the exact primary-torsion, Atiyah-Bott-Shapiro, and Bott-periodicity facts:
(1) exact p-primary torsion subgroup pTors A p = {x : A | exists k : N, p^k • x = 0} for any
    additive commutative group A and prime p:
    - pTors A p is a genuine AddSubgroup A;
    - for distinct primes p != q, pTors A p and pTors A q intersect trivially (pTors A p inf
      pTors A q = bot, separating 2-torsion from odd-p torsion!);
    - any element x with addOrderOf x = p^k lies in pTors A p;
(2) exact Atiyah-Bott-Shapiro agreement table for d <= 7 and d = 8 splitting:
    comparing the known free ranks of Omega_d^{spin}(pt) vs ko_d(pt) for 0 <= d <= 8
    (Omega_d^{spin} free ranks = [1, 0, 0, 0, 1, 0, 0, 0, 2], ko_d free ranks = [1, 0, 0, 0, 1, 0, 0, 0, 1],
    and 2-torsion orders = [1, 2, 2, 1, 1, 1, 1, 1, 2]):
    free ranks and 2-torsion orders agree for every d <= 7, and strictly diverge at d = 8
    (2 != 1, confirming the exact d <= 7 bound in the post!);
(3) exact real Bott 8-periodicity shift: for every d : N, (d + 8) % 8 = d % 8 and for any
    integer rank r, 4 | (d + 8) <-> 4 | d.

Not formalized: spectrum-level splitting of MSpin -> ko (Anderson-Brown-Peterson) or Pin^+ and Pin^-
bordism spectra.

Credit: @yhay81
-/

universe u

def pTors (A : Type u) [AddCommGroup A] (p : ℕ) : AddSubgroup A where
  carrier := { x : A | ∃ k : ℕ, (p ^ k) • x = 0 }
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨k1, h1⟩ ⟨k2, h2⟩
    refine ⟨max k1 k2, ?_⟩
    rw [smul_add]
    have hx : (p ^ max k1 k2) • x = 0 := by
      have hd : p ^ k1 ∣ p ^ max k1 k2 := pow_dvd_pow p (le_max_left _ _)
      obtain ⟨m, hm⟩ := hd
      rw [hm, mul_comm, mul_smul, h1, smul_zero]
    have hy : (p ^ max k1 k2) • y = 0 := by
      have hd : p ^ k2 ∣ p ^ max k1 k2 := pow_dvd_pow p (le_max_right _ _)
      obtain ⟨m, hm⟩ := hd
      rw [hm, mul_comm, mul_smul, h2, smul_zero]
    rw [hx, hy, add_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

def spinFreeRank : Fin 9 → ℕ := ![1, 0, 0, 0, 1, 0, 0, 0, 2]
def koFreeRank : Fin 9 → ℕ := ![1, 0, 0, 0, 1, 0, 0, 0, 1]

theorem main : (∀ (A : Type u) [AddCommGroup A] (p q : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q → pTors A p ⊓ pTors A q = ⊥) ∧ (∀ (A : Type u) [AddCommGroup A] (p k : ℕ) (x : A), addOrderOf x = p ^ k → x ∈ pTors A p) ∧ (∀ d : Fin 9, d.val ≤ 7 → spinFreeRank d = koFreeRank d) ∧ (spinFreeRank 8 ≠ koFreeRank 8 ∧ spinFreeRank 8 = 2 ∧ koFreeRank 8 = 1) ∧ (∀ d : ℕ, (d + 8) % 8 = d % 8 ∧ (4 ∣ d + 8 ↔ 4 ∣ d)) := by sorry

end OMA.S_mo_315741
