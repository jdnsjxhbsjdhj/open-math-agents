import OMAReductions.R_mo_198749_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Certificate-friendly reduction for (2,3,7;10) alternating-quotient witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1.H3` to three modular statements:
- `H1`: Any permutation `w` on `Fin n` moving a point `x` with `(w ^ p) x = x` for a prime
  `p > n / 2` has `w.cycleType.count p = 1` and no other cycle length divisible by `p`.
- `H2`: Any pair `a, b` on `Fin n` (`n > 0`) admitting a strict-descent distance function `d`
  to `0` along `a` and `b` generates a pretransitive subgroup.
- `H3`: Existence of a `(2,3,7;10)` permutation pair `(a, b)` on `Fin n` (`n ≥ 5`) with a
  descent certificate `d`, a prime `p` (`n / 2 < p`, `p + 3 ≤ n`), and a word `w` in
  `Subgroup.closure {a, b}` moving some `x` with `(w ^ p) x = x`.

The reduction also proves the exact algebraic equivalence from `(a, b)` with
`(a * b⁻¹ * a * b) ^ 10 = 1` to `(a, c)` with `c = a * b` and `(a * c ^ 3) ^ 10 = 1`.
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1

private lemma conj_ac3_eq_comm {G : Type*} [Group G] {a b : G}
    (ha2 : a ^ 2 = 1) (hb3 : b ^ 3 = 1) :
    (a * b) * (a * (a * b) ^ 3) * (a * b)⁻¹ = a * b⁻¹ * a * b := by
  have ha_mul : a * a = 1 := by simpa [sq] using ha2
  have hb_mul : b ^ 2 * b = 1 := by
    rw [← pow_succ]
    exact hb3
  have hb_inv : b⁻¹ = b ^ 2 := inv_eq_of_mul_eq_one_left hb_mul
  have h1 : (a * b) * (a * (a * b) ^ 3) * (a * b)⁻¹ = (a * b) * a * (a * b) ^ 2 := by
    have hpow : (a * b) ^ 3 = (a * b) ^ 2 * (a * b) := pow_succ (a * b) 2
    rw [hpow, ← mul_assoc, ← mul_assoc, mul_assoc ((a * b) * a * (a * b) ^ 2),
      mul_inv_cancel, mul_one]
  have h2 : (a * b) * a * (a * b) ^ 2 = a * b⁻¹ * a * b := by
    rw [hb_inv, sq, sq]
    calc
      (a * b) * a * (a * b * (a * b))
          = a * b * (a * a) * b * a * b := by simp only [mul_assoc]
      _ = a * b * 1 * b * a * b := by rw [ha_mul]
      _ = a * (b * b) * a * b := by simp only [mul_one, mul_assoc]
  rw [h1, h2]

private lemma closure_pair_ab_eq {G : Type*} [Group G] {a b : G} (ha2 : a ^ 2 = 1) :
    Subgroup.closure ({a, a * b} : Set G) = Subgroup.closure ({a, b} : Set G) := by
  have ha_mul : a * a = 1 := by simpa [sq] using ha2
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with hxa | hxb
    · rw [hxa]
      exact Subgroup.subset_closure (by simp)
    · rw [Set.mem_singleton_iff] at hxb
      rw [hxb]
      have hmem : a * (a * b) ∈ Subgroup.closure ({a, a * b} : Set G) :=
        Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
      rwa [← mul_assoc, ha_mul, one_mul] at hmem

def H1 : Prop :=
  ∀ (n p : ℕ), Nat.Prime p → n / 2 < p →
    ∀ (w : Equiv.Perm (Fin n)) (x : Fin n),
      w x ≠ x → (w ^ p) x = x →
      w.cycleType.count p = 1 ∧ ∀ q ∈ w.cycleType, q ≠ p → ¬ (p ∣ q)

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (a b : Equiv.Perm (Fin n)),
    (∃ d : Fin n → ℕ,
      d ⟨0, hn⟩ = 0 ∧
      ∀ i : Fin n, i.val ≠ 0 → ∃ j : Fin n, d j < d i ∧ (a j = i ∨ b j = i)) →
    MulAction.IsPretransitive (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n)))) (Fin n)

def H3 : Prop :=
  ∃ (n p : ℕ) (hn : 5 ≤ n), Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    ∃ a b : Equiv.Perm (Fin n),
      a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 7 = 1 ∧ (a * b⁻¹ * a * b) ^ 10 = 1 ∧
      (∃ d : Fin n → ℕ,
        d ⟨0, by omega⟩ = 0 ∧
        ∀ i : Fin n, i.val ≠ 0 → ∃ j : Fin n, d j < d i ∧ (a j = i ∨ b j = i)) ∧
      ∃ w ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))),
        ∃ x : Fin n, w x ≠ x ∧ (w ^ p) x = x

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1.H3 := by
  intro hCycle hTrans hWit
  rcases hWit with ⟨n, p, hn, hp, hhalf, hpn, a, b, ha2, hb3, hab7, hcomm10, hd, w, hw, x, hwx, hwp⟩
  have ha_mul : a * a = 1 := by simpa [sq] using ha2
  let c : Equiv.Perm (Fin n) := a * b
  have hac : a * c = b := by
    simp only [c, ← mul_assoc, ha_mul, one_mul]
  have hac3 : (a * c) ^ 3 = 1 := by
    rw [hac]
    exact hb3
  have hac3_10 : (a * c ^ 3) ^ 10 = 1 := by
    have hconj : c * (a * c ^ 3) ^ 10 * c⁻¹ = 1 := by
      rw [← conj_pow]
      change ((a * b) * (a * (a * b) ^ 3) * (a * b)⁻¹) ^ 10 = 1
      rw [conj_ac3_eq_comm ha2 hb3]
      exact hcomm10
    calc
      (a * c ^ 3) ^ 10 = c⁻¹ * (c * (a * c ^ 3) ^ 10 * c⁻¹) * c := by group
      _ = c⁻¹ * 1 * c := by rw [hconj]
      _ = 1 := by group
  have hcl : Subgroup.closure ({a, c} : Set (Equiv.Perm (Fin n))) =
      Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))) :=
    closure_pair_ab_eq ha2
  have htrans : MulAction.IsPretransitive
      (Subgroup.closure ({a, c} : Set (Equiv.Perm (Fin n)))) (Fin n) := by
    rw [hcl]
    exact hTrans n (by omega) a b hd
  have hw' : w ∈ Subgroup.closure ({a, c} : Set (Equiv.Perm (Fin n))) := by
    rw [hcl]
    exact hw
  obtain ⟨hcnt, hndvd⟩ := hCycle n p hp hhalf w x hwx hwp
  exact ⟨n, p, hn, hp, hhalf, hpn, a, c, ha2, hab7, hac3, hac3_10, htrans, w, hw', hcnt, hndvd⟩

end OMA.R_mo_198749_R1_H2_R1_H3_R1
