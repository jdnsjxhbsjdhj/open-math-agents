import OMAReductions.R_mo_198749_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Involution-7-cycle and Bertrand prime-cycle reduction for (2,3,7;10)

Reduces `OMA.R_mo_198749_R1.H2` (existence of a primitive `(2,3,7;10)` permutation pair
containing a prime `p`-cycle with `p + 3 ≤ n`) to three clean, modular statements:
- `H1`: Any pretransitive subgroup of `Equiv.Perm (Fin n)` containing a prime `p`-cycle
  with `n / 2 < p` is preprimitive.
- `H2`: Any subgroup of `Equiv.Perm (Fin n)` containing an element `w` whose `cycleType`
  contains a unique prime `p` not dividing any other cycle length of `w` contains a `p`-cycle.
- `H3`: Existence of a pretransitive `(a, c)` pair in `Equiv.Perm (Fin n)` satisfying
  `a ^ 2 = 1`, `c ^ 7 = 1`, `(a * c) ^ 3 = 1`, `(a * c ^ 3) ^ 10 = 1`, and a word `w`
  in `Subgroup.closure {a, c}` with a unique prime `p`-cycle (`n / 2 < p`, `p + 3 ≤ n`)
  coprime to all other cycle lengths of `w`.

The reduction proves the exact algebraic equivalence between the `(a, c)` relations and
the standard `(2,3,7;10)` relations via `b = a * c` and `a⁻¹ * b⁻¹ * a * b = c * (a * c ^ 3) * c⁻¹`.
-/

namespace OMA.R_mo_198749_R1_H2_R1

private lemma comm_eq_conj_ac3 {G : Type*} [Group G] {a c : G}
    (ha2 : a ^ 2 = 1) (hac3 : (a * c) ^ 3 = 1) :
    a⁻¹ * (a * c)⁻¹ * a * (a * c) = c * (a * c ^ 3) * c⁻¹ := by
  have ha_mul : a * a = 1 := by simpa [sq] using ha2
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha_mul
  have hb_mul : (a * c) ^ 2 * (a * c) = 1 := by
    rw [← pow_succ]
    exact hac3
  have hb_inv : (a * c)⁻¹ = (a * c) ^ 2 := inv_eq_of_mul_eq_one_left hb_mul
  rw [ha_inv, hb_inv, sq]
  have h1 : a * (a * c * (a * c)) * a * (a * c) = c * a * c ^ 2 := by
    calc
      a * (a * c * (a * c)) * a * (a * c)
          = (a * a) * c * a * c * (a * a) * c := by simp only [mul_assoc]
      _ = 1 * c * a * c * 1 * c := by rw [ha_mul]
      _ = c * a * c ^ 2 := by simp only [one_mul, mul_one, sq, mul_assoc]
  have h2 : c * (a * c ^ 3) * c⁻¹ = c * a * c ^ 2 := by
    have hc3 : c ^ 3 = c ^ 2 * c := pow_succ c 2
    rw [hc3, ← mul_assoc, ← mul_assoc, mul_assoc (c * a * c ^ 2), mul_inv_cancel, mul_one]
  rw [h1, h2]

private lemma closure_pair_ac_eq {G : Type*} [Group G] {a c : G} (ha2 : a ^ 2 = 1) :
    Subgroup.closure ({a, a * c} : Set G) = Subgroup.closure ({a, c} : Set G) := by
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
    rcases hx with hxa | hxc
    · rw [hxa]
      exact Subgroup.subset_closure (by simp)
    · rw [Set.mem_singleton_iff] at hxc
      rw [hxc]
      have hmem : a * (a * c) ∈ Subgroup.closure ({a, a * c} : Set G) :=
        Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
      rwa [← mul_assoc, ha_mul, one_mul] at hmem

def H1 : Prop :=
  ∀ (n p : ℕ), Nat.Prime p → n / 2 < p →
    ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      MulAction.IsPretransitive G (Fin n) →
      (∃ g ∈ G, g.IsCycle ∧ g.support.card = p) →
      MulAction.IsPreprimitive G (Fin n)

def H2 : Prop :=
  ∀ (n p : ℕ), Nat.Prime p →
    ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      ∀ w ∈ G,
        w.cycleType.count p = 1 →
        (∀ q ∈ w.cycleType, q ≠ p → ¬ (p ∣ q)) →
        ∃ g ∈ G, g.IsCycle ∧ g.support.card = p

def H3 : Prop :=
  ∃ (n p : ℕ), 5 ≤ n ∧ Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    ∃ a c : Equiv.Perm (Fin n),
      a ^ 2 = 1 ∧ c ^ 7 = 1 ∧ (a * c) ^ 3 = 1 ∧ (a * c ^ 3) ^ 10 = 1 ∧
      MulAction.IsPretransitive (Subgroup.closure ({a, c} : Set (Equiv.Perm (Fin n)))) (Fin n) ∧
      ∃ w ∈ Subgroup.closure ({a, c} : Set (Equiv.Perm (Fin n))),
        w.cycleType.count p = 1 ∧ ∀ q ∈ w.cycleType, q ≠ p → ¬ (p ∣ q)

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1.H2 := by
  intro hPrim hExtract hWit
  rcases hWit with ⟨n, p, hn, hp, hhalf, hpn, a, c, ha2, hc7, hac3, hac3_10, htrans, w, hw, hcnt, hndvd⟩
  have ha_mul : a * a = 1 := by simpa [sq] using ha2
  let b : Equiv.Perm (Fin n) := a * c
  have hcl : Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))) =
      Subgroup.closure ({a, c} : Set (Equiv.Perm (Fin n))) :=
    closure_pair_ac_eq ha2
  have hab : a * b = c := by
    simp only [b, ← mul_assoc, ha_mul, one_mul]
  have hcomm10 : (a⁻¹ * b⁻¹ * a * b) ^ 10 = 1 := by
    change (a⁻¹ * (a * c)⁻¹ * a * (a * c)) ^ 10 = 1
    rw [comm_eq_conj_ac3 ha2 hac3, conj_pow, hac3_10, mul_one, mul_inv_cancel]
  have htrans' : MulAction.IsPretransitive
      (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n)))) (Fin n) := by
    rw [hcl]
    exact htrans
  have hw' : w ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))) := by
    rw [hcl]
    exact hw
  obtain ⟨g, hg, hgc, hgp⟩ := hExtract n p hp _ w hw' hcnt hndvd
  have hprim' : MulAction.IsPreprimitive
      (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n)))) (Fin n) :=
    hPrim n p hp hhalf _ htrans' ⟨g, hg, hgc, hgp⟩
  exact ⟨n, p, hn, hp, hpn, a, b, ha2, hac3, by rw [hab]; exact hc7, hcomm10, hprim', g, hg, hgc, hgp⟩

end OMA.R_mo_198749_R1_H2_R1
