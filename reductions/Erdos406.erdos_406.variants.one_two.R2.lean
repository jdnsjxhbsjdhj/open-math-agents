import FormalConjectures.ErdosProblems.«406»

/-!
# A residue-class reduction for Erdős Problem 406

The last three ternary digits exclude ten exponent classes modulo 18.
The other eight classes are left open above exponent 15.

Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos406_erdos_406_variants_one_two_R2

private theorem residue_cases (k : ℕ) :
    k % 18 ∈ [0, 1, 2, 3, 5, 6, 7, 12, 13, 16] ∨
    k % 18 ∈ [4, 8, 9, 10, 11, 14, 15, 17] := by
  have table : ∀ r : Fin 18,
      r.val ∈ [0, 1, 2, 3, 5, 6, 7, 12, 13, 16] ∨
      r.val ∈ [4, 8, 9, 10, 11, 14, 15, 17] := by decide
  exact table ⟨k % 18, Nat.mod_lt _ (by decide)⟩

/-- In these ten classes, one of the three least significant ternary digits is zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k % 18 ∈ [0, 1, 2, 3, 5, 6, 7, 12, 13, 16] →
    0 ∈ Nat.digits 3 (2 ^ k)

/-- The remaining classes above exponent 15 require an obstruction beyond those three digits. -/
def H2 : Prop :=
  ∀ k : ℕ, 15 < k → k % 18 ∈ [4, 8, 9, 10, 11, 14, 15, 17] →
    0 ∈ Nat.digits 3 (2 ^ k)

theorem main : H1 → H2 → type_of% @Erdos406.erdos_406.variants.one_two := by
  intro h1 h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨15, rfl⟩
  · have hd : Nat.digits 3 (2 ^ 15) = [2, 2, 1, 1, 2, 2, 2, 2, 1, 1] := by decide
    rw [hd]
    intro d hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd' ⊢
    tauto
  · intro n hn
    change n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [1, 2] at hn
    rcases hn with ⟨⟨k, rfl⟩, hd⟩
    by_cases hk : k ≤ 15
    · exact Nat.pow_le_pow_right (by decide) hk
    · have hz : 0 ∈ Nat.digits 3 (2 ^ k) := by
        rcases residue_cases k with hr | hr
        · exact h1 k (by omega) hr
        · exact h2 k (by omega) hr
      exact ((by decide : 0 ∉ ([1, 2] : List ℕ)) (hd hz)).elim

private theorem pow_mod_period (k : ℕ) : (2 : ℕ) ^ k % 27 = 2 ^ (k % 18) % 27 := by
  have hperiod : (2 : ℕ) ^ 18 ≡ 1 [MOD 27] := by decide
  have hm := (Nat.ModEq.refl (n := 27) ((2 : ℕ) ^ (k % 18))).mul (hperiod.pow (k / 18))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hm
  exact hm

theorem special_case : H1 := by
  intro k hk hr
  have table : ∀ r : Fin 18, r.val ∈ [0, 1, 2, 3, 5, 6, 7, 12, 13, 16] →
      ∃ i : Fin 3, ((2 : ℕ) ^ r.val % 27) / 3 ^ i.val % 3 = 0 := by decide
  obtain ⟨i, hi⟩ := table ⟨k % 18, Nat.mod_lt _ (by decide)⟩ hr
  change ((2 : ℕ) ^ (k % 18) % 27) / 3 ^ i.val % 3 = 0 at hi
  rw [← pow_mod_period] at hi
  have hsmall : (3 : ℕ) ^ i.val ≤ 2 ^ k := calc
    (3 : ℕ) ^ i.val ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
    _ ≤ 2 ^ 5 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hidx : i.val < (Nat.digits 3 (2 ^ k)).length :=
    (Nat.lt_digits_length_iff (by decide) _).2 hsmall
  have hdigit : (2 : ℕ) ^ k / 3 ^ i.val % 3 = 0 := by
    have hil : i.val < 3 := i.isLt
    interval_cases i.val <;> norm_num at hi ⊢ <;> omega
  have hzero : (Nat.digits 3 (2 ^ k))[i.val] = 0 := by
    rw [← List.getD_eq_getElem _ (d := 0) hidx, Nat.getD_digits _ _ (by decide)]
    exact hdigit
  rw [← hzero]
  exact List.getElem_mem hidx

end OMA.R_Erdos406_erdos_406_variants_one_two_R2
