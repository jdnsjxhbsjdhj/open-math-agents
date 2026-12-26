import OMAStatements.S_mo_513004
import Mathlib

namespace OMA_Helpers

lemma sum_pow_aux (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : p = 2 * m + 1) (hm0 : 0 < m)
    (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    ∑ x : ZMod p, x ^ (m + i + (m - j)) = if i = j then -1 else 0 := by
  have hlt : ∀ k, k < 2 * m → ∑ x : ZMod p, x ^ k = 0 := by
    intro k hk
    apply FiniteField.sum_pow_lt_card_sub_one
    rw [ZMod.card]
    omega
  split_ifs with h
  · subst h
    have e : m + i + (m - i) = p - 1 := by omega
    rw [e]
    have h1 : ∀ x : ZMod p, x ^ (p - 1) = 1 - if x = 0 then 1 else 0 := by
      intro x
      split_ifs with hx
      · subst hx
        rw [zero_pow (by omega)]
        ring
      · rw [ZMod.pow_card_sub_one_eq_one hx]
        ring
    simp [h1, Finset.sum_sub_distrib]
  · rcases lt_or_gt_of_ne h with h | h
    · exact hlt _ (by omega)
    · rw [← hlt (i - j) (by omega)]
      apply Finset.sum_congr rfl
      intro x _
      have e : m + i + (m - j) = p + (i - j - 1) := by omega
      have e2 : i - j = 1 + (i - j - 1) := by omega
      rw [e, pow_add, ZMod.pow_card]
      conv_rhs => rw [e2, pow_add, pow_one]

lemma sum_f (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : p = 2 * m + 1) (hm0 : 0 < m)
    (lam : ZMod p) :
    ∑ x : ZMod p, (x * (x - 1) * (x - lam)) ^ m =
      -((-1 : ZMod p) ^ m) * ∑ i ∈ Finset.range (m + 1), ((m.choose i : ZMod p) ^ 2 * lam ^ i) := by
  have h1 : ∀ x : ZMod p, (x * (x - 1) * (x - lam)) ^ m =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((-1) ^ (m - i) * (m.choose i : ZMod p) * ((-lam) ^ j * (m.choose j : ZMod p))) *
          x ^ (m + i + (m - j)) := by
    intro x
    rw [mul_pow, mul_pow, sub_eq_add_neg x 1, sub_eq_neg_add x lam, add_pow, add_pow,
      mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [← Finset.mul_sum, sum_pow_aux p m hm hm0 i i hi' hi', if_pos rfl, neg_pow lam]
    have e : (-1 : ZMod p) ^ m = (-1) ^ (m - i) * (-1) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [e]
    ring
  · intro j hj hne
    have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
    rw [← Finset.mul_sum, sum_pow_aux p m hm hm0 i j hi' hj', if_neg (Ne.symm hne), mul_zero]
  · intro h
    exact absurd hi h

lemma count_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (lam : ZMod p) :
    (OMA.S_mo_513004.legendreCount p lam : ZMod p) =
      ∑ x : ZMod p, (x * (x - 1) * (x - lam)) ^ (p / 2) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h1 : ∀ a : ZMod p,
      (((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = a)).card : ZMod p)
        = a ^ (p / 2) + 1 := by
    intro a
    have h := quadraticChar_card_sqrts hc a
    have h2 := quadraticChar_eq_pow_of_char_ne_two' hc a
    rw [ZMod.card] at h2
    rw [← h2]
    have h3 := congrArg (Int.cast : ℤ → ZMod p) h
    push_cast at h3
    rw [← h3]
    congr 2
    ext y
    simp
  unfold OMA.S_mo_513004.legendreCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  push_cast
  simp_rw [h1]
  simp [Finset.sum_add_distrib]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_513004.main := by
  intro p _ hp lam m
  have hpr : p.Prime := Fact.out
  have hodd := hpr.eq_two_or_odd
  have h2 := hpr.two_le
  have hm : p = 2 * m + 1 := by omega
  have hm0 : 0 < m := by omega
  have e : p / 2 = m := by omega
  have key : (OMA.S_mo_513004.legendreCount p lam : ZMod p) =
      -((-1 : ZMod p) ^ m) * OMA.S_mo_513004.hassePoly p lam := by
    rw [OMA_Helpers.count_eq p hp lam, e, OMA_Helpers.sum_f p m hm hm0 lam]
    rfl
  have key2 : (((p : ℤ) - (OMA.S_mo_513004.legendreCount p lam : ℤ) : ℤ) : ZMod p) =
      (-1 : ZMod p) ^ m * OMA.S_mo_513004.hassePoly p lam := by
    push_cast
    rw [key, ZMod.natCast_self]
    ring
  refine ⟨key, key2, ?_⟩
  rw [key2]
  have hne : (-1 : ZMod p) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simp [hne]
