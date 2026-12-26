import OMAStatements.S_mo_338880
import Mathlib

namespace OMA_Helpers
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma chi_sq (x : F) : quadraticChar F x * quadraticChar F x = 1 - if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · simp [h]
  · rw [if_neg h, ← pow_two, quadraticChar_sq_one h]; simp

lemma sum_chi_sq : ∑ x : F, quadraticChar F x * quadraticChar F x = (Fintype.card F : ℤ) - 1 := by
  simp_rw [chi_sq]
  simp [Finset.sum_sub_distrib]

lemma inner (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F (a - k) * quadraticChar F (b - k)
      = (Fintype.card F : ℤ) * (if a = b then 1 else 0) - 1 := by
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, mul_one, ← sum_chi_sq (F := F)]
    exact (Equiv.subLeft a).sum_comp (fun x => quadraticChar F x * quadraticChar F x)
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [if_neg h]
    have e : ∑ x : F, quadraticChar F (a - (a + (b - a) * x)) * quadraticChar F (b - (a + (b - a) * x))
        = ∑ k : F, quadraticChar F (a - k) * quadraticChar F (b - k) :=
      Equiv.sum_comp ((Equiv.mulLeft₀ (b - a) hc).trans (Equiv.addLeft a))
        (fun k => quadraticChar F (a - k) * quadraticChar F (b - k))
    rw [← e]
    have j := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic F).inv, jacobiSum] at j
    have h1 : ∀ x : F, quadraticChar F (a - (a + (b - a) * x)) * quadraticChar F (b - (a + (b - a) * x))
        = quadraticChar F (-1) * (quadraticChar F x * quadraticChar F (1 - x)) := by
      intro x
      have e1 : a - (a + (b - a) * x) = (b - a) * ((-1) * x) := by ring
      have e2 : b - (a + (b - a) * x) = (b - a) * (1 - x) := by ring
      rw [e1, e2, map_mul, map_mul, map_mul]
      have := chi_sq (b - a)
      rw [if_neg hc] at this
      linear_combination (quadraticChar F (-1) * quadraticChar F x * quadraticChar F (1 - x)) * this
    simp_rw [h1]
    rw [← Finset.mul_sum, j]
    have := chi_sq (-1 : F)
    rw [if_neg (by simp)] at this
    linarith

noncomputable def S (k : F) : ℤ := ∑ x : F, quadraticChar F (x * (x ^ 2 - k))

lemma S_neg (k : F) : S k = quadraticChar F (-1) * S k := by
  have e : ∑ x : F, quadraticChar F (-x * ((-x) ^ 2 - k)) = S k :=
    Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (x * (x ^ 2 - k)))
  conv_lhs => rw [← e]
  rw [S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← map_mul]; congr 1; ring

lemma S_even (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) (k : F) : ∃ A, S k = 2 * A := by
  have : ((S k : ℤ) : ZMod 2) = 0 := by
    rw [S, Int.cast_sum]
    refine Finset.sum_involution (fun x _ => -x) ?_ ?_ (by simp) (by simp)
    · intro x _
      have : quadraticChar F (-x * ((-x) ^ 2 - k)) = quadraticChar F (x * (x ^ 2 - k)) := by
        rw [show -x * ((-x) ^ 2 - k) = (-1) * (x * (x ^ 2 - k)) by ring, map_mul, h1, one_mul]
      rw [this]; exact CharTwo.add_self_eq_zero _
    · intro x _ hx h
      apply hx
      have : x = 0 := (Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h
      simp [this]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this

lemma S_scale (k t : F) (ht : t ≠ 0) : S (k * t ^ 2) = quadraticChar F t * S k := by
  have e : ∑ x : F, quadraticChar F ((t * x) * ((t * x) ^ 2 - k * t ^ 2)) = S (k * t ^ 2) :=
    Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 - k * t ^ 2)))
  rw [← e, S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := chi_sq t
  rw [if_neg ht] at this
  rw [show t * x * ((t * x) ^ 2 - k * t ^ 2) = t * t * t * (x * (x ^ 2 - k)) by ring,
    map_mul, map_mul, map_mul]
  linear_combination (quadraticChar F t * quadraticChar F (x * (x ^ 2 - k))) * this

lemma S_zero (hF : ringChar F ≠ 2) : S (0 : F) = 0 := by
  rw [← quadraticChar_sum_zero hF, S]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_zero, pow_two, map_mul, map_mul]
  by_cases h : x = 0
  · simp [h]
  · have := chi_sq x
    rw [if_neg h] at this
    rw [this]; simp

lemma sum_S (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) :
    ∑ k : F, S k ^ 2 = 2 * (Fintype.card F : ℤ) * (Fintype.card F - 1) := by
  have e1 : ∑ k : F, S k ^ 2 = ∑ x : F, ∑ y : F, quadraticChar F x * quadraticChar F y *
      ∑ k : F, quadraticChar F (x ^ 2 - k) * quadraticChar F (y ^ 2 - k) := by
    simp_rw [pow_two (S _), S, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul]; ring
  have e2 : ∀ x : F, ∑ y : F, quadraticChar F x * quadraticChar F y *
      ((Fintype.card F : ℤ) * (if x ^ 2 = y ^ 2 then 1 else 0) - 1)
      = 2 * (Fintype.card F : ℤ) * (quadraticChar F x * quadraticChar F x) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hne : x ≠ -x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h.symm)
    have e3 : ∀ y : F, quadraticChar F x * quadraticChar F y *
      ((Fintype.card F : ℤ) * (if x ^ 2 = y ^ 2 then 1 else 0) - 1)
      = (Fintype.card F : ℤ) * quadraticChar F x * (if y = x then quadraticChar F y else 0)
       + (Fintype.card F : ℤ) * quadraticChar F x * (if y = -x then quadraticChar F y else 0)
       - quadraticChar F x * quadraticChar F y := by
      intro y
      by_cases h2 : y = x
      · rw [h2, if_pos rfl, if_pos rfl, if_neg hne]; ring
      by_cases h3 : y = -x
      · rw [h3, if_pos (neg_sq x).symm, if_neg hne.symm, if_pos rfl]; ring
      have : ¬ x ^ 2 = y ^ 2 := by
        intro h
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h | h
        · exact h2 h
        · exact h3 h
      rw [if_neg h2, if_neg h3, if_neg this]; ring
    simp_rw [e3]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, quadraticChar_sum_zero hF]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← neg_one_mul x, map_mul, h1]; ring
  rw [e1]
  simp_rw [inner hF, e2]
  rw [← Finset.mul_sum, sum_chi_sq]

lemma key (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) (n : F)
    (hn : quadraticChar F n = -1) : S (1 : F) ^ 2 + S n ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have sc : ∀ k t : F, t ≠ 0 → S (k * t ^ 2) ^ 2 = S k ^ 2 := by
    intro k t ht
    rw [S_scale k t ht, mul_pow, quadraticChar_sq_one ht, one_mul]
  have e : ∀ k : F, 2 * S k ^ 2 = (quadraticChar F k * quadraticChar F k) * (S (1 : F) ^ 2 + S n ^ 2)
      + quadraticChar F k * (S (1 : F) ^ 2 - S n ^ 2) := by
    intro k
    by_cases hk : k = 0
    · simp [hk, S_zero hF]
    rcases quadraticChar_dichotomy hk with h | h
    · obtain ⟨t, rfl⟩ := (quadraticChar_one_iff_isSquare hk).mp h
      have ht : t ≠ 0 := by rintro rfl; simp at hk
      have := sc 1 t ht
      rw [one_mul, pow_two t] at this
      rw [h, this]; ring
    · have h' : quadraticChar F (k * n) = 1 := by rw [map_mul, h, hn]; norm_num
      obtain ⟨t, ht'⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk hn0)).mp h'
      have ht : t ≠ 0 := by rintro rfl; simp [hk, hn0] at ht'
      have := sc n (t / n) (div_ne_zero ht hn0)
      rw [show n * (t / n) ^ 2 = k by field_simp; linear_combination -ht'] at this
      rw [h, this]; ring
  have s := Finset.sum_congr (rfl : (Finset.univ : Finset F) = Finset.univ) fun k _ => e k
  rw [← Finset.mul_sum, sum_S hF h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_chi_sq, quadraticChar_sum_zero hF] at s
  have hc : (Fintype.card F : ℤ) - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  apply mul_left_cancel₀ hc
  linarith

lemma count (hF : ringChar F ≠ 2) :
    (Nat.card {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} : ℤ) = Fintype.card F + S (1 : F) := by
  have e : {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} ≃ Σ x : F, {y : F // y ^ 2 = x ^ 3 - x} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  have : ∀ x : F, ((Fintype.card {y : F // y ^ 2 = x ^ 3 - x} : ℕ) : ℤ)
      = 1 + quadraticChar F (x * (x ^ 2 - 1)) := by
    intro x
    have := quadraticChar_card_sqrts hF (x ^ 3 - x)
    rw [show x * (x ^ 2 - 1) = x ^ 3 - x by ring, add_comm, ← this, Set.toFinset_card]
    norm_cast
  simp_rw [this]
  rw [Finset.sum_add_distrib, S]; simp

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_338880.main := by
  intro p hp
  haveI := Fact.mk hp
  have hc : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hF : ringChar (ZMod p) ≠ 2 := by rw [hc]; omega
    have h1 : quadraticChar (ZMod p) (-1) = 1 := by
      rw [quadraticChar_neg_one hF, hcard, ZMod.χ₄_nat_one_mod_four h]
    obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
    obtain ⟨A, hA⟩ := S_even hF h1 (1 : ZMod p)
    obtain ⟨B, hB⟩ := S_even hF h1 n
    have k := key hF h1 n hn
    have c := count hF
    rw [hA, hB, hcard] at k
    rw [hA, hcard] at c
    refine ⟨-A, B, by linarith, ?_⟩
    rw [OMA.S_mo_338880.ptCount, c]; ring
  · have hF : ringChar (ZMod p) ≠ 2 := by rw [hc]; omega
    have h1 : quadraticChar (ZMod p) (-1) = -1 := by
      rw [quadraticChar_neg_one hF, hcard, ZMod.χ₄_nat_three_mod_four h]
    have s := S_neg (1 : ZMod p)
    have c := count hF
    rw [h1] at s
    rw [hcard] at c
    rw [OMA.S_mo_338880.ptCount]
    omega
