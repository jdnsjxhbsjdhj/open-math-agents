import OMAStatements.S_mo_211615

/-!
# Deuring's criterion for y^2 = x^3 - x: proofs

Source: https://mathoverflow.net/questions/211615

Modulo p, the number of square roots of a is 1 + a^((p-1)/2), so #E(F_p) is congruent to
1 + S with S the sum over x of (x^3 - x)^((p-1)/2). Expanding by the binomial theorem and using
power sums over F_p, S is minus the coefficient of x^(p-1), which vanishes when (p-1)/2 is odd
and is a unit times a central binomial coefficient (prime to p) when (p-1)/2 is even.
-/

open OMA.S_mo_211615 Finset

section
variable {p : ℕ} [hp : Fact p.Prime] [NeZero p]

private lemma two_ne (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)

private lemma card_sqrt (hp2 : p ≠ 2) (a : ZMod p) :
    (((univ.filter (fun y : ZMod p => y ^ 2 = a)).card : ℕ) : ZMod p) = 1 + a ^ (p / 2) := by
  have h2 := hp.out.two_le
  have hpos : p / 2 ≠ 0 := by omega
  by_cases ha : a = 0
  · have hfilt : univ.filter (fun y : ZMod p => y ^ 2 = a) = {0} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton, ha]
      constructor
      · intro hy
        first
          | exact (pow_eq_zero_iff (two_ne_zero)).mp hy
          | exact (pow_eq_zero_iff (by norm_num)).mp hy
          | (simpa using hy)
      · intro hy
        simp [hy]
    rw [hfilt, card_singleton, ha, zero_pow hpos]
    simp
  · by_cases hsq : IsSquare a
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact ha (by rw [hr, mul_zero])
      have hne : r ≠ -r := by
        intro h
        have h2r : 2 * r = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2r with h' | h'
        · exact two_ne hp2 h'
        · exact hr0 h'
      have hfilt : univ.filter (fun y : ZMod p => y ^ 2 = a) = {r, -r} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        rw [hr]
        constructor
        · intro h
          have h' : (y - r) * (y + r) = 0 := by linear_combination h
          rcases mul_eq_zero.mp h' with h'' | h''
          · left
            linear_combination h''
          · right
            linear_combination h''
        · rintro (h | h) <;> rw [h] <;> ring
      have heul : a ^ (p / 2) = 1 := (ZMod.euler_criterion (p := p) ha).mp ⟨r, hr⟩
      rw [hfilt, card_pair hne, heul]
      norm_num
    · have hne1 : a ^ (p / 2) ≠ 1 := fun h => hsq ((ZMod.euler_criterion (p := p) ha).mpr h)
      have hm1 : a ^ (p / 2) = -1 := by
        rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) ha with h | h
        · first
            | exact h
            | exact absurd h hne1
        · first
            | exact h
            | exact absurd h hne1
      have hfilt : univ.filter (fun y : ZMod p => y ^ 2 = a) = ∅ := by
        apply Finset.filter_false_of_mem
        intro y _ hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hfilt, card_empty, hm1]
      simp

private lemma count_eq :
    (univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card =
      ∑ x : ZMod p, (univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

private lemma aff_cast (hp2 : p ≠ 2) :
    (((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℕ) :
        ZMod p) = ∑ x : ZMod p, (x ^ 3 - x) ^ (p / 2) := by
  rw [count_eq, Nat.cast_sum]
  simp_rw [card_sqrt hp2]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul, zero_add]

private lemma psum_lt (e : ℕ) (he : e < p - 1) : ∑ x : ZMod p, x ^ e = 0 := by
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) e (by rw [ZMod.card]; exact he)

private lemma psum_top : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have h2 := hp.out.two_le
  have hx : ∀ x : ZMod p, x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
    intro x
    by_cases h0 : x = 0
    · subst h0
      rw [if_pos rfl, zero_pow (show p - 1 ≠ 0 by omega), sub_self]
    · rw [if_neg h0, ZMod.pow_card_sub_one_eq_one h0, sub_zero]
  rw [Finset.sum_congr rfl (fun x _ => hx x)]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul, if_pos (Finset.mem_univ _),
    zero_sub]

private lemma psum_shift (e : ℕ) (he : p ≤ e) :
    ∑ x : ZMod p, x ^ e = ∑ x : ZMod p, x ^ (e - (p - 1)) := by
  have h2 := hp.out.two_le
  obtain ⟨k, rfl⟩ : ∃ k, e = k + p := ⟨e - p, by omega⟩
  have hk : k + p - (p - 1) = k + 1 := by omega
  rw [hk]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pow_add, ZMod.pow_card, pow_succ]

private lemma psum (e : ℕ) (he : e < 2 * (p - 1)) :
    ∑ x : ZMod p, x ^ e = if e = p - 1 then -1 else 0 := by
  have h2 := hp.out.two_le
  split_ifs with h
  · rw [h]
    exact psum_top
  · rcases Nat.lt_or_ge e (p - 1) with h1 | h1
    · exact psum_lt e h1
    · rw [psum_shift e (by omega)]
      exact psum_lt _ (by omega)

omit [NeZero p] in
private lemma expand (x : ZMod p) (h : ℕ) :
    (x ^ 3 - x) ^ h =
      ∑ j ∈ range (h + 1), ((-1) ^ (h - j) * (h.choose j : ZMod p)) * x ^ (h + 2 * j) := by
  rw [sub_eq_add_neg (x ^ 3) x, add_pow]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j < h + 1 := Finset.mem_range.mp hj
  rw [show h + 2 * j = 3 * j + (h - j) by omega, pow_add, pow_mul, neg_pow x (h - j)]
  ring

private lemma S_eq (hp2 : p ≠ 2) :
    ∑ x : ZMod p, (x ^ 3 - x) ^ (p / 2) =
      ∑ j ∈ range (p / 2 + 1), ((-1) ^ (p / 2 - j) * ((p / 2).choose j : ZMod p)) *
        (if p / 2 + 2 * j = p - 1 then -1 else 0) := by
  have h2 := hp.out.two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  simp_rw [expand _ (p / 2)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j < p / 2 + 1 := Finset.mem_range.mp hj
  rw [← Finset.mul_sum, psum (p / 2 + 2 * j) (by omega)]

omit [NeZero p] in
private lemma choose_ne (n k : ℕ) (hk : k ≤ n) (hn : n < p) :
    ((n.choose k : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ n.choose k := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h
  have hf : p ∣ Nat.factorial n := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    exact (hd.mul_right _).mul_right _
  have := (Nat.Prime.dvd_factorial hp.out).mp hf
  omega

private lemma S_zero (hp2 : p ≠ 2) (h3 : p % 4 = 3) :
    ∑ x : ZMod p, (x ^ 3 - x) ^ (p / 2) = 0 := by
  rw [S_eq hp2]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg (show ¬ (p / 2 + 2 * j = p - 1) by omega), mul_zero]

private lemma S_ne (hp2 : p ≠ 2) (h1 : p % 4 = 1) :
    ∑ x : ZMod p, (x ^ 3 - x) ^ (p / 2) ≠ 0 := by
  have h2 := hp.out.two_le
  have hneg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [S_eq hp2, Finset.sum_eq_single (p / 4)]
  · rw [if_pos (show p / 2 + 2 * (p / 4) = p - 1 by omega)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hneg)
      (choose_ne (p / 2) (p / 4) (by omega) (by omega))) hneg
  · intro j _ hj
    rw [if_neg (show ¬ (p / 2 + 2 * j = p - 1) by omega), mul_zero]
  · intro hm
    exact absurd (Finset.mem_range.mpr (by omega : p / 4 < p / 2 + 1)) hm

private lemma key (hp2 : p ≠ 2) :
    ((pointCount p : ℕ) : ZMod p) = (∑ x : ZMod p, (x ^ 3 - x) ^ (p / 2)) + 1 := by
  unfold pointCount
  rw [Nat.cast_add, Nat.cast_one, aff_cast hp2]

private lemma ss_iff (hp2 : p ≠ 2) : Supersingular p ↔ p % 4 = 3 := by
  unfold Supersingular
  rw [key hp2]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  constructor
  · intro h
    by_contra h3
    have h1 : p % 4 = 1 := by omega
    apply S_ne hp2 h1
    linear_combination h
  · intro h3
    rw [S_zero hp2 h3, zero_add]

end

theorem OMA.solution : type_of% @OMA.S_mo_211615.main := by
  intro p _ _ hp2
  have h := ss_iff hp2
  exact ⟨h, h.trans (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).symm⟩
