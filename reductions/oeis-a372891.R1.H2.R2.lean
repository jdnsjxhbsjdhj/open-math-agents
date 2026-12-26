import OMAReductions.R_oeis_a372891_R1

-- Reduction oeis-a372891.R1.H2.R2 of step oeis-a372891.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a372891_R1_H2_R2

/-!
# Short squaring cycles for the 7 modulo 8 branch of OEIS A372891

A possible exception forces xᵢ = 2^(2^i) to be the center of three
consecutive nonzero squares, for every i. The quadratic character
expansion counts exactly (p-7)/8 available centers. Thus a full cycle
fits in this many steps. In fact finite_test bounds the index of the
first failure for any prime in this class, even without the inverse
power hypothesis. The two remaining cases concern exact odd and even
periods in the resulting range. Only a single period needs testing.

The identity for xᵢ-1 also occurs in AntiEliteTail.seven_no_inverse in
the parent reduction. Here it uses only the first i Fermat numbers.
-/

open Finset
open scoped Classical

/-- For an odd cycle, rule out passing each test over a single period. -/
def H1 : Prop :=
  ∀ (p L : ℕ), p.Prime → 97 ≤ p → (p % 120 = 71 ∨ p % 120 = 119) →
    5 ≤ L → 8*L + 7 ≤ p → Odd L →
    (2 : ZMod p)^(2^L) = 2 →
    (∀ i < L, ∀ j < L, (2 : ZMod p)^(2^i) = 2^(2^j) → i = j) →
    (∀ i < L, (2 : ZMod p)^(2^i+1) ≠ 1) →
    ∃ i < L, ¬ IsSquare (Nat.fermatNumber i : ZMod p)

/-- For an even cycle, check the two halves against the same tests. -/
def H2 : Prop :=
  ∀ (p L : ℕ), p.Prime → 97 ≤ p → (p % 120 = 71 ∨ p % 120 = 119) →
    5 ≤ L → 8*L + 7 ≤ p → Even L →
    (2 : ZMod p)^(2^L) = 2 →
    (∀ i < L, ∀ j < L, (2 : ZMod p)^(2^i) = 2^(2^j) → i = j) →
    (∀ i < L, (2 : ZMod p)^(2^i+1) ≠ 1) →
    ∃ i < L, ¬ IsSquare (Nat.fermatNumber i : ZMod p)

theorem pair_sum (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7) (a b : ZMod p) (h : a ≠ b) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x+a) * quadraticChar (ZMod p) (x+b)) = -1 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let e : Equiv.Perm (ZMod p) :=
    (((Equiv.addRight b).trans (Equiv.inv (ZMod p))).trans
      (Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr h))).trans (Equiv.addLeft 1)
  have f (x : ZMod p) : e x = 1 + (a-b) * (x+b)⁻¹ := rfl
  have hz : (∑ x : ZMod p, quadraticChar (ZMod p) (e x)) = 0 :=
    (Equiv.sum_comp e (quadraticChar (ZMod p))).trans (quadraticChar_sum_zero hc)
  calc
    _ = ∑ x : ZMod p, (quadraticChar (ZMod p) (e x) - if x = -b then (1 : ℤ) else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x = -b
      · subst x
        simp [f]
      · rw [if_neg hx, sub_zero, ← map_mul]
        have hb : x+b ≠ 0 := fun hh => hx (eq_neg_of_add_eq_zero_left hh)
        have ec : e x * (x+b) = x+a := by
          rw [f, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one]
          ring
        have eq : (x+a)*(x+b) = e x * (x+b)^2 := by rw [pow_two, ← mul_assoc, ec]
        rw [eq, map_mul, quadraticChar_sq_one' hb, mul_one]
    _ = -1 := by rw [sum_sub_distrib, hz]; simp

lemma expand_sum (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7)
    (hpair : ∀ a b : ZMod p, a ≠ b → (∑ x : ZMod p,
      quadraticChar (ZMod p) (x+a) * quadraticChar (ZMod p) (x+b)) = -1) :
    (∑ x : ZMod p, (1 + quadraticChar (ZMod p) (x-1)) *
      (1 + quadraticChar (ZMod p) x) * (1 + quadraticChar (ZMod p) (x+1))) =
      (p : ℤ) - 3 := by
  let χ := quadraticChar (ZMod p)
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hm : χ (-1) = -1 := by
    unfold χ
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff,
      ZMod.card]
    omega
  have hn (x : ZMod p) : χ (-x) = -χ x := by
    rw [neg_eq_neg_one_mul, map_mul, hm, neg_one_mul]
  have h0 : ∑ x : ZMod p, χ x = 0 := quadraticChar_sum_zero hc
  have hshift (a : ZMod p) : ∑ x : ZMod p, χ (x+a) = 0 :=
    (Fintype.sum_equiv (Equiv.addRight a) (fun x => χ (x+a)) χ (fun _ => rfl)).trans h0
  have hl := hshift (-1)
  have hr := hshift 1
  have h₁ := hpair (-1) 0 (neg_ne_zero.mpr one_ne_zero)
  have h₂ := hpair (-1) 1 (Ring.neg_one_ne_one_of_char_ne_two hc)
  have h₃ := hpair 0 1 zero_ne_one
  simp only [add_zero, ← sub_eq_add_neg] at hl h₁ h₂ h₃
  let f := fun x : ZMod p => χ (x-1) * χ x * χ (x+1)
  have hneg (x : ZMod p) : f (-x) = -f x := by
    unfold f
    rw [show -x-1 = -(x+1) by ring, show -x+1 = -(x-1) by ring, hn, hn, hn]
    ring
  have hcub : ∑ x : ZMod p, f x = 0 := by
    have e : ∑ x : ZMod p, f (-x) = ∑ x : ZMod p, f x :=
      Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
    simp_rw [hneg, sum_neg_distrib] at e
    omega
  calc
    _ = ∑ x : ZMod p, ((1 : ℤ) + χ (x-1) + χ x + χ (x+1) +
        χ (x-1) * χ x + χ (x-1) * χ (x+1) + χ x * χ (x+1) + f x) := by
      apply sum_congr rfl
      intro x _
      unfold f χ
      ring
    _ = _ := by
      simp only [sum_add_distrib, hl, h0, hr, hcub, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      unfold χ
      rw [h₁, h₂, h₃]
      ring

lemma weight_center (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7) (x : ZMod p) :
    (1 + quadraticChar (ZMod p) (x-1)) * (1 + quadraticChar (ZMod p) x) *
      (1 + quadraticChar (ZMod p) (x+1)) =
    (if x ≠ 1 ∧ IsSquare (x-1) ∧ IsSquare x ∧ IsSquare (x+1) then (8 : ℤ) else 0) +
      (if x = 1 then 4 else 0) := by
  by_cases hx : x = 1
  · subst x
    have hp2 : p ≠ 2 := by omega
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr hp2)
    have hχ : quadraticChar (ZMod p) 2 = 1 :=
      (quadraticChar_one_iff_isSquare h2).mpr ((ZMod.exists_sq_eq_two_iff hp2).mpr (.inr hp))
    rw [sub_self, quadraticChar_zero, map_one, one_add_one_eq_two (R := ZMod p), hχ]
    norm_num
  rw [if_neg hx]
  by_cases ha : IsSquare (x-1)
  · by_cases hb : IsSquare x
    · by_cases hc : IsSquare (x+1)
      · have hm : ¬ IsSquare (-1 : ZMod p) := by
          rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
          omega
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact hm (by simpa using ha)
        have hxp : x + 1 ≠ 0 := by
          intro h
          have e : x = -1 := eq_neg_of_add_eq_zero_left h
          exact hm (e ▸ hb)
        rw [if_pos ⟨hx, ha, hb, hc⟩,
          (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hx)).mpr ha,
          (quadraticChar_one_iff_isSquare hx0).mpr hb,
          (quadraticChar_one_iff_isSquare hxp).mpr hc]
        norm_num
      · simp [hc, quadraticChar_neg_one_iff_not_isSquare.mpr hc]
    · simp [hb, quadraticChar_neg_one_iff_not_isSquare.mpr hb]
  · simp [ha, quadraticChar_neg_one_iff_not_isSquare.mpr ha]

lemma three_count (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7) :
    8 * (univ.filter (fun x : ZMod p => x ≠ 1 ∧ IsSquare (x-1) ∧
      IsSquare x ∧ IsSquare (x+1))).card = p-7 := by
  have h := expand_sum p hp (pair_sum p hp)
  simp_rw [weight_center p hp] at h
  rw [sum_add_distrib, ← sum_filter] at h
  simp only [sum_const, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at h
  omega

open Function

lemma iter_square {p : ℕ} (i : ℕ) :
    (fun x : ZMod p => x^2)^[i] 2 = (2 : ZMod p)^(2^i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply', ih, pow_succ (2:ℕ), pow_mul]

lemma cycle_pos (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7) :
    0 < minimalPeriod (fun x : ZMod p => x^2) 2 := by
  let m := p/2
  have mo : Odd m := Nat.odd_iff.mpr (by unfold m; omega)
  have ht := Nat.totient_pos.mpr (show 0 < m by unfold m; omega)
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := fun hd => (by omega : 2 < p).not_ge (Nat.le_of_dvd (by decide) hd)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have he : (2 : ZMod p)^m = 1 := by
    obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_two_iff (show p ≠ 2 by omega)).mpr (Or.inr hp)
    have hne : a ≠ 0 := by rintro rfl; simp [htwo] at ha
    rw [ha, ← sq, ← pow_mul, show 2*m=p-1 by unfold m; omega, ZMod.pow_card_sub_one_eq_one hne]
  refine IsPeriodicPt.minimalPeriod_pos ht ?_
  unfold IsPeriodicPt IsFixedPt
  rw [iter_square]
  have hpow : 2^m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient mo.coprime_two_left
  obtain ⟨a,ha⟩ := hpow.symm.dvd'
  have hpos : 0 < 2^m.totient := by positivity
  rw [show 2^m.totient = 1+m*a by omega, pow_add, pow_mul, he, one_pow, mul_one, pow_one]

lemma prev_square {p : ℕ} (i : ℕ)
    (h : ∀ j < i, IsSquare ((Nat.fermatNumber j : ℕ) : ZMod p)) :
    IsSquare ((2 : ZMod p)^(2^i)-1) := by
  induction i with
  | zero => refine ⟨1, ?_⟩; norm_num
  | succ i ih =>
    have a := ih (fun j hj => h j (by omega))
    have b : IsSquare ((2 : ZMod p)^(2^i)+1) := by
      simpa [Nat.fermatNumber] using h i (by omega)
    rw [pow_succ (2:ℕ), pow_mul, show ((2 : ZMod p)^(2^i))^2-1 =
      ((2 : ZMod p)^(2^i)-1)*((2 : ZMod p)^(2^i)+1) by ring]
    exact a.mul b

lemma center_bound (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7) (n : ℕ)
    (hper : n ≤ minimalPeriod (fun x : ZMod p => x^2) 2)
    (h : ∀ i < n, IsSquare (Nat.fermatNumber i : ZMod p)) :
    8*n + 7 ≤ p := by
  let f := fun x : ZMod p => x^2
  let L := minimalPeriod f 2
  have hn : n ≤ L := hper
  let C := univ.filter (fun x : ZMod p => x ≠ 1 ∧ IsSquare (x-1) ∧
    IsSquare x ∧ IsSquare (x+1))
  have maps : Set.MapsTo (fun i => f^[i] 2) ↑(range n) ↑C := by
    intro i hi
    have hi' := mem_range.mp hi
    have hne : f^[i] 2 ≠ 1 := by
      intro he
      have fix : ∀ j : ℕ, f^[j] 1 = 1 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [iterate_succ_apply', ih]; simp [f]
      have hret : f^[L] 2 = 2 := iterate_minimalPeriod
      rw [← Nat.sub_add_cancel (show i ≤ L by omega), iterate_add_apply, he, fix] at hret
      have bad : (1 : ZMod p) = 0 := by linear_combination -hret
      exact one_ne_zero bad
    refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
    change IsSquare ((fun x : ZMod p => x^2)^[i] 2 - 1) ∧ _
    simp only [f, iter_square]
    exact ⟨prev_square i (fun j hj => h j (by omega)),
      ((ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr hp)).pow _,
      by simpa [Nat.fermatNumber] using h i hi'⟩
  have inj : Set.InjOn (fun i => f^[i] 2) ↑(range n) :=
    iterate_injOn_Iio_minimalPeriod.mono (fun _ hi => lt_of_lt_of_le (mem_range.mp hi) hn)
  have bound := card_le_card_of_injOn _ maps inj
  rw [card_range] at bound
  have eq : 8*C.card = p-7 := three_count p hp
  omega

/-- The first failure, if any, has index at most (p-7)/8.
In the reverse implication the initial segment forces a full return. -/
theorem finite_test (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7) :
    (∀ i, IsSquare (Nat.fermatNumber i : ZMod p)) ↔
      ∀ i ≤ (p-7)/8, IsSquare (Nat.fermatNumber i : ZMod p) := by
  refine ⟨fun h i _ => h i, ?_⟩
  intro h i
  let f := fun x : ZMod p => x^2
  let L := minimalPeriod f 2
  have pos : 0 < L := cycle_pos p hp
  have bound : L ≤ (p-7)/8 := by
    by_contra! hL
    have := center_bound p hp ((p-7)/8+1) hL (fun j hj => h j (by omega))
    omega
  have eq : f^[i%L] 2 = f^[i] 2 := iterate_mod_minimalPeriod_eq
  simp only [f, iter_square] at eq
  have hi := h (i%L) ((Nat.mod_lt i pos).le.trans bound)
  simpa only [Nat.fermatNumber, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, eq] using hi

/-- None of the first four returns can occur in either residue class. -/
lemma late_return (p : ℕ) (hprime : p.Prime) (big : 97 ≤ p)
    (hr : p % 120 = 71 ∨ p % 120 = 119) (L : ℕ) (pos : 0 < L)
    (ret : (2 : ZMod p)^(2^L) = 2) : 5 ≤ L := by
  have pp : 151 < p := by
    have h119 : p ≠ 119 := by rintro rfl; norm_num at hprime
    omega
  by_contra! small
  have div : p ∣ 2^(2^L)-2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have ge : 2 ≤ 2^(2^L) := by
      exact Nat.le_self_pow (by positivity) _
    rw [Nat.cast_sub ge, Nat.cast_pow, Nat.cast_ofNat, ret, sub_self]
  interval_cases L <;> norm_num at div
  · have := Nat.le_of_dvd (by decide : 0 < 2) div
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 14) div
    omega
  · rw [show 254 = 2*127 by decide, hprime.dvd_mul] at div
    rcases div with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  · rw [show 65534 = 2*7*31*151 by decide] at div
    simp only [hprime.dvd_mul] at div
    rcases div with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a372891_R1.H2 := by
  intro odd_case even_case p hprime big hr inv hs
  letI : Fact p.Prime := ⟨hprime⟩
  have hp : p % 8 = 7 := by omega
  let f := fun x : ZMod p => x^2
  let L := minimalPeriod f 2
  have ret : (2 : ZMod p)^(2^L) = 2 := by
    rw [← iter_square]
    exact iterate_minimalPeriod
  have inj (i : ℕ) (hi : i < L) (j : ℕ) (hj : j < L)
      (he : (2 : ZMod p)^(2^i) = 2^(2^j)) : i = j := by
    rw [← iter_square, ← iter_square] at he
    exact iterate_injOn_Iio_minimalPeriod hi hj he
  have lo : 5 ≤ L := late_return p hprime big hr L (cycle_pos p hp) ret
  have hi : 8*L + 7 ≤ p := center_bound p hp L le_rfl (fun i _ => hs i)
  have ex : ∃ i < L, ¬ IsSquare (Nat.fermatNumber i : ZMod p) := by
    rcases Nat.even_or_odd L with e|o
    · exact even_case p L hprime big hr lo hi e ret inj (fun i _ => inv i)
    · exact odd_case p L hprime big hr lo hi o ret inj (fun i _ => inv i)
  obtain ⟨i,_,h⟩ := ex
  exact h (hs i)

end OMA.R_oeis_a372891_R1_H2_R2
