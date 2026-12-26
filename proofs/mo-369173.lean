import OMAStatements.S_mo_369173

open OMA.S_mo_369173 Polynomial

namespace OMA.P369173

set_option maxRecDepth 8000 in
theorem mod3_cubic : ∀ R S Mm N : ZMod 3, N ≠ 0 →
    R ^ 3 * N ^ 2 - R * S ^ 2 * N ^ 2 - S ^ 3 * (N ^ 2 + Mm ^ 2) = 0 → R = 0 ∧ S = 0 := by
  decide

set_option maxRecDepth 8000 in
theorem mod3_quadratic : ∀ R S Mm N : ZMod 3, N ≠ 0 →
    R ^ 2 * N ^ 3 - S ^ 2 * (Mm ^ 3 - Mm * N ^ 2 - N ^ 3) = 0 → R = 0 ∧ S = 0 := by
  decide

theorem mul_den (x : ℚ) : x * (x.den : ℚ) = (x.num : ℚ) := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have h := div_mul_cancel₀ (x.num : ℚ) hd
  rwa [x.num_div_den] at h

theorem not_both (x : ℚ) (h1 : ((x.num : ℤ) : ZMod 3) = 0) (h2 : ((x.den : ℕ) : ZMod 3) = 0) : False := by
  have d1 : ((3 : ℕ) : ℤ) ∣ x.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h1
  have d2 : 3 ∣ x.den := (ZMod.natCast_eq_zero_iff _ 3).1 h2
  have d3 : 3 ∣ x.num.natAbs := Int.ofNat_dvd_left.1 d1
  have d4 : 3 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd d3 d2
  have d5 : Nat.gcd x.num.natAbs x.den = 1 := x.reduced
  rw [d5] at d4
  omega

theorem no_root_cubic (t x : ℚ) (ht : ¬ 3 ∣ t.den) : x ^ 3 - x - (1 + t ^ 2) ≠ 0 := by
  intro h
  have hx := mul_den x
  have htt := mul_den t
  have hQ : (x.num : ℚ) ^ 3 * (t.den : ℚ) ^ 2 - (x.num : ℚ) * (x.den : ℚ) ^ 2 * (t.den : ℚ) ^ 2
      - (x.den : ℚ) ^ 3 * ((t.den : ℚ) ^ 2 + (t.num : ℚ) ^ 2) = 0 := by
    rw [← hx, ← htt]
    linear_combination ((x.den : ℚ) ^ 3 * (t.den : ℚ) ^ 2) * h
  have hZ : (x.num : ℤ) ^ 3 * ((t.den : ℕ) : ℤ) ^ 2 - (x.num : ℤ) * ((x.den : ℕ) : ℤ) ^ 2 * ((t.den : ℕ) : ℤ) ^ 2
      - ((x.den : ℕ) : ℤ) ^ 3 * (((t.den : ℕ) : ℤ) ^ 2 + (t.num : ℤ) ^ 2) = 0 := by
    exact_mod_cast hQ
  have h3 : ((x.num : ℤ) : ZMod 3) ^ 3 * ((t.den : ℕ) : ZMod 3) ^ 2
      - ((x.num : ℤ) : ZMod 3) * ((x.den : ℕ) : ZMod 3) ^ 2 * ((t.den : ℕ) : ZMod 3) ^ 2
      - ((x.den : ℕ) : ZMod 3) ^ 3 * (((t.den : ℕ) : ZMod 3) ^ 2 + ((t.num : ℤ) : ZMod 3) ^ 2) = 0 := by
    have h4 := congrArg (Int.cast : ℤ → ZMod 3) hZ
    push_cast at h4
    exact h4
  have hN : ((t.den : ℕ) : ZMod 3) ≠ 0 := fun h0 => ht ((ZMod.natCast_eq_zero_iff _ 3).1 h0)
  obtain ⟨h5, h6⟩ := mod3_cubic _ _ _ _ hN h3
  exact not_both x h5 h6

theorem no_root_quadratic (t y : ℚ) (ht : ¬ 3 ∣ t.den) : y ^ 2 - (t ^ 3 - t - 1) ≠ 0 := by
  intro h
  have hy := mul_den y
  have htt := mul_den t
  have hQ : (y.num : ℚ) ^ 2 * (t.den : ℚ) ^ 3
      - (y.den : ℚ) ^ 2 * ((t.num : ℚ) ^ 3 - (t.num : ℚ) * (t.den : ℚ) ^ 2 - (t.den : ℚ) ^ 3) = 0 := by
    rw [← hy, ← htt]
    linear_combination ((y.den : ℚ) ^ 2 * (t.den : ℚ) ^ 3) * h
  have hZ : (y.num : ℤ) ^ 2 * ((t.den : ℕ) : ℤ) ^ 3
      - ((y.den : ℕ) : ℤ) ^ 2 * ((t.num : ℤ) ^ 3 - (t.num : ℤ) * ((t.den : ℕ) : ℤ) ^ 2 - ((t.den : ℕ) : ℤ) ^ 3) = 0 := by
    exact_mod_cast hQ
  have h3 : ((y.num : ℤ) : ZMod 3) ^ 2 * ((t.den : ℕ) : ZMod 3) ^ 3
      - ((y.den : ℕ) : ZMod 3) ^ 2 * (((t.num : ℤ) : ZMod 3) ^ 3
        - ((t.num : ℤ) : ZMod 3) * ((t.den : ℕ) : ZMod 3) ^ 2 - ((t.den : ℕ) : ZMod 3) ^ 3) = 0 := by
    have h4 := congrArg (Int.cast : ℤ → ZMod 3) hZ
    push_cast at h4
    exact h4
  have hN : ((t.den : ℕ) : ZMod 3) ≠ 0 := fun h0 => ht ((ZMod.natCast_eq_zero_iff _ 3).1 h0)
  obtain ⟨h5, h6⟩ := mod3_quadratic _ _ _ _ hN h3
  exact not_both y h5 h6

theorem natDegree_cubic (t : ℚ) : (cubic t).natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem natDegree_quadratic (t : ℚ) : (quadratic t).natDegree = 2 := by
  unfold quadratic
  compute_degree!

theorem irreducible_cubic (t : ℚ) (ht : ¬ 3 ∣ t.den) : Irreducible (cubic t) := by
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_cubic]; norm_num)
    (by rw [natDegree_cubic])]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have h1 : eval x (cubic t) = 0 := (Polynomial.mem_roots'.1 hx).2
  have h2 : eval x (cubic t) = x ^ 3 - x - (1 + t ^ 2) := by simp [cubic]
  rw [h2] at h1
  exact no_root_cubic t x ht h1

theorem irreducible_quadratic (t : ℚ) (ht : ¬ 3 ∣ t.den) : Irreducible (quadratic t) := by
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_quadratic])
    (by rw [natDegree_quadratic]; norm_num)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have h1 : eval x (quadratic t) = 0 := (Polynomial.mem_roots'.1 hx).2
  have h2 : eval x (quadratic t) = x ^ 2 - (t ^ 3 - t - 1) := by simp [quadratic]
  rw [h2] at h1
  exact no_root_quadratic t x ht h1

theorem small (x : ℝ) (hx : x ≤ 1) : x ^ 3 - x < 1 := by
  rcases le_or_gt x (-1) with h | h
  · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ -x) (by linarith : (0 : ℝ) ≤ -(x + 1)))
      (by linarith : (0 : ℝ) ≤ 1 - x)]
  · rcases le_or_gt x 0 with h0 | h0
    · nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ -x) 3]
    · nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - x)) (by linarith : (0 : ℝ) ≤ 1 + x)]

theorem real_unique (c x y : ℝ) (hc : 1 ≤ c) (hx : x ^ 3 - x = c) (hy : y ^ 3 - y = c) : x = y := by
  have hx1 : 1 < x := by
    by_contra h
    have := small x (not_lt.1 h)
    linarith
  have hy1 : 1 < y := by
    by_contra h
    have := small y (not_lt.1 h)
    linarith
  by_contra hne
  have h1 : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hne (sub_eq_zero.1 h2)
  · nlinarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hy1), mul_pos (sub_pos.2 hx1) (sub_pos.2 hx1),
      mul_pos (sub_pos.2 hy1) (sub_pos.2 hy1)]

theorem aeval_real (t : ℚ) (x : ℝ) : aeval x (cubic t) = x ^ 3 - x - (1 + (t : ℝ) ^ 2) := by
  simp [cubic]

theorem real_roots (t : ℚ) (x y : ℝ) (hx : x ∈ (cubic t).rootSet ℝ) (hy : y ∈ (cubic t).rootSet ℝ) : x = y := by
  have h1 := (Polynomial.mem_rootSet.1 hx).2
  have h2 := (Polynomial.mem_rootSet.1 hy).2
  rw [aeval_real] at h1 h2
  have hc : (1 : ℝ) ≤ 1 + (t : ℝ) ^ 2 := by nlinarith [sq_nonneg (t : ℝ)]
  exact real_unique (1 + (t : ℝ) ^ 2) x y hc (by linarith) (by linarith)

theorem card_complex (t : ℚ) (ht : ¬ 3 ∣ t.den) : Fintype.card ((cubic t).rootSet ℂ) = 3 := by
  rw [Polynomial.card_rootSet_eq_natDegree (irreducible_cubic t ht).separable (IsAlgClosed.splits _),
    natDegree_cubic]

theorem card_gal (t : ℚ) (ht : ¬ 3 ∣ t.den) : Nat.card (cubic t).Gal = 6 := by
  haveI : Fact (((cubic t).map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ
  have h3 := card_complex t ht
  have hreal : Fintype.card ((cubic t).rootSet ℝ) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    exact Subtype.ext (real_roots t a.1 b.1 a.2 b.2)
  have hb : Function.Bijective (Polynomial.Gal.galActionHom (cubic t) ℂ) := by
    apply Polynomial.Gal.galActionHom_bijective_of_prime_degree' (irreducible_cubic t ht)
    · rw [natDegree_cubic]; norm_num
    · rw [h3]; omega
    · rw [h3]; omega
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_perm, Nat.card_eq_fintype_card, h3]
  rfl

end OMA.P369173

open OMA.P369173 in
theorem OMA.solution : type_of% @OMA.S_mo_369173.main := by
  intro t ht
  exact ⟨irreducible_cubic t ht, real_roots t, card_complex t ht, card_gal t ht, irreducible_quadratic t ht⟩
