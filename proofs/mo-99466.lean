import OMAStatements.S_mo_99466
import Mathlib

open OMA.S_mo_99466 Real in
theorem OMA.solution : type_of% @OMA.S_mo_99466.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X d r1 r2 lam x1 x2 hnn hsym hdef hr1 hr2 hlam
    unfold coneDist
    refine ⟨sqrt_nonneg _, by rw [hsym]; ring_nf, by simp [hr2], ?_, ?_⟩
    · conv_rhs => rw [← sqrt_sq hlam, ← sqrt_mul (sq_nonneg _)]
      ring_nf
    · rw [sqrt_eq_zero', ← hdef]
      constructor
      · intro h
        obtain rfl : r1 = r2 := by
          nlinarith [mul_nonneg (mul_nonneg hr1 hr2) (sub_nonneg.2 (cos_le_one (min (d x1 x2) π)))]
        rcases hr1.eq_or_lt with h1 | h1
        · exact .inl ⟨h1.symm, h1.symm⟩
        refine .inr ⟨rfl, ?_⟩
        by_contra hne
        have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_right _ _)
          (lt_min ((hnn x1 x2).lt_of_ne' hne) pi_pos)
        rw [cos_zero] at this
        nlinarith [mul_pos h1 h1]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩)
        · simp
        rw [h, min_eq_left pi_pos.le, cos_zero]
        linarith
  · intro X d r1 r2 r3 x1 x2 x3 hnn _ htri hr1 hr2 hr3
    have hp := pi_pos
    have h0 : min (d x1 x3) π ≤ min (d x1 x2) π + min (d x2 x3) π := by
      simp only [min_def]; split_ifs <;> linarith [htri x1 x2 x3, hnn x1 x2, hnn x2 x3]
    unfold coneDist
    set a := min (d x1 x2) π
    set b := min (d x2 x3) π
    set e := min (a + b) π
    have h1 := cos_le_cos_of_nonneg_of_le_pi (y := e) (le_min (hnn x1 x3) hp.le)
      (min_le_right _ _) (le_min h0 (min_le_right _ _))
    have h2 := cos_le_cos_of_nonneg_of_le_pi (x := e - a) (y := b)
      (sub_nonneg.2 (le_min (le_add_of_nonneg_right (le_min (hnn x2 x3) hp.le)) (min_le_right _ _)))
      (min_le_right _ _) (sub_le_iff_le_add'.2 (min_le_left _ _))
    rw [cos_sub] at h2
    have := dist_triangle (⟨r1, 0⟩ : ℂ) ⟨r2 * cos a, r2 * sin a⟩ ⟨r3 * cos e, r3 * sin e⟩
    simp only [Complex.dist_mk] at this
    refine (sqrt_le_sqrt ?_).trans (this.trans (add_le_add (sqrt_le_sqrt ?_) (sqrt_le_sqrt ?_)))
    · linear_combination 2 * mul_nonneg (mul_nonneg hr1 hr3) (sub_nonneg.2 h1) -
        r3 ^ 2 * sin_sq_add_cos_sq e
    · linear_combination r2 ^ 2 * sin_sq_add_cos_sq a
    · linear_combination r2 ^ 2 * sin_sq_add_cos_sq a + r3 ^ 2 * sin_sq_add_cos_sq e +
        2 * mul_nonneg (mul_nonneg hr2 hr3) (sub_nonneg.2 h2)
  · dsimp only
    rw [← sqrt_div_self']
    have hp := pi_pos
    have H : ∀ a b, circDistPi a b = π / 4 → coneDist circDistPi 1 a (√2 / 2) b = √2 / 2 ∧
        coneDist circDistPi (√2 / 2) a 1 b = √2 / 2 := by
      intro a b h
      unfold coneDist
      rw [h, min_eq_left (by linarith), cos_pi_div_four]
      constructor <;> rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)] <;>
        linarith [sq_sqrt zero_le_two]
    refine ⟨fun h => by linarith [(Prod.mk.inj h).2], ?_, (H _ _ ?_).1, (H _ _ ?_).2, (H _ _ ?_).1,
      (H _ _ ?_).2⟩
    rw [coneDist, show circDistPi 0 (π / 2) = π / 2 from ?_, min_eq_left (by linarith), cos_pi_div_two]
    · norm_num
    all_goals simp only [circDistPi, abs_eq_max_neg, max_def, min_def] <;> split_ifs <;> linarith
