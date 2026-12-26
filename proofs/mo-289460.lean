import OMAStatements.S_mo_289460

open OMA.S_mo_289460

theorem form_scale (n : ℕ) (p : ℤ) (a : ℕ → ℤ) (x y : ℤ) :
    form n a (p * x) (p * y) = p ^ n * form n a x y := by
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by
    have := Finset.mem_range.1 hi
    omega
  have hp : p ^ n = p ^ (n - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hin]
  rw [hp, mul_pow, mul_pow]
  ring

theorem eis_x (n : ℕ) (p : ℤ) (a : ℕ → ℤ) (hp : Prime p) (h0 : ¬ p ∣ a 0)
    (hi : ∀ i, 1 ≤ i → i ≤ n → p ∣ a i) (x y : ℤ) (h : p ∣ form n a x y) : p ∣ x := by
  unfold form at h
  rw [Finset.sum_range_succ'] at h
  have h1 : p ∣ ∑ i ∈ Finset.range n, a (i + 1) * x ^ (n - (i + 1)) * y ^ (i + 1) := by
    apply Finset.dvd_sum
    intro i hi'
    have hin : i < n := Finset.mem_range.1 hi'
    have h3 : p ∣ a (i + 1) := hi (i + 1) (by omega) (by omega)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h3 _) _
  have h2 : p ∣ a 0 * x ^ (n - 0) * y ^ 0 := (dvd_add_right h1).1 h
  rw [pow_zero, mul_one, Nat.sub_zero] at h2
  rcases hp.dvd_or_dvd h2 with h3 | h3
  · exact absurd h3 h0
  · exact hp.dvd_of_dvd_pow h3

theorem eis_both (n : ℕ) (p : ℤ) (a : ℕ → ℤ) (hn : 2 ≤ n) (hp : Prime p) (h0 : ¬ p ∣ a 0)
    (hi : ∀ i, 1 ≤ i → i ≤ n → p ∣ a i) (hn2 : ¬ p ^ 2 ∣ a n) (x y : ℤ)
    (h : p ^ 2 ∣ form n a x y) : p ∣ x ∧ p ∣ y := by
  have hx : p ∣ x := eis_x n p a hp h0 hi x y ((dvd_pow_self p two_ne_zero).trans h)
  refine ⟨hx, ?_⟩
  unfold form at h
  rw [Finset.sum_range_succ] at h
  have h1 : p ^ 2 ∣ ∑ i ∈ Finset.range n, a i * x ^ (n - i) * y ^ i := by
    apply Finset.dvd_sum
    intro i hi'
    have hin : i < n := Finset.mem_range.1 hi'
    rcases Nat.eq_zero_or_pos i with h0i | hpos
    · have h5 : p ^ 2 ∣ x ^ (n - i) := by
        rw [h0i, Nat.sub_zero]
        exact (pow_dvd_pow_of_dvd hx 2).trans (pow_dvd_pow x hn)
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h5 _) _
    · have ha : p ∣ a i := hi i hpos hin.le
      have hx2 : p ∣ x ^ (n - i) := dvd_pow hx (by omega)
      have h5 : p ^ 2 ∣ a i * x ^ (n - i) := by
        rw [pow_two]
        exact mul_dvd_mul ha hx2
      exact Dvd.dvd.mul_right h5 _
  have h2 : p ^ 2 ∣ a n * x ^ (n - n) * y ^ n := (dvd_add_right h1).1 h
  rw [Nat.sub_self, pow_zero, mul_one] at h2
  obtain ⟨m, hm⟩ := hi n (by omega) le_rfl
  have hm2 : ¬ p ∣ m := by
    intro hpm
    apply hn2
    rw [hm, pow_two]
    exact mul_dvd_mul_left p hpm
  rw [hm, pow_two, mul_assoc] at h2
  have h3 : p ∣ m * y ^ n := (mul_dvd_mul_iff_left hp.ne_zero).1 h2
  rcases hp.dvd_or_dvd h3 with h4 | h4
  · exact absurd h4 hm2
  · exact hp.dvd_of_dvd_pow h4

theorem eis_val (n : ℕ) (p : ℤ) (a : ℕ → ℤ) (hn : 2 ≤ n) (hp : Prime p) (h0 : ¬ p ∣ a 0)
    (hi : ∀ i, 1 ≤ i → i ≤ n → p ∣ a i) (hn2 : ¬ p ^ 2 ∣ a n) :
    ∀ (j : ℕ) (x y : ℤ), p ^ j ∣ form n a x y → ¬ p ^ (j + 1) ∣ form n a x y →
      j % n = 0 ∨ j % n = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x y h1 h2
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rcases Nat.lt_or_ge j 1 with hj1 | hj1
      · left
        have : j = 0 := by omega
        rw [this]
        exact Nat.zero_mod n
      · right
        have : j = 1 := by omega
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
    · have h22 : p ^ 2 ∣ form n a x y := (pow_dvd_pow p hj).trans h1
      obtain ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ := eis_both n p a hn hp h0 hi hn2 x y h22
      rw [hx2, hy2, form_scale] at h1 h2
      have hjn : n ≤ j := by
        by_contra hlt
        exact h2 ((pow_dvd_pow p (by omega : j + 1 ≤ n)).trans (dvd_mul_right _ _))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjn
      rw [hk] at h1 h2
      have hk1 : p ^ k ∣ form n a x2 y2 := by
        rw [pow_add] at h1
        exact (mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)).1 h1
      have hk2 : ¬ p ^ (k + 1) ∣ form n a x2 y2 := by
        intro h
        apply h2
        rw [show n + k + 1 = n + (k + 1) by ring, pow_add]
        exact mul_dvd_mul_left _ h
      have h3 := ih k (by omega) x2 y2 hk1 hk2
      rw [hk, Nat.add_mod_left]
      exact h3

/-- Coefficients of a cubic as a function on the naturals. -/
def coef3 (a b c d : ℤ) : ℕ → ℤ := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem cubic_eq_form (a b c d x y : ℤ) : cubicForm a b c d x y = form 3 (coef3 a b c d) x y := by
  unfold form cubicForm coef3
  simp [Finset.sum_range_succ]

theorem cubic_step (p a b c d : ℤ) (hp : Prime p) (ha : ¬ p ∣ a) (hb : p ∣ b) (hc : p ∣ c)
    (hd : p ∣ d) (hd2 : ¬ p ^ 2 ∣ d) (h x y : ℤ) (hF : cubicForm a b c d x y = h)
    (h2 : p ^ 2 ∣ h) : p ^ 3 ∣ h := by
  rw [← hF, cubic_eq_form] at h2 ⊢
  have hi : ∀ i, 1 ≤ i → i ≤ 3 → p ∣ coef3 a b c d i := by
    intro i h1 h3
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [coef3] using hb
    · simpa [coef3] using hc
    · simpa [coef3] using hd
  have ha0 : ¬ p ∣ coef3 a b c d 0 := by simpa [coef3] using ha
  have hd3 : ¬ p ^ 2 ∣ coef3 a b c d 3 := by simpa [coef3] using hd2
  obtain ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ :=
    eis_both 3 p (coef3 a b c d) (by norm_num) hp ha0 hi hd3 x y h2
  rw [hx2, hy2, form_scale]
  exact dvd_mul_right _ _

theorem cubic_disc (p a b c d : ℤ) (hb : p ∣ b) (hc : p ∣ c) (hd : p ∣ d) :
    p ^ 2 ∣ (Cubic.mk a b c d).discr := by
  obtain ⟨b2, rfl⟩ := hb
  obtain ⟨c2, rfl⟩ := hc
  obtain ⟨d2, rfl⟩ := hd
  refine ⟨p ^ 2 * b2 ^ 2 * c2 ^ 2 - 4 * a * p * c2 ^ 3 - 4 * p ^ 2 * b2 ^ 3 * d2
    - 27 * a ^ 2 * d2 ^ 2 + 18 * a * p * b2 * c2 * d2, ?_⟩
  simp only [Cubic.discr]
  ring

theorem not_cube_dvd_sq (p : ℤ) (hp : Prime p) : ¬ p ^ 3 ∣ p ^ 2 := by
  intro h
  have h1 : p ^ 2 * p ∣ p ^ 2 * 1 := by
    rw [mul_one, ← pow_succ]
    exact h
  have h2 : p ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).1 h1
  exact hp.not_unit (isUnit_of_dvd_one h2)

theorem ex_shift (x y : ℤ) : cubicForm 1 0 (-3) 1 x y = cubicForm 1 (-6) 9 (-3) (x + y) x := by
  unfold cubicForm
  ring

theorem ex_step (h x y : ℤ) (hF : cubicForm 1 0 (-3) 1 x y = h) (h2 : (3 : ℤ) ^ 2 ∣ h) :
    (3 : ℤ) ^ 3 ∣ h := by
  rw [ex_shift] at hF
  exact cubic_step 3 1 (-6) 9 (-3) Int.prime_three (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h (x + y) x hF h2

theorem ex_solve (h : ℤ) (hd : h ∣ 81) (hne : h ≠ 9 ∧ h ≠ -9) :
    ∃ x y : ℤ, cubicForm 1 0 (-3) 1 x y = h := by
  have h81 : (81 : ℤ).natAbs = 3 ^ 4 := by norm_num
  have hn : h.natAbs ∣ 3 ^ 4 := by
    rw [← h81]
    exact Int.natAbs_dvd_natAbs.2 hd
  obtain ⟨m, hm, hm2⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hn
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases Int.natAbs_eq h with hh | hh
  · rw [hm2] at hh
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 0, by rw [hh]; norm_num [cubicForm]⟩
    · exact ⟨2, 1, by rw [hh]; norm_num [cubicForm]⟩
    · exact absurd (by rw [hh]; norm_num) hne.1
    · exact ⟨3, 0, by rw [hh]; norm_num [cubicForm]⟩
    · exact ⟨6, 3, by rw [hh]; norm_num [cubicForm]⟩
  · rw [hm2] at hh
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨-1, 0, by rw [hh]; norm_num [cubicForm]⟩
    · exact ⟨-2, -1, by rw [hh]; norm_num [cubicForm]⟩
    · exact absurd (by rw [hh]; norm_num) hne.2
    · exact ⟨-3, 0, by rw [hh]; norm_num [cubicForm]⟩
    · exact ⟨-6, -3, by rw [hh]; norm_num [cubicForm]⟩

theorem OMA.solution : type_of% @OMA.S_mo_289460.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p a b c d hp ha hb hc hd hd2
    refine ⟨cubic_disc p a b c d hb hc hd, ?_, ?_⟩
    · intro h x y hF h2
      exact cubic_step p a b c d hp ha hb hc hd hd2 h x y hF h2
    · intro x y
      constructor
      · intro hF
        exact not_cube_dvd_sq p hp
          (cubic_step p a b c d hp ha hb hc hd hd2 (p ^ 2) x y hF dvd_rfl)
      · intro hF
        have h3 := cubic_step p a b c d hp ha hb hc hd hd2 (-p ^ 2) x y hF
          ((dvd_neg).2 dvd_rfl)
        exact not_cube_dvd_sq p hp ((dvd_neg).1 h3)
  · intro n p a hn hp h0 hi hn2 j x y h1 h2
    exact eis_val n p a hn hp h0 hi hn2 j x y h1 h2
  · simp only [Cubic.discr]
    norm_num
  · intro h hd
    constructor
    · rintro ⟨x, y, hF⟩
      constructor
      · intro h9
        have h3 := ex_step h x y hF (by rw [h9]; norm_num)
        rw [h9] at h3
        norm_num at h3
      · intro h9
        have h3 := ex_step h x y hF (by rw [h9]; norm_num)
        rw [h9] at h3
        norm_num at h3
    · intro hne
      exact ex_solve h hd hne
