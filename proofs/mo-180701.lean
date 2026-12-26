import OMAStatements.S_mo_180701

open OMA.S_mo_180701

namespace OMA.P180701

theorem sq_mod4 (a b : ℕ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b]
  generalize a % 4 = r at *
  generalize b % 4 = t at *
  interval_cases r <;> interval_cases t <;> decide

theorem bad_prime (M : ℤ) (hM : 0 < M) (h4 : M % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Odd (padicValInt q M) := by
  by_contra hne
  push_neg at hne
  have hsum : ∃ x y, M.natAbs = x ^ 2 + y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro q hq hq4
    have hp := Nat.prime_of_mem_primeFactors hq
    have := hne q hp hq4
    rw [padicValInt] at this
    exact Nat.not_odd_iff_even.mp this
  obtain ⟨x, y, hxy⟩ := hsum
  have hc : (M.natAbs : ℤ) = M := Int.natAbs_of_nonneg hM.le
  have : M.natAbs % 4 = 3 := by omega
  exact sq_mod4 x y (hxy ▸ this)

theorem even_val (S s t : ℤ) (h : S = s ^ 2 + t ^ 2) (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) :
    Even (padicValInt q S) := by
  have h0 : 0 ≤ S := by rw [h]; positivity
  have hn : S.natAbs = s.natAbs ^ 2 + t.natAbs ^ 2 := by
    have e : ((S.natAbs : ℕ) : ℤ) = ((s.natAbs ^ 2 + t.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      simp only [Int.natCast_natAbs, sq_abs]
      rw [abs_of_nonneg h0, h]
    exact Int.natCast_inj.mp e
  have := Nat.eq_sq_add_sq_iff.mp ⟨_, _, hn⟩
  rw [padicValInt]
  by_cases hm : q ∈ S.natAbs.primeFactors
  · exact this q hm hq4
  · rw [Nat.mem_primeFactors] at hm
    have h1 : padicValNat q S.natAbs = 0 := by
      by_cases hz : S.natAbs = 0
      · rw [hz]; simp
      · apply padicValNat.eq_zero_of_not_dvd
        intro hd
        exact hm ⟨hq, hd, hz⟩
    rw [h1]
    exact ⟨0, rfl⟩

theorem key (A B C : ℤ) (hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ A → (q : ℤ) ∣ B → False)
    (hA : 0 < A) (hA4 : A % 4 = 3) (hC : C ≠ 0) (s t : ℤ) (hst : A * B * C ^ 2 = s ^ 2 + t ^ 2) :
    False := by
  obtain ⟨q, hq, hq4, hodd⟩ := bad_prime A hA hA4
  haveI := Fact.mk hq
  have hqA : (q : ℤ) ∣ A := by
    by_contra hnd
    rw [padicValInt.eq_zero_of_not_dvd hnd] at hodd
    simp at hodd
  have hqB : ¬ (q : ℤ) ∣ B := fun h => hcop q hq hqA h
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact hqB (dvd_zero _)
  have hev := even_val _ s t hst q hq hq4
  rw [padicValInt.mul (mul_ne_zero hA.ne' hB0) (pow_ne_zero 2 hC), padicValInt.mul hA.ne' hB0,
    padicValInt.eq_zero_of_not_dvd hqB, sq, padicValInt.mul hC hC, add_zero, Nat.even_add] at hev
  have : Even (padicValInt q C + padicValInt q C) := ⟨_, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (hev.mpr this)

theorem no_rat : ¬ ∃ x y z : ℚ, Isk x y z := by
  rintro ⟨x, y, z, h⟩
  unfold Isk at h
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = x.num := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = (x.den : ℤ) := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; exact_mod_cast x.den_pos
  have hred : u.natAbs.Coprime x.den := by rw [hu]; exact x.reduced
  have hxq : (u : ℚ) = x * w := by
    rw [hu, hw]
    push_cast
    rw [Rat.mul_den_eq_num]
  have hcop0 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ u → (q : ℤ) ∣ w → False := by
    intro q hq h1 h2
    have h1' : q ∣ u.natAbs := Int.ofNat_dvd_left.mp h1
    have h2' : q ∣ x.den := by rw [hw] at h2; exact_mod_cast h2
    have h3 := Nat.dvd_gcd h1' h2'
    rw [Nat.Coprime.gcd_eq_one hred, Nat.dvd_one] at h3
    exact hq.one_lt.ne' h3
  have hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (3 * w ^ 2 - u ^ 2) → (q : ℤ) ∣ (u ^ 2 - 2 * w ^ 2) → False := by
    intro q hq h1 h2
    have hqi := Nat.prime_iff_prime_int.mp hq
    have hw2 : (q : ℤ) ∣ w ^ 2 := by
      have := dvd_add h1 h2
      ring_nf at this ⊢
      exact this
    have hu2 : (q : ℤ) ∣ u ^ 2 := by
      have := dvd_add (dvd_mul_of_dvd_right h1 2) (dvd_mul_of_dvd_right h2 3)
      ring_nf at this ⊢
      exact this
    exact hcop0 q hq (hqi.dvd_of_dvd_pow hu2) (hqi.dvd_of_dvd_pow hw2)
  have hC : ((y.den : ℤ) * z.den) ≠ 0 := by positivity
  have hst : (3 * w ^ 2 - u ^ 2) * (u ^ 2 - 2 * w ^ 2) * ((y.den : ℤ) * z.den) ^ 2 =
      (y.num * z.den * w ^ 2) ^ 2 + (z.num * y.den * w ^ 2) ^ 2 := by
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have hz : (z.num : ℚ) = z * z.den := (Rat.mul_den_eq_num z).symm
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hy, hz, hxq]
    linear_combination (-((w : ℚ) ^ 4 * ((y.den : ℚ) * z.den) ^ 2)) * h
  set A := 3 * w ^ 2 - u ^ 2 with hA
  set B := u ^ 2 - 2 * w ^ 2 with hB
  set C := (y.den : ℤ) * z.den with hCdef
  have hC2 : 0 < C ^ 2 := by positivity
  have hAB : 0 ≤ A * B := by
    by_contra hneg
    push_neg at hneg
    have : A * B * C ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hC2
    nlinarith [sq_nonneg (y.num * z.den * w ^ 2), sq_nonneg (z.num * y.den * w ^ 2)]
  have hsum : A + B = w ^ 2 := by rw [hA, hB]; ring
  have hw2 : 0 < w ^ 2 := by positivity
  have hA0 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  rcases Int.even_or_odd' u with ⟨k, hk | hk⟩ <;> rcases Int.even_or_odd' w with ⟨m, hm | hm⟩
  · exact hcop0 2 Nat.prime_two ⟨k, by rw [hk]; norm_num⟩ ⟨m, by rw [hm]; norm_num⟩
  · have e : A = 3 + 4 * (3 * m ^ 2 + 3 * m - k ^ 2) := by rw [hA, hk, hm]; ring
    have h4 : A % 4 = 3 := by rw [e]; generalize 3 * m ^ 2 + 3 * m - k ^ 2 = X; omega
    exact key A B C hcop (by omega) h4 hC _ _ hst
  · have e : A = 3 + 4 * (3 * m ^ 2 - k ^ 2 - k - 1) := by rw [hA, hk, hm]; ring
    have h4 : A % 4 = 3 := by rw [e]; generalize 3 * m ^ 2 - k ^ 2 - k - 1 = X; omega
    exact key A B C hcop (by omega) h4 hC _ _ hst
  · have e : B = 3 + 4 * (k ^ 2 + k - 2 * m ^ 2 - 2 * m - 1) := by rw [hB, hk, hm]; ring
    have h4 : B % 4 = 3 := by rw [e]; generalize k ^ 2 + k - 2 * m ^ 2 - 2 * m - 1 = X; omega
    exact key B A C (fun q hq h1 h2 => hcop q hq h2 h1) (by omega) h4 hC _ _
      (by rw [mul_comm B A]; exact hst)

theorem real_iff (x : ℝ) : (∃ y z : ℝ, Isk x y z) ↔ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ 3 := by
  constructor
  · rintro ⟨y, z, h⟩
    unfold Isk at h
    have hp : 0 ≤ (3 - x ^ 2) * (x ^ 2 - 2) := by rw [← h]; positivity
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨Real.sqrt ((3 - x ^ 2) * (x ^ 2 - 2)), 0, ?_⟩
    unfold Isk
    rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
    ring

end OMA.P180701

open OMA.P180701 in
theorem OMA.solution : type_of% @OMA.S_mo_180701.main := by
  refine ⟨no_rat, ?_, real_iff⟩
  obtain ⟨y, z, h⟩ := (real_iff (Real.sqrt (5 / 2))).mpr (by
    rw [Real.sq_sqrt (by norm_num)]; constructor <;> norm_num)
  exact ⟨_, y, z, h⟩
