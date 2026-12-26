import OMAStatements.S_mo_426925
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_426925

lemma step {R : Type*} [CommRing R] (x y : R) (n : ℕ) (h : (2 : R) ^ (n + 1) ∣ y - x) (a : ℕ) :
    (2 : R) ^ (n + 1 + a) ∣ y ^ 2 ^ a - x ^ 2 ^ a := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (x ^ 2 ^ a + 2 ^ (n + a) * c), ?_⟩
    have hy : y ^ 2 ^ a = x ^ 2 ^ a + 2 ^ (n + 1 + a) * c := by linear_combination hc
    rw [pow_succ 2 a, pow_mul, pow_mul, hy]
    ring

lemma le_of_dvd_odd {j b m : ℕ} (hm : ¬ 2 ∣ m) (h : 2 ^ j ∣ 2 ^ b * m) : j ≤ b := by
  have hc : Nat.Coprime (2 ^ j) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm)
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hc.dvd_of_dvd_mul_right h)

lemma lift {R : Type*} [CommRing R] (x y : R) (n k j : ℕ) (hk : 1 ≤ k)
    (h : (2 : R) ^ (n + 1) ∣ y - x) (hj : 2 ^ j ∣ 2 ^ (n + 1) * k) :
    (2 : R) ^ j ∣ y ^ k - x ^ k := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k) (by omega) 2 (by norm_num)
  rw [← mul_assoc, ← pow_add] at hj
  have := le_of_dvd_odd hm hj
  rw [pow_mul, pow_mul]
  exact ((pow_dvd_pow _ this).trans (step x y n h a)).trans (sub_dvd_pow_sub_pow _ _ _)

lemma der (s : ℕ) : (Polynomial.derivative
    ((1 + 2 * Polynomial.X : Polynomial ℤ) ^ s - (1 : Polynomial ℤ) ^ s)).eval 0 = 2 * s := by
  have e : (2 : Polynomial ℤ) = Polynomial.C 2 := by simp
  rw [one_pow, Polynomial.derivative_sub, Polynomial.derivative_pow, e, Polynomial.derivative_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
  simp [mul_comm]

lemma c1 (s j : ℕ) (hs : 1 ≤ s) : InvV1 s j ↔ 2 ^ j ∣ 2 * s := by
  constructor
  · rintro ⟨q, hq⟩
    have h := congrArg (fun p => (Polynomial.derivative
      (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] p)).eval 0) hq
    have e : (2 : Polynomial ℤ) ^ j = Polynomial.C (2 ^ j) := by simp
    simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← map_sub, der, e, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C] at h
    have : ((2 ^ j : ℕ) : ℤ) ∣ ((2 * s : ℕ) : ℤ) := by
      push_cast
      exact ⟨_, h⟩
    exact_mod_cast this
  · intro h
    exact lift _ _ 0 s j hs ⟨MvPolynomial.X 1, by ring⟩ (by simpa using h)

lemma neg7 (a m : ℕ) (hm : ¬ 2 ∣ m) : ∃ c : ℤ, (-7 : ℤ) ^ (2 ^ a * m) - 1 = 2 ^ (3 + a) * (2 * c + 1) := by
  have h1 : ∀ a : ℕ, ∃ c : ℤ, (-7 : ℤ) ^ (2 ^ a) = 1 + 2 ^ (3 + a) * (2 * c + 1) := by
    intro a
    induction a with
    | zero => exact ⟨-1, by norm_num⟩
    | succ a ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + 2 ^ (1 + a) * (2 * c + 1) ^ 2, ?_⟩
      rw [pow_succ 2 a, pow_mul, hc]
      ring
  obtain ⟨c, hc⟩ := h1 a
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
  rw [pow_mul, hc]
  generalize hu : (2 * c + 1 : ℤ) = u
  have h2 : ∀ n : ℕ, ∃ d : ℤ, (1 + 2 ^ (3 + a) * u) ^ (2 * n + 1) = 1 + 2 ^ (3 + a) * (u + 2 * d) := by
    intro n
    induction n with
    | zero => exact ⟨0, by ring⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨d + (1 + 2 ^ (3 + a) * (u + 2 * d)) * (u + 2 ^ (2 + a) * u ^ 2), ?_⟩
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add, hd]
      ring
  obtain ⟨d, hd⟩ := h2 n
  exact ⟨c + d, by rw [hd, ← hu]; ring⟩

lemma c2 (k j : ℕ) (hk : 1 ≤ k) : InvX k j ↔ 2 ^ j ∣ 8 * k := by
  constructor
  · intro h
    have h := h ℤ 1 1 0 0 1 (by simp)
    simp only [xel, etaV2] at h
    norm_num at h
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k) (by omega) 2 (by norm_num)
    obtain ⟨c, hc⟩ := neg7 a m hm
    rw [hc] at h
    have hcop : IsCoprime ((2 : ℤ) ^ j) (2 * c + 1) := IsCoprime.pow_left ⟨-c, 1, by ring⟩
    have h3 := hcop.dvd_of_dvd_mul_right h
    have h4 : 2 ^ j ∣ 2 ^ (3 + a) := by exact_mod_cast h3
    exact h4.trans ⟨m, by ring⟩
  · intro h S _ v w v2 t t2 hw
    refine lift _ _ 2 k j hk ?_ (by simpa using h)
    have hu : (v : S) * ((v⁻¹ : Sˣ) : S) = 1 := v.mul_inv
    have hz : (w : S) * ((w⁻¹ : Sˣ) : S) = 1 := w.mul_inv
    unfold xel etaV2
    generalize ((v⁻¹ : Sˣ) : S) = u at *
    generalize ((w⁻¹ : Sˣ) : S) = z at *
    rw [hw] at hz ⊢
    generalize (v : S) = v at *
    refine ⟨v2 * t * u * z + z * (2 * v ^ 2 * t + 4 * v * t ^ 2 + 3 * t ^ 3) - z * t2, ?_⟩
    linear_combination (-(4 * t * (v + t) + 4 * v2 * u)) * hz + 4 * v2 * z * hu

lemma val (a m : ℕ) (hm : ¬ 2 ∣ m) : padicValNat 2 (2 ^ a * m) = a := by
  have : m ≠ 0 := by rintro rfl; simp at hm
  rw [padicValNat.mul (by positivity) this, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm, add_zero]

lemma c4 (s j : ℕ) (hs : 1 ≤ s) : InvV2 s j ↔ j ≤ 2 ^ padicValNat 2 s := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := s) (by omega) 2 (by norm_num)
  rw [val a m hm]
  constructor
  · intro h
    by_contra hlt
    have h := (pow_dvd_pow _ (by omega : 2 ^ a + 1 ≤ j)).trans h
    have h := map_dvd (MvPolynomial.aeval ![(Polynomial.X : Polynomial (ZMod 2)), 1, 1, 0]) h
    have h20 : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero
    simp only [etaV2, map_sub, map_pow, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X] at h
    simp only [Matrix.cons_val] at h
    have e : (1 - 5 * Polynomial.X * 1 ^ 2 - 3 * Polynomial.X ^ 2 * 1 + 2 * 0 - 4 * 1 ^ 3 :
        Polynomial (ZMod 2)) = 1 + Polynomial.X * (1 + Polynomial.X) := by
      linear_combination (-3 * Polynomial.X - 2 * Polynomial.X ^ 2 - 2) * h20
    rw [e, one_pow, pow_mul, add_pow_char_pow, one_pow, ← mul_geom_sum, add_sub_cancel_left,
      mul_pow, pow_succ, mul_assoc] at h
    have h := (mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).1 h
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at h
    simp [Polynomial.eval_finset_sum] at h
    exact hm ((ZMod.natCast_eq_zero_iff _ _).1 h)
  · intro h
    refine (pow_dvd_pow _ h).trans ?_
    rw [pow_mul, pow_mul]
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    rw [← sub_pow_char_pow]
    apply pow_dvd_pow_of_dvd
    have h20 : (2 : MvPolynomial (Fin 4) (ZMod 2)) = 0 := CharTwo.two_eq_zero
    refine ⟨-5 * MvPolynomial.X 2 ^ 2 - 3 * MvPolynomial.X 0 * MvPolynomial.X 2, ?_⟩
    unfold etaV2
    linear_combination (MvPolynomial.X 3 - 2 * MvPolynomial.X 2 ^ 3) * h20

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_426925.main := by
  refine ⟨c1, c2, ?_, c4, ?_⟩
  · intro i j
    rw [c2 _ _ (by omega)]
    have key : ∀ b m : ℕ, ¬ 2 ∣ m → (2 ^ j ∣ 2 ^ b * m ↔ j ≤ b) := fun b m hm =>
      ⟨le_of_dvd_odd hm, fun h => (pow_dvd_pow _ h).trans ⟨m, rfl⟩⟩
    fin_cases i
    · exact key 3 1 (by norm_num)
    · exact key 4 1 (by norm_num)
    · exact key 3 3 (by norm_num)
    · exact key 5 1 (by norm_num)
    · exact key 3 5 (by norm_num)
    · exact key 4 3 (by norm_num)
    · exact key 3 7 (by norm_num)
  · have v1 : padicValNat 2 1 = 0 := val 0 1 (by norm_num)
    have v2 : padicValNat 2 2 = 1 := val 1 1 (by norm_num)
    have v3 : padicValNat 2 3 = 0 := val 0 3 (by norm_num)
    have v4 : padicValNat 2 4 = 2 := val 2 1 (by norm_num)
    have v5 : padicValNat 2 5 = 0 := val 0 5 (by norm_num)
    have v6 : padicValNat 2 6 = 1 := val 1 3 (by norm_num)
    have v7 : padicValNat 2 7 = 0 := val 0 7 (by norm_num)
    have v8 : padicValNat 2 8 = 3 := val 3 1 (by norm_num)
    ext ⟨s, j⟩
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hs, hj, h, hb⟩
      rw [c4 s j hs] at h
      have hle : 2 ^ padicValNat 2 s ≤ s := Nat.le_of_dvd hs pow_padicValNat_dvd
      have : s ≤ 8 := by omega
      interval_cases s <;> simp only [v1, v2, v3, v4, v5, v6, v7, v8] at h <;> omega
    · intro h
      have hs : 1 ≤ s := by omega
      rw [c4 s j hs]
      rcases h with h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
        simp [v1, v2, v3, v4, v5, v6, v8]
