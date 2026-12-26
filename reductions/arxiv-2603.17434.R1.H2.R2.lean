import OMAReductions.R_arxiv_2603_17434_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2603_17434_R1_H2_R2
open Polynomial.Chebyshev


private theorem f_zero (k : ℤ) : ((S ℤ ((0 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = 1 := by simp
private theorem f_one (k : ℤ) : ((S ℤ ((1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k := by simp
private theorem f_two (k : ℤ) : ((S ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k ^ 2 - 1 := by simp [S_two]

private theorem f_rec (j : ℕ) (k : ℤ) : ((S ℤ ((j + 2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (S_add_two ℤ (j : ℤ))

theorem c_rec (j : ℕ) (k : ℤ) : ((C ℤ ((j + 2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((C ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (C_add_two ℤ (j : ℤ))

private theorem f_step {k : ℤ} (hk : 2 ≤ k) (j : ℕ) :
    0 < ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∧ ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) < ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  induction j with
  | zero => simp [f_zero, f_one]; omega
  | succ j ih =>
    obtain ⟨hp, hlt⟩ := ih
    rw [show j.succ + 1 = j + 2 by omega, f_rec]
    have hm := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) by omega)
    exact ⟨by omega, by linarith⟩

private theorem f_strict {k : ℤ} (hk : 2 ≤ k) : StrictMono (fun j => ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) :=
  strictMono_nat_of_lt_succ fun j => (f_step hk j).2

private theorem f_base_aux {x y : ℤ} (hx : 2 ≤ x) (hxy : x < y) (j : ℕ) :
    0 ≤ ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ) - ((S ℤ ((j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) ∧ ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ) - ((S ℤ ((j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) < ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (y : ℤ) : ℤ) - ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (x : ℤ) : ℤ) := by
  induction j with
  | zero => simp [f_zero, f_one]; omega
  | succ j ih =>
    obtain ⟨h0, hlt⟩ := ih
    have h1 := mul_nonneg (show 0 ≤ y - 2 by omega)
      (show 0 ≤ ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (y : ℤ) : ℤ) - ((S ℤ ((j + 1 : ℕ) : ℤ)).eval (x : ℤ) : ℤ) by omega)
    have h2 := mul_nonneg (sub_nonneg.mpr hxy.le) (f_step hx (j + 1)).1.le
    rw [show j.succ + 1 = j + 2 by omega, f_rec, f_rec]
    exact ⟨by omega, by linarith⟩

private theorem f_base {x y : ℤ} (hx : 2 ≤ x) (hxy : x < y) {j : ℕ} (hj : 1 ≤ j) :
    ((S ℤ ((j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) < ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := f_base_aux hx hxy i
  change ((S ℤ ((i+1 : ℕ) : ℤ)).eval (x : ℤ) : ℤ) < ((S ℤ ((i+1 : ℕ) : ℤ)).eval (y : ℤ) : ℤ)
  omega

private theorem no_square_between {a z : ℤ} (ha : 0 ≤ a)
    (hl : a^2 < z) (hu : z < (a + 1)^2) : ¬ IsSquare z := by
  rintro ⟨r, hr⟩
  have he : z = |r| ^ 2 := by rw [sq_abs, pow_two, hr]
  rw [he, sq_lt_sq₀ ha (abs_nonneg r)] at hl
  rw [he, sq_lt_sq₀ (abs_nonneg r) (by omega : 0 ≤ a + 1)] at hu
  omega

private theorem square_of_coprime_factors {a b r : ℤ} (hb : 0 ≤ b)
    (hcop : IsCoprime a b) (he : a * b = r ^ 2) : IsSquare b := by
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hn
  have hcopN := (Int.isCoprime_iff_nat_coprime.mp hcop).symm
  have hunit : IsUnit (gcd b.natAbs a.natAbs) := by
    rw [gcd_eq_nat_gcd, hcopN.gcd_eq_one]
    exact isUnit_one
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow hunit
    (by simpa only [mul_comm] using hn : b.natAbs * a.natAbs = r.natAbs ^ 2)
  refine ⟨(t : ℤ), ?_⟩
  rw [← pow_two, ← Int.natAbs_of_nonneg hb, ht, Nat.cast_pow]

private theorem no_square_three {k : ℤ} (hk : 3 ≤ k) : ¬ IsSquare (((S ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1) := by
  rintro ⟨r, hr⟩
  have hpoly : ((S ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1 = (k - 1) * (k^2 + k - 1) := by
    rw [f_rec 1, f_two, f_one]
    ring
  have hcop : IsCoprime (k - 1) (k^2 + k - 1) := by
    refine ⟨-(k + 2), 1, ?_⟩
    ring
  have hb : 0 ≤ k^2 + k - 1 := by nlinarith [sq_nonneg k]
  have hsq := square_of_coprime_factors hb hcop (by rw [← hpoly, hr, pow_two])
  exact no_square_between (by omega) (by omega) (by nlinarith : k^2 + k - 1 < (k+1)^2) hsq

private theorem f_add (k : ℤ) (m : ℕ) :
    ∀ i : ℕ, ((S ℤ ((m + i + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((S ℤ ((m + 1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) -
      ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * (S ℤ ((i : ℤ) - 1)).eval k := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp [f_zero, S_neg_one]
  | one =>
    rw [show m + 1 + 1 = m + 2 by omega, f_rec, f_one]
    simp
    ring
  | more i hi hj =>
    have hS (j : ℤ) : (S ℤ (j + 1)).eval k = k * (S ℤ j).eval k - (S ℤ (j - 1)).eval k := by
      simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (S_add_one ℤ j)
    have hh := hS (i : ℤ)
    change (S ℤ ((i : ℤ) + 1)).eval k = k * ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - _ at hh
    rw [show m + (i + 2) + 1 = (m + i + 1) + 2 by omega, f_rec]
    rw [show m + i + 1 + 1 = m + (i + 1) + 1 by omega, hj, hi, f_rec]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_sub_cancel_right]
    rw [show (i : ℤ) + 2 - 1 = (i : ℤ) + 1 by ring, hh]
    ring

private theorem f_invariant (k : ℤ) (m : ℕ) :
    ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2 + ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2 - k * ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = 1 := by
  simpa using
    congrArg (fun p : Polynomial ℤ => p.eval k) (S_sq_add_S_sq ℤ (m : ℤ))

private theorem c_s_formula (k : ℤ) (m : ℕ) :
    ((C ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = 2 * ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - k * ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  simpa using
    congrArg (fun p : Polynomial ℤ => p.eval k) (C_eq_S_sub_X_mul_S ℤ ((m : ℤ) + 1))

private theorem f_even_add_one (k : ℤ) (m : ℕ) :
    ((S ℤ ((2 * (m+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1 = ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((C ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  have hf := f_add k m (m+1)
  rw [show m + (m+1) + 1 = 2 * (m+1) by omega] at hf
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hf
  change ((S ℤ ((2 * (m+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((m+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) at hf
  rw [hf, c_s_formula]
  linear_combination -(f_invariant k m)

theorem c_pos {k : ℤ} (hk : 2 ≤ k) (j : ℕ) : 2 ≤ ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  have step (i : ℕ) : 2 ≤ ((C ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∧ ((C ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ≤ ((C ℤ ((i+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
    induction i with
    | zero =>
      constructor
      · simp
      · simpa
    | succ i ih =>
      rw [show i.succ + 1 = i + 2 by omega, c_rec]
      have hm := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ ((C ℤ ((i+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) by omega)
      exact ⟨by omega, by linarith⟩
  exact (step j).1

theorem c_double (k : ℤ) (j : ℕ) : ((C ℤ ((2*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2 - 2 := by
  have h := congrArg (fun p : Polynomial ℤ => p.eval k) (C_mul_C ℤ (j : ℤ) (j : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, sub_self, C_zero,
    Polynomial.eval_ofNat] at h
  rw [show (j : ℤ) + j = ((2*j : ℕ) : ℤ) by push_cast; ring] at h
  change ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * ((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((2*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 2 at h
  linarith only [h]

private theorem f_even_coprime (k : ℤ) (j : ℕ) : IsCoprime (((S ℤ ((2*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) k := by
  induction j with
  | zero =>
    rw [mul_zero, f_zero]
    exact ⟨1, 0, by ring⟩
  | succ j ih =>
    rw [show 2 * j.succ = 2*j + 2 by omega, f_rec, sub_eq_neg_add]
    exact ih.neg_left.add_mul_left_left (((S ℤ ((2*j+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ))

private theorem f_odd_dvd (k : ℤ) (j : ℕ) : k ∣ ((S ℤ ((2*j+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  induction j with
  | zero => simpa [f_one]
  | succ j ih =>
    rw [show 2 * j.succ + 1 = (2*j + 1) + 2 by omega, f_rec]
    exact dvd_sub (dvd_mul_right _ _) ih

private theorem no_square_four_mul {k : ℤ} (hk : 3 ≤ k) {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsSquare (((S ℤ ((4*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2*d = m+1 := ⟨2*d-1, by omega⟩
  have hf := f_even_add_one k m
  rw [← hm, show 2 * (2*d) = 4*d by omega] at hf
  have hi := f_invariant k m
  have hprev : IsCoprime (((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) (((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) := by
    refine ⟨((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - k * ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ), ((S ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ), ?_⟩
    rw [hm]
    linear_combination hi
  have hcop := (f_even_coprime k d).mul_right hprev
  have hc := c_s_formula k m
  rw [← hm] at hc
  have hcopC : IsCoprime (((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) (((C ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) := by
    rw [hc, sub_eq_neg_add]
    exact hcop.neg_right.add_mul_right_right 2
  rintro ⟨r, hr⟩
  have hcpos := c_pos (k := k) (by omega) (2*d)
  have hs := square_of_coprime_factors (by omega) hcopC
    (by rw [← hf, hr, pow_two])
  rw [c_double] at hs
  have hcB : 2 ≤ ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := c_pos (by omega) _
  exact no_square_between (a := ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - 1) (by omega)
    (by nlinarith) (by ring_nf; omega) hs

theorem odd_half_square {k : ℤ} (hk : 3 ≤ k) (d : ℕ)
    (hs : IsSquare (((S ℤ ((2*(2*d+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1)) :
    ∃ a b : ℤ, ((S ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * a ^ 2 ∧ ((C ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * b ^ 2 := by
  obtain ⟨u, hu⟩ := f_odd_dvd k d
  let v := 2*u - ((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)
  have hv : ((C ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * v := by
    rw [c_s_formula, hu]
    dsimp [v]
    ring
  have hInv := f_invariant k (2*d)
  rw [hu] at hInv
  have hcop : IsCoprime u v := by
    refine ⟨k^2*u - k^2*((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 2*((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ), -((S ℤ ((2*d : ℕ) : ℤ)).eval (k : ℤ) : ℤ), ?_⟩
    dsimp [v]
    push_cast at hInv ⊢
    linear_combination hInv
  obtain ⟨r, hr⟩ := hs
  rw [f_even_add_one, hu, hv, ← pow_two] at hr
  have hr' : k^2 * (u*v) = r^2 := by linear_combination hr
  obtain ⟨z, hz⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (show k^2 ∣ r^2 from ⟨u*v, hr'.symm⟩)
  have huv : u*v = z^2 := by
    rw [hz, mul_pow] at hr'
    exact mul_left_cancel₀ (pow_ne_zero _ (by omega : k ≠ 0)) hr'
  have hupos := (f_step (k := k) (by omega) (2*d+1)).1
  rw [hu] at hupos
  have hvpos := c_pos (k := k) (by omega) (2*d+1)
  rw [hv] at hvpos
  have hn (x : ℤ) (hh : 0 < k*x) : 0 ≤ x := by
    exact (pos_of_mul_pos_right hh (by omega)).le
  obtain ⟨a, ha⟩ := square_of_coprime_factors (hn u hupos) hcop.symm
    (by simpa only [mul_comm] using huv : v*u = z^2)
  obtain ⟨b, hb⟩ := square_of_coprime_factors (hn v (by omega)) hcop huv
  exact ⟨a, b, by rw [hu, ha, pow_two], by rw [hv, hb, pow_two]⟩

private theorem no_square_six {k : ℤ} (hk : 3 ≤ k) : ¬ IsSquare (((S ℤ ((6 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + 1) := by
  intro hs
  obtain ⟨_, b, _, hb⟩ := odd_half_square hk 1 hs
  change ((C ℤ ((3 : ℕ) : ℤ)).eval k : ℤ) = k * b ^ 2 at hb
  have h3 : ((C ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * (k^2 - 3) := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, c_rec]
    simp [C_two]
    ring
  rw [h3] at hb
  have he := mul_left_cancel₀ (by omega : k ≠ 0) hb
  apply no_square_between (a := k-1) (z := k^2-3) (by omega)
    (by nlinarith) (by ring_nf; omega)
  exact ⟨b, by rw [he, pow_two]⟩

private theorem f_rec_stride_two (k : ℤ) (n : ℕ) :
    ((S ℤ ((n+4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = (k^2-2) * ((S ℤ ((n+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((n : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  have h0 := f_rec n k
  have h1 := f_rec (n+1) k
  have h2 := f_rec (n+2) k
  change ((S ℤ ((n+3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((n+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((n+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) at h1
  change ((S ℤ ((n+4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((n+3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) - ((S ℤ ((n+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) at h2
  linear_combination h2 + k*h1 + h0

private theorem f_at_double (k : ℤ) (j : ℕ) :
    ((S ℤ ((2*(j+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((S ℤ ((j+1 : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ) + ((S ℤ ((j : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [S_two]; ring
  | one =>
    change ((S ℤ ((4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((S ℤ ((2 : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ) + ((S ℤ ((1 : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ)
    rw [f_rec_stride_two k 0, f_zero, f_two, f_two, f_one]
    ring
  | more j h₀ h₁ =>
    have he := f_rec_stride_two k (2*(j+1))
    rw [show 2*(j+1)+4 = 2*(j+2+1) by omega,
      show 2*(j+1)+2 = 2*(j+1+1) by omega, h₀, h₁] at he
    rw [he, show j+2+1 = (j+1)+2 by omega, f_rec (j+1), f_rec j]
    ring

private theorem f_base_succ_gap {k : ℤ} (hk : 2 ≤ k) (j : ℕ) :
    ((S ℤ ((j+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) < ((S ℤ ((j+2 : ℕ) : ℤ)).eval (k+1 : ℤ) : ℤ) - ((S ℤ ((j+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
  have ⟨h0, h1⟩ := f_base_aux hk (show k < k+1 by omega) j
  have hmul := mul_nonneg (show 0 ≤ k by omega)
    (show 0 ≤ ((S ℤ ((j+1 : ℕ) : ℤ)).eval (k+1 : ℤ) : ℤ)-((S ℤ ((j+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) by omega)
  rw [f_rec, f_rec]
  linarith

private theorem no_double_collision {x y : ℤ} (hx : 3 ≤ x) (hy : 3 ≤ y)
    {j : ℕ} (hj : 2 ≤ j) : ((S ℤ ((2*j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) ≠ ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ) := by
  let k := x^2-2
  have hk : (2 : ℤ) ≤ k := by dsimp [k]; nlinarith
  obtain ⟨i, hi⟩ : ∃ i : ℕ, j = i+2 := ⟨j-2, by omega⟩
  have hmid : ((S ℤ ((2*j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) = ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + ((S ℤ ((i+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
    rw [hi]
    exact f_at_double x (i+1)
  have hlo : ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) < ((S ℤ ((2*j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) := by
    have hp := (f_step hk (i+1)).1
    rw [hmid]
    omega
  have hhi : ((S ℤ ((2*j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) < ((S ℤ ((j : ℕ) : ℤ)).eval (k+1 : ℤ) : ℤ) := by
    rw [hmid, hi]
    have hg := f_base_succ_gap hk i
    omega
  intro he
  rcases le_or_gt y k with h | h
  · have hle : ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ) ≤ ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
      rcases h.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (f_base (by omega) hlt (by omega)).le
    omega
  · have hle : ((S ℤ ((j : ℕ) : ℤ)).eval (k+1 : ℤ) : ℤ) ≤ ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ) := by
      rcases (show k+1 ≤ y by omega).eq_or_lt with heq | hlt
      · rw [heq]
      · exact (f_base (by omega) hlt (by omega)).le
    omega

private theorem f_at_odd (k : ℤ) (d : ℕ) :
    ((S ℤ ((2*d+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((d : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [f_one, f_zero]
  | one =>
    change ((S ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * ((S ℤ ((1 : ℕ) : ℤ)).eval (k^2-2 : ℤ) : ℤ)
    rw [f_rec 1, f_two, f_one, f_one]
    ring
  | more d h0 h1 =>
    have he := f_rec_stride_two k (2*d+1)
    rw [show 2*d+1+4 = 2*(d+2)+1 by omega,
      show 2*d+1+2 = 2*(d+1)+1 by omega, h0, h1] at he
    rw [he, f_rec]
    ring

private theorem no_normalized_square_seven_even {k b : ℤ} (hk : 3 ≤ k)
    (he : Even k) (hb : ((C ℤ ((7 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k*b^2) : False := by
  have h1 : ((C ℤ ((1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k := by simp
  have h2 : ((C ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k^2-2 := by simp [C_two]
  have h3 : ((C ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k^3-3*k := by
    change ((C ℤ ((1+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = _
    rw [c_rec, h1, h2]
    ring
  have h4 : ((C ℤ ((4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k*((C ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ)-((C ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := c_rec 2 k
  have h5 : ((C ℤ ((5 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k*((C ℤ ((4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ)-((C ℤ ((3 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := c_rec 3 k
  have h6 : ((C ℤ ((6 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k*((C ℤ ((5 : ℕ) : ℤ)).eval (k : ℤ) : ℤ)-((C ℤ ((4 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := c_rec 4 k
  have h7 : ((C ℤ ((7 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k * (k^6-7*k^4+14*k^2-7) := by
    change ((C ℤ ((5+2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = _
    rw [c_rec, h6, h5, h4, h3, h2]
    ring
  rw [h7] at hb
  have hb' := mul_left_cancel₀ (by omega : k ≠ 0) hb
  obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp he
  have ht2 : 2 ≤ t := by omega
  let a := 8*t^3-7*t
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ t by omega) (sq_nonneg (t-2))]
  have hdiff : k^6-7*k^4+14*k^2-7 = a^2 + (7*t^2-7) := by
    rw [ht]
    dsimp [a]
    ring
  have hlo : 0 < 7*t^2-7 := by nlinarith
  have hhi : 7*t^2-7 < 2*a+1 := by
    dsimp [a]
    nlinarith [sq_nonneg (t-2), mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg t)]
  apply no_square_between ha (z := k^6-7*k^4+14*k^2-7)
  · omega
  · rw [hdiff]
    nlinarith only [hhi]
  · exact ⟨b, by rw [hb', pow_two]⟩

private theorem no_square_f_two {k : ℤ} (hk : 3 ≤ k) : ¬ IsSquare (((S ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) := by
  rw [f_two]
  apply no_square_between (a := k-1) (by omega)
  · nlinarith
  · ring_nf
    omega
theorem c_odd_dvd (x : ℤ) (j : ℕ) : x ∣ ((C ℤ ((2*j+1 : ℕ) : ℤ)).eval (x : ℤ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * j.succ + 1 = (2*j+1)+2 by omega, c_rec]
    exact dvd_sub (dvd_mul_right _ _) ih

theorem c_at_mul (k : ℤ) (i j : ℕ) : ((C ℤ ((i*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) : ℤ) : ℤ) := by
  simpa [Polynomial.eval_comp] using
    congrArg (fun p : Polynomial ℤ => p.eval k) (C_mul ℤ (i : ℤ) (j : ℤ))

theorem odd_part (n : ℕ) (hn : 0 < n) :
    ∃ e t : ℕ, n = 2^e * (2*t+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with h | h
    · obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp h
      obtain ⟨e, t, h⟩ := ih u (by omega) (by omega)
      exact ⟨e+1, t, by rw [hu, h, pow_succ]; ring⟩
    · obtain ⟨t, ht⟩ := h
      exact ⟨0, t, by simpa [two_mul] using ht⟩

theorem odd_c_pow_two {k : ℤ} (hk : Odd k) (j : ℕ) : Odd (((C ℤ ((2^j : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) := by
  induction j with
  | zero => simpa using hk
  | succ j ih =>
    rw [pow_succ', c_double]
    obtain ⟨u, hu⟩ := ih
    refine ⟨2*u*(u+1)-1, ?_⟩
    rw [hu]
    ring


private theorem odd_square_mod_eight {a : ℤ} (ha : Odd a) : a^2 % 8 = 1 := by
  have h := Int.odd_iff.mp ha
  have h8 : a%8 = 1 ∨ a%8 = 3 ∨ a%8 = 5 ∨ a%8 = 7 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h8 with h | h | h | h <;> norm_num [h]

private theorem c_pow_two_add_one (k : ℤ) (e : ℕ) : k-1 ∣ ((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+1 := by
  induction e with
  | zero =>
    have hc : ((C ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k^2-2 := by simp [C_two]
    change k-1 ∣ ((C ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+1
    rw [hc, show k^2-2+1 = (k-1)*(k+1) by ring]
    exact dvd_mul_right _ _
  | succ e ih =>
    rw [show 2^(e.succ+1) = 2*2^(e+1) by rw [pow_succ'], c_double,
      show ((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2-2+1 =
        (((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+1)*(((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ)-1) by ring]
    exact dvd_mul_of_dvd_left ih _

private theorem jacobi_neg_dvd_add_one {N m : ℕ} (hN : N%8 = 7) (hm : 0 < m)
    (hd : m ∣ N+1) : jacobiSym (-(m : ℤ)) N = -1 := by
  have hN4 : N%4 = 3 := by omega
  have hNo : Odd N := Nat.odd_iff.mpr (by omega)
  have htwo : jacobiSym 2 N = 1 := by
    rw [jacobiSym.at_two hNo, ZMod.χ₈_nat_eq_if_mod_eight, hN]
    simp [show N%2 ≠ 0 by omega]
  obtain ⟨e, t, ht⟩ := odd_part m hm
  let q := 2*t+1
  change m = 2^e*q at ht
  have hqo : Odd q := ⟨t, by simp [q, two_mul]⟩
  have hq4 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqo)
  have hqd : (q : ℤ) ∣ (N : ℤ)+1 := by
    exact_mod_cast ((show q ∣ m by rw [ht]; exact dvd_mul_left _ _).trans hd)
  have hmod : (N : ℤ) ≡ -1 [ZMOD (q : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show (-1 : ℤ) - N = -((N : ℤ)+1) by ring, dvd_neg]
    exact hqd
  have hswap : jacobiSym (N : ℤ) q = jacobiSym (-1) q := jacobiSym.mod_left' hmod
  have hJq : jacobiSym (q : ℤ) N = 1 := by
    rcases hq4 with h1 | h3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hNo, hswap,
        jacobiSym.at_neg_one hqo, ZMod.χ₄_nat_one_mod_four h1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hN4, hswap,
        jacobiSym.at_neg_one hqo, ZMod.χ₄_nat_three_mod_four h3]
      decide
  have hJm : jacobiSym (m : ℤ) N = 1 := by
    rw [ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
      jacobiSym.pow_left, htwo, one_pow, one_mul, hJq]
  rw [jacobiSym.neg _ hNo, ZMod.χ₄_nat_three_mod_four hN4, hJm, mul_one]

private theorem odd_index_divisor {k : ℤ} {i : ℕ} (hi : 5 ≤ i) (hi4 : i % 4 = 1) :
    ∃ e : ℕ, ((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∣ ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + k := by
  obtain ⟨L, hL, rfl⟩ : ∃ L : ℕ, 0 < L ∧ i = 2*(2*L)+1 :=
    ⟨i/4, by omega, by omega⟩
  obtain ⟨e, t, ht⟩ := odd_part L hL
  let w : ℕ := 2^e
  let K := k^2-2
  have hK : K = ((C ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by simp [K, C_two]
  have hcw : ((C ℤ ((w : ℕ) : ℤ)).eval (K : ℤ) : ℤ) = ((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
    rw [hK, show 2^(e+1) = w*2 by rfl, c_at_mul]
  have hcL : ((C ℤ ((w : ℕ) : ℤ)).eval (K : ℤ) : ℤ) ∣ ((C ℤ ((L : ℕ) : ℤ)).eval (K : ℤ) : ℤ) := by
    rw [show L = (2*t+1)*w by rw [ht]; simp [w, mul_comm], c_at_mul]
    exact c_odd_dvd (((C ℤ ((w : ℕ) : ℤ)).eval (K : ℤ) : ℤ)) t
  obtain ⟨m, hm⟩ : ∃ m : ℕ, L = m+1 := ⟨L-1, by omega⟩
  have hd : ((C ℤ ((w : ℕ) : ℤ)).eval (K : ℤ) : ℤ) ∣ ((S ℤ ((2*L : ℕ) : ℤ)).eval (K : ℤ) : ℤ) + 1 := by
    rw [hm, f_even_add_one, ← hm]
    exact dvd_mul_of_dvd_right hcL _
  refine ⟨e, ?_⟩
  rw [← hcw, f_at_odd, ← mul_add_one]
  exact dvd_mul_of_dvd_right hd _

private theorem no_square_odd_one_mod_four {k : ℤ} (hk : 3 ≤ k) (hko : Odd k)
    {i : ℕ} (hi : 5 ≤ i) (hi4 : i % 4 = 1) : ¬ IsSquare (((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+1) := by
  obtain ⟨e, hd⟩ := odd_index_divisor (k := k) hi hi4
  rintro ⟨r, hr⟩
  rw [← pow_two] at hr
  have hrD : ((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∣ r^2 + (k-1) := by
    rw [← hr, show ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+1+(k-1) = ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+k by ring]
    exact hd
  let N := (((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ)).natAbs
  have hpos := c_pos (k := k) (by omega) (2^(e+1))
  have hN : (N : ℤ) = ((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := Int.natAbs_of_nonneg (by omega)
  have hN8 : N%8 = 7 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, hN, pow_succ', c_double]
    change (((C ℤ ((2^e : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ^ 2-2) % (8 : ℤ) = 7
    rw [Int.sub_emod, odd_square_mod_eight (odd_c_pow_two hko e)]
    decide
  let a := (k-1).natAbs
  have ha : (a : ℤ) = k-1 := Int.natAbs_of_nonneg (by omega)
  have hap : 0 < a := by omega
  have hdN : a ∣ N+1 := by
    have hh : (a : ℤ) ∣ ((N+1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, hN, ha]
      exact c_pow_two_add_one k e
    exact_mod_cast hh
  have hj := jacobi_neg_dvd_add_one hN8 hap hdN
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  rw [← hN, ← ha] at hrD
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hrD
  refine ⟨(r : ZMod N), ?_⟩
  push_cast at hz ⊢
  linear_combination -hz

private theorem c_pow_two_half {k : ℤ} (hk : Even k) (e : ℕ) :
    ∃ b : ℤ, ((C ℤ ((2^(e+1) : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = 2*b ∧ Odd b ∧ (k%8 = 6 → b%4 = 1) := by
  induction e with
  | zero =>
    obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp hk
    refine ⟨2*t^2-1, ?_, ⟨t^2-1, by ring⟩, ?_⟩
    · change ((C ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = _
      rw [show ((C ℤ ((2 : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k^2-2 by simp [C_two], ht]
      ring
    · intro h
      have hto : Odd t := Int.odd_iff.mpr (by omega)
      rw [Int.sub_emod, Int.mul_emod, Int.sq_mod_four_eq_one_of_odd hto]
      decide
  | succ e ih =>
    obtain ⟨b, hb, hbo, _⟩ := ih
    refine ⟨2*b^2-1, ?_, ⟨b^2-1, by ring⟩, fun _ => ?_⟩
    · rw [show 2^(e.succ+1) = 2*2^(e+1) by rw [pow_succ'], c_double, hb]
      ring
    · rw [Int.sub_emod, Int.mul_emod, Int.sq_mod_four_eq_one_of_odd hbo]
      decide

private theorem jacobi_neg_dvd_two_mul_add_one {N m : ℕ} (hNo : Odd N)
    (hm : m%8 = 7 ∨ (m%8 = 5 ∧ N%4 = 1)) (hd : m ∣ 2*N+1) :
    jacobiSym (-(m : ℤ)) N = -1 := by
  have hmO : Odd m := Nat.odd_iff.mpr (by rcases hm with h | ⟨h,_⟩ <;> omega)
  have hdZ : (m : ℤ) ∣ (2 : ℤ)*(N : ℤ)+1 := by exact_mod_cast hd
  have hmod : (2 : ℤ)*(N : ℤ) ≡ -1 [ZMOD (m : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show (-1 : ℤ)-2*N = -(2*(N : ℤ)+1) by ring, dvd_neg]
    exact hdZ
  have hprod : jacobiSym 2 m * jacobiSym (N : ℤ) m = ZMod.χ₄ m := by
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hmO]
  rcases hm with hm7 | ⟨hm5, hn1⟩
  · have h4 : m%4 = 3 := by omega
    rw [jacobiSym.at_two hmO, ZMod.χ₈_nat_eq_if_mod_eight, hm7,
      ZMod.χ₄_nat_three_mod_four h4] at hprod
    simp [show m%2 ≠ 0 by omega] at hprod
    rw [jacobiSym.neg _ hNo]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hNo) with hn1 | hn3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hmO hn1, hprod,
        ZMod.χ₄_nat_one_mod_four hn1, one_mul]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h4 hn3, hprod,
        ZMod.χ₄_nat_three_mod_four hn3]
      decide
  · have h4 : m%4 = 1 := by omega
    rw [jacobiSym.at_two hmO, ZMod.χ₈_nat_eq_if_mod_eight, hm5,
      ZMod.χ₄_nat_one_mod_four h4] at hprod
    simp [show m%2 ≠ 0 by omega] at hprod
    rw [jacobiSym.neg _ hNo, jacobiSym.quadratic_reciprocity_one_mod_four h4 hNo,
      ZMod.χ₄_nat_one_mod_four hn1, one_mul]
    omega

private theorem no_square_even_one_mod_four {k : ℤ} (hk : 3 ≤ k)
    (hk8 : k%8 = 0 ∨ k%8 = 6) {i : ℕ} (hi : 5 ≤ i) (hi4 : i % 4 = 1) :
    ¬ IsSquare (((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+1) := by
  obtain ⟨e, hd⟩ := odd_index_divisor (k := k) hi hi4
  have hkE : Even k := Int.even_iff.mpr (by rcases hk8 with h | h <;> omega)
  obtain ⟨b, hb, hbo, hb4⟩ := c_pow_two_half hkE e
  let N := b.natAbs
  have hcpos := c_pos (k := k) (by omega) (2^(e+1))
  have hN : (N : ℤ) = b := Int.natAbs_of_nonneg (by omega)
  have hNo : Odd N := by
    apply Nat.odd_iff.mpr
    have hz := Int.odd_iff.mp hbo
    omega
  let a := (k-1).natAbs
  have ha : (a : ℤ) = k-1 := Int.natAbs_of_nonneg (by omega)
  have hdN : a ∣ 2*N+1 := by
    have hh : (a : ℤ) ∣ ((2*N+1 : ℕ) : ℤ) := by
      push_cast
      rw [hN, ha, ← hb]
      exact c_pow_two_add_one k e
    exact_mod_cast hh
  have hmods : a%8 = 7 ∨ (a%8 = 5 ∧ N%4 = 1) := by
    rcases hk8 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by have := hb4 h; omega⟩
  have hj := jacobi_neg_dvd_two_mul_add_one hNo hmods hdN
  rintro ⟨r, hr⟩
  rw [← pow_two] at hr
  have hrD : (N : ℤ) ∣ r^2 + (a : ℤ) := by
    rw [hN, ha, ← hr, show ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+1+(k-1) = ((S ℤ ((i : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+k by ring]
    rw [hb] at hd
    exact (dvd_mul_left b 2).trans hd
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hrD
  refine ⟨(r : ZMod N), ?_⟩
  push_cast at hz ⊢
  linear_combination -hz

private theorem f_real_cosh {x : ℤ} {t : ℝ} (hx : (x : ℝ) = 2*Real.cosh t) (j : ℕ) :
    (((S ℤ ((j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℝ) * Real.sinh t = Real.sinh (((j : ℝ)+1)*t) := by
  have hmap := Polynomial.eval_map_apply (f := Int.castRingHom ℝ)
    (p := S ℤ (j : ℤ)) x
  rw [map_S] at hmap
  change (S ℝ (j : ℤ)).eval (x : ℝ) = (((S ℤ ((j : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℝ) at hmap
  rw [← hmap, hx]
  simpa only [Int.cast_natCast] using S_two_mul_real_cosh t (j : ℤ)

private theorem c_real_cosh {x : ℤ} {t : ℝ} (hx : (x : ℝ) = 2*Real.cosh t) (q : ℕ) :
    (((C ℤ ((q : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℝ) = 2*Real.cosh ((q : ℝ)*t) := by
  have hmap := Polynomial.eval_map_apply (f := Int.castRingHom ℝ)
    (p := C ℤ (q : ℤ)) x
  rw [map_C] at hmap
  change (C ℝ (q : ℤ)).eval (x : ℝ) = (((C ℤ ((q : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℝ) at hmap
  rw [← hmap, hx]
  simpa only [Int.cast_natCast] using C_two_mul_real_cosh t (q : ℤ)


-- The interval is indexed by the product of the polynomial index and the companion index.
private theorem companion_bounds {x : ℤ} {t : ℝ} (htX : (x : ℝ) = 2*Real.cosh t)
    (ht : 0 < t) (hst : (1/2 : ℝ) < Real.sinh t)
    {p i : ℕ} (hp : 1 ≤ p) (hi : 1 ≤ i) :
    Real.exp ((i*p : ℕ)*t) < (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ) ∧
      (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ) < Real.exp ((i*p+1 : ℕ)*t) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  let A := ((i*p : ℕ) : ℝ)*t
  let B := (p : ℝ)*t
  have hsA : 0 < Real.sinh A := Real.sinh_pos_iff.mpr (by dsimp [A]; positivity)
  have hsB : 0 < Real.sinh B := Real.sinh_pos_iff.mpr (by dsimp [B]; positivity)
  have hform : (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ)*Real.sinh B = Real.sinh (A+B) := by
    rw [f_real_cosh (c_real_cosh htX p)]
    congr 1
    dsimp [A, B]
    push_cast
    ring
  have hL : Real.exp A < (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right hsB).mp
    rw [hform, Real.sinh_add, ← Real.sinh_add_cosh A]
    have h := mul_pos hsA (Real.exp_pos (-B))
    rw [← Real.cosh_sub_sinh] at h
    linarith only [h]
  have hδ : t ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpR) ht.le]
  have haux : Real.exp (B-t)*Real.sinh t ≤ Real.sinh B := by
    have hsum := Real.sinh_add (x := t) (y := B-t)
    rw [show t+(B-t) = B by ring] at hsum
    rw [← Real.sinh_add_cosh (B-t), hsum]
    have hz := mul_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hδ))
      (show 0 ≤ Real.cosh t-Real.sinh t by rw [Real.cosh_sub_sinh]; positivity)
    linarith only [hz]
  have hU : (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ) < Real.exp (A+t) := by
    apply (mul_lt_mul_iff_of_pos_right hsB).mp
    rw [hform]
    calc
      Real.sinh (A+B) < Real.exp (A+B)/2 := by
        linarith [Real.sinh_add_cosh (A+B), Real.cosh_sub_sinh (A+B), Real.exp_pos (-(A+B))]
      _ < Real.exp (A+B)*Real.sinh t := by
        simpa only [div_eq_mul_inv, one_div, one_mul] using
          mul_lt_mul_of_pos_left hst (Real.exp_pos (A+B))
      _ ≤ Real.exp (A+t)*Real.sinh B := by
        rw [show A+B = (A+t)+(B-t) by ring, Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left haux (Real.exp_pos _).le
  refine ⟨hL, ?_⟩
  simpa [A, add_mul] using hU

private theorem no_common_companion_chain {x : ℤ} (hx : 3 ≤ x)
    {p q i j : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) ≠ ((S ℤ ((j : ℕ) : ℤ)).eval (((C ℤ ((q : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) := by
  let t := Real.arcosh ((x : ℝ)/2)
  have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have ht : 0 < t := Real.arcosh_pos (by linarith)
  have htX : (x : ℝ) = 2*Real.cosh t := by
    dsimp [t]
    rw [Real.cosh_arcosh (by linarith)]
    ring
  have hst := Real.sinh_pos_iff.mpr ht
  have hst' : (1/2 : ℝ) < Real.sinh t := by
    have h := Real.cosh_sq_sub_sinh_sq t
    by_contra! hc
    nlinarith [mul_nonneg (show 0 ≤ Real.cosh t - 3/2 by linarith)
      (show 0 ≤ Real.cosh t + 3/2 by linarith),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ Real.sinh t + 1/2 by linarith)]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hqR : (0 : ℝ) < (q : ℝ) := hpR.trans hpqR
  have hb := companion_bounds htX ht hst' hp hi
  have hc := companion_bounds htX ht hst' (by omega : 1 ≤ q) hj
  have compare (a b : ℕ) (hab : a < b) :
      Real.exp ((a+1 : ℕ)*t) ≤ Real.exp ((b : ℕ)*t) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a+1 ≤ b)) ht.le
  rcases lt_trichotomy (i*p) (j*q) with h | h | h
  · exact_mod_cast ((hb.2.trans_le (compare _ _ h)).trans hc.1).ne
  · -- For equal products, compare the two hyperbolic quotients at the same numerator shift.
    let A := ((i*p : ℕ) : ℝ)*t
    let B := (p : ℝ)*t
    let D := (q : ℝ)*t
    have hB : 0 < Real.sinh B := Real.sinh_pos_iff.mpr (by dsimp [B]; positivity)
    have hD : 0 < Real.sinh D := Real.sinh_pos_iff.mpr (by dsimp [D]; positivity)
    have hA : 0 < Real.sinh A := Real.sinh_pos_iff.mpr (by
      dsimp [A]; positivity)
    have hD_B : 0 < Real.sinh (D-B) := Real.sinh_pos_iff.mpr (by
      dsimp [B, D]
      nlinarith [mul_pos (sub_pos.mpr hpqR) ht])
    have hxform : (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ)*Real.sinh B = Real.sinh (A+B) := by
      rw [f_real_cosh (c_real_cosh htX p)]
      congr 1
      dsimp [A, B]
      push_cast
      ring
    have hyform : (((S ℤ ((j : ℕ) : ℤ)).eval (((C ℤ ((q : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ)*Real.sinh D = Real.sinh (A+D) := by
      rw [f_real_cosh (c_real_cosh htX q)]
      congr 1
      dsimp [A, D]
      rw [h]
      push_cast
      ring
    have hlt : (((S ℤ ((j : ℕ) : ℤ)).eval (((C ℤ ((q : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ) < (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ) := by
      apply (mul_lt_mul_iff_of_pos_right hD).mp
      apply (mul_lt_mul_iff_of_pos_right hB).mp
      rw [hyform, mul_right_comm (((S ℤ ((i : ℕ) : ℤ)).eval (((C ℤ ((p : ℕ) : ℤ)).eval (x : ℤ) : ℤ) : ℤ) : ℤ) : ℝ), hxform, Real.sinh_add, Real.sinh_add]
      rw [Real.sinh_sub] at hD_B
      have hz := mul_pos hA hD_B
      linarith only [hz]
    exact_mod_cast hlt.ne.symm
  · exact_mod_cast ((hc.2.trans_le (compare _ _ h)).trans hb.1).ne.symm

/-- Intersections with both indices at least three after the doubling
and companion polynomial exclusions. -/
def H1 : Prop :=
  ∀ (x y : ℕ) (i j : ℕ), 3 ≤ x → x < y → 3 ≤ j → j < i → i ≠ 2*j →
    (∀ z p q : ℕ, 3 ≤ z → 1 ≤ p → p < q →
      ¬ ((x : ℤ) = ((C ℤ ((p : ℕ) : ℤ)).eval (z : ℤ) : ℤ) ∧ (y : ℤ) = ((C ℤ ((q : ℕ) : ℤ)).eval (z : ℤ) : ℤ))) → ((S ℤ ((i : ℕ) : ℤ)).eval (x : ℤ) : ℤ) ≠ ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ)

/-- The index-two square condition for the odd indices and base residues
that remain after the Jacobi symbol argument. -/
def H2 : Prop :=
  ∀ (x : ℕ) (i : ℕ), 3 ≤ x → 5 ≤ i → Odd i →
    ((x : ℤ)%8 = 2 ∨ (x : ℤ)%8 = 4 ∨ i%4 = 3) → ¬ IsSquare (((S ℤ ((i : ℕ) : ℤ)).eval (x : ℤ) : ℤ) + 1)

/-- The normalized companion polynomial at odd bases. -/
def H3 : Prop :=
  ∀ (x : ℕ) (m : ℕ), 3 ≤ x → Odd (x : ℤ) → 5 ≤ m → Odd m →
    ∀ b : ℤ, ((C ℤ ((m : ℕ) : ℤ)).eval (x : ℤ) : ℤ) ≠ (x : ℤ) * b ^ 2

/-- Squares in a Lucas sequence at the transformed even base.
Mignotte and Pethő treat this range in Sur les carrés dans certaines suites de Lucas,
https://www.numdam.org/item/JTNB_1993__5_2_333_0/ .
Here the Lucas index is d plus one, so it is at least five. -/
def H4 : Prop :=
  ∀ (x : ℕ) (d : ℕ), 3 ≤ x → Even (x : ℤ) → 4 ≤ d →
    ¬ IsSquare (((S ℤ ((d : ℕ) : ℤ)).eval ((x : ℤ)^2-2 : ℤ) : ℤ))

section Collision

private theorem no_square_after_two (h2 : H2) (h3 : H3) (h4 : H4)
    {x i : ℕ} (hx : 3 ≤ x) (hi : 3 ≤ i) : ¬ IsSquare (((S ℤ ((i : ℕ) : ℤ)).eval (x : ℤ) : ℤ) + 1) := by
  have hxZ : (3 : ℤ) ≤ x := by exact_mod_cast hx
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨d, rfl⟩ := even_iff_exists_two_mul.mp hm
      rw [show 2*(2*d) = 4*d by omega]
      exact no_square_four_mul hxZ (by omega)
    · by_cases h : m = 3
      · subst m
        exact no_square_six hxZ
      · have hlarge : 5 ≤ m := by
          have := Nat.odd_iff.mp hm
          omega
        intro hs
        obtain ⟨d, hd⟩ : ∃ d : ℕ, m = 2*d+1 := ⟨m/2, by have := Nat.odd_iff.mp hm; omega⟩
        rw [hd] at hs
        obtain ⟨a, b, ha, hb⟩ := odd_half_square hxZ d hs
        rcases Int.even_or_odd (x : ℤ) with hxE | hxO
        · by_cases hd3 : d = 3
          · subst d
            exact no_normalized_square_seven_even hxZ hxE hb
          · rw [f_at_odd] at ha
            have he := mul_left_cancel₀ (by omega : (x : ℤ) ≠ 0) ha
            have hsq : IsSquare (((S ℤ ((d : ℕ) : ℤ)).eval ((x : ℤ)^2-2 : ℤ) : ℤ)) := ⟨a, by rw [he, pow_two]⟩
            by_cases hd2 : d = 2
            · subst d
              exact no_square_f_two (by nlinarith : (3 : ℤ) ≤ (x : ℤ)^2-2) hsq
            · exact h4 x d hx hxE (by omega) hsq
        · rw [← hd] at hb
          exact h3 x m hx hxO hlarge hm b hb
  · by_cases h : i = 3
    · subst i
      exact no_square_three hxZ
    · have hi5 : 5 ≤ i := by have := Nat.odd_iff.mp ho; omega
      by_cases h4' : i%4 = 3
      · exact h2 x i hx hi5 ho (Or.inr (Or.inr h4'))
      · have h41 : i%4 = 1 := by have := Nat.odd_iff.mp ho; omega
        rcases Int.even_or_odd (x : ℤ) with hE | hO
        · by_cases h8 : (x : ℤ)%8 = 2 ∨ (x : ℤ)%8 = 4
          · rcases h8 with h | h
            · exact h2 x i hx hi5 ho (Or.inl h)
            · exact h2 x i hx hi5 ho (Or.inr (Or.inl h))
          · exact no_square_even_one_mod_four hxZ (by have := Int.even_iff.mp hE; omega) hi5 h41
        · exact no_square_odd_one_mod_four hxZ hO hi5 h41

private theorem no_collision (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {x y i j : ℕ} (hx : 3 ≤ x) (hxy : x < y) (_hi : 2 ≤ i) (hj : 2 ≤ j)
    (he : ((S ℤ ((i : ℕ) : ℤ)).eval (x : ℤ) : ℤ) = ((S ℤ ((j : ℕ) : ℤ)).eval (y : ℤ) : ℤ)) : False := by
  have hxZ : (2 : ℤ) ≤ x := by exact_mod_cast (by omega : 2 ≤ x)
  have hxyZ : (x : ℤ) < y := by exact_mod_cast hxy
  have hlt : j < i := by
    by_contra! hle
    exact ((f_strict hxZ).monotone hle |>.trans_lt
      (f_base hxZ hxyZ (by omega : 1 ≤ j))).ne he
  by_cases h : j = 2
  · subst j
    apply no_square_after_two h2 h3 h4 hx (by omega : 3 ≤ i)
    rw [he, f_two, sub_add_cancel, pow_two]
    exact IsSquare.mul_self _
  · have hx3 : (3 : ℤ) ≤ x := by exact_mod_cast hx
    by_cases hij : i = 2*j
    · subst i
      exact no_double_collision hx3 (by omega) hj he
    · by_cases hc : ∃ z p q : ℕ, 3 ≤ z ∧ 1 ≤ p ∧ p < q ∧
          (x : ℤ) = ((C ℤ ((p : ℕ) : ℤ)).eval (z : ℤ) : ℤ) ∧ (y : ℤ) = ((C ℤ ((q : ℕ) : ℤ)).eval (z : ℤ) : ℤ)
      · obtain ⟨z, p, q, hz, hp, hpq, hcp, hcq⟩ := hc
        rw [hcp, hcq] at he
        exact no_common_companion_chain (by exact_mod_cast hz) hp hpq (by omega) (by omega) he
      · exact h1 x y i j hx hxy (by omega) hlt hij
          (fun z p q hz hp hpq h => hc ⟨z,p,q,hz,hp,hpq,h⟩) he

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2603_17434_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  classical
  let A := {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ, ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = (n : ℤ)}
  change A.ncard ≤ 3
  have index {k : ℕ} (hk : k ∈ A) (hkn : k ≠ n) :
      ∃ j : ℕ, 2 ≤ j ∧ ((S ℤ ((j : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = (n : ℤ) := by
    obtain ⟨_, j, hj⟩ := hk
    refine ⟨j, ?_, hj⟩
    by_contra! h
    interval_cases j <;> simp [f_zero, f_one] at hj <;> omega
  have uniq {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
      (ha2 : a ≠ 2) (han : a ≠ n) (hbn : b ≠ n) (hab : a < b) : False := by
    have ha0 : 2 ≤ a := ha.1
    obtain ⟨i, hi, hea⟩ := index ha han
    obtain ⟨j, hj, heb⟩ := index hb hbn
    exact no_collision h1 h2 h3 h4 (by omega) hab hi hj (hea.trans heb.symm)
  by_cases hex : ∃ a ∈ A, a ≠ 2 ∧ a ≠ n
  · obtain ⟨a, ha, ha2, han⟩ := hex
    have sub : A ⊆ ({2,n,a} : Set ℕ) := by
      intro b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra! h
      rcases lt_or_gt_of_ne h.2.2 with hlt | hlt
      · exact uniq hb ha h.1 h.2.1 han hlt
      · exact uniq ha hb ha2 han h.2.1 hlt
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
    have h := Set.ncard_insert_le n ({a} : Set ℕ)
    simp at h
    omega
  · have sub : A ⊆ ({2,n} : Set ℕ) := by
      intro b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra! h
      exact hex ⟨b,hb,h⟩
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
    simp

end Collision

end OMA.R_arxiv_2603_17434_R1_H2_R2
