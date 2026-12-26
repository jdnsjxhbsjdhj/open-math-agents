import OMAStatements.S_arxiv_2205_11430
import Mathlib

open LaurentPolynomial OMA.S_arxiv_2205_11430

namespace OMA_Helpers

noncomputable def c (k : ℤ) : LaurentPolynomial ℤ →+ ℤ where
  toFun f := f.coeff k
  map_zero' := by simp
  map_add' := by intro a b; simp

lemma c_T (k n : ℤ) : c k (T n) = if n = k then 1 else 0 := by
  change (AddMonoidAlgebra.single n (1 : ℤ)).coeff k = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma T2 : (T 2 : LaurentPolynomial ℤ) = T 1 * T 1 := by rw [← T_add]; norm_num

lemma ne_zero_sub : (1 - T 2 : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  rw [← T_zero] at h
  have := congrArg (c 0) h
  rw [map_sub, map_zero, c_T, c_T] at this
  norm_num at this

lemma ne_zero_add : (1 + T 1 : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  rw [← T_zero] at h
  have := congrArg (c 0) h
  rw [map_add, map_zero, c_T, c_T] at this
  norm_num at this

lemma dvd_aux (n : ℤ) (k : ℕ) : (1 - T 2 : LaurentPolynomial ℤ) ∣ T (n + 2 * k) - T n := by
  have h : (T (n + 2 * k) - T n : LaurentPolynomial ℤ) = -(T n * (1 - (T 2) ^ k)) := by
    rw [T_pow, T_add, mul_comm (2 : ℤ)]; ring
  rw [h]
  exact (Dvd.dvd.mul_left (one_sub_dvd_one_sub_pow _ _) _).neg_right

lemma dvd_sub_T (m n : ℤ) (h : (m - n) % 2 = 0) :
    (1 - T 2 : LaurentPolynomial ℤ) ∣ T m - T n := by
  rcases le_total n m with h1 | h1
  · have := dvd_aux n ((m - n) / 2).toNat
    rwa [show n + 2 * (((m - n) / 2).toNat : ℤ) = m by omega] at this
  · have := dvd_aux m ((n - m) / 2).toNat
    rw [show m + 2 * (((n - m) / 2).toNat : ℤ) = n by omega] at this
    have := this.neg_right
    rwa [neg_sub] at this

lemma dvd_sub_T' (m n : ℤ) (h : (m - n) % 2 = 0) :
    (1 + T 1 : LaurentPolynomial ℤ) ∣ T m - T n :=
  dvd_trans ⟨1 - T 1, by rw [T2]; ring⟩ (dvd_sub_T m n h)

lemma dvd_add_T (m n : ℤ) (h : (m - n) % 2 = 1) :
    (1 + T 1 : LaurentPolynomial ℤ) ∣ T m + T n := by
  have h1 : (T m + T n : LaurentPolynomial ℤ) = (T m - T (n + 1)) + (1 + T 1) * T n := by
    rw [T_add]; ring
  rw [h1]
  exact dvd_add (dvd_sub_T' _ _ (by omega)) (dvd_mul_right _ _)

lemma torus_ex (p q : ℕ) (h : Nat.Coprime p q) : ∃! V, IsTorusJones p q V := by
  have hd : (1 - T 2 : LaurentPolynomial ℤ) ∣
      (1 - T ((p : ℤ) + 1) - T ((q : ℤ) + 1) + T ((p : ℤ) + q)) := by
    rcases Nat.even_or_odd p with hp | hp
    · have hq : q % 2 = 1 := by
        by_contra hq
        have := Nat.dvd_gcd hp.two_dvd (show 2 ∣ q by omega)
        rw [h] at this; omega
      have := dvd_add (dvd_sub_T 0 (q + 1) (by omega)) (dvd_sub_T (p + q) (p + 1) (by omega))
      rw [T_zero] at this
      convert this using 1; ring
    · have hp := Nat.odd_iff.mp hp
      have := dvd_add (dvd_sub_T 0 (p + 1) (by omega)) (dvd_sub_T (p + q) (q + 1) (by omega))
      rw [T_zero] at this
      convert this using 1; ring
  obtain ⟨V, hV⟩ := Dvd.dvd.mul_left hd (T (((p - 1) * (q - 1) / 2 : ℕ) : ℤ))
  exact ⟨V, hV.symm, fun W hW => mul_left_cancel₀ ne_zero_sub (Eq.trans hW hV)⟩

lemma twist_ex (n : ℕ) : ∃! V, IsTwistJones n V := by
  have hd : (1 + T 1 : LaurentPolynomial ℤ) ∣ if Odd n then
      1 + T (-2) + T (-(n : ℤ)) - T (-(n : ℤ) - 3)
      else T 3 + T 1 - T (3 - (n : ℤ)) + T (-(n : ℤ)) := by
    split_ifs with h
    · have h := Nat.odd_iff.mp h
      have := dvd_add (dvd_add_T 0 (-n) (by omega)) (dvd_sub_T' (-2) (-n - 3) (by omega))
      rw [T_zero] at this
      convert this using 1; ring
    · rw [Nat.odd_iff] at h
      have := dvd_add (dvd_add_T 3 (-n) (by omega)) (dvd_sub_T' 1 (3 - n) (by omega))
      convert this using 1; ring
  obtain ⟨V, hV⟩ := hd
  exact ⟨V, hV.symm, fun W hW => mul_left_cancel₀ ne_zero_add (Eq.trans hW hV)⟩

lemma torus_eq {p q : ℕ} {V : LaurentPolynomial ℤ} (h : IsTorusJones p q V) : ∃ a : ℕ,
    (1 - T 2) * V = T (a : ℤ) - T (a + p + 1) - T (a + q + 1) + T (a + p + q) := by
  refine ⟨(p - 1) * (q - 1) / 2, Eq.trans h ?_⟩
  simp only [T_add]; ring

lemma torus_inv {p q : ℕ} {V : LaurentPolynomial ℤ} (h : IsTorusJones p q (invert V)) :
    ∃ a : ℕ, (1 - T 2) * V =
      T (1 - a - p) + T (1 - a - q) - T (2 - a) - T (2 - a - p - q) := by
  obtain ⟨a, h⟩ := torus_eq h
  refine ⟨a, ?_⟩
  have h := congrArg (fun x => -(T 2 * invert x)) h
  simp only [map_mul, map_add, map_sub, map_one, invert_T, involutive_invert V] at h
  have e : (T 2 * T (-2) : LaurentPolynomial ℤ) = 1 := by rw [← T_add]; simp
  have h2 : -(T 2 * ((1 - T (-2)) * V)) = (1 - T 2) * V := by linear_combination V * e
  rw [h2] at h
  rw [h]
  simp only [mul_add, mul_sub, ← T_add]
  ring_nf

lemma twist_odd {n : ℕ} {V : LaurentPolynomial ℤ} (h : IsTwistJones n V) (hn : n % 2 = 1) :
    (1 + T 1) * V = T 0 + T (-2) + T (-(n : ℤ)) - T (-(n : ℤ) - 3) := by
  have h : _ = _ := h
  rwa [if_pos (Nat.odd_iff.mpr hn), ← T_zero] at h

lemma twist_even {n : ℕ} {V : LaurentPolynomial ℤ} (h : IsTwistJones n V) (hn : n % 2 = 0) :
    (1 + T 1) * V = T 3 + T 1 - T (3 - (n : ℤ)) + T (-(n : ℤ)) := by
  have h : _ = _ := h
  rwa [if_neg (by rw [Nat.odd_iff]; omega)] at h

lemma inv_aux {V W : LaurentPolynomial ℤ} (h : (1 + T 1) * invert V = W) :
    (1 + T 1) * V = T 1 * invert W := by
  rw [← h, map_mul, involutive_invert V]
  simp only [map_add, map_one, invert_T]
  have e : (T 1 * T (-1) : LaurentPolynomial ℤ) = 1 := by rw [← T_add]; simp
  linear_combination -V * e

lemma twist_inv_odd {n : ℕ} {V : LaurentPolynomial ℤ} (h : IsTwistJones n (invert V))
    (hn : n % 2 = 1) :
    (1 + T 1) * V = T 1 + T 3 + T (n + 1) - T (n + 4) := by
  rw [inv_aux (twist_odd h hn)]
  simp only [map_add, map_sub, invert_T, mul_add, mul_sub, ← T_add]
  ring_nf

lemma twist_inv_even {n : ℕ} {V : LaurentPolynomial ℤ} (h : IsTwistJones n (invert V))
    (hn : n % 2 = 0) :
    (1 + T 1) * V = T (-2) + T 0 - T (n - 2) + T (n + 1) := by
  rw [inv_aux (twist_even h hn)]
  simp only [map_add, map_sub, invert_T, mul_add, mul_sub, ← T_add]
  ring_nf

lemma mul_up {V W : LaurentPolynomial ℤ} (h : (1 + T 1) * V = W) :
    (1 - T 2) * V = W - W * T 1 := by
  rw [← h, T2]; ring

lemma torus_lt {a b p q p' q' : ℕ} (h1 : 2 ≤ p) (h2 : p < q) (h3 : 2 ≤ p') (h4 : p' < q')
    (E : (T (a : ℤ) - T (a + p + 1) - T (a + q + 1) + T (a + p + q) : LaurentPolynomial ℤ) =
      T (b : ℤ) - T (b + p' + 1) - T (b + q' + 1) + T (b + p' + q')) :
    b ≤ a ∧ (a = b → p' ≤ p) ∧ (a = b → p = p' → q' ≤ q) := by
  have K := fun k => congrArg (c k) E
  simp only [map_add, map_sub, c_T] at K
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have k := K a
    clear K E
    grind
  · intro hab
    by_contra hc
    have k := K (a + p + 1)
    clear K E
    grind
  · intro hab hp
    by_contra hc
    have k := K (a + q + 1)
    clear K E
    grind

lemma twist_le {n n' : ℕ} (h1 : 1 ≤ n) (h2 : 1 ≤ n') {V : LaurentPolynomial ℤ}
    (hV : IsTwistJones n V) (hV' : IsTwistJones n' V) : n' ≤ n := by
  by_contra hc
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one n' with hn' | hn'
  · have K := congrArg (c (-n')) ((twist_even hV hn).symm.trans (twist_even hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    grind
  · have K := congrArg (c 3) ((twist_even hV hn).symm.trans (twist_odd hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    grind
  · have K := congrArg (c 3) ((twist_odd hV hn).symm.trans (twist_even hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    grind
  · have K := congrArg (c (-n' - 3)) ((twist_odd hV hn).symm.trans (twist_odd hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    grind

lemma twist_mirror {n n' : ℕ} (h1 : 1 ≤ n) (h2 : 1 ≤ n') {V : LaurentPolynomial ℤ}
    (hV : IsTwistJones n V) (hV' : IsTwistJones n' (invert V)) : n = 2 ∧ n' = 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one n' with hn' | hn'
  · have K := fun k => congrArg (c k) ((twist_even hV hn).symm.trans (twist_inv_even hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    constructor
    · by_contra hc
      have k := K (-n)
      clear K
      grind
    · by_contra hc
      have k := K (n' + 1)
      clear K
      grind
  · have K := congrArg (c (n' + 4)) ((twist_even hV hn).symm.trans (twist_inv_odd hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    grind
  · have K := congrArg (c (n' + 1)) ((twist_odd hV hn).symm.trans (twist_inv_even hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    grind
  · have K := congrArg (c (n' + 4)) ((twist_odd hV hn).symm.trans (twist_inv_odd hV' hn'))
    simp only [map_add, map_sub, c_T] at K
    clear hV hV'
    grind

lemma torus_twist {p q n : ℕ} (h1 : 2 ≤ p) (h2 : p < q) (h3 : 1 ≤ n) {V : LaurentPolynomial ℤ}
    (hV : IsTorusJones p q V) (hV' : IsTwistJones n V) : False := by
  obtain ⟨a, h⟩ := torus_eq hV
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have K := congrArg (c (-n)) (h.symm.trans (mul_up (twist_even hV' hn)))
    simp only [add_mul, sub_mul, ← T_add, map_add, map_sub, c_T] at K
    clear hV hV' h
    grind
  · have K := congrArg (c (-n - 3)) (h.symm.trans (mul_up (twist_odd hV' hn)))
    simp only [add_mul, sub_mul, ← T_add, map_add, map_sub, c_T] at K
    clear hV hV' h
    grind

lemma torus_twist_mirror {p q n : ℕ} (h1 : 2 ≤ p) (h2 : p < q) (h3 : 1 ≤ n)
    {V : LaurentPolynomial ℤ} (hV : IsTorusJones p q V) (hV' : IsTwistJones n (invert V)) :
    p = 2 ∧ q = 3 ∧ n = 1 := by
  obtain ⟨a, h⟩ := torus_eq hV
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have K := congrArg (c (-2)) (h.symm.trans (mul_up (twist_inv_even hV' hn)))
    simp only [add_mul, sub_mul, ← T_add, map_add, map_sub, c_T] at K
    clear hV hV' h
    grind
  · have K := fun k => congrArg (c k) (h.symm.trans (mul_up (twist_inv_odd hV' hn)))
    simp only [add_mul, sub_mul, ← T_add, map_add, map_sub, c_T] at K
    clear hV hV' h
    have ha : a = 1 := by
      by_contra hc
      have k := K 1
      clear K
      grind
    have hn1 : n = 1 := by
      by_contra hc
      have k := K 2
      clear K
      grind
    have hp : p = 2 := by
      by_contra hc
      have k := K 4
      clear K
      grind
    have hq : q = 3 := by
      by_contra hc
      have k := K 5
      clear K
      grind
    exact ⟨hp, hq, hn1⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11430.main := by
  refine ⟨torus_ex, twist_ex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q p' q' h1 h2 h3 h4 V hV hV'
    obtain ⟨a, h⟩ := torus_eq hV
    obtain ⟨b, h'⟩ := torus_eq hV'
    obtain ⟨x1, x2, x3⟩ := torus_lt h1 h2 h3 h4 (h.symm.trans h')
    obtain ⟨y1, y2, y3⟩ := torus_lt h3 h4 h1 h2 (h'.symm.trans h)
    omega
  · intro p q p' q' h1 h2 h3 h4 V hV hV'
    obtain ⟨a, h⟩ := torus_eq hV
    obtain ⟨b, h'⟩ := torus_inv hV'
    have K := congrArg (c (2 - b - p' - q')) (h.symm.trans h')
    simp only [map_add, map_sub, c_T] at K
    clear hV hV' h h'
    grind
  · intro n n' h1 h2 V hV hV'
    exact le_antisymm (twist_le h2 h1 hV' hV) (twist_le h1 h2 hV hV')
  · intro n n' h1 h2 V hV hV'
    exact twist_mirror h1 h2 hV hV'
  · intro p q n h1 h2 h3 V hV hV'
    exact torus_twist h1 h2 h3 hV hV'
  · intro p q n h1 h2 h3 V hV hV'
    exact torus_twist_mirror h1 h2 h3 hV hV'
