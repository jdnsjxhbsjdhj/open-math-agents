import OMAReductions.R_mo_491563_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Partial progress on the perfect-power conjecture of Z.-W. Sun for central trinomial coefficients.

Proved here, for every exponent at once: `T (3 m + 2) = 3 (m + 1) T m` modulo 9. So `3` divides
`T n` exactly once when `n = 3 m + 2` and `m` has only the ternary digits 0 and 1, and such a
`T n` is not a perfect power. Also proved: the exponent may be taken prime, a prime exponent `q`
satisfies `q < 2 n`, and the Lucas congruence gives a local power condition at every prime `p`
from the base-`p` digits of `n`.

Both remaining steps are open. `H1` is the square case and `H2` is the case of odd prime exponents.
Each step keeps only the `n` that pass the local tests at all primes `p` up to `n`. For squares,
a computer check found no such `n` with `13 < n < 2501`.

The coefficient identity, the cube expansion and the Lucas digit congruence are adapted from
`reductions/OeisA2426.conjecture.R1.H2.R4.lean` by @pRizz, who adapts a merged proof by
@marcusbuffett.
-/

namespace OMA.R_mo_491563_R1_H1_R1

open Polynomial Finset OMA.S_mo_491563

/-- The square case. Remaining `n` are not `3 m + 2` with all ternary digits of `m` in `{0, 1}`,
and pass the local square test, read from the base-`p` digits of `n`, at every prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n b : ℕ, 13 < n →
    (∀ m : ℕ, n = 3 * m + 2 → 2 ∈ Nat.digits 3 m) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

/-- The case of odd prime exponents `q < 2 n`, for the `n` that pass the same tests. -/
def H2 : Prop :=
  ∀ n b q : ℕ, 1 < n → q.Prime → 2 < q → q < 2 * n →
    (∀ m : ℕ, n = 3 * m + 2 → 2 ∈ Nat.digits 3 m) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ q = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ q

theorem a_0 : centralTrinomial 0 = 1 := by decide
theorem a_1 : centralTrinomial 1 = 1 := by decide
theorem a_2 : centralTrinomial 2 = 3 := by decide

lemma central_coeff (R : Type*) [CommSemiring R] (n : ℕ) :
    ((1 + X + X^2 : R[X])^n).coeff n = (centralTrinomial n : R) := by
  have expandTwo (j : ℕ) : (1 + X^2 : R[X])^j = expand R 2 ((1 + X)^j) := by simp
  rw [show (1 + X + X^2 : R[X]) = (1 + X^2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ∣ j),
          (j.choose (j/2) : R) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold centralTrinomial
      push_cast
      refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have h := mem_range.mp (mem_filter.mp hj).1
        exact mem_range.mpr (by omega)
      · intro k hk
        have h := mem_range.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

lemma p_cube (R : Type*) [CommSemiring R] :
    (1 + X + X^2 : R[X]) ^ 3 = expand R 3 ((1 + X + X^2 : R[X])) + 3 * (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X]) := by
  simp
  ring

lemma coeff_expand_mul_unique {R : Type*} [CommSemiring R]
    {p m r : ℕ} (hp : 0<p) (f g : R[X])
    (hz : ∀ j : ℕ, j ≠ r → j % p = r % p → g.coeff j = 0) :
    (expand R p f * g).coeff (p*m+r) = f.coeff m * g.coeff r := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (p*m,r)]
  · rw [coeff_expand_mul' hp]
  · rintro ⟨i,j⟩ hmem hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hmem
    by_cases hi : p ∣ i
    · have hi0 := Nat.modEq_zero_iff_dvd.mpr hi
      have hr : i+j ≡ r [MOD p] := by
        rw [hsum]
        exact Nat.ModEq.modulus_mul_add
      have hj : j%p = r%p := by
        simpa only [Nat.zero_add, Nat.ModEq] using (hi0.add_right j).symm.trans hr
      have hjne : j ≠ r := by
        intro he
        exact hne (Prod.ext (by change i+j = p*m+r at hsum; omega) he)
      rw [hz j hjne hj, mul_zero]
    · rw [coeff_expand hp, if_neg hi, zero_mul]
  · exact fun h => (h (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

lemma pow_succ_sq_zero {R : Type*} [CommSemiring R]
    (A B : R) (hB : B*B=0) (m : ℕ) :
    (A+B)^(m+1) = A^(m+1)+(m+1:R)*A^m*B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (A+B) (m+1), ih, pow_succ A (m+1)]
    simp only [Nat.cast_add, Nat.cast_one]
    change (A^(m+1)+(m+1:R)*A^m*B)*(A+B) =
      A^(m+1)*A + (m+1+1:R)*A^(m+1)*B
    calc
      _ = A^(m+1)*A + (m+1+1:R)*A^(m+1)*B + ((m+1:R)*A^m)*(B*B) := by
        rw [pow_succ A m]
        ring
      _ = _ := by rw [hB, mul_zero, add_zero]

lemma expand_nine (m : ℕ) :
    (1 + X + X^2 : (ZMod 9)[X]) ^ (3*(m+1)) =
      expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^(m+1)) +
      (3*(m+1): (ZMod 9)[X]) * (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^m) * (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])) := by
  have h9 : (9 : (ZMod 9)[X]) = 0 := by exact CharP.cast_eq_zero _ 9
  have hsq : (3*(X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]))*(3*(X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])) = 0 := by
    calc
      _ = 9*((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])*(X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])) := by ring
      _ = _ := by rw [h9, zero_mul]
  rw [pow_mul, p_cube, pow_succ_sq_zero _ _ hsq]
  simp only [map_pow]
  ring

/-- A Lucas congruence for one base-p digit of a central trinomial coefficient. -/
lemma central_digit_mod {p m r : ℕ} (hp : p.Prime) (hr : r < p) :
    centralTrinomial (p*m+r) ≡ centralTrinomial m * centralTrinomial r [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := 1 + X + X^2
  have hdF : F.natDegree ≤ 2 := by
    dsimp [F]
    compute_degree
  have hd : (F ^ r).natDegree ≤ 2*r := by
    exact (natDegree_pow_le_of_le r hdF).trans_eq (mul_comm r 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ← central_coeff (ZMod p), ← central_coeff (ZMod p),
    ← central_coeff (ZMod p)]
  change (F^(p*m+r)).coeff (p*m+r) = (F^m).coeff m * (F^r).coeff r
  rw [pow_add, pow_mul, ← ZMod.expand_card F, ← map_pow, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (p*m, r)]
  · rw [coeff_expand_mul' hp.pos]
  · rintro ⟨j,k⟩ hs hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hs
    by_cases hj : p ∣ j
    · by_cases hk : k ≤ 2*r
      · have hj0 := Nat.modEq_zero_iff_dvd.mpr hj
        have hright : j+k ≡ r [MOD p] := by
          rw [hsum]
          exact Nat.ModEq.modulus_mul_add
        have hkr : k % p = r := by
          have h := (hj0.add_right k).symm.trans hright
          simpa only [Nat.zero_add, Nat.ModEq, Nat.mod_eq_of_lt hr] using h
        have hkeq : k = r := by
          by_cases hl : k < p
          · simpa only [Nat.mod_eq_of_lt hl] using hkr
          · have hh : k-p < p := by omega
            rw [Nat.mod_eq_sub_mod (by omega : p ≤ k), Nat.mod_eq_of_lt hh] at hkr
            omega
        exact (hne (Prod.ext (by omega) hkeq)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk)), mul_zero]
    · rw [coeff_expand hp.pos, if_neg hj, zero_mul]
  · exact fun h => (h (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- The residues multiply over all base-p digits. -/
lemma digit_product_mod {p n : ℕ} (hp : p.Prime) :
    centralTrinomial n ≡ ((Nat.digits p n).map centralTrinomial).prod [MOD p] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a_0]
      exact Nat.ModEq.refl _
    have hq : n/p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hre : p*(n/p)+n%p = n := by
      simpa only [add_comm] using Nat.mod_add_div n p
    have hnmod := central_digit_mod (m := n/p) hp (Nat.mod_lt n hp.pos)
    rw [hre] at hnmod
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.map_cons, List.prod_cons, mul_comm]
    exact hnmod.trans ((ih _ hq).mul_right _)

/-- The residue is zero if a ternary digit is two, and one otherwise. -/
lemma ternary_residue (n : ℕ) :
    centralTrinomial n % 3 = if 2 ∈ Nat.digits 3 n then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a_0]
    have hl : n/3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    let r := n % 3
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have heq : 3*(n/3)+r = n := by dsimp only [r]; omega
    have h := central_digit_mod (m := n/3) Nat.prime_three hr
    rw [heq] at h
    change centralTrinomial n % 3 = (centralTrinomial (n/3) * centralTrinomial r) % 3 at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    change centralTrinomial n % 3 = if 2 ∈ r :: Nat.digits 3 (n/3) then 0 else 1
    rw [h]
    by_cases h2 : r = 2
    · rw [h2, a_2]
      simp
    · have hor : r = 0 ∨ r = 1 := by omega
      have h1 : centralTrinomial r = 1 := by
        rcases hor with h0 | h1
        · rw [h0, a_0]
        · rw [h1, a_1]
      rw [h1, mul_one, ih _ hl]
      simp [Ne.symm h2]

theorem q_mul_sq (R : Type*) [CommSemiring R] :
    (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X]) * (1 + X + X^2)^2 =
      expand R 3 (1 + X + X^2) * X^2 + (X + 9*X^3 + 14*X^4 + 14*X^6 + 9*X^7 + X^9)
        + 3 * (X^2 + 5*X^5 + X^8) := by
  simp
  ring

theorem expand_nine_two (m : ℕ) :
    (1 + X + X^2 : (ZMod 9)[X]) ^ (3*(m+1)+2) =
      expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^(m+1)) * (1 + X + X^2)^2 +
      (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^(m+1)) * X^2 +
        expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^m) *
          (X + 9*X^3 + 14*X^4 + 14*X^6 + 9*X^7 + X^9)) * ((3*(m+1) : ℕ) : (ZMod 9)[X]) := by
  have h9 : (9 : (ZMod 9)[X]) = 0 := by exact CharP.cast_eq_zero _ 9
  have hq := q_mul_sq (ZMod 9)
  rw [pow_add, expand_nine, add_mul]
  congr 1
  rw [pow_succ (1 + X + X^2 : (ZMod 9)[X]) m, map_mul]
  push_cast
  generalize expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^m) = E at *
  generalize expand (ZMod 9) 3 (1 + X + X^2 : (ZMod 9)[X]) = G at *
  linear_combination (3*((m:(ZMod 9)[X])+1)*E) * hq + (((m:(ZMod 9)[X])+1)*E*(X^2 + 5*X^5 + X^8)) * h9

/-- The transition obtained by appending a ternary two. -/
lemma append_two (m : ℕ) :
    centralTrinomial (3*m+2) ≡ 3*(m+1)*centralTrinomial m [MOD 9] := by
  rcases m with _ | m
  · decide
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← central_coeff (ZMod 9) (3*(m+1)+2), expand_nine_two, coeff_add, coeff_mul_natCast, coeff_add,
    coeff_expand_mul_unique (by decide : 0<3), coeff_expand_mul_unique (by decide : 0<3),
    coeff_expand_mul_unique (by decide : 0<3), central_coeff (ZMod 9) (m+1)]
  · have h1 : ((1 + X + X^2 : (ZMod 9)[X])^2).coeff 2 = 3 := by
      rw [show (1 + X + X^2 : (ZMod 9)[X])^2 = 1 + 2*X + 3*X^2 + 2*X^3 + X^4 by ring]
      simp [coeff_one, coeff_X, coeff_X_pow]
    have h2 : (X + 9*X^3 + 14*X^4 + 14*X^6 + 9*X^7 + X^9 : (ZMod 9)[X]).coeff 2 = 0 := by
      simp [coeff_X, coeff_X_pow]
    rw [h1, h2]
    simp only [coeff_X_pow, if_true]
    push_cast
    ring
  · intro j hj hr
    have h3 : j ≠ 1 := by omega
    have h4 : j ≠ 3 := by omega
    have h5 : j ≠ 4 := by omega
    have h6 : j ≠ 6 := by omega
    have h7 : j ≠ 7 := by omega
    have h8 : j ≠ 9 := by omega
    simp [coeff_X, coeff_X_pow, h3.symm, h4, h5, h6, h7, h8]
  · intro j hj hr
    simp [coeff_X_pow, hj]
  · intro j hj hr
    have hdeg : ((1 + X + X^2 : (ZMod 9)[X])^2).natDegree ≤ 4 := by compute_degree
    exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

/-- An infinite family, for all exponents at once: `3` divides the coefficient exactly once. -/
theorem ternary_family (m b e : ℕ) (hm : 2 ∉ Nat.digits 3 m) (he : 1 < e) :
    centralTrinomial (3*m+2) ≠ b ^ e := by
  intro h
  have h1 := append_two m
  have h2 := ternary_residue m
  rw [if_neg hm] at h2
  have h3 : m % 3 ≠ 2 := by
    intro h4
    apply hm
    have h0 : m ≠ 0 := by rintro rfl; simp at h4
    rw [Nat.digits_eq_cons_digits_div (by decide) h0, h4]
    simp
  have h5 : ((m+1) * centralTrinomial m) % 3 ≠ 0 := by
    rw [Nat.mul_mod, h2]
    omega
  rw [mul_assoc] at h1
  unfold Nat.ModEq at h1
  have h6 : 3 ∣ centralTrinomial (3*m+2) := by omega
  have h7 : 3 ∣ b := by
    rw [h] at h6
    exact Nat.prime_three.dvd_of_dvd_pow h6
  have h8 : 9 ∣ centralTrinomial (3*m+2) := by
    rw [h]
    exact (pow_dvd_pow_of_dvd h7 2).trans (pow_dvd_pow b he)
  omega

theorem one_lt_central {n : ℕ} (hn : 1 < n) : 1 < centralTrinomial n := by
  have h : n.choose (2*1) * (2*1).choose 1 ≤ centralTrinomial n := by
    unfold centralTrinomial
    exact single_le_sum (f := fun k => n.choose (2*k) * (2*k).choose k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have h2 : 0 < n.choose (2*1) := Nat.choose_pos (by omega)
  have h3 : (2*1).choose 1 = 2 := by decide
  rw [h3] at h
  omega

theorem central_le (n : ℕ) : centralTrinomial n ≤ 3 ^ n := by
  have h := central_coeff ℕ n
  rw [Nat.cast_id] at h
  rw [← h]
  have he : ((1 + X + X^2 : ℕ[X])^n).eval 1 = 3 ^ n := by simp
  rw [← he, eval_eq_sum_range]
  by_cases hd : n ≤ ((1 + X + X^2 : ℕ[X])^n).natDegree
  · have hs := single_le_sum (f := fun i => ((1 + X + X^2 : ℕ[X])^n).coeff i * 1 ^ i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hd))
    simpa using hs
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hd)]
    exact Nat.zero_le _

theorem local_power {n b q : ℕ} (h : centralTrinomial n = b ^ q) :
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ q = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) := by
  intro p hp _
  refine ⟨(b : ZMod p), ?_⟩
  rw [← Nat.cast_pow, ← h]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (digit_product_mod hp)

theorem ternary_open {n b e : ℕ} (he : 1 < e) (h : centralTrinomial n = b ^ e) :
    (∀ m : ℕ, n = 3 * m + 2 → 2 ∈ Nat.digits 3 m) := by
  intro m hm
  by_contra hc
  subst hm
  exact ternary_family m b e hc he h

theorem small_squares : ∀ n ∈ Finset.Icc 2 13, ¬ IsSquare (centralTrinomial n) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_mo_491563_R1.H1 := by
  intro h1 h2 n b e hn he h
  obtain ⟨k, hk⟩ := Nat.minFac_dvd e
  have hq : (Nat.minFac e).Prime := Nat.minFac_prime (by omega)
  generalize Nat.minFac e = q at hk hq
  have hB : centralTrinomial n = (b ^ k) ^ q := by
    rw [h, hk, ← pow_mul, mul_comm]
  generalize b ^ k = B at hB
  rcases hq.two_le.eq_or_lt with h2q | h2q
  · subst h2q
    by_cases hs : n ≤ 13
    · exact small_squares n (Finset.mem_Icc.mpr ⟨hn, hs⟩) ⟨B, by rw [hB, sq]⟩
    · exact h1 n B (by omega) (ternary_open (by decide) hB) (local_power hB) hB
  · have hgt := one_lt_central hn
    have hB2 : 2 ≤ B := by
      by_contra hc
      have hb : B = 0 ∨ B = 1 := by omega
      rcases hb with rfl | rfl
      · rw [zero_pow hq.ne_zero] at hB
        omega
      · rw [one_pow] at hB
        omega
    have hbound : q < 2 * n := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      calc 2 ^ q ≤ B ^ q := Nat.pow_le_pow_left hB2 q
        _ = centralTrinomial n := hB.symm
        _ ≤ 3 ^ n := central_le n
        _ < 4 ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    exact h2 n B q hn hq h2q hbound (ternary_open hq.one_lt hB) (local_power hB) hB

end OMA.R_mo_491563_R1_H1_R1
