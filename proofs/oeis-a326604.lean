import OMAStatements.S_oeis_a326604
import Mathlib

-- Credit: @CydeWeys
-- Credit: @bobcy2015
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A326604
-- Source: https://oeis.org/A191107

/- The coefficient a(n) for every n ≥ 2 is congruent modulo 9 to
   3(D(n) + D(n−1)), where D detects ternary expansions without a digit 2. -/

namespace OMA.A326604Proof
open PowerSeries Finset
noncomputable section

private abbrev F := ZMod 3

private lemma sub_one {K : Type*} [CommRing K] {g : PowerSeries K} (hg : HasSubst g) :
    subst g (1 : PowerSeries K) = 1 := by rw [← coe_substAlgHom hg, map_one]

private lemma compose {K : Type*} [CommRing K] (A B : PowerSeries K) (n : ℕ) :
    coeff n (subst (X * A) B) =
      (∑ m ∈ range n, coeff m B * coeff (n - m) (A ^ m)) +
      coeff n B * constantCoeff A ^ n := by
  have hg : HasSubst (X * A) := .of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hg, finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rw [sum_range_succ]
    simp only [smul_eq_mul, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff, map_pow]
    congr 1
    exact sum_congr rfl fun m hm => by rw [if_pos (mem_range.mp hm).le]
  · intro m hm
    by_contra hn
    have h : ¬m ≤ n := by simpa [Nat.lt_succ_iff] using hn
    change coeff m B • coeff n ((X * A) ^ m) ≠ 0 at hm
    exact hm (by rw [mul_pow, coeff_X_pow_mul', if_neg h, smul_zero])

private def digit (n : ℕ) : ℤ :=
  if ∀ d ∈ Nat.digits 3 n, d ≤ 1 then 1 else 0

private def R : PowerSeries F := mk fun n => (digit n : F)

private lemma digit_step : R = (1 + X) * subst (X ^ 3) R := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_subst_X_pow (by decide : 3 ≠ 0)]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_subst_X_pow (by decide : 3 ≠ 0)]
    simp only [R, coeff_mk]
    by_cases h : 3 ∣ n + 1
    · simp [digit, h, show ¬ 3 ∣ n by omega, show (n + 1) % 3 = 0 by omega]
    by_cases g : 3 ∣ n
    · simp [digit, h, g, show (n + 1) % 3 = 1 by omega, show (n + 1) / 3 = n / 3 by omega]
    simp [digit, h, g, show (n + 1) % 3 = 2 by omega]

private lemma three : (3 : PowerSeries F) = 0 := by
  rw [← map_ofNat C 3, show (3 : F) = 0 by rfl, map_zero]

private lemma fixed {S : PowerSeries F} (h : subst (X ^ 3) S = S)
    (h0 : coeff 0 S = 1) : S = 1 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, h0]
    rw [← h, coeff_subst_X_pow (by decide : 3 ≠ 0), ih (n / 3) (by omega), coeff_one,
      coeff_one, if_neg hn]
    split_ifs <;> simp
    omega

private lemma identify (B : PowerSeries F) (hB : subst (X + X ^ 2 : PowerSeries F) B = X ^ 2) :
    B = (1 + X) * R + X - 1 := by
  let g : PowerSeries F := X + X ^ 2
  have hg : HasSubst g := .of_constantCoeff_zero' (by simp [g])
  have ht : HasSubst (X ^ 3 : PowerSeries F) := .X_pow (by decide)
  have hcom : subst g (X ^ 3 : PowerSeries F) = subst (X ^ 3) g := by
    rw [subst_pow hg, subst_X hg]
    simp only [g, subst_add ht, subst_pow ht, subst_X ht]
    linear_combination (X ^ 4 + X ^ 5) * three
  have hprod : (1 - X : PowerSeries F) * (1 + g) = 1 - X ^ 3 := by unfold g; ring
  have hR : (1 - X) * subst g R = 1 := by
    apply fixed
    · rw [subst_mul ht, subst_sub ht, sub_one ht, subst_X ht,
        subst_comp_subst_apply hg ht, ← hcom, ← subst_comp_subst_apply ht hg, ← hprod, mul_assoc]
      congr 1
      conv_rhs => rhs; rw [digit_step]
      rw [subst_mul hg, subst_add hg, sub_one hg, subst_X hg]
    · have hgx : g = X * (1 + X) := by unfold g; ring
      rw [sub_mul, one_mul, map_sub, hgx, compose]
      simp [R, digit, coeff_zero_eq_constantCoeff]
  have he : subst g B = subst g ((1 + X) * R + X - 1) := by
    rw [subst_sub hg, subst_add hg, subst_mul hg, subst_add hg, sub_one hg, subst_X hg]
    change subst g B = X ^ 2 at hB
    have hg' : 1 + g = (1 - X) ^ 2 := by unfold g; linear_combination X * three
    rw [hB, hg', sq (1 - X), mul_assoc, hR]
    unfold g
    ring
  have hu : IsUnit (coeff 1 g) := by simp [g, coeff_X_pow]
  have hi := HasSubst.substInvOfIsUnit g hu
  have e := congrArg (subst (g.substInvOfIsUnit hu)) he
  simpa only [subst_comp_subst_apply hg hi, subst_substInvOfIsUnit_right _ (by simp [g]) hu,
    X_subst] using e

private lemma integral {A B : PowerSeries ℚ}
    (h : A = 1 + X + 3 * B) (h0 : constantCoeff A = 1)
    (e : 3 * B - 3 * (X * B) - X ^ 2 = 2 * subst (X * A) B) :
    ∀ n : ℕ, coeff n B ∈ (Int.castRingHom ℚ).range := by
  let S := (Int.castRingHom ℚ).range
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ha (d : ℕ) (hd : d < n) : coeff d A ∈ S := by
      rw [h, map_add, map_add, coeff_one, coeff_X, ← map_ofNat C 3, coeff_C_mul]
      split_ifs <;> exact S.add_mem (S.add_mem (by simp) (by simp)) (S.mul_mem (by norm_num) (ih d hd))
    have hp (m d : ℕ) (hd : d < n) : coeff d (A ^ m) ∈ S := by
      induction m generalizing d with
      | zero => rw [pow_zero, coeff_one]; split <;> simp
      | succ m hm =>
        rw [pow_succ, coeff_mul]
        refine S.sum_mem fun p hp => ?_
        have : p.1 + p.2 = d := HasAntidiagonal.mem_antidiagonal.mp hp
        exact S.mul_mem (hm _ (by omega)) (ha _ (by omega))
    have hs : (∑ m ∈ range n, coeff m B * coeff (n - m) (A ^ m)) ∈ S := by
      refine S.sum_mem fun m hm => S.mul_mem (ih m (mem_range.mp hm)) ?_
      by_cases h0m : m = 0
      · simp [h0m, coeff_one]; split <;> simp
      exact hp m _ (by have := mem_range.mp hm; omega)
    have hx : coeff n (X * B) ∈ S := by
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff]
      | succ n => rw [coeff_succ_X_mul]; exact ih _ (by omega)
    have hx2 : coeff n (X ^ 2 : PowerSeries ℚ) ∈ S := by rw [coeff_X_pow]; split <;> simp
    have hh := congrArg (coeff n) e
    rw [map_sub, map_sub, ← map_ofNat C 3, coeff_C_mul, coeff_C_mul,
      ← map_ofNat C 2, coeff_C_mul, compose, h0, one_pow, mul_one] at hh
    convert S.add_mem (S.add_mem (S.mul_mem (show (3 : ℚ) ∈ S by norm_num) hx) hx2)
      (S.mul_mem (show (2 : ℚ) ∈ S by norm_num) hs) using 1
    linarith

private lemma lift {A : PowerSeries ℚ} (hA : (3 - X) * A = 1 + 2 * subst (X * A) A) :
    ∃ B : PowerSeries ℤ, A = 1 + X + 3 * B.map (Int.castRingHom ℚ) ∧
      3 * B - 3 * (X * B) - X ^ 2 =
      2 * subst (X * (1 + X + 3 * B)) B := by
  have h0 : constantCoeff A = 1 := by
    have e := congrArg (coeff 0) hA
    rw [sub_mul, map_sub, map_add, ← map_ofNat C 3, coeff_C_mul, ← map_ofNat C 2,
      coeff_C_mul, compose] at e
    simp [coeff_zero_eq_constantCoeff] at e
    linarith
  let T : PowerSeries ℚ := C (1/3) * (A - (1 + X))
  have ht : A = 1 + X + 3 * T := by
    unfold T
    rw [← map_ofNat C 3, ← mul_assoc, ← map_mul]
    norm_num
  have he : 3 * T - 3 * (X * T) - X ^ 2 = 2 * subst (X * A) T := by
    have ha : HasSubst (X * A) := .of_constantCoeff_zero' (by simp)
    have hsub : subst (X * A) A = 1 + X * A + 3 * subst (X * A) T := by
      rw [← coe_substAlgHom ha]
      conv_lhs => rhs; rw [ht]
      rw [map_add, map_add, map_one, substAlgHom_X, map_mul, map_ofNat, coe_substAlgHom]
    rw [hsub] at hA
    have h3 : (3 : PowerSeries ℚ) ≠ 0 := by
      intro hy
      rw [← map_ofNat C 3] at hy
      have hh := congrArg constantCoeff hy
      norm_num at hh
    apply mul_left_cancel₀ h3
    linear_combination hA - (3 - 3 * X) * ht
  let i := Int.castRingHom ℚ
  have hint : ∀ n, ∃ z : ℤ, i z = coeff n T := integral ht h0 he
  choose b hb using hint
  let B := mk b
  have hB : map i B = T := ext fun n => by rw [coeff_map, coeff_mk, hb]
  refine ⟨B, by rw [hB]; exact ht, ?_⟩
  apply PowerSeries.map_injective i (Int.cast_injective (α := ℚ))
  have hg : HasSubst (X * (1 + X + 3 * B)) := .of_constantCoeff_zero' (by simp)
  have herr : map i (subst (X * (1 + X + 3 * B)) B) =
      subst (map i (X * (1 + X + 3 * B))) (map i B) := map_subst hg _
  rw [map_mul (map i) 2, herr]
  simpa only [map_mul, map_add, map_sub, map_pow, map_X, map_ofNat, map_one, hB, ← ht] using he

private lemma all_indices {A : PowerSeries ℚ}
    (hA : (3 - X) * A = 1 + 2 * subst (X * A) A) (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, coeff (n+1) A = 9 * z + 3 * ((digit (n+1) : ℚ) + digit n) := by
  obtain ⟨B, h, e⟩ := lift hA
  let p := Int.castRingHom F
  have hb : subst (X + X ^ 2 : PowerSeries F) (map p B) = X ^ 2 := by
    have hg : HasSubst (X * (1 + X + 3 * B)) := .of_constantCoeff_zero' (by simp)
    have herr : map p (subst (X * (1 + X + 3 * B)) B) =
        subst (map p (X * (1 + X + 3 * B))) (map p B) := map_subst hg _
    have he := congrArg (map p) e
    have h2 : (2 : PowerSeries F) = -1 := by
      rw [← map_ofNat C 2, show (2 : F) = -1 by rfl, map_neg, map_one]
    simp only [map_mul, map_sub, map_pow, map_add, map_X, map_ofNat, map_one, herr,
      three, h2, zero_mul, add_zero, sub_zero, zero_sub, neg_one_mul,
      show (X : PowerSeries F) * (1 + X) = X + X ^ 2 by ring] at he
    exact (neg_inj.mp he).symm
  have eq : (↑(digit (n+1) + digit n) : F) = ↑(coeff (n+1) B) := by
    have hh := congrArg (coeff (n+1)) (identify _ hb)
    rw [coeff_map, map_sub, map_add, add_mul, one_mul, map_add, coeff_succ_X_mul,
      coeff_X, coeff_one, if_neg (by omega), if_neg (by omega), add_zero, sub_zero] at hh
    simpa [R, p] using hh.symm
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp eq
  have hc : coeff (n+1) B = digit (n+1) + digit n + 3 * z := by omega
  refine ⟨z, ?_⟩
  rw [h, map_add, map_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega),
    ← map_ofNat C 3, coeff_C_mul, coeff_map, hc]
  simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

end
end OMA.A326604Proof

open OMA.A326604Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a326604.main := by
  rintro A h _ ⟨y, rfl, hy⟩ hk
  obtain ⟨z, hz⟩ := all_indices h (3 * y) (by omega)
  have h0 : digit (3 * y) = 1 := by
    simp [digit, Nat.digits_def' (by decide : 1 < 3) (show 0 < 3 * y by omega)]
    exact hy
  have h1 : digit (3 * y + 1) = 1 := by
    simp [digit, show (3 * y + 1) / 3 = y by omega]
    exact hy
  refine ⟨z, ?_⟩
  rw [hz, h0, h1]
  norm_num
