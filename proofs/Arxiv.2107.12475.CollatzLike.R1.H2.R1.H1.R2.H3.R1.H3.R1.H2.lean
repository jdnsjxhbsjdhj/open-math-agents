import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1
import Mathlib

-- Source: helper pattern (hasTwo, powMod, basePow) adapted from @bigdegenenergy in
-- proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H2.lean

namespace CollatzLikeH2Proof

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1 (valDigit2_15 valDigit8_10 valDigit8_15)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1 (valDigit2_10 valDigit2_20 valDigit8_20)

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private lemma hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private def powMod (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powMod m b fuel (n / 2)
    ((t * t) % m * (if n % 2 = 0 then 1 else b % m)) % m

private lemma powMod_eq (m b fuel n : ℕ) (h : n < 2 ^ fuel) :
    powMod m b fuel n = b ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else b % m) ≡ b ^ (n % 2) [MOD m] := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh
      · simp [hh, Nat.ModEq.refl]
      · simp [hh, Nat.mod_modEq]
    have hsq : ((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m ≡
        b ^ (n / 2) * b ^ (n / 2) [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    have hmul : (((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m *
        (if n % 2 = 0 then 1 else b % m)) ≡
        b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) [MOD m] :=
      hsq.mul hbit
    have hexp : b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) = b ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hexp] at hmul
    exact hmul

private def basePow (m : ℕ) : ℕ → ℕ
  | 0 => 4 % m
  | v + 1 => let t := basePow m v; ((t * t) % m * t) % m

private lemma basePow_eq (m v : ℕ) : basePow m v = 4 ^ (3 ^ v) % m := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [basePow, ih]
    have hpow : 4 ^ (3 ^ (v + 1)) = 4 ^ (3 ^ v) * 4 ^ (3 ^ v) * 4 ^ (3 ^ v) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
    rw [hpow]
    have h1 : ((4 ^ (3 ^ v) % m) * (4 ^ (3 ^ v) % m)) % m ≡
        4 ^ (3 ^ v) * 4 ^ (3 ^ v) [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    exact h1.mul (Nat.mod_modEq _ _)

private def checkDirect (s k v w : ℕ) : Bool :=
  let m := 3 ^ k
  let b := basePow m v
  let p := powMod m b 13 w
  hasTwo k ((2 ^ s * p) % m)

private lemma directSound (s k v w : ℕ) (hw : w < 2 ^ 13)
    (h : checkDirect s k v w = true) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  unfold checkDirect at h
  obtain ⟨i, hi, hd⟩ := hasTwoSound k _ h
  have hmod : (2 ^ s * powMod (3 ^ k) (basePow (3 ^ k) v) 13 w) % 3 ^ k =
      2 ^ (s + 2 * (3 ^ v * w)) % 3 ^ k := by
    rw [powMod_eq _ _ 13 w hw, basePow_eq]
    have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
      rw [pow_add, ← pow_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl, pow_mul]
    rw [hpow]
    have h1 : (4 ^ (3 ^ v) % 3 ^ k) ^ w % 3 ^ k = (4 ^ (3 ^ v)) ^ w % 3 ^ k := by
      rw [← Nat.pow_mod]
    rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod] at hd
  exact digitTwo (by rw [digitModPow _ k i hi]; exact hd)

private def checkRange10 (c : ℕ) (ex : List ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    let w := start + len
    (w % 3 == 0 || ex.contains w || hasTwo 10 ((c * w) % 3 ^ 10)) && checkRange10 c ex start len

private lemma checkRange10_spec (c : ℕ) (ex : List ℕ) (start len : ℕ)
    (h : checkRange10 c ex start len = true) :
    ∀ w, start ≤ w → w < start + len → w % 3 ≠ 0 →
      w ∈ ex ∨ hasTwo 10 ((c * w) % 3 ^ 10) = true := by
  induction len with
  | zero => intro w h1 h2; omega
  | succ len ih =>
    unfold checkRange10 at h
    rw [Bool.and_eq_true] at h
    intro w h1 h2 h3
    by_cases heq : w = start + len
    · subst heq
      have hcur := h.1
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hcur
      rcases hcur with (hmod | hmem) | htwo
      · exact absurd hmod h3
      · exact Or.inl hmem
      · exact Or.inr htwo
    · exact ih h.2 w h1 (by omega) h3

private def ex2 : List ℕ := [1084, 1138, 1210, 1381, 1423, 1480, 1858, 1894, 1909, 2080, 2110, 2215, 2287, 2425, 2458, 2515, 2539, 2557, 2809, 2971, 3028, 3073, 3181, 3187, 3271, 3502, 3829, 4258, 4315, 4483, 4486, 4612, 4726]
private def ex2_15 : List ℕ := [1138]
private def ex8 : List ℕ := [1045, 1099, 1453, 1495, 1504, 1615, 1765, 1768, 1900, 2092, 2314, 2476, 2614, 2695, 2848, 3073, 3142, 3181, 3469, 3556, 3577, 3628, 3802, 3955, 4036, 4042, 4285, 4438, 4558, 4663, 4744, 4882, 4897]
private def ex8_15 : List ℕ := [1453, 1768, 3802]

private lemma range2_0 : checkRange10 50770 ex2 1001 1000 = true := by decide +kernel
private lemma range2_1 : checkRange10 50770 ex2 2001 1000 = true := by decide +kernel
private lemma range2_2 : checkRange10 50770 ex2 3001 1000 = true := by decide +kernel
private lemma range2_3 : checkRange10 50770 ex2 4001 1000 = true := by decide +kernel

private lemma range8_0 : checkRange10 1585 ex8 1001 1000 = true := by decide +kernel
private lemma range8_1 : checkRange10 1585 ex8 2001 1000 = true := by decide +kernel
private lemma range8_2 : checkRange10 1585 ex8 3001 1000 = true := by decide +kernel
private lemma range8_3 : checkRange10 1585 ex8 4001 1000 = true := by decide +kernel

private lemma ex2_high15 :
    ex2.all (fun w => ex2_15.contains w || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by
  decide +kernel

private lemma ex2_high20 :
    ex2_15.all (fun w => hasTwo 20 ((941409928 * w) % 3 ^ 20)) = true := by
  decide +kernel

private lemma ex8_high15 :
    ex8.all (fun w => ex8_15.contains w || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by
  decide +kernel

private lemma ex8_high20 :
    ex8_15.all (fun w => hasTwo 20 ((974900575 * w) % 3 ^ 20)) = true := by
  decide +kernel

private lemma ex2_low9_13 :
    ([9, 10, 11, 12, 13] : List ℕ).all (fun v => ex2.all (fun w => checkDirect 2 39 v w)) = true := by
  decide +kernel

private lemma ex2_low14_18 :
    ([14, 15, 16, 17, 18] : List ℕ).all (fun v => ex2_15.all (fun w => checkDirect 2 39 v w)) = true := by
  decide +kernel

private lemma ex8_low9_13 :
    ([9, 10, 11, 12, 13] : List ℕ).all (fun v => ex8.all (fun w => checkDirect 8 39 v w)) = true := by
  decide +kernel

private lemma ex8_low14_18 :
    ([14, 15, 16, 17, 18] : List ℕ).all (fun v => ex8_15.all (fun w => checkDirect 8 39 v w)) = true := by
  decide +kernel

private lemma solve2 (v w : ℕ) (hv : 9 ≤ v) (hlo : 1000 < w) (hhi : w ≤ 5000) (h3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have h10 : w ∈ ex2 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true := by
    by_cases h1 : w ≤ 2000
    · exact checkRange10_spec 50770 ex2 1001 1000 range2_0 w (by omega) (by omega) h3
    · by_cases h2 : w ≤ 3000
      · exact checkRange10_spec 50770 ex2 2001 1000 range2_1 w (by omega) (by omega) h3
      · by_cases h4 : w ≤ 4000
        · exact checkRange10_spec 50770 ex2 3001 1000 range2_2 w (by omega) (by omega) h3
        · exact checkRange10_spec 50770 ex2 4001 1000 range2_3 w (by omega) (by omega) h3
  rcases h10 with hmem | htwo
  · by_cases hv13 : v ≤ 13
    · have hvmem : v ∈ ([9, 10, 11, 12, 13] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hok := List.all_eq_true.mp (List.all_eq_true.mp ex2_low9_13 v hvmem) w hmem
      exact directSound 2 39 v w (by omega) hok
    · have h15 := List.all_eq_true.mp ex2_high15 w hmem
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h15
      rcases h15 with hmem15 | htwo15
      · by_cases hv18 : v ≤ 18
        · have hvmem : v ∈ ([14, 15, 16, 17, 18] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have hok := List.all_eq_true.mp (List.all_eq_true.mp ex2_low14_18 v hvmem) w hmem15
          exact directSound 2 39 v w (by omega) hok
        · have htwo20 := List.all_eq_true.mp ex2_high20 w hmem15
          obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ htwo20
          exact valDigit2_20 v w i (by omega) hi hd
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ htwo15
        exact valDigit2_15 v w i (by omega) hi hd
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ htwo
    exact valDigit2_10 v w i hv hi hd

private lemma solve8 (v w : ℕ) (hv : 9 ≤ v) (hlo : 1000 < w) (hhi : w ≤ 5000) (h3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have h10 : w ∈ ex8 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true := by
    by_cases h1 : w ≤ 2000
    · exact checkRange10_spec 1585 ex8 1001 1000 range8_0 w (by omega) (by omega) h3
    · by_cases h2 : w ≤ 3000
      · exact checkRange10_spec 1585 ex8 2001 1000 range8_1 w (by omega) (by omega) h3
      · by_cases h4 : w ≤ 4000
        · exact checkRange10_spec 1585 ex8 3001 1000 range8_2 w (by omega) (by omega) h3
        · exact checkRange10_spec 1585 ex8 4001 1000 range8_3 w (by omega) (by omega) h3
  rcases h10 with hmem | htwo
  · by_cases hv13 : v ≤ 13
    · have hvmem : v ∈ ([9, 10, 11, 12, 13] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hok := List.all_eq_true.mp (List.all_eq_true.mp ex8_low9_13 v hvmem) w hmem
      exact directSound 8 39 v w (by omega) hok
    · have h15 := List.all_eq_true.mp ex8_high15 w hmem
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h15
      rcases h15 with hmem15 | htwo15
      · by_cases hv18 : v ≤ 18
        · have hvmem : v ∈ ([14, 15, 16, 17, 18] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have hok := List.all_eq_true.mp (List.all_eq_true.mp ex8_low14_18 v hvmem) w hmem15
          exact directSound 8 39 v w (by omega) hok
        · have htwo20 := List.all_eq_true.mp ex8_high20 w hmem15
          obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ htwo20
          exact valDigit8_20 v w i (by omega) hi hd
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ htwo15
        exact valDigit8_15 v w i (by omega) hi hd
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ htwo
    exact valDigit8_10 v w i hv hi hd

end CollatzLikeH2Proof

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1.H2 := by
  intro v w hv hlo hhi h3
  exact ⟨CollatzLikeH2Proof.solve2 v w hv hlo hhi h3, CollatzLikeH2Proof.solve8 v w hv hlo hhi h3⟩
