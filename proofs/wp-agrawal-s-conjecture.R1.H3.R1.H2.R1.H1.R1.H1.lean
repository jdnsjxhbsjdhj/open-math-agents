import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H1_R1

namespace AgrawalR1H2Proof

open Polynomial

private def sumMod5 {R : Type*} [CommRing R] (P : Polynomial R) (r : Fin 5) : R :=
  P.sum (fun k a => if k % 5 = r.val then a else 0)

private lemma sumMod5_add {R : Type*} [CommRing R] (P Q : Polynomial R) (r : Fin 5) :
    sumMod5 (P + Q) r = sumMod5 P r + sumMod5 Q r := by
  unfold sumMod5
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

private lemma sumMod5_sub {R : Type*} [CommRing R] (P Q : Polynomial R) (r : Fin 5) :
    sumMod5 (P - Q) r = sumMod5 P r - sumMod5 Q r := by
  have h : sumMod5 (P - Q) r + sumMod5 Q r = sumMod5 P r := by
    rw [← sumMod5_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

private lemma sumMod5_monomial {R : Type*} [CommRing R] (k : ℕ) (a : R) (r : Fin 5) :
    sumMod5 (monomial k a) r = if k % 5 = r.val then a else 0 := by
  unfold sumMod5
  apply Polynomial.sum_monomial_index
  simp

private lemma sumMod5_X_pow_five_sub_one_mul {R : Type*} [CommRing R]
    (Q : Polynomial R) (r : Fin 5) :
    sumMod5 ((X ^ 5 - 1) * Q) r = 0 := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [mul_add, sumMod5_add, ih₁, ih₂, add_zero]
  | monomial k a =>
    have hmul : (X ^ 5 - 1) * monomial k a = monomial (k + 5) a - monomial k a := by
      rw [sub_mul, one_mul, X_pow_mul_monomial, add_comm]
    rw [hmul, sumMod5_sub, sumMod5_monomial, sumMod5_monomial]
    have hmod : (k + 5) % 5 = k % 5 := by omega
    rw [hmod, sub_self]

private lemma sumMod5_mul_X_sub_one {R : Type*} [CommRing R]
    (P : Polynomial R) (r : Fin 5) :
    sumMod5 (P * (X - 1)) r = sumMod5 P ⟨(r.val + 4) % 5, by omega⟩ - sumMod5 P r := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, sumMod5_add, ih₁, ih₂, sumMod5_add, sumMod5_add]
    ring
  | monomial k a =>
    have hmul : monomial k a * (X - 1) = monomial (k + 1) a - monomial k a := by
      rw [mul_sub, mul_one, monomial_mul_X]
    rw [hmul, sumMod5_sub, sumMod5_monomial, sumMod5_monomial, sumMod5_monomial]
    have hiff : (k + 1) % 5 = r.val ↔ k % 5 = (r.val + 4) % 5 := by omega
    simp only [hiff]

private def step5 (m : ℕ) (v : List ℕ) : List ℕ :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let a4 := v.getD 4 0
  [(a4 + m - a0) % m, (a0 + m - a1) % m, (a1 + m - a2) % m,
   (a2 + m - a3) % m, (a3 + m - a4) % m]

private def powXSubOne5 (m : ℕ) : ℕ → List ℕ
  | 0 => [1 % m, 0, 0, 0, 0]
  | n + 1 => step5 m (powXSubOne5 m n)

private lemma powXSubOne5_lt (m n : ℕ) (hm : 0 < m) :
    ∀ i < 5, (powXSubOne5 m n).getD i 0 < m := by
  induction n with
  | zero =>
    intro i hi
    dsimp only [powXSubOne5]
    interval_cases i
    · exact Nat.mod_lt 1 hm
    · exact hm
    · exact hm
    · exact hm
    · exact hm
  | succ n _ =>
    intro i hi
    change (step5 m (powXSubOne5 m n)).getD i 0 < m
    unfold step5
    interval_cases i <;> exact Nat.mod_lt _ hm

private lemma cast_sub_mod (m a b : ℕ) (hb : b < m) :
    (((a + m - b) % m : ℕ) : ZMod m) = (a : ZMod m) - (b : ZMod m) := by
  have h1 : (((a + m - b) % m : ℕ) : ZMod m) = ((a + m - b : ℕ) : ZMod m) :=
    ZMod.natCast_mod (a + m - b) m
  rw [h1]
  have hle : b ≤ a + m := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma sumMod5_pow_eq (m n : ℕ) (hm : 0 < m) (r : Fin 5) :
    sumMod5 (((X : Polynomial (ZMod m)) - 1) ^ n) r =
      (((powXSubOne5 m n).getD r.val 0 : ℕ) : ZMod m) := by
  induction n generalizing r with
  | zero =>
    have h1 : ((X : Polynomial (ZMod m)) - 1) ^ 0 = monomial 0 1 := by
      rw [pow_zero, monomial_zero_left, map_one]
    rw [h1, sumMod5_monomial]
    fin_cases r <;> simp [powXSubOne5, ZMod.natCast_mod]
  | succ n ih =>
    rw [pow_succ, sumMod5_mul_X_sub_one, ih, ih]
    have hlt := powXSubOne5_lt m n hm
    change _ = (((step5 m (powXSubOne5 m n)).getD r.val 0 : ℕ) : ZMod m)
    unfold step5
    fin_cases r
    · exact (cast_sub_mod m _ _ (hlt 0 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 1 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 2 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 3 (by omega))).symm
    · exact (cast_sub_mod m _ _ (hlt 4 (by omega))).symm

private def rhsCoeff (m p r : ℕ) : ℕ :=
  if r = 0 then m - 1 else if r = p % 5 then 1 else 0

private lemma rhsCoeff_lt (m p r : ℕ) (hm : 1 < m) : rhsCoeff m p r < m := by
  unfold rhsCoeff
  split_ifs <;> omega

private lemma sumMod5_X_pow_sub_one_eq (m p : ℕ) (hm : 1 < m) (hp5 : p % 5 ≠ 0) (r : Fin 5) :
    sumMod5 ((X : Polynomial (ZMod m)) ^ p - 1) r = ((rhsCoeff m p r.val : ℕ) : ZMod m) := by
  have hX : (X : Polynomial (ZMod m)) ^ p = monomial p 1 := Polynomial.X_pow_eq_monomial p
  have h1 : (1 : Polynomial (ZMod m)) = monomial 0 1 := by
    rw [monomial_zero_left, map_one]
  rw [sumMod5_sub, hX, h1, sumMod5_monomial, sumMod5_monomial]
  unfold rhsCoeff
  by_cases hr0 : r.val = 0
  · simp only [hr0, hp5, Nat.zero_mod, ↓reduceIte, zero_sub]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  · have h0ne : (0 : ℕ) % 5 ≠ r.val := by omega
    simp only [hr0, h0ne, ↓reduceIte, sub_zero]
    by_cases hrp : r.val = p % 5
    · simp only [hrp, ↓reduceIte, Nat.cast_one]
    · have hpne : p % 5 ≠ r.val := fun h => hrp h.symm
      simp only [hrp, hpne, ↓reduceIte, Nat.cast_zero]

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2 ∨ n < d * d ∨ n % d ≠ 0))

private lemma isPrimeSmall_of_prime {p : ℕ} (hp : p.Prime) : isPrimeSmall p = true := by
  unfold isPrimeSmall
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro d hd
  rw [List.mem_range] at hd
  rw [decide_eq_true_eq]
  by_contra h
  have hd2 : 2 ≤ d := by omega
  have hsq : d * d ≤ p := by omega
  have hmod : p % d = 0 := by omega
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private def checkOne (p : ℕ) : Bool :=
  if !isPrimeSmall p || p == 5 then true
  else
    let m := p * p
    let v := powXSubOne5 m p
    (List.range 5).any (fun r => decide (v.getD r 0 ≠ rhsCoeff m p r))

private lemma all_ok : (List.range 301).all checkOne = true := by
  decide +kernel

theorem main : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro p hp300 hp hp5 heq
  have hm_gt1 : 1 < p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hm_pos : 0 < p ^ 2 := by omega
  have hpmod5 : p % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have hmem : (X - 1) ^ p - (X ^ p - 1) ∈
      Ideal.span ({(X : Polynomial (ZMod (p ^ 2))) ^ 5 - 1} : Set _) :=
    Ideal.Quotient.eq.mp heq
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp hmem
  have hchk := List.all_eq_true.mp all_ok p (List.mem_range.mpr (by omega))
  unfold checkOne at hchk
  rw [isPrimeSmall_of_prime hp] at hchk
  have hne5 : (p == 5) = false := beq_false_of_ne hp5
  rw [hne5] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    List.any_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  obtain ⟨r, hr5, hne⟩ := hchk
  have hsq_eq : p * p = p ^ 2 := (sq p).symm
  rw [hsq_eq] at hne
  let rf : Fin 5 := ⟨r, hr5⟩
  have h0 : sumMod5 (((X : Polynomial (ZMod (p ^ 2))) - 1) ^ p - (X ^ p - 1)) rf = 0 := by
    rw [hQ]
    exact sumMod5_X_pow_five_sub_one_mul Q rf
  rw [sumMod5_sub] at h0
  have hsum : sumMod5 (((X : Polynomial (ZMod (p ^ 2))) - 1) ^ p) rf =
      sumMod5 ((X : Polynomial (ZMod (p ^ 2))) ^ p - 1) rf := sub_eq_zero.mp h0
  rw [sumMod5_pow_eq (p ^ 2) p hm_pos rf,
      sumMod5_X_pow_sub_one_eq (p ^ 2) p hm_gt1 hpmod5 rf] at hsum
  have hval := congrArg ZMod.val hsum
  have : NeZero (p ^ 2) := ⟨by omega⟩
  rw [ZMod.val_natCast_of_lt (powXSubOne5_lt (p ^ 2) p hm_pos r hr5),
      ZMod.val_natCast_of_lt (rhsCoeff_lt (p ^ 2) p r hm_gt1)] at hval
  exact hne hval

end AgrawalR1H2Proof

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H1_R1.H1 :=
  AgrawalR1H2Proof.main
