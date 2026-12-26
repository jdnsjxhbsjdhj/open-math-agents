import OMAStatements.S_oeis_a092559

-- Reduction oeis-a092559.R2 of A092559: Numbers k such that 2^k + 1 is a semiprime.
-- Credit: @billylubanski
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a092559_R2

open OMA.S_oeis_a092559

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/027a483f46d5e059f02e8fb9ab9b10024e0fbd25/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H2.R2.H1.lean#L104-L106 (via LTS Wiki)
theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

lemma factor_at {k p : ℕ} (c m : ℕ) (hk : k = c*m) (hp : p = 2^c+1)
    (hm : Odd m) : p ∣ 2^k + 1 := by
  rw [hk,hp]
  exact odd_mult hm

lemma semiprime_of_factor {N p : ℕ} (hp : p.Prime) (hd : p ∣ N) :
    Nat.IsSemiprime N ↔ (N / p).Prime := by
  obtain ⟨q,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hp.pos]
  constructor
  · intro h
    apply ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
    have hq : q ≠ 0 := fun e => h.1 (by rw [e, mul_zero])
    have he := h.2
    rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq,
        ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp] at he
    omega
  · exact hp.mul_isAlmostPrime_two

lemma three_dvd {k : ℕ} (ho : Odd k) : 3 ∣ 2^k + 1 := by
  simpa using odd_mult (c := 1) ho

lemma even_residue {k : ℕ} (he : Even k) : (2 ^ k + 1) % 3 = 2 := by
  obtain ⟨m,rfl⟩ := he
  rw [← two_mul, pow_mul]
  have h : (2 ^ 2 : ℕ) ≡ 1 [MOD 3] := by decide
  have e : (2 ^ 2 : ℕ) ^ m + 1 ≡ 1 ^ m + 1 [MOD 3] := (h.pow m).add_right 1
  simpa [Nat.ModEq] using e

lemma odd_term {k : ℕ} (ho : Odd k) :
    IsTerm k ↔ ((2^k + 1) / 3).Prime :=
  semiprime_of_factor Nat.prime_three (three_dvd ho)

lemma odd_index_prime {k : ℕ} (ho : Odd k) (ht : IsTerm k) : k.Prime := by
  have hp := (odd_term ho).mp ht
  refine Nat.prime_def_lt'.mpr ⟨?_, ?_⟩
  · by_contra! h
    interval_cases k <;> norm_num at hp
  · intro d hd hlt hdiv
    obtain ⟨m,rfl⟩ := hdiv
    obtain ⟨hdodd, hmodd⟩ := Nat.odd_mul.mp ho
    have d3 := three_dvd hdodd
    have h3 := three_dvd ho
    have hq : ((2 ^ d + 1) / 3) ∣ ((2 ^ (d*m) + 1) / 3) := by
      apply (Nat.dvd_div_iff_mul_dvd h3).mpr
      rw [Nat.mul_div_cancel' d3]
      exact odd_mult hmodd
    have hgt : 2 ^ 2 ≤ (2 : ℕ) ^ d := Nat.pow_le_pow_right (by decide) hd
    have hlt' : 2 ^ d < (2 : ℕ) ^ (d*m) := Nat.pow_lt_pow_right (by decide) hlt
    have e1 := Nat.mul_div_cancel' d3
    have e2 := Nat.mul_div_cancel' h3
    rcases (Nat.dvd_prime hp).mp hq with h | h <;> omega

lemma jacob_pair (n : ℕ) :
    3 * jacobsthal (2*n) + 1 = 2^(2*n) ∧
    3 * jacobsthal (2*n+1) = 2^(2*n+1) + 1 := by
  induction n with
  | zero => norm_num [jacobsthal]
  | succ n ih =>
    rw [Nat.mul_succ, show 2*n+2+1 = (2*n+1)+2 by omega]
    have step (j : ℕ) : jacobsthal (j+2) = jacobsthal (j+1) + 2*jacobsthal j := by
      rw [jacobsthal]
    rw [step (2*n+1), step (2*n)]
    simp only [pow_succ] at ih ⊢
    constructor <;> omega

lemma square_case {k p : ℕ} (hp : p.Prime) (he : 2^k + 1 = p^2) :
    p = 3 ∧ k = 3 := by
  have ho : Odd k := by
    rcases Nat.even_or_odd k with h | h
    · have hm := even_residue h
      rw [he, Nat.pow_mod] at hm
      have hl := Nat.mod_lt p (by decide : 0 < 3)
      generalize p % 3 = r at hm hl
      interval_cases r <;> norm_num at hm
    · exact h
  have hd : 3 ∣ p ^ 2 := he ▸ three_dvd ho
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow hd)
  subst p
  refine ⟨rfl, ?_⟩
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  change 2 ^ k = (2:ℕ) ^ 3
  omega

lemma distinct_iff {k : ℕ} (hk : k ≠ 3) : IsTerm k ↔ IsA073936 k := by
  constructor
  · intro ht
    have h1 : 2^k + 1 ≠ 1 := by
      have : 0 < (2:ℕ)^k := by positivity
      omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hq := (semiprime_of_factor hp hd).mp ht
    refine ⟨p,_,hp,hq,?_,(Nat.mul_div_cancel' hd).symm⟩
    intro e
    have h := Nat.mul_div_cancel' hd
    rw [← e, ← pow_two] at h
    exact hk (square_case hp h.symm).2
  · rintro ⟨p,q,hp,hq,_,he⟩
    unfold IsTerm
    rw [he]
    exact hp.mul_isAlmostPrime_two hq

lemma term3 : IsTerm 3 := by
  unfold IsTerm
  rw [show 2^3 + (1:ℕ) = 3 * 3 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term5 : IsTerm 5 := by
  unfold IsTerm
  rw [show 2^5 + (1:ℕ) = 3 * 11 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term6 : IsTerm 6 := by
  unfold IsTerm
  rw [show 2^6 + (1:ℕ) = 5 * 13 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term7 : IsTerm 7 := by
  unfold IsTerm
  rw [show 2^7 + (1:ℕ) = 3 * 43 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term11 : IsTerm 11 := by
  unfold IsTerm
  rw [show 2^11 + (1:ℕ) = 3 * 683 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term12 : IsTerm 12 := by
  unfold IsTerm
  rw [show 2^12 + (1:ℕ) = 17 * 241 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term13 : IsTerm 13 := by
  unfold IsTerm
  rw [show 2^13 + (1:ℕ) = 3 * 2731 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term17 : IsTerm 17 := by
  unfold IsTerm
  rw [show 2^17 + (1:ℕ) = 3 * 43691 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term19 : IsTerm 19 := by
  unfold IsTerm
  rw [show 2^19 + (1:ℕ) = 3 * 174763 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term20 : IsTerm 20 := by
  unfold IsTerm
  rw [show 2^20 + (1:ℕ) = 17 * 61681 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term23 : IsTerm 23 := by
  unfold IsTerm
  rw [show 2^23 + (1:ℕ) = 3 * 2796203 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

lemma term28 : IsTerm 28 := by
  unfold IsTerm
  rw [show 2^28 + (1:ℕ) = 17 * 15790321 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

-- Splitting the trial divisors into rows keeps the kernel computation shallow.
lemma prime31_cofactor : Nat.Prime 715827883 := by
  have grid : ∀ i < 105, ∀ j < 256, 2 ≤ 256*i+j → 715827883 % (256*i+j) ≠ 0 := by
    decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hb hd
  have hsmall : Nat.sqrt 715827883 < 26880 := Nat.sqrt_lt.mpr (by decide)
  have he := Nat.div_add_mod m 256
  have h := grid (m/256) (by omega) (m%256) (by omega) (by omega)
  rw [he] at h
  exact h (Nat.mod_eq_zero_of_dvd hd)

lemma term31 : IsTerm 31 := by
  unfold IsTerm
  rw [show 2^31 + (1:ℕ) = 3 * 715827883 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two Nat.prime_three prime31_cofactor

lemma term32 : IsTerm 32 := by
  unfold IsTerm
  rw [show 2^32 + (1:ℕ) = 641 * 6700417 by decide]
  exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

/-- The seven odd exponents in the additional list require Wagstaff prime certificates. -/
def H1 : Prop := ∀ k ∈ ([267017, 269987, 374321, 986191, 4031399, 13347311, 13372531] : List ℕ),
    ((2 ^ k + 1) / 3).Prime

/-- The remaining large exponent is 4 times an odd number, with known factor 17. -/
def H2 : Prop := ((2 ^ 4101572 + 1 : ℕ) / 17).Prime

/-- Remaining odd entries of the first 57 indices in the OEIS A092559 b-file. -/
def H3 : Prop := ∀ k ∈ ([43, 61, 79, 101, 127, 167, 191, 199, 313, 347, 701, 1709, 2617, 3539, 5807, 10501, 10691, 11279, 12391, 14479, 42737, 83339, 95369, 117239, 127031, 138937, 141079] : List ℕ),
    ((2 ^ k + 1) / 3).Prime

/-- For each remaining earlier even index, certify the displayed factor and its cofactor.
    Divisibility and coverage of the index list are proved below. -/
def H4 : Prop := ∀ x ∈ ([(40, 257), (64, 274177), (92, 17), (104, 257), (128, 59649589127497217), (148, 17), (256, 1238926361552897), (356, 17), (596, 17), (692, 17), (1004, 17), (1228, 17), (1268, 17), (3824, 65537), (120788, 17), (184232, 257)] : List (ℕ × ℕ)),
    x.2.Prime ∧ ((2 ^ x.1 + 1) / x.2).Prime

lemma earlier_terms (h3 : H3) (h4 : H4) :
    ∃ earlier : Finset ℕ, 57 ≤ earlier.card ∧
      ∀ k ∈ earlier, k < 267017 ∧ IsTerm k := by
  let A : List ℕ := [43, 61, 79, 101, 127, 167, 191, 199, 313, 347, 701, 1709, 2617, 3539, 5807, 10501, 10691, 11279, 12391, 14479, 42737, 83339, 95369, 117239, 127031, 138937, 141079]
  let B : List (ℕ × ℕ) := [(40, 257), (64, 274177), (92, 17), (104, 257), (128, 59649589127497217), (148, 17), (256, 1238926361552897), (356, 17), (596, 17), (692, 17), (1004, 17), (1228, 17), (1268, 17), (3824, 65537), (120788, 17), (184232, 257)]
  let C : List ℕ := [3, 5, 6, 7, 11, 12, 13, 17, 19, 20, 23, 28, 31, 32]
  let S := (C ++ (A ++ B.map Prod.fst)).toFinset
  have hs : 57 ≤ S.card := by unfold S C A B; decide
  have bound : ∀ k ∈ C ++ (A ++ B.map Prod.fst), k < 267017 := by unfold C A B; decide
  have oddA : ∀ k ∈ A, k % 2 = 1 := by unfold A; decide
  have fac : ∀ x ∈ B, x.2 ∣ 2^x.1 + 1 := by
    intro x hx
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact factor_at 8 5 rfl rfl (by decide)
    · decide
    · exact factor_at 4 23 rfl rfl (by decide)
    · exact factor_at 8 13 rfl rfl (by decide)
    · decide
    · exact factor_at 4 37 rfl rfl (by decide)
    · decide
    · exact factor_at 4 89 rfl rfl (by decide)
    · exact factor_at 4 149 rfl rfl (by decide)
    · exact factor_at 4 173 rfl rfl (by decide)
    · exact factor_at 4 251 rfl rfl (by decide)
    · exact factor_at 4 307 rfl rfl (by decide)
    · exact factor_at 4 317 rfl rfl (by decide)
    · exact factor_at 16 239 rfl rfl (by decide)
    · exact factor_at 4 30197 rfl rfl (by decide)
    · exact factor_at 8 23029 rfl rfl (by decide)
  refine ⟨S, hs, ?_⟩
  intro k hk
  have hm := List.mem_toFinset.mp hk
  refine ⟨bound k hm, ?_⟩
  rcases List.mem_append.mp hm with hc | hrest
  · simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact term3
    · exact term5
    · exact term6
    · exact term7
    · exact term11
    · exact term12
    · exact term13
    · exact term17
    · exact term19
    · exact term20
    · exact term23
    · exact term28
    · exact term31
    · exact term32
  rcases List.mem_append.mp hrest with h | h
  · exact (odd_term (Nat.odd_iff.mpr (oddA k h))).mpr (h3 k h)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact (semiprime_of_factor (h4 x hx).1 (fac x hx)).mpr (h4 x hx).2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a092559.main := by
  intro h1 h2 h3 h4
  refine ⟨fun _ => odd_index_prime, ?_, ?_, fun _ _ => square_case,
    ⟨?_, ?_, fun _ => distinct_iff⟩, ?_, earlier_terms h3 h4⟩
  · intro k
    constructor
    · rintro ⟨ho,ht⟩
      exact ⟨three_dvd ho, (odd_term ho).mp ht⟩
    · rintro ⟨hd,hp⟩
      rcases Nat.even_or_odd k with he | ho
      · have hz := Nat.mod_eq_zero_of_dvd hd
        rw [even_residue he] at hz
        contradiction
      · exact ⟨ho, (odd_term ho).mpr hp⟩
  · rintro _ ⟨n,rfl⟩
    rw [odd_term (show Odd (2*n+1) from ⟨n,rfl⟩), ← (jacob_pair n).2,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  · exact (odd_term (by decide : Odd 3)).mpr (by decide)
  · rintro ⟨p,q,hp,hq,hne,he⟩
    have ep : p ∣ 3^2 := by rw [show (3:ℕ)^2 = 2^3+1 by decide, he]; exact dvd_mul_right _ _
    have eq : q ∣ 3^2 := by rw [show (3:ℕ)^2 = 2^3+1 by decide, he]; exact dvd_mul_left _ _
    exact hne (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow ep)).trans
      ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow eq)).symm)
  · intro k hk
    by_cases h : k = 4101572
    · subst k
      have hd : 17 ∣ 2^4101572 + (1:ℕ) :=
        factor_at 4 1025393 rfl rfl (by decide)
      exact (semiprime_of_factor (by decide : Nat.Prime 17) hd).mpr h2
    · have hm : k ∈ ([267017, 269987, 374321, 986191, 4031399, 13347311, 13372531] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
        tauto
      have ho : Odd k := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (odd_term ho).mpr (h1 k hm)

end OMA.R_oeis_a092559_R2
