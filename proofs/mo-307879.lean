import OMAStatements.S_mo_307879

namespace OMA.P_mo_307879

open OMA.S_mo_307879 Finset

/-! ### Binomial identities in commutative rings -/

section
variable {S : Type} [CommRing S]

lemma binom (x y : S) (j : ℕ) (hj : 0 < j) :
    (x + y) ^ j - x ^ j - y ^ j = ∑ l ∈ Ico 1 j, (j.choose l : S) * (x ^ l * y ^ (j - l)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h1 : (x + y) ^ (k + 1) = ∑ l ∈ range (k + 1 + 1), ((k + 1).choose l : S) * (x ^ l * y ^ (k + 1 - l)) := by
    rw [add_pow]
    exact sum_congr rfl fun l _ => by ring
  have h2 : ∑ l ∈ range (k + 1), ((k + 1).choose l : S) * (x ^ l * y ^ (k + 1 - l)) =
      y ^ (k + 1) + ∑ l ∈ Ico 1 (k + 1), ((k + 1).choose l : S) * (x ^ l * y ^ (k + 1 - l)) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
    simp
  rw [h1, sum_range_succ, h2]
  simp

/-- The carry polynomial. -/
def beta (p : ℕ) (x y : S) : S := ∑ l ∈ Ico 1 p, ((p.choose l / p : ℕ) : S) * (x ^ l * y ^ (p - l))

lemma p_beta (p : ℕ) (hp : p.Prime) (x y : S) : (p : S) * beta p x y = (x + y) ^ p - x ^ p - y ^ p := by
  rw [binom x y p hp.pos, beta, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_Ico] at hl
  have hd : p ∣ p.choose l := hp.dvd_choose_self (by omega) hl.2
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]

lemma map_beta {T : Type} [CommRing T] (f : S →+* T) (p : ℕ) (x y : S) : f (beta p x y) = beta p (f x) (f y) := by
  simp [beta]

lemma beta_cocycle (p : ℕ) (hp : p.Prime) (x y z : S) :
    beta p y z - beta p (x + y) z + beta p x (y + z) - beta p x y = 0 := by
  let R := MvPolynomial (Fin 3) ℤ
  have hR : ∀ X Y Z : R, beta p Y Z - beta p (X + Y) Z + beta p X (Y + Z) - beta p X Y = 0 := by
    intro X Y Z
    have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    refine (mul_eq_zero.1 ?_).resolve_left hp0
    rw [mul_sub, mul_add, mul_sub, p_beta p hp, p_beta p hp, p_beta p hp, p_beta p hp, add_assoc X Y Z]
    ring
  let f : R →+* S := (MvPolynomial.aeval ![x, y, z] : R →ₐ[ℤ] S).toRingHom
  have h0 : f (MvPolynomial.X 0) = x := MvPolynomial.aeval_X (R := ℤ) ![x, y, z] 0
  have h1 : f (MvPolynomial.X 1) = y := MvPolynomial.aeval_X (R := ℤ) ![x, y, z] 1
  have h2 : f (MvPolynomial.X 2) = z := MvPolynomial.aeval_X (R := ℤ) ![x, y, z] 2
  have := congrArg f (hR (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
  simpa only [map_sub, map_add, map_beta, h0, h1, h2, map_zero] using this

end

variable {p : ℕ} [hp : Fact p.Prime]

lemma frob {S : Type} [CommRing S] [Algebra (ZMod p) S] (x y : S) (i : ℕ) : (x + y) ^ p ^ i = x ^ p ^ i + y ^ p ^ i := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact Subsingleton.elim _ _
  · haveI : CharP S p := (Algebra.charP_iff (ZMod p) S p).1 inferInstance
    exact add_pow_char_pow x y p i

lemma tensor_pow (m n : ℕ) : tensor (Polynomial.X ^ m : Polynomial (ZMod p)) (Polynomial.X ^ n) =
    MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n := by
  simp [tensor]

lemma cop_pow (n : ℕ) : cop (Polynomial.X ^ n : Polynomial (ZMod p)) =
    (MvPolynomial.X 0 + MvPolynomial.X 1) ^ n - MvPolynomial.X 0 ^ n - MvPolynomial.X 1 ^ n := by
  simp [cop]

lemma cop_C_mul (c : ZMod p) (f : Polynomial (ZMod p)) : cop (Polynomial.C c * f) = MvPolynomial.C c * cop f := by
  simp only [cop, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  ring

lemma tensor_C_mul (c d : ZMod p) (f g : Polynomial (ZMod p)) :
    tensor (Polynomial.C c * f) (Polynomial.C d * g) = MvPolynomial.C (c * d) * tensor f g := by
  simp only [tensor, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  ring

lemma b_eq (i : ℕ) : b p i = beta p (MvPolynomial.X 0 ^ p ^ i) (MvPolynomial.X 1 ^ p ^ i) := by
  refine sum_congr rfl fun l _ => ?_
  rw [tensor_pow, ← pow_mul, ← pow_mul, mul_comm l, mul_comm (p - l)]

lemma fact_ne {j : ℕ} (hj : j < p) : (j.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
  omega

lemma choose_inv {j l : ℕ} (hj : j < p) (hl : l ≤ j) :
    ((j.factorial : ZMod p)⁻¹) * (j.choose l : ZMod p) = (l.factorial : ZMod p)⁻¹ * ((j - l).factorial : ZMod p)⁻¹ := by
  have h1 := fact_ne hj
  have h2 := fact_ne (lt_of_le_of_lt hl hj)
  have h3 := fact_ne (lt_of_le_of_lt (Nat.sub_le j l) hj)
  have h4 : (j.choose l : ZMod p) * l.factorial * (j - l).factorial = j.factorial := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hl]
  field_simp
  linear_combination h4

lemma defining (i j : ℕ) (h0 : 0 < j) (hj : j < p) :
    cop (a p i j) = ∑ l ∈ Ico 1 j, tensor (a p i l) (a p i (j - l)) := by
  have e : cop (a p i j) = MvPolynomial.C ((j.factorial : ZMod p)⁻¹) *
      ((MvPolynomial.X 0 ^ p ^ i + MvPolynomial.X 1 ^ p ^ i) ^ j - (MvPolynomial.X 0 ^ p ^ i) ^ j -
        (MvPolynomial.X 1 ^ p ^ i) ^ j) := by
    rw [a, cop_C_mul, cop_pow, mul_comm j, pow_mul, pow_mul, pow_mul, frob]
  rw [e, binom _ _ j h0, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_Ico] at hl
  rw [a, a, tensor_C_mul, tensor_pow, ← choose_inv hj hl.2.le, mul_comm l, mul_comm (j - l), pow_mul, pow_mul, map_mul,
    map_natCast]
  ring

lemma bracket (i : ℕ) : ∑ l ∈ Ico 1 p, tensor (a p i l) (a p i (p - l)) = -b p i := by
  rw [b, ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_Ico] at hl
  rw [a, a, tensor_C_mul]
  have key : (l.factorial : ZMod p)⁻¹ * ((p - l).factorial : ZMod p)⁻¹ = -((p.choose l / p : ℕ) : ZMod p) := by
    have h2 := fact_ne hl.2
    have h3 : ((p - l).factorial : ZMod p) ≠ 0 := fact_ne (by omega)
    have hd : p ∣ p.choose l := hp.out.dvd_choose_self (by omega) hl.2
    have h4 : (p.choose l / p) * l.factorial * (p - l).factorial = (p - 1).factorial := by
      apply Nat.eq_of_mul_eq_mul_left hp.out.pos
      rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hd, Nat.choose_mul_factorial_mul_factorial hl.2.le,
        Nat.mul_factorial_pred hp.out.ne_zero]
    have h5 : ((p.choose l / p : ℕ) : ZMod p) * l.factorial * (p - l).factorial = -1 := by
      rw [← ZMod.wilsons_lemma, ← h4]
      push_cast
      ring
    field_simp
    linear_combination h5
  rw [key, map_neg, map_natCast, neg_mul]

lemma cocycle (i : ℕ) : diff2 (b p i) = 0 := by
  have hm : ∀ v : Fin 2 → MvPolynomial (Fin 3) (ZMod p), MvPolynomial.aeval v (b p i) = beta p (v 0 ^ p ^ i) (v 1 ^ p ^ i) := by
    intro v
    rw [b_eq]
    have := map_beta (MvPolynomial.aeval (R := ZMod p) v).toRingHom p (MvPolynomial.X 0 ^ p ^ i) (MvPolynomial.X 1 ^ p ^ i)
    refine this.trans ?_
    simp
  rw [diff2, hm, hm, hm, hm]
  have := beta_cocycle p hp.out ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod p)) ^ p ^ i) (MvPolynomial.X 1 ^ p ^ i)
    (MvPolynomial.X 2 ^ p ^ i)
  rw [← frob, ← frob] at this
  exact this

lemma cop_add (f g : Polynomial (ZMod p)) : cop (f + g) = cop f + cop g := by
  simp only [cop, map_add]
  ring

/-- The exponent of x^(p^i) y^((p-1) p^i). -/
noncomputable def mon (p i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (p ^ i) + Finsupp.single 1 ((p - 1) * p ^ i)

lemma mon_degree (i : ℕ) : (mon p i).degree = p ^ (i + 1) := by
  rw [mon, map_add, Finsupp.degree_single, Finsupp.degree_single, pow_succ]
  have := hp.out.pos
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 : p - 1 = q := by omega
  rw [h1]
  calc p ^ i + q * p ^ i = p ^ i * (q + 1) := by ring
    _ = p ^ i * p := by rw [← hq]

lemma cop_coeff (i : ℕ) (f : Polynomial (ZMod p)) : (cop f).coeff (mon p i) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [cop_add, MvPolynomial.coeff_add, hf, hg, add_zero]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, cop_C_mul, MvPolynomial.coeff_C_mul, cop_pow]
    by_cases hn : n = p ^ (i + 1)
    · subst hn
      rw [frob, add_sub_cancel_left, sub_self, MvPolynomial.coeff_zero, mul_zero]
    · have hh : ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ n - MvPolynomial.X 0 ^ n - MvPolynomial.X 1 ^ n :
          MvPolynomial (Fin 2) (ZMod p)).IsHomogeneous n := by
        refine (MvPolynomial.IsHomogeneous.sub ?_ (MvPolynomial.isHomogeneous_X_pow _ _)).sub
          (MvPolynomial.isHomogeneous_X_pow _ _)
        have := ((MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2)).add (MvPolynomial.isHomogeneous_X (ZMod p) (1 : Fin 2))).pow n
        rwa [one_mul] at this
      rw [hh.coeff_eq_zero (by rw [mon_degree]; exact fun h => hn h.symm), mul_zero]

lemma b_coeff (i : ℕ) : (b p i).coeff (mon p i) = 1 := by
  have hpi : 0 < p ^ i := pow_pos hp.out.pos i
  rw [b, MvPolynomial.coeff_sum, sum_eq_single 1]
  · rw [tensor_pow, Nat.choose_one_right, Nat.div_self hp.out.pos, Nat.cast_one, one_mul, one_mul]
    have : (MvPolynomial.X 0 ^ p ^ i * MvPolynomial.X 1 ^ ((p - 1) * p ^ i) : MvPolynomial (Fin 2) (ZMod p)) =
        MvPolynomial.monomial (mon p i) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, mon]
    rw [this, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro l _ hl
    rw [tensor_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
      ← map_natCast (MvPolynomial.C : ZMod p →+* MvPolynomial (Fin 2) (ZMod p)), MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, if_neg, mul_zero]
    intro h
    have h1 := DFunLike.congr_fun h 0
    have h2 : l * p ^ i = p ^ i := by simpa [mon] using h1
    exact hl (Nat.eq_of_mul_eq_mul_right hpi (by rw [h2, one_mul]))
  · intro h
    exact absurd (mem_Ico.2 ⟨le_rfl, hp.out.one_lt⟩) h

end OMA.P_mo_307879

open OMA.S_mo_307879 OMA.P_mo_307879 in
theorem OMA.solution : type_of% @OMA.S_mo_307879.main := by
  intro p hp i
  refine ⟨?_, ?_, defining i, bracket i, cocycle i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h, cop_pow, frob, add_sub_cancel_left, sub_self]
  · simp [a, h]
  · rintro ⟨f, hf⟩
    have h1 := cop_coeff i f
    rw [hf, b_coeff] at h1
    exact one_ne_zero h1
  · exact p_beta p hp.out _ _
  · rw [b_eq]
    refine (map_beta (MvPolynomial.map (Int.castRingHom (ZMod p))) p _ _).trans ?_
    simp
  · rintro rfl
    rw [b, h, tensor_pow]
    have : Finset.Ico 1 2 = {1} := by decide
    rw [this, Finset.sum_singleton, tensor_pow]
    simp
  · intro h2
    refine ⟨a p i 2, ?_⟩
    have hlt : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm h2)
    rw [defining i 2 (by norm_num) hlt]
    have : Finset.Ico 1 2 = {1} := by decide
    rw [this, Finset.sum_singleton]
    have h1 : a p i 1 = h p i := by simp [a, h]
    rw [h1]
