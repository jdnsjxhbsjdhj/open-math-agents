import OMAStatements.S_mo_133959

open OMA.S_mo_133959 LaurentPolynomial

private theorem deriv_term (K : Type) [Field K] (n : ℤ) (c : K) :
    laurentDeriv K (C c * T n) = C ((n : K) * c) * T (n - 1) := by
  change (C c * T n).coeff.sum (fun (i : ℤ) a => C ((i : K) * a) * T (i - 1)) =
    C ((n : K) * c) * T (n - 1)
  rw [← single_eq_C_mul_T c n, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

private theorem coeff_term (K : Type) [Field K] (n i : ℤ) (c : K) :
    (C c * T n).coeff i = if n = i then c else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]

private theorem deriv_coeff (K : Type) [Field K] (f : LaurentPolynomial K) (i : ℤ) :
    (laurentDeriv K f).coeff i = ((i + 1 : ℤ) : K) * f.coeff (i + 1) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    simp [map_add, AddMonoidAlgebra.coeff_add, hf, hg, mul_add]
  | C_mul_T n c =>
    rw [deriv_term]
    by_cases h : n = i + 1
    · subst n
      rw [show i + 1 - 1 = i by omega, coeff_term, coeff_term, if_pos rfl, if_pos rfl]
    · have h' : n - 1 ≠ i := by omega
      rw [coeff_term, coeff_term, if_neg h', if_neg h, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_133959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _
    constructor
    · intro p
      exact ⟨Polynomial.eq_C_of_derivative_eq_zero, fun h => by
        conv_lhs => rw [h]
        exact Polynomial.derivative_C⟩
    · intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨a, rfl⟩ := hf
        obtain ⟨b, rfl⟩ := hg
        exact ⟨a + b, Polynomial.derivative_add⟩
      | monomial n c =>
        have hn : (n : K) + 1 ≠ 0 := by
          exact_mod_cast (show n + 1 ≠ 0 by omega)
        refine ⟨Polynomial.monomial (n + 1) (c * ((n : K) + 1)⁻¹), ?_⟩
        rw [Polynomial.derivative_monomial_succ, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  · intro K _ _
    have hrange : LinearMap.range (laurentDeriv K) = LinearMap.ker (resZero K) := by
      ext f
      change (∃ g, laurentDeriv K g = f) ↔ f.coeff (-1) = 0
      constructor
      · rintro ⟨g, rfl⟩
        rw [deriv_coeff]
        norm_num
      · have hsplit : ∀ g : LaurentPolynomial K, ∃ q,
            laurentDeriv K q = g - C (g.coeff (-1)) * T (-1) := by
          intro g
          induction g using LaurentPolynomial.induction_on' with
          | add f g hf hg =>
            obtain ⟨a, ha⟩ := hf
            obtain ⟨b, hb⟩ := hg
            refine ⟨a + b, ?_⟩
            rw [map_add, ha, hb, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]
            abel
          | C_mul_T n c =>
            by_cases h : n = -1
            · subst n
              exact ⟨0, by simp [coeff_term]⟩
            · have hn : ((n + 1 : ℤ) : K) ≠ 0 := by
                exact_mod_cast (show n + 1 ≠ 0 by omega)
              refine ⟨C (((n + 1 : ℤ) : K)⁻¹ * c) * T (n + 1), ?_⟩
              rw [deriv_term, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
              simp [coeff_term, h, Ne.symm h]
        intro hf
        obtain ⟨g, hg⟩ := hsplit f
        exact ⟨g, by simpa [hf] using hg⟩
    have hsurj : Function.Surjective (resZero K) := by
      intro c
      exact ⟨C c * T (-1), by change (C c * T (-1)).coeff (-1) = c; simp [coeff_term]⟩
    refine ⟨?_, hrange, hsurj, ?_⟩
    · intro f
      constructor
      · intro hf
        ext n
        by_cases hn : n = 0
        · subst n
          change f.coeff 0 = (AddMonoidAlgebra.single 0 (f.coeff 0)).coeff 0
          rw [AddMonoidAlgebra.coeff_single_apply, if_pos rfl]
        · have hc := deriv_coeff K f (n - 1)
          rw [hf] at hc
          have he : n - 1 + 1 = n := by omega
          simp only [he, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
          have hz : f.coeff n = 0 := (mul_eq_zero.mp hc.symm).resolve_left hnK
          change f.coeff n = (AddMonoidAlgebra.single 0 (f.coeff 0)).coeff n
          rw [AddMonoidAlgebra.coeff_single_apply, if_neg (Ne.symm hn), hz]
      · intro hf
        conv_lhs => rw [hf]
        have hT : (C (f.coeff 0) * T 0) = C (f.coeff 0) := by rw [T_zero, mul_one]
        simpa only [hT, Int.cast_zero, zero_mul, map_zero] using
          (deriv_term K 0 (f.coeff 0)).trans (by simp)
    · rw [hrange]
      simpa using (LinearMap.quotKerEquivOfSurjective (resZero K) hsurj).finrank_eq
  · intro n k hk hkn
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ k => simpa [Nat.add_comm] using Nat.choose_succ_succ n k
  · intro p hp
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    constructor
    · simp [Polynomial.derivative_X_pow, hp0]
    · rintro ⟨q, hq⟩
      have h := congrArg (fun f : Polynomial (ZMod p) => f.coeff (p - 1)) hq
      have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
      have hz : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, he, hp0]
      rw [Polynomial.coeff_derivative, he, hz, mul_zero, Polynomial.coeff_X_pow_self] at h
      exact zero_ne_one h
