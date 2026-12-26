import OMAStatements.S_mo_98432

/-!
Source: https://mathoverflow.net/questions/98432
Credit: @Kay0k1

Unipotent nil-group torsion criterion and characteristic-zero sharpness.
In any commutative ring R of prime characteristic p, every polynomial unit of
the form 1 + X * f (modeling elements of the Bass nil group NK_1(R)) where
f is nilpotent (f^k = 0) has finite p-power order: (1 + X * f)^(p^m) = 1
whenever k <= p^m. In contrast, over Z[eps]/(eps^2) (characteristic zero,
modeling integral dual numbers), 1 + X * eps is a unipotent element with
nilpotent eps^2 = 0 that has infinite order: (1 + X * eps)^n != 1 for all n > 0.
-/

open OMA.S_mo_98432

theorem OMA.solution : type_of% @OMA.S_mo_98432.main := by
  constructor
  · intro R _ p _ _ f k m hk hkm
    have : CharP (Polynomial R) p := Polynomial.charP
    rw [add_pow_char_pow, one_pow, mul_pow]
    have hfm : f ^ (p ^ m) = 0 := by
      rw [← Nat.sub_add_cancel hkm, pow_add, hk, mul_zero]
    simp [hfm]
  · intro D eps
    have heps : eps ^ 2 = 0 := by
      change DualNumber.eps ^ 2 = (0 : DualNumber ℤ)
      rw [sq, DualNumber.eps_mul_eps]
    refine ⟨heps, ?_⟩
    intro n hn h
    have hc : (Polynomial.C eps : Polynomial D) ^ 2 = 0 := by
      rw [← map_pow, heps, map_zero]
    have hpow : ∀ r : ℕ,
        (1 + Polynomial.X * Polynomial.C eps) ^ r =
          1 + (r : Polynomial D) * (Polynomial.X * Polynomial.C eps) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, ih]
        have hx : (Polynomial.X * Polynomial.C eps) * (Polynomial.X * Polynomial.C eps) = 0 := by
          calc (Polynomial.X * Polynomial.C eps) * (Polynomial.X * Polynomial.C eps)
              = Polynomial.X ^ 2 * (Polynomial.C eps) ^ 2 := by ring
            _ = 0 := by rw [hc, mul_zero]
        calc (1 + (r : Polynomial D) * (Polynomial.X * Polynomial.C eps)) *
              (1 + Polynomial.X * Polynomial.C eps)
            = 1 + (r : Polynomial D) * (Polynomial.X * Polynomial.C eps) +
              Polynomial.X * Polynomial.C eps +
              (r : Polynomial D) * ((Polynomial.X * Polynomial.C eps) *
                (Polynomial.X * Polynomial.C eps)) := by ring
          _ = 1 + ((r + 1 : ℕ) : Polynomial D) * (Polynomial.X * Polynomial.C eps) := by
              rw [hx, mul_zero, add_zero]
              push_cast
              ring
    rw [hpow n] at h
    have hcoeff := congrArg (fun q : Polynomial D => (q.coeff 1).snd) h
    have hmul_eq : (n : Polynomial D) * (Polynomial.X * Polynomial.C eps) =
        Polynomial.X * Polynomial.C ((n : D) * eps) := by
      rw [← Polynomial.C_eq_natCast, map_mul]
      ring
    rw [hmul_eq, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_one, one_mul] at hcoeff
    norm_num at hcoeff
    have hsnd : (((n : D) * eps).snd : ℤ) = (n : ℤ) := by
      change ((n : ℤ) * 1 + 0 * 0 : ℤ) = (n : ℤ)
      ring
    simp [hsnd] at hcoeff
    omega
