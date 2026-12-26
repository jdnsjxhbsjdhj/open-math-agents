import OMAReductions.R_arxiv_2603_17434_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2603_17434_R1_H2_R2_H3
open Polynomial.Chebyshev OMA.R_arxiv_2603_17434_R1_H2_R2

-- A companion value at a power of two gives the modulus for the square obstruction.

private theorem c_even_coprime {k : ℤ} (hk : Odd k) (j : ℕ) :
    IsCoprime (((C ℤ ((2*j : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) k := by
  induction j with
  | zero => simpa using Int.isCoprime_two_left.mpr hk
  | succ j ih =>
    rw [show 2 * j.succ = 2*j + 2 by omega, c_rec]
    rw [sub_eq_neg_add]
    exact ih.neg_left.add_mul_left_left (((C ℤ ((2*j+1 : ℕ) : ℤ)).eval (k : ℤ) : ℤ))

private theorem no_square_for_odd_modulus {N : ℕ} (hN : N % 4 = 3) (r : ℤ) :
    ¬ ((N : ℤ) ∣ r^2 + 1) := by
  intro hd
  have hJ : jacobiSym (-1) N = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hN)),
      ZMod.χ₄_nat_three_mod_four hN]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨(r : ZMod N), ?_⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at hz ⊢
  linear_combination -hz

private theorem no_normalized_square_odd_base {k : ℤ} (hk : 3 ≤ k) (hodd : Odd k)
    {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) {r : ℤ} (hr : ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = k*r^2) : False := by
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 0 < n ∧ (m = 4*n+1 ∨ m+1 = 4*n) := by
    have h := Nat.odd_iff.mp hmo
    rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h1 | h3
    · exact ⟨m/4, by omega, Or.inl (by omega)⟩
    · exact ⟨(m+1)/4, by omega, Or.inr (by omega)⟩
  obtain ⟨e, t, hnt⟩ := odd_part n hn
  let d : ℕ := 2^(e+1)
  let L : ℕ := 2*n
  have hdt : L = (2*t+1)*d := by
    dsimp [L, d]
    rw [hnt, pow_succ]
    ring
  have hdL : ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∣ ((C ℤ ((L : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by
    rw [hdt, c_at_mul]
    exact c_odd_dvd _ t
  have hL : m = 2*L+1 ∨ m+1 = 2*L := by
    simpa [L, show 2*(2*n)=4*n by omega] using hn'
  have hprod (a b : ℤ) :
      (C ℤ a).eval k * (C ℤ b).eval k =
      (C ℤ (a+b)).eval k + (C ℤ (a-b)).eval k := by
    simpa using congrArg (fun p : Polynomial ℤ => p.eval k) (C_mul_C ℤ a b)
  have hd : ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) ∣ ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + k := by
    rcases hL with h | h
    · have hp := hprod ((L : ℤ)+1) L
      rw [show (L : ℤ)+1+L = (m : ℤ) by exact_mod_cast (by omega : L+1+L=m),
        show (L : ℤ)+1-L = 1 by ring, C_one, Polynomial.eval_X] at hp
      change (C ℤ ((L : ℤ)+1)).eval k * ((C ℤ ((L : ℕ) : ℤ)).eval (k : ℤ) : ℤ) = ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ) + k at hp
      rw [← hp]
      exact dvd_mul_of_dvd_right hdL _
    · have hp := hprod L ((L : ℤ)-1)
      rw [show (L : ℤ)+(L-1) = (m : ℤ) by
          have hc : (m : ℤ)+1=2*L := by exact_mod_cast h
          linarith,
        show (L : ℤ)-(L-1) = 1 by ring, C_one, Polynomial.eval_X] at hp
      change ((C ℤ ((L : ℕ) : ℤ)).eval (k : ℤ) : ℤ) * (C ℤ ((L : ℤ)-1)).eval k = ((C ℤ ((m : ℕ) : ℤ)).eval (k : ℤ) : ℤ)+k at hp
      rw [← hp]
      exact dvd_mul_of_dvd_left hdL _
  rw [hr, ← mul_add_one] at hd
  have hde : d = 2 * (2^e) := by simp [d, pow_succ']
  have hcop : IsCoprime (((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)) k := by
    rw [hde]
    exact c_even_coprime hodd _
  have hd' := hcop.dvd_of_dvd_mul_left hd
  have hcLarge := c_pos (k := k) (by omega) d
  have hcpos : 0 ≤ ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := by omega
  have hcmod : ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) % 4 = 3 := by
    rw [hde, c_double, Int.sub_emod, Int.sq_mod_four_eq_one_of_odd (odd_c_pow_two hodd e)]
    decide
  let N := (((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ)).natAbs
  have hN : (N : ℤ) = ((C ℤ ((d : ℕ) : ℤ)).eval (k : ℤ) : ℤ) := Int.natAbs_of_nonneg hcpos
  have hNmod : N % 4 = 3 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, hN]
    exact hcmod
  exact no_square_for_odd_modulus hNmod r (by rwa [hN])
end OMA.P_arxiv_2603_17434_R1_H2_R2_H3

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R2.H3 := by
  intro x m hx hxO hm hmO b hb
  exact OMA.P_arxiv_2603_17434_R1_H2_R2_H3.no_normalized_square_odd_base
    (by exact_mod_cast hx) hxO (by omega : 3 ≤ m) hmO hb
