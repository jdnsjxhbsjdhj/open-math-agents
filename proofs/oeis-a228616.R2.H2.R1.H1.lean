import OMAReductions.R_oeis_a228616_R2_H2_R1
import Mathlib

open Polynomial Finset Matrix OMA.S_oeis_a228616

private def B8 : Matrix (Fin 8) (Fin 8) (ZMod 3) := !![1, 0, 0, 2, 0, 0, 0, 0; 0, 0, 1, 2, 1, 0, 0, 1; 0, 1, 2, 1, 0, 0, 1, 0; 2, 2, 1, 2, 0, 1, 0, 0; 0, 1, 0, 0, 0, 0, 0, 2; 0, 0, 0, 1, 0, 0, 2, 0; 0, 0, 1, 0, 0, 2, 0, 0; 0, 1, 0, 0, 2, 0, 0, 0]
private def B9 : Matrix (Fin 9) (Fin 9) (ZMod 2) := !![1, 1, 1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 1, 1, 1, 0, 1, 1; 1, 0, 1, 0, 0, 1, 1, 0, 1; 0, 1, 0, 1, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 1, 1, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 0, 0, 0; 0, 1, 1, 1, 0, 0, 0, 0, 0]
private def B10 : Matrix (Fin 10) (Fin 10) (ZMod 2) := !![0, 1, 1, 0, 1, 1, 1, 0, 1, 1; 1, 1, 0, 1, 1, 1, 0, 1, 1, 0; 1, 0, 1, 0, 0, 1, 1, 0, 1, 0; 0, 1, 0, 1, 0, 0, 0, 0, 1, 0; 1, 1, 0, 0, 1, 1, 1, 1, 1, 1; 1, 1, 1, 0, 1, 1, 0, 0, 1, 1; 1, 0, 1, 0, 1, 0, 1, 0, 1, 1; 0, 1, 0, 0, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 1, 0, 1, 1; 1, 0, 0, 0, 1, 1, 1, 0, 1, 1]

private lemma det_ne_zero_of_mod_inv {r p : ℕ} (hp1 : 1 < p)
    (B : Matrix (Fin r) (Fin r) (ZMod p))
    (hinv : ((primeMatrix r).map (Int.castRingHom (ZMod p))) * B = 1) :
    (primeMatrix r).det ≠ 0 := by
  haveI : NeZero p := ⟨by omega⟩
  haveI : Fact (1 < p) := ⟨hp1⟩
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial p
  intro hzero
  have hdet1 : (((primeMatrix r).map (Int.castRingHom (ZMod p))) * B).det = 1 := by
    rw [hinv, Matrix.det_one]
  have hm := (Int.castRingHom (ZMod p)).map_det (primeMatrix r)
  change (Int.castRingHom (ZMod p)) (primeMatrix r).det =
      ((primeMatrix r).map (Int.castRingHom (ZMod p))).det at hm
  rw [Matrix.det_mul, ← hm, hzero, map_zero, zero_mul] at hdet1
  exact zero_ne_one hdet1

private lemma det8_ne : (primeMatrix 8).det ≠ 0 := by
  refine det_ne_zero_of_mod_inv (p := 3) (by decide) B8 ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma det9_ne : (primeMatrix 9).det ≠ 0 := by
  refine det_ne_zero_of_mod_inv (p := 2) (by decide) B9 ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma det10_ne : (primeMatrix 10).det ≠ 0 := by
  refine det_ne_zero_of_mod_inv (p := 2) (by decide) B10 ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma prop_of_det_ne {r : ℕ} (hr : 0 < r) (hd : (primeMatrix r).det ≠ 0) :
    ∀ P : ℚ[X], P.natDegree < r →
      (∀ k < r, (∑ i : Fin (P.natDegree + 1),
        (if Nat.Prime (2 * (k + i.val) + 3) then (1 : ℚ) else 0) * P.coeff i) = 0) →
      (∑ i : Fin (P.natDegree + 1),
        (if Nat.Prime (2 * (r + i.val) + 3) then (1 : ℚ) else 0) * P.coeff i) = 0 := by
  intro P hP hz
  have hc : (((primeMatrix r).det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [OMA.R_oeis_a228616_R2.cast_prime_det] at hc
  have hp0 := ((HankelNormal.prime_hankel_facts (K := ℚ)).2.2.2.1 r hr).mp hc P hP hz
  simp [hp0]

theorem OMA.solution : OMA.R_oeis_a228616_R2_H2_R1.H1 := by
  intro r hlo hhi
  interval_cases r
  · exact prop_of_det_ne (by decide) det8_ne
  · exact prop_of_det_ne (by decide) det9_ne
  · exact prop_of_det_ne (by decide) det10_ne
