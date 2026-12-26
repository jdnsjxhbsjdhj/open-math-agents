import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H2

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1

private theorem affine_obstruction : H2 := by
  classical
  intro n K hK a b hb
  dsimp only
  intro u v c w m hSquare hOrth hValue hu hv
  let R := MvPolynomial (Fin (2 * n)) K
  let L := FractionRing R
  let mid := Fin.castSucc (Fin.last (2 * n))
  let last := Fin.last (2 * n + 1)
  let δ : L := -(algebraMap K L (b mid))⁻¹ *
    (algebraMap K L (b last) + ∑ k : Fin (2 * n),
      algebraMap K L (b k.castSucc.castSucc) * (algebraMap R L (MvPolynomial.X k)) ^ 2)
  let C : K →+* R := MvPolynomial.C
  let inc := algebraMap R L
  have hC (r : K) : inc (C r) = algebraMap K L r := rfl
  have hEval (x : Fin (2 * n) → K) (r : K) : MvPolynomial.eval x (C r) = r :=
    MvPolynomial.eval_C r
  let U (j : Fin (2 * n + 1)) : R := C (c j) + ∑ k : Fin (2 * n), C (m k j) * MvPolynomial.X k
  let p := C (b last) + ∑ k : Fin (2 * n), C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  let q (x : Fin (2 * n + 1) → K) := ∑ j, a j * x j ^ 2
  let B (x : Fin (2 * n + 1) → K) := ∑ j, a j * x j * w j
  have hV : q w ≠ 0 := by
    intro h
    apply hValue
    rw [← map_zero (algebraMap K L), ← h, map_sum]
    simp only [map_mul, map_pow, hv] <;> rfl
  have hm : b mid ≠ 0 := by
    intro h
    have hz := hb (Pi.single mid 1) (by
      rw [Finset.sum_eq_single mid]
      · simp [h]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp)
    simpa using congrFun hz mid
  have hU (j : Fin (2 * n + 1)) : inc (U j) = u j := by
    rw [hu j]
    simp only [U, map_add, map_sum, map_mul]
    rfl
  have hP : algebraMap K L (b mid) * (-δ) = inc p := by
    have hbmid : algebraMap K L (b mid) ≠ 0 :=
      (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hm
    change algebraMap K L (b mid) * (-δ) = _
    dsimp only [δ]
    rw [neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ hbmid, one_mul]
    simp only [p, map_add, map_sum, map_pow, map_mul]
    rfl
  have huPoly :
      C (b mid) * (∑ j, C (a j) * U j ^ 2) = p * C (q w) := by
    apply (IsFractionRing.injective R L)
    change inc _ = inc _
    simp only [map_mul, map_pow, map_sum, hU]
    change algebraMap K L (b mid) * (∑ j, algebraMap K L (a j) * u j ^ 2) =
      inc p * algebraMap K L (q w)
    change (∑ j, algebraMap K L (a j) * u j ^ 2) =
      -δ * ∑ j, algebraMap K L (a j) * v j ^ 2 at hSquare
    rw [hSquare, ← mul_assoc, hP]
    congr 1
    simp only [q, hv, map_sum, map_mul, map_pow] <;> rfl
  have hOrthPoly : (∑ j, C (a j) * U j * C (w j)) = 0 := by
    apply (IsFractionRing.injective R L)
    change inc _ = inc 0
    rw [map_sum, map_zero]
    simp only [map_mul, hU, hC]
    simpa only [hv] using hOrth
  let aff (x : Fin (2 * n) → K) (j : Fin (2 * n + 1)) :=
    c j + ∑ k, m k j * x k
  have hAff (x : Fin (2 * n) → K) :
      b mid * q (aff x) = (b last + ∑ k, b k.castSucc.castSucc * x k ^ 2) * q w := by
    have h := congrArg (MvPolynomial.eval x) huPoly
    simpa only [aff, q, p, U, map_add, map_mul, map_pow, map_sum, hEval,
      MvPolynomial.eval_X] using h
  have hCross (x : Fin (2 * n) → K) : B (aff x) = 0 := by
    have h := congrArg (MvPolynomial.eval x) hOrthPoly
    simpa only [B, aff, U, map_zero, map_mul, map_add, map_sum, hEval,
      MvPolynomial.eval_X] using h
  let T : (Fin (2 * n + 2) → K) →ₗ[K] (Fin (2 * n + 1) → K) :=
    LinearMap.pi fun j => c j • LinearMap.proj last + w j • LinearMap.proj mid +
      ∑ k : Fin (2 * n), m k j • LinearMap.proj k.castSucc.castSucc
  have hChart (y : Fin (2 * n + 2) → K) (hl : y last = 1) :
      b mid * q (T y) = q w * ∑ j, b j * y j ^ 2 := by
    let x : Fin (2 * n) → K := fun k => y k.castSucc.castSucc
    have hT : T y = fun j => aff x j + y mid * w j := by
      funext j
      simp [T, aff, x, hl]
      ring
    have hExpand : q (T y) = q (aff x) + 2 * y mid * B (aff x) + (y mid) ^ 2 * q w := by
      rw [hT]
      simp only [q, B, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hExpand, hCross, mul_zero, add_zero, mul_add, hAff x]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    change _ = q w *
      ((∑ k : Fin (2 * n), b k.castSucc.castSucc * x k ^ 2) +
        b mid * y mid ^ 2 + b last * y last ^ 2)
    rw [hl]
    ring
  have hInjective : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    by_cases hl : y last = 0
    · let e : Fin (2 * n + 2) → K := Pi.single last 1
      have he : e last = 1 := by simp [e]
      have he' : (y + e) last = 1 := by simp [hl, he]
      have hsub : (∑ j, b j * (y + e) j ^ 2) =
          (∑ j, b j * y j ^ 2) + (∑ j, b j * e j ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = last
        · subst j
          simp [hl]
        · simp [e, Pi.single_eq_of_ne hj]
      have hd := (hChart (y + e) he').symm.trans (by simpa only [map_add, hy, zero_add] using hChart e he)
      rw [hsub, mul_add, add_eq_right] at hd
      exact hb y ((mul_eq_zero.mp hd).resolve_left hV)
    · let z : Fin (2 * n + 2) → K := (y last)⁻¹ • y
      have hz : z last = 1 := by simpa [z] using inv_mul_cancel₀ hl
      have ht : T z = 0 := by simp [z, hy]
      have hs := hChart z hz
      rw [ht, show q 0 = 0 by simp [q], mul_zero, eq_comm] at hs
      have hh := congrFun (hb z ((mul_eq_zero.mp hs).resolve_left hV)) last
      simp [hz] at hh
  have hRank := T.finrank_le_finrank_of_injective hInjective
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hRank
  omega

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H2

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1.H2 :=
  OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H2.affine_obstruction
