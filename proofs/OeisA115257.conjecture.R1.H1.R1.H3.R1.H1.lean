import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Source: https://oeis.org/A115257 (Zhi-Wei Sun's conjecture, Formal Conjectures 115257).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA115257.conjecture.R1.H1.R1.H3.R1.lean
-- The separation argument was proposed by @neurofoo in the reduction above.
-- Reciprocal factor construction adapted from @Alewawa's OeisA115257.conjecture.R1.H1.R1
-- using @LDJAI's R1 lemmas. The monic division argument follows @neurofoo's
-- root_multiset in reductions/OeisA115257.conjecture.R1.H2.R1.H1.R1.lean.

/-!
Apply the coefficient-ratio bound to all roots of the integral reciprocal.
At −16 a monic integral factor has nonzero integer value. Separate the
linear factor corresponding to −1/t and bound the rest by powers of 32.
-/

namespace CentralSeparation
open Polynomial OeisA115257 OMA.R_OeisA115257_conjecture_R1
noncomputable section

private def F (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i

private def a (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ)^2

set_option maxHeartbeats 1000000 in
private lemma apos (n : ℕ) : 0 < a n := by
  exact sq_pos_of_ne_zero (by exact_mod_cast Nat.centralBinom_ne_zero n)

set_option maxHeartbeats 1000000 in
private lemma ratio (n : ℕ) : a (n+1) / a n < 16 := by
  have hc := Nat.succ_mul_centralBinom_succ n
  have hp := Nat.centralBinom_pos n
  have hx : Nat.centralBinom (n+1) < 4 * Nat.centralBinom n := by
    apply Nat.lt_of_mul_lt_mul_left (a := n+1)
    nlinarith
  have hy : (Nat.centralBinom (n+1) : ℝ) < 4 * (Nat.centralBinom n : ℝ) := by exact_mod_cast hx
  rw [div_lt_iff₀ (apos n)]
  unfold a
  nlinarith [sq_lt_sq' (by linarith [(show 0 < (Nat.centralBinom n : ℝ) by exact_mod_cast hp),
    (show 0 ≤ (Nat.centralBinom (n+1) : ℝ) by positivity)] :
      -(4*(Nat.centralBinom n:ℝ)) < (Nat.centralBinom (n+1) : ℝ)) hy]

private def evalF (n : ℕ) (z : ℂ) := ((F n).map (algebraMap ℤ ℂ)).eval z

set_option maxHeartbeats 1000000 in
private lemma ev_succ (n : ℕ) (z : ℂ) :
    evalF (n+1) z = z * evalF n z + (a (n+1) : ℂ) := by
  have feq : F (n+1) = X * F n + C ((Nat.centralBinom (n+1) : ℤ)^2) := by
    unfold F
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  simp [evalF, feq, a]

set_option maxHeartbeats 1000000 in
private lemma root_bound (n : ℕ) (z : ℂ) (hz : evalF n z = 0) : ‖z‖ < 16 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => a (i+1) / a i) (Finset.nonempty_range_iff.mpr (by omega))
  let R := a (j+1) / a j
  have hR : R < 16 := ratio j
  have hR0 : 0 ≤ R := (div_pos (apos _) (apos _)).le
  by_contra! hbig
  have hzR : R < ‖z‖ := hR.trans_le hbig
  let E (k : ℕ) := z^(k+1) - (z - (R:ℂ))*evalF k z - (↑(R*a k) : ℂ)
  have aux (k : ℕ) (hk : k ≤ n) : ‖E k‖ ≤ ‖z‖^(k+1) - ‖z‖ * a k := by
    induction k with
    | zero =>
      have hz0 : evalF 0 z = 1 := by simp [evalF, F, Nat.centralBinom]
      have ha0 : a 0 = 1 := by simp [a, Nat.centralBinom]
      simp [E, hz0, ha0]
    | succ k ih =>
      have hstep : a (k+1) ≤ R*a k := (div_le_iff₀ (apos k)).mp
        (hj k (Finset.mem_range.mpr (by omega)))
      have he : E (k+1) = z*(E k + (↑(R*a k - a (k+1)) : ℂ)) := by
        unfold E
        rw [ev_succ, pow_succ z (k+1)]
        push_cast
        ring
      rw [he, norm_mul]
      apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hstep)]
      specialize ih (by omega)
      rw [pow_succ ‖z‖ (k+1)]
      nlinarith only [mul_le_mul_of_nonneg_left ih (norm_nonneg z),
        mul_nonneg (norm_nonneg z) (mul_nonneg (sub_nonneg.mpr hzR.le) (apos k).le)]
  have he : z^(n+1) = E n + (↑(R*a n) : ℂ) := by simp [E, hz]
  have hb := norm_add_le (E n) (↑(R*a n) : ℂ)
  rw [← he, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hR0 (apos n).le)] at hb
  nlinarith only [hb, aux n le_rfl, mul_pos (sub_pos.mpr hzR) (apos n)]

set_option maxHeartbeats 1000000 in
private theorem reciprocal_monic (n : ℕ) : ((∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i)).Monic := by
  exact A115257Lift.monic_revInt (fun k => (Nat.centralBinom k : ℤ) ^ 2) n (by decide)

set_option maxHeartbeats 1000000 in
private theorem reciprocal_map (n : ℕ) : ((∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i)).map (Int.castRingHom ℚ) = (polyP n).reverse := by
  have h : (Nat.centralBinom n : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast Nat.centralBinom_ne_zero n)
  simpa [polyP] using (A115257Lift.reverse_trunc_eq (fun k => (Nat.centralBinom k : ℤ) ^ 2) n h).symm

set_option maxHeartbeats 1000000 in
private lemma reciprocal_divisor {n : ℕ} {g : ℚ[X]} (hdiv' : g ∣ polyP n) :
    ∃ A : ℤ[X], A.Monic ∧ A ∣ F n ∧ A.natDegree = g.natDegree ∧
      A.map (algebraMap ℤ ℚ) = g.reverse * C g.reverse.leadingCoeff⁻¹ := by
  obtain ⟨f, hgf⟩ := hdiv'
  have hp0 : (polyP n).coeff 0 = 1 := by
    simpa [Nat.centralBinom] using coeff_family false n 0
  have hg0 : g.coeff 0 ≠ 0 := by
    intro hz
    rw [hgf, mul_coeff_zero, hz, zero_mul] at hp0
    norm_num at hp0
  let F : ℤ[X] := ∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i
  have hFm : F.Monic := reciprocal_monic n
  have hFmap : F.map (algebraMap ℤ ℚ) = (polyP n).reverse := reciprocal_map n
  have hdiv : g.reverse ∣ F.map (algebraMap ℤ ℚ) := by
    rw [hFmap, hgf, reverse_mul_of_domain]
    exact dvd_mul_right _ _
  have hgr0 : g.reverse ≠ 0 := fun h => hg0 (by rw [reverse_eq_zero.mp h, coeff_zero])
  have hc : g.reverse.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hgr0
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hFm hdiv
  have hAmap : A.map (algebraMap ℤ ℚ) = g.reverse * C g.reverse.leadingCoeff⁻¹ := by
    calc
      _ = (A.map (algebraMap ℤ ℚ) * C g.reverse.leadingCoeff) * C g.reverse.leadingCoeff⁻¹ := by
        rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
      _ = _ := by rw [hA]
  have hAm : A.Monic := ((IsFractionRing.injective ℤ ℚ).monic_map_iff).mpr
    (hAmap ▸ monic_mul_leadingCoeff_inv hgr0)
  have hdivMap : A.map (algebraMap ℤ ℚ) ∣ F.map (algebraMap ℤ ℚ) := by
    obtain ⟨Q, hQ⟩ := hdiv
    rw [hAmap]
    refine ⟨C g.reverse.leadingCoeff * Q, ?_⟩
    rw [← mul_assoc, mul_assoc g.reverse, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one, hQ]
  have hzero : (F %ₘ A).map (algebraMap ℤ ℚ) = 0 := by
    rw [map_modByMonic _ hAm, modByMonic_eq_zero_iff_dvd (hAm.map _)]
    exact hdivMap
  have hdvd : A ∣ F := (modByMonic_eq_zero_iff_dvd hAm).mp
    ((Polynomial.map_eq_zero_iff (IsFractionRing.injective ℤ ℚ)).mp hzero)
  have hdeg : A.natDegree = g.natDegree := by
    rw [← hAm.natDegree_map (algebraMap ℤ ℚ), hAmap,
      natDegree_mul_C (inv_ne_zero hc), reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg0),
      Nat.sub_zero]
  exact ⟨A,hAm,hdvd,hdeg,hAmap⟩

set_option maxHeartbeats 1000000 in
private lemma split_root {P : ℂ[X]} (hm : P.Monic) {r : ℂ} (hr : P.eval r = 0) :
    ∃ Q : ℂ[X], Q.Monic ∧ P = (X - C r) * Q ∧ P.natDegree = Q.natDegree+1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show P.IsRoot r from hr)
  have hX := monic_X_sub_C r
  have hmQ : Q.Monic := by
    have hh := congrArg Polynomial.leadingCoeff hQ
    rw [leadingCoeff_mul, hX.leadingCoeff, one_mul, hm.leadingCoeff] at hh
    exact hh.symm
  refine ⟨Q, hmQ, hQ, ?_⟩
  rw [hQ, hX.natDegree_mul hmQ, natDegree_X_sub_C, add_comm]

set_option maxHeartbeats 1000000 in
private lemma prod_bound (d : ℕ) (P : ℂ[X]) (hm : P.Monic) (hd : P.natDegree = d)
    (hr : ∀ z, P.eval z = 0 → ‖z‖ < 16) : ‖P.eval (-16)‖ ≤ 32^d := by
  induction d generalizing P with
  | zero => simp [eq_one_of_monic_natDegree_zero hm hd]
  | succ d ih =>
    have hp : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
      exact WithBot.coe_lt_coe.mpr (Nat.succ_pos d)
    obtain ⟨r, h⟩ := Complex.exists_root hp
    obtain ⟨Q, hQ, he, hdeg⟩ := split_root hm h
    have hrest := ih Q hQ (by omega) (fun w hw => hr w (by rw [he, eval_mul, hw, mul_zero]))
    have hfirst : ‖(-16 : ℂ)-r‖ ≤ 32 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, Complex.norm_ofNat]
      linarith [hr r h]
    rw [he, eval_mul, eval_sub, eval_X, eval_C, norm_mul, pow_succ']
    exact mul_le_mul hfirst hrest (norm_nonneg _) (by norm_num)

set_option maxHeartbeats 1000000 in
private lemma gap (A : ℤ[X]) (hm : A.Monic)
    (hr : ∀ z, (A.map (algebraMap ℤ ℂ)).eval z = 0 → ‖z‖ < 16)
    (t : ℝ) (ht : 0 < t)
    (ht0 : (A.map (algebraMap ℤ ℂ)).eval (↑((-t)⁻¹) : ℂ) = 0) :
    1 + 1 / (32:ℝ)^A.natDegree ≤ 16*t := by
  let P := A.map (algebraMap ℤ ℂ)
  have ha : P.Monic := hm.map _
  have hdeg : P.natDegree = A.natDegree := hm.natDegree_map _
  have hl : 1 ≤ ‖P.eval (-16)‖ := by
    have he : P.eval (-16) = (↑(A.eval (-16)) : ℂ) := by
      simpa [P] using (eval_map_apply (p := A) (algebraMap ℤ ℂ) (-16))
    have hn : A.eval (-16) ≠ 0 := by
      intro e
      have hbad := hr (-16) (by rw [show A.map (algebraMap ℤ ℂ) = P by rfl, he, e];simp)
      norm_num at hbad
    rw [he, Complex.norm_intCast]
    exact_mod_cast (show (1 : ℤ) ≤ |A.eval (-16)| by have := abs_pos.mpr hn;omega)
  have hlt : 1/t < 16 := by
    simpa [one_div, norm_inv, Real.norm_eq_abs, abs_of_pos ht] using hr _ ht0
  obtain ⟨Q, hQ, hPQ, hd⟩ := split_root ha ht0
  have hb := prod_bound Q.natDegree Q hQ rfl
    (fun w hw => hr w (by change P.eval w = 0; rw [hPQ, eval_mul, hw, mul_zero]))
  have heval : ‖(-16:ℂ) - (↑((-t)⁻¹) : ℂ)‖ = 16-1/t := by
    have e : (-16:ℂ) - (↑((-t)⁻¹) : ℂ) = (↑((-16:ℝ) + 1/t) : ℂ) := by
      push_cast
      simp [one_div]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  rw [hPQ, eval_mul, eval_sub, eval_X, eval_C, norm_mul, heval] at hl
  have hm1 := hl.trans (mul_le_mul_of_nonneg_left hb (by linarith))
  have hm2 := mul_le_mul_of_nonneg_right hm1 (show (0:ℝ) ≤ 32*t by positivity)
  have ht32 : 1 ≤ 32*t := by
    rw [div_lt_iff₀ ht] at hlt
    linarith
  rw [← hdeg, hd, pow_succ]
  field_simp
  have aux : (16-1/t)*32^Q.natDegree*(32*t) = (16*t-1)*32^Q.natDegree*32 := by
    field_simp
  linarith only [hm2, ht32, aux]

end
end CentralSeparation

open CentralSeparation Polynomial in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro n _ g _ _ _ hd t ht he
  obtain ⟨A, hm, ⟨B,hB⟩, hdeg, ham⟩ := reciprocal_divisor hd
  have hr (z : ℂ) (h : (A.map (algebraMap ℤ ℂ)).eval z = 0) : ‖z‖ < 16 := by
    apply root_bound n
    rw [evalF, hB, Polynomial.map_mul, eval_mul, h, zero_mul]
  have hneg : (g.reverse.map (algebraMap ℚ ℝ)).eval ((-t)⁻¹) = 0 := by
    let _ : Invertible (-t) := invertibleOfNonzero (neg_ne_zero.mpr ht.ne')
    rw [eval_map, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff, ← eval_map]
    exact he
  have hr0 : (A.map (algebraMap ℤ ℝ)).eval ((-t)⁻¹) = 0 := by
    have e : (algebraMap ℤ ℝ) = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) := by ext; simp
    rw [e, ← Polynomial.map_map, ham, Polynomial.map_mul, eval_mul, hneg, zero_mul]
  have hc : (A.map (algebraMap ℤ ℂ)).eval (↑((-t)⁻¹) : ℂ) = 0 := by
    have e : algebraMap ℤ ℂ = Complex.ofRealHom.comp (algebraMap ℤ ℝ) := by ext; simp
    rw [e, ← Polynomial.map_map]
    change ((A.map (algebraMap ℤ ℝ)).map Complex.ofRealHom).eval (Complex.ofRealHom ((-t)⁻¹)) = 0
    rw [eval_map_apply, hr0, map_zero]
  rw [← hdeg]
  exact gap A hm hr t ht hc
