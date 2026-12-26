import OMAStatements.S_mo_220886
import Mathlib

namespace OMA.P_mo_220886

open OMA.S_mo_220886

end OMA.P_mo_220886

open OMA.P_mo_220886 OMA.S_mo_220886 in
theorem OMA.solution : type_of% @OMA.S_mo_220886.main := by
  intro z w p u v x t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold normSq3 hopfMap
    have hns : (z.1 * starRingEnd ℂ z.2).re ^ 2 + (z.1 * starRingEnd ℂ z.2).im ^ 2 =
        Complex.normSq z.1 * Complex.normSq z.2 := by
      have := Complex.normSq_mul z.1 (starRingEnd ℂ z.2)
      rw [Complex.normSq_conj] at this
      rw [← this, Complex.normSq_apply]; ring
    nlinarith [hns]
  · intro ht
    unfold hopfMap
    have hprod : (t * z.1) * starRingEnd ℂ (t * z.2) = z.1 * starRingEnd ℂ z.2 := by
      rw [map_mul]
      calc t * z.1 * (starRingEnd ℂ t * starRingEnd ℂ z.2)
          = (t * starRingEnd ℂ t) * (z.1 * starRingEnd ℂ z.2) := by ring
        _ = (Complex.normSq t : ℂ) * (z.1 * starRingEnd ℂ z.2) := by
              rw [Complex.mul_conj]
        _ = z.1 * starRingEnd ℂ z.2 := by rw [ht]; simp
    have h1 : Complex.normSq (t * z.1) = Complex.normSq z.1 := by
      rw [Complex.normSq_mul, ht, one_mul]
    have h2 : Complex.normSq (t * z.2) = Complex.normSq z.2 := by
      rw [Complex.normSq_mul, ht, one_mul]
    simp only [hprod, h1, h2]
  · intro hz hw
    constructor
    · intro heq
      unfold hopfMap at heq
      have hre : (z.1 * starRingEnd ℂ z.2).re = (w.1 * starRingEnd ℂ w.2).re := by
        have := congrArg Prod.fst heq; linarith
      have him : (z.1 * starRingEnd ℂ z.2).im = (w.1 * starRingEnd ℂ w.2).im := by
        have := congrArg (fun q => q.2.1) heq; linarith
      have hdiff : Complex.normSq z.1 - Complex.normSq z.2 =
          Complex.normSq w.1 - Complex.normSq w.2 := congrArg (fun q => q.2.2) heq
      have hprod : z.1 * starRingEnd ℂ z.2 = w.1 * starRingEnd ℂ w.2 := Complex.ext hre him
      have hn1 : Complex.normSq z.1 = Complex.normSq w.1 := by linarith
      have hn2 : Complex.normSq z.2 = Complex.normSq w.2 := by linarith
      by_cases hz1 : z.1 = 0
      · have hw1 : w.1 = 0 := by
          rw [hz1, Complex.normSq_zero] at hn1
          exact Complex.normSq_eq_zero.mp hn1.symm
        have hz2ne : z.2 ≠ 0 := by
          intro h2; rw [hz1, h2, Complex.normSq_zero] at hz; norm_num at hz
        refine ⟨w.2 / z.2, ?_, ?_, ?_⟩
        · rw [Complex.normSq_div, hn2]
          have : Complex.normSq w.2 ≠ 0 := by
            rw [← hn2]; exact (Complex.normSq_pos.mpr hz2ne).ne'
          exact div_self this
        · simp [hz1, hw1]
        · exact (div_mul_cancel₀ w.2 hz2ne).symm
      · refine ⟨w.1 / z.1, ?_, ?_, ?_⟩
        · rw [Complex.normSq_div, hn1]
          have : Complex.normSq w.1 ≠ 0 := by
            rw [← hn1]; exact (Complex.normSq_pos.mpr hz1).ne'
          exact div_self this
        · exact (div_mul_cancel₀ w.1 hz1).symm
        · have hconj_eq : starRingEnd ℂ z.2 = (w.1 / z.1) * starRingEnd ℂ w.2 := by
            have hz1c : z.1 ≠ 0 := hz1
            field_simp [hz1c]
            linear_combination hprod
          have hconj_w2 := congrArg (starRingEnd ℂ) hconj_eq
          simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul] at hconj_w2
          have hunit : starRingEnd ℂ (w.1 / z.1) * (w.1 / z.1) = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_div, hn1,
              div_self ((Complex.normSq_pos.mpr hz1).ne' |> fun h => by rwa [hn1] at h)]
            simp
          calc w.2 = 1 * w.2 := (one_mul _).symm
            _ = (w.1 / z.1) * starRingEnd ℂ (w.1 / z.1) * w.2 := by
                  rw [mul_comm (w.1 / z.1), hunit]
            _ = (w.1 / z.1) * (starRingEnd ℂ (w.1 / z.1) * w.2) := by ring
            _ = (w.1 / z.1) * z.2 := by rw [← hconj_w2]
    · rintro ⟨a, ha, hw1, hw2⟩
      have he : w = (a * z.1, a * z.2) := Prod.ext hw1 hw2
      rw [he]
      unfold hopfMap
      have hprod : (a * z.1) * starRingEnd ℂ (a * z.2) = z.1 * starRingEnd ℂ z.2 := by
        rw [map_mul]
        calc a * z.1 * (starRingEnd ℂ a * starRingEnd ℂ z.2)
            = (a * starRingEnd ℂ a) * (z.1 * starRingEnd ℂ z.2) := by ring
          _ = (Complex.normSq a : ℂ) * (z.1 * starRingEnd ℂ z.2) := by rw [Complex.mul_conj]
          _ = z.1 * starRingEnd ℂ z.2 := by rw [ha]; simp
      have h1 : Complex.normSq (a * z.1) = Complex.normSq z.1 := by
        rw [Complex.normSq_mul, ha, one_mul]
      have h2 : Complex.normSq (a * z.2) = Complex.normSq z.2 := by
        rw [Complex.normSq_mul, ha, one_mul]
      simp only [hprod, h1, h2]
  · intro hp
    unfold normSq3 at hp
    by_cases hnorth : p.2.2 = -1
    · have hx0 : p.1 = 0 := by nlinarith
      have hy0 : p.2.1 = 0 := by nlinarith
      refine ⟨(0, 1), by simp, ?_⟩
      unfold hopfMap
      exact Prod.ext (by simp [hx0]) (Prod.ext (by simp [hy0]) (by simp [hnorth]))
    · have hpos : 0 < 1 + p.2.2 := by
        have hge : -1 ≤ p.2.2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
        have hgt : -1 < p.2.2 := lt_of_le_of_ne hge (Ne.symm hnorth)
        linarith
      let r : ℝ := Real.sqrt ((1 + p.2.2) / 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = (1 + p.2.2) / 2 := Real.sq_sqrt (by positivity)
      let q1 : ℂ := (r : ℂ)
      let q2 : ℂ := ⟨p.1 / (2 * r), -p.2.1 / (2 * r)⟩
      have hq1_ns : Complex.normSq q1 = (1 + p.2.2) / 2 := by
        rw [Complex.normSq_ofReal, ← sq, hr_sq]
      have hq2_ns : Complex.normSq q2 = (1 - p.2.2) / 2 := by
        rw [Complex.normSq_apply]
        dsimp only [q2]
        have hxy : p.1 ^ 2 + p.2.1 ^ 2 = (1 - p.2.2) * (1 + p.2.2) := by nlinarith
        field_simp [ne_of_gt hr_pos]
        nlinarith [hr_sq, hxy]
      refine ⟨(q1, q2), by linarith, ?_⟩
      unfold hopfMap
      have hmul : q1 * starRingEnd ℂ q2 = ⟨p.1 / 2, p.2.1 / 2⟩ := by
        dsimp only [q1, q2]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> field_simp [ne_of_gt hr_pos]
      rw [hmul, hq1_ns, hq2_ns]
      exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by ring))
  · funext i; fin_cases i <;> simp [cross3] <;> ring
  · funext i; fin_cases i <;> simp [cross3] <;> ring
  · simp [dot3, cross3]; ring
  · constructor <;> (simp [dot3, cross3]; ring)
