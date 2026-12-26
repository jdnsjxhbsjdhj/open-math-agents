import OMAStatements.S_mo_435648
import Mathlib

namespace OMA_H_S
open Real

lemma dlam (z lam : ℝ) (h : lam ≠ 0) :
    HasDerivAt (fun l => l * cosh (z / l)) (cosh (z/lam) - z/lam * sinh (z/lam)) lam :=
  ((hasDerivAt_id' lam).mul ((hasDerivAt_const lam z).fun_div (hasDerivAt_id' lam) h).cosh).congr_deriv
    (by field_simp; ring)

lemma tmono : StrictMonoOn (fun u => u * sinh u - cosh u) (Set.Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (by fun_prop)
    (fun x _ => (((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub (hasDerivAt_cosh x)).hasDerivWithinAt)
    fun x hx => by rw [interior_Ici] at hx; linarith [mul_pos hx (cosh_pos x)]

lemma teq (u : ℝ) : u * tanh u = 1 ↔ u * sinh u - cosh u = 0 := by
  rw [tanh_eq_sinh_div_cosh, mul_div_assoc', div_eq_one_iff_eq (cosh_pos u).ne', sub_eq_zero]

lemma anti (u0 z : ℝ) (h0 : 0 < u0) (h : u0 * tanh u0 = 1) (hz : u0 ≤ z) :
    StrictAntiOn (fun lam : ℝ => lam * cosh (z / lam)) (Set.Ioc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (fun x hx => (dlam z x hx.1.ne').continuousAt.continuousWithinAt) fun x hx => by
    rw [interior_Ioc] at hx
    have : u0 < z / x := by rw [lt_div_iff₀ hx.1]; nlinarith [hx.2]
    have := tmono h0.le (h0.le.trans this.le) this
    rw [(dlam z x hx.1.ne').deriv]
    simp only at this
    linarith [(teq u0).1 h]

lemma lt1 {u0 z lam : ℝ} (h0 : 0 < u0) (h : u0 * tanh u0 = 1) (hz : u0 ≤ |z|)
    (l0 : 0 < lam) (l1 : lam < 1) : cosh z < lam * cosh (z / lam) := by
  have := anti u0 |z| h0 h hz ⟨l0, l1.le⟩ ⟨one_pos, le_rfl⟩ l1
  rw [← cosh_abs (z/lam), abs_div, abs_of_pos l0]
  simpa using this

lemma fmono (lam : ℝ) (l : 0 < lam) :
    StrictMonoOn (fun z => (lam * cosh (z / lam))^2 + z^2) (Set.Ici 0) :=
  fun a (ha : 0 ≤ a) b _ hab => by
  have := cosh_strictMonoOn.monotoneOn (div_nonneg ha l.le) (div_nonneg (ha.trans hab.le) l.le)
    (div_le_div_of_nonneg_right hab.le l.le)
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left this l.le, mul_pos l (cosh_pos (a/lam))]

lemma small (R eps : ℝ) (he : 0 < eps) : ∃ delta : ℝ, 0 < delta ∧
    ∀ lam : ℝ, 0 < lam → lam < delta → R < lam * cosh (eps / lam) := by
  refine ⟨eps^2 / (4 * (|R|+1)), by positivity, fun lam l h => ?_⟩
  have h2 : R < eps^2/(4*lam) := by
    rw [lt_div_iff₀ (by positivity)] at h ⊢
    nlinarith [le_abs_self R]
  have h3 : lam * ((eps/lam)^2/4) = eps^2/(4*lam) := by field_simp
  rw [cosh_eq]
  nlinarith [quadratic_le_exp_of_nonneg (div_pos he l).le, exp_pos (-(eps/lam)), div_pos he l]

end OMA_H_S

open Real OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_435648.main := by
  refine ⟨?_, ?_, fun u0 h0 h z hz => ⟨anti u0 z h0 h hz, fun _ => lt1 h0 h (hz.trans (le_abs_self z))⟩, ?_, ?_⟩
  · intro lam z l r
    have e1 : deriv r = fun w => sinh (w / lam) := funext fun w =>
      (((hasDerivAt_id' w).div_const lam).cosh.const_mul lam |>.congr_deriv (by field_simp)).deriv
    rw [e1, ((hasDerivAt_id' z).div_const lam).sinh.deriv]
    simp only [r]
    exact ⟨by rw [← cosh_sq']; field_simp, le_mul_of_one_le_right l.le (one_le_cosh _),
      fun h => not_not.1 fun hz => by nlinarith [one_lt_cosh.2 (div_ne_zero hz l.ne')],
      fun h => by simp [h]⟩
  · have h1 : 1 * sinh 1 - cosh 1 < 0 := by
      rw [one_mul, sinh_sub_cosh]; linarith [exp_pos (-1:ℝ)]
    have h2 : 0 < 3/2 * sinh (3/2) - cosh (3/2) := by
      rw [sinh_eq, cosh_eq, exp_neg]
      nlinarith [add_one_le_exp (3/2:ℝ), inv_pos.2 (exp_pos (3/2:ℝ)), mul_inv_cancel₀ (exp_pos (3/2:ℝ)).ne']
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo (by norm_num) (f := fun u => u * sinh u - cosh u)
      (by fun_prop) ⟨h1, h2⟩
    exact ⟨u, ⟨hu, (teq u).2 hu0⟩, fun v hv => tmono.injOn (one_pos.trans hv.1.1).le
      (one_pos.trans hu.1).le (((teq v).1 hv.2).trans hu0.symm)⟩
  · intro u0 R hu h hR
    have u00 : 0 < u0 := by linarith [hu.1]
    have gm : StrictMonoOn (fun z => cosh z ^ 2 + z^2) (Set.Ici 0) := by simpa using fmono 1 one_pos
    have gu : cosh u0 ^ 2 + u0^2 < R^2 := by
      have : exp (3/2:ℝ) ^ 2 = exp 1 ^ 3 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
      have := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
      have : cosh u0 ≤ 3 := by
        rw [cosh_eq]
        nlinarith [exp_lt_exp.2 hu.2, exp_pos (3/2:ℝ), exp_lt_one_iff.2 (neg_lt_zero.2 u00)]
      nlinarith [cosh_pos u0, hu.2]
    obtain ⟨z1, hz1, e1⟩ := intermediate_value_Ioo (by linarith [hu.2]) (f := fun z => cosh z ^ 2 + z^2)
      (by fun_prop) ⟨gu, lt_add_of_pos_left _ (pow_pos (cosh_pos R) 2)⟩
    simp only at e1
    have z10 : 0 < z1 := u00.trans hz1.1
    refine ⟨z1, ⟨hz1, e1, fun lam l0 l1 => ⟨?_, fun r z r0 hrz hz => ?_⟩, fun eps he => ?_⟩,
      fun y hy => gm.injOn (u00.trans hy.1.1).le z10.le (hy.2.1.trans e1.symm)⟩
    · have big : R^2 < (lam * cosh (z1/lam))^2 + z1^2 := by
        nlinarith [lt1 u00 h (hz1.1.le.trans (le_abs_self z1)) l0 l1, cosh_pos z1]
      obtain ⟨w, hw, ew⟩ := intermediate_value_Ioo z10.le
        (f := fun z => (lam * cosh (z / lam))^2 + z^2) (by fun_prop) ⟨by simp; nlinarith, big⟩
      exact ⟨w, ⟨⟨hw.1, hw.2.trans hz1.2⟩, ew, hw.2⟩,
        fun y hy => (fmono lam l0).injOn hy.1.1.le hw.1.le (hy.2.1.trans ew.symm)⟩
    · have := gm.monotoneOn z10.le (abs_nonneg z) hz
      simp at this
      nlinarith [cosh_pos z, lt1 u00 h (hz1.1.le.trans hz) l0 l1]
    · obtain ⟨d, d0, hd⟩ := small R eps he
      refine ⟨d, d0, fun lam l0 ld w w0 ew => not_le.1 fun hc => ?_⟩
      have := (fmono lam l0).monotoneOn he.le w0 hc
      simp only [ew] at this
      nlinarith [hd lam l0 ld]
  · intro u0 R z1 M hu h hR hz1 e1 hM hball hin hq
    have u00 : 0 < u0 := by linarith [hu.1]
    let S : Set ℝ := {l | ∀ p ∈ M, √(p 0 ^ 2 + p 1 ^ 2) ≤ l * cosh (p 2 / l)}
    have one : (1:ℝ) ∈ S := fun p hp => by simpa using (hin p hp).le
    obtain ⟨q, hqM, hq2, hqr⟩ := hq
    have lb : ∀ l ∈ S, √(q 0 ^ 2 + q 1 ^ 2) ≤ l := fun l hl => by simpa [hq2] using hl q hqM
    have bdd : BddBelow S := ⟨_, lb⟩
    let m := sInf S
    have m0 : 0 < m := hqr.trans_le (le_csInf ⟨1, one⟩ lb)
    have m1 : m ≤ 1 := csInf_le bdd one
    have mS : ∀ p ∈ M, √(p 0 ^ 2 + p 1 ^ 2) ≤ m * cosh (p 2 / m) := fun p hp =>
      ContinuousWithinAt.closure_le (csInf_mem_closure ⟨1, one⟩ bdd) continuousWithinAt_const
        (dlam (p 2) m m0.ne').continuousAt.continuousWithinAt fun l hl => hl p hp
    obtain ⟨p0, p0M, hp0⟩ : ∃ p ∈ M, √(p 0 ^ 2 + p 1 ^ 2) = m * cosh (p 2 / m) := by
      by_contra! hc
      have key : ∀ᶠ l in nhds m, ∀ p ∈ M, √(p 0 ^ 2 + p 1 ^ 2) < l * cosh (p 2 / l) :=
        hM.eventually_forall_of_forall_eventually fun p hp => ContinuousAt.eventually_lt
          (by fun_prop) (by fun_prop (disch := exact m0.ne')) ((mS p hp).lt_of_ne (hc p hp))
      obtain ⟨l, lm, hl⟩ := key.exists_lt
      exact (csInf_le bdd fun p hp => (hl p hp).le).not_gt lm
    have mlt : m < 1 := m1.lt_of_ne fun e => (hin p0 p0M).ne (by simpa [e] using hp0)
    exact ⟨m, p0, m0, mlt, p0M, mS, hp0, fun _ => not_le.1 fun hc => by
      linarith [hin p0 p0M, lt1 u00 h (hz1.1.le.trans hc) m0 mlt]⟩
