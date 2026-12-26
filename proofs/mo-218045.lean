import OMAStatements.S_mo_218045

open OMA.S_mo_218045
open scoped Quaternion



set_option maxHeartbeats 4000000 in
private theorem det_scale (t : ℝ) (X : J27) :
    detJ (jSmul t X) = t ^ 3 * detJ X := by
  rcases X with ⟨⟨a,b,c⟩,u,v,w⟩
  simp [detJ, jSmul, oSmul, oNormSq, hNormSq, oRe, oMul]
  ring

set_option maxHeartbeats 4000000 in
private theorem trace_adj (X : J27) : jTrace X (jAdj X) = 3 * detJ X := by
  rcases X with ⟨⟨a,b,c⟩,u,v,w⟩
  simp [jTrace, jAdj, detJ, oInner, oSub, oConj, oSmul, oNormSq, hNormSq,
    oRe, oMul]
  ring

set_option maxHeartbeats 4000000 in
private theorem diag_scale (l m n : ℝ) (X : J27) :
    detJ (sl3Diag l m n X) = (l*m*n)^2 * detJ X := by
  rcases X with ⟨⟨a,b,c⟩,u,v,w⟩
  simp [detJ, sl3Diag, oSmul, oNormSq, hNormSq, oRe, oMul]
  ring

set_option maxHeartbeats 4000000 in
private theorem cycle_det (X : J27) : detJ (jCycle X) = detJ X := by
  rcases X with ⟨⟨a,b,c⟩,u,v,w⟩
  simp [detJ, jCycle, oRe, oMul]
  ring

set_option maxHeartbeats 4000000 in
private theorem chart_adj (a b : O) :
    jAdj (op2Chart a b) = ((0,0,0),((0,0),(0,0),(0,0))) := by
  simp only [op2Chart, jAdj, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals try apply Prod.ext
  all_goals try apply Quaternion.ext
  all_goals simp [oSub, oSmul, oConj, oNormSq, hNormSq, oMul] <;> ring

set_option maxHeartbeats 4000000 in
private theorem trace_scale (s t : ℝ) (X Y : J27) :
    jTrace (jSmul s X) (jSmul t Y) = s*t*jTrace X Y := by
  simp [jTrace, jSmul, oInner, oSmul]
  ring

set_option maxHeartbeats 4000000 in
private theorem trace_swap (X Y : J27) : jTrace X Y = jTrace Y X := by
  unfold jTrace oInner
  ring

set_option maxHeartbeats 4000000 in
private theorem adj_scale (t : ℝ) (X : J27) :
    jAdj (jSmul t X) = jSmul (t^2) (jAdj X) := by
  rcases X with ⟨⟨a,b,c⟩,u,v,w⟩
  simp only [jAdj, jSmul, oSub, oSmul, oMul, oConj, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | apply Quaternion.ext | skip
  all_goals simp [oNormSq, hNormSq] <;> ring

set_option maxHeartbeats 4000000 in
private theorem smul_one (X : J27) : jSmul 1 X = X := by
  simp [jSmul, oSmul]

set_option maxHeartbeats 4000000 in
private theorem neg_trace_left (X Y : J27) : jTrace (jNeg X) Y = -jTrace X Y := by
  simpa only [jNeg, smul_one, neg_one_mul, mul_one] using trace_scale (-1) 1 X Y

private theorem neg_trace_right (X Y : J27) : jTrace X (jNeg Y) = -jTrace X Y := by
  rw [trace_swap X, neg_trace_left, trace_swap Y]

set_option maxHeartbeats 4000000 in
private theorem aut_det (q : H) (X : J27) (hq : hNormSq q = 1) :
    detJ (jAut q X) = detJ X := by
  have hn : Quaternion.normSq q = 1 := by
    simpa only [Quaternion.normSq_def', hNormSq] using hq
  have hs : star q * q = 1 := by rw [Quaternion.star_mul_self, hn, Quaternion.coe_one]
  let C : H → H := fun x => q * x * star q
  have hm (x y : H) : C x * C y = C (x*y) := by
    change (q*x*star q)*(q*y*star q) = q*(x*y)*star q
    calc
      _ = q*x*(star q*q)*y*star q := by simp only [mul_assoc]
      _ = _ := by rw [hs, mul_one, mul_assoc q x y]
  have ha (x y : H) : C x + C y = C (x+y) := by simp [C, mul_add, add_mul]
  have hb (x y : H) : C x - C y = C (x-y) := by simp [C, mul_sub, sub_mul]
  have hc (x : H) : star (C x) = C (star x) := by
    simp [C, star_mul, mul_assoc]
  have hr (x : H) : (C x).re = x.re := by
    have e (a b : H) : (a*b).re = (b*a).re := by simp <;> ring
    change (q*x*star q).re = x.re
    rw [e (q*x) (star q), ← mul_assoc, hs, one_mul]
  have hN (x : H) : hNormSq (C x) = hNormSq x := by
    unfold hNormSq
    simp only [← Quaternion.normSq_def', C, map_mul, Quaternion.normSq_star, hn, one_mul, mul_one]
  have hO (x y : O) : oMul (oInnerAut q x) (oInnerAut q y) = oInnerAut q (oMul x y) := by
    change (C x.1 * C y.1 - star (C y.2) * C x.2, C y.2 * C x.1 + C x.2 * star (C y.1)) =
      (C (x.1*y.1-star y.2*x.2), C (y.2*x.1+x.2*star y.1))
    rw [hc, hc, hm, hm, hm, hm, ha, hb]
  rcases X with ⟨⟨a,b,c⟩,u,v,w⟩
  simp only [jAut, detJ, hO, oNormSq, oRe]
  change a*b*c-a*(hNormSq (C u.1)+hNormSq (C u.2))-
    b*(hNormSq (C v.1)+hNormSq (C v.2))-c*(hNormSq (C w.1)+hNormSq (C w.2))+
    2*(C (oMul (oMul w u) v).1).re = _
  simp only [hN, hr]

private theorem adj_zero_det (X : J27)
    (h : jAdj X = ((0,0,0),((0,0),(0,0),(0,0)))) : detJ X = 0 := by
  have e := trace_adj X
  rw [h] at e
  simp [jTrace, oInner] at e
  linarith

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_218045.main := by
  refine ⟨?_, det_scale, trace_adj, adj_zero_det, ?_, cycle_det, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [J27, F56, O, H, Module.finrank_prod, Quaternion.finrank_eq_four]
  · intro l m n X h
    rw [diag_scale, h]
    ring
  · exact aut_det
  · intro a b
    exact ⟨chart_adj a b, adj_zero_det _ (chart_adj a b)⟩
  · rintro t ⟨a,b,X,Y⟩
    simp only [cartanQ, fSmul, det_scale, adj_scale, trace_scale]
    ring
  · rintro ⟨a,b,X,Y⟩ ⟨a',b',X',Y'⟩
    constructor
    · simp only [fOmega, fSymp, neg_trace_left, neg_trace_right]
      ring
    · simp only [cartanQ, fSymp, neg_trace_right, jNeg, det_scale, adj_scale]
      norm_num
      rw [smul_one, show jTrace Y (jSmul (-1) X) = -jTrace Y X from neg_trace_right Y X,
        trace_swap Y X, trace_swap (jAdj Y) (jAdj X)]
      ring
  · rintro t ⟨a,b,X,Y⟩ ht
    simp only [cartanQ, fTorus, det_scale, adj_scale, trace_scale]
    field_simp
    <;> ring
  · constructor
    · norm_num [cartanQ, detJ, jTrace, jAdj, oInner, oNormSq, hNormSq, oMul,
        oRe, oSub, oConj, oSmul]
    · intro a b
      simp [cartanQ, chart_adj, jTrace, oInner]
