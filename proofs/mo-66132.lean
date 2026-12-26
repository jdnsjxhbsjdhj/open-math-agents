import OMAStatements.S_mo_66132

open PowerSeries OMA.S_mo_66132

namespace P66132

/-- The first seven coefficients of a power series. -/
def Vals (f : ℚ⟦X⟧) (a0 a1 a2 a3 a4 a5 a6 : ℚ) : Prop :=
  coeff 0 f = a0 ∧ coeff 1 f = a1 ∧ coeff 2 f = a2 ∧ coeff 3 f = a3 ∧ coeff 4 f = a4 ∧
    coeff 5 f = a5 ∧ coeff 6 f = a6

section rules
variable {f h : ℚ⟦X⟧} {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6 : ℚ}

lemma mul_coeffs (f h : ℚ⟦X⟧) (n : ℕ) :
    coeff n (f * h) = ∑ i ∈ Finset.range (n + 1), coeff i f * coeff (n - i) h := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma mul_vals (hf : Vals f a0 a1 a2 a3 a4 a5 a6) (hh : Vals h b0 b1 b2 b3 b4 b5 b6)
    (h0 : a0 * b0 = c0) (h1 : a0 * b1 + a1 * b0 = c1) (h2 : a0 * b2 + a1 * b1 + a2 * b0 = c2)
    (h3 : a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 = c3)
    (h4 : a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 = c4)
    (h5 : a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 = c5)
    (h6 : a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0 = c6) :
    Vals (f * h) c0 c1 c2 c3 c4 c5 c6 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hf
  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [mul_coeffs] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Nat.reduceSub, *]

lemma inv_vals (hf : Vals f a0 a1 a2 a3 a4 a5 a6) (ha : a0 = 1) (h0 : c0 = 1)
    (h1 : c1 + a1 * c0 = 0) (h2 : c2 + a1 * c1 + a2 * c0 = 0)
    (h3 : c3 + a1 * c2 + a2 * c1 + a3 * c0 = 0)
    (h4 : c4 + a1 * c3 + a2 * c2 + a3 * c1 + a4 * c0 = 0)
    (h5 : c5 + a1 * c4 + a2 * c3 + a3 * c2 + a4 * c1 + a5 * c0 = 0)
    (h6 : c6 + a1 * c5 + a2 * c4 + a3 * c3 + a4 * c2 + a5 * c1 + a6 * c0 = 0) :
    Vals f⁻¹ c0 c1 c2 c3 c4 c5 c6 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hf
  have hne : constantCoeff f ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, p0, ha]; exact one_ne_zero
  have hm := PowerSeries.mul_inv_cancel f hne
  have e : ∀ n, ∑ i ∈ Finset.range (n + 1), coeff i f * coeff (n - i) f⁻¹ =
      if n = 0 then 1 else 0 := by
    intro n; rw [← mul_coeffs, hm, coeff_one]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, p0, p1, p2, p3, p4, p5, p6, ha, one_mul, if_true, OfNat.ofNat_ne_zero,
    one_ne_zero, if_false] at e0 e1 e2 e3 e4 e5 e6
  have r0 : coeff 0 f⁻¹ = c0 := by rw [e0, h0]
  rw [r0] at e1 e2 e3 e4 e5 e6
  have r1 : coeff 1 f⁻¹ = c1 := by linear_combination e1 - h1
  rw [r1] at e2 e3 e4 e5 e6
  have r2 : coeff 2 f⁻¹ = c2 := by linear_combination e2 - h2
  rw [r2] at e3 e4 e5 e6
  have r3 : coeff 3 f⁻¹ = c3 := by linear_combination e3 - h3
  rw [r3] at e4 e5 e6
  have r4 : coeff 4 f⁻¹ = c4 := by linear_combination e4 - h4
  rw [r4] at e5 e6
  have r5 : coeff 5 f⁻¹ = c5 := by linear_combination e5 - h5
  rw [r5] at e6
  have r6 : coeff 6 f⁻¹ = c6 := by linear_combination e6 - h6
  exact ⟨r0, r1, r2, r3, r4, r5, r6⟩

lemma theta_vals (hf : Vals f a0 a1 a2 a3 a4 a5 a6)
    (h0 : 0 * a0 = c0) (h1 : 1 * a1 = c1) (h2 : 2 * a2 = c2) (h3 : 3 * a3 = c3)
    (h4 : 4 * a4 = c4) (h5 : 5 * a5 = c5) (h6 : 6 * a6 = c6) :
    Vals (theta f) c0 c1 c2 c3 c4 c5 c6 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [theta, coeff_mk] <;> push_cast <;> simp only [*]

lemma X_vals (hf : Vals f a0 a1 a2 a3 a4 a5 a6) : Vals (X * f) 0 a0 a1 a2 a3 a4 a5 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact (coeff_succ_X_mul 0 f).trans p0
  · exact (coeff_succ_X_mul 1 f).trans p1
  · exact (coeff_succ_X_mul 2 f).trans p2
  · exact (coeff_succ_X_mul 3 f).trans p3
  · exact (coeff_succ_X_mul 4 f).trans p4
  · exact (coeff_succ_X_mul 5 f).trans p5

lemma comp_vals {q : ℚ⟦X⟧} {a : ℕ → ℚ} {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 r1 r2 r3 r4 r5 r6
      s1 s2 s3 s4 s5 s6 t1 t2 t3 t4 t5 t6 u1 u2 u3 u4 u5 u6 p0 q0 r0 s0 t0 u0 : ℚ}
    (h1 : Vals q p0 p1 p2 p3 p4 p5 p6) (h2 : Vals (q ^ 2) q0 q1 q2 q3 q4 q5 q6)
    (h3 : Vals (q ^ 3) r0 r1 r2 r3 r4 r5 r6) (h4 : Vals (q ^ 4) s0 s1 s2 s3 s4 s5 s6)
    (h5 : Vals (q ^ 5) t0 t1 t2 t3 t4 t5 t6) (h6 : Vals (q ^ 6) u0 u1 u2 u3 u4 u5 u6)
    (e0 : a 0 = c0) (e1 : a 1 * p1 = c1) (e2 : a 1 * p2 + a 2 * q2 = c2)
    (e3 : a 1 * p3 + a 2 * q3 + a 3 * r3 = c3)
    (e4 : a 1 * p4 + a 2 * q4 + a 3 * r4 + a 4 * s4 = c4)
    (e5 : a 1 * p5 + a 2 * q5 + a 3 * r5 + a 4 * s5 + a 5 * t5 = c5)
    (e6 : a 1 * p6 + a 2 * q6 + a 3 * r6 + a 4 * s6 + a 5 * t6 + a 6 * u6 = c6) :
    Vals (compose a q) c0 c1 c2 c3 c4 c5 c6 := by
  obtain ⟨-, x1, x2, x3, x4, x5, x6⟩ := h1
  obtain ⟨-, -, y2, y3, y4, y5, y6⟩ := h2
  obtain ⟨-, -, -, z3, z4, z5, z6⟩ := h3
  obtain ⟨-, -, -, -, w4, w5, w6⟩ := h4
  obtain ⟨-, -, -, -, -, v5, v6⟩ := h5
  obtain ⟨-, -, -, -, -, -, o6⟩ := h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [compose, coeff_mk] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      coeff_one, if_true, OfNat.ofNat_ne_zero, one_ne_zero, if_false, mul_zero, mul_one, *]

lemma vals_uniq (hf : Vals f a0 a1 a2 a3 a4 a5 a6) (hf' : Vals f b0 b1 b2 b3 b4 b5 b6) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hf
  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hf'
  exact ⟨p0.symm.trans q0, p1.symm.trans q1, p2.symm.trans q2, p3.symm.trans q3,
    p4.symm.trans q4, p5.symm.trans q5, p6.symm.trans q6⟩

end rules

lemma vI0 : Vals I0 1 120 113400 168168000 305540235000 623360743125120 1370874167589326400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [I0, coeff_mk] <;> norm_num [Nat.factorial]

lemma vI1 : Vals I1 0 770 810225 (3745679000/3) (4627120640625/2) 4776890809748904 10589914735183563780 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [I1, coeff_mk] <;>
    norm_num [Nat.factorial, harmonic, Finset.sum_range_succ]

lemma vI0i : Vals I0⁻¹ 1 (-120) (-99000) (-142680000) (-257011875000) (-523025945925120) (-1149919924773297600) := by
  exact inv_vals vI0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vg : Vals g 0 770 717825 (3225308000/3) (3947314570625/2) 4062154117561404 8998533448278540400 := by
  exact mul_vals vI1 vI0i (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vg2 : Vals (g ^ 2) 0 0 592900 1105450500 (6512792511875/3) 4582903362781250 (92205397499195075065/9) := by
  rw [pow_two]
  exact mul_vals vg vg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vg3 : Vals (g ^ 3) 0 0 0 456533000 1276795327500 3102565120943750 7445838202500234375 := by
  rw [pow_succ]
  exact mul_vals vg2 vg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vg4 : Vals (g ^ 4) 0 0 0 0 351530410000 1310843202900000 (11388931784432125000/3) := by
  rw [pow_succ]
  exact mul_vals vg3 vg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vg5 : Vals (g ^ 5) 0 0 0 0 0 270678415700000 1261686582791250000 := by
  rw [pow_succ]
  exact mul_vals vg4 vg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vg6 : Vals (g ^ 6) 0 0 0 0 0 0 208422380089000000 := by
  rw [pow_succ]
  exact mul_vals vg5 vg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vE : Vals (compose (fun r => 1 / (r.factorial : ℚ)) g) 1 770 1014275 1703916750 3286569025625 6927574106027654 15531011703818802730 := by
  exact comp_vals vg vg2 vg3 vg4 vg5 vg6 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])

lemma vQ : Vals Q 0 1 770 1014275 1703916750 3286569025625 6927574106027654 := by
  exact X_vals vE

lemma vQ2 : Vals (Q ^ 2) 0 0 1 1540 2621450 4969817000 10225923621875 := by
  rw [pow_two]
  exact mul_vals vQ vQ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vQ3 : Vals (Q ^ 3) 0 0 0 1 2310 4821525 10254233750 := by
  rw [pow_succ]
  exact mul_vals vQ2 vQ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vQ4 : Vals (Q ^ 4) 0 0 0 0 1 3080 7614500 := by
  rw [pow_succ]
  exact mul_vals vQ3 vQ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vQ5 : Vals (Q ^ 5) 0 0 0 0 0 1 3850 := by
  rw [pow_succ]
  exact mul_vals vQ4 vQ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vQ6 : Vals (Q ^ 6) 0 0 0 0 0 0 1 := by
  rw [pow_succ]
  exact mul_vals vQ5 vQ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vd : Vals disc 1 (-3125) 0 0 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [disc, coeff_X, coeff_one]

lemma vtg : Vals (theta g) 0 770 1435650 3225308000 7894629141250 20310770587807020 53991200689671242400 := by
  exact theta_vals vg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vJ : Vals jac 1 770 1435650 3225308000 7894629141250 20310770587807020 53991200689671242400 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := vtg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [jac, map_add, coeff_one, *] <;> norm_num

lemma vJ2 : Vals (jac ^ 2) 1 1540 3464200 8661517000 22817323525000 62040096913539040 172331448432700420600 := by
  rw [pow_two]
  exact mul_vals vJ vJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vJ3 : Vals (jac ^ 3) 1 2310 6085650 16765160000 47321673806250 135685954347771060 393414435313040034600 := by
  rw [pow_succ]
  exact mul_vals vJ2 vJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vI02 : Vals (I0 ^ 2) 1 240 241200 363552000 664300350000 1358191645050240 2988931915050681600 := by
  rw [pow_two]
  exact mul_vals vI0 vI0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vA : Vals (I0 ^ 2 * disc) 1 (-2885) (-508800) (-390198000) (-471799650000) (-717746948699760) (-1255416975731318400) := by
  exact mul_vals vI02 vd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vB : Vals (I0 ^ 2 * disc * jac ^ 3) 1 (-575) (-1087500) (-2357466250) (-5515348543750) (-13549400590159950) (-34443162481829737500) := by
  exact mul_vals vA vJ3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vBi : Vals (I0 ^ 2 * disc * jac ^ 3)⁻¹ 1 575 1418125 3798200625 10597067934375 30287765070550575 87949427553142976875 := by
  exact inv_vals vB (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vY : Vals yukawa 5 2875 7090625 18991003125 52985339671875 151438825352752875 439747137765714884375 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := vBi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [yukawa, coeff_C_mul, *] <;> norm_num

lemma vtI : Vals (theta I0) 0 120 226800 504504000 1222160940000 3116803715625600 8225245005535958400 := by
  exact theta_vals vI0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vx1 : Vals (theta I0 * I0⁻¹) 0 120 212400 465408000 1122045660000 2856997257825600 7537198589119872000 := by
  exact mul_vals vtI vI0i (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vtd : Vals (theta disc) 0 (-3125) 0 0 0 0 0 := by
  exact theta_vals vd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vdi : Vals disc⁻¹ 1 3125 9765625 30517578125 95367431640625 298023223876953125 931322574615478515625 := by
  exact inv_vals vd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vx2 : Vals (theta disc * disc⁻¹) 0 (-3125) (-9765625) (-30517578125) (-95367431640625) (-298023223876953125) (-931322574615478515625) := by
  exact mul_vals vtd vdi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vtJ : Vals (theta jac) 0 770 2871300 9675924000 31578516565000 101553852939035100 323947204138027454400 := by
  exact theta_vals vJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vJi : Vals jac⁻¹ 1 (-770) (-842750) (-1470940000) (-3068624143750) (-7039182230357020) (-17128833509401806600) := by
  exact inv_vals vJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vx3 : Vals (theta jac * jac⁻¹) 0 770 2278400 6816105500 20575643210000 62497659620297600 190674128069932397000 := by
  exact mul_vals vtJ vJi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma vT : Vals thetaF1 0 (2875/12) (5648875/12) (12543053125/12) (30145639071875/12) (76538870879968625/12) (202445198386801065625/12) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := vtg
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := vx1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := vx2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := vx3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [thetaF1, map_sub, coeff_C_mul, *] <;> norm_num

section triangular

/-- Solution of a triangular system. -/
noncomputable def sol (c : ℕ → ℕ → ℚ) (y : ℕ → ℚ) : ℕ → ℚ
  | m => (y m - ∑ r : Fin m, c m r * sol c y r) / c m m
termination_by m => m
decreasing_by exact r.2

lemma sol_eq (c : ℕ → ℕ → ℚ) (y : ℕ → ℚ) (m : ℕ) :
    sol c y m = (y m - ∑ r : Fin m, c m r * sol c y r) / c m m := by
  rw [sol]

lemma triangular (c : ℕ → ℕ → ℚ) (hc : ∀ m, c m m ≠ 0) (y : ℕ → ℚ) :
    ∃! x : ℕ → ℚ, ∀ m, ∑ r ∈ Finset.range (m + 1), c m r * x r = y m := by
  refine ⟨sol c y, fun m => ?_, fun x hx => ?_⟩
  · rw [Finset.sum_range_succ]
    rw [sol_eq c y m, Finset.sum_range (fun r => c m r * sol c y r), mul_div_cancel₀ _ (hc m)]
    ring
  · funext m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h := hx m
      rw [Finset.sum_range_succ, Finset.sum_range (fun r => c m r * x r)] at h
      rw [sol_eq, eq_div_iff (hc m), ← h, Finset.sum_congr rfl fun (r : Fin m) _ => by rw [ih r r.2]]
      ring

lemma compose_uniq (f : ℚ⟦X⟧) : ∃! a : ℕ → ℚ, compose a Q = f := by
  have hE : constantCoeff (compose (fun r => 1 / (r.factorial : ℚ)) g) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact vE.1
  have hQ : ∀ m, coeff m (Q ^ m) ≠ 0 := by
    intro m
    rw [Q, mul_pow]
    have := coeff_X_pow_mul (compose (fun r => 1 / (r.factorial : ℚ)) g ^ m) m 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_constantCoeff_apply, map_pow, hE, one_pow]
    exact one_ne_zero
  obtain ⟨a, ha, hu⟩ := triangular (fun m r => coeff m (Q ^ r)) hQ fun m => coeff m f
  have key : ∀ a : ℕ → ℚ, compose a Q = f ↔
      ∀ m, ∑ r ∈ Finset.range (m + 1), coeff m (Q ^ r) * a r = coeff m f := by
    intro a
    rw [PowerSeries.ext_iff]
    refine forall_congr' fun m => ?_
    rw [compose, coeff_mk]
    simp only [mul_comm]
  exact ⟨a, (key a).2 ha, fun b hb => hu b ((key b).1 hb)⟩

lemma divisor_uniq (w : ℕ → ℕ → ℚ) (hw : ∀ m, 1 ≤ m → w m m ≠ 0) (b : ℕ → ℚ) :
    ∃! x : ℕ → ℚ, x 0 = 0 ∧ ∀ m, 1 ≤ m → ∑ d ∈ m.divisors, x d * w m d = b m := by
  obtain ⟨x, hx, hu⟩ := triangular
    (fun m r => if m = 0 then 1 else if r ∈ m.divisors then w m r else 0)
    (fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp
      · simpa [h.ne'] using hw m h) fun m => if m = 0 then 0 else b m
  have key : ∀ x : ℕ → ℚ, (x 0 = 0 ∧ ∀ m, 1 ≤ m → ∑ d ∈ m.divisors, x d * w m d = b m) ↔
      ∀ m, ∑ r ∈ Finset.range (m + 1), (if m = 0 then 1 else if r ∈ m.divisors then w m r else 0) *
        x r = if m = 0 then 0 else b m := by
    intro x
    have hs : ∀ m, 1 ≤ m → ∑ r ∈ Finset.range (m + 1),
        (if m = 0 then 1 else if r ∈ m.divisors then w m r else 0) * x r =
          ∑ d ∈ m.divisors, x d * w m d := by
      intro m hm
      have hsub : m.divisors ⊆ Finset.range (m + 1) := fun d hd =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.divisor_le hd))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [if_neg (by omega), if_pos hd, mul_comm]
      · intro d _ hd
        rw [if_neg (by omega), if_neg hd, zero_mul]
    constructor
    · rintro ⟨h0, h⟩ m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [h0]
      · rw [hs m hm, if_neg (by omega), h m hm]
    · intro h
      refine ⟨by simpa using h 0, fun m hm => ?_⟩
      rw [← hs m hm, h m, if_neg (by omega)]
  exact ⟨x, (key x).2 hx, fun z hz => hu z ((key z).1 hz)⟩

end triangular

theorem recipe_uniq : ∃! n : (ℕ → ℚ) × (ℕ → ℚ), Recipe n.1 n.2 := by
  obtain ⟨a, ha, hau⟩ := compose_uniq yukawa
  obtain ⟨b, hb, hbu⟩ := compose_uniq (mk fun m => coeff m thetaF1 / m)
  have h0 : ∀ (a : ℕ → ℚ) (q : ℚ⟦X⟧), coeff 0 (compose a q) = a 0 := by
    intro a q; rw [compose, coeff_mk]; simp
  have ha0 : a 0 = 5 := by rw [← h0 a Q, ha]; exact vY.1
  have hb0 : b 0 = 0 := by rw [← h0 b Q, hb, coeff_mk]; simp
  obtain ⟨x, ⟨hx0, hx⟩, hxu⟩ := divisor_uniq (fun _ d => (d : ℚ) ^ 3)
    (fun m hm => by positivity) a
  obtain ⟨y, ⟨hy0, hy⟩, hyu⟩ := divisor_uniq
    (fun m d => (∑ e ∈ (m / d).divisors, (e : ℚ)) / ((m / d : ℕ) : ℚ))
    (fun m hm => by simp [Nat.div_self hm])
    (fun m => b m - ∑ d ∈ m.divisors, x d / 12 / ((m / d : ℕ) : ℚ))
  have k0 : ∀ n0 : ℕ → ℚ, compose (coeff0 n0) Q = yukawa ↔
      ∀ m, 1 ≤ m → ∑ d ∈ m.divisors, n0 d * (d : ℚ) ^ 3 = a m := by
    intro n0
    constructor
    · intro h m hm
      rw [← hau _ h, coeff0, if_neg (by omega)]
    · intro h
      rw [← ha]; congr 1; funext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [ha0, coeff0, if_pos rfl]
      · rw [coeff0, if_neg (by omega), h m hm]
  have k1 : ∀ n0 n1 : ℕ → ℚ, theta (compose (coeff1 n0 n1) Q) = thetaF1 ↔
      ∀ m, 1 ≤ m → coeff1 n0 n1 m = b m := by
    intro n0 n1
    have e : theta (compose (coeff1 n0 n1) Q) = thetaF1 ↔ coeff1 n0 n1 = b := by
      constructor
      · intro h
        refine hbu _ (PowerSeries.ext fun m => ?_)
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [h0, coeff_mk]; simp [coeff1]
        · rw [← h, coeff_mk, theta, coeff_mk]
          have : (m : ℚ) ≠ 0 := by positivity
          field_simp
      · intro h
        rw [h, hb]
        refine PowerSeries.ext fun m => ?_
        rw [theta, coeff_mk, coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [vT.1]; simp
        · have : (m : ℚ) ≠ 0 := by positivity
          field_simp
    rw [e, funext_iff]
    constructor
    · intro h m _; exact h m
    · intro h m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [hb0]; simp [coeff1]
      · exact h m hm
  have k2 : ∀ (n1 : ℕ → ℚ) (m : ℕ), coeff1 x n1 m = b m ↔
      ∑ d ∈ m.divisors, n1 d * ((∑ e ∈ (m / d).divisors, (e : ℚ)) / ((m / d : ℕ) : ℚ)) =
        b m - ∑ d ∈ m.divisors, x d / 12 / ((m / d : ℕ) : ℚ) := by
    intro n1 m
    rw [coeff1, Finset.sum_add_distrib, eq_sub_iff_add_eq]
  refine ⟨(x, y), ⟨hx0, hy0, (k0 x).2 hx, (k1 x y).2 fun m hm => (k2 y m).2 (hy m hm)⟩, ?_⟩
  rintro ⟨n0, n1⟩ ⟨h1, h2, h3, h4⟩
  have e0 : n0 = x := hxu n0 ⟨h1, (k0 n0).1 h3⟩
  subst e0
  have e1 : n1 = y := hyu n1 ⟨h2, fun m hm => (k2 n1 m).1 ((k1 n0 n1).1 h4 m hm)⟩
  rw [e1]

lemma dv1 : Nat.divisors 1 = {1} := by decide
lemma dv2 : Nat.divisors 2 = {1, 2} := by decide
lemma dv3 : Nat.divisors 3 = {1, 3} := by decide
lemma dv4 : Nat.divisors 4 = {1, 2, 4} := by decide
lemma dv5 : Nat.divisors 5 = {1, 5} := by decide
lemma dv6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide

/-- Solving for the first coefficients of a after composition with the mirror map. -/
lemma solve0 {a : ℕ → ℚ} (h : compose a Q = yukawa) :
    a 1 = 2875 ∧ a 2 = 4876875 ∧ a 3 = 8564575000 ∧ a 4 = 15517926796875 ∧ a 5 = 28663236110956000 ∧ a 6 = 53621944306062201000 := by
  have h1 := comp_vals (a := a) vQ vQ2 vQ3 vQ4 vQ5 vQ6 rfl rfl rfl rfl rfl rfl rfl
  rw [h] at h1
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := vals_uniq h1 vY
  have r1 : a 1 = 2875 := by linarith
  rw [r1] at h2 h3 h4 h5 h6
  have r2 : a 2 = 4876875 := by linarith
  rw [r2] at h3 h4 h5 h6
  have r3 : a 3 = 8564575000 := by linarith
  rw [r3] at h4 h5 h6
  have r4 : a 4 = 15517926796875 := by linarith
  rw [r4] at h5 h6
  have r5 : a 5 = 28663236110956000 := by linarith
  rw [r5] at h6
  have r6 : a 6 = 53621944306062201000 := by linarith
  exact ⟨r1, r2, r3, r4, r5, r6⟩

lemma solve1 {a : ℕ → ℚ} (h : theta (compose a Q) = thetaF1) :
    a 1 = (2875/12) ∧ a 2 = (407125/8) ∧ a 3 = (243388750/9) ∧ a 4 = (382833353125/16) ∧ a 5 = (93716201322650/3) ∧ a 6 = (103669556513320375/2) := by
  have h1 := theta_vals (comp_vals (a := a) vQ vQ2 vQ3 vQ4 vQ5 vQ6 rfl rfl rfl rfl rfl rfl rfl)
    rfl rfl rfl rfl rfl rfl rfl
  rw [h] at h1
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := vals_uniq h1 vT
  have r1 : a 1 = (2875/12) := by linarith
  rw [r1] at h2 h3 h4 h5 h6
  have r2 : a 2 = (407125/8) := by linarith
  rw [r2] at h3 h4 h5 h6
  have r3 : a 3 = (243388750/9) := by linarith
  rw [r3] at h4 h5 h6
  have r4 : a 4 = (382833353125/16) := by linarith
  rw [r4] at h5 h6
  have r5 : a 5 = (93716201322650/3) := by linarith
  rw [r5] at h6
  have r6 : a 6 = (103669556513320375/2) := by linarith
  exact ⟨r1, r2, r3, r4, r5, r6⟩

end P66132

open P66132 in
theorem OMA.solution : type_of% @OMA.S_mo_66132.main := by
  refine ⟨recipe_uniq, ?_⟩
  rintro n0 n1 ⟨-, -, h0, h1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := solve0 h0
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := solve1 h1
  have hb1 := b1
  simp only [coeff0, dv1, dv2, dv3, dv4, dv5, dv6, OfNat.ofNat_ne_zero, one_ne_zero, if_false] at a1 a2 a3 a4 a5 a6
  norm_num at a1 a2 a3 a4 a5 a6
  have r1 : n0 1 = 2875 := by linarith
  rw [r1] at a2 a3 a4 a5 a6
  have r2 : n0 2 = 609250 := by linarith
  rw [r2] at a4 a6
  have r3 : n0 3 = 317206375 := by linarith
  rw [r3] at a6
  have r4 : n0 4 = 242467530000 := by linarith
  have r5 : n0 5 = 229305888887625 := by linarith
  have r6 : n0 6 = 248249742118022000 := by linarith
  simp only [coeff1, dv1, dv2, dv3, dv4, dv5, dv6] at b1 b2 b3 b4 b5 b6
  norm_num [dv2, dv3, dv4, dv5, dv6, r1, r2, r3, r4, r5, r6] at b1 b2 b3 b4 b5 b6
  have s1 : n1 1 = 0 := by linarith
  rw [s1] at b2 b3 b4 b5 b6
  have s2 : n1 2 = 0 := by linarith
  rw [s2] at b4 b6
  have s3 : n1 3 = 609250 := by linarith
  rw [s3] at b6
  exact ⟨⟨r1, r2, r3, r4, r5, r6⟩, ⟨s1, s2, s3, by linarith, by linarith, by linarith⟩, hb1⟩
