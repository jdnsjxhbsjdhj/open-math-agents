import OMAStatements.S_mo_415046

namespace OMA.S_mo_415046
private theorem area_mul (a z : ℂ) :
    area a (a * z) = Complex.normSq a * z.im := by
  simp only [area, Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

private theorem col_ne {a b : ℂ} (h : area a b = 1) : a ≠ 0 := by
  intro ht
  simp [area, ht] at h

private theorem normalized_nonzero {z : ℂ} (hz : 0 < z.im) {k : ℤ × ℤ}
    (hk : k ≠ 0) : latticeVector z k ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [latticeVector, Complex.mul_im] at him
  have hq : k.2 = 0 := by
    exact him.resolve_right hz.ne'
  have hre := congrArg Complex.re h
  simp [latticeVector, hq] at hre
  exact hk (Prod.ext (by exact_mod_cast hre) hq)

private theorem shortest_sign {z : ℂ} {k j : ℤ × ℤ} (hk : uniqueShortest z k)
    (hj : uniqueShortest z j) : j = k ∨ j = -k :=
  (hk.2 j hj.1).2 (le_antisymm (hk.2 j hj.1).1 (hj.2 k hk.1).1)

private theorem neg_vector (z : ℂ) (k : ℤ × ℤ) :
    latticeVector z (-k) = -latticeVector z k := by
  change ((-k.1 : ℤ) : ℂ) + ((-k.2 : ℤ) : ℂ) * z = _
  push_cast
  simp only [latticeVector]
  ring

private theorem mark (z u : ℂ) (hz : 0 < z.im) (hu : u ≠ 0)
    (hs : ∃ k, uniqueShortest z k) :
    ∃ a b : ℂ, area a b = 1 ∧ b / a = z ∧
      (∀ k, uniqueShortest z k → sameDirection u (a * latticeVector z k)) ∧
      ∀ a' b' : ℂ, area a' b' = 1 → b' / a' = z →
        (∃ k, uniqueShortest z k ∧ sameDirection u (a' * latticeVector z k)) →
        (a' = a ∧ b' = b) ∨ (a' = -a ∧ b' = -b) := by
  obtain ⟨k, hk⟩ := hs
  let w := latticeVector z k
  have hw : w ≠ 0 := normalized_nonzero hz hk.1
  let t := Real.sqrt (Complex.normSq w / (Complex.normSq u * z.im))
  have ht : 0 < t :=
    Real.sqrt_pos.2 (div_pos (Complex.normSq_pos.2 hw)
      (mul_pos (Complex.normSq_pos.2 hu) hz))
  have htSq : t ^ 2 = Complex.normSq w / (Complex.normSq u * z.im) :=
    Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Complex.normSq_nonneg _) hz.le))
  let a : ℂ := (t : ℂ) * u / w
  have ha : a ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hu) hw
  have haW : a * w = (t : ℂ) * u := div_mul_cancel₀ _ hw
  have haArea : area a (a * z) = 1 := by
    rw [area_mul]
    simp only [a, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [← pow_two, htSq]
    field_simp [(Complex.normSq_pos.2 hw).ne', (Complex.normSq_pos.2 hu).ne', hz.ne']
  have allMarks : ∀ j, uniqueShortest z j → sameDirection u (a * latticeVector z j) := by
    intro j hj
    rcases shortest_sign hk hj with rfl | rfl
    · exact ⟨t, ht.ne', haW⟩
    · refine ⟨-t, neg_ne_zero.mpr ht.ne', ?_⟩
      simp only [neg_vector, mul_neg, Complex.ofReal_neg, neg_mul]
      exact congrArg Neg.neg haW
  refine ⟨a, a * z, haArea, ?_, allMarks, ?_⟩
  · rw [div_eq_iff ha, mul_comm]
  intro a' b' hArea hRatio hMark
  have ha' := col_ne hArea
  have hb' : b' = a' * z := by
    rw [div_eq_iff ha'] at hRatio
    simpa [mul_comm] using hRatio
  rw [hb', area_mul] at hArea
  have hNorm : Complex.normSq a' = Complex.normSq a := by
    rw [area_mul] at haArea
    nlinarith only [hArea, haArea, hz]
  obtain ⟨j, hj, s, hs0, hsEq⟩ := hMark
  obtain ⟨q, -, hqEq⟩ := allMarks j hj
  have hWj : latticeVector z j ≠ 0 := normalized_nonzero hz hj.1
  have hEq : Complex.normSq ((s : ℂ) * u) = Complex.normSq ((q : ℂ) * u) := by
    rw [← hsEq, ← hqEq, Complex.normSq_mul, Complex.normSq_mul, hNorm]
  have hSq : s ^ 2 = q ^ 2 := by
    simpa only [Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two,
      mul_left_inj' (Complex.normSq_pos.2 hu).ne'] using hEq
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hSq with rfl | hNeg
  · have hSame : a' = a := mul_right_cancel₀ hWj (hsEq.trans hqEq.symm)
    exact Or.inl ⟨hSame, by rw [hb', hSame]⟩
  · have hSame : a' = -a := by
      apply mul_right_cancel₀ hWj
      simp only [hsEq, hNeg, Complex.ofReal_neg, neg_mul, hqEq]
    exact Or.inr ⟨hSame, by rw [hb', hSame, neg_mul]⟩

private theorem curve (z u : ℂ) (hz : 0 < z.im) (hu : u ≠ 0) :
    ∃! g, tangentTo z u g := by
  by_cases hv : u.re = 0
  · refine ⟨.vertical z.re, ⟨hz, hu, rfl, hv⟩, ?_⟩
    intro g hg
    cases g with
    | vertical x => exact congrArg Geodesic.vertical hg.2.2.1.symm
    | semicircle x r =>
      have h := hg.2.2.2.2
      have hi : u.im = 0 := (mul_eq_zero.mp (by simpa [hv] using h)).resolve_left hz.ne'
      exact (hu (Complex.ext hv hi)).elim
  · let x := z.re + z.im * u.im / u.re
    let R := (z.re - x)^2 + z.im^2
    let r := Real.sqrt R
    have hR : 0 < R := by dsimp [R]; positivity
    have hr : 0 < r := Real.sqrt_pos.mpr hR
    have hsq : r ^ 2 = R := Real.sq_sqrt hR.le
    refine ⟨.semicircle x r, ⟨hz, hu, hr, hsq.symm, ?_⟩, ?_⟩
    · dsimp [x]
      field_simp
      ring
    intro g hg
    cases g with
    | vertical x => exact (hv hg.2.2.2).elim
    | semicircle y s =>
      have hperp := hg.2.2.2.2
      have hcenter : y = x := by
        dsimp [x]
        field_simp
        nlinarith only [hperp]
      have hs : 0 < s := hg.2.2.1
      have hsEq : s ^ 2 = r ^ 2 := by
        rw [hsq, ← hg.2.2.2.1, hcenter]
      have hrad : s = r := by nlinarith only [hsEq, hs, hr]
      rw [hcenter, hrad]

private theorem invariant (z u v : ℂ) (h : sameDirection u v) (g : Geodesic) :
    tangentTo z u g ↔ tangentTo z v g := by
  obtain ⟨t, ht, rfl⟩ := h
  have hre : ((t : ℂ) * u).re = t * u.re := by simp [Complex.mul_re]
  have him : ((t : ℂ) * u).im = t * u.im := by simp [Complex.mul_im]
  have hnz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  cases g with
  | vertical x => simp [tangentTo, hre, hnz, ht, mul_eq_zero]
  | semicircle x r =>
    simp only [tangentTo, hre, him, mul_ne_zero_iff]
    have hfactor : (z.re - x) * (t * u.re) + z.im * (t * u.im) =
        t * ((z.re - x) * u.re + z.im * u.im) := by ring
    simp [hfactor, ht, mul_eq_zero]

private theorem completeCurve (z : ℂ) (hz : 0 < z.im) (g : Geodesic) :
    (∃ u, tangentTo z u g) ↔
      match g with
      | .vertical x => z.re = x
      | .semicircle x r => r > 0 ∧ (z.re - x)^2 + z.im^2 = r^2 := by
  cases g with
  | vertical x =>
    constructor
    · rintro ⟨u, h⟩
      exact h.2.2.1
    · intro h
      exact ⟨Complex.I, hz, Complex.I_ne_zero, h, Complex.I_re⟩
  | semicircle x r =>
    constructor
    · rintro ⟨u, h⟩
      exact ⟨h.2.2.1, h.2.2.2.1⟩
    · rintro ⟨hr, hc⟩
      let u : ℂ := ⟨z.im, -(z.re - x)⟩
      have hu : u ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        exact hz.ne' this
      exact ⟨u, hz, hu, hr, hc, by change (z.re - x) * z.im + z.im * -(z.re - x) = 0; ring⟩

private theorem continuous_vector (k : ℤ × ℤ) : Continuous (fun z => latticeVector z k) :=
  continuous_const.add (continuous_const.mul continuous_id)

private theorem eventually_shortest (z : ℂ) (hz : 0 < z.im) (k : ℤ × ℤ)
    (hk : uniqueShortest z k) : ∀ᶠ w in nhds z, 0 < w.im ∧ uniqueShortest w k := by
  let B := ‖latticeVector z k‖ + 1
  let C := ‖z‖ + 1
  let D := B / (z.im / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨N, hN⟩ := exists_int_gt (D + (B + D * C))
  let S : Set (ℤ × ℤ) := Set.Icc (-N) N ×ˢ Set.Icc (-N) N
  have hS : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have finiteCandidates : ∀ᶠ w in nhds z,
      ∀ j ∈ S, j ≠ 0 → j ≠ k → j ≠ -k →
        Complex.normSq (latticeVector w k) < Complex.normSq (latticeVector w j) := by
    rw [hS.eventually_all]
    intro j _
    by_cases h : j ≠ 0 ∧ j ≠ k ∧ j ≠ -k
    · obtain ⟨hj, hjk, hjneg⟩ := h
      have hlt := lt_of_le_of_ne (hk.2 j hj).1 (fun e => (hk.2 j hj).2 e |>.elim hjk hjneg)
      filter_upwards [(Complex.continuous_normSq.comp (continuous_vector k)).continuousAt.eventually_lt
        (Complex.continuous_normSq.comp (continuous_vector j)).continuousAt hlt] with w hw _ _ _
      exact hw
    · exact Filter.Eventually.of_forall (fun _ hj h1 h2 => (h ⟨hj, h1, h2⟩).elim)
  have hi : ∀ᶠ w in nhds z, z.im / 2 < w.im :=
    continuousAt_const.eventually_lt Complex.continuous_im.continuousAt (by linarith)
  have hW : ∀ᶠ w in nhds z, ‖w‖ < C :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by dsimp [C]; linarith)
  have hK : ∀ᶠ w in nhds z, ‖latticeVector w k‖ < B :=
    ((continuous_vector k).norm.continuousAt.eventually_lt continuousAt_const)
      (by dsimp [B]; linarith)
  filter_upwards [finiteCandidates, hi, hW, hK] with w hf hwi hwn hkn
  have hp : 0 < w.im := lt_trans (by positivity) hwi
  refine ⟨hp, hk.1, ?_⟩
  intro j hj
  by_cases hjs : j = k ∨ j = -k
  · rcases hjs with rfl | rfl
    · exact ⟨le_rfl, fun _ => Or.inl rfl⟩
    · rw [neg_vector, Complex.normSq_neg]
      exact ⟨le_rfl, fun _ => Or.inr rfl⟩
  have hlt : Complex.normSq (latticeVector w k) < Complex.normSq (latticeVector w j) := by
    by_contra! hbound
    have hjn : ‖latticeVector w j‖ ≤ B := by
      rw [← Complex.sq_norm, ← Complex.sq_norm] at hbound
      exact (by simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_le_sq.mp hbound) :
        ‖latticeVector w j‖ ≤ ‖latticeVector w k‖).trans hkn.le
    have hnBound : |(j.2 : ℝ)| ≤ D := by
      rw [show D = B / (z.im / 2) by rfl, le_div_iff₀ (by positivity : 0 < z.im / 2)]
      calc
        |(j.2 : ℝ)| * (z.im / 2) ≤ |(j.2 : ℝ)| * w.im :=
          mul_le_mul_of_nonneg_left hwi.le (abs_nonneg _)
        _ = |(latticeVector w j).im| := by
          simp [latticeVector, Complex.mul_im, abs_mul, abs_of_pos hp]
        _ ≤ B := (Complex.abs_im_le_norm _).trans hjn
    have hmBound : |(j.1 : ℝ)| ≤ B + D * C := by
      calc
        |(j.1 : ℝ)| = |(latticeVector w j).re - (j.2 : ℝ) * w.re| := by
          congr 1
          simp [latticeVector, Complex.mul_re]
        _ ≤ |(latticeVector w j).re| + |(j.2 : ℝ) * w.re| := abs_sub _ _
        _ ≤ B + D * C := by
          rw [abs_mul]
          exact add_le_add ((Complex.abs_re_le_norm _).trans hjn)
            (mul_le_mul hnBound ((Complex.abs_re_le_norm _).trans hwn.le) (abs_nonneg _) hD.le)
    have bounds : ∀ m : ℤ, |(m : ℝ)| < (N : ℝ) → m ∈ Set.Icc (-N) N := by
      intro m hm
      obtain ⟨hl, hr⟩ := abs_lt.mp hm
      exact ⟨by exact_mod_cast hl.le, by exact_mod_cast hr.le⟩
    have hjS : j ∈ S :=
      ⟨bounds _ (hmBound.trans_lt (by linarith)), bounds _ (hnBound.trans_lt (by nlinarith only [hN,hB,hD,hC]))⟩
    exact (not_lt.mpr hbound) (hf j hjS hj (fun e => hjs (Or.inl e)) (fun e => hjs (Or.inr e)))
  exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩

private theorem shape_open : IsOpen {z : ℂ | 0 < z.im ∧ ∃ k, uniqueShortest z k} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, k, hk⟩
  exact (eventually_shortest z hz k hk).mono (fun _ h => ⟨h.1, k, h.2⟩)

private theorem tangentLine (z u v : ℂ) (g : Geodesic)
    (hu : tangentTo z u g) (hv : tangentTo z v g) : sameDirection u v := by
  cases g with
  | vertical x =>
    have hUne : u.im ≠ 0 := fun h => hu.2.1 (Complex.ext hu.2.2.2 h)
    have hVne : v.im ≠ 0 := fun h => hv.2.1 (Complex.ext hv.2.2.2 h)
    refine ⟨v.im / u.im, div_ne_zero hVne hUne, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re, hu.2.2.2, hv.2.2.2]
    · simp [Complex.mul_im, div_mul_cancel₀ _ hUne]
  | semicircle x r =>
    have hz : z.im ≠ 0 := hu.1.ne'
    have nonvertical : ∀ w : ℂ, w ≠ 0 →
        (z.re - x) * w.re + z.im * w.im = 0 → w.re ≠ 0 := by
      intro w hw hp he
      have h : w.im = 0 := (mul_eq_zero.mp (by simpa [he] using hp)).resolve_left hz
      exact hw (Complex.ext he h)
    have hUne := nonvertical u hu.2.1 hu.2.2.2.2
    have hVne := nonvertical v hv.2.1 hv.2.2.2.2
    refine ⟨v.re / u.re, div_ne_zero hVne hUne, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re, div_mul_cancel₀ _ hUne]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have hcross : v.im * u.re = v.re * u.im := by
        apply mul_left_cancel₀ hz
        nlinarith only [congrArg (fun q => q * u.re) hv.2.2.2.2,
          congrArg (fun q => q * v.re) hu.2.2.2.2]
      rw [div_mul_eq_mul_div, eq_div_iff hUne]
      exact hcross

private theorem original_length (a z : ℂ) (k : ℤ × ℤ) :
    Complex.normSq ((k.1 : ℂ) * a + (k.2 : ℂ) * (a * z)) =
      Complex.normSq a * Complex.normSq (latticeVector z k) := by
  rw [← Complex.normSq_mul]
  congr 1
  unfold latticeVector
  ring

end OMA.S_mo_415046

open OMA.S_mo_415046 in
theorem OMA.solution : type_of% @OMA.S_mo_415046.main := by
  refine ⟨?_, mark, shape_open, curve, tangentLine, original_length, invariant, completeCurve⟩
  intro a b h
  rw [Complex.div_im, ← sub_div]
  rw [mul_comm b.im, mul_comm b.re]
  change 0 < area a b / Complex.normSq a
  rw [h]
  exact div_pos (by norm_num) (Complex.normSq_pos.2 (col_ne h))
