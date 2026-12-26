import OMAStatements.S_mo_220309

open OMA.S_mo_220309
open Real

namespace OMA.P_mo_220309

lemma segmentFacts {X : Type} [PseudoMetricSpace X] {γ : ℝ → X} {L : ℝ}
    (hL : 0 < L) (hg : IsMinimizingSegment γ L) :
    (∀ p, 0 ≤ excess (γ (-(L / 2))) (γ (L / 2)) L p) ∧
    (∀ t ∈ Set.Icc (-(L / 2)) (L / 2),
      excess (γ (-(L / 2))) (γ (L / 2)) L (γ t) = 0 ∧
      splitCoord (γ (-(L / 2))) (γ (L / 2)) (γ t) = t) := by
  have h : -(L / 2) ≤ L / 2 := by linarith
  have hl : -(L / 2) ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨le_rfl, h⟩
  have hr : L / 2 ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨h, le_rfl⟩
  have hz := hg _ hl _ hr
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hz
  constructor
  · intro p
    have hp := dist_triangle (γ (-(L / 2))) p (γ (L / 2))
    rw [dist_comm (γ (-(L / 2))) p, hz] at hp
    unfold excess
    linarith
  · intro t ht
    unfold excess splitCoord
    rw [hg _ ht _ hl, hg _ ht _ hr, abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    exact ⟨by ring, by ring⟩

lemma splitLip {X : Type} [PseudoMetricSpace X] (z z' p q : X) :
    |splitCoord z z' p - splitCoord z z' q| ≤ dist p q := by
  obtain ⟨ha, hb⟩ := abs_le.mp (abs_dist_sub_le p q z)
  obtain ⟨hc, hd⟩ := abs_le.mp (abs_dist_sub_le p q z')
  exact abs_le.mpr ⟨by unfold splitCoord; linarith, by unfold splitCoord; linarith⟩

lemma coshLower (a x : ℝ) : cosh a + sinh a * sinh (x - a) ≤ cosh x := by
  conv_rhs => rw [show x = a + (x - a) by ring, cosh_add]
  linarith [mul_nonneg (cosh_pos a).le (sub_nonneg.mpr (one_le_cosh (x - a)))]

lemma sinhPair (u v : ℝ) (h : 0 ≤ u + v) :
    2 * sinh ((u + v) / 2) ≤ sinh u + sinh v := by
  have he : sinh u + sinh v = 2 * sinh ((u + v) / 2) * cosh ((u - v) / 2) := by
    conv_lhs =>
      rw [show u = (u + v) / 2 + (u - v) / 2 by ring, sinh_add]
    conv_lhs =>
      congr
      · skip
      · rw [show v = (u + v) / 2 - (u - v) / 2 by ring, sinh_sub]
    ring
  rw [he]
  have hn : 0 ≤ sinh ((u + v) / 2) := sinh_nonneg_iff.mpr (by linarith)
  exact le_mul_of_one_le_right (by positivity) (one_le_cosh _)

lemma hypBound {a b x y d : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a + b ≤ x + y)
    (hc : sinh b * cosh x + sinh a * cosh y ≤ sinh (a + b) * cosh d) :
    sinh ((x + y - (a + b)) / 2) ≤ sinh (a + b) / (sinh a * sinh b) * sinh (d / 2) ^ 2 := by
  have hw : 0 < sinh a * sinh b := mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb)
  have hx := mul_le_mul_of_nonneg_left (coshLower a x) (sinh_pos_iff.mpr hb).le
  have hy := mul_le_mul_of_nonneg_left (coshLower b y) (sinh_pos_iff.mpr ha).le
  have hp := sinhPair (x - a) (y - b) (by linarith)
  rw [show x - a + (y - b) = x + y - (a + b) by ring] at hp
  have hq := mul_le_mul_of_nonneg_left hp hw.le
  have hd : cosh d = 1 + 2 * sinh (d / 2) ^ 2 := by
    conv_lhs => rw [show d = 2 * (d / 2) by ring, cosh_two_mul, cosh_sq]
    ring
  rw [hd, sinh_add] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ hw, sinh_add]
  nlinarith only [hx, hy, hq, hc]

lemma sinhSmall {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : sinh x ≤ x * cosh 1 := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he]
  obtain ⟨c, hc, hs⟩ := exists_deriv_eq_slope sinh hp continuous_sinh.continuousOn
    differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh, sinh_zero, sub_zero, sub_zero, eq_comm, div_eq_iff hp.ne'] at hs
  have hm : cosh c ≤ cosh 1 :=
    cosh_le_cosh.mpr (by rw [abs_of_pos hc.1, abs_one]; exact hc.2.le.trans hx')
  rw [hs, mul_comm]
  exact mul_le_mul_of_nonneg_left hm hx

end OMA.P_mo_220309

open OMA.P_mo_220309

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_220309.main := by
  have comparison : ∀ (X : Type) [PseudoMetricSpace X] (γ : ℝ → X) (L t : ℝ) (p : X),
      0 < L → IsMinimizingSegment γ L → -(L / 2) < t → t < L / 2 →
      let z := γ (-(L / 2)); let z' := γ (L / 2); let a := L / 2 + t; let b := L / 2 - t
      (SatisfiesCBBZeroComparison z z' (γ t) p a b →
        excess z z' L p ≤ L * dist p (γ t) ^ 2 / (2 * a * b)) ∧
      (∀ k : ℝ, 0 < k → SatisfiesCBBHypComparison k z z' (γ t) p a b →
        sinh (k * excess z z' L p / 2) ≤ sinh (k * L) / (sinh (k * a) * sinh (k * b)) *
            sinh (k * dist p (γ t) / 2) ^ 2 ∧
        excess z z' L p ≤ 2 * sinh (k * L) / (k * sinh (k * a) * sinh (k * b)) *
            sinh (k * dist p (γ t) / 2) ^ 2) := by
    intro X _ γ L t p hL hg ht ht'
    dsimp only
    let a := L / 2 + t
    let b := L / 2 - t
    let x := dist p (γ (-(L / 2)))
    let y := dist p (γ (L / 2))
    let d := dist p (γ t)
    have hsum : a + b = L := by dsimp [a, b]; ring
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 < b := by dsimp [b]; linarith
    have he : 0 ≤ x + y - L := (segmentFacts hL hg).1 p
    constructor
    · intro hc
      change b * x ^ 2 + a * y ^ 2 ≤ (a + b) * (d ^ 2 + a * b) at hc
      change x + y - L ≤ L * d ^ 2 / (2 * a * b)
      rw [le_div_iff₀ (by positivity), ← hsum]
      nlinarith only [hc, mul_nonneg hb.le (sq_nonneg (x - a)),
        mul_nonneg ha.le (sq_nonneg (y - b))]
    · intro k hk hc
      change sinh (k * b) * cosh (k * x) + sinh (k * a) * cosh (k * y) ≤
        sinh (k * (a + b)) * cosh (k * d) at hc
      rw [mul_add k a b] at hc
      have hh := hypBound (mul_pos hk ha) (mul_pos hk hb)
        (show k * a + k * b ≤ k * x + k * y by nlinarith [mul_nonneg hk.le he]) hc
      rw [← mul_add k a b, hsum, show k * x + k * y - k * L = k * (x + y - L) by ring] at hh
      change _ ≤ _ ∧ x + y - L ≤
        2 * sinh (k * L) / (k * sinh (k * a) * sinh (k * b)) * sinh (k * d / 2) ^ 2
      refine ⟨hh, ?_⟩
      have hh' := (self_le_sinh_iff.mpr (show 0 ≤ k * (x + y - L) / 2 by positivity)).trans hh
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < k / 2)).mp
      calc
        k / 2 * (x + y - L) = k * (x + y - L) / 2 := by ring
        _ ≤ sinh (k * L) / (sinh (k * a) * sinh (k * b)) * sinh (k * d / 2) ^ 2 := hh'
        _ = k / 2 * (2 * sinh (k * L) / (k * sinh (k * a) * sinh (k * b)) *
            sinh (k * d / 2) ^ 2) := by
          have hsa : 0 < sinh (k * a) := sinh_pos_iff.mpr (mul_pos hk ha)
          have hsb : 0 < sinh (k * b) := sinh_pos_iff.mpr (mul_pos hk hb)
          field_simp <;> ring
  refine ⟨?_, comparison, ?_, ?_⟩
  · intro X _ γ L hL hg
    obtain ⟨hn, ht⟩ := segmentFacts hL hg
    refine ⟨hn, ht, ?_, splitLip _ _, ?_⟩
    · intro p q
      obtain ⟨ha, hb⟩ := abs_le.mp (abs_dist_sub_le p q (γ (-(L / 2))))
      obtain ⟨hc, hd⟩ := abs_le.mp (abs_dist_sub_le p q (γ (L / 2)))
      exact abs_le.mpr ⟨by unfold excess; linarith, by unfold excess; linarith⟩
    · intro p
      unfold splitCoord excess
      exact ⟨by ring, by ring⟩
  · intro r R η hr hR hη
    let C := cosh 1
    have hC : 0 < C := cosh_pos _
    let L := 4 * r + 8 * C ^ 3 * R ^ 2 / η + 1
    have hLr : 4 * r < L := by dsimp [L]; linarith [show 0 < 8 * C ^ 3 * R ^ 2 / η by positivity]
    have hL : 0 < L := by linarith
    have hδ : 0 < 1 / (L + R) := by positivity
    have hsmall : 8 * C ^ 3 * R ^ 2 / L < η := by
      apply (div_lt_iff₀ hL).2
      have h := (div_lt_iff₀ hη).1 (show 8 * C ^ 3 * R ^ 2 / η < L by dsimp [L]; linarith)
      linarith
    refine ⟨(1 / (L + R)) ^ 2, L, by positivity, by linarith, ?_⟩
    intro X _ γ hg k t p hk hk' ht hd hc
    obtain ⟨htl, htr⟩ := abs_le.mp ht
    obtain ⟨he, hs⟩ := segmentFacts hL hg
    have ht' := (hs t ⟨by linarith, by linarith⟩).2
    refine ⟨he p, ?_, ?_⟩
    · apply lt_of_le_of_lt (comparison X γ L t p hL hg (by linarith) (by linarith) |>.2 k hk hc |>.2)
      have hkD := (le_div_iff₀ (show 0 < L + R by positivity)).mp (le_of_sq_le_sq hk' hδ.le)
      have hkl : k * L ≤ 1 := by linarith [mul_pos hk hR]
      have hkR : k * R / 2 ≤ 1 := by linarith [mul_pos hk hL]
      have ha : k * (L / 4) ≤ sinh (k * (L / 2 + t)) :=
        (mul_le_mul_of_nonneg_left (by linarith) hk.le).trans (self_le_sinh_iff.mpr (by
          exact mul_nonneg hk.le (by linarith)))
      have hb : k * (L / 4) ≤ sinh (k * (L / 2 - t)) :=
        (mul_le_mul_of_nonneg_left (by linarith) hk.le).trans (self_le_sinh_iff.mpr (by
          exact mul_nonneg hk.le (by linarith)))
      have hsa : 0 ≤ sinh (k * (L / 2 + t)) := (show 0 ≤ k * (L / 4) by positivity).trans ha
      have hsb : 0 ≤ sinh (k * (L / 2 - t)) := (show 0 ≤ k * (L / 4) by positivity).trans hb
      have hd' : sinh (k * dist p (γ t) / 2) ≤ k * R / 2 * C :=
        (sinh_le_sinh.mpr (by gcongr)).trans (sinhSmall (by positivity) hkR)
      calc
        _ ≤ (2 * (k * L * C) / (k * (k * (L / 4)) * (k * (L / 4)))) * (k * R / 2 * C) ^ 2 := by
          gcongr <;> first | exact sinhSmall (by positivity) hkl | positivity
        _ = 8 * C ^ 3 * R ^ 2 / L := by field_simp; ring
        _ < η := hsmall
    · rw [← ht']
      exact (splitLip _ _ p (γ t)).trans hd
  · intro L h hL hh
    dsimp only
    let s := sqrt ((L / 2) ^ 2 + h ^ 2)
    change 2 * h ^ 2 / (L + 2 * h) ≤ 2 * s - L ∧ 2 * s - L ≤ 2 * h ^ 2 / L
    have hs : s ^ 2 = (L / 2) ^ 2 + h ^ 2 := sq_sqrt (by positivity)
    have hsn : 0 ≤ s := sqrt_nonneg _
    have hsl : L / 2 ≤ s := le_of_sq_le_sq (by nlinarith) hsn
    have hsu : s ≤ L / 2 + h := le_of_sq_le_sq (by nlinarith [mul_pos hL hh]) (by linarith)
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < L + 2 * h)]
      nlinarith only [hs, mul_nonneg (show 0 ≤ 2 * s - L by linarith)
        (show 0 ≤ L / 2 + 2 * h - s by linarith)]
    · rw [le_div_iff₀ hL]
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hsl) (sub_nonneg.mpr hsl)]
