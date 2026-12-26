import OMAStatements.S_mo_446171

namespace OMA.Proof_mo_446171

open OMA.S_mo_446171 EuclideanGeometry

lemma hopf0 (u : ℂ × ℂ) : hopf u 0 = 2 * (u.1 * (starRingEnd ℂ) u.2).re := by simp [hopf]
lemma hopf1 (u : ℂ × ℂ) : hopf u 1 = 2 * (u.1 * (starRingEnd ℂ) u.2).im := by simp [hopf]
lemma hopf2 (u : ℂ × ℂ) : hopf u 2 = Complex.normSq u.1 - Complex.normSq u.2 := by simp [hopf]

lemma chopf0 (u : ℂ × ℂ) : u.1 * (starRingEnd ℂ) u.2 + (starRingEnd ℂ) u.1 * u.2 =
    ((hopf u 0 : ℝ) : ℂ) := by
  rw [hopf0]
  apply Complex.ext <;> simp <;> ring

lemma chopf1 (u : ℂ × ℂ) : u.1 * (starRingEnd ℂ) u.2 - (starRingEnd ℂ) u.1 * u.2 =
    Complex.I * ((hopf u 1 : ℝ) : ℂ) := by
  rw [hopf1]
  apply Complex.ext <;> simp <;> ring

lemma chopf2 (u : ℂ × ℂ) : u.1 * (starRingEnd ℂ) u.1 - u.2 * (starRingEnd ℂ) u.2 =
    ((hopf u 2 : ℝ) : ℂ) := by
  rw [hopf2, Complex.mul_conj, Complex.mul_conj]
  push_cast
  ring

lemma cnorm (u : ℂ × ℂ) (h : Complex.normSq u.1 + Complex.normSq u.2 = 1) :
    u.1 * (starRingEnd ℂ) u.1 + u.2 * (starRingEnd ℂ) u.2 = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj]
  exact_mod_cast h

/-- Lifts of opposite directions differ by the quaternionic structure and a nonzero factor. -/
lemma antipodal (p q : ℂ × ℂ) (v : E3) (hp : IsHopfLift p v) (hq : IsHopfLift q (-v)) :
    ∃ t : ℂ, t ≠ 0 ∧ q = (t * -(starRingEnd ℂ) p.2, t * (starRingEnd ℂ) p.1) := by
  have h : hopf q = - hopf p := by
    rw [hp.2, hq.2, norm_neg, smul_neg]
  have np := cnorm p hp.1
  have nq := cnorm q hq.1
  have h0 := chopf0 q
  have h1 := chopf1 q
  have h2 := chopf2 q
  rw [h, PiLp.neg_apply, Complex.ofReal_neg] at h0 h1 h2
  rw [← chopf0 p] at h0
  rw [mul_neg, ← chopf1 p] at h1
  rw [← chopf2 p] at h2
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only at np nq h0 h1 h2 ⊢
  have e1 : c * (starRingEnd ℂ) d = - (a * (starRingEnd ℂ) b) := by
    linear_combination (h0 + h1) / 2
  have e2 : (starRingEnd ℂ) c * d = - ((starRingEnd ℂ) a * b) := by
    linear_combination (h0 - h1) / 2
  have e3 : d * (starRingEnd ℂ) d + b * (starRingEnd ℂ) b = 1 := by
    linear_combination (np + nq - h2) / 2
  have e4 : a * (starRingEnd ℂ) a + c * (starRingEnd ℂ) c = 1 := by
    linear_combination (np + nq + h2) / 2
  have hc : c = (a * d - b * c) * -(starRingEnd ℂ) b := by
    linear_combination (-c) * e3 + d * e1
  have hd : d = (a * d - b * c) * (starRingEnd ℂ) a := by
    linear_combination (-d) * e4 + c * e2
  refine ⟨a * d - b * c, ?_, Prod.ext hc hd⟩
  intro ht
  rw [ht, zero_mul] at hc hd
  rw [hc, hd] at nq
  simp at nq

lemma term3 (psi : Fin 3 → Fin 3 → ℂ × ℂ) (s : Fin 3 → Equiv.Perm (Fin 3)) :
    (∏ i, ∏ j, if i < j then omega (psi i (s i j)) (psi j (s j i)) else 1) =
      omega (psi 0 (s 0 1)) (psi 1 (s 1 0)) * omega (psi 0 (s 0 2)) (psi 2 (s 2 0)) *
        omega (psi 1 (s 1 2)) (psi 2 (s 2 1)) := by
  have h : ∀ f : Fin 3 → Fin 3 → ℂ, (∏ i, ∏ j, if i < j then f i j else 1) =
      f 0 1 * f 0 2 * f 1 2 := by
    intro f
    simp [Fin.prod_univ_three]
  exact h fun i j => omega (psi i (s i j)) (psi j (s j i))

lemma den3 (psi : Fin 3 → Fin 3 → ℂ × ℂ) :
    denominator 3 psi = omega (psi 0 1) (psi 1 0) * omega (psi 0 2) (psi 2 0) *
      omega (psi 1 2) (psi 2 1) :=
  term3 psi (fun _ => 1)

lemma perms : Finset.univ.filter (fun s : Fin 3 → Equiv.Perm (Fin 3) => ∀ i, s i i = i) =
    {![1, 1, 1], ![1, 1, Equiv.swap 0 1], ![1, Equiv.swap 0 2, 1],
      ![1, Equiv.swap 0 2, Equiv.swap 0 1], ![Equiv.swap 1 2, 1, 1],
      ![Equiv.swap 1 2, 1, Equiv.swap 0 1], ![Equiv.swap 1 2, Equiv.swap 0 2, 1],
      ![Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1]} := by
  decide +kernel

lemma num3 (psi : Fin 3 → Fin 3 → ℂ × ℂ) :
    numerator 3 psi = 8⁻¹ *
      (omega (psi 0 1) (psi 1 0) * omega (psi 0 2) (psi 2 0) * omega (psi 1 2) (psi 2 1) +
      (omega (psi 0 1) (psi 1 0) * omega (psi 0 2) (psi 2 1) * omega (psi 1 2) (psi 2 0) +
      (omega (psi 0 1) (psi 1 2) * omega (psi 0 2) (psi 2 0) * omega (psi 1 0) (psi 2 1) +
      (omega (psi 0 1) (psi 1 2) * omega (psi 0 2) (psi 2 1) * omega (psi 1 0) (psi 2 0) +
      (omega (psi 0 2) (psi 1 0) * omega (psi 0 1) (psi 2 0) * omega (psi 1 2) (psi 2 1) +
      (omega (psi 0 2) (psi 1 0) * omega (psi 0 1) (psi 2 1) * omega (psi 1 2) (psi 2 0) +
      (omega (psi 0 2) (psi 1 2) * omega (psi 0 1) (psi 2 0) * omega (psi 1 0) (psi 2 1) +
       omega (psi 0 2) (psi 1 2) * omega (psi 0 1) (psi 2 1) * omega (psi 1 0) (psi 2 0)))))))) := by
  have hc : (((3 - 1).factorial : ℂ) ^ 3)⁻¹ = 8⁻¹ := by
    norm_num [Nat.factorial]
  unfold numerator
  rw [hc, perms]
  congr 1
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp only [term3]
  have s1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have s2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have s3 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have s4 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  have s5 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have s6 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  simp [s1, s2, s3, s4, s5, s6]

/-- The contraction as a polynomial in three spinors. -/
lemma poly (a b a' b' c d c' d' e f e' f' t1 t2 t3 : ℂ) (psi : Fin 3 → Fin 3 → ℂ × ℂ)
    (h01 : psi 0 1 = (a, b)) (h12 : psi 1 2 = (c, d)) (h20 : psi 2 0 = (e, f))
    (h10 : psi 1 0 = (t1 * -b', t1 * a')) (h21 : psi 2 1 = (t2 * -d', t2 * c'))
    (h02 : psi 0 2 = (t3 * -f', t3 * e'))
    (np : a * a' + b * b' = 1) (nq : c * c' + d * d' = 1) (nr : e * e' + f * f' = 1)
    (P0 P1 P2 Q0 Q1 Q2 R0 R1 R2 : ℂ)
    (p0 : a * b' + a' * b = P0) (p1 : a * b' - a' * b = Complex.I * P1) (p2 : a * a' - b * b' = P2)
    (q0 : c * d' + c' * d = Q0) (q1 : c * d' - c' * d = Complex.I * Q1) (q2 : c * c' - d * d' = Q2)
    (r0 : e * f' + e' * f = R0) (r1 : e * f' - e' * f = Complex.I * R1) (r2 : e * e' - f * f' = R2)
    (hdet : P0 * (Q1 * R2 - Q2 * R1) - P1 * (Q0 * R2 - Q2 * R0) + P2 * (Q0 * R1 - Q1 * R0) = 0) :
    denominator 3 psi = -(t1 * t2 * t3) ∧
    numerator 3 psi = -(t1 * t2 * t3) * ((3 - ((P0 * Q0 + P1 * Q1 + P2 * Q2) +
      (Q0 * R0 + Q1 * R1 + Q2 * R2) + (R0 * P0 + R1 * P1 + R2 * P2))) / 8) := by
  have hI := Complex.I_mul_I
  constructor
  · rw [den3, h01, h12, h20, h10, h21, h02]
    have : omega (a, b) (t1 * -b', t1 * a') * omega (t3 * -f', t3 * e') (e, f) *
        omega (c, d) (t2 * -d', t2 * c') =
        -(t1 * t2 * t3) * ((a * a' + b * b') * (c * c' + d * d') * (e * e' + f * f')) := by
      simp only [omega]
      ring
    rw [this, np, nq, nr]
    ring
  · rw [num3, h01, h12, h20, h10, h21, h02]
    have key : 8⁻¹ * (omega (a, b) (t1 * -b', t1 * a') * omega (t3 * -f', t3 * e') (e, f) *
          omega (c, d) (t2 * -d', t2 * c') +
        (omega (a, b) (t1 * -b', t1 * a') * omega (t3 * -f', t3 * e') (t2 * -d', t2 * c') *
          omega (c, d) (e, f) +
        (omega (a, b) (c, d) * omega (t3 * -f', t3 * e') (e, f) *
          omega (t1 * -b', t1 * a') (t2 * -d', t2 * c') +
        (omega (a, b) (c, d) * omega (t3 * -f', t3 * e') (t2 * -d', t2 * c') *
          omega (t1 * -b', t1 * a') (e, f) +
        (omega (t3 * -f', t3 * e') (t1 * -b', t1 * a') * omega (a, b) (e, f) *
          omega (c, d) (t2 * -d', t2 * c') +
        (omega (t3 * -f', t3 * e') (t1 * -b', t1 * a') * omega (a, b) (t2 * -d', t2 * c') *
          omega (c, d) (e, f) +
        (omega (t3 * -f', t3 * e') (c, d) * omega (a, b) (e, f) *
          omega (t1 * -b', t1 * a') (t2 * -d', t2 * c') +
         omega (t3 * -f', t3 * e') (c, d) * omega (a, b) (t2 * -d', t2 * c') *
          omega (t1 * -b', t1 * a') (e, f)))))))) =
        (t1 * t2 * t3) / 8 * (-3 * ((a * a' + b * b') * (c * c' + d * d') * (e * e' + f * f')) +
          ((a * b' + a' * b) * (c * d' + c' * d) - (a * b' - a' * b) * (c * d' - c' * d) +
            (a * a' - b * b') * (c * c' - d * d')) * (e * e' + f * f') +
          ((c * d' + c' * d) * (e * f' + e' * f) - (c * d' - c' * d) * (e * f' - e' * f) +
            (c * c' - d * d') * (e * e' - f * f')) * (a * a' + b * b') +
          ((e * f' + e' * f) * (a * b' + a' * b) - (e * f' - e' * f) * (a * b' - a' * b) +
            (e * e' - f * f') * (a * a' - b * b')) * (c * c' + d * d') +
          ((a * b' + a' * b) * ((c * d' - c' * d) * (e * e' - f * f') -
              (c * c' - d * d') * (e * f' - e' * f)) -
            (a * b' - a' * b) * ((c * d' + c' * d) * (e * e' - f * f') -
              (c * c' - d * d') * (e * f' + e' * f)) +
            (a * a' - b * b') * ((c * d' + c' * d) * (e * f' - e' * f) -
              (c * d' - c' * d) * (e * f' + e' * f)))) := by
      simp only [omega]
      ring
    rw [key, np, nq, nr, p0, p1, p2, q0, q1, q2, r0, r1, r2]
    linear_combination (t1 * t2 * t3 / 8) * Complex.I * hdet -
      (t1 * t2 * t3 / 8) * (P1 * Q1 + Q1 * R1 + R1 * P1) * hI

lemma inner3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The cosine of an angle through directions of the sides. -/
lemma cos_dir (p q r : E3) (hq : p ≠ q) (hr : r ≠ p) :
    Real.cos (∠ q p r) = -(((‖p - q‖⁻¹ * (p 0 - q 0)) * (‖r - p‖⁻¹ * (r 0 - p 0)) +
      (‖p - q‖⁻¹ * (p 1 - q 1)) * (‖r - p‖⁻¹ * (r 1 - p 1))) +
      (‖p - q‖⁻¹ * (p 2 - q 2)) * (‖r - p‖⁻¹ * (r 2 - p 2))) := by
  have h1 : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hq)
  have h2 : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hr)
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, inner3,
    norm_sub_rev q p]
  simp only [PiLp.sub_apply]
  field_simp
  ring

/-- The law of cosines. -/
lemma cos_sides (p q r : E3) (hq : p ≠ q) (hr : r ≠ p) :
    Real.cos (∠ q p r) = (dist p q ^ 2 + dist r p ^ 2 - dist q r ^ 2) /
      (2 * dist p q * dist r p) := by
  have h1 : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hq)
  have h2 : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hr)
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    norm_sub_rev q p, sub_sub_sub_cancel_right, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  field_simp

lemma range3 (x : Fin 3 → E3) : Set.range x = {x 0, x 1, x 2} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro h
    rcases h with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

lemma cos_sum (p q r : E3) (h1 : p ≠ q) (h2 : q ≠ r) (h3 : r ≠ p) :
    1 ≤ Real.cos (∠ q p r) + Real.cos (∠ p q r) + Real.cos (∠ p r q) ∧
    (Real.cos (∠ q p r) + Real.cos (∠ p q r) + Real.cos (∠ p r q) = 1 ↔
      Collinear ℝ {p, q, r}) := by
  have e1 := cos_sides p q r h1 h3
  have e2 := cos_sides q r p h2 h1
  have e3 := cos_sides r p q h3 h2
  rw [EuclideanGeometry.angle_comm r q p] at e2
  have ha := dist_pos.2 h1
  have hb := dist_pos.2 h2
  have hc := dist_pos.2 h3
  have t1 : 0 ≤ dist q r + dist r p - dist p q := by
    have := dist_triangle q r p
    rw [dist_comm q p] at this
    linarith
  have t2 : 0 ≤ dist p q + dist r p - dist q r := by
    have := dist_triangle r p q
    rw [dist_comm r q] at this
    linarith
  have t3 : 0 ≤ dist p q + dist q r - dist r p := by
    have := dist_triangle p q r
    rw [dist_comm p r] at this
    linarith
  have key : Real.cos (∠ q p r) + Real.cos (∠ p q r) + Real.cos (∠ p r q) = 1 +
      (dist q r + dist r p - dist p q) * (dist p q + dist r p - dist q r) *
        (dist p q + dist q r - dist r p) / (2 * dist p q * dist q r * dist r p) := by
    rw [e1, e2, e3]
    field_simp
    ring
  rw [key]
  have hden : 0 < 2 * dist p q * dist q r * dist r p := by positivity
  refine ⟨by
    have := div_nonneg (mul_nonneg (mul_nonneg t1 t2) t3) hden.le
    linarith, ?_⟩
  constructor
  · intro h
    have h0 : (dist q r + dist r p - dist p q) * (dist p q + dist r p - dist q r) *
        (dist p q + dist q r - dist r p) / (2 * dist p q * dist q r * dist r p) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · have hw : Wbtw ℝ q r p := dist_add_dist_eq_iff.1 (by rw [dist_comm q p]; linarith)
          have := hw.collinear
          have hset : ({q, r, p} : Set E3) = {p, q, r} := by
            ext y
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          rwa [hset] at this
        · have hw : Wbtw ℝ r p q := dist_add_dist_eq_iff.1 (by rw [dist_comm r q]; linarith)
          have := hw.collinear
          have hset : ({r, p, q} : Set E3) = {p, q, r} := by
            ext y
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          rwa [hset] at this
      · have hw : Wbtw ℝ p q r := dist_add_dist_eq_iff.1 (by rw [dist_comm p r]; linarith)
        exact hw.collinear
    · exact absurd h0 hden.ne'
  · intro h
    have h0 : (dist q r + dist r p - dist p q) * (dist p q + dist r p - dist q r) *
        (dist p q + dist q r - dist r p) = 0 := by
      rcases h.wbtw_or_wbtw_or_wbtw with hw | hw | hw
      · have := hw.dist_add_dist
        rw [dist_comm p r] at this
        rw [this, sub_self, mul_zero]
      · have := hw.dist_add_dist
        rw [dist_comm q p] at this
        rw [this, sub_self, zero_mul, zero_mul]
      · have := hw.dist_add_dist
        rw [dist_comm r q] at this
        rw [show dist p q + dist r p - dist q r = 0 by linarith, mul_zero, zero_mul]
    rw [h0, zero_div, add_zero]

end OMA.Proof_mo_446171

open OMA.S_mo_446171 OMA.Proof_mo_446171 EuclideanGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_446171.main := by
  intro x hx psi hpsi
  have n01 : x 0 ≠ x 1 := fun h => absurd (hx h) (by decide)
  have n12 : x 1 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have n20 : x 2 ≠ x 0 := fun h => absurd (hx h) (by decide)
  have h01 := hpsi 0 1 (by decide)
  have h12 := hpsi 1 2 (by decide)
  have h20 := hpsi 2 0 (by decide)
  have h10 := hpsi 1 0 (by decide)
  have h21 := hpsi 2 1 (by decide)
  have h02 := hpsi 0 2 (by decide)
  rw [← neg_sub] at h10 h21 h02
  obtain ⟨t1, ht1, e1⟩ := antipodal _ _ _ h01 h10
  obtain ⟨t2, ht2, e2⟩ := antipodal _ _ _ h12 h21
  obtain ⟨t3, ht3, e3⟩ := antipodal _ _ _ h20 h02
  have co : ∀ (u : ℂ × ℂ) (p q : E3), IsHopfLift u (p - q) → ∀ k : Fin 3,
      hopf u k = ‖p - q‖⁻¹ * (p k - q k) := by
    intro u p q h k
    rw [h.2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hdet : hopf (psi 0 1) 0 * (hopf (psi 1 2) 1 * hopf (psi 2 0) 2 -
      hopf (psi 1 2) 2 * hopf (psi 2 0) 1) - hopf (psi 0 1) 1 * (hopf (psi 1 2) 0 *
      hopf (psi 2 0) 2 - hopf (psi 1 2) 2 * hopf (psi 2 0) 0) + hopf (psi 0 1) 2 *
      (hopf (psi 1 2) 0 * hopf (psi 2 0) 1 - hopf (psi 1 2) 1 * hopf (psi 2 0) 0) = 0 := by
    simp only [co _ _ _ h01, co _ _ _ h12, co _ _ _ h20]
    ring
  have hdet' := congrArg (fun r : ℝ => (r : ℂ)) hdet
  push_cast at hdet'
  obtain ⟨hD, hN⟩ := poly _ _ _ _ _ _ _ _ _ _ _ _ t1 t2 t3 psi rfl rfl rfl e1 e2 e3
    (cnorm _ h01.1) (cnorm _ h12.1) (cnorm _ h20.1) _ _ _ _ _ _ _ _ _
    (chopf0 _) (chopf1 _) (chopf2 _) (chopf0 _) (chopf1 _) (chopf2 _)
    (chopf0 _) (chopf1 _) (chopf2 _) hdet'
  have ht : -(t1 * t2 * t3) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ht1 ht2) ht3)
  have c0 := cos_dir (x 0) (x 1) (x 2) n01 n20
  have c1 := cos_dir (x 1) (x 2) (x 0) n12 n01
  have c2 := cos_dir (x 2) (x 0) (x 1) n20 n12
  rw [EuclideanGeometry.angle_comm] at c1
  have hval : D 3 psi = ((3 + Real.cos (∠ (x 1) (x 0) (x 2)) + Real.cos (∠ (x 0) (x 1) (x 2)) +
        Real.cos (∠ (x 0) (x 2) (x 1))) / 8 : ℝ) := by
    unfold D
    rw [hD, hN, mul_div_cancel_left₀ _ ht, c0, c1, c2]
    simp only [co _ _ _ h01, co _ _ _ h12, co _ _ _ h20]
    push_cast
    ring
  obtain ⟨b1, b2⟩ := cos_sum (x 0) (x 1) (x 2) n01 n12 n20
  refine ⟨by rw [hD]; exact ht, hval, ?_, ?_, ?_⟩
  · rw [hval, Complex.ofReal_re]
    linarith
  · rw [hval, Complex.ofReal_re]
    linarith
  · rw [hval, Complex.ofReal_re, range3, ← b2]
    constructor <;> intro h <;> linarith
