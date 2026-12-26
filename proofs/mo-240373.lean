import OMAStatements.S_mo_240373
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_240373

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F}

lemma lip (hf : Submetry f) (x y : E) : ‖f x - f y‖ ≤ ‖x - y‖ := by
  have h : f x ∈ Metric.closedBall (f y) ‖x - y‖ := by
    rw [← hf y]
    exact ⟨x, by simp [dist_eq_norm], rfl⟩
  simpa [dist_eq_norm] using h

lemma lift (hf : Submetry f) (p : E) (v : F) : ∃ a : E, ‖a‖ ≤ ‖v‖ ∧ f (p + a) = f p + v := by
  have h : f p + v ∈ f '' Metric.closedBall p ‖v‖ := by
    rw [hf p]; simp [dist_eq_norm]
  obtain ⟨q, hq, h2⟩ := h
  exact ⟨q - p, by simpa [dist_eq_norm] using hq, by simpa using h2⟩

lemma ray (hf : Submetry f) (p u : E) (v : F) (hu : ‖u‖ ≤ ‖v‖) (h : f (p - u) = f p - v)
    (t : ℝ) (ht : 0 ≤ t) : f (p + t • u) = f p + t • v := by
  obtain ⟨a, ha, h2⟩ := lift hf p (t • v)
  have h3 := lip hf (p + a) (p - u)
  rw [h2, h, show f p + t • v - (f p - v) = (t + 1) • v by module,
    show p + a - (p - u) = a + u by abel, norm_smul, Real.norm_of_nonneg (by linarith)] at h3
  rw [norm_smul, Real.norm_of_nonneg ht] at ha
  have e1 := norm_add_sq_real a u
  have e2 := norm_sub_sq_real a (t • u)
  rw [inner_smul_right, norm_smul, Real.norm_of_nonneg ht] at e2
  have k1 : ‖a‖ ^ 2 ≤ (t * ‖v‖) ^ 2 := by gcongr
  have k2 : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
  have k3 : ((t + 1) * ‖v‖) ^ 2 ≤ ‖a + u‖ ^ 2 := by gcongr
  have k4 : ‖a - t • u‖ ^ 2 ≤ 0 := by
    have m1 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 + t)
    have m2 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ t + t ^ 2)
    have m3 := mul_le_mul_of_nonneg_left k3 ht
    rw [e1] at m3
    rw [e2]
    linarith
  have k5 : a - t • u = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm k4 (by positivity))
  rw [← sub_eq_zero.1 k5, h2]

lemma half (hf : Submetry f) (p u : E) (v : F) (hu : ‖u‖ ≤ ‖v‖)
    (h : ∀ t : ℝ, 0 ≤ t → f (p + t • u) = f p + t • v) (x : E) :
    inner ℝ (x - p) u ≤ inner ℝ (f x - f p) v := by
  by_contra hc
  push Not at hc
  set d := inner ℝ (x - p) u - inner ℝ (f x - f p) v with hd
  have hd0 : 0 < d := by linarith
  set t := (‖x - p‖ ^ 2 + 1) / d with htd
  have ht : 0 ≤ t := by positivity
  have htd' : t * d = ‖x - p‖ ^ 2 + 1 := by rw [htd]; field_simp
  have h3 := lip hf x (p + t • u)
  rw [h t ht, ← sub_sub, ← sub_sub] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [norm_sub_sq_real (f x - f p) (t • v), norm_sub_sq_real (x - p) (t • u), inner_smul_right,
    inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow] at h4
  have k2 : ‖t‖ ^ 2 * ‖u‖ ^ 2 ≤ ‖t‖ ^ 2 * ‖v‖ ^ 2 := by gcongr
  have := sq_nonneg ‖f x - f p‖
  have := sq_nonneg ‖x - p‖
  rw [hd] at htd'
  linarith

lemma key (hf : Submetry f) (v : F) : ∃ u : E, ‖u‖ ≤ ‖v‖ ∧ f u = f 0 + v ∧
    ∀ x, inner ℝ x u = inner ℝ (f x - f 0) v := by
  obtain ⟨a, ha, h⟩ := lift hf 0 (-v)
  have r1 := ray hf 0 (-a) v (by simpa using ha) (by simpa [sub_eq_add_neg] using h)
  have h1 := r1 1 zero_le_one
  have r2 := ray hf 0 a (-v) ha (by simpa using h1)
  refine ⟨-a, by simpa using ha, by simpa using h1, fun x => le_antisymm ?_ ?_⟩
  · simpa using half hf 0 (-a) v (by simpa using ha) r1 x
  · have := half hf 0 a (-v) ha r2 x
    rw [sub_zero, inner_neg_right] at this
    rw [inner_neg_right]
    linarith

lemma struct (hf : Submetry f) : ∃ (L : E →ₗ[ℝ] F) (S : F →ₗᵢ[ℝ] E),
    (∀ x, f x = f 0 + L x) ∧ (∀ y, L (S y) = y) ∧ ∀ y z, inner ℝ (S y) z = inner ℝ y (L z) := by
  choose S h1 h2 h3 using key hf
  let L : E →ₗ[ℝ] F :=
    { toFun := fun x => f x - f 0
      map_add' := fun x y => by
        refine ext_inner_right ℝ fun v => ?_
        rw [inner_add_left, ← h3, ← h3, ← h3, inner_add_left]
      map_smul' := fun c x => by
        refine ext_inner_right ℝ fun v => ?_
        rw [RingHom.id_apply, inner_smul_left, ← h3, ← h3, inner_smul_left] }
  have hL : ∀ x, L x = f x - f 0 := fun _ => rfl
  have h4 : ∀ y z, inner ℝ (S y) z = inner ℝ y (L z) := fun y z => by
    rw [real_inner_comm, h3, real_inner_comm, hL]
  have h5 : ∀ y, L (S y) = y := fun y => by rw [hL, h2]; abel
  let S' : F →ₗᵢ[ℝ] E :=
    { toFun := S
      map_add' := fun x y => by
        refine ext_inner_right ℝ fun v => ?_
        rw [inner_add_left, h4, h4, h4, inner_add_left]
      map_smul' := fun c x => by
        refine ext_inner_right ℝ fun v => ?_
        rw [RingHom.id_apply, inner_smul_left, h4, h4, inner_smul_left]
      norm_map' := fun y => by
        refine le_antisymm (h1 y) ?_
        have := lip hf (S y) 0
        rw [h2] at this
        simpa using this }
  exact ⟨L, S', fun x => by rw [hL]; abel, h5, h4⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_240373.main := by
  intro E F _ _ _ _ f hf
  obtain ⟨L, S, h1, h2, h3⟩ := struct hf
  have hfc : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      simpa [dist_eq_norm] using lip hf x y)).continuous
  refine ⟨⟨L, h1, fun y => ⟨S y, h2 y, h3 y⟩⟩, ?_, ?_⟩
  · refine ⟨{ toFun := fun x => (f x, ⟨x - S (f x - f 0), ?_⟩)
              invFun := fun y => y.2.1 + S (y.1 - f 0)
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, fun x => rfl⟩
    · have := h1 x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [h1, map_sub, h2, this]; simp
    · intro x; simp
    · rintro ⟨y, k, hk⟩
      have hk' : L k = 0 := by
        have : f k = f 0 := hk
        rw [h1 k] at this; simpa using this
      have : f (k + S (y - f 0)) = y := by rw [h1, map_add, hk', h2]; abel
      refine Prod.ext this (Subtype.ext ?_)
      change k + S (y - f 0) - S (f (k + S (y - f 0)) - f 0) = k
      rw [this, add_sub_cancel_right]
    · have := S.continuous
      fun_prop
    · have := S.continuous
      fun_prop
  · intro p q hpq
    set w := q - p with hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
    set k := w - S (L w) with hk
    have hLk : L k = 0 := by rw [hk, map_sub, h2, sub_self]
    have hin : ∀ z, L z = 0 → inner ℝ w z = inner ℝ k z := fun z hz => by
      rw [hk, inner_sub_left w (S (L w)) z, h3, hz, inner_zero_right, sub_zero]
    have hpy : ‖w‖ ^ 2 = ‖k‖ ^ 2 + ‖L w‖ ^ 2 := by
      have e := norm_add_sq_real k (S (L w))
      rw [real_inner_comm, h3, hLk, inner_zero_right, S.norm_map, hk, sub_add_cancel] at e
      rw [hk]; linarith
    have hleast : IsLeast ((fun x => InnerProductGeometry.angle w (x - p)) '' (f ⁻¹' {f p}))
        (Real.arccos (‖k‖ / ‖w‖)) := by
      constructor
      · refine ⟨p + k, ?_, ?_⟩
        · simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [h1, map_add, hLk, add_zero, ← h1]
        · simp only [add_sub_cancel_left, InnerProductGeometry.angle]
          rw [hin k hLk, real_inner_self_eq_norm_sq]
          congr 1
          by_cases h0 : ‖k‖ = 0
          · simp [h0]
          · field_simp
      · rintro _ ⟨x, hx, rfl⟩
        have hx' : L (x - p) = 0 := by
          have : f x = f p := hx
          rw [h1 x, h1 p] at this
          rw [map_sub, sub_eq_zero]; exact add_left_cancel this
        simp only [InnerProductGeometry.angle]
        apply Real.arccos_le_arccos
        rw [hin _ hx']
        by_cases h0 : ‖x - p‖ = 0
        · rw [h0]; simp; positivity
        · have h0' : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          rw [div_le_div_iff₀ (by positivity) hw0]
          have := real_inner_le_norm k (x - p)
          nlinarith
    rw [hleast.csInf_eq, Real.sin_arccos, dist_comm, dist_comm p q, dist_eq_norm, dist_eq_norm,
      ← hw, h1 q, h1 p, add_sub_add_left_eq_sub, ← map_sub, ← hw]
    have : 1 - (‖k‖ / ‖w‖) ^ 2 = (‖L w‖ / ‖w‖) ^ 2 := by
      field_simp; linarith
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
