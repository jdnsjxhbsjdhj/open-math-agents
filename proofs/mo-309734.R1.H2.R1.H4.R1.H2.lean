import OMAReductions.R_mo_309734_R1_H2_R1_H4_R1
import Mathlib

/-!
Transverse faces: a retraction `F` that is close to a linear projection `P` near a fixed point `o` has a fixed point in
an `(N - n)`-simplex `τ` if and only if `τ` meets the plane `o + range P`.

A segment in `τ` parallel to a vector `v` ends on a proper face, which is far from the fixed points of `F`. Hence `v` makes
a definite angle with `range P` (`htr`), and `v ↦ v - P v` is a bijection from the directions of `τ` onto `ker P`
(`hsol`). From a fixed point one reaches the plane by solving a linear equation, and from a point of the plane one
reaches a fixed point through the contraction principle. The solutions stay in `τ`, because the way out of `τ` leads
through a proper face.
-/

-- Credit: @nlhoahiep

section
open Metric OMA.R_mo_309734_R1_H2_R1_H4_R1

/-- From a point of a simplex, a segment parallel to the simplex either stays in it or meets a proper face. -/
theorem exit_face {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : Finset V) {q v : V}
    (hq : q ∈ convexHull ℝ (τ : Set V)) (hv : v ∈ vectorSpan ℝ (τ : Set V)) (hv0 : v ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ (1 ≤ s → q + v ∈ convexHull ℝ (τ : Set V)) ∧
      ∃ σ ⊂ τ, σ.Nonempty ∧ q + s • v ∈ convexHull ℝ (σ : Set V) := by
  classical
  obtain ⟨a, ha0, ha1, haq⟩ := (mem_hull_iff τ q).1 hq
  obtain ⟨c, hc, d, hd, l, hl⟩ :=
    vectorSpan_eq_diff τ (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨q, hq⟩)) hv
  obtain ⟨α, -, hα1, hαc⟩ := (mem_hull_iff τ c).1 hc
  obtain ⟨β, -, hβ1, hβd⟩ := (mem_hull_iff τ d).1 hd
  let u : V → ℝ := fun w => l * (α w - β w)
  have hu1 : ∑ w ∈ τ, u w = 0 := by
    simp only [u]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hα1, hβ1, sub_self, mul_zero]
  have huv : ∑ w ∈ τ, u w • w = v := by
    simp only [u, mul_smul, sub_smul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, hαc, hβd, hl]
  obtain ⟨s, hs, h1, w, hw, -, h2⟩ := first_zero τ a u ha0 (by
    by_contra! hpos
    exact hv0 (huv ▸ Finset.sum_eq_zero fun w hw => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg hpos).1 hu1 w hw, zero_smul]))
  have h3 := mem_hull_erase τ _ h1
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, ha1, mul_zero, add_zero]) hw h2
  rw [show ∑ w ∈ τ, (a w + s * u w) • w = q + s • v by
    simp only [add_smul, mul_smul]; rw [Finset.sum_add_distrib, ← Finset.smul_sum, huv, haq]] at h3
  refine ⟨s, hs, fun hs1 => ?_, τ.erase w, Finset.erase_ssubset hw,
    Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h3⟩), h3⟩
  have := (convex_convexHull ℝ _).add_smul_mem hq
    (convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset w τ)) h3)
    ⟨inv_nonneg.2 hs, inv_le_one_of_one_le₀ hs1⟩
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this

/-- The step `H2` for one simplex: `m * b` is the radius of the search, `M` the bound to reach. -/
theorem transverse_faces {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : V →L[ℝ] V) (F : V → V) (o : V) {b ρ k l M : ℝ} (m : ℝ) (hb : 0 < b) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hk0 : 0 ≤ k) (hm0 : 0 ≤ m) (hl : 1 ≤ l) (hmk : ρ * m = 32 * (l * k))
    (hlm : l * m ≤ ρ / 4) (hM : m * b ≤ M) (hP : ∀ v, ‖P v‖ ≤ l * ‖v‖)
    (hPP : ∀ v, P (P v) = P v) (hFo : F o = o) (hFF : ∀ x, F (F x) = F x)
    (hest : ∀ x ∈ closedBall o (2 * b), ∀ y ∈ closedBall o (2 * b),
      ‖F x - F y - P (x - y)‖ ≤ k * ‖x - y‖)
    (τ : Finset V) (hτ : (τ : Set V) ⊆ closedBall o b)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (τ : Set V)) +
      Module.finrank ℝ (LinearMap.range (P : V →ₗ[ℝ] V)) = Module.finrank ℝ V)
    (hav : ∀ s ⊂ τ, s.Nonempty → ∀ x ∈ convexHull ℝ (s : Set V), ∀ y, F y = y → ρ * b ≤ dist x y) :
    (∀ x ∈ convexHull ℝ (τ : Set V), F x = x → ∃ y ∈ convexHull ℝ (τ : Set V),
      y - o ∈ LinearMap.range (P : V →ₗ[ℝ] V) ∧ dist x y ≤ M) ∧
    ∀ y ∈ convexHull ℝ (τ : Set V), y - o ∈ LinearMap.range (P : V →ₗ[ℝ] V) →
      ∃ x ∈ convexHull ℝ (τ : Set V), F x = x ∧ dist x y ≤ M := by
  have hl0 : 0 < l := by linarith
  have hmρ : m ≤ ρ / 4 := (le_mul_of_one_le_left hm0 hl).trans hlm
  have hlk : 32 * (l * k) ≤ ρ / 4 := by
    linarith [mul_le_mul_of_nonneg_left hmρ hρ.le, mul_le_mul_of_nonneg_left hρ1 hρ.le]
  have hk : 128 * k ≤ ρ := by linarith [le_mul_of_one_le_left hk0 hl]
  have hmkb : ρ * (m * b) = 32 * (l * k) * b := by rw [← mul_assoc, hmk]
  have hball := convexHull_min hτ (convex_closedBall o b)
  have hbig : closedBall o b ⊆ closedBall o (2 * b) := closedBall_subset_closedBall (by linarith)
  have hoo : o ∈ closedBall o (2 * b) := mem_closedBall_self (by positivity)
  have hIP : ∀ u, ‖u - P u‖ ≤ 2 * l * ‖u‖ := fun u => by
    linarith [norm_sub_le u (P u), hP u, le_mul_of_one_le_left (norm_nonneg u) hl]
  -- a direction parallel to the simplex makes a definite angle with the plane
  have htr : ∀ q ∈ convexHull ℝ (τ : Set V), ‖o - q - P (o - q)‖ ≤ k * b →
      ∀ v ∈ vectorSpan ℝ (τ : Set V), ρ / 8 * ‖v‖ ≤ ‖v - P v‖ := by
    intro q hq hqT v hv
    by_contra! hlt
    obtain ⟨s, hs, -, σ, hσ, hσne, hz⟩ := exit_face τ hq hv (by rintro rfl; simp at hlt)
    have hzb := hball (convexHull_mono (Finset.coe_subset.2 hσ.1) hz)
    have h1 := dist_triangle_right (q + s • v) q o
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs] at h1
    have h2 : ‖s • (v - P v)‖ ≤ s * (ρ / 8 * ‖v‖) := by
      rw [norm_smul, Real.norm_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hlt.le hs
    have h3 := hav σ hσ hσne _ hz _ (hFF (q + s • v))
    rw [dist_eq_norm, show q + s • v - F (q + s • v) = s • (v - P v) - (o - q - P (o - q)) -
      (F (q + s • v) - F o - P (q + s • v - o)) by
        simp only [hFo, map_sub, map_add, map_smul]; module] at h3
    have h4 : s * ‖v‖ ≤ 2 * b := by linarith [mem_closedBall.1 hzb, mem_closedBall.1 (hball hq)]
    linarith [norm_sub_le_of_le (norm_sub_le_of_le h2 hqT) (hest _ (hbig hzb) o hoo),
      mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hzb) hk0,
      mul_le_mul_of_nonneg_left h4 hρ.le, mul_le_mul_of_nonneg_right hk hb.le, mul_pos hρ hb]
  -- hence `v ↦ v - P v` maps the directions of the simplex onto `ker P`
  have hsol : ∀ q ∈ convexHull ℝ (τ : Set V), ‖o - q - P (o - q)‖ ≤ k * b →
      ∀ u, ∃ v ∈ vectorSpan ℝ (τ : Set V), v - P v = u - P u := fun q hq hqT u => by
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by have := (P : V →ₗ[ℝ] V).finrank_range_add_finrank_ker; omega)).1
      ((injective_iff_map_eq_zero (((LinearMap.id - (P : V →ₗ[ℝ] V)) ∘ₗ
        (vectorSpan ℝ (τ : Set V)).subtype).codRestrict (LinearMap.ker (P : V →ₗ[ℝ] V))
          fun v => by simp [hPP])).2 fun v hv => Subtype.ext (norm_le_zero_iff.1
            (nonpos_of_mul_nonpos_right ((htr q hq hqT v v.2).trans_eq (by
              rw [show (v : V) - P v = 0 from congrArg Subtype.val hv, norm_zero])) (by positivity))))
      ⟨u - P u, by simp [hPP]⟩
    exact ⟨v, v.2, congrArg Subtype.val hv⟩
  refine ⟨fun x hx hFx => ?_, fun q hq hqW => ?_⟩
  · have hxb := hball hx
    have h1 : ‖o - x - P (o - x)‖ ≤ k * b := by
      have := hest o hoo x (hbig hxb)
      rw [hFx, hFo] at this
      linarith [mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm'.1 hxb) hk0]
    obtain ⟨v, hv, hvw⟩ := hsol x hx h1 (o - x)
    have h2 := htr x hx h1 v hv
    rw [hvw] at h2
    have h3 : ‖v‖ ≤ m * b := le_of_mul_le_mul_left (by
      linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk0 hl) hb.le,
        mul_nonneg hk0 hb.le]) hρ
    refine ⟨x + v, ?_, ⟨x + v - o, ?_⟩, (dist_self_add_right _ _).trans_le (h3.trans hM)⟩
    · rcases eq_or_ne v 0 with rfl | hv0
      · rwa [add_zero]
      obtain ⟨s, hs, hs1, σ, hσ, hσne, hz⟩ := exit_face τ hx hv hv0
      refine hs1 (not_lt.1 fun h => ?_)
      have := hav σ hσ hσne _ hz x hFx
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs] at this
      linarith [mul_le_of_le_one_left (norm_nonneg v) h.le, mul_le_mul_of_nonneg_right hmρ hb.le,
        mul_pos hρ hb]
    · show P (x + v - o) = _
      rw [show x + v - o = v - (o - x) by abel, map_sub]
      exact (sub_eq_sub_iff_sub_eq_sub.1 hvw).symm
  · obtain ⟨u, hu⟩ := hqW
    have hPq : P (q - o) = q - o := by rw [← hu]; exact hPP u
    have hqb := hball hq
    have h1 : ‖o - q - P (o - q)‖ ≤ k * b := by
      rw [← neg_sub q o, map_neg, hPq, sub_self, norm_zero]; positivity
    choose S hSD hS using hsol q hq h1
    have hin : ∀ v, ‖v‖ ≤ m * b → q + v ∈ closedBall o (2 * b) := fun v hv => mem_closedBall.2 (by
      linarith [dist_triangle (q + v) q o, dist_self_add_left v q, mem_closedBall.1 hqb,
        mul_le_mul_of_nonneg_right hmρ hb.le, mul_le_mul_of_nonneg_right hρ1 hb.le])
    -- the contraction
    have hcon : ∀ v v', ‖v‖ ≤ m * b → ‖v'‖ ≤ m * b →
        ‖S (F (q + v) - q) - S (F (q + v') - q)‖ ≤ 1 / 2 * ‖v - v'‖ := by
      intro v v' hv hv'
      have e1 := htr q hq h1 _ (sub_mem (hSD (F (q + v) - q)) (hSD (F (q + v') - q)))
      have e2 := hest _ (hin v hv) _ (hin v' hv')
      rw [add_sub_add_left_eq_sub] at e2
      rw [map_sub, sub_sub_sub_comm, hS, hS, show F (q + v) - q - P (F (q + v) - q) -
        (F (q + v') - q - P (F (q + v') - q)) = F (q + v) - F (q + v') - P (v - v') -
          P (F (q + v) - F (q + v') - P (v - v')) by simp only [map_sub, hPP]; abel] at e1
      exact le_of_mul_le_mul_left (by
        linarith [hIP (F (q + v) - F (q + v') - P (v - v')), mul_le_mul_of_nonneg_left e2 hl0.le,
          mul_le_mul_of_nonneg_right hlk (norm_nonneg (v - v')),
          mul_nonneg hρ.le (norm_nonneg (v - v'))]) hρ
    obtain ⟨v, hvm, (hfix : S (F (q + v) - q) = v)⟩ :=
      fixed_point_ball (fun v => S (F (q + v) - q)) (ρ := m * b) (by positivity) (by
        simp only [add_zero]
        have e1 := htr q hq h1 _ (hSD (F q - q))
        have e2 := hest q (hbig hqb) o hoo
        rw [hS] at e1
        rw [hFo, hPq, sub_sub_sub_cancel_right] at e2
        exact le_of_mul_le_mul_left (by
          linarith [hIP (F q - q), mul_le_mul_of_nonneg_left e2 hl0.le,
            mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hqb) (mul_nonneg hl0.le hk0)]) hρ)
        hcon
    have hvD := hSD (F (q + v) - q)
    have hveq := hS (F (q + v) - q)
    rw [hfix] at hvD hveq
    -- the solution is a fixed point of `F`
    have hPz : P (q + v - F (q + v)) = q + v - F (q + v) := by
      rw [show q + v - F (q + v) = v - (F (q + v) - q) by abel, map_sub]
      exact (sub_eq_sub_iff_sub_eq_sub.1 hveq).symm
    have hFzb : F (q + v) ∈ closedBall o (2 * b) := by
      rw [mem_closedBall_iff_norm, show F (q + v) - o = F (q + v) - F o - P (q + v - o) + (q - o) + P v by
        rw [hFo, add_sub_right_comm, map_add, hPq]; abel]
      refine norm_add₃_le.trans ?_
      linarith [hest _ (hin v hvm) o hoo,
        mem_closedBall_iff_norm.1 hqb, mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 (hin v hvm)) hk0,
        hP v, mul_le_mul_of_nonneg_left hvm hl0.le, mul_le_mul_of_nonneg_right hlm hb.le,
        mul_le_mul_of_nonneg_right hk hb.le, mul_le_mul_of_nonneg_right hρ1 hb.le]
    have hFz : F (q + v) = q + v := by
      have e1 := hest _ (hin v hvm) _ hFzb
      rw [hFF, sub_self, zero_sub, norm_neg, hPz] at e1
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by
        linarith [mul_le_mul_of_nonneg_right (show k ≤ 1 / 2 by linarith)
          (norm_nonneg (q + v - F (q + v)))]))).symm
    refine ⟨q + v, ?_, hFz, (dist_self_add_left _ _).trans_le (hvm.trans hM)⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · rwa [add_zero]
    obtain ⟨s, hs, hs1, σ, hσ, hσne, hy⟩ := exit_face τ hq hvD hv0
    refine hs1 (not_lt.1 fun h => ?_)
    have := dist_triangle (q + s • v) q (q + v)
    rw [dist_self_add_left, dist_self_add_right, norm_smul, Real.norm_of_nonneg hs] at this
    linarith [hav σ hσ hσne _ hy _ hFz, mul_le_of_le_one_left (norm_nonneg v) h.le,
      mul_le_mul_of_nonneg_right hmρ hb.le, mul_pos hρ hb]

theorem OMA.solution : OMA.R_mo_309734_R1_H2_R1_H4_R1.H2 := by
  intro n N ρ ε hρ hε
  obtain ⟨r, hr, hr1, hrρ, hrε⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ ∧ r ≤ ε :=
    ⟨min (min ρ ε) 1, by positivity, by simp, by simp, by simp⟩
  refine ⟨r ^ 2 / 128, by positivity, fun l b P F o hl hb hP hPP hrk hFo hFF hest τ hτc hind hτb hav => ?_⟩
  have hl0 : 0 < l := by linarith
  have hnN := Submodule.finrank_le
    (LinearMap.range (P : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))))
  rw [hrk, finrank_euclideanSpace_fin] at hnN
  have h1 := hind.finrank_vectorSpan (n := N - n) (by rw [Fintype.card_coe]; omega)
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h1
  exact transverse_faces P F o (r / 4 / l ^ 3) hb hr hr1 (by positivity) (by positivity) hl (by field)
    ((mul_le_mul_of_nonneg_right (le_self_pow₀ hl three_ne_zero) (by positivity)).trans_eq (by field))
    (by gcongr; linarith) hP hPP hFo hFF hest τ hτb (by rw [h1, hrk, finrank_euclideanSpace_fin]; omega)
    fun s hs hsne x hx y hy => (mul_le_mul_of_nonneg_right hrρ hb.le).trans (hav s hs hsne x hx y hy)

end
