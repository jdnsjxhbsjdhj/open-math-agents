import OMAReductions.R_mo_196319_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

/-!
Proves OMA.R_mo_196319_R1_H4_R1.H1: Jung circumradius theorem in 9-dimensional
Euclidean space (every nonempty finite set of diameter at most 1 lies in a closed ball
of squared radius at most 9/20) together with the obtuse inner-product bound
inner (x - p) (y - p) ≤ -1/20 for unit-distance pairs around the Jung center p.
-/

namespace OMA.P_mo_196319_R1_H4_R1_H1

open Metric Finset
open scoped RealInnerProductSpace Classical

private lemma continuous_finset_sup'_norm_sq (F : Finset (OMA.S_mo_196319.Space 9))
    (hne : F.Nonempty) :
    Continuous (fun q : OMA.S_mo_196319.Space 9 => F.sup' hne (fun x => ‖x - q‖ ^ 2)) := by
  induction F using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have heq :
          (fun q : OMA.S_mo_196319.Space 9 => (insert a s).sup' hne (fun x => ‖x - q‖ ^ 2)) =
            fun q => max (‖a - q‖ ^ 2) (s.sup' hs (fun x => ‖x - q‖ ^ 2)) := by
        ext q
        exact Finset.sup'_insert hs (f := fun x => ‖x - q‖ ^ 2)
      rw [heq]
      have h1 : Continuous (fun q : OMA.S_mo_196319.Space 9 => ‖a - q‖ ^ 2) :=
        ((continuous_const.sub continuous_id).norm).pow 2
      exact h1.max (ih hs)
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      have heq :
          (fun q : OMA.S_mo_196319.Space 9 =>
            Finset.sup' (insert a (∅ : Finset (OMA.S_mo_196319.Space 9))) hne (fun x => ‖x - q‖ ^ 2)) =
            fun q => ‖a - q‖ ^ 2 := by
        ext q
        simp
      rw [heq]
      exact ((continuous_const.sub continuous_id).norm).pow 2

private lemma exists_global_min_sup_norm_sq (F : Finset (OMA.S_mo_196319.Space 9))
    (hne : F.Nonempty) (hdiam : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) :
    ∃ p : OMA.S_mo_196319.Space 9,
      ∀ q : OMA.S_mo_196319.Space 9,
        F.sup' hne (fun x => ‖x - p‖ ^ 2) ≤ F.sup' hne (fun x => ‖x - q‖ ^ 2) := by
  have ⟨x₀, hx₀⟩ := hne
  let f : OMA.S_mo_196319.Space 9 → ℝ := fun q => F.sup' hne (fun x => ‖x - q‖ ^ 2)
  have hcont : Continuous f := continuous_finset_sup'_norm_sq F hne
  have hcomp : IsCompact (Metric.closedBall x₀ 2) := isCompact_closedBall x₀ 2
  have hcb_ne : (Metric.closedBall x₀ 2).Nonempty := ⟨x₀, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hcb_ne hcont.continuousOn
  refine ⟨p, ?_⟩
  intro q
  by_cases hq : q ∈ Metric.closedBall x₀ 2
  · exact hp_min hq
  · have hfx0 : f x₀ ≤ 1 := by
      apply Finset.sup'_le
      intro x hx
      have hd : ‖x - x₀‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact hdiam x hx x₀ hx₀
      nlinarith [norm_nonneg (x - x₀)]
    have hfp : f p ≤ 1 := (hp_min (Metric.mem_closedBall_self (by norm_num))).trans hfx0
    have hgt : (2 : ℝ) < dist q x₀ := by
      simpa [Metric.mem_closedBall] using hq
    have hfq : 4 < f q := by
      have hle : ‖x₀ - q‖ ^ 2 ≤ f q := Finset.le_sup' (fun x => ‖x - q‖ ^ 2) hx₀
      have hnorm : (2 : ℝ) < ‖x₀ - q‖ := by
        rw [← dist_eq_norm, dist_comm]
        exact hgt
      nlinarith
    linarith

private lemma min_center_mem_convexHull (F : Finset (OMA.S_mo_196319.Space 9))
    (hne : F.Nonempty) (hdiam : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1)
    (p : OMA.S_mo_196319.Space 9)
    (hp : ∀ q : OMA.S_mo_196319.Space 9,
      F.sup' hne (fun x => ‖x - p‖ ^ 2) ≤ F.sup' hne (fun x => ‖x - q‖ ^ 2)) :
    p ∈ convexHull ℝ ((F.filter (fun x => ‖x - p‖ ^ 2 = F.sup' hne (fun y => ‖y - p‖ ^ 2)) :
      Finset (OMA.S_mo_196319.Space 9)) : Set (OMA.S_mo_196319.Space 9)) := by
  let R2 : ℝ := F.sup' hne (fun y => ‖y - p‖ ^ 2)
  let S : Finset (OMA.S_mo_196319.Space 9) := F.filter (fun x => ‖x - p‖ ^ 2 = R2)
  have hR2_le : R2 ≤ 1 := by
    have ⟨x₀, hx₀⟩ := hne
    have hfx0 : F.sup' hne (fun x => ‖x - x₀‖ ^ 2) ≤ 1 := by
      apply Finset.sup'_le
      intro x hx
      have hd : ‖x - x₀‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact hdiam x hx x₀ hx₀
      nlinarith [norm_nonneg (x - x₀)]
    exact (hp x₀).trans hfx0
  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hne (fun y => ‖y - p‖ ^ 2)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxmax.symm⟩⟩
  by_contra hnot
  let K : Set (OMA.S_mo_196319.Space 9) := convexHull ℝ (S : Set (OMA.S_mo_196319.Space 9))
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, subset_convexHull ℝ (S : Set (OMA.S_mo_196319.Space 9)) (Finset.mem_coe.mpr hx)⟩
  have hcont_d : Continuous (fun z : OMA.S_mo_196319.Space 9 => ‖z - p‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm).pow 2
  obtain ⟨q, hqK, hqmin⟩ := hKcomp.exists_isMinOn hKne hcont_d.continuousOn
  let v : OMA.S_mo_196319.Space 9 := q - p
  have hv_ne : v ≠ 0 := by
    intro h0
    have hqp : q = p := sub_eq_zero.mp h0
    rw [hqp] at hqK
    exact hnot hqK
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hinner_S : ∀ x ∈ S, ‖v‖ ^ 2 ≤ ⟪v, x - p⟫ := by
    intro x hxS
    have hxK : x ∈ K := subset_convexHull ℝ (S : Set (OMA.S_mo_196319.Space 9)) (Finset.mem_coe.mpr hxS)
    have hge0 : 0 ≤ ⟪v, x - q⟫ := by
      by_contra hlt
      push Not at hlt
      let t : ℝ := min 1 (-⟪v, x - q⟫ / (‖x - q‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ -⟪v, x - q⟫ / (‖x - q‖ ^ 2 + 1) := min_le_right _ _
      have hzK : (1 - t) • q + t • x ∈ K := hKconv hqK hxK (by linarith) ht_pos.le (by ring)
      have hmin := hqmin hzK
      have hdiff : ((1 - t) • q + t • x) - p = v + t • (x - q) := by
        simp only [v]
        module
      change ‖v‖ ^ 2 ≤ ‖((1 - t) • q + t • x) - p‖ ^ 2 at hmin
      rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
        real_inner_smul_right] at hmin
      have hmul : t * (‖x - q‖ ^ 2 + 1) ≤ -⟪v, x - q⟫ :=
        (le_div_iff₀ (by positivity)).mp ht_le2
      have hsq : t ^ 2 * ‖x - q‖ ^ 2 ≤ t * (t * (‖x - q‖ ^ 2 + 1)) := by
        nlinarith [sq_nonneg t, sq_nonneg ‖x - q‖]
      nlinarith
    have hsplit : x - p = (x - q) + v := by
      simp only [v]
      abel
    rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  let T : Finset (OMA.S_mo_196319.Space 9) := F \ S
  have hT_lt : ∀ y ∈ T, ‖y - p‖ ^ 2 < R2 := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    have hle : ‖y - p‖ ^ 2 ≤ R2 := Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hy.1
    have hne' : ‖y - p‖ ^ 2 ≠ R2 := fun heq => hy.2 (Finset.mem_filter.mpr ⟨hy.1, heq⟩)
    exact lt_of_le_of_ne hle hne'
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ y ∈ T, ‖y - (p + ε • v)‖ ^ 2 < R2 := by
    by_cases hTne : T.Nonempty
    · let M : ℝ := T.sup' hTne (fun y => ‖y - p‖ ^ 2)
      have hM_lt : M < R2 := by
        obtain ⟨y, hy, hyM⟩ := Finset.exists_mem_eq_sup' hTne (fun z => ‖z - p‖ ^ 2)
        have hMeq : M = ‖y - p‖ ^ 2 := hyM
        rw [hMeq]
        exact hT_lt y hy
      let B : ℝ := 2 * ‖v‖ + ‖v‖ ^ 2 + 1
      have hB_pos : 0 < B := by positivity
      let ε : ℝ := min (1 / 2) ((R2 - M) / (2 * B))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_bound : ε * B ≤ (R2 - M) / 2 := by
        have hle : ε ≤ (R2 - M) / (2 * B) := min_le_right _ _
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mp hle
        linarith
      refine ⟨ε, hε_pos, hε_lt1, ?_⟩
      intro y hy
      have hyM : ‖y - p‖ ^ 2 ≤ M := Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hy
      have hy1 : ‖y - p‖ ≤ 1 := by
        have hsq1 : ‖y - p‖ ^ 2 ≤ 1 := (hyM.trans hM_lt.le).trans hR2_le
        nlinarith [norm_nonneg (y - p)]
      have hcs : -⟪v, y - p⟫ ≤ ‖v‖ := by
        have h1 := abs_real_inner_le_norm v (y - p)
        have h2 := neg_le_abs ⟪v, y - p⟫
        nlinarith [norm_nonneg v]
      have hrew : y - (p + ε • v) = (y - p) - ε • v := by abel
      rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hε_pos.le,
        real_inner_smul_right, real_inner_comm]
      have hε_sq : ε ^ 2 ≤ ε := by nlinarith
      have hstep :
          ‖y - p‖ ^ 2 - 2 * (ε * ⟪v, y - p⟫) + (ε * ‖v‖) ^ 2 ≤ M + ε * B := by
        have hmul1 : -2 * ε * ⟪v, y - p⟫ ≤ 2 * ε * ‖v‖ := by nlinarith
        have hmul2 : (ε * ‖v‖) ^ 2 ≤ ε * ‖v‖ ^ 2 := by
          have : (ε * ‖v‖) ^ 2 = ε ^ 2 * ‖v‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hε_sq (sq_nonneg ‖v‖)
        have hBdef : ε * B = ε * (2 * ‖v‖) + ε * ‖v‖ ^ 2 + ε := by
          simp only [B]
          ring
        linarith
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro y hy
      exact absurd ⟨y, hy⟩ hTne
  rcases hex_eps with ⟨ε, hε_pos, hε_lt1, hT_ok⟩
  have hall_lt : ∀ z ∈ F, ‖z - (p + ε • v)‖ ^ 2 < R2 := by
    intro z hz
    by_cases hzS : z ∈ S
    · have hzp : ‖z - p‖ ^ 2 = R2 := (Finset.mem_filter.mp hzS).2
      have hin := hinner_S z hzS
      have hrew : z - (p + ε • v) = (z - p) - ε • v := by abel
      rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hε_pos.le,
        real_inner_smul_right, real_inner_comm]
      have hsq : (ε * ‖v‖) ^ 2 = ε ^ 2 * ‖v‖ ^ 2 := by ring
      have hmul : ε * ‖v‖ ^ 2 ≤ ε * ⟪v, z - p⟫ := mul_le_mul_of_nonneg_left hin hε_pos.le
      nlinarith [hv_pos]
    · exact hT_ok z (Finset.mem_sdiff.mpr ⟨hz, hzS⟩)
  have hsup_lt : F.sup' hne (fun z => ‖z - (p + ε • v)‖ ^ 2) < R2 := by
    obtain ⟨z, hz, hzmax⟩ := Finset.exists_mem_eq_sup' hne (fun z => ‖z - (p + ε • v)‖ ^ 2)
    rw [hzmax]
    exact hall_lt z hz
  exact not_lt_of_ge (hp (p + ε • v)) hsup_lt

end OMA.P_mo_196319_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1.H1 := by
  intro F hne hdiam
  obtain ⟨p, hp⟩ := OMA.P_mo_196319_R1_H4_R1_H1.exists_global_min_sup_norm_sq F hne hdiam
  let R2 : ℝ := F.sup' hne (fun y => ‖y - p‖ ^ 2)
  let S : Finset (OMA.S_mo_196319.Space 9) := F.filter (fun x => ‖x - p‖ ^ 2 = R2)
  have hp_hull : p ∈ convexHull ℝ (S : Set (OMA.S_mo_196319.Space 9)) :=
    OMA.P_mo_196319_R1_H4_R1_H1.min_center_mem_convexHull F hne hdiam p hp
  let A : Finset (OMA.S_mo_196319.Space 9) := Caratheodory.minCardFinsetOfMemConvexHull hp_hull
  have hAS : (A : Set (OMA.S_mo_196319.Space 9)) ⊆ (S : Set (OMA.S_mo_196319.Space 9)) :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hp_hull
  have hpA : p ∈ convexHull ℝ (A : Set (OMA.S_mo_196319.Space 9)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull hp_hull
  have hAind : AffineIndependent ℝ ((↑) : A → OMA.S_mo_196319.Space 9) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hp_hull
  have hAcard : A.card ≤ 10 := by
    have h1 := hAind.card_le_finrank_succ
    have h2 :
        Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : A → OMA.S_mo_196319.Space 9))) ≤
          Module.finrank ℝ (OMA.S_mo_196319.Space 9) :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ (OMA.S_mo_196319.Space 9) = 9 := by
      simp [OMA.S_mo_196319.Space]
    have h4 : Fintype.card A = A.card := Fintype.card_coe A
    omega
  rw [A.finite_toSet.convexHull_eq] at hpA
  rcases hpA with ⟨w, hw_nonneg, hw_sum, hw_center⟩
  have htf : A.finite_toSet.toFinset = A := by
    ext x
    simp
  rw [htf] at hw_sum hw_center
  have hsum_vec : ∑ x ∈ A, w x • (x - p) = 0 := by
    have hcm : ∑ x ∈ A, w x • x = p := by
      rw [← hw_center, Finset.centerMass_eq_of_sum_1 A id hw_sum]
      simp
    calc
      ∑ x ∈ A, w x • (x - p) = (∑ x ∈ A, w x • x) - ∑ x ∈ A, w x • p := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
      _ = p - (∑ x ∈ A, w x) • p := by rw [hcm, ← Finset.sum_smul]
      _ = 0 := by simp [hw_sum]
  have hnorm0 : 2 * ‖∑ x ∈ A, w x • (x - p)‖ ^ 2 = 0 := by
    rw [hsum_vec]
    simp
  have hAx_norm : ∀ x ∈ A, ‖x - p‖ ^ 2 = R2 := by
    intro x hx
    have hxS : x ∈ S := hAS hx
    exact (Finset.mem_filter.mp hxS).2
  have hAx_F : ∀ x ∈ A, x ∈ F := by
    intro x hx
    have hxS : x ∈ S := hAS hx
    exact (Finset.mem_filter.mp hxS).1
  have hexpand :
      2 * ‖∑ x ∈ A, w x • (x - p)‖ ^ 2 =
        ∑ x ∈ A, ∑ y ∈ A, w x * w y * (2 * R2 - ‖x - y‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [real_inner_smul_left, real_inner_smul_right]
    have hsub := norm_sub_sq_real (x - p) (y - p)
    have hxy : (x - p) - (y - p) = x - y := by abel
    rw [hxy, hAx_norm x hx, hAx_norm y hy] at hsub
    have hinner_eq : 2 * inner ℝ (x - p) (y - p) = 2 * R2 - ‖x - y‖ ^ 2 := by linarith
    calc
      2 * (w x * (w y * inner ℝ (x - p) (y - p))) = w x * w y * (2 * inner ℝ (x - p) (y - p)) := by ring
      _ = w x * w y * (2 * R2 - ‖x - y‖ ^ 2) := by rw [hinner_eq]
  have h2R2_eq :
      2 * R2 = ∑ x ∈ A, ∑ y ∈ A, w x * w y * ‖x - y‖ ^ 2 := by
    have hsplit :
        ∑ x ∈ A, ∑ y ∈ A, w x * w y * (2 * R2 - ‖x - y‖ ^ 2) =
          (∑ x ∈ A, ∑ y ∈ A, w x * w y * (2 * R2)) -
          (∑ x ∈ A, ∑ y ∈ A, w x * w y * ‖x - y‖ ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hconst : ∑ x ∈ A, ∑ y ∈ A, w x * w y * (2 * R2) = 2 * R2 := by
      calc
        ∑ x ∈ A, ∑ y ∈ A, w x * w y * (2 * R2)
            = (∑ x ∈ A, w x) * (∑ y ∈ A, w y) * (2 * R2) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = 2 * R2 := by simp [hw_sum]
    linarith
  have hdist_le :
      ∑ x ∈ A, ∑ y ∈ A, w x * w y * ‖x - y‖ ^ 2 ≤ 1 - ∑ x ∈ A, w x ^ 2 := by
    have hterm :
        ∀ x ∈ A, ∀ y ∈ A,
          w x * w y * ‖x - y‖ ^ 2 ≤ w x * w y - if x = y then w x ^ 2 else 0 := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy
        simp [sq]
      · simp only [if_neg hxy, sub_zero]
        have hd : ‖x - y‖ ≤ 1 := by
          rw [← dist_eq_norm]
          exact hdiam x (hAx_F x hx) y (hAx_F y hy)
        have hsq1 : ‖x - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - y)]
        have hwx : 0 ≤ w x := hw_nonneg x hx
        have hwy : 0 ≤ w y := hw_nonneg y hy
        have hwxy : 0 ≤ w x * w y := mul_nonneg hwx hwy
        nlinarith
    calc
      ∑ x ∈ A, ∑ y ∈ A, w x * w y * ‖x - y‖ ^ 2
          ≤ ∑ x ∈ A, ∑ y ∈ A, (w x * w y - if x = y then w x ^ 2 else 0) := by
            apply Finset.sum_le_sum
            intro x hx
            apply Finset.sum_le_sum
            intro y hy
            exact hterm x hx y hy
      _ = (∑ x ∈ A, ∑ y ∈ A, w x * w y) - ∑ x ∈ A, ∑ y ∈ A, (if x = y then w x ^ 2 else 0) := by
            simp_rw [Finset.sum_sub_distrib]
      _ = (∑ x ∈ A, w x) * (∑ y ∈ A, w y) - ∑ x ∈ A, w x ^ 2 := by
            congr 1
            · rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
            · apply Finset.sum_congr rfl
              intro x hx
              simp [hx]
      _ = 1 - ∑ x ∈ A, w x ^ 2 := by simp [hw_sum]
  have hcs : (1 : ℝ) ≤ (10 : ℝ) * ∑ x ∈ A, w x ^ 2 := by
    have hcs_base : (∑ x ∈ A, w x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, w x ^ 2 := by
      have hnn : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, (w x - w y) ^ 2 :=
        Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
      have hexp :
          ∑ x ∈ A, ∑ y ∈ A, (w x - w y) ^ 2 =
            2 * ((A.card : ℝ) * ∑ x ∈ A, w x ^ 2 - (∑ x ∈ A, w x) ^ 2) := by
        have h1 : ∀ x ∈ A, ∑ y ∈ A, (w x - w y) ^ 2 =
            (A.card : ℝ) * w x ^ 2 - 2 * w x * (∑ y ∈ A, w y) + ∑ y ∈ A, w y ^ 2 := by
          intro x _
          calc
            ∑ y ∈ A, (w x - w y) ^ 2
                = ∑ y ∈ A, (w x ^ 2 - 2 * w x * w y + w y ^ 2) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  ring
            _ = (∑ _y ∈ A, w x ^ 2) - (∑ y ∈ A, 2 * w x * w y) + ∑ y ∈ A, w y ^ 2 := by
                  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = (A.card : ℝ) * w x ^ 2 - 2 * w x * (∑ y ∈ A, w y) + ∑ y ∈ A, w y ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        calc
          ∑ x ∈ A, ∑ y ∈ A, (w x - w y) ^ 2
              = ∑ x ∈ A, ((A.card : ℝ) * w x ^ 2 - 2 * w x * (∑ y ∈ A, w y) + ∑ y ∈ A, w y ^ 2) :=
                Finset.sum_congr rfl h1
          _ = (∑ x ∈ A, (A.card : ℝ) * w x ^ 2) - (∑ x ∈ A, 2 * w x * (∑ y ∈ A, w y)) +
                ∑ _x ∈ A, ∑ y ∈ A, w y ^ 2 := by
                simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (A.card : ℝ) * (∑ x ∈ A, w x ^ 2) -
                2 * (∑ x ∈ A, w x) * (∑ y ∈ A, w y) +
                (A.card : ℝ) * (∑ y ∈ A, w y ^ 2) := by
                rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
                congr 2
                calc
                  ∑ x ∈ A, 2 * w x * (∑ y ∈ A, w y)
                      = (∑ x ∈ A, 2 * w x) * (∑ y ∈ A, w y) := (Finset.sum_mul A _ _).symm
                  _ = 2 * (∑ x ∈ A, w x) * (∑ y ∈ A, w y) := by rw [← Finset.mul_sum]
          _ = 2 * ((A.card : ℝ) * ∑ x ∈ A, w x ^ 2 - (∑ x ∈ A, w x) ^ 2) := by ring
      linarith
    rw [hw_sum] at hcs_base
    have hcard_r : (A.card : ℝ) ≤ 10 := by exact_mod_cast hAcard
    have hsum_nonneg : 0 ≤ ∑ x ∈ A, w x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg (w x))
    nlinarith
  have hR2_jung : R2 ≤ (9 : ℝ) / 20 := by linarith
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    exact (Finset.le_sup' (fun y => ‖y - p‖ ^ 2) hx).trans hR2_jung
  · intro x hx y hy hd1
    have hx_n : ‖x - p‖ ^ 2 ≤ (9 : ℝ) / 20 :=
      (Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hx).trans hR2_jung
    have hy_n : ‖y - p‖ ^ 2 ≤ (9 : ℝ) / 20 :=
      (Finset.le_sup' (fun z => ‖z - p‖ ^ 2) hy).trans hR2_jung
    have hsub := norm_sub_sq_real (x - p) (y - p)
    have hxy : (x - p) - (y - p) = x - y := by abel
    rw [hxy, ← dist_eq_norm, hd1] at hsub
    linarith
