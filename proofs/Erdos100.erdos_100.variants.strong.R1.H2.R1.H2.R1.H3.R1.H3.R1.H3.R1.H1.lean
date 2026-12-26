import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Universal and symmetric diametral-endpoint circle and ball sparsity for
Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

open Erdos100
open scoped EuclideanGeometry

private lemma dist_sq_eq_coords (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private noncomputable def cx (p q z : ℝ²) : ℝ :=
  (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1)

private noncomputable def cy (p q z : ℝ²) : ℝ :=
  (z 0 - p 0) * (-(q 1 - p 1)) + (z 1 - p 1) * (q 0 - p 0)

private lemma cx_sq_add_cy_sq (p q z : ℝ²) :
    cx p q z ^ 2 + cy p q z ^ 2 = dist p q ^ 2 * dist p z ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords p z]
  simp only [cx, cy]
  ring

private lemma cx_sub_sq_add_cy_sq (p q z : ℝ²) :
    (cx p q z - dist p q ^ 2) ^ 2 + cy p q z ^ 2 = dist p q ^ 2 * dist q z ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords q z]
  simp only [cx, cy]
  ring

private lemma cx_cy_diff_sq (p q z₁ z₂ : ℝ²) :
    (cx p q z₁ - cx p q z₂) ^ 2 + (cy p q z₁ - cy p q z₂) ^ 2 =
      dist p q ^ 2 * dist z₁ z₂ ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords z₁ z₂]
  simp only [cx, cy]
  ring

lemma two_circle_fiber_card_le_two {p q : ℝ²} (hpq : p ≠ q)
    (B : Finset ℝ²) (r s : ℝ) :
    (B.filter (fun z => (dist p z, dist q z) = (r, s))).card ≤ 2 := by
  classical
  set F := B.filter (fun z => (dist p z, dist q z) = (r, s))
  have hdpos : 0 < dist p q ^ 2 := pow_pos (dist_pos.mpr hpq) 2
  have hinj : Set.InjOn (fun z : ℝ² => if 0 ≤ cy p q z then true else false) (F : Set ℝ²) := by
    intro z₁ hz₁ z₂ hz₂ hdec
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
    have hr₁ : dist p z₁ = r := (Prod.mk.inj h1).1
    have hs₁ : dist q z₁ = s := (Prod.mk.inj h1).2
    have hr₂ : dist p z₂ = r := (Prod.mk.inj h2).1
    have hs₂ : dist q z₂ = s := (Prod.mk.inj h2).2
    have ha₁ := cx_sq_add_cy_sq p q z₁
    have hb₁ := cx_sub_sq_add_cy_sq p q z₁
    have ha₂ := cx_sq_add_cy_sq p q z₂
    have hb₂ := cx_sub_sq_add_cy_sq p q z₂
    rw [hr₁] at ha₁
    rw [hs₁] at hb₁
    rw [hr₂] at ha₂
    rw [hs₂] at hb₂
    have hcx_eq : cx p q z₁ = cx p q z₂ := by
      have hsub1 : 2 * dist p q ^ 2 * cx p q z₁ - dist p q ^ 4 =
          dist p q ^ 2 * (r ^ 2 - s ^ 2) := by
        linarith
      have hsub2 : 2 * dist p q ^ 2 * cx p q z₂ - dist p q ^ 4 =
          dist p q ^ 2 * (r ^ 2 - s ^ 2) := by
        linarith
      have hmul : 2 * dist p q ^ 2 * (cx p q z₁ - cx p q z₂) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exfalso; linarith
      · linarith
    have hcy_sq : cy p q z₁ ^ 2 = cy p q z₂ ^ 2 := by
      rw [hcx_eq] at ha₁
      linarith
    have hcy_eq : cy p q z₁ = cy p q z₂ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcy_sq with hpos | hneg
      · exact hpos
      · by_cases h0 : 0 ≤ cy p q z₁
        · have h0' : 0 ≤ cy p q z₂ := by
            by_contra hlt
            simp [h0, hlt] at hdec
          linarith
        · have h0' : ¬ 0 ≤ cy p q z₂ := by
            intro hge
            simp [h0, hge] at hdec
          linarith
    have hdz := cx_cy_diff_sq p q z₁ z₂
    rw [hcx_eq, hcy_eq] at hdz
    have hdz0 : dist p q ^ 2 * dist z₁ z₂ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hdz0 with h0 | h0
    · exfalso; linarith
    · exact dist_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hcard : F.card ≤ (Finset.univ : Finset Bool).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  simpa using hcard

lemma same_shift_floor_eq_dist {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {w z₀ z : ℝ²} (hw : w ∈ A) (hz₀ : z₀ ∈ A) (hz : z ∈ A) (c : ℝ)
    (hc₀ : 0 ≤ dist w z₀ - c) (hc : 0 ≤ dist w z - c)
    (heq : Nat.floor (dist w z - c) = Nat.floor (dist w z₀ - c)) :
    dist w z = dist w z₀ := by
  by_contra hneq
  have h1 := hsep w z w z₀ hw hz hw hz₀ hneq
  have h2 := Nat.floor_le hc
  have h3 := Nat.floor_le hc₀
  have h4 := Nat.lt_floor_add_one (dist w z - c)
  have h5 := Nat.lt_floor_add_one (dist w z₀ - c)
  rw [heq] at h2 h4
  have h6 : |dist w z - dist w z₀| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

lemma same_comp_floor_eq_dist {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v z₀ z : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hz₀ : z₀ ∈ A) (hz : z ∈ A)
    (hle₀ : dist u z₀ ≤ dist v u) (hle : dist u z ≤ dist v u)
    (heq : Nat.floor (dist v u - dist u z) = Nat.floor (dist v u - dist u z₀)) :
    dist u z = dist u z₀ := by
  by_contra hneq
  have h1 := hsep u z u z₀ hu hz hu hz₀ hneq
  have h2 := Nat.floor_le (sub_nonneg.mpr hle)
  have h3 := Nat.floor_le (sub_nonneg.mpr hle₀)
  have h4 := Nat.lt_floor_add_one (dist v u - dist u z)
  have h5 := Nat.lt_floor_add_one (dist v u - dist u z₀)
  rw [heq] at h2 h4
  have h6 : |dist u z - dist u z₀| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

lemma floor_two_mul_add_one_le {r : ℝ} (hr : 0 ≤ r) :
    Nat.floor (2 * r) + 1 ≤ 2 * (Nat.floor r + 1) := by
  have h1 : (Nat.floor (2 * r) : ℝ) ≤ 2 * r := Nat.floor_le (by linarith)
  have h2 : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
  have h3 : (Nat.floor (2 * r) : ℝ) < (2 * Nat.floor r + 2 : ℕ) := by
    push_cast
    linarith
  have h4 : Nat.floor (2 * r) < 2 * Nat.floor r + 2 := by exact_mod_cast h3
  omega

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

open Erdos100
open scoped EuclideanGeometry
open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro A _ hsep _ u hu v hv huv_ne huv_diam
  have hle_uv : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ dist u v := by
    intro p hp q hq
    rw [huv_diam]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have hle_vu : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ dist v u := by
    intro p hp q hq
    rw [dist_comm v u]
    exact hle_uv p hp q hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    set F := A.filter (fun z => dist v z = r)
    let f : ℝ² → ℕ := fun z => Nat.floor (dist v u - dist u z)
    have hf_maps : ∀ z ∈ F, f z ∈ Finset.range (Nat.floor r + 1) := by
      intro z hz
      have hzr : dist v z = r := (Finset.mem_filter.mp hz).2
      have htri : dist v u - dist u z ≤ r := by
        have := dist_triangle v z u
        rw [hzr, dist_comm z u] at this
        linarith
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono htri
    have hfib_le : ∀ b ∈ Finset.range (Nat.floor r + 1),
        (F.filter (fun z => f z = b)).card ≤ 2 := by
      intro b _
      set Fb := F.filter (fun z => f z = b)
      by_cases hne : Fb.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hz₀F : z₀ ∈ F := (Finset.mem_filter.mp hz₀).1
        have hz₀A : z₀ ∈ A := (Finset.mem_filter.mp hz₀F).1
        have hz₀b : f z₀ = b := (Finset.mem_filter.mp hz₀).2
        have hsub : Fb ⊆ A.filter (fun z => (dist v z, dist u z) = (r, dist u z₀)) := by
          intro z hz
          have hzF : z ∈ F := (Finset.mem_filter.mp hz).1
          have hzA : z ∈ A := (Finset.mem_filter.mp hzF).1
          have hzr : dist v z = r := (Finset.mem_filter.mp hzF).2
          have hzb : f z = b := (Finset.mem_filter.mp hz).2
          have huz : dist u z = dist u z₀ :=
            same_comp_floor_eq_dist hsep hu hv hz₀A hzA
              (hle_vu u hu z₀ hz₀A) (hle_vu u hu z hzA) (by rw [← hz₀b] at hzb; exact hzb)
          exact Finset.mem_filter.mpr ⟨hzA, Prod.ext hzr huz⟩
        exact le_trans (Finset.card_le_card hsub)
          (two_circle_fiber_card_le_two huv_ne.symm A r (dist u z₀))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hfib := Finset.card_eq_sum_card_fiberwise (s := F)
      (t := Finset.range (Nat.floor r + 1)) (f := f) hf_maps
    calc F.card
        = ∑ b ∈ Finset.range (Nat.floor r + 1), (F.filter (fun z => f z = b)).card := hfib
      _ ≤ ∑ _b ∈ Finset.range (Nat.floor r + 1), 2 := Finset.sum_le_sum hfib_le
      _ = 2 * (Nat.floor r + 1) := by simp [mul_comm]
  · intro R hR
    set G := A.filter (fun z => dist v z ≤ R)
    let g : ℝ² → ℕ × ℕ := fun z => (Nat.floor (dist v z), Nat.floor (dist v u - dist u z))
    set T := Finset.range (Nat.floor R + 1) ×ˢ Finset.range (Nat.floor R + 1)
    have hg_maps : ∀ z ∈ G, g z ∈ T := by
      intro z hz
      have hzR : dist v z ≤ R := (Finset.mem_filter.mp hz).2
      have htri : dist v u - dist u z ≤ R := by
        have := dist_triangle v z u
        rw [dist_comm z u] at this
        linarith
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_mono hzR
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_mono htri
    have hfib_le : ∀ ab ∈ T, (G.filter (fun z => g z = ab)).card ≤ 2 := by
      intro ab _
      set Gab := G.filter (fun z => g z = ab)
      by_cases hne : Gab.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hz₀G : z₀ ∈ G := (Finset.mem_filter.mp hz₀).1
        have hz₀A : z₀ ∈ A := (Finset.mem_filter.mp hz₀G).1
        have hz₀ab : g z₀ = ab := (Finset.mem_filter.mp hz₀).2
        have hsub : Gab ⊆ A.filter (fun z => (dist v z, dist u z) = (dist v z₀, dist u z₀)) := by
          intro z hz
          have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
          have hzA : z ∈ A := (Finset.mem_filter.mp hzG).1
          have hzab : g z = ab := (Finset.mem_filter.mp hz).2
          have hpair : g z = g z₀ := hzab.trans hz₀ab.symm
          have h1 : (g z).1 = (g z₀).1 := congrArg Prod.fst hpair
          have h2 : (g z).2 = (g z₀).2 := congrArg Prod.snd hpair
          have hvz : dist v z = dist v z₀ :=
            same_shift_floor_eq_dist hsep hv hz₀A hzA 0
              (by simpa using dist_nonneg (x := v) (y := z₀))
              (by simpa using dist_nonneg (x := v) (y := z))
              (by simpa using h1)
          have huz : dist u z = dist u z₀ :=
            same_comp_floor_eq_dist hsep hu hv hz₀A hzA
              (hle_vu u hu z₀ hz₀A) (hle_vu u hu z hzA) h2
          exact Finset.mem_filter.mpr ⟨hzA, Prod.ext hvz huz⟩
        exact le_trans (Finset.card_le_card hsub)
          (two_circle_fiber_card_le_two huv_ne.symm A (dist v z₀) (dist u z₀))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hfib := Finset.card_eq_sum_card_fiberwise (s := G) (t := T) (f := g) hg_maps
    calc G.card
        = ∑ ab ∈ T, (G.filter (fun z => g z = ab)).card := hfib
      _ ≤ ∑ _ab ∈ T, 2 := Finset.sum_le_sum hfib_le
      _ = 2 * (Nat.floor R + 1) ^ 2 := by
          simp [T, Finset.card_product, sq, mul_comm]
  · intro p hp r hr
    set w : ℝ² := if p = u then v else u
    have hwA : w ∈ A := by
      by_cases hpu : p = u <;> simp [w, hpu, hu, hv]
    have hpw : p ≠ w := by
      by_cases hpu : p = u
      · simp [w, hpu, huv_ne]
      · simp [w, hpu]
    set F := A.filter (fun z => dist p z = r)
    set c : ℝ := dist w p - r
    let f : ℝ² → ℕ := fun z => Nat.floor (dist w z - c)
    have hf_maps : ∀ z ∈ F, f z ∈ Finset.range (Nat.floor (2 * r) + 1) := by
      intro z hz
      have hzr : dist p z = r := (Finset.mem_filter.mp hz).2
      have htri1 : dist w z - c ≤ 2 * r := by
        have := dist_triangle w p z
        simp only [c]
        linarith
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono htri1
    have hfib_le : ∀ b ∈ Finset.range (Nat.floor (2 * r) + 1),
        (F.filter (fun z => f z = b)).card ≤ 2 := by
      intro b _
      set Fb := F.filter (fun z => f z = b)
      by_cases hne : Fb.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hz₀F : z₀ ∈ F := (Finset.mem_filter.mp hz₀).1
        have hz₀A : z₀ ∈ A := (Finset.mem_filter.mp hz₀F).1
        have hz₀r : dist p z₀ = r := (Finset.mem_filter.mp hz₀F).2
        have hz₀b : f z₀ = b := (Finset.mem_filter.mp hz₀).2
        have hc₀ : 0 ≤ dist w z₀ - c := by
          have := dist_triangle w z₀ p
          rw [dist_comm z₀ p, hz₀r] at this
          simp only [c]
          linarith
        have hsub : Fb ⊆ A.filter (fun z => (dist p z, dist w z) = (r, dist w z₀)) := by
          intro z hz
          have hzF : z ∈ F := (Finset.mem_filter.mp hz).1
          have hzA : z ∈ A := (Finset.mem_filter.mp hzF).1
          have hzr : dist p z = r := (Finset.mem_filter.mp hzF).2
          have hzb : f z = b := (Finset.mem_filter.mp hz).2
          have hc : 0 ≤ dist w z - c := by
            have := dist_triangle w z p
            rw [dist_comm z p, hzr] at this
            simp only [c]
            linarith
          have hwz : dist w z = dist w z₀ :=
            same_shift_floor_eq_dist hsep hwA hz₀A hzA c hc₀ hc (by rw [← hz₀b] at hzb; exact hzb)
          exact Finset.mem_filter.mpr ⟨hzA, Prod.ext hzr hwz⟩
        exact le_trans (Finset.card_le_card hsub)
          (two_circle_fiber_card_le_two hpw A r (dist w z₀))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hfib := Finset.card_eq_sum_card_fiberwise (s := F)
      (t := Finset.range (Nat.floor (2 * r) + 1)) (f := f) hf_maps
    have hfl := floor_two_mul_add_one_le hr
    calc F.card
        = ∑ b ∈ Finset.range (Nat.floor (2 * r) + 1), (F.filter (fun z => f z = b)).card := hfib
      _ ≤ ∑ _b ∈ Finset.range (Nat.floor (2 * r) + 1), 2 := Finset.sum_le_sum hfib_le
      _ = 2 * (Nat.floor (2 * r) + 1) := by simp [mul_comm]
      _ ≤ 2 * (2 * (Nat.floor r + 1)) := Nat.mul_le_mul_left 2 hfl
      _ = 4 * (Nat.floor r + 1) := by ring
  · intro p hp R hR
    set w : ℝ² := if p = u then v else u
    have hwA : w ∈ A := by
      by_cases hpu : p = u <;> simp [w, hpu, hu, hv]
    have hpw : p ≠ w := by
      by_cases hpu : p = u
      · simp [w, hpu, huv_ne]
      · simp [w, hpu]
    set G := A.filter (fun z => dist p z ≤ R)
    set c : ℝ := dist w p - R
    let g : ℝ² → ℕ × ℕ := fun z => (Nat.floor (dist p z), Nat.floor (dist w z - c))
    set T := Finset.range (Nat.floor R + 1) ×ˢ Finset.range (Nat.floor (2 * R) + 1)
    have hg_maps : ∀ z ∈ G, g z ∈ T := by
      intro z hz
      have hzR : dist p z ≤ R := (Finset.mem_filter.mp hz).2
      have htri : dist w z - c ≤ 2 * R := by
        have := dist_triangle w p z
        simp only [c]
        linarith
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_mono hzR
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_mono htri
    have hfib_le : ∀ ab ∈ T, (G.filter (fun z => g z = ab)).card ≤ 2 := by
      intro ab _
      set Gab := G.filter (fun z => g z = ab)
      by_cases hne : Gab.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hz₀G : z₀ ∈ G := (Finset.mem_filter.mp hz₀).1
        have hz₀A : z₀ ∈ A := (Finset.mem_filter.mp hz₀G).1
        have hz₀R : dist p z₀ ≤ R := (Finset.mem_filter.mp hz₀G).2
        have hz₀ab : g z₀ = ab := (Finset.mem_filter.mp hz₀).2
        have hc₀ : 0 ≤ dist w z₀ - c := by
          have := dist_triangle w z₀ p
          rw [dist_comm z₀ p] at this
          simp only [c]
          linarith
        have hsub : Gab ⊆ A.filter (fun z => (dist p z, dist w z) = (dist p z₀, dist w z₀)) := by
          intro z hz
          have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
          have hzA : z ∈ A := (Finset.mem_filter.mp hzG).1
          have hzR : dist p z ≤ R := (Finset.mem_filter.mp hzG).2
          have hzab : g z = ab := (Finset.mem_filter.mp hz).2
          have hpair : g z = g z₀ := hzab.trans hz₀ab.symm
          have h1 : (g z).1 = (g z₀).1 := congrArg Prod.fst hpair
          have h2 : (g z).2 = (g z₀).2 := congrArg Prod.snd hpair
          have hpz : dist p z = dist p z₀ :=
            same_shift_floor_eq_dist hsep hp hz₀A hzA 0
              (by simpa using dist_nonneg (x := p) (y := z₀))
              (by simpa using dist_nonneg (x := p) (y := z))
              (by simpa using h1)
          have hc : 0 ≤ dist w z - c := by
            have := dist_triangle w z p
            rw [dist_comm z p] at this
            simp only [c]
            linarith
          have hwz : dist w z = dist w z₀ :=
            same_shift_floor_eq_dist hsep hwA hz₀A hzA c hc₀ hc h2
          exact Finset.mem_filter.mpr ⟨hzA, Prod.ext hpz hwz⟩
        exact le_trans (Finset.card_le_card hsub)
          (two_circle_fiber_card_le_two hpw A (dist p z₀) (dist w z₀))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hfib := Finset.card_eq_sum_card_fiberwise (s := G) (t := T) (f := g) hg_maps
    have hfl := floor_two_mul_add_one_le hR
    calc G.card
        = ∑ ab ∈ T, (G.filter (fun z => g z = ab)).card := hfib
      _ ≤ ∑ _ab ∈ T, 2 := Finset.sum_le_sum hfib_le
      _ = 2 * T.card := by simp [mul_comm]
      _ = 2 * ((Nat.floor R + 1) * (Nat.floor (2 * R) + 1)) := by
          simp [T, Finset.card_product]
      _ ≤ 2 * ((Nat.floor R + 1) * (2 * (Nat.floor R + 1))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hfl)
      _ = 4 * (Nat.floor R + 1) ^ 2 := by ring
