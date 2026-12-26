import OMAReductions.R_wp_orchard_planting_problem_R2_H2_R2

/-!
# Eliminating n = 8 from the isolated-pair even orchard case

For an 8-point configuration P with two points a, b satisfying miss a = {b} and
miss b = {a}, a counterexample to triples.card ≤ 7 must have triples.card ≥ 8.
The exact incidence ledger forces |miss p| = 1 for every p ∈ P and triples.card = 8.
Removing {a, b} leaves 6 points Q carrying exactly 2 disjoint collinear triples
T1 = {p0, p1, p2} and T2 = {q0, q1, q2} (since every p ∈ Q lies on 1 triple through a,
1 triple through b, and therefore exactly 1 triple inside Q).

The triples through a and b induce bijections α, β : T1 → T2 with α(p) ≠ β(p) (no
4-point lines), so β⁻¹ ∘ α is a 3-cycle on T1. In affine coordinates on the two lines
L1, L2 (either parallel or meeting at a point O), the two perspectivities compose to a
real affine recurrence r_{i+1} = A r_i + B with a distinct 3-cycle, forcing A³ = 1,
hence A = 1 and B = 0, a contradiction.

This proves the n = 8 case of wp-orchard-planting-problem.R2.H2.R2.H2 and leaves H1:
even cardinalities n ≥ 10 with n ≠ 16.
-/

namespace OMA.R_wp_orchard_planting_problem_R2_H2_R2_H2_R1

open OMA.S_wp_orchard_planting_problem
open Finset
open scoped Classical

private def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0
private def det3 (p q r : Plane) : ℝ := det2 (q - p) (r - p)

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma det2_eq_zero_imp_smul {u v : Plane} (hu : u ≠ 0) (h : det2 u v = 0) :
    ∃ c : ℝ, v = c • u := by
  unfold det2 at h
  by_cases h0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, plane_ext ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp; linarith
  · push Not at h0
    have h1 : u 1 ≠ 0 := by
      intro h1
      exact hu (plane_ext h0 h1)
    refine ⟨v 1 / u 1, plane_ext ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [h0] at h ⊢
      have hv0 : v 0 = 0 := by
        have : u 1 * v 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h1
      simp [hv0]
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp

private lemma basis_coords {u v : Plane} (huv : det2 u v ≠ 0) (w : Plane) :
    ∃ s t : ℝ, w = s • u + t • v := by
  let D := det2 u v
  refine ⟨det2 w v / D, det2 u w / D, plane_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hD : D ≠ 0 := huv
    field_simp [hD]
    dsimp [D, det2]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hD : D ≠ 0 := huv
    field_simp [hD]
    dsimp [D, det2]
    ring

private lemma collinear_triple_det3 {p q r : Plane}
    (h : Collinear ℝ ({p, q, r} : Set Plane)) : det3 p q r = 0 := by
  by_cases hpq : p = q
  · subst hpq; unfold det3 det2; simp
  · have hr := h.mem_affineSpan_of_mem_of_ne (by simp : p ∈ _) (by simp : q ∈ _) (by simp : r ∈ _) hpq
    have hsub : r - p ∈ (affineSpan ℝ ({p, q} : Set Plane)).direction :=
      AffineSubspace.vsub_mem_direction hr (subset_affineSpan ℝ _ (by simp))
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hsub
    obtain ⟨t, ht⟩ := hsub
    unfold det3
    rw [← ht]
    unfold det2
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma det3_eq_zero_collinear_triple {p q r : Plane}
    (h : det3 p q r = 0) : Collinear ℝ ({p, q, r} : Set Plane) := by
  by_cases hpq : p = q
  · subst hpq
    simpa using collinear_pair ℝ p r
  · have hu : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    obtain ⟨c, hc⟩ := det2_eq_zero_imp_smul hu h
    have hspan : Collinear ℝ (↑(affineSpan ℝ ({p, q} : Set Plane)) : Set Plane) := by
      rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
        direction_affineSpan]
      exact collinear_pair ℝ p q
    refine hspan.subset fun x hx => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · have hx_eq : x = AffineMap.lineMap p q c := by
        rw [AffineMap.lineMap_apply_module', ← hc]
        abel
      rw [hx_eq]
      exact AffineMap.lineMap_mem_affineSpan_pair c p q

private lemma no_affine_three_cycle {r0 r1 r2 A B : ℝ}
    (h01 : r0 ≠ r1)
    (e1 : r1 = A * r0 + B)
    (e2 : r2 = A * r1 + B)
    (e0 : r0 = A * r2 + B) : False := by
  have d1 : r1 - r0 = A * (r0 - r2) := by linarith
  have d2 : r2 - r1 = A * (r1 - r0) := by linarith
  have d3 : r0 - r2 = A * (r2 - r1) := by linarith
  have hA3 : (A ^ 3 - 1) * (r1 - r0) = 0 := by
    calc (A ^ 3 - 1) * (r1 - r0)
        = A * (A * (A * (r1 - r0))) - (r1 - r0) := by ring
      _ = A * (A * (r2 - r1)) - (r1 - r0) := by rw [← d2]
      _ = A * (r0 - r2) - (r1 - r0) := by rw [← d3]
      _ = (r1 - r0) - (r1 - r0) := by rw [← d1]
      _ = 0 := sub_self _
  have hne : r1 - r0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have h1 : A ^ 3 - 1 = 0 := (mul_eq_zero.mp hA3).resolve_right hne
  have hfac : (A - 1) * (A ^ 2 + A + 1) = 0 := by linarith [h1]
  have hpos : 0 < A ^ 2 + A + 1 := by nlinarith
  have hA : A = 1 := by
    have := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
    linarith
  subst hA
  have hB : B = 0 := by linarith
  exact h01 (by linarith)

private lemma no_persp_three_cycle
    {p0 p1 p2 q0 q1 q2 a b : Plane}
    (hp01 : p0 ≠ p1) (hq01 : q0 ≠ q1)
    (hpq0 : p0 ≠ q0) (hpq1 : p1 ≠ q1) (hpq2 : p2 ≠ q2)
    (_hpq10 : p1 ≠ q0) (_hpq21 : p2 ≠ q1) (_hpq02 : p0 ≠ q2)
    (hL1 : det3 p0 p1 p2 = 0)
    (hL2 : det3 q0 q1 q2 = 0)
    (ha0 : det3 a p0 q0 = 0) (ha1 : det3 a p1 q1 = 0) (ha2 : det3 a p2 q2 = 0)
    (hb0 : det3 b p1 q0 = 0) (hb1 : det3 b p2 q1 = 0) (hb2 : det3 b p0 q2 = 0)
    (hn_q0L1 : det3 p0 p1 q0 ≠ 0)
    (hn_aL1 : det3 p0 p1 a ≠ 0) (hn_bL1 : det3 p0 p1 b ≠ 0)
    (hn_aL2 : det3 q0 q1 a ≠ 0) (hn_bL2 : det3 q0 q1 b ≠ 0) : False := by
  let u := p1 - p0
  let v := q1 - q0
  have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hp01)
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hq01)
  by_cases hpar : det2 u v = 0
  · -- Parallel lines L1 ∥ L2
    obtain ⟨y1, hy1⟩ := det2_eq_zero_imp_smul hu hpar
    have hq2_col : det2 u (q2 - q0) = 0 := by
      obtain ⟨c, hc⟩ := det2_eq_zero_imp_smul hv hL2
      rw [hc, hy1]
      unfold det2
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    obtain ⟨x2, hx2⟩ := det2_eq_zero_imp_smul hu hL1
    obtain ⟨y2, hy2⟩ := det2_eq_zero_imp_smul hu hq2_col
    let w := q0 - p0
    have huw : det2 u w ≠ 0 := hn_q0L1
    obtain ⟨s1, t1, hta⟩ := basis_coords huw (a - p0)
    obtain ⟨s2, t2, htb⟩ := basis_coords huw (b - p0)
    have hdet_aux : ∀ x y s t : ℝ,
        det3 (p0 + (s • u + t • w)) (p0 + x • u) (q0 + y • u) =
          det2 u w * (t * (y - x) + (x - s)) := by
      intro x y s t
      have hq0_eq : q0 = p0 + w := by simp [w]
      rw [hq0_eq]
      unfold det3 det2
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ha_eq : a = p0 + (s1 • u + t1 • w) := by rw [← hta]; abel
    have hb_eq : b = p0 + (s2 • u + t2 • w) := by rw [← htb]; abel
    have hp0_eq : p0 = p0 + (0 : ℝ) • u := by simp
    have hp1_eq : p1 = p0 + (1 : ℝ) • u := by simp [u]
    have hp2_eq : p2 = p0 + x2 • u := by rw [← hx2]; abel
    have hq0_eq' : q0 = q0 + (0 : ℝ) • u := by simp
    have hq1_eq : q1 = q0 + y1 • u := by rw [← hy1]; dsimp [v]; abel
    have hq2_eq : q2 = q0 + y2 • u := by rw [← hy2]; abel
    have ht1_ne0 : t1 ≠ 0 := by
      intro h0
      apply hn_aL1
      unfold det3
      rw [show a - p0 = s1 • u + t1 • w from hta, h0, zero_smul, add_zero]
      unfold det2
      simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ht2_ne0 : t2 ≠ 0 := by
      intro h0
      apply hn_bL1
      unfold det3
      rw [show b - p0 = s2 • u + t2 • w from htb, h0, zero_smul, add_zero]
      unfold det2
      simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ht2_ne1 : t2 ≠ 1 := by
      intro h1
      apply hn_bL2
      have hba : b - q0 = (s2 • u) := by
        rw [hb_eq, h1, one_smul]
        dsimp [w]
        abel
      unfold det3
      rw [hba, show q1 - q0 = y1 • u from hy1]
      unfold det2
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    have hlin : ∀ (x y s t : ℝ),
        det3 (p0 + (s • u + t • w)) (p0 + x • u) (q0 + y • u) = 0 →
          t * y = (t - 1) * x + s := by
      intro x y s t h0
      rw [hdet_aux] at h0
      have := (mul_eq_zero.mp h0).resolve_left huw
      linarith
    have ea0 : t1 * 0 = (t1 - 1) * 0 + s1 := hlin 0 0 s1 t1 (by rwa [← ha_eq, ← hp0_eq, ← hq0_eq'])
    have ea1 : t1 * y1 = (t1 - 1) * 1 + s1 := hlin 1 y1 s1 t1 (by rwa [← ha_eq, ← hp1_eq, ← hq1_eq])
    have ea2 : t1 * y2 = (t1 - 1) * x2 + s1 := hlin x2 y2 s1 t1 (by rwa [← ha_eq, ← hp2_eq, ← hq2_eq])
    have eb0 : t2 * 0 = (t2 - 1) * 1 + s2 := hlin 1 0 s2 t2 (by rwa [← hb_eq, ← hp1_eq, ← hq0_eq'])
    have eb1 : t2 * y1 = (t2 - 1) * x2 + s2 := hlin x2 y1 s2 t2 (by rwa [← hb_eq, ← hp2_eq, ← hq1_eq])
    have eb2 : t2 * y2 = (t2 - 1) * 0 + s2 := hlin 0 y2 s2 t2 (by rwa [← hb_eq, ← hp0_eq, ← hq2_eq])
    let A := (t2 * (t1 - 1)) / (t1 * (t2 - 1))
    let B := (t2 * s1 - t1 * s2) / (t1 * (t2 - 1))
    have hden : t1 * (t2 - 1) ≠ 0 := mul_ne_zero ht1_ne0 (sub_ne_zero.mpr ht2_ne1)
    have hrec : ∀ x x' y : ℝ,
        t1 * y = (t1 - 1) * x + s1 → t2 * y = (t2 - 1) * x' + s2 → x' = A * x + B := by
      intro x x' y hy1' hy2'
      dsimp [A, B]
      have hmul : (t1 * (t2 - 1)) * x' = (t2 * (t1 - 1)) * x + (t2 * s1 - t1 * s2) := by
        linear_combination t2 * hy1' - t1 * hy2'
      have hdiv : x' = ((t2 * (t1 - 1)) * x + (t2 * s1 - t1 * s2)) / (t1 * (t2 - 1)) :=
        eq_div_of_mul_eq hden (by linarith [hmul])
      rw [hdiv]
      ring
    exact no_affine_three_cycle (by norm_num : (0 : ℝ) ≠ 1)
      (hrec 0 1 0 ea0 eb0)
      (hrec 1 x2 y1 ea1 eb1)
      (hrec x2 0 y2 ea2 eb2)
  · -- Intersecting lines L1, L2 meet at O
    obtain ⟨α, β0, hqp⟩ := basis_coords hpar (q0 - p0)
    let O := p0 + α • u
    have hO_q0 : O = q0 - β0 • v := by
      dsimp [O]
      have : q0 = p0 + (α • u + β0 • v) := by rw [← hqp]; abel
      rw [this]; abel
    obtain ⟨x2', hx2'⟩ := det2_eq_zero_imp_smul hu hL1
    obtain ⟨y2', hy2'⟩ := det2_eq_zero_imp_smul hv hL2
    let x0 := -α
    let x1 := 1 - α
    let x2 := x2' - α
    let y0 := β0
    let y1 := β0 + 1
    let y2 := β0 + y2'
    have hp0_O : p0 = O + x0 • u := by dsimp [O, x0]; rw [neg_smul]; abel
    have hp1_O : p1 = O + x1 • u := by
      dsimp [O, x1, u]
      rw [sub_smul, one_smul]
      abel
    have hp2_O : p2 = O + x2 • u := by
      dsimp [O, x2]
      rw [sub_smul]
      have : p2 = p0 + x2' • u := by rw [← hx2']; abel
      rw [this]; abel
    have hq0_O : q0 = O + y0 • v := by dsimp [y0]; rw [hO_q0]; abel
    have hq1_O : q1 = O + y1 • v := by
      dsimp [y1, v]
      rw [hO_q0, add_smul, one_smul]
      abel
    have hq2_O : q2 = O + y2 • v := by
      dsimp [y2]
      rw [hO_q0, add_smul]
      have : q2 = q0 + y2' • v := by rw [← hy2']; abel
      rw [this]; abel
    obtain ⟨s1, t1, hta⟩ := basis_coords hpar (a - O)
    obtain ⟨s2, t2, htb⟩ := basis_coords hpar (b - O)
    have ha_O : a = O + (s1 • u + t1 • v) := by rw [← hta]; abel
    have hb_O : b = O + (s2 • u + t2 • v) := by rw [← htb]; abel
    have hdet_O : ∀ x y s t : ℝ,
        det3 (O + (s • u + t • v)) (O + x • u) (O + y • v) =
          det2 u v * (x * y - t * x - s * y) := by
      intro x y s t
      unfold det3 det2
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hrel : ∀ x y s t : ℝ,
        det3 (O + (s • u + t • v)) (O + x • u) (O + y • v) = 0 →
          x * y = t * x + s * y := by
      intro x y s t h0
      rw [hdet_O] at h0
      have := (mul_eq_zero.mp h0).resolve_left hpar
      linarith
    have ht1_ne0 : t1 ≠ 0 := by
      intro h0
      apply hn_aL1
      unfold det3
      rw [show a - p0 = (s1 + α) • u from by
        rw [ha_O, h0, zero_smul, add_zero]; dsimp [O]; rw [add_smul]; abel]
      unfold det2
      simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ht2_ne0 : t2 ≠ 0 := by
      intro h0
      apply hn_bL1
      unfold det3
      rw [show b - p0 = (s2 + α) • u from by
        rw [hb_O, h0, zero_smul, add_zero]; dsimp [O]; rw [add_smul]; abel]
      unfold det2
      simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hs1_ne0 : s1 ≠ 0 := by
      intro h0
      apply hn_aL2
      unfold det3
      rw [show a - q0 = (t1 - β0) • v from by
        rw [ha_O, h0, zero_smul, zero_add, hO_q0, sub_smul]; abel]
      unfold det2
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hs2_ne0 : s2 ≠ 0 := by
      intro h0
      apply hn_bL2
      unfold det3
      rw [show b - q0 = (t2 - β0) • v from by
        rw [hb_O, h0, zero_smul, zero_add, hO_q0, sub_smul]; abel]
      unfold det2
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ea0 := hrel x0 y0 s1 t1 (by rwa [← ha_O, ← hp0_O, ← hq0_O])
    have ea1 := hrel x1 y1 s1 t1 (by rwa [← ha_O, ← hp1_O, ← hq1_O])
    have ea2 := hrel x2 y2 s1 t1 (by rwa [← ha_O, ← hp2_O, ← hq2_O])
    have eb0 := hrel x1 y0 s2 t2 (by rwa [← hb_O, ← hp1_O, ← hq0_O])
    have eb1 := hrel x2 y1 s2 t2 (by rwa [← hb_O, ← hp2_O, ← hq1_O])
    have eb2 := hrel x0 y2 s2 t2 (by rwa [← hb_O, ← hp0_O, ← hq2_O])
    have hxy_nz : ∀ x y s t : ℝ, s ≠ 0 → t ≠ 0 → x * y = t * x + s * y →
        (O + x • u ≠ O + y • v) → x ≠ 0 ∧ y ≠ 0 := by
      intro x y s t hs ht he hne
      constructor
      · intro hx0
        have hy0 : y = 0 := by
          rw [hx0] at he
          have : s * y = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hs
        exact hne (by simp [hx0, hy0])
      · intro hy0
        have hx0 : x = 0 := by
          rw [hy0] at he
          have : t * x = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left ht
        exact hne (by simp [hx0, hy0])
    have ⟨hx0, hy0⟩ := hxy_nz x0 y0 s1 t1 hs1_ne0 ht1_ne0 ea0 (by rwa [← hp0_O, ← hq0_O])
    have ⟨hx1, hy1⟩ := hxy_nz x1 y1 s1 t1 hs1_ne0 ht1_ne0 ea1 (by rwa [← hp1_O, ← hq1_O])
    have ⟨hx2, hy2⟩ := hxy_nz x2 y2 s1 t1 hs1_ne0 ht1_ne0 ea2 (by rwa [← hp2_O, ← hq2_O])
    let r0 := x0⁻¹
    let r1 := x1⁻¹
    let r2 := x2⁻¹
    have hr01 : r0 ≠ r1 := by
      intro h
      have : x0 = x1 := inv_injective h
      dsimp [x0, x1] at this
      linarith
    let A := (t2 * s1) / (t1 * s2)
    let B := (t1 - t2) / (t1 * s2)
    have hden : t1 * s2 ≠ 0 := mul_ne_zero ht1_ne0 hs2_ne0
    have hrec : ∀ x x' y : ℝ, x ≠ 0 → x' ≠ 0 → y ≠ 0 →
        x * y = t1 * x + s1 * y → x' * y = t2 * x' + s2 * y →
          x'⁻¹ = A * x⁻¹ + B := by
      intro x x' y hx hx' hy h1 h2
      have eq1 : s1 * x⁻¹ + t1 * y⁻¹ = 1 := by field_simp [hx, hy]; linarith [h1]
      have eq2 : s2 * x'⁻¹ + t2 * y⁻¹ = 1 := by field_simp [hx', hy]; linarith [h2]
      have hcomb : t2 * (s1 * x⁻¹) - t1 * (s2 * x'⁻¹) = t2 - t1 := by
        calc t2 * (s1 * x⁻¹) - t1 * (s2 * x'⁻¹)
            = t2 * (s1 * x⁻¹ + t1 * y⁻¹) - t1 * (s2 * x'⁻¹ + t2 * y⁻¹) := by ring
          _ = t2 * 1 - t1 * 1 := by rw [eq1, eq2]
          _ = t2 - t1 := by ring
      dsimp [A, B]
      have hmul : (t1 * s2) * x'⁻¹ = (t2 * s1) * x⁻¹ + (t1 - t2) := by linarith [hcomb]
      have hdiv : x'⁻¹ = ((t2 * s1) * x⁻¹ + (t1 - t2)) / (t1 * s2) :=
        eq_div_of_mul_eq hden (by linarith [hmul])
      rw [hdiv]
      ring
    exact no_affine_three_cycle hr01
      (hrec x0 x1 y0 hx0 hx1 hy0 ea0 eb0)
      (hrec x1 x2 y1 hx1 hx2 hy1 ea1 eb1)
      (hrec x2 x0 y2 hx2 hx0 hy2 ea2 eb2)

private lemma ledger_8 (P : Finset Plane) (hP : P.card = 8) :
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  (∀ p ∈ P, (miss p).card + 2 * (triples.filter fun T => p ∈ T).card + 1 = 8) ∧
    (∑ p ∈ P, (miss p).card) + 6 * triples.card + 8 = 64 := by
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  have htrip {T : Finset Plane} (hT : T ∈ triples) :
      T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T := by
    simp only [triples, mem_filter, mem_powersetCard] at hT
    exact ⟨hT.1.1, hT.1.2, hT.2.1, hT.2.2⟩
  have hdisj : ∀ p ∈ P, ∀ {T1 T2 : Finset Plane},
      T1 ∈ triples → T2 ∈ triples → p ∈ T1 → p ∈ T2 → T1 ≠ T2 →
        Disjoint (T1.erase p) (T2.erase p) := by
    intro p _ T1 T2 hT1 hT2 hp1 hp2 hne
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨hqne, hqT1⟩ := mem_erase.mp hq1
    have hqT2 := (mem_erase.mp hq2).2
    obtain ⟨_, hc1, hcol1, hmax1⟩ := htrip hT1
    obtain ⟨hT2P, hc2, hcol2, _⟩ := htrip hT2
    have hspan : Collinear ℝ (↑(affineSpan ℝ ({p, q} : Set Plane)) : Set Plane) := by
      rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
        direction_affineSpan]
      exact collinear_pair ℝ p q
    have hsub : T2 ⊆ T1 := fun x hx =>
      hmax1 x (hT2P hx) (hspan.subset fun y hy => by
        rcases Set.mem_insert_iff.mp hy with rfl | hy1
        · exact hcol2.mem_affineSpan_of_mem_of_ne hp2 hqT2 hx hqne.symm
        · exact hcol1.mem_affineSpan_of_mem_of_ne hp1 hqT1 hy1 hqne.symm)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hdeg : ∀ p ∈ P, (miss p).card + 2 * (triples.filter fun T => p ∈ T).card + 1 = 8 := by
    intro p hp
    let Tp := triples.filter fun T => p ∈ T
    let cov := Tp.biUnion fun T => T.erase p
    have hcov_sub : cov ⊆ P.erase p := by
      intro q hq
      obtain ⟨T, hT, hqT⟩ := mem_biUnion.mp hq
      exact mem_erase.mpr ⟨(mem_erase.mp hqT).1, (htrip (mem_filter.mp hT).1).1 (mem_erase.mp hqT).2⟩
    have hcov_card : cov.card = 2 * Tp.card := by
      rw [Finset.card_biUnion]
      · have h2 : ∀ T ∈ Tp, (T.erase p).card = 2 := by
          intro T hT
          obtain ⟨hT', hpT⟩ := mem_filter.mp hT
          rw [card_erase_of_mem hpT, (htrip hT').2.1]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro T1 hT1 T2 hT2 hne
        exact hdisj p hp (mem_filter.mp hT1).1 (mem_filter.mp hT2).1
          (mem_filter.mp hT1).2 (mem_filter.mp hT2).2 hne
    have hpart : (miss p).card + cov.card = (P.erase p).card := by
      have hmiss_eq : miss p = (P.erase p) \ cov := by
        ext q
        simp only [miss, cov, Tp, mem_filter, mem_sdiff, mem_biUnion, mem_erase, not_exists, not_and]
        constructor
        · rintro ⟨hq, hno⟩
          exact ⟨hq, fun T ⟨hT, hpT⟩ _ hqT => hno T hT hpT hqT⟩
        · rintro ⟨hq, hno⟩
          exact ⟨hq, fun T hT hpT hqT => hno T ⟨hT, hpT⟩ hq.1 hqT⟩
      have hsdiff := Finset.card_sdiff_add_card_eq_card hcov_sub
      rw [← hmiss_eq] at hsdiff
      exact hsdiff
    have hPe : (P.erase p).card = 7 := by rw [card_erase_of_mem hp, hP]
    dsimp only [Tp] at hcov_card
    omega
  refine ⟨hdeg, ?_⟩
  have hsum_deg : ∑ p ∈ P, (triples.filter fun T => p ∈ T).card = 3 * triples.card := by
    have h1 : ∀ p ∈ P, (triples.filter fun T => p ∈ T).card = ∑ T ∈ triples, if p ∈ T then 1 else 0 := by
      intro p _; rw [Finset.sum_boole]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ T ∈ triples, (∑ p ∈ P, if p ∈ T then 1 else 0) = 3 := by
      intro T hT
      have hsub := (htrip hT).1
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, (htrip hT).2.1]
      rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_all := Finset.sum_congr rfl hdeg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg,
      Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, hP] at hsum_all
  change (∑ p ∈ P, (miss p).card) + 6 * triples.card + 8 = 64
  linarith

private lemma no_eight (P : Finset Plane) (hP : P.card = 8)
    (a : Plane) (ha : a ∈ P) (b : Plane) (hb : b ∈ P) (hab : a ≠ b)
    (hma : ((P.erase a).filter fun q =>
      ¬ ∃ T ∈ (P.powersetCard 3).filter (fun (T : Finset Plane) =>
        Collinear ℝ (T : Set Plane) ∧ ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T),
        a ∈ T ∧ q ∈ T) = {b})
    (hmb : ((P.erase b).filter fun q =>
      ¬ ∃ T ∈ (P.powersetCard 3).filter (fun (T : Finset Plane) =>
        Collinear ℝ (T : Set Plane) ∧ ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T),
        b ∈ T ∧ q ∈ T) = {a}) :
    (((P.powersetCard 3).filter fun (T : Finset Plane) =>
      Collinear ℝ (T : Set Plane) ∧ ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T).filter
        fun T => a ∉ T ∧ b ∉ T).card + 6 ≤ 7 := by
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧ ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  have hma' : miss a = {b} := hma
  have hmb' : miss b = {a} := hmb
  have htrip {T : Finset Plane} (hT : T ∈ triples) :
      T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T := by
    simp only [triples, mem_filter, mem_powersetCard] at hT
    exact ⟨hT.1.1, hT.1.2, hT.2.1, hT.2.2⟩
  have hcol_sub : ∀ {T : Finset Plane} {x y z : Plane},
      T ∈ triples → x ∈ T → y ∈ T → z ∈ T → det3 x y z = 0 := by
    intro T x y z hT hx hy hz
    apply collinear_triple_det3
    refine (htrip hT).2.2.1.subset ?_
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hnot_col' : ∀ {T : Finset Plane} {x y z : Plane},
      T ∈ triples → x ∈ T → y ∈ T → x ≠ y → z ∈ P → z ∉ T → det3 x y z ≠ 0 := by
    intro T x y z hT hx hy hxy hz hzn hdet
    have hcol := det3_eq_zero_collinear_triple hdet
    obtain ⟨_, _, hcolT, hmaxT⟩ := htrip hT
    have hspan : Collinear ℝ (↑(affineSpan ℝ ({x, y} : Set Plane)) : Set Plane) := by
      rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
        direction_affineSpan]
      exact collinear_pair ℝ x y
    exact hzn (hmaxT z hz (hspan.subset fun w hw => by
      rcases Set.mem_insert_iff.mp hw with rfl | hw1
      · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
      · exact hcolT.mem_affineSpan_of_mem_of_ne hx hy hw1 hxy))
  obtain ⟨hdeg, hcount⟩ :
      (∀ p ∈ P, (miss p).card + 2 * (triples.filter fun T => p ∈ T).card + 1 = 8) ∧
        (∑ p ∈ P, (miss p).card) + 6 * triples.card + 8 = 64 := ledger_8 P hP
  change (triples.filter fun T => a ∉ T ∧ b ∉ T).card + 6 ≤ 7
  by_contra! hbig
  have hno_ab : ∀ T ∈ triples, ¬ (a ∈ T ∧ b ∈ T) := by
    intro T hT ⟨haT, hbT⟩
    have : b ∉ (P.erase a).filter (fun q => ¬ ∃ T ∈ triples, a ∈ T ∧ q ∈ T) := by
      simp only [mem_filter, not_and, not_not]
      intro _; exact ⟨T, hT, haT, hbT⟩
    exact this (by change b ∈ miss a; rw [hma']; simp)
  have hdeg_a : (triples.filter fun T => a ∈ T).card = 3 := by
    have := hdeg a ha; rw [hma', card_singleton] at this; omega
  have hdeg_b : (triples.filter fun T => b ∈ T).card = 3 := by
    have := hdeg b hb; rw [hmb', card_singleton] at this; omega
  have hdisj_ab : Disjoint (triples.filter fun T => a ∈ T) (triples.filter fun T => b ∈ T) := by
    rw [Finset.disjoint_left]
    intro T hTa hTb
    exact hno_ab T (mem_filter.mp hTa).1 ⟨(mem_filter.mp hTa).2, (mem_filter.mp hTb).2⟩
  let TQ := triples.filter fun T => a ∉ T ∧ b ∉ T
  have htot : TQ.card + (triples.filter fun T => a ∈ T).card +
      (triples.filter fun T => b ∈ T).card = triples.card := by
    have hunion : triples = TQ ∪ ((triples.filter fun T => a ∈ T) ∪ (triples.filter fun T => b ∈ T)) := by
      ext T; simp only [TQ, mem_union, mem_filter]
      constructor
      · intro hT
        by_cases haT : a ∈ T
        · exact Or.inr (Or.inl ⟨hT, haT⟩)
        · by_cases hbT : b ∈ T
          · exact Or.inr (Or.inr ⟨hT, hbT⟩)
          · exact Or.inl ⟨hT, haT, hbT⟩
      · rintro (⟨hT, _⟩ | ⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
    have hdisj_Q : Disjoint TQ ((triples.filter fun T => a ∈ T) ∪ (triples.filter fun T => b ∈ T)) := by
      rw [Finset.disjoint_left]
      intro T hQ hAB
      obtain ⟨_, haQ, hbQ⟩ := mem_filter.mp hQ
      rcases mem_union.mp hAB with hA | hB
      · exact haQ (mem_filter.mp hA).2
      · exact hbQ (mem_filter.mp hB).2
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_Q, Finset.card_union_of_disjoint hdisj_ab] at hcard
    omega
  have hbig' : 7 < TQ.card + 6 := hbig
  have htri_ge8 : 8 ≤ triples.card := by omega
  have hsum_le8 : ∑ p ∈ P, (miss p).card ≤ 8 := by omega
  have hmiss_ge1 : ∀ p ∈ P, 1 ≤ (miss p).card := by
    intro p hp; have := hdeg p hp; omega
  have hmiss_eq1 : ∀ p ∈ P, (miss p).card = 1 := by
    intro p hp
    by_contra hne
    have hge2 : 2 ≤ (miss p).card := by have := hmiss_ge1 p hp; omega
    have hrest : (P.erase p).card ≤ ∑ q ∈ P.erase p, (miss q).card := by
      calc (P.erase p).card = ∑ _q ∈ P.erase p, 1 := by simp
        _ ≤ ∑ q ∈ P.erase p, (miss q).card := Finset.sum_le_sum fun q hq => hmiss_ge1 q (mem_of_mem_erase hq)
    have hsplit := Finset.add_sum_erase P (fun q => (miss q).card) hp
    have hPe : (P.erase p).card = 7 := by rw [card_erase_of_mem hp, hP]
    omega
  have htri_eq8 : triples.card = 8 := by
    have hsum8 : ∑ p ∈ P, (miss p).card = 8 := by
      rw [Finset.sum_congr rfl hmiss_eq1, Finset.sum_const, smul_eq_mul, hP]
    omega
  have hTQ_card : TQ.card = 2 := by omega
  obtain ⟨T1, T2, hT12, hTQ_eq⟩ := Finset.card_eq_two.mp hTQ_card
  have hT1Q : T1 ∈ TQ := by rw [hTQ_eq]; simp
  have hT2Q : T2 ∈ TQ := by rw [hTQ_eq]; simp
  have hT1 : T1 ∈ triples := (mem_filter.mp hT1Q).1
  have hT2 : T2 ∈ triples := (mem_filter.mp hT2Q).1
  have ha_not1 : a ∉ T1 := (mem_filter.mp hT1Q).2.1
  have hb_not1 : b ∉ T1 := (mem_filter.mp hT1Q).2.2
  have ha_not2 : a ∉ T2 := (mem_filter.mp hT2Q).2.1
  have hb_not2 : b ∉ T2 := (mem_filter.mp hT2Q).2.2
  -- Unique triple through any two points that don't miss each other
  have huniq_triple : ∀ {x y : Plane} {U V : Finset Plane},
      x ≠ y → U ∈ triples → V ∈ triples → x ∈ U → y ∈ U → x ∈ V → y ∈ V → U = V := by
    intro x y U V hxy hU hV hxU hyU hxV hyV
    obtain ⟨_, hcU, hcolU, hmaxU⟩ := htrip hU
    obtain ⟨hVP, hcV, hcolV, _⟩ := htrip hV
    have hspan : Collinear ℝ (↑(affineSpan ℝ ({x, y} : Set Plane)) : Set Plane) := by
      rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
        direction_affineSpan]
      exact collinear_pair ℝ x y
    exact (Finset.eq_of_subset_of_card_le (fun z hz =>
      hmaxU z (hVP hz) (hspan.subset fun w hw => by
        rcases Set.mem_insert_iff.mp hw with rfl | hw1
        · exact hcolV.mem_affineSpan_of_mem_of_ne hxV hyV hz hxy
        · exact hcolU.mem_affineSpan_of_mem_of_ne hxU hyU hw1 hxy)) (by omega)).symm
  -- T1 and T2 are disjoint!
  have hcov_Q : ∀ p ∈ P, p ≠ a → p ≠ b →
      (∃ T ∈ triples, a ∈ T ∧ p ∈ T) ∧ (∃ T ∈ triples, b ∈ T ∧ p ∈ T) := by
    intro p hp hpa hpb
    constructor
    · by_contra hno
      have : p ∈ miss a := mem_filter.mpr ⟨mem_erase.mpr ⟨hpa, hp⟩, hno⟩
      rw [hma', mem_singleton] at this
      exact hpb this
    · by_contra hno
      have : p ∈ miss b := mem_filter.mpr ⟨mem_erase.mpr ⟨hpb, hp⟩, hno⟩
      rw [hmb', mem_singleton] at this
      exact hpa this
  have hdisj_T12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpP : p ∈ P := (htrip hT1).1 hp1
    have hpa : p ≠ a := fun e => ha_not1 (e ▸ hp1)
    have hpb : p ≠ b := fun e => hb_not1 (e ▸ hp1)
    obtain ⟨⟨Ta, hTa, haTa, hpTa⟩, ⟨Tb, hTb, hbTb, hpTb⟩⟩ := hcov_Q p hpP hpa hpb
    have hdeg_p : (triples.filter fun T => p ∈ T).card = 3 := by
      have h1 := hdeg p hpP; have h2 := hmiss_eq1 p hpP; omega
    have hfour : ({Ta, Tb, T1, T2} : Finset (Finset Plane)) ⊆ triples.filter fun T => p ∈ T := by
      intro T hT
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hTa, hpTa⟩
      · exact mem_filter.mpr ⟨hTb, hpTb⟩
      · exact mem_filter.mpr ⟨hT1, hp1⟩
      · exact mem_filter.mpr ⟨hT2, hp2⟩
    have hTatb : Ta ≠ Tb := fun e => hno_ab Ta hTa ⟨haTa, e ▸ hbTb⟩
    have hTa1 : Ta ≠ T1 := fun e => ha_not1 (e ▸ haTa)
    have hTa2 : Ta ≠ T2 := fun e => ha_not2 (e ▸ haTa)
    have hTb1 : Tb ≠ T1 := fun e => hb_not1 (e ▸ hbTb)
    have hTb2 : Tb ≠ T2 := fun e => hb_not2 (e ▸ hbTb)
    have hcard4 : ({Ta, Tb, T1, T2} : Finset (Finset Plane)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hTatb, hTa1, hTa2]),
          Finset.card_insert_of_notMem (by simp [hTb1, hTb2]),
          Finset.card_insert_of_notMem (by simp [hT12]),
          card_singleton]
    have hle := Finset.card_le_card hfour
    omega
  -- Partner lemma: for c ∈ {a, b} and x ∈ T1, there is a unique y ∈ T2 with {c, x, y} ∈ triples
  have hpartner : ∀ c ∈ ({a, b} : Finset Plane), ∀ x ∈ T1,
      ∃! y, y ∈ T2 ∧ ∃ T ∈ triples, c ∈ T ∧ x ∈ T ∧ y ∈ T := by
    intro c hc x hx1
    have hxP : x ∈ P := (htrip hT1).1 hx1
    have hxa : x ≠ a := fun e => ha_not1 (e ▸ hx1)
    have hxb : x ≠ b := fun e => hb_not1 (e ▸ hx1)
    obtain ⟨Tc, hTc, hcTc, hxTc⟩ : ∃ T ∈ triples, c ∈ T ∧ x ∈ T := by
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact (hcov_Q x hxP hxa hxb).1
      · exact (hcov_Q x hxP hxa hxb).2
    have hca : c = a ∨ c = b := by simpa using hc
    have hc_not1 : c ∉ T1 := by rcases hca with rfl | rfl <;> assumption
    have hc_not2 : c ∉ T2 := by rcases hca with rfl | rfl <;> assumption
    have hcx : c ≠ x := fun e => hc_not1 (e ▸ hx1)
    have hTc_card : ((Tc.erase c).erase x).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hcx.symm, hxTc⟩), card_erase_of_mem hcTc, (htrip hTc).2.1]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hTc_card
    have hy_mem : y ∈ (Tc.erase c).erase x := by rw [hy]; simp
    have hyx : y ≠ x := (mem_erase.mp hy_mem).1
    have hyc : y ≠ c := (mem_erase.mp (mem_erase.mp hy_mem).2).1
    have hyTc : y ∈ Tc := (mem_erase.mp (mem_erase.mp hy_mem).2).2
    have hyP : y ∈ P := (htrip hTc).1 hyTc
    have hya : y ≠ a := by
      intro e; subst e
      rcases hca with rfl | rfl
      · exact hyc rfl
      · exact hno_ab Tc hTc ⟨hyTc, hcTc⟩
    have hyb : y ≠ b := by
      intro e; subst e
      rcases hca with rfl | rfl
      · exact hno_ab Tc hTc ⟨hcTc, hyTc⟩
      · exact hyc rfl
    have hy_not1 : y ∉ T1 := by
      intro hy1
      have heq := huniq_triple hyx.symm hT1 hTc hx1 hy1 hxTc hyTc
      exact hc_not1 (heq ▸ hcTc)
    have hy2 : y ∈ T2 := by
      have hcardU : (T1 ∪ T2).card = 6 := by
        rw [Finset.card_union_of_disjoint hdisj_T12, (htrip hT1).2.1, (htrip hT2).2.1]
      have hsubQ : T1 ∪ T2 ⊆ (P.erase a).erase b := by
        intro z hz
        rcases mem_union.mp hz with hz1 | hz2
        · exact mem_erase.mpr ⟨fun e => hb_not1 (e ▸ hz1),
            mem_erase.mpr ⟨fun e => ha_not1 (e ▸ hz1), (htrip hT1).1 hz1⟩⟩
        · exact mem_erase.mpr ⟨fun e => hb_not2 (e ▸ hz2),
            mem_erase.mpr ⟨fun e => ha_not2 (e ▸ hz2), (htrip hT2).1 hz2⟩⟩
      have hQ_card : ((P.erase a).erase b).card = 6 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hP]
      have heqQ : T1 ∪ T2 = (P.erase a).erase b := Finset.eq_of_subset_of_card_le hsubQ (by omega)
      have hyQ : y ∈ (P.erase a).erase b := mem_erase.mpr ⟨hyb, mem_erase.mpr ⟨hya, hyP⟩⟩
      rw [← heqQ, mem_union] at hyQ
      exact hyQ.resolve_left hy_not1
    refine ⟨y, ⟨hy2, Tc, hTc, hcTc, hxTc, hyTc⟩, ?_⟩
    rintro y' ⟨hy2', Tc', hTc', hcTc', hxTc', hyTc'⟩
    have heqT := huniq_triple hcx hTc' hTc hcTc' hxTc' hcTc hxTc
    have hy'_mem : y' ∈ (Tc.erase c).erase x := by
      rw [heqT] at hyTc'
      have hy'x : y' ≠ x := fun e => Finset.disjoint_left.mp hdisj_T12 hx1 (e ▸ hy2')
      have hy'c : y' ≠ c := fun e => hc_not2 (e ▸ hy2')
      exact mem_erase.mpr ⟨hy'x, mem_erase.mpr ⟨hy'c, hyTc'⟩⟩
    rw [hy, mem_singleton] at hy'_mem
    exact hy'_mem
  -- Injectivity of partner map
  have hpartner_inj : ∀ c ∈ ({a, b} : Finset Plane), ∀ x1 ∈ T1, ∀ x2 ∈ T1, ∀ y ∈ T2,
      (∃ T ∈ triples, c ∈ T ∧ x1 ∈ T ∧ y ∈ T) →
      (∃ T ∈ triples, c ∈ T ∧ x2 ∈ T ∧ y ∈ T) → x1 = x2 := by
    intro c hc x1 hx1 x2 hx2 y hy2 ⟨U1, hU1, hc1, hx1U, hy1U⟩ ⟨U2, hU2, hc2, hx2U, hy2U⟩
    have hca : c = a ∨ c = b := by simpa using hc
    have hcy : c ≠ y := by rcases hca with rfl | rfl <;> intro e <;> [exact ha_not2 (e ▸ hy2); exact hb_not2 (e ▸ hy2)]
    have heqU := huniq_triple hcy hU1 hU2 hc1 hy1U hc2 hy2U
    rw [← heqU] at hx2U
    by_contra hne
    have heqT := huniq_triple hne hT1 hU1 hx1 hx2 hx1U hx2U
    rcases hca with rfl | rfl
    · exact ha_not1 (heqT ▸ hc1)
    · exact hb_not1 (heqT ▸ hc1)
  -- No common partner for a and b
  have hpartner_ne : ∀ x ∈ T1, ∀ y ∈ T2,
      (∃ T ∈ triples, a ∈ T ∧ x ∈ T ∧ y ∈ T) →
      ¬ (∃ T ∈ triples, b ∈ T ∧ x ∈ T ∧ y ∈ T) := by
    intro x hx1 y hy2 ⟨Ua, hUa, haU, hxUa, hyUa⟩ ⟨Ub, hUb, hbU, hxUb, hyUb⟩
    have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hdisj_T12 hx1 (e ▸ hy2)
    have heq := huniq_triple hxy hUa hUb hxUa hyUa hxUb hyUb
    exact hno_ab Ua hUa ⟨haU, heq ▸ hbU⟩
  -- Enumerate T1 = {p0, p1, p2} forming a 3-cycle under β⁻¹ ∘ α!
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by rw [(htrip hT1).2.1]; norm_num : 0 < T1.card)
  obtain ⟨q0, ⟨hq0, hα0⟩, _⟩ := hpartner a (by simp) p0 hp0
  -- Find p1 ∈ T1 such that b-partner of p1 is q0
  have hb_surj : ∀ y ∈ T2, ∃ x ∈ T1, ∃ T ∈ triples, b ∈ T ∧ x ∈ T ∧ y ∈ T := by
    intro y hy2
    have hb_ex : ∀ x ∈ T1, ∃ y ∈ T2, ∃ T ∈ triples, b ∈ T ∧ x ∈ T ∧ y ∈ T := fun x hx => by
      obtain ⟨y, hy, _⟩ := hpartner b (by simp) x hx
      exact ⟨y, hy⟩
    let f : Plane → Plane := fun x =>
      if hx : x ∈ T1 then (hb_ex x hx).choose else x
    have hspec : ∀ x (hx : x ∈ T1), f x ∈ T2 ∧ ∃ T ∈ triples, b ∈ T ∧ x ∈ T ∧ f x ∈ T := fun x hx => by
      dsimp [f]; rw [dif_pos hx]; exact (hb_ex x hx).choose_spec
    have hmaps : T1.image f ⊆ T2 := by
      intro z hz
      obtain ⟨x, hx1, rfl⟩ := mem_image.mp hz
      exact (hspec x hx1).1
    have hinj : Set.InjOn f (T1 : Set Plane) := by
      intro x1 hx1 x2 hx2 heq
      have hx1' : x1 ∈ T1 := hx1
      have hx2' : x2 ∈ T1 := hx2
      have h1 := hspec x1 hx1'
      have h2 := hspec x2 hx2'
      rw [← heq] at h2
      exact hpartner_inj b (by simp) x1 hx1' x2 hx2' (f x1) h1.1 h1.2 h2.2
    have hcard_eq : (T1.image f).card = T2.card := by
      rw [Finset.card_image_of_injOn hinj, (htrip hT1).2.1, (htrip hT2).2.1]
    have himg : T1.image f = T2 := Finset.eq_of_subset_of_card_le hmaps (by omega)
    rw [← himg] at hy2
    obtain ⟨x, hx1, rfl⟩ := mem_image.mp hy2
    exact ⟨x, hx1, (hspec x hx1).2⟩
  obtain ⟨p1, hp1, hβ1⟩ := hb_surj q0 hq0
  have hp01 : p0 ≠ p1 := fun e => hpartner_ne p0 hp0 q0 hq0 hα0 (e ▸ hβ1)
  obtain ⟨q1, ⟨hq1, hα1⟩, _⟩ := hpartner a (by simp) p1 hp1
  have hq01 : q0 ≠ q1 := fun e => hp01 (hpartner_inj a (by simp) p0 hp0 p1 hp1 q0 hq0 hα0 (e ▸ hα1))
  obtain ⟨p2, hp2, hβ2⟩ := hb_surj q1 hq1
  have hp12 : p1 ≠ p2 := fun e => hpartner_ne p1 hp1 q1 hq1 hα1 (e ▸ hβ2)
  have hp02' : p0 ≠ p2 := by
    intro e
    have hT1_sub : ({p0, p1} : Finset Plane) ⊂ T1 := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
        fun heq => by have := congrArg Finset.card heq; rw [card_pair hp01, (htrip hT1).2.1] at this; omega⟩
    obtain ⟨r, hr1, hrnot⟩ := Finset.exists_of_ssubset hT1_sub
    simp only [mem_insert, mem_singleton, not_or] at hrnot
    obtain ⟨q2, ⟨hq2, hα2⟩, _⟩ := hpartner a (by simp) r hr1
    have hq20 : q2 ≠ q0 := fun e' => hrnot.1 (hpartner_inj a (by simp) r hr1 p0 hp0 q0 hq0 (e' ▸ hα2) hα0)
    have hq21 : q2 ≠ q1 := fun e' => hrnot.2 (hpartner_inj a (by simp) r hr1 p1 hp1 q1 hq1 (e' ▸ hα2) hα1)
    have hq2_eq : q2 ∈ T2 := hq2
    obtain ⟨p3, hp3, hβ3⟩ := hb_surj q2 hq2
    have hp3_cases : p3 = p0 ∨ p3 = p1 ∨ p3 = r := by
      have heqT1 : ({p0, p1, r} : Finset Plane) = T1 :=
        Finset.eq_of_subset_of_card_le
          (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
          (by rw [Finset.card_insert_of_notMem (by simp [hp01, Ne.symm hrnot.1]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hrnot.2]), Finset.card_singleton, (htrip hT1).2.1])
      have : p3 ∈ ({p0, p1, r} : Finset Plane) := by rw [heqT1]; exact hp3
      simpa using this
    rcases hp3_cases with h | h | h
    · rw [h] at hβ3
      have : q2 = q1 := (hpartner b (by simp) p0 hp0).unique ⟨hq2, hβ3⟩ ⟨hq1, e ▸ hβ2⟩
      exact hq21 this
    · rw [h] at hβ3
      have : q2 = q0 := (hpartner b (by simp) p1 hp1).unique ⟨hq2, hβ3⟩ ⟨hq0, hβ1⟩
      exact hq20 this
    · rw [h] at hβ3
      exact hpartner_ne r hr1 q2 hq2 hα2 hβ3
  obtain ⟨q2, ⟨hq2, hα2⟩, _⟩ := hpartner a (by simp) p2 hp2
  have hq02 : q0 ≠ q2 := fun e => hp02' (hpartner_inj a (by simp) p0 hp0 p2 hp2 q0 hq0 hα0 (e ▸ hα2))
  have hq12 : q1 ≠ q2 := fun e => hp12 (hpartner_inj a (by simp) p1 hp1 p2 hp2 q1 hq1 hα1 (e ▸ hα2))
  obtain ⟨p0', hp0', hβ0'⟩ := hb_surj q2 hq2
  have hT1_eq : ({p0, p1, p2} : Finset Plane) = T1 :=
    Finset.eq_of_subset_of_card_le
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hp01, hp02']),
              Finset.card_insert_of_notMem (by simp [hp12]), Finset.card_singleton, (htrip hT1).2.1])
  have hp0'_eq : p0' = p0 := by
    have : p0' ∈ ({p0, p1, p2} : Finset Plane) := by rw [hT1_eq]; exact hp0'
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact h
    · rw [h] at hβ0'
      exact absurd ((hpartner b (by simp) p1 hp1).unique ⟨hq2, hβ0'⟩ ⟨hq0, hβ1⟩) hq02.symm
    · rw [h] at hβ0'
      exact absurd (hpartner_ne p2 hp2 q2 hq2 hα2 hβ0') id
  have hβ0 : ∃ T ∈ triples, b ∈ T ∧ p0 ∈ T ∧ q2 ∈ T := hp0'_eq ▸ hβ0'
  -- Apply no_persp_three_cycle!
  have hdet_of : ∀ {c x y : Plane}, (∃ T ∈ triples, c ∈ T ∧ x ∈ T ∧ y ∈ T) → det3 c x y = 0 := by
    rintro c x y ⟨T, hT, hcT, hxT, hyT⟩
    exact hcol_sub hT hcT hxT hyT
  have hne_12 : ∀ x ∈ T1, ∀ y ∈ T2, x ≠ y :=
    fun x hx y hy e => Finset.disjoint_left.mp hdisj_T12 hx (e ▸ hy)
  exact no_persp_three_cycle hp01 hq01
    (hne_12 p0 hp0 q0 hq0) (hne_12 p1 hp1 q1 hq1) (hne_12 p2 hp2 q2 hq2)
    (hne_12 p1 hp1 q0 hq0) (hne_12 p2 hp2 q1 hq1) (hne_12 p0 hp0 q2 hq2)
    (hcol_sub hT1 hp0 hp1 hp2)
    (hcol_sub hT2 hq0 hq1 hq2)
    (hdet_of hα0) (hdet_of hα1) (hdet_of hα2)
    (hdet_of hβ1) (hdet_of hβ2) (hdet_of hβ0)
    (hnot_col' hT1 hp0 hp1 hp01 ((htrip hT2).1 hq0) (fun h => hne_12 q0 h q0 hq0 rfl))
    (hnot_col' hT1 hp0 hp1 hp01 ha ha_not1)
    (hnot_col' hT1 hp0 hp1 hp01 hb hb_not1)
    (hnot_col' hT2 hq0 hq1 hq01 ha ha_not2)
    (hnot_col' hT2 hq0 hq1 hq01 hb hb_not2)

/-- Small even cardinalities n ∈ {10, 12, 14} with two points whose only missing pair is each other. -/
def H1 : Prop :=
  ∀ P : Finset Plane, 10 ≤ P.card → P.card ≤ 14 → P.card % 2 = 0 →
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → miss a = {b} → miss b = {a} →
    (triples.filter fun T => a ∉ T ∧ b ∉ T).card + (P.card - 2) ≤
      P.card * (P.card - 3) / 6 + 1

/-- Even cardinalities n ≥ 18 with two points whose only missing pair is each other. -/
def H2 : Prop :=
  ∀ P : Finset Plane, 18 ≤ P.card → P.card % 2 = 0 →
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → miss a = {b} → miss b = {a} →
    (triples.filter fun T => a ∉ T ∧ b ∉ T).card + (P.card - 2) ≤
      P.card * (P.card - 3) / 6 + 1

theorem main : H1 → H2 → OMA.R_wp_orchard_planting_problem_R2_H2_R2.H2 := by
  intro h1 h2 P hge8 heven hne16 triples miss a ha b hb hab hma hmb
  by_cases h8 : P.card = 8
  · rw [h8]
    norm_num
    exact no_eight P h8 a ha b hb hab hma hmb
  · by_cases hle14 : P.card ≤ 14
    · exact h1 P (by omega) hle14 heven a ha b hb hab hma hmb
    · exact h2 P (by omega) heven a ha b hb hab hma hmb

end OMA.R_wp_orchard_planting_problem_R2_H2_R2_H2_R1
