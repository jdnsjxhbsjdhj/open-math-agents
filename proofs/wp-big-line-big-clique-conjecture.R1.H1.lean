-- Credit: @longvvy
import OMAReductions.R_wp_big_line_big_clique_conjecture_R1

namespace BigLineBigCliqueH1

open OMA.S_wp_big_line_big_clique_conjecture

abbrev Pt := EuclideanSpace ℝ (Fin 2)

-- ============================================================
-- Section 1: Basic 2D orientation, supporting lines & convexity
-- ============================================================

private noncomputable def mkPt (x y : ℝ) : Pt :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private lemma mkPt_zero (x y : ℝ) : (mkPt x y) 0 = x := rfl
@[simp] private lemma mkPt_one (x y : ℝ) : (mkPt x y) 1 = y := rfl

private lemma pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

/-- Twice the signed area of triangle `(a, b, c)`. -/
private def det2 (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma det2_cyc (a b c : Pt) : det2 b c a = det2 a b c := by unfold det2; ring
private lemma det2_cyc2 (a b c : Pt) : det2 c a b = det2 a b c := by unfold det2; ring
private lemma det2_swap12 (a b c : Pt) : det2 b a c = -det2 a b c := by unfold det2; ring
private lemma det2_swap23 (a b c : Pt) : det2 a c b = -det2 a b c := by unfold det2; ring
private lemma det2_self12 (a c : Pt) : det2 a a c = 0 := by unfold det2; ring
private lemma det2_self23 (a b : Pt) : det2 a b b = 0 := by unfold det2; ring
private lemma det2_self13 (a b : Pt) : det2 a b a = 0 := by unfold det2; ring

private lemma det2_id4 (z x y w : Pt) :
    det2 x y w = det2 z x y - det2 z x w - det2 z w y := by
  unfold det2; ring

private lemma det2_plucker (z a b c d : Pt) :
    det2 z a c * det2 z b d = det2 z a b * det2 z c d + det2 z a d * det2 z b c := by
  unfold det2; ring

private def det2Lin (a b : Pt) : Pt →ₗ[ℝ] ℝ where
  toFun p := (b 0 - a 0) * p 1 - (b 1 - a 1) * p 0
  map_add' p q := by simp; ring
  map_smul' r p := by simp; ring

private lemma det2_eq_det2Lin (a b c : Pt) :
    det2 a b c = det2Lin a b c - det2Lin a b a := by
  unfold det2 det2Lin; dsimp; ring

private lemma det2Lin_ne_zero {a b : Pt} (hab : a ≠ b) : det2Lin a b ≠ 0 := by
  intro hz
  have h1 : det2Lin a b (mkPt 0 1) = 0 := congrArg (· (mkPt 0 1)) hz
  have h2 : det2Lin a b (mkPt 1 0) = 0 := congrArg (· (mkPt 1 0)) hz
  simp [det2Lin] at h1 h2
  exact hab (pt_ext (by linarith) (by linarith))

private lemma det2_affine (a b p q : Pt) (s t : ℝ) (hst : s + t = 1) :
    det2 a b (s • p + t • q) = s * det2 a b p + t * det2 a b q := by
  unfold det2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs : s = 1 - t := by linarith
  subst hs; ring

private lemma det2_affine_left (b c p q : Pt) (s t : ℝ) (hst : s + t = 1) :
    det2 (s • p + t • q) b c = s * det2 p b c + t * det2 q b c := by
  rw [det2_cyc2, det2_affine b c p q s t hst, det2_cyc2 b c p, det2_cyc2 b c q]

private lemma det2_affine_mid (a p q c : Pt) (s t : ℝ) (hst : s + t = 1) :
    det2 a (s • p + t • q) c = s * det2 a p c + t * det2 a q c := by
  rw [det2_cyc, det2_affine c a p q s t hst, det2_cyc c a p, det2_cyc c a q]

private lemma det2_scale_from (z a b : Pt) (t : ℝ) :
    det2 z a (z + t • (b - z)) = t * det2 z a b := by
  unfold det2
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma lin_nonneg_of_mem_convexHull {S : Set Pt} {f : Pt →ₗ[ℝ] ℝ} {c : ℝ} {p : Pt}
    (h : ∀ q ∈ S, c ≤ f q) (hp : p ∈ convexHull ℝ S) : c ≤ f p := by
  have hconv : Convex ℝ {q : Pt | c ≤ f q} := fun x hx y hy s t hs ht hst => by
    show c ≤ f (s • x + t • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change c ≤ f x at hx; change c ≤ f y at hy
    have he : s * f x + t * f y - c = s * (f x - c) + t * (f y - c) := by linear_combination c * hst
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hx), mul_nonneg ht (sub_nonneg.mpr hy)]
  exact convexHull_min h hconv hp

private lemma lin_le_of_mem_convexHull {S : Set Pt} {f : Pt →ₗ[ℝ] ℝ} {c : ℝ} {p : Pt}
    (h : ∀ q ∈ S, f q ≤ c) (hp : p ∈ convexHull ℝ S) : f p ≤ c := by
  have := lin_nonneg_of_mem_convexHull (f := -f) (c := -c)
    (fun q hq => by simp; linarith [h q hq]) hp
  simp at this; linarith

private lemma lin_lt_of_mem_convexHull {S : Set Pt} {f : Pt →ₗ[ℝ] ℝ} {c : ℝ} {p : Pt}
    (h : ∀ q ∈ S, f q < c) (hp : p ∈ convexHull ℝ S) : f p < c := by
  have hconv : Convex ℝ {q : Pt | f q < c} := fun x hx y hy s t hs ht hst => by
    show f (s • x + t • y) < c
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change f x < c at hx; change f y < c at hy
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have : t = 1 := by linarith
      subst this; simpa using hy
    · have he : s * f x + t * f y - c = s * (f x - c) + t * (f y - c) := by linear_combination c * hst
      nlinarith [mul_pos hs' (sub_pos.mpr hx), mul_nonneg ht (sub_nonneg.mpr hy.le)]
  exact convexHull_min h hconv hp

private lemma det2_nonneg_of_mem_convexHull {S : Set Pt} {a b p : Pt}
    (h : ∀ q ∈ S, 0 ≤ det2 a b q) (hp : p ∈ convexHull ℝ S) : 0 ≤ det2 a b p := by
  have hconv : Convex ℝ {q : Pt | 0 ≤ det2 a b q} := fun x hx y hy s t hs ht hst => by
    show 0 ≤ det2 a b (s • x + t • y)
    change 0 ≤ det2 a b x at hx; change 0 ≤ det2 a b y at hy
    rw [det2_affine a b x y s t hst]; nlinarith
  exact convexHull_min h hconv hp

private lemma det2_pos_of_mem_convexHull {S : Set Pt} {a b p : Pt}
    (h : ∀ q ∈ S, 0 < det2 a b q) (hp : p ∈ convexHull ℝ S) : 0 < det2 a b p := by
  have hconv : Convex ℝ {q : Pt | 0 < det2 a b q} := fun x hx y hy s t hs ht hst => by
    show 0 < det2 a b (s • x + t • y)
    change 0 < det2 a b x at hx; change 0 < det2 a b y at hy
    rw [det2_affine a b x y s t hst]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have : t = 1 := by linarith
      subst this; simpa using hy
    · nlinarith
  exact convexHull_min h hconv hp

private lemma det2_nonpos_of_mem_convexHull {S : Set Pt} {a b p : Pt}
    (h : ∀ q ∈ S, det2 a b q ≤ 0) (hp : p ∈ convexHull ℝ S) : det2 a b p ≤ 0 := by
  have := det2_nonneg_of_mem_convexHull (a := b) (b := a)
    (fun q hq => by rw [det2_swap12]; linarith [h q hq]) hp
  rw [det2_swap12] at this; linarith

private lemma det2_neg_of_mem_convexHull {S : Set Pt} {a b p : Pt}
    (h : ∀ q ∈ S, det2 a b q < 0) (hp : p ∈ convexHull ℝ S) : det2 a b p < 0 := by
  have := det2_pos_of_mem_convexHull (a := b) (b := a)
    (fun q hq => by rw [det2_swap12]; linarith [h q hq]) hp
  rw [det2_swap12] at this; linarith

private lemma det2_pos_of_mem_convexHull_ne {H : Finset Pt} {a b u p : Pt}
    (h0 : det2 a b u = 0)
    (hpos : ∀ w ∈ H, w ≠ u → 0 < det2 a b w)
    (hp : p ∈ convexHull ℝ (H : Set Pt)) (hne : p ≠ u) :
    0 < det2 a b p := by
  have hS : (H : Set Pt) ⊆ {w : Pt | w = u ∨ 0 < det2 a b w} := fun w hw => by
    by_cases hwu : w = u
    · exact Or.inl hwu
    · exact Or.inr (hpos w hw hwu)
  have hconv : Convex ℝ {w : Pt | w = u ∨ 0 < det2 a b w} := by
    intro x hx y hy s t hs ht hst
    show s • x + t • y = u ∨ 0 < det2 a b (s • x + t • y)
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · left; rw [← add_smul, hst, one_smul]
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · left; have hs1 : s = 1 := by linarith
        rw [hs1, one_smul, zero_smul, add_zero]
      · right; rw [det2_affine a b x y s t hst, h0]; nlinarith
    · rcases eq_or_lt_of_le hs with rfl | hs'
      · left; have ht1 : t = 1 := by linarith
        rw [ht1, zero_smul, one_smul, zero_add]
      · right; rw [det2_affine a b x y s t hst, h0]; nlinarith
    · right; rw [det2_affine a b x y s t hst]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · have ht1 : t = 1 := by linarith
        rw [ht1]; linarith
      · nlinarith
  rcases convexHull_min hS hconv hp with rfl | hgt
  · exact absurd rfl hne
  · exact hgt

private lemma mem_segment_of_det2_eq_zero_hull {S : Set Pt} {a b p : Pt}
    (hS : ∀ w ∈ S, w ∈ segment ℝ a b ∨ 0 < det2 a b w)
    (hp : p ∈ convexHull ℝ S) (h0 : det2 a b p = 0) :
    p ∈ segment ℝ a b := by
  have hconv : Convex ℝ {w : Pt | w ∈ segment ℝ a b ∨ 0 < det2 a b w} := by
    intro x hx y hy s t hs ht hst
    show s • x + t • y ∈ segment ℝ a b ∨ 0 < det2 a b (s • x + t • y)
    have hseg_zero : ∀ u ∈ segment ℝ a b, det2 a b u = 0 := by
      rintro u ⟨c1, c2, _, _, hc, rfl⟩
      rw [det2_affine a b a b c1 c2 hc, det2_self13, det2_self23]; ring
    rcases hx with hx' | hx' <;> rcases hy with hy' | hy'
    · left; exact (convex_segment a b) hx' hy' hs ht hst
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · left; have hs1 : s = 1 := by linarith
        rw [hs1, one_smul, zero_smul, add_zero]; exact hx'
      · right; rw [det2_affine a b x y s t hst, hseg_zero x hx']; nlinarith
    · rcases eq_or_lt_of_le hs with rfl | hs'
      · left; have ht1 : t = 1 := by linarith
        rw [ht1, zero_smul, one_smul, zero_add]; exact hy'
      · right; rw [det2_affine a b x y s t hst, hseg_zero y hy']; nlinarith
    · right; rw [det2_affine a b x y s t hst]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · have ht1 : t = 1 := by linarith
        rw [ht1]; linarith
      · nlinarith
  rcases convexHull_min hS hconv hp with h | h
  · exact h
  · linarith



private lemma det2_eq_zero_of_collinear {a b c : Pt}
    (h : Collinear ℝ ({a, b, c} : Set Pt)) : det2 a b c = 0 := by
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Pt))] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨t1, ht1⟩ := hv b (by simp)
  obtain ⟨t2, ht2⟩ := hv c (by simp)
  have hb0 : b 0 - a 0 = t1 * v 0 := by have := congrArg (· 0) ht1; simp at this; linarith
  have hb1 : b 1 - a 1 = t1 * v 1 := by have := congrArg (· 1) ht1; simp at this; linarith
  have hc0 : c 0 - a 0 = t2 * v 0 := by have := congrArg (· 0) ht2; simp at this; linarith
  have hc1 : c 1 - a 1 = t2 * v 1 := by have := congrArg (· 1) ht2; simp at this; linarith
  unfold det2; rw [hb0, hb1, hc0, hc1]; ring

private lemma collinear_of_det2_eq_zero {a b c : Pt} (h : det2 a b c = 0) :
    Collinear ℝ ({a, b, c} : Set Pt) := by
  by_cases hab : a = b
  · subst hab; simpa using (collinear_pair ℝ a c)
  · rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Pt))]
    refine ⟨b - a, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · unfold det2 at h
      by_cases hx0 : b 0 - a 0 = 0
      · have hy0 : b 1 - a 1 ≠ 0 := fun h1 => hab (pt_ext (by linarith) (by linarith))
        have hc0 : x 0 - a 0 = 0 :=
          (mul_eq_zero.mp (by rw [hx0] at h; linarith : (b 1 - a 1) * (x 0 - a 0) = 0)).resolve_left hy0
        refine ⟨(x 1 - a 1) / (b 1 - a 1), pt_ext ?_ ?_⟩
        · simp [hx0]; linarith
        · simp; field_simp [hy0]; linarith
      · refine ⟨(x 0 - a 0) / (b 0 - a 0), pt_ext ?_ ?_⟩
        · simp; field_simp [hx0]; linarith
        · simp; field_simp [hx0]; linarith

private lemma collinear_of_det2_zero_all {a b : Pt} (hab : a ≠ b) (L : Finset Pt)
    (h : ∀ p ∈ L, det2 a b p = 0) : Collinear ℝ (L : Set Pt) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  have hcol := collinear_of_det2_eq_zero (h p hp)
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, p} : Set Pt))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv b (by simp)
  obtain ⟨t2, ht2⟩ := hv p (by simp)
  have ht1_ne : t1 ≠ 0 := fun hz => by subst hz; simp at ht1; exact hab ht1.symm
  refine ⟨t2 / t1, ?_⟩
  have : b - a = t1 • v := by rw [ht1]; simp
  rw [ht2, this, smul_smul, div_mul_cancel₀ _ ht1_ne]

private lemma collinear_of_lin_eq {f : Pt →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ} {L : Finset Pt}
    (h : ∀ p ∈ L, f p = c) : Collinear ℝ (L : Set Pt) := by
  have heq : ∀ p : Pt, f p = f (mkPt 1 0) * p 0 + f (mkPt 0 1) * p 1 := by
    intro p
    have hp : p = p 0 • mkPt 1 0 + p 1 • mkPt 0 1 := pt_ext (by simp) (by simp)
    conv_lhs => rw [hp]
    simp [mul_comm]
  set α := f (mkPt 1 0)
  set β := f (mkPt 0 1)
  have hnz : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc; push Not at hc
    apply hf; ext p
    rw [heq p, hc.1, hc.2]; simp
  rcases L.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using collinear_empty ℝ Pt
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, mkPt (-β) α, fun p hp => ?_⟩
    have h0 : α * (p 0 - a 0) + β * (p 1 - a 1) = 0 := by
      have hpa := heq p; rw [h p hp] at hpa
      have haa := heq a; rw [h a ha] at haa
      linarith
    rcases hnz with hα | hβ
    · refine ⟨(p 1 - a 1) / α, pt_ext ?_ ?_⟩
      · simp; field_simp [hα]; linarith
      · simp; field_simp [hα]; linarith
    · refine ⟨-(p 0 - a 0) / β, pt_ext ?_ ?_⟩
      · simp; field_simp [hβ]; linarith
      · simp; field_simp [hβ]; linarith

private lemma bary_eq_pt {a b c p : Pt} (hd : det2 a b c ≠ 0) :
    (det2 b c p / det2 a b c) • a + (det2 c a p / det2 a b c) • b +
      (det2 a b p / det2 a b c) • c = p := by
  apply pt_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hd]; unfold det2; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hd]; unfold det2; ring

private lemma mem_convexHull_triple_iff {a b c p : Pt} (hpos : 0 < det2 a b c) :
    p ∈ convexHull ℝ ({a, b, c} : Set Pt) ↔
      0 ≤ det2 a b p ∧ 0 ≤ det2 b c p ∧ 0 ≤ det2 c a p := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · rw [det2_self13]
      · rw [det2_self23]
      · exact hpos.le
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · rw [det2_cyc]; exact hpos.le
      · rw [det2_self13]
      · rw [det2_self23]
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · rw [det2_self23]
      · rw [det2_cyc2]; exact hpos.le
      · rw [det2_self13]
  · rintro ⟨hab, hbc, hca⟩
    set d := det2 a b c
    set u := det2 b c p / d
    set v := det2 c a p / d
    set w := det2 a b p / d
    have hsum : u + v + w = 1 := by
      have : det2 b c p + det2 c a p + det2 a b p = det2 a b c := by unfold det2; ring
      simp only [u, v, w]; field_simp [hpos.ne']; linarith
    have heq : u • a + v • b + w • c = p := bary_eq_pt hpos.ne'
    have hu : 0 ≤ u := div_nonneg hbc hpos.le
    have hv : 0 ≤ v := div_nonneg hca hpos.le
    have hw : 0 ≤ w := div_nonneg hab hpos.le
    rw [← heq]
    by_cases h0 : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      have hw1 : w = 1 := by linarith
      rw [hu0, hv0, hw1]; simp; exact subset_convexHull ℝ _ (by simp)
    · have hpos_uv : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h0)
      have hab_mem : (u / (u + v)) • a + (v / (u + v)) • b ∈ convexHull ℝ ({a, b, c} : Set Pt) :=
        (convex_convexHull ℝ ({a, b, c} : Set Pt))
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg hu hpos_uv.le)
          (div_nonneg hv hpos_uv.le)
          (by field_simp [hpos_uv.ne'])
      have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set Pt) := subset_convexHull ℝ _ (by simp)
      have := (convex_convexHull ℝ ({a, b, c} : Set Pt)) hab_mem hc_mem hpos_uv.le hw (by linarith)
      have hrw : (u + v) • ((u / (u + v)) • a + (v / (u + v)) • b) + w • c =
          u • a + v • b + w • c := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos_uv.ne',
          mul_div_cancel₀ _ hpos_uv.ne']
      rwa [hrw] at this

private lemma mem_segment_of_cone {c a b p : Pt} (hpos : 0 < det2 c a b)
    (hd : det2 a b p = 0) (ha : 0 ≤ det2 c a p) (hb : 0 ≤ det2 c p b) :
    p ∈ segment ℝ a b := by
  set d := det2 c a b
  set s := det2 c p b / d
  set t := det2 c a p / d
  have hsum : s + t = 1 := by
    have : det2 c p b + det2 c a p = det2 c a b := by
      have := det2_id4 c a b p; rw [hd] at this; linarith
    simp only [s, t]; field_simp [hpos.ne']; linarith
  refine ⟨s, t, div_nonneg hb hpos.le, div_nonneg ha hpos.le, hsum, pt_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
    field_simp [hpos.ne']; dsimp only [d]; unfold det2 at hd ⊢; linear_combination -c 0 * hd
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
    field_simp [hpos.ne']; dsimp only [d]; unfold det2 at hd ⊢; linear_combination -c 1 * hd

private lemma mem_openSegment_of_cone {c a b p : Pt} (hpos : 0 < det2 c a b)
    (hd : det2 a b p = 0) (ha : 0 < det2 c a p) (hb : 0 < det2 c p b) :
    p ∈ openSegment ℝ a b := by
  set d := det2 c a b
  set s := det2 c p b / d
  set t := det2 c a p / d
  have hsum : s + t = 1 := by
    have : det2 c p b + det2 c a p = det2 c a b := by
      have := det2_id4 c a b p; rw [hd] at this; linarith
    simp only [s, t]; field_simp [hpos.ne']; linarith
  refine ⟨s, t, div_pos hb hpos, div_pos ha hpos, hsum, pt_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
    field_simp [hpos.ne']; dsimp only [d]; unfold det2 at hd ⊢; linear_combination -c 0 * hd
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
    field_simp [hpos.ne']; dsimp only [d]; unfold det2 at hd ⊢; linear_combination -c 1 * hd

private lemma openSegment_of_same_ray {z a b : Pt} (_hza : a ≠ z) (_hzb : b ≠ z)
    (hray : ∃ s : ℝ, 0 < s ∧ b - z = s • (a - z))
    {x y : Pt} (hxy_z : 0 < det2 x y z) (hxy_a : det2 x y a < 0) (hxy_b : 0 ≤ det2 x y b) :
    b ∈ openSegment ℝ z a := by
  obtain ⟨s, hs, hbeq⟩ := hray
  have hbeq' : b = (1 - s) • z + s • a := pt_ext
    (by have := congrArg (· 0) hbeq; simp at this ⊢; linarith)
    (by have := congrArg (· 1) hbeq; simp at this ⊢; linarith)
  have hd : det2 x y b = (1 - s) * det2 x y z + s * det2 x y a := by
    rw [hbeq']; exact det2_affine x y z a (1 - s) s (by ring)
  exact ⟨1 - s, s, by nlinarith, hs, by ring, hbeq'.symm⟩

private lemma mem_convexHull_quad_iff {a b c d p : Pt}
    (h1 : 0 < det2 a b c) (h2 : 0 < det2 b c d) (h3 : 0 < det2 c d a) (h4 : 0 < det2 d a b) :
    p ∈ convexHull ℝ ({a, b, c, d} : Set Pt) ↔
      0 ≤ det2 a b p ∧ 0 ≤ det2 b c p ∧ 0 ≤ det2 c d p ∧ 0 ≤ det2 d a p := by
  constructor
  · intro hp
    have mk : ∀ x y : Pt,
        (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = a) →
        0 ≤ det2 x y p := by
      intro x y hxy
      refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hq with rfl | rfl | rfl | rfl
        · rw [det2_self13]
        · rw [det2_self23]
        · exact h1.le
        · rw [det2_cyc]; exact h4.le
      · rcases hq with rfl | rfl | rfl | rfl
        · rw [det2_cyc]; exact h1.le
        · rw [det2_self13]
        · rw [det2_self23]
        · exact h2.le
      · rcases hq with rfl | rfl | rfl | rfl
        · exact h3.le
        · rw [det2_cyc]; exact h2.le
        · rw [det2_self13]
        · rw [det2_self23]
      · rcases hq with rfl | rfl | rfl | rfl
        · rw [det2_self23]
        · exact h4.le
        · rw [det2_cyc]; exact h3.le
        · rw [det2_self13]
    exact ⟨mk a b (Or.inl ⟨rfl, rfl⟩), mk b c (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      mk c d (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), mk d a (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  · rintro ⟨eab, ebc, ecd, eda⟩
    by_cases hca : 0 ≤ det2 c a p
    · have hp : p ∈ convexHull ℝ ({a, b, c} : Set Pt) :=
        (mem_convexHull_triple_iff h1).mpr ⟨eab, ebc, hca⟩
      exact convexHull_mono (by intro x hx; simp at hx ⊢; tauto) hp
    · push Not at hca
      have hac : 0 ≤ det2 a c p := by rw [det2_swap12]; linarith
      have hp : p ∈ convexHull ℝ ({c, d, a} : Set Pt) :=
        (mem_convexHull_triple_iff h3).mpr ⟨ecd, eda, hac⟩
      exact convexHull_mono (by intro x hx; simp at hx ⊢; tauto) hp

private lemma mem_convexHull_pent_iff {a b c d e p : Pt}
    (hab_c : 0 < det2 a b c) (hab_d : 0 < det2 a b d) (hab_e : 0 < det2 a b e)
    (hbc_d : 0 < det2 b c d) (hbc_e : 0 < det2 b c e) (hbc_a : 0 < det2 b c a)
    (hcd_e : 0 < det2 c d e) (hcd_a : 0 < det2 c d a) (hcd_b : 0 < det2 c d b)
    (hde_a : 0 < det2 d e a) (hde_b : 0 < det2 d e b) (hde_c : 0 < det2 d e c)
    (hea_b : 0 < det2 e a b) (hea_c : 0 < det2 e a c) (hea_d : 0 < det2 e a d) :
    p ∈ convexHull ℝ ({a, b, c, d, e} : Set Pt) ↔
      0 ≤ det2 a b p ∧ 0 ≤ det2 b c p ∧ 0 ≤ det2 c d p ∧
      0 ≤ det2 d e p ∧ 0 ≤ det2 e a p := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [det2_self13]
      · rw [det2_self23]
      · exact hab_c.le
      · exact hab_d.le
      · exact hab_e.le
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hbc_a.le
      · rw [det2_self13]
      · rw [det2_self23]
      · exact hbc_d.le
      · exact hbc_e.le
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hcd_a.le
      · exact hcd_b.le
      · rw [det2_self13]
      · rw [det2_self23]
      · exact hcd_e.le
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hde_a.le
      · exact hde_b.le
      · exact hde_c.le
      · rw [det2_self13]
      · rw [det2_self23]
    · refine det2_nonneg_of_mem_convexHull (fun q hq => ?_) hp
      simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [det2_self23]
      · exact hea_b.le
      · exact hea_c.le
      · exact hea_d.le
      · rw [det2_self13]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hacd : 0 < det2 a c d := by rw [det2_cyc2]; exact hcd_a
    have hade : 0 < det2 a d e := by rw [det2_cyc2]; exact hde_a
    by_cases hca : 0 ≤ det2 c a p
    · have hp := (mem_convexHull_triple_iff hab_c).mpr ⟨h1, h2, hca⟩
      exact convexHull_mono (by intro x hx; simp at hx ⊢; tauto) hp
    · push Not at hca
      have hac' : 0 ≤ det2 a c p := by rw [det2_swap12]; linarith
      by_cases hda : 0 ≤ det2 d a p
      · have hp := (mem_convexHull_triple_iff hacd).mpr ⟨hac', h3, hda⟩
        exact convexHull_mono (by intro x hx; simp at hx ⊢; tauto) hp
      · push Not at hda
        have had' : 0 ≤ det2 a d p := by rw [det2_swap12]; linarith
        have hp := (mem_convexHull_triple_iff hade).mpr ⟨had', h4, h5⟩
        exact convexHull_mono (by intro x hx; simp at hx ⊢; tauto) hp

/-- Convex position predicates. -/
private def OnBoundary (X : Finset Pt) (v : Pt) : Prop :=
  ∃ f : Pt →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ w ∈ X, f w ≤ f v

private def ConvexPos (X : Finset Pt) : Prop :=
  ∀ v ∈ X, OnBoundary X v

private def InStrictInterior (X : Finset Pt) (p : Pt) : Prop :=
  p ∈ convexHull ℝ (X : Set Pt) ∧ ∀ f : Pt →ₗ[ℝ] ℝ, f ≠ 0 → ∃ w ∈ X, f w < f p

private def StrictConvexPos (X : Finset Pt) : Prop :=
  ∀ v ∈ X, v ∉ convexHull ℝ ((X.erase v : Finset Pt) : Set Pt)

private def IsFiveHole (S H : Finset Pt) : Prop :=
  H ⊆ S ∧ H.card = 5 ∧ StrictConvexPos H ∧
    ∀ p ∈ S, p ∈ convexHull ℝ (H : Set Pt) → p ∈ H

private lemma strictConvexPos_of_strict_support {X : Finset Pt}
    (h : ∀ v ∈ X, ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ X, w ≠ v → f w < f v) : StrictConvexPos X := by
  intro v hv hmem
  obtain ⟨f, hf⟩ := h v hv
  have hlt : f v < f v := lin_lt_of_mem_convexHull (fun w hw => by
    simp only [Finset.mem_coe, Finset.mem_erase] at hw
    exact hf w hw.2 hw.1) hmem
  exact lt_irrefl _ hlt

private lemma five_hole_visible {S H : Finset Pt} (hH : IsFiveHole S H) :
    ∃ C ⊆ S, C.card = 5 ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q := by
  obtain ⟨hsub, hcard, hsc, hemp⟩ := hH
  refine ⟨H, hsub, hcard, fun p hp q hq hpq r hr hmem => ?_⟩
  have hseg : r ∈ segment ℝ p q := openSegment_subset_segment ℝ p q hmem
  have hrconv : r ∈ convexHull ℝ (H : Set Pt) :=
    (convex_convexHull ℝ (H : Set Pt)).segment_subset
      (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) hseg
  have hrH : r ∈ H := hemp r hr hrconv
  have hrp : r ≠ p := fun h => by rw [h] at hmem; exact hpq (left_mem_openSegment_iff.mp hmem)
  have hrq : r ≠ q := fun h => by rw [h] at hmem; exact hpq (right_mem_openSegment_iff.mp hmem)
  have hr_er : r ∈ convexHull ℝ ((H.erase r : Finset Pt) : Set Pt) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hrp.symm, hp⟩))
      (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hrq.symm, hq⟩)) hseg
  exact hsc r hrH hr_er

private lemma not_onBoundary_of_inStrictInterior {X : Finset Pt} {p : Pt}
    (hp : InStrictInterior X p) : ¬ OnBoundary X p := by
  rintro ⟨f, hf, hle⟩
  obtain ⟨w, hw, hlt⟩ := hp.2 (-f) (neg_ne_zero.mpr hf)
  simp at hlt
  linarith [hle w hw]

private lemma inStrictInterior_of_mem_convexHull_not_onBoundary {X : Finset Pt} {p : Pt}
    (hmem : p ∈ convexHull ℝ (X : Set Pt)) (hnb : ¬ OnBoundary X p) : InStrictInterior X p := by
  refine ⟨hmem, fun f hf => ?_⟩
  by_contra h; push Not at h
  exact hnb ⟨-f, neg_ne_zero.mpr hf, fun w hw => by simp; linarith [h w hw]⟩

private lemma inStrictInterior_of_mem_openSegment_left {X : Finset Pt} {z b p : Pt}
    (hz : InStrictInterior X z) (hb : b ∈ convexHull ℝ (X : Set Pt))
    (hp : p ∈ openSegment ℝ z b) : InStrictInterior X p := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  refine ⟨(convex_convexHull ℝ _) hz.1 hb hs.le ht.le hst, fun f hf => ?_⟩
  obtain ⟨w, hw, hlt⟩ := hz.2 f hf
  by_cases hbw : f b ≤ f z
  · -- Even if f b < f z, the minimum of f on X is ≤ f b and < f z!
    obtain ⟨m, hmX, hmmin⟩ := X.exists_min_image (fun x => f x) ⟨w, hw⟩
    have hmb : f m ≤ f b := lin_nonneg_of_mem_convexHull (fun q hq => hmmin q hq) hb
    have hmz : f m < f z := lt_of_le_of_lt (hmmin w hw) hlt
    refine ⟨m, hmX, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_pos hs (sub_pos.mpr hmz), mul_nonneg ht.le (sub_nonneg.mpr hmb),
      show s * f z + t * f b - f m = s * (f z - f m) + t * (f b - f m) by linear_combination f m * hst]
  · push Not at hbw
    refine ⟨w, hw, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_pos hs (sub_pos.mpr hlt), mul_pos ht (sub_pos.mpr (lt_trans hlt hbw)),
      show s * f z + t * f b - f w = s * (f z - f w) + t * (f b - f w) by linear_combination f w * hst]

private lemma inStrictInterior_of_mem_triple_interior {X : Finset Pt} {a b c p : Pt}
    (ha : a ∈ convexHull ℝ (X : Set Pt)) (hb : b ∈ convexHull ℝ (X : Set Pt))
    (hc : InStrictInterior X c) (hd : 0 < det2 a b c)
    (hp : p ∈ convexHull ℝ ({a, b, c} : Set Pt)) (hpos : 0 < det2 a b p) :
    InStrictInterior X p := by
  obtain ⟨hab, hbc, hca⟩ := (mem_convexHull_triple_iff hd).mp hp
  set u := det2 b c p / det2 a b c
  set v := det2 c a p / det2 a b c
  set w := det2 a b p / det2 a b c
  have hu : 0 ≤ u := div_nonneg hbc hd.le
  have hv : 0 ≤ v := div_nonneg hca hd.le
  have hw : 0 < w := div_pos hpos hd
  have hsum : u + v + w = 1 := by
    have : det2 b c p + det2 c a p + det2 a b p = det2 a b c := by unfold det2; ring
    simp only [u, v, w]; field_simp [hd.ne']; linarith
  have heq : u • a + v • b + w • c = p := bary_eq_pt hd.ne'
  refine ⟨convexHull_min (fun q hq => by
    simp at hq; rcases hq with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc.1) (convex_convexHull ℝ _) hp, fun f hf => ?_⟩
  obtain ⟨qc, hqcX, hqc⟩ := hc.2 f hf
  by_cases h1 : f qc < f p
  · exact ⟨qc, hqcX, h1⟩
  · push Not at h1
    have hfp : f p = u * f a + v * f b + w * f c := by rw [← heq]; simp [smul_eq_mul]
    have hne : X.Nonempty := ⟨qc, hqcX⟩
    obtain ⟨m, hmX, hmmin⟩ := X.exists_min_image (fun x => f x) hne
    have hma : f m ≤ f a := lin_nonneg_of_mem_convexHull (fun q hq => hmmin q hq) ha
    have hmb : f m ≤ f b := lin_nonneg_of_mem_convexHull (fun q hq => hmmin q hq) hb
    refine ⟨m, hmX, ?_⟩
    by_contra hge; push Not at hge
    have hcm : f m < f c := lt_of_le_of_lt (hmmin qc hqcX) hqc
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hma), mul_nonneg hv (sub_nonneg.mpr hmb),
      mul_pos hw (sub_pos.mpr hcm),
      show u * f a + v * f b + w * f c - f m =
        u * (f a - f m) + v * (f b - f m) + w * (f c - f m) by linear_combination f m * hsum]

private lemma inStrictInterior_of_subset {X Y : Finset Pt} {p : Pt}
    (hXY : (X : Set Pt) ⊆ convexHull ℝ (Y : Set Pt)) (hp : InStrictInterior X p) :
    InStrictInterior Y p := by
  refine ⟨convexHull_min hXY (convex_convexHull ℝ _) hp.1, fun f hf => ?_⟩
  obtain ⟨w, hw, hlt⟩ := hp.2 f hf
  have hne : Y.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
    have := hXY hw; simp at this
  obtain ⟨m, hmY, hmmin⟩ := Y.exists_min_image (fun x => f x) hne
  have hmw : f m ≤ f w := lin_nonneg_of_mem_convexHull (fun q hq => hmmin q hq) (hXY hw)
  exact ⟨m, hmY, lt_of_le_of_lt hmw hlt⟩


private lemma inStrictInterior_of_pos_bary {X : Finset Pt} {z a b p : Pt}
    (hz : InStrictInterior X z) (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X)
    (h1 : 0 < det2 z a b) (h2 : 0 < det2 a b p) (h3 : 0 < det2 b z p) (h4 : 0 < det2 z a p) :
    InStrictInterior X p := by
  refine ⟨subset_convexHull ℝ _ hp, fun f hf => ?_⟩
  set d := det2 z a b
  set u1 := det2 a b p / d
  set u2 := det2 b z p / d
  set u3 := det2 z a p / d
  have hu1 : 0 < u1 := div_pos h2 h1
  have hu2 : 0 < u2 := div_pos h3 h1
  have hu3 : 0 < u3 := div_pos h4 h1
  have hsum : u1 + u2 + u3 = 1 := by
    have : det2 a b p + det2 b z p + det2 z a p = det2 z a b := by unfold det2; ring
    simp only [u1, u2, u3]; field_simp [h1.ne']; linarith
  have heq : u1 • z + u2 • a + u3 • b = p := bary_eq_pt h1.ne'
  obtain ⟨qz, hqzX, hqz⟩ := hz.2 f hf
  by_cases c1 : f qz < f p
  · exact ⟨qz, hqzX, c1⟩
  · by_cases c2 : f a < f p
    · exact ⟨a, ha, c2⟩
    · refine ⟨b, hb, ?_⟩
      have hfp : f p = u1 * f z + u2 * f a + u3 * f b := by rw [← heq]; simp [smul_eq_mul]
      push Not at c1 c2
      have hzp : f p < f z := lt_of_le_of_lt c1 hqz
      nlinarith [mul_pos hu1 (sub_pos.mpr hzp), mul_nonneg hu2.le (sub_nonneg.mpr c2),
        show u1 * f z + u2 * f a + u3 * f b - f p =
          u1 * (f z - f p) + u2 * (f a - f p) + u3 * (f b - f p) by linear_combination f p * hsum]

private lemma mem_convexHull_boundary (I : Finset Pt) :
    (I : Set Pt) ⊆ convexHull ℝ {v : Pt | v ∈ I ∧ OnBoundary I v} := by
  classical
  intro p hp
  set B : Finset Pt := I.filter (OnBoundary I)
  have hBeq : (B : Set Pt) = {v : Pt | v ∈ I ∧ OnBoundary I v} := by
    ext v; simp [B]
  rw [← hBeq]
  by_contra hnot
  have hclosed : IsClosed (convexHull ℝ (B : Set Pt)) :=
    (Finset.finite_toSet B).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  have hconv : Convex ℝ (convexHull ℝ (B : Set Pt)) := convex_convexHull ℝ _
  obtain ⟨f, u, hfu_lt, hfu_gt⟩ :=
    geometric_hahn_banach_point_closed hconv hclosed hnot
  obtain ⟨q, hqI, hqmin⟩ := I.exists_min_image (fun x => f x) ⟨p, hp⟩
  have hf_ne : f.toLinearMap ≠ 0 := by
    intro hz
    rcases B.eq_empty_or_nonempty with hBe | ⟨b, hb⟩
    · let g : Pt →ₗ[ℝ] ℝ := det2Lin (mkPt 0 0) (mkPt 1 0)
      obtain ⟨m, hmI, hmmax⟩ := I.exists_max_image (fun x => g x) ⟨p, hp⟩
      have hmB : m ∈ B := Finset.mem_filter.mpr ⟨hmI, g, det2Lin_ne_zero (by
        intro h; have := congrArg (· 0) h; norm_num at this), fun w hw => hmmax w hw⟩
      rw [hBe] at hmB; exact Finset.notMem_empty m hmB
    · have h2 : u < f b := hfu_gt b (subset_convexHull ℝ _ hb)
      have hfp0 : f p = 0 := congrArg (· p) hz
      have hfb0 : f b = 0 := congrArg (· b) hz
      linarith
  have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqI, -f.toLinearMap, neg_ne_zero.mpr hf_ne,
    fun w hw => by simp; exact hqmin w hw⟩
  have h2 : u < f q := hfu_gt q (subset_convexHull ℝ _ hqB)
  linarith [hqmin p hp]

private lemma centroid_inStrictInterior {X : Finset Pt} (hnc : ¬ Collinear ℝ (X : Set Pt)) :
    InStrictInterior X ((X.card : ℝ)⁻¹ • ∑ w ∈ X, w) := by
  have hne : X.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
    exact hnc (by simpa using collinear_empty ℝ Pt)
  have hpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  set z := (X.card : ℝ)⁻¹ • ∑ w ∈ X, w
  have hz_mem : z ∈ convexHull ℝ (X : Set Pt) := by
    have hcm := X.centerMass_mem_convexHull (w := fun _ => (1 : ℝ)) (z := id)
      (fun _ _ => zero_le_one) (by simp [hpos]) (fun i hi => hi)
    simpa [Finset.centerMass, z] using hcm
  refine ⟨hz_mem, fun f hf => ?_⟩
  by_contra h; push Not at h
  have hsum : ∑ w ∈ X, (f w - f z) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hfz : f z = (X.card : ℝ)⁻¹ * ∑ w ∈ X, f w := by
      simp [z, map_smul, map_sum, smul_eq_mul]
    rw [hfz]; field_simp [hpos.ne']; ring
  have hall : ∀ w ∈ X, f w = f z := fun w hw => by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu => sub_nonneg.mpr (h u hu))).mp
      hsum w hw
    linarith
  exact hnc (collinear_of_lin_eq hf hall)

private lemma card_ge_three_of_inStrictInterior {X : Finset Pt} {p : Pt}
    (hp : InStrictInterior X p) : ¬ Collinear ℝ (X : Set Pt) ∧ 3 ≤ X.card := by
  have hnc : ¬ Collinear ℝ (X : Set Pt) := by
    intro hcol
    rcases X.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have := hp.1; simp at this
    · rw [collinear_iff_of_mem ha] at hcol
      obtain ⟨v, hv⟩ := hcol
      by_cases hv0 : v = 0
      · subst hv0
        have heqa : ∀ w ∈ X, w = a := fun w hw => by obtain ⟨t, ht⟩ := hv w hw; simpa using ht
        have hpa : p = a := convexHull_min (s := (X : Set Pt)) (t := {a})
          (fun w hw => heqa w hw) (convex_singleton a) hp.1
        obtain ⟨w, hw, hlt⟩ := hp.2 (det2Lin (mkPt 0 0) (mkPt 1 0)) (det2Lin_ne_zero (by
          intro h; have := congrArg (· 0) h; norm_num at this))
        rw [heqa w hw, hpa] at hlt; exact lt_irrefl _ hlt
      · let f : Pt →ₗ[ℝ] ℝ := det2Lin a (a + v)
        have hfne : f ≠ 0 := det2Lin_ne_zero (fun h => hv0 (by
          have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
          exact pt_ext (by simp at h0 ⊢; linarith) (by simp at h1 ⊢; linarith)))
        have hconst : ∀ w ∈ X, f w = f a := fun w hw => by
          obtain ⟨t, ht⟩ := hv w hw
          have := det2_eq_zero_of_collinear (a := a) (b := a + v) (c := w) (by
            rw [collinear_iff_of_mem (by simp : a ∈ ({a, a + v, w} : Set Pt))]
            refine ⟨v, fun x hx => ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp [add_comm]⟩
            · exact ⟨t, ht⟩)
          rw [det2_eq_det2Lin] at this; linarith
        have hfp : f p = f a :=
          le_antisymm
            (lin_le_of_mem_convexHull (fun w hw => (hconst w hw).le) hp.1)
            (lin_nonneg_of_mem_convexHull (fun w hw => (hconst w hw).ge) hp.1)
        obtain ⟨w, hw, hlt⟩ := hp.2 f hfne
        rw [hconst w hw, hfp] at hlt; exact lt_irrefl _ hlt
  refine ⟨hnc, ?_⟩
  by_contra h; push Not at h
  have hcol : Collinear ℝ (X : Set Pt) := by
    have h3 : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 := by omega
    rcases h3 with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]; simpa using collinear_empty ℝ Pt
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simpa using collinear_singleton ℝ a
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2; simpa using collinear_pair ℝ a b
  exact hnc hcol

-- ============================================================
-- Section 2: Erdős–Szekeres cup–cap theorem (with collinearity)
-- ============================================================

private def IsCup (L : List Pt) : Prop :=
  L.Pairwise (fun a b => a 0 < b 0) ∧
  ∀ i : ℕ, (hi : i + 2 < L.length) → 0 ≤ det2 L[i] L[i + 1] L[i + 2]

private def IsCap (L : List Pt) : Prop :=
  L.Pairwise (fun a b => a 0 < b 0) ∧
  ∀ i : ℕ, (hi : i + 2 < L.length) → det2 L[i] L[i + 1] L[i + 2] ≤ 0

private noncomputable def slope (a b : Pt) : ℝ := (b 1 - a 1) / (b 0 - a 0)

private lemma det2_nonneg_iff_slope_le {a b c : Pt} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    0 ≤ det2 a b c ↔ slope a b ≤ slope b c := by
  have h1 : 0 < b 0 - a 0 := by linarith
  have h2 : 0 < c 0 - b 0 := by linarith
  unfold det2 slope
  rw [div_le_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

private lemma slope_avg_bounds {a b c : Pt} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (s : ℝ) (h1 : slope a b ≤ s) (h2 : slope b c ≤ s) : slope a c ≤ s := by
  have h1' : 0 < b 0 - a 0 := by linarith
  have h2' : 0 < c 0 - b 0 := by linarith
  have h3' : 0 < c 0 - a 0 := by linarith
  unfold slope at h1 h2 ⊢
  rw [div_le_iff₀ h1'] at h1
  rw [div_le_iff₀ h2'] at h2
  rw [div_le_iff₀ h3']
  linarith

private lemma slope_avg_lower {a b c : Pt} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (s : ℝ) (h1 : s ≤ slope a b) (h2 : s ≤ slope b c) : s ≤ slope a c := by
  have h1' : 0 < b 0 - a 0 := by linarith
  have h2' : 0 < c 0 - b 0 := by linarith
  have h3' : 0 < c 0 - a 0 := by linarith
  unfold slope at h1 h2 ⊢
  rw [le_div_iff₀ h1'] at h1
  rw [le_div_iff₀ h2'] at h2
  rw [le_div_iff₀ h3']
  linarith

private lemma cup_det2_nonneg {L : List Pt} (h : IsCup L) :
    ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < L.length),
      0 ≤ det2 (L[i]'(by omega)) (L[j]'(by omega)) (L[k]'hk) := by
  have hlt : ∀ (a b : ℕ) (hab : a < b) (hb : b < L.length), (L[a]'(by omega)) 0 < (L[b]'hb) 0 :=
    fun a b hab hb => List.pairwise_iff_getElem.mp h.1 a b (by omega) hb hab
  have hslope_adj : ∀ (d i j : ℕ) (hij : i + d = j) (hj : j + 1 < L.length),
      slope (L[i]'(by omega)) (L[i + 1]'(by omega)) ≤ slope (L[j]'(by omega)) (L[j + 1]'hj) := by
    intro d
    induction d with
    | zero => intro i j hij _; subst hij; exact le_rfl
    | succ d ih =>
      intro i j hij hj
      have h1 := ih i (j - 1) (by omega) (by omega)
      have h2 := h.2 (j - 1) (by omega)
      have e1 : j - 1 + 1 = j := by omega
      have e2 : j - 1 + 2 = j + 1 := by omega
      simp only [e1, e2] at h2
      have h3 := (det2_nonneg_iff_slope_le (hlt (j - 1) j (by omega) (by omega))
        (hlt j (j + 1) (by omega) hj)).mp h2
      exact le_trans h1 (by simpa [e1] using h3)
  have hupper : ∀ (d i j : ℕ) (hij : i + d + 1 = j) (hj : j < L.length),
      slope (L[i]'(by omega)) (L[j]'hj) ≤ slope (L[j - 1]'(by omega)) (L[j]'hj) := by
    intro d
    induction d with
    | zero =>
      intro i j hij hj
      have : i = j - 1 := by omega
      subst this; exact le_rfl
    | succ d ih =>
      intro i j hij hj
      have h1 := ih (i + 1) j (by omega) hj
      have h2 := hslope_adj (j - 1 - i) i (j - 1) (by omega) (by omega)
      have e : j - 1 + 1 = j := by omega
      have h12 : slope (L[i]'(by omega)) (L[i + 1]'(by omega)) ≤ slope (L[j - 1]'(by omega)) (L[j]'hj) := by
        simpa [e] using h2
      exact slope_avg_bounds (hlt i (i + 1) (by omega) (by omega))
        (hlt (i + 1) j (by omega) hj) _ h12 h1
  have hlower : ∀ (d i j : ℕ) (hij : i + d + 1 = j) (hj : j < L.length),
      slope (L[i]'(by omega)) (L[i + 1]'(by omega)) ≤ slope (L[i]'(by omega)) (L[j]'hj) := by
    intro d
    induction d with
    | zero =>
      intro i j hij hj
      have : j = i + 1 := by omega
      subst this; exact le_rfl
    | succ d ih =>
      intro i j hij hj
      have h1 := ih i (j - 1) (by omega) (by omega)
      have h2 := hslope_adj (j - 1 - i) i (j - 1) (by omega) (by omega)
      have e : j - 1 + 1 = j := by omega
      have h2' : slope (L[i]'(by omega)) (L[i + 1]'(by omega)) ≤ slope (L[j - 1]'(by omega)) (L[j]'hj) := by
        simpa [e] using h2
      exact slope_avg_lower (hlt i (j - 1) (by omega) (by omega))
        (hlt (j - 1) j (by omega) hj) _ h1 h2'
  intro i j k hij hjk hk
  rw [det2_nonneg_iff_slope_le (hlt i j hij (by omega)) (hlt j k hjk hk)]
  have hu := hupper (j - i - 1) i j (by omega) (by omega)
  have hadj := hslope_adj 1 (j - 1) j (by omega) (by omega)
  have e : j - 1 + 1 = j := by omega
  have hadj' : slope (L[j - 1]'(by omega)) (L[j]'(by omega)) ≤ slope (L[j]'(by omega)) (L[j + 1]'(by omega)) := by
    simpa [e] using hadj
  have hl := hlower (k - j - 1) j k (by omega) hk
  exact le_trans hu (le_trans hadj' hl)

private lemma cup_append_single {L : List Pt} {p : Pt} (hL : IsCup L)
    (hx : ∀ q ∈ L, q 0 < p 0)
    (hlast : ∀ h2 : 2 ≤ L.length, 0 ≤ det2 L[L.length - 2] L[L.length - 1] p) :
    IsCup (L ++ [p]) := by
  refine ⟨List.pairwise_append.mpr ⟨hL.1, List.pairwise_singleton _ _, fun a ha b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hx a ha⟩, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hi2 : i + 2 < L.length
  · simpa [List.getElem_append_left (by omega : i < L.length),
      List.getElem_append_left (by omega : i + 1 < L.length),
      List.getElem_append_left hi2] using hL.2 i hi2
  · have heq : i + 2 = L.length := by omega
    have hl2 : 2 ≤ L.length := by omega
    have h1 : i = L.length - 2 := by omega
    have h2 : i + 1 = L.length - 1 := by omega
    have e0 : (L ++ [p])[i]'(by simp; omega) = L[L.length - 2]'(by omega) := by
      rw [List.getElem_append_left (by omega)]; congr 1
    have e1 : (L ++ [p])[i + 1]'(by simp; omega) = L[L.length - 1]'(by omega) := by
      rw [List.getElem_append_left (by omega)]; congr 1
    have e2 : (L ++ [p])[i + 2]'(by simp; omega) = p := by
      rw [List.getElem_append_right (by omega)]; simp [heq]
    rw [e0, e1, e2]; exact hlast hl2

private lemma cap_cons_single {L : List Pt} {p : Pt} (hL : IsCap L)
    (hx : ∀ q ∈ L, p 0 < q 0)
    (hfirst : ∀ h2 : 2 ≤ L.length, det2 p L[0] L[1] ≤ 0) :
    IsCap (p :: L) := by
  refine ⟨List.pairwise_cons.mpr ⟨hx, hL.1⟩, fun i hi => ?_⟩
  cases i with
  | zero =>
    simp only [List.length_cons] at hi
    simpa using hfirst (by omega)
  | succ k =>
    simp only [List.length_cons] at hi
    simpa using hL.2 k (by omega)

private lemma reflPt_det2 (a b c : Pt) :
    det2 (mkPt (a 0) (-a 1)) (mkPt (b 0) (-b 1)) (mkPt (c 0) (-c 1)) = -det2 a b c := by
  unfold det2; simp; ring

private lemma cup_convexPos {L : List Pt} (hL : IsCup L) : ConvexPos L.toFinset := by
  have hdet := cup_det2_nonneg hL
  intro v hv
  rw [List.mem_toFinset] at hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  by_cases hlen : L.length ≤ 1
  · refine ⟨det2Lin (mkPt 0 0) (mkPt 1 0), det2Lin_ne_zero (by
      intro h; have := congrArg (· 0) h; norm_num at this), fun w hw => ?_⟩
    rw [List.mem_toFinset] at hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have : j = i := by omega
    subst this; exact le_rfl
  · by_cases hi_last : i + 1 < L.length
    · let a := L[i]; let b := L[i + 1]
      have hab : a ≠ b := fun h => by
        have hx := List.pairwise_iff_getElem.mp hL.1 i (i + 1) hi hi_last (by omega)
        rw [show L[i] = L[i + 1] from h] at hx; exact lt_irrefl _ hx
      refine ⟨-det2Lin a b, neg_ne_zero.mpr (det2Lin_ne_zero hab), fun w hw => ?_⟩
      rw [List.mem_toFinset] at hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hge : 0 ≤ det2 a b L[j] := by
        rcases lt_trichotomy j i with hji | rfl | hij
        · rw [det2_cyc]; exact hdet j i (i + 1) hji (by omega) hi_last
        · rw [det2_self13]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hjeq | hjgt
          · subst hjeq; rw [det2_self23]
          · exact hdet i (i + 1) j (by omega) hjgt hj
      simp only [LinearMap.neg_apply]
      rw [det2_eq_det2Lin] at hge; linarith
    · have hi1 : 0 < i := by omega
      let a := L[i - 1]; let b := L[i]
      have hab : a ≠ b := fun h => by
        have hx := List.pairwise_iff_getElem.mp hL.1 (i - 1) i (by omega) hi (by omega)
        rw [show L[i - 1] = L[i] from h] at hx; exact lt_irrefl _ hx
      refine ⟨-det2Lin a b, neg_ne_zero.mpr (det2Lin_ne_zero hab), fun w hw => ?_⟩
      rw [List.mem_toFinset] at hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hge : 0 ≤ det2 a b L[j] := by
        rcases lt_or_ge j (i - 1) with hji | hge1
        · rw [det2_cyc]; exact hdet j (i - 1) i hji (by omega) hi
        · rcases eq_or_lt_of_le hge1 with hjeq | hjgt
          · subst hjeq; rw [det2_self13]
          · have : j = i := by omega
            subst this; rw [det2_self23]
      simp only [LinearMap.neg_apply]
      have hb_eq : det2Lin a b b = det2Lin a b a := by
        have := det2_eq_det2Lin a b b; rw [det2_self23] at this; linarith
      rw [det2_eq_det2Lin] at hge; linarith

private lemma cup_of_refl_cap {L : List Pt} (h : IsCap L) :
    IsCup (L.map (fun p => mkPt (p 0) (-p 1))) := by
  refine ⟨List.pairwise_map.mpr h.1, fun i hi => ?_⟩
  simp only [List.length_map] at hi
  simp only [List.getElem_map, reflPt_det2]
  linarith [h.2 i hi]

private lemma cap_convexPos {L : List Pt} (hL : IsCap L) : ConvexPos L.toFinset := by
  have hcup := cup_convexPos (cup_of_refl_cap hL)
  let rLin : Pt →ₗ[ℝ] Pt := {
    toFun p := mkPt (p 0) (-p 1)
    map_add' p q := pt_ext (by simp) (by simp; ring)
    map_smul' c p := pt_ext (by simp) (by simp)
  }
  intro v hv
  have hrv : rLin v ∈ (L.map (fun p => mkPt (p 0) (-p 1))).toFinset := by
    rw [List.mem_toFinset] at hv ⊢
    exact List.mem_map_of_mem hv
  obtain ⟨f, hf, hle⟩ := hcup (rLin v) hrv
  refine ⟨f.comp rLin, ?_, fun w hw => ?_⟩
  · intro hz; apply hf; ext p
    have hp : rLin (rLin p) = p := pt_ext (by simp [rLin]) (by simp [rLin])
    have := congrArg (· (rLin p)) hz
    simpa [hp] using this
  · apply hle (rLin w)
    rw [List.mem_toFinset] at hw ⊢
    exact List.mem_map_of_mem hw

private lemma sublist_append_of_x_lt {L A B : List Pt}
    (hL : L.Pairwise (fun a b => a 0 < b 0)) (hA : A.Sublist L) (hB : B.Sublist L)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0) : (A ++ B).Sublist L := by
  induction L generalizing A B with
  | nil =>
    cases hA; cases hB; simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp hL
    cases hA with
    | cons _ hA' =>
      cases hB with
      | cons _ hB' =>
        exact List.Sublist.cons x (ih hxs hA' hB' hAB)
      | cons_cons _ hB' =>
        cases A with
        | nil => exact List.Sublist.cons_cons x hB'
        | cons a as =>
          exfalso
          have ha : a ∈ xs := hA'.subset (by simp)
          have h1 : x 0 < a 0 := hx a ha
          have h2 : a 0 < x 0 := hAB a (by simp) x (by simp)
          linarith
    | cons_cons _ hA' =>
      cases hB with
      | cons _ hB' =>
        exact List.Sublist.cons_cons x (ih hxs hA' hB' (fun a ha b hb => hAB a (by simp [ha]) b hb))
      | cons_cons _ hB' =>
        exfalso
        exact lt_irrefl (x 0) (hAB x (by simp) x (by simp))

/-- Classical Erdős–Szekeres cup–cap theorem for weak convexity (handles collinear points!). -/
private lemma erdos_szekeres_cup_cap :
    ∀ r s : ℕ, 2 ≤ r → 2 ≤ s → ∀ L : List Pt,
      L.Pairwise (fun a b => a 0 < b 0) →
      Nat.choose (r + s - 4) (r - 2) + 1 ≤ L.length →
      (∃ C : List Pt, C.Sublist L ∧ C.length = r ∧ IsCup C) ∨
      (∃ C : List Pt, C.Sublist L ∧ C.length = s ∧ IsCap C) := by
  intro r s
  induction hsum : r + s using Nat.strong_induction_on generalizing r s with
  | h m ih =>
    intro hr hs L hpw hlen
    by_cases hr2 : r = 2
    · subst hr2
      left
      have hlen2 : 2 ≤ L.length := by
        rw [Nat.choose_zero_right] at hlen; omega
      refine ⟨[L[0], L[1]], ?_, by simp, ?_, fun i hi => by simp at hi⟩
      · have hL : L = L[0] :: L[1] :: L.drop 2 := by
          cases L with
          | nil => simp at hlen2
          | cons a t =>
            cases t with
            | nil => simp at hlen2
            | cons b u => simp
        conv_rhs => rw [hL]
        exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
      · exact List.pairwise_cons.mpr ⟨fun b hb => by
          simp at hb; subst hb
          exact List.pairwise_iff_getElem.mp hpw 0 1 (by omega) (by omega) (by omega),
          List.pairwise_singleton _ _⟩
    · by_cases hs2 : s = 2
      · subst hs2
        right
        have hlen2 : 2 ≤ L.length := by
          have : Nat.choose (m - 4) (r - 2) = 1 := by
            rw [show m - 4 = r - 2 by omega, Nat.choose_self]
          rw [this] at hlen; omega
        refine ⟨[L[0], L[1]], ?_, by simp, ?_, fun i hi => by simp at hi⟩
        · have hL : L = L[0] :: L[1] :: L.drop 2 := by
            cases L with
            | nil => simp at hlen2
            | cons a t =>
              cases t with
              | nil => simp at hlen2
              | cons b u => simp
          conv_rhs => rw [hL]
          exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
        · exact List.pairwise_cons.mpr ⟨fun b hb => by
            simp at hb; subst hb
            exact List.pairwise_iff_getElem.mp hpw 0 1 (by omega) (by omega) (by omega),
            List.pairwise_singleton _ _⟩
      · have hr3 : 3 ≤ r := by omega
        have hs3 : 3 ≤ s := by omega
        have hpascal : Nat.choose (r + s - 4) (r - 2) =
            Nat.choose (r - 1 + s - 4) (r - 1 - 2) + Nat.choose (r + (s - 1) - 4) (r - 2) := by
          have e1 : r + s - 4 = (r + s - 5) + 1 := by omega
          have e2 : r - 2 = (r - 3) + 1 := by omega
          have e3 : r - 1 + s - 4 = r + s - 5 := by omega
          have e4 : r - 1 - 2 = r - 3 := by omega
          have e5 : r + (s - 1) - 4 = r + s - 5 := by omega
          rw [e1, e2, e3, e4, e5, Nat.choose_succ_succ]
        let isCupEnd (p : Pt) : Prop :=
          ∃ C : List Pt, C.Sublist L ∧ C.length = r - 1 ∧ IsCup C ∧ C.getLast? = some p
        by_contra hno
        push Not at hno
        classical
        let E := L.filter (fun p => decide (isCupEnd p))
        let R := L.filter (fun p => !decide (isCupEnd p))
        have hpart : E.length + R.length = L.length := by
          have : ∀ (q : Pt → Bool) (ys : List Pt),
              (ys.filter q).length + (ys.filter (fun p => !q p)).length = ys.length := by
            intro q ys; induction ys with
            | nil => simp
            | cons a t iht =>
              cases hq : q a <;> simp only [List.filter_cons, hq, Bool.not_false, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> (have := iht; omega)
          exact this (fun p => decide (isCupEnd p)) L
        have hR_le : R.length ≤ Nat.choose (r - 1 + s - 4) (r - 1 - 2) := by
          by_contra hgt; push Not at hgt
          have hRpw : R.Pairwise (fun a b => a 0 < b 0) := hpw.filter _
          rcases ih (r - 1 + s) (by omega) (r - 1) s rfl (by omega) hs R hRpw (by
            rw [← hsum] at hlen; omega) with
            ⟨C, hCR, hClen, hCcup⟩ | ⟨C, hCR, hCcap_len, hCcap⟩
          · have hCne : C ≠ [] := by intro h; simp [h] at hClen; omega
            have hlast : C.getLast hCne ∈ R := hCR.subset (List.getLast_mem hCne)
            have hnot : ¬ isCupEnd (C.getLast hCne) := by
              have h2 := (List.mem_filter.mp hlast).2
              simpa using h2
            exact hnot ⟨C, hCR.trans List.filter_sublist, hClen, hCcup,
              List.getLast?_eq_some_getLast hCne⟩
          · exact hno.2 C (hCR.trans List.filter_sublist) hCcap_len hCcap
        have hE_gt : Nat.choose (r + (s - 1) - 4) (r - 2) + 1 ≤ E.length := by
          rw [← hsum] at hlen; omega
        have hEpw : E.Pairwise (fun a b => a 0 < b 0) := hpw.filter _
        rcases ih (r + (s - 1)) (by omega) r (s - 1) rfl hr (by omega) E hEpw hE_gt with
          ⟨C, hCE, hClen, hCcup⟩ | ⟨C, hCE, hCcap_len, hCcap⟩
        · exact hno.1 C (hCE.trans List.filter_sublist) hClen hCcup
        · have hCL : C.Sublist L := hCE.trans List.filter_sublist
          set p := C[0]'(by omega)
          set q := C[1]'(by omega)
          have hpE : p ∈ E := hCE.subset (List.getElem_mem _)
          obtain ⟨D, hDL, hDlen, hDcup, hDlast⟩ := of_decide_eq_true (List.mem_filter.mp hpE).2
          set d := D[D.length - 2]'(by omega)
          have hDp : D[D.length - 1]'(by omega) = p := by
            rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hDlen; omega)] at hDlast
            have := Option.some.inj hDlast
            rwa [List.getLast_eq_getElem] at this
          have hD_le : ∀ a ∈ D, a 0 ≤ p 0 := by
            intro a ha
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
            rcases eq_or_lt_of_le (show i ≤ D.length - 1 by omega) with rfl | hlt
            · rw [hDp]
            · rw [← hDp]
              exact (List.pairwise_iff_getElem.mp hDcup.1 i (D.length - 1) hi (by omega) hlt).le
          have hxpq : p 0 < q 0 :=
            List.pairwise_iff_getElem.mp hCcap.1 0 1 (by omega) (by omega) (by omega)
          by_cases hturn : 0 ≤ det2 d p q
          · have hqL : [q].Sublist L := List.singleton_sublist.mpr (hCL.subset (List.getElem_mem _))
            have hSub : (D ++ [q]).Sublist L := sublist_append_of_x_lt hpw hDL hqL
              (fun a ha b hb => by simp at hb; subst hb; linarith [hD_le a ha])
            have hD' : IsCup (D ++ [q]) := cup_append_single hDcup
              (fun a ha => by linarith [hD_le a ha])
              (fun _ => by simpa [hDp] using hturn)
            exact hno.1 (D ++ [q]) hSub (by simp [hDlen]; omega) hD'
          · push Not at hturn
            have hxdp : d 0 < p 0 := by
              rw [← hDp]
              exact List.pairwise_iff_getElem.mp hDcup.1 (D.length - 2) (D.length - 1)
                (by omega) (by omega) (by omega)
            have hC_ge : ∀ c ∈ C, p 0 ≤ c 0 := by
              intro c hc
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hlt
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hCcap.1 0 i (by omega) hi hlt).le
            have hdL : [d].Sublist L := List.singleton_sublist.mpr (hDL.subset (List.getElem_mem _))
            have hSub : (d :: C).Sublist L := by
              simpa using sublist_append_of_x_lt hpw hdL hCL
                (fun a ha b hb => by simp at ha; subst ha; linarith [hC_ge b hb])
            have hC' : IsCap (d :: C) := cap_cons_single hCcap
              (fun c hc => by linarith [hC_ge c hc])
              (fun _ => hturn.le)
            exact hno.2 (d :: C) hSub (by simp [hCcap_len]; omega) hC'

private lemma exists_rot_distinct_x (S : Finset Pt) :
    ∃ e : Pt ≃ₗ[ℝ] Pt, Set.InjOn (fun p => (e p) 0) (S : Set Pt) := by
  let bad : Finset ℝ := (S.product S).biUnion fun pq =>
    if pq.1 1 = pq.2 1 then ∅ else {-(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)}
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let e : Pt ≃ₗ[ℝ] Pt := {
    toFun p := mkPt (p 0 + t * p 1) (p 1)
    invFun p := mkPt (p 0 - t * p 1) (p 1)
    left_inv p := pt_ext (by simp) (by simp)
    right_inv p := pt_ext (by simp) (by simp)
    map_add' p q := pt_ext (by simp; ring) (by simp)
    map_smul' c p := pt_ext (by simp; ring) (by simp)
  }
  refine ⟨e, fun a ha b hb heq => ?_⟩
  simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero] at heq
  by_cases h1 : a 1 = b 1
  · exact pt_ext (by rw [h1] at heq; linarith) h1
  · exfalso; apply ht
    refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    simp only [h1, ite_false, Finset.mem_singleton]
    field_simp [sub_ne_zero.mpr h1]; linarith

private lemma exists_sorted_list_of_total_trans (S : Finset Pt) (lt : Pt → Pt → Prop)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, lt a b → lt b c → lt a c)
    (htotal : ∀ a ∈ S, ∀ b ∈ S, lt a b ∨ a = b ∨ lt b a) :
    ∃ ls : List Pt, ls.Nodup ∧ (∀ p, p ∈ ls ↔ p ∈ S) ∧ ls.Pairwise lt := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
    · have hex_min : ∀ T : Finset Pt, T.Nonempty → (∀ a ∈ T, a ∈ S) →
          ∃ m ∈ T, ∀ y ∈ T, y ≠ m → lt m y := by
        intro T hTne hTS
        induction hTc : T.card using Nat.strong_induction_on generalizing T with
        | h k ihT =>
          obtain ⟨x, hx⟩ := hTne
          rcases (T.erase x).eq_empty_or_nonempty with he | herne
          · refine ⟨x, hx, fun y hy hne' => ?_⟩
            have : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hne', hy⟩
            rw [he] at this; exact absurd this (Finset.notMem_empty _)
          · obtain ⟨m, hm, hmin⟩ := ihT (T.erase x).card (by rw [← hTc]; exact Finset.card_erase_lt_of_mem hx)
              (T.erase x) herne (fun a ha => hTS a (Finset.mem_of_mem_erase ha)) rfl
            have hmT : m ∈ T := Finset.mem_of_mem_erase hm
            rcases htotal x (hTS x hx) m (hTS m hmT) with hxm | rfl | hmx
            · refine ⟨x, hx, fun y hy hyx => ?_⟩
              by_cases hym : y = m
              · subst hym; exact hxm
              · exact htrans x (hTS x hx) m (hTS m hmT) y (hTS y hy) hxm
                  (hmin y (Finset.mem_erase.mpr ⟨hyx, hy⟩) hym)
            · exact absurd rfl (Finset.mem_erase.mp hm).1
            · refine ⟨m, hmT, fun y hy hym => ?_⟩
              by_cases hyx : y = x
              · subst hyx; exact hmx
              · exact hmin y (Finset.mem_erase.mpr ⟨hyx, hy⟩) hym
      obtain ⟨m, hm, hmin⟩ := hex_min S hne (fun _ h => h)
      obtain ⟨ls, hnd, hmem, hpw⟩ := ih (S.erase m).card
        (by rw [← hcard]; exact Finset.card_erase_lt_of_mem hm) (S.erase m)
        (fun a ha b hb c hc => htrans a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
          c (Finset.mem_of_mem_erase hc))
        (fun a ha b hb => htotal a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) rfl
      refine ⟨m :: ls, List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp ((hmem m).mp h)).1 rfl, hnd⟩,
        fun p => by
          simp only [List.mem_cons, hmem, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hp⟩) <;> assumption
          · intro hp; by_cases hpm : p = m <;> [exact Or.inl hpm; exact Or.inr ⟨hpm, hp⟩],
        List.pairwise_cons.mpr ⟨fun y hy => by
          have := Finset.mem_erase.mp ((hmem y).mp hy)
          exact hmin y this.2 this.1, hpw⟩⟩

private lemma exists_convexPos_subset (m : ℕ) (hm : 2 ≤ m) :
    ∃ N : ℕ, ∀ S : Finset Pt, N ≤ S.card → ∃ A ⊆ S, A.card = m ∧ ConvexPos A := by
  refine ⟨Nat.choose (m + m - 4) (m - 2) + 1, fun S hS => ?_⟩
  obtain ⟨e, hinj⟩ := exists_rot_distinct_x S
  let T : Finset Pt := S.image e
  have hTcard : T.card = S.card := Finset.card_image_of_injective S e.injective
  have hTinj : Set.InjOn (fun p : Pt => p 0) (T : Set Pt) := by
    intro a ha b hb hab
    obtain ⟨sa, hsa, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨sb, hsb, rfl⟩ := Finset.mem_image.mp hb
    rw [hinj hsa hsb hab]
  obtain ⟨L, hLnodup, hLmem, hLpw⟩ := exists_sorted_list_of_total_trans T (fun a b => a 0 < b 0)
    (fun _ _ _ _ _ _ h1 h2 => lt_trans h1 h2)
    (fun a ha b hb => by
      rcases lt_trichotomy (a 0) (b 0) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hTinj ha hb h))
      · exact Or.inr (Or.inr h))
  have hLlen : L.length = T.card := by
    rw [← List.toFinset_card_of_nodup hLnodup]
    congr 1; ext p; simp [hLmem]
  rcases erdos_szekeres_cup_cap m m hm hm L hLpw (by omega) with
    ⟨C, hCL, hClen, hCcup⟩ | ⟨C, hCL, hClen, hCcap⟩
  · have hCnodup : C.Nodup := hLnodup.sublist hCL
    let A := C.toFinset.image e.symm
    refine ⟨A, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyT : y ∈ T := (hLmem y).mp (hCL.subset (List.mem_toFinset.mp hy))
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hyT
      simpa using hs
    · rw [Finset.card_image_of_injective _ e.symm.injective, List.toFinset_card_of_nodup hCnodup, hClen]
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨f, hf, hle⟩ := cup_convexPos hCcup y hy
      refine ⟨f.comp e.toLinearMap, fun hz => hf (by
        ext p; have := congrArg (· (e.symm p)) hz; simpa using this), fun w hw => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      simpa using hle z hz
  · have hCnodup : C.Nodup := hLnodup.sublist hCL
    let A := C.toFinset.image e.symm
    refine ⟨A, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyT : y ∈ T := (hLmem y).mp (hCL.subset (List.mem_toFinset.mp hy))
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hyT
      simpa using hs
    · rw [Finset.card_image_of_injective _ e.symm.injective, List.toFinset_card_of_nodup hCnodup, hClen]
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨f, hf, hle⟩ := cap_convexPos hCcap y hy
      refine ⟨f.comp e.toLinearMap, fun hz => hf (by
        ext p; have := congrArg (· (e.symm p)) hz; simpa using this), fun w hw => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      simpa using hle z hz

-- ============================================================
-- Section 3: Polar CCW cyclic ordering & layer-size bound
-- ============================================================

private noncomputable def half (z p : Pt) : Bool :=
  decide (z 1 < p 1 ∨ (p 1 = z 1 ∧ z 0 < p 0))

private noncomputable def polarLt (z a b : Pt) : Prop :=
  (half z a = true ∧ half z b = false) ∨ (half z a = half z b ∧ 0 < det2 z a b)

private lemma half_true_iff {z p : Pt} :
    half z p = true ↔ 0 < p 1 - z 1 ∨ (p 1 - z 1 = 0 ∧ 0 < p 0 - z 0) := by
  unfold half; rw [decide_eq_true_iff]; constructor
  · rintro (h | ⟨h1, h0⟩) <;> [exact Or.inl (by linarith); exact Or.inr ⟨by linarith, by linarith⟩]
  · rintro (h | ⟨h1, h0⟩) <;> [exact Or.inl (by linarith); exact Or.inr ⟨by linarith, by linarith⟩]

private lemma half_false_iff {z p : Pt} (hpz : p ≠ z) :
    half z p = false ↔ p 1 - z 1 < 0 ∨ (p 1 - z 1 = 0 ∧ p 0 - z 0 < 0) := by
  unfold half; rw [decide_eq_false_iff_not]; constructor
  · intro h; push Not at h
    rcases lt_or_eq_of_le h.1 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by
        have := lt_of_le_of_ne (h.2 h1) (fun he => hpz (pt_ext he h1)); linarith⟩
  · rintro (h | ⟨h1, h0⟩)
    · push Not; exact ⟨by linarith, fun he => by linarith⟩
    · push Not; exact ⟨by linarith, fun _ => by linarith⟩

private lemma polarLt_irrefl (z a : Pt) : ¬ polarLt z a a := by
  rintro (⟨h1, h2⟩ | ⟨_, hd⟩)
  · rw [h1] at h2; cases h2
  · rw [det2_self23] at hd; exact lt_irrefl _ hd

private lemma polarLt_asymm {z a b : Pt} (h : polarLt z a b) : ¬ polarLt z b a := by
  rintro (⟨h1, h2⟩ | ⟨_, hd⟩)
  · rcases h with ⟨h1', h2'⟩ | ⟨hh, _⟩
    · rw [h1] at h2'; cases h2'
    · rw [h1, h2] at hh; cases hh
  · rcases h with ⟨h1', h2'⟩ | ⟨_, hd'⟩
    · have hh : half z b = half z a := ‹half z b = half z a›
      rw [h1', h2'] at hh; cases hh
    · rw [det2_swap23] at hd'; linarith

private lemma polar_same_half_ray {z a b : Pt} (hza : a ≠ z) (hzb : b ≠ z)
    (hh : half z a = half z b) (hd : det2 z a b = 0) :
    ∃ t : ℝ, 0 < t ∧ b - z = t • (a - z) := by
  have hcol := collinear_of_det2_eq_zero hd
  rw [collinear_iff_of_mem (by simp : z ∈ ({z, a, b} : Set Pt))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv a (by simp)
  obtain ⟨t2, ht2⟩ := hv b (by simp)
  have ht1ne : t1 ≠ 0 := fun h => by subst h; simp at ht1; exact hza ht1
  have ht2ne : t2 ≠ 0 := fun h => by subst h; simp at ht2; exact hzb ht2
  have haz : a - z = t1 • v := by rw [ht1]; simp
  have hbz : b - z = t2 • v := by rw [ht2]; simp
  have hratio : b - z = (t2 / t1) • (a - z) := by
    rw [haz, hbz, smul_smul, div_mul_cancel₀ _ ht1ne]
  refine ⟨t2 / t1, ?_, hratio⟩
  by_contra hnp; push Not at hnp
  have hneg : t2 / t1 < 0 := lt_of_le_of_ne hnp (div_ne_zero ht2ne ht1ne)
  have hy : b 1 - z 1 = (t2 / t1) * (a 1 - z 1) := by
    have := congrArg (· 1) hratio; simp at this; linarith
  have hx : b 0 - z 0 = (t2 / t1) * (a 0 - z 0) := by
    have := congrArg (· 0) hratio; simp at this; linarith
  cases ha : half z a
  · have hb : half z b = false := hh.symm.trans ha
    rw [half_false_iff hza] at ha; rw [half_false_iff hzb] at hb
    rcases ha with h1 | ⟨h1, h0⟩ <;> rcases hb with h2 | ⟨h2, h0'⟩ <;> nlinarith
  · have hb : half z b = true := hh.symm.trans ha
    rw [half_true_iff] at ha; rw [half_true_iff] at hb
    rcases ha with h1 | ⟨h1, h0⟩ <;> rcases hb with h2 | ⟨h2, h0'⟩ <;> nlinarith

private lemma polar_same_half_trichotomy {X : Finset Pt} {z a b : Pt}
    (hz : InStrictInterior X z) (haX : a ∈ X) (hbX : b ∈ X)
    (ha : OnBoundary X a) (hb : OnBoundary X b)
    (hh : half z a = half z b) :
    0 < det2 z a b ∨ a = b ∨ 0 < det2 z b a := by
  rcases lt_trichotomy 0 (det2 z a b) with h1 | h2 | h3
  · exact Or.inl h1
  · right; left
    have hza : a ≠ z := fun h => by subst h; exact not_onBoundary_of_inStrictInterior hz ha
    have hzb : b ≠ z := fun h => by subst h; exact not_onBoundary_of_inStrictInterior hz hb
    obtain ⟨t, ht, heq⟩ := polar_same_half_ray hza hzb hh h2.symm
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · exfalso
      have hmem : b ∈ openSegment ℝ z a := ⟨1 - t, t, by linarith, ht, by ring, by
        apply pt_ext
        · have := congrArg (· 0) heq; simp at this ⊢; linarith
        · have := congrArg (· 1) heq; simp at this ⊢; linarith⟩
      exact not_onBoundary_of_inStrictInterior
        (inStrictInterior_of_mem_openSegment_left hz (subset_convexHull ℝ _ haX) hmem) hb
    · apply pt_ext
      · have := congrArg (· 0) heq; simp at this; linarith
      · have := congrArg (· 1) heq; simp at this; linarith
    · exfalso
      have hmem : a ∈ openSegment ℝ z b := ⟨1 - t⁻¹, t⁻¹,
        by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hgt, inv_pos.mpr ht, by ring, by
        apply pt_ext
        · have := congrArg (· 0) heq; simp at this ⊢; field_simp [ht.ne']; linarith
        · have := congrArg (· 1) heq; simp at this ⊢; field_simp [ht.ne']; linarith⟩
      exact not_onBoundary_of_inStrictInterior
        (inStrictInterior_of_mem_openSegment_left hz (subset_convexHull ℝ _ hbX) hmem) ha
  · right; right; rw [det2_swap23]; linarith

private lemma polar_same_half_trans {z a b c : Pt} (ha : a ≠ z) (hb : b ≠ z) (hc : c ≠ z)
    (h1 : half z a = half z b) (h2 : half z b = half z c)
    (d1 : 0 < det2 z a b) (d2 : 0 < det2 z b c) :
    0 < det2 z a c := by
  have helper_pos : ∀ (xa ya xb yb xc yc : ℝ),
      (0 < ya ∨ (ya = 0 ∧ 0 < xa)) →
      (0 < yb ∨ (yb = 0 ∧ 0 < xb)) →
      (0 < yc ∨ (yc = 0 ∧ 0 < xc)) →
      0 < xa * yb - ya * xb → 0 < xb * yc - yb * xc → 0 < xa * yc - ya * xc := by
    intro xa ya xb yb xc yc ha' hb' hc' e1 e2
    rcases ha' with ha1 | ⟨rfl, ha0⟩ <;> rcases hb' with hb1 | ⟨rfl, hb0⟩ <;>
      rcases hc' with hc1 | ⟨rfl, hc0⟩
    · nlinarith [mul_pos hc1 e1, mul_pos ha1 e2]
    · nlinarith [mul_pos hc0 hb1, mul_pos ha1 hc0]
    · nlinarith [mul_pos hb0 hc1, mul_pos ha1 hb0]
    · nlinarith [mul_pos ha1 hb0]
    · nlinarith [mul_pos ha0 hb1, mul_pos hb1 hc1]
    · nlinarith [mul_pos hb1 hc0]
    · nlinarith
    · nlinarith
  have helper_neg : ∀ (xa ya xb yb xc yc : ℝ),
      (ya < 0 ∨ (ya = 0 ∧ xa < 0)) →
      (yb < 0 ∨ (yb = 0 ∧ xb < 0)) →
      (yc < 0 ∨ (yc = 0 ∧ xc < 0)) →
      0 < xa * yb - ya * xb → 0 < xb * yc - yb * xc → 0 < xa * yc - ya * xc := by
    intro xa ya xb yb xc yc ha' hb' hc' e1 e2
    rcases ha' with ha1 | ⟨rfl, ha0⟩ <;> rcases hb' with hb1 | ⟨rfl, hb0⟩ <;>
      rcases hc' with hc1 | ⟨rfl, hc0⟩
    · nlinarith [mul_pos (neg_pos.mpr hc1) e1, mul_pos (neg_pos.mpr ha1) e2]
    · nlinarith [mul_pos_of_neg_of_neg hc0 hb1, mul_pos_of_neg_of_neg ha1 hc0]
    · nlinarith [mul_pos_of_neg_of_neg hb0 hc1, mul_pos_of_neg_of_neg ha1 hb0]
    · nlinarith [mul_pos_of_neg_of_neg ha1 hb0]
    · nlinarith [mul_pos_of_neg_of_neg ha0 hb1, mul_pos_of_neg_of_neg hb1 hc1]
    · nlinarith [mul_pos_of_neg_of_neg hb1 hc0]
    · nlinarith
    · nlinarith
  cases h : half z a
  · have hbf := h1.symm.trans h; have hcf := h2.symm.trans hbf
    exact helper_neg (a 0 - z 0) (a 1 - z 1) (b 0 - z 0) (b 1 - z 1) (c 0 - z 0) (c 1 - z 1)
      ((half_false_iff ha).mp h) ((half_false_iff hb).mp hbf) ((half_false_iff hc).mp hcf) d1 d2
  · have hbt := h1.symm.trans h; have hct := h2.symm.trans hbt
    exact helper_pos (a 0 - z 0) (a 1 - z 1) (b 0 - z 0) (b 1 - z 1) (c 0 - z 0) (c 1 - z 1)
      (half_true_iff.mp h) (half_true_iff.mp hbt) (half_true_iff.mp hct) d1 d2

private lemma polar_opp_half_det_nonpos {z x y w : Pt}
    (_hx : x ≠ z) (hy : y ≠ z) (hw : w ≠ z)
    (hhx : half z x = true) (hhy : half z y = false) (hhw : half z w = false)
    (hxy : det2 z x y ≤ 0) (hxw : 0 < det2 z x w) :
    0 < det2 z w y := by
  have hx' := half_true_iff.mp hhx
  have hy' := (half_false_iff hy).mp hhy
  have hw' := (half_false_iff hw).mp hhw
  unfold det2 at hxy hxw ⊢
  rcases hx' with hx1 | ⟨hxe, hx0⟩ <;> rcases hy' with hy1 | ⟨hye, hy0⟩ <;>
    rcases hw' with hw1 | ⟨hwe, hw0⟩
  · nlinarith [mul_pos hx1 (show 0 < (w 0 - z 0) * (y 1 - z 1) - (w 1 - z 1) * (y 0 - z 0) by
      nlinarith [mul_pos (neg_pos.mpr hy1) hxw, mul_nonneg (neg_nonneg.mpr hw1.le) (neg_nonneg.mpr hxy)])]
  · simp only [hwe] at hxw ⊢; nlinarith [mul_pos_of_neg_of_neg hw0 hy1, mul_neg_of_pos_of_neg hx1 hw0]
  · simp only [hye] at hxy ⊢; nlinarith [mul_neg_of_pos_of_neg hx1 hy0]
  · simp only [hye, hwe] at hxy hxw ⊢; nlinarith [mul_neg_of_pos_of_neg hx1 hy0]
  · simp only [hxe] at hxy hxw ⊢; nlinarith [mul_neg_of_pos_of_neg hx0 hy1, mul_neg_of_pos_of_neg hx0 hw1]
  · simp only [hxe, hwe] at hxy hxw ⊢; nlinarith [mul_neg_of_pos_of_neg hx0 hy1]
  · simp only [hxe, hye] at hxy hxw ⊢; nlinarith [mul_neg_of_pos_of_neg hx0 hw1]
  · simp only [hxe, hye, hwe] at hxy hxw ⊢; nlinarith

private lemma polar_opp_half_det_nonpos' {z x y w : Pt}
    (hx : x ≠ z) (_hy : y ≠ z) (_hw : w ≠ z)
    (hhx : half z x = false) (hhy : half z y = true) (hhw : half z w = true)
    (hxy : det2 z x y ≤ 0) (hxw : 0 < det2 z x w) :
    0 < det2 z w y := by
  have hx' := (half_false_iff hx).mp hhx
  have hy' := half_true_iff.mp hhy
  have hw' := half_true_iff.mp hhw
  unfold det2 at hxy hxw ⊢
  rcases hx' with hx1 | ⟨hxe, hx0⟩ <;> rcases hy' with hy1 | ⟨hye, hy0⟩ <;>
    rcases hw' with hw1 | ⟨hwe, hw0⟩
  · nlinarith [mul_pos (neg_pos.mpr hx1) (show 0 < (w 0 - z 0) * (y 1 - z 1) - (w 1 - z 1) * (y 0 - z 0) by
      nlinarith [mul_pos hy1 hxw, mul_nonneg hw1.le (neg_nonneg.mpr hxy)])]
  · simp only [hwe] at hxw ⊢; nlinarith [mul_pos hw0 hy1, mul_neg_of_neg_of_pos hx1 hw0]
  · simp only [hye] at hxy ⊢; nlinarith [mul_neg_of_neg_of_pos hx1 hy0]
  · simp only [hye, hwe] at hxy hxw ⊢; nlinarith [mul_neg_of_neg_of_pos hx1 hy0]
  · simp only [hxe] at hxy hxw ⊢; nlinarith [mul_neg_of_neg_of_pos hx0 hy1, mul_neg_of_neg_of_pos hx0 hw1]
  · simp only [hxe, hwe] at hxy hxw ⊢; nlinarith [mul_neg_of_neg_of_pos hx0 hy1]
  · simp only [hxe, hye] at hxy hxw ⊢; nlinarith [mul_neg_of_neg_of_pos hx0 hw1]
  · simp only [hxe, hye, hwe] at hxy hxw ⊢; nlinarith

private lemma half_not_in_between_true {z x y w : Pt}
    (_hx : x ≠ z) (_hy : y ≠ z) (hw : w ≠ z)
    (hhx : half z x = true) (hhy : half z y = true) (hhw : half z w = false)
    (hxy : 0 < det2 z x y) (hxw : 0 < det2 z x w) (hwy : 0 < det2 z w y) : False := by
  have hx' := half_true_iff.mp hhx; have hy' := half_true_iff.mp hhy; have hw' := (half_false_iff hw).mp hhw
  unfold det2 at hxy hxw hwy
  rcases hx' with hx1 | ⟨hxe, hx0⟩ <;> rcases hy' with hy1 | ⟨hye, hy0⟩ <;>
    rcases hw' with hw1 | ⟨hwe, hw0⟩
  · nlinarith [mul_pos hy1 hxw, mul_pos hx1 hwy, mul_pos (neg_pos.mpr hw1) hxy]
  · simp only [hwe] at hxw hwy; nlinarith [mul_neg_of_pos_of_neg hx1 hw0, mul_neg_of_pos_of_neg hy1 hw0]
  · simp only [hye] at hxy hwy; nlinarith [mul_pos hx1 hy0, mul_neg_of_neg_of_pos hw1 hy0]
  · simp only [hye, hwe] at hxy hxw hwy; nlinarith [mul_pos hx1 hy0, mul_neg_of_pos_of_neg hx1 hw0]
  · simp only [hxe] at hxy hxw; nlinarith [mul_neg_of_pos_of_neg hx0 hw1]
  · simp only [hxe, hwe] at hxy hxw hwy; nlinarith
  · simp only [hxe, hye] at hxy hxw hwy; nlinarith [mul_neg_of_pos_of_neg hx0 hw1]
  · simp only [hxe, hye, hwe] at hxy hxw hwy; nlinarith

private lemma half_not_in_between_false {z x y w : Pt}
    (hx : x ≠ z) (hy : y ≠ z) (_hw : w ≠ z)
    (hhx : half z x = false) (hhy : half z y = false) (hhw : half z w = true)
    (hxy : 0 < det2 z x y) (hxw : 0 < det2 z x w) (hwy : 0 < det2 z w y) : False := by
  have hx' := (half_false_iff hx).mp hhx; have hy' := (half_false_iff hy).mp hhy; have hw' := half_true_iff.mp hhw
  unfold det2 at hxy hxw hwy
  rcases hx' with hx1 | ⟨hxe, hx0⟩ <;> rcases hy' with hy1 | ⟨hye, hy0⟩ <;>
    rcases hw' with hw1 | ⟨hwe, hw0⟩
  · nlinarith [mul_pos (neg_pos.mpr hy1) hxw, mul_pos (neg_pos.mpr hx1) hwy, mul_pos hw1 hxy]
  · simp only [hwe] at hxw hwy; nlinarith [mul_neg_of_neg_of_pos hx1 hw0, mul_neg_of_neg_of_pos hy1 hw0]
  · simp only [hye] at hxy hwy; nlinarith [mul_pos_of_neg_of_neg hx1 hy0, mul_neg_of_pos_of_neg hw1 hy0]
  · simp only [hye, hwe] at hxy hxw hwy; nlinarith [mul_pos_of_neg_of_neg hx1 hy0, mul_neg_of_neg_of_pos hx1 hw0]
  · simp only [hxe] at hxy hxw; nlinarith [mul_neg_of_neg_of_pos hx0 hw1]
  · simp only [hxe, hwe] at hxy hxw hwy; nlinarith
  · simp only [hxe, hye] at hxy hxw hwy; nlinarith [mul_neg_of_neg_of_pos hx0 hw1]
  · simp only [hxe, hye, hwe] at hxy hxw hwy; nlinarith

private lemma exists_polar_sorted_list {X : Finset Pt} {z : Pt}
    (hX : ConvexPos X) (hz : InStrictInterior X z) :
    ∃ xs : List Pt, xs.Nodup ∧ xs.length = X.card ∧
      (∀ p, p ∈ xs ↔ p ∈ X) ∧
      xs.Pairwise (polarLt z) := by
  have hne : ∀ p ∈ X, p ≠ z := fun p hp h => by
    subst h; exact not_onBoundary_of_inStrictInterior hz (hX p hp)
  have htrans : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, polarLt z a b → polarLt z b c → polarLt z a c := by
    intro a ha b hb c hc h1 h2
    rcases h1 with ⟨ha1, hb1⟩ | ⟨hab, dab⟩ <;> rcases h2 with ⟨hb2, hc2⟩ | ⟨hbc, dbc⟩
    · rw [hb1] at hb2; cases hb2
    · exact Or.inl ⟨ha1, hbc.symm.trans hb1⟩
    · exact Or.inl ⟨hab.trans hb2, hc2⟩
    · exact Or.inr ⟨hab.trans hbc, polar_same_half_trans (hne a ha) (hne b hb) (hne c hc) hab hbc dab dbc⟩
  have htotal : ∀ a ∈ X, ∀ b ∈ X, polarLt z a b ∨ a = b ∨ polarLt z b a := by
    intro a ha b hb
    cases ha' : half z a <;> cases hb' : half z b
    · rcases polar_same_half_trichotomy hz ha hb (hX a ha) (hX b hb) (by rw [ha', hb']) with h | rfl | h
      · exact Or.inl (Or.inr ⟨by rw [ha', hb'], h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [ha', hb'], h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hb', ha'⟩))
    · exact Or.inl (Or.inl ⟨ha', hb'⟩)
    · rcases polar_same_half_trichotomy hz ha hb (hX a ha) (hX b hb) (by rw [ha', hb']) with h | rfl | h
      · exact Or.inl (Or.inr ⟨by rw [ha', hb'], h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [ha', hb'], h⟩))
  obtain ⟨xs, hnd, hmem, hpw⟩ := exists_sorted_list_of_total_trans X (polarLt z) htrans htotal
  refine ⟨xs, hnd, ?_, hmem, hpw⟩
  rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext p; simp [hmem]

private lemma exists_both_halves {X : Finset Pt} {z : Pt}
    (hz : InStrictInterior X z) :
    (∃ p ∈ X, half z p = true) ∧ (∃ p ∈ X, half z p = false) := by
  let fy : Pt →ₗ[ℝ] ℝ := det2Lin (mkPt 1 0) (mkPt 0 0)
  have hfy_ne : fy ≠ 0 := det2Lin_ne_zero (by
    intro h; have := congrArg (· 0) h; norm_num at this)
  have hfy_eq : ∀ p : Pt, fy p = -p 1 := fun p => by simp [fy, det2Lin]
  constructor
  · obtain ⟨p, hp, hlt⟩ := hz.2 fy hfy_ne
    rw [hfy_eq, hfy_eq] at hlt
    exact ⟨p, hp, half_true_iff.mpr (Or.inl (by linarith))⟩
  · obtain ⟨p, hp, hlt⟩ := hz.2 (-fy) (neg_ne_zero.mpr hfy_ne)
    simp [hfy_eq] at hlt
    exact ⟨p, hp, (half_false_iff (fun h => by subst h; linarith)).mpr (Or.inl (by linarith))⟩

/-- Every point `w ∈ X` between `x` and `y` in cyclic CCW order (when `x = xs[i]`,
`y = xs[(i+1) % m]`, `0 < det2 z x y`) cannot satisfy `0 < det2 z x w ∧ 0 < det2 z w y`. -/
private lemma no_det2_between_arc {X : Finset Pt} {z : Pt}
    (hX : ConvexPos X) (hz : InStrictInterior X z)
    {xs : List Pt} (hmem : ∀ p, p ∈ xs ↔ p ∈ X) (hpw : xs.Pairwise (polarLt z))
    (hlen : 3 ≤ xs.length) (i : ℕ) (hi : i < xs.length)
    (hxy_pos : 0 < det2 z xs[i] (xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))))
    {w : Pt} (hwX : w ∈ X) :
    ¬ (0 < det2 z xs[i] w ∧ 0 < det2 z w (xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega)))) := by
  rintro ⟨h1, h2⟩
  set m := xs.length
  set j := (i + 1) % m
  have hj : j < m := Nat.mod_lt _ (by omega)
  set x := xs[i]; set y := xs[j]
  have hxz : x ≠ z := fun h => by subst h; rw [det2_self12] at h1; linarith
  have hyz : y ≠ z := fun h => by subst h; rw [det2_self13] at h2; linarith
  have hwz : w ≠ z := fun h => by subst h; rw [det2_self13] at h1; linarith
  have hidx_lt : ∀ a b : ℕ, (ha : a < m) → (hb : b < m) → polarLt z xs[a] xs[b] → a < b := by
    intro a b ha hb hp
    by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact polarLt_irrefl z _ hp
    · exact polarLt_asymm (List.pairwise_iff_getElem.mp hpw b a hb ha hlt) hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmem w).mpr hwX)
  have hboth := exists_both_halves hz
  by_cases hi1 : i + 1 < m
  · have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hi1
    have hpxy : polarLt z x y := by
      simp only [y, hj_eq]; exact List.pairwise_iff_getElem.mp hpw i (i + 1) hi (by omega) (by omega)
    have hp_between : polarLt z x xs[k] ∧ polarLt z xs[k] y := by
      cases hx' : half z x <;> cases hy' : half z y <;> cases hw' : half z xs[k]
      · exact ⟨Or.inr ⟨by rw [hx', hw'], h1⟩, Or.inr ⟨by rw [hw', hy'], h2⟩⟩
      · exfalso
        rw [half_false_iff hxz] at hx'; rw [half_false_iff hyz] at hy'
        rw [half_true_iff] at hw'
        unfold det2 at hxy_pos h1 h2
        rcases hx' with hx1 | ⟨hx1, hx0⟩ <;> rcases hy' with hy1 | ⟨hy1, hy0⟩ <;>
          rcases hw' with hw1 | ⟨hw1, hw0⟩ <;> nlinarith
      · rcases hpxy with ⟨ha, _⟩ | ⟨hh, _⟩
        · rw [hx'] at ha; cases ha
        · rw [hx', hy'] at hh; cases hh
      · rcases hpxy with ⟨ha, _⟩ | ⟨hh, _⟩
        · rw [hx'] at ha; cases ha
        · rw [hx', hy'] at hh; cases hh
      · exact ⟨Or.inl ⟨hx', hw'⟩, Or.inr ⟨by rw [hw', hy'], h2⟩⟩
      · exact ⟨Or.inr ⟨by rw [hx', hw'], h1⟩, Or.inl ⟨hw', hy'⟩⟩
      · exfalso; exact half_not_in_between_true hxz hyz hwz hx' hy' hw' hxy_pos h1 h2
      · exact ⟨Or.inr ⟨by rw [hx', hw'], h1⟩, Or.inr ⟨by rw [hw', hy'], h2⟩⟩
    have hki : i < k := hidx_lt i k hi hk hp_between.1
    have hkj : k < i + 1 := hidx_lt k (i + 1) hk (by omega) (by simpa [y, hj_eq] using hp_between.2)
    omega
  · have hj_eq : j = 0 := by
      have him : i + 1 = m := by omega
      simp [j, him]
    have hxf : half z x = false := by
      obtain ⟨p, hp, hpf⟩ := hboth.2
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem p).mpr hp)
      by_contra hxt; have hxt' : half z x = true := by cases hh : half z x <;> simp_all
      have hlt : i < r := hidx_lt i r hi hr (Or.inl ⟨hxt', hpf⟩)
      omega
    have hyt : half z y = true := by
      obtain ⟨p, hp, hpt⟩ := hboth.1
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem p).mpr hp)
      by_contra hyf; have hyf' : half z y = false := by cases hh : half z y <;> simp_all
      have hyf0 : half z xs[0] = false := by simpa [y, hj_eq] using hyf'
      have hlt : r < 0 := hidx_lt r 0 hr (by omega) (Or.inl ⟨hpt, hyf0⟩)
      omega
    have hyt0 : half z xs[0] = true := by simpa [y, hj_eq] using hyt
    have h2' : 0 < det2 z xs[k] xs[0] := by simpa [y, hj_eq] using h2
    have h0m : (0 : ℕ) < m := by omega
    cases hw' : half z xs[k]
    · have hlt : i < k := hidx_lt i k hi hk (Or.inr ⟨by rw [hxf, hw'], h1⟩)
      omega
    · have hlt : k < 0 := hidx_lt k 0 hk h0m (Or.inr ⟨by rw [hw', hyt0], by change (0 : ℝ) < _; simpa [y, hj_eq] using h2⟩)
      omega

/-- Key geometric property of consecutive points in polar CCW order around `z ∈ InStrictInterior X`:
`0 < det2 z x y` AND `∀ w ∈ X, 0 ≤ det2 x y w`. -/
private lemma polar_same_half_of_zero {z u w : Pt} (huz : u ≠ z) (hwz : w ≠ z)
    (hd : det2 z u w = 0) (hno_opp : ∀ s : ℝ, s < 0 → w = z + s • (u - z) → False) :
    half z u = half z w := by
  by_contra hne
  have hcol := collinear_of_det2_eq_zero hd
  rw [collinear_iff_of_mem (by simp : z ∈ ({z, u, w} : Set Pt))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv u (by simp)
  obtain ⟨t2, ht2⟩ := hv w (by simp)
  have ht1ne : t1 ≠ 0 := fun h => by subst h; simp at ht1; exact huz ht1
  have ht2ne : t2 ≠ 0 := fun h => by subst h; simp at ht2; exact hwz ht2
  set s := t2 / t1
  have hweq : w = z + s • (u - z) := by
    have : w - z = s • (u - z) := by
      rw [show u - z = t1 • v by rw [ht1]; simp, show w - z = t2 • v by rw [ht2]; simp,
        smul_smul, div_mul_cancel₀ _ ht1ne]
    apply pt_ext
    · have h0 := congrArg (· 0) this; simp at h0 ⊢; linarith
    · have h1 := congrArg (· 1) this; simp at h1 ⊢; linarith
  by_cases hs : s < 0
  · exact hno_opp s hs hweq
  · push Not at hs
    have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm (div_ne_zero ht2ne ht1ne))
    have h0 : w 0 - z 0 = s * (u 0 - z 0) := by have := congrArg (· 0) hweq; simp at this; linarith
    have h1 : w 1 - z 1 = s * (u 1 - z 1) := by have := congrArg (· 1) hweq; simp at this; linarith
    apply hne
    cases hu' : half z u
    · symm; rw [half_false_iff hwz]; rw [half_false_iff huz] at hu'
      rcases hu' with a | ⟨a, b⟩
      · exact Or.inl (by nlinarith)
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · symm; rw [half_true_iff]; rw [half_true_iff] at hu'
      rcases hu' with a | ⟨a, b⟩
      · exact Or.inl (by nlinarith)
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩

private lemma openSegment_of_det2_zero_scale {z u w x y : Pt}
    (hray : ∃ s : ℝ, 0 < s ∧ w - z = s • (u - z))
    (hd_u : det2 x y u = 0) (hxy_z : 0 < det2 x y z) (hxy_w : det2 x y w < 0) :
    u ∈ openSegment ℝ z w := by
  obtain ⟨s, hs, hray⟩ := hray
  have hweq : w = (1 - s) • z + s • u := by
    apply pt_ext
    · have h0 := congrArg (· 0) hray; simp at h0 ⊢; linarith
    · have h1 := congrArg (· 1) hray; simp at h1 ⊢; linarith
  have hd : det2 x y w = (1 - s) * det2 x y z + s * det2 x y u := by
    rw [hweq]; exact det2_affine x y z u (1 - s) s (by ring)
  rw [hd_u] at hd
  have hs_gt : 1 < s := by nlinarith
  exact ⟨1 - s⁻¹, s⁻¹, by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hs_gt,
    inv_pos.mpr hs, by ring, by
    apply pt_ext
    · have h0 := congrArg (· 0) hray; simp at h0 ⊢; field_simp [hs.ne']; linarith
    · have h1 := congrArg (· 1) hray; simp at h1 ⊢; field_simp [hs.ne']; linarith⟩

private lemma polar_arc_z_pos {X : Finset Pt} {z : Pt}
    (hX : ConvexPos X) (hz : InStrictInterior X z)
    {xs : List Pt} (hmem : ∀ p, p ∈ xs ↔ p ∈ X) (hpw : xs.Pairwise (polarLt z))
    (hlen : 3 ≤ xs.length) (i : ℕ) (hi : i < xs.length) :
    0 < det2 z (xs[i]'hi) (xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))) := by
  set m := xs.length
  set j := (i + 1) % m
  have hj : j < m := Nat.mod_lt _ (by omega)
  set x := xs[i]'hi; set y := xs[j]'hj
  have hxX : x ∈ X := (hmem x).mp (List.getElem_mem hi)
  have hyX : y ∈ X := (hmem y).mp (List.getElem_mem hj)
  have hxz : x ≠ z := fun h => by subst h; exact not_onBoundary_of_inStrictInterior hz (hX x hxX)
  have hyz : y ≠ z := fun h => by subst h; exact not_onBoundary_of_inStrictInterior hz (hX y hyX)
  have hidx_lt : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), polarLt z (xs[a]'ha) (xs[b]'hb) → a < b := by
    intro a b ha hb hp
    by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact polarLt_irrefl z _ hp
    · exact polarLt_asymm (List.pairwise_iff_getElem.mp hpw b a hb ha hlt) hp
  have hboth := exists_both_halves hz
  by_contra hle; push Not at hle
  obtain ⟨w, hwX, hwpos⟩ := hz.2 (-det2Lin z x) (neg_ne_zero.mpr (det2Lin_ne_zero hxz.symm))
  have hw_det : 0 < det2 z x w := by
    simp only [LinearMap.neg_apply] at hwpos; rw [det2_eq_det2Lin]; linarith
  have hwz : w ≠ z := fun h => by subst h; rw [det2_self13] at hw_det; linarith
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmem w).mpr hwX)
  by_cases hi1 : i + 1 < m
  · have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hi1
    have hpxy : polarLt z x y := by
      simp only [y, hj_eq]
      exact List.pairwise_iff_getElem.mp hpw i (i + 1) hi (by omega) (by omega)
    rcases hpxy with ⟨hhx, hhy⟩ | ⟨_, hd⟩
    · have hhy' : half z (xs[i + 1]'(by omega)) = false := by simpa [y, hj_eq] using hhy
      cases hw' : half z (xs[k]'hk)
      · have hwy : (0 : ℝ) < det2 z (xs[k]'hk) (xs[i + 1]'(by omega)) := by
          simpa [y, hj_eq] using polar_opp_half_det_nonpos hxz hyz hwz hhx hhy hw' hle hw_det
        have h1 : i < k := hidx_lt i k hi hk (Or.inl ⟨hhx, hw'⟩)
        have h2 : k < i + 1 := hidx_lt k (i + 1) hk (by omega) (Or.inr ⟨by rw [hw', hhy'], hwy⟩)
        omega
      · have h1 : i < k := hidx_lt i k hi hk (Or.inr ⟨by rw [hhx, hw'], hw_det⟩)
        have h2 : k < i + 1 := hidx_lt k (i + 1) hk (by omega) (Or.inl ⟨hw', hhy'⟩)
        omega
    · linarith
  · have hj_eq : j = 0 := by
      have him : i + 1 = m := by omega
      simp [j, him]
    have h0m : (0 : ℕ) < m := by omega
    have hxf : half z x = false := by
      obtain ⟨p, hp, hpf⟩ := hboth.2
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem p).mpr hp)
      by_contra hxt; have hxt' : half z x = true := by cases hh : half z x <;> simp_all
      have := hidx_lt i r hi hr (Or.inl ⟨hxt', hpf⟩); omega
    have hyt : half z y = true := by
      obtain ⟨p, hp, hpt⟩ := hboth.1
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem p).mpr hp)
      by_contra hyf; have hyf' : half z y = false := by cases hh : half z y <;> simp_all
      have hyf0 : half z (xs[0]'h0m) = false := by simpa [y, hj_eq] using hyf'
      have := hidx_lt r 0 hr h0m (Or.inl ⟨hpt, hyf0⟩); omega
    have hyt0 : half z (xs[0]'h0m) = true := by simpa [y, hj_eq] using hyt
    cases hw' : half z (xs[k]'hk)
    · have := hidx_lt i k hi hk (Or.inr ⟨by rw [hxf, hw'], hw_det⟩); omega
    · have hwy : (0 : ℝ) < det2 z (xs[k]'hk) (xs[0]'h0m) := by
        simpa [y, hj_eq] using polar_opp_half_det_nonpos' hxz hyz hwz hxf hyt hw' hle hw_det
      have := hidx_lt k 0 hk h0m (Or.inr ⟨by rw [hw', hyt0], hwy⟩); omega

/-- Key geometric property of consecutive points in polar CCW order around `z ∈ InStrictInterior X`:
`0 < det2 z x y` AND `∀ w ∈ X, 0 ≤ det2 x y w`. -/
private lemma polar_arc_props {X : Finset Pt} {z : Pt}
    (hX : ConvexPos X) (hz : InStrictInterior X z)
    {xs : List Pt} (hmem : ∀ p, p ∈ xs ↔ p ∈ X) (hpw : xs.Pairwise (polarLt z))
    (hlen : 3 ≤ xs.length) (i : ℕ) (hi : i < xs.length) :
    let x := xs[i]'hi
    let y := xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))
    0 < det2 z x y ∧ ∀ w ∈ X, 0 ≤ det2 x y w := by
  have hxy_pos := polar_arc_z_pos hX hz hmem hpw hlen i hi
  set x := xs[i]'hi
  set y := xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))
  have hxX : x ∈ X := (hmem x).mp (List.getElem_mem hi)
  have hyX : y ∈ X := (hmem y).mp (List.getElem_mem _)
  have hxz : x ≠ z := fun h => by subst h; rw [det2_self12] at hxy_pos; linarith
  have hyz : y ≠ z := fun h => by subst h; rw [det2_self13] at hxy_pos; linarith
  refine ⟨hxy_pos, fun w hwX => ?_⟩
  by_contra hneg; push Not at hneg
  have hid := det2_id4 z x y w
  by_cases h1 : 0 < det2 z x w
  · by_cases h2 : 0 < det2 z w y
    · exact no_det2_between_arc hX hz hmem hpw hlen i hi hxy_pos hwX ⟨h1, h2⟩
    · push Not at h2
      have h2' : 0 ≤ det2 z y w := by rw [det2_swap23]; linarith
      rcases eq_or_lt_of_le h2' with hzwy | hwy_pos
      · have hwz : w ≠ z := fun h => by subst h; rw [det2_self13] at h1; linarith
        have hsame := polar_same_half_of_zero hyz hwz hzwy.symm (fun s hs hweq => by
          have : det2 z x w = s * det2 z x y := by rw [hweq]; exact det2_scale_from z x y s
          nlinarith)
        have hray := polar_same_half_ray hyz hwz hsame hzwy.symm
        have hmem_seg : y ∈ openSegment ℝ z w :=
          openSegment_of_det2_zero_scale hray (det2_self23 x y) (by rw [det2_cyc]; exact hxy_pos) hneg
        exact not_onBoundary_of_inStrictInterior
          (inStrictInterior_of_mem_openSegment_left hz (subset_convexHull ℝ _ hwX) hmem_seg) (hX y hyX)
      · have hin := inStrictInterior_of_pos_bary hz hxX hwX hyX h1
          (by rw [det2_swap23]; linarith) (by rw [det2_cyc2]; exact hwy_pos) hxy_pos
        exact not_onBoundary_of_inStrictInterior hin (hX y hyX)
  · push Not at h1
    by_cases h2 : 0 < det2 z w y
    · rcases eq_or_lt_of_le h1 with hzxw | hxw_neg
      · have hwz : w ≠ z := fun h => by subst h; rw [det2_self12] at h2; linarith
        have hsame := polar_same_half_of_zero hxz hwz hzxw (fun s hs hweq => by
          have : det2 z y w = s * det2 z y x := by rw [hweq]; exact det2_scale_from z y x s
          rw [det2_swap23 z w y] at this; rw [det2_swap23 z x y] at this; nlinarith)
        have hray := polar_same_half_ray hxz hwz hsame hzxw
        have hmem_seg : x ∈ openSegment ℝ z w :=
          openSegment_of_det2_zero_scale hray (det2_self13 x y) (by rw [det2_cyc]; exact hxy_pos) hneg
        exact not_onBoundary_of_inStrictInterior
          (inStrictInterior_of_mem_openSegment_left hz (subset_convexHull ℝ _ hwX) hmem_seg) (hX x hxX)
      · have hin := inStrictInterior_of_pos_bary hz hwX hyX hxX h2
          (by rw [det2_cyc, det2_swap23]; linarith) (by rw [det2_cyc2]; exact hxy_pos) (by rw [det2_swap23]; linarith)
        exact not_onBoundary_of_inStrictInterior hin (hX x hxX)
    · push Not at h2
      linarith [hid, hxy_pos]

-- ============================================================
-- Section 4: Layer step bound & GenFiveHole (Abel et al. 2011)
-- ============================================================

/-- Auxiliary: if `xs[t-1], xs[t], xs[t+1]` is strictly CCW, `u, v` is any supporting line of `L`
with `det2 u v z > 0`, and `xs[a], xs[b]` (`a < c < b` in `[lo, hi]`) both lie on line `u v` with
`c` a strict corner, contradiction! -/
private lemma not_corner_between_on_supporting_line {L : Finset Pt} {z u v : Pt}
    (hL : ConvexPos L) (hz : InStrictInterior L z)
    {xs : List Pt} (hnd : xs.Nodup) (hmem : ∀ p, p ∈ xs ↔ p ∈ L)
    (lo hi : ℕ)
    (hdet_lt : ∀ (a b : ℕ) (ha : lo ≤ a) (hab : a < b) (hb' : b ≤ hi) (hb : b < xs.length),
      0 < det2 z (xs[a]'(by omega)) (xs[b]'hb))
    (huv_ne : u ≠ v) (huv_z : 0 < det2 u v z) (huv_sup : ∀ w ∈ L, 0 ≤ det2 u v w)
    (a c b : ℕ) (hhi : hi < xs.length)
    (ha_lo : lo ≤ a) (hac : a < c) (hcb : c < b) (hb_hi : b ≤ hi)
    (hza : det2 u v (xs[a]'(by omega)) = 0) (hzb : det2 u v (xs[b]'(by omega)) = 0)
    (hc : 0 < det2 (xs[c - 1]'(by omega)) (xs[c]'(by omega)) (xs[c + 1]'(by omega))) :
    False := by
  have hzero_on : ∀ (k : ℕ) (hak : a < k) (hkb : k < b), det2 u v (xs[k]'(by omega)) = 0 := by
    intro k hak hkb
    have hk : k < xs.length := by omega
    have hge := huv_sup (xs[k]'hk) ((hmem _).mp (List.getElem_mem hk))
    by_contra hnu
    have hposk : 0 < det2 u v (xs[k]'hk) := lt_of_le_of_ne hge (Ne.symm hnu)
    have d1 : 0 < det2 z (xs[a]'(by omega)) (xs[k]'hk) := hdet_lt a k ha_lo hak (by omega) hk
    have d2 : 0 < det2 z (xs[k]'hk) (xs[b]'(by omega)) := hdet_lt k b (by omega) hkb hb_hi (by omega)
    have d3 : 0 < det2 z (xs[a]'(by omega)) (xs[b]'(by omega)) := hdet_lt a b ha_lo (by omega) hb_hi (by omega)
    have hdet_eq : det2 (xs[a]'(by omega)) (xs[b]'(by omega)) (xs[k]'hk) * det2 u v z =
        det2 (xs[a]'(by omega)) (xs[b]'(by omega)) z * det2 u v (xs[k]'hk) := by
      have hcol_a := collinear_of_det2_eq_zero hza
      have hcol_b := collinear_of_det2_eq_zero hzb
      rw [collinear_iff_of_mem (by simp : u ∈ ({u, v, xs[a]'(by omega)} : Set Pt))] at hcol_a
      rw [collinear_iff_of_mem (by simp : u ∈ ({u, v, xs[b]'(by omega)} : Set Pt))] at hcol_b
      obtain ⟨va, hva⟩ := hcol_a; obtain ⟨vb, hvb⟩ := hcol_b
      obtain ⟨ta1, hta1⟩ := hva v (by simp); obtain ⟨ta2, hta2⟩ := hva (xs[a]'(by omega)) (by simp)
      obtain ⟨tb1, htb1⟩ := hvb v (by simp); obtain ⟨tb2, htb2⟩ := hvb (xs[b]'(by omega)) (by simp)
      have hta1ne : ta1 ≠ 0 := fun h => by subst h; simp at hta1; exact huv_ne hta1.symm
      have htb1ne : tb1 ≠ 0 := fun h => by subst h; simp at htb1; exact huv_ne htb1.symm
      have ha_eq : xs[a]'(by omega) = (1 - ta2 / ta1) • u + (ta2 / ta1) • v := by
        have : xs[a]'(by omega) - u = (ta2 / ta1) • (v - u) := by
          rw [show v - u = ta1 • va by rw [hta1]; simp,
            show xs[a]'(by omega) - u = ta2 • va by rw [hta2]; simp,
            smul_smul, div_mul_cancel₀ _ hta1ne]
        apply pt_ext
        · have h0 := congrArg (· 0) this; simp at h0 ⊢; linarith
        · have h1 := congrArg (· 1) this; simp at h1 ⊢; linarith
      have hb_eq : xs[b]'(by omega) = (1 - tb2 / tb1) • u + (tb2 / tb1) • v := by
        have : xs[b]'(by omega) - u = (tb2 / tb1) • (v - u) := by
          rw [show v - u = tb1 • vb by rw [htb1]; simp,
            show xs[b]'(by omega) - u = tb2 • vb by rw [htb2]; simp,
            smul_smul, div_mul_cancel₀ _ htb1ne]
        apply pt_ext
        · have h0 := congrArg (· 0) this; simp at h0 ⊢; linarith
        · have h1 := congrArg (· 1) this; simp at h1 ⊢; linarith
      rw [ha_eq, hb_eq]; unfold det2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h_abz : 0 < det2 (xs[a]'(by omega)) (xs[b]'(by omega)) z := by rw [det2_cyc]; exact d3
    have h_abk : 0 < det2 (xs[a]'(by omega)) (xs[b]'(by omega)) (xs[k]'hk) := by nlinarith
    have hin := inStrictInterior_of_pos_bary hz ((hmem _).mp (List.getElem_mem (by omega)))
      ((hmem _).mp (List.getElem_mem (by omega))) ((hmem _).mp (List.getElem_mem hk))
      d3 h_abk (by rw [det2_cyc2]; exact d2) d1
    exact not_onBoundary_of_inStrictInterior hin (hL _ ((hmem _).mp (List.getElem_mem hk)))
  have hcm : det2 u v (xs[c - 1]'(by omega)) = 0 := by
    by_cases h1 : c - 1 = a
    · simp only [h1]; exact hza
    · exact hzero_on (c - 1) (by omega) (by omega)
  have hc0 : det2 u v (xs[c]'(by omega)) = 0 := hzero_on c hac hcb
  have hcp : det2 u v (xs[c + 1]'(by omega)) = 0 := by
    by_cases h1 : c + 1 = b
    · simp only [h1]; exact hzb
    · exact hzero_on (c + 1) (by omega) (by omega)
  have hcol := collinear_of_det2_zero_all huv_ne {xs[c - 1]'(by omega), xs[c]'(by omega), xs[c + 1]'(by omega)}
    (fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> assumption)
  have := det2_eq_zero_of_collinear (by simpa using hcol)
  linarith

/-- Two non-parallel lines through `b` intersect only at `b`, so `det2 a b w = 0 ∧ det2 b c w = 0`
with `0 < det2 a b c` forces `w = b`. -/
private lemma eq_of_det2_zero_corner {a b c w : Pt} (hc : 0 < det2 a b c)
    (h1 : det2 a b w = 0) (h2 : det2 b c w = 0) : w = b := by
  have hd_ne : det2 b a c ≠ 0 := by rw [det2_swap12]; linarith
  have h1' : det2 b a w = 0 := by rw [det2_swap12]; linarith
  have h0 : det2 b a c * (w 0 - b 0) = 0 := by
    unfold det2 at h1' h2 ⊢
    linear_combination (c 0 - b 0) * h1' - (a 0 - b 0) * h2
  have h1c : det2 b a c * (w 1 - b 1) = 0 := by
    unfold det2 at h1' h2 ⊢
    linear_combination (c 1 - b 1) * h1' - (a 1 - b 1) * h2
  exact pt_ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd_ne))
    (sub_eq_zero.mp ((mul_eq_zero.mp h1c).resolve_left hd_ne))

/-- Helper: if `0 < det2 a b c`, `f b ≥ f a`, `f b ≥ f c`, and `p ∈ conv(H)` has `p ≠ b`,
`det2 a b > 0` on `H \ {b}`, `det2 b c > 0` on `H \ {b}`, then `f a = f b = f c`. -/
private lemma eq_of_max_at_corner {H : Finset Pt} {f : Pt →ₗ[ℝ] ℝ} {a b c p : Pt}
    (hc : 0 < det2 a b c) (hfa : f a ≤ f b) (hfc : f c ≤ f b) (hfp : f p = f b)
    (hpconv : p ∈ convexHull ℝ (H : Set Pt)) (hpne : p ≠ b)
    (hg1 : ∀ w ∈ H, w ≠ b → 0 < det2 a b w)
    (hg2 : ∀ w ∈ H, w ≠ b → 0 < det2 b c w) :
    f a = f b ∧ f c = f b := by
  have h1 : 0 < det2 a b p := det2_pos_of_mem_convexHull_ne (det2_self23 a b) hg1 hpconv hpne
  have h2 : 0 < det2 b c p := det2_pos_of_mem_convexHull_ne (det2_self13 b c) hg2 hpconv hpne
  have hd_neg : det2 b a c < 0 := by rw [det2_swap12]; linarith
  set α := det2 c b p / det2 b a c
  set β := det2 b a p / det2 b a c
  set γ := det2 a c p / det2 b a c
  have hα : 0 < α := div_pos_of_neg_of_neg (by rw [det2_swap12]; linarith) hd_neg
  have hβ : 0 < β := div_pos_of_neg_of_neg (by rw [det2_swap12]; linarith) hd_neg
  have hsum : γ + α + β = 1 := by
    have : det2 a c p + det2 c b p + det2 b a p = det2 b a c := by unfold det2; ring
    simp only [α, β, γ]; field_simp [hd_neg.ne]; linarith
  have hpeq : γ • b + α • a + β • c = p := bary_eq_pt hd_neg.ne
  have hf_eq : f p = γ * f b + α * f a + β * f c := by rw [← hpeq]; simp [smul_eq_mul]
  have hlin : α * (f b - f a) + β * (f b - f c) = 0 := by
    have hfb := congrArg (· * f b) hsum; linarith
  have ha0 : f b - f a = 0 := by
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hfa), mul_nonneg hβ.le (sub_nonneg.mpr hfc)]
  have hc0 : f b - f c = 0 := by
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hfa), mul_nonneg hβ.le (sub_nonneg.mpr hfc)]
  exact ⟨by linarith, by linarith⟩

private lemma mem_five_tuple (a b c d e : Pt) :
    a ∈ ({a, b, c, d, e} : Finset Pt) ∧
    b ∈ ({a, b, c, d, e} : Finset Pt) ∧
    c ∈ ({a, b, c, d, e} : Finset Pt) ∧
    d ∈ ({a, b, c, d, e} : Finset Pt) ∧
    e ∈ ({a, b, c, d, e} : Finset Pt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma strictConvexPos_five_from_edges {p0 p1 p2 p3 p4 : Pt}
    (h0 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p0 → f w < f p0)
    (h1 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p1 → f w < f p1)
    (h2 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p2 → f w < f p2)
    (h3 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p3 → f w < f p3)
    (h4 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p4 → f w < f p4) :
    StrictConvexPos ({p0, p1, p2, p3, p4} : Finset Pt) := by
  apply strictConvexPos_of_strict_support
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma strict_sup_of_det2_edges {H : Finset Pt} {a b c : Pt}
    (hg1 : ∀ w ∈ H, w ≠ b → 0 < det2 a b w)
    (hg2 : ∀ w ∈ H, w ≠ b → 0 < det2 b c w) :
    ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ H, w ≠ b → f w < f b := by
  refine ⟨-(det2Lin a b + det2Lin b c), fun w hw hnw => ?_⟩
  simp only [LinearMap.neg_apply, LinearMap.add_apply]
  have a1 := det2_eq_det2Lin a b w
  have a2 := det2_eq_det2Lin b c w
  have b1 := det2_eq_det2Lin a b b; rw [det2_self23] at b1
  have b2 := det2_eq_det2Lin b c b; rw [det2_self13] at b2
  linarith only [a1, a2, b1, b2, hg1 w hw hnw, hg2 w hw hnw]

/-- In a half-list of `L` (same `half z` value), any block `[lo, hi]` of length `15 * ℓ` contains
≥ 13 interior corners, yielding 5 spaced corners whose convex hull forces a point of `I` strictly
outside chord `(xs[lo], xs[hi])` inside sector `(xs[lo], xs[hi])`. -/
private lemma mid_corner_of_five_indices {lo hi : ℕ} {isCorner : ℕ → Prop} {corners : List ℕ}
    (hclen : 13 ≤ corners.length)
    (hc_lt : ∀ (a b : ℕ) (hab : a < b) (hb : b < corners.length), corners[a]'(by omega) < corners[b]'hb)
    (hc_mem : ∀ (k : ℕ) (hk : k < corners.length), lo + 2 ≤ corners[k]'hk ∧ corners[k]'hk ≤ hi - 2 ∧ isCorner (corners[k]'hk))
    {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hab : a ≠ b) :
    ∃ c : ℕ, (corners[3 * a]'(by omega) < c ∧ c < corners[3 * b]'(by omega) ∨
              corners[3 * b]'(by omega) < c ∧ c < corners[3 * a]'(by omega)) ∧
      lo + 2 ≤ c ∧ c ≤ hi - 2 ∧ isCorner c := by
  have pick : ∀ (x y : ℕ) (hx : x ≤ 4) (hy : y ≤ 4), x < y →
      ∃ c : ℕ, (corners[3 * x]'(by omega) < c ∧ c < corners[3 * y]'(by omega)) ∧
        lo + 2 ≤ c ∧ c ≤ hi - 2 ∧ isCorner c := fun x y hx hy hxy =>
    ⟨corners[3 * x + 1]'(by omega),
      ⟨hc_lt (3 * x) (3 * x + 1) (by omega) (by omega),
       hc_lt (3 * x + 1) (3 * y) (by omega) (by omega)⟩,
      hc_mem (3 * x + 1) (by omega)⟩
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨c, hc1, hc2⟩ := pick a b ha hb h; exact ⟨c, Or.inl hc1, hc2⟩
  · obtain ⟨c, hc1, hc2⟩ := pick b a hb ha h; exact ⟨c, Or.inr hc1, hc2⟩

private lemma block_five_corners {S L I : Finset Pt} {z : Pt} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (hL : ConvexPos L) (hz : InStrictInterior L z)
    (hLS : L ⊆ S) (hIS : I ⊆ S)
    (hnoL : ∀ T ⊆ S, T.card = ℓ → ¬ Collinear ℝ (T : Set Pt))
    (hno5 : ∀ H : Finset Pt, ¬ IsFiveHole S H)
    (hS_part : ∀ p ∈ S, p ∈ convexHull ℝ (L : Set Pt) → p ∈ L ∨ p ∈ I)
    {xs : List Pt} (hnd : xs.Nodup) (hmem : ∀ p, p ∈ xs ↔ p ∈ L)
    (hpw : xs.Pairwise (polarLt z)) (hlen : 3 ≤ xs.length)
    (lo hi : ℕ) (hhi : hi < xs.length) (hspan : hi - lo + 1 = 15 * ℓ)
    (hsame : half z (xs[lo]'(by omega)) = half z (xs[hi]'hhi)) :
    ∃ p ∈ I, 0 < det2 z (xs[lo]'(by omega)) p ∧ 0 < det2 z p (xs[hi]'hhi) ∧
      det2 (xs[lo]'(by omega)) (xs[hi]'hhi) p < 0 := by
  classical
  set m := xs.length
  have hlo : lo < m := by omega
  have hhalf : ∀ (t : ℕ) (hlt : lo ≤ t) (hgt : t ≤ hi) (ht : t < m),
      half z (xs[t]'ht) = half z (xs[lo]'hlo) := by
    intro t hlt hgt ht
    rcases eq_or_lt_of_le hlt with rfl | hlt'
    · rfl
    · have p1 := List.pairwise_iff_getElem.mp hpw lo t hlo ht hlt'
      rcases eq_or_lt_of_le hgt with rfl | hgt'
      · exact hsame.symm
      · have p2 := List.pairwise_iff_getElem.mp hpw t hi ht hhi hgt'
        rcases p1 with ⟨h1, h2⟩ | ⟨hh1, _⟩
        · rcases p2 with ⟨h3, h4⟩ | ⟨hh2, _⟩
          · rw [h2] at h3; cases h3
          · rw [h1, hh2.symm, h2] at hsame; cases hsame
        · exact hh1.symm
  have hdet_lt : ∀ (a b : ℕ) (ha : lo ≤ a) (hab : a < b) (hb' : b ≤ hi) (hb : b < m),
      0 < det2 z (xs[a]'(by omega)) (xs[b]'hb) := by
    intro a b ha hab hb' hb
    have hh := (hhalf a ha (by omega) (by omega)).trans (hhalf b (by omega) hb' hb).symm
    rcases List.pairwise_iff_getElem.mp hpw a b (by omega) hb hab with ⟨h1, h2⟩ | ⟨_, hd⟩
    · rw [hh] at h1; rw [h1] at h2; cases h2
    · exact hd
  have harc : ∀ (a : ℕ) (ha : a < m),
      0 < det2 z (xs[a]'ha) (xs[(a + 1) % m]'(Nat.mod_lt _ (by omega))) ∧
      ∀ w ∈ L, 0 ≤ det2 (xs[a]'ha) (xs[(a + 1) % m]'(Nat.mod_lt _ (by omega))) w :=
    fun a ha => polar_arc_props hL hz hmem hpw hlen a ha
  let isCorner (t : ℕ) : Prop :=
    ∃ (ht1 : t - 1 < m) (ht : t < m) (ht2 : t + 1 < m),
      0 < det2 (xs[t - 1]'ht1) (xs[t]'ht) (xs[t + 1]'ht2)
  have hnoncorner_det : ∀ (t : ℕ) (h1 : lo + 1 ≤ t) (h2 : t + 1 ≤ hi) (ht2 : t + 1 < m),
      ¬ isCorner t → det2 (xs[t - 1]'(by omega)) (xs[t]'(by omega)) (xs[t + 1]'ht2) = 0 := by
    intro t h1 h2 ht2 hnc
    have hge := (harc (t - 1) (by omega)).2 (xs[t + 1]'ht2) ((hmem _).mp (List.getElem_mem ht2))
    have e : (t - 1 + 1) % m = t := by
      have : t - 1 + 1 = t := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hge' : 0 ≤ det2 (xs[t - 1]'(by omega)) (xs[t]'(by omega)) (xs[t + 1]'ht2) := by
      simpa [e] using hge
    by_contra hne
    exact hnc ⟨by omega, by omega, ht2, lt_of_le_of_ne hge' (Ne.symm hne)⟩
  have hrun_bound : ∀ (a b : ℕ) (ha : lo + 2 ≤ a) (hab : a ≤ b) (hb : b ≤ hi - 2),
      (∀ t : ℕ, a ≤ t → t ≤ b → ¬ isCorner t) → b - a + 1 ≤ ℓ - 1 := by
    intro a b ha hab hb hnc
    have hcol_line : ∀ (t : ℕ) (ht1 : a - 1 ≤ t) (ht2 : t ≤ b + 1) (ht : t < m),
        det2 (xs[a - 1]'(by omega)) (xs[a]'(by omega)) (xs[t]'ht) = 0 := by
      intro t ht1 ht2 ht
      induction hstep : t - (a - 1) using Nat.strong_induction_on generalizing t with
      | h d ih =>
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · rw [det2_self13]
        · rcases eq_or_lt_of_le (show a ≤ t by omega) with rfl | hgt2
          · rw [det2_self23]
          · have hp1 := ih (t - 2 - (a - 1)) (by omega) (t - 2) (by omega) (by omega) (by omega) rfl
            have hp2 := ih (t - 1 - (a - 1)) (by omega) (t - 1) (by omega) (by omega) (by omega) rfl
            have h0 := hnoncorner_det (t - 1) (by omega) (by omega) (by omega)
              (hnc (t - 1) (by omega) (by omega))
            have h0' : det2 (xs[t - 2]'(by omega)) (xs[t - 1]'(by omega)) (xs[t]'ht) = 0 := by
              have e1 : t - 1 + 1 = t := by omega
              have e2 : t - 1 - 1 = t - 2 := by omega
              simpa [e1, e2] using h0
            have hne : xs[t - 2]'(by omega) ≠ xs[t - 1]'(by omega) := fun he => by
              have := (List.Nodup.getElem_inj_iff hnd).mp he; omega
            have hcol_t := collinear_of_det2_eq_zero h0'
            rw [collinear_iff_of_mem (by simp : xs[t - 2]'(by omega) ∈
              ({xs[t - 2]'(by omega), xs[t - 1]'(by omega), xs[t]'ht} : Set Pt))] at hcol_t
            obtain ⟨v, hv⟩ := hcol_t
            obtain ⟨s1, hs1⟩ := hv (xs[t - 1]'(by omega)) (by simp)
            obtain ⟨s2, hs2⟩ := hv (xs[t]'ht) (by simp)
            have hs1ne : s1 ≠ 0 := fun h => by subst h; simp at hs1; exact hne hs1.symm
            have ht_eq : xs[t]'ht = (1 - s2 / s1) • (xs[t - 2]'(by omega)) + (s2 / s1) • (xs[t - 1]'(by omega)) := by
              have : xs[t]'ht - xs[t - 2]'(by omega) = (s2 / s1) • (xs[t - 1]'(by omega) - xs[t - 2]'(by omega)) := by
                rw [show xs[t - 1]'(by omega) - xs[t - 2]'(by omega) = s1 • v by rw [hs1]; simp,
                  show xs[t]'ht - xs[t - 2]'(by omega) = s2 • v by rw [hs2]; simp,
                  smul_smul, div_mul_cancel₀ _ hs1ne]
              apply pt_ext
              · have e0 := congrArg (· 0) this; simp at e0 ⊢; linarith
              · have e1 := congrArg (· 1) this; simp at e1 ⊢; linarith
            rw [ht_eq, det2_affine _ _ _ _ _ _ (by ring), hp1, hp2]; ring
    let T := (Finset.Icc a b).image (fun t => if h : t < m then xs[t]'h else xs[0]'(by omega))
    have hTsub : T ⊆ S := by
      intro p hp; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      have htm : t < m := by have := Finset.mem_Icc.mp ht; omega
      simp only [dif_pos htm]; exact hLS ((hmem _).mp (List.getElem_mem htm))
    have hTcard : T.card = b - a + 1 := by
      rw [Finset.card_image_of_injOn]
      · rw [Nat.card_Icc]; omega
      · intro t1 ht1 t2 ht2 heq
        have h1m : t1 < m := by have := Finset.mem_Icc.mp ht1; omega
        have h2m : t2 < m := by have := Finset.mem_Icc.mp ht2; omega
        simp only [dif_pos h1m, dif_pos h2m] at heq
        exact (List.Nodup.getElem_inj_iff hnd).mp heq
    have hTcol : Collinear ℝ (T : Set Pt) := by
      apply collinear_of_det2_zero_all (a := xs[a - 1]'(by omega)) (b := xs[a]'(by omega))
        (fun he => by have := (List.Nodup.getElem_inj_iff hnd).mp he; omega)
      intro p hp; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      have ht' := Finset.mem_Icc.mp ht
      have htm : t < m := by omega
      simp only [dif_pos htm]
      exact hcol_line t (by omega) (by omega) htm
    by_contra hgt; push Not at hgt
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (by omega : ℓ ≤ T.card)
    exact hnoL T' (hT'sub.trans hTsub) hT'card (hTcol.subset (Finset.coe_subset.mpr hT'sub))
  -- Count corners in [lo + 2, hi - 2]
  let Cfin : Finset ℕ := (Finset.Icc (lo + 2) (hi - 2)).filter isCorner
  have hCfin_ge : 13 ≤ Cfin.card := by
    by_contra hlt; push Not at hlt
    let prevC (t : ℕ) : ℕ :=
      let s := Cfin.filter (· ≤ t)
      if h : s.Nonempty then s.max' h else lo + 1
    let Nfin : Finset ℕ := (Finset.Icc (lo + 2) (hi - 2)).filter (fun t => ¬ isCorner t)
    have hpart : Cfin.card + Nfin.card = hi - 2 - (lo + 2) + 1 := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.Icc (lo + 2) (hi - 2)) (p := isCorner)
      rw [Nat.card_Icc] at this; change Cfin.card + Nfin.card = _ at this; omega
    have hfib : ∀ k ∈ insert (lo + 1) Cfin, (Nfin.filter (fun t => prevC t = k)).card ≤ ℓ - 1 := by
      intro k _
      set G := Nfin.filter (fun t => prevC t = k)
      rcases G.eq_empty_or_nonempty with hGe | hGne
      · simp [hGe]
      · set a := G.min' hGne; set b := G.max' hGne
        have ha' := Finset.mem_filter.mp (Finset.min'_mem G hGne)
        have hb' := Finset.mem_filter.mp (Finset.max'_mem G hGne)
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha'.1).1
        have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb'.1).1
        have hab : a ≤ b := Finset.min'_le G b (Finset.max'_mem G hGne)
        have hnc : ∀ t : ℕ, a ≤ t → t ≤ b → ¬ isCorner t := by
          intro t hta htb hct
          have htC : t ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hct⟩
          have hkt : k < t := by
            have hpa : prevC a = k := ha'.2
            dsimp only [prevC] at hpa
            split_ifs at hpa with hs
            · have hka : k ≤ a := by
                rw [← hpa]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
              have hat : a ≠ t := fun he => (Finset.mem_filter.mp ha'.1).2 (by change isCorner a; rw [he]; exact hct)
              omega
            · have : lo + 1 = k := hpa; omega
          have hpb : prevC b = k := hb'.2
          dsimp only [prevC] at hpb
          have htb_mem : t ∈ Cfin.filter (· ≤ b) := Finset.mem_filter.mpr ⟨htC, htb⟩
          split_ifs at hpb with hs
          · have := Finset.le_max' (Cfin.filter (· ≤ b)) t htb_mem; omega
          · exact hs ⟨t, htb_mem⟩
        calc G.card ≤ (Finset.Icc a b).card :=
              Finset.card_le_card (fun t ht => Finset.mem_Icc.mpr ⟨Finset.min'_le G t ht, Finset.le_max' G t ht⟩)
          _ = b - a + 1 := by rw [Nat.card_Icc]; omega
          _ ≤ ℓ - 1 := hrun_bound a b haI.1 hab hbI.2 hnc
    have hmaps : Set.MapsTo prevC (Nfin : Set ℕ) ((insert (lo + 1) Cfin : Finset ℕ) : Set ℕ) := by
      intro t _; dsimp only [prevC]
      split_ifs with hs
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.max'_mem _ hs)).1)
      · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    have hN_le : Nfin.card ≤ (insert (lo + 1) Cfin).card * (ℓ - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ k ∈ insert (lo + 1) Cfin, (Nfin.filter (fun t => prevC t = k)).card
          ≤ ∑ _k ∈ insert (lo + 1) Cfin, (ℓ - 1) := Finset.sum_le_sum hfib
        _ = (insert (lo + 1) Cfin).card * (ℓ - 1) := by simp
    have hins : (insert (lo + 1) Cfin).card ≤ Cfin.card + 1 := Finset.card_insert_le _ _
    have hC12 : Cfin.card ≤ 12 := by omega
    have hN13 : Nfin.card ≤ 13 * (ℓ - 1) := le_trans hN_le (Nat.mul_le_mul_right _ (by omega))
    have hspan4 : hi - 2 - (lo + 2) + 1 = 15 * ℓ - 4 := by omega
    omega
  let corners := Cfin.sort (· ≤ ·)
  have hclen : 13 ≤ corners.length := by
    have : corners.length = Cfin.card := Finset.length_sort (s := Cfin) (r := (· ≤ ·))
    omega
  have hc_lt : ∀ (a b : ℕ) (hab : a < b) (hb : b < corners.length),
      corners[a]'(by omega) < corners[b]'hb := by
    intro a b hab hb
    have hlen_eq : (Cfin.sort (· ≤ ·)).length = corners.length := rfl
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Cfin (· ≤ ·)) a b (by omega) (by omega) hab
    have hne : corners[a]'(by omega) ≠ corners[b]'hb := fun he => by
      have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup Cfin (· ≤ ·))).mp he; omega
    exact lt_of_le_of_ne hle hne
  have hc_mem : ∀ (k : ℕ) (hk : k < corners.length),
      lo + 2 ≤ corners[k]'hk ∧ corners[k]'hk ≤ hi - 2 ∧ isCorner (corners[k]'hk) := by
    intro k hk
    have h2 := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk))
    exact ⟨(Finset.mem_Icc.mp h2.1).1, (Finset.mem_Icc.mp h2.1).2, h2.2⟩
  have hget_c : ∃ i0 i1 i2 i3 i4 : ℕ,
      i0 = corners[0]'(by omega) ∧ i1 = corners[3]'(by omega) ∧
      i2 = corners[6]'(by omega) ∧ i3 = corners[9]'(by omega) ∧ i4 = corners[12]'(by omega) :=
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨i0, i1, i2, i3, i4, hi0_eq, hi1_eq, hi2_eq, hi3_eq, hi4_eq⟩ := hget_c
  have hlo_i0 : lo + 2 ≤ i0 := hi0_eq ▸ (hc_mem 0 (by omega)).1
  have hi4_hi : i4 ≤ hi - 2 := hi4_eq ▸ (hc_mem 12 (by omega)).2.1
  have hi01 : i0 < i1 := by rw [hi0_eq, hi1_eq]; exact hc_lt 0 3 (by omega) (by omega)
  have hi12 : i1 < i2 := by rw [hi1_eq, hi2_eq]; exact hc_lt 3 6 (by omega) (by omega)
  have hi23 : i2 < i3 := by rw [hi2_eq, hi3_eq]; exact hc_lt 6 9 (by omega) (by omega)
  have hi34 : i3 < i4 := by rw [hi3_eq, hi4_eq]; exact hc_lt 9 12 (by omega) (by omega)
  have hi_ne : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b → xs[a]'ha ≠ xs[b]'hb :=
    fun a b ha hb hab he => by have := (List.Nodup.getElem_inj_iff hnd).mp he; omega
  have hcorner_neg : ∀ (t : ℕ) (ht1 : lo + 2 ≤ t) (ht2 : t ≤ hi - 2) (htC : isCorner t),
      det2 (xs[lo]'hlo) (xs[hi]'hhi) (xs[t]'(by omega)) < 0 := by
    intro t ht1 ht2 htC
    have htm : t < m := by omega
    have d_lo_t := hdet_lt lo t le_rfl (by omega) (by omega) htm
    have d_t_hi := hdet_lt t hi (by omega) (by omega) le_rfl hhi
    have d_lo_hi := hdet_lt lo hi le_rfl (by omega) le_rfl hhi
    have hle0 : det2 (xs[lo]'hlo) (xs[hi]'hhi) (xs[t]'htm) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hin := inStrictInterior_of_pos_bary hz ((hmem _).mp (List.getElem_mem hlo))
        ((hmem _).mp (List.getElem_mem hhi)) ((hmem _).mp (List.getElem_mem htm))
        d_lo_hi hpos (by rw [det2_cyc2]; exact d_t_hi) d_lo_t
      exact not_onBoundary_of_inStrictInterior hin (hL _ ((hmem _).mp (List.getElem_mem htm)))
    rcases eq_or_lt_of_le hle0 with hzero | hlt
    · exfalso
      obtain ⟨_, _, _, hc⟩ := htC
      -- Use supporting line (xs[t-1], xs[t]) directly on xs[lo], xs[t], xs[hi]:
      have e1 : (t - 1 + 1) % m = t := by rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt htm]
      have hseg := mem_openSegment_of_cone d_lo_hi hzero d_lo_t d_t_hi
      obtain ⟨s, r, hs, hr, hsr, heq⟩ := hseg
      have h1 := (harc (t - 1) (by omega)).2 (xs[lo]'hlo) ((hmem _).mp (List.getElem_mem hlo))
      have h2 := (harc (t - 1) (by omega)).2 (xs[hi]'hhi) ((hmem _).mp (List.getElem_mem hhi))
      simp only [e1] at h1 h2
      have hlin := det2_affine (xs[t - 1]'(by omega)) (xs[t]'htm) (xs[lo]'hlo) (xs[hi]'hhi) s r hsr
      rw [heq, det2_self23] at hlin
      have h10 : det2 (xs[t - 1]'(by omega)) (xs[t]'htm) (xs[lo]'hlo) = 0 := by nlinarith
      have h20 : det2 (xs[t - 1]'(by omega)) (xs[t]'htm) (xs[hi]'hhi) = 0 := by nlinarith
      exact not_corner_between_on_supporting_line hL hz hnd hmem lo hi hdet_lt
        (hi_ne (t - 1) t (by omega) htm (by omega))
        (by rw [det2_cyc]; simpa [e1] using (harc (t - 1) (by omega)).1)
        (fun q hq => by simpa [e1] using (harc (t - 1) (by omega)).2 q hq)
        lo t hi hhi le_rfl (by omega) (by omega) le_rfl h10 h20 hc
    · exact hlt
  set p0 := xs[i0]'(by omega); set p1 := xs[i1]'(by omega); set p2 := xs[i2]'(by omega)
  set p3 := xs[i3]'(by omega); set p4 := xs[i4]'(by omega)
  let H : Finset Pt := {p0, p1, p2, p3, p4}
  have hHsubL : H ⊆ L := fun w hw => by
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact (hmem _).mp (List.getElem_mem _)
  have hHcard : H.card = 5 := by
    simp only [H]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; exact hi_ne i3 i4 (by omega) (by omega) hi34
    · simp; exact ⟨hi_ne i2 i3 (by omega) (by omega) hi23, hi_ne i2 i4 (by omega) (by omega) (by omega)⟩
    · simp; exact ⟨hi_ne i1 i2 (by omega) (by omega) hi12, hi_ne i1 i3 (by omega) (by omega) (by omega),
        hi_ne i1 i4 (by omega) (by omega) (by omega)⟩
    · simp; exact ⟨hi_ne i0 i1 (by omega) (by omega) hi01, hi_ne i0 i2 (by omega) (by omega) (by omega),
        hi_ne i0 i3 (by omega) (by omega) (by omega), hi_ne i0 i4 (by omega) (by omega) (by omega)⟩
  have hedge_strict : ∀ (t : ℕ) (ht1 : lo + 2 ≤ t) (ht2 : t ≤ hi - 2) (htC : isCorner t),
      xs[t]'(by omega) ∈ H →
      (∀ w ∈ H, w ≠ xs[t]'(by omega) → 0 < det2 (xs[t - 1]'(by omega)) (xs[t]'(by omega)) w) ∧
      (∀ w ∈ H, w ≠ xs[t]'(by omega) → 0 < det2 (xs[t]'(by omega)) (xs[t + 1]'(by omega)) w) := by
    intro t ht1 ht2 htC hut
    have htm : t < m := by omega
    have e1 : (t - 1 + 1) % m = t := by
      have : t - 1 + 1 = t := by omega
      rw [this, Nat.mod_eq_of_lt htm]
    have e2 : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt (by omega)
    have hidx_of : ∀ (s : ℕ) (hs : s < m), xs[s]'hs ∈ H →
        ∃ (a : ℕ) (ha : a ≤ 4), s = corners[3 * a]'(by omega) := by
      intro s hs hsH
      have hinj : ∀ {a b : ℕ} {ha : a < m} {hb : b < m}, xs[a]'ha = xs[b]'hb → a = b :=
        fun he => (List.Nodup.getElem_inj_iff hnd).mp he
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hsH
      rcases hsH with he | he | he | he | he
      · exact ⟨0, by omega, (hinj he).trans hi0_eq⟩
      · exact ⟨1, by omega, (hinj he).trans hi1_eq⟩
      · exact ⟨2, by omega, (hinj he).trans hi2_eq⟩
      · exact ⟨3, by omega, (hinj he).trans hi3_eq⟩
      · exact ⟨4, by omega, (hinj he).trans hi4_eq⟩
    have hmid_c : ∀ (s : ℕ) (hs : s < m), xs[s]'hs ∈ H → s ≠ t →
        ∃ (c : ℕ), (s < c ∧ c < t ∨ t < c ∧ c < s) ∧ lo + 2 ≤ c ∧ c ≤ hi - 2 ∧ isCorner c := by
      intro s hs hsH hst
      obtain ⟨a, ha, hsa⟩ := hidx_of s hs hsH
      obtain ⟨b, hb, htb⟩ := hidx_of t htm hut
      have hab : a ≠ b := fun he => hst (by subst he; exact hsa.trans htb.symm)
      rw [hsa, htb]
      exact mid_corner_of_five_indices hclen hc_lt hc_mem ha hb hab
    have hlo_s : ∀ (s : ℕ) (hs : s < m), xs[s]'hs ∈ H → lo ≤ s ∧ s ≤ hi := by
      intro s hs hsH
      obtain ⟨a, ha, hsa⟩ := hidx_of s hs hsH
      have hm := hc_mem (3 * a) (by omega)
      rw [hsa]
      exact ⟨le_trans (by omega) hm.1, le_trans hm.2.1 (by omega)⟩
    constructor
    · intro w hw hnw
      have hge : 0 ≤ det2 (xs[t - 1]'(by omega)) (xs[t]'htm) w := by
        simpa [e1] using (harc (t - 1) (by omega)).2 w (hHsubL hw)
      by_contra hnp; push Not at hnp
      have h0 : det2 (xs[t - 1]'(by omega)) (xs[t]'htm) w = 0 := by linarith only [hge, hnp]
      obtain ⟨s, hs, hsw⟩ := List.getElem_of_mem ((hmem w).mpr (hHsubL hw))
      have hsH : xs[s]'hs ∈ H := hsw.symm ▸ hw
      have h0s : det2 (xs[t - 1]'(by omega)) (xs[t]'htm) (xs[s]'hs) = 0 := by rw [hsw]; exact h0
      have hst : s ≠ t := fun he => hnw (by rw [← hsw]; simp only [he])
      obtain ⟨c, hbet, hc1, hc2, _, _, _, hcc⟩ := hmid_c s hs hsH hst
      obtain ⟨hs1, hs2⟩ := hlo_s s hs hsH
      have hsup1 : ∀ q ∈ L, 0 ≤ det2 (xs[t - 1]'(by omega)) (xs[t]'htm) q :=
        fun q hq => by simpa [e1] using (harc (t - 1) (by omega)).2 q hq
      have hsz1 : 0 < det2 (xs[t - 1]'(by omega)) (xs[t]'htm) z := by
        rw [det2_cyc]; simpa [e1] using (harc (t - 1) (by omega)).1
      rcases hbet with ⟨hsc, hct⟩ | ⟨htc, hcs⟩
      · exact not_corner_between_on_supporting_line hL hz hnd hmem lo hi hdet_lt
          (hi_ne (t - 1) t (by omega) htm (by omega)) hsz1 hsup1
          s c t hhi hs1 hsc hct (by omega) h0s (det2_self23 _ _) hcc
      · exact not_corner_between_on_supporting_line hL hz hnd hmem lo hi hdet_lt
          (hi_ne (t - 1) t (by omega) htm (by omega)) hsz1 hsup1
          t c s hhi (by omega) htc hcs hs2 (det2_self23 _ _) h0s hcc
    · intro w hw hnw
      have hge : 0 ≤ det2 (xs[t]'htm) (xs[t + 1]'(by omega)) w := by
        simpa [e2] using (harc t htm).2 w (hHsubL hw)
      by_contra hnp; push Not at hnp
      have h0 : det2 (xs[t]'htm) (xs[t + 1]'(by omega)) w = 0 := by linarith only [hge, hnp]
      obtain ⟨s, hs, hsw⟩ := List.getElem_of_mem ((hmem w).mpr (hHsubL hw))
      have hsH : xs[s]'hs ∈ H := hsw.symm ▸ hw
      have h0s : det2 (xs[t]'htm) (xs[t + 1]'(by omega)) (xs[s]'hs) = 0 := by rw [hsw]; exact h0
      have hst : s ≠ t := fun he => hnw (by rw [← hsw]; simp only [he])
      obtain ⟨c, hbet, hc1, hc2, _, _, _, hcc⟩ := hmid_c s hs hsH hst
      obtain ⟨hs1, hs2⟩ := hlo_s s hs hsH
      have hsup2 : ∀ q ∈ L, 0 ≤ det2 (xs[t]'htm) (xs[t + 1]'(by omega)) q :=
        fun q hq => by simpa [e2] using (harc t htm).2 q hq
      have hsz2 : 0 < det2 (xs[t]'htm) (xs[t + 1]'(by omega)) z := by
        rw [det2_cyc]; simpa [e2] using (harc t htm).1
      rcases hbet with ⟨hsc, hct⟩ | ⟨htc, hcs⟩
      · exact not_corner_between_on_supporting_line hL hz hnd hmem lo hi hdet_lt
          (hi_ne t (t + 1) htm (by omega) (by omega)) hsz2 hsup2
          s c t hhi hs1 hsc hct (by omega) h0s (det2_self13 _ _) hcc
      · exact not_corner_between_on_supporting_line hL hz hnd hmem lo hi hdet_lt
          (hi_ne t (t + 1) htm (by omega) (by omega)) hsz2 hsup2
          t c s hhi (by omega) htc hcs hs2 (det2_self13 _ _) h0s hcc
  have hHsc : StrictConvexPos H := by
    have hci0 : isCorner i0 := hi0_eq ▸ (hc_mem 0 (by omega)).2.2
    have hci1 : isCorner i1 := hi1_eq ▸ (hc_mem 3 (by omega)).2.2
    have hci2 : isCorner i2 := hi2_eq ▸ (hc_mem 6 (by omega)).2.2
    have hci3 : isCorner i3 := hi3_eq ▸ (hc_mem 9 (by omega)).2.2
    have hci4 : isCorner i4 := hi4_eq ▸ (hc_mem 12 (by omega)).2.2
    have hsup_at : ∀ (t : ℕ) (ht1 : lo + 2 ≤ t) (ht2 : t ≤ hi - 2) (htC : isCorner t),
        xs[t]'(by omega) ∈ H →
        ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ H, w ≠ xs[t]'(by omega) → f w < f (xs[t]'(by omega)) := by
      intro t ht1 ht2 htC hut
      have hpair := hedge_strict t ht1 ht2 htC hut
      exact strict_sup_of_det2_edges hpair.1 hpair.2
    have h5m := mem_five_tuple p0 p1 p2 p3 p4
    have f0 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p0 → f w < f p0 :=
      hsup_at i0 hlo_i0 (by omega) hci0 h5m.1
    have f1 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p1 → f w < f p1 :=
      hsup_at i1 (by omega) (by omega) hci1 h5m.2.1
    have f2 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p2 → f w < f p2 :=
      hsup_at i2 (by omega) (by omega) hci2 h5m.2.2.1
    have f3 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p3 → f w < f p3 :=
      hsup_at i3 (by omega) (by omega) hci3 h5m.2.2.2.1
    have f4 : ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w ∈ ({p0, p1, p2, p3, p4} : Finset Pt), w ≠ p4 → f w < f p4 :=
      hsup_at i4 (by omega) hi4_hi hci4 h5m.2.2.2.2
    exact strictConvexPos_five_from_edges f0 f1 f2 f3 f4
  have hex_p : ∃ p ∈ S, p ∈ convexHull ℝ (H : Set Pt) ∧ p ∉ H := by
    by_contra h; push Not at h; exact hno5 H ⟨hHsubL.trans hLS, hHcard, hHsc, h⟩
  obtain ⟨p, hpS, hpconv, hpnotH⟩ := hex_p
  have hpnotL : p ∉ L := by
    intro hpL
    obtain ⟨f, hfne, hfle⟩ := hL p hpL
    have hex_u : ∃ u ∈ H, f u = f p := by
      by_contra hall; push Not at hall
      exact lt_irrefl (f p) (lin_lt_of_mem_convexHull
        (fun u hu => lt_of_le_of_ne (hfle u (hHsubL hu)) (hall u hu)) hpconv)
    obtain ⟨u, huH, hfup⟩ := hex_u
    obtain ⟨t, ht, hut⟩ := List.getElem_of_mem ((hmem u).mpr (hHsubL huH))
    have ht_info : lo + 2 ≤ t ∧ t ≤ hi - 2 ∧ isCorner t := by
      have hinj : ∀ {a b : ℕ} {ha : a < m} {hb : b < m}, xs[a]'ha = xs[b]'hb → a = b :=
        fun he => (List.Nodup.getElem_inj_iff hnd).mp he
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at huH
      rcases huH with h | h | h | h | h <;>
        (have he := hinj (ha := ht) (hb := by omega) (hut.trans h); subst he;
         exact ⟨by omega, by omega, by
           first | exact hi0_eq ▸ (hc_mem 0 (by omega)).2.2 | exact hi1_eq ▸ (hc_mem 3 (by omega)).2.2
                 | exact hi2_eq ▸ (hc_mem 6 (by omega)).2.2 | exact hi3_eq ▸ (hc_mem 9 (by omega)).2.2
                 | exact hi4_eq ▸ (hc_mem 12 (by omega)).2.2⟩)
    obtain ⟨hg1, hg2⟩ := hedge_strict t ht_info.1 ht_info.2.1 ht_info.2.2 (hut.symm ▸ huH)
    obtain ⟨_, _, _, hc⟩ := ht_info.2.2
    have hf_tp : f (xs[t]'ht) = f p := by rw [hut, hfup]
    have ⟨hf1, hf2⟩ := eq_of_max_at_corner hc
      (by rw [hf_tp]; exact hfle _ ((hmem _).mp (List.getElem_mem (by omega))))
      (by rw [hf_tp]; exact hfle _ ((hmem _).mp (List.getElem_mem (by omega))))
      hf_tp.symm hpconv (fun he => hpnotH (he ▸ hut.symm ▸ huH)) hg1 hg2
    have hcol := collinear_of_lin_eq hfne (c := f (xs[t]'ht))
      (L := {xs[t - 1]'(by omega), xs[t]'ht, xs[t + 1]'(by omega)})
      (fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> first | assumption | rfl)
    have hz0 := det2_eq_zero_of_collinear (by simpa using hcol); linarith only [hc, hz0]
  have hpI : p ∈ I := (hS_part p hpS (convexHull_mono (Finset.coe_subset.mpr hHsubL) hpconv)).resolve_left hpnotL
  have hp_left : 0 < det2 z (xs[lo]'hlo) p :=
    det2_pos_of_mem_convexHull (fun w hw => by
      simp only [Finset.mem_coe, H, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact hdet_lt lo _ le_rfl (by omega) (by omega) (by omega)) hpconv
  have hp_right : 0 < det2 z p (xs[hi]'hhi) := by
    have hneg_all : ∀ w ∈ (H : Set Pt), det2 z (xs[hi]'hhi) w < 0 := by
      intro w hw
      simp only [Finset.mem_coe, H, Finset.mem_insert, Finset.mem_singleton] at hw
      have hpos_w : 0 < det2 z w (xs[hi]'hhi) := by
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact hdet_lt i0 hi (by omega) (by omega) le_rfl hhi
        · exact hdet_lt i1 hi (by omega) (by omega) le_rfl hhi
        · exact hdet_lt i2 hi (by omega) (by omega) le_rfl hhi
        · exact hdet_lt i3 hi (by omega) (by omega) le_rfl hhi
        · exact hdet_lt i4 hi (by omega) (by omega) le_rfl hhi
      rw [det2_swap23]; exact neg_lt_zero.mpr hpos_w
    have hneg := det2_neg_of_mem_convexHull hneg_all hpconv
    rw [det2_swap23] at hneg; exact neg_lt_zero.mp hneg
  exact ⟨p, hpI, hp_left, hp_right,
    det2_neg_of_mem_convexHull (fun w hw => by
      simp only [Finset.mem_coe, H, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hcorner_neg i0 hlo_i0 (by omega) (hi0_eq ▸ (hc_mem 0 (by omega)).2.2)
      · exact hcorner_neg i1 (by omega) (by omega) (hi1_eq ▸ (hc_mem 3 (by omega)).2.2)
      · exact hcorner_neg i2 (by omega) (by omega) (hi2_eq ▸ (hc_mem 6 (by omega)).2.2)
      · exact hcorner_neg i3 (by omega) (by omega) (hi3_eq ▸ (hc_mem 9 (by omega)).2.2)
      · exact hcorner_neg i4 (by omega) hi4_hi (hi4_eq ▸ (hc_mem 12 (by omega)).2.2)) hpconv⟩

/-- A point `w` in `InStrictInterior L` strictly past chord `(a, b)` (with `0 < det2 z a b`)
must lie strictly inside angular sector `(a, b)`. -/
private lemma sector_of_chord_neg {L : Finset Pt} {z a b w : Pt}
    (hL : ConvexPos L) (hz : InStrictInterior L z) (hwL : InStrictInterior L w)
    (haL : a ∈ L) (hbL : b ∈ L)
    (hab : 0 < det2 z a b) (hneg : det2 a b w < 0) :
    0 < det2 z a w ∧ 0 < det2 z w b := by
  have hid := det2_id4 z a b w
  have h1 : 0 < det2 z a w := by
    by_contra hnp; push Not at hnp
    have h2 : 0 < det2 z w b := by linarith
    have hwa : 0 < det2 w b a := by rw [det2_cyc, det2_swap23]; linarith
    -- a lies in conv{z, w, b} with positive weight on w ∈ InStrictInterior L!
    have ha_in : InStrictInterior L a := by
      set d := det2 z w b
      set c1 := det2 w b a / d; set c2 := det2 b z a / d; set c3 := det2 z w a / d
      have hc1 : 0 < c1 := div_pos hwa h2
      have hc2 : 0 < c2 := div_pos (by rw [det2_cyc2]; exact hab) h2
      have hc3 : 0 ≤ c3 := div_nonneg (by rw [det2_swap23]; linarith) h2.le
      have hsum : c1 + c2 + c3 = 1 := by
        have : det2 w b a + det2 b z a + det2 z w a = det2 z w b := by unfold det2; ring
        simp only [c1, c2, c3]; field_simp [h2.ne']; linarith
      have heq : c1 • z + c2 • w + c3 • b = a := bary_eq_pt h2.ne'
      refine ⟨subset_convexHull ℝ _ haL, fun f hf => ?_⟩
      obtain ⟨qz, hqzL, hqz⟩ := hz.2 f hf
      obtain ⟨qw, hqwL, hqw⟩ := hwL.2 f hf
      by_cases q1 : f qz < f a
      · exact ⟨qz, hqzL, q1⟩
      · by_cases q2 : f qw < f a
        · exact ⟨qw, hqwL, q2⟩
        · refine ⟨b, hbL, ?_⟩
          push Not at q1 q2
          have hfa : f a = c1 * f z + c2 * f w + c3 * f b := by rw [← heq]; simp [smul_eq_mul]
          have h1' : f a < f z := lt_of_le_of_lt q1 hqz
          have h2'' : f a < f w := lt_of_le_of_lt q2 hqw
          nlinarith [mul_pos hc1 (sub_pos.mpr h1'), mul_pos hc2 (sub_pos.mpr h2''),
            show c1 * f z + c2 * f w + c3 * f b - f a =
              c1 * (f z - f a) + c2 * (f w - f a) + c3 * (f b - f a) by linear_combination f a * hsum]
    exact not_onBoundary_of_inStrictInterior ha_in (hL a haL)
  have h2 : 0 < det2 z w b := by
    by_contra hnp; push Not at hnp
    have hb_in : InStrictInterior L b := by
      set d := det2 z a w
      set c1 := det2 a w b / d; set c2 := det2 w z b / d; set c3 := det2 z a b / d
      have hc1 : 0 < c1 := div_pos (by rw [det2_swap23]; linarith) h1
      have hc2 : 0 ≤ c2 := div_nonneg (by rw [det2_cyc2, det2_swap23]; linarith) h1.le
      have hc3 : 0 < c3 := div_pos hab h1
      have hsum : c1 + c2 + c3 = 1 := by
        have : det2 a w b + det2 w z b + det2 z a b = det2 z a w := by unfold det2; ring
        simp only [c1, c2, c3]; field_simp [h1.ne']; linarith
      have heq : c1 • z + c2 • a + c3 • w = b := bary_eq_pt h1.ne'
      refine ⟨subset_convexHull ℝ _ hbL, fun f hf => ?_⟩
      obtain ⟨qz, hqzL, hqz⟩ := hz.2 f hf
      obtain ⟨qw, hqwL, hqw⟩ := hwL.2 f hf
      by_cases q1 : f qz < f b
      · exact ⟨qz, hqzL, q1⟩
      · by_cases q2 : f qw < f b
        · exact ⟨qw, hqwL, q2⟩
        · refine ⟨a, haL, ?_⟩
          push Not at q1 q2
          have hfb : f b = c1 * f z + c2 * f a + c3 * f w := by rw [← heq]; simp [smul_eq_mul]
          have h1' : f b < f z := lt_of_le_of_lt q1 hqz
          have h2'' : f b < f w := lt_of_le_of_lt q2 hqw
          nlinarith [mul_pos hc1 (sub_pos.mpr h1'), mul_pos hc3 (sub_pos.mpr h2''),
            show c1 * f z + c2 * f a + c3 * f w - f b =
              c1 * (f z - f b) + c2 * (f a - f b) + c3 * (f w - f b) by linear_combination f b * hsum]
    exact not_onBoundary_of_inStrictInterior hb_in (hL b hbL)
  exact ⟨h1, h2⟩

/-- Any point `w` strictly inside angular sector `(a, b)` of the same `half z` value shares that `half z`. -/
private lemma half_eq_of_det2_between {z a b w : Pt}
    (hsame : half z a = half z b) (hab : 0 < det2 z a b)
    (h1 : 0 < det2 z a w) (h2 : 0 < det2 z w b) :
    half z w = half z a := by
  have ha : a ≠ z := fun h => by rw [h, det2_self12] at h1; linarith
  have hb : b ≠ z := fun h => by rw [h, det2_self13] at h2; linarith
  have hw : w ≠ z := fun h => by rw [h, det2_self13] at h1; linarith
  cases ha' : half z a
  · cases hw' : half z w
    · rfl
    · exfalso; exact half_not_in_between_false ha hb hw ha' (hsame.symm.trans ha') hw' hab h1 h2
  · cases hw' : half z w
    · exfalso; exact half_not_in_between_true ha hb hw ha' (hsame.symm.trans ha') hw' hab h1 h2
    · rfl

/-- Layer-size bound: `L.card < 15 * ℓ * (L_next.card + 2)`. -/
private lemma layer_step_bound {S L I : Finset Pt} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (hL : ConvexPos L) (hLS : L ⊆ S) (hIS : I ⊆ S)
    (hI_eq : ∀ p ∈ I, InStrictInterior L p)
    (hnoL : ∀ T ⊆ S, T.card = ℓ → ¬ Collinear ℝ (T : Set Pt))
    (hno5 : ∀ H : Finset Pt, ¬ IsFiveHole S H)
    (hS_part : ∀ p ∈ S, p ∈ convexHull ℝ (L : Set Pt) → p ∈ L ∨ p ∈ I) :
    let L_next := @Finset.filter _ (OnBoundary I) (Classical.decPred _) I
    L.card < 15 * ℓ * (L_next.card + 2) := by
  classical
  intro L_next
  by_cases hnc : Collinear ℝ (L : Set Pt)
  · have hLlt : L.card < ℓ := by
      by_contra hge; push Not at hge
      obtain ⟨T, hTL, hTc⟩ := Finset.exists_subset_card_eq hge
      exact hnoL T (hTL.trans hLS) hTc (hnc.subset (Finset.coe_subset.mpr hTL))
    nlinarith
  · let z := (L.card : ℝ)⁻¹ • ∑ w ∈ L, w
    have hz : InStrictInterior L z := centroid_inStrictInterior hnc
    have hL3 : 3 ≤ L.card := (card_ge_three_of_inStrictInterior hz).2
    obtain ⟨xs, hnd, hlen, hmem, hpw⟩ := exists_polar_sorted_list hL hz
    let hi_cnt := (xs.filter (fun p => half z p)).length
    let lo_cnt := (xs.filter (fun p => !half z p)).length
    have hsplit : hi_cnt + lo_cnt = xs.length := by
      have aux : ∀ (q : Pt → Bool) (ys : List Pt),
          (ys.filter q).length + (ys.filter (fun p => !q p)).length = ys.length := by
        intro q ys; induction ys with
        | nil => simp
        | cons a t iht =>
          cases hq : q a <;> simp only [List.filter_cons, hq, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> (have := iht; omega)
      exact aux (fun p => half z p) xs
    have hhi_pref : ∀ (t : ℕ) (ht : t < xs.length), (t < hi_cnt ↔ half z (xs[t]'ht) = true) := by
      have hmono : ∀ (a b : ℕ) (hab : a < b) (hb : b < xs.length),
          half z (xs[a]'(by omega)) = false → half z (xs[b]'hb) = false := by
        intro a b hab hb ha
        rcases List.pairwise_iff_getElem.mp hpw a b (by omega) hb hab with ⟨h1, _⟩ | ⟨hh, _⟩
        · rw [ha] at h1; cases h1
        · exact hh.symm.trans ha
      have aux : ∀ (ys : List Pt),
          (∀ (a b : ℕ) (hab : a < b) (hb : b < ys.length),
            half z (ys[a]'(by omega)) = false → half z (ys[b]'hb) = false) →
          ∀ (t : ℕ) (ht : t < ys.length),
            (t < (ys.filter (fun p => half z p)).length ↔ half z (ys[t]'ht) = true) := by
        intro ys; induction ys with
        | nil => intro _ t ht; simp at ht
        | cons x rest ih =>
          intro hm t ht
          have hmr : ∀ (a b : ℕ) (hab : a < b) (hb : b < rest.length),
              half z (rest[a]'(by omega)) = false → half z (rest[b]'hb) = false :=
            fun a b hab hb ha => hm (a + 1) (b + 1) (by omega) (by simpa using hb) (by simpa using ha)
          cases hx : half z x
          · have hrest_f : ∀ (u : ℕ) (hu : u < rest.length), half z (rest[u]'hu) = false :=
              fun u hu => hm 0 (u + 1) (by omega) (by simpa using hu) (by simpa using hx)
            have hnil : rest.filter (fun p => half z p) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp; simp [hrest_f u hu]
            simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, hnil, List.length_nil]
            cases t with
            | zero => simp [hx]
            | succ k => simp [hrest_f k (by simpa using ht)]
          · simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons]
            cases t with
            | zero => simp [hx]
            | succ k => simpa [Nat.succ_lt_succ_iff] using ih hmr k (by simpa using ht)
      exact aux xs hmono
    let q1 := hi_cnt / (15 * ℓ)
    let q2 := lo_cnt / (15 * ℓ)
    let blkLo (j : Fin (q1 + q2)) : ℕ :=
      if j.1 < q1 then j.1 * (15 * ℓ) else hi_cnt + (j.1 - q1) * (15 * ℓ)
    let blkHi (j : Fin (q1 + q2)) : ℕ := blkLo j + 15 * ℓ - 1
    have hblk_valid : ∀ j : Fin (q1 + q2),
        blkHi j < xs.length ∧ blkLo j < blkHi j ∧ blkHi j - blkLo j + 1 = 15 * ℓ := by
      intro j; dsimp [blkHi, blkLo]; split_ifs with h
      · have hb : (j.1 + 1) * (15 * ℓ) ≤ hi_cnt :=
          le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)) (Nat.div_mul_le_self _ _)
        rw [Nat.add_mul, one_mul] at hb
        exact ⟨by omega, by omega, by omega⟩
      · have hj2 : j.1 - q1 < q2 := by omega
        have hb : (j.1 - q1 + 1) * (15 * ℓ) ≤ lo_cnt :=
          le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj2)) (Nat.div_mul_le_self _ _)
        rw [Nat.add_mul, one_mul] at hb
        exact ⟨by omega, by omega, by omega⟩
    have hblk_same : ∀ j : Fin (q1 + q2),
        half z (xs[blkLo j]'(by have := hblk_valid j; omega)) =
        half z (xs[blkHi j]'(hblk_valid j).1) := by
      intro j; have hv := hblk_valid j
      dsimp [blkHi, blkLo] at hv ⊢
      split_ifs at hv ⊢ with h
      · have hb : (j.1 + 1) * (15 * ℓ) ≤ hi_cnt :=
          le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)) (Nat.div_mul_le_self _ _)
        rw [Nat.add_mul, one_mul] at hb
        rw [(hhi_pref _ (by omega)).mp (by omega), (hhi_pref _ hv.1).mp (by omega)]
      · have h1 : half z (xs[hi_cnt + (j.1 - q1) * (15 * ℓ)]'(by omega)) = false := by
          cases hh : half z (xs[hi_cnt + (j.1 - q1) * (15 * ℓ)]'(by omega))
          · rfl
          · have := (hhi_pref _ (by omega)).mpr hh; omega
        have h2 : half z (xs[hi_cnt + (j.1 - q1) * (15 * ℓ) + 15 * ℓ - 1]'hv.1) = false := by
          cases hh : half z (xs[hi_cnt + (j.1 - q1) * (15 * ℓ) + 15 * ℓ - 1]'hv.1)
          · rfl
          · have := (hhi_pref _ hv.1).mpr hh; omega
        rw [h1, h2]
    have hchoose : ∀ j : Fin (q1 + q2),
        ∃ w ∈ L_next,
          0 < det2 z (xs[blkLo j]'(by have := hblk_valid j; omega)) w ∧
          0 < det2 z w (xs[blkHi j]'(hblk_valid j).1) := by
      intro j
      have hv := hblk_valid j
      have hlo_j : blkLo j < xs.length := by omega
      have hsame_j := hblk_same j
      obtain ⟨p, hpI, _, _, hp3⟩ :=
        block_five_corners hℓ hL hz hLS hIS hnoL hno5 hS_part hnd hmem hpw (by omega)
          (blkLo j) (blkHi j) hv.1 hv.2.2 hsame_j
      have hpconv : p ∈ convexHull ℝ (L_next : Set Pt) := by
        have := mem_convexHull_boundary I hpI
        have heq : (L_next : Set Pt) = {v : Pt | v ∈ I ∧ OnBoundary I v} := by ext v; simp [L_next]
        rwa [heq]
      by_contra hall; push Not at hall
      have hnonneg : ∀ w ∈ (L_next : Set Pt), 0 ≤ det2 (xs[blkLo j]'hlo_j) (xs[blkHi j]'hv.1) w := by
        intro w hw; by_contra hneg; push Not at hneg
        have hab : 0 < det2 z (xs[blkLo j]'hlo_j) (xs[blkHi j]'hv.1) := by
          rcases List.pairwise_iff_getElem.mp hpw (blkLo j) (blkHi j) hlo_j hv.1 hv.2.1 with ⟨a, b⟩ | ⟨_, d⟩
          · rw [hsame_j] at a; rw [a] at b; cases b
          · exact d
        have ⟨d1, d2⟩ := sector_of_chord_neg hL hz (hI_eq w (Finset.mem_filter.mp hw).1)
          ((hmem _).mp (List.getElem_mem hlo_j)) ((hmem _).mp (List.getElem_mem hv.1)) hab hneg
        linarith [hall w hw d1]
      linarith [det2_nonneg_of_mem_convexHull hnonneg hpconv]
    choose f hfL hf1 hf2 using hchoose
    have hfinj : Function.Injective f := by
      intro j1 j2 heq; by_contra hne
      wlog hlt : j1.1 < j2.1 generalizing j1 j2
      · exact this heq.symm (Ne.symm hne) (by omega)
      have hv1 := hblk_valid j1; have hv2 := hblk_valid j2
      have hlo1 : blkLo j1 < xs.length := by omega
      have hlo2 : blkLo j2 < xs.length := by omega
      have hsame_f : ∀ j : Fin (q1 + q2),
          half z (f j) = half z (xs[blkLo j]'(by have := hblk_valid j; omega)) := fun j => by
        have hv := hblk_valid j
        have hab : 0 < det2 z (xs[blkLo j]'(by omega)) (xs[blkHi j]'hv.1) := by
          rcases List.pairwise_iff_getElem.mp hpw (blkLo j) (blkHi j) (by omega) hv.1 hv.2.1 with ⟨a, b⟩ | ⟨_, d⟩
          · rw [hblk_same j] at a; rw [a] at b; cases b
          · exact d
        exact half_eq_of_det2_between (hblk_same j) hab (hf1 j) (hf2 j)
      have hheq : half z (xs[blkLo j1]'hlo1) = half z (xs[blkLo j2]'hlo2) :=
        (hsame_f j1).symm.trans ((congrArg (half z) heq).trans (hsame_f j2))
      have hlt_idx : blkHi j1 < blkLo j2 := by
        dsimp [blkHi, blkLo] at hheq ⊢
        split_ifs at hheq ⊢ with c1 c2
        · have : j1.1 + 1 ≤ j2.1 := hlt
          have := Nat.mul_le_mul_right (15 * ℓ) this
          rw [Nat.add_mul, one_mul] at this; omega
        · have h1 : half z (xs[j1.1 * (15 * ℓ)]'(by dsimp [blkLo] at hlo1; simp [c1] at hlo1; exact hlo1)) = true :=
            (hhi_pref _ _).mp (by
              have : (j1.1 + 1) * (15 * ℓ) ≤ hi_cnt :=
                le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c1)) (Nat.div_mul_le_self _ _)
              nlinarith)
          have h2 : half z (xs[hi_cnt + (j2.1 - q1) * (15 * ℓ)]'(by dsimp [blkLo] at hlo2; simp [c2] at hlo2; exact hlo2)) = false := by
            cases hh : half z (xs[hi_cnt + (j2.1 - q1) * (15 * ℓ)]'(by dsimp [blkLo] at hlo2; simp [c2] at hlo2; exact hlo2))
            · rfl
            · have := (hhi_pref _ _).mpr hh; omega
          rw [h1, h2] at hheq; cases hheq
        · omega
        · have : j1.1 - q1 + 1 ≤ j2.1 - q1 := by omega
          have := Nat.mul_le_mul_right (15 * ℓ) this
          rw [Nat.add_mul, one_mul] at this; omega
      have d_mid : 0 < det2 z (xs[blkHi j1]'hv1.1) (xs[blkLo j2]'hlo2) := by
        rcases List.pairwise_iff_getElem.mp hpw (blkHi j1) (blkLo j2) hv1.1 hlo2 hlt_idx with ⟨a, b⟩ | ⟨_, d⟩
        · rw [(hblk_same j1).symm.trans hheq] at a; rw [a] at b; cases b
        · exact d
      have d_1 : 0 < det2 z (f j1) (xs[blkHi j1]'hv1.1) := hf2 j1
      have d_2 : 0 < det2 z (xs[blkLo j2]'hlo2) (f j1) := heq ▸ hf1 j2
      have d_tr := polar_same_half_trans
        (fun h => by rw [h, det2_self12] at d_1; linarith)
        (fun h => by rw [h, det2_self12] at d_mid; linarith)
        (fun h => by rw [h, det2_self13] at d_mid; linarith)
        ((hsame_f j1).trans (hblk_same j1)) ((hblk_same j1).symm.trans hheq) d_1 d_mid
      rw [det2_swap23] at d_tr; linarith
    have hq_le : q1 + q2 ≤ L_next.card := by
      calc q1 + q2 = Fintype.card (Fin (q1 + q2)) := (Fintype.card_fin _).symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ L_next.card := Finset.card_le_card (fun w hw => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hfL j)
    have h1 : hi_cnt < 15 * ℓ * (q1 + 1) := by
      have := Nat.lt_div_mul_add (a := hi_cnt) (b := 15 * ℓ) (by omega)
      change hi_cnt < q1 * (15 * ℓ) + 15 * ℓ at this; nlinarith
    have h2 : lo_cnt < 15 * ℓ * (q2 + 1) := by
      have := Nat.lt_div_mul_add (a := lo_cnt) (b := 15 * ℓ) (by omega)
      change lo_cnt < q2 * (15 * ℓ) + 15 * ℓ at this; nlinarith
    have hLlen : L.card = xs.length := hlen.symm
    nlinarith

/-- Helper: if `x ∈ L`, `y ∈ L`, `p, q ∈ InStrictInterior L`, and `0 < det2 x y p ∧ 0 < det2 x y q`,
`0 < det2 y q p`, `0 < det2 q p x`, `0 < det2 p x y`, then every `w ∈ conv{x, y, q, p}` with
`0 < det2 x y w` lies in `InStrictInterior L`. -/
private lemma inStrictInterior_quad_pos {L : Finset Pt} {x y q p w : Pt}
    (hxL : x ∈ L) (hyL : y ∈ L) (hpI : InStrictInterior L p) (hqI : InStrictInterior L q)
    (hxyp : 0 < det2 x y p) (hyqp : 0 < det2 y q p)
    (hqpx : 0 < det2 q p x) (hpxy : 0 < det2 p x y) (hxyq : 0 < det2 x y q)
    (hwconv : w ∈ convexHull ℝ ({x, y, q, p} : Set Pt)) (hpos : 0 < det2 x y w) :
    InStrictInterior L w := by
  have h4 := (mem_convexHull_quad_iff hxyq hyqp hqpx hpxy).mp hwconv
  by_cases hyp : 0 ≤ det2 y p w
  · exact inStrictInterior_of_mem_triple_interior (subset_convexHull ℝ _ hxL) (subset_convexHull ℝ _ hyL)
      hpI hxyp ((mem_convexHull_triple_iff hxyp).mpr ⟨hpos.le, hyp, h4.2.2.2⟩) hpos
  · push Not at hyp
    have hpy : 0 ≤ det2 p y w := by rw [det2_swap12]; linarith
    have hqpy : 0 < det2 q p y := by rw [det2_cyc]; exact hyqp
    have hw_tri : w ∈ convexHull ℝ ({q, p, y} : Set Pt) :=
      (mem_convexHull_triple_iff hqpy).mpr ⟨h4.2.2.1, hpy, h4.2.1⟩
    set c1 := det2 p y w / det2 q p y; set c2 := det2 y q w / det2 q p y; set c3 := det2 q p w / det2 q p y
    have hc1 : 0 ≤ c1 := div_nonneg hpy hqpy.le
    have hc2 : 0 ≤ c2 := div_nonneg h4.2.1 hqpy.le
    have hc3 : 0 ≤ c3 := div_nonneg h4.2.2.1 hqpy.le
    have hsum : c1 + c2 + c3 = 1 := by
      have : det2 p y w + det2 y q w + det2 q p w = det2 q p y := by unfold det2; ring
      simp only [c1, c2, c3]; field_simp [hqpy.ne']; linarith
    have heq : c1 • q + c2 • p + c3 • y = w := bary_eq_pt hqpy.ne'
    have hw_convL : w ∈ convexHull ℝ (L : Set Pt) :=
      convexHull_min (fun u hu => by
        rcases hu with rfl | rfl | rfl
        · exact hqI.1
        · exact hpI.1
        · exact subset_convexHull ℝ _ hyL) (convex_convexHull ℝ _) hw_tri
    refine ⟨hw_convL, fun f hf => ?_⟩
    obtain ⟨mq, hmq, hmq_lt⟩ := hqI.2 f hf
    obtain ⟨mp, hmp, hmp_lt⟩ := hpI.2 f hf
    by_cases b1 : f mq < f w
    · exact ⟨mq, hmq, b1⟩
    · by_cases b2 : f mp < f w
      · exact ⟨mp, hmp, b2⟩
      · refine ⟨y, hyL, ?_⟩
        push Not at b1 b2
        have hfw : f w = c1 * f q + c2 * f p + c3 * f y := by rw [← heq]; simp [smul_eq_mul]
        have h1' : f w < f q := lt_of_le_of_lt b1 hmq_lt
        have h2' : f w < f p := lt_of_le_of_lt b2 hmp_lt
        have hc12 : 0 < c1 + c2 := by
          by_contra hz0; push Not at hz0
          have hc1z : c1 = 0 := by linarith
          have hc2z : c2 = 0 := by linarith
          have hc3o : c3 = 1 := by linarith
          have hwy : w = y := by rw [← heq, hc1z, hc2z, hc3o]; simp
          rw [hwy, det2_self23] at hpos; linarith
        by_contra hfy; push Not at hfy
        have hpos12 : 0 < c1 * (f q - f w) + c2 * (f p - f w) := by
          rcases lt_or_eq_of_le hc1 with h | h
          · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr h1'))
              (mul_nonneg hc2 (sub_nonneg.mpr h2'.le))
          · rw [← h] at hc12 ⊢
            have hc2p : 0 < c2 := by linarith
            simp only [zero_mul, zero_add]
            exact mul_pos hc2p (sub_pos.mpr h2')
        have h3nn : 0 ≤ c3 * (f y - f w) := mul_nonneg hc3 (sub_nonneg.mpr hfy)
        have hzero : c1 * (f q - f w) + c2 * (f p - f w) + c3 * (f y - f w) = 0 := by
          have hfb := congrArg (· * f w) hsum; linarith
        linarith

/-- If `v` lies in the closed angular cone `(p, q)` from `z ∈ conv(L')` and `v ∉ conv(L')`,
then `v` lies strictly on the negative side of chord `(p, q)`. -/
private lemma ray_neg_of_not_hull {L' : Finset Pt} {z p q v : Pt}
    (hz' : z ∈ convexHull ℝ (L' : Set Pt)) (hpL' : p ∈ L') (hqL' : q ∈ L')
    (hpq_z : 0 < det2 z p q) (hnot : v ∉ convexHull ℝ (L' : Set Pt))
    (h1 : 0 ≤ det2 z p v) (h2 : 0 ≤ det2 z v q) (hsum_pos : 0 < det2 z p v + det2 z v q) :
    det2 p q v < 0 := by
  have hsum : det2 z p v + det2 z v q = det2 p q z - det2 p q v := by unfold det2; ring
  have hden_pos : 0 < det2 p q z - det2 p q v := by linarith
  have hpqz : 0 < det2 p q z := by rw [det2_cyc]; exact hpq_z
  set t := det2 p q z / (det2 p q z - det2 p q v)
  have ht_pos : 0 < t := div_pos hpqz hden_pos
  set a := (1 - t) • z + t • v
  have ha_sub : a = z + t • (v - z) := by
    apply pt_ext <;> (simp only [a, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  have hd0 : det2 p q a = 0 := by
    rw [det2_affine p q z v (1 - t) t (by ring)]
    dsimp only [t]; field_simp [hden_pos.ne']; ring
  have ha1 : 0 ≤ det2 z p a := by
    have : det2 z p (z + t • (v - z)) = t * det2 z p v := by unfold det2; simp; ring
    rw [ha_sub, this]; exact mul_nonneg ht_pos.le h1
  have ha2 : 0 ≤ det2 z a q := by
    have : det2 z (z + t • (v - z)) q = t * det2 z v q := by unfold det2; simp; ring
    rw [ha_sub, this]; exact mul_nonneg ht_pos.le h2
  have ha_conv : a ∈ convexHull ℝ (L' : Set Pt) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hpL') (subset_convexHull ℝ _ hqL')
      (mem_segment_of_cone hpq_z hd0 ha1 ha2)
  have ht_lt : t < 1 := by
    by_contra hge; push Not at hge
    have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    have hinv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
    have hv_eq : v = (1 - t⁻¹) • z + t⁻¹ • a := by
      have htne : t ≠ 0 := ht_pos.ne'
      apply pt_ext
      · simp only [a, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [htne]; ring
      · simp only [a, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [htne]; ring
    have hvin : v ∈ convexHull ℝ (L' : Set Pt) := by
      rw [hv_eq]
      exact (convex_convexHull ℝ _) hz' ha_conv (sub_nonneg.mpr hinv_le) hinv_nn (by ring)
    exact hnot hvin
  have hlin := det2_affine p q z v (1 - t) t (by ring)
  change det2 p q a = _ at hlin
  rw [hd0] at hlin
  nlinarith

/-- Helper: express `det2` of a 3-point barycentric combination `s•p + t•q + u•z = r` cleanly. -/
private lemma det2_bary3_right {a b p q z r : Pt} {s t u : ℝ}
    (hsum : s + t + u = 1) (hr : s • p + t • q + u • z = r) :
    det2 a b r = s * det2 a b p + t * det2 a b q + u * det2 a b z := by
  rw [← hr]; unfold det2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hsum

private lemma det2_bary3_mid {a p q z r b : Pt} {s t u : ℝ}
    (hsum : s + t + u = 1) (hr : s • p + t • q + u • z = r) :
    det2 a r b = s * det2 a p b + t * det2 a q b + u * det2 a z b := by
  rw [det2_swap23, det2_bary3_right hsum hr, det2_swap23 a b p, det2_swap23 a b q, det2_swap23 a b z]
  ring

private lemma det2_bary3_left {p q z r a b : Pt} {s t u : ℝ}
    (hsum : s + t + u = 1) (hr : s • p + t • q + u • z = r) :
    det2 r a b = s * det2 p a b + t * det2 q a b + u * det2 z a b := by
  rw [← det2_cyc r a b, det2_bary3_right hsum hr, det2_cyc p a b, det2_cyc q a b, det2_cyc z a b]

private lemma follower_empty_quad {S L I L' I' : Finset Pt} {z x y p q : Pt}
    (hL : ConvexPos L) (hL' : ConvexPos L')
    (hL'I : L' ⊆ I) (hI_eq : ∀ u ∈ I, InStrictInterior L u)
    (hI_conv : ∀ u ∈ I, u ∈ convexHull ℝ (L' : Set Pt))
    (hS_part : ∀ u ∈ S, u ∈ convexHull ℝ (L : Set Pt) → u ∈ L ∨ u ∈ I)
    (hS_part' : ∀ u ∈ I, u ∈ convexHull ℝ (L' : Set Pt) → u ∈ L' ∨ u ∈ I')
    (hI'_eq : ∀ u ∈ I', InStrictInterior L' u)
    (hxL : x ∈ L) (hyL : y ∈ L) (hpL' : p ∈ L') (hqL' : q ∈ L')
    (hxy_z : 0 < det2 z x y) (hxy_sup : ∀ u ∈ L, 0 ≤ det2 x y u)
    (hxy_no_L : ∀ u ∈ L, ¬ (0 < det2 z x u ∧ 0 < det2 z u y))
    (hpq_z : 0 < det2 z p q) (hpq_sup : ∀ u ∈ L', 0 ≤ det2 p q u)
    (hpq_no : ∀ u ∈ L', ¬ (0 < det2 z p u ∧ 0 < det2 z u q))
    (hxyp : 0 < det2 x y p) (hxyq : 0 < det2 x y q)
    (hpqy_neg : det2 p q y < 0)
    (hyqp : 0 < det2 y q p) (hqpx : 0 < det2 q p x) (hpxy : 0 < det2 p x y) :
    ∀ w ∈ S, w ∈ convexHull ℝ ({x, y, q, p} : Set Pt) → w ∈ ({x, y, q, p} : Set Pt) := by
  intro w hwS hwconv
  have h4 := (mem_convexHull_quad_iff hxyq hyqp hqpx hpxy).mp hwconv
  have hw_convL : w ∈ convexHull ℝ (L : Set Pt) :=
    convexHull_min (fun u hu => by
      rcases hu with h | h | h | h <;> rw [h]
      · exact subset_convexHull ℝ _ hxL
      · exact subset_convexHull ℝ _ hyL
      · exact (hI_eq q (hL'I hqL')).1
      · exact (hI_eq p (hL'I hpL')).1) (convex_convexHull ℝ _) hwconv
  rcases hS_part w hwS hw_convL with hwL | hwI
  · have h0 : det2 x y w = 0 := by
      refine le_antisymm ?_ (hxy_sup w hwL)
      by_contra hpos; push Not at hpos
      exact not_onBoundary_of_inStrictInterior
        (inStrictInterior_quad_pos hxL hyL (hI_eq p (hL'I hpL')) (hI_eq q (hL'I hqL'))
          hxyp hyqp hqpx hpxy hxyq hwconv hpos) (hL w hwL)
    have hseg : w ∈ segment ℝ x y := mem_segment_of_det2_eq_zero_hull
      (fun u hu => by
        rcases hu with h | h | h | h <;> rw [h]
        · exact Or.inl (left_mem_segment ℝ x y)
        · exact Or.inl (right_mem_segment ℝ x y)
        · exact Or.inr hxyq
        · exact Or.inr hxyp) hwconv h0
    by_cases hwx : w = x
    · exact Or.inl hwx
    · by_cases hwy : w = y
      · exact Or.inr (Or.inl hwy)
      · exfalso
        obtain ⟨s, t, hs, ht, hst, hweq⟩ := hseg
        have hs' : 0 < s := lt_of_le_of_ne hs (fun h => by
          have ht1 : t = 1 := by linarith only [hst, h]
          exact hwy (by rw [← hweq, ← h, ht1, zero_smul, zero_add, one_smul]))
        have ht' : 0 < t := lt_of_le_of_ne ht (fun h => by
          have hs1 : s = 1 := by linarith only [hst, h]
          exact hwx (by rw [← hweq, hs1, ← h, one_smul, zero_smul, add_zero]))
        have d1 : 0 < det2 z x w := by
          rw [← hweq, det2_affine z x x y s t hst, det2_self23]; nlinarith only [ht', hxy_z]
        have d2 : 0 < det2 z w y := by
          rw [← hweq, det2_affine_mid z x y y s t hst, det2_self23]; nlinarith only [hs', hxy_z]
        exact hxy_no_L w hwL ⟨d1, d2⟩
  · have hw_convL' : w ∈ convexHull ℝ (L' : Set Pt) := hI_conv w hwI
    have h0 : det2 p q w = 0 :=
      le_antisymm (by rw [det2_swap12]; linarith only [h4.2.2.1])
        (det2_nonneg_of_mem_convexHull hpq_sup hw_convL')
    rcases hS_part' w hwI hw_convL' with hwL' | hwI'
    · have hseg : w ∈ segment ℝ p q := by
        have hqp_seg := mem_segment_of_det2_eq_zero_hull (a := q) (b := p)
          (fun u hu => by
            rcases hu with h | h | h | h <;> rw [h]
            · exact Or.inr hqpx
            · exact Or.inr (by rw [det2_swap12]; linarith only [hpqy_neg])
            · exact Or.inl (left_mem_segment ℝ q p)
            · exact Or.inl (right_mem_segment ℝ q p)) hwconv (by rw [det2_swap12]; linarith only [h0])
        obtain ⟨s, t, hs, ht, hst, heq⟩ := hqp_seg
        exact ⟨t, s, ht, hs, by linarith only [hst], by rw [add_comm]; exact heq⟩
      by_cases hwp : w = p
      · exact Or.inr (Or.inr (Or.inr hwp))
      · by_cases hwq : w = q
        · exact Or.inr (Or.inr (Or.inl hwq))
        · exfalso
          obtain ⟨s, t, hs, ht, hst, hweq⟩ := hseg
          have hs' : 0 < s := lt_of_le_of_ne hs (fun h => by
            have ht1 : t = 1 := by linarith only [hst, h]
            exact hwq (by rw [← hweq, ← h, ht1, zero_smul, zero_add, one_smul]))
          have ht' : 0 < t := lt_of_le_of_ne ht (fun h => by
            have hs1 : s = 1 := by linarith only [hst, h]
            exact hwp (by rw [← hweq, hs1, ← h, one_smul, zero_smul, add_zero]))
          have d1 : 0 < det2 z p w := by
            rw [← hweq, det2_affine z p p q s t hst, det2_self23]; nlinarith only [ht', hpq_z]
          have d2 : 0 < det2 z w q := by
            rw [← hweq, det2_affine_mid z p q q s t hst, det2_self23]; nlinarith only [hs', hpq_z]
          exact hpq_no w hwL' ⟨d1, d2⟩
    · exfalso
      obtain ⟨u, huL', hlt⟩ := (hI'_eq w hwI').2 (det2Lin p q) (det2Lin_ne_zero (fun h => by
        subst h; rw [det2_self23] at hpq_z; linarith only [hpq_z]))
      have hge := hpq_sup u huL'; rw [det2_eq_det2Lin] at hge h0; linarith only [hge, hlt, h0]

/-- Follower existence and empty 4-hole property (Abel et al. 2011, Claim B part 1). -/
private lemma follower_exists {S L I L' I' : Finset Pt} {z x y : Pt}
    (hL : ConvexPos L) (hL' : ConvexPos L') (hz' : InStrictInterior L' z)
    (hL'I : L' ⊆ I) (hI_eq : ∀ p ∈ I, InStrictInterior L p)
    (hI_conv : ∀ p ∈ I, p ∈ convexHull ℝ (L' : Set Pt))
    (hS_part : ∀ p ∈ S, p ∈ convexHull ℝ (L : Set Pt) → p ∈ L ∨ p ∈ I)
    (hS_part' : ∀ p ∈ I, p ∈ convexHull ℝ (L' : Set Pt) → p ∈ L' ∨ p ∈ I')
    (hI'_eq : ∀ p ∈ I', InStrictInterior L' p)
    (hxL : x ∈ L) (hyL : y ∈ L)
    (hxy_z : 0 < det2 z x y) (hxy_sup : ∀ w ∈ L, 0 ≤ det2 x y w)
    (hxy_no_L : ∀ w ∈ L, ¬ (0 < det2 z x w ∧ 0 < det2 z w y))
    (hxy_emp : ∀ w ∈ L', ¬ (0 < det2 z x w ∧ 0 < det2 z w y)) :
    ∃ p ∈ L', ∃ q ∈ L',
      0 < det2 z p q ∧ (∀ w ∈ L', 0 ≤ det2 p q w) ∧
      (∀ w ∈ L', ¬ (0 < det2 z p w ∧ 0 < det2 z w q)) ∧
      0 ≤ det2 z p x ∧ 0 ≤ det2 z y q ∧
      0 < det2 z x q ∧ 0 < det2 z p y ∧
      0 < det2 x y q ∧ 0 < det2 y q p ∧ 0 < det2 q p x ∧ 0 < det2 p x y ∧
      det2 p q x < 0 ∧ det2 p q y < 0 ∧
      (∀ w ∈ S, w ∈ convexHull ℝ ({x, y, q, p} : Set Pt) → w ∈ ({x, y, q, p} : Set Pt)) := by
  have hxz : x ≠ z := fun h => by subst h; rw [det2_self12] at hxy_z; linarith
  set dx := x 0 - z 0; set dy := x 1 - z 1
  have hs_pos : 0 < dx ^ 2 + dy ^ 2 := by
    by_contra h; push Not at h; exact hxz (pt_ext (by nlinarith) (by nlinarith))
  let e : Pt ≃ₗ[ℝ] Pt := {
    toFun w := mkPt (dx * w 0 + dy * w 1) (-dy * w 0 + dx * w 1)
    invFun w := let s := dx ^ 2 + dy ^ 2
      mkPt ((dx * w 0 - dy * w 1) / s) ((dy * w 0 + dx * w 1) / s)
    left_inv w := by apply pt_ext <;> (simp; field_simp [hs_pos.ne']; ring)
    right_inv w := by apply pt_ext <;> (simp; field_simp [hs_pos.ne']; ring)
    map_add' a b := pt_ext (by simp; ring) (by simp; ring)
    map_smul' c a := pt_ext (by simp; ring) (by simp; ring)
  }
  have hdet_e : ∀ a b c : Pt, det2 (e a) (e b) (e c) = (dx ^ 2 + dy ^ 2) * det2 a b c := by
    intro a b c; unfold det2; simp [e]; ring
  have hL'3 : 3 ≤ L'.card := (card_ge_three_of_inStrictInterior hz').2
  have hL'e_cp : ConvexPos (L'.image e) := by
    intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨f, hf, hle⟩ := hL' w hw
    refine ⟨f.comp e.symm.toLinearMap, fun hz0 => hf (by
      ext q; have := congrArg (· (e q)) hz0; simpa using this), fun u hu => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu; simpa using hle q hq
  have hze : InStrictInterior (L'.image e) (e z) := by
    refine ⟨by
      have himg : convexHull ℝ ((L'.image e : Finset Pt) : Set Pt) = e '' convexHull ℝ (L' : Set Pt) := by
        rw [Finset.coe_image]; exact (e.toLinearMap.image_convexHull _).symm
      rw [himg]; exact ⟨z, hz'.1, rfl⟩, fun f hf => ?_⟩
    obtain ⟨w, hw, hlt⟩ := hz'.2 (f.comp e.toLinearMap) (fun hz0 => hf (by
      ext q; have := congrArg (· (e.symm q)) hz0; simpa using this))
    exact ⟨e w, Finset.mem_image_of_mem e hw, by simpa using hlt⟩
  obtain ⟨ys, _, hlen_e, hmem_e, hpw_e⟩ := exists_polar_sorted_list hL'e_cp hze
  have hlen3 : 3 ≤ ys.length := by rw [hlen_e, Finset.card_image_of_injective _ e.injective]; exact hL'3
  have he_half_x : ∀ w : Pt,
      (half (e z) (e w) = true ↔ 0 < det2 z x w ∨ (det2 z x w = 0 ∧ 0 < dx * (w 0 - z 0) + dy * (w 1 - z 1))) := by
    intro w; rw [half_true_iff]
    have e1 : (e w) 1 - (e z) 1 = det2 z x w := by unfold det2; simp [e, dx, dy]; ring
    have e0 : (e w) 0 - (e z) 0 = dx * (w 0 - z 0) + dy * (w 1 - z 1) := by simp [e]; ring
    rw [e1, e0]
  let xs := ys.map e.symm
  have hxs_mem : ∀ w, w ∈ xs ↔ w ∈ L' := fun w => by
    simp only [xs, List.mem_map]; constructor
    · rintro ⟨u, hu, rfl⟩; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ((hmem_e u).mp hu); simpa using hq
    · intro hw; exact ⟨e w, (hmem_e _).mpr (Finset.mem_image_of_mem e hw), by simp⟩
  have hxs_len : 3 ≤ xs.length := by simpa [xs] using hlen3
  have harc : ∀ (i : ℕ) (hi : i < xs.length),
      let p := xs[i]'hi
      let q := xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))
      0 < det2 z p q ∧ (∀ w ∈ L', 0 ≤ det2 p q w) ∧
      (∀ w ∈ L', ¬ (0 < det2 z p w ∧ 0 < det2 z w q)) := by
    intro i hi
    have hi' : i < ys.length := by simpa [xs] using hi
    have hjm : (i + 1) % ys.length < ys.length := Nat.mod_lt _ (by omega)
    have hprop := polar_arc_props hL'e_cp hze hmem_e hpw_e hlen3 i hi'
    have hx0 : xs[i]'hi = e.symm (ys[i]'hi') := by simp [xs]
    have hq0 : xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega)) =
        e.symm (ys[(i + 1) % ys.length]'hjm) := by simp [xs]
    refine ⟨?_, ?_, ?_⟩
    · have he_eq : det2 (e z) (ys[i]'hi') (ys[(i + 1) % ys.length]'hjm) =
          (dx ^ 2 + dy ^ 2) * det2 z (e.symm (ys[i]'hi')) (e.symm (ys[(i + 1) % ys.length]'hjm)) := by
        simpa using hdet_e z (e.symm (ys[i]'hi')) (e.symm (ys[(i + 1) % ys.length]'hjm))
      rw [hx0, hq0]; nlinarith [hprop.1]
    · intro w hw
      have he_eq : det2 (ys[i]'hi') (ys[(i + 1) % ys.length]'hjm) (e w) =
          (dx ^ 2 + dy ^ 2) * det2 (e.symm (ys[i]'hi')) (e.symm (ys[(i + 1) % ys.length]'hjm)) w := by
        simpa using hdet_e (e.symm (ys[i]'hi')) (e.symm (ys[(i + 1) % ys.length]'hjm)) w
      rw [hx0, hq0]; nlinarith [hprop.2 (e w) (Finset.mem_image_of_mem e hw)]
    · intro w hw ⟨d1, d2⟩
      apply no_det2_between_arc hL'e_cp hze hmem_e hpw_e hlen3 i hi' hprop.1 (Finset.mem_image_of_mem e hw)
      have hx1 : e (xs[i]'hi) = ys[i]'hi' := by simp [xs]
      have hq1 : e (xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))) =
          ys[(i + 1) % ys.length]'hjm := by simp [xs]
      exact ⟨by rw [← hx1, hdet_e]; nlinarith, by rw [← hq1, hdet_e]; nlinarith⟩
  let idx : ℕ := if det2 z x (xs[0]'(by omega)) = 0 ∧ half (e z) (ys[0]'(by omega)) = true
    then 0 else xs.length - 1
  have hidx_lt : idx < xs.length := by dsimp [idx]; split_ifs <;> omega
  set p := xs[idx]'hidx_lt
  set q := xs[(idx + 1) % xs.length]'(Nat.mod_lt _ (by omega))
  have hpL' : p ∈ L' := (hxs_mem p).mp (List.getElem_mem hidx_lt)
  have hqL' : q ∈ L' := (hxs_mem q).mp (List.getElem_mem _)
  obtain ⟨hpq_z, hpq_sup, hpq_no⟩ := harc idx hidx_lt
  have hpx_xq : 0 ≤ det2 z p x ∧ 0 < det2 z x q := by
    by_cases h0 : det2 z x (xs[0]'(by omega)) = 0 ∧ half (e z) (ys[0]'(by omega)) = true
    · have hidx0 : idx = 0 := by simp [idx, h0]
      have hp0 : p = xs[0]'(by omega) := by simp [p, hidx0]
      have hzpx : det2 z p x = 0 := by rw [hp0, det2_swap23]; linarith [h0.1]
      have he0 := (he_half_x (xs[0]'(by omega))).mp (by simpa [xs] using h0.2)
      have hdot : (0 : ℝ) < dx * ((xs[0]'(by omega)) 0 - z 0) + dy * ((xs[0]'(by omega)) 1 - z 1) := by
        rcases he0 with h | ⟨_, h⟩
        · linarith [h0.1]
        · simpa using h
      set s := (dx * ((xs[0]'(by omega)) 0 - z 0) + dy * ((xs[0]'(by omega)) 1 - z 1)) / (dx ^ 2 + dy ^ 2)
      have hs : 0 < s := div_pos hdot hs_pos
      have hdz : det2 z x (xs[0]'(by omega)) = 0 := h0.1
      have hpeq : p = z + s • (x - z) := by
        rw [hp0]; apply pt_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, s]
          have hlin : (dx ^ 2 + dy ^ 2) * ((xs[0]'(by omega)) 0 - z 0) =
              (dx * ((xs[0]'(by omega)) 0 - z 0) + dy * ((xs[0]'(by omega)) 1 - z 1)) * dx := by
            unfold det2 at hdz; dsimp only [dx, dy] at hdz ⊢; linear_combination -dy * hdz
          have hd : dx ^ 2 + dy ^ 2 ≠ 0 := hs_pos.ne'
          calc (xs[0]'(by omega)) 0 = z 0 + ((xs[0]'(by omega)) 0 - z 0) := by ring
            _ = z 0 + ((dx ^ 2 + dy ^ 2) * ((xs[0]'(by omega)) 0 - z 0)) / (dx ^ 2 + dy ^ 2) := by
                rw [mul_div_cancel_left₀ _ hd]
            _ = z 0 + (dx * ((xs[0]'(by omega)) 0 - z 0) + dy * ((xs[0]'(by omega)) 1 - z 1)) /
                (dx ^ 2 + dy ^ 2) * (x 0 - z 0) := by
                rw [hlin, div_mul_eq_mul_div]
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, s]
          have hlin : (dx ^ 2 + dy ^ 2) * ((xs[0]'(by omega)) 1 - z 1) =
              (dx * ((xs[0]'(by omega)) 0 - z 0) + dy * ((xs[0]'(by omega)) 1 - z 1)) * dy := by
            unfold det2 at hdz; dsimp only [dx, dy] at hdz ⊢; linear_combination dx * hdz
          have hd : dx ^ 2 + dy ^ 2 ≠ 0 := hs_pos.ne'
          calc (xs[0]'(by omega)) 1 = z 1 + ((xs[0]'(by omega)) 1 - z 1) := by ring
            _ = z 1 + ((dx ^ 2 + dy ^ 2) * ((xs[0]'(by omega)) 1 - z 1)) / (dx ^ 2 + dy ^ 2) := by
                rw [mul_div_cancel_left₀ _ hd]
            _ = z 1 + (dx * ((xs[0]'(by omega)) 0 - z 0) + dy * ((xs[0]'(by omega)) 1 - z 1)) /
                (dx ^ 2 + dy ^ 2) * (x 1 - z 1) := by
                rw [hlin, div_mul_eq_mul_div]
      have hzxq : 0 < det2 z x q := by
        have hsc : det2 z (z + s • (x - z)) q = s * det2 z x q := by unfold det2; simp; ring
        change 0 < det2 z p q at hpq_z
        rw [hpeq, hsc] at hpq_z; nlinarith
      exact ⟨hzpx.ge, hzxq⟩
    · have hidxl : idx = xs.length - 1 := by simp [idx, h0]
      have hpl : p = xs[xs.length - 1]'(by omega) := by simp [p, hidxl]
      have hq0 : q = xs[0]'(by omega) := by
        have : (xs.length - 1 + 1) % xs.length = 0 := by
          rw [show xs.length - 1 + 1 = xs.length by omega, Nat.mod_self]
        simp [q, hidxl, this]
      have hboth_e := exists_both_halves hze
      have hp_ne_z : p ≠ z := fun h => by
        rw [h] at hpL'; exact not_onBoundary_of_inStrictInterior hz' (hL' _ hpL')
      have hq_true : half (e z) (e q) = true := by
        obtain ⟨u, hu, hut⟩ := hboth_e.1
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem_e u).mpr hu)
        by_contra hqf; have hqf' : half (e z) (e q) = false := Bool.eq_false_iff.mpr hqf
        have heq0 : half (e z) (ys[0]'(by omega)) = false := by simpa [hq0, xs] using hqf'
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hgt
        · rw [hut] at heq0; cases heq0
        · rcases List.pairwise_iff_getElem.mp hpw_e 0 r (by omega) hr hgt with ⟨h1, _⟩ | ⟨hh, _⟩
          · rw [heq0] at h1; cases h1
          · rw [heq0, hut] at hh; cases hh
      have hp_false : half (e z) (e p) = false := by
        obtain ⟨u, hu, huf⟩ := hboth_e.2
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem_e u).mpr hu)
        by_contra hpt; have hpt' : half (e z) (e p) = true := by cases hh : half (e z) (e p) with | false => exact absurd hh hpt | true => rfl
        have hepl : half (e z) (ys[ys.length - 1]'(by omega)) = true := by simpa [hpl, xs] using hpt'
        rcases eq_or_lt_of_le (show r ≤ ys.length - 1 by omega) with heq | hlt
        · subst heq; rw [hepl] at huf; cases huf
        · rcases List.pairwise_iff_getElem.mp hpw_e r (ys.length - 1) hr (by omega) hlt with ⟨_, h2⟩ | ⟨hh, _⟩
          · rw [hepl] at h2; cases h2
          · rw [huf, hepl] at hh; cases hh
      have hzxq : 0 < det2 z x q := by
        rcases (he_half_x q).mp hq_true with h | ⟨hz0, _⟩
        · exact h
        · exfalso; exact h0 ⟨by simpa [hq0] using hz0, by simpa [hq0, xs] using hq_true⟩
      have hzpx : 0 < det2 z p x := by
        have hpf := (half_false_iff (fun h => hp_ne_z (e.injective h))).mp hp_false
        have e1 : (e p) 1 - (e z) 1 = det2 z x p := by unfold det2; simp [e, dx, dy]; ring
        have e0 : (e p) 0 - (e z) 0 = dx * (p 0 - z 0) + dy * (p 1 - z 1) := by simp [e]; ring
        rw [e1, e0] at hpf
        rcases hpf with hlt | ⟨hzeq, hdot⟩
        · rw [det2_swap23]; linarith
        · exfalso
          set s := (dx * (p 0 - z 0) + dy * (p 1 - z 1)) / (dx ^ 2 + dy ^ 2)
          have hs_neg : s < 0 := div_neg_of_neg_of_pos hdot hs_pos
          have hpeq : p = z + s • (x - z) := by
            apply pt_ext
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, s]
              have hlin : (dx ^ 2 + dy ^ 2) * (p 0 - z 0) =
                  (dx * (p 0 - z 0) + dy * (p 1 - z 1)) * dx := by
                unfold det2 at hzeq; dsimp only [dx, dy] at hzeq ⊢; linear_combination -dy * hzeq
              have hd : dx ^ 2 + dy ^ 2 ≠ 0 := hs_pos.ne'
              calc p 0 = z 0 + (p 0 - z 0) := by ring
                _ = z 0 + ((dx ^ 2 + dy ^ 2) * (p 0 - z 0)) / (dx ^ 2 + dy ^ 2) := by
                    rw [mul_div_cancel_left₀ _ hd]
                _ = z 0 + (dx * (p 0 - z 0) + dy * (p 1 - z 1)) / (dx ^ 2 + dy ^ 2) * (x 0 - z 0) := by
                    rw [hlin, div_mul_eq_mul_div]
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, s]
              have hlin : (dx ^ 2 + dy ^ 2) * (p 1 - z 1) =
                  (dx * (p 0 - z 0) + dy * (p 1 - z 1)) * dy := by
                unfold det2 at hzeq; dsimp only [dx, dy] at hzeq ⊢; linear_combination dx * hzeq
              have hd : dx ^ 2 + dy ^ 2 ≠ 0 := hs_pos.ne'
              calc p 1 = z 1 + (p 1 - z 1) := by ring
                _ = z 1 + ((dx ^ 2 + dy ^ 2) * (p 1 - z 1)) / (dx ^ 2 + dy ^ 2) := by
                    rw [mul_div_cancel_left₀ _ hd]
                _ = z 1 + (dx * (p 0 - z 0) + dy * (p 1 - z 1)) / (dx ^ 2 + dy ^ 2) * (x 1 - z 1) := by
                    rw [hlin, div_mul_eq_mul_div]
          have hsc : det2 z (z + s • (x - z)) q = s * det2 z x q := by unfold det2; simp; ring
          change 0 < det2 z p q at hpq_z
          rw [hpeq, hsc] at hpq_z; nlinarith
      exact ⟨hzpx.le, hzxq⟩
  obtain ⟨hzpx, hzxq⟩ := hpx_xq
  have hzyq : 0 ≤ det2 z y q := by
    by_contra hneg; push Not at hneg
    exact hxy_emp q hqL' ⟨hzxq, by rw [det2_swap23]; linarith⟩
  have hzpy : 0 < det2 z p y := by
    have hpl := det2_plucker z p x y q
    nlinarith [mul_nonneg hzpx hzyq, mul_pos hpq_z hxy_z]
  have hxy_ne : x ≠ y := fun h => by subst h; rw [det2_self23] at hxy_z; linarith
  have hxyp : 0 < det2 x y p := by
    obtain ⟨u, huL, hlt⟩ := (hI_eq p (hL'I hpL')).2 (det2Lin x y) (det2Lin_ne_zero hxy_ne)
    have hge := hxy_sup u huL; rw [det2_eq_det2Lin] at hge ⊢; linarith
  have hxyq : 0 < det2 x y q := by
    obtain ⟨u, huL, hlt⟩ := (hI_eq q (hL'I hqL')).2 (det2Lin x y) (det2Lin_ne_zero hxy_ne)
    have hge := hxy_sup u huL; rw [det2_eq_det2Lin] at hge ⊢; linarith
  have hnot_convL' : ∀ v ∈ L, v ∉ convexHull ℝ (L' : Set Pt) := fun v hv hvin => by
    have hvinL : InStrictInterior L v := by
      refine ⟨convexHull_min (fun w hw => (hI_eq w (hL'I hw)).1) (convex_convexHull ℝ _) hvin, fun f hf => ?_⟩
      obtain ⟨m, hmL', hmmin⟩ := L'.exists_min_image (fun w => f w) ⟨p, hpL'⟩
      have hmv : f m ≤ f v := lin_nonneg_of_mem_convexHull (fun u hu => hmmin u hu) hvin
      obtain ⟨w, hwL, hlt⟩ := (hI_eq m (hL'I hmL')).2 f hf
      exact ⟨w, hwL, lt_of_lt_of_le hlt hmv⟩
    exact not_onBoundary_of_inStrictInterior hvinL (hL v hv)
  have hpqx_neg : det2 p q x < 0 :=
    ray_neg_of_not_hull hz'.1 hpL' hqL' hpq_z (hnot_convL' x hxL) hzpx hzxq.le (by linarith)
  have hpqy_neg : det2 p q y < 0 :=
    ray_neg_of_not_hull hz'.1 hpL' hqL' hpq_z (hnot_convL' y hyL) hzpy.le hzyq (by linarith)
  have hyqp : 0 < det2 y q p := by rw [det2_cyc2, det2_swap12]; linarith
  have hqpx : 0 < det2 q p x := by rw [det2_swap12]; linarith
  have hpxy : 0 < det2 p x y := by rw [det2_cyc2]; exact hxyp
  exact ⟨p, hpL', q, hqL', hpq_z, hpq_sup, hpq_no, hzpx, hzyq, hzxq, hzpy,
    hxyq, hyqp, hqpx, hpxy, hpqx_neg, hpqy_neg,
    follower_empty_quad hL hL' hL'I hI_eq hI_conv hS_part hS_part' hI'_eq
      hxL hyL hpL' hqL' hxy_z hxy_sup hxy_no_L hpq_z hpq_sup hpq_no
      hxyp hxyq hpqy_neg hyqp hqpx hpxy⟩

private lemma strict_sup_pair {a b c d e : Pt}
    (h1 : 0 < det2 a b c) (h2 : 0 < det2 a b d) (h3 : 0 < det2 a b e)
    (h4 : 0 < det2 b c d) (h5 : 0 < det2 b c e) (h6 : 0 < det2 b c a) :
    ∃ f : Pt →ₗ[ℝ] ℝ, ∀ w : Pt, (w = a ∨ w = c ∨ w = d ∨ w = e) → f w < f b := by
  refine ⟨-(det2Lin a b + det2Lin b c), fun w hw => ?_⟩
  simp only [LinearMap.neg_apply, LinearMap.add_apply]
  have e1 := det2_eq_det2Lin a b w; have e2 := det2_eq_det2Lin b c w
  have e1' := det2_eq_det2Lin a b b; rw [det2_self23] at e1'
  have e2' := det2_eq_det2Lin b c b; rw [det2_self13] at e2'
  rcases hw with rfl | rfl | rfl | rfl
  · rw [det2_self13] at e1; linarith
  · rw [det2_self23] at e2; linarith
  · linarith
  · linarith

private lemma neg_of_mem_tri_ne {p' q' p q r w : Pt}
    (hp : det2 p' q' p < 0) (hq : det2 p' q' q < 0) (hr : det2 p' q' r = 0)
    (hw : w ∈ convexHull ℝ ({p, q, r} : Set Pt)) (hne : w ≠ r) :
    det2 p' q' w < 0 := by
  have hS : ({p, q, r} : Set Pt) ⊆ {v : Pt | v = r ∨ det2 p' q' v < 0} := by
    intro v hv; rcases hv with rfl | rfl | rfl
    · exact Or.inr hp
    · exact Or.inr hq
    · exact Or.inl rfl
  have hconv : Convex ℝ {v : Pt | v = r ∨ det2 p' q' v < 0} := by
    intro a ha b hb c1 c2 hc1 hc2 hc
    show c1 • a + c2 • b = r ∨ det2 p' q' (c1 • a + c2 • b) < 0
    rcases ha with ha_eq | ha' <;> rcases hb with hb_eq | hb'
    · left; rw [ha_eq, hb_eq, ← add_smul, hc, one_smul]
    · rcases eq_or_lt_of_le hc2 with rfl | hc2'
      · left; have h1 : c1 = 1 := by linarith only [hc]
        rw [h1, ha_eq, one_smul, zero_smul, add_zero]
      · right; rw [det2_affine p' q' a b c1 c2 hc, ha_eq, hr]; nlinarith only [hc2', hb']
    · rcases eq_or_lt_of_le hc1 with rfl | hc1'
      · left; have h2 : c2 = 1 := by linarith only [hc]
        rw [h2, hb_eq, zero_smul, one_smul, zero_add]
      · right; rw [det2_affine p' q' a b c1 c2 hc, hb_eq, hr]; nlinarith only [hc1', ha']
    · right; rw [det2_affine p' q' a b c1 c2 hc]
      rcases eq_or_lt_of_le hc1 with rfl | hc1'
      · have h2 : c2 = 1 := by linarith only [hc]
        rw [h2, zero_mul, zero_add, one_mul]; exact hb'
      · nlinarith only [hc1', hc2, ha', hb']
  rcases convexHull_min hS hconv hw with h | h
  · exact absurd h hne
  · exact h

private lemma mk_five_hole_ccw {S : Finset Pt} {x y q r p : Pt}
    (hxS : x ∈ S) (hyS : y ∈ S) (hqS : q ∈ S) (hrS : r ∈ S) (hpS : p ∈ S)
    (d1 : 0 < det2 x y q) (d2 : 0 < det2 x y r) (d3 : 0 < det2 x y p)
    (d4 : 0 < det2 y q r) (d5 : 0 < det2 y q p) (d6 : 0 < det2 y q x)
    (d7 : 0 < det2 q r p) (d8 : 0 < det2 q r x) (d9 : 0 < det2 q r y)
    (d10 : 0 < det2 r p x) (d11 : 0 < det2 r p y) (d12 : 0 < det2 r p q)
    (d13 : 0 < det2 p x y) (d14 : 0 < det2 p x q) (d15 : 0 < det2 p x r)
    (hemp : ∀ w ∈ S, w ∈ convexHull ℝ ({x, y, q, r, p} : Set Pt) → w ∈ ({x, y, q, r, p} : Set Pt)) :
    IsFiveHole S {x, y, q, r, p} := by
  let H : Finset Pt := {x, y, q, r, p}
  have hsub : H ⊆ S := by
    intro w hw; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hne : ∀ a b : Pt, (∃ c, 0 < det2 a b c) → a ≠ b := by
    rintro a b ⟨c, hc⟩ rfl; rw [det2_self12] at hc; linarith
  have hne13 : ∀ a c : Pt, (∃ b, 0 < det2 a b c) → a ≠ c := by
    rintro a c ⟨b, hb⟩ rfl; rw [det2_self13] at hb; linarith
  have hcard : H.card = 5 := by
    simp only [H]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; exact hne r p ⟨x, d10⟩
    · simp; exact ⟨hne q r ⟨p, d7⟩, hne13 q p ⟨r, d7⟩⟩
    · simp; exact ⟨hne y q ⟨r, d4⟩, hne13 y r ⟨q, d4⟩, hne13 y p ⟨q, d5⟩⟩
    · simp; exact ⟨hne x y ⟨q, d1⟩, hne13 x q ⟨y, d1⟩, hne13 x r ⟨y, d2⟩, hne13 x p ⟨y, d3⟩⟩
  have hsc : StrictConvexPos H := by
    apply strictConvexPos_of_strict_support
    intro v hv
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
    · obtain ⟨f, hf⟩ := strict_sup_pair d13 d14 d15 d1 d2 d3
      exact ⟨f, fun w hw hnw => hf w (by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnw
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl)⟩
    · obtain ⟨f, hf⟩ := strict_sup_pair d1 d2 d3 d4 d5 d6
      exact ⟨f, fun w hw hnw => hf w (by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hnw
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl)))⟩
    · obtain ⟨f, hf⟩ := strict_sup_pair d4 d5 d6 d7 d8 d9
      exact ⟨f, fun w hw hnw => hf w (by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact absurd rfl hnw
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))⟩
    · obtain ⟨f, hf⟩ := strict_sup_pair d7 d8 d9 d10 d11 d12
      exact ⟨f, fun w hw hnw => hf w (by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact absurd rfl hnw
        · exact Or.inr (Or.inl rfl))⟩
    · obtain ⟨f, hf⟩ := strict_sup_pair d10 d11 d12 d13 d14 d15
      exact ⟨f, fun w hw hnw => hf w (by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact absurd rfl hnw)⟩
  exact ⟨hsub, hcard, hsc, fun w hwS hwconv => by
    have heq : (H : Set Pt) = ({x, y, q, r, p} : Set Pt) := by
      simp only [H, Finset.coe_insert, Finset.coe_singleton]
    rw [heq] at hwconv
    simpa only [H, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] using hemp w hwS hwconv⟩

private lemma det2_bary3_sum (z p q r : Pt) :
    det2 q z r + det2 z p r + det2 p q r = det2 z p q := by unfold det2; ring

private lemma pos_of_mem_tri_ne {a b p q r w : Pt}
    (hp : det2 a b p = 0) (hq : 0 < det2 a b q) (hr : 0 < det2 a b r)
    (hw : w ∈ convexHull ℝ ({p, q, r} : Set Pt)) (hne : w ≠ p) :
    0 < det2 a b w := by
  have hS : ({p, q, r} : Set Pt) ⊆ {v : Pt | v = p ∨ 0 < det2 a b v} := by
    intro v hv; rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hq
    · exact Or.inr hr
  have hconv : Convex ℝ {v : Pt | v = p ∨ 0 < det2 a b v} := by
    intro u hu v hv c1 c2 hc1 hc2 hc
    show c1 • u + c2 • v = p ∨ 0 < det2 a b (c1 • u + c2 • v)
    rcases hu with hu_eq | hu' <;> rcases hv with hv_eq | hv'
    · left; rw [hu_eq, hv_eq, ← add_smul, hc, one_smul]
    · rcases eq_or_lt_of_le hc2 with rfl | hc2'
      · left; have h1 : c1 = 1 := by linarith only [hc]
        rw [h1, hu_eq, one_smul, zero_smul, add_zero]
      · right; rw [det2_affine a b u v c1 c2 hc, hu_eq, hp]; nlinarith only [hc2', hv']
    · rcases eq_or_lt_of_le hc1 with rfl | hc1'
      · left; have h2 : c2 = 1 := by linarith only [hc]
        rw [h2, hv_eq, zero_smul, one_smul, zero_add]
      · right; rw [det2_affine a b u v c1 c2 hc, hv_eq, hp]; nlinarith only [hc1', hu']
    · right; rw [det2_affine a b u v c1 c2 hc]
      rcases eq_or_lt_of_le hc1 with rfl | hc1'
      · have h2 : c2 = 1 := by linarith only [hc]
        rw [h2, zero_mul, zero_add, one_mul]; exact hv'
      · nlinarith only [hc1', hc2, hu', hv']
  exact (convexHull_min hS hconv hw).resolve_left hne

private lemma apex_pent_signs_gen {z x y p q r : Pt} {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 < u) (hsum : s + t + u = 1)
    (hreq : s • p + t • q + u • z = r)
    (hzpx : 0 ≤ det2 z p x) (hzyq : 0 ≤ det2 z y q)
    (hzxq : 0 < det2 z x q) (hzpy : 0 < det2 z p y)
    (hyqp : 0 < det2 y q p) (hqpx : 0 < det2 q p x)
    (hpos : (0 < t ∧ 0 < s) ∨ (0 < det2 z p x ∧ 0 < det2 z y q)) :
    0 < det2 p x r ∧ 0 < det2 y q r ∧ 0 < det2 q r x ∧ 0 < det2 r p y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : det2 p x r = t * det2 q p x + u * det2 z p x := by
      rw [det2_bary3_right hsum hreq, det2_self13, det2_cyc2 p x q, ← det2_cyc2 p x z]; ring
    rcases hpos with ⟨ht', _⟩ | ⟨hzpx', _⟩
    · linarith only [he, mul_pos ht' hqpx, mul_nonneg hu.le hzpx]
    · linarith only [he, mul_nonneg ht hqpx.le, mul_pos hu hzpx']
  · have he : det2 y q r = s * det2 y q p + u * det2 z y q := by
      rw [det2_bary3_right hsum hreq, det2_self23, det2_cyc z y q]; ring
    rcases hpos with ⟨_, hs'⟩ | ⟨_, hzyq'⟩
    · linarith only [he, mul_pos hs' hyqp, mul_nonneg hu.le hzyq]
    · linarith only [he, mul_nonneg hs hyqp.le, mul_pos hu hzyq']
  · have he : det2 q r x = s * det2 q p x + u * det2 z x q := by
      rw [det2_bary3_mid hsum hreq, det2_self12, det2_cyc2 z x q]; ring
    linarith only [he, mul_nonneg hs hqpx.le, mul_pos hu hzxq]
  · have he : det2 r p y = t * det2 y q p + u * det2 z p y := by
      rw [det2_bary3_left hsum hreq, det2_self12, det2_cyc y q p]; ring
    linarith only [he, mul_nonneg ht hyqp.le, mul_pos hu hzpy]

private lemma apex_pent_signs {z x y p q r : Pt}
    (hpq_z : 0 < det2 z p q) (hzpx : 0 ≤ det2 z p x) (hzyq : 0 ≤ det2 z y q)
    (hzxq : 0 < det2 z x q) (hzpy : 0 < det2 z p y)
    (hyqp : 0 < det2 y q p) (hqpx : 0 < det2 q p x)
    (hpqr : 0 < det2 p q r)
    (hcase : (0 < det2 z p r ∧ 0 < det2 z r q) ∨
      (0 ≤ det2 z p r ∧ 0 ≤ det2 z r q ∧ 0 < det2 z p x ∧ 0 < det2 z y q)) :
    0 < det2 p x r ∧ 0 < det2 y q r ∧ 0 < det2 q r x ∧ 0 < det2 r p y := by
  have hzpr : 0 ≤ det2 z p r := by rcases hcase with ⟨a, _⟩ | ⟨a, _, _, _⟩ <;> linarith only [a]
  have hzrq : 0 ≤ det2 z r q := by rcases hcase with ⟨_, b⟩ | ⟨_, b, _, _⟩ <;> linarith only [b]
  have hqz : 0 ≤ det2 q z r := by rw [det2_cyc2]; exact hzrq
  have hsum : det2 q z r / det2 z p q + det2 z p r / det2 z p q + det2 p q r / det2 z p q = 1 := by
    rw [← add_div, ← add_div, det2_bary3_sum, div_self hpq_z.ne']
  have hreq : (det2 q z r / det2 z p q) • p + (det2 z p r / det2 z p q) • q +
      (det2 p q r / det2 z p q) • z = r :=
    calc (det2 q z r / det2 z p q) • p + (det2 z p r / det2 z p q) • q +
            (det2 p q r / det2 z p q) • z
        = (det2 p q r / det2 z p q) • z + (det2 q z r / det2 z p q) • p +
            (det2 z p r / det2 z p q) • q := by abel
      _ = r := bary_eq_pt (a := z) (b := p) (c := q) (p := r) hpq_z.ne'
  have hpos : (0 < det2 z p r / det2 z p q ∧ 0 < det2 q z r / det2 z p q) ∨
      (0 < det2 z p x ∧ 0 < det2 z y q) := by
    rcases hcase with ⟨ht', hs'⟩ | ⟨_, _, hx', hy'⟩
    · exact Or.inl ⟨div_pos ht' hpq_z, div_pos (by rw [det2_cyc2]; exact hs') hpq_z⟩
    · exact Or.inr ⟨hx', hy'⟩
  exact apex_pent_signs_gen (div_nonneg hqz hpq_z.le) (div_nonneg hzpr hpq_z.le)
    (div_pos hpqr hpq_z) hsum hreq hzpx hzyq hzxq hzpy hyqp hqpx hpos

/-- Unified 5-hole constructor from a follower `(p, q)` and an apex in `Δ_closed(p, q, z) ∩ I'`. -/
private lemma five_hole_of_follower_apex {S L I L' I' : Finset Pt} {z x y p q : Pt}
    (hLS : L ⊆ S) (hI_eq : ∀ w ∈ I, InStrictInterior L w)
    (hL'S : L' ⊆ S) (hL'cp : ConvexPos L') (hI'S : I' ⊆ S)
    (hI'_eq : ∀ w ∈ I', InStrictInterior L' w) (hI'_sub_I : I' ⊆ I)
    (hS_part_I' : ∀ w ∈ S, w ∈ convexHull ℝ (L' : Set Pt) → w ∈ L' ∨ w ∈ I')
    (hxL : x ∈ L) (hyL : y ∈ L) (hpL' : p ∈ L') (hqL' : q ∈ L')
    (hpq_z : 0 < det2 z p q) (hxy_sup : ∀ w ∈ L, 0 ≤ det2 x y w)
    (hzpx : 0 ≤ det2 z p x) (hzyq : 0 ≤ det2 z y q)
    (hzxq : 0 < det2 z x q) (hzpy : 0 < det2 z p y)
    (hxyq : 0 < det2 x y q) (hyqp : 0 < det2 y q p) (hqpx : 0 < det2 q p x) (hpxy : 0 < det2 p x y)
    (hemp4 : ∀ w ∈ S, w ∈ convexHull ℝ ({x, y, q, p} : Set Pt) → w ∈ ({x, y, q, p} : Set Pt))
    (hD : ∃ r0 ∈ I', 0 < det2 p q r0 ∧
      ((0 < det2 z p r0 ∧ 0 < det2 z r0 q) ∨
       (0 ≤ det2 z p r0 ∧ 0 ≤ det2 z r0 q ∧ 0 < det2 z p x ∧ 0 < det2 z y q))) :
    ∃ H : Finset Pt, IsFiveHole S H := by
  let P (r : Pt) : Prop := 0 < det2 p q r ∧
    ((0 < det2 z p r ∧ 0 < det2 z r q) ∨
     (0 ≤ det2 z p r ∧ 0 ≤ det2 z r q ∧ 0 < det2 z p x ∧ 0 < det2 z y q))
  letI : DecidablePred P := Classical.decPred P
  let D : Finset Pt := I'.filter P
  have hD_mem : ∀ w, w ∈ D ↔ w ∈ I' ∧ P w := fun w => Finset.mem_filter
  have hDne : D.Nonempty := by obtain ⟨r0, h1, h2⟩ := hD; exact ⟨r0, (hD_mem r0).mpr ⟨h1, h2⟩⟩
  obtain ⟨r, hrD, hrmin⟩ := D.exists_min_image (fun w => det2 p q w) hDne
  obtain ⟨hrI', hpqr, hcase⟩ := (hD_mem r).mp hrD
  have hzpr : 0 ≤ det2 z p r := by rcases hcase with ⟨a, _⟩ | ⟨a, _, _, _⟩ <;> linarith only [a]
  have hzrq : 0 ≤ det2 z r q := by rcases hcase with ⟨_, b⟩ | ⟨_, b, _, _⟩ <;> linarith only [b]
  have hxyr : 0 < det2 x y r := by
    have hxy_ne : x ≠ y := fun h => by subst h; rw [det2_self12] at hxyq; linarith only [hxyq]
    obtain ⟨u, huL, hlt⟩ := (hI_eq r (hI'_sub_I hrI')).2 (det2Lin x y) (det2Lin_ne_zero hxy_ne)
    have hge := hxy_sup u huL; rw [det2_eq_det2Lin] at hge ⊢; linarith only [hge, hlt]
  obtain ⟨hpxr, hyqr, hqrx, hrpy⟩ :=
    apex_pent_signs hpq_z hzpx hzyq hzxq hzpy hyqp hqpx hpqr hcase
  have d3 : 0 < det2 x y p := by rw [det2_cyc]; exact hpxy
  have d6 : 0 < det2 y q x := by rw [det2_cyc]; exact hxyq
  have d7 : 0 < det2 q r p := by rw [det2_cyc]; exact hpqr
  have d9 : 0 < det2 q r y := by rw [det2_cyc]; exact hyqr
  have d10 : 0 < det2 r p x := by rw [det2_cyc2]; exact hpxr
  have d12 : 0 < det2 r p q := by rw [det2_cyc2]; exact hpqr
  have d14 : 0 < det2 p x q := by rw [det2_cyc]; exact hqpx
  refine ⟨{x, y, q, r, p}, mk_five_hole_ccw (hLS hxL) (hLS hyL) (hL'S hqL') (hI'S hrI') (hL'S hpL')
    hxyq hxyr d3 hyqr hyqp d6 d7 hqrx d9 d10 hrpy d12 hpxy d14 hpxr ?_⟩
  intro w hwS hwconv
  have h5 := (mem_convexHull_pent_iff hxyq hxyr d3 hyqr hyqp d6 d7 hqrx d9 d10 hrpy d12 hpxy d14 hpxr).mp hwconv
  by_cases hcpq : det2 p q w ≤ 0
  · have h4 : w ∈ convexHull ℝ ({x, y, q, p} : Set Pt) :=
      (mem_convexHull_quad_iff hxyq hyqp hqpx hpxy).mpr
        ⟨h5.1, h5.2.1, by rw [det2_swap12]; linarith only [hcpq], h5.2.2.2.2⟩
    have hmem4 := hemp4 w hwS h4
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem4 ⊢
    rcases hmem4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · push Not at hcpq
    have hw_tri : w ∈ convexHull ℝ ({p, q, r} : Set Pt) :=
      (mem_convexHull_triple_iff hpqr).mpr ⟨hcpq.le, h5.2.2.1, h5.2.2.2.1⟩
    have hw_inL' : InStrictInterior L' w :=
      inStrictInterior_of_mem_triple_interior (subset_convexHull ℝ _ hpL') (subset_convexHull ℝ _ hqL')
        (hI'_eq r hrI') hpqr hw_tri hcpq
    have hwI' : w ∈ I' := (hS_part_I' w hwS hw_inL'.1).resolve_left
      (fun h => not_onBoundary_of_inStrictInterior hw_inL' (hL'cp w h))
    have hwP : P w := by
      refine ⟨hcpq, ?_⟩
      rcases hcase with ⟨hzpr', hzrq'⟩ | ⟨_, _, hzpx', hzyq'⟩
      · left
        have hpos_p : 0 < det2 z p w :=
          pos_of_mem_tri_ne (det2_self23 z p) hpq_z hzpr' hw_tri
            (fun hwp => by rw [hwp, det2_self13] at hcpq; linarith only [hcpq])
        have hpos_q : 0 < det2 z w q := by
          have htri_qp : w ∈ convexHull ℝ ({q, p, r} : Set Pt) :=
            convexHull_mono (fun v hv => by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
              rcases hv with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)) hw_tri
          rw [← det2_cyc2]
          exact pos_of_mem_tri_ne (det2_self13 q z) (by rw [det2_cyc2]; exact hpq_z)
            (by rw [det2_cyc2]; exact hzrq') htri_qp
            (fun hwq => by rw [hwq, det2_self23] at hcpq; linarith only [hcpq])
        exact ⟨hpos_p, hpos_q⟩
      · right
        exact ⟨det2_nonneg_of_mem_convexHull (fun v hv => by
            rcases hv with rfl | rfl | rfl
            · rw [det2_self23]
            · exact hpq_z.le
            · exact hzpr) hw_tri,
          (by
            rw [← det2_cyc2]
            exact det2_nonneg_of_mem_convexHull (a := q) (b := z) (fun v hv => by
              rcases hv with rfl | rfl | rfl
              · rw [det2_cyc2]; exact hpq_z.le
              · rw [det2_self13]
              · rw [det2_cyc2]; exact hzrq) hw_tri), hzpx', hzyq'⟩
    have hmin_w : det2 p q r ≤ det2 p q w := hrmin w ((hD_mem w).mpr ⟨hwI', hwP⟩)
    by_cases hwr : w = r
    · simp [hwr]
    · exfalso
      have hS_tri : ({p, q, r} : Set Pt) ⊆ {v : Pt | v = r ∨ det2 p q v < det2 p q r} := by
        intro v hv; rcases hv with rfl | rfl | rfl
        · exact Or.inr (by rw [det2_self13]; exact hpqr)
        · exact Or.inr (by rw [det2_self23]; exact hpqr)
        · exact Or.inl rfl
      have hconv_tri : Convex ℝ {v : Pt | v = r ∨ det2 p q v < det2 p q r} := by
        intro a ha b hb c1 c2 hc1 hc2 hc
        show c1 • a + c2 • b = r ∨ det2 p q (c1 • a + c2 • b) < det2 p q r
        rcases ha with ha_eq | ha' <;> rcases hb with hb_eq | hb'
        · left; rw [ha_eq, hb_eq, ← add_smul, hc, one_smul]
        · rcases eq_or_lt_of_le hc2 with rfl | hc2'
          · left; have h1 : c1 = 1 := by linarith only [hc]
            rw [h1, ha_eq, one_smul, zero_smul, add_zero]
          · right; rw [det2_affine p q a b c1 c2 hc, ha_eq]
            have := mul_pos hc2' (sub_pos.mpr hb')
            have := show c1 * det2 p q r + c2 * det2 p q b - det2 p q r =
              c2 * (det2 p q b - det2 p q r) by linear_combination det2 p q r * hc
            linarith only [‹0 < c2 * (det2 p q r - det2 p q b)›, this]
        · rcases eq_or_lt_of_le hc1 with rfl | hc1'
          · left; have h2 : c2 = 1 := by linarith only [hc]
            rw [h2, hb_eq, zero_smul, one_smul, zero_add]
          · right; rw [det2_affine p q a b c1 c2 hc, hb_eq]
            have := mul_pos hc1' (sub_pos.mpr ha')
            have := show c1 * det2 p q a + c2 * det2 p q r - det2 p q r =
              c1 * (det2 p q a - det2 p q r) by linear_combination det2 p q r * hc
            linarith only [‹0 < c1 * (det2 p q r - det2 p q a)›, this]
        · right; rw [det2_affine p q a b c1 c2 hc]
          rcases eq_or_lt_of_le hc1 with rfl | hc1'
          · have h2 : c2 = 1 := by linarith only [hc]
            rw [h2, zero_mul, zero_add, one_mul]; exact hb'
          · have h1 := mul_pos hc1' (sub_pos.mpr ha')
            have h2 := mul_nonneg hc2 (sub_nonneg.mpr hb'.le)
            have hid := show c1 * det2 p q a + c2 * det2 p q b - det2 p q r =
              c1 * (det2 p q a - det2 p q r) + c2 * (det2 p q b - det2 p q r) by
              linear_combination det2 p q r * hc
            linarith only [h1, h2, hid]
      rcases convexHull_min hS_tri hconv_tri hw_tri with h | h
      · exact hwr h
      · linarith only [hmin_w, h]

/-- Final 5-hole from a left-aligned follower `e_{b-1} = (p, q)` followed by a
non-left-aligned follower `e_b = (p', q')`: `{x, y, q, q', p}` is a 5-hole! -/
private lemma five_hole_of_left_not_left {S L I L' I' L'' : Finset Pt} {z x y p q p' q' : Pt}
    (hLS : L ⊆ S) (hL'S : L' ⊆ S) (hL''S : L'' ⊆ S)
    (hI_eq : ∀ w ∈ I, InStrictInterior L w)
    (hL''I' : L'' ⊆ I') (hI'_sub_I : I' ⊆ I)
    (hI'_eq : ∀ w ∈ I', InStrictInterior L' w)
    (hI'_conv : ∀ w ∈ I', w ∈ convexHull ℝ (L'' : Set Pt))
    (hS_part_I' : ∀ w ∈ S, w ∈ convexHull ℝ (L' : Set Pt) → w ∈ L' ∨ w ∈ I')
    (hL'cp : ConvexPos L')
    (hxL : x ∈ L) (hyL : y ∈ L) (hpL' : p ∈ L') (hqL' : q ∈ L') (hq'L'' : q' ∈ L'')
    (hpq_z : 0 < det2 z p q) (hxy_sup : ∀ w ∈ L, 0 ≤ det2 x y w)
    (hzyq_pos : 0 < det2 z y q) (hzxq : 0 < det2 z x q) (hzpy : 0 < det2 z p y)
    (hxyq : 0 < det2 x y q) (hyqp : 0 < det2 y q p) (hqpx : 0 < det2 q p x) (hpxy : 0 < det2 p x y)
    (hemp4 : ∀ w ∈ S, w ∈ convexHull ℝ ({x, y, q, p} : Set Pt) → w ∈ ({x, y, q, p} : Set Pt))
    (hp'q'_sup : ∀ w ∈ L'', 0 ≤ det2 p' q' w)
    (hp'q'_p : det2 p' q' p < 0) (hp'q'_q : det2 p' q' q < 0)
    (hq'_seg : q' ∈ openSegment ℝ z q) (hp_seg : p ∈ openSegment ℝ z x) :
    ∃ H : Finset Pt, IsFiveHole S H := by
  obtain ⟨sp, tp, hsp, htp, hstp, hpeq⟩ := hp_seg
  obtain ⟨sq, tq, hsq, htq, hstq, hqeq⟩ := hq'_seg
  have hxyq' : 0 < det2 x y q' := by
    have hxy_ne : x ≠ y := fun h => by subst h; rw [det2_self12] at hxyq; linarith
    obtain ⟨u, huL, hlt⟩ := (hI_eq q' (hI'_sub_I (hL''I' hq'L''))).2 (det2Lin x y) (det2Lin_ne_zero hxy_ne)
    have hge := hxy_sup u huL; rw [det2_eq_det2Lin] at hge ⊢; linarith
  have hyqq' : 0 < det2 y q q' := by
    rw [← hqeq, det2_affine y q z q sq tq hstq, det2_self23, det2_cyc z y q]; nlinarith
  have hqq'p : 0 < det2 q q' p := by
    rw [← hqeq, det2_affine_mid q z q p sq tq hstq, det2_self12, det2_cyc2 z p q]; nlinarith
  have hq'px : 0 < det2 q' p x := by
    have h1 : det2 p x q' = (sp / tp) * det2 z p q' := by
      have hx_eq : x = p + (sp / tp) • (p - z) := by
        apply pt_ext
        · have h0 := congrArg (· 0) hpeq; simp at h0 ⊢; field_simp [htp.ne']
          linarith [show p 0 = (sp + tp) * p 0 by rw [hstp, one_mul]]
        · have h1' := congrArg (· 1) hpeq; simp at h1' ⊢; field_simp [htp.ne']
          linarith [show p 1 = (sp + tp) * p 1 by rw [hstp, one_mul]]
      rw [hx_eq]; unfold det2; simp; ring
    have h2 : det2 z p q' = tq * det2 z p q := by
      rw [← hqeq, det2_affine z p z q sq tq hstq, det2_self13]; ring
    rw [det2_cyc2, h1, h2]; nlinarith [mul_pos (div_pos hsp htp) htq]
  have hq'qx : 0 < det2 q q' x := by
    rw [← hqeq, det2_affine_mid q z q x sq tq hstq, det2_self12, det2_cyc2 z x q]; nlinarith
  have hq'qy : 0 < det2 q q' y := by
    rw [← hqeq, det2_affine_mid q z q y sq tq hstq, det2_self12, det2_cyc2 z y q]; nlinarith
  have hq'py : 0 < det2 q' p y := by
    rw [← hqeq, det2_affine_left p y z q sq tq hstq, det2_cyc y q p]; nlinarith
  have hpq'q : 0 < det2 p q q' := by rw [det2_cyc2]; exact hqq'p
  have hd_xyp : 0 < det2 x y p := by rw [det2_cyc]; exact hpxy
  have hd_q'pq : 0 < det2 q' p q := by rw [det2_cyc]; exact hqq'p
  have hd_pxq : 0 < det2 p x q := by rw [det2_cyc]; exact hqpx
  have hd_pxq' : 0 < det2 p x q' := by rw [det2_cyc]; exact hq'px
  have hd_yqx : 0 < det2 y q x := by rw [det2_cyc]; exact hxyq
  refine ⟨{x, y, q, q', p}, mk_five_hole_ccw (hLS hxL) (hLS hyL) (hL'S hqL') (hL''S hq'L'') (hL'S hpL')
    hxyq hxyq' hd_xyp hyqq' hyqp hd_yqx hqq'p hq'qx hq'qy hq'px hq'py hd_q'pq hpxy hd_pxq hd_pxq' ?_⟩
  intro w hwS hwconv
  have h5 := (mem_convexHull_pent_iff
    hxyq hxyq' hd_xyp hyqq' hyqp hd_yqx hqq'p hq'qx hq'qy hq'px hq'py hd_q'pq hpxy hd_pxq hd_pxq').mp hwconv
  by_cases hcpq : det2 p q w ≤ 0
  · have h4 : w ∈ convexHull ℝ ({x, y, q, p} : Set Pt) :=
      (mem_convexHull_quad_iff hxyq hyqp hqpx hpxy).mpr
        ⟨h5.1, h5.2.1, by rw [det2_swap12]; linarith only [hcpq], h5.2.2.2.2⟩
    have hmem4 := hemp4 w hwS h4
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem4 ⊢
    rcases hmem4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · push Not at hcpq
    have hw_tri : w ∈ convexHull ℝ ({p, q, q'} : Set Pt) :=
      (mem_convexHull_triple_iff hpq'q).mpr ⟨hcpq.le, h5.2.2.1, h5.2.2.2.1⟩
    have hw_inL' : InStrictInterior L' w :=
      inStrictInterior_of_mem_triple_interior (subset_convexHull ℝ _ hpL') (subset_convexHull ℝ _ hqL')
        (hI'_eq q' (hL''I' hq'L'')) hpq'q hw_tri hcpq
    by_cases hwq' : w = q'
    · simp [hwq']
    · exfalso
      have hneg := neg_of_mem_tri_ne hp'q'_p hp'q'_q (det2_self23 p' q') hw_tri hwq'
      have hwI' : w ∈ I' := (hS_part_I' w hwS hw_inL'.1).resolve_left
        (fun h => not_onBoundary_of_inStrictInterior hw_inL' (hL'cp w h))
      linarith [det2_nonneg_of_mem_convexHull hp'q'_sup (hI'_conv w hwI')]

/-- Reflection linear equivalence `p ↦ (p 0, -p 1)` reversing orientation. -/
private noncomputable def reflEquiv : Pt ≃ₗ[ℝ] Pt where
  toFun p := mkPt (p 0) (-p 1)
  invFun p := mkPt (p 0) (-p 1)
  left_inv p := pt_ext (by simp) (by simp)
  right_inv p := pt_ext (by simp) (by simp)
  map_add' a b := pt_ext (by simp) (by simp; ring)
  map_smul' c a := pt_ext (by simp) (by simp)

private lemma reflEquiv_det2 (a b c : Pt) :
    det2 (reflEquiv a) (reflEquiv b) (reflEquiv c) = -det2 a b c := by
  unfold det2; simp [reflEquiv]; ring

private lemma reflEquiv_convexPos [DecidableEq Pt] {X : Finset Pt} (hX : ConvexPos X) :
    ConvexPos (X.image reflEquiv) := by
  intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨f, hf, hle⟩ := hX w hw
  refine ⟨f.comp reflEquiv.symm.toLinearMap, fun hz => hf (by
    ext q; have := congrArg (· (reflEquiv q)) hz; simpa using this), fun u hu => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu; simpa using hle q hq

private lemma reflEquiv_inStrictInterior [DecidableEq Pt] {X : Finset Pt} {p : Pt} (hp : InStrictInterior X p) :
    InStrictInterior (X.image reflEquiv) (reflEquiv p) := by
  refine ⟨by
    have himg : convexHull ℝ ((X.image reflEquiv : Finset Pt) : Set Pt) =
        reflEquiv '' convexHull ℝ (X : Set Pt) := by
      rw [Finset.coe_image]; exact (reflEquiv.toLinearMap.image_convexHull _).symm
    rw [himg]; exact ⟨p, hp.1, rfl⟩, fun f hf => ?_⟩
  obtain ⟨w, hw, hlt⟩ := hp.2 (f.comp reflEquiv.toLinearMap) (fun hz => hf (by
    ext q; have := congrArg (· (reflEquiv.symm q)) hz; simpa using this))
  exact ⟨reflEquiv w, Finset.mem_image_of_mem reflEquiv hw, by simpa using hlt⟩

private lemma reflEquiv_int_all [DecidableEq Pt] {L I : Finset Pt} (h : ∀ u ∈ I, InStrictInterior L u) :
    ∀ w ∈ I.image reflEquiv, InStrictInterior (L.image reflEquiv) w := by
  intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  exact reflEquiv_inStrictInterior (h u hu)

private lemma reflEquiv_conv_all [DecidableEq Pt] {I L'' : Finset Pt}
    (h : ∀ u ∈ I, u ∈ convexHull ℝ (L'' : Set Pt)) :
    ∀ w ∈ I.image reflEquiv, w ∈ convexHull ℝ ((L''.image reflEquiv : Finset Pt) : Set Pt) := by
  intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  have himg : convexHull ℝ ((L''.image reflEquiv : Finset Pt) : Set Pt) =
      (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' convexHull ℝ (L'' : Set Pt) := by
    rw [Finset.coe_image]
    exact (LinearMap.image_convexHull (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) (L'' : Set Pt)).symm
  rw [himg]; exact ⟨u, h u hu, rfl⟩

private lemma reflEquiv_part_all [DecidableEq Pt] {S L I : Finset Pt}
    (h : ∀ u ∈ S, u ∈ convexHull ℝ (L : Set Pt) → u ∈ L ∨ u ∈ I) :
    ∀ w ∈ S.image reflEquiv, w ∈ convexHull ℝ ((L.image reflEquiv : Finset Pt) : Set Pt) →
      w ∈ L.image reflEquiv ∨ w ∈ I.image reflEquiv := by
  intro w hwS hwconv; obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hwS
  have himg : convexHull ℝ ((L.image reflEquiv : Finset Pt) : Set Pt) =
      (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' convexHull ℝ (L : Set Pt) := by
    rw [Finset.coe_image]
    exact (LinearMap.image_convexHull (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) (L : Set Pt)).symm
  rw [himg] at hwconv; obtain ⟨v, hv, hvu⟩ := hwconv
  have huv : u ∈ convexHull ℝ (L : Set Pt) := reflEquiv.injective hvu ▸ hv
  rcases h u huS huv with hm | hm
  · exact Or.inl (Finset.mem_image_of_mem _ hm)
  · exact Or.inr (Finset.mem_image_of_mem _ hm)

private lemma reflEquiv_isFiveHole {S H : Finset Pt} (hH : IsFiveHole (S.image reflEquiv) H) :
    IsFiveHole S (H.image reflEquiv.symm) := by
  obtain ⟨hsub, hcard, hsc, hemp⟩ := hH
  refine ⟨fun w hw => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hsub hu); simpa using hs,
    by rw [Finset.card_image_of_injective _ reflEquiv.symm.injective]; exact hcard,
    fun v hv hmem => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hconv : reflEquiv (reflEquiv.symm u) ∈ convexHull ℝ ((H.erase u : Finset Pt) : Set Pt) := by
        have h1 : (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' convexHull ℝ (((H.image reflEquiv.symm).erase (reflEquiv.symm u) : Finset Pt) : Set Pt) =
            convexHull ℝ ((H.erase u : Finset Pt) : Set Pt) := by
          rw [show (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' convexHull ℝ (((H.image reflEquiv.symm).erase (reflEquiv.symm u) : Finset Pt) : Set Pt) =
              convexHull ℝ ((reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' (((H.image reflEquiv.symm).erase (reflEquiv.symm u) : Finset Pt) : Set Pt))
            from LinearMap.image_convexHull _ _]; congr 1; ext w
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨a, ⟨hane, b, hb, rfl⟩, rfl⟩
            exact ⟨fun h => hane (by rw [← h]; simp), by simpa using hb⟩
          · rintro ⟨hne, hw⟩
            exact ⟨reflEquiv.symm w, ⟨fun h => hne (reflEquiv.symm.injective h), w, hw, rfl⟩, by simp⟩
        rw [← h1]; exact ⟨reflEquiv.symm u, hmem, rfl⟩
      exact hsc u hu (by simpa using hconv),
    fun w hwS hwconv => by
      have himg : reflEquiv w ∈ convexHull ℝ (H : Set Pt) := by
        have h1 : (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' convexHull ℝ ((H.image reflEquiv.symm : Finset Pt) : Set Pt) =
            convexHull ℝ (H : Set Pt) := by
          rw [show (reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' convexHull ℝ ((H.image reflEquiv.symm : Finset Pt) : Set Pt) =
              convexHull ℝ ((reflEquiv.toLinearMap : Pt →ₗ[ℝ] Pt) '' ((H.image reflEquiv.symm : Finset Pt) : Set Pt))
            from LinearMap.image_convexHull _ _]; congr 1; ext u
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
          constructor
          · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
          · intro hu; exact ⟨reflEquiv.symm u, ⟨u, hu, rfl⟩, by simp⟩
        rw [← h1]; exact ⟨w, hwconv, rfl⟩
      exact Finset.mem_image.mpr ⟨reflEquiv w, hemp _ (Finset.mem_image_of_mem _ hwS) himg, by simp⟩⟩

private lemma reflEquiv_exists_fiveHole {dec : DecidableEq Pt} {S : Finset Pt}
    (h : ∃ H : Finset Pt, IsFiveHole (@Finset.image Pt Pt dec reflEquiv S) H) :
    ∃ H : Finset Pt, IsFiveHole S H := by
  have hsub_eq : dec = (fun a b => WithLp.instDecidableEq 2 ((i : Fin 2) → (fun _ => ℝ) i) a b) :=
    Subsingleton.elim _ _
  subst hsub_eq
  obtain ⟨H, hH⟩ := h
  exact ⟨H.image reflEquiv.symm, reflEquiv_isFiveHole hH⟩

/-- Main theorem of Abel et al. (2011): every sufficiently large planar point set contains
`ℓ` collinear points or an empty convex pentagon (5-hole). -/
private lemma gen_five_hole (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    ∃ N : ℕ, ∀ S : Finset Pt, N ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set Pt)) ∨
      (∃ H : Finset Pt, IsFiveHole S H) := by
  let K : ℕ → ℕ := Nat.rec 0 (fun _ acc => 15 * ℓ * (acc + 2))
  have hK2 : 2 ≤ K ℓ := by
    have hK1 : 2 ≤ K 1 := by simp [K]; omega
    have hmono : ∀ n, K n ≤ K (n + 1) := fun n => by simp only [K]; nlinarith
    have aux : ∀ n, 1 ≤ n → 2 ≤ K n := fun n hn => by
      induction n with
      | zero => omega
      | succ k ih => rcases eq_or_ne k 0 with rfl | hk <;> [exact hK1; exact le_trans (ih (by omega)) (hmono k)]
    exact aux ℓ (by omega)
  obtain ⟨N, hN⟩ := exists_convexPos_subset (K ℓ) hK2
  refine ⟨N, fun S hS => ?_⟩
  by_contra hno; push Not at hno
  obtain ⟨hnoL, hno5⟩ := hno
  classical
  letI : DecidableEq Pt := Classical.decEq Pt
  have hmem_cands : ∀ B : Finset Pt,
      B ∈ @Finset.filter _ (fun A => K ℓ ≤ A.card ∧ ConvexPos A) (Classical.decPred _) S.powerset ↔
      B ⊆ S ∧ K ℓ ≤ B.card ∧ ConvexPos B := fun B => by
    simp only [Finset.mem_filter, Finset.mem_powerset]
  let candsSet : Finset (Finset Pt) :=
    @Finset.filter _ (fun A => K ℓ ≤ A.card ∧ ConvexPos A) (Classical.decPred _) S.powerset
  have hcne : candsSet.Nonempty := by
    obtain ⟨A, hAS, hAc, hAcp⟩ := hN S hS
    exact ⟨A, (hmem_cands A).mpr ⟨hAS, hAc.ge, hAcp⟩⟩
  let hullCard (A : Finset Pt) : ℕ := (S.filter (· ∈ convexHull ℝ (A : Set Pt))).card
  obtain ⟨A₁, hA₁mem, hA₁min⟩ := candsSet.exists_min_image hullCard hcne
  obtain ⟨hA₁sub, hA₁ge, hA₁cp⟩ := (hmem_cands A₁).mp hA₁mem
  have hmin_bound : ∀ B ⊆ S, ConvexPos B → hullCard B < hullCard A₁ → B.card < K ℓ := by
    intro B hBS hBcp hlt
    by_contra hge; push Not at hge
    exact not_le_of_gt hlt (hA₁min B ((hmem_cands B).mpr ⟨hBS, hge, hBcp⟩))
  let stepL (X : Finset Pt) : Finset Pt := @Finset.filter _ (OnBoundary X) (Classical.decPred _) X
  let stepI (X : Finset Pt) : Finset Pt :=
    (@Finset.filter _ (fun p => p ∈ convexHull ℝ (X : Set Pt)) (Classical.decPred _) S) \ X
  let I0 : Finset Pt := @Finset.filter _ (fun p => p ∈ convexHull ℝ (A₁ : Set Pt)) (Classical.decPred _) S
  let Lseq : ℕ → Finset Pt := Nat.rec (stepL I0) (fun _ prev => stepL (stepI prev))
  let Iseq : ℕ → Finset Pt := fun i => stepI (Lseq i)
  have hL_cp : ∀ i, ConvexPos (Lseq i) := fun i => by
    cases i <;> intro v hv <;> obtain ⟨f, hf, hle⟩ := (Finset.mem_filter.mp hv).2 <;>
      exact ⟨f, hf, fun w hw => hle w (Finset.mem_filter.mp hw).1⟩
  have hL_subS : ∀ i, Lseq i ⊆ S := fun i => by
    cases i
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · exact (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hI_subS : ∀ i, Iseq i ⊆ S := fun i => Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hL_next_sub_I : ∀ i, Lseq (i + 1) ⊆ Iseq i := fun i => Finset.filter_subset _ _
  have hI_conv_next : ∀ i p, p ∈ Iseq i → p ∈ convexHull ℝ ((Lseq (i + 1) : Finset Pt) : Set Pt) :=
    fun i p hp => by
      have := mem_convexHull_boundary (Iseq i) hp
      have heq : ((Lseq (i + 1) : Finset Pt) : Set Pt) = {v : Pt | v ∈ Iseq i ∧ OnBoundary (Iseq i) v} := by
        ext v
        change v ∈ stepL (Iseq i) ↔ v ∈ Iseq i ∧ OnBoundary (Iseq i) v
        simp only [stepL, Finset.mem_filter]
      rw [heq]; exact this
  have hS_part : ∀ i p, p ∈ S → p ∈ convexHull ℝ (SetLike.coe (Lseq i)) → p ∈ Lseq i ∨ p ∈ Iseq i := by
    intro i p hpS hpconv
    exact @dite _ (p ∈ Lseq i) (Classical.propDecidable _)
      (fun hpL => Or.inl hpL)
      (fun hpL => Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hpconv⟩, hpL⟩))
  -- Layer strict-interior invariant proved cleanly by induction on `i`!
  have hI_eq_int : ∀ i p, p ∈ Iseq i → InStrictInterior (Lseq i) p := by
    intro i; induction i with
    | zero =>
      intro p hp
      obtain ⟨hpf, hpnot⟩ := Finset.mem_sdiff.mp hp
      have hpconv := (Finset.mem_filter.mp hpf).2
      refine inStrictInterior_of_mem_convexHull_not_onBoundary hpconv (fun ⟨f, hf, hle⟩ => hpnot ?_)
      have hXsub : (I0 : Set Pt) ⊆ convexHull ℝ (SetLike.coe (Lseq 0)) := by
        have := mem_convexHull_boundary I0
        have heq : SetLike.coe (Lseq 0) = {v : Pt | v ∈ I0 ∧ OnBoundary I0 v} := by
          ext v; simp [Lseq, stepL]
        rwa [heq]
      have hL0_sub_A1 : convexHull ℝ (SetLike.coe (Lseq 0)) ⊆ convexHull ℝ (A₁ : Set Pt) :=
        convexHull_min (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2) (convex_convexHull ℝ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpf).1, hL0_sub_A1 hpconv⟩,
        f, hf, fun w hw => lin_le_of_mem_convexHull hle (hXsub hw)⟩
    | succ k ih =>
      intro p hp
      obtain ⟨hpf, hpnot⟩ := Finset.mem_sdiff.mp hp
      have hpconv : p ∈ convexHull ℝ ((Lseq (k + 1) : Finset Pt) : Set Pt) := (Finset.mem_filter.mp hpf).2
      refine inStrictInterior_of_mem_convexHull_not_onBoundary hpconv (fun ⟨f, hf, hle⟩ => hpnot ?_)
      have hXsub : (Iseq k : Set Pt) ⊆ convexHull ℝ ((Lseq (k + 1) : Finset Pt) : Set Pt) :=
        fun w hw => hI_conv_next k w hw
      have hLk1_sub_Lk : convexHull ℝ (SetLike.coe (Lseq (k + 1))) ⊆
          convexHull ℝ (SetLike.coe (Lseq k)) :=
        convexHull_min (fun w hw => (ih w (hL_next_sub_I k hw)).1) (convex_convexHull ℝ _)
      have hpIk : p ∈ Iseq k := by
        refine (hS_part k p (Finset.mem_filter.mp hpf).1 (hLk1_sub_Lk hpconv)).resolve_left (fun hpLk => ?_)
        have hpin : InStrictInterior (Lseq k) p := by
          refine ⟨hLk1_sub_Lk hpconv, fun g hg => ?_⟩
          obtain ⟨m, hmL, hmmin⟩ := (Lseq (k + 1)).exists_min_image (fun w => g w) (by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at hpconv)
          have hmp : g m ≤ g p := lin_nonneg_of_mem_convexHull (fun u hu => hmmin u hu) hpconv
          obtain ⟨q, hqL, hqlt⟩ := (ih m (hL_next_sub_I k hmL)).2 g hg
          exact ⟨q, hqL, lt_of_lt_of_le hqlt hmp⟩
        exact not_onBoundary_of_inStrictInterior hpin (hL_cp k p hpLk)
      exact Finset.mem_filter.mpr ⟨hpIk, f, hf, fun w hw => lin_le_of_mem_convexHull hle (hXsub hw)⟩
  have hI_nest : ∀ i, Iseq (i + 1) ⊆ Iseq i := fun i p hp => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hLk1_sub_Lk : convexHull ℝ ((Lseq (i + 1) : Finset Pt) : Set Pt) ⊆
        convexHull ℝ ((Lseq i : Finset Pt) : Set Pt) :=
      convexHull_min (fun w hw => (hI_eq_int i w (hL_next_sub_I i hw)).1) (convex_convexHull ℝ _)
    exact (hS_part i p (hI_subS (i + 1) hp) (hLk1_sub_Lk h1)).resolve_left (fun hpLi => by
      have hpin : InStrictInterior (Lseq i) p := by
        refine ⟨hLk1_sub_Lk h1, fun g hg => ?_⟩
        obtain ⟨m, hm, hmmin⟩ := (Lseq (i + 1)).exists_min_image (fun w => g w) (by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at h1)
        have hmp : g m ≤ g p := lin_nonneg_of_mem_convexHull (fun u hu => hmmin u hu) h1
        obtain ⟨q, hq, hqlt⟩ := (hI_eq_int i m (hL_next_sub_I i hm)).2 g hg
        exact ⟨q, hq, lt_of_lt_of_le hqlt hmp⟩
      exact not_onBoundary_of_inStrictInterior hpin (hL_cp i p hpLi))
  have hS_part_I' : ∀ i w, w ∈ S → w ∈ convexHull ℝ ((Lseq (i + 1) : Finset Pt) : Set Pt) →
      w ∈ Lseq (i + 1) ∨ w ∈ Iseq (i + 1) := fun i w hwS hwconv => hS_part (i + 1) w hwS hwconv
  have hL0_ge : K ℓ ≤ (Lseq 0).card := by
    have hA₁_sub_L0 : A₁ ⊆ Lseq 0 := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA₁sub hv, subset_convexHull ℝ _ hv⟩, by
        obtain ⟨f, hf, hle⟩ := hA₁cp v hv
        exact ⟨f, hf, fun w hw => lin_le_of_mem_convexHull hle (Finset.mem_filter.mp hw).2⟩⟩
    exact le_trans hA₁ge (Finset.card_le_card hA₁_sub_L0)
  have hL_lb : ∀ i ≤ ℓ, K (ℓ - i) ≤ (Lseq i).card := fun i => by
    induction i with
    | zero => intro _; simpa using hL0_ge
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := layer_step_bound hℓ (hL_cp k) (hL_subS k) (hI_subS k) (hI_eq_int k) hnoL hno5 (hS_part k)
      have hKe : K (ℓ - k) = 15 * ℓ * (K (ℓ - (k + 1)) + 2) := by
        rw [show ℓ - k = (ℓ - (k + 1)) + 1 by omega]
      rw [hKe] at hprev; dsimp only [Lseq, Iseq] at hstep ⊢; nlinarith
  have hL_last_ne : (Lseq (ℓ - 1)).Nonempty := Finset.card_pos.mp (by
    have hlb := hL_lb (ℓ - 1) (by omega)
    have h1 : ℓ - (ℓ - 1) = 1 := by omega
    rw [h1] at hlb
    change 15 * ℓ * (0 + 2) ≤ (Lseq (ℓ - 1)).card at hlb
    omega)
  obtain ⟨z, hz_last⟩ := hL_last_ne
  have hz_in_I : ∀ i ≤ ℓ - 2, z ∈ Iseq i := by
    intro i hi
    have aux : ∀ d, ∀ j, j + d = ℓ - 2 → z ∈ Iseq j := by
      intro d; induction d with
      | zero =>
        intro j hjd; have heq : j + 1 = ℓ - 1 := by omega
        exact hL_next_sub_I j (heq.symm ▸ hz_last)
      | succ d ih => intro j hjd; exact hI_nest j (ih (j + 1) (by omega))
    exact aux (ℓ - 2 - i) i (by omega)
  have hz_int : ∀ i ≤ ℓ - 2, InStrictInterior (Lseq i) z := fun i hi => hI_eq_int i z (hz_in_I i hi)
  -- Step 4: Empty arc in Lseq 0 around z!
  have hL0_empty : ∃ x ∈ Lseq 0, ∃ y ∈ Lseq 0,
      0 < det2 z x y ∧ (∀ w ∈ Lseq 0, 0 ≤ det2 x y w) ∧
      (∀ w ∈ Lseq 0, ¬ (0 < det2 z x w ∧ 0 < det2 z w y)) ∧
      (∀ w ∈ Lseq 1, ¬ (0 < det2 z x w ∧ 0 < det2 z w y)) := by
    have hz0 := hz_int 0 (by omega)
    have hL0_3 : 3 ≤ (Lseq 0).card := (card_ge_three_of_inStrictInterior hz0).2
    obtain ⟨xs, _, hlen, hmem, hpw⟩ := exists_polar_sorted_list (hL_cp 0) hz0
    refine Classical.byContradiction (fun hall => ?_)
    push Not at hall
    have hchoose : ∀ i : Fin xs.length, ∃ w ∈ Lseq 1,
        0 < det2 z (xs[i.1]'i.2) w ∧
        0 < det2 z w (xs[(i.1 + 1) % xs.length]'(Nat.mod_lt _ (by omega))) := by
      intro i
      have hprop := polar_arc_props (hL_cp 0) hz0 hmem hpw (by omega) i.1 i.2
      exact hall (xs[i.1]'i.2) ((hmem _).mp (List.getElem_mem i.2))
        (xs[(i.1 + 1) % xs.length]'(Nat.mod_lt _ (by omega))) ((hmem _).mp (List.getElem_mem _))
        hprop.1 hprop.2 (fun w hw h1 => le_of_not_gt (fun h2 => no_det2_between_arc (hL_cp 0) hz0 hmem hpw (by omega) i.1 i.2 hprop.1 hw ⟨h1, h2⟩))
    choose f hfL1 hf1 hf2 using hchoose
    have hfinj : Function.Injective f := by
      intro i1 i2 heq; by_contra hne
      have hne_val : i1.1 ≠ i2.1 := fun h => hne (Fin.ext h)
      have hne_z : f i1 ≠ z := fun h => by have := hf1 i1; rw [h, det2_self13] at this; linarith
      -- Direct cyclic-order contradiction: let w := f i1; show polarLt z xs[i1] w and polarLt z w xs[i1+1]
      -- implies i1 is the UNIQUE index!
      have huniq : ∀ (i : Fin xs.length),
          (if h : i.1 + 1 < xs.length then polarLt z (xs[i.1]'i.2) (f i) ∧ polarLt z (f i) (xs[i.1 + 1]'h)
           else polarLt z (xs[i.1]'i.2) (f i) ∨ polarLt z (f i) (xs[0]'(by omega))) := by
        intro i
        have d1 := hf1 i; have d2 := hf2 i
        have hab := (polar_arc_props (hL_cp 0) hz0 hmem hpw (by omega) i.1 i.2).1
        have hbz : xs[(i.1 + 1) % xs.length]'(Nat.mod_lt _ (by omega)) ≠ z :=
          fun h => by rw [h, det2_self13] at d2; linarith
        have haz : xs[i.1]'i.2 ≠ z := fun h => by rw [h, det2_self12] at d1; linarith
        have hwz : f i ≠ z := fun h => by rw [h, det2_self13] at d1; linarith
        split_ifs with hi1
        · have hjm : (i.1 + 1) % xs.length = i.1 + 1 := Nat.mod_eq_of_lt hi1
          have d2' : 0 < det2 z (f i) (xs[i.1 + 1]'hi1) := by simpa [hjm] using d2
          have hab' : 0 < det2 z (xs[i.1]'i.2) (xs[i.1 + 1]'hi1) := by simpa [hjm] using hab
          have hpw_i := List.pairwise_iff_getElem.mp hpw i.1 (i.1 + 1) i.2 hi1 (by omega)
          cases ha : half z (xs[i.1]'i.2) <;> cases hb : half z (xs[i.1 + 1]'hi1) <;> cases hw : half z (f i)
          · exact ⟨Or.inr ⟨by rw [ha, hw], d1⟩, Or.inr ⟨by rw [hw, hb], d2'⟩⟩
          · exact False.elim (half_not_in_between_false haz (by simpa [hjm] using hbz) hwz ha hb hw hab' d1 d2')
          · rcases hpw_i with ⟨p1, _⟩ | ⟨hh, _⟩
            · rw [ha] at p1; cases p1
            · rw [ha, hb] at hh; cases hh
          · rcases hpw_i with ⟨p1, _⟩ | ⟨hh, _⟩
            · rw [ha] at p1; cases p1
            · rw [ha, hb] at hh; cases hh
          · exact ⟨Or.inl ⟨ha, hw⟩, Or.inr ⟨by rw [hw, hb], d2'⟩⟩
          · exact ⟨Or.inr ⟨by rw [ha, hw], d1⟩, Or.inl ⟨hw, hb⟩⟩
          · exact False.elim (half_not_in_between_true haz (by simpa [hjm] using hbz) hwz ha hb hw hab' d1 d2')
          · exact ⟨Or.inr ⟨by rw [ha, hw], d1⟩, Or.inr ⟨by rw [hw, hb], d2'⟩⟩
        · have hjm : (i.1 + 1) % xs.length = 0 := by rw [show i.1 + 1 = xs.length by omega, Nat.mod_self]
          have hboth := exists_both_halves hz0
          have h0m : (0 : ℕ) < xs.length := by omega
          have hidx_lt : ∀ (a b : ℕ) (ha : a < xs.length) (hb : b < xs.length),
              polarLt z (xs[a]'ha) (xs[b]'hb) → a < b := fun a b ha hb hp => by
            by_contra hc; push Not at hc
            rcases eq_or_lt_of_le hc with rfl | hlt
            · exact polarLt_irrefl z _ hp
            · exact polarLt_asymm (List.pairwise_iff_getElem.mp hpw b a hb ha hlt) hp
          have hxf : half z (xs[i.1]'i.2) = false := by
            obtain ⟨u, hu, huf⟩ := hboth.2
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem u).mpr hu)
            by_contra hxt; have hxt' : half z (xs[i.1]'i.2) = true := by cases hh : half z (xs[i.1]'i.2) <;> simp_all
            have := hidx_lt i.1 r i.2 hr (Or.inl ⟨hxt', huf⟩); omega
          have hyt : half z (xs[0]'h0m) = true := by
            obtain ⟨u, hu, hut⟩ := hboth.1
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((hmem u).mpr hu)
            by_contra hyf; have hyf' : half z (xs[0]'h0m) = false := by cases hh : half z (xs[0]'h0m) <;> simp_all
            have := hidx_lt r 0 hr h0m (Or.inl ⟨hut, hyf'⟩); omega
          have d2' : 0 < det2 z (f i) (xs[0]'h0m) := by simpa [hjm] using d2
          cases hw : half z (f i)
          · exact Or.inl (Or.inr ⟨by rw [hxf, hw], d1⟩)
          · exact Or.inr (Or.inr ⟨by rw [hw, hyt], by simpa using d2'⟩)
      have htrans_all : ∀ (a b c : Pt), a ≠ z → b ≠ z → c ≠ z →
          polarLt z a b → polarLt z b c → polarLt z a c := by
        intro a b c ha hb hc h1 h2
        rcases h1 with ⟨ha1, hb1⟩ | ⟨hab, dab⟩ <;> rcases h2 with ⟨hb2, hc2⟩ | ⟨hbc, dbc⟩
        · rw [hb1] at hb2; cases hb2
        · exact Or.inl ⟨ha1, hbc.symm.trans hb1⟩
        · exact Or.inl ⟨hab.trans hb2, hc2⟩
        · exact Or.inr ⟨hab.trans hbc, polar_same_half_trans ha hb hc hab hbc dab dbc⟩
      have hne_xs : ∀ (k : ℕ) (hk : k < xs.length), xs[k]'hk ≠ z := fun k hk h =>
        not_onBoundary_of_inStrictInterior hz0 (hL_cp 0 _ (h ▸ (hmem _).mp (List.getElem_mem hk)))
      have hcontra : ∀ (a b : Fin xs.length), f a = f b → a.1 < b.1 → False := by
        intro a b hab_eq hlt
        have hau := huniq a; have hbu := huniq b; rw [← hab_eq] at hbu
        have ha_ne_z : f a ≠ z := fun h => by have := hf1 a; rw [h, det2_self13] at this; linarith
        have ha_lt : a.1 + 1 < xs.length := by omega
        simp only [ha_lt, ↓reduceDIte] at hau
        have hpw_12 : polarLt z (xs[a.1 + 1]'ha_lt) (xs[b.1]'b.2) ∨ a.1 + 1 = b.1 := by
          rcases eq_or_lt_of_le (show a.1 + 1 ≤ b.1 by omega) with h | h
          · exact Or.inr h
          · exact Or.inl (List.pairwise_iff_getElem.mp hpw (a.1 + 1) b.1 ha_lt b.2 h)
        have hw_lt_b : polarLt z (f a) (xs[b.1]'b.2) := by
          rcases hpw_12 with h | he
          · exact htrans_all _ _ _ ha_ne_z (hne_xs _ _) (hne_xs _ _) hau.2 h
          · convert hau.2 using 2; simp [he]
        split_ifs at hbu with hb_lt
        · exact polarLt_asymm hw_lt_b hbu.1
        · rcases hbu with h | h
          · exact polarLt_asymm hw_lt_b h
          · have h0m : (0 : ℕ) < xs.length := by omega
            have h_0_w : polarLt z (xs[0]'h0m) (f a) := by
              rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | h0
              · have h0e : a.1 = 0 := h0.symm
                simpa [h0e] using hau.1
              · exact htrans_all _ _ _ (hne_xs _ _) (hne_xs _ _) ha_ne_z
                  (List.pairwise_iff_getElem.mp hpw 0 a.1 h0m a.2 h0) hau.1
            exact polarLt_asymm h_0_w h
      rcases lt_or_gt_of_ne hne_val with h | h
      · exact hcontra i1 i2 heq h
      · exact hcontra i2 i1 heq.symm h
    have hL1_ge : (Lseq 0).card ≤ (Lseq 1).card := by
      calc (Lseq 0).card = xs.length := hlen.symm
        _ = Fintype.card (Fin xs.length) := (Fintype.card_fin _).symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (Lseq 1).card := Finset.card_le_card (fun w hw => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hfL1 i)
    have hL1_lt : hullCard (Lseq 1) < hullCard A₁ := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun heq => ?_⟩
      · have hw' := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨hw'.1, ?_⟩
        exact convexHull_min (fun u hu =>
          convexHull_min (fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
            (convex_convexHull ℝ _) (hI_eq_int 0 u (hL_next_sub_I 0 hu)).1)
          (convex_convexHull ℝ _) hw'.2
      · obtain ⟨v, hv⟩ : (Lseq 0).Nonempty := Finset.card_pos.mp (by omega)
        have hv1 : v ∈ S.filter (· ∈ convexHull ℝ (A₁ : Set Pt)) :=
          Finset.mem_filter.mpr ⟨hL_subS 0 hv, (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2⟩
        rw [← heq] at hv1
        have hvconv := (Finset.mem_filter.mp hv1).2
        have hvin : InStrictInterior (Lseq 0) v := ⟨subset_convexHull ℝ _ hv, fun g hg => by
          obtain ⟨m, hm, hmmin⟩ := (Lseq 1).exists_min_image (fun w => g w) (Finset.card_pos.mp (by omega))
          obtain ⟨q, hq, hqlt⟩ := (hI_eq_int 0 m (hL_next_sub_I 0 hm)).2 g hg
          exact ⟨q, hq, lt_of_lt_of_le hqlt (lin_nonneg_of_mem_convexHull (fun u hu => hmmin u hu) hvconv)⟩⟩
        exact not_onBoundary_of_inStrictInterior hvin (hL_cp 0 v hv)
    have := hmin_bound (Lseq 1) (hL_subS 1) (hL_cp 1) hL1_lt
    omega
  -- Step 5: Build the chain of empty arcs e₀, e₁, ..., e_{ℓ-2} with alignment invariants!
  let IsEmptyArc (i : ℕ) (x y : Pt) : Prop :=
    x ∈ Lseq i ∧ y ∈ Lseq i ∧ 0 < det2 z x y ∧ (∀ w ∈ Lseq i, 0 ≤ det2 x y w) ∧
    (∀ w ∈ Lseq i, ¬ (0 < det2 z x w ∧ 0 < det2 z w y)) ∧
    (∀ w ∈ Lseq (i + 1), ¬ (0 < det2 z x w ∧ 0 < det2 z w y))
  let IsFollower (i : ℕ) (x y p q : Pt) : Prop :=
    0 ≤ det2 z p x ∧ 0 ≤ det2 z y q ∧ 0 < det2 z x q ∧ 0 < det2 z p y ∧
    0 < det2 x y q ∧ 0 < det2 y q p ∧ 0 < det2 q p x ∧ 0 < det2 p x y ∧
    det2 p q x < 0 ∧ det2 p q y < 0 ∧
    (∀ w ∈ S, w ∈ convexHull ℝ ({x, y, q, p} : Set Pt) → w ∈ ({x, y, q, p} : Set Pt)) ∧
    (det2 z p x = 0 ∨ det2 z y q = 0)
  have hstep : ∀ i, i < ℓ - 2 → ∀ x y, IsEmptyArc i x y →
      ∃ p q, IsEmptyArc (i + 1) p q ∧ IsFollower i x y p q := by
    intro i hi x y ⟨hxL, hyL, hxy_z, hxy_sup, hxy_no, hxy_emp⟩
    obtain ⟨p, hpL', q, hqL', hpq_z, hpq_sup, hpq_no, hzpx, hzyq, hzxq, hzpy,
        hxyq, hyqp, hqpx, hpxy, hpqx, hpqy, hemp4⟩ :=
      follower_exists (hL_cp i) (hL_cp (i + 1)) (hz_int (i + 1) (by omega))
        (hL_next_sub_I i) (hI_eq_int i) (hI_conv_next i) (hS_part i)
        (fun w hwI hwconv => hS_part (i + 1) w (hI_subS i hwI) hwconv)
        (hI_eq_int (i + 1)) hxL hyL hxy_z hxy_sup hxy_no hxy_emp
    -- Claim B: (p, q) must be empty of Lseq (i + 2)!
    have hpq_emp : ∀ w ∈ Lseq (i + 2), ¬ (0 < det2 z p w ∧ 0 < det2 z w q) := by
      intro w hw ⟨d1, d2⟩
      have hwI' : w ∈ Iseq (i + 1) := hL_next_sub_I (i + 1) hw
      have hpos : 0 < det2 p q w := by
        obtain ⟨u, hu, hlt⟩ := (hI_eq_int (i + 1) w hwI').2 (det2Lin p q)
          (det2Lin_ne_zero (fun h => by subst h; rw [det2_self23] at hpq_z; linarith))
        have hge := hpq_sup u hu; rw [det2_eq_det2Lin] at hge ⊢; linarith
      exact hno5 _ (five_hole_of_follower_apex (hL_subS i) (hI_eq_int i) (hL_subS (i + 1))
        (hL_cp (i + 1)) (hI_subS (i + 1)) (hI_eq_int (i + 1)) (hI_nest i) (hS_part_I' i)
        hxL hyL hpL' hqL' hpq_z hxy_sup hzpx hzyq hzxq hzpy hxyq hyqp hqpx hpxy hemp4
        ⟨w, hwI', hpos, Or.inl ⟨d1, d2⟩⟩).choose_spec
    -- Claim C: det2 z p x = 0 ∨ det2 z y q = 0!
    have halign : det2 z p x = 0 ∨ det2 z y q = 0 := by
      by_contra hboth; push Not at hboth
      have hzpx' : 0 < det2 z p x := lt_of_le_of_ne hzpx (Ne.symm hboth.1)
      have hzyq' : 0 < det2 z y q := lt_of_le_of_ne hzyq (Ne.symm hboth.2)
      have hpqz : 0 < det2 p q z := by rw [det2_cyc]; exact hpq_z
      exact hno5 _ (five_hole_of_follower_apex (hL_subS i) (hI_eq_int i) (hL_subS (i + 1))
        (hL_cp (i + 1)) (hI_subS (i + 1)) (hI_eq_int (i + 1)) (hI_nest i) (hS_part_I' i)
        hxL hyL hpL' hqL' hpq_z hxy_sup hzpx hzyq hzxq hzpy hxyq hyqp hqpx hpxy hemp4
        ⟨z, hz_in_I (i + 1) (by omega), hpqz, Or.inr ⟨(det2_self13 z p).ge, (det2_self12 z q).ge, hzpx', hzyq'⟩⟩).choose_spec
    exact ⟨p, q, ⟨hpL', hqL', hpq_z, hpq_sup, hpq_no, hpq_emp⟩,
      ⟨hzpx, hzyq, hzxq, hzpy, hxyq, hyqp, hqpx, hpxy, hpqx, hpqy, hemp4, halign⟩⟩
  -- Build chain `e : ℕ → Pt × Pt` for `0 ≤ i ≤ ℓ - 2`!
  obtain ⟨x0, hx0, y0, hy0, h01, h02, h03, h04⟩ := hL0_empty
  have he_rec : ∃ chain : ∀ i, i ≤ ℓ - 2 → { pq : Pt × Pt // IsEmptyArc i pq.1 pq.2 },
      ∀ i (hi : i < ℓ - 2),
        IsFollower i (chain i (by omega)).1.1 (chain i (by omega)).1.2
          (chain (i + 1) (by omega)).1.1 (chain (i + 1) (by omega)).1.2 := by
    have build : ∀ i, (hi : i ≤ ℓ - 2) → ∃ pq : Pt × Pt, IsEmptyArc i pq.1 pq.2 := by
      intro i; induction i with
      | zero => intro _; exact ⟨(x0, y0), hx0, hy0, h01, h02, h03, h04⟩
      | succ k ih =>
        intro hk
        obtain ⟨⟨xk, yk⟩, hek⟩ := ih (by omega)
        obtain ⟨p, q, hpq, _⟩ := hstep k (by omega) xk yk hek
        exact ⟨(p, q), hpq⟩
    classical
    let stepCh : ℕ → Pt × Pt → Pt × Pt := fun i prev =>
      @dite _ (i < ℓ - 2 ∧ IsEmptyArc i prev.1 prev.2) (Classical.propDecidable _)
        (fun h => let r := hstep i h.1 prev.1 prev.2 h.2; (r.choose, r.choose_spec.choose))
        (fun _ => prev)
    let ch : ℕ → Pt × Pt := Nat.rec (x0, y0) stepCh
    have hch_step : ∀ k (hk : k < ℓ - 2) (hek : IsEmptyArc k (ch k).1 (ch k).2),
        IsEmptyArc (k + 1) (ch (k + 1)).1 (ch (k + 1)).2 ∧
        IsFollower k (ch k).1 (ch k).2 (ch (k + 1)).1 (ch (k + 1)).2 := by
      intro k hk hek
      have hcond : k < ℓ - 2 ∧ IsEmptyArc k (ch k).1 (ch k).2 := ⟨hk, hek⟩
      have heq_ch : ch (k + 1) =
          let r := hstep k hcond.1 (ch k).1 (ch k).2 hcond.2
          (r.choose, r.choose_spec.choose) := by
        change stepCh k (ch k) = _
        simp only [stepCh, dif_pos hcond]
      rw [heq_ch]
      exact (hstep k hcond.1 (ch k).1 (ch k).2 hcond.2).choose_spec.choose_spec
    have hch_ok : ∀ i, i ≤ ℓ - 2 → IsEmptyArc i (ch i).1 (ch i).2 := by
      intro i; induction i with
      | zero => intro _; exact ⟨hx0, hy0, h01, h02, h03, h04⟩
      | succ k ih => intro hk; exact (hch_step k (by omega) (ih (by omega))).1
    exact ⟨fun i hi => ⟨ch i, hch_ok i hi⟩, fun i hi => (hch_step i hi (hch_ok i (by omega))).2⟩
  obtain ⟨chain, hfol⟩ := he_rec
  let xp (i : ℕ) : Pt := if h : i ≤ ℓ - 2 then (chain i h).1.1 else z
  let yp (i : ℕ) : Pt := if h : i ≤ ℓ - 2 then (chain i h).1.2 else z
  have hxp_eq : ∀ i (hi : i ≤ ℓ - 2), xp i = (chain i hi).1.1 := fun i hi => dif_pos hi
  have hyp_eq : ∀ i (hi : i ≤ ℓ - 2), yp i = (chain i hi).1.2 := fun i hi => dif_pos hi
  have hcol_ray : ∀ (s : ℕ → Pt) (hs_in : ∀ i ≤ ℓ - 2, s i ∈ Lseq i)
      (hs_z : ∀ i ≤ ℓ - 2, s i ≠ z) (hs_last : s (ℓ - 1) = z)
      (hzero : ∀ t < ℓ - 2, det2 z (s t) (s (t + 1)) = 0), False := by
    intro s hs_in hs_z hs_last hzero
    have hline_all : ∀ i ≤ ℓ - 2, det2 z (s 0) (s i) = 0 := by
      intro i; induction i with
      | zero => intro _; exact det2_self23 _ _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hzero k (by omega)
        have hcol1 := collinear_of_det2_eq_zero h2
        rw [collinear_iff_of_mem (by simp : z ∈ ({z, s k, s (k + 1)} : Set Pt))] at hcol1
        obtain ⟨v, hv⟩ := hcol1
        obtain ⟨t1, ht1⟩ := hv (s k) (by simp)
        obtain ⟨t2, ht2⟩ := hv (s (k + 1)) (by simp)
        have ht1ne : t1 ≠ 0 := fun h => by subst h; simp at ht1; exact hs_z k (by omega) ht1
        have hseq : s (k + 1) = (1 - t2 / t1) • z + (t2 / t1) • s k := by
          have : s (k + 1) - z = (t2 / t1) • (s k - z) := by
            rw [show s k - z = t1 • v by rw [ht1]; simp, show s (k + 1) - z = t2 • v by rw [ht2]; simp,
              smul_smul, div_mul_cancel₀ _ ht1ne]
          apply pt_ext
          · have e0 := congrArg (· 0) this; simp at e0 ⊢; linarith
          · have e1 := congrArg (· 1) this; simp at e1 ⊢; linarith
        rw [hseq, det2_affine z (s 0) z (s k) _ _ (by ring), det2_self13, h1]; ring
    have hinj : ∀ a b, a ≤ ℓ - 1 → b ≤ ℓ - 1 → s a = s b → a = b := by
      intro a b ha hb heq
      have hdisj : ∀ i j, i < j → j ≤ ℓ - 1 → s i ≠ s j := by
        intro i j hij hj he
        have hmem_j : s j ∈ Iseq i := by
          rcases eq_or_lt_of_le hj with rfl | hj'
          · rw [hs_last]; exact hz_in_I i (by omega)
          · have aux2 : ∀ d k, k + d + 1 = j → s j ∈ Iseq k := fun d => by
              induction d with
              | zero =>
                intro k hk
                exact hL_next_sub_I k ((show k + 1 = j by omega).symm ▸ hs_in j (by omega))
              | succ d ih =>
                intro k hk
                exact hI_nest k (ih (k + 1) (by omega))
            exact aux2 (j - i - 1) i (by omega)
        exact (Finset.mem_sdiff.mp hmem_j).2 (he ▸ hs_in i (by omega))
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdisj a b h hb heq
      · exact hdisj b a h ha heq.symm
    let T := (Finset.range ℓ).image s
    have hTsub : T ⊆ S := fun w hw => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      have hi' := Finset.mem_range.mp hi
      by_cases h : i ≤ ℓ - 2
      · exact hL_subS i (hs_in i h)
      · have heq : i = ℓ - 1 := by omega
        subst heq; rw [hs_last]; exact hL_subS (ℓ - 1) hz_last
    have hTcard : T.card = ℓ := by
      rw [Finset.card_image_of_injOn (fun a ha b hb he =>
        hinj a b (by have := Finset.mem_range.mp ha; omega) (by have := Finset.mem_range.mp hb; omega) he),
        Finset.card_range]
    have hTcol : Collinear ℝ (T : Set Pt) :=
      collinear_of_det2_zero_all (hs_z 0 (by omega)).symm T (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        have hi' := Finset.mem_range.mp hi
        by_cases h : i ≤ ℓ - 2
        · exact hline_all i h
        · have heq : i = ℓ - 1 := by omega
          rw [heq, hs_last]; exact det2_self13 _ _)
    exact hnoL T hTsub hTcard hTcol
  -- Conclude via transition classification: not all left+double, not all right+double!
  have hnot_all_left : ∃ t < ℓ - 2, 0 < det2 z (xp (t + 1)) (xp t) := by
    by_contra hall; push Not at hall
    exact hcol_ray xp (fun i hi => by rw [hxp_eq i hi]; exact (chain i hi).2.1)
      (fun i hi h => by
        have := (chain i hi).2.2.2.1; rw [← hxp_eq i hi, h, det2_self12] at this; linarith)
      (dif_neg (by omega))
      (fun t ht => by
        have hf := hfol t ht; rw [← hxp_eq t (by omega), ← hxp_eq (t + 1) (by omega)] at hf
        rw [det2_swap23]; linarith [hall t ht, hf.1])
  have hnot_all_right : ∃ t < ℓ - 2, 0 < det2 z (yp t) (yp (t + 1)) := by
    by_contra hall; push Not at hall
    exact hcol_ray yp (fun i hi => by rw [hyp_eq i hi]; exact (chain i hi).2.2.1)
      (fun i hi h => by
        have := (chain i hi).2.2.2.1; rw [← hyp_eq i hi, h, det2_self13] at this; linarith)
      (dif_neg (by omega))
      (fun t ht => by
        have hf := hfol t ht; rw [← hyp_eq t (by omega), ← hyp_eq (t + 1) (by omega)] at hf
        linarith [hall t ht, hf.2.1])
  -- Helper: `p ∈ openSegment z x` whenever `p ∈ Lseq (i + 1)`, `x ∈ Lseq i`, `det2 z p x = 0`, `0 < det2 z p y`, `0 < det2 z x y`
  have hopen_seg_of_zero : ∀ i (hi : i < ℓ - 2) (u v : Pt),
      u ∈ Lseq (i + 1) → v ∈ Lseq i → det2 z u v = 0 →
      (∃ w, (0 < det2 z u w ∧ 0 < det2 z v w) ∨ (0 < det2 z w u ∧ 0 < det2 z w v)) →
      u ∈ openSegment ℝ z v := by
    intro i hi u v hu hv hd ⟨w, hw⟩
    have hvz : v ≠ z := fun h => not_onBoundary_of_inStrictInterior (hz_int i (by omega)) (h ▸ hL_cp i v hv)
    have huz : u ≠ z := fun h => not_onBoundary_of_inStrictInterior (hz_int (i + 1) (by omega)) (h ▸ hL_cp (i + 1) u hu)
    have hsame := polar_same_half_of_zero hvz huz (by rw [det2_swap23]; linarith)
      (fun s hs heq => by
        have hsc : det2 z w u = s * det2 z w v := by rw [heq]; exact det2_scale_from z w v s
        rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
        · have e1 : det2 z w u = -det2 z u w := by rw [det2_swap23]
          have e2 : det2 z w v = -det2 z v w := by rw [det2_swap23]
          nlinarith only [hsc, e1, e2, hs, hw1, hw2]
        · nlinarith only [hsc, hs, hw1, hw2])
    obtain ⟨s, hs, hray⟩ := polar_same_half_ray hvz huz hsame (by rw [det2_swap23]; linarith)
    have hs_lt : s < 1 := by
      by_contra hge; push Not at hge
      have hvin : v ∈ convexHull ℝ ((Lseq (i + 1) : Finset Pt) : Set Pt) := by
        have : v = (1 - s⁻¹) • z + s⁻¹ • u := by
          apply pt_ext
          · have h0 := congrArg (· 0) hray; simp at h0 ⊢; field_simp [hs.ne']; linarith
          · have h1 := congrArg (· 1) hray; simp at h1 ⊢; field_simp [hs.ne']; linarith
        rw [this]
        exact (convex_convexHull ℝ _) (hz_int (i + 1) (by omega)).1 (subset_convexHull ℝ _ hu)
          (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hge) (inv_nonneg.mpr hs.le) (by ring)
      have hvinL : InStrictInterior (Lseq i) v := by
        refine ⟨convexHull_min (fun q hq => (hI_eq_int i q (hL_next_sub_I i hq)).1) (convex_convexHull ℝ _) hvin,
          fun g hg => ?_⟩
        obtain ⟨m, hm, hmmin⟩ := (Lseq (i + 1)).exists_min_image (fun q => g q) ⟨u, hu⟩
        obtain ⟨q, hq, hqlt⟩ := (hI_eq_int i m (hL_next_sub_I i hm)).2 g hg
        exact ⟨q, hq, lt_of_lt_of_le hqlt (lin_nonneg_of_mem_convexHull (fun r hr => hmmin r hr) hvin)⟩
      exact not_onBoundary_of_inStrictInterior hvinL (hL_cp i v hv)
    exact ⟨1 - s, s, by linarith, hs, by ring, by
      apply pt_ext
      · have h0 := congrArg (· 0) hray; simp at h0 ⊢; linarith
      · have h1 := congrArg (· 1) hray; simp at h1 ⊢; linarith⟩
  -- Find first non-double transition `a`, then first transition `b > a` changing side!
  let isL (t : ℕ) : Prop := det2 z (xp (t + 1)) (xp t) = 0 ∧ 0 < det2 z (yp t) (yp (t + 1))
  let isR (t : ℕ) : Prop := 0 < det2 z (xp (t + 1)) (xp t) ∧ det2 z (yp t) (yp (t + 1)) = 0
  have hnon_d : ∃ t < ℓ - 2, isL t ∨ isR t := by
    obtain ⟨t, ht, hpos⟩ := hnot_all_left
    have hf := hfol t ht; rw [← hxp_eq t (by omega), ← hxp_eq (t + 1) (by omega),
      ← hyp_eq t (by omega), ← hyp_eq (t + 1) (by omega)] at hf
    exact ⟨t, ht, Or.inr ⟨hpos, hf.2.2.2.2.2.2.2.2.2.2.2.resolve_left (ne_of_gt hpos)⟩⟩
  let a := Nat.find hnon_d
  have ha_lt : a < ℓ - 2 := (Nat.find_spec hnon_d).1
  rcases (Nat.find_spec hnon_d).2 with haL | haR
  · -- First non-double transition `a` is LEFT: find smallest `b > a` with `¬ isL b`!
    have hex_b : ∃ t, a < t ∧ t < ℓ - 2 ∧ ¬ isL t := by
      obtain ⟨t, ht, hpos⟩ := hnot_all_left
      have hgt : a < t := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith [haL.1]
        · have hnd_t := Nat.find_min hnon_d hlt
          have hf := hfol t ht; rw [← hxp_eq t (by omega), ← hxp_eq (t + 1) (by omega),
            ← hyp_eq t (by omega), ← hyp_eq (t + 1) (by omega)] at hf
          have hzt : det2 z (yp t) (yp (t + 1)) = 0 :=
            hf.2.2.2.2.2.2.2.2.2.2.2.resolve_left hpos.ne'
          exact hnd_t ⟨ht, Or.inr ⟨hpos, hzt⟩⟩
      exact ⟨t, hgt, ht, fun h => by linarith [h.1]⟩
    let b := Nat.find hex_b
    have ⟨hab, hb_lt, hb_notL⟩ := Nat.find_spec hex_b
    have hbm_L : isL (b - 1) := by
      rcases eq_or_lt_of_le (show a ≤ b - 1 by omega) with he | hlt
      · exact he ▸ haL
      · by_contra hnot
        exact Nat.find_min hex_b (by omega : b - 1 < b) ⟨by omega, by omega, hnot⟩
    have hfb : det2 z (yp b) (yp (b + 1)) = 0 := by
      have hf := hfol b hb_lt; rw [← hxp_eq b (by omega), ← hxp_eq (b + 1) (by omega),
        ← hyp_eq b (by omega), ← hyp_eq (b + 1) (by omega)] at hf
      rcases hf.2.2.2.2.2.2.2.2.2.2.2 with h1 | h2
      · by_contra hnz; exact hb_notL ⟨h1, lt_of_le_of_ne hf.2.1 (Ne.symm hnz)⟩
      · exact h2
    have hbm_f := hfol (b - 1) (by omega)
    have hbf := hfol b hb_lt
    have ebm : b - 1 + 1 = b := by omega
    rw [← hxp_eq (b - 1) (by omega), ← hyp_eq (b - 1) (by omega),
      ← hxp_eq (b - 1 + 1) (by omega), ← hyp_eq (b - 1 + 1) (by omega), ebm] at hbm_f
    rw [← hxp_eq b (by omega), ← hyp_eq b (by omega),
      ← hxp_eq (b + 1) (by omega), ← hyp_eq (b + 1) (by omega)] at hbf
    have hxb_pos : 0 < det2 z (xp b) (yp b) := by
      rw [hxp_eq b (by omega), hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.2.1
    have hxb_seg := hopen_seg_of_zero (b - 1) (by omega) (xp b) (xp (b - 1))
      (by rw [ebm, hxp_eq b (by omega)]; exact (chain b (by omega)).2.1)
      (by rw [hxp_eq (b - 1) (by omega)]; exact (chain (b - 1) (by omega)).2.1)
      (by simpa [ebm] using hbm_L.1)
      ⟨yp b, Or.inl ⟨hxb_pos, hbm_f.2.2.1⟩⟩
    have hyb1_seg := hopen_seg_of_zero b hb_lt (yp (b + 1)) (yp b)
      (by rw [hyp_eq (b + 1) (by omega)]; exact (chain (b + 1) (by omega)).2.2.1)
      (by rw [hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.1)
      (by rw [det2_swap23]; linarith)
      ⟨xp b, Or.inr ⟨hbf.2.2.1, hxb_pos⟩⟩
    have hsub_bm : Iseq b ⊆ Iseq (b - 1) := by rw [← ebm]; exact hI_nest (b - 1)
    have hsp_b : ∀ w ∈ S, w ∈ convexHull ℝ (SetLike.coe (Lseq b)) → w ∈ Lseq b ∨ w ∈ Iseq b := by
      rw [← ebm]; exact hS_part_I' (b - 1)
    obtain ⟨H, hH⟩ := five_hole_of_left_not_left (hL_subS (b - 1)) (hL_subS b) (hL_subS (b + 1))
      (hI_eq_int (b - 1)) (hL_next_sub_I b) hsub_bm (hI_eq_int b) (hI_conv_next b)
      hsp_b (hL_cp b)
      (by rw [hxp_eq (b - 1) (by omega)]; exact (chain (b - 1) (by omega)).2.1)
      (by rw [hyp_eq (b - 1) (by omega)]; exact (chain (b - 1) (by omega)).2.2.1)
      (by rw [hxp_eq b (by omega)]; exact (chain b (by omega)).2.1)
      (by rw [hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.1)
      (by rw [hyp_eq (b + 1) (by omega)]; exact (chain (b + 1) (by omega)).2.2.1)
      (by rw [hxp_eq b (by omega), hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.2.1)
      (by rw [hxp_eq (b - 1) (by omega), hyp_eq (b - 1) (by omega)]; exact (chain (b - 1) (by omega)).2.2.2.2.1)
      (by simpa [ebm] using hbm_L.2) hbm_f.2.2.1 hbm_f.2.2.2.1
      hbm_f.2.2.2.2.1 hbm_f.2.2.2.2.2.1 hbm_f.2.2.2.2.2.2.1 hbm_f.2.2.2.2.2.2.2.1
      hbm_f.2.2.2.2.2.2.2.2.2.2.1
      (by rw [hxp_eq (b + 1) (by omega), hyp_eq (b + 1) (by omega)]; exact (chain (b + 1) (by omega)).2.2.2.2.1)
      hbf.2.2.2.2.2.2.2.2.1 hbf.2.2.2.2.2.2.2.2.2.1 hyb1_seg hxb_seg
    exact hno5 H hH
  · -- First non-double transition `a` is RIGHT: symmetric via `reflEquiv`!
    have hex_b : ∃ t, a < t ∧ t < ℓ - 2 ∧ ¬ isR t := by
      obtain ⟨t, ht, hpos⟩ := hnot_all_right
      have hgt : a < t := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith [haR.2]
        · have hnd_t := Nat.find_min hnon_d hlt
          have hf := hfol t ht; rw [← hxp_eq t (by omega), ← hxp_eq (t + 1) (by omega),
            ← hyp_eq t (by omega), ← hyp_eq (t + 1) (by omega)] at hf
          have hzt : det2 z (xp (t + 1)) (xp t) = 0 :=
            hf.2.2.2.2.2.2.2.2.2.2.2.resolve_right hpos.ne'
          exact hnd_t ⟨ht, Or.inl ⟨hzt, hpos⟩⟩
      exact ⟨t, hgt, ht, fun h => by linarith [h.2]⟩
    let b := Nat.find hex_b
    have ⟨hab, hb_lt, hb_notR⟩ := Nat.find_spec hex_b
    have hbm_R : isR (b - 1) := by
      rcases eq_or_lt_of_le (show a ≤ b - 1 by omega) with he | hlt
      · exact he ▸ haR
      · by_contra hnot
        exact Nat.find_min hex_b (by omega : b - 1 < b) ⟨by omega, by omega, hnot⟩
    have hfb : det2 z (xp (b + 1)) (xp b) = 0 := by
      have hf := hfol b hb_lt; rw [← hxp_eq b (by omega), ← hxp_eq (b + 1) (by omega),
        ← hyp_eq b (by omega), ← hyp_eq (b + 1) (by omega)] at hf
      rcases hf.2.2.2.2.2.2.2.2.2.2.2 with h1 | h2
      · exact h1
      · by_contra hnz; exact hb_notR ⟨lt_of_le_of_ne hf.1 (Ne.symm hnz), h2⟩
    have hbm_f := hfol (b - 1) (by omega)
    have hbf := hfol b hb_lt
    have ebm : b - 1 + 1 = b := by omega
    rw [← hxp_eq (b - 1) (by omega), ← hyp_eq (b - 1) (by omega),
      ← hxp_eq (b - 1 + 1) (by omega), ← hyp_eq (b - 1 + 1) (by omega), ebm] at hbm_f
    rw [← hxp_eq b (by omega), ← hyp_eq b (by omega),
      ← hxp_eq (b + 1) (by omega), ← hyp_eq (b + 1) (by omega)] at hbf
    have hyb_pos : 0 < det2 z (xp b) (yp b) := by
      rw [hxp_eq b (by omega), hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.2.1
    have hyb_seg := hopen_seg_of_zero (b - 1) (by omega) (yp b) (yp (b - 1))
      (by rw [ebm, hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.1)
      (by rw [hyp_eq (b - 1) (by omega)]; exact (chain (b - 1) (by omega)).2.2.1)
      (by have := hbm_R.2; rw [ebm] at this; rw [det2_swap23]; linarith only [this])
      ⟨xp b, Or.inr ⟨hyb_pos, hbm_f.2.2.2.1⟩⟩
    have hxb1_seg := hopen_seg_of_zero b hb_lt (xp (b + 1)) (xp b)
      (by rw [hxp_eq (b + 1) (by omega)]; exact (chain (b + 1) (by omega)).2.1)
      (by rw [hxp_eq b (by omega)]; exact (chain b (by omega)).2.1)
      hfb ⟨yp b, Or.inl ⟨hbf.2.2.2.1, hyb_pos⟩⟩
    have himg_seg : ∀ (u v : Pt), u ∈ openSegment ℝ z v →
        reflEquiv u ∈ openSegment ℝ (reflEquiv z) (reflEquiv v) := fun u v ⟨s, t, hs, ht, hst, he⟩ =>
      ⟨s, t, hs, ht, hst, by rw [← he, map_add, map_smul, map_smul]⟩
    have himg_5 := five_hole_of_left_not_left
      (S := S.image reflEquiv) (L := (Lseq (b - 1)).image reflEquiv)
      (I := (Iseq (b - 1)).image reflEquiv) (L' := (Lseq b).image reflEquiv)
      (I' := (Iseq b).image reflEquiv) (L'' := (Lseq (b + 1)).image reflEquiv)
      (z := reflEquiv z) (x := reflEquiv (yp (b - 1))) (y := reflEquiv (xp (b - 1)))
      (p := reflEquiv (yp b)) (q := reflEquiv (xp b))
      (p' := reflEquiv (yp (b + 1))) (q' := reflEquiv (xp (b + 1)))
      (Finset.image_subset_image (hL_subS (b - 1)))
      (Finset.image_subset_image (hL_subS b))
      (Finset.image_subset_image (hL_subS (b + 1)))
      (reflEquiv_int_all (L := Lseq (b - 1)) (I := Iseq (b - 1)) (hI_eq_int (b - 1)))
      (Finset.image_subset_image (hL_next_sub_I b))
      (Finset.image_subset_image (by rw [← ebm]; exact hI_nest (b - 1)))
      (reflEquiv_int_all (L := Lseq b) (I := Iseq b) (hI_eq_int b))
      (reflEquiv_conv_all (I := Iseq b) (L'' := Lseq (b + 1)) (hI_conv_next b))
      (reflEquiv_part_all (S := S) (L := Lseq b) (I := Iseq b) (by rw [← ebm]; exact hS_part_I' (b - 1)))
      (by exact reflEquiv_convexPos (X := Lseq b) (hL_cp b))
      (Finset.mem_image_of_mem _ (by rw [hyp_eq (b - 1) (by omega)]; exact (chain (b - 1) (by omega)).2.2.1))
      (Finset.mem_image_of_mem _ (by rw [hxp_eq (b - 1) (by omega)]; exact (chain (b - 1) (by omega)).2.1))
      (Finset.mem_image_of_mem _ (by rw [hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.1))
      (Finset.mem_image_of_mem _ (by rw [hxp_eq b (by omega)]; exact (chain b (by omega)).2.1))
      (Finset.mem_image_of_mem _ (by rw [hxp_eq (b + 1) (by omega)]; exact (chain (b + 1) (by omega)).2.1))
      (by rw [reflEquiv_det2, det2_swap23, neg_neg, hxp_eq b (by omega), hyp_eq b (by omega)]; exact (chain b (by omega)).2.2.2.1)
      (fun w hw => by
        obtain ⟨u, hu, hwu⟩ := Finset.mem_image.mp hw
        rw [← hwu, reflEquiv_det2, det2_swap12, neg_neg]
        have heq_a := (chain (b - 1) (by omega)).2.2.2.2.1 u hu
        rwa [← hxp_eq (b - 1) (by omega), ← hyp_eq (b - 1) (by omega)] at heq_a)
      (by rw [reflEquiv_det2, det2_swap23, neg_neg]; simpa [ebm] using hbm_R.1)
      (by rw [reflEquiv_det2, det2_swap23]; linarith only [hbm_f.2.2.2.1])
      (by rw [reflEquiv_det2, det2_swap23]; linarith only [hbm_f.2.2.1])
      (by rw [reflEquiv_det2, det2_swap12, neg_neg, det2_cyc]; exact hbm_f.2.2.2.2.2.2.2.1)
      (by rw [reflEquiv_det2, det2_swap12, neg_neg, det2_cyc]; exact hbm_f.2.2.2.2.2.2.1)
      (by rw [reflEquiv_det2, det2_swap12, neg_neg, det2_cyc]; exact hbm_f.2.2.2.2.2.1)
      (by rw [reflEquiv_det2, det2_swap12, neg_neg, ← det2_cyc2]; exact hbm_f.2.2.2.2.1)
      (fun w hwS hwconv => by
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hwS
        have h4 := hbm_f.2.2.2.2.2.2.2.2.2.2.1 u huS (by
          have : reflEquiv.symm (reflEquiv u) ∈ convexHull ℝ ({xp (b - 1), yp (b - 1), yp b, xp b} : Set Pt) := by
            have heq := (LinearMap.image_convexHull (reflEquiv.symm.toLinearMap : Pt →ₗ[ℝ] Pt)
              ({reflEquiv (yp (b - 1)), reflEquiv (xp (b - 1)), reflEquiv (xp b), reflEquiv (yp b)} : Set Pt))
            have hmem' : reflEquiv.symm (reflEquiv u) ∈ (reflEquiv.symm.toLinearMap : Pt →ₗ[ℝ] Pt) ''
                convexHull ℝ ({reflEquiv (yp (b - 1)), reflEquiv (xp (b - 1)), reflEquiv (xp b), reflEquiv (yp b)} : Set Pt) :=
              ⟨reflEquiv u, hwconv, rfl⟩
            rw [heq] at hmem'
            exact convexHull_mono (by
              intro v hv
              simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
              obtain ⟨a, ha, rfl⟩ := hv
              rcases ha with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inl (by simp)
              · exact Or.inr (Or.inr (Or.inr (by simp)))
              · exact Or.inr (Or.inr (Or.inl (by simp)))) hmem'
          simpa using this)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4 ⊢
        rcases h4 with h | h | h | h
        · exact Or.inr (Or.inl (congrArg reflEquiv h))
        · exact Or.inl (congrArg reflEquiv h)
        · exact Or.inr (Or.inr (Or.inr (congrArg reflEquiv h)))
        · exact Or.inr (Or.inr (Or.inl (congrArg reflEquiv h))))
      (fun w hw => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        rw [reflEquiv_det2, det2_swap12, neg_neg]
        rw [hxp_eq (b + 1) (by omega), hyp_eq (b + 1) (by omega)]
        exact (chain (b + 1) (by omega)).2.2.2.2.1 u hu)
      (by rw [reflEquiv_det2, det2_swap12, neg_neg]; exact hbf.2.2.2.2.2.2.2.2.2.1)
      (by rw [reflEquiv_det2, det2_swap12, neg_neg]; exact hbf.2.2.2.2.2.2.2.2.1)
      (himg_seg _ _ hxb1_seg) (himg_seg _ _ hyb_seg)
    obtain ⟨H, hH⟩ := reflEquiv_exists_fiveHole himg_5
    exact hno5 H hH

end BigLineBigCliqueH1

/-- `OMA.R_wp_big_line_big_clique_conjecture_R1.H1`: for `0 < k ≤ 5` and `4 ≤ ℓ`,
every sufficiently large planar point set contains `ℓ` collinear points or a `k`-clique. -/
theorem OMA.solution : OMA.R_wp_big_line_big_clique_conjecture_R1.H1 := by
  intro k ℓ hk hk5 hℓ
  obtain ⟨N, hN⟩ := BigLineBigCliqueH1.gen_five_hole ℓ hℓ
  refine ⟨N, fun S hS => ?_⟩
  rcases hN S hS with hline | ⟨H, hH⟩
  · exact Or.inl hline
  · right
    obtain ⟨C5, hC5sub, hC5card, hC5vis⟩ := BigLineBigCliqueH1.five_hole_visible hH
    obtain ⟨C, hCC5, hCcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ C5.card)
    exact ⟨C, hCC5.trans hC5sub, hCcard, fun p hp q hq hpq => hC5vis p (hCC5 hp) q (hCC5 hq) hpq⟩
